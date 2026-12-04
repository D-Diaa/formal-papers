module

public import PaperLib.Probability.StatisticalMechanics.DirectedPolymer.HybridPolymer

/-!
# Dynamical Path Coordinates and Trajectories for Hybrid Directed Polymers

This module defines the dynamical path coordinates `π_j(τ)` (`0 ≤ τ ≤ m`), the joint trajectory
`τ ↦ (π_1(τ), …, π_p(τ))`, and the trajectory set `{π_1(τ), …, π_p(τ)}` of a non-intersecting
`p`-tuple of directed paths in the hybrid directed graph `G_{p, m}`.

For every left-half time `0 ≤ τ < m`, each path visits a unique vertex in the vertical column
`x = -m + τ`, while at `τ = m` the coordinate coincides with the minimal `y`-axis intersection
height `hybridPathYAxisHit`. We establish uniqueness in each left column, unit-step monotonicity
across all transitions `τ → τ + 1` (including the crossing `m - 1 → m` onto the `y`-axis), strict
ordering and injectivity across distinct paths in a non-intersecting tuple, cardinality `p` of
every trajectory slice, and concrete evaluations on the two configurations in `G_{1, 1}`.

All definitions and theorems are established under standard Lean axioms.
-/

public section

namespace PaperLib.ProbabilityTheory

/-! ### Structural Monotonicity Along Chains in `G_{p, m}` -/

private theorem hybridPolymerAdj_fst_le {p m : ℕ} {a b : ℤ × ℤ}
    (h : HybridPolymerAdj p m a b) : a.1 ≤ b.1 := by
  rw [hybridPolymerAdj_iff] at h
  rcases h.2.2 with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> dsimp <;> omega

private theorem hybridPolymerAdj_snd_le {p m : ℕ} {a b : ℤ × ℤ}
    (h : HybridPolymerAdj p m a b) : b.2 ≤ a.2 := by
  rw [hybridPolymerAdj_iff] at h
  rcases h.2.2 with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> dsimp <;> omega

private theorem hybridPolymerAdj_fst_eq_succ_of_neg {p m : ℕ} {a b : ℤ × ℤ}
    (h : HybridPolymerAdj p m a b) (ha : a.1 ≤ -1) :
    b.1 = a.1 + 1 ∧ (b.2 = a.2 ∨ b.2 = a.2 - 1) := by
  rw [hybridPolymerAdj_iff] at h
  rcases h.2.2 with ⟨_, rfl | rfl⟩ | ⟨h0, _⟩
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩
  · omega

private theorem isChain_pairwise_fst_le {p m : ℕ} {l : List (ℤ × ℤ)}
    (hl : l.IsChain (HybridPolymerAdj p m)) :
    l.Pairwise fun a b ↦ a.1 ≤ b.1 := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.pairwise_singleton _ _
    | cons b t' =>
      rw [List.isChain_cons_cons] at hl
      have hpw := ih hl.2
      have hab : a.1 ≤ b.1 := hybridPolymerAdj_fst_le hl.1
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact hab
      · exact le_trans hab ((List.pairwise_cons.mp hpw).1 c hc')

private theorem isChain_pairwise_snd_ge {p m : ℕ} {l : List (ℤ × ℤ)}
    (hl : l.IsChain (HybridPolymerAdj p m)) :
    l.Pairwise fun a b ↦ b.2 ≤ a.2 := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.pairwise_singleton _ _
    | cons b t' =>
      rw [List.isChain_cons_cons] at hl
      have hpw := ih hl.2
      have hab : b.2 ≤ a.2 := hybridPolymerAdj_snd_le hl.1
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact hab
      · exact le_trans ((List.pairwise_cons.mp hpw).1 c hc') hab

private theorem isChain_pairwise_fst_lt_of_neg {p m : ℕ} {l : List (ℤ × ℤ)}
    (hl : l.IsChain (HybridPolymerAdj p m)) :
    l.Pairwise fun a b ↦ a.1 ≤ -1 → a.1 < b.1 := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.pairwise_singleton _ _
    | cons b t' =>
      rw [List.isChain_cons_cons] at hl
      have hpw := ih hl.2
      have hpw_le := isChain_pairwise_fst_le hl.2
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro c hc ha
      have hab : b.1 = a.1 + 1 := (hybridPolymerAdj_fst_eq_succ_of_neg hl.1 ha).1
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc'
      · omega
      · have hbc : b.1 ≤ c.1 := (List.pairwise_cons.mp hpw_le).1 c hc'
        omega

private theorem exists_fst_eq_of_isChain {p m : ℕ} {l : List (ℤ × ℤ)} {u v : ℤ × ℤ}
    (hhead : l.head? = some u) (hlast : l.getLast? = some v)
    (hchain : l.IsChain (HybridPolymerAdj p m)) {x : ℤ} (hu : u.1 ≤ x) (hv : x ≤ v.1) :
    ∃ y : ℤ, (x, y) ∈ l := by
  induction l generalizing u with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have hax : a.1 = x := by omega
      exact ⟨a.2, by rw [← hax]; simp⟩
    | cons b t' =>
      by_cases hax : a.1 = x
      · exact ⟨a.2, by rw [← hax]; simp⟩
      · rw [List.isChain_cons_cons] at hchain
        have hb : b.1 ≤ x := by
          have := hchain.1.fst_le_succ
          omega
        have hlast' : (b :: t').getLast? = some v := by simpa using hlast
        rcases ih rfl hlast' hchain.2 hb with ⟨y, hy⟩
        exact ⟨y, List.mem_cons_of_mem a hy⟩

private theorem mem_hybridVertexPred_of_isChain_of_head_ne_last {p m : ℕ}
    {l : List (ℤ × ℤ)} {u v : ℤ × ℤ}
    (hhead : l.head? = some u) (hlast : l.getLast? = some v)
    (hchain : l.IsChain (HybridPolymerAdj p m)) (hne : u ≠ v) :
    ∀ w ∈ l, HybridVertexPred p m w := by
  cases l with
  | nil => simp at hhead
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact (hne hlast).elim
    | cons b t' =>
      clear hlast hne
      induction t' generalizing a b with
      | nil =>
        rw [List.isChain_cons_cons] at hchain
        have hadj := (hybridPolymerAdj_iff p m a b).mp hchain.1
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hadj.1
        · exact hadj.2.1
      | cons c t'' ih =>
        rw [List.isChain_cons_cons] at hchain
        have hadj := (hybridPolymerAdj_iff p m a b).mp hchain.1
        intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact hadj.1
        · exact ih b c hchain.2 w hw'

private theorem eq_of_fst_eq_of_neg_of_isChain {p m : ℕ} {l : List (ℤ × ℤ)}
    (hchain : l.IsChain (HybridPolymerAdj p m)) {a b : ℤ × ℤ}
    (ha : a ∈ l) (hb : b ∈ l) (hneg : a.1 ≤ -1) (hfst : a.1 = b.1) : a = b := by
  have hpw := isChain_pairwise_fst_lt_of_neg hchain
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · rfl
    · exfalso
      have hlt := hpw.1 b hb' hneg
      omega
    · exfalso
      have hlt := hpw.1 a ha' (by omega)
      omega
    · rw [List.isChain_cons] at hchain
      cases t with
      | nil => simp at ha'
      | cons y t' => exact ih hchain.2 ha' hb' hpw.2

private theorem isChain_of_append_left {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₁.IsChain R := by
  induction l₁ with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton _
    | cons b t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem isChain_of_append_right {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  induction l₁ with
  | nil => simpa using h
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact List.isChain_nil
      | cons b t₂ =>
        simp only [List.singleton_append, List.isChain_cons_cons] at h
        exact h.2
    | cons b t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h
      exact ih h.2

/-! ### Dynamical Path Coordinates -/

/-- Every directed path connecting a left source to a bottom-right sink visits at least one vertex
`(-m + τ, -y)` with `1 ≤ y ≤ m + p` in every column `0 ≤ τ ≤ m`. -/
theorem exists_hybridPathCoord_mem {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    (τ : Fin (m + 1)) :
    ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦
      (-(m : ℤ) + (τ.val : ℤ), -(y : ℤ)) ∈ π.vertexSet).Nonempty := by
  have hx_lo : -(m : ℤ) ≤ -(m : ℤ) + (τ.val : ℤ) := by omega
  have hx_hi : -(m : ℤ) + (τ.val : ℤ) ≤ (p : ℤ) - ((j.val : ℤ) + 1) := by omega
  rcases exists_fst_eq_of_isChain π.head_eq π.last_eq π.chain hx_lo hx_hi with ⟨y, hy⟩
  have hne : (-(m : ℤ), -((j.val : ℤ) + 1)) ≠
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)) := by
    intro heq
    have h1 := congrArg Prod.fst heq
    dsimp at h1; omega
  have hpred := mem_hybridVertexPred_of_isChain_of_head_ne_last π.head_eq π.last_eq π.chain hne
    (-(m : ℤ) + (τ.val : ℤ), y) hy
  rw [hybridVertexPred_iff] at hpred
  have hy_bounds : -(m : ℤ) - p ≤ y ∧ y ≤ -1 := by
    rcases hpred with ⟨_, _, h1, h2, _⟩ | ⟨h1, h2, _, _⟩ <;> exact ⟨h1, h2⟩
  refine ⟨(-y).toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  rw [HybridDirectedPath.mem_vertexSet_iff]
  have hy_eq : -((-y).toNat : ℤ) = y := by omega
  rwa [hy_eq]

/-- For every left-half column `τ < m`, a directed path from a left source to a bottom-right sink
in `G_{p, m}` visits a unique vertex `(-m + τ, -y)` with `y ∈ Finset.Icc 1 (m + p)`. -/
theorem existsUnique_hybridPath_leftColumn_hit {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    {τ : ℕ} (hτ : τ < m) :
    ∃! y : ℕ, y ∈ Finset.Icc 1 (m + p) ∧ (-(m : ℤ) + (τ : ℤ), -(y : ℤ)) ∈ π.vertexSet := by
  obtain ⟨y, hy⟩ := exists_hybridPathCoord_mem hm π ⟨τ, Nat.lt_succ_of_lt hτ⟩
  rw [Finset.mem_filter] at hy
  refine ⟨y, hy, ?_⟩
  intro y' hy'
  have h1 := (HybridDirectedPath.mem_vertexSet_iff π _).mp hy.2
  have h2 := (HybridDirectedPath.mem_vertexSet_iff π _).mp hy'.2
  have heq := eq_of_fst_eq_of_neg_of_isChain π.chain h2 h1 (by dsimp; omega) rfl
  have h2eq := congrArg Prod.snd heq
  dsimp at h2eq
  omega

/-- Dynamical path coordinate `π(τ) ∈ {1, …, m + p}` of a directed path `π` in `G_{p, m}` at time
`τ : Fin (m + 1)`. For `τ < m` this is the unique negative `y`-coordinate visited in column
`x = -m + τ`; for `τ = Fin.last m` this coincides with `hybridPathYAxisHit hm π`. -/
def hybridPathCoord {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    (τ : Fin (m + 1)) : ℕ :=
  ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦
    (-(m : ℤ) + (τ.val : ℤ), -(y : ℤ)) ∈ π.vertexSet).min'
    (exists_hybridPathCoord_mem hm π τ)

theorem hybridPathCoord_def {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    (τ : Fin (m + 1)) :
    hybridPathCoord hm π τ =
      ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦
        (-(m : ℤ) + (τ.val : ℤ), -(y : ℤ)) ∈ π.vertexSet).min'
        (exists_hybridPathCoord_mem hm π τ) := by rfl

/-- Every dynamical path coordinate lies in `Finset.Icc 1 (m + p)`. -/
theorem hybridPathCoord_mem_Icc {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    (τ : Fin (m + 1)) :
    hybridPathCoord hm π τ ∈ Finset.Icc 1 (m + p) := by
  rw [hybridPathCoord_def]
  exact (Finset.mem_filter.mp
    (Finset.min'_mem
      ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦
        (-(m : ℤ) + (τ.val : ℤ), -(y : ℤ)) ∈ π.vertexSet)
      (exists_hybridPathCoord_mem hm π τ))).1

/-- The vertex `(-m + τ, -π(τ))` belongs to the vertex set of `π`. -/
theorem hybridPathCoord_mem_vertexSet {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    (τ : Fin (m + 1)) :
    (-(m : ℤ) + (τ.val : ℤ), -(hybridPathCoord hm π τ : ℤ)) ∈ π.vertexSet := by
  rw [hybridPathCoord_def]
  exact (Finset.mem_filter.mp
    (Finset.min'_mem
      ((Finset.Icc 1 (m + p)).filter fun y : ℕ ↦
        (-(m : ℤ) + (τ.val : ℤ), -(y : ℤ)) ∈ π.vertexSet)
      (exists_hybridPathCoord_mem hm π τ))).2

/-- Minimality of `hybridPathCoord hm π τ` among all `y ∈ Finset.Icc 1 (m + p)` with
`(-m + τ, -y) ∈ π.vertexSet`. -/
theorem hybridPathCoord_le_of_mem {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    (τ : Fin (m + 1)) {y : ℕ} (hy : y ∈ Finset.Icc 1 (m + p))
    (hmem : (-(m : ℤ) + (τ.val : ℤ), -(y : ℤ)) ∈ π.vertexSet) :
    hybridPathCoord hm π τ ≤ y := by
  rw [hybridPathCoord_def]
  exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hmem⟩)

/-- Characterization of `hybridPathCoord hm π τ` for left-half times `τ < m`. -/
theorem hybridPathCoord_eq_iff_of_lt {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    {τ : Fin (m + 1)} (hτ : τ.val < m) (y : ℕ) :
    hybridPathCoord hm π τ = y ↔ (-(m : ℤ) + (τ.val : ℤ), -(y : ℤ)) ∈ π.vertexSet := by
  constructor
  · rintro rfl
    exact hybridPathCoord_mem_vertexSet hm π τ
  · intro hmem
    have h1 := (HybridDirectedPath.mem_vertexSet_iff π _).mp
      (hybridPathCoord_mem_vertexSet hm π τ)
    have h2 := (HybridDirectedPath.mem_vertexSet_iff π _).mp hmem
    have heq := eq_of_fst_eq_of_neg_of_isChain π.chain h1 h2 (by dsimp; omega) rfl
    have h2eq := congrArg Prod.snd heq
    dsimp at h2eq
    omega

/-- At initial time `τ = 0`, the dynamical path coordinate of a path from source `j` is `j + 1`. -/
@[simp]
theorem hybridPathCoord_zero {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1))) :
    hybridPathCoord hm π 0 = j.val + 1 := by
  rw [hybridPathCoord_eq_iff_of_lt hm π (by simp; omega)]
  rw [HybridDirectedPath.mem_vertexSet_iff]
  have hmem : (-(m : ℤ), -((j.val : ℤ) + 1)) ∈ π.vertices := List.mem_of_head? π.head_eq
  have heq : (-(m : ℤ) + ((0 : Fin (m + 1)).val : ℤ), -((j.val + 1 : ℕ) : ℤ)) =
      (-(m : ℤ), -((j.val : ℤ) + 1)) := by
    apply Prod.ext
    · simp
    · push_cast; omega
  rwa [heq]

/-- At terminal time `τ = Fin.last m`, the dynamical path coordinate agrees with
`hybridPathYAxisHit`. -/
@[simp]
theorem hybridPathCoord_last {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1))) :
    hybridPathCoord hm π (Fin.last m) = hybridPathYAxisHit hm π := by
  apply le_antisymm
  · apply hybridPathCoord_le_of_mem hm π (Fin.last m) (hybridPathYAxisHit_mem_Icc hm π)
    have h0 := hybridPathYAxisHit_mem_vertexSet hm π
    have hx : (-(m : ℤ) + ((Fin.last m).val : ℤ)) = 0 := by simp
    rwa [hx]
  · apply hybridPathYAxisHit_le_of_mem hm π (hybridPathCoord_mem_Icc hm π (Fin.last m))
    have h0 := hybridPathCoord_mem_vertexSet hm π (Fin.last m)
    have hx : (-(m : ℤ) + ((Fin.last m).val : ℤ)) = 0 := by simp
    rwa [hx] at h0

/-- Unit-step evolution of dynamical path coordinates: for every `τ : Fin m` (including the
crossing `m - 1 → m` onto the `y`-axis), `π(τ + 1) ∈ {π(τ), π(τ) + 1}`. -/
theorem hybridPathCoord_step {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1)))
    (τ : Fin m) :
    hybridPathCoord hm π τ.succ = hybridPathCoord hm π τ.castSucc ∨
      hybridPathCoord hm π τ.succ = hybridPathCoord hm π τ.castSucc + 1 := by
  set y := hybridPathCoord hm π τ.castSucc
  set a : ℤ × ℤ := (-(m : ℤ) + (τ.val : ℤ), -(y : ℤ))
  have ha_mem : a ∈ π.vertices := by
    exact (HybridDirectedPath.mem_vertexSet_iff π a).mp
      (hybridPathCoord_mem_vertexSet hm π τ.castSucc)
  rcases List.append_of_mem ha_mem with ⟨l₁, l₂, hsplit⟩
  cases l₂ with
  | nil =>
    exfalso
    have hlast := π.last_eq
    rw [hsplit, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    have h1 := congrArg Prod.fst hlast
    dsimp [a] at h1
    omega
  | cons b t =>
    have hchain_split : (l₁ ++ a :: b :: t).IsChain (HybridPolymerAdj p m) := by
      rw [← hsplit]
      exact π.chain
    have hchain_right : (a :: b :: t).IsChain (HybridPolymerAdj p m) :=
      isChain_of_append_right hchain_split
    rw [List.isChain_cons_cons] at hchain_right
    have hadj_ab : HybridPolymerAdj p m a b := hchain_right.1
    have ha_neg : a.1 ≤ -1 := by dsimp [a]; omega
    have hb_step := hybridPolymerAdj_fst_eq_succ_of_neg hadj_ab ha_neg
    have hb_fst : b.1 = -(m : ℤ) + ((τ.succ).val : ℤ) := by
      rw [hb_step.1]; dsimp [a]; omega
    have hb_pred : HybridVertexPred p m b := ((hybridPolymerAdj_iff p m a b).mp hadj_ab).2.1
    have hb_snd_bounds : -(m : ℤ) - p ≤ b.2 ∧ b.2 ≤ -1 := by
      rw [hybridVertexPred_iff] at hb_pred
      rcases hb_pred with ⟨_, _, h1, h2, _⟩ | ⟨h1, h2, _, _⟩ <;> exact ⟨h1, h2⟩
    set y' : ℕ := (-b.2).toNat
    have hy'_eq : -(y' : ℤ) = b.2 := by dsimp [y']; omega
    have hy'_Icc : y' ∈ Finset.Icc 1 (m + p) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb_eq : (-(m : ℤ) + ((τ.succ).val : ℤ), -(y' : ℤ)) = b := Prod.ext hb_fst.symm hy'_eq
    have hy'_mem : (-(m : ℤ) + ((τ.succ).val : ℤ), -(y' : ℤ)) ∈ π.vertexSet := by
      rw [hb_eq, HybridDirectedPath.mem_vertexSet_iff, hsplit]
      simp
    have hcoord_eq : hybridPathCoord hm π τ.succ = y' := by
      apply le_antisymm
      · exact hybridPathCoord_le_of_mem hm π τ.succ hy'_Icc hy'_mem
      · set c : ℤ × ℤ := (-(m : ℤ) + ((τ.succ).val : ℤ), -(hybridPathCoord hm π τ.succ : ℤ))
        have hc_mem : c ∈ l₁ ++ a :: b :: t := by
          rw [← hsplit]
          exact (HybridDirectedPath.mem_vertexSet_iff π c).mp
            (hybridPathCoord_mem_vertexSet hm π τ.succ)
        rw [List.mem_append, List.mem_cons] at hc_mem
        rcases hc_mem with hc_l₁ | hca | hc_bt
        · exfalso
          have hpw_le := isChain_pairwise_fst_le hchain_split
          rw [List.pairwise_append] at hpw_le
          have hca : c.1 ≤ a.1 := hpw_le.2.2 c hc_l₁ a (List.mem_cons_self)
          dsimp [a, c] at hca
          omega
        · exfalso
          have h1 := congrArg Prod.fst hca
          dsimp [a, c] at h1
          omega
        · have hcb : c.2 ≤ b.2 := by
            rw [List.mem_cons] at hc_bt
            rcases hc_bt with hcb_eq | hc_t
            · rw [hcb_eq]
            · have hpw_ge := isChain_pairwise_snd_ge hchain_right.2
              exact (List.pairwise_cons.mp hpw_ge).1 c hc_t
          dsimp [c] at hcb
          omega
    rw [hcoord_eq]
    rcases hb_step.2 with hsame | hdown
    · left; dsimp [y', a] at hsame ⊢; omega
    · right; dsimp [y', a] at hdown ⊢; omega

/-- Dynamical path coordinates are monotone non-decreasing in time `τ : Fin (m + 1)`. -/
theorem hybridPathCoord_monotone {p m : ℕ} (hm : 1 ≤ m) {j : Fin p}
    (π : HybridDirectedPath p m
      (-(m : ℤ), -((j.val : ℤ) + 1))
      ((p : ℤ) - ((j.val : ℤ) + 1), -(m : ℤ) - ((j.val : ℤ) + 1))) :
    Monotone (hybridPathCoord hm π) := by
  intro τ₁ τ₂ hle
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hle)
  induction d generalizing τ₂ with
  | zero =>
    have hEq : τ₁ = τ₂ := Fin.ext (by omega)
    rw [hEq]
  | succ d ih =>
    have hlt : τ₁.val + d < m := by omega
    let τmid : Fin m := ⟨τ₁.val + d, hlt⟩
    have hmid : hybridPathCoord hm π τ₁ ≤ hybridPathCoord hm π τmid.castSucc :=
      ih (τ₂ := τmid.castSucc) (Fin.le_def.mpr (by dsimp [τmid]; omega)) (by dsimp [τmid])
    have hstep := hybridPathCoord_step hm π τmid
    have hsucc_eq : τmid.succ = τ₂ := Fin.ext (by dsimp [τmid]; omega)
    rw [← hsucc_eq]
    rcases hstep with h1 | h2 <;> omega

/-! ### Joint Trajectories and Trajectory Slices -/

/-- Joint dynamical path trajectory `τ ↦ (π_1(τ), …, π_p(τ))` of a non-intersecting `p`-tuple of
paths in `G_{p, m}`. -/
def hybridPathTrajectory {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m)
    (τ : Fin (m + 1)) : Fin p → ℕ :=
  fun j ↦ hybridPathCoord hm (πs.paths j) τ

theorem hybridPathTrajectory_def {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m)
    (τ : Fin (m + 1)) :
    hybridPathTrajectory hm πs τ = fun j ↦ hybridPathCoord hm (πs.paths j) τ := by rfl

@[simp]
theorem hybridPathTrajectory_apply {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m)
    (τ : Fin (m + 1)) (j : Fin p) :
    hybridPathTrajectory hm πs τ j = hybridPathCoord hm (πs.paths j) τ := by rfl

/-- At `τ = 0`, the `j`-th trajectory coordinate equals `j + 1`. -/
theorem hybridPathTrajectory_zero {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m)
    (j : Fin p) :
    hybridPathTrajectory hm πs 0 j = j.val + 1 := by
  simp [hybridPathTrajectory_apply]

/-- At `τ = Fin.last m`, the `j`-th trajectory coordinate equals `hybridPathYAxisHit`. -/
theorem hybridPathTrajectory_last {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m)
    (j : Fin p) :
    hybridPathTrajectory hm πs (Fin.last m) j = hybridPathYAxisHit hm (πs.paths j) := by
  simp [hybridPathTrajectory_apply]

/-- At every time `τ : Fin (m + 1)`, the `p` trajectory coordinates of a non-intersecting path
tuple are pairwise distinct. -/
theorem hybridPathTrajectory_injective {p m : ℕ} (hm : 1 ≤ m)
    (πs : HybridNonIntersectingPaths p m) (τ : Fin (m + 1)) :
    Function.Injective (hybridPathTrajectory hm πs τ) := by
  intro j₁ j₂ heq
  simp only [hybridPathTrajectory_apply] at heq
  by_contra hne
  have hdisj := Finset.disjoint_left.mp (πs.disjoint j₁ j₂ hne)
  have h1 := hybridPathCoord_mem_vertexSet hm (πs.paths j₁) τ
  have h2 := hybridPathCoord_mem_vertexSet hm (πs.paths j₂) τ
  rw [heq] at h1
  exact hdisj h1 h2

/-- At every time `τ : Fin (m + 1)`, the trajectory coordinates `j ↦ π_j(τ)` are strictly
increasing in the path index `j : Fin p`. -/
theorem hybridPathTrajectory_strictMono {p m : ℕ} (hm : 1 ≤ m)
    (πs : HybridNonIntersectingPaths p m) (τ : Fin (m + 1)) :
    StrictMono (hybridPathTrajectory hm πs τ) := by
  intro j₁ j₂ hlt
  have hgen : ∀ k (hk : k ≤ m),
      hybridPathTrajectory hm πs ⟨k, Nat.lt_succ_of_le hk⟩ j₁ <
        hybridPathTrajectory hm πs ⟨k, Nat.lt_succ_of_le hk⟩ j₂ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0, hybridPathTrajectory_zero, hybridPathTrajectory_zero]
      exact Nat.add_lt_add_right hlt 1
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      let τk : Fin m := ⟨k, hk⟩
      have h1 := hybridPathCoord_step hm (πs.paths j₁) τk
      have h2 := hybridPathCoord_step hm (πs.paths j₂) τk
      have hne : hybridPathCoord hm (πs.paths j₁) τk.succ ≠
          hybridPathCoord hm (πs.paths j₂) τk.succ := fun h ↦
        (ne_of_lt hlt) (hybridPathTrajectory_injective hm πs τk.succ h)
      have hcast : τk.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      have hsucc : τk.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [← hsucc]
      simp only [hybridPathTrajectory_apply] at hprev ⊢
      rw [← hcast] at hprev
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  exact hgen τ.val (Nat.le_of_lt_succ τ.isLt)

/-- The finite set `{π_1(τ), …, π_p(τ)}` of trajectory coordinates at time `τ : Fin (m + 1)`. -/
def hybridTrajectorySet {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m)
    (τ : Fin (m + 1)) : Finset ℕ :=
  Finset.univ.image (hybridPathTrajectory hm πs τ)

theorem hybridTrajectorySet_def {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m)
    (τ : Fin (m + 1)) :
    hybridTrajectorySet hm πs τ = Finset.univ.image (hybridPathTrajectory hm πs τ) := by rfl

/-- Every trajectory slice is a subset of `Finset.Icc 1 (m + p)`. -/
theorem hybridTrajectorySet_subset {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m)
    (τ : Fin (m + 1)) :
    hybridTrajectorySet hm πs τ ⊆ Finset.Icc 1 (m + p) := by
  intro y hy
  rw [hybridTrajectorySet_def, Finset.mem_image] at hy
  rcases hy with ⟨j, _, rfl⟩
  exact hybridPathCoord_mem_Icc hm (πs.paths j) τ

/-- Every trajectory slice has cardinality `p`. -/
theorem card_hybridTrajectorySet {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m)
    (τ : Fin (m + 1)) :
    (hybridTrajectorySet hm πs τ).card = p := by
  rw [hybridTrajectorySet_def,
    Finset.card_image_of_injective _ (hybridPathTrajectory_injective hm πs τ)]
  simp

/-- At `τ = 0`, the trajectory set is `{1, …, p}`. -/
@[simp]
theorem hybridTrajectorySet_zero {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m) :
    hybridTrajectorySet hm πs 0 = Finset.Icc 1 p := by
  ext y
  rw [hybridTrajectorySet_def, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, _, rfl⟩
    rw [hybridPathTrajectory_zero]
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨y - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [hybridPathTrajectory_zero]
    dsimp; omega

/-- At `τ = Fin.last m`, the trajectory set coincides with `hybridPolymerSlice`. -/
@[simp]
theorem hybridTrajectorySet_last {p m : ℕ} (hm : 1 ≤ m) (πs : HybridNonIntersectingPaths p m) :
    hybridTrajectorySet hm πs (Fin.last m) = hybridPolymerSlice hm πs := by
  ext y
  simp [hybridTrajectorySet_def, hybridPolymerSlice_def]

/-! ### Concrete Witnesses on `G_{1, 1}` -/

/-- Trajectory of the direct diagonal configuration `hybridOneOneDirect` in `G_{1, 1}`:
at `τ = 0` it equals `1`, and at `τ = 1` it equals `2`. -/
theorem hybridPathTrajectory_one_one_direct :
    hybridPathTrajectory (le_refl 1) hybridOneOneDirect 0 0 = 1 ∧
      hybridPathTrajectory (le_refl 1) hybridOneOneDirect (Fin.last 1) 0 = 2 := by
  refine ⟨by simp, ?_⟩
  rw [hybridPathTrajectory_last]
  have hmem : hybridPathYAxisHit (le_refl 1) (hybridOneOneDirect.paths 0) ∈
      hybridPolymerSlice (le_refl 1) hybridOneOneDirect := by
    rw [hybridPolymerSlice_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  rw [hybridPolymerSlice_one_one_direct, Finset.mem_singleton] at hmem
  exact hmem

/-- Trajectory of the two-step bent configuration `hybridOneOneBent` in `G_{1, 1}`:
at `τ = 0` it equals `1`, and at `τ = 1` it equals `1`. -/
theorem hybridPathTrajectory_one_one_bent :
    hybridPathTrajectory (le_refl 1) hybridOneOneBent 0 0 = 1 ∧
      hybridPathTrajectory (le_refl 1) hybridOneOneBent (Fin.last 1) 0 = 1 := by
  refine ⟨by simp, ?_⟩
  rw [hybridPathTrajectory_last]
  have hmem : hybridPathYAxisHit (le_refl 1) (hybridOneOneBent.paths 0) ∈
      hybridPolymerSlice (le_refl 1) hybridOneOneBent := by
    rw [hybridPolymerSlice_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  rw [hybridPolymerSlice_one_one_bent, Finset.mem_singleton] at hmem
  exact hmem

/-- Trajectory sets of `hybridOneOneDirect` at `τ = 0` and `τ = 1`. -/
theorem hybridTrajectorySet_one_one_direct :
    hybridTrajectorySet (le_refl 1) hybridOneOneDirect 0 = {1} ∧
      hybridTrajectorySet (le_refl 1) hybridOneOneDirect (Fin.last 1) = {2} := by
  refine ⟨by simp, ?_⟩
  rw [hybridTrajectorySet_last, hybridPolymerSlice_one_one_direct]

/-- Trajectory sets of `hybridOneOneBent` at `τ = 0` and `τ = 1`. -/
theorem hybridTrajectorySet_one_one_bent :
    hybridTrajectorySet (le_refl 1) hybridOneOneBent 0 = {1} ∧
      hybridTrajectorySet (le_refl 1) hybridOneOneBent (Fin.last 1) = {1} := by
  refine ⟨by simp, ?_⟩
  rw [hybridTrajectorySet_last, hybridPolymerSlice_one_one_bent]

end PaperLib.ProbabilityTheory
