module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBBF.Defs

/-!
# Strong Projection Graph, Connectivity, and BBF10 Lemma 3.9

Given a triple distance function `D : ι → ι → ι → ℝ` satisfying `Metric.IsStrongBBFDist ξ D`
(for instance `Metric.bbfModDist θ π` from BBF10 Theorem 3.1), this module defines the strong
projection graph `Metric.strongProjectionGraph D K` and open strong intervals
`Metric.strongInterval D K x z`, proves connectivity for `5 * ξ ≤ K`, and establishes the
graph-walk bottleneck property (Bestvina–Bromberg–Fujiwara 2015, Lemma 3.9).

## Main declarations

- `Metric.strongProjectionGraph`, `Metric.IsStrongBBFDist.strongProjectionGraph_adj_iff`,
  `Metric.strongProjectionGraph_mono`, `Metric.strongInterval`, `Metric.strongLt`.
- `Metric.IsStrongBBFDist.connected_strongProjectionGraph`: connectivity of
  `Metric.strongProjectionGraph D K` for `5 * ξ ≤ K` and `[Nonempty ι]`.
- `Metric.IsStrongBBFDist.exists_step_dist_le_two_of_walk_avoid`: BBF10 Lemma 3.9
  (every walk avoiding `y` between `a, b` with `ξ < D y a b` steps onto a vertex `v` at graph
  distance at most `2` from `y` right after a vertex `u` with `D y a u ≤ ξ`).
-/

@[expose] public section

open Set

namespace Metric

section StrongProjectionGraph

variable {ι : Type*}

/-- The strong projection graph `Metric.strongProjectionGraph D K` associated to a triple distance
function `D : ι → ι → ι → ℝ` and threshold `K`: distinct vertices `x ≠ z` are adjacent iff
`D y x z ≤ K` and `D y z x ≤ K` for all `y ∉ {x, z}`. -/
def strongProjectionGraph (D : ι → ι → ι → ℝ) (K : ℝ) : SimpleGraph ι where
  Adj x z := x ≠ z ∧ ∀ y : ι, y ≠ x → y ≠ z → D y x z ≤ K ∧ D y z x ≤ K
  symm := ⟨fun _ _ ⟨hxz, h⟩ ↦ ⟨hxz.symm, fun y hyz hyx ↦ (h y hyx hyz).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Metric.strongProjectionGraph`. -/
theorem strongProjectionGraph_def (D : ι → ι → ι → ℝ) (K : ℝ) :
    strongProjectionGraph D K =
      { Adj := fun x z ↦ x ≠ z ∧ ∀ y : ι, y ≠ x → y ≠ z → D y x z ≤ K ∧ D y z x ≤ K
        symm := ⟨fun _ _ ⟨hxz, h⟩ ↦ ⟨hxz.symm, fun y hyz hyx ↦ (h y hyx hyz).symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem strongProjectionGraph_adj_iff {D : ι → ι → ι → ℝ} {K : ℝ} {x z : ι} :
    (strongProjectionGraph D K).Adj x z ↔
      x ≠ z ∧ ∀ y : ι, y ≠ x → y ≠ z → D y x z ≤ K ∧ D y z x ≤ K := Iff.rfl

/-- Simplified adjacency characterization of `Metric.strongProjectionGraph D K` under
`Metric.IsStrongBBFDist ξ D`. -/
theorem IsStrongBBFDist.strongProjectionGraph_adj_iff {ξ : ℝ} {D : ι → ι → ι → ℝ}
    (hD : IsStrongBBFDist ξ D) {K : ℝ} {x z : ι} :
    (strongProjectionGraph D K).Adj x z ↔ x ≠ z ∧ ∀ y : ι, y ≠ x → y ≠ z → D y x z ≤ K := by
  simp only [Metric.strongProjectionGraph_adj_iff]
  refine ⟨fun ⟨hxz, h⟩ ↦ ⟨hxz, fun y hyx hyz ↦ (h y hyx hyz).1⟩,
    fun ⟨hxz, h⟩ ↦ ⟨hxz, fun y hyx hyz ↦ ⟨h y hyx hyz, hD.comm y z x ▸ h y hyx hyz⟩⟩⟩

/-- Monotonicity of `Metric.strongProjectionGraph` in the threshold `K₁ ≤ K₂`. -/
theorem strongProjectionGraph_mono {D : ι → ι → ι → ℝ} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    strongProjectionGraph D K₁ ≤ strongProjectionGraph D K₂ :=
  fun _ _ ⟨hne, h⟩ ↦ ⟨hne, fun y hyx hyz ↦
    ⟨(h y hyx hyz).1.trans hK, (h y hyx hyz).2.trans hK⟩⟩

/-- Open strong projection interval `{y | x ≠ z ∧ y ≠ x ∧ y ≠ z ∧ K < D y x z}`. -/
def strongInterval (D : ι → ι → ι → ℝ) (K : ℝ) (x z : ι) : Set ι :=
  {y : ι | x ≠ z ∧ y ≠ x ∧ y ≠ z ∧ K < D y x z}

/-- Definitional unfolding of `Metric.strongInterval`. -/
theorem strongInterval_def (D : ι → ι → ι → ℝ) (K : ℝ) (x z : ι) :
    strongInterval D K x z = {y : ι | x ≠ z ∧ y ≠ x ∧ y ≠ z ∧ K < D y x z} := rfl

@[simp, grind =] theorem mem_strongInterval_iff {D : ι → ι → ι → ℝ} {K : ℝ} {x y z : ι} :
    y ∈ strongInterval D K x z ↔ x ≠ z ∧ y ≠ x ∧ y ≠ z ∧ K < D y x z := Iff.rfl

/-- Strict strong-BBF interval order relative to basepoint `x`: `w` precedes `y` if `w ≠ y` and
`ξ < D w x y`. -/
def strongLt (D : ι → ι → ι → ℝ) (ξ : ℝ) (x w y : ι) : Prop :=
  w ≠ y ∧ ξ < D w x y

/-- Definitional unfolding of `Metric.strongLt`. -/
theorem strongLt_def (D : ι → ι → ι → ℝ) (ξ : ℝ) (x w y : ι) :
    strongLt D ξ x w y = (w ≠ y ∧ ξ < D w x y) := rfl

@[simp, grind =] theorem strongLt_iff {D : ι → ι → ι → ℝ} {ξ : ℝ} {x w y : ι} :
    strongLt D ξ x w y ↔ w ≠ y ∧ ξ < D w x y := Iff.rfl

section StrongOrderAndConnectivity

variable {ξ : ℝ} {D : ι → ι → ι → ℝ}

private lemma strongLt_props (hD : IsStrongBBFDist ξ D) {x z w y : ι}
    (hw : w ∈ strongInterval D (3 * ξ) x z) (hy : y ∈ strongInterval D (3 * ξ) x z)
    (hlt : strongLt D ξ x w y) :
    D y x w = 0 ∧ 2 * ξ < D y w z ∧ D w y z = 0 ∧ 2 * ξ < D w x y := by
  have hwy : w ≠ y := hlt.1
  have h1 : D y x w = 0 := by
    rw [hD.comm y x w]
    exact hD.eq_zero_of_gt hwy.symm hw.2.1 hy.2.1 (hD.comm w x y ▸ hlt.2)
  have h2 : 2 * ξ < D y w z := by
    have htri := hD.triangle hy.2.1.symm hwy hy.2.2.1.symm
    linarith [hy.2.2.2]
  have h3 : D w y z = 0 :=
    hD.eq_zero_of_gt hwy hy.2.2.1 hw.2.2.1 (by linarith [hD.xi_pos])
  have h4 : 2 * ξ < D w x y := by
    have htri := hD.triangle hw.2.1.symm hwy.symm hw.2.2.1.symm
    linarith [hw.2.2.2]
  exact ⟨h1, h2, h3, h4⟩

private lemma strongLt_total (hD : IsStrongBBFDist ξ D) {x z w y : ι}
    (hw : w ∈ strongInterval D (3 * ξ) x z) (hy : y ∈ strongInterval D (3 * ξ) x z)
    (hwy : w ≠ y) : strongLt D ξ x w y ∨ strongLt D ξ x y w := by
  by_cases h : ξ < D w x y
  · exact Or.inl ⟨hwy, h⟩
  · right
    have htri_w := hD.triangle hw.2.1.symm hwy.symm hw.2.2.1.symm
    have hwyz : ξ < D w y z := by linarith [hw.2.2.2, hD.xi_pos]
    have hywz : D y w z = 0 := by
      rw [hD.comm y w z]
      exact hD.comm y z w ▸ hD.eq_zero_of_gt hwy.symm hw.2.2.1 hy.2.2.1 hwyz
    have htri_y := hD.triangle hy.2.1.symm hwy hy.2.2.1.symm
    exact ⟨hwy.symm, by linarith [hy.2.2.2, hD.xi_pos]⟩

private lemma strongLt_asymm (hD : IsStrongBBFDist ξ D) {x z w y : ι}
    (hw : w ∈ strongInterval D (3 * ξ) x z) (hy : y ∈ strongInterval D (3 * ξ) x z)
    (hlt : strongLt D ξ x w y) : ¬ strongLt D ξ x y w := fun hlt' ↦ by
  linarith [(strongLt_props hD hw hy hlt).1, hlt'.2, hD.xi_pos]

private lemma strongLt_trans (hD : IsStrongBBFDist ξ D) {x z u v w : ι}
    (hu : u ∈ strongInterval D (3 * ξ) x z) (hv : v ∈ strongInterval D (3 * ξ) x z)
    (hw : w ∈ strongInterval D (3 * ξ) x z)
    (huv : strongLt D ξ x u v) (hvw : strongLt D ξ x v w) : strongLt D ξ x u w := by
  have huw : u ≠ w := by rintro rfl; exact strongLt_asymm hD hu hv huv hvw
  have hp_uv := strongLt_props hD hu hv huv
  have hp_vw := strongLt_props hD hv hw hvw
  have hv_uw : ξ < D v u w := by
    have htri := hD.triangle hv.2.1.symm huv.1 hvw.1.symm
    linarith [hp_uv.1, hp_vw.2.2.2, hD.xi_pos]
  have hu_vw : D u v w = 0 := hD.eq_zero_of_gt huv.1 hvw.1 huw hv_uw
  have htri_u := hD.triangle hu.2.1.symm huw.symm huv.1.symm
  rw [hD.comm u w v] at htri_u
  exact ⟨huw, by linarith [hp_uv.2.2.2, hD.xi_pos]⟩

private lemma exists_min_of_strictTotal_strong {α : Type*} {r : α → α → Prop} (S : Finset α)
    (hS : S.Nonempty)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (htotal : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a) :
    ∃ m ∈ S, ∀ a ∈ S, a ≠ m → r m a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert x T hxT ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hm_min⟩ := ih hT
        (fun a ha b hb c hc ↦ htrans a (Finset.mem_insert_of_mem ha)
          b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
        (fun a ha b hb ↦ htotal a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      have hxm : x ≠ m := fun h ↦ hxT (h ▸ hmT)
      rcases htotal x (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hmT) hxm with
        h | h
      · refine ⟨x, Finset.mem_insert_self _ _, fun a ha hax ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | haT
        · exact False.elim (hax rfl)
        · by_cases ham : a = m
          · exact ham ▸ h
          · exact htrans x (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hmT)
              a (Finset.mem_insert_of_mem haT) h (hm_min a haT ham)
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun a ha ham ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | haT
        · exact h
        · exact hm_min a haT ham
    · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
      exact ⟨x, Finset.mem_singleton_self x, fun a ha hax ↦
        False.elim (hax (Finset.mem_singleton.mp ha))⟩

private lemma exists_sorted_list_strong {α : Type*} {r : α → α → Prop} (S : Finset α)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (htotal : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a) :
    ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ S) ∧ l.Pairwise r := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero] at hn; subst hn
    exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
  | succ k ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmS, hm_min⟩ := exists_min_of_strictTotal_strong S hSne htrans htotal
    let S' := S.erase m
    have hcard : S'.card = k := by rw [Finset.card_erase_of_mem hmS, hn]; omega
    obtain ⟨l', hnd', hmem', hpw'⟩ := ih S'
      (fun a ha b hb c hc ↦ htrans a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
        c (Finset.mem_of_mem_erase hc))
      (fun a ha b hb ↦ htotal a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      hcard
    refine ⟨m :: l',
      List.nodup_cons.mpr ⟨fun hm ↦ (Finset.notMem_erase m S) ((hmem' m).mp hm), hnd'⟩,
      fun a ↦ ?_, List.pairwise_cons.mpr ⟨fun a ha ↦ ?_, hpw'⟩⟩
    · simp only [List.mem_cons, hmem', S', Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hmS) And.right,
        fun ha ↦ (eq_or_ne a m).imp id fun hne ↦ ⟨hne, ha⟩⟩
    · have haS' := (hmem' a).mp ha
      exact hm_min a (Finset.mem_of_mem_erase haS') (Finset.ne_of_mem_erase haS')

private lemma reachable_of_chain_adj_strong {V : Type*} {G : SimpleGraph V} {l : List V} {x z : V}
    (hhead : ∀ a, l.head? = some a → G.Adj x a)
    (hlast : ∀ b, l.getLast? = some b → G.Adj b z)
    (hempty : l = [] → G.Adj x z)
    (hchain : l.IsChain G.Adj) : G.Reachable x z := by
  induction l generalizing x with
  | nil => exact (hempty rfl).reachable
  | cons a t ih =>
    have hxa : G.Adj x a := hhead a rfl
    cases t with
    | nil => exact hxa.reachable.trans (hlast a rfl).reachable
    | cons b t' =>
      cases hchain with
      | cons_cons hab ht_chain =>
        exact hxa.reachable.trans (ih (fun c hc ↦ by
          simp only [List.head?, Option.some.injEq] at hc; exact hc ▸ hab)
          (fun c hc ↦ hlast c (by simpa using hc)) (fun h ↦ by simp at h) ht_chain)

/-- Connectivity of `Metric.strongProjectionGraph D K` for any strong BBF distance `D` with
parameter `ξ`, nonempty index type `ι`, and threshold `K ≥ 5 * ξ`. -/
theorem IsStrongBBFDist.connected_strongProjectionGraph (hD : IsStrongBBFDist ξ D) [Nonempty ι]
    {K : ℝ} (hK : 5 * ξ ≤ K) : (strongProjectionGraph D K).Connected := by
  classical
  refine ⟨fun x z ↦ ?_⟩
  by_cases hxz : x = z; · exact hxz ▸ SimpleGraph.Reachable.refl x
  have hfin : (strongInterval D (3 * ξ) x z).Finite :=
    (hD.finite_large hxz).subset fun y hy ↦ ⟨hy.2.1, hy.2.2.1, by linarith [hy.2.2.2, hD.xi_pos]⟩
  let F : Finset ι := hfin.toFinset
  have hmemF (y : ι) : y ∈ F ↔ y ∈ strongInterval D (3 * ξ) x z := by simp [F]
  obtain ⟨l, _, hmeml, hpw⟩ := exists_sorted_list_strong (r := strongLt D ξ x) F
    (fun a ha b hb c hc ↦ strongLt_trans hD ((hmemF a).mp ha) ((hmemF b).mp hb) ((hmemF c).mp hc))
    (fun a ha b hb ↦ strongLt_total hD ((hmemF a).mp ha) ((hmemF b).mp hb))
  have hmemlF (y : ι) : y ∈ l ↔ y ∈ strongInterval D (3 * ξ) x z := (hmeml y).trans (hmemF y)
  have hadj_x_head (a : ι) (ha : l.head? = some a) : (strongProjectionGraph D K).Adj x a := by
    have haF : a ∈ strongInterval D (3 * ξ) x z := (hmemlF a).mp (List.mem_of_head? ha)
    rw [hD.strongProjectionGraph_adj_iff]
    refine ⟨haF.2.1.symm, fun w hwx hwa ↦ ?_⟩
    by_contra! hgt
    have hgt5 : 5 * ξ < D w x a := hK.trans_lt hgt
    have ha_xw : D a x w = 0 := by
      rw [hD.comm a x w]
      exact hD.eq_zero_of_gt hwa.symm hwx haF.2.1 (hD.comm w x a ▸ (by linarith [hD.xi_pos]))
    have ha_wz : 2 * ξ < D a w z := by
      have htri := hD.triangle haF.2.1.symm hwa haF.2.2.1.symm; linarith [haF.2.2.2]
    have hwz : w ≠ z := by intro heq; subst heq; linarith [hD.self a w, hD.xi_pos]
    have hw_az : D w a z = 0 := hD.eq_zero_of_gt hwa haF.2.2.1 hwz (by linarith [hD.xi_pos])
    have hw_xz : 4 * ξ < D w x z := by
      have htri := hD.triangle hwx.symm hwz.symm hwa.symm
      rw [hD.comm w z a] at htri; linarith
    have hwF : w ∈ strongInterval D (3 * ξ) x z := ⟨hxz, hwx, hwz, by linarith [hD.xi_pos]⟩
    have hwl : w ∈ l := (hmemlF w).mpr hwF
    cases l with
    | nil => simp at ha
    | cons a' t =>
      simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
      rcases List.mem_cons.mp hwl with rfl | hwt
      · exact hwa rfl
      · exact strongLt_asymm hD hwF haF ⟨hwa, by linarith [hD.xi_pos]⟩
          ((List.pairwise_cons.mp hpw).1 w hwt)
  have hadj_last_z (b : ι) (hb : l.getLast? = some b) : (strongProjectionGraph D K).Adj b z := by
    have hbF : b ∈ strongInterval D (3 * ξ) x z := (hmemlF b).mp (List.mem_of_getLast? hb)
    rw [hD.strongProjectionGraph_adj_iff]
    refine ⟨hbF.2.2.1, fun w hwb hwz ↦ ?_⟩
    by_contra! hgt
    have hgt5 : 5 * ξ < D w b z := hK.trans_lt hgt
    have hb_wz : D b w z = 0 := hD.eq_zero_of_gt hwb.symm hwz hbF.2.2.1 (by linarith [hD.xi_pos])
    have hb_xw : 2 * ξ < D b x w := by
      have htri := hD.triangle hbF.2.1.symm hwb hbF.2.2.1.symm; linarith [hbF.2.2.2]
    have hwx : w ≠ x := by intro heq; subst heq; linarith [hD.self b w, hD.xi_pos]
    have hw_xb : D w x b = 0 := by
      rw [hD.comm w x b]
      exact hD.eq_zero_of_gt hwb hbF.2.1 hwx (hD.comm b x w ▸ (by linarith [hD.xi_pos]))
    have hw_xz : 4 * ξ < D w x z := by
      have htri := hD.triangle hwb.symm hwx.symm hwz.symm
      rw [hD.comm w b x] at htri; linarith
    have hwF : w ∈ strongInterval D (3 * ξ) x z := ⟨hxz, hwx, hwz, by linarith [hD.xi_pos]⟩
    have hwl : w ∈ l := (hmemlF w).mpr hwF
    have hbw : strongLt D ξ x b w := ⟨hwb.symm, by linarith [hD.xi_pos]⟩
    have hwb_lt : strongLt D ξ x w b := by
      obtain ⟨init, rfl⟩ : ∃ init, l = init ++ [b] := by
        cases hrev : l.reverse with
        | nil => simp [List.reverse_eq_nil_iff.mp hrev] at hb
        | cons b' t =>
          have hlast : l.getLast? = some b' := by rw [← List.head?_reverse, hrev]; rfl
          rw [hb, Option.some.injEq] at hlast; subst hlast
          refine ⟨t.reverse, ?_⟩
          rw [← List.reverse_reverse l, hrev, List.reverse_cons]
      have hpw_app := List.pairwise_append.mp hpw
      rcases List.mem_append.mp hwl with hw_init | hw_sing
      · exact hpw_app.2.2 w hw_init b (List.mem_singleton_self b)
      · exact False.elim (hwb (List.mem_singleton.mp hw_sing))
    exact strongLt_asymm hD hwF hbF hwb_lt hbw
  have hempty (hl : l = []) : (strongProjectionGraph D K).Adj x z := by
    rw [hD.strongProjectionGraph_adj_iff]
    refine ⟨hxz, fun w hwx hwz ↦ ?_⟩
    by_contra! hgt
    have hwl := (hmemlF w).mpr ⟨hxz, hwx, hwz, by linarith [hD.xi_pos]⟩
    rw [hl] at hwl; simp at hwl
  have hchain : l.IsChain (strongProjectionGraph D K).Adj := by
    have hconsec : ∀ i (hi : i + 1 < l.length),
        (strongProjectionGraph D K).Adj (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi) := by
      intro i hi
      let a := l[i]'(Nat.lt_of_succ_lt hi)
      let b := l[i + 1]'hi
      have haF : a ∈ strongInterval D (3 * ξ) x z := (hmemlF a).mp (List.getElem_mem _)
      have hbF : b ∈ strongInterval D (3 * ξ) x z := (hmemlF b).mp (List.getElem_mem _)
      have hab_lt : strongLt D ξ x a b :=
        List.pairwise_iff_getElem.mp hpw i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
      have hp_ab := strongLt_props hD haF hbF hab_lt
      rw [hD.strongProjectionGraph_adj_iff]
      refine ⟨hab_lt.1, fun w hwa hwb ↦ ?_⟩
      by_contra! hgt
      have hgt5 : 5 * ξ < D w a b := hK.trans_lt hgt
      have ha_wb : D a w b = 0 :=
        hD.eq_zero_of_gt hwa.symm hwb hab_lt.1 (by linarith [hD.xi_pos])
      have ha_xw : ξ < D a x w := by
        have htri := hD.triangle haF.2.1.symm hwa hab_lt.1.symm; linarith [hp_ab.2.2.2]
      have hwx : w ≠ x := by intro heq; subst heq; linarith [hD.self a w, hD.xi_pos]
      have hw_xa : D w x a = 0 := by
        rw [hD.comm w x a]
        exact hD.eq_zero_of_gt hwa haF.2.1 hwx (hD.comm a x w ▸ ha_xw)
      have hb_aw : D b a w = 0 := by
        rw [hD.comm b a w]
        exact hD.eq_zero_of_gt hwb.symm hwa hab_lt.1.symm
          (hD.comm w a b ▸ (by linarith [hD.xi_pos]))
      have hb_wz : ξ < D b w z := by
        have htri := hD.triangle hab_lt.1 hwb hbF.2.2.1.symm; linarith [hp_ab.2.1]
      have hwz : w ≠ z := by intro heq; subst heq; linarith [hD.self b w, hD.xi_pos]
      have hw_bz : D w b z = 0 := hD.eq_zero_of_gt hwb hbF.2.2.1 hwz hb_wz
      have hw_xb : 4 * ξ < D w x b := by
        have htri := hD.triangle hwa.symm hwx.symm hwb.symm
        rw [hD.comm w a x] at htri; linarith [hD.xi_pos]
      have hw_xz : 3 * ξ < D w x z := by
        have htri := hD.triangle hwx.symm hwz.symm hwb.symm
        rw [hD.comm w z b] at htri; linarith [hD.xi_pos]
      have hwF : w ∈ strongInterval D (3 * ξ) x z := ⟨hxz, hwx, hwz, hw_xz⟩
      have hwl : w ∈ l := (hmemlF w).mpr hwF
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hwl
      have haw : strongLt D ξ x a w := ⟨hwa.symm, ha_xw⟩
      have hwb_lt : strongLt D ξ x w b := ⟨hwb, by linarith [hD.xi_pos]⟩
      have hlt_ij : i < j := by
        by_contra! hji
        rcases eq_or_lt_of_le hji with rfl | hlt
        · exact hwa hj_eq.symm
        · have hwa_lt : strongLt D ξ x w a := by
            rw [← hj_eq]
            exact List.pairwise_iff_getElem.mp hpw j i hj_lt (Nat.lt_of_succ_lt hi) hlt
          exact strongLt_asymm hD hwF haF hwa_lt haw
      have hlt_ji1 : j < i + 1 := by
        by_contra! hi1j
        rcases eq_or_lt_of_le hi1j with rfl | hlt
        · exact hwb hj_eq.symm
        · have hbw_lt : strongLt D ξ x b w := by
            rw [← hj_eq]
            exact List.pairwise_iff_getElem.mp hpw (i + 1) j hi hj_lt hlt
          exact strongLt_asymm hD hbF hwF hbw_lt hwb_lt
      omega
    exact List.isChain_iff_getElem.mpr hconsec
  exact reachable_of_chain_adj_strong hadj_x_head hadj_last_z hempty hchain

/-- **BBF10 Lemma 3.9 (Graph-Walk Bottleneck)**: in `Metric.strongProjectionGraph D K` with
`IsStrongBBFDist ξ D` and `5 * ξ ≤ K`, let `y ∉ {a, b}` satisfy `ξ < D y a b`, and let `w` be
any walk from `a` to `b` avoiding `y`. Then there is a step index `r` (`1 ≤ r ≤ w.length`)
whose preceding vertex `u = w.getVert (r - 1)` satisfies `D y a u ≤ ξ`, whose current vertex
`v = w.getVert r` satisfies `ξ < D y a v`, and either `Adj v y` or there exists `h` with
`Adj u h ∧ Adj v h ∧ Adj h y ∧ D h u y ≤ ξ`. -/
theorem IsStrongBBFDist.exists_step_dist_le_two_of_walk_avoid (hD : IsStrongBBFDist ξ D)
    {K : ℝ} (hK : 5 * ξ ≤ K) {a b y : ι} (hgt : ξ < D y a b)
    (w : (strongProjectionGraph D K).Walk a b) (havoid : y ∉ w.support) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ w.length ∧
      D y a (w.getVert (r - 1)) ≤ ξ ∧ ξ < D y a (w.getVert r) ∧
      ((strongProjectionGraph D K).Adj (w.getVert r) y ∨
        ∃ h : ι, (strongProjectionGraph D K).Adj (w.getVert (r - 1)) h ∧
          (strongProjectionGraph D K).Adj (w.getVert r) h ∧
          (strongProjectionGraph D K).Adj h y ∧ D h (w.getVert (r - 1)) y ≤ ξ) := by
  classical
  have hya : y ≠ a := fun h ↦ havoid (h ▸ SimpleGraph.Walk.start_mem_support w)
  have hξ : 0 < ξ := hD.xi_pos
  let S : Finset ℕ := (Finset.range (w.length + 1)).filter fun i ↦ ξ < D y a (w.getVert i)
  have hSne : S.Nonempty := ⟨w.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by rwa [SimpleGraph.Walk.getVert_length]⟩⟩
  let r : ℕ := S.min' hSne
  have hrS : r ∈ S := Finset.min'_mem S hSne
  have hr_le : r ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hrS).1)
  have hr_gt : ξ < D y a (w.getVert r) := (Finset.mem_filter.mp hrS).2
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, SimpleGraph.Walk.getVert_zero, hD.self] at hr_gt
    linarith
  have hr_prev_le : D y a (w.getVert (r - 1)) ≤ ξ := by
    by_contra! hgt_prev
    have hmem : r - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hgt_prev⟩
    have hle := Finset.min'_le S (r - 1) hmem
    omega
  set u := w.getVert (r - 1)
  set v := w.getVert r
  have hadj_uv : (strongProjectionGraph D K).Adj u v := by
    have h := w.adj_getVert_succ (i := r - 1) (by omega)
    rwa [Nat.sub_add_cancel hr_pos] at h
  have huv : u ≠ v := hadj_uv.1
  have huy : u ≠ y := fun h ↦ havoid (h ▸ w.getVert_mem_support (r - 1))
  have hvy : v ≠ y := fun h ↦ havoid (h ▸ w.getVert_mem_support r)
  let F : Set ι := {h : ι | h ≠ v ∧ h ≠ y ∧ K < D h v y}
  have hF_prop : ∀ h ∈ F, h ≠ u ∧ D h u y ≤ ξ := by
    intro h ⟨hhv, hhy, hgt_h⟩
    have hhu : h ≠ u := by
      intro heq; rw [heq] at hhv hhy hgt_h
      have heq_ya := hD.strong_behrstock huy.symm huv hvy.symm
        (hD.comm u y v ▸ (by linarith)) hya.symm
      rw [hD.comm y u a, hD.comm y v a] at heq_ya
      linarith
    refine ⟨hhu, ?_⟩
    by_contra! hgt_hu
    have h1 : D y a u = D y a h := by
      rw [hD.comm y a u, hD.comm y a h]
      exact (hD.strong_behrstock hhy.symm hhu huy.symm (hD.comm h y u ▸ hgt_hu) hya.symm).symm
    have h2 : D y a h = D y a v := by
      rw [hD.comm y a h, hD.comm y a v]
      exact hD.strong_behrstock hhy.symm hhv hvy.symm (hD.comm h y v ▸ (by linarith)) hya.symm
    linarith
  have hF_sub : F.Subsingleton := by
    intro h₁ hh₁ h₂ hh₂
    by_contra hne
    have hcases : 3 * ξ < D h₁ y h₂ ∨ 3 * ξ < D h₂ y h₁ := by
      by_cases h1 : 3 * ξ < D h₁ y h₂
      · exact Or.inl h1
      · right
        push Not at h1
        have htri := hD.triangle hh₁.2.1.symm (Ne.symm hne) hh₁.1.symm
        have hgt_12v : ξ < D h₁ h₂ v := by
          have hcomm := hD.comm h₁ v y
          linarith [hh₁.2.2]
        have heq := hD.strong_behrstock (Ne.symm hne) hh₁.1 hh₂.1 hgt_12v hh₂.2.1.symm
        rw [hD.comm h₂ h₁ y] at heq
        have hcomm2 := hD.comm h₂ v y
        linarith [hh₂.2.2]
    suffices hcontra : ∀ x₁ x₂ : ι, x₁ ∈ F → x₂ ∈ F → x₁ ≠ x₂ → 3 * ξ < D x₁ y x₂ → False by
      rcases hcases with h1 | h2
      · exact hcontra h₁ h₂ hh₁ hh₂ hne h1
      · exact hcontra h₂ h₁ hh₂ hh₁ (Ne.symm hne) h2
    intro x₁ x₂ hx₁ hx₂ h12 hgt3
    have hpx₁ := hF_prop x₁ hx₁
    have hpx₂ := hF_prop x₂ hx₂
    have heq1 : D x₂ x₁ v = D x₂ y v :=
      hD.strong_behrstock h12.symm hx₁.2.1 hx₂.2.1
        (hD.comm x₁ x₂ y ▸ (by linarith)) hx₂.1.symm
    have htri := hD.triangle hx₁.2.1.symm hpx₁.1.symm h12.symm
    have hgt_u2 : ξ < D x₁ u x₂ := by
      rw [hD.comm x₁ y u] at htri; linarith [hpx₁.2]
    have heq2 : D x₂ u v = D x₂ x₁ v :=
      (hD.strong_behrstock h12.symm hpx₁.1 hpx₂.1 (hD.comm x₁ u x₂ ▸ hgt_u2) hx₂.1.symm).symm
    have hadj_bd : D x₂ u v ≤ K :=
      ((hD.strongProjectionGraph_adj_iff.mp hadj_uv).2 x₂ hpx₂.1 hx₂.1)
    have hcomm := hD.comm x₂ v y
    linarith [hx₂.2.2]
  refine ⟨r, hr_pos, hr_le, hr_prev_le, hr_gt, ?_⟩
  by_cases hFe : F = ∅
  · left
    rw [hD.strongProjectionGraph_adj_iff]
    refine ⟨hvy, fun h hhv hhy ↦ ?_⟩
    by_contra! hgt_h
    have : h ∈ F := ⟨hhv, hhy, hgt_h⟩
    rw [hFe] at this; exact this
  · right
    obtain ⟨h, hhF⟩ := Set.nonempty_iff_ne_empty.mpr hFe
    have hph := hF_prop h hhF
    have hadj_vh : (strongProjectionGraph D K).Adj v h := by
      rw [hD.strongProjectionGraph_adj_iff]
      refine ⟨hhF.1.symm, fun z hzv hzh ↦ ?_⟩
      by_contra! hgt_z
      by_cases hzy : z = y
      · have hgt_y : K < D y v h := hzy ▸ hgt_z
        have hzero : D h v y = 0 := by
          rw [hD.comm h v y]
          exact hD.eq_zero_of_gt hhF.2.1 hvy.symm hhF.1 (hD.comm y h v ▸ (by linarith))
        linarith [hhF.2.2]
      · have heq1 : D h z y = D h v y :=
          hD.strong_behrstock hzh.symm hzv hhF.1
            (hD.comm z h v ▸ (by linarith)) hhF.2.1.symm
        have heq2 : D z v y = D z v h := by
          rw [hD.comm z v y, hD.comm z v h]
          exact (hD.strong_behrstock hzh hhF.2.1 hzy (by linarith [hhF.2.2]) hzv.symm).symm
        have hzF : z ∈ F := ⟨hzv, hzy, by linarith⟩
        exact hzh (hF_sub hzF hhF)
    have hadj_uh : (strongProjectionGraph D K).Adj u h := by
      rw [hD.strongProjectionGraph_adj_iff]
      refine ⟨hph.1.symm, fun z hzu hzh ↦ ?_⟩
      by_contra! hgt_z
      by_cases hzv : z = v
      · have hgt_v : K < D v u h := hzv ▸ hgt_z
        have h_huv : 3 * ξ < D h u v := by
          have htri := hD.triangle hhF.1.symm hph.1.symm hhF.2.1.symm
          rw [hD.comm h v u] at htri; linarith [hhF.2.2, hph.2]
        have hzero : D v u h = 0 := by
          rw [hD.comm v u h]
          exact hD.eq_zero_of_gt hhF.1.symm hph.1 huv.symm
            (hD.comm h u v ▸ (by linarith : ξ < D h u v))
        linarith
      · have h_huv : 3 * ξ < D h u v := by
          have htri := hD.triangle hhF.1.symm hph.1.symm hhF.2.1.symm
          rw [hD.comm h v u] at htri; linarith [hhF.2.2, hph.2]
        have h_hzv : D h z v = D h u v :=
          hD.strong_behrstock hzh.symm hzu hph.1 (hD.comm z h u ▸ (by linarith)) hhF.1.symm
        have h_zuv : D z u v = D z u h := by
          rw [hD.comm z u v, hD.comm z u h]
          exact (hD.strong_behrstock hzh hhF.1 hzv (by linarith) hzu.symm).symm
        have h_adj_bd : D z u v ≤ K := (hD.strongProjectionGraph_adj_iff.mp hadj_uv).2 z hzu hzv
        linarith
    have hadj_hy : (strongProjectionGraph D K).Adj h y := by
      rw [hD.strongProjectionGraph_adj_iff]
      refine ⟨hhF.2.1, fun z hzh hzy ↦ ?_⟩
      by_contra! hgt_z
      by_cases hzv : z = v
      · have hgt_v : K < D v h y := hzv ▸ hgt_z
        have hzero : D h v y = 0 :=
          hD.eq_zero_of_gt hhF.1 hvy hhF.2.1 (by linarith)
        linarith [hhF.2.2]
      · have heq1 : D h v z = D h v y := by
          rw [hD.comm h v z, hD.comm h v y]
          exact hD.strong_behrstock hzh.symm hzy hhF.2.1 (by linarith) hhF.1.symm
        have heq2 : D z v y = D z h y :=
          (hD.strong_behrstock hzh hhF.1 hzv
            (hD.comm h z v ▸ (by linarith [hhF.2.2])) hzy.symm).symm
        have hzF : z ∈ F := ⟨hzv, hzy, by linarith⟩
        exact hzh (hF_sub hzF hhF)
    exact ⟨h, hadj_uh, hadj_vh, hadj_hy, hph.2⟩

end StrongOrderAndConnectivity

end StrongProjectionGraph

end Metric
