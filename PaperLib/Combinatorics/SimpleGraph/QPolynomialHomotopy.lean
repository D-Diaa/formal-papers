module

public import PaperLib.Combinatorics.SimpleGraph.LewisHomotopy
public import PaperLib.Combinatorics.SimpleGraph.QPolynomialGirth

import PaperLib.Combinatorics.SimpleGraph.LeonardRecurrence
import Mathlib.Tactic.Linarith

/-!
# Lewis's Homotopy Theorem for $Q$-Polynomial Distance-Regular Graphs

Under standard Lean axioms, this module completes the proof of Lewis's homotopy theorem for finite
$Q$-polynomial distance-regular graphs (Lewis 2000, *Discrete Math.* **223**(1–3), 189–206,
Corollary 30 and Theorem 37), building on Terwilliger's balanced-set identity
(`PaperLib.Combinatorics.SimpleGraph.BalancedSet`) and the girth/peak/plateau dichotomies
(`PaperLib.Combinatorics.SimpleGraph.QPolynomialGirth`):
1. Conjugation and basepoint invariance of `SimpleGraph.lewisSubgroup`
   (`SimpleGraph.lewisSubgroup_conj_mem_iff`,
   `SimpleGraph.lewisSubgroup_le_of_forall_closed_walk`).
2. Height descent (`SimpleGraph.IsQSequence.mem_lewisSubgroup_six_of_forall_dist_lt`): every closed
   walk whose vertices stay at distance strictly less than `d` from its basepoint belongs to
   `G.lewisSubgroup y 6`.
3. The $2d$ and $2d + 1$ palindromic cutoffs (`lewisSubgroup_two_mul_diam_*` and
   `lewisSubgroup_two_mul_diam_add_one_*` on `PaperLib.SimpleGraph.IsQSequence`).
4. The full theorem
   (`SimpleGraph.IsDistanceRegular.lewis_homotopy_qPolynomial_of_isDistanceRegular`):
   for every finite $Q$-polynomial distance-regular graph `G` with `d ≥ 3` and `k ≥ 3`,
   `G.lewisSubgroup x 6 ≠ ⊥`, and if `G.lewisSubgroup x 6 ≠ ⊤` then `G` is a Lewis pseudoquotient
   with covering diameter `D ∈ {2 * d, 2 * d + 1}` satisfying
   `G.lewisSubgroup x 6 = G.lewisSubgroup x (D - 1) ≠ G.lewisSubgroup x D = ⊤`.

## Main declarations

- `SimpleGraph.lewisSubgroup_conj_mem_iff`
- `SimpleGraph.lewisSubgroup_le_of_forall_closed_walk`
- `SimpleGraph.IsQSequence.mem_lewisSubgroup_six_of_forall_dist_lt`
- `SimpleGraph.IsQSequence.lewisSubgroup_two_mul_diam_eq_lewisSubgroup_six_of_not_leonard`
- `SimpleGraph.IsQSequence.lewisSubgroup_two_mul_diam_add_one_eq_two_mul_diam_of_not_leonard`
- `SimpleGraph.IsDistanceRegular.lewis_homotopy_qPolynomial_of_isDistanceRegular`
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Conjugation Invariance and Generation Helpers for `lewisSubgroup` -/

section ConjugationAndGeneration

private lemma relHomotopic_insert_walk {V : Type*} {G : SimpleGraph V}
    {C : ∀ {v : V}, G.Walk v v → Prop} {a b c y : V} (p : G.Walk a b) (r : G.Walk y b)
    (q : G.Walk b c) :
    (p.append q).RelHomotopic C ((p.append r.reverse).append (r.append q)) := by
  have h := ((Walk.RelHomotopic.reverse_append_self (C := C) r).symm.append_right q).append_left p
  have hr : p.append (Walk.nil.append q) = p.append q := by simp only [Walk.nil_append]
  have hs :
      p.append ((r.reverse.append r).append q) = (p.append r.reverse).append (r.append q) := by
    simp only [← Walk.append_assoc]
  rwa [hr, hs] at h

private lemma relFundamentalGroup_mul_eq_comp {V : Type*} {G : SimpleGraph V} {x : V}
    (a b : RelFundamentalGroup G (fun _ ↦ False) x) :
    a * b = a.comp b := by
  rw [← a.mk_reducedWalk, ← b.mk_reducedWalk, relFundamentalGroup_mul_mk,
    ← RelHomotopyClass.comp_mk]

private noncomputable def conjHom {V : Type*} {G : SimpleGraph V} {x y : V} (r : G.Walk x y) :
    RelFundamentalGroup G (fun _ ↦ False) y →* RelFundamentalGroup G (fun _ ↦ False) x where
  toFun u :=
    ((RelHomotopyClass.mk (C := fun _ ↦ False) r).comp u).comp
      (RelHomotopyClass.mk (C := fun _ ↦ False) r).inv
  map_one' := by
    rw [relFundamentalGroup_one, ← RelHomotopyClass.id_def, RelHomotopyClass.comp_id,
      RelHomotopyClass.comp_inv, RelHomotopyClass.id_def, ← relFundamentalGroup_one]
  map_mul' a b := by
    rw [relFundamentalGroup_mul_eq_comp, relFundamentalGroup_mul_eq_comp]
    let γ : RelHomotopyClass G (fun _ ↦ False) x y := RelHomotopyClass.mk r
    change (γ.comp (a.comp b)).comp γ.inv =
      ((γ.comp a).comp γ.inv).comp ((γ.comp b).comp γ.inv)
    simp only [RelHomotopyClass.comp_assoc]
    rw [← RelHomotopyClass.comp_assoc γ.inv γ _, RelHomotopyClass.inv_comp,
      RelHomotopyClass.id_comp]

private lemma conjHom_mk {V : Type*} {G : SimpleGraph V} {x y : V} (r : G.Walk x y)
    (w : G.Walk y y) :
    conjHom r (RelHomotopyClass.mk (C := fun _ ↦ False) w) =
      RelHomotopyClass.mk (C := fun _ ↦ False) (r.append (w.append r.reverse)) := by
  dsimp only [conjHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [RelHomotopyClass.inv_mk, RelHomotopyClass.comp_mk, RelHomotopyClass.comp_mk,
    ← Walk.append_assoc]

private lemma conjHom_reverse_conjHom {V : Type*} {G : SimpleGraph V} {x y : V} (r : G.Walk x y)
    (u : RelFundamentalGroup G (fun _ ↦ False) y) :
    conjHom r.reverse (conjHom r u) = u := by
  dsimp only [conjHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← RelHomotopyClass.inv_mk r, RelHomotopyClass.inv_inv]
  let γ : RelHomotopyClass G (fun _ ↦ False) x y := RelHomotopyClass.mk r
  change (γ.inv.comp ((γ.comp u).comp γ.inv)).comp γ = u
  simp only [RelHomotopyClass.comp_assoc]
  rw [RelHomotopyClass.inv_comp, RelHomotopyClass.comp_id,
    ← RelHomotopyClass.comp_assoc, RelHomotopyClass.inv_comp, RelHomotopyClass.id_comp]

private lemma essentialLength_conjHom {V : Type*} {G : SimpleGraph V} {x y : V}
    (r : G.Walk x y) (u : RelFundamentalGroup G (fun _ ↦ False) y) :
    (conjHom r u).essentialLength = u.essentialLength := by
  let rw := u.reducedWalk
  have hrw := u.isReduced_reducedWalk
  let s := rw.cyclicallyReducedStem hrw
  let q := rw.cyclicallyReducedCore hrw
  have hq := rw.cyclicallyReducedCore_isCyclicallyReduced hrw
  have hu : u = RelHomotopyClass.mk (C := fun _ ↦ False) (s.append (q.append s.reverse)) := by
    change u = RelHomotopyClass.mk (C := fun _ ↦ False)
      ((u.reducedWalk.cyclicallyReducedStem hrw).append
        ((u.reducedWalk.cyclicallyReducedCore hrw).append
          (u.reducedWalk.cyclicallyReducedStem hrw).reverse))
    rw [← Walk.eq_cyclicallyReduced_decomp hrw, u.mk_reducedWalk]
  rw [hu, conjHom_mk]
  have hcon : r.append ((s.append (q.append s.reverse)).append r.reverse) =
      (r.append s).append (q.append (r.append s).reverse) := by
    simp only [Walk.reverse_append, ← Walk.append_assoc]
  rw [hcon, RelFundamentalGroup.essentialLength_mk_conj_of_isCyclicallyReduced (r.append s) hq,
    RelFundamentalGroup.essentialLength_mk_conj_of_isCyclicallyReduced s hq]

private lemma mem_lewisSubgroup_conjHom {V : Type*} {G : SimpleGraph V} {x y : V}
    (r : G.Walk x y) {u : RelFundamentalGroup G (fun _ ↦ False) y} {i : ℕ}
    (hu : u ∈ G.lewisSubgroup y i) : conjHom r u ∈ G.lewisSubgroup x i := by
  rw [lewisSubgroup_def] at hu ⊢
  induction hu using Subgroup.closure_induction with
  | mem z hz =>
    refine Subgroup.subset_closure ?_
    change (conjHom r z).essentialLength ≤ i
    rw [essentialLength_conjHom]
    exact hz
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul z₁ z₂ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
  | inv z _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih

/-- Conjugation along a walk `r : G.Walk x y` preserves membership in `SimpleGraph.lewisSubgroup`.
-/
theorem lewisSubgroup_conj_mem_iff {V : Type*} {G : SimpleGraph V} {x y : V} (r : G.Walk x y)
    (w : G.Walk y y) (i : ℕ) :
    (RelHomotopyClass.mk (C := fun _ ↦ False) (r.append (w.append r.reverse)) :
        RelFundamentalGroup G (fun _ ↦ False) x) ∈ G.lewisSubgroup x i ↔
      (RelHomotopyClass.mk (C := fun _ ↦ False) w :
        RelFundamentalGroup G (fun _ ↦ False) y) ∈ G.lewisSubgroup y i := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := mem_lewisSubgroup_conjHom r.reverse h
    rwa [← conjHom_mk r w, conjHom_reverse_conjHom] at h'
  · rw [← conjHom_mk r w]
    exact mem_lewisSubgroup_conjHom r h

/-- If every closed walk of length at most `i` at every vertex represents an element of
`G.lewisSubgroup y j`, then `G.lewisSubgroup x i ≤ G.lewisSubgroup x j`. -/
theorem lewisSubgroup_le_of_forall_closed_walk {V : Type*} {G : SimpleGraph V} (x : V) {i j : ℕ}
    (h : ∀ (y : V) (w : G.Walk y y), w.length ≤ i →
      (RelHomotopyClass.mk (C := fun _ ↦ False) w :
        RelFundamentalGroup G (fun _ ↦ False) y) ∈ G.lewisSubgroup y j) :
    G.lewisSubgroup x i ≤ G.lewisSubgroup x j := by
  rw [lewisSubgroup_eq_normalClosure_cycles]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨y, r, c, _, hlen, rfl⟩
  rw [SetLike.mem_coe, lewisSubgroup_conj_mem_iff]
  exact h y c hlen

private lemma mem_lewisSubgroup_of_relHomotopic_aux {V : Type*} {G : SimpleGraph V} (y : V)
    (m : ℕ) : ∀ {u v : V} {w₁ w₂ : G.Walk u v},
      w₁.RelHomotopic (fun c ↦ c.length ≤ m) w₂ →
      ∀ (p : G.Walk y u) (q : G.Walk v y),
        (RelHomotopyClass.mk (C := fun _ ↦ False) (p.append (w₁.append q)) :
          RelFundamentalGroup G (fun _ ↦ False) y) *
          (RelHomotopyClass.mk (C := fun _ ↦ False) (p.append (w₂.append q)))⁻¹ ∈
          G.lewisSubgroup y m := by
  intro u v w₁ w₂ h p q
  induction h generalizing p q with
  | refl _ => rw [mul_inv_cancel]; exact Subgroup.one_mem _
  | symm _ ih =>
    have hinv := Subgroup.inv_mem _ (ih p q)
    simpa only [mul_inv_rev, inv_inv] using hinv
  | trans _ _ ih₁ ih₂ =>
    have hmul := Subgroup.mul_mem _ (ih₁ p q) (ih₂ p q)
    rwa [mul_assoc, inv_mul_cancel_left] at hmul
  | cancel_backtrack a hadj b =>
    have hhom : (p.append ((a.append (.cons hadj (.cons hadj.symm b))).append q)).RelHomotopic
        (fun _ ↦ False) (p.append ((a.append b).append q)) := by
      have h1 := Walk.RelHomotopic.cancel_backtrack (C := fun _ ↦ False)
        (p.append a) hadj (b.append q)
      have hl : p.append ((a.append (.cons hadj (.cons hadj.symm b))).append q) =
          (p.append a).append (.cons hadj (.cons hadj.symm (b.append q))) := by
        simp only [← Walk.append_assoc, Walk.cons_append]
      have hr : p.append ((a.append b).append q) = (p.append a).append (b.append q) := by
        simp only [← Walk.append_assoc]
      rw [hl, hr]
      exact h1
    rw [RelHomotopyClass.mk_eq_mk_iff.mpr hhom, mul_inv_cancel]
    exact Subgroup.one_mem _
  | @cell z a c hc b =>
    have hprod : (RelHomotopyClass.mk (C := fun _ ↦ False)
          (p.append ((a.append (c.append b)).append q)) :
          RelFundamentalGroup G (fun _ ↦ False) y) *
          (RelHomotopyClass.mk (C := fun _ ↦ False) (p.append ((a.append b).append q)))⁻¹ =
        RelHomotopyClass.mk (C := fun _ ↦ False)
          ((p.append a).append (c.append (p.append a).reverse)) := by
      rw [relFundamentalGroup_inv_mk, relFundamentalGroup_mul_mk, RelHomotopyClass.mk_eq_mk_iff]
      have hre : (p.append ((a.append (c.append b)).append q)).append
          (p.append ((a.append b).append q)).reverse =
          ((p.append a).append c).append
            (((b.append q).append (b.append q).reverse).append (p.append a).reverse) := by
        simp only [Walk.reverse_append, ← Walk.append_assoc]
      rw [hre]
      have hcan := ((Walk.RelHomotopic.self_append_reverse (C := fun _ ↦ False)
        (b.append q)).append_right (p.append a).reverse).append_left ((p.append a).append c)
      refine hcan.trans ?_
      simp only [Walk.nil_append, ← Walk.append_assoc]
      exact .refl _
    rw [hprod, lewisSubgroup_conj_mem_iff]
    refine Subgroup.subset_closure ?_
    change RelFundamentalGroup.essentialLength
      (RelHomotopyClass.mk (C := fun _ ↦ False) c) ≤ m
    exact (RelFundamentalGroup.essentialLength_mk_le c).trans hc

private lemma mem_lewisSubgroup_of_relHomotopic_length_le {V : Type*} {G : SimpleGraph V}
    {y : V} {m : ℕ} {w₁ w₂ : G.Walk y y} (h : w₁.RelHomotopic (fun c ↦ c.length ≤ m) w₂)
    (hw₂ : (RelHomotopyClass.mk (C := fun _ ↦ False) w₂ :
      RelFundamentalGroup G (fun _ ↦ False) y) ∈ G.lewisSubgroup y m) :
    (RelHomotopyClass.mk (C := fun _ ↦ False) w₁ :
      RelFundamentalGroup G (fun _ ↦ False) y) ∈ G.lewisSubgroup y m := by
  have h1 := mem_lewisSubgroup_of_relHomotopic_aux y m h .nil .nil
  simp only [Walk.nil_append, Walk.append_nil] at h1
  have h2 := Subgroup.mul_mem _ h1 hw₂
  rwa [inv_mul_cancel_right] at h2

private lemma relHomotopic_of_append_reverse_cell {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {u v : V} (p q : G.Walk u v) (hlen : (p.append q.reverse).length ≤ m) :
    p.RelHomotopic (fun c ↦ c.length ≤ m) q := by
  have h1 : p.RelHomotopic (fun c ↦ c.length ≤ m) ((p.append q.reverse).append q) := by
    have h0 :=
      (Walk.RelHomotopic.reverse_append_self (C := fun c ↦ c.length ≤ m) q).symm.append_left p
    rwa [Walk.append_nil, Walk.append_assoc] at h0
  have h2 : ((p.append q.reverse).append q).RelHomotopic (fun c ↦ c.length ≤ m) q := by
    simpa using Walk.RelHomotopic.cell (C := fun c ↦ c.length ≤ m) .nil hlen q
  exact h1.trans h2

end ConjugationAndGeneration

/-! ### 2. Base Height (`M ≤ 1`) and Height Descent (`M < d`) -/

section HeightDescent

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

private lemma not_extend_two_mul_and_add_one_aux {d : ℕ} (hd : 3 ≤ d)
    {θ : Fin (d + 1) → ℝ} (hinj : Function.Injective θ) {lam : ℝ} :
    ¬ (SatisfiesLeonardRecurrence (2 * d) (extendQSequence d (2 * d) (Or.inl rfl) θ) lam ∧
       SatisfiesLeonardRecurrence (2 * d + 1)
         (extendQSequence d (2 * d + 1) (Or.inr rfl) θ) lam) := by
  rintro ⟨h0, h1⟩
  have hlam : lam ≠ 0 := h0.ne_zero
  rw [satisfiesLeonardRecurrence_def] at h0 h1
  have eq0 := h0.2 (d + 1) (by omega) (by omega)
  have eq1 := h1.2 (d + 1) (by omega) (by omega)
  rw [extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega),
    extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega),
    extendQSequence_of_le _ _ _ _ _ (by dsimp only; omega),
    extendQSequence_of_gt _ _ _ _ _ (by dsimp only; omega)] at eq0 eq1
  have i2 : (⟨d + 1 - 2, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have i3 : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have i4 : (⟨d + 1 - 3, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have i0 : (⟨2 * d - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have i1 : (⟨2 * d + 1 - (d + 1), by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [i0, i2, i3, i4] at eq0
  rw [i1, i2, i3, i4] at eq1
  have hsub := mul_left_cancel₀ hlam (eq0.symm.trans eq1)
  have hfin := congrArg Fin.val (hinj (by linarith : θ ⟨d - 1, by omega⟩ = θ ⟨d, by omega⟩))
  dsimp only at hfin
  omega

private lemma exists_adj_dist_sub_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u a : V} {m : ℕ} (hm : 1 ≤ m) (ha : G.dist u a = m) :
    ∃ a' : V, G.Adj a' a ∧ G.dist u a' = m - 1 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u a
  have hrev : p.reverse.length = m := (Walk.length_reverse p).trans (hp.trans ha)
  cases hpr : p.reverse with
  | nil => rw [hpr, Walk.length_nil] at hrev; omega
  | @cons _ a' _ hadj q =>
    refine ⟨a', hadj.symm, ?_⟩
    have hq_len : q.length = m - 1 := by rw [hpr, Walk.length_cons] at hrev; omega
    have hle : G.dist u a' ≤ m - 1 := by
      have := dist_le q.reverse
      rwa [Walk.length_reverse, hq_len] at this
    have htri : G.dist u a ≤ G.dist u a' + G.dist a' a := hconn.dist_triangle
    have h1 : G.dist a' a = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    omega

private lemma mem_lewisSubgroup_of_forall_dist_le_aux {V : Type*} {G : SimpleGraph V}
    (y : V) (B : ℕ) (r : ∀ z : V, G.Walk y z) (hr_len : ∀ z : V, (r z).length = G.dist y z) :
    ∀ {a b : V} (w : G.Walk a b),
      (∀ v ∈ w.support, G.dist y v ≤ B) →
      (RelHomotopyClass.mk (C := fun _ ↦ False)
        ((r a).append (w.append (r b).reverse)) :
        RelFundamentalGroup G (fun _ ↦ False) y) ∈ G.lewisSubgroup y (2 * B + 1) := by
  intro a b w hw
  induction w with
  | @nil a₀ =>
    have hnil : (RelHomotopyClass.mk (C := fun _ ↦ False)
        ((r a₀).append ((Walk.nil : G.Walk a₀ a₀).append (r a₀).reverse)) :
        RelFundamentalGroup G (fun _ ↦ False) y) = 1 := by
      rw [relFundamentalGroup_one, Walk.nil_append, RelHomotopyClass.mk_eq_mk_iff]
      exact Walk.RelHomotopic.self_append_reverse (r a₀)
    rw [hnil]
    exact Subgroup.one_mem _
  | @cons a u b hadj w' ih =>
    have ha : G.dist y a ≤ B := hw a (by simp)
    have hu : G.dist y u ≤ B := hw u (by simp)
    have hw' : ∀ v ∈ w'.support, G.dist y v ≤ B :=
      fun v hv ↦ hw v (Walk.support_subset_support_cons _ _ hv)
    have hsplit : (RelHomotopyClass.mk (C := fun _ ↦ False)
          ((r a).append ((Walk.cons hadj w').append (r b).reverse)) :
          RelFundamentalGroup G (fun _ ↦ False) y) =
        RelHomotopyClass.mk ((r a).append ((Walk.cons hadj .nil).append (r u).reverse)) *
          RelHomotopyClass.mk ((r u).append (w'.append (r b).reverse)) := by
      rw [relFundamentalGroup_mul_mk, RelHomotopyClass.mk_eq_mk_iff]
      have hcan := relHomotopic_insert_walk (C := fun _ ↦ False)
        ((r a).append (.cons hadj .nil)) (r u) (w'.append (r b).reverse)
      simpa only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] using hcan
    rw [hsplit]
    refine Subgroup.mul_mem _ ?_ (ih hw')
    refine Subgroup.subset_closure ?_
    change RelFundamentalGroup.essentialLength
      (RelHomotopyClass.mk (C := fun _ ↦ False)
        ((r a).append ((Walk.cons hadj .nil).append (r u).reverse))) ≤ 2 * B + 1
    refine (RelFundamentalGroup.essentialLength_mk_le _).trans ?_
    rw [Walk.length_append, Walk.length_append, Walk.length_reverse, Walk.length_cons,
      Walk.length_nil, hr_len a, hr_len u]
    omega

private lemma mem_lewisSubgroup_of_forall_dist_le_bound {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (y : V) (B : ℕ) (w : G.Walk y y)
    (hw : ∀ v ∈ w.support, G.dist y v ≤ B) :
    (RelHomotopyClass.mk (C := fun _ ↦ False) w :
      RelFundamentalGroup G (fun _ ↦ False) y) ∈ G.lewisSubgroup y (2 * B + 1) := by
  let r : ∀ z : V, G.Walk y z := fun z ↦ (hconn.exists_walk_length_eq_dist y z).choose
  have hr_len : ∀ z : V, (r z).length = G.dist y z :=
    fun z ↦ (hconn.exists_walk_length_eq_dist y z).choose_spec
  have hmem := mem_lewisSubgroup_of_forall_dist_le_aux y B r hr_len w hw
  have r0 : r y = .nil := by
    have hl : (r y).length = 0 := by rw [hr_len y, dist_self]
    cases hp : r y with
    | nil => rfl
    | cons _ _ => rw [hp, Walk.length_cons] at hl; omega
  rwa [r0, Walk.reverse_nil, Walk.nil_append, Walk.append_nil] at hmem

private lemma mem_lewisSubgroup_six_of_forall_dist_le_one {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {y : V} {w : G.Walk y y} (hw : ∀ v ∈ w.support, G.dist y v ≤ 1) :
    (RelHomotopyClass.mk (C := fun _ ↦ False) w :
      RelFundamentalGroup G (fun _ ↦ False) y) ∈ G.lewisSubgroup y 6 :=
  lewisSubgroup_mono G y (by decide : 2 * 1 + 1 ≤ 6)
    (mem_lewisSubgroup_of_forall_dist_le_bound hconn y 1 w hw)

private noncomputable def dropStep {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (y : V) (M : ℕ) (hM : 1 ≤ M) (v : V) : Σ z : V, G.Walk z v :=
  if h : G.dist y v = M then
    ⟨(exists_adj_dist_sub_one hconn hM h).choose,
      .cons (exists_adj_dist_sub_one hconn hM h).choose_spec.1 .nil⟩
  else ⟨v, .nil⟩

private lemma dropStep_of_ne {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (y : V) (M : ℕ) (hM : 1 ≤ M) {v : V} (hv : G.dist y v ≠ M) :
    dropStep hconn y M hM v = ⟨v, .nil⟩ := by
  dsimp only [dropStep]
  split_ifs with h
  · exact absurd h hv
  · rfl

private lemma dropStep_spec_of_eq {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (y : V) (M : ℕ) (hM : 1 ≤ M) {v : V} (hv : G.dist y v = M) :
    ∃ (hadj : G.Adj (dropStep hconn y M hM v).1 v),
      (dropStep hconn y M hM v).2 = .cons hadj .nil ∧
      G.dist y (dropStep hconn y M hM v).1 = M - 1 := by
  let ds : Σ z : V, G.Walk z v :=
    ⟨(exists_adj_dist_sub_one hconn hM hv).choose,
      .cons (exists_adj_dist_sub_one hconn hM hv).choose_spec.1 .nil⟩
  have heq : dropStep hconn y M hM v = ds := by
    dsimp only [dropStep, ds]
    simp only [hv, ↓reduceDIte]
  suffices h : ∃ (hadj : G.Adj ds.1 v), ds.2 = .cons hadj .nil ∧ G.dist y ds.1 = M - 1 from
    heq ▸ h
  exact ⟨(exists_adj_dist_sub_one hconn hM hv).choose_spec.1, rfl,
    (exists_adj_dist_sub_one hconn hM hv).choose_spec.2⟩

private lemma dropStep_dist_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (y : V) (M : ℕ) (hM : 1 ≤ M) {v : V} (hv : G.dist y v ≤ M) :
    G.dist y (dropStep hconn y M hM v).1 ≤ M - 1 := by
  by_cases h : G.dist y v = M
  · obtain ⟨_, _, hdist⟩ := dropStep_spec_of_eq hconn y M hM h
    omega
  · rw [dropStep_of_ne hconn y M hM h]
    dsimp only
    omega

private lemma edge_relHomotopic_C6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ} {lam : ℝ}
    (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam) (y : V) {M : ℕ} (hM2 : 2 ≤ M)
    (hM1 : 1 ≤ M) (hMd : M ≤ d)
    (hpeak : M < d ∨
      θ ⟨d - 1, by omega⟩ - θ ⟨d, by omega⟩ ≠ lam * (θ ⟨d - 2, by omega⟩ - θ ⟨d - 1, by omega⟩))
    {u v : V} (huv : G.Adj u v) (hu : G.dist y u ≤ M) (hv : G.dist y v ≤ M)
    (hplat : M < d ∨ ¬ (G.dist y u = M ∧ G.dist y v = M)) :
    ∃ q : G.Walk (dropStep hDR.connected y M hM1 u).1
        (dropStep hDR.connected y M hM1 v).1,
      ((dropStep hDR.connected y M hM1 u).2.append
          (.cons huv (dropStep hDR.connected y M hM1 v).2.reverse)).RelHomotopic
        (fun c ↦ c.length ≤ 6) q ∧
      ∀ z ∈ q.support, G.dist y z ≤ M - 1 := by
  by_cases huM : G.dist y u = M <;> by_cases hvM : G.dist y v = M
  · have hlt : M < d := hplat.resolve_right (fun h ↦ h ⟨huM, hvM⟩)
    obtain ⟨ha₁u, hu_w, ha₁_dist⟩ := dropStep_spec_of_eq hDR.connected y M hM1 huM
    obtain ⟨hc₁v, hv_w, hc₁_dist⟩ := dropStep_spec_of_eq hDR.connected y M hM1 hvM
    obtain ⟨a, c, hau, hcv, ha_dist, hc_dist, s, hs_len, hs_supp⟩ | ⟨hMd', _⟩ :=
      IsQSequence.plateau_walk_le_three_or_leonard_two_mul_add_one hDR hd hθ hrec y hM2 hMd huv
        huM hvM
    · obtain ⟨q₁, hq₁_len, hq₁_supp⟩ | ⟨hMd', _⟩ :=
        IsQSequence.peak_walk_le_four_or_leonard_two_mul hDR hd hθ hrec y hM2 hMd ha₁u hau.symm
          ha₁_dist ha_dist
      · obtain ⟨q₂, hq₂_len, hq₂_supp⟩ | ⟨hMd', _⟩ :=
          IsQSequence.peak_walk_le_four_or_leonard_two_mul hDR hd hθ hrec y hM2 hMd hcv hc₁v.symm
            hc_dist hc₁_dist
        · let p₁ := Walk.cons ha₁u (.cons hau.symm .nil)
          let pm := Walk.cons hau (.cons huv (.cons hcv.symm .nil))
          let p₂ := Walk.cons hcv (.cons hc₁v.symm .nil)
          have hp₁ : p₁.RelHomotopic (fun c ↦ c.length ≤ 6) q₁ :=
            relHomotopic_of_append_reverse_cell p₁ q₁ (by
              simp [p₁, Walk.length_reverse]; omega)
          have hpm : pm.RelHomotopic (fun c ↦ c.length ≤ 6) s :=
            relHomotopic_of_append_reverse_cell pm s (by
              simp [pm, Walk.length_reverse]; omega)
          have hp₂ : p₂.RelHomotopic (fun c ↦ c.length ≤ 6) q₂ :=
            relHomotopic_of_append_reverse_cell p₂ q₂ (by
              simp [p₂, Walk.length_reverse]; omega)
          have hbt1 : (Walk.cons ha₁u (.cons huv (.cons hc₁v.symm .nil))).RelHomotopic
              (fun c ↦ c.length ≤ 6)
              (Walk.cons ha₁u (.cons hau.symm (.cons hau (.cons huv (.cons hc₁v.symm .nil))))) :=
            (Walk.RelHomotopic.cancel_backtrack (C := fun c ↦ c.length ≤ 6)
              (.cons ha₁u .nil) hau.symm (.cons huv (.cons hc₁v.symm .nil))).symm
          have hbt2 :
              (Walk.cons ha₁u (.cons hau.symm
                (.cons hau (.cons huv (.cons hc₁v.symm .nil))))).RelHomotopic
              (fun c ↦ c.length ≤ 6) (p₁.append (pm.append p₂)) :=
            (Walk.RelHomotopic.cancel_backtrack (C := fun c ↦ c.length ≤ 6)
              (.cons ha₁u (.cons hau.symm (.cons hau (.cons huv .nil))))
              hcv.symm (.cons hc₁v.symm .nil)).symm
          have hwalk_eq :
              (Walk.cons ha₁u .nil).append
                (.cons huv (Walk.cons hc₁v .nil).reverse) =
              Walk.cons ha₁u (.cons huv (.cons hc₁v.symm .nil)) := by
            simp
          refine ⟨q₁.append (s.append q₂), ?_, fun z hz ↦ ?_⟩
          · rw [hu_w, hv_w, hwalk_eq]
            exact (hbt1.trans hbt2).trans (hp₁.append (hpm.append hp₂))
          · rw [Walk.mem_support_append_iff] at hz
            rcases hz with hz | hz
            · exact hq₁_supp z hz
            · rw [Walk.mem_support_append_iff] at hz
              rcases hz with hz | hz
              · exact hs_supp z hz
              · exact hq₂_supp z hz
        · omega
      · omega
    · omega
  · rw [dropStep_of_ne hDR.connected y M hM1 hvM]
    dsimp only
    have hv_dist : G.dist y v = M - 1 := by
      have htri : G.dist y u ≤ G.dist y v + G.dist v u := hDR.connected.dist_triangle
      have h1 : G.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
      omega
    obtain ⟨ha₁u, hu_w, ha₁_dist⟩ := dropStep_spec_of_eq hDR.connected y M hM1 huM
    obtain ⟨q, hq_len, hq_supp⟩ | ⟨rfl, heq⟩ :=
      IsQSequence.peak_walk_le_four_or_leonard_two_mul hDR hd hθ hrec y hM2 hMd ha₁u huv
        ha₁_dist hv_dist
    · refine ⟨q, ?_, hq_supp⟩
      rw [hu_w]
      exact relHomotopic_of_append_reverse_cell _ q (by simp [Walk.length_reverse]; omega)
    · exact absurd heq (hpeak.resolve_left (Nat.lt_irrefl _))
  · rw [dropStep_of_ne hDR.connected y M hM1 huM]
    dsimp only
    have hu_dist : G.dist y u = M - 1 := by
      have htri : G.dist y v ≤ G.dist y u + G.dist u v := hDR.connected.dist_triangle
      have h1 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
      omega
    obtain ⟨hc₁v, hv_w, hc₁_dist⟩ := dropStep_spec_of_eq hDR.connected y M hM1 hvM
    obtain ⟨q, hq_len, hq_supp⟩ | ⟨rfl, heq⟩ :=
      IsQSequence.peak_walk_le_four_or_leonard_two_mul hDR hd hθ hrec y hM2 hMd huv hc₁v.symm
        hu_dist hc₁_dist
    · refine ⟨q, ?_, hq_supp⟩
      rw [hv_w]
      exact relHomotopic_of_append_reverse_cell _ q (by simp [Walk.length_reverse]; omega)
    · exact absurd heq (hpeak.resolve_left (Nat.lt_irrefl _))
  · rw [dropStep_of_ne hDR.connected y M hM1 huM, dropStep_of_ne hDR.connected y M hM1 hvM]
    dsimp only
    refine ⟨.cons huv .nil,
      by simp only [Walk.reverse_nil, Walk.nil_append]; exact .refl _, fun z hz ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> omega

private lemma walk_relHomotopic_C6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ} {lam : ℝ}
    (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam) (y : V) {M : ℕ} (hM2 : 2 ≤ M)
    (hM1 : 1 ≤ M) (hMd : M ≤ d)
    (hpeak : M < d ∨
      θ ⟨d - 1, by omega⟩ - θ ⟨d, by omega⟩ ≠ lam * (θ ⟨d - 2, by omega⟩ - θ ⟨d - 1, by omega⟩)) :
    ∀ {a b : V} (w : G.Walk a b),
      (∀ v ∈ w.support, G.dist y v ≤ M) →
      (∀ e ∈ w.edges, ∀ u v : V, e = s(u, v) → M < d ∨ ¬ (G.dist y u = M ∧ G.dist y v = M)) →
      ∃ q : G.Walk (dropStep hDR.connected y M hM1 a).1
          (dropStep hDR.connected y M hM1 b).1,
        ((dropStep hDR.connected y M hM1 a).2.append
            (w.append (dropStep hDR.connected y M hM1 b).2.reverse)).RelHomotopic
          (fun c ↦ c.length ≤ 6) q ∧
        ∀ z ∈ q.support, G.dist y z ≤ M - 1 := by
  intro a b w
  induction w with
  | @nil a₀ =>
    intro hw _
    refine ⟨.nil, ?_, fun z hz ↦ ?_⟩
    · rw [Walk.nil_append]
      exact Walk.RelHomotopic.self_append_reverse _
    · rw [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact dropStep_dist_le hDR.connected y M hM1 (hw a₀ (by simp))
  | @cons a u b hadj w' ih =>
    intro hw hedges
    have ha : G.dist y a ≤ M := hw a (by simp)
    have hu : G.dist y u ≤ M := hw u (by simp)
    have hw' : ∀ v ∈ w'.support, G.dist y v ≤ M :=
      fun v hv ↦ hw v (Walk.support_subset_support_cons _ _ hv)
    have hplat_edge : M < d ∨ ¬ (G.dist y a = M ∧ G.dist y u = M) :=
      hedges s(a, u) (by simp) a u rfl
    obtain ⟨qe, hqe, hqe_supp⟩ := edge_relHomotopic_C6 hDR hd hθ hrec y hM2 hM1 hMd hpeak hadj
      ha hu hplat_edge
    obtain ⟨qw, hqw, hqw_supp⟩ := ih hw' fun e he ↦ hedges e (by simp [he])
    refine ⟨qe.append qw, ?_, fun z hz ↦ ?_⟩
    · have hcon := relHomotopic_insert_walk (C := fun c ↦ c.length ≤ 6)
        ((dropStep hDR.connected y M hM1 a).2.append (.cons hadj .nil))
        (dropStep hDR.connected y M hM1 u).2
        (w'.append (dropStep hDR.connected y M hM1 b).2.reverse)
      have hl :
          (dropStep hDR.connected y M hM1 a).2.append
            ((Walk.cons hadj w').append (dropStep hDR.connected y M hM1 b).2.reverse) =
          ((dropStep hDR.connected y M hM1 a).2.append (.cons hadj .nil)).append
            (w'.append (dropStep hDR.connected y M hM1 b).2.reverse) := by
        simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      have hr :
          ((dropStep hDR.connected y M hM1 a).2.append
            (.cons hadj (dropStep hDR.connected y M hM1 u).2.reverse)).append
            ((dropStep hDR.connected y M hM1 u).2.append
              (w'.append (dropStep hDR.connected y M hM1 b).2.reverse)) =
          (((dropStep hDR.connected y M hM1 a).2.append (.cons hadj .nil)).append
            (dropStep hDR.connected y M hM1 u).2.reverse).append
            ((dropStep hDR.connected y M hM1 u).2.append
              (w'.append (dropStep hDR.connected y M hM1 b).2.reverse)) := by
        simp only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
      rw [hl]
      exact hcon.trans (hr.symm ▸ (hqe.append hqw))
    · rw [Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · exact hqe_supp z hz
      · exact hqw_supp z hz

private lemma walk_relHomotopic_C6_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ} {lam : ℝ}
    (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam) (y : V) {M : ℕ} (hM2 : 2 ≤ M)
    (hM1 : 1 ≤ M) (hMd : M ≤ d)
    (hpeak : M < d ∨
      θ ⟨d - 1, by omega⟩ - θ ⟨d, by omega⟩ ≠ lam * (θ ⟨d - 2, by omega⟩ - θ ⟨d - 1, by omega⟩))
    (w : G.Walk y y) (hw : ∀ v ∈ w.support, G.dist y v ≤ M)
    (hedges : ∀ e ∈ w.edges, ∀ u v : V, e = s(u, v) →
      M < d ∨ ¬ (G.dist y u = M ∧ G.dist y v = M)) :
    ∃ w' : G.Walk y y, w.RelHomotopic (fun c ↦ c.length ≤ 6) w' ∧
      ∀ z ∈ w'.support, G.dist y z ≤ M - 1 := by
  obtain ⟨q, hq, hq_supp⟩ := walk_relHomotopic_C6 hDR hd hθ hrec y hM2 hM1 hMd hpeak w hw hedges
  have hy0 : G.dist y y ≠ M := by rw [dist_self]; omega
  revert q hq hq_supp
  rw [dropStep_of_ne hDR.connected y M hM1 hy0]
  dsimp only
  intro q hq hq_supp
  simp only [Walk.nil_append, Walk.reverse_nil, Walk.append_nil] at hq
  exact ⟨q, hq, hq_supp⟩

/-- **Height Descent**: every closed walk `w : G.Walk y y` whose vertices all lie at distance
at most `M < d` from `y` represents an element of `G.lewisSubgroup y 6`. -/
theorem IsQSequence.mem_lewisSubgroup_six_of_forall_dist_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ} {lam : ℝ}
    (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam) {y : V} :
    ∀ (M : ℕ), M < d → ∀ (w : G.Walk y y), (∀ v ∈ w.support, G.dist y v ≤ M) →
      (RelHomotopyClass.mk (C := fun _ ↦ False) w :
        RelFundamentalGroup G (fun _ ↦ False) y) ∈ G.lewisSubgroup y 6
  | M, hMd, w, hw => by
    by_cases hM1 : M ≤ 1
    · exact mem_lewisSubgroup_six_of_forall_dist_le_one hDR.connected
        fun v hv ↦ (hw v hv).trans hM1
    · obtain ⟨w', hw', hw'_supp⟩ := walk_relHomotopic_C6_closed hDR hd hθ hrec y (by omega)
        (by omega) (by omega) (Or.inl hMd) w hw fun _ _ _ _ _ ↦ Or.inl hMd
      exact mem_lewisSubgroup_of_relHomotopic_length_le hw'
        (IsQSequence.mem_lewisSubgroup_six_of_forall_dist_lt hDR hd hθ hrec (M - 1) (by omega) w'
          hw'_supp)

end HeightDescent

/-! ### 3. The $2d$ and $2d + 1$ Palindromic Cutoff Theorems -/

section CutoffTheorems

private lemma edge_dist_add_lt_of_walk_length {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (y : V) :
    ∀ {a : V} (q : G.Walk a y) (k₁ : ℕ), G.dist y a ≤ k₁ →
      ∀ e ∈ q.edges, ∀ u v : V, e = s(u, v) → G.dist y u + G.dist y v + 1 ≤ k₁ + q.length := by
  intro a q
  induction q with
  | nil => intro k₁ _ e he; simp at he
  | @cons a b y hadj q' ih =>
    intro k₁ hk₁ e he u v heuv
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · rw [Sym2.eq_iff] at heuv
      have hby : G.dist y b ≤ q'.length := by rw [dist_comm]; exact dist_le q'
      rw [Walk.length_cons]
      rcases heuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · have htri : G.dist y b ≤ G.dist y a + G.dist a b := hconn.dist_triangle
      have h1 : G.dist a b = 1 := dist_eq_one_iff_adj.mpr hadj
      have hih := ih (k₁ + 1) (by omega) e he' u v heuv
      rw [Walk.length_cons]
      omega

private lemma split_walk_at {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) {a b : V} (w : G.Walk a b), n < w.length →
      ∃ (u v : V) (p : G.Walk a u) (h : G.Adj u v) (q : G.Walk v b),
        w = p.append (.cons h q) ∧ p.length = n
  | 0, _, _, .nil, hn => by simp at hn
  | 0, _, _, .cons h q, _ => ⟨_, _, .nil, h, q, rfl, rfl⟩
  | n + 1, _, _, .nil, hn => by simp at hn
  | n + 1, _, _, .cons h₀ w₀, hn => by
    rw [Walk.length_cons] at hn
    obtain ⟨u, v, p, h, q, hw₀, hp⟩ := split_walk_at n w₀ (by omega)
    exact ⟨u, v, .cons h₀ p, h, q, by rw [hw₀, Walk.cons_append], by simp [hp]⟩

private lemma walk_support_dist_le_length_to {V : Type*} {G : SimpleGraph V}
    {y a : V} (p : G.Walk y a) : ∀ v ∈ p.support, G.dist y v ≤ p.length := by
  classical
  intro v hv
  exact (dist_le (p.takeUntil v hv)).trans (Walk.length_takeUntil_le_length p hv)

/-- **$2d$ Cutoff Theorem**: if the symmetric $2d$-extension of `θ` does not satisfy the Leonard
recurrence with parameter `lam`, then `G.lewisSubgroup x (2 * d) = G.lewisSubgroup x 6`. -/
theorem IsQSequence.lewisSubgroup_two_mul_diam_eq_lewisSubgroup_six_of_not_leonard {V : Type*}
    [Fintype V] {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ}
    {lam : ℝ} (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam)
    (hnot : ¬ SatisfiesLeonardRecurrence (2 * d)
      (extendQSequence d (2 * d) (Or.inl rfl) θ) lam) (x : V) :
    G.lewisSubgroup x (2 * d) = G.lewisSubgroup x 6 := by
  refine le_antisymm ?_ (lewisSubgroup_mono G x (by omega))
  have hneq : θ ⟨d - 1, by omega⟩ - θ ⟨d, by omega⟩ ≠
      lam * (θ ⟨d - 2, by omega⟩ - θ ⟨d - 1, by omega⟩) := by
    rw [satisfiesLeonardRecurrence_extend_two_mul_iff hd hrec] at hnot
    exact hnot
  refine lewisSubgroup_le_of_forall_closed_walk x fun y w hlen ↦ ?_
  have hedges : ∀ e ∈ w.edges, ∀ u v : V, e = s(u, v) →
      d < d ∨ ¬ (G.dist y u = d ∧ G.dist y v = d) := fun e he u v heuv ↦ by
    right
    have hsum := edge_dist_add_lt_of_walk_length hDR.connected y w 0 (by simp) e he u v heuv
    omega
  obtain ⟨w', hw', hw'_supp⟩ := walk_relHomotopic_C6_closed hDR hd hθ hrec y (by omega) (by omega)
    le_rfl (Or.inr hneq) w (fun v _ ↦ hDR.diam_eq ▸ hDR.connected.dist_le_diam_of_finite y v) hedges
  exact mem_lewisSubgroup_of_relHomotopic_length_le hw'
    (IsQSequence.mem_lewisSubgroup_six_of_forall_dist_lt hDR hd hθ hrec (d - 1) (by omega) w'
      hw'_supp)

/-- **$2d + 1$ Cutoff Theorem**: if the symmetric $(2d + 1)$-extension of `θ` does not satisfy the
Leonard recurrence with parameter `lam`, then
`G.lewisSubgroup x (2 * d + 1) = G.lewisSubgroup x (2 * d)`. -/
theorem IsQSequence.lewisSubgroup_two_mul_diam_add_one_eq_two_mul_diam_of_not_leonard {V : Type*}
    [Fintype V] {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ}
    {lam : ℝ} (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam)
    (hnot : ¬ SatisfiesLeonardRecurrence (2 * d + 1)
      (extendQSequence d (2 * d + 1) (Or.inr rfl) θ) lam) (x : V) :
    G.lewisSubgroup x (2 * d + 1) = G.lewisSubgroup x (2 * d) := by
  refine le_antisymm ?_ (lewisSubgroup_mono G x (by omega))
  have hneq : θ ⟨d - 1, by omega⟩ - θ ⟨d, by omega⟩ ≠
      lam * (θ ⟨d - 2, by omega⟩ - θ ⟨d, by omega⟩) := by
    rw [satisfiesLeonardRecurrence_extend_two_mul_add_one_iff hd hrec] at hnot
    exact hnot
  refine lewisSubgroup_le_of_forall_closed_walk x fun y w hlen ↦ ?_
  by_cases h2d : w.length ≤ 2 * d
  · refine Subgroup.subset_closure ?_
    change RelFundamentalGroup.essentialLength
      (RelHomotopyClass.mk (C := fun _ ↦ False) w) ≤ 2 * d
    exact (RelFundamentalGroup.essentialLength_mk_le w).trans h2d
  · have hlen_eq : w.length = 2 * d + 1 := by omega
    obtain ⟨b₁, b₂, p, hab, q, hw_eq, hp_len⟩ :=
      split_walk_at d w (by omega : d < w.length)
    have hq_len : q.length = d := by
      have hl : w.length = p.length + (1 + q.length) := by
        rw [hw_eq, Walk.length_append, Walk.length_cons]; omega
      omega
    have hb₁_le : G.dist y b₁ ≤ d := hDR.diam_eq ▸ hDR.connected.dist_le_diam_of_finite y b₁
    have hb₂_le : G.dist y b₂ ≤ d := hDR.diam_eq ▸ hDR.connected.dist_le_diam_of_finite y b₂
    by_cases hb₁_lt : G.dist y b₁ < d
    · obtain ⟨r, hr_len⟩ := hDR.connected.exists_walk_length_eq_dist y b₁
      have hw_split : (RelHomotopyClass.mk (C := fun _ ↦ False) w :
            RelFundamentalGroup G (fun _ ↦ False) y) =
          RelHomotopyClass.mk (p.append r.reverse) *
            RelHomotopyClass.mk (r.append (.cons hab q)) := by
        rw [relFundamentalGroup_mul_mk, hw_eq, RelHomotopyClass.mk_eq_mk_iff]
        exact relHomotopic_insert_walk (C := fun _ ↦ False) p r (.cons hab q)
      rw [hw_split]
      refine Subgroup.mul_mem _ (Subgroup.subset_closure ?_) (Subgroup.subset_closure ?_)
      · change RelFundamentalGroup.essentialLength
          (RelHomotopyClass.mk (C := fun _ ↦ False) (p.append r.reverse)) ≤ 2 * d
        refine (RelFundamentalGroup.essentialLength_mk_le _).trans ?_
        rw [Walk.length_append, Walk.length_reverse, hp_len, hr_len]; omega
      · change RelFundamentalGroup.essentialLength
          (RelHomotopyClass.mk (C := fun _ ↦ False) (r.append (.cons hab q))) ≤ 2 * d
        refine (RelFundamentalGroup.essentialLength_mk_le _).trans ?_
        rw [Walk.length_append, Walk.length_cons, hr_len, hq_len]; omega
    · by_cases hb₂_lt : G.dist y b₂ < d
      · obtain ⟨r, hr_len⟩ := hDR.connected.exists_walk_length_eq_dist y b₂
        have hw_split : (RelHomotopyClass.mk (C := fun _ ↦ False) w :
              RelFundamentalGroup G (fun _ ↦ False) y) =
            RelHomotopyClass.mk (p.append (.cons hab r.reverse)) *
              RelHomotopyClass.mk (r.append q) := by
          rw [relFundamentalGroup_mul_mk, hw_eq, RelHomotopyClass.mk_eq_mk_iff]
          have hcan := relHomotopic_insert_walk (C := fun _ ↦ False)
            (p.append (.cons hab .nil)) r q
          simpa only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] using hcan
        rw [hw_split]
        refine Subgroup.mul_mem _ (Subgroup.subset_closure ?_) (Subgroup.subset_closure ?_)
        · change RelFundamentalGroup.essentialLength
            (RelHomotopyClass.mk (C := fun _ ↦ False) (p.append (.cons hab r.reverse))) ≤ 2 * d
          refine (RelFundamentalGroup.essentialLength_mk_le _).trans ?_
          rw [Walk.length_append, Walk.length_cons, Walk.length_reverse, hp_len, hr_len]; omega
        · change RelFundamentalGroup.essentialLength
            (RelHomotopyClass.mk (C := fun _ ↦ False) (r.append q)) ≤ 2 * d
          refine (RelFundamentalGroup.essentialLength_mk_le _).trans ?_
          rw [Walk.length_append, hr_len, hq_len]; omega
      · have hb₁ : G.dist y b₁ = d := by omega
        have hb₂ : G.dist y b₂ = d := by omega
        obtain ⟨a₀, c₀, ha₀b₁, hc₀b₂, ha₀_dist, hc₀_dist, s, hs_len, hs_supp⟩ | ⟨_, heq⟩ :=
          IsQSequence.plateau_walk_le_three_or_leonard_two_mul_add_one hDR hd hθ hrec y (by omega)
            le_rfl hab hb₁ hb₂
        · obtain ⟨p₀, hp₀_len⟩ := hDR.connected.exists_walk_length_eq_dist y a₀
          obtain ⟨q₀, hq₀_len⟩ := hDR.connected.exists_walk_length_eq_dist y c₀
          rw [ha₀_dist] at hp₀_len
          rw [hc₀_dist] at hq₀_len
          let f₁ : G.Walk y y := p.append (.cons ha₀b₁.symm p₀.reverse)
          let cmid : G.Walk a₀ a₀ := .cons ha₀b₁ (.cons hab (.cons hc₀b₂.symm s.reverse))
          let f₂ : G.Walk y y := p₀.append (cmid.append p₀.reverse)
          let f₃ : G.Walk y y := p₀.append (s.append q₀.reverse)
          let f₄ : G.Walk y y := q₀.append (.cons hc₀b₂ q)
          have hw_fact : (RelHomotopyClass.mk (C := fun _ ↦ False) w :
                RelFundamentalGroup G (fun _ ↦ False) y) =
              RelHomotopyClass.mk f₁ * RelHomotopyClass.mk f₂ *
                RelHomotopyClass.mk f₃ * RelHomotopyClass.mk f₄ := by
            simp only [relFundamentalGroup_mul_mk]
            rw [hw_eq, RelHomotopyClass.mk_eq_mk_iff]
            have hf₃₄ : (f₃.append f₄).RelHomotopic (fun _ ↦ False)
                (p₀.append (s.append (.cons hc₀b₂ q))) := by
              dsimp only [f₃, f₄]
              have hcan := (relHomotopic_insert_walk (C := fun _ ↦ False) (p₀.append s) q₀
                (.cons hc₀b₂ q)).symm
              simpa only [← Walk.append_assoc] using hcan
            have hf₂₃₄ : (f₂.append (f₃.append f₄)).RelHomotopic (fun _ ↦ False)
                (p₀.append (.cons ha₀b₁ (.cons hab q))) := by
              have hstep1 := hf₃₄.append_left f₂
              have hstep2 : (f₂.append (p₀.append (s.append (.cons hc₀b₂ q)))).RelHomotopic
                  (fun _ ↦ False)
                  (p₀.append (cmid.append (s.append (.cons hc₀b₂ q)))) := by
                dsimp only [f₂]
                have hcan := (relHomotopic_insert_walk (C := fun _ ↦ False) (p₀.append cmid) p₀
                  (s.append (.cons hc₀b₂ q))).symm
                simpa only [← Walk.append_assoc] using hcan
              have hstep3 : (p₀.append (cmid.append (s.append (.cons hc₀b₂ q)))).RelHomotopic
                  (fun _ ↦ False)
                  (p₀.append (.cons ha₀b₁ (.cons hab (.cons hc₀b₂.symm (.cons hc₀b₂ q))))) := by
                dsimp only [cmid]
                have hcan := (relHomotopic_insert_walk (C := fun _ ↦ False)
                  (p₀.append (.cons ha₀b₁ (.cons hab (.cons hc₀b₂.symm .nil)))) s
                  (.cons hc₀b₂ q)).symm
                simpa only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] using hcan
              have hstep4 :
                  (p₀.append (.cons ha₀b₁ (.cons hab (.cons hc₀b₂.symm
                    (.cons hc₀b₂ q))))).RelHomotopic
                  (fun _ ↦ False) (p₀.append (.cons ha₀b₁ (.cons hab q))) := by
                have hcan := Walk.RelHomotopic.cancel_backtrack (C := fun _ ↦ False)
                  (p₀.append (.cons ha₀b₁ (.cons hab .nil))) hc₀b₂.symm q
                simpa only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] using hcan
              exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
            have hf₁₂₃₄ : (((f₁.append f₂).append f₃).append f₄).RelHomotopic (fun _ ↦ False)
                (p.append (.cons hab q)) := by
              have hstep1 : (((f₁.append f₂).append f₃).append f₄).RelHomotopic (fun _ ↦ False)
                  (f₁.append (p₀.append (.cons ha₀b₁ (.cons hab q)))) := by
                have hassoc : ((f₁.append f₂).append f₃).append f₄ =
                    f₁.append (f₂.append (f₃.append f₄)) := by
                  simp only [← Walk.append_assoc]
                rw [hassoc]
                exact hf₂₃₄.append_left f₁
              have hstep2 : (f₁.append (p₀.append (.cons ha₀b₁ (.cons hab q)))).RelHomotopic
                  (fun _ ↦ False)
                  (p.append (.cons ha₀b₁.symm (.cons ha₀b₁ (.cons hab q)))) := by
                dsimp only [f₁]
                have hcan := (relHomotopic_insert_walk (C := fun _ ↦ False)
                  (p.append (.cons ha₀b₁.symm .nil)) p₀ (.cons ha₀b₁ (.cons hab q))).symm
                simpa only [← Walk.append_assoc, Walk.cons_append, Walk.nil_append] using hcan
              have hstep3 :
                  (p.append (.cons ha₀b₁.symm (.cons ha₀b₁ (.cons hab q)))).RelHomotopic
                  (fun _ ↦ False) (p.append (.cons hab q)) :=
                Walk.RelHomotopic.cancel_backtrack p ha₀b₁.symm (.cons hab q)
              exact hstep1.trans (hstep2.trans hstep3)
            exact hf₁₂₃₄.symm
          rw [hw_fact]
          refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_) ?_
          · refine Subgroup.subset_closure ?_
            change RelFundamentalGroup.essentialLength
              (RelHomotopyClass.mk (C := fun _ ↦ False) f₁) ≤ 2 * d
            refine (RelFundamentalGroup.essentialLength_mk_le f₁).trans ?_
            dsimp only [f₁]
            rw [Walk.length_append, Walk.length_cons, Walk.length_reverse, hp_len, hp₀_len]
            omega
          · dsimp only [f₂]
            rw [lewisSubgroup_conj_mem_iff]
            refine Subgroup.subset_closure ?_
            change RelFundamentalGroup.essentialLength
              (RelHomotopyClass.mk (C := fun _ ↦ False) cmid) ≤ 2 * d
            refine (RelFundamentalGroup.essentialLength_mk_le cmid).trans ?_
            dsimp only [cmid]
            simp only [Walk.length_cons, Walk.length_reverse]
            omega
          · refine lewisSubgroup_mono G y (by omega : 6 ≤ 2 * d) ?_
            refine IsQSequence.mem_lewisSubgroup_six_of_forall_dist_lt hDR hd hθ hrec (d - 1)
              (by omega) f₃ ?_
            intro z hz
            dsimp only [f₃] at hz
            rw [Walk.mem_support_append_iff] at hz
            rcases hz with hz | hz
            · exact (walk_support_dist_le_length_to p₀ z hz).trans (le_of_eq hp₀_len)
            · rw [Walk.mem_support_append_iff] at hz
              rcases hz with hz | hz
              · exact hs_supp z hz
              · rw [Walk.support_reverse, List.mem_reverse] at hz
                exact (walk_support_dist_le_length_to q₀ z hz).trans (le_of_eq hq₀_len)
          · refine Subgroup.subset_closure ?_
            change RelFundamentalGroup.essentialLength
              (RelHomotopyClass.mk (C := fun _ ↦ False) f₄) ≤ 2 * d
            refine (RelFundamentalGroup.essentialLength_mk_le f₄).trans ?_
            dsimp only [f₄]
            rw [Walk.length_append, Walk.length_cons, hq₀_len, hq_len]
            omega
        · exact absurd heq hneq

end CutoffTheorems

/-! ### 4. Lewis's Homotopy Theorem for $Q$-Polynomial Distance-Regular Graphs -/

section MainTheorem

private lemma lewisSubgroup_two_mul_diam_add_one_eq_top_aux {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (x : V) :
    G.lewisSubgroup x (2 * G.diam + 1) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro u
  rw [← u.mk_reducedWalk]
  exact mem_lewisSubgroup_of_forall_dist_le_bound hconn x G.diam u.reducedWalk
    fun v _ ↦ hconn.dist_le_diam_of_finite x v

private lemma lewisSubgroup_two_mul_diam_sub_one_le_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ} {lam : ℝ}
    (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam) (x : V) :
    G.lewisSubgroup x (2 * d - 1) ≤ G.lewisSubgroup x 6 := by
  classical
  refine lewisSubgroup_le_of_forall_closed_walk x fun y w hlen ↦ ?_
  refine IsQSequence.mem_lewisSubgroup_six_of_forall_dist_lt hDR hd hθ hrec (d - 1) (by omega) w
    fun z hz ↦ ?_
  have hspec := congrArg Walk.length (w.take_spec hz)
  rw [Walk.length_append] at hspec
  have hleft : G.dist y z ≤ (w.takeUntil z hz).length := dist_le _
  have hright : G.dist y z ≤ (w.dropUntil z hz).length := by
    rw [dist_comm]; exact dist_le _
  omega

/-- **Lewis's Homotopy Theorem for $Q$-Polynomial Distance-Regular Graphs**: in any finite
$Q$-polynomial distance-regular graph `G` of diameter `d ≥ 3` and valency `k ≥ 3`,
`G.lewisSubgroup x 6 ≠ ⊥`, and if `G.lewisSubgroup x 6 ≠ ⊤` then `G` is a Lewis pseudoquotient
with covering diameter `D ∈ {2 * d, 2 * d + 1}` satisfying
`G.lewisSubgroup x 6 = G.lewisSubgroup x (D - 1) ≠ G.lewisSubgroup x D = ⊤`. -/
theorem IsDistanceRegular.lewis_homotopy_qPolynomial_of_isDistanceRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d}
    (hDR : G.IsDistanceRegular k d arr) (hQ : G.IsQPolynomial d)
    (hd : 3 ≤ d) (hk : 3 ≤ k) (x : V) :
    G.lewisSubgroup x 6 ≠ ⊥ ∧
      (G.lewisSubgroup x 6 ≠ ⊤ → ∃ D : ℕ, IsPseudoquotientWith G d D ∧
        G.lewisSubgroup x 6 = G.lewisSubgroup x (D - 1) ∧
        G.lewisSubgroup x (D - 1) ≠ G.lewisSubgroup x D ∧ G.lewisSubgroup x D = ⊤) := by
  obtain ⟨θ, hθ⟩ := isQPolynomial_iff_exists_isQSequence.mp hQ
  obtain ⟨lam, hrec⟩ := IsQSequence.exists_leonard_param_of_isDistanceRegular hDR hd hθ
  refine ⟨?_, fun h6_ne ↦ ?_⟩
  · obtain ⟨y, c, hc, hlen⟩ := IsQSequence.exists_cycle_length_le_six hDR hd hk hθ hrec
    obtain ⟨r⟩ := hDR.connected x y
    let u : RelFundamentalGroup G (fun _ ↦ False) x :=
      RelHomotopyClass.mk (r.append (c.append r.reverse))
    have hu_len : u.essentialLength = c.length :=
      RelFundamentalGroup.essentialLength_mk_conj_of_isCyclicallyReduced r hc.isCyclicallyReduced
    have hu_mem : u ∈ G.lewisSubgroup x 6 :=
      Subgroup.subset_closure (by change u.essentialLength ≤ 6; omega)
    have hu_ne : u ≠ 1 := fun h1 ↦ by
      have h0 := (RelFundamentalGroup.essentialLength_eq_zero_iff u).mpr h1
      have h3 := hc.isCyclicallyReduced.1.three_le_length_of_ne_nil hc.ne_nil
      omega
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hu_mem
    exact hu_ne hu_mem
  · have htop : G.lewisSubgroup x (2 * d + 1) = ⊤ := by
      have h := lewisSubgroup_two_mul_diam_add_one_eq_top_aux hDR.connected x
      rwa [hDR.diam_eq] at h
    by_cases hext2d : SatisfiesLeonardRecurrence (2 * d) (extendQSequence d (2 * d) (Or.inl rfl) θ)
        lam
    · have hnot2d1 : ¬ SatisfiesLeonardRecurrence (2 * d + 1)
          (extendQSequence d (2 * d + 1) (Or.inr rfl) θ) lam := fun hext2d1 ↦
        not_extend_two_mul_and_add_one_aux hd (isQSequence_injective_aux (by omega) hθ)
          ⟨hext2d, hext2d1⟩
      have h2d_top : G.lewisSubgroup x (2 * d) = ⊤ :=
        (IsQSequence.lewisSubgroup_two_mul_diam_add_one_eq_two_mul_diam_of_not_leonard hDR hd hθ
          hrec hnot2d1 x).symm.trans htop
      have hd_ge4 : 4 ≤ d := by
        by_contra hlt
        obtain rfl : d = 3 := by omega
        exact h6_ne h2d_top
      have hsub : G.lewisSubgroup x 6 = G.lewisSubgroup x (2 * d - 1) :=
        le_antisymm (lewisSubgroup_mono G x (by omega))
          (lewisSubgroup_two_mul_diam_sub_one_le_six hDR hd hθ hrec x)
      refine ⟨2 * d, ?_, hsub, ?_, h2d_top⟩
      · rw [isPseudoquotientWith_def]
        refine ⟨hd, Or.inl rfl, hQ, ⟨k, arr, hDR⟩, fun _ θ' lam' hθ' hrec' ↦ ?_⟩
        by_contra hnot'
        have hbad := IsQSequence.lewisSubgroup_two_mul_diam_eq_lewisSubgroup_six_of_not_leonard
          hDR hd hθ' hrec' hnot' x
        rw [h2d_top] at hbad
        exact h6_ne hbad.symm
      · rw [← hsub, h2d_top]
        exact h6_ne
    · have h2d_6 : G.lewisSubgroup x (2 * d) = G.lewisSubgroup x 6 :=
        IsQSequence.lewisSubgroup_two_mul_diam_eq_lewisSubgroup_six_of_not_leonard hDR hd hθ hrec
          hext2d x
      refine ⟨2 * d + 1, ?_, by simpa only [Nat.add_sub_cancel] using h2d_6.symm, ?_, htop⟩
      · rw [isPseudoquotientWith_def]
        refine ⟨hd, Or.inr rfl, hQ, ⟨k, arr, hDR⟩, fun _ θ' lam' hθ' hrec' ↦ ?_⟩
        by_contra hnot'
        have hbad :=
          IsQSequence.lewisSubgroup_two_mul_diam_add_one_eq_two_mul_diam_of_not_leonard hDR hd hθ'
            hrec' hnot' x
        rw [htop, h2d_6] at hbad
        exact h6_ne hbad.symm
      · simpa only [Nat.add_sub_cancel, h2d_6, htop] using h6_ne

end MainTheorem

end SimpleGraph

end
