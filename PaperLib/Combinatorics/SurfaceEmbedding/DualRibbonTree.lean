module

public import PaperLib.Combinatorics.SurfaceEmbedding.GraphConnection

import PaperLib.Combinatorics.SurfaceEmbedding.Iso
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Dual Complementary Spanning Trees, Ribbon-Tree Contours, and Non-Crossing Ports

For a strong, consistently oriented, simple-dual closed 2-cell surface embedding `Φ` of Euler
characteristic `Φ.eulerChar = 2` and a spanning tree `T ≤ G`, this module develops the dual
complementary spanning tree on `Φ.Face`, the cyclic face-rotation permutation on dual darts, the
ribbon-tree boundary contour permutation, its single-cycle transitivity theorem, and the
non-crossing chord pairing of external port darts crossing `T`:

1. **Dual complementary spanning tree**: `SurfaceEmbedding.dualComplSpanningTree` retains those
   dual edges whose corresponding primal edge lies outside `T.edgeSet`, and
   `SurfaceEmbedding.dualComplSpanningTree_isTree` proves that it is a spanning tree of
   `Φ.dualGraph` whenever `Φ.eulerChar = 2` and `T` is a spanning tree of `G`.
2. **Dual face-rotation permutation**: `SurfaceEmbedding.dualVertRotPerm` rotates each dual dart
   `e` around `e.fst` along `PolygonalComplex.nextCorner`, preserving `e.fst`, stepping through
   `Φ.side u` via `finRotate (Φ.sides u)`, and having minimal period `Φ.sides e.fst` (equal to `3`
   when `Φ.IsTriangulation`).
3. **Ribbon-tree contour permutation and single-cycle theorem**:
   `SurfaceEmbedding.dualTreeContourPerm` crosses dual tree edges (`∉ T.edgeSet`) and turns along
   `dualVertRotPerm`, while reflecting at external port darts (`∈ T.edgeSet`). Theorem
   `SurfaceEmbedding.dualTreeContourPerm_sameCycle` proves that `dualTreeContourPerm` acts as a
   single transitive cycle on `Φ.dualGraph.Dart`.
4. **Non-crossing external port pairing**: `SurfaceEmbedding.dualTreeContourEquiv` and
   `SurfaceEmbedding.dualTreeContourIdx` enumerate `Φ.dualGraph.Dart` by
   `Fin (Nat.card Φ.dualGraph.Dart)` along the single contour cycle from any base dart `e₀`, and
   `SurfaceEmbedding.dualTreeContourPerm_ports_noncrossing` proves that partner port pairs
   `{idx a, idx a.symm}` and `{idx b, idx b.symm}` for distinct primal tree edges never cross.
5. **Concrete `[Nontrivial]` witnesses on $K_4$**: `exists_k4_dualRibbonTree_witnesses` exhibits
   both the transitive `12`-cycle for a spanning star tree of $K_4$ and the failure of single-cycle
   transitivity when `T = ⊥` is non-spanning.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.SurfaceEmbedding.dualComplSpanningTree`,
  `SimpleGraph.SurfaceEmbedding.dualComplSpanningTree_isTree`.
* `SimpleGraph.SurfaceEmbedding.dualVertRotPerm`,
  `SimpleGraph.SurfaceEmbedding.dualVertRotPerm_fst`,
  `SimpleGraph.SurfaceEmbedding.dualVertRotPerm_side`,
  `SimpleGraph.SurfaceEmbedding.dualVertRotPerm_minimalPeriod`,
  `SimpleGraph.SurfaceEmbedding.dualVertRotPerm_minimalPeriod_of_isTriangulation`.
* `SimpleGraph.SurfaceEmbedding.dualTreeContourPerm`,
  `SimpleGraph.SurfaceEmbedding.dualTreeContourPerm_apply_of_notMem`,
  `SimpleGraph.SurfaceEmbedding.dualTreeContourPerm_apply_of_mem`,
  `SimpleGraph.SurfaceEmbedding.dualTreeContourPerm_sameCycle`,
  `SimpleGraph.SurfaceEmbedding.dualTreeContourPerm_minimalPeriod`.
* `SimpleGraph.SurfaceEmbedding.dualTreeContourEquiv`,
  `SimpleGraph.SurfaceEmbedding.dualTreeContourIdx`,
  `SimpleGraph.SurfaceEmbedding.dualTreeContourPerm_ports_noncrossing`,
  `SimpleGraph.SurfaceEmbedding.dualTreeContourPerm_ports_lt_symm`.
* `SimpleGraph.exists_k4_dualRibbonTree_witnesses`.
-/

public section

universe u w

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

section PrivateHelpers

private lemma exists_leaf_of_isAcyclic {V : Type*} [Fintype V]
    {K : SimpleGraph V} [DecidableRel K.Adj] (hacyc : K.IsAcyclic) (hne : K.edgeSet.Nonempty) :
    ∃ v : V, K.degree v = 1 := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
    have hab : K.Adj a b := K.mem_edgeSet.mp he
    let C : Set V := {v | K.Reachable a v}
    let KC : SimpleGraph C := K.induce C
    have hKC_conn : KC.Connected := (SimpleGraph.connected_iff KC).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      obtain ⟨p⟩ := hx.symm.trans hy
      have hlift : ∀ {u w : V} (q : K.Walk u w) (hu : u ∈ C),
          KC.Reachable ⟨u, hu⟩ ⟨w, hu.trans q.reachable⟩ := by
        intro u w q; induction q with
        | nil => intro _; exact Reachable.refl _
        | @cons u' v' _ hadj _ ih =>
          intro hu; have hc : KC.Adj ⟨u', hu⟩ ⟨v', hu.trans hadj.reachable⟩ := hadj
          exact hc.reachable.trans (ih (hu.trans hadj.reachable))
      exact hlift p hx, ⟨⟨a, Reachable.refl a⟩⟩⟩
    have hKC_acyc : KC.IsAcyclic := fun _ p hp ↦
      hacyc (p.map (Embedding.induce (G := K) C).toHom)
        (hp.map (Embedding.induce (G := K) C).injective)
    have _ : Nontrivial C := ⟨⟨⟨a, Reachable.refl a⟩, ⟨b, hab.reachable⟩,
      fun h ↦ hab.ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨⟨v, hv⟩, hv1⟩ := IsTree.exists_vert_degree_one_of_nontrivial ⟨hKC_conn, hKC_acyc⟩
    refine ⟨v, hv1 ▸ Finset.card_bij
      (fun w hw ↦ ⟨w, hv.trans ((K.mem_neighborFinset v w).mp hw).reachable⟩)
      (fun w hw ↦ (KC.mem_neighborFinset ⟨v, hv⟩ _).mpr ((K.mem_neighborFinset v w).mp hw))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨w, _⟩ hw ↦
        ⟨w, (K.mem_neighborFinset v w).mpr ((KC.mem_neighborFinset ⟨v, hv⟩ _).mp hw), rfl⟩)⟩

private lemma bool_cycle_eq_of_forall_ne {n : ℕ} (hn : 0 < n) (f : Fin n → Bool) (m₀ : Fin n)
    (h : ∀ m : Fin n, m ≠ m₀ → f (finRotate n m) = f m) : f (finRotate n m₀) = f m₀ := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have hpow : ∀ (k : ℕ) (x : Fin n), (((finRotate n) ^ k) x : ℕ) = (x.1 + k) % n := fun k ↦ by
    induction k with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.2]
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one',
        Nat.add_mod_mod, ih x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hstep :
      ∀ k : ℕ, k < n → f (((finRotate n) ^ k) (finRotate n m₀)) = f (finRotate n m₀) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hne : ((finRotate n) ^ k) (finRotate n m₀) ≠ m₀ := fun heq ↦ by
        have hv := congrArg Fin.val heq
        rw [hpow, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod,
          add_assoc] at hv; have hm0 := m₀.2
        by_cases hlt : m₀.1 + (1 + k) < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show m₀.1 + (1 + k) = (m₀.1 + (1 + k) - n) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      rw [pow_succ', Equiv.Perm.mul_apply, h _ hne, ih (by omega)]
  have hend : ((finRotate n) ^ (n - 1)) (finRotate n m₀) = m₀ := Fin.ext <| by
    rw [hpow, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod,
      show m₀.1 + 1 + (n - 1) = m₀.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt m₀.2]
  exact (hend ▸ hstep (n - 1) (by omega)).symm

private lemma exists_unique_leaf_dart_of_subforest {V : Type*} [Finite V] {G T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (P : G.Dart → Prop)
    (hPsymm : ∀ d : G.Dart, P d.symm ↔ P d)
    (hPsub : ∀ d : G.Dart, P d → d.edge ∈ T.edgeSet) (hPne : ∃ d : G.Dart, P d) :
    ∃ (v : V) (d₀ : G.Dart), d₀.fst = v ∧ P d₀ ∧ ∀ d : G.Dart, d.fst = v → P d → d = d₀ := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let B : SimpleGraph V :=
    { Adj := fun a b ↦ ∃ h : T.Adj a b, P ⟨(a, b), hT_le h⟩
      symm := ⟨fun a b ⟨h, hP⟩ ↦ ⟨h.symm, (hPsymm ⟨(a, b), hT_le h⟩).mpr hP⟩⟩
      loopless := ⟨fun a ⟨h, _⟩ ↦ T.loopless.irrefl a h⟩ }
  have hB_le : B ≤ T := fun _ _ h ↦ h.1
  have hB_acyc : B.IsAcyclic := fun _ p hp ↦ hT_acyc (p.mapLe hB_le) (hp.mapLe hB_le)
  have hB_ne : B.edgeSet.Nonempty := by
    obtain ⟨d, hdP⟩ := hPne; exact ⟨d.edge, T.mem_edgeSet.mp (hPsub d hdP), hdP⟩
  obtain ⟨v, hv1⟩ := exists_leaf_of_isAcyclic hB_acyc hB_ne
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv1
  have hvw : B.Adj v w :=
    (B.mem_neighborFinset v w).mp (by rw [hw]; exact Finset.mem_singleton_self w)
  refine ⟨v, ⟨(v, w), hT_le hvw.1⟩, rfl, hvw.2, fun d hfst hdP ↦ ?_⟩
  have hTadj : T.Adj v d.snd := by rw [← hfst]; exact T.mem_edgeSet.mp (hPsub d hdP)
  have hBadj : B.Adj v d.snd := ⟨hTadj, by
    rwa [show (⟨(v, d.snd), hT_le hTadj⟩ : G.Dart) = d from Dart.ext _ _ (Prod.ext hfst.symm rfl)]⟩
  exact Dart.ext _ _ (Prod.ext hfst
    (Finset.mem_singleton.mp (hw ▸ (B.mem_neighborFinset v d.snd).mpr hBadj)))

private noncomputable def subgraphFlipPerm {U : Type*} {D : SimpleGraph U} (H : SimpleGraph U) :
    Equiv.Perm D.Dart where
  toFun e := @ite _ (e.edge ∈ H.edgeSet) (Classical.propDecidable _) e.symm e
  invFun e := @ite _ (e.edge ∈ H.edgeSet) (Classical.propDecidable _) e.symm e
  left_inv e := by
    classical
    dsimp only
    split_ifs with h1 h2
    · exact Dart.symm_symm e
    · exfalso; rw [Dart.edge_symm] at h2; exact h2 h1
    · rfl
  right_inv e := by
    classical
    dsimp only
    split_ifs with h1 h2
    · exact Dart.symm_symm e
    · exfalso; rw [Dart.edge_symm] at h2; exact h2 h1
    · rfl

private noncomputable def ribbonContourPerm {U : Type*} {D : SimpleGraph U}
    (rot : Equiv.Perm D.Dart) (H : SimpleGraph U) : Equiv.Perm D.Dart :=
  rot * subgraphFlipPerm H

private lemma ribbonContourPerm_apply_of_mem {U : Type*} {D : SimpleGraph U}
    (rot : Equiv.Perm D.Dart) {H : SimpleGraph U} {e : D.Dart} (h : e.edge ∈ H.edgeSet) :
    ribbonContourPerm rot H e = rot e.symm := by
  classical
  change rot (@ite _ (e.edge ∈ H.edgeSet) (Classical.propDecidable _) e.symm e) = rot e.symm
  split_ifs; rfl

private lemma ribbonContourPerm_apply_of_notMem {U : Type*} {D : SimpleGraph U}
    (rot : Equiv.Perm D.Dart) {H : SimpleGraph U} {e : D.Dart} (h : e.edge ∉ H.edgeSet) :
    ribbonContourPerm rot H e = rot e := by
  classical
  change rot (@ite _ (e.edge ∈ H.edgeSet) (Classical.propDecidable _) e.symm e) = rot e
  split_ifs; rfl

private lemma dart_eq_or_symm_of_edge_eq {U : Type*} {D : SimpleGraph U} {d₁ d₂ : D.Dart}
    (h : d₁.edge = d₂.edge) : d₁ = d₂ ∨ d₁ = d₂.symm := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact Dart.ext _ _ (Prod.ext h1 h2)
  · right; exact Dart.ext _ _ (Prod.ext h1 h2)

private lemma not_reachable_deleteEdges_of_isAcyclic {U : Type*} {K : SimpleGraph U}
    (hacyc : K.IsAcyclic) {a b : U} (hab : K.Adj a b) :
    ¬ (K.deleteEdges {s(a, b)}).Reachable b a := by
  rw [Sym2.eq_swap]
  exact SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyc hab.symm)

private lemma ribbonContourPerm_reachable_of_sameCycle {U : Type*} {D : SimpleGraph U}
    {rot : Equiv.Perm D.Dart} (hrot_fst : ∀ e : D.Dart, (rot e).fst = e.fst)
    {H : SimpleGraph U} {e₁ e₂ : D.Dart}
    (hsc : (ribbonContourPerm rot H).SameCycle e₁ e₂) :
    H.Reachable e₁.fst e₂.fst := by
  let σ := ribbonContourPerm rot H
  have hstep : ∀ e : D.Dart, H.Reachable e.fst (σ e).fst := fun e ↦ by
    by_cases he : e.edge ∈ H.edgeSet
    · rw [show σ e = rot e.symm from ribbonContourPerm_apply_of_mem rot he, hrot_fst]
      exact (H.mem_edgeSet.mp he).reachable
    · rw [show σ e = rot e from ribbonContourPerm_apply_of_notMem rot he, hrot_fst]
  have hpow : ∀ (n : ℕ) (e : D.Dart), H.Reachable e.fst ((σ ^ n) e).fst := fun n ↦ by
    induction n with
    | zero => intro e; exact Reachable.refl _
    | succ n ih =>
      intro e
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih e).trans (hstep ((σ ^ n) e))
  obtain ⟨k, rfl⟩ := hsc
  cases k with
  | ofNat n => exact hpow n e₁
  | negSucc n =>
    have h := hpow (n + 1) ((σ ^ Int.negSucc n) e₁)
    have hid : (σ ^ (n + 1)) ((σ ^ Int.negSucc n) e₁) = e₁ := by
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
        show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Equiv.Perm.one_apply]
    rw [hid] at h
    exact h.symm

private lemma ribbonContourPerm_deleteEdges_mul_swap {U : Type*} {D : SimpleGraph U}
    [DecidableEq D.Dart] (rot : Equiv.Perm D.Dart) {H : SimpleGraph U} {d₀ : D.Dart}
    (hd₀ : d₀.edge ∈ H.edgeSet) :
    ribbonContourPerm rot (H.deleteEdges {d₀.edge}) * Equiv.swap d₀ d₀.symm =
      ribbonContourPerm rot H := by
  apply Equiv.ext; intro e
  have hne_symm : d₀ ≠ d₀.symm := fun h ↦ by
    have hs : d₀.snd = d₀.fst := congrArg (fun d : D.Dart ↦ d.snd) h
    exact D.loopless.irrefl d₀.fst (hs ▸ d₀.adj)
  rw [Equiv.Perm.mul_apply]
  by_cases he : e.edge = d₀.edge
  · rcases dart_eq_or_symm_of_edge_eq he with rfl | rfl
    · rw [Equiv.swap_apply_left,
        ribbonContourPerm_apply_of_notMem rot (by simp [Dart.edge_symm]),
        ribbonContourPerm_apply_of_mem rot hd₀]
    · rw [Equiv.swap_apply_right,
        ribbonContourPerm_apply_of_notMem rot (by simp),
        ribbonContourPerm_apply_of_mem rot (by rwa [Dart.edge_symm]), Dart.symm_symm]
  · have h1 : e ≠ d₀ := fun h ↦ he (congrArg Dart.edge h)
    have h2 : e ≠ d₀.symm := fun h ↦ he ((congrArg Dart.edge h).trans (Dart.edge_symm d₀))
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    by_cases hm : e.edge ∈ H.edgeSet
    · rw [ribbonContourPerm_apply_of_mem rot
          (by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨hm, he⟩),
        ribbonContourPerm_apply_of_mem rot hm]
    · rw [ribbonContourPerm_apply_of_notMem rot
          (by rw [SimpleGraph.edgeSet_deleteEdges]; exact fun h ↦ hm h.1),
        ribbonContourPerm_apply_of_notMem rot hm]

private lemma orbitCount_rot_eq_card {U : Type*} {D : SimpleGraph U}
    {rot : Equiv.Perm D.Dart} (hrot_fst : ∀ e : D.Dart, (rot e).fst = e.fst)
    (hrot_cyc : ∀ e₁ e₂ : D.Dart, e₁.fst = e₂.fst → rot.SameCycle e₁ e₂)
    (hdeg_pos : ∀ u : U, ∃ e : D.Dart, e.fst = u) :
    TauCeti.orbitCount rot = Nat.card U := by
  rw [TauCeti.orbitCount_def]
  let φ : Quotient (Equiv.Perm.SameCycle.setoid rot) → U :=
    Quotient.lift (fun e : D.Dart ↦ e.fst) fun e₁ e₂ hsc ↦
      Equiv.Perm.SameCycle.apply_eq_of_apply_eq (f := fun e : D.Dart ↦ e.fst) hsc hrot_fst
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.ind with | _ e₁ =>
    induction q₂ using Quotient.ind with | _ e₂ =>
    exact Quotient.sound (hrot_cyc e₁ e₂ hq)
  have hφ_surj : Function.Surjective φ := fun u ↦ by
    obtain ⟨e, he⟩ := hdeg_pos u
    exact ⟨Quotient.mk _ e, he⟩
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)

private lemma orbitCount_ribbonContourPerm_add_ncard {U : Type*} [Finite U] {D : SimpleGraph U}
    [Finite D.Dart] {rot : Equiv.Perm D.Dart} (hrot_fst : ∀ e : D.Dart, (rot e).fst = e.fst)
    (hrot_cyc : ∀ e₁ e₂ : D.Dart, e₁.fst = e₂.fst → rot.SameCycle e₁ e₂)
    (hdeg_pos : ∀ u : U, ∃ e : D.Dart, e.fst = u) :
    ∀ (m : ℕ) {H : SimpleGraph U}, H ≤ D → H.IsAcyclic → H.edgeSet.ncard = m →
      TauCeti.orbitCount (ribbonContourPerm rot H) + m = Nat.card U
  | 0, H, _, _, hm => by
    have hempty : H.edgeSet = ∅ := (Set.ncard_eq_zero (s := H.edgeSet)).mp hm
    have heq : ribbonContourPerm rot H = rot := by
      apply Equiv.ext; intro e
      exact ribbonContourPerm_apply_of_notMem rot (by simp [hempty])
    rw [add_zero, heq, orbitCount_rot_eq_card hrot_fst hrot_cyc hdeg_pos]
  | m + 1, H, hH_le, hH_acyc, hm => by
    classical
    have hne : H.edgeSet.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hm
    obtain ⟨q, hq⟩ := hne
    induction q using Sym2.ind with
    | _ a b =>
      have hab_H : H.Adj a b := H.mem_edgeSet.mp hq
      let d₀ : D.Dart := ⟨(a, b), hH_le hab_H⟩
      let H' := H.deleteEdges {d₀.edge}
      have hH'_le : H' ≤ D := (SimpleGraph.deleteEdges_le _).trans hH_le
      have hH'_acyc : H'.IsAcyclic := fun _ p hp ↦
        hH_acyc (p.mapLe (SimpleGraph.deleteEdges_le _)) (hp.mapLe (SimpleGraph.deleteEdges_le _))
      have hH'_card : H'.edgeSet.ncard = m := by
        rw [SimpleGraph.edgeSet_deleteEdges]
        have hsub : ({d₀.edge} : Set (Sym2 U)) ⊆ H.edgeSet := Set.singleton_subset_iff.mpr hq
        have hdiff := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
        rw [Set.ncard_singleton] at hdiff; omega
      have hnot_sc : ¬ (ribbonContourPerm rot H').SameCycle d₀ d₀.symm := fun hsc ↦ by
        have hreach := ribbonContourPerm_reachable_of_sameCycle hrot_fst hsc
        exact not_reachable_deleteEdges_of_isAcyclic hH_acyc hab_H hreach.symm
      have hswap := ribbonContourPerm_deleteEdges_mul_swap rot (d₀ := d₀) hq
      have horb := TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hnot_sc
      rw [hswap] at horb
      have hih := orbitCount_ribbonContourPerm_add_ncard hrot_fst hrot_cyc hdeg_pos m
        hH'_le hH'_acyc hH'_card
      omega

private lemma ribbonContourPerm_sameCycle_of_isTree {U : Type*} [Finite U] {D : SimpleGraph U}
    [Finite D.Dart] {rot : Equiv.Perm D.Dart} (hrot_fst : ∀ e : D.Dart, (rot e).fst = e.fst)
    (hrot_cyc : ∀ e₁ e₂ : D.Dart, e₁.fst = e₂.fst → rot.SameCycle e₁ e₂)
    (hdeg_pos : ∀ u : U, ∃ e : D.Dart, e.fst = u) {H : SimpleGraph U}
    (hH_le : H ≤ D) (hH_tree : H.IsTree) (e₁ e₂ : D.Dart) :
    (ribbonContourPerm rot H).SameCycle e₁ e₂ := by
  have hcomp : Nat.card H.ConnectedComponent = 1 := by
    have _ : Nonempty H.ConnectedComponent :=
      ⟨H.connectedComponentMk hH_tree.connected.nonempty.some⟩
    have _ : Subsingleton H.ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ c₁.ind fun a ↦ c₂.ind fun b ↦
        ConnectedComponent.sound (hH_tree.connected.preconnected a b)⟩
    exact Nat.card_unique
  have hedges : H.edgeSet.ncard + 1 = Nat.card U := by
    have h := hH_tree.isAcyclic.ncard_edgeSet_add_card_connectedComponent
    rwa [hcomp] at h
  have horb := orbitCount_ribbonContourPerm_add_ncard hrot_fst hrot_cyc hdeg_pos
    H.edgeSet.ncard hH_le hH_tree.isAcyclic rfl
  exact TauCeti.orbitCount_le_one_iff.mp (by omega) e₁ e₂

end PrivateHelpers

namespace SurfaceEmbedding

section DualComplSpanningTree

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- The **dual complementary graph** on `Φ.Face` associated to a primal subgraph `T`: two faces
are adjacent when they are adjacent in `Φ.dualGraph` across a primal edge outside `T.edgeSet`. -/
def dualComplSpanningTree (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (T : SimpleGraph V) : SimpleGraph Φ.Face where
  Adj a b := ∃ h : Φ.dualGraph.Adj a b,
    (Φ.dualDartEquiv hstr ho hsd ⟨(a, b), h⟩).edge ∉ T.edgeSet
  symm := ⟨fun a b ⟨h, hnot⟩ ↦ ⟨h.symm, by
    have hs : (Φ.dualDartEquiv hstr ho hsd ⟨(b, a), h.symm⟩).edge =
        (Φ.dualDartEquiv hstr ho hsd ⟨(a, b), h⟩).edge := by
      change (Φ.dualDartEquiv hstr ho hsd (⟨(a, b), h⟩ : Φ.dualGraph.Dart).symm).edge = _
      rw [Φ.dualDartEquiv_map_symm]; exact Dart.edge_symm _
    rwa [hs]⟩⟩
  loopless := ⟨fun a ⟨h, _⟩ ↦ Φ.dualGraph.loopless.irrefl a h⟩

@[simp, grind =] theorem dualComplSpanningTree_adj_iff (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (T : SimpleGraph V)
    {a b : Φ.Face} :
    (Φ.dualComplSpanningTree hstr ho hsd T).Adj a b ↔
      ∃ h : Φ.dualGraph.Adj a b,
        (Φ.dualDartEquiv hstr ho hsd ⟨(a, b), h⟩).edge ∉ T.edgeSet := Iff.rfl

/-- `Φ.dualComplSpanningTree` is a subgraph of `Φ.dualGraph`. -/
theorem dualComplSpanningTree_le (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (T : SimpleGraph V) :
    Φ.dualComplSpanningTree hstr ho hsd T ≤ Φ.dualGraph := fun _ _ h ↦ h.1

@[simp, grind =] theorem dualComplSpanningTree_edge_mem_iff (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (T : SimpleGraph V)
    (e : Φ.dualGraph.Dart) :
    e.edge ∈ (Φ.dualComplSpanningTree hstr ho hsd T).edgeSet ↔
      (Φ.dualDartEquiv hstr ho hsd e).edge ∉ T.edgeSet := by
  rcases e with ⟨⟨a, b⟩, hadj⟩
  change (Φ.dualComplSpanningTree hstr ho hsd T).Adj a b ↔ _
  exact ⟨fun ⟨_, hnot⟩ ↦ hnot, fun hnot ↦ ⟨hadj, hnot⟩⟩

private lemma dualComplSpanningTree_preconnected (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
    {T : SimpleGraph V} (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) :
    (Φ.dualComplSpanningTree hstr ho hsd T).Preconnected := by
  classical
  have _ : Finite V := Φ.finite_vertex
  let Dcompl := Φ.dualComplSpanningTree hstr ho hsd T
  by_contra hnot; unfold Preconnected at hnot; push Not at hnot
  obtain ⟨f₀, f₁, hnotreach⟩ := hnot
  let A : Set Φ.Face := {f | Dcompl.Reachable f₀ f}
  let Pcut : G.Dart → Prop := fun d ↦ ¬ (Φ.faceOfDart ho d ∈ A ↔ Φ.faceOfDart ho d.symm ∈ A)
  have hPcut_symm : ∀ d : G.Dart, Pcut d.symm ↔ Pcut d := fun d ↦ by
    simp only [Pcut, Dart.symm_symm, iff_comm]
  have hPcut_sub : ∀ d : G.Dart, Pcut d → d.edge ∈ T.edgeSet := fun d hd ↦ by
    by_contra hnotT
    have hadj : Dcompl.Adj (Φ.faceOfDart ho d) (Φ.faceOfDart ho d.symm) := by
      refine ⟨(Φ.dualGraph_adj_iff_exists_dart ho).mpr
        ⟨Φ.faceOfDart_ne_faceOfDart_symm hstr ho d, d, rfl, rfl⟩, ?_⟩
      have hdeq : Φ.dualDartEquiv hstr ho hsd ⟨(Φ.faceOfDart ho d, Φ.faceOfDart ho d.symm),
          (Φ.dualGraph_adj_iff_exists_dart ho).mpr
            ⟨Φ.faceOfDart_ne_faceOfDart_symm hstr ho d, d, rfl, rfl⟩⟩ = d := by
        apply (Φ.dualDartEquiv hstr ho hsd).symm.injective
        rw [Equiv.symm_apply_apply]; ext <;> simp
      rwa [hdeq]
    exact hd ⟨fun h1 ↦ h1.trans hadj.reachable, fun h2 ↦ h2.trans hadj.symm.reachable⟩
  have hPcut_ne : ∃ d : G.Dart, Pcut d := by
    obtain ⟨p⟩ := Φ.dualGraph_connected.preconnected f₀ f₁
    have hex : ∀ {a b : Φ.Face} (q : Φ.dualGraph.Walk a b),
        a ∈ A → b ∉ A → ∃ x y : Φ.Face, Φ.dualGraph.Adj x y ∧ x ∈ A ∧ y ∉ A := by
      intro a b q; induction q with
      | nil => intro ha hna; exact absurd ha hna
      | @cons a m _ hadj _ ih =>
        intro ha hnb; by_cases hm : m ∈ A
        · exact ih hm hnb
        · exact ⟨a, m, hadj, ha, hm⟩
    obtain ⟨x, y, hxy, hxA, hynA⟩ := hex p (Reachable.refl f₀) hnotreach
    refine ⟨Φ.dualDartEquiv hstr ho hsd ⟨(x, y), hxy⟩, ?_⟩
    dsimp only [Pcut]; rw [Φ.faceOfDart_dualDartEquiv, Φ.faceOfDart_dualDartEquiv_symm]
    exact fun h ↦ hynA (h.mp hxA)
  obtain ⟨v, d₀, hd₀_fst, hd₀_cut, hd₀_uniq⟩ :=
    exists_unique_leaf_dart_of_subforest hT_le hT_acyc Pcut hPcut_symm hPcut_sub hPcut_ne
  obtain ⟨m₀, hm₀⟩ := (Φ.vertexLinkDart_bijective ho v).2 ⟨d₀, hd₀_fst⟩
  have hm₀_val : Φ.vertexLinkDart ho v m₀ = d₀ := congrArg Subtype.val hm₀
  have hcycle := bool_cycle_eq_of_forall_ne (Φ.linkLen_pos v)
    (fun m ↦ decide (Φ.vertexLinkFaces ho v m ∈ A)) m₀ fun m hm ↦ by
      rw [Φ.vertexLinkFaces_finRotate ho v m, Φ.vertexLinkFaces_def]
      have hnotcut : ¬ Pcut (Φ.vertexLinkDart ho v m) := fun hcut ↦
        hm ((Φ.vertexLinkDart_bijective ho v).1
          (Subtype.ext ((hd₀_uniq _ (Φ.vertexLinkDart_fst ho v m) hcut).trans hm₀_val.symm)))
      simp only [Pcut, not_not] at hnotcut; simp [hnotcut]
  rw [Φ.vertexLinkFaces_finRotate ho v m₀, Φ.vertexLinkFaces_def, hm₀_val] at hcycle
  exact hd₀_cut ⟨fun h ↦ of_decide_eq_true (hcycle.trans (decide_eq_true h)),
    fun h ↦ of_decide_eq_true (hcycle.symm.trans (decide_eq_true h))⟩

/-- **Dual complementary spanning tree theorem**: on a strong, consistently oriented, simple-dual
closed 2-cell surface embedding `Φ` with `Φ.eulerChar = 2`, the dual complement of any spanning
tree `T ≤ G` is a spanning tree of `Φ.dualGraph`. -/
theorem dualComplSpanningTree_isTree (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (hT_reach : T.Reachable = G.Reachable) :
    (Φ.dualComplSpanningTree hstr ho hsd T).IsTree := by
  classical
  have _ : Finite V := Φ.finite_vertex
  let Dcompl := Φ.dualComplSpanningTree hstr ho hsd T
  have hG_conn : G.Connected := connected_of_toSerreGraph_connected Φ.connected
  have hT_comp : Nat.card T.ConnectedComponent = 1 := by
    rw [Nat.card_congr (T.connectedComponentEquivOfReachableEq hT_reach)]
    have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hG_conn.nonempty.some⟩
    have _ : Subsingleton G.ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ c₁.ind fun v₁ ↦ c₂.ind fun v₂ ↦
        ConnectedComponent.sound (hG_conn.preconnected v₁ v₂)⟩
    exact Nat.card_unique
  have hT_edges : T.edgeSet.ncard + 1 = Nat.card V := by
    have h := hT_acyc.ncard_edgeSet_add_card_connectedComponent; rwa [hT_comp] at h
  have hcompl_card : (G.edgeSet \ T.edgeSet).ncard + 1 = Nat.card Φ.Face := by
    have hdiff :=
      Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hT_le) (Set.toFinite _)
    have hE := natCard_geomEdge_eq_ncard_edgeSet G
    rw [Φ.eulerChar_def, PolygonalComplex.eulerChar_def] at hχ
    change (Nat.card V : ℤ) - Nat.card G.toSerreGraph.GeomEdge + Nat.card Φ.Face = 2 at hχ; omega
  have hDcompl_edges : Dcompl.edgeSet.ncard = (G.edgeSet \ T.edgeSet).ncard := by
    let dOf : (G.edgeSet \ T.edgeSet : Set (Sym2 V)) → G.Dart := fun ⟨e, he⟩ ↦
      ⟨Quot.out e, G.mem_edgeSet.mp
        (by rw [show s((Quot.out e).1, (Quot.out e).2) = e from Quot.out_eq e]; exact he.1)⟩
    have hdOf_e : ∀ e, (dOf e).edge = e.1 := fun ⟨e, _⟩ ↦ Quot.out_eq e
    let φ : (G.edgeSet \ T.edgeSet : Set (Sym2 V)) → Dcompl.edgeSet := fun e ↦
      ⟨s(Φ.faceOfDart ho (dOf e), Φ.faceOfDart ho (dOf e).symm), by
        have hadj : Φ.dualGraph.Adj (Φ.faceOfDart ho (dOf e)) (Φ.faceOfDart ho (dOf e).symm) :=
          (Φ.dualGraph_adj_iff_exists_dart ho).mpr
            ⟨Φ.faceOfDart_ne_faceOfDart_symm hstr ho _, dOf e, rfl, rfl⟩
        refine ⟨hadj, ?_⟩
        have heq : Φ.dualDartEquiv hstr ho hsd
            ⟨(Φ.faceOfDart ho (dOf e), Φ.faceOfDart ho (dOf e).symm), hadj⟩ = dOf e := by
          apply (Φ.dualDartEquiv hstr ho hsd).symm.injective
          rw [Equiv.symm_apply_apply]; ext <;> simp
        have hedge : (Φ.dualDartEquiv hstr ho hsd
            ⟨(Φ.faceOfDart ho (dOf e), Φ.faceOfDart ho (dOf e).symm), hadj⟩).edge = e.1 :=
          (congrArg Dart.edge heq).trans (hdOf_e e)
        exact hedge.symm ▸ e.2.2⟩
    have hφ_inj : Function.Injective φ := fun e₁ e₂ heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd := Φ.dart_eq_of_faceOfDart_eq hstr ho hsd h1 h2
        exact Subtype.ext ((hdOf_e e₁).symm.trans ((congrArg Dart.edge hd).trans (hdOf_e e₂)))
      · have hd := Φ.dart_eq_of_faceOfDart_eq hstr ho hsd h1 (by simpa using h2)
        exact Subtype.ext ((hdOf_e e₁).symm.trans
          ((congrArg Dart.edge hd).trans ((Dart.edge_symm _).trans (hdOf_e e₂))))
    have hφ_surj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
      induction q using Sym2.ind with
      | _ a b =>
        obtain ⟨hadj, hnotT⟩ := Dcompl.mem_edgeSet.mp hq
        let d := Φ.dualDartEquiv hstr ho hsd ⟨(a, b), hadj⟩
        let e : (G.edgeSet \ T.edgeSet : Set (Sym2 V)) := ⟨d.edge, d.edge_mem, hnotT⟩
        refine ⟨e, Subtype.ext ?_⟩
        change s(Φ.faceOfDart ho (dOf e), Φ.faceOfDart ho (dOf e).symm) = s(a, b)
        rcases Sym2.eq_iff.mp (hdOf_e e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hd : dOf e = d := Dart.ext _ _ (Prod.ext h1 h2)
          rw [hd, Φ.faceOfDart_dualDartEquiv, Φ.faceOfDart_dualDartEquiv_symm]
        · have hd : dOf e = d.symm := Dart.ext _ _ (Prod.ext h1 h2)
          rw [hd, Dart.symm_symm, Φ.faceOfDart_dualDartEquiv, Φ.faceOfDart_dualDartEquiv_symm,
            Sym2.eq_swap]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)).symm
  have hpre := Φ.dualComplSpanningTree_preconnected hstr ho hsd hT_le hT_acyc
  have hconn : Dcompl.Connected :=
    (SimpleGraph.connected_iff Dcompl).mpr ⟨hpre, Φ.dualGraph_connected.nonempty⟩
  obtain ⟨DT, hDT_le, hDT_acyc, hDT_reach⟩ := Dcompl.exists_isAcyclic_reachable_eq_le
  have hDT_comp : Nat.card DT.ConnectedComponent = 1 := by
    rw [Nat.card_congr (DT.connectedComponentEquivOfReachableEq hDT_reach)]
    have _ : Nonempty Dcompl.ConnectedComponent :=
      ⟨Dcompl.connectedComponentMk hconn.nonempty.some⟩
    have _ : Subsingleton Dcompl.ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ c₁.ind fun a ↦ c₂.ind fun b ↦ ConnectedComponent.sound (hpre a b)⟩
    exact Nat.card_unique
  have hDT_edges : DT.edgeSet.ncard + 1 = Nat.card Φ.Face := by
    have h := hDT_acyc.ncard_edgeSet_add_card_connectedComponent; rwa [hDT_comp] at h
  have hDT_eq : DT = Dcompl := SimpleGraph.edgeSet_injective <|
    Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hDT_le) (by omega) (Set.toFinite _)
  have hDcompl_acyc : Dcompl.IsAcyclic := by rwa [← hDT_eq]
  exact ⟨hconn, hDcompl_acyc⟩

end DualComplSpanningTree

section RibbonTreeContour

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- The **dual face-rotation permutation** on `Φ.dualGraph.Dart`, advancing each dual dart `e`
around `e.fst` to the next boundary side via `PolygonalComplex.nextCorner`. -/
noncomputable def dualVertRotPerm (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) : Equiv.Perm Φ.dualGraph.Dart :=
  ((Φ.cornerDartEquiv ho).trans (Φ.dualDartEquiv hstr ho hsd).symm).permCongr
    { toFun := Φ.toSurfaceModel.nextCorner
      invFun := Φ.toSurfaceModel.prevCorner
      left_inv := Φ.toSurfaceModel.prevCorner_nextCorner
      right_inv := Φ.toSurfaceModel.nextCorner_prevCorner }

theorem dualVertRotPerm_apply (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    Φ.dualVertRotPerm hstr ho hsd e =
      (Φ.dualDartEquiv hstr ho hsd).symm
        (Φ.cornerDartEquiv ho
          (Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho (Φ.dualDartEquiv hstr ho hsd e)))) := by
  simp [dualVertRotPerm, Equiv.permCongr_apply]

@[simp, grind =] theorem dualVertRotPerm_fst (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    (Φ.dualVertRotPerm hstr ho hsd e).fst = e.fst := by
  rw [dualVertRotPerm_apply, dualDartEquiv_symm_fst, faceOfDart_def, cornerDartEquiv_apply,
    cornerOfDart_outgoing, nextCorner_fst, ← faceOfDart_def, faceOfDart_dualDartEquiv]

/-- `Φ.dualVertRotPerm` steps around the boundary sides `Φ.side u` of any face `u : Φ.Face` by
`finRotate (Φ.sides u)`. -/
@[simp, grind =] theorem dualVertRotPerm_side (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
    (u : Φ.Face) (i : Fin (Φ.sides u)) :
    Φ.dualVertRotPerm hstr ho hsd ((Φ.dualDartEquiv hstr ho hsd).symm (Φ.side u i)) =
      (Φ.dualDartEquiv hstr ho hsd).symm (Φ.side u (finRotate (Φ.sides u) i)) := by
  rw [dualVertRotPerm_apply, Equiv.apply_symm_apply, cornerOfDart_side, nextCorner_def,
    cornerDartEquiv_apply]
  congr 1
  exact Φ.toSurfaceModel.outgoing_def ⟨u, finRotate (Φ.sides u) i⟩

@[grind =] theorem dualDartEquiv_dualVertRotPerm_symm (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    Φ.dualDartEquiv hstr ho hsd (Φ.dualVertRotPerm hstr ho hsd e.symm) =
      Φ.vertexRotPerm ho (Φ.dualDartEquiv hstr ho hsd e) := by
  rw [dualVertRotPerm_apply, Equiv.apply_symm_apply, dualDartEquiv_map_symm, cornerDartEquiv_apply,
    vertexRotPerm_apply]

@[simp, grind =] theorem dualDartEquiv_dualVertRotPerm (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    Φ.dualDartEquiv hstr ho hsd (Φ.dualVertRotPerm hstr ho hsd e) =
      Φ.vertexRotPerm ho (Φ.dualDartEquiv hstr ho hsd e).symm := by
  have h := Φ.dualDartEquiv_dualVertRotPerm_symm hstr ho hsd e.symm
  rwa [Dart.symm_symm, dualDartEquiv_map_symm] at h

private lemma dualVertRotPerm_pow_side (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (u : Φ.Face) (i : Fin (Φ.sides u)) (n : ℕ) :
    (Φ.dualVertRotPerm hstr ho hsd ^ n) ((Φ.dualDartEquiv hstr ho hsd).symm (Φ.side u i)) =
      (Φ.dualDartEquiv hstr ho hsd).symm (Φ.side u ((finRotate (Φ.sides u) ^ n) i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, dualVertRotPerm_side, ← Equiv.Perm.mul_apply,
      ← pow_succ']

private lemma exists_side_of_dualDart (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    ∃ i : Fin (Φ.sides e.fst),
      e = (Φ.dualDartEquiv hstr ho hsd).symm (Φ.side e.fst i) := by
  let d := Φ.dualDartEquiv hstr ho hsd e
  have hf : Φ.faceOfDart ho d = e.fst := Φ.faceOfDart_dualDartEquiv hstr ho hsd e
  rcases hc : Φ.cornerOfDart ho d with ⟨(u : Φ.Face), (i : Fin (Φ.sides u))⟩
  have hu : e.fst = u := hf.symm.trans (by rw [faceOfDart_def, hc])
  have hside : Φ.side u i = d := by
    have := Φ.outgoing_cornerOfDart ho d
    rwa [hc, Φ.toSurfaceModel.outgoing_def] at this
  exact ⟨hu ▸ i, by cases hu; rw [hside, Equiv.symm_apply_apply]⟩

private lemma side_dualDart_injective (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (u : Φ.Face) :
    Function.Injective (fun i : Fin (Φ.sides u) ↦
      (Φ.dualDartEquiv hstr ho hsd).symm (Φ.side u i)) := by
  intro i j heq
  have hd : Φ.side u i = Φ.side u j := (Φ.dualDartEquiv hstr ho hsd).symm.injective heq
  have hc : (⟨u, i⟩ : Φ.toSurfaceModel.Corner) = ⟨u, j⟩ := by
    rw [← Φ.cornerOfDart_side ho u i, ← Φ.cornerOfDart_side ho u j, hd]
  exact eq_of_heq (Sigma.mk.inj_iff.mp hc).2

private lemma finRotate_pow_val {n : ℕ} (k : ℕ) (i : Fin n) :
    (((finRotate n ^ k) i : Fin n) : ℕ) = (i.1 + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one',
      Nat.add_mod_mod, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- Two dual darts lie in the same cycle of `Φ.dualVertRotPerm` if and only if they have the same
source face. -/
theorem dualVertRotPerm_sameCycle_iff (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) {e₁ e₂ : Φ.dualGraph.Dart} :
    (Φ.dualVertRotPerm hstr ho hsd).SameCycle e₁ e₂ ↔ e₁.fst = e₂.fst := by
  refine ⟨fun hsc ↦ Equiv.Perm.SameCycle.apply_eq_of_apply_eq
    (f := fun e : Φ.dualGraph.Dart ↦ e.fst) hsc (Φ.dualVertRotPerm_fst hstr ho hsd), fun hfst ↦ ?_⟩
  have hcast : ∀ {u : Φ.Face} (i₁ i₂ : Fin (Φ.sides u)),
      (Φ.dualVertRotPerm hstr ho hsd).SameCycle
        ((Φ.dualDartEquiv hstr ho hsd).symm (Φ.side u i₁))
        ((Φ.dualDartEquiv hstr ho hsd).symm (Φ.side u i₂)) := fun {u} i₁ i₂ ↦ by
    have _ : NeZero (Φ.sides u) := ⟨(Φ.sides_pos u).ne'⟩
    let k : ℕ := (i₂.1 + Φ.sides u - i₁.1) % Φ.sides u
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, dualVertRotPerm_pow_side]
    congr 2; apply Fin.ext
    rw [finRotate_pow_val]
    have hi1_lt := i₁.2; have hi2_lt := i₂.2
    dsimp only [k]
    rw [Nat.add_mod_mod, show i₁.1 + (i₂.1 + Φ.sides u - i₁.1) = i₂.1 + Φ.sides u by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi2_lt]
  have hside_cast : ∀ {u v : Φ.Face} (huv : u = v) (j : Fin (Φ.sides v)),
      Φ.side v j = Φ.side u (Fin.cast (congrArg Φ.sides huv.symm) j) := by
    rintro u _ rfl j; rfl
  obtain ⟨i₁, hi₁⟩ := Φ.exists_side_of_dualDart hstr ho hsd e₁
  obtain ⟨i₂, hi₂⟩ := Φ.exists_side_of_dualDart hstr ho hsd e₂
  let i₂' : Fin (Φ.sides e₁.fst) := Fin.cast (congrArg Φ.sides hfst.symm) i₂
  have hi₂' : e₂ = (Φ.dualDartEquiv hstr ho hsd).symm (Φ.side e₁.fst i₂') := by
    rw [hi₂, hside_cast hfst i₂]
  rw [hi₁, hi₂']
  exact hcast i₁ i₂'

/-- The minimal period of `Φ.dualVertRotPerm` at a dual dart `e` equals `Φ.sides e.fst`. -/
@[simp, grind =] theorem dualVertRotPerm_minimalPeriod (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    Function.minimalPeriod (Φ.dualVertRotPerm hstr ho hsd) e = Φ.sides e.fst := by
  obtain ⟨i, hi⟩ := Φ.exists_side_of_dualDart hstr ho hsd e
  have hn_pos : 0 < Φ.sides e.fst := Φ.sides_pos e.fst
  have _ : NeZero (Φ.sides e.fst) := ⟨hn_pos.ne'⟩
  have hper : Function.IsPeriodicPt (Φ.dualVertRotPerm hstr ho hsd) (Φ.sides e.fst) e := by
    change (Φ.dualVertRotPerm hstr ho hsd ^ Φ.sides e.fst) e = e
    have hrot_id : (finRotate (Φ.sides e.fst) ^ Φ.sides e.fst) i = i := by
      apply Fin.ext
      rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    calc (Φ.dualVertRotPerm hstr ho hsd ^ Φ.sides e.fst) e
      _ = (Φ.dualDartEquiv hstr ho hsd).symm
            (Φ.side e.fst ((finRotate (Φ.sides e.fst) ^ Φ.sides e.fst) i)) :=
          (congrArg (⇑(Φ.dualVertRotPerm hstr ho hsd ^ Φ.sides e.fst)) hi).trans
            (Φ.dualVertRotPerm_pow_side hstr ho hsd e.fst i (Φ.sides e.fst))
      _ = (Φ.dualDartEquiv hstr ho hsd).symm (Φ.side e.fst i) := by rw [hrot_id]
      _ = e := hi.symm
  apply le_antisymm (hper.minimalPeriod_le hn_pos)
  by_contra hlt; push Not at hlt
  set p := Function.minimalPeriod (Φ.dualVertRotPerm hstr ho hsd) e
  have hp_pos : 0 < p := hper.minimalPeriod_pos hn_pos
  have hp_pt : (Φ.dualVertRotPerm hstr ho hsd ^ p) e = e := Function.isPeriodicPt_minimalPeriod _ _
  have hpow_eq : (Φ.dualDartEquiv hstr ho hsd).symm
      (Φ.side e.fst ((finRotate (Φ.sides e.fst) ^ p) i)) =
      (Φ.dualDartEquiv hstr ho hsd).symm (Φ.side e.fst i) :=
    (Φ.dualVertRotPerm_pow_side hstr ho hsd e.fst i p).symm.trans <|
      (congrArg (⇑(Φ.dualVertRotPerm hstr ho hsd ^ p)) hi.symm).trans (hp_pt.trans hi)
  have hfin := Φ.side_dualDart_injective hstr ho hsd e.fst hpow_eq
  have hval := congrArg Fin.val hfin
  rw [finRotate_pow_val] at hval
  have hi_lt := i.2
  by_cases hsum : i.1 + p < Φ.sides e.fst
  · rw [Nat.mod_eq_of_lt hsum] at hval; omega
  · rw [show i.1 + p = (i.1 + p - Φ.sides e.fst) + Φ.sides e.fst by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- When `Φ` is a triangulation, `Φ.dualVertRotPerm` has minimal period `3` at every dual dart. -/
theorem dualVertRotPerm_minimalPeriod_of_isTriangulation (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    Function.minimalPeriod (Φ.dualVertRotPerm (Φ.isTriangulation_iff.mp htri).1 ho hsd) e = 3 := by
  rw [Φ.dualVertRotPerm_minimalPeriod (Φ.isTriangulation_iff.mp htri).1 ho hsd e,
    (Φ.isTriangulation_iff.mp htri).2 e.fst]

/-- The **ribbon-tree contour permutation** on `Φ.dualGraph.Dart` induced by `T`: darts of the
dual complementary graph (`∉ T.edgeSet`) cross to `e.symm` and rotate via `dualVertRotPerm`,
whereas external port darts (`∈ T.edgeSet`) reflect at `e.fst` via `dualVertRotPerm`. -/
noncomputable def dualTreeContourPerm (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (T : SimpleGraph V) : Equiv.Perm Φ.dualGraph.Dart :=
  ribbonContourPerm (Φ.dualVertRotPerm hstr ho hsd) (Φ.dualComplSpanningTree hstr ho hsd T)

/-- On dual tree darts (`∉ T.edgeSet`), `dualTreeContourPerm` crosses `e` to `e.symm` and rotates
via `dualVertRotPerm`. -/
theorem dualTreeContourPerm_apply_of_notMem (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) {T : SimpleGraph V} {e : Φ.dualGraph.Dart}
    (h : (Φ.dualDartEquiv hstr ho hsd e).edge ∉ T.edgeSet) :
    Φ.dualTreeContourPerm hstr ho hsd T e = Φ.dualVertRotPerm hstr ho hsd e.symm :=
  ribbonContourPerm_apply_of_mem _
    ((Φ.dualComplSpanningTree_edge_mem_iff hstr ho hsd T e).mpr h)

/-- On external port darts (`∈ T.edgeSet`), `dualTreeContourPerm` reflects at `e.fst` via
`dualVertRotPerm`. -/
theorem dualTreeContourPerm_apply_of_mem (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) {T : SimpleGraph V} {e : Φ.dualGraph.Dart}
    (h : (Φ.dualDartEquiv hstr ho hsd e).edge ∈ T.edgeSet) :
    Φ.dualTreeContourPerm hstr ho hsd T e = Φ.dualVertRotPerm hstr ho hsd e :=
  ribbonContourPerm_apply_of_notMem _
    (mt (Φ.dualComplSpanningTree_edge_mem_iff hstr ho hsd T e).mp (not_not.mpr h))

/-- Along a dual tree dart (`∉ T.edgeSet`), `dualTreeContourPerm` fixes the primal source vertex
`(dualDartEquiv e).fst`. -/
theorem dualDartEquiv_fst_dualTreeContourPerm_of_notMem (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    {e : Φ.dualGraph.Dart} (h : (Φ.dualDartEquiv hstr ho hsd e).edge ∉ T.edgeSet) :
    (Φ.dualDartEquiv hstr ho hsd (Φ.dualTreeContourPerm hstr ho hsd T e)).fst =
      (Φ.dualDartEquiv hstr ho hsd e).fst := by
  rw [dualTreeContourPerm_apply_of_notMem Φ hstr ho hsd h, dualDartEquiv_dualVertRotPerm_symm,
    vertexRotPerm_fst]

/-- Along an external port dart (`∈ T.edgeSet`), `dualTreeContourPerm` advances the primal vertex
from `(dualDartEquiv e).fst` to `(dualDartEquiv e).snd` across the primal tree edge. -/
theorem dualDartEquiv_fst_dualTreeContourPerm_of_mem (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    {e : Φ.dualGraph.Dart} (h : (Φ.dualDartEquiv hstr ho hsd e).edge ∈ T.edgeSet) :
    (Φ.dualDartEquiv hstr ho hsd (Φ.dualTreeContourPerm hstr ho hsd T e)).fst =
      (Φ.dualDartEquiv hstr ho hsd e).snd := by
  rw [dualTreeContourPerm_apply_of_mem Φ hstr ho hsd h, dualDartEquiv_dualVertRotPerm,
    vertexRotPerm_fst]; rfl

private lemma finite_dualDart (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) : Finite Φ.dualGraph.Dart := by
  have _ : Finite G.Dart := Φ.finite_dart
  exact Finite.of_equiv G.Dart (Φ.dualDartEquiv hstr ho hsd).symm

private lemma exists_dualDart_fst (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (u : Φ.Face) : ∃ e : Φ.dualGraph.Dart, e.fst = u := by
  let i₀ : Fin (Φ.sides u) := ⟨0, Φ.sides_pos u⟩
  exact ⟨(Φ.dualDartEquiv hstr ho hsd).symm (Φ.side u i₀),
    (Φ.dualDartEquiv_symm_fst hstr ho hsd _).trans (Φ.faceOfDart_side ho u i₀)⟩

/-- **Single-cycle theorem for ribbon-tree contours**: when `Φ.eulerChar = 2` and `T` is a
spanning tree of `G`, `Φ.dualTreeContourPerm hstr ho hsd T` acts as a single transitive cycle on
`Φ.dualGraph.Dart`. -/
theorem dualTreeContourPerm_sameCycle (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (hT_reach : T.Reachable = G.Reachable)
    (e₁ e₂ : Φ.dualGraph.Dart) :
    (Φ.dualTreeContourPerm hstr ho hsd T).SameCycle e₁ e₂ := by
  have _ : Finite Φ.dualGraph.Dart := Φ.finite_dualDart hstr ho hsd
  exact ribbonContourPerm_sameCycle_of_isTree
    (Φ.dualVertRotPerm_fst hstr ho hsd)
    (fun _ _ h ↦ (Φ.dualVertRotPerm_sameCycle_iff hstr ho hsd).mpr h)
    (Φ.exists_dualDart_fst hstr ho hsd)
    (Φ.dualComplSpanningTree_le hstr ho hsd T)
    (Φ.dualComplSpanningTree_isTree hstr ho hχ hsd hT_le hT_acyc hT_reach)
    e₁ e₂

/-- The minimal period of `Φ.dualTreeContourPerm` at every dual dart equals
`Nat.card Φ.dualGraph.Dart`. -/
@[simp, grind =] theorem dualTreeContourPerm_minimalPeriod (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual)
    {T : SimpleGraph V} (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic)
    (hT_reach : T.Reachable = G.Reachable) (e : Φ.dualGraph.Dart) :
    Function.minimalPeriod (Φ.dualTreeContourPerm hstr ho hsd T) e =
      Nat.card Φ.dualGraph.Dart := by
  have _ : Finite Φ.dualGraph.Dart := Φ.finite_dualDart hstr ho hsd
  exact (Φ.dualTreeContourPerm hstr ho hsd T).minimalPeriod_eq_natCard_of_forall_sameCycle
    (Φ.dualTreeContourPerm_sameCycle hstr ho hχ hsd hT_le hT_acyc hT_reach e) e

/-- **Cyclic contour enumeration**: enumerates `Φ.dualGraph.Dart` by
`Fin (Nat.card Φ.dualGraph.Dart)` along the single cycle of `Φ.dualTreeContourPerm` starting at
a base dart `e₀`. -/
noncomputable def dualTreeContourEquiv (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (hT_reach : T.Reachable = G.Reachable)
    (e₀ : Φ.dualGraph.Dart) : Fin (Nat.card Φ.dualGraph.Dart) ≃ Φ.dualGraph.Dart := by
  have _ : Finite Φ.dualGraph.Dart := Φ.finite_dualDart hstr ho hsd
  let _ : Fintype Φ.dualGraph.Dart := Fintype.ofFinite _
  let σ := Φ.dualTreeContourPerm hstr ho hsd T
  have hmin : Function.minimalPeriod σ e₀ = Nat.card Φ.dualGraph.Dart :=
    Φ.dualTreeContourPerm_minimalPeriod hstr ho hχ hsd hT_le hT_acyc hT_reach e₀
  have hinj : Function.Injective (fun i : Fin (Nat.card Φ.dualGraph.Dart) ↦ (σ ^ (i : ℕ)) e₀) := by
    have hlt_le : ∀ {a b : ℕ}, a < Function.minimalPeriod σ e₀ → b < Function.minimalPeriod σ e₀ →
        a ≤ b → (σ ^ a) e₀ = (σ ^ b) e₀ → a = b := by
      intro a b _ hb hab heq
      have hsub : (σ ^ (b - a)) e₀ = e₀ := by
        apply (σ ^ a).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, heq]
      have hdvd : Function.minimalPeriod σ e₀ ∣ (b - a) :=
        (Function.isPeriodicPt_iff_minimalPeriod_dvd).mp hsub
      rcases eq_or_ne (b - a) 0 with h0 | hne
      · omega
      · exfalso
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
        omega
    intro i j hij
    have hi : (i : ℕ) < Function.minimalPeriod σ e₀ := by rw [hmin]; exact i.2
    have hj : (j : ℕ) < Function.minimalPeriod σ e₀ := by rw [hmin]; exact j.2
    rcases le_total (i : ℕ) (j : ℕ) with hle | hle
    · exact Fin.ext (hlt_le hi hj hle hij)
    · exact Fin.ext (hlt_le hj hi hle hij.symm).symm
  refine Equiv.ofBijective (fun i ↦ (σ ^ (i : ℕ)) e₀)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩)
  rw [Fintype.card_fin, Nat.card_eq_fintype_card]

@[simp, grind =] theorem dualTreeContourEquiv_apply (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual)
    {T : SimpleGraph V} (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic)
    (hT_reach : T.Reachable = G.Reachable) (e₀ : Φ.dualGraph.Dart)
    (i : Fin (Nat.card Φ.dualGraph.Dart)) :
    Φ.dualTreeContourEquiv hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ i =
      (Φ.dualTreeContourPerm hstr ho hsd T ^ (i : ℕ)) e₀ := by rfl

/-- **Contour index equivalence**: inverse of `Φ.dualTreeContourEquiv`, assigning to each dual dart
its position in `Fin (Nat.card Φ.dualGraph.Dart)` along the contour starting at `e₀`. -/
noncomputable def dualTreeContourIdx (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (hT_reach : T.Reachable = G.Reachable)
    (e₀ : Φ.dualGraph.Dart) : Φ.dualGraph.Dart ≃ Fin (Nat.card Φ.dualGraph.Dart) :=
  (Φ.dualTreeContourEquiv hstr ho hχ hsd hT_le hT_acyc hT_reach e₀).symm

theorem dualTreeContourIdx_def (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (hT_reach : T.Reachable = G.Reachable)
    (e₀ : Φ.dualGraph.Dart) :
    Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ =
      (Φ.dualTreeContourEquiv hstr ho hχ hsd hT_le hT_acyc hT_reach e₀).symm := by rfl

@[grind =] theorem dualTreeContourEquiv_dualTreeContourIdx (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual)
    {T : SimpleGraph V} (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic)
    (hT_reach : T.Reachable = G.Reachable) (e₀ e : Φ.dualGraph.Dart) :
    Φ.dualTreeContourEquiv hstr ho hχ hsd hT_le hT_acyc hT_reach e₀
        (Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ e) = e :=
  Equiv.apply_symm_apply _ _

@[grind =] theorem dualTreeContourIdx_dualTreeContourEquiv (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual)
    {T : SimpleGraph V} (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic)
    (hT_reach : T.Reachable = G.Reachable) (e₀ : Φ.dualGraph.Dart)
    (i : Fin (Nat.card Φ.dualGraph.Dart)) :
    Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀
        (Φ.dualTreeContourEquiv hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ i) = i :=
  Equiv.symm_apply_apply _ _

/-- **Non-crossing theorem for external port darts**: along the cyclic contour starting at any base
dart `e₀`, for any two external port darts `a, b` crossing distinct primal tree edges of `T` with
`idx a < idx a.symm`, `b` lies strictly between `a` and `a.symm` if and only if `b.symm` lies
strictly between `a` and `a.symm`. -/
theorem dualTreeContourPerm_ports_noncrossing (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (hT_reach : T.Reachable = G.Reachable)
    (e₀ : Φ.dualGraph.Dart) {a b : Φ.dualGraph.Dart}
    (ha : (Φ.dualDartEquiv hstr ho hsd a).edge ∈ T.edgeSet)
    (hb : (Φ.dualDartEquiv hstr ho hsd b).edge ∈ T.edgeSet)
    (hne : a.edge ≠ b.edge)
    (ha_lt : Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ a <
      Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ a.symm) :
    let idx := Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀
    (idx a < idx b ∧ idx b < idx a.symm) ↔ (idx a < idx b.symm ∧ idx b.symm < idx a.symm) := by
  intro idx
  let seq := Φ.dualTreeContourEquiv hstr ho hχ hsd hT_le hT_acyc hT_reach e₀
  let σ := Φ.dualTreeContourPerm hstr ho hsd T
  let ap := Φ.dualDartEquiv hstr ho hsd a
  let bp := Φ.dualDartEquiv hstr ho hsd b
  let vOf : Φ.dualGraph.Dart → V := fun e ↦ (Φ.dualDartEquiv hstr ho hsd e).fst
  have hap_adj : T.Adj ap.fst ap.snd := T.mem_edgeSet.mp ha
  let T' := T.deleteEdges {ap.edge}
  have hnot_reach : ¬ T'.Reachable ap.snd ap.fst :=
    not_reachable_deleteEdges_of_isAcyclic hT_acyc hap_adj
  let A : Set V := {x | T'.Reachable ap.snd x}
  have hsnd_mem : ap.snd ∈ A := Reachable.refl _
  have hfst_notMem : ap.fst ∉ A := hnot_reach
  have hstep_inv : ∀ e : Φ.dualGraph.Dart, e ≠ a → e ≠ a.symm →
      (vOf (σ e) ∈ A ↔ vOf e ∈ A) := fun e hea heas ↦ by
    let d := Φ.dualDartEquiv hstr ho hsd e
    by_cases hdT : d.edge ∈ T.edgeSet
    · have hde_ne : d.edge ≠ ap.edge := fun heq ↦ by
        rcases dart_eq_or_symm_of_edge_eq heq with h1 | h1
        · exact hea ((Φ.dualDartEquiv hstr ho hsd).injective h1)
        · exact heas ((Φ.dualDartEquiv hstr ho hsd).injective
            (h1.trans (Φ.dualDartEquiv_map_symm hstr ho hsd a).symm))
      have hadj' : T'.Adj d.fst d.snd := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨T.mem_edgeSet.mp hdT, hde_ne⟩
      change (Φ.dualDartEquiv hstr ho hsd (σ e)).fst ∈ A ↔ d.fst ∈ A
      rw [Φ.dualDartEquiv_fst_dualTreeContourPerm_of_mem hstr ho hsd hdT]
      exact ⟨fun h ↦ h.trans hadj'.symm.reachable, fun h ↦ h.trans hadj'.reachable⟩
    · change (Φ.dualDartEquiv hstr ho hsd (σ e)).fst ∈ A ↔ d.fst ∈ A
      rw [Φ.dualDartEquiv_fst_dualTreeContourPerm_of_notMem hstr ho hsd hdT]
  let N := Nat.card Φ.dualGraph.Dart
  have hseq_step : ∀ (k : ℕ) (hk : k + 1 < N),
      seq ⟨k + 1, hk⟩ = σ (seq ⟨k, Nat.lt_of_succ_lt hk⟩) := fun k hk ↦ by
    change (σ ^ (k + 1)) e₀ = σ ((σ ^ k) e₀)
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hwalk_inv : ∀ (p q : ℕ) (hq : q < N) (hpq : p ≤ q),
      (∀ r (hr : r < N), p ≤ r → r < q → r ≠ (idx a).1 ∧ r ≠ (idx a.symm).1) →
      (vOf (seq ⟨q, hq⟩) ∈ A ↔ vOf (seq ⟨p, lt_of_le_of_lt hpq hq⟩) ∈ A) := by
    intro p q; induction q with
    | zero =>
      intro hq hpq _
      have hp0 : p = 0 := by omega
      subst hp0; exact Iff.rfl
    | succ q ih =>
      intro hq hpq hno
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact Iff.rfl
      · have hqN : q < N := Nat.lt_of_succ_lt hq
        obtain ⟨hne1, hne2⟩ := hno q hqN (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self q)
        have hea : seq ⟨q, hqN⟩ ≠ a := fun h ↦ hne1 <| by
          have h1 : idx (seq ⟨q, hqN⟩) = idx a := congrArg idx h
          have h2 : idx (seq ⟨q, hqN⟩) = ⟨q, hqN⟩ :=
            Φ.dualTreeContourIdx_dualTreeContourEquiv hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ _
          exact congrArg Fin.val (h2.symm.trans h1)
        have heas : seq ⟨q, hqN⟩ ≠ a.symm := fun h ↦ hne2 <| by
          have h1 : idx (seq ⟨q, hqN⟩) = idx a.symm := congrArg idx h
          have h2 : idx (seq ⟨q, hqN⟩) = ⟨q, hqN⟩ :=
            Φ.dualTreeContourIdx_dualTreeContourEquiv hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ _
          exact congrArg Fin.val (h2.symm.trans h1)
        rw [hseq_step q hq, hstep_inv _ hea heas]
        exact ih hqN (Nat.le_of_lt_succ hlt) fun r hr hpr hrq ↦ hno r hr hpr (by omega)
  have hA_iff : ∀ m : Fin N, (idx a < m ∧ m ≤ idx a.symm) ↔ vOf (seq m) ∈ A := fun m ↦ by
    have ha_seq : seq (idx a) = a :=
      Φ.dualTreeContourEquiv_dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ a
    have has_seq : seq (idx a.symm) = a.symm :=
      Φ.dualTreeContourEquiv_dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ a.symm
    by_cases hm1 : m ≤ idx a
    · refine ⟨fun h ↦ absurd hm1 (not_le.mpr h.1), fun hmA ↦ ?_⟩
      have hiff := hwalk_inv m.1 (idx a).1 (idx a).2 hm1 fun r _ _ hr ↦
        ⟨by omega, by have : (idx a).1 < (idx a.symm).1 := ha_lt; omega⟩
      have haA : vOf a ∈ A := by
        rw [← ha_seq]; exact hiff.mpr hmA
      exact absurd haA hfst_notMem
    · push Not at hm1
      by_cases hm2 : m ≤ idx a.symm
      · refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨hm1, hm2⟩⟩
        have ha1_lt : (idx a).1 + 1 < N := by
          have := (idx a.symm).2; have : (idx a).1 < (idx a.symm).1 := ha_lt; omega
        have hiff := hwalk_inv ((idx a).1 + 1) m.1 m.2 (by exact hm1) fun r _ h1 h2 ↦
          ⟨by omega, by have : m.1 ≤ (idx a.symm).1 := hm2; omega⟩
        rw [hiff, hseq_step (idx a).1 ha1_lt,
          show (⟨(idx a).1, Nat.lt_of_succ_lt ha1_lt⟩ : Fin N) = idx a from rfl, ha_seq]
        change (Φ.dualDartEquiv hstr ho hsd (σ a)).fst ∈ A
        rw [Φ.dualDartEquiv_fst_dualTreeContourPerm_of_mem hstr ho hsd ha]
        exact hsnd_mem
      · push Not at hm2
        refine ⟨fun h ↦ absurd h.2 (not_le.mpr hm2), fun hmA ↦ ?_⟩
        have has1_lt : (idx a.symm).1 + 1 < N := by
          have := m.2; have : (idx a.symm).1 < m.1 := hm2; omega
        have hiff := hwalk_inv ((idx a.symm).1 + 1) m.1 m.2 (by exact hm2) fun r _ h1 _ ↦
          ⟨by have : (idx a).1 < (idx a.symm).1 := ha_lt; omega, by omega⟩
        have hstep_as : vOf (seq ⟨(idx a.symm).1 + 1, has1_lt⟩) ∈ A := hiff.mp hmA
        rw [hseq_step (idx a.symm).1 has1_lt,
          show (⟨(idx a.symm).1, Nat.lt_of_succ_lt has1_lt⟩ : Fin N) = idx a.symm from rfl,
          has_seq] at hstep_as
        have has_T : (Φ.dualDartEquiv hstr ho hsd a.symm).edge ∈ T.edgeSet := by
          rw [Φ.dualDartEquiv_map_symm, Dart.edge_symm]; exact ha
        change (Φ.dualDartEquiv hstr ho hsd (σ a.symm)).fst ∈ A at hstep_as
        rw [Φ.dualDartEquiv_fst_dualTreeContourPerm_of_mem hstr ho hsd has_T,
          Φ.dualDartEquiv_map_symm] at hstep_as
        exact absurd hstep_as hfst_notMem
  have hbp_ne_ap : bp.edge ≠ ap.edge := fun heq ↦ hne.symm <| by
    rcases dart_eq_or_symm_of_edge_eq heq with h1 | h1
    · exact congrArg Dart.edge ((Φ.dualDartEquiv hstr ho hsd).injective h1)
    · have h2 := (Φ.dualDartEquiv hstr ho hsd).injective
        (h1.trans (Φ.dualDartEquiv_map_symm hstr ho hsd a).symm)
      exact (congrArg Dart.edge h2).trans (Dart.edge_symm a)
  have hbp_adj' : T'.Adj bp.fst bp.snd := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨T.mem_edgeSet.mp hb, hbp_ne_ap⟩
  have hvb_iff : vOf b ∈ A ↔ vOf b.symm ∈ A := by
    change bp.fst ∈ A ↔ (Φ.dualDartEquiv hstr ho hsd b.symm).fst ∈ A
    rw [Φ.dualDartEquiv_map_symm]
    exact ⟨fun h ↦ h.trans hbp_adj'.reachable, fun h ↦ h.trans hbp_adj'.symm.reachable⟩
  have hb_ne_as : idx b ≠ idx a.symm := fun heq ↦ hne <| by
    have he := idx.injective heq
    exact ((congrArg Dart.edge he).trans (Dart.edge_symm a)).symm
  have hbs_ne_as : idx b.symm ≠ idx a.symm := fun heq ↦ hne <| by
    have he := congrArg Dart.symm (idx.injective heq)
    simp only [Dart.symm_symm] at he
    exact congrArg Dart.edge he.symm
  have hb_seq : seq (idx b) = b :=
    Φ.dualTreeContourEquiv_dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ b
  have hbs_seq : seq (idx b.symm) = b.symm :=
    Φ.dualTreeContourEquiv_dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ b.symm
  have h1 : (idx a < idx b ∧ idx b < idx a.symm) ↔ vOf b ∈ A := by
    have hA_b := hA_iff (idx b); rw [hb_seq] at hA_b
    exact ⟨fun h ↦ hA_b.mp ⟨h.1, h.2.le⟩,
      fun h ↦ ⟨(hA_b.mpr h).1, lt_of_le_of_ne (hA_b.mpr h).2 hb_ne_as⟩⟩
  have h2 : (idx a < idx b.symm ∧ idx b.symm < idx a.symm) ↔ vOf b.symm ∈ A := by
    have hA_bs := hA_iff (idx b.symm); rw [hbs_seq] at hA_bs
    exact ⟨fun h ↦ hA_bs.mp ⟨h.1, h.2.le⟩,
      fun h ↦ ⟨(hA_bs.mpr h).1, lt_of_le_of_ne (hA_bs.mpr h).2 hbs_ne_as⟩⟩
  exact h1.trans (hvb_iff.trans h2.symm)

/-- Oriented non-crossing corollary: if `idx a < idx a.symm`, `idx a < idx b`, and
`idx b < idx a.symm`, then `idx b.symm < idx a.symm`. -/
theorem dualTreeContourPerm_ports_lt_symm (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual) {T : SimpleGraph V}
    (hT_le : T ≤ G) (hT_acyc : T.IsAcyclic) (hT_reach : T.Reachable = G.Reachable)
    (e₀ : Φ.dualGraph.Dart) {a b : Φ.dualGraph.Dart}
    (ha : (Φ.dualDartEquiv hstr ho hsd a).edge ∈ T.edgeSet)
    (hb : (Φ.dualDartEquiv hstr ho hsd b).edge ∈ T.edgeSet)
    (hne : a.edge ≠ b.edge)
    (ha_lt : Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ a <
      Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ a.symm)
    (hab : Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ a <
      Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ b)
    (hba : Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ b <
      Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ a.symm) :
    Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ b.symm <
      Φ.dualTreeContourIdx hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ a.symm :=
  ((Φ.dualTreeContourPerm_ports_noncrossing hstr ho hχ hsd hT_le hT_acyc hT_reach e₀ ha hb hne
    ha_lt).mp ⟨hab, hba⟩).2

end RibbonTreeContour

end SurfaceEmbedding

section ConcreteWitnesses

/-- Positive and negative `[Nontrivial]` witnesses on the oriented planar triangulation of $K_4$:
for the spanning star tree `T` at vertex `0`, the dual complementary graph is a tree and
`dualTreeContourPerm` is a single transitive `12`-cycle on `Φ.dualGraph.Dart`; whereas for the
disconnected empty forest `⊥`, `dualTreeContourPerm` fails to be a single cycle. -/
theorem exists_k4_dualRibbonTree_witnesses :
    ∃ (Φ : (⊤ : SimpleGraph (Fin 4)).SurfaceEmbedding.{0, 0})
      (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
      (T : SimpleGraph (Fin 4)),
      Φ.IsOrientedPlanarTriangulation ∧
      Nat.card Φ.dualGraph.Dart = 12 ∧
      T ≤ ⊤ ∧ T.IsTree ∧
      (Φ.dualComplSpanningTree hstr ho hsd T).IsTree ∧
      (∀ e₁ e₂ : Φ.dualGraph.Dart, (Φ.dualTreeContourPerm hstr ho hsd T).SameCycle e₁ e₂) ∧
      ¬ (∀ e₁ e₂ : Φ.dualGraph.Dart,
        (Φ.dualTreeContourPerm hstr ho hsd ⊥).SameCycle e₁ e₂) := by
  let mkD (a b : Fin 4) (h : a ≠ b) : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(a, b), h⟩
  let sideFn : Fin 4 → Fin 3 → (⊤ : SimpleGraph (Fin 4)).Dart
    | 0, 0 => mkD 1 2 (by decide) | 0, 1 => mkD 2 3 (by decide) | 0, 2 => mkD 3 1 (by decide)
    | 1, 0 => mkD 0 3 (by decide) | 1, 1 => mkD 3 2 (by decide) | 1, 2 => mkD 2 0 (by decide)
    | 2, 0 => mkD 0 1 (by decide) | 2, 1 => mkD 1 3 (by decide) | 2, 2 => mkD 3 0 (by decide)
    | 3, 0 => mkD 0 2 (by decide) | 3, 1 => mkD 2 1 (by decide) | 3, 2 => mkD 1 0 (by decide)
  let C : PolygonalComplex.{0, 0, 0} :=
    { graph := (⊤ : SimpleGraph (Fin 4)).toSerreGraph, Face := Fin 4, sides := fun _ ↦ 3,
      sides_pos := fun _ ↦ by decide, side := sideFn,
      tgt_side := fun f k ↦ by fin_cases f <;> fin_cases k <;> rfl }
  have hbij : Function.Bijective C.outgoing := by
    let mk (a : Fin 4) (b : Fin 3) : C.Corner := ⟨a, b⟩
    let inv : (⊤ : SimpleGraph (Fin 4)).Dart → C.Corner
      | ⟨(1, 2), _⟩ => mk 0 0 | ⟨(2, 3), _⟩ => mk 0 1 | ⟨(3, 1), _⟩ => mk 0 2
      | ⟨(0, 3), _⟩ => mk 1 0 | ⟨(3, 2), _⟩ => mk 1 1 | ⟨(2, 0), _⟩ => mk 1 2
      | ⟨(0, 1), _⟩ => mk 2 0 | ⟨(1, 3), _⟩ => mk 2 1 | ⟨(3, 0), _⟩ => mk 2 2
      | ⟨(0, 2), _⟩ => mk 3 0 | ⟨(2, 1), _⟩ => mk 3 1 | ⟨(1, 0), _⟩ => mk 3 2
      | ⟨(0, 0), h⟩ | ⟨(1, 1), h⟩ | ⟨(2, 2), h⟩ | ⟨(3, 3), h⟩ => (h rfl).elim
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · rintro ⟨(f : Fin 4), (k : Fin 3)⟩; rw [C.outgoing_def]
      match f, k with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl
    · rintro ⟨⟨(u : Fin 4), (w : Fin 4)⟩, hne⟩; rw [C.outgoing_def]
      match u, w with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hne rfl).elim
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => rfl
  have _ : Finite C.Face := inferInstanceAs (Finite (Fin 4))
  have _ : Finite C.Corner := inferInstance
  have hsc : ∀ e : C.graph.E, C.sideCount e = 1 := fun e ↦ by
    rw [C.sideCount_def]; obtain ⟨c, hc⟩ := hbij.2 e
    have _ : Unique {x : C.Corner // C.outgoing x = e} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext (hbij.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  let Φ : (⊤ : SimpleGraph (Fin 4)).SurfaceEmbedding.{0, 0} :=
    { Face := Fin 4, sides := fun _ ↦ 3, sides_pos := fun _ ↦ by decide, side := sideFn,
      tgt_side := fun f k ↦ by fin_cases f <;> fin_cases k <;> rfl,
      connected := completeGraphFin4SurfaceEmbedding.connected,
      hasSurfaceLink := fun v ↦ by
        let v' : C.graph.V := v; change C.HasSurfaceLink v'; rw [C.hasSurfaceLink_iff]
        refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
          rw [C.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc]⟩
        have step {x : Fin 4} {a b : (C.vertexLink x).V} (f : Fin 4) (k : Fin 3)
            (hc : (sideFn f k).fst = x) (ha : a.1 = sideFn f k)
            (hb : b.1 = (sideFn f ((finRotate 3).symm k)).symm) :
            Nonempty ((C.vertexLink x).Path a b) :=
          C.nonempty_vertexLink_path ⟨⟨f, k⟩, (C.src_outgoing ⟨f, k⟩).symm.trans
            ((congrArg C.graph.src (C.outgoing_def ⟨f, k⟩)).trans hc)⟩
            (ha.trans (C.outgoing_def ⟨f, k⟩).symm)
            (hb.trans (congrArg C.graph.rev (C.incoming_def ⟨f, k⟩).symm))
        have mkC (x : Fin 4) (a : (C.vertexLink x).V)
            (h : ∀ b, Nonempty ((C.vertexLink x).Path a b)) : (C.vertexLink x).Connected :=
          (C.vertexLink x).connected_iff.mpr
            ⟨⟨a⟩, (C.vertexLink x).preconnected_of_forall_nonempty_path a h⟩
        have rp {x : Fin 4} (a : (C.vertexLink x).V) : Nonempty ((C.vertexLink x).Path a a) :=
          ⟨@Quiver.Path.nil _ (C.vertexLink x).toQuiver a⟩
        let vf : Fin 4 := v'; change (C.vertexLink vf).Connected
        match vf with
        | 0 => refine mkC 0 ⟨mkD 0 1 (by decide), rfl⟩ fun ⟨⟨⟨u, w⟩, hne⟩, hu⟩ ↦ ?_
               have : u = 0 := hu; subst this; match w with
               | 0 => exact (hne rfl).elim | 1 => exact rp _ | 3 => exact step 2 0 rfl rfl rfl
               | 2 => exact ⟨(step (b := ⟨mkD 0 3 (by decide), rfl⟩) 2 0 rfl rfl rfl).some.comp
                   (step 1 0 rfl rfl rfl).some⟩
        | 1 => refine mkC 1 ⟨mkD 1 2 (by decide), rfl⟩ fun ⟨⟨⟨u, w⟩, hne⟩, hu⟩ ↦ ?_
               have : u = 1 := hu; subst this; match w with
               | 1 => exact (hne rfl).elim | 2 => exact rp _ | 3 => exact step 0 0 rfl rfl rfl
               | 0 => exact ⟨(step (b := ⟨mkD 1 3 (by decide), rfl⟩) 0 0 rfl rfl rfl).some.comp
                   (step 2 1 rfl rfl rfl).some⟩
        | 2 => refine mkC 2 ⟨mkD 2 3 (by decide), rfl⟩ fun ⟨⟨⟨u, w⟩, hne⟩, hu⟩ ↦ ?_
               have : u = 2 := hu; subst this; match w with
               | 1 => exact step 0 1 rfl rfl rfl | 2 => exact (hne rfl).elim | 3 => exact rp _
               | 0 => exact ⟨(step (b := ⟨mkD 2 1 (by decide), rfl⟩) 0 1 rfl rfl rfl).some.comp
                   (step 3 1 rfl rfl rfl).some⟩
        | 3 => refine mkC 3 ⟨mkD 3 1 (by decide), rfl⟩ fun ⟨⟨⟨u, w⟩, hne⟩, hu⟩ ↦ ?_
               have : u = 3 := hu; subst this; match w with
               | 1 => exact rp _ | 2 => exact step 0 2 rfl rfl rfl | 3 => exact (hne rfl).elim
               | 0 => exact ⟨(step (b := ⟨mkD 3 2 (by decide), rfl⟩) 0 2 rfl rfl rfl).some.comp
                   (step 1 1 rfl rfl rfl).some⟩
      isClosed := isClosed_iff_forall_linkDegree_eq_two.mpr fun e ↦ by
        let e' : C.graph.E := e; change C.linkDegree e' = 2
        rw [C.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc] }
  have hstr : Φ.IsStrong := Φ.isStrong_iff.mpr fun (f : Fin 4) ↦
    ⟨le_rfl, fun (i j : Fin 3) hij ↦ by
      have h : (sideFn f i).fst = (sideFn f j).fst := hij
      fin_cases f <;> fin_cases i <;> fin_cases j <;> first | rfl | cases h⟩
  have htri : Φ.IsTriangulation := Φ.isTriangulation_iff.mpr ⟨hstr, fun _ ↦ rfl⟩
  have ho : Φ.IsConsistentOrientation := Φ.isConsistentOrientation_iff.mpr <| by
    rintro ⟨(f₁ : Fin 4), (k₁ : Fin 3)⟩ ⟨(f₂ : Fin 4), (k₂ : Fin 3)⟩ hne hgeom
    let e₁ : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.E := Φ.toSurfaceModel.outgoing ⟨f₁, k₁⟩
    let e₂ : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.E := Φ.toSurfaceModel.outgoing ⟨f₂, k₂⟩
    have hg : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toGeomEdge e₁ =
        (⊤ : SimpleGraph (Fin 4)).toSerreGraph.toGeomEdge e₂ := hgeom
    rcases (SerreGraph.toGeomEdge_eq_toGeomEdge_iff _).mp hg with heq | hrev
    · have h1 : (e₁ : (⊤ : SimpleGraph (Fin 4)).Dart) = sideFn f₁ k₁ :=
        Φ.toSurfaceModel.outgoing_def _
      have h2 : (e₂ : (⊤ : SimpleGraph (Fin 4)).Dart) = sideFn f₂ k₂ :=
        Φ.toSurfaceModel.outgoing_def _
      have hc : C.outgoing ⟨f₁, k₁⟩ = C.outgoing ⟨f₂, k₂⟩ := by
        rw [C.outgoing_def, C.outgoing_def]
        exact h1.symm.trans (heq.symm.trans h2)
      exact (hne (hbij.1 hc)).elim
    · exact hrev
  have hχ : Φ.eulerChar = 2 := by
    rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def]
    have hV : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V = 4 := Nat.card_fin 4
    have hF : Nat.card Φ.Face = 4 := Nat.card_fin 4
    have hE : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge = 6 := by
      rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet, ← SimpleGraph.coe_edgeFinset,
        Set.ncard_coe_finset]; decide
    change (Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V : ℤ) -
      Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge + Nat.card Φ.Face = 2
    rw [hV, hE, hF]; decide
  have hopt : Φ.IsOrientedPlanarTriangulation :=
    Φ.isOrientedPlanarTriangulation_iff.mpr ⟨htri, ho, hχ⟩
  have hsd : Φ.IsSimpleDual := Φ.isSimpleDual_of_four_le_card htri (by rw [Nat.card_fin])
  have hcard_dart : Nat.card Φ.dualGraph.Dart = 12 := by
    rw [Nat.card_congr (Φ.dualDartEquiv hstr ho hsd), Nat.card_eq_fintype_card]; decide
  let T : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ }
  have hT_le : T ≤ ⊤ := fun a b h ↦ by
    rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact hb.symm
    · exact ha
  have hT_pre : T.Preconnected := fun a b ↦ by
    have h0 : ∀ x : Fin 4, T.Reachable 0 x := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hx⟩)
    exact (h0 a).symm.trans (h0 b)
  have hT_conn : T.Connected := (SimpleGraph.connected_iff T).mpr ⟨hT_pre, ⟨0⟩⟩
  have hT_acyc : T.IsAcyclic := by
    apply (SimpleGraph.isAcyclic_iff_forall_adj_isBridge).mpr
    intro a b hab
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    have hdeg_leaf : ∀ x : Fin 4, x ≠ 0 → ∀ y : Fin 4,
        (T.deleteEdges {s(0, x)}).Adj x y → False := by
      intro x hx y hdel
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hdel
      rcases hdel.1 with ⟨h1, _⟩ | ⟨rfl, _⟩
      · exact hx h1
      · exact hdel.2 Sym2.eq_swap
    rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · obtain ⟨p⟩ := hreach.symm
      cases p with
      | nil => exact hb rfl
      | cons hadj _ => exact hdeg_leaf b hb _ hadj
    · rw [Sym2.eq_swap] at hreach
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => exact ha rfl
      | cons hadj _ => exact hdeg_leaf a ha _ hadj
  have hT_tree : T.IsTree := ⟨hT_conn, hT_acyc⟩
  have hT_reach : T.Reachable = (⊤ : SimpleGraph (Fin 4)).Reachable := by
    ext a b
    exact ⟨fun h ↦ h.mono hT_le, fun _ ↦ hT_pre a b⟩
  refine ⟨Φ, hstr, ho, hsd, T, hopt, hcard_dart, hT_le, hT_tree,
    Φ.dualComplSpanningTree_isTree hstr ho hχ hsd hT_le hT_acyc hT_reach,
    Φ.dualTreeContourPerm_sameCycle hstr ho hχ hsd hT_le hT_acyc hT_reach, ?_⟩
  intro hall
  let e₀ := (Φ.dualDartEquiv hstr ho hsd).symm (mkD 0 1 (by decide))
  let e₁ := (Φ.dualDartEquiv hstr ho hsd).symm (mkD 1 0 (by decide))
  have hsc₀₁ := hall e₀ e₁
  let fVert : Φ.dualGraph.Dart → Fin 4 := fun e ↦ (Φ.dualDartEquiv hstr ho hsd e).fst
  have hinv_bot : ∀ e : Φ.dualGraph.Dart,
      fVert (Φ.dualTreeContourPerm hstr ho hsd ⊥ e) = fVert e := fun e ↦
    Φ.dualDartEquiv_fst_dualTreeContourPerm_of_notMem hstr ho hsd (by simp)
  have heq := Equiv.Perm.SameCycle.apply_eq_of_apply_eq (f := fVert) hsc₀₁ hinv_bot
  simp only [fVert, e₀, e₁, Equiv.apply_symm_apply] at heq
  exact absurd heq (by decide)

end ConcreteWitnesses

end SimpleGraph
