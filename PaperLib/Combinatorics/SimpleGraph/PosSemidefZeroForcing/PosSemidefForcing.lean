module

public import PaperLib.Combinatorics.SimpleGraph.PosSemidefZeroForcing.PosSemidefRank
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Positive Semidefinite Zero Forcing Process, Nullity Bound, and Trees

Reusable Layer-3 foundations (under standard Lean axioms) for the positive semidefinite color
change rule, derived closure, sequential positive semidefinite forcing lists, the positive
semidefinite zero forcing number `Z_+(G)`, comparison with `Z(G)`, disjoint-sum additivity, the
fundamental upper bound `M_+^𝕜(G) ≤ Z_+(G)`, and exact evaluations on finite trees.

## Main declarations

- **Positive semidefinite zero forcing process**:
  - `PaperLib.SimpleGraph.PosSemidefForces`,
    `PaperLib.SimpleGraph.ZeroForces.posSemidefForces`,
    `PaperLib.SimpleGraph.posSemidefForcingStep`,
    `PaperLib.SimpleGraph.posSemidefForcingStep_mono`,
    `PaperLib.SimpleGraph.posSemidefForcingClosure`,
    `PaperLib.SimpleGraph.posSemidefForcingStep_iterate_natCard_eq_closure`,
    `PaperLib.SimpleGraph.posSemidefForcingStep_closure`,
    `PaperLib.SimpleGraph.IsPosSemidefZeroForcingSet`,
    `PaperLib.SimpleGraph.IsZeroForcingSet.isPosSemidefZeroForcingSet`.
- **Sequential lists, `Z_+(G)`, and disjoint sums**:
  - `PaperLib.SimpleGraph.IsPosSemidefForcingSeq`,
    `PaperLib.SimpleGraph.exists_isPosSemidefForcingSeq_of_isPosSemidefZeroForcingSet`,
    `PaperLib.SimpleGraph.posSemidefZeroForcingNumber`,
    `PaperLib.SimpleGraph.posSemidefZeroForcingNumber_le_zeroForcingNumber`,
    `PaperLib.SimpleGraph.posSemidefZeroForcingNumber_sum`.
- **Positive semidefinite nullity bound & trees**:
  - `PaperLib.SimpleGraph.posSemidefMaxNullity_le_posSemidefZeroForcingNumber`,
    `PaperLib.SimpleGraph.IsTree.isPosSemidefZeroForcingSet_singleton`,
    `PaperLib.SimpleGraph.IsTree.posSemidefZeroForcingNumber_eq_one`,
    `PaperLib.SimpleGraph.IsTree.posSemidefMaxNullity_eq_one`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139020411`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, vol. 244,
  Springer, 2007. DOI: `10.1007/978-1-84628-970-5`.
- S. M. Fallat and L. Hogben, *The minimum rank of symmetric matrices described by a graph:
  A survey*, Linear Algebra and its Applications (2007).
  DOI: `10.1016/j.laa.2007.05.036`.
- J. Ekstrand, C. Erickson, H. T. Hall, D. Hay, L. Hogben, R. Johnson, N. Kingsley, S. Osborne,
  T. Peters, J. Roat, A. Ross, D. D. Row, N. Warnberg, and M. Young, *Positive semidefinite zero
  forcing*, Linear Algebra and its Applications (2013).
  DOI: `10.1016/j.laa.2013.05.020`.
- S. Fallat, K. Meagher, and B. Yang, *On the complexity of the positive semidefinite zero
  forcing number*, Linear Algebra and its Applications (2015).
  DOI: `10.1016/j.laa.2015.03.011`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.Matrix
open scoped ComplexOrder

/-! ### 1. Positive Semidefinite Color Change Rule and Closure -/

section PosSemidefProcess

variable {V W : Type*}

/-- Vertex `u` **positive-semidefinite forces** `w` in `G` relative to black set `B` if `u ∈ B`,
`w ∉ B`, `G.Adj u w`, and `w` is the unique neighbor of `u` inside the connected component of `w`
in `G.induce Bᶜ`. -/
@[expose] def PosSemidefForces (G : SimpleGraph V) (B : Set V) (u w : V) : Prop :=
  u ∈ B ∧ ∃ hw : w ∉ B, G.Adj u w ∧
    ∀ (z : V) (hz : z ∉ B), (G.induce Bᶜ).Reachable ⟨w, hw⟩ ⟨z, hz⟩ → G.Adj u z → z = w

/-- Definitional unfolding of `PaperLib.SimpleGraph.PosSemidefForces`. -/
lemma posSemidefForces_def (G : SimpleGraph V) (B : Set V) (u w : V) :
    PosSemidefForces G B u w =
      (u ∈ B ∧ ∃ hw : w ∉ B, G.Adj u w ∧
        ∀ (z : V) (hz : z ∉ B), (G.induce Bᶜ).Reachable ⟨w, hw⟩ ⟨z, hz⟩ → G.Adj u z → z = w) :=
  rfl

/-- Every classical zero-forcing step is a positive-semidefinite forcing step. -/
theorem ZeroForces.posSemidefForces {G : SimpleGraph V} {B : Set V} {u w : V}
    (h : G.ZeroForces B u w) : PosSemidefForces G B u w :=
  ⟨h.1, h.2.1, h.2.2.1, fun z hz _ hadj ↦ h.2.2.2 z hadj hz⟩

private lemma induce_compl_reachable_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C)
    {x y : V} {hxC : x ∉ C} {hyC : y ∉ C}
    (hreach : (G.induce Cᶜ).Reachable ⟨x, hxC⟩ ⟨y, hyC⟩) :
    (G.induce Bᶜ).Reachable ⟨x, fun hxB ↦ hxC (hBC hxB)⟩ ⟨y, fun hyB ↦ hyC (hBC hyB)⟩ := by
  let emb : G.induce Cᶜ →g G.induce Bᶜ :=
    { toFun := fun a ↦ ⟨a.1, fun haB ↦ a.2 (hBC haB)⟩
      map_rel' := fun hadj ↦ hadj }
  obtain ⟨p⟩ := hreach
  exact ⟨p.map emb⟩

/-- One synchronous step of the positive semidefinite color change rule. -/
@[expose] def posSemidefForcingStep (G : SimpleGraph V) (B : Set V) : Set V :=
  B ∪ {w : V | ∃ u : V, PosSemidefForces G B u w}

/-- Definitional unfolding of `PaperLib.SimpleGraph.posSemidefForcingStep`. -/
lemma posSemidefForcingStep_def (G : SimpleGraph V) (B : Set V) :
    posSemidefForcingStep G B = B ∪ {w : V | ∃ u : V, PosSemidefForces G B u w} := rfl

/-- Membership criterion for `PaperLib.SimpleGraph.posSemidefForcingStep`. -/
@[simp, grind =]
lemma mem_posSemidefForcingStep (G : SimpleGraph V) (B : Set V) (w : V) :
    w ∈ posSemidefForcingStep G B ↔ w ∈ B ∨ ∃ u : V, PosSemidefForces G B u w := Iff.rfl

/-- The positive semidefinite forcing step of the empty set is empty. -/
@[simp]
lemma posSemidefForcingStep_empty (G : SimpleGraph V) : posSemidefForcingStep G ∅ = ∅ := by
  ext w; simp [PosSemidefForces]

/-- Every vertex set is contained in its single-step positive semidefinite forcing set. -/
lemma subset_posSemidefForcingStep (G : SimpleGraph V) (B : Set V) :
    B ⊆ posSemidefForcingStep G B := fun _ h ↦ Or.inl h

/-- Monotonicity of `PaperLib.SimpleGraph.posSemidefForcingStep`. -/
theorem posSemidefForcingStep_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C) :
    posSemidefForcingStep G B ⊆ posSemidefForcingStep G C := by
  rintro w (hwB | ⟨u, huB, hw_not_B, hadj, huniq⟩)
  · exact Or.inl (hBC hwB)
  · by_cases hwC : w ∈ C
    · exact Or.inl hwC
    · refine Or.inr ⟨u, hBC huB, hwC, hadj, fun z hzC hreach hadj_uz ↦ ?_⟩
      exact huniq z (fun hzB ↦ hzC (hBC hzB)) (induce_compl_reachable_mono hBC hreach) hadj_uz

/-- Classical `zeroForcingStep` is contained in `posSemidefForcingStep`. -/
theorem zeroForcingStep_subset_posSemidefForcingStep (G : SimpleGraph V) (B : Set V) :
    G.zeroForcingStep B ⊆ posSemidefForcingStep G B := by
  rintro w (hwB | ⟨u, hzf⟩)
  · exact Or.inl hwB
  · exact Or.inr ⟨u, ZeroForces.posSemidefForces hzf⟩

/-- The **positive semidefinite zero forcing closure** (derived set) of `B` in `G`. -/
@[expose] def posSemidefForcingClosure (G : SimpleGraph V) (B : Set V) : Set V :=
  ⋂₀ {C : Set V | B ⊆ C ∧ posSemidefForcingStep G C ⊆ C}

/-- Definitional unfolding of `PaperLib.SimpleGraph.posSemidefForcingClosure`. -/
lemma posSemidefForcingClosure_def (G : SimpleGraph V) (B : Set V) :
    posSemidefForcingClosure G B = ⋂₀ {C : Set V | B ⊆ C ∧ posSemidefForcingStep G C ⊆ C} := rfl

/-- Every vertex set is contained in its positive semidefinite forcing closure. -/
lemma subset_posSemidefForcingClosure (G : SimpleGraph V) (B : Set V) :
    B ⊆ posSemidefForcingClosure G B :=
  fun _ hv _ hC ↦ hC.1 hv

/-- Monotonicity of `PaperLib.SimpleGraph.posSemidefForcingClosure`. -/
lemma posSemidefForcingClosure_mono {G : SimpleGraph V} {B C : Set V} (hBC : B ⊆ C) :
    posSemidefForcingClosure G B ⊆ posSemidefForcingClosure G C :=
  fun _ hv D hD ↦ hv D ⟨hBC.trans hD.1, hD.2⟩

/-- The positive semidefinite forcing closure of `Set.univ` is `Set.univ`. -/
@[simp]
lemma posSemidefForcingClosure_univ (G : SimpleGraph V) :
    posSemidefForcingClosure G Set.univ = Set.univ :=
  Set.eq_univ_of_subset (subset_posSemidefForcingClosure G Set.univ) rfl

/-- The positive semidefinite forcing closure of the empty set is empty. -/
@[simp]
lemma posSemidefForcingClosure_empty (G : SimpleGraph V) :
    posSemidefForcingClosure G ∅ = ∅ := by
  refine Set.subset_empty_iff.mp fun v hv ↦ hv ∅ ⟨Set.empty_subset _, ?_⟩
  simp

/-- On a finite vertex set, iterating `posSemidefForcingStep` `Nat.card V` times reaches
`posSemidefForcingClosure`. -/
theorem posSemidefForcingStep_iterate_natCard_eq_closure [Finite V] (G : SimpleGraph V)
    (B : Set V) :
    (posSemidefForcingStep G)^[Nat.card V] B = posSemidefForcingClosure G B := by
  let f : ℕ → Set V := fun n ↦ (posSemidefForcingStep G)^[n] B
  have hf_sub : ∀ n, f n ⊆ f (n + 1) := fun n ↦ by
    simpa [f, Function.iterate_succ_apply'] using subset_posSemidefForcingStep G (f n)
  have hf_cl : ∀ n, f n ⊆ posSemidefForcingClosure G B := by
    intro n; induction n with
    | zero => exact subset_posSemidefForcingClosure G B
    | succ n ih =>
        intro v hv
        rw [posSemidefForcingClosure_def, Set.mem_sInter]
        intro C hC
        have hv' : v ∈ posSemidefForcingStep G (f n) := by
          simpa [f, Function.iterate_succ_apply'] using hv
        exact hC.2 (posSemidefForcingStep_mono
          (fun x hx ↦ Set.mem_sInter.mp (ih hx) C hC) hv')
  have hex_eq : ∃ k ≤ Nat.card V, f k = f (k + 1) := by
    by_contra hall
    push Not at hall
    have hlt_step : ∀ k ≤ Nat.card V, (f k).ncard < (f (k + 1)).ncard := fun k hk ↦
      Set.ncard_lt_ncard (lt_of_le_of_ne (hf_sub k) (hall k hk)) (Set.toFinite _)
    have hge : ∀ k ≤ Nat.card V + 1, k ≤ (f k).ncard := by
      intro k; induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hlt_step k (by omega)
          omega
    have hbad := hge (Nat.card V + 1) le_rfl
    have hle := Set.ncard_le_ncard (Set.subset_univ (f (Nat.card V + 1))) (Set.toFinite _)
    rw [Set.ncard_univ] at hle
    omega
  obtain ⟨k, hk, heq⟩ := hex_eq
  have hstep_fk : posSemidefForcingStep G (f k) = f k := by
    have h1 : f (k + 1) = posSemidefForcingStep G (f k) := Function.iterate_succ_apply' _ k B
    exact h1.symm.trans heq.symm
  have hstab : ∀ m ≥ k, f m = f k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
        have h1 : f (m + 1) = posSemidefForcingStep G (f m) := Function.iterate_succ_apply' _ m B
        rw [h1, ih, hstep_fk]
  have hN_eq : (posSemidefForcingStep G)^[Nat.card V] B = f k := hstab (Nat.card V) hk
  refine Set.Subset.antisymm (hf_cl (Nat.card V)) ?_
  have hB_fk : B ⊆ f k := by
    clear hN_eq hstab hstep_fk heq hk
    induction k with
    | zero => exact Set.Subset.rfl
    | succ j ih => exact ih.trans (hf_sub j)
  rw [hN_eq]
  intro v hv
  exact Set.mem_sInter.mp hv (f k) ⟨hB_fk, hstep_fk.le⟩

private lemma posSemidefForcingStep_iterate_eq_closure_of_le [Finite V] (G : SimpleGraph V)
    (B : Set V) {m : ℕ} (hm : Nat.card V ≤ m) :
    (posSemidefForcingStep G)^[m] B = posSemidefForcingClosure G B := by
  induction m, hm using Nat.le_induction with
  | base => exact posSemidefForcingStep_iterate_natCard_eq_closure G B
  | succ m _ ihm =>
      rw [Function.iterate_succ_apply', ihm]
      refine Set.Subset.antisymm ?_ (subset_posSemidefForcingStep G _)
      intro v hv
      rw [posSemidefForcingClosure_def, Set.mem_sInter]
      intro C hC
      exact hC.2 (posSemidefForcingStep_mono (fun x hx ↦ Set.mem_sInter.mp hx C hC) hv)

/-- `posSemidefForcingClosure` is a fixed point of `posSemidefForcingStep`. -/
theorem posSemidefForcingStep_closure (G : SimpleGraph V) (B : Set V) :
    posSemidefForcingStep G (posSemidefForcingClosure G B) = posSemidefForcingClosure G B := by
  refine Set.Subset.antisymm ?_ (subset_posSemidefForcingStep G _)
  intro v hv
  rw [posSemidefForcingClosure_def, Set.mem_sInter]
  intro C hC
  exact hC.2 (posSemidefForcingStep_mono (fun x hx ↦ Set.mem_sInter.mp hx C hC) hv)

/-- `posSemidefForcingStep G B ⊆ posSemidefForcingClosure G B`. -/
lemma posSemidefForcingStep_subset_closure (G : SimpleGraph V) (B : Set V) :
    posSemidefForcingStep G B ⊆ posSemidefForcingClosure G B := by
  intro v hv C hC
  exact hC.2 (posSemidefForcingStep_mono hC.1 hv)

/-- Idempotence of `PaperLib.SimpleGraph.posSemidefForcingClosure`. -/
theorem posSemidefForcingClosure_idem (G : SimpleGraph V) (B : Set V) :
    posSemidefForcingClosure G (posSemidefForcingClosure G B) = posSemidefForcingClosure G B :=
  Set.Subset.antisymm
    (fun _ hv ↦ hv _ ⟨Set.Subset.rfl, (posSemidefForcingStep_closure G B).le⟩)
    (subset_posSemidefForcingClosure G _)

/-- A vertex subset `X ⊆ V` is a **positive semidefinite zero forcing set** of `G` if its positive
semidefinite forcing closure equals `Set.univ`. -/
@[expose] def IsPosSemidefZeroForcingSet (G : SimpleGraph V) (X : Set V) : Prop :=
  posSemidefForcingClosure G X = Set.univ

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsPosSemidefZeroForcingSet`. -/
lemma isPosSemidefZeroForcingSet_def (G : SimpleGraph V) (X : Set V) :
    IsPosSemidefZeroForcingSet G X = (posSemidefForcingClosure G X = Set.univ) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsPosSemidefZeroForcingSet` via
`posSemidefForcingClosure`. -/
@[simp, grind =]
lemma isPosSemidefZeroForcingSet_iff (G : SimpleGraph V) (X : Set V) :
    IsPosSemidefZeroForcingSet G X ↔ posSemidefForcingClosure G X = Set.univ := Iff.rfl

/-- The entire vertex set is a positive semidefinite zero forcing set. -/
lemma isPosSemidefZeroForcingSet_univ (G : SimpleGraph V) :
    IsPosSemidefZeroForcingSet G Set.univ := by simp

/-- Every classical zero forcing set is a positive semidefinite zero forcing set. -/
theorem IsZeroForcingSet.isPosSemidefZeroForcingSet {G : SimpleGraph V} {Z : Set V}
    (hZ : G.IsZeroForcingSet Z) : IsPosSemidefZeroForcingSet G Z := by
  rw [isPosSemidefZeroForcingSet_iff]
  refine Set.eq_univ_of_forall fun v ↦ ?_
  have hsub : G.zeroForcingClosure Z ⊆ posSemidefForcingClosure G Z := by
    refine Set.iUnion_subset fun n ↦ ?_
    induction n with
    | zero => exact subset_posSemidefForcingClosure G Z
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (G.zeroForcingStep_mono ih).trans
          ((zeroForcingStep_subset_posSemidefForcingStep G _).trans
            (posSemidefForcingStep_closure G Z).le)
  rw [show G.zeroForcingClosure Z = Set.univ from hZ] at hsub
  exact hsub trivial

/-- Empty set is a positive semidefinite zero forcing set iff `V` is empty. -/
theorem isPosSemidefZeroForcingSet_empty_iff (G : SimpleGraph V) :
    IsPosSemidefZeroForcingSet G ∅ ↔ IsEmpty V := by
  simp [IsPosSemidefZeroForcingSet, Set.ext_iff, isEmpty_iff]

/-- Graph isomorphisms transport `PosSemidefForces`. -/
theorem Iso.posSemidefForces_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {B : Set V} {u w : V} :
    PosSemidefForces H (e '' B) (e u) (e w) ↔ PosSemidefForces G B u w := by
  have hmem : ∀ x : V, e x ∈ e '' B ↔ x ∈ B := fun x ↦ e.injective.mem_set_image
  have hreach_iff : ∀ {x y : V} (hx : x ∉ B) (hy : y ∉ B)
      (hex : e x ∉ e '' B) (hey : e y ∉ e '' B),
      (H.induce (e '' B)ᶜ).Reachable ⟨e x, hex⟩ ⟨e y, hey⟩ ↔
        (G.induce Bᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hex hey
    let f1 : G.induce Bᶜ →g H.induce (e '' B)ᶜ :=
      { toFun := fun a ↦ ⟨e a.1, fun hm ↦ a.2 ((hmem a.1).mp hm)⟩
        map_rel' := fun hadj ↦ e.map_adj_iff.mpr hadj }
    let f2 : H.induce (e '' B)ᶜ →g G.induce Bᶜ :=
      { toFun := fun b ↦ ⟨e.symm b.1, fun hm ↦ b.2 ⟨e.symm b.1, hm, e.apply_symm_apply b.1⟩⟩
        map_rel' := fun hadj ↦ e.symm.map_adj_iff.mpr hadj }
    refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨q⟩ ↦ ⟨q.map f1⟩⟩
    have hp := p.map f2
    have hfx : f2 ⟨e x, hex⟩ = ⟨x, hx⟩ := Subtype.ext (e.symm_apply_apply x)
    have hfy : f2 ⟨e y, hey⟩ = ⟨y, hy⟩ := Subtype.ext (e.symm_apply_apply y)
    exact ⟨hp.copy hfx hfy⟩
  rw [posSemidefForces_def, posSemidefForces_def, hmem u, e.map_adj_iff]
  constructor
  · rintro ⟨hu, hew, hadj, huniq⟩
    have hw : w ∉ B := fun h ↦ hew ⟨w, h, rfl⟩
    refine ⟨hu, hw, hadj, fun z hz hr hadj_uz ↦ e.injective ?_⟩
    have hez : e z ∉ e '' B := fun h ↦ hz ((hmem z).mp h)
    exact huniq (e z) hez ((hreach_iff hw hz hew hez).mpr hr) (e.map_adj_iff.mpr hadj_uz)
  · rintro ⟨hu, hw, hadj, huniq⟩
    have hew : e w ∉ e '' B := fun h ↦ hw ((hmem w).mp h)
    refine ⟨hu, hew, hadj, fun y hy hr hadj_uy ↦ ?_⟩
    set z : V := e.symm y
    have hy_eq : e z = y := e.apply_symm_apply y
    have hz : z ∉ B := fun h ↦ hy (hy_eq ▸ ⟨z, h, rfl⟩)
    have hez : e z ∉ e '' B := hy_eq.symm ▸ hy
    have hr' : (H.induce (e '' B)ᶜ).Reachable ⟨e w, hew⟩ ⟨e z, hez⟩ := by
      have hsub_eq : (⟨y, hy⟩ : ↑((e '' B)ᶜ : Set W)) = ⟨e z, hez⟩ := Subtype.ext hy_eq.symm
      exact hsub_eq ▸ hr
    have hzw := huniq z hz ((hreach_iff hw hz hew hez).mp hr')
      (e.map_adj_iff.mp (hy_eq.symm ▸ hadj_uy))
    rw [← hy_eq, hzw]

/-- Graph isomorphisms preserve `IsPosSemidefZeroForcingSet`. -/
theorem Iso.isPosSemidefZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (X : Set V) :
    IsPosSemidefZeroForcingSet H (e '' X) ↔ IsPosSemidefZeroForcingSet G X := by
  have hstep_img : ∀ B : Set V,
      posSemidefForcingStep H (e '' B) = e '' (posSemidefForcingStep G B) := by
    intro B
    ext y
    refine ⟨fun hy ↦ ?_, ?_⟩
    · rcases hy with ⟨x, hx, rfl⟩ | ⟨u', hu'⟩
      · exact ⟨x, Or.inl hx, rfl⟩
      · obtain ⟨u, _, rfl⟩ : ∃ u ∈ B, e u = u' := hu'.1
        have hy_eq : e (e.symm y) = y := e.apply_symm_apply y
        rw [← hy_eq, Iso.posSemidefForces_image_iff e] at hu'
        exact ⟨e.symm y, Or.inr ⟨u, hu'⟩, hy_eq⟩
    · rintro ⟨x, (hxB | ⟨u, hux⟩), rfl⟩
      · exact Or.inl ⟨x, hxB, rfl⟩
      · exact Or.inr ⟨e u, (Iso.posSemidefForces_image_iff e).mpr hux⟩
  have hcl_img :
      posSemidefForcingClosure H (e '' X) = e '' (posSemidefForcingClosure G X) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy
      refine Set.mem_sInter.mp hy (e '' posSemidefForcingClosure G X)
        ⟨Set.image_mono (subset_posSemidefForcingClosure G X), ?_⟩
      rw [hstep_img]
      rw [posSemidefForcingStep_closure]
    · rintro _ ⟨x, hx, rfl⟩ D hD
      have hX_pre : X ⊆ e ⁻¹' D := fun a ha ↦ hD.1 ⟨a, ha, rfl⟩
      have hcl_pre : posSemidefForcingStep G (e ⁻¹' D) ⊆ e ⁻¹' D := by
        intro a ha
        have him : e a ∈ e '' posSemidefForcingStep G (e ⁻¹' D) := ⟨a, ha, rfl⟩
        rw [← hstep_img] at him
        exact hD.2 (posSemidefForcingStep_mono (Set.image_preimage_subset e D) him)
      exact Set.mem_sInter.mp hx (e ⁻¹' D) ⟨hX_pre, hcl_pre⟩
  rw [isPosSemidefZeroForcingSet_iff, isPosSemidefZeroForcingSet_iff, hcl_img]
  exact ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦
      e.injective.mem_set_image.mp (h ▸ trivial),
    fun h ↦ by
      rw [h]; ext y
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩⟩

end PosSemidefProcess

/-! ### 2. Sequential Lists, `posSemidefZeroForcingNumber`, and Nullity Bound -/

section SequentialAndNullity

variable {V W : Type*}

/-- Sequential positive-semidefinite forcing list starting from `X`. -/
@[expose] def IsPosSemidefForcingSeq (G : SimpleGraph V) (X : Set V) (L : List (V × V)) : Prop :=
  ∀ i : Fin L.length, PosSemidefForces G (forcingPrefix X L i.1) (L[i]).1 (L[i]).2

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsPosSemidefForcingSeq`. -/
lemma isPosSemidefForcingSeq_def (G : SimpleGraph V) (X : Set V) (L : List (V × V)) :
    IsPosSemidefForcingSeq G X L =
      (∀ i : Fin L.length, PosSemidefForces G (forcingPrefix X L i.1) (L[i]).1 (L[i]).2) := rfl

/-- The empty list is a valid positive semidefinite forcing sequence from any initial set `X`. -/
@[simp]
lemma isPosSemidefForcingSeq_nil (G : SimpleGraph V) (X : Set V) :
    IsPosSemidefForcingSeq G X [] := fun i ↦ Fin.elim0 i

private lemma IsPosSemidefForcingSeq.append {G : SimpleGraph V} {X : Set V}
    {L₁ L₂ : List (V × V)} (h₁ : IsPosSemidefForcingSeq G X L₁)
    (h₂ : IsPosSemidefForcingSeq G (X ∪ {v | v ∈ L₁.map Prod.snd}) L₂) :
    IsPosSemidefForcingSeq G X (L₁ ++ L₂) := by
  intro ⟨i, hi⟩
  simp only [Fin.getElem_fin]
  by_cases hlt : i < L₁.length
  · have hpre : forcingPrefix X (L₁ ++ L₂) i = forcingPrefix X L₁ i := by
      simp [forcingPrefix_def, List.take_append_of_le_length hlt.le]
    have hp := h₁ ⟨i, hlt⟩
    simp only [Fin.getElem_fin] at hp
    simpa [hpre, List.getElem_append_left hlt] using hp
  · push Not at hlt
    have hi2 : i - L₁.length < L₂.length := by rw [List.length_append] at hi; omega
    have hpre : forcingPrefix X (L₁ ++ L₂) i =
        forcingPrefix (X ∪ {v | v ∈ L₁.map Prod.snd}) L₂ (i - L₁.length) := by
      ext x
      simp only [forcingPrefix_def, List.take_append, List.take_of_length_le hlt, List.map_append,
        List.mem_append, Set.mem_union, Set.mem_ofPred_eq, or_assoc]
    have hp := h₂ ⟨i - L₁.length, hi2⟩
    simp only [Fin.getElem_fin] at hp
    simpa [hpre, List.getElem_append_right hlt] using hp

/-- Every sequential positive-semidefinite forcing list has duplicate-free targets disjoint from
`X`. -/
theorem IsPosSemidefForcingSeq.nodup_and_disjoint {G : SimpleGraph V} {X : Set V}
    {L : List (V × V)} (hL : IsPosSemidefForcingSeq G X L) :
    (L.map Prod.snd).Nodup ∧ Disjoint X {v | v ∈ L.map Prod.snd} := by
  refine ⟨?_, Set.disjoint_left.mpr fun x hxX hmem ↦ ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    have hlt_imp : ∀ {x y : ℕ} (hx : x < L.length) (hy : y < L.length),
        x < y → L[x].2 ≠ L[y].2 := by
      intro x y hx hy hxy heq
      have hy_step := hL ⟨y, hy⟩
      simp only [Fin.getElem_fin] at hy_step
      exact hy_step.2.choose (heq ▸ Or.inr (List.mem_map.mpr
        ⟨L[x], List.mem_take_iff_getElem.mpr ⟨x, lt_min hxy hx, rfl⟩, rfl⟩))
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have haL : a < L.length := by simpa using ha
    have hbL : b < L.length := by simpa using hb
    simp only [List.getElem_map] at hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim (hlt_imp haL hbL hlt hab)
    · rfl
    · exact False.elim (hlt_imp hbL haL hgt hab.symm)
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.length_map] at hk
    simp only [List.getElem_map] at hget
    have hk_step := hL ⟨k, hk⟩
    simp only [Fin.getElem_fin] at hk_step
    exact hk_step.2.choose (hget ▸ Or.inl hxX)

/-- Every positive semidefinite zero forcing set in a finite graph admits a sequential positive
semidefinite forcing list covering `V \ X`. -/
theorem exists_isPosSemidefForcingSeq_of_isPosSemidefZeroForcingSet [Finite V]
    {G : SimpleGraph V} {X : Set V} (hX : IsPosSemidefZeroForcingSet G X) :
    ∃ L : List (V × V), IsPosSemidefForcingSeq G X L ∧ (L.map Prod.snd).Nodup ∧
      Disjoint X {v | v ∈ L.map Prod.snd} ∧ X ∪ {v | v ∈ L.map Prod.snd} = Set.univ ∧
      X.ncard + L.length = Nat.card V := by
  classical
  have hone_step : ∀ C : Set V, ∃ L : List (V × V),
      IsPosSemidefForcingSeq G C L ∧
        C ∪ {v | v ∈ L.map Prod.snd} = posSemidefForcingStep G C := by
    intro C
    set D : Set V := posSemidefForcingStep G C \ C
    let l : List V := (Set.toFinite D).toFinset.toList
    have hlnod : l.Nodup := Finset.nodup_toList _
    have hlmem : ∀ v, v ∈ l ↔ v ∈ D := fun v ↦ by simp [l]
    have hforce : ∀ v ∈ D, ∃ u, PosSemidefForces G C u v := fun v ⟨hs, hC⟩ ↦ hs.resolve_left hC
    let f : V → V := fun v ↦ if hv : v ∈ D then Classical.choose (hforce v hv) else v
    let L : List (V × V) := l.map fun v ↦ (f v, v)
    have hmap : L.map Prod.snd = l := by simp [L, Function.comp_def]
    refine ⟨L, fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · simp only [Fin.getElem_fin]
      have hi_l : i < l.length := by simpa [L] using hi
      have hli : l[i] ∈ D := (hlmem _).mp (List.getElem_mem hi_l)
      have hpf : PosSemidefForces G C (f l[i]) l[i] := by
        simpa [f, hli] using Classical.choose_spec (hforce l[i] hli)
      have hsubC : C ⊆ forcingPrefix C L i := fun _ h ↦ Or.inl h
      have hnot_pre : l[i] ∉ forcingPrefix C L i := by
        rintro (hC | htake)
        · exact hli.2 hC
        · simp only [L, List.map_take, List.map_map, Function.comp_def, List.map_id'] at htake
          obtain ⟨j, hj, hjeq⟩ := List.mem_take_iff_getElem.mp htake
          have hji : j = i := Fin.val_eq_of_eq <| (List.nodup_iff_injective_getElem.mp hlnod)
            (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, hi_l⟩) hjeq
          omega
      obtain ⟨huC, hwC, hadj, huniq⟩ := hpf
      simpa [L, List.getElem_map] using
        (show PosSemidefForces G (forcingPrefix C L i) (f l[i]) l[i] from
          ⟨hsubC huC, hnot_pre, hadj, fun z hz hr hadj_uz ↦
            huniq z (fun hzC ↦ hz (hsubC hzC))
              (induce_compl_reachable_mono hsubC hr) hadj_uz⟩)
    · ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq, hmap, hlmem, D, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hvC ↦ subset_posSemidefForcingStep G C hvC) (fun hvD ↦ hvD.1),
        fun hv ↦ by by_cases hvC : v ∈ C <;> simp [hv, hvC]⟩
  have hiter : ∀ n, ∃ L : List (V × V),
      IsPosSemidefForcingSeq G X L ∧
        X ∪ {v | v ∈ L.map Prod.snd} = (posSemidefForcingStep G)^[n] X := by
    intro n; induction n with
    | zero => exact ⟨[], isPosSemidefForcingSeq_nil G X, by simp⟩
    | succ n ih =>
        obtain ⟨L₁, hL₁, heq₁⟩ := ih
        obtain ⟨L₂, hL₂, heq₂⟩ := hone_step ((posSemidefForcingStep G)^[n] X)
        refine ⟨L₁ ++ L₂, hL₁.append (heq₁.symm ▸ hL₂), ?_⟩
        rw [Function.iterate_succ_apply', ← heq₂, ← heq₁]
        ext v; simp [or_assoc]
  obtain ⟨L, hL, huniv⟩ := hiter (Nat.card V)
  rw [posSemidefForcingStep_iterate_natCard_eq_closure G X, hX] at huniv
  obtain ⟨hnod, hdisj⟩ := hL.nodup_and_disjoint
  have hTcard : ({v | v ∈ L.map Prod.snd} : Set V).ncard = L.length := by
    have hset : ({v | v ∈ L.map Prod.snd} : Set V) = ((L.map Prod.snd).toFinset : Set V) := by
      ext; simp
    rw [hset,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod, List.length_map]
  refine ⟨L, hL, hnod, hdisj, huniv, ?_⟩
  rw [← hTcard, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), huniv,
    Set.ncard_univ]

/-- The **positive semidefinite zero forcing number** `Z_+(G)` of `G`: the minimum cardinality of a
positive semidefinite zero forcing set in `G`. -/
noncomputable def posSemidefZeroForcingNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ X : Set V, IsPosSemidefZeroForcingSet G X ∧ X.ncard = k}

/-- Definitional unfolding of `PaperLib.SimpleGraph.posSemidefZeroForcingNumber`. -/
lemma posSemidefZeroForcingNumber_def (G : SimpleGraph V) :
    posSemidefZeroForcingNumber G =
      sInf {k : ℕ | ∃ X : Set V, IsPosSemidefZeroForcingSet G X ∧ X.ncard = k} := by rfl

/-- Attainment of `PaperLib.SimpleGraph.posSemidefZeroForcingNumber`. -/
theorem exists_isPosSemidefZeroForcingSet_ncard_eq (G : SimpleGraph V) :
    ∃ X : Set V, IsPosSemidefZeroForcingSet G X ∧ X.ncard = posSemidefZeroForcingNumber G :=
  Nat.sInf_mem (s := {k : ℕ | ∃ X, IsPosSemidefZeroForcingSet G X ∧ X.ncard = k})
    ⟨Nat.card V, Set.univ, isPosSemidefZeroForcingSet_univ G, Set.ncard_univ V⟩

/-- Every positive semidefinite zero forcing set `X` bounds `posSemidefZeroForcingNumber G` by
`X.ncard`. -/
lemma posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet {G : SimpleGraph V}
    {X : Set V} (hX : IsPosSemidefZeroForcingSet G X) :
    posSemidefZeroForcingNumber G ≤ X.ncard :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- Lower-bound characterization of `PaperLib.SimpleGraph.posSemidefZeroForcingNumber`. -/
lemma le_posSemidefZeroForcingNumber_iff {G : SimpleGraph V} {k : ℕ} :
    k ≤ posSemidefZeroForcingNumber G ↔
      ∀ X : Set V, IsPosSemidefZeroForcingSet G X → k ≤ X.ncard := by
  refine ⟨fun hk _ hX ↦
    hk.trans (posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet hX),
    fun hall ↦ ?_⟩
  obtain ⟨X, hX, hcard⟩ := exists_isPosSemidefZeroForcingSet_ncard_eq G
  exact hcard ▸ hall X hX

/-- Graph isomorphisms preserve `posSemidefZeroForcingNumber`. -/
theorem Iso.posSemidefZeroForcingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    posSemidefZeroForcingNumber G = posSemidefZeroForcingNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Y, hY, hcard⟩ := exists_isPosSemidefZeroForcingSet_ncard_eq H
    have hX : IsPosSemidefZeroForcingSet G (e.symm '' Y) :=
      (Iso.isPosSemidefZeroForcingSet_image_iff e.symm Y).mpr hY
    exact (posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet hX).trans_eq
      ((Set.ncard_image_of_injective Y e.symm.injective).trans hcard)
  · obtain ⟨X, hX, hcard⟩ := exists_isPosSemidefZeroForcingSet_ncard_eq G
    have hY : IsPosSemidefZeroForcingSet H (e '' X) :=
      (Iso.isPosSemidefZeroForcingSet_image_iff e X).mpr hX
    exact (posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet hY).trans_eq
      ((Set.ncard_image_of_injective X e.injective).trans hcard)

/-- **Comparison with classical zero forcing**: `Z_+(G) ≤ Z(G)` for every graph `G`. -/
theorem posSemidefZeroForcingNumber_le_zeroForcingNumber (G : SimpleGraph V) :
    posSemidefZeroForcingNumber G ≤ G.zeroForcingNumber := by
  obtain ⟨Z, hZ, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  exact (posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet
    (IsZeroForcingSet.isPosSemidefZeroForcingSet hZ)).trans_eq hcard

/-- On any finite nonempty graph, `1 ≤ posSemidefZeroForcingNumber G`. -/
theorem one_le_posSemidefZeroForcingNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ posSemidefZeroForcingNumber G := by
  rw [le_posSemidefZeroForcingNumber_iff]
  intro X hX
  have hne : X.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    exact not_isEmpty_of_nonempty V ((isPosSemidefZeroForcingSet_empty_iff G).mp hX)
  exact Nat.succ_le_of_lt (Set.ncard_pos (Set.toFinite X) |>.mpr hne)

private lemma posSemidefForcingStep_sum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    (A : Set V) (B : Set W) :
    posSemidefForcingStep (G₁ ⊕g G₂) (Sum.inl '' A ∪ Sum.inr '' B) =
      Sum.inl '' (posSemidefForcingStep G₁ A) ∪ Sum.inr '' (posSemidefForcingStep G₂ B) := by
  ext z
  cases z with
  | inl v =>
      simp only [mem_posSemidefForcingStep, Set.mem_union, Set.mem_image, Sum.inl.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨u, hu_mem, hv_not, hadj, huniq⟩
        rcases u with u₁ | u₂
        · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
            reduceCtorEq, and_false, exists_false, or_false] at hu_mem hv_not
          refine ⟨u₁, hu_mem, hv_not, by simpa using hadj, fun x hx hr hadj_ux ↦ ?_⟩
          let emb : G₁.induce Aᶜ →g (G₁ ⊕g G₂).induce (Sum.inl '' A ∪ Sum.inr '' B)ᶜ :=
            { toFun := fun a ↦ ⟨Sum.inl a.1, by simp [show a.1 ∉ A from a.2]⟩
              map_rel' := fun h ↦ by simpa using h }
          obtain ⟨p⟩ := hr
          have hinj := huniq (Sum.inl x) (by simp [hx]) ⟨p.map emb⟩ (by simpa using hadj_ux)
          exact Sum.inl.inj hinj
        · simp at hadj
      · rintro ⟨u₁, huA, hvA, hadj, huniq⟩
        refine ⟨Sum.inl u₁, Or.inl ⟨u₁, huA, rfl⟩, by simp [hvA], by simpa using hadj, ?_⟩
        intro y hy hr hadj_uy
        cases y with
        | inl x =>
            have hxA : x ∉ A := fun h ↦ hy (Or.inl ⟨x, h, rfl⟩)
            have hreach₁ : (G₁.induce Aᶜ).Reachable ⟨v, hvA⟩ ⟨x, hxA⟩ := by
              obtain ⟨p⟩ := hr
              have hwalk : ∀ {s t : ↑((Sum.inl '' A ∪ Sum.inr '' B)ᶜ : Set (V ⊕ W))},
                  SimpleGraph.Walk ((G₁ ⊕g G₂).induce (Sum.inl '' A ∪ Sum.inr '' B)ᶜ) s t →
                  ∀ (x₁ x₂ : V) (hx₁ : x₁ ∉ A) (hx₂ : x₂ ∉ A),
                    s.1 = Sum.inl x₁ → t.1 = Sum.inl x₂ →
                    (G₁.induce Aᶜ).Reachable ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := by
                intro s t w
                induction w with
                | nil =>
                    intro x₁ x₂ hx₁ hx₂ hs ht
                    have heq : x₁ = x₂ := Sum.inl.inj (hs.symm.trans ht)
                    subst heq; exact SimpleGraph.Reachable.refl _
                | @cons a b c hab w_rest ih =>
                    intro x₁ x₂ hx₁ hx₂ ha hc
                    rcases b with ⟨b₁ | b₂, hb_mem⟩
                    · have hbA : b₁ ∉ A := fun h ↦ hb_mem (Or.inl ⟨b₁, h, rfl⟩)
                      have hadj₁ : G₁.Adj x₁ b₁ := by
                        have h' : (G₁ ⊕g G₂).Adj a.1 (Sum.inl b₁) := hab
                        rw [ha] at h'; simpa using h'
                      exact (SimpleGraph.Adj.reachable
                        (show (G₁.induce Aᶜ).Adj ⟨x₁, hx₁⟩ ⟨b₁, hbA⟩ from hadj₁)).trans
                        (ih b₁ x₂ hbA hx₂ rfl hc)
                    · have h' : (G₁ ⊕g G₂).Adj a.1 (Sum.inr b₂) := hab
                      rw [ha] at h'; simp at h'
              exact hwalk p v x hvA hxA rfl rfl
            exact congrArg Sum.inl (huniq x hxA hreach₁ (by simpa using hadj_uy))
        | inr _ => simp at hadj_uy
  | inr w =>
      simp only [mem_posSemidefForcingStep, Set.mem_union, Set.mem_image, Sum.inr.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, false_or]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨u, hu_mem, hw_not, hadj, huniq⟩
        rcases u with u₁ | u₂
        · simp at hadj
        · simp only [Set.mem_union, Set.mem_image, Sum.inr.injEq, exists_eq_right,
            reduceCtorEq, and_false, exists_false, false_or] at hu_mem hw_not
          refine ⟨u₂, hu_mem, hw_not, by simpa using hadj, fun x hx hr hadj_ux ↦ ?_⟩
          let emb : G₂.induce Bᶜ →g (G₁ ⊕g G₂).induce (Sum.inl '' A ∪ Sum.inr '' B)ᶜ :=
            { toFun := fun b ↦ ⟨Sum.inr b.1, by simp [show b.1 ∉ B from b.2]⟩
              map_rel' := fun h ↦ by simpa using h }
          obtain ⟨p⟩ := hr
          have hinj := huniq (Sum.inr x) (by simp [hx]) ⟨p.map emb⟩ (by simpa using hadj_ux)
          exact Sum.inr.inj hinj
      · rintro ⟨u₂, huB, hwB, hadj, huniq⟩
        refine ⟨Sum.inr u₂, Or.inr ⟨u₂, huB, rfl⟩, by simp [hwB], by simpa using hadj, ?_⟩
        intro y hy hr hadj_uy
        cases y with
        | inl _ => simp at hadj_uy
        | inr x =>
            have hxB : x ∉ B := fun h ↦ hy (Or.inr ⟨x, h, rfl⟩)
            have hreach₂ : (G₂.induce Bᶜ).Reachable ⟨w, hwB⟩ ⟨x, hxB⟩ := by
              obtain ⟨p⟩ := hr
              have hwalk : ∀ {s t : ↑((Sum.inl '' A ∪ Sum.inr '' B)ᶜ : Set (V ⊕ W))},
                  SimpleGraph.Walk ((G₁ ⊕g G₂).induce (Sum.inl '' A ∪ Sum.inr '' B)ᶜ) s t →
                  ∀ (x₁ x₂ : W) (hx₁ : x₁ ∉ B) (hx₂ : x₂ ∉ B),
                    s.1 = Sum.inr x₁ → t.1 = Sum.inr x₂ →
                    (G₂.induce Bᶜ).Reachable ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ := by
                intro s t w_p
                induction w_p with
                | nil =>
                    intro x₁ x₂ hx₁ hx₂ hs ht
                    have heq : x₁ = x₂ := Sum.inr.inj (hs.symm.trans ht)
                    subst heq; exact SimpleGraph.Reachable.refl _
                | @cons a b c hab w_rest ih =>
                    intro x₁ x₂ hx₁ hx₂ ha hc
                    rcases b with ⟨b₁ | b₂, hb_mem⟩
                    · have h' : (G₁ ⊕g G₂).Adj a.1 (Sum.inl b₁) := hab
                      rw [ha] at h'; simp at h'
                    · have hbB : b₂ ∉ B := fun h ↦ hb_mem (Or.inr ⟨b₂, h, rfl⟩)
                      have hadj₂ : G₂.Adj x₁ b₂ := by
                        have h' : (G₁ ⊕g G₂).Adj a.1 (Sum.inr b₂) := hab
                        rw [ha] at h'; simpa using h'
                      exact (SimpleGraph.Adj.reachable
                        (show (G₂.induce Bᶜ).Adj ⟨x₁, hx₁⟩ ⟨b₂, hbB⟩ from hadj₂)).trans
                        (ih b₂ x₂ hbB hx₂ rfl hc)
              exact hwalk p w x hwB hxB rfl rfl
            exact congrArg Sum.inr (huniq x hxB hreach₂ (by simpa using hadj_uy))

/-- Additivity of `posSemidefZeroForcingNumber` across disjoint graph sums `G₁ ⊕g G₂`. -/
theorem posSemidefZeroForcingNumber_sum [Finite V] [Finite W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    posSemidefZeroForcingNumber (G₁ ⊕g G₂) =
      posSemidefZeroForcingNumber G₁ + posSemidefZeroForcingNumber G₂ := by
  have hstep_sum := posSemidefForcingStep_sum G₁ G₂
  have hcl_sum : ∀ (A : Set V) (B : Set W),
      posSemidefForcingClosure (G₁ ⊕g G₂) (Sum.inl '' A ∪ Sum.inr '' B) =
        Sum.inl '' posSemidefForcingClosure G₁ A ∪
          Sum.inr '' posSemidefForcingClosure G₂ B := by
    intro A B
    have hiter : ∀ n,
        (posSemidefForcingStep (G₁ ⊕g G₂))^[n] (Sum.inl '' A ∪ Sum.inr '' B) =
          Sum.inl '' ((posSemidefForcingStep G₁)^[n] A) ∪
            Sum.inr '' ((posSemidefForcingStep G₂)^[n] B) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, hstep_sum]
    have := Fintype.ofFinite V
    have := Fintype.ofFinite W
    let N : ℕ := Nat.card (V ⊕ W) + Nat.card V + Nat.card W
    rw [← posSemidefForcingStep_iterate_eq_closure_of_le (G₁ ⊕g G₂) _
        (m := N) (by dsimp [N]; omega),
      hiter N,
      posSemidefForcingStep_iterate_eq_closure_of_le G₁ A (m := N) (by dsimp [N]; omega),
      posSemidefForcingStep_iterate_eq_closure_of_le G₂ B (m := N) (by dsimp [N]; omega)]
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hcA⟩ := exists_isPosSemidefZeroForcingSet_ncard_eq G₁
    obtain ⟨B, hB, hcB⟩ := exists_isPosSemidefZeroForcingSet_ncard_eq G₂
    have hAB : IsPosSemidefZeroForcingSet (G₁ ⊕g G₂) (Sum.inl '' A ∪ Sum.inr '' B) := by
      rw [isPosSemidefZeroForcingSet_iff, hcl_sum, hA, hB]
      ext z; cases z <;> simp
    have hd : Disjoint (Sum.inl '' A : Set (V ⊕ W)) (Sum.inr '' B) := by
      simp [Set.disjoint_left]
    have hcard : (Sum.inl '' A ∪ Sum.inr '' B : Set (V ⊕ W)).ncard = A.ncard + B.ncard := by
      rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective A Sum.inl_injective,
        Set.ncard_image_of_injective B Sum.inr_injective]
    exact (posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet hAB).trans_eq
      (hcard.trans (by rw [hcA, hcB]))
  · obtain ⟨Z, hZ, hcZ⟩ := exists_isPosSemidefZeroForcingSet_ncard_eq (G₁ ⊕g G₂)
    set A : Set V := Sum.inl ⁻¹' Z
    set B : Set W := Sum.inr ⁻¹' Z
    have hZ_eq : Z = Sum.inl '' A ∪ Sum.inr '' B := by
      ext z; cases z <;> simp [A, B]
    have hcl := hZ
    rw [isPosSemidefZeroForcingSet_iff, hZ_eq, hcl_sum] at hcl
    have hA : IsPosSemidefZeroForcingSet G₁ A := by
      rw [isPosSemidefZeroForcingSet_iff]
      ext v
      have hv := Set.ext_iff.mp hcl (Sum.inl v)
      simpa using hv
    have hB : IsPosSemidefZeroForcingSet G₂ B := by
      rw [isPosSemidefZeroForcingSet_iff]
      ext w
      have hw := Set.ext_iff.mp hcl (Sum.inr w)
      simpa using hw
    have hd : Disjoint (Sum.inl '' A : Set (V ⊕ W)) (Sum.inr '' B) := by simp [Set.disjoint_left]
    have hcard : Z.ncard = A.ncard + B.ncard := by
      rw [hZ_eq, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective A Sum.inl_injective,
        Set.ncard_image_of_injective B Sum.inr_injective]
    have h1 := posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet hA
    have h2 := posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet hB
    omega

/-- **Fundamental positive semidefinite nullity bound**: for every finite simple graph `G` and
`RCLike` field `𝕜`, `posSemidefMaxNullity G 𝕜 ≤ posSemidefZeroForcingNumber G`. -/
theorem posSemidefMaxNullity_le_posSemidefZeroForcingNumber [Fintype V] (G : SimpleGraph V)
    (𝕜 : Type*) [RCLike 𝕜] :
    posSemidefMaxNullity G 𝕜 ≤ posSemidefZeroForcingNumber G := by
  classical
  rw [posSemidefMaxNullity_le_iff]
  intro A ⟨hA_psd, hA_adj⟩
  obtain ⟨X, hX, hX_card⟩ := exists_isPosSemidefZeroForcingSet_ncard_eq G
  rw [← hX_card]
  let res : LinearMap.ker A.mulVecLin →ₗ[𝕜] (X → 𝕜) :=
    { toFun := fun x i ↦ x.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx_ker
    set B₀ : Set V := {v : V | x.1 v = 0}
    have hX_sub : X ⊆ B₀ := fun v hv ↦ congrFun hx_ker ⟨v, hv⟩
    have hAx_zero : A *ᵥ x.1 = 0 := by
      have hm := x.2
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hm
    have hclosed : posSemidefForcingStep G B₀ ⊆ B₀ := by
      rintro w (hwB₀ | ⟨u, huB₀, hw_not_B₀, hadj_uw, huniq⟩)
      · exact hwB₀
      · set Comp : Set V :=
          {z : V | ∃ hz : z ∉ B₀, (G.induce B₀ᶜ).Reachable ⟨w, hw_not_B₀⟩ ⟨z, hz⟩}
        let y : V → 𝕜 := fun z ↦ if z ∈ Comp then x.1 z else 0
        have hy_quad : dotProduct (star y) (A *ᵥ y) = 0 := by
          rw [dotProduct]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          by_cases hvC : v ∈ Comp
          · have hAy_v : (A *ᵥ y) v = (A *ᵥ x.1) v := by
              rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              by_cases hzC : z ∈ Comp
              · simp [y, hzC]
              · by_cases hzB₀ : z ∈ B₀
                · have hxz : x.1 z = 0 := hzB₀
                  simp [y, hzC, hxz]
                · rcases hvC with ⟨hv_not, hrv⟩
                  have hvC : v ∈ Comp := ⟨hv_not, hrv⟩
                  have hzv : z ≠ v := fun h ↦ hzC (h ▸ hvC)
                  have hnot_adj : ¬ G.Adj v z := fun hadj_vz ↦
                    hzC ⟨hzB₀, hrv.trans (SimpleGraph.Adj.reachable hadj_vz)⟩
                  have hAvz : A v z = 0 := not_ne_iff.mp ((hA_adj v z hzv.symm).not.mpr hnot_adj)
                  simp [hAvz]
            rw [hAy_v, congrFun hAx_zero v, Pi.zero_apply, mul_zero]
          · simp [y, hvC]
        have hAy_zero : A *ᵥ y = 0 := hA_psd.dotProduct_mulVec_zero_iff.mp hy_quad
        have hAy_u : (A *ᵥ y) u = 0 := congrFun hAy_zero u
        rw [Matrix.mulVec, dotProduct] at hAy_u
        have hsum_w : ∑ z : V, A u z * y z = A u w * x.1 w := by
          rw [← Finset.sum_subset (Finset.subset_univ {w})]
          · have hwC : w ∈ Comp := ⟨hw_not_B₀, SimpleGraph.Reachable.refl _⟩
            simp [y, hwC]
          · intro z _ hzw
            have hz_ne_w : z ≠ w := Finset.notMem_singleton.mp hzw
            by_cases hzC : z ∈ Comp
            · obtain ⟨hz_not, hrz⟩ := hzC
              have hnot_adj : ¬ G.Adj u z := fun hadj_uz ↦ hz_ne_w (huniq z hz_not hrz hadj_uz)
              have hzu : u ≠ z := fun h ↦ hz_not (h ▸ huB₀)
              have hAuz : A u z = 0 := not_ne_iff.mp ((hA_adj u z hzu).not.mpr hnot_adj)
              simp [hAuz]
            · simp [y, hzC]
        rw [hsum_w] at hAy_u
        have huw_ne : u ≠ w := G.ne_of_adj hadj_uw
        have hAuw_ne : A u w ≠ 0 := (hA_adj u w huw_ne).mpr hadj_uw
        exact (mul_eq_zero.mp hAy_u).resolve_left hAuw_ne
    have huniv : Set.univ ⊆ B₀ := by
      rw [← hX]
      exact fun v hv ↦ hv B₀ ⟨hX_sub, hclosed⟩
    ext v
    exact huniv trivial
  have hfin_le := LinearMap.finrank_le_finrank_of_injective hinj
  have hcard_X : Fintype.card X = X.ncard :=
    Nat.card_eq_fintype_card.symm.trans (Set.ncard_def X).symm
  simpa [Module.finrank_pi 𝕜, hcard_X] using hfin_le

end SequentialAndNullity

/-! ### 3. Exact Positive Semidefinite Evaluations on Trees -/

section Trees

variable {V : Type*}

/-- Every singleton `{v}` in a tree `T` is a positive semidefinite zero forcing set. -/
theorem IsTree.isPosSemidefZeroForcingSet_singleton {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) : IsPosSemidefZeroForcingSet T {v} := by
  classical
  set C : Set V := posSemidefForcingClosure T {v}
  have hvC : v ∈ C := subset_posSemidefForcingClosure T {v} rfl
  have hfixed : posSemidefForcingStep T C = C := posSemidefForcingStep_closure T {v}
  rw [isPosSemidefZeroForcingSet_iff]
  by_contra hne_univ
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ C := by
    by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_of_forall hall)
  obtain ⟨p₀⟩ := hT.1 v x₀
  have hex_walk : ∀ {y z : V}, T.Walk y z → y ∈ C → z ∉ C → ∃ u ∈ C, ∃ w ∉ C, T.Adj u w := by
    intro y z p hy hz
    induction p with
    | nil => exact False.elim (hz hy)
    | @cons a b _ hab rest ih =>
        exact if hbC : b ∈ C then ih hbC hz else ⟨a, hy, b, hbC, hab⟩
  obtain ⟨u, huC, w, hwC, hadj_uw⟩ := hex_walk p₀ hvC hx₀
  have hpf : PosSemidefForces T C u w := by
    refine ⟨huC, hwC, hadj_uw, fun z hzC hreach hadj_uz ↦ ?_⟩
    obtain ⟨q⟩ := hreach
    obtain ⟨p_ind, hp_ind⟩ := q.toPath
    let emb : T.induce Cᶜ ↪g T := Embedding.induce Cᶜ
    have hp_T : (p_ind.map emb.toHom).IsPath := hp_ind.map emb.injective
    have hu_not_sup : u ∉ (p_ind.map emb.toHom).support := by
      intro hm
      rw [Walk.support_map, List.mem_map] at hm
      obtain ⟨a, _, ha_eq⟩ := hm
      exact a.2 ((show a.1 = u from ha_eq) ▸ huC)
    have hp_cons : (Walk.cons hadj_uw (p_ind.map emb.toHom)).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr ⟨hp_T, hu_not_sup⟩
    have hsnd := hT.2.eq_snd_of_adj_start hp_cons hadj_uz (Walk.end_mem_support _)
    exact hsnd.trans (Walk.snd_cons (Walk.map emb.toHom p_ind) hadj_uw)
  have hw_step : w ∈ posSemidefForcingStep T C := Or.inr ⟨u, hpf⟩
  rw [hfixed] at hw_step
  exact hwC hw_step

/-- Every finite tree `T` has `posSemidefZeroForcingNumber T = 1`. -/
theorem IsTree.posSemidefZeroForcingNumber_eq_one [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : posSemidefZeroForcingNumber T = 1 := by
  have : Nonempty V := hT.1.nonempty
  obtain ⟨v⟩ := hT.1.nonempty
  refine le_antisymm ?_ (one_le_posSemidefZeroForcingNumber T)
  simpa using posSemidefZeroForcingNumber_le_of_isPosSemidefZeroForcingSet
    (IsTree.isPosSemidefZeroForcingSet_singleton hT v)

/-- Every finite tree `T` has `posSemidefMaxNullity T 𝕜 = 1` over `RCLike` fields `𝕜`. -/
theorem IsTree.posSemidefMaxNullity_eq_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (𝕜 : Type*) [RCLike 𝕜] : posSemidefMaxNullity T 𝕜 = 1 := by
  have : Nonempty V := hT.1.nonempty
  exact le_antisymm
    ((posSemidefMaxNullity_le_posSemidefZeroForcingNumber T 𝕜).trans_eq
      (IsTree.posSemidefZeroForcingNumber_eq_one hT))
    (one_le_posSemidefMaxNullity T 𝕜)

/-- Nontrivial witness on `(⊤ : SimpleGraph (Fin 2))` (the 2-vertex tree `K₂`): positive
semidefinite zero forcing number `1` and maximum positive semidefinite nullity `1`. -/
theorem posSemidefZeroForcing_top_two :
    posSemidefZeroForcingNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      posSemidefMaxNullity (⊤ : SimpleGraph (Fin 2)) ℝ = 1 := by
  have htree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · by_cases huv : u = v
      · subst huv; exact ⟨Walk.nil⟩
      · exact ⟨Walk.cons huv Walk.nil⟩
    · intro v c hc
      have h3 := hc.three_le_length
      have hnd := ((Walk.isCycle_def c).mp hc).2.2
      have hlen : c.support.tail.length ≤ Fintype.card (Fin 2) := hnd.length_le_card
      simp [Walk.length_support] at hlen
      omega
  exact ⟨IsTree.posSemidefZeroForcingNumber_eq_one htree,
    IsTree.posSemidefMaxNullity_eq_one htree ℝ⟩

end Trees

end PaperLib.SimpleGraph
