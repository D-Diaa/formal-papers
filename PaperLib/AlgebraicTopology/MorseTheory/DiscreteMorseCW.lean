module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteGradientField
public import PaperLib.Topology.CWComplex.RegularCW
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.ElementaryCollapse
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import TauCeti.Topology.WedgeSum

import PaperLib.AlgebraicTopology.DiscreteMorse.Filtration
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Category.TopCat.Sphere
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Deformation
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
import TauCeti.Topology.CWComplex.Classical.Disk
import TauCeti.Topology.CWComplex.Classical.Pushout
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Forman's Discrete Morse Theory: Simplicial, Regular CW, Collapse, and Homotopy Bridges

Unifies simplicial, precomplex, and regular-CW discrete Morse structures on weak simplicial
realizations, proving Sublevel Collapse, Fundamental CW Homotopy Equivalence, and Sphere-Wedge
theorems with sharp simplex-boundary witnesses under standard Lean axioms only.

## Main definitions

- `toPreVectorField`, `discreteGradientFieldOfPreVectorField`,
  `discreteGradientFieldEquivPreGradient`, `sublevelComplex`: precomplex gradient bridge & `K(c)`.
- `CWCellPair`, `CWDiscreteVectorField`, `CWDiscreteMorseFunction`, `facePosetOrderIso`,
  `cellPairEquiv`, `toCWVectorField`, `discreteGradientFieldEquivAcyclicCW`,
  `discreteMorseEquivCW`, `sphereBasepoint`, `sphereWedge`: regular-CW Morse & wedge structures.

## Main results

- `exists_isDiscreteMorse_iff_isGradient`, `isRegular_realizationCWComplex`,
  `realization_cwVectorField_isGradient_iff_isAcyclic`, `collapsesTo_realization_homotopyEquiv`,
  `sublevelComplex_collapsesTo_of_no_critical`, `exists_cwComplex_homotopyEquiv_of_isDiscreteMorse`,
  `exists_homotopyEquiv_sphereWedge_of_discreteGradientField`: realizability, collapse & CW thms.
- `simplexBoundary_exists_twoCell_cwComplex`, `not_isAcyclic_triangleCyclicPairs`: witnesses.

## References

- R. Forman (1998), *Morse theory for cell complexes*, Adv. Math. **134**, 90–145,
  `doi:10.1006/aima.1997.1650`.
- R. Forman (2002), *A user's guide to discrete Morse theory*, Sém. Lothar. Combin. **48**, B48c.
- D. N. Kozlov (2008), *Combinatorial Algebraic Topology*, Springer,
  `doi:10.1007/978-3-540-71962-5`.
- A. Björner (1984), *Posets, regular CW complexes and Bruhat order*, European J. Combin. **5**,
  7–16, `doi:10.1016/s0195-6698(84)80012-8`. -/

public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
  PreAbstractSimplicialComplex.DiscreteVectorField CategoryTheory Limits Metric Set Topology
  Topology.RelCWComplex TauCeti.SetLike
open scoped ContinuousMap Topology

namespace PaperLib.AlgebraicTopology.MorseTheory.DiscreteMorseCW

/-! ### 1A. Simplicial Discrete Gradient Fields ↔ Precomplex Gradient Vector Fields -/

section SimplicialPrecomplexBridge
variable {ι : Type*} {K : AbstractSimplicialComplex ι}

private lemma pvf_ext {p q : K.PrimitiveVectorField}
    (h1 : p.lower.1 = q.lower.1) (h2 : p.upper.1 = q.upper.1) : p = q := by
  cases p; cases q; simp only at h1 h2; congr 1 <;> exact Subtype.ext (by assumption)

private lemma isMatching_of_pre {L : PreAbstractSimplicialComplex ι} (V : DiscreteVectorField L) :
    K.IsMatching {p : K.PrimitiveVectorField | (p.lower.1, p.upper.1) ∈ V} :=
  K.isMatching_iff.mpr fun p hp q hq hne ↦ by
    have hd : ¬ (p.lower.1 = q.lower.1 ∨ p.lower.1 = q.upper.1 ∨
        p.upper.1 = q.lower.1 ∨ p.upper.1 = q.upper.1) := fun h ↦
      let ⟨h1, h2⟩ := V.unique_mem hp hq h; hne (pvf_ext h1 h2)
    push Not at hd; exact ⟨fun h ↦ hd.1 (congrArg Subtype.val h),
      fun h ↦ hd.2.1 (congrArg Subtype.val h), fun h ↦ hd.2.2.1 (congrArg Subtype.val h),
      fun h ↦ hd.2.2.2 (congrArg Subtype.val h)⟩

private lemma restrictNonempty_eq_self {L : PreAbstractSimplicialComplex ι}
    {V : DiscreteVectorField L} (hne : ∀ p ∈ V, p.1 ≠ ∅) : V.restrictNonempty = V :=
  ext_mem fun ⟨α, β⟩ ↦ mem_restrictNonempty_iff.trans
    (and_iff_left_of_imp fun h ↦ Finset.nonempty_iff_ne_empty.mpr (hne (α, β) h))

/-- Conversion from `DiscreteGradientField` to precomplex `DiscreteVectorField`. -/
def toPreVectorField (V : K.DiscreteGradientField) :
    DiscreteVectorField K.toPreAbstractSimplicialComplex where
  pairs := (fun p : K.PrimitiveVectorField ↦ (p.lower.1, p.upper.1)) '' V.pairs
  fst_memAug := fun _ _ ⟨p, _, hp⟩ ↦ (Prod.mk.inj hp).1 ▸ memAug_of_mem p.lower.2
  snd_memAug := fun _ _ ⟨p, _, hp⟩ ↦ (Prod.mk.inj hp).2 ▸ memAug_of_mem p.upper.2
  ssubset_of_mem :=
    fun _ _ ⟨p, _, hp⟩ ↦ (Prod.mk.inj hp).1 ▸ (Prod.mk.inj hp).2 ▸ p.lower_ssubset_upper
  card_eq_succ := fun _ _ ⟨p, _, hp⟩ ↦ (Prod.mk.inj hp).1 ▸ (Prod.mk.inj hp).2 ▸ p.card_eq
  unique_mem := fun _ _ _ _ ⟨p₁, hp₁, h1⟩ ⟨p₂, hp₂, h2⟩ hdisj ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    have heq : p₁ = p₂ := by_contra fun hne ↦ by
      have hd := (K.isMatching_iff.mp V.isMatching) p₁ hp₁ p₂ hp₂ hne
      rcases hdisj with h | h | h | h <;> exact absurd (Subtype.ext h)
        (by first | exact hd.1 | exact hd.2.1 | exact hd.2.2.1 | exact hd.2.2.2)
    subst heq; exact ⟨rfl, rfl⟩

/-- Membership characterization for `toPreVectorField V`. -/
@[grind =]
theorem mem_toPreVectorField_iff {V : K.DiscreteGradientField} {q : Finset ι × Finset ι} :
    q ∈ toPreVectorField V ↔ ∃ p ∈ V.pairs, p.lower.1 = q.1 ∧ p.upper.1 = q.2 := by
  change q ∈ (fun p : K.PrimitiveVectorField ↦ (p.lower.1, p.upper.1)) '' V.pairs ↔ _
  simp only [mem_image, Prod.ext_iff]

/-- Every pair in `toPreVectorField V` has nonempty tail. -/
theorem fst_ne_empty_of_mem_toPreVectorField {V : K.DiscreteGradientField}
    {q : Finset ι × Finset ι} (hq : q ∈ toPreVectorField V) : q.1 ≠ ∅ :=
  let ⟨p, _, hp1, _⟩ := mem_toPreVectorField_iff.mp hq
  hp1 ▸ (K.isRelLowerSet_faces.prop_of_mem p.lower.2).ne_empty

/-- The precomplex discrete vector field induced by a discrete gradient field is gradient. -/
theorem toPreVectorField_isGradient (V : K.DiscreteGradientField) :
    (toPreVectorField V).IsGradient := by
  rw [isGradient_def]; intro k γ hclosed
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k + 1),
      ∃ w : TauCeti.ArrowWalk (K.hasseGradientDigraph V.pairs).AdjHom
        ⟨γ.alpha 0, γ.alpha_mem 0⟩ ⟨γ.alpha ⟨m, by omega⟩, γ.alpha_mem ⟨m, by omega⟩⟩,
        w.length = 2 * m := fun m ↦ by
    induction m with
    | zero => intro _; exact ⟨.nil _, rfl⟩
    | succ m ih =>
      intro hm; obtain ⟨w₁, hw₁⟩ := ih (by omega); let i : Fin (k + 1) := ⟨m, by omega⟩
      obtain ⟨p, hpV, hp1, hp2⟩ := mem_toPreVectorField_iff.mp (γ.paired i); dsimp only at hp1 hp2
      have hnc : (γ.alpha ⟨m + 1, by omega⟩).card = (γ.alpha i.castSucc).card := γ.next_card i
      refine ⟨(w₁.cons ⟨(Subtype.ext hp1 : p.lower = ⟨γ.alpha i.castSucc, γ.alpha_mem i.castSucc⟩) ▸
        K.hasseGradientDigraph_adj_of_mem hpV⟩).cons ⟨K.hasseGradientDigraph_adj_down
        (hp2 ▸ (γ.next_ssubset i).subset) (by
          have := p.card_eq; have := congrArg Finset.card hp1; dsimp only; omega)
        fun ⟨_, hqV, hqlow, hqup⟩ ↦ by
          obtain rfl := V.isMatching.eq_of_upper_eq hqV hpV hqup
          exact γ.next_ne i ((congrArg Subtype.val hqlow.symm).trans hp1)⟩, ?_⟩
      change w₁.length + 1 + 1 = 2 * (m + 1); omega
  obtain ⟨w, hw⟩ := hprefix (k + 1) le_rfl
  have h0 : ∀ {u : Face K} (q : TauCeti.ArrowWalk (K.hasseGradientDigraph V.pairs).AdjHom
      ⟨γ.alpha 0, γ.alpha_mem 0⟩ u), u = ⟨γ.alpha 0, γ.alpha_mem 0⟩ → q.length = 0 := by
    rintro _ q rfl; exact (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp V.isAcyclic) _ q
  have := h0 w (Subtype.ext ((VPath.isClosed_iff γ).mp hclosed)); omega

/-- Exact characterization of critical simplices of `toPreVectorField V`. -/
theorem isCritical_toPreVectorField_iff (V : K.DiscreteGradientField) (σ : Finset ι) :
    (toPreVectorField V).IsCritical σ ↔ ∃ hσ : σ ∈ K, K.IsCriticalFace V ⟨σ, hσ⟩ := by
  rw [isCritical_def]; refine ⟨fun ⟨hσ, h⟩ ↦ ⟨hσ, K.isCriticalFace_iff.mpr fun p hp ↦ ?_⟩,
    fun ⟨hσ, hcrit⟩ ↦ ⟨hσ, .inl ?_⟩⟩
  · rcases h with hnot | ⟨_, hempty⟩
    · rw [isPaired_def, isTail_def, isHead_def, not_or] at hnot
      have hm : (p.lower.1, p.upper.1) ∈ toPreVectorField V :=
        mem_toPreVectorField_iff.mpr ⟨p, hp, rfl, rfl⟩
      exact ⟨fun h1 ↦ hnot.1 ⟨p.upper.1, by rw [← congrArg Subtype.val h1] at hm; exact hm⟩,
        fun h2 ↦ hnot.2 ⟨p.lower.1, by rw [← congrArg Subtype.val h2] at hm; exact hm⟩⟩
    · exact absurd rfl (fst_ne_empty_of_mem_toPreVectorField hempty)
  · rw [isPaired_def, isTail_def, isHead_def, not_or]; have hc := K.isCriticalFace_iff.mp hcrit
    exact ⟨fun ⟨_, hβ⟩ ↦ let ⟨p, hp, h1, _⟩ := mem_toPreVectorField_iff.mp hβ; (hc p hp).1
        (Subtype.ext h1.symm),
      fun ⟨_, hα⟩ ↦ let ⟨p, hp, _, h2⟩ := mem_toPreVectorField_iff.mp hα; (hc p hp).2
        (Subtype.ext h2.symm)⟩

/-- Face-level characterization of criticality for `toPreVectorField V`. -/
@[simp, grind =]
theorem isCritical_toPreVectorField_face_iff (V : K.DiscreteGradientField) (σ : Face K) :
    (toPreVectorField V).IsCritical σ.1 ↔ K.IsCriticalFace V σ := by
  rw [isCritical_toPreVectorField_iff]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨σ.2, h⟩⟩

private lemma walk_vlen {V : Type*} {D : Digraph V} {u v : V}
    (w : TauCeti.ArrowWalk D.AdjHom u v) : w.vertices.length = w.arrows.length + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map]

private lemma walk_av {V : Type*} {D : Digraph V} :
    ∀ {u v : V} (w : TauCeti.ArrowWalk D.AdjHom u v),
      w.vertices[w.arrows.length]'(by rw [walk_vlen]; omega) = v ∧
      ∀ (i : ℕ) (_ : i < w.arrows.length),
        w.arrows[i].1 = w.vertices[i]'(by rw [walk_vlen]; omega)
  | _, _, .nil _ => by simp [TauCeti.ArrowWalk.arrows_nil]
  | _, _, .cons (x := x) q e => by
    have hlen := walk_vlen q; obtain ⟨hvend, hget⟩ := walk_av q
    have hca := TauCeti.ArrowWalk.arrows_cons q e
    have hcv : (q.cons e).vertices = q.vertices ++ [x] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    refine ⟨by simp only [hca, hcv, List.length_append, List.length_singleton]
               rw [List.getElem_append_right (by omega)]; simp [hlen], fun i hi ↦ ?_⟩
    have hi' : i < q.arrows.length + 1 := by simpa [hca, List.length_append] using hi
    by_cases hiq : i < q.arrows.length
    · simp only [hca, hcv, List.getElem_append_left hiq,
        List.getElem_append_left (show i < q.vertices.length by omega)]; exact hget i hiq
    · obtain rfl : i = q.arrows.length := by omega
      simp only [hca, hcv, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_left (show q.arrows.length < q.vertices.length by omega)]
      exact hvend.symm

private lemma exists_closed_alternating_of_not_isAcyclic {M : Set K.PrimitiveVectorField}
    (hM : K.IsMatching M) (hnot : ¬ (K.hasseGradientDigraph M).IsAcyclic) :
    ∃ (k : ℕ) (α : Fin (k + 2) → Face K) (β : Fin (k + 1) → Face K),
      (∀ i : Fin (k + 1), ∃ p ∈ M, p.lower = α i.castSucc ∧ p.upper = β i) ∧
      (∀ i : Fin (k + 1), (α i.succ).1 ⊂ (β i).1 ∧ α i.succ ≠ α i.castSucc ∧
        (α i.succ).1.card = (α i.castSucc).1.card) ∧ α (Fin.last (k + 1)) = α 0 := by
  rw [K.isAcyclic_hasseGradientDigraph_iff hM] at hnot; push Not at hnot
  obtain ⟨d, v, c, hc, hcards⟩ := hnot; have hpos : 0 < c.arrows.length := by
    rw [TauCeti.ArrowWalk.length_arrows]; exact ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  let n := c.arrows.length; have hvl : c.vertices.length = n + 1 := walk_vlen c
  obtain ⟨hvn, hget⟩ := walk_av c; have hv0 : c.vertices[0]'(by omega) = v := by
    simp [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
  let vert (i : ℕ) : Face K :=
    c.vertices[i % n]'(by have := Nat.mod_lt i (show 0 < n from hpos); omega)
  have hvc (i : ℕ) : (vert i).1.card = d ∨ (vert i).1.card = d + 1 := hcards _ (List.getElem_mem _)
  have hva (i : ℕ) : (K.hasseGradientDigraph M).Adj (vert i) (vert (i + 1)) := by
    have hi : i % n < c.arrows.length := Nat.mod_lt i hpos
    have hsrc : c.arrows[i % n].1 = vert i := hget (i % n) hi
    have hdst : c.arrows[i % n].2.1 = vert (i + 1) := by
      have ht : c.arrows[i % n].2.1 = c.vertices[i % n + 1]'(by omega) := by
        simp [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
      have hm1 : (i + 1) % n = (i % n + 1) % n := by simp [Nat.add_mod]
      rw [ht]; by_cases hlt : i % n + 1 < n
      · simp only [vert, hm1, Nat.mod_eq_of_lt hlt]
      · have heq : i % n + 1 = n := by omega
        simp only [vert, hm1, heq, Nat.mod_self, hv0]; exact hvn
    exact hsrc ▸ hdst ▸ c.arrows[i % n].2.2.down
  have hsp (i : ℕ) : ((vert i).1.card = d → (vert (i + 1)).1.card = d + 1 ∧
        ∃ p ∈ M, p.lower = vert i ∧ p.upper = vert (i + 1)) ∧
      ((vert i).1.card = d + 1 → (vert (i + 1)).1.card = d ∧ (vert (i + 1)).1 ⊂ (vert i).1 ∧
        ¬ ∃ q ∈ M, q.lower = vert (i + 1) ∧ q.upper = vert i) := by
    have hadj := (K.hasseGradientDigraph_adj).mp (hva i)
    refine ⟨fun hdi ↦ hadj.elim (fun ⟨p, hp, h1, h2⟩ ↦ ⟨by rw [← h2, p.card_eq, h1, hdi],
        p, hp, h1, h2⟩) (fun _ ↦ by rcases hvc (i + 1) with h | h <;> omega),
      fun hdi ↦ hadj.elim (fun ⟨p, _, h1, h2⟩ ↦ by
        have := p.card_eq; rw [h1, h2] at this; rcases hvc (i + 1) with h | h <;> omega)
        (fun ⟨hsub, _, hnot⟩ ↦ ⟨by omega, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ by
          have := congrArg Finset.card h; omega⟩, hnot⟩)⟩
  let s : ℕ := if (vert 0).1.card = d then 0 else 1; have hs_card : (vert s).1.card = d := by
    by_cases h0 : (vert 0).1.card = d <;> simp only [s, h0, ↓reduceIte]
    exact ((hsp 0).2 ((hvc 0).resolve_left h0)).1
  have hpar : ∀ j, (vert (s + 2 * j)).1.card = d ∧ (vert (s + 2 * j + 1)).1.card = d + 1 :=
    fun j ↦ by induction j with
      | zero => exact ⟨hs_card, ((hsp s).1 hs_card).1⟩
      | succ j ih =>
        have h1 := ((hsp (s + 2 * j + 1)).2 ih.2).1; exact ⟨h1, ((hsp (s + 2 * (j + 1))).1 h1).1⟩
  have hn_even : n % 2 = 0 := by_contra fun _ ↦ by
    have := (show vert (s + n) = vert s by simp only [vert, Nat.add_mod_right]) ▸ hs_card
    have := (show s + n = s + 2 * (n / 2) + 1 by omega) ▸ (hpar (n / 2)).2; omega
  refine ⟨n / 2 - 1, fun j ↦ vert (s + 2 * j.val), fun j ↦ vert (s + 2 * j.val + 1),
    fun i ↦ ((hsp (s + 2 * i.val)).1 (hpar i.val).1).2, fun i ↦ ?_, by
      change vert (s + 2 * (n / 2 - 1 + 1)) = vert (s + 2 * 0)
      rw [show 2 * (n / 2 - 1 + 1) = n by omega, mul_zero, add_zero]
      simp only [vert, Nat.add_mod_right]⟩
  have hdn := (hsp (s + 2 * i.val + 1)).2 (hpar i.val).2
  have hup := ((hsp (s + 2 * i.val)).1 (hpar i.val).1).2
  refine ⟨hdn.2.1, fun h ↦ hdn.2.2 ?_, (hpar (i.val + 1)).1.trans (hpar i.val).1.symm⟩
  have h' : vert (s + 2 * i.val + 1 + 1) = vert (s + 2 * i.val) := by
    simpa [show s + 2 * (i.val + 1) = s + 2 * i.val + 1 + 1 by omega] using h
  rwa [h']

/-- Convert a gradient precomplex `DiscreteVectorField` on `K` into a `DiscreteGradientField`. -/
def discreteGradientFieldOfPreVectorField
    {V : DiscreteVectorField K.toPreAbstractSimplicialComplex} (hV : V.IsGradient) :
    K.DiscreteGradientField where
  pairs := {p : K.PrimitiveVectorField | (p.lower.1, p.upper.1) ∈ V}
  isMatching := isMatching_of_pre V
  isAcyclic := by_contra fun hnot ↦ by
    obtain ⟨k, α, β, hp, hn, hcl⟩ :=
      exists_closed_alternating_of_not_isAcyclic (isMatching_of_pre V) hnot
    exact (isGradient_def V).mp hV k ⟨fun j ↦ (α j).1, fun j ↦ (β j).1,
      fun i ↦ let ⟨_p, hpM, h1, h2⟩ := hp i; h1 ▸ h2 ▸ hpM, fun i ↦ (hn i).1,
      fun i ↦ (hn i).2.2, fun i h ↦ (hn i).2.1 (Subtype.ext h)⟩
      ((VPath.isClosed_iff _).mpr (congrArg Subtype.val hcl))

/-- Membership characterization for pairs of `discreteGradientFieldOfPreVectorField hV`. -/
@[simp, grind =]
theorem mem_discreteGradientFieldOfPreVectorField_iff
    {V : DiscreteVectorField K.toPreAbstractSimplicialComplex} (hV : V.IsGradient)
    (p : K.PrimitiveVectorField) :
    p ∈ (discreteGradientFieldOfPreVectorField hV).pairs ↔ (p.lower.1, p.upper.1) ∈ V := by rfl

/-- `toPreVectorField` after `discreteGradientFieldOfPreVectorField` is `V.restrictNonempty`. -/
@[simp, grind =]
theorem toPreVectorField_discreteGradientFieldOfPreVectorField
    {V : DiscreteVectorField K.toPreAbstractSimplicialComplex} (hV : V.IsGradient) :
    toPreVectorField (discreteGradientFieldOfPreVectorField hV) = V.restrictNonempty :=
  ext_mem fun ⟨α, β⟩ ↦ by
    rw [mem_toPreVectorField_iff, mem_restrictNonempty_iff]; exact ⟨fun ⟨p, hp, h1, h2⟩ ↦ by
        dsimp only at h1 h2; exact ⟨h1 ▸ h2 ▸ hp, h1 ▸ K.isRelLowerSet_faces.prop_of_mem p.lower.2⟩,
      fun ⟨hp, hne⟩ ↦ ⟨⟨⟨α, V.fst_mem_of_nonempty hp hne⟩, ⟨β, V.snd_mem hp⟩,
        (V.ssubset_of_mem hp).subset, V.card_eq_succ hp⟩, hp, rfl, rfl⟩⟩

/-- `discreteGradientFieldOfPreVectorField` is a left inverse to `toPreVectorField`. -/
@[simp, grind =]
theorem discreteGradientFieldOfPreVectorField_toPreVectorField (V : K.DiscreteGradientField) :
    discreteGradientFieldOfPreVectorField (toPreVectorField_isGradient V) = V := by
  ext p; change (p.lower.1, p.upper.1) ∈ toPreVectorField V ↔ p ∈ V.pairs
  rw [mem_toPreVectorField_iff]
  exact ⟨fun ⟨_, hq, h1, h2⟩ ↦ pvf_ext h1 h2 ▸ hq, fun hp ↦ ⟨p, hp, rfl, rfl⟩⟩

/-- Bijection between `K.DiscreteGradientField` and unaugmented gradient precomplex fields. -/
def discreteGradientFieldEquivPreGradient (K : AbstractSimplicialComplex ι) :
    K.DiscreteGradientField ≃
      {V : DiscreteVectorField K.toPreAbstractSimplicialComplex //
        V.IsGradient ∧ ∀ p ∈ V, p.1 ≠ ∅} :=
  ⟨fun V ↦ ⟨toPreVectorField V, toPreVectorField_isGradient V,
    fun _ ↦ fst_ne_empty_of_mem_toPreVectorField⟩,
   fun V ↦ discreteGradientFieldOfPreVectorField V.2.1,
   discreteGradientFieldOfPreVectorField_toPreVectorField,
   fun V ↦ Subtype.ext <| (toPreVectorField_discreteGradientFieldOfPreVectorField _).trans
    (restrictNonempty_eq_self V.2.2)⟩

/-- Underlying precomplex vector field of `discreteGradientFieldEquivPreGradient K V`. -/
@[simp, grind =]
theorem discreteGradientFieldEquivPreGradient_apply (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) :
    (discreteGradientFieldEquivPreGradient K V).1 = toPreVectorField V := by rfl

/-- Inverse evaluation of `discreteGradientFieldEquivPreGradient K`. -/
@[simp, grind =]
theorem discreteGradientFieldEquivPreGradient_symm_apply (K : AbstractSimplicialComplex ι)
    (V : {V : DiscreteVectorField K.toPreAbstractSimplicialComplex //
      V.IsGradient ∧ ∀ p ∈ V, p.1 ≠ ∅}) :
    (discreteGradientFieldEquivPreGradient K).symm V = discreteGradientFieldOfPreVectorField
      V.2.1 := by rfl

/-- On a finite complex, an unaugmented precomplex vector field is gradient iff Morse-realized. -/
theorem exists_isDiscreteMorse_iff_isGradient [Finite (Face K)]
    {V : DiscreteVectorField K.toPreAbstractSimplicialComplex} (hne : ∀ p ∈ V, p.1 ≠ ∅) :
    V.IsGradient ↔ ∃ (f : Face K → ℝ) (hf : K.IsDiscreteMorse f),
      toPreVectorField (K.gradientFieldOfMorse hf) = V :=
  ⟨fun hV ↦
      let ⟨f, hf, hgf⟩ := K.exists_isDiscreteMorse_of_discreteGradientField
        (discreteGradientFieldOfPreVectorField hV)
      ⟨f, hf, hgf ▸ (toPreVectorField_discreteGradientFieldOfPreVectorField hV).trans
        (restrictNonempty_eq_self hne)⟩,
   fun ⟨_, _, hEq⟩ ↦ hEq ▸ toPreVectorField_isGradient _⟩

end SimplicialPrecomplexBridge

/-! ### 1B. Regular CW Bridge: Regularity, Face-Poset Order Iso, and Acyclicity -/

section RegularCWBridge

variable {X : Type*} [TopologicalSpace X]

/-- A codimension-1 cell pair `(face, coface)` in `FacePoset C` of a regular CW complex `C`. -/
@[ext]
structure CWCellPair (C : Set X) [CWComplex C] [IsRegular C] where
  /-- Lower-dimensional cell of the codimension-1 pair. -/
  face : FacePoset C
  /-- Higher-dimensional cell of the codimension-1 pair. -/
  coface : FacePoset C
  /-- Closed-cell inclusion `face ≤ coface`. -/
  face_le : face ≤ coface
  /-- Codimension-1 relation `coface.dim = face.dim + 1`. -/
  dim_eq : coface.dim = face.dim + 1

/-- A discrete vector field on a regular CW complex `C`: a partial matching of codim-1 pairs. -/
@[ext]
structure CWDiscreteVectorField (C : Set X) [CWComplex C] [IsRegular C] where
  /-- Underlying set of codimension-1 cell pairs. -/
  pairs : Set (CWCellPair C)
  /-- Each cell is the lower cell of at most one pair. -/
  face_inj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.face = q.face → p = q
  /-- Each cell is the higher cell of at most one pair. -/
  coface_inj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.coface = q.coface → p = q
  /-- No cell is simultaneously a lower cell and a higher cell. -/
  disjoint_face_coface : ∀ p ∈ pairs, ∀ q ∈ pairs, p.face ≠ q.coface

/-- A discrete Morse function on a regular CW complex `C`. -/
@[ext]
structure CWDiscreteMorseFunction (C : Set X) [CWComplex C] [IsRegular C] where
  /-- Real value assigned to each cell of `FacePoset C`. -/
  toFun : FacePoset C → ℝ
  /-- At most one codimension-1 coface of `σ` has value `≤ toFun σ`. -/
  upper_subsingleton : ∀ σ : FacePoset C,
    {τ : FacePoset C | σ ≤ τ ∧ τ.dim = σ.dim + 1 ∧ toFun τ ≤ toFun σ}.Subsingleton
  /-- At most one codimension-1 face of `σ` has value `≥ toFun σ`. -/
  lower_subsingleton : ∀ σ : FacePoset C,
    {ν : FacePoset C | ν ≤ σ ∧ σ.dim = ν.dim + 1 ∧ toFun σ ≤ toFun ν}.Subsingleton

variable {C : Set X} [CWComplex C] [IsRegular C]

/-- Single alternating `V`-step in a CW discrete vector field. -/
def CWDiscreteVectorField.VStep (V : CWDiscreteVectorField C) (e e' : FacePoset C) : Prop :=
  ∃ p ∈ V.pairs, p.face = e ∧ e' ≤ p.coface ∧ p.coface.dim = e'.dim + 1 ∧ e' ≠ e

/-- Definitional unfolding of `CWDiscreteVectorField.VStep`. -/
@[grind =]
theorem CWDiscreteVectorField.vStep_iff (V : CWDiscreteVectorField C) (e e' : FacePoset C) :
    V.VStep e e' ↔
      ∃ p ∈ V.pairs, p.face = e ∧ e' ≤ p.coface ∧ p.coface.dim = e'.dim + 1 ∧ e' ≠ e := by rfl

/-- Acyclicity of a CW discrete vector field: no cell has a nontrivial closed alternating path. -/
def CWDiscreteVectorField.IsAcyclic (V : CWDiscreteVectorField C) : Prop :=
  ∀ e : FacePoset C, ¬ Relation.TransGen V.VStep e e

/-- Definitional unfolding of `CWDiscreteVectorField.IsAcyclic`. -/
@[grind =]
theorem CWDiscreteVectorField.isAcyclic_iff (V : CWDiscreteVectorField C) :
    V.IsAcyclic ↔ ∀ e : FacePoset C, ¬ Relation.TransGen V.VStep e e := by rfl

/-- The critical cells of a CW discrete Morse function. -/
def CWDiscreteMorseFunction.criticalCells (f : CWDiscreteMorseFunction C) : Set (FacePoset C) :=
  {σ | (∀ τ, σ ≤ τ → τ.dim = σ.dim + 1 → f.toFun σ < f.toFun τ) ∧
    (∀ ν, ν ≤ σ → σ.dim = ν.dim + 1 → f.toFun ν < f.toFun σ)}

/-- Membership characterization for `CWDiscreteMorseFunction.criticalCells`. -/
@[grind =] theorem CWDiscreteMorseFunction.mem_criticalCells_iff (f : CWDiscreteMorseFunction C)
    (σ : FacePoset C) :
    σ ∈ f.criticalCells ↔ (∀ τ, σ ≤ τ → τ.dim = σ.dim + 1 → f.toFun σ < f.toFun τ) ∧
      (∀ ν, ν ≤ σ → σ.dim = ν.dim + 1 → f.toFun ν < f.toFun σ) := by rfl

variable {ι : Type*} [LinearOrder ι]
attribute [local instance] AbstractSimplicialComplex.realizationCWComplex

/-- The weak geometric realization of an abstract simplicial complex is a regular CW complex. -/
theorem isRegular_realizationCWComplex (K : AbstractSimplicialComplex ι) :
    IsRegular (univ : Set K.Realization) :=
  (isRegular_iff_injOn (univ : Set K.Realization)).mpr fun _ c ↦ by
    let d := K.realizationCellEquiv _ c
    rw [← Equiv.symm_apply_apply (K.realizationCellEquiv _) c, K.map_realizationCellEquiv_symm]
    exact d.injOn_characteristicMap_closedBall

scoped[PaperLib.AlgebraicTopology.MorseTheory.DiscreteMorseCW] attribute [instance]
  isRegular_realizationCWComplex
attribute [local instance] isRegular_realizationCWComplex

/-- Order isomorphism between `Face K` and `FacePoset (univ : Set K.Realization)`. -/
noncomputable def facePosetOrderIso (K : AbstractSimplicialComplex ι) :
    Face K ≃o FacePoset (univ : Set K.Realization) where
  toFun σ := ⟨σ.1.card - 1, (K.realizationCellEquiv (σ.1.card - 1)).symm
    ⟨σ, (Nat.sub_add_cancel (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem σ.2))).symm⟩⟩
  invFun e := (K.realizationCellEquiv e.dim e.index).1
  left_inv _ := by simp only [Equiv.apply_symm_apply]
  right_inv e := by
    rcases e with ⟨n, idx⟩; let c := K.realizationCellEquiv n idx
    have hfp : ∀ {m : ℕ} (_ : m = n) (hcm : c.1.1.card = m + 1),
        (⟨m, (K.realizationCellEquiv m).symm ⟨c.1, hcm⟩⟩ : FacePoset (univ : Set K.Realization)) =
          ⟨n, idx⟩ := by
      rintro m rfl _; congr 1; exact (K.realizationCellEquiv m).symm_apply_apply idx
    exact hfp (Nat.sub_eq_of_eq_add c.2) _
  map_rel_iff' {σ τ} := by
    rw [FacePoset.le_iff, FacePoset.closedCell_def, FacePoset.closedCell_def]
    dsimp only [Equiv.coe_fn_mk]
    rw [K.closedCell_realizationCellEquiv_symm, K.closedCell_realizationCellEquiv_symm]
    refine ⟨fun hsub ↦ ?_, fun hsub _ hx ↦ hx.trans (show σ.1 ⊆ τ.1 from hsub)⟩
    obtain ⟨_, hx⟩ := openCell_nonempty (C := (univ : Set K.Realization)) (σ.1.card - 1)
      ((K.realizationCellEquiv (σ.1.card - 1)).symm ⟨σ,
        (Nat.sub_add_cancel (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem σ.2))).symm⟩)
    rw [K.openCell_realizationCellEquiv_symm] at hx; exact show σ.1 ⊆ τ.1 from hx ▸ hsub hx.subset

/-- Dimension of `facePosetOrderIso K σ`. -/
@[simp, grind =] theorem facePosetOrderIso_dim (K : AbstractSimplicialComplex ι) (σ : Face K) :
    (facePosetOrderIso K σ).dim = σ.1.card - 1 := by rfl

/-- Cardinality of `(facePosetOrderIso K).symm e`. -/
@[simp, grind =] theorem facePosetOrderIso_symm_card (K : AbstractSimplicialComplex ι)
    (e : FacePoset (univ : Set K.Realization)) :
    ((facePosetOrderIso K).symm e).1.card = e.dim + 1 := (K.realizationCellEquiv e.dim e.index).2

/-- Forward evaluation of `facePosetOrderIso K`. -/
theorem facePosetOrderIso_apply (K : AbstractSimplicialComplex ι) (σ : Face K) :
    facePosetOrderIso K σ = ⟨σ.1.card - 1, (K.realizationCellEquiv (σ.1.card - 1)).symm
      ⟨σ, (Nat.sub_add_cancel (Finset.card_pos.mpr
        (K.isRelLowerSet_faces.prop_of_mem σ.2))).symm⟩⟩ := by rfl

/-- Underlying face of `(facePosetOrderIso K).symm e`. -/
theorem facePosetOrderIso_symm_apply (K : AbstractSimplicialComplex ι)
    (e : FacePoset (univ : Set K.Realization)) :
    (facePosetOrderIso K).symm e = (K.realizationCellEquiv e.dim e.index).1 := by rfl

private lemma cw_ssubset_card (K : AbstractSimplicialComplex ι)
    {a b : FacePoset (univ : Set K.Realization)} (hle : a ≤ b) (hd : b.dim = a.dim + 1) :
    ((facePosetOrderIso K).symm a).1 ⊂ ((facePosetOrderIso K).symm b).1 ∧
      ((facePosetOrderIso K).symm b).1.card = ((facePosetOrderIso K).symm a).1.card + 1 :=
  have hcd : ((facePosetOrderIso K).symm b).1.card = ((facePosetOrderIso K).symm a).1.card + 1 := by
    rw [facePosetOrderIso_symm_card, facePosetOrderIso_symm_card, hd]
  ⟨Finset.ssubset_iff_subset_ne.mpr ⟨(facePosetOrderIso K).symm.monotone hle,
    fun h ↦ by have := congrArg Finset.card h; omega⟩, hcd⟩

private lemma cw_dim_of_card (K : AbstractSimplicialComplex ι) {a b : Face K}
    (h : b.1.card = a.1.card + 1) : (facePosetOrderIso K b).dim =
      (facePosetOrderIso K a).dim + 1 := by
  have := Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem a.2)
  simp only [facePosetOrderIso_dim]; omega

/-- Bijection between simplicial primitive vector fields and CW cell pairs on `|K|`. -/
noncomputable def cellPairEquiv (K : AbstractSimplicialComplex ι) :
    K.PrimitiveVectorField ≃ CWCellPair (univ : Set K.Realization) :=
  ⟨fun p ↦ ⟨facePosetOrderIso K p.lower, facePosetOrderIso K p.upper,
      (facePosetOrderIso K).monotone p.subset, cw_dim_of_card K p.card_eq⟩,
   fun q ↦ ⟨(facePosetOrderIso K).symm q.face, (facePosetOrderIso K).symm q.coface,
      (facePosetOrderIso K).symm.monotone q.face_le,
      by rw [facePosetOrderIso_symm_card, facePosetOrderIso_symm_card, q.dim_eq]⟩,
   fun p ↦ by cases p; simp only [OrderIso.symm_apply_apply],
   fun _ ↦ CWCellPair.ext (by simp) (by simp)⟩

/-- Forward evaluation of `cellPairEquiv K`. -/
theorem cellPairEquiv_apply (K : AbstractSimplicialComplex ι) (p : K.PrimitiveVectorField) :
    cellPairEquiv K p = ⟨facePosetOrderIso K p.lower, facePosetOrderIso K p.upper,
      (facePosetOrderIso K).monotone p.subset, by
        have := Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem p.lower.2)
        have := p.card_eq; simp only [facePosetOrderIso_dim]; omega⟩ := by rfl

/-- Lower cell of `cellPairEquiv K p`. -/
@[simp, grind =] theorem cellPairEquiv_face (K : AbstractSimplicialComplex ι)
    (p : K.PrimitiveVectorField) : (cellPairEquiv K p).face = facePosetOrderIso K p.lower := by rfl

/-- Upper cell of `cellPairEquiv K p`. -/
@[simp, grind =] theorem cellPairEquiv_coface (K : AbstractSimplicialComplex ι)
    (p : K.PrimitiveVectorField) :
    (cellPairEquiv K p).coface = facePosetOrderIso K p.upper := by rfl

/-- Regular-CW discrete vector field on `|K|` induced by a simplicial discrete gradient field. -/
noncomputable def toCWVectorField (K : AbstractSimplicialComplex ι) (V : K.DiscreteGradientField) :
    CWDiscreteVectorField (univ : Set K.Realization) := let Φ := facePosetOrderIso K
  ⟨cellPairEquiv K '' V.pairs,
   fun _ ⟨_, hp, h1⟩ _ ⟨_, hq, h2⟩ h ↦ by
     subst h1 h2; rw [V.isMatching.eq_of_lower_eq hp hq (Φ.injective h)],
   fun _ ⟨_, hp, h1⟩ _ ⟨_, hq, h2⟩ h ↦ by
     subst h1 h2; rw [V.isMatching.eq_of_upper_eq hp hq (Φ.injective h)],
   fun _ ⟨_, hp, h1⟩ _ ⟨_, hq, h2⟩ h ↦ by
     subst h1 h2; exact V.isMatching.lower_ne_upper hp hq (Φ.injective h)⟩

/-- Pair membership in `toCWVectorField K V`. -/
@[simp, grind =] theorem mem_toCWVectorField_iff (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : CWCellPair (univ : Set K.Realization)) :
    q ∈ (toCWVectorField K V).pairs ↔ (cellPairEquiv K).symm q ∈ V.pairs :=
  ⟨fun ⟨p, hp, h⟩ ↦ by rw [← h, Equiv.symm_apply_apply]; exact hp,
   fun h ↦ ⟨(cellPairEquiv K).symm q, h, (cellPairEquiv K).apply_symm_apply q⟩⟩

/-- `toCWVectorField K V` is acyclic for every simplicial discrete gradient field `V`. -/
theorem isAcyclic_toCWVectorField (K : AbstractSimplicialComplex ι) (V : K.DiscreteGradientField) :
    (toCWVectorField K V).IsAcyclic := by
  let Φ := facePosetOrderIso K
  have hstep : ∀ {a b}, (toCWVectorField K V).VStep a b →
      ∃ u, (K.hasseGradientDigraph V.pairs).Adj (Φ.symm a) u ∧
        (K.hasseGradientDigraph V.pairs).Adj u (Φ.symm b) := by
    rintro a b ⟨_, ⟨p, hpV, rfl⟩, hfa, hle, hdim, hne⟩
    have hpa : p.lower = Φ.symm a := by simpa [Φ, cellPairEquiv] using congrArg Φ.symm hfa
    have hsc := cw_ssubset_card K hle hdim
    exact ⟨p.upper, hpa ▸ K.hasseGradientDigraph_adj_of_mem hpV,
      K.hasseGradientDigraph_adj_down (by simpa [Φ, cellPairEquiv] using hsc.1.subset)
        (by simpa [Φ, cellPairEquiv] using hsc.2) fun ⟨_, hqV, hq1, hq2⟩ ↦ by
          obtain rfl := V.isMatching.eq_of_upper_eq hqV hpV hq2
          exact hne (Φ.symm.injective (hq1.symm.trans hpa))⟩
  have hwalk {a b} (hab : Relation.TransGen (toCWVectorField K V).VStep a b) :
      ∃ w : TauCeti.ArrowWalk (K.hasseGradientDigraph V.pairs).AdjHom (Φ.symm a) (Φ.symm b),
        0 < w.length := by
    induction hab with
    | single hs =>
      obtain ⟨_, h1, h2⟩ :=
        hstep hs; exact ⟨((TauCeti.ArrowWalk.nil _).cons ⟨h1⟩).cons ⟨h2⟩, by simp⟩
    | tail _ hs ih =>
      obtain ⟨w, _⟩ := ih; obtain ⟨_, h1, h2⟩ := hstep hs
      exact ⟨(w.cons ⟨h1⟩).cons ⟨h2⟩, by change 0 < w.length + 1 + 1; omega⟩
  intro e he; obtain ⟨w, hw⟩ := hwalk he
  have := (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp V.isAcyclic) _ w; omega

/-- Bijection between simplicial discrete gradient fields and acyclic CW vector fields on `|K|`. -/
noncomputable def discreteGradientFieldEquivAcyclicCW (K : AbstractSimplicialComplex ι) :
    K.DiscreteGradientField ≃
      {W : CWDiscreteVectorField (univ : Set K.Realization) // W.IsAcyclic} where
  toFun V := ⟨toCWVectorField K V, isAcyclic_toCWVectorField K V⟩
  invFun W :=
    have hM : K.IsMatching ((cellPairEquiv K).symm '' W.1.pairs) := by
      rw [K.isMatching_iff]; rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      let e := (facePosetOrderIso K).symm
      exact ⟨fun h ↦ hne (congrArg _ (W.1.face_inj p hp q hq (e.injective h))),
        fun h ↦ W.1.disjoint_face_coface p hp q hq (e.injective h),
        fun h ↦ W.1.disjoint_face_coface q hq p hp (e.injective h.symm),
        fun h ↦ hne (congrArg _ (W.1.coface_inj p hp q hq (e.injective h)))⟩
    ⟨(cellPairEquiv K).symm '' W.1.pairs, hM, by_contra fun hnot ↦ by
      obtain ⟨k, α, β, hp, hn, hcl⟩ := exists_closed_alternating_of_not_isAcyclic hM hnot
      let Φ := facePosetOrderIso K
      have hst (i : Fin (k + 1)) : W.1.VStep (Φ (α i.castSucc)) (Φ (α i.succ)) := by
        obtain ⟨_, ⟨q, hqW, rfl⟩, h1, h2⟩ := hp i
        have hq1 : q.face = Φ (α i.castSucc) := by simpa [Φ, cellPairEquiv] using congrArg Φ h1
        have hq2 : q.coface = Φ (β i) := by simpa [Φ, cellPairEquiv] using congrArg Φ h2
        exact ⟨q, hqW, hq1, hq2.symm ▸ Φ.monotone (hn i).1.subset,
          by rw [q.dim_eq, hq1]; simp only [Φ, facePosetOrderIso_dim, (hn i).2.2],
          fun h ↦ (hn i).2.1 (Φ.injective h)⟩
      have htg : ∀ m (_ : m ≤ k + 1) (_ : 0 < m),
          Relation.TransGen W.1.VStep (Φ (α 0)) (Φ (α ⟨m, by omega⟩)) := fun m ↦ by
        induction m with
        | zero => intro _ h0; omega
        | succ m ih =>
          intro hm _; by_cases hm0 : m = 0
          · subst hm0; exact .single (hst 0)
          · exact (ih (by omega) (by omega)).tail (hst ⟨m, by omega⟩)
      exact W.2 (Φ (α 0)) (congrArg Φ hcl ▸ htg (k + 1) le_rfl (Nat.succ_pos k))⟩
  left_inv V := by
    ext p; change p ∈ (cellPairEquiv K).symm '' (cellPairEquiv K '' V.pairs) ↔ _
    rw [image_image]; simp
  right_inv W :=
    Subtype.ext <| CWDiscreteVectorField.ext <| by ext q; simp [mem_toCWVectorField_iff]

/-- Underlying CW discrete vector field of `discreteGradientFieldEquivAcyclicCW K V`. -/
@[simp, grind =]
theorem discreteGradientFieldEquivAcyclicCW_apply (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) :
    (discreteGradientFieldEquivAcyclicCW K V).1 = toCWVectorField K V := by rfl

/-- Pair set of `(discreteGradientFieldEquivAcyclicCW K).symm W`. -/
@[simp, grind =]
theorem discreteGradientFieldEquivAcyclicCW_symm_pairs (K : AbstractSimplicialComplex ι)
    (W : {W : CWDiscreteVectorField (univ : Set K.Realization) // W.IsAcyclic}) :
    ((discreteGradientFieldEquivAcyclicCW K).symm W).pairs =
      (cellPairEquiv K).symm '' W.1.pairs := by rfl

/-- Equivalence between simplicial and regular-CW discrete Morse functions on `|K|`. -/
noncomputable def discreteMorseEquivCW (K : AbstractSimplicialComplex ι) :
    {f : Face K → ℝ // K.IsDiscreteMorse f} ≃
      CWDiscreteMorseFunction (univ : Set K.Realization) where
  toFun f := let Φ := facePosetOrderIso K
    ⟨fun e ↦ f.1 (Φ.symm e),
      fun σ _ ⟨h1, d1, f1⟩ _ ⟨h2, d2, f2⟩ ↦
        have c1 := cw_ssubset_card K h1 d1; have c2 := cw_ssubset_card K h2 d2
        Φ.symm.injective <| ((K.isDiscreteMorse_iff.mp f.2) (Φ.symm σ)).1
          (K.mem_cofaceBadSet_iff.mpr ⟨c1.1, c1.2, f1⟩)
          (K.mem_cofaceBadSet_iff.mpr ⟨c2.1, c2.2, f2⟩),
      fun σ _ ⟨h1, d1, f1⟩ _ ⟨h2, d2, f2⟩ ↦
        have c1 := cw_ssubset_card K h1 d1; have c2 := cw_ssubset_card K h2 d2
        Φ.symm.injective <| ((K.isDiscreteMorse_iff.mp f.2) (Φ.symm σ)).2
          (K.mem_faceBadSet_iff.mpr ⟨c1.1, c1.2, f1⟩)
          (K.mem_faceBadSet_iff.mpr ⟨c2.1, c2.2, f2⟩)⟩
  invFun g := ⟨fun σ ↦ g.toFun (facePosetOrderIso K σ), by
    rw [K.isDiscreteMorse_iff]; intro σ; let Φ := facePosetOrderIso K
    refine ⟨fun _ h1 _ h2 ↦ ?_, fun _ h1 _ h2 ↦ ?_⟩
    · have h1 := K.mem_cofaceBadSet_iff.mp h1; have h2 := K.mem_cofaceBadSet_iff.mp h2
      exact Φ.injective (g.upper_subsingleton (Φ σ) ⟨Φ.monotone h1.1.subset,
        cw_dim_of_card K h1.2.1, h1.2.2⟩ ⟨Φ.monotone h2.1.subset, cw_dim_of_card K h2.2.1, h2.2.2⟩)
    · have h1 := K.mem_faceBadSet_iff.mp h1; have h2 := K.mem_faceBadSet_iff.mp h2
      exact Φ.injective (g.lower_subsingleton (Φ σ) ⟨Φ.monotone h1.1.subset,
        cw_dim_of_card K h1.2.1, h1.2.2⟩ ⟨Φ.monotone h2.1.subset, cw_dim_of_card K h2.2.1, h2.2.2⟩)⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp only [OrderIso.symm_apply_apply])
  right_inv _ :=
    CWDiscreteMorseFunction.ext (funext fun _ ↦ by simp only [OrderIso.apply_symm_apply])

/-- Value of `discreteMorseEquivCW K f` at a CW cell `e`. -/
@[simp, grind =]
theorem discreteMorseEquivCW_apply (K : AbstractSimplicialComplex ι)
    (f : {f : Face K → ℝ // K.IsDiscreteMorse f}) (e : FacePoset (univ : Set K.Realization)) :
    (discreteMorseEquivCW K f).toFun e = f.1 ((facePosetOrderIso K).symm e) := by rfl

/-- Value of `(discreteMorseEquivCW K).symm g` at a simplicial face `σ`. -/
@[simp, grind =]
theorem discreteMorseEquivCW_symm_apply (K : AbstractSimplicialComplex ι)
    (g : CWDiscreteMorseFunction (univ : Set K.Realization)) (σ : Face K) :
    ((discreteMorseEquivCW K).symm g).1 σ = g.toFun (facePosetOrderIso K σ) := by rfl

/-- Critical cells are preserved under `discreteMorseEquivCW`. -/
theorem mem_criticalCells_discreteMorseEquivCW_iff (K : AbstractSimplicialComplex ι)
    (f : {f : Face K → ℝ // K.IsDiscreteMorse f}) (σ : Face K) :
    facePosetOrderIso K σ ∈ (discreteMorseEquivCW K f).criticalCells ↔ K.IsMorseCritical f.1 σ := by
  rw [CWDiscreteMorseFunction.mem_criticalCells_iff, K.isMorseCritical_iff_forall]
  let Φ := facePosetOrderIso K; refine ⟨fun ⟨hu, hd⟩ ↦ ⟨fun τ hs hc ↦ ?_, fun ν hs hc ↦ ?_⟩,
    fun ⟨hu, hd⟩ ↦ ⟨fun τ hl hm ↦ ?_, fun ν hl hm ↦ ?_⟩⟩
  · simpa [Φ] using hu (Φ τ) (Φ.monotone hs.subset) (cw_dim_of_card K hc)
  · simpa [Φ] using hd (Φ ν) (Φ.monotone hs.subset) (cw_dim_of_card K hc)
  · have ⟨hs, hc⟩ := cw_ssubset_card K hl hm; simp only [OrderIso.symm_apply_apply] at hs hc
    simpa [Φ] using hu (Φ.symm τ) hs hc
  · have ⟨hs, hc⟩ := cw_ssubset_card K hl hm; simp only [OrderIso.symm_apply_apply] at hs hc
    simpa [Φ] using hd (Φ.symm ν) hs hc

/-- **Forman's Acyclicity Equivalence on finite simplicial realizations**: a CW discrete vector
field on `K.realizationCWComplex` is acyclic iff it is the gradient field of a CW Morse function. -/
theorem realization_cwVectorField_isGradient_iff_isAcyclic (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (W : CWDiscreteVectorField (univ : Set K.Realization)) :
    (∃ g : CWDiscreteMorseFunction (univ : Set K.Realization),
      W.pairs = {p : CWCellPair (univ : Set K.Realization) | g.toFun p.coface ≤ g.toFun p.face}) ↔
      W.IsAcyclic := by
  have hpairs (f : {f : Face K → ℝ // K.IsDiscreteMorse f}) :
      (toCWVectorField K (K.gradientFieldOfMorse f.2)).pairs = {q |
        (discreteMorseEquivCW K f).toFun q.coface ≤ (discreteMorseEquivCW K f).toFun q.face} :=
    Set.ext fun q ↦ by
      rw [mem_toCWVectorField_iff, K.gradientFieldOfMorse_pairs, K.mem_gradientPairs_iff]; rfl
  constructor
  · rintro ⟨g, hgp⟩; let f := (discreteMorseEquivCW K).symm g
    exact (CWDiscreteVectorField.ext <| hgp.trans <| by
      rw [hpairs f, (discreteMorseEquivCW K).apply_symm_apply g]) ▸ isAcyclic_toCWVectorField K _
  · intro hacyc; let V := (discreteGradientFieldEquivAcyclicCW K).symm ⟨W, hacyc⟩
    obtain ⟨f, hf, hgf⟩ := K.exists_isDiscreteMorse_of_discreteGradientField V
    have hW : toCWVectorField K V = W :=
      congrArg Subtype.val ((discreteGradientFieldEquivAcyclicCW K).apply_symm_apply ⟨W, hacyc⟩)
    exact ⟨discreteMorseEquivCW K ⟨f, hf⟩, by rw [← hW, ← hgf, hpairs ⟨f, hf⟩]⟩

end RegularCWBridge

/-! ### 2. Elementary Collapse Theorem and Forman's Sublevel Collapse Theorem -/

section CollapseAndSublevel

variable {ι : Type*}

private abbrev PreReal (K : PreAbstractSimplicialComplex ι) : Type _ :=
  {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K}

private noncomputable abbrev preIncl {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    C(PreReal K, PreReal L) :=
  ContinuousMap.inclusion
    (s := {x : Realization (⊤ : AbstractSimplicialComplex ι) | x.1.support ∈ K})
    (t := {x : Realization (⊤ : AbstractSimplicialComplex ι) | x.1.support ∈ L}) fun _ hx ↦ h hx

private noncomputable def preHomeoAbstract (A : AbstractSimplicialComplex ι) :
    PreReal A.toPreAbstractSimplicialComplex ≃ₜ A.Realization :=
  (A.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl).trans
    ((Homeomorph.setCongr (eq_univ_of_forall
      (s := {x : A.Realization | x.1.support ∈ A.toPreAbstractSimplicialComplex})
      fun x ↦ support_mem A x)).trans (Homeomorph.Set.univ _))

/-- A finite simplicial collapse induces a homotopy equivalence on precomplex realizations. -/
theorem collapsesTo_preRealization_homotopyEquiv {K L : PreAbstractSimplicialComplex ι}
    (h : K.CollapsesTo L) :
    Nonempty ({x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K} ≃ₕ
      {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ L}) :=
  let ⟨r, hr, hR⟩ := h.exists_strong_deformation_retraction (A := ⊤) le_top
  ⟨(ContinuousMap.HomotopyEquiv.ofDeformationRetraction (preIncl h.le) r hr hR.homotopic.symm).symm⟩

/-- An elementary simplicial collapse induces a homotopy equivalence on precomplex realizations. -/
theorem elementaryCollapsesTo_preRealization_homotopyEquiv {K L : PreAbstractSimplicialComplex ι}
    (h : K.ElementaryCollapsesTo L) :
    Nonempty ({x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K} ≃ₕ
      {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ L}) :=
  collapsesTo_preRealization_homotopyEquiv (CollapsesTo.single h)

/-- A finite simplicial collapse induces a homotopy equivalence on geometric realizations. -/
theorem collapsesTo_realization_homotopyEquiv {K L : AbstractSimplicialComplex ι}
    (h : K.toPreAbstractSimplicialComplex.CollapsesTo L.toPreAbstractSimplicialComplex) :
    Nonempty (K.Realization ≃ₕ L.Realization) :=
  let ⟨e⟩ := collapsesTo_preRealization_homotopyEquiv h
  ⟨((preHomeoAbstract K).symm.toHomotopyEquiv.trans e).trans (preHomeoAbstract L).toHomotopyEquiv⟩

/-- **Elementary Collapse Theorem**: an elementary collapse induces `|K| ≃ₕ |L|`. -/
theorem elementaryCollapsesTo_realization_homotopyEquiv {K L : AbstractSimplicialComplex ι}
    (h : K.toPreAbstractSimplicialComplex.ElementaryCollapsesTo L.toPreAbstractSimplicialComplex) :
    Nonempty (K.Realization ≃ₕ L.Realization) :=
  collapsesTo_realization_homotopyEquiv (CollapsesTo.single h)

/-- The **sublevel complex** `K(c)` of `f : Face K → ℝ` at threshold `c`. -/
def sublevelComplex (K : AbstractSimplicialComplex ι) (f : Face K → ℝ) (c : ℝ) :
    PreAbstractSimplicialComplex ι :=
  ⟨{τ : Finset ι | τ ∈ K ∧ ∃ σ : Face K, τ ⊆ σ.1 ∧ f σ ≤ c}, fun _ ⟨hτK, σ, hτσ, hσc⟩ ↦
    ⟨K.isRelLowerSet_faces.prop_of_mem hτK, fun _ hsub hne ↦
      ⟨K.isRelLowerSet_faces.mem_of_le hτK hsub hne, σ, hsub.trans hτσ, hσc⟩⟩⟩

/-- Membership characterization for `sublevelComplex`. -/
@[grind =]
theorem mem_sublevelComplex_iff {K : AbstractSimplicialComplex ι} {f : Face K → ℝ} {c : ℝ}
    {τ : Finset ι} : τ ∈ sublevelComplex K f c ↔ τ ∈ K ∧ ∃ σ : Face K, τ ⊆ σ.1 ∧ f σ ≤ c := by rfl

/-- Every sublevel complex of `K` is a subcomplex of `K`. -/
theorem sublevelComplex_le (K : AbstractSimplicialComplex ι) (f : Face K → ℝ) (c : ℝ) :
    sublevelComplex K f c ≤ K.toPreAbstractSimplicialComplex := fun _ h ↦ h.1

/-- `sublevelComplex` is monotone in the threshold `c`. -/
theorem sublevelComplex_mono {K : AbstractSimplicialComplex ι} {f : Face K → ℝ} {a b : ℝ}
    (hab : a ≤ b) : sublevelComplex K f a ≤ sublevelComplex K f b :=
  fun _ ⟨hτK, σ, hsub, hle⟩ ↦ ⟨hτK, σ, hsub, hle.trans hab⟩

/-- Sublevel complexes of a finite complex have finitely many faces. -/
theorem finite_faces_sublevelComplex {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (f : Face K → ℝ) (c : ℝ) : (sublevelComplex K f c).faces.Finite :=
  hfin.subset (sublevelComplex_le K f c)

private lemma le_or_paired_of_subset_le {K : AbstractSimplicialComplex ι} {f : Face K → ℝ}
    (hf : K.IsDiscreteMorse f) {c : ℝ} :
    ∀ (d : ℕ) (τ σ : Face K), τ.1 ⊆ σ.1 → σ.1.card - τ.1.card = d → f σ ≤ c →
      f τ ≤ c ∨ ∃ ρ : Face K,
        (τ.1, ρ.1) ∈ toPreVectorField (K.gradientFieldOfMorse hf) ∧ f ρ ≤ c := by
  classical
  intro d; induction d with
  | zero =>
    intro τ σ hsub hdiff hσc
    have hc : τ.1.card = σ.1.card := le_antisymm (Finset.card_le_card hsub) (by omega)
    exact .inl ((Subtype.ext (Finset.eq_of_subset_of_card_le hsub hc.ge) : τ = σ) ▸ hσc)
  | succ k ih =>
    intro τ σ hsub hdiff hσc; have hle := Finset.card_le_card hsub; by_cases hk : k = 0
    · subst hk; by_cases hlt : f τ < f σ
      · exact .inl (hlt.le.trans hσc)
      · exact .inr ⟨σ, mem_toPreVectorField_iff.mpr ⟨⟨τ, σ, hsub, by omega⟩,
          by rw [K.gradientFieldOfMorse_pairs, K.mem_gradientPairs_iff]; exact not_lt.mp hlt,
          rfl, rfl⟩, hσc⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
        (by rw [Finset.card_sdiff_of_subset hsub]; omega : 1 < (σ.1 \ τ.1).card)
      have hmk z (hz : z ∈ σ.1 \ τ.1) : τ.1 ⊆ σ.1.erase z := fun w hw ↦
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ hw), hsub hw⟩
      let mkF z (hz : z ∈ σ.1 \ τ.1) : Face K := ⟨σ.1.erase z,
        K.isRelLowerSet_faces.mem_of_le σ.2 (Finset.erase_subset _ _)
          ((K.isRelLowerSet_faces.prop_of_mem τ.2).mono (hmk z hz))⟩
      have hbad z (hz : z ∈ σ.1 \ τ.1) (hle : f σ ≤ f (mkF z hz)) :=
        (K.mem_faceBadSet_iff).mpr ⟨Finset.erase_ssubset (Finset.mem_sdiff.mp hz).1,
          (Finset.card_erase_add_one (Finset.mem_sdiff.mp hz).1).symm, hle⟩
      obtain ⟨z, hz, hlt⟩ : ∃ z, ∃ hz : z ∈ σ.1 \ τ.1, f (mkF z hz) < f σ := by_contra fun hno ↦ by
        push Not at hno
        have hEq := (K.isDiscreteMorse_iff.mp hf σ).2 (hbad x hx (hno x hx)) (hbad y hy (hno y hy))
        have hm : x ∈ (mkF y hy).1 := Finset.mem_erase.mpr ⟨hxy, (Finset.mem_sdiff.mp hx).1⟩
        rw [← congrArg Subtype.val hEq] at hm; exact (Finset.mem_erase.mp hm).1 rfl
      have := Finset.card_erase_add_one (Finset.mem_sdiff.mp hz).1
      exact ih τ (mkF z hz) (hmk z hz) (by change (σ.1.erase z).card - τ.1.card = k; omega)
        (hlt.le.trans hσc)

/-- **Discrete Morse sublevel membership lemma**: `τ ∈ K(c)` iff `f τ ≤ c` or `τ` is paired upward
with `ρ` satisfying `f ρ ≤ c`. -/
theorem mem_sublevelComplex_iff_of_isDiscreteMorse {K : AbstractSimplicialComplex ι}
    {f : Face K → ℝ} (hf : K.IsDiscreteMorse f) {c : ℝ} (τ : Face K) :
    τ.1 ∈ sublevelComplex K f c ↔ f τ ≤ c ∨
      ∃ ρ : Face K, (τ.1, ρ.1) ∈ toPreVectorField (K.gradientFieldOfMorse hf) ∧ f ρ ≤ c := by
  refine ⟨fun ⟨_, σ, hsub, hσc⟩ ↦ le_or_paired_of_subset_le hf _ τ σ hsub rfl hσc,
    fun h ↦ h.elim (fun hτc ↦ ⟨τ.2, τ, Finset.Subset.rfl, hτc⟩) fun ⟨ρ, hpair, hρc⟩ ↦ ?_⟩
  obtain ⟨p, _, hp1, hp2⟩ := mem_toPreVectorField_iff.mp hpair; dsimp only at hp1 hp2
  exact ⟨τ.2, ρ, hp1 ▸ hp2 ▸ p.subset, hρc⟩

/-- No gradient pair of a discrete Morse function straddles a sublevel complex. -/
theorem mem_sublevelComplex_pair_iff {K : AbstractSimplicialComplex ι} {f : Face K → ℝ}
    (hf : K.IsDiscreteMorse f) {c : ℝ} {q : Finset ι × Finset ι}
    (hq : q ∈ toPreVectorField (K.gradientFieldOfMorse hf)) :
    q.1 ∈ sublevelComplex K f c ↔ q.2 ∈ sublevelComplex K f c := by
  obtain ⟨p, hp, h1, h2⟩ := mem_toPreVectorField_iff.mp hq; rw [← h1, ← h2]
  have hle : f p.upper ≤ f p.lower := by
    rw [K.gradientFieldOfMorse_pairs, K.mem_gradientPairs_iff] at hp; exact hp
  refine ⟨fun hlow ↦ ?_, fun ⟨_, σ, hsub, hσc⟩ ↦ ⟨p.lower.2, σ, p.subset.trans hsub, hσc⟩⟩
  rcases (mem_sublevelComplex_iff_of_isDiscreteMorse hf p.lower).mp hlow with hlc | ⟨ρ, hρp, hρc⟩
  · exact ⟨p.upper.2, p.upper, Finset.Subset.rfl, hle.trans hlc⟩
  · have hρeq : ρ = p.upper := Subtype.ext <|
      (toPreVectorField (K.gradientFieldOfMorse hf)).snd_unique hρp
        (mem_toPreVectorField_iff.mpr ⟨p, hp, rfl, rfl⟩)
    exact ⟨p.upper.2, p.upper, Finset.Subset.rfl, hρeq ▸ hρc⟩

/-- A critical face `σ` of `f` lies in `sublevelComplex K f c` iff `f σ ≤ c`. -/
theorem mem_sublevelComplex_of_isMorseCritical_iff {K : AbstractSimplicialComplex ι}
    {f : Face K → ℝ} (hf : K.IsDiscreteMorse f) {c : ℝ} {σ : Face K}
    (hcrit : K.IsMorseCritical f σ) : σ.1 ∈ sublevelComplex K f c ↔ f σ ≤ c := by
  rw [mem_sublevelComplex_iff_of_isDiscreteMorse hf σ]; exact or_iff_left fun ⟨_, hpair, _⟩ ↦
    let ⟨p, hp, hp1, _⟩ := mem_toPreVectorField_iff.mp hpair
    ((K.isCriticalFace_iff.mp ((K.isCriticalFace_gradientFieldOfMorse_iff hf σ).mpr hcrit))
      p hp).1 (Subtype.ext hp1.symm)

private lemma mem_preSup_iff {K L : PreAbstractSimplicialComplex ι} {τ : Finset ι} :
    τ ∈ K ⊔ L ↔ τ ∈ K ∨ τ ∈ L := Iff.rfl

/-- **Forman's Sublevel Collapse Theorem**: if `K` is finite, `f` is discrete Morse on `K`, `a ≤ b`,
and no `f`-critical face satisfies `a < f σ ≤ b`, then `K(b)` collapses to `K(a)`. -/
theorem sublevelComplex_collapsesTo_of_no_critical {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {f : Face K → ℝ} (hf : K.IsDiscreteMorse f) {a b : ℝ} (hab : a ≤ b)
    (hcrit : ∀ σ : Face K, K.IsMorseCritical f σ → ¬ (a < f σ ∧ f σ ≤ b)) :
    (sublevelComplex K f b).CollapsesTo (sublevelComplex K f a) := by
  let V := toPreVectorField (K.gradientFieldOfMorse hf)
  let Kb := sublevelComplex K f b; let Ka := sublevelComplex K f a
  let Vb : DiscreteVectorField Kb := ⟨{p ∈ V.pairs | p.2 ∈ Kb},
    fun _ _ hp ↦ memAug_of_mem ((mem_sublevelComplex_pair_iff hf hp.1).mpr hp.2),
    fun _ _ hp ↦ memAug_of_mem hp.2, fun _ _ hp ↦ V.ssubset_of_mem hp.1,
    fun _ _ hp ↦ V.card_eq_succ hp.1, fun _ _ _ _ h1 h2 hd ↦ V.unique_mem h1.1 h2.1 hd⟩
  have hVb_grad : Vb.IsGradient := (isGradient_def Vb).mpr fun k γ hcl ↦
    (isGradient_def V).mp (toPreVectorField_isGradient _) k
      ⟨γ.alpha, γ.beta, fun i ↦ (γ.paired i).1, γ.next_ssubset, γ.next_card, γ.next_ne⟩
      ((VPath.isClosed_iff _).mpr ((VPath.isClosed_iff γ).mp hcl))
  obtain ⟨m, F, hF0, hFm, hsteps⟩ :=
    exists_filtration (finite_faces_sublevelComplex hfin f b) hVb_grad
  have hsup_eq : ∀ {L₁ L₂ : PreAbstractSimplicialComplex ι}, L₁ ≤ L₂ →
      (∀ τ ∈ L₂, τ ∈ L₁ ∨ τ ∈ Ka) → Ka ⊔ L₂ = Ka ⊔ L₁ := fun hle hsub ↦ SetLike.ext fun τ ↦ by
    simp only [mem_preSup_iff]
    exact ⟨fun h ↦ h.elim Or.inl fun h₂ ↦ (hsub τ h₂).symm, fun h ↦ h.imp_right fun h₁ ↦ hle h₁⟩
  have hcoll : ∀ t : Fin (m + 1), (Ka ⊔ F t).CollapsesTo Ka := fun t ↦ by
    induction t using Fin.induction with
    | zero => rw [hF0, sup_bot_eq]
    | succ i ih =>
      rcases hsteps i with ⟨σ, hσcrit, _, _, hmem⟩ | ⟨α, β, hpair, hstep, hmem⟩
      · have hσKb := Vb.mem_of_isCritical hσcrit; have hσK := sublevelComplex_le K f b hσKb
        have hσV : V.IsCritical σ := by
          rw [isCritical_def] at hσcrit ⊢; refine ⟨hσK, .inl ?_⟩
          have hnot := hσcrit.2.resolve_right fun ⟨_, he⟩ ↦
            fst_ne_empty_of_mem_toPreVectorField he.1 rfl
          rw [isPaired_def, isTail_def, isHead_def, not_or] at hnot ⊢
          exact ⟨fun ⟨β, hβ⟩ ↦ hnot.1 ⟨β, hβ, (mem_sublevelComplex_pair_iff hf hβ).mp hσKb⟩,
            fun ⟨α, hα⟩ ↦ hnot.2 ⟨α, hα, hσKb⟩⟩
        have hσm := (K.isCriticalFace_gradientFieldOfMorse_iff hf ⟨σ, hσK⟩).mp
          ((isCritical_toPreVectorField_face_iff _ _).mp hσV)
        have hσKa : σ ∈ Ka := (mem_sublevelComplex_of_isMorseCritical_iff hf hσm).mpr <|
          by_contra fun hgt ↦ hcrit ⟨σ, hσK⟩ hσm
            ⟨not_le.mp hgt, (mem_sublevelComplex_of_isMorseCritical_iff hf hσm).mp hσKb⟩
        exact (hsup_eq (fun _ h ↦ (hmem _).mpr (.inl h)) fun _ h ↦
          ((hmem _).mp h).imp_right (by rintro rfl; exact hσKa)) ▸ ih
      · have hpairV : (α, β) ∈ V := (mem_restrictNonempty_iff.mp hpair).1.1
        by_cases hαKa : α ∈ Ka
        · have hβKa := (mem_sublevelComplex_pair_iff hf hpairV).mp hαKa
          exact (hsup_eq (fun _ h ↦ (hmem _).mpr (.inl h)) fun _ h ↦ ((hmem _).mp h).imp_right
            fun h' ↦ h'.elim (by rintro rfl; exact hαKa) (by rintro rfl; exact hβKa)) ▸ ih
        · have hβKa : β ∉ Ka := fun h ↦ hαKa ((mem_sublevelComplex_pair_iff hf hpairV).mpr h)
          obtain ⟨σ₀, τ₀, hfree₀, _, hmem₀⟩ := hstep.exists_pair
          have ⟨rfl, rfl⟩ : σ₀ = α ∧ τ₀ = β := by
            rcases ((hmem σ₀).mp hfree₀.lower_mem).resolve_left fun hc ↦
                ((hmem₀ σ₀).mp hc).2.1 rfl with rfl | rfl <;>
              rcases ((hmem τ₀).mp hfree₀.upper_mem).resolve_left fun hc ↦
                ((hmem₀ τ₀).mp hc).2.2 rfl with rfl | rfl
            · exact absurd rfl hfree₀.lower_ssubset_upper.ne
            · exact ⟨rfl, rfl⟩
            · have := Finset.card_lt_card (V.ssubset_of_mem hpairV)
              have := Finset.card_lt_card hfree₀.lower_ssubset_upper; omega
            · exact absurd rfl hfree₀.lower_ssubset_upper.ne
          have hfree_sup : IsFreePair (Ka ⊔ F i.succ) σ₀ τ₀ :=
            ⟨.inr hfree₀.lower_mem, .inr hfree₀.upper_mem, hfree₀.lower_ssubset_upper,
              fun ω hω hσω ↦ hω.elim (fun hωKa ↦ absurd ((Ka.isRelLowerSet_faces hωKa).2 hσω
                (Finset.nonempty_iff_ne_empty.mpr
                  (fst_ne_empty_of_mem_toPreVectorField hpairV))) hαKa)
                (fun hωF ↦ hfree₀.eq_lower_or_eq_upper hωF hσω)⟩
          have hdel : Ka ⊔ F i.castSucc = deletion (Ka ⊔ F i.succ) σ₀ := SetLike.ext fun τ ↦ by
            rw [mem_deletion, mem_deletion_of_isFreePair _ hfree_sup]
            simp only [mem_preSup_iff, hmem]
            exact ⟨fun h ↦ h.elim (fun hKa ↦ ⟨.inl hKa, fun h ↦ hαKa (h ▸ hKa),
              fun h ↦ hβKa (h ▸ hKa)⟩) (fun hF ↦ ⟨.inr (.inl hF), ((hmem₀ τ).mp hF).2⟩),
              fun ⟨h, h1, h2⟩ ↦ h.elim .inl fun h' ↦ h'.elim .inr fun h'' ↦
                h''.elim (fun e ↦ absurd e h1) (fun e ↦ absurd e h2)⟩
          exact ih.head (ElementaryCollapsesTo.of_isFreePair hfree_sup hdel)
  change Kb.CollapsesTo Ka; exact (show Ka ⊔ F (Fin.last m) = Kb by
    rw [hFm]; exact sup_eq_right.mpr (sublevelComplex_mono hab)) ▸ hcoll (Fin.last m)

/-- **Topological Forman Sublevel Theorem**: under Forman's Sublevel Collapse hypotheses,
`|sublevelComplex K f b| ≃ₕ |sublevelComplex K f a|`. -/
theorem sublevelComplex_homotopyEquiv_of_no_critical {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {f : Face K → ℝ} (hf : K.IsDiscreteMorse f) {a b : ℝ} (hab : a ≤ b)
    (hcrit : ∀ σ : Face K, K.IsMorseCritical f σ → ¬ (a < f σ ∧ f σ ≤ b)) :
    Nonempty ({x : Realization (⊤ : AbstractSimplicialComplex ι) //
        x.1.support ∈ sublevelComplex K f b} ≃ₕ
      {x : Realization (⊤ : AbstractSimplicialComplex ι) //
        x.1.support ∈ sublevelComplex K f a}) :=
  collapsesTo_preRealization_homotopyEquiv (sublevelComplex_collapsesTo_of_no_critical
    hfin hf hab hcrit)

end CollapseAndSublevel

/-! ### 3. Forman's Fundamental CW Homotopy Equivalence Theorem and Sphere-Wedge Corollary -/

section FundamentalCWTheorem

universe u

private lemma isClosedEmbedding_inclusion_pre {ι : Type u}
    {Kprev Knext : PreAbstractSimplicialComplex ι} (hle : Kprev ≤ Knext) :
    IsClosedEmbedding (preIncl hle) :=
  .of_continuous_injective_isClosedMap (preIncl hle).continuous
    (fun _ _ h ↦ Subtype.ext (congrArg (fun y : PreReal Knext ↦ y.1) h)) fun A hA ↦ by
    have hpre : (Subtype.val : PreReal Knext → Realization (⊤ : AbstractSimplicialComplex ι)) ⁻¹'
        ((Subtype.val : PreReal Kprev → Realization (⊤ : AbstractSimplicialComplex ι)) '' A) =
        preIncl hle '' A := Set.ext fun _ ↦ ⟨fun ⟨a, ha, he⟩ ↦ ⟨a, ha, Subtype.ext he⟩,
      fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, congrArg (fun y : PreReal Knext ↦ y.1) hax⟩⟩; rw [← hpre]
    exact ((isClosed_setOf_support_mem (le_top Kprev)).isClosedEmbedding_subtypeVal.isClosedMap A
      hA).preimage continuous_subtype_val

private lemma discreteMorseStep_cw_extend {ι : Type u} {K : PreAbstractSimplicialComplex ι}
    {V : DiscreteVectorField K} {Kprev Knext : PreAbstractSimplicialComplex ι}
    (hstep : V.DiscreteMorseStep Kprev Knext)
    (W : Type u) [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]
    (hfinW : RelCWComplex.Finite (univ : Set W)) (hW : Nonempty (W ≃ₕ PreReal Kprev))
    (hcells : ∀ p : ℕ, Nonempty (cell (univ : Set W) p ≃
      {σ : Finset ι // σ ∈ Kprev ∧ V.IsCritical σ ∧ σ.card = p + 1})) :
    ∃ (W' : Type u) (_ : TopologicalSpace W') (_ : T2Space W') (_ : CWComplex (univ : Set W'))
      (_ : RelCWComplex.Finite (univ : Set W')), Nonempty (W' ≃ₕ PreReal Knext) ∧
      ∀ p : ℕ, Nonempty (cell (univ : Set W') p ≃
        {σ : Finset ι // σ ∈ Knext ∧ V.IsCritical σ ∧ σ.card = p + 1}) := by
  classical
  have := hfinW; obtain ⟨h⟩ := hW
  rcases hstep with ⟨σ, hcrit, hnotprev, hfaces, hmem⟩ | ⟨α, β, hpair, hcoll, hmem⟩
  · have hσ_pos := Finset.card_pos.mpr (K.isRelLowerSet_faces (V.mem_of_isCritical hcrit)).1
    let d : ℕ := σ.card - 1; have hcard_eq : σ.card = d + 1 := (Nat.sub_add_cancel hσ_pos).symm
    let dF : PUnit.{u + 1} → ℕ := fun _ ↦ d
    let eσ : Fin (d + 1) ≃ σ := (σ.equivFinOfCardEq hcard_eq).symm
    let f : Fin (d + 1) ↪ ι := ⟨fun i ↦ (eσ i).1, fun _ _ hab ↦ eσ.injective (Subtype.ext hab)⟩
    have hf_img : Finset.univ.image f = σ := Finset.ext fun x ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eσ i).2, fun hx ↦ ⟨eσ.symm ⟨x, hx⟩,
        congrArg Subtype.val (eσ.apply_symm_apply _)⟩⟩
    let T := (⊤ : AbstractSimplicialComplex ι)
    have hf_top : Finset.univ.image f ∈ T := ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0)⟩
    let dH := TauCeti.diskHomeomorphClosedBall.{u} d; let ιB := TopCat.diskBoundaryInclusion.{u} d
    let diskHomeo : TopCat.disk.{u} d ≃ₜ {x : Realization T // x.1.support ⊆ σ} :=
      dH.trans ((simplexClosedBallHomeomorph T f hf_top).trans
        ⟨⟨fun x ↦ ⟨x.1, hf_img ▸ x.2⟩, fun x ↦ ⟨x.1, hf_img.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩)
    have hdisk_ne (z : TopCat.disk.{u} d) : (diskHomeo z).1.1.support ≠ σ ↔ z ∈ range ιB := by
      change (simplexClosedBallHomeomorph T f hf_top (dH z)).1.1.support ≠ σ ↔ _
      rw [← hf_img, simplexClosedBallHomeomorph_support_ne_iff,
        TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff.{u}]
    have hdisk_prev z (hz : z ∈ range ιB) : (diskHomeo z).1.1.support ∈ Kprev :=
      hfaces _ (by_contra fun hemp ↦ by
        have hsum := Realization.sum_eq_one T (diskHomeo z).1
        rw [Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hemp),
          Finsupp.sum_zero_index] at hsum; norm_num at hsum)
        (Finset.ssubset_iff_subset_ne.mpr ⟨(diskHomeo z).2, (hdisk_ne z).mpr hz⟩)
    have hdisk_next (z : TopCat.disk.{u} d) : (diskHomeo z).1.1.support ∈ Knext :=
      if hbd : z ∈ range ιB then (hmem _).mpr (.inl (hdisk_prev z hbd))
      else (hmem _).mpr (.inr (by_contra fun hne ↦ hbd ((hdisk_ne z).mp hne)))
    have hle : Kprev ≤ Knext := fun τ hτ ↦ (hmem τ).mpr (.inl hτ)
    let jMap : TopCat.disk.{u} d ⟶ TopCat.of (PreReal Knext) := TopCat.ofHom
      ⟨fun z ↦ ⟨(diskHomeo z).1, hdisk_next z⟩,
        (continuous_subtype_val.comp diskHomeo.continuous).subtype_mk _⟩
    let aMap : TopCat.diskBoundary.{u} d ⟶ TopCat.of (PreReal Kprev) := TopCat.ofHom
      ⟨fun s ↦ ⟨(diskHomeo (ιB s)).1, hdisk_prev _ ⟨s, rfl⟩⟩,
        (continuous_subtype_val.comp (diskHomeo.continuous.comp ιB.hom.continuous)).subtype_mk _⟩
    have hj_closed : ∀ _ : PUnit.{u + 1}, IsClosedEmbedding jMap := fun _ ↦ by
      have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : Fin d → ℝ) 1)
      have := dH.symm.compactSpace; exact jMap.hom.continuous.isClosedEmbedding fun _ _ hz ↦
        diskHomeo.injective (Subtype.ext (congrArg (fun x : PreReal Knext ↦ x.1) hz))
    have hpo : IsPushout (Sigma.desc fun _ : PUnit.{u + 1} ↦ aMap)
        (Limits.Sigma.map fun _ : PUnit.{u + 1} ↦ ιB) (TopCat.ofHom (preIncl hle))
        (Sigma.desc fun _ : PUnit.{u + 1} ↦ jMap) :=
      IsPushout.of_isClosedEmbedding (fun _ ↦ by ext _; rfl) (isClosedEmbedding_inclusion_pre hle)
        hj_closed (eq_univ_of_forall fun y ↦ ((hmem y.1.1.support).mp y.2).elim
          (fun hy ↦ .inl ⟨⟨y.1, hy⟩, rfl⟩) (fun hy ↦ .inr (mem_iUnion.mpr ⟨PUnit.unit,
            diskHomeo.symm ⟨y.1, hy.le⟩, Subtype.ext (by
              change (diskHomeo (diskHomeo.symm ⟨y.1, hy.le⟩)).1 = y.1
              rw [Homeomorph.apply_symm_apply])⟩)))
        (fun a b hab ↦ absurd (Subsingleton.elim a b) hab) fun _ x z hxz ↦ by
          have hval : x.1 = (diskHomeo z).1 := congrArg Subtype.val hxz
          obtain ⟨s, hs⟩ := (hdisk_ne z).mp fun heq ↦ hnotprev (heq ▸ hval ▸ x.2)
          exact ⟨s, Subtype.ext (by change (diskHomeo (ιB s)).1 = x.1; rw [hs, hval]), hs⟩
    obtain ⟨b, hb, _, Φ, -⟩ := ContinuousMap.HomotopyEquiv.exists_homotopyEquiv_sigmaDiskAdjunction
      (n := dF) h fun _ ↦ aMap.hom
    let _ := TauCeti.sigmaDiskRelCWComplex dF
    let W' := TauCeti.relCWAdjunctionSpace (univ.sigma fun _ : PUnit.{u + 1} ↦
      (univ : Set (TopCat.disk.{u} d))) (TauCeti.sigmaDiskAttachingMap b)
    let _ : CWComplex (univ : Set W') := TauCeti.sigmaDiskAdjunctionCWComplex dF b hb
    have hHomeo := TopCat.homeoOfIso ((TauCeti.sigmaDiskAdjunctionIsoPushout
      (fun _ : PUnit.{u + 1} ↦ aMap)).trans hpo.isoPushout.symm)
    refine ⟨W', inferInstance, inferInstance, inferInstance,
      TauCeti.finite_sigmaDiskAdjunctionCWComplex dF b hb, ⟨Φ.trans hHomeo.toHomotopyEquiv⟩,
      fun p ↦ let ⟨ec⟩ := hcells p; ⟨(TauCeti.sigmaDiskAdjunctionCWComplexCellEquiv dF b hb p).trans
        ⟨Sum.elim (fun c ↦ ⟨(ec c).1, (hmem _).mpr (.inl (ec c).2.1), (ec c).2.2⟩)
          (fun ⟨_, hp⟩ ↦ ⟨σ, (hmem σ).mpr (.inr rfl), hcrit, hp ▸ hcard_eq⟩),
         fun ⟨τ, h1, h2, h3⟩ ↦
          if hτ : τ = σ then Sum.inr ⟨PUnit.unit, show d = p by subst hτ; omega⟩
          else Sum.inl (ec.symm ⟨τ, ((hmem τ).mp h1).resolve_right hτ, h2, h3⟩),
         fun s ↦ by rcases s with c | ⟨⟨⟩, hp⟩ <;>
           simp [show ∀ c, (ec c).1 ≠ σ from fun c h ↦ hnotprev (h ▸ (ec c).2.1)],
         fun ⟨τ, _, _, _⟩ ↦ by by_cases hτ : τ = σ <;> simp [hτ]⟩⟩⟩
  · obtain ⟨heq⟩ := elementaryCollapsesTo_preRealization_homotopyEquiv hcoll
    refine ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, ⟨h.trans heq.symm⟩, fun p ↦ let ⟨ec⟩ := hcells p; ?_⟩
    have hcab := not_isCritical_of_mem_restrictNonempty hpair
    exact ⟨ec.trans ⟨fun ⟨τ, h1, h2, h3⟩ ↦ ⟨τ, (hmem τ).mpr (.inl h1), h2, h3⟩,
      fun ⟨τ, h1, h2, h3⟩ ↦ ⟨τ, ((hmem τ).mp h1).elim id fun h' ↦
        h'.elim (fun hα ↦ absurd (hα ▸ h2) hcab.1) (fun hβ ↦ absurd (hβ ▸ h2) hcab.2), h2, h3⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- **Forman's Fundamental CW Homotopy Equivalence Theorem (bijection form)**: `K.Realization` is
homotopy equivalent to a finite Hausdorff CW complex whose `d`-cells biject with `V`-critical
`d`-simplices. -/
theorem exists_cwComplex_homotopyEquiv_equiv_of_discreteGradientField {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hfin : K.faces.Finite) (V : K.DiscreteGradientField) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (_ : RelCWComplex.Finite (univ : Set W)), Nonempty (K.Realization ≃ₕ W) ∧
      ∀ d : ℕ, Nonempty (cell (univ : Set W) d ≃
        {σ : Face K // K.IsCriticalFace V σ ∧ σ.1.card = d + 1}) := by
  let Vp := toPreVectorField V
  obtain ⟨m, F, hF0, hFm, hsteps⟩ := exists_filtration hfin (toPreVectorField_isGradient V)
  have hind : ∀ t : Fin (m + 1),
      ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
        (_ : RelCWComplex.Finite (univ : Set W)), Nonempty (W ≃ₕ PreReal (F t)) ∧
        ∀ p : ℕ, Nonempty (cell (univ : Set W) p ≃
          {σ : Finset ι // σ ∈ F t ∧ Vp.IsCritical σ ∧ σ.card = p + 1}) := fun t ↦ by
    induction t using Fin.induction with
    | zero =>
      let f0 : (n : ℕ) → PEmpty.{u + 1} → PartialEquiv (Fin n → ℝ) PEmpty.{u + 1} :=
        fun _ i ↦ PEmpty.elim i
      let _ : CWComplex (univ : Set PEmpty.{u + 1}) := CWComplex.mkFinite _ _ f0
        (.of_forall fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ i ↦ PEmpty.elim i)
        (fun _ i ↦ PEmpty.elim i) (fun _ i ↦ PEmpty.elim i) (fun ⟨_, i⟩ ↦ PEmpty.elim i)
        (fun _ i ↦ PEmpty.elim i) (by ext x; exact PEmpty.elim x)
      have hfin0 : RelCWComplex.Finite (univ : Set PEmpty.{u + 1}) := CWComplex.finite_mkFinite _ _
        f0 (.of_forall fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ i ↦ PEmpty.elim i)
        (fun _ i ↦ PEmpty.elim i) (fun _ i ↦ PEmpty.elim i) (fun ⟨_, i⟩ ↦ PEmpty.elim i)
        (fun _ i ↦ PEmpty.elim i) (by ext x; exact PEmpty.elim x)
      have : IsEmpty (PreReal (F 0)) :=
        ⟨fun x ↦ show x.1.1.support ∈ (⊥ : PreAbstractSimplicialComplex ι) from hF0 ▸ x.2⟩
      refine ⟨PEmpty.{u + 1}, inferInstance, inferInstance, inferInstance, hfin0,
        ⟨(Homeomorph.mk (Equiv.equivOfIsEmpty _ _)
          continuous_of_discreteTopology continuous_of_discreteTopology).toHomotopyEquiv⟩,
        fun p ↦ ⟨@Equiv.equivOfIsEmpty _ _ ⟨PEmpty.elim⟩
          ⟨fun x ↦ show x.1 ∈ (⊥ : PreAbstractSimplicialComplex ι) from hF0 ▸ x.2.1⟩⟩⟩
    | succ i ih =>
      obtain ⟨W, _, _, _, hfinW, hW, hcells⟩ := ih
      exact discreteMorseStep_cw_extend (hsteps i) W hfinW hW hcells
  obtain ⟨W, _, _, _, _, ⟨hW⟩, hcells⟩ := hind (Fin.last m)
  let hFm_homeo : PreReal K.toPreAbstractSimplicialComplex ≃ₜ PreReal (F (Fin.last m)) :=
    ⟨⟨fun x ↦ ⟨x.1, hFm.symm ▸ x.2⟩, fun x ↦ ⟨x.1, hFm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
  refine ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, ⟨(preHomeoAbstract K).symm.toHomotopyEquiv.trans
    (hFm_homeo.toHomotopyEquiv.trans hW.symm)⟩, fun d ↦ by
    obtain ⟨ec⟩ := hcells d
    exact ⟨ec.trans ⟨fun ⟨σ, h1, h2, h3⟩ ↦
        have hm : σ ∈ K := show σ ∈ K.toPreAbstractSimplicialComplex from hFm ▸ h1
        ⟨⟨σ, hm⟩, (isCritical_toPreVectorField_face_iff V ⟨σ, hm⟩).mp h2, h3⟩,
      fun ⟨σ, h2, h3⟩ ↦ ⟨σ.1, hFm ▸ σ.2, (isCritical_toPreVectorField_face_iff V σ).mpr h2, h3⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩⟩⟩

/-- **Forman's Fundamental CW Homotopy Equivalence Theorem (gradient field form)**. -/
theorem exists_cwComplex_homotopyEquiv_of_discreteGradientField {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hfin : K.faces.Finite) (V : K.DiscreteGradientField) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (_ : RelCWComplex.Finite (univ : Set W)), Nonempty (K.Realization ≃ₕ W) ∧
      ∀ d : ℕ, Nat.card (cell (univ : Set W) d) =
        Nat.card {σ : Face K // K.IsCriticalFace V σ ∧ σ.1.card = d + 1} := by
  obtain ⟨W, _, _, _, _, hW, hc⟩ :=
    exists_cwComplex_homotopyEquiv_equiv_of_discreteGradientField K hfin V
  exact ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, hW, fun d ↦ let ⟨e⟩ := hc d; Nat.card_congr e⟩

/-- **Forman's Fundamental CW Homotopy Equivalence Theorem (discrete Morse function form)**. -/
theorem exists_cwComplex_homotopyEquiv_of_isDiscreteMorse {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hfin : K.faces.Finite) {f : Face K → ℝ}
    (hf : K.IsDiscreteMorse f) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (_ : RelCWComplex.Finite (univ : Set W)), Nonempty (K.Realization ≃ₕ W) ∧
      ∀ d : ℕ, Nat.card (cell (univ : Set W) d) =
        Nat.card {σ : Face K // K.IsMorseCritical f σ ∧ σ.1.card = d + 1} := by
  obtain ⟨W, _, _, _, _, hW, hc⟩ :=
    exists_cwComplex_homotopyEquiv_of_discreteGradientField K hfin (K.gradientFieldOfMorse hf)
  exact ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, hW, fun d ↦ (hc d).trans <| Nat.card_congr (Equiv.subtypeEquivRight
    fun σ ↦ and_congr_left' (K.isCriticalFace_gradientFieldOfMorse_iff hf σ))⟩

/-- The canonical basepoint `TauCeti.spherePolePoint` on the unit Euclidean `d`-sphere. -/
noncomputable def sphereBasepoint (d : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  TauCeti.spherePolePoint (by simp : Fintype.card (Fin (d + 1)) = d + 1)

/-- Ambient Euclidean coordinates of `sphereBasepoint d`. -/
@[simp, grind =]
theorem sphereBasepoint_val (d : ℕ) : (sphereBasepoint d : EuclideanSpace ℝ (Fin (d + 1))) =
    TauCeti.spherePole (by simp : Fintype.card (Fin (d + 1)) = d + 1) :=
  TauCeti.coe_spherePolePoint (by simp : Fintype.card (Fin (d + 1)) = d + 1)

/-- The `k`-fold wedge sum of unit Euclidean `d`-spheres, formed via `TauCeti.WedgeSum`. -/
abbrev sphereWedge (k d : ℕ) : Type := TauCeti.WedgeSum (fun _ : Fin k ↦ sphereBasepoint d)

private lemma cwComplex_homeomorph_sphereWedge {W : Type u} [TopologicalSpace W] [T2Space W]
    [CWComplex (univ : Set W)] {k d : ℕ} (hd : 1 ≤ d)
    (e₀ : cell (univ : Set W) 0 ≃ Unit) (ed : cell (univ : Set W) d ≃ Fin k)
    (hother : ∀ p : ℕ, p ≠ 0 → p ≠ d → IsEmpty (cell (univ : Set W) p)) :
    Nonempty (W ≃ₜ sphereWedge k d) := by
  classical
  have hcard : Fintype.card (Fin (d + 1)) = d + 1 := by simp
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let top := TauCeti.sphereTopCellMap hcard; let bp : S := sphereBasepoint d
  let c₀ : cell (univ : Set W) 0 := e₀.symm ()
  let x₀ : W := RelCWComplex.map (C := (univ : Set W)) 0 c₀ ![]
  have hopen0 x (hx : x ∈ openCell (C := (univ : Set W)) 0 c₀) : x = x₀ :=
    let ⟨t, _, ht⟩ := hx; ht.symm.trans (congrArg _ (Subsingleton.elim t ![]))
  have hfront_eq (j : cell (univ : Set W) d) x
      (hx : x ∈ cellFrontier (C := (univ : Set W)) d j) : x = x₀ := by
    have hsk := cellFrontier_subset_skeletonLT (C := (univ : Set W)) d j hx
    rw [← iUnion_openCell_eq_skeletonLT (C := (univ : Set W)) d, empty_union] at hsk
    obtain ⟨p, hp, c, hxc⟩ := by simpa only [mem_iUnion] using hsk
    rcases eq_or_ne p 0 with rfl | hp0
    · exact hopen0 x ((e₀.injective (Subsingleton.elim (e₀ c) (e₀ c₀)) : c = c₀) ▸ hxc)
    · exact (hother p hp0 (by rintro rfl; exact lt_irrefl _ hp)).elim c
  have hne_tgt (y : S) (hy : y ≠ bp) : y.1 ∈ top.target := (TauCeti.sphereTopCellMap_target hcard) ▸
    ⟨y.2, fun h ↦ hy (Subtype.ext (h.trans (TauCeti.coe_spherePolePoint hcard).symm))⟩
  have hball_of_ne (y : S) (hy : y ≠ bp) : top.symm y.1 ∈ ball (0 : Fin d → ℝ) 1 :=
    (TauCeti.sphereTopCellMap_source hcard) ▸ top.map_target (hne_tgt y hy)
  let q : closedBall (0 : Fin d → ℝ) 1 → S :=
    fun t ↦ ⟨top t.1, TauCeti.sphereTopCellMap_mem_sphere hcard t.1⟩
  have hq_quot : IsQuotientMap q := by
    have hqc : Continuous q := ((TauCeti.continuousOn_sphereTopCellMap hcard).comp_continuous
      continuous_subtype_val fun t ↦ t.2).subtype_mk _
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : Fin d → ℝ) 1)
    refine hqc.isClosedMap.isQuotientMap hqc fun y ↦ ?_
    by_cases hy : y = bp
    · have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      have hn1 : ‖(fun _ : Fin d ↦ (1 : ℝ))‖ = 1 := by
        rw [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]; simp
      exact ⟨⟨fun _ ↦ 1, by simp [mem_closedBall, hn1]⟩, Subtype.ext <| by
        rw [hy]; exact (TauCeti.sphereTopCellMap_apply_of_norm_eq_one hcard hn1).trans
          (TauCeti.coe_spherePolePoint hcard).symm⟩
    · exact ⟨⟨top.symm y.1, ball_subset_closedBall (hball_of_ne y hy)⟩,
        Subtype.ext (top.right_inv (hne_tgt y hy))⟩
  let φ_fun (i : Fin k) (y : S) : W :=
    if y = bp then x₀ else RelCWComplex.map (C := (univ : Set W)) d (ed.symm i) (top.symm y.1)
  have hcomp (i : Fin k) (t : closedBall (0 : Fin d → ℝ) 1) :
      φ_fun i (q t) = RelCWComplex.map (C := (univ : Set W)) d (ed.symm i) t.1 := by
    by_cases hn : ‖t.1‖ = 1
    · have hb : q t = bp := Subtype.ext <| (TauCeti.sphereTopCellMap_apply_of_norm_eq_one
        hcard hn).trans (TauCeti.coe_spherePolePoint hcard).symm
      simpa [φ_fun, hb] using
        (hfront_eq _ _ ⟨t.1, by simpa only [mem_sphere, dist_zero_right] using hn, rfl⟩).symm
    · have hsrc : t.1 ∈ top.source := by
        rw [TauCeti.sphereTopCellMap_source, mem_ball, dist_zero_right]
        exact lt_of_le_of_ne (by simpa only [mem_closedBall, dist_zero_right] using t.2) hn
      have hne : q t ≠ bp := fun h ↦ ((TauCeti.sphereTopCellMap_target hcard) ▸
        top.map_source hsrc).2 ((congrArg Subtype.val h).trans (TauCeti.coe_spherePolePoint hcard))
      simp only [φ_fun, hne, ↓reduceIte, q, top.left_inv hsrc]
  let φ : Fin k → C(S, W) := fun i ↦ ⟨φ_fun i, hq_quot.continuous_iff.mpr <| by
    rw [show φ_fun i ∘ q = fun t : closedBall (0 : Fin d → ℝ) 1 ↦
      RelCWComplex.map (C := (univ : Set W)) d (ed.symm i) t.1 from funext (hcomp i)]
    exact (RelCWComplex.continuousOn d (ed.symm i)).comp_continuous continuous_subtype_val
      fun t ↦ t.2⟩
  let Ψ : C(sphereWedge k d, W) := TauCeti.WedgeSum.lift φ x₀ fun i ↦ by simp [φ, φ_fun, bp]
  have hinj_open i y (hy : y ≠ bp) : φ i y ∈ openCell (C := (univ : Set W)) d (ed.symm i) := by
    simp only [φ, ContinuousMap.coe_mk, φ_fun, hy, ↓reduceIte]; exact ⟨_, hball_of_ne y hy, rfl⟩
  have hΨ_base (w : sphereWedge k d) : Ψ w = x₀ → w = TauCeti.WedgeSum.base _ :=
    TauCeti.WedgeSum.ind (fun _ ↦ rfl) (fun i y hy ↦ by
      by_cases hy0 : y = bp
      · rw [hy0, TauCeti.WedgeSum.incl_apply_self]
      · rw [TauCeti.WedgeSum.lift_incl] at hy
        exact absurd (hy ▸ hinj_open i y hy0 : x₀ ∈ openCell (C := (univ : Set W)) d (ed.symm i))
          ((disjoint_openCell_of_ne (C := (univ : Set W)) (n := 0) (m := d) (i := c₀)
            (j := ed.symm i) (by simp; omega)).notMem_of_mem_left ⟨![], by simp, rfl⟩)) w
  have hΨ_bij : Function.Bijective Ψ := ⟨fun w₁ w₂ ↦ TauCeti.WedgeSum.ind
      (fun h ↦ (hΨ_base w₂ (by simpa [Ψ] using h.symm)).symm)
      (fun i y ↦ TauCeti.WedgeSum.ind (fun h ↦ hΨ_base _ (by simpa [Ψ] using h))
        (fun j z hz ↦ by
        by_cases hy0 : y = bp
        · rw [hy0, TauCeti.WedgeSum.incl_apply_self]
          exact (hΨ_base _ (by simpa [Ψ, hy0, φ, φ_fun] using hz.symm)).symm
        · by_cases hz0 : z = bp
          · rw [hz0, TauCeti.WedgeSum.incl_apply_self]
            exact hΨ_base _ (by simpa [Ψ, hz0, φ, φ_fun] using hz)
          · rw [TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_incl] at hz
            have hij : i = j := by_contra fun hne ↦ (disjoint_openCell_of_ne (C := (univ : Set W))
              (n := d) (m := d) (i := ed.symm i) (j := ed.symm j) fun h ↦ hne (ed.symm.injective
                (eq_of_heq (Sigma.mk.inj h).2))).notMem_of_mem_left
              (hinj_open i y hy0) (hz ▸ hinj_open j z hz0)
            subst hij; simp only [φ, ContinuousMap.coe_mk, φ_fun, hy0, hz0, ↓reduceIte] at hz
            have hinv := (RelCWComplex.map (C := (univ : Set W)) d (ed.symm i)).injOn
              (source_eq (C := (univ : Set W)) d _ ▸ hball_of_ne y hy0)
              (source_eq (C := (univ : Set W)) d _ ▸ hball_of_ne z hz0) hz
            exact congrArg _ <| Subtype.ext <| by
              rw [← top.right_inv (hne_tgt y hy0), ← top.right_inv (hne_tgt z hz0), hinv]) w₂) w₁,
    fun x ↦ by
      have hx : x ∈ ⋃ (p : ℕ) (_ : (p : ℕ∞) < ⊤) (c : cell (univ : Set W) p),
          openCell (C := (univ : Set W)) p c := by
        rw [← empty_union (⋃ _, _), iUnion_openCell_eq_skeletonLT, skeletonLT_top]; exact mem_univ x
      obtain ⟨p, _, c, hxc⟩ := by simpa only [mem_iUnion] using hx
      rcases eq_or_ne p 0 with rfl | hp0
      · exact ⟨TauCeti.WedgeSum.base _, (TauCeti.WedgeSum.lift_base _ _ _).trans
          (hopen0 x ((e₀.injective (Subsingleton.elim (e₀ c) (e₀ c₀)) : c = c₀) ▸ hxc)).symm⟩
      · rcases eq_or_ne p d with rfl | hpd
        · obtain ⟨t, ht, rfl⟩ := hxc
          exact ⟨TauCeti.WedgeSum.incl _ (ed c) (q ⟨t, ball_subset_closedBall ht⟩), by
            rw [TauCeti.WedgeSum.lift_incl]; simpa only [φ, ContinuousMap.coe_mk,
              Equiv.symm_apply_apply] using hcomp (ed c) ⟨t, ball_subset_closedBall ht⟩⟩
        · exact (hother p hp0 hpd).elim c⟩
  have : CompactSpace (sphereWedge k d) :=
    have hq := TauCeti.WedgeSum.isQuotientMap_sumElim (x := fun _ : Fin k ↦ sphereBasepoint d)
    have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    isCompact_univ_iff.mp (hq.surjective.range_eq.symm ▸ image_univ.symm ▸
      isCompact_univ.image hq.continuous)
  exact ⟨(Ψ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ hΨ_bij)).symm⟩

/-- **Sphere-Wedge Corollary (gradient field form)**: if a discrete gradient field on a finite
simplicial complex `K` has one critical `0`-simplex and `k` critical `d`-simplices (`1 ≤ d`) and
no other critical simplices, then `K.Realization ≃ₕ sphereWedge k d`. -/
theorem exists_homotopyEquiv_sphereWedge_of_discreteGradientField {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hfin : K.faces.Finite) (V : K.DiscreteGradientField)
    {k d : ℕ} (hd : 1 ≤ d)
    (hcard : ∀ p : ℕ, Nat.card {σ : Face K // K.IsCriticalFace V σ ∧ σ.1.card = p + 1} =
      (if p = 0 then 1 else 0) + if p = d then k else 0) :
    Nonempty (K.Realization ≃ₕ sphereWedge k d) := by
  obtain ⟨W, _, _, _, hfinW, ⟨hW⟩, hcells⟩ :=
    exists_cwComplex_homotopyEquiv_equiv_of_discreteGradientField K hfin V
  have hcw (p : ℕ) : Nat.card (cell (univ : Set W) p) = (if p = 0 then 1 else 0) +
      if p = d then k else 0 := let ⟨e⟩ := hcells p; (Nat.card_congr e).trans (hcard p)
  have := hfinW.finite_cell 0; have := hfinW.finite_cell d
  let e₀ : cell (univ : Set W) 0 ≃ Unit :=
    (Finite.equivFinOfCardEq (by simpa [show (0 : ℕ) ≠ d by omega] using hcw 0)).trans
      ⟨fun _ ↦ (), fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun () ↦ rfl⟩
  let ed : cell (univ : Set W) d ≃ Fin k :=
    Finite.equivFinOfCardEq (by simpa [show d ≠ 0 by omega] using hcw d)
  obtain ⟨hw⟩ := cwComplex_homeomorph_sphereWedge hd e₀ ed fun p hp0 hpd ↦ by
    have := hfinW.finite_cell p; exact (Nat.card_eq_zero.mp (by
      simpa [hp0, hpd] using hcw p)).resolve_right (not_infinite_iff_finite.mpr ‹_›)
  exact ⟨hW.trans hw.toHomotopyEquiv⟩

/-- **Sphere-Wedge Corollary (discrete Morse function form)**. -/
theorem exists_homotopyEquiv_sphereWedge_of_isDiscreteMorse {ι : Type u}
    (K : AbstractSimplicialComplex ι) (hfin : K.faces.Finite) {f : Face K → ℝ}
    (hf : K.IsDiscreteMorse f) {k d : ℕ} (hd : 1 ≤ d)
    (hcard : ∀ p : ℕ, Nat.card {σ : Face K // K.IsMorseCritical f σ ∧ σ.1.card = p + 1} =
      (if p = 0 then 1 else 0) + if p = d then k else 0) :
    Nonempty (K.Realization ≃ₕ sphereWedge k d) :=
  exists_homotopyEquiv_sphereWedge_of_discreteGradientField K hfin (K.gradientFieldOfMorse hf) hd
    fun p ↦ (Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦
      and_congr_left' (K.isCriticalFace_gradientFieldOfMorse_iff hf σ))).trans (hcard p)

end FundamentalCWTheorem

/-! ### 4. Non-Vacuity & Sharpness Witnesses: Simplex Boundary `∂Δ^{m+1}` and Cyclic Triangle -/

section SimplexBoundaryWitness

/-- Explicit discrete Morse function on `∂Δ^{m+1}` realizing the cone pairing at vertex `0`. -/
def simplexBoundaryMorseFun (m : ℕ) : Face (standardSuccSimplexBoundary m) → ℝ :=
  fun σ ↦ if (0 : Fin (m + 2)) ∈ σ.1 then (σ.1.card : ℝ) - 1 else (σ.1.card : ℝ)

/-- Evaluation lemma for `simplexBoundaryMorseFun`. -/
@[grind =]
theorem simplexBoundaryMorseFun_apply (m : ℕ) (σ : Face (standardSuccSimplexBoundary m)) :
    simplexBoundaryMorseFun m σ =
      if (0 : Fin (m + 2)) ∈ σ.1 then (σ.1.card : ℝ) - 1 else (σ.1.card : ℝ) := by rfl

private lemma simplexBoundaryMorseFun_le_iff {m : ℕ} {ν σ : Face (standardSuccSimplexBoundary m)}
    (hsub : ν.1 ⊆ σ.1) (hcard : σ.1.card = ν.1.card + 1) :
    simplexBoundaryMorseFun m σ ≤ simplexBoundaryMorseFun m ν ↔
      (0 : Fin (m + 2)) ∉ ν.1 ∧ σ.1 = insert (0 : Fin (m + 2)) ν.1 := by
  have hc : (σ.1.card : ℝ) = (ν.1.card : ℝ) + 1 := by exact_mod_cast hcard
  by_cases h0ν : (0 : Fin (m + 2)) ∈ ν.1
  · simp [simplexBoundaryMorseFun_apply, h0ν, hsub h0ν, hc]
  · by_cases h0σ : (0 : Fin (m + 2)) ∈ σ.1 <;>
      simp only [simplexBoundaryMorseFun_apply, h0ν, h0σ, ↓reduceIte, not_false_eq_true, true_and]
    · exact ⟨fun _ ↦ (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨h0σ, hsub⟩)
        (by rw [Finset.card_insert_of_notMem h0ν, hcard])).symm, fun _ ↦ by linarith⟩
    · exact ⟨fun _ ↦ by linarith, fun h ↦ absurd (h ▸ Finset.mem_insert_self _ _) h0σ⟩

/-- `simplexBoundaryMorseFun m` is a discrete Morse function on `∂Δ^{m+1}`. -/
theorem isDiscreteMorse_simplexBoundaryMorseFun (m : ℕ) :
    (standardSuccSimplexBoundary m).IsDiscreteMorse (simplexBoundaryMorseFun m) := by
  rw [isDiscreteMorse_iff]; intro σ; refine ⟨fun _ h1 _ h2 ↦ ?_, fun _ h1 _ h2 ↦ ?_⟩
  · rw [mem_cofaceBadSet_iff] at h1 h2
    exact Subtype.ext (((simplexBoundaryMorseFun_le_iff h1.1.subset h1.2.1).mp h1.2.2).2.trans
      ((simplexBoundaryMorseFun_le_iff h2.1.subset h2.2.1).mp h2.2.2).2.symm)
  · rw [mem_faceBadSet_iff] at h1 h2
    have g1 := (simplexBoundaryMorseFun_le_iff h1.1.subset h1.2.1).mp h1.2.2
    have g2 := (simplexBoundaryMorseFun_le_iff h2.1.subset h2.2.1).mp h2.2.2
    exact Subtype.ext (by rw [← Finset.erase_insert g1.1, ← g1.2, g2.2, Finset.erase_insert g2.1])

/-- Explicit cone-pairing discrete gradient field on `standardSuccSimplexBoundary m`. -/
def simplexBoundaryGradientField (m : ℕ) : (standardSuccSimplexBoundary m).DiscreteGradientField :=
  (standardSuccSimplexBoundary m).gradientFieldOfMorse (isDiscreteMorse_simplexBoundaryMorseFun m)

/-- Pair membership in `simplexBoundaryGradientField m`. -/
@[grind =]
theorem mem_simplexBoundaryGradientField_pairs_iff (m : ℕ)
    (p : (standardSuccSimplexBoundary m).PrimitiveVectorField) :
    p ∈ (simplexBoundaryGradientField m).pairs ↔
      (0 : Fin (m + 2)) ∉ p.lower.1 ∧ p.upper.1 = insert (0 : Fin (m + 2)) p.lower.1 := by
  rw [simplexBoundaryGradientField, gradientFieldOfMorse_pairs, mem_gradientPairs_iff]
  exact simplexBoundaryMorseFun_le_iff p.subset p.card_eq

/-- Exact characterization of the critical faces of `simplexBoundaryGradientField m`. -/
theorem isCriticalFace_simplexBoundaryGradientField_iff (m : ℕ)
    (σ : Face (standardSuccSimplexBoundary m)) :
    (standardSuccSimplexBoundary m).IsCriticalFace (simplexBoundaryGradientField m) σ ↔
      σ.1 = {(0 : Fin (m + 2))} ∨ σ.1 = Finset.univ.erase (0 : Fin (m + 2)) := by
  let K := standardSuccSimplexBoundary m; rw [isCriticalFace_iff]; constructor
  · intro hcrit; by_cases h0 : (0 : Fin (m + 2)) ∈ σ.1
    · left; by_contra hne
      have hne' : (σ.1.erase 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ hne <|
        Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_singleton.mpr <| by_contra fun hx0 ↦
          Finset.notMem_empty x (he ▸ Finset.mem_erase.mpr ⟨hx0, hx⟩),
          fun hx ↦ Finset.mem_singleton.mp hx ▸ h0⟩
      exact (hcrit ⟨⟨σ.1.erase 0, K.isRelLowerSet_faces.mem_of_le σ.2 (Finset.erase_subset _ _)
        hne'⟩, σ, Finset.erase_subset _ _, (Finset.card_erase_add_one h0).symm⟩
        ((mem_simplexBoundaryGradientField_pairs_iff m _).mpr
          ⟨Finset.notMem_erase _ _, (Finset.insert_erase h0).symm⟩)).2 rfl
    · right; by_contra hne
      exact (hcrit ⟨σ, ⟨insert 0 σ.1, mem_standardSuccSimplexBoundary_iff.mpr
        ⟨Finset.insert_nonempty _ _, Finset.ssubset_univ_iff.mpr fun hu ↦
          hne (by rw [← Finset.erase_insert h0, hu])⟩⟩, Finset.subset_insert _ _,
        Finset.card_insert_of_notMem h0⟩ ((mem_simplexBoundaryGradientField_pairs_iff m _).mpr
          ⟨h0, rfl⟩)).1 rfl
  · rintro (hσ | hσ) p hp <;> rw [mem_simplexBoundaryGradientField_pairs_iff] at hp
    · refine ⟨fun h ↦ hp.1 (h ▸ hσ ▸ Finset.mem_singleton_self 0), fun h ↦ ?_⟩
      have := p.card_eq; have := Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem p.lower.2)
      rw [← h, hσ, Finset.card_singleton] at *; omega
    · refine ⟨fun h ↦ (mem_standardSuccSimplexBoundary_iff.mp p.upper.2).2.ne
        (by rw [hp.2, ← h, hσ, Finset.insert_erase (Finset.mem_univ 0)]), fun h ↦ ?_⟩
      have h0in : (0 : Fin (m + 2)) ∈ p.upper.1 := hp.2 ▸ Finset.mem_insert_self 0 p.lower.1
      rw [← h, hσ] at h0in; exact (Finset.mem_erase.mp h0in).1 rfl

/-- Exact critical face count of `simplexBoundaryGradientField m` in every dimension `d : ℕ`. -/
theorem card_criticalFaces_simplexBoundary (m d : ℕ) :
    Nat.card {σ : Face (standardSuccSimplexBoundary m) //
      (standardSuccSimplexBoundary m).IsCriticalFace (simplexBoundaryGradientField m) σ ∧
        σ.1.card = d + 1} = (if d = 0 then 1 else 0) + if d = m then 1 else 0 := by
  let K := standardSuccSimplexBoundary m
  let σ₀ : Face K := ⟨{0}, mem_standardSuccSimplexBoundary_iff.mpr ⟨Finset.singleton_nonempty 0,
    Finset.ssubset_univ_iff.mpr fun h ↦ by have := congrArg Finset.card h; simp at this⟩⟩
  let σtop : Face K := ⟨Finset.univ.erase 0, mem_standardSuccSimplexBoundary_iff.mpr
    ⟨Finset.card_pos.mp (by simp), Finset.erase_ssubset (Finset.mem_univ 0)⟩⟩
  have hne : σ₀.1 ≠ σtop.1 := fun h ↦ (Finset.mem_erase.mp
    ((h ▸ Finset.mem_singleton_self 0 : (0 : Fin (m + 2)) ∈ σtop.1))).1 rfl
  have hctop : σtop.1.card = m + 1 := by simp [σtop]
  let e : {σ : Face K // K.IsCriticalFace (simplexBoundaryGradientField m) σ ∧ σ.1.card = d + 1} ≃
      ({ _u : Unit // d = 0 } ⊕ { _u : Unit // d = m }) :=
    { toFun := fun ⟨σ, hcr, hc⟩ ↦ if h0 : σ.1 = {0} then Sum.inl ⟨(), by
          rw [h0, Finset.card_singleton] at hc; omega⟩
        else Sum.inr ⟨(), by
          have ht := ((isCriticalFace_simplexBoundaryGradientField_iff m σ).mp hcr).resolve_left h0
          change σ.1 = σtop.1 at ht; rw [ht, hctop] at hc; omega⟩
      invFun := Sum.elim
        (fun ⟨(), h⟩ ↦ ⟨σ₀, (isCriticalFace_simplexBoundaryGradientField_iff m σ₀).mpr (.inl rfl),
          by simp [σ₀, h]⟩)
        (fun ⟨(), h⟩ ↦ ⟨σtop, (isCriticalFace_simplexBoundaryGradientField_iff m σtop).mpr
          (.inr rfl), by subst h; exact hctop⟩)
      left_inv := fun ⟨σ, hcr, _⟩ ↦ by
        rcases (isCriticalFace_simplexBoundaryGradientField_iff m σ).mp hcr with h0 | ht
        · simp only [h0, ↓reduceDIte, Sum.elim_inl]; exact Subtype.ext (Subtype.ext h0.symm)
        · simp only [show σ.1 ≠ {0} from fun h ↦ hne (h.symm.trans ht), ↓reduceDIte, Sum.elim_inr]
          exact Subtype.ext (Subtype.ext ht.symm)
      right_inv := fun s ↦ by
        rcases s with ⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩ <;> simp [σ₀, show σtop.1 ≠ {0} from hne.symm] }
  have hunit (p : Prop) [Decidable p] : Nat.card { _u : Unit // p } = if p then 1 else 0 :=
    if hp : p then let _ : Unique { _u : Unit // p } := ⟨⟨⟨(), hp⟩⟩, fun _ ↦ Subtype.ext rfl⟩
      by simp [hp]
    else by simp only [hp, ↓reduceIte]; exact Nat.card_eq_zero.mpr (.inl ⟨fun x ↦ x.2⟩)
  rw [Nat.card_congr e, Nat.card_sum, hunit, hunit]

/-- For `m ≥ 1`, `simplexBoundaryGradientField m` has `1` critical `0`-simplex. -/
theorem card_criticalFaces_simplexBoundary_zero {m : ℕ} (hm : 1 ≤ m) :
    Nat.card {σ : Face (standardSuccSimplexBoundary m) //
      (standardSuccSimplexBoundary m).IsCriticalFace (simplexBoundaryGradientField m) σ ∧
        σ.1.card = 1} = 1 := by
  simpa [show (0 : ℕ) ≠ m by omega] using card_criticalFaces_simplexBoundary m 0

/-- For `m ≥ 1`, `simplexBoundaryGradientField m` has `1` critical `m`-simplex. -/
theorem card_criticalFaces_simplexBoundary_top {m : ℕ} (hm : 1 ≤ m) :
    Nat.card {σ : Face (standardSuccSimplexBoundary m) //
      (standardSuccSimplexBoundary m).IsCriticalFace (simplexBoundaryGradientField m) σ ∧
        σ.1.card = m + 1} = 1 := by
  simpa [show m ≠ 0 by omega] using card_criticalFaces_simplexBoundary m m

/-- For `d ≠ 0` and `d ≠ m`, `simplexBoundaryGradientField m` has `0` critical `d`-simplices. -/
theorem card_criticalFaces_simplexBoundary_other {m d : ℕ} (hd0 : d ≠ 0) (hdm : d ≠ m) :
    Nat.card {σ : Face (standardSuccSimplexBoundary m) //
      (standardSuccSimplexBoundary m).IsCriticalFace (simplexBoundaryGradientField m) σ ∧
        σ.1.card = d + 1} = 0 := by
  simpa [hd0, hdm] using card_criticalFaces_simplexBoundary m d

/-- Minimal 2-cell finite Hausdorff CW complex homotopy equivalent to `∂Δ^{m+1}` and `S^m`. -/
theorem simplexBoundary_exists_twoCell_cwComplex (m : ℕ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (_ : RelCWComplex.Finite (univ : Set W)),
      Nonempty ((standardSuccSimplexBoundary m).Realization ≃ₕ W) ∧
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₕ W) ∧
      ∀ d : ℕ, Nat.card (cell (univ : Set W) d) = (if d = 0 then 1 else 0) +
        if d = m then 1 else 0 :=
  let ⟨W, _, _, _, _, ⟨hW⟩, hc⟩ := exists_cwComplex_homotopyEquiv_of_discreteGradientField
    (standardSuccSimplexBoundary m) (toFinite _) (simplexBoundaryGradientField m)
  ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, ⟨hW⟩,
    ⟨(realizationStandardSuccSimplexBoundaryHomeomorphSphere m).symm.toHomotopyEquiv.trans hW⟩,
    fun d ↦ (hc d).trans (card_criticalFaces_simplexBoundary m d)⟩

/-- Forman's Sphere-Wedge Corollary on `∂Δ^{m+1}` (`1 ≤ m`) yields `|∂Δ^{m+1}| ≃ₕ ⋁_1 S^m`. -/
theorem simplexBoundary_homotopyEquiv_sphereWedge {m : ℕ} (hm : 1 ≤ m) :
    Nonempty ((standardSuccSimplexBoundary m).Realization ≃ₕ sphereWedge 1 m) :=
  exists_homotopyEquiv_sphereWedge_of_discreteGradientField (standardSuccSimplexBoundary m)
    (toFinite _) (simplexBoundaryGradientField m) hm (card_criticalFaces_simplexBoundary m)

/-- The cyclic 3-edge matching `({0}, {0,1}), ({1}, {1,2}), ({2}, {0,2})` on `∂Δ^2`. -/
def triangleCyclicPairs : Set (standardSuccSimplexBoundary 1).PrimitiveVectorField :=
  {p | (p.lower.1, p.upper.1) ∈ triangleCyclic}

/-- Membership characterization for `triangleCyclicPairs`. -/
@[simp, grind =]
theorem mem_triangleCyclicPairs_iff (p : (standardSuccSimplexBoundary 1).PrimitiveVectorField) :
    p ∈ triangleCyclicPairs ↔ (p.lower.1, p.upper.1) ∈ triangleCyclic := by rfl

/-- `triangleCyclicPairs` is a valid matching on `standardSuccSimplexBoundary 1`. -/
theorem isMatching_triangleCyclicPairs :
    (standardSuccSimplexBoundary 1).IsMatching triangleCyclicPairs :=
  isMatching_of_pre triangleCyclic

/-- **Negative sharpness witness**: the cyclic 3-edge matching on `∂Δ^2` is NOT acyclic. -/
theorem not_isAcyclic_triangleCyclicPairs :
    ¬ ((standardSuccSimplexBoundary 1).hasseGradientDigraph triangleCyclicPairs).IsAcyclic := by
  intro h; let V : (standardSuccSimplexBoundary 1).DiscreteGradientField :=
    ⟨triangleCyclicPairs, isMatching_triangleCyclicPairs, h⟩
  have htri : (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex = triangleBoundary :=
    SetLike.ext fun _ ↦ by
      rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex, mem_simplexBoundary,
        mem_triangleBoundary_iff]
  have hsub {p} (hp : p ∈ triangleCyclic) : p ∈ toPreVectorField V := by
    rcases p with ⟨α, β⟩; have hne : α.Nonempty := by
      rcases mem_triangleCyclic_iff.mp hp with h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        simp [h.1]
    have hβ := triangleCyclic.snd_mem hp; rw [← htri] at hβ
    exact mem_toPreVectorField_iff.mpr ⟨⟨⟨α, (standardSuccSimplexBoundary 1).isRelLowerSet_faces
      |>.mem_of_le hβ (triangleCyclic.ssubset_of_mem hp).subset hne⟩, ⟨β, hβ⟩,
      (triangleCyclic.ssubset_of_mem hp).subset, triangleCyclic.card_eq_succ hp⟩, hp, rfl, rfl⟩
  exact not_isGradient_triangleCyclic <| (isGradient_def _).mpr fun k γ hcl ↦
    (isGradient_def _).mp (toPreVectorField_isGradient V) k
      ⟨γ.alpha, γ.beta, fun i ↦ hsub (γ.paired i), γ.next_ssubset, γ.next_card, γ.next_ne⟩
      ((VPath.isClosed_iff _).mpr ((VPath.isClosed_iff γ).mp hcl))

/-- **Negative sharpness witness**: no Morse function on `∂Δ^2` induces `triangleCyclicPairs`. -/
theorem not_exists_isDiscreteMorse_triangleCyclicPairs :
    ¬ ∃ (f : Face (standardSuccSimplexBoundary 1) → ℝ)
      (hf : (standardSuccSimplexBoundary 1).IsDiscreteMorse f),
      ((standardSuccSimplexBoundary 1).gradientFieldOfMorse hf).pairs = triangleCyclicPairs :=
  fun ⟨_, hf, heq⟩ ↦ not_isAcyclic_triangleCyclicPairs <|
    heq ▸ ((standardSuccSimplexBoundary 1).gradientFieldOfMorse hf).isAcyclic

end SimplexBoundaryWitness
end PaperLib.AlgebraicTopology.MorseTheory.DiscreteMorseCW
