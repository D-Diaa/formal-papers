module

public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.NormalWord
public import PaperLib.GroupTheory.Pushout.Amalgamated
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge
public import TauCeti.GroupTheory.HNNExtension
public import TauCeti.GroupTheory.PushoutI.Reduced

import Mathlib.Data.ZMod.Basic

/-!
# Britton's Lemma, Pinch Predicates, and One-Edge Normal-Form Specializations

This module extends `TauCeti.GraphOfGroups.AlternatingPath` and `TauCeti.GraphOfGroups.π₁Tree`
with an explicit Britton-pinch characterization of reducedness and Britton's Lemma for graphs of
groups, and specializes the theory to amalgamated free products (`Monoid.PushoutI`,
`Group.IsPushoutSquare`) and HNN extensions (`HNNExtension`), all proved under standard Lean
axioms.

## Main declarations

* `TauCeti.GraphOfGroups.AlternatingPath.HasPinch`, `AlternatingPath.isReduced_iff_not_hasPinch`,
  `AlternatingPath.toπ₁Tree`, `AlternatingPath.toπ₁Tree_ne_one`,
  `AlternatingPath.toπ₁Tree_notMem_range_of`, `AlternatingPath.hasPinch_of_toπ₁Tree_eq_one`,
  `AlternatingPath.hasPinch_of_toπ₁Tree_mem_range_of`, `AlternatingPath.eval_eq_of_homotopic`,
  `AlternatingPath.edgePath_toPath_eq_of_isReduced_toπ₁Tree_eq`,
  `AlternatingPath.length_eq_of_isReduced_toπ₁Tree_eq`,
  `TauCeti.GraphOfGroups.π₁Tree.exists_isReduced_alternatingPath_eq`: Britton pinch predicate,
  evaluation in `π₁Tree`, and Higgins–Britton theorem on `GraphOfGroups.AlternatingPath`.
* `TauCeti.GraphOfGroups.π₁.segmentEquivPushoutI`, `π₁.segmentEquivPushoutITrue`,
  `Monoid.PushoutI.evalAmalgam`, `Monoid.PushoutI.HasAmalgamPinch`,
  `Monoid.PushoutI.exists_pinch_or_trivial_of_alternating_eq_one`,
  `Group.IsPushoutSquare.exists_pinch_of_alternating_eq_one`: amalgamated-product specialization
  and Amalgam Britton's Lemma.
* `TauCeti.GraphOfGroups.π₁.loopEquivHNNExtension`, `HNNExtension.RawWord`,
  `HNNExtension.RawWord.eval`, `HNNExtension.RawWord.HasPinch`,
  `HNNExtension.exists_pinch_of_eval_eq_one`, `HNNExtension.exists_pinch_of_eval_mem_of_range`,
  `HNNExtension.inf_of_range_conj_t`: HNN-extension specialization, HNN Britton's Lemma, and
  conjugate-intersection formula.
* Non-vacuity witnesses on `Multiplicative (ZMod 4) *_{Multiplicative (ZMod 2)} Multiplicative
  (ZMod 6)` and `HNNExtension (Multiplicative ℤ) (zpowers (ofAdd 2)) (zpowers (ofAdd 2))
  (.refl _)`.
-/

public section

universe u v w x

/-! ### Section 1: Britton pinches and Higgins–Britton theorem on `AlternatingPath` and `π₁Tree` -/

namespace TauCeti.GraphOfGroups

section AlternatingPathBritton

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

namespace AlternatingPath

/-- An alternating `𝔸`-path `p` has a **Britton pinch** if it contains a consecutive backtracking
triple `(e₁, g, e₂)` with `e₂.1 = Γ.rev e₁.1` and `g ∈ (𝔸.ωArrow e₁).range`. -/
def HasPinch : ∀ {a b : Γ.V}, 𝔸.AlternatingPath a b → Prop
  | _, _, .single _ => False
  | _, _, .cons p e _ => p.Cancels e ∨ HasPinch p

private theorem hasPinch_single_raw {a : Γ.V} (g : 𝔸.vertexGroup a) :
    (AlternatingPath.single (𝔸 := 𝔸) g).HasPinch ↔ False := by
  simp [HasPinch]

private theorem hasPinch_cons_raw {a b c : Γ.V} (p : 𝔸.AlternatingPath a b) (e : b ⟶ c)
    (g : 𝔸.vertexGroup c) :
    (AlternatingPath.cons p e g).HasPinch ↔ p.Cancels e ∨ p.HasPinch := by
  simp [HasPinch]

/-- A single-vertex alternating path has no Britton pinch. -/
@[simp, grind =] theorem hasPinch_single {a : Γ.V} (g : 𝔸.vertexGroup a) :
    (AlternatingPath.single (𝔸 := 𝔸) g).HasPinch ↔ False :=
  hasPinch_single_raw g

/-- Unfolding `AlternatingPath.HasPinch` on `cons p e g`. -/
@[simp, grind =] theorem hasPinch_cons {a b c : Γ.V} (p : 𝔸.AlternatingPath a b) (e : b ⟶ c)
    (g : 𝔸.vertexGroup c) :
    (AlternatingPath.cons p e g).HasPinch ↔ p.Cancels e ∨ p.HasPinch :=
  hasPinch_cons_raw p e g

/-- A length-`1` alternating path has no Britton pinch. -/
theorem hasPinch_cons_single {a b : Γ.V} (g₁ : 𝔸.vertexGroup a) (e : a ⟶ b)
    (g₂ : 𝔸.vertexGroup b) :
    (AlternatingPath.cons (AlternatingPath.single g₁) e g₂).HasPinch ↔ False := by
  simp

/-- Unfolding `AlternatingPath.HasPinch` on an alternating path of length at least `2` in terms of
`𝔸.ωArrow`. -/
theorem hasPinch_cons_cons {a b c d : Γ.V} (p : 𝔸.AlternatingPath a b) (e₁ : b ⟶ c)
    (g₁ : 𝔸.vertexGroup c) (e₂ : c ⟶ d) (g₂ : 𝔸.vertexGroup d) :
    (AlternatingPath.cons (AlternatingPath.cons p e₁ g₁) e₂ g₂).HasPinch ↔
      (e₂.1 = Γ.rev e₁.1 ∧ g₁ ∈ (𝔸.ωArrow e₁).range) ∨
        (AlternatingPath.cons p e₁ g₁).HasPinch := by
  rw [hasPinch_cons, cancels_cons_iff_ωArrow]

/-- An alternating `𝔸`-path is reduced if and only if it contains no Britton pinch. -/
theorem isReduced_iff_not_hasPinch :
    ∀ {a b : Γ.V} (p : 𝔸.AlternatingPath a b), p.IsReduced ↔ ¬ p.HasPinch
  | _, _, .single _ => by simp
  | _, _, .cons p e _ => by
      have ih := isReduced_iff_not_hasPinch p
      rw [isReduced_cons_iff, hasPinch_cons, ih]
      tauto

/-- Equivalence characterization of `AlternatingPath.HasPinch` as failure of
`AlternatingPath.IsReduced`. -/
theorem hasPinch_iff_not_isReduced {a b : Γ.V} (p : 𝔸.AlternatingPath a b) :
    p.HasPinch ↔ ¬ p.IsReduced := by
  rw [isReduced_iff_not_hasPinch, not_not]

/-- An alternating path containing a Britton pinch has length at least `2`. -/
theorem HasPinch.two_le_length {a b : Γ.V} {p : 𝔸.AlternatingPath a b} (hp : p.HasPinch) :
    2 ≤ p.length := by
  cases p with
  | single _ => simp at hp
  | cons q _ _ =>
    cases q with
    | single _ => simp at hp
    | cons _ _ _ => simp

/-- Evaluate an alternating `𝔸`-path inside `π₁Tree 𝔸 T`. -/
def toπ₁Tree (T : Set Γ.E) {a b : Γ.V} (p : 𝔸.AlternatingPath a b) : π₁Tree 𝔸 T :=
  p.toPath.toπ₁Tree T

private theorem toπ₁Tree_def_raw (T : Set Γ.E) {a b : Γ.V} (p : 𝔸.AlternatingPath a b) :
    p.toπ₁Tree T = p.toPath.toπ₁Tree T := rfl

/-- Definitional unfolding of `AlternatingPath.toπ₁Tree`. -/
theorem toπ₁Tree_def (T : Set Γ.E) {a b : Γ.V} (p : 𝔸.AlternatingPath a b) :
    p.toπ₁Tree T = p.toPath.toπ₁Tree T :=
  toπ₁Tree_def_raw T p

/-- Evaluating a single-vertex alternating path in `π₁Tree 𝔸 T`. -/
@[simp, grind =] theorem toπ₁Tree_single (T : Set Γ.E) {a : Γ.V} (g : 𝔸.vertexGroup a) :
    (AlternatingPath.single (𝔸 := 𝔸) g).toπ₁Tree T = π₁Tree.of T a g := by
  simp [toπ₁Tree_def]

/-- Evaluating `AlternatingPath.cons p e g` in `π₁Tree 𝔸 T`. -/
@[simp, grind =] theorem toπ₁Tree_cons (T : Set Γ.E) {a b c : Γ.V} (p : 𝔸.AlternatingPath a b)
    (e : b ⟶ c) (g : 𝔸.vertexGroup c) :
    (AlternatingPath.cons p e g).toπ₁Tree T =
      p.toπ₁Tree T * π₁Tree.edge T e.1 * π₁Tree.of T c g := by
  simp [toπ₁Tree_def, Path.toπ₁Tree_cons]

/-- Homotopic alternating `𝔸`-paths evaluate to the same element of `π₁Tree 𝔸 T`. -/
theorem eval_eq_of_homotopic (T : Set Γ.E) {a b : Γ.V} {p₁ p₂ : 𝔸.AlternatingPath a b}
    (h : p₁.toPath.Homotopic p₂.toPath) : p₁.toπ₁Tree T = p₂.toπ₁Tree T :=
  Path.Homotopic.toπ₁Tree_eq T h

private theorem homotopic_of_toπ₁Tree_eq (T : Γ.SpanningTree) {a b : Γ.V}
    {p₁ p₂ : 𝔸.AlternatingPath a b} (heq : p₁.toπ₁Tree T.darts = p₂.toπ₁Tree T.darts) :
    p₁.toPath.Homotopic p₂.toPath := by
  let r : 𝔸.Path ⟨b⟩ ⟨a⟩ := Path.ofGraphPath 𝔸 (T.path b a)
  have hr : r.toπ₁Tree T.darts = 1 :=
    Path.toπ₁Tree_ofGraphPath_eq_one 𝔸 (T.path b a) fun _ he ↦ T.mem_of_mem_darts_path he
  have hmk : π₁.mk (p₁.toPath.comp r) = π₁.mk (p₂.toPath.comp r) := by
    apply (T.π₁Equivπ₁Tree a 𝔸).injective
    simp only [SerreGraph.SpanningTree.π₁Equivπ₁Tree_mk, Path.toπ₁Tree_comp, hr, mul_one]
    simpa only [toπ₁Tree_def] using heq
  rw [π₁.mk_eq_mk_iff] at hmk
  exact ((Path.Homotopic.comp_comp_reverse p₁.toPath r).symm.trans
    (hmk.comp_right r.reverse)).trans (Path.Homotopic.comp_comp_reverse p₂.toPath r)

/-- A closed reduced alternating `𝔸`-path of positive length evaluates outside the vertex group
image `(π₁Tree.of T.darts a).range` in `π₁Tree 𝔸 T.darts`. -/
theorem toπ₁Tree_notMem_range_of (T : Γ.SpanningTree) {a : Γ.V} {p : 𝔸.AlternatingPath a a}
    (hp : p.IsReduced) (hlen : 0 < p.length) :
    p.toπ₁Tree T.darts ∉ (π₁Tree.of (𝔸 := 𝔸) T.darts a).range :=
  hp.toπ₁Tree_notMem_range_of T hlen

/-- A closed reduced alternating `𝔸`-path of positive length evaluates to a nontrivial element in
`π₁Tree 𝔸 T.darts`. -/
theorem toπ₁Tree_ne_one (T : Γ.SpanningTree) {a : Γ.V} {p : 𝔸.AlternatingPath a a}
    (hp : p.IsReduced) (hlen : 0 < p.length) : p.toπ₁Tree T.darts ≠ 1 :=
  hp.toπ₁Tree_ne_one T hlen

/-- Exact triviality criterion for a closed reduced alternating `𝔸`-path in `π₁Tree 𝔸 T.darts`. -/
theorem toπ₁Tree_eq_one_iff (T : Γ.SpanningTree) {a : Γ.V} {p : 𝔸.AlternatingPath a a}
    (hp : p.IsReduced) :
    p.toπ₁Tree T.darts = 1 ↔ p = AlternatingPath.single (1 : 𝔸.vertexGroup a) :=
  hp.toπ₁Tree_eq_one_iff T

/-- **Britton's Lemma for graphs of groups (vertex-group form)**: any closed alternating
`𝔸`-path of positive length whose evaluation in `π₁Tree 𝔸 T.darts` lies in
`(π₁Tree.of T.darts a).range` contains a Britton pinch. -/
theorem hasPinch_of_toπ₁Tree_mem_range_of (T : Γ.SpanningTree) {a : Γ.V}
    {p : 𝔸.AlternatingPath a a} (hlen : 0 < p.length)
    (hmem : p.toπ₁Tree T.darts ∈ (π₁Tree.of (𝔸 := 𝔸) T.darts a).range) :
    p.HasPinch := by
  rw [hasPinch_iff_not_isReduced]
  exact fun hred ↦ toπ₁Tree_notMem_range_of T hred hlen hmem

/-- **Britton's Lemma for graphs of groups (trivial-evaluation form)**: any closed alternating
`𝔸`-path of positive length whose evaluation in `π₁Tree 𝔸 T.darts` equals `1` contains a Britton
pinch. -/
theorem hasPinch_of_toπ₁Tree_eq_one (T : Γ.SpanningTree) {a : Γ.V} {p : 𝔸.AlternatingPath a a}
    (hlen : 0 < p.length) (h1 : p.toπ₁Tree T.darts = 1) :
    p.HasPinch :=
  hasPinch_of_toπ₁Tree_mem_range_of T hlen (h1 ▸ (π₁Tree.of T.darts a).range.one_mem)

/-- Two reduced alternating `𝔸`-paths evaluating to the same element in `π₁Tree 𝔸 T.darts` have
the exact same underlying edge path. -/
theorem edgePath_toPath_eq_of_isReduced_toπ₁Tree_eq (T : Γ.SpanningTree) {a b : Γ.V}
    {p₁ p₂ : 𝔸.AlternatingPath a b} (h₁ : p₁.IsReduced) (h₂ : p₂.IsReduced)
    (heq : p₁.toπ₁Tree T.darts = p₂.toπ₁Tree T.darts) :
    p₁.toPath.edgePath = p₂.toPath.edgePath :=
  h₁.edgePath_toPath_eq_of_homotopic h₂ (homotopic_of_toπ₁Tree_eq T heq)

/-- Two reduced alternating `𝔸`-paths evaluating to the same element in `π₁Tree 𝔸 T.darts` have
the same length. -/
theorem length_eq_of_isReduced_toπ₁Tree_eq (T : Γ.SpanningTree) {a b : Γ.V}
    {p₁ p₂ : 𝔸.AlternatingPath a b} (h₁ : p₁.IsReduced) (h₂ : p₂.IsReduced)
    (heq : p₁.toπ₁Tree T.darts = p₂.toπ₁Tree T.darts) : p₁.length = p₂.length := by
  rw [← length_edgePath_toPath (p := p₁), ← length_edgePath_toPath (p := p₂),
    edgePath_toPath_eq_of_isReduced_toπ₁Tree_eq T h₁ h₂ heq]

end AlternatingPath

namespace π₁Tree

/-- **Higgins–Britton representation on `π₁Tree`**: every element of `π₁Tree 𝔸 T.darts` is the
evaluation of a reduced closed alternating `𝔸`-path at any base vertex `a`. -/
theorem exists_isReduced_alternatingPath_eq (T : Γ.SpanningTree) (a : Γ.V)
    (x : π₁Tree 𝔸 T.darts) :
    ∃ p : 𝔸.AlternatingPath a a, p.IsReduced ∧ p.toπ₁Tree T.darts = x := by
  let w := normalWordEquiv T default a x
  refine ⟨w.toAlternatingPath, w.isReduced, ?_⟩
  rw [AlternatingPath.toπ₁Tree_def, ← NormalWord.toPath_def,
    ← normalWordEquiv_symm_apply T default a]
  exact (normalWordEquiv T default a).symm_apply_apply x

end π₁Tree

end AlternatingPathBritton

end TauCeti.GraphOfGroups

/-! ### Section 2: Specialization to amalgamated free products `A *_C B` -/

namespace TauCeti.GraphOfGroups.π₁

section SegmentEquiv

variable {A B : Type w} {C : Type x} [Group A] [Group B] [Group C]
  (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)

private def segmentSpanningTree : SerreGraph.segment.SpanningTree where
  darts := Set.univ
  rev_mem _ _ := Set.mem_univ _
  isTree := (SerreGraph.isTree_iff _).mpr
    ⟨(SerreGraph.connected_iff _).mpr ⟨⟨false⟩,
      (SerreGraph.preconnected_restrict_iff _ _ _).mpr fun a b ↦ by
        obtain ⟨p⟩ := ((SerreGraph.preconnected_iff _).mp
          ((SerreGraph.connected_iff _).mp SerreGraph.segment_isTree.connected).2) a b
        exact ⟨p, fun _ _ ↦ Set.mem_univ _⟩⟩,
     (SerreGraph.isAcyclic_restrict_iff _ _ _).mpr fun u p hp _ ↦
       ((SerreGraph.isAcyclic_iff _).mp SerreGraph.segment_isTree.isAcyclic) u p hp⟩

private theorem segmentSpanningTree_nonempty : segmentSpanningTree.darts.Nonempty :=
  ⟨false, Set.mem_univ _⟩

/-- Canonical isomorphism between `π₁ (segment f g hf hg) a₀` and `Monoid.PushoutI (segmentMaps f
g hf hg)` at any base vertex `a₀ : SerreGraph.segment.V`. -/
noncomputable def segmentEquivPushoutIAt (a₀ : SerreGraph.segment.V) :
    π₁ (segment f g hf hg) a₀ ≃* Monoid.PushoutI (segmentMaps f g hf hg) :=
  (segmentSpanningTree.π₁Equivπ₁Tree a₀ (segment f g hf hg)).trans
    (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_nonempty)

private theorem segmentEquivPushoutIAt_apply_raw (a₀ : SerreGraph.segment.V)
    (z : π₁ (segment f g hf hg) a₀) :
    segmentEquivPushoutIAt f g hf hg a₀ z =
      π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_nonempty
        (segmentSpanningTree.π₁Equivπ₁Tree a₀ (segment f g hf hg) z) := rfl

private theorem segmentEquivPushoutIAt_vertexHom_nil (a₀ : SerreGraph.segment.V)
    (g₀ : (segment f g hf hg).vertexGroup a₀) :
    segmentEquivPushoutIAt f g hf hg a₀
        (vertexHom (.nil : (segment f g hf hg).Path ⟨a₀⟩ ⟨a₀⟩) g₀) =
      Monoid.PushoutI.of (φ := segmentMaps f g hf hg) a₀ g₀ := by
  rw [segmentEquivPushoutIAt_apply_raw, SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom,
    Path.toπ₁Tree_nil, one_mul, inv_one, mul_one]
  exact π₁Tree.equivPushoutI_of segmentSpanningTree_nonempty a₀ g₀

private theorem segmentEquivPushoutIAt_vertexHom_ofDart {a₀ v : SerreGraph.segment.V}
    (e : a₀ ⟶ v) (g₀ : (segment f g hf hg).vertexGroup v) :
    segmentEquivPushoutIAt f g hf hg a₀ (vertexHom (Path.ofDart e) g₀) =
      Monoid.PushoutI.of (φ := segmentMaps f g hf hg) v g₀ := by
  rw [segmentEquivPushoutIAt_apply_raw, SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom,
    Path.toπ₁Tree_ofDart]
  have hedge : π₁Tree.edge (𝔸 := segment f g hf hg) segmentSpanningTree.darts e.1 = 1 :=
    π₁Tree.edge_eq_one (Set.mem_univ _)
  rw [hedge, one_mul, inv_one, mul_one]
  exact π₁Tree.equivPushoutI_of segmentSpanningTree_nonempty v g₀

/-- Canonical isomorphism `π₁ (segment f g hf hg) (SerreGraph.segment.src false) ≃*
Monoid.PushoutI (segmentMaps f g hf hg)` (at the `false` endpoint). -/
noncomputable def segmentEquivPushoutI :
    π₁ (segment f g hf hg) (SerreGraph.segment.src false) ≃*
      Monoid.PushoutI (segmentMaps f g hf hg) :=
  segmentEquivPushoutIAt f g hf hg (SerreGraph.segment.src false)

private theorem segmentEquivPushoutI_def_raw :
    segmentEquivPushoutI f g hf hg =
      segmentEquivPushoutIAt f g hf hg (SerreGraph.segment.src false) := rfl

/-- Definitional unfolding of `π₁.segmentEquivPushoutI`. -/
theorem segmentEquivPushoutI_def :
    segmentEquivPushoutI f g hf hg =
      segmentEquivPushoutIAt f g hf hg (SerreGraph.segment.src false) :=
  segmentEquivPushoutI_def_raw f g hf hg

/-- Canonical isomorphism `π₁ (segment f g hf hg) (SerreGraph.segment.src true) ≃*
Monoid.PushoutI (segmentMaps f g hf hg)` (at the `true` endpoint). -/
noncomputable def segmentEquivPushoutITrue :
    π₁ (segment f g hf hg) (SerreGraph.segment.src true) ≃*
      Monoid.PushoutI (segmentMaps f g hf hg) :=
  segmentEquivPushoutIAt f g hf hg (SerreGraph.segment.src true)

private theorem segmentEquivPushoutITrue_def_raw :
    segmentEquivPushoutITrue f g hf hg =
      segmentEquivPushoutIAt f g hf hg (SerreGraph.segment.src true) := rfl

/-- Definitional unfolding of `π₁.segmentEquivPushoutITrue`. -/
theorem segmentEquivPushoutITrue_def :
    segmentEquivPushoutITrue f g hf hg =
      segmentEquivPushoutIAt f g hf hg (SerreGraph.segment.src true) :=
  segmentEquivPushoutITrue_def_raw f g hf hg

/-- `segmentEquivPushoutI` maps `vertexHom .nil a` to `Monoid.PushoutI.of false a`. -/
theorem segmentEquivPushoutI_vertexHom_nil (a : A) :
    segmentEquivPushoutI f g hf hg
        (vertexHom (.nil : (segment f g hf hg).Path
          ⟨SerreGraph.segment.src false⟩ ⟨SerreGraph.segment.src false⟩) a) =
      Monoid.PushoutI.of (φ := segmentMaps f g hf hg) false a :=
  segmentEquivPushoutIAt_vertexHom_nil f g hf hg (SerreGraph.segment.src false) a

/-- `segmentEquivPushoutI` maps `vertexHom (Path.ofDart (segment.dart false)) b` to
`Monoid.PushoutI.of true b`. -/
theorem segmentEquivPushoutI_vertexHom_ofDart (b : B) :
    segmentEquivPushoutI f g hf hg
        (vertexHom (Path.ofDart (SerreGraph.segment.dart false)) b) =
      Monoid.PushoutI.of (φ := segmentMaps f g hf hg) true b :=
  segmentEquivPushoutIAt_vertexHom_ofDart f g hf hg (SerreGraph.segment.dart false) b

/-- Inverse evaluation of `segmentEquivPushoutI` on `Monoid.PushoutI.of false a`. -/
theorem segmentEquivPushoutI_symm_of_false (a : A) :
    (segmentEquivPushoutI f g hf hg).symm
        (Monoid.PushoutI.of (φ := segmentMaps f g hf hg) false a) =
      vertexHom (.nil : (segment f g hf hg).Path
        ⟨SerreGraph.segment.src false⟩ ⟨SerreGraph.segment.src false⟩) a :=
  (MulEquiv.symm_apply_eq _).2 (segmentEquivPushoutI_vertexHom_nil f g hf hg a).symm

/-- Inverse evaluation of `segmentEquivPushoutI` on `Monoid.PushoutI.of true b`. -/
theorem segmentEquivPushoutI_symm_of_true (b : B) :
    (segmentEquivPushoutI f g hf hg).symm
        (Monoid.PushoutI.of (φ := segmentMaps f g hf hg) true b) =
      vertexHom (Path.ofDart (SerreGraph.segment.dart false)) b :=
  (MulEquiv.symm_apply_eq _).2 (segmentEquivPushoutI_vertexHom_ofDart f g hf hg b).symm

/-- `segmentEquivPushoutITrue` maps `vertexHom .nil b` to `Monoid.PushoutI.of true b`. -/
theorem segmentEquivPushoutITrue_vertexHom_nil (b : B) :
    segmentEquivPushoutITrue f g hf hg
        (vertexHom (.nil : (segment f g hf hg).Path
          ⟨SerreGraph.segment.src true⟩ ⟨SerreGraph.segment.src true⟩) b) =
      Monoid.PushoutI.of (φ := segmentMaps f g hf hg) true b :=
  segmentEquivPushoutIAt_vertexHom_nil f g hf hg (SerreGraph.segment.src true) b

/-- `segmentEquivPushoutITrue` maps `vertexHom (Path.ofDart (segment.dart true)) a` to
`Monoid.PushoutI.of false a`. -/
theorem segmentEquivPushoutITrue_vertexHom_ofDart (a : A) :
    segmentEquivPushoutITrue f g hf hg
        (vertexHom (Path.ofDart (SerreGraph.segment.dart true)) a) =
      Monoid.PushoutI.of (φ := segmentMaps f g hf hg) false a :=
  segmentEquivPushoutIAt_vertexHom_ofDart f g hf hg (SerreGraph.segment.dart true) a

/-- Inverse evaluation of `segmentEquivPushoutITrue` on `Monoid.PushoutI.of false a`. -/
theorem segmentEquivPushoutITrue_symm_of_false (a : A) :
    (segmentEquivPushoutITrue f g hf hg).symm
        (Monoid.PushoutI.of (φ := segmentMaps f g hf hg) false a) =
      vertexHom (Path.ofDart (SerreGraph.segment.dart true)) a :=
  (MulEquiv.symm_apply_eq _).2 (segmentEquivPushoutITrue_vertexHom_ofDart f g hf hg a).symm

/-- Inverse evaluation of `segmentEquivPushoutITrue` on `Monoid.PushoutI.of true b`. -/
theorem segmentEquivPushoutITrue_symm_of_true (b : B) :
    (segmentEquivPushoutITrue f g hf hg).symm
        (Monoid.PushoutI.of (φ := segmentMaps f g hf hg) true b) =
      vertexHom (.nil : (segment f g hf hg).Path
        ⟨SerreGraph.segment.src true⟩ ⟨SerreGraph.segment.src true⟩) b :=
  (MulEquiv.symm_apply_eq _).2 (segmentEquivPushoutITrue_vertexHom_nil f g hf hg b).symm

end SegmentEquiv

end TauCeti.GraphOfGroups.π₁

namespace Monoid.PushoutI

section AmalgamWord

private theorem isChain_cons_cons_iff {α : Type*} {R : α → α → Prop} {x y : α}
    {l : List α} : (x :: y :: l).IsChain R ↔ R x y ∧ (y :: l).IsChain R := by
  simp [List.isChain_cons]

/-- Evaluate an unreduced alternating amalgam word `w : List (G₁ ⊕ G₂)` in a target monoid `G`
via homomorphisms `j₁ : G₁ →* G` and `j₂ : G₂ →* G`. -/
def evalAmalgam {G₁ G₂ G : Type*} [Monoid G₁] [Monoid G₂] [Monoid G]
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) (w : List (G₁ ⊕ G₂)) : G :=
  (w.map (Sum.elim j₁ j₂)).prod

private theorem evalAmalgam_def_raw {G₁ G₂ G : Type*} [Monoid G₁] [Monoid G₂] [Monoid G]
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) (w : List (G₁ ⊕ G₂)) :
    evalAmalgam j₁ j₂ w = (w.map (Sum.elim j₁ j₂)).prod := rfl

/-- Definitional unfolding of `Monoid.PushoutI.evalAmalgam`. -/
theorem evalAmalgam_def {G₁ G₂ G : Type*} [Monoid G₁] [Monoid G₂] [Monoid G]
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) (w : List (G₁ ⊕ G₂)) :
    evalAmalgam j₁ j₂ w = (w.map (Sum.elim j₁ j₂)).prod :=
  evalAmalgam_def_raw j₁ j₂ w

/-- Evaluating the empty amalgam word yields `1`. -/
@[simp, grind =] theorem evalAmalgam_nil {G₁ G₂ G : Type*} [Monoid G₁] [Monoid G₂] [Monoid G]
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) : evalAmalgam j₁ j₂ [] = 1 := by
  simp [evalAmalgam_def]

/-- Evaluating `(.inl a) :: rest` multiplies `j₁ a` on the left. -/
@[simp, grind =] theorem evalAmalgam_cons_inl {G₁ G₂ G : Type*} [Monoid G₁] [Monoid G₂] [Monoid G]
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) (a : G₁) (rest : List (G₁ ⊕ G₂)) :
    evalAmalgam j₁ j₂ (.inl a :: rest) = j₁ a * evalAmalgam j₁ j₂ rest := by
  simp [evalAmalgam_def]

/-- Evaluating `(.inr b) :: rest` multiplies `j₂ b` on the left. -/
@[simp, grind =] theorem evalAmalgam_cons_inr {G₁ G₂ G : Type*} [Monoid G₁] [Monoid G₂] [Monoid G]
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) (b : G₂) (rest : List (G₁ ⊕ G₂)) :
    evalAmalgam j₁ j₂ (.inr b :: rest) = j₂ b * evalAmalgam j₁ j₂ rest := by
  simp [evalAmalgam_def]

/-- Evaluating a concatenated amalgam word multiplies the evaluations. -/
@[simp, grind =] theorem evalAmalgam_append {G₁ G₂ G : Type*} [Monoid G₁] [Monoid G₂] [Monoid G]
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) (w₁ w₂ : List (G₁ ⊕ G₂)) :
    evalAmalgam j₁ j₂ (w₁ ++ w₂) = evalAmalgam j₁ j₂ w₁ * evalAmalgam j₁ j₂ w₂ := by
  simp [evalAmalgam_def]

/-- An amalgam word `w : List (G₁ ⊕ G₂)` has an **amalgam pinch** relative to
`i₁ : G₀ →* G₁` and `i₂ : G₀ →* G₂` if `w` has length at least `2` and either contains two
adjacent letters from the same factor or contains a letter lying in the amalgamated subgroup
(`i₁.range` or `i₂.range`). -/
def HasAmalgamPinch {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁] [Group G₂]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) : List (G₁ ⊕ G₂) → Prop
  | [] => False
  | [_] => False
  | x :: y :: rest =>
      x.isLeft = y.isLeft ∨
      Sum.elim (· ∈ i₁.range) (· ∈ i₂.range) x ∨
      Sum.elim (· ∈ i₁.range) (· ∈ i₂.range) y ∨
      HasAmalgamPinch i₁ i₂ (y :: rest)

private theorem hasAmalgamPinch_nil_raw {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁] [Group G₂]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) : HasAmalgamPinch i₁ i₂ [] ↔ False := Iff.rfl

private theorem hasAmalgamPinch_singleton_raw {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁]
    [Group G₂] (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (x : G₁ ⊕ G₂) :
    HasAmalgamPinch i₁ i₂ [x] ↔ False := Iff.rfl

private theorem hasAmalgamPinch_cons_cons_raw {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁]
    [Group G₂] (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (x y : G₁ ⊕ G₂) (rest : List (G₁ ⊕ G₂)) :
    HasAmalgamPinch i₁ i₂ (x :: y :: rest) ↔
      x.isLeft = y.isLeft ∨
      Sum.elim (· ∈ i₁.range) (· ∈ i₂.range) x ∨
      Sum.elim (· ∈ i₁.range) (· ∈ i₂.range) y ∨
      HasAmalgamPinch i₁ i₂ (y :: rest) := Iff.rfl

/-- The empty amalgam word has no pinch. -/
@[simp, grind =] theorem hasAmalgamPinch_nil {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁] [Group G₂]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) : HasAmalgamPinch i₁ i₂ [] ↔ False :=
  hasAmalgamPinch_nil_raw i₁ i₂

/-- A length-`1` amalgam word has no pinch. -/
@[simp, grind =] theorem hasAmalgamPinch_singleton {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁]
    [Group G₂] (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (x : G₁ ⊕ G₂) :
    HasAmalgamPinch i₁ i₂ [x] ↔ False :=
  hasAmalgamPinch_singleton_raw i₁ i₂ x

/-- Unfolding `HasAmalgamPinch` on an amalgam word of length at least `2`. -/
@[simp, grind =] theorem hasAmalgamPinch_cons_cons {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁]
    [Group G₂] (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) (x y : G₁ ⊕ G₂) (rest : List (G₁ ⊕ G₂)) :
    HasAmalgamPinch i₁ i₂ (x :: y :: rest) ↔
      x.isLeft = y.isLeft ∨
      Sum.elim (· ∈ i₁.range) (· ∈ i₂.range) x ∨
      Sum.elim (· ∈ i₁.range) (· ∈ i₂.range) y ∨
      HasAmalgamPinch i₁ i₂ (y :: rest) :=
  hasAmalgamPinch_cons_cons_raw i₁ i₂ x y rest

/-- For amalgam words of length at least `2`, absence of a pinch is equivalent to strict
alternation between the two factors together with every letter lying outside the amalgamated
subgroup. -/
theorem not_hasAmalgamPinch_iff_of_two_le {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁] [Group G₂]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) :
    ∀ {w : List (G₁ ⊕ G₂)}, 2 ≤ w.length →
      (¬ HasAmalgamPinch i₁ i₂ w ↔
        w.IsChain (fun x y ↦ x.isLeft ≠ y.isLeft) ∧
          ∀ x ∈ w, Sum.elim (· ∉ i₁.range) (· ∉ i₂.range) x)
  | [], h => by simp at h
  | [_], h => by simp at h
  | [x, y], _ => by
    simp only [hasAmalgamPinch_cons_cons, hasAmalgamPinch_singleton, or_false, not_or,
      isChain_cons_cons_iff, List.isChain_singleton, and_true, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨hne, hx, hy⟩
      exact ⟨hne, (by cases x <;> simpa using hx), (by cases y <;> simpa using hy)⟩
    · rintro ⟨hne, hx, hy⟩
      exact ⟨hne, (by cases x <;> simpa using hx), (by cases y <;> simpa using hy)⟩
  | x :: y :: z :: rest, _ => by
    have ih := not_hasAmalgamPinch_iff_of_two_le i₁ i₂ (w := y :: z :: rest) (by simp)
    rw [hasAmalgamPinch_cons_cons, not_or, not_or, not_or, isChain_cons_cons_iff, ih]
    constructor
    · rintro ⟨hne, hx, _, hchain, hmem⟩
      refine ⟨⟨hne, hchain⟩, fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · cases u <;> simpa using hx
      · exact hmem u hu
    · rintro ⟨⟨hne, hchain⟩, hmem⟩
      refine ⟨hne, ?_, ?_, hchain, fun u hu ↦ hmem u (List.mem_cons_of_mem _ hu)⟩
      · cases x <;> simpa using hmem _ List.mem_cons_self
      · cases y <;> simpa using hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private def toBoolSigma {G : Bool → Type w} : G false ⊕ G true → Σ b : Bool, G b
  | .inl a => ⟨false, a⟩
  | .inr b => ⟨true, b⟩

private theorem evalAmalgam_toBoolSigma {G₀ : Type*} {G : Bool → Type w} [Group G₀]
    [∀ b, Group (G b)] (φ : ∀ b : Bool, G₀ →* G b) (w : List (G false ⊕ G true)) :
    ((w.map toBoolSigma).map fun l ↦ of (φ := φ) l.1 l.2).prod =
      evalAmalgam (of (φ := φ) false) (of (φ := φ) true) w := by
  simp only [List.map_map, evalAmalgam_def]
  congr 1
  exact List.map_congr_left fun x _ ↦ by cases x <;> rfl

/-- If a nonempty alternating amalgam word in `Monoid.PushoutI φ` (with injective span maps)
has no factor in the amalgamated subgroup, its product lies outside `(base φ).range`. -/
theorem evalAmalgam_notMem_range_base {G₀ : Type*} {G : Bool → Type w} [Group G₀]
    [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b} (hφ : ∀ b, Function.Injective (φ b))
    {w : List (G false ⊕ G true)} (hw_ne : w ≠ [])
    (hw_alt : w.IsChain (fun x y ↦ x.isLeft ≠ y.isLeft))
    (hw_notC : ∀ x ∈ w, Sum.elim (· ∉ (φ false).range) (· ∉ (φ true).range) x) :
    evalAmalgam (of (φ := φ) false) (of (φ := φ) true) w ∉ (base φ).range := by
  rw [← evalAmalgam_toBoolSigma]
  refine list_prod_notMem_range_base hφ (by simp [hw_ne]) ?_ ?_
  · rw [List.isChain_map]
    exact hw_alt.imp fun x y hxy ↦ by cases x <;> cases y <;> simp_all [toBoolSigma]
  · intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    cases x <;> exact hw_notC _ hx

private theorem evalAmalgam_notMem_range_of_false {G₀ : Type*} {G : Bool → Type w} [Group G₀]
    [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b} (hφ : ∀ b, Function.Injective (φ b))
    {w : List (G false ⊕ G true)} (hw_len : 2 ≤ w.length)
    (hw_pinch : ¬ HasAmalgamPinch (φ false) (φ true) w) :
    evalAmalgam (of (φ := φ) false) (of (φ := φ) true) w ∉ (of (φ := φ) false).range := by
  obtain ⟨hw_alt, hw_notC⟩ := (not_hasAmalgamPinch_iff_of_two_le (φ false) (φ true) hw_len).mp
    hw_pinch
  rcases w with _ | ⟨x₁, rest⟩
  · simp at hw_len
  have hrest_ne : rest ≠ [] := fun hnil ↦ by simp [hnil] at hw_len
  have hrest_alt := hw_alt.tail
  have hrest_notC : ∀ x ∈ rest, Sum.elim (· ∉ (φ false).range) (· ∉ (φ true).range) x :=
    fun x hx ↦ hw_notC x (List.mem_cons_of_mem _ hx)
  rintro ⟨k, hk⟩
  cases x₁ with
  | inl a =>
    have hk' : evalAmalgam (of (φ := φ) false) (of (φ := φ) true) rest =
        of false (a⁻¹ * k) := by
      rw [evalAmalgam_cons_inl] at hk
      rw [map_mul, map_inv, hk, inv_mul_cancel_left]
    by_cases hmem : a⁻¹ * k ∈ (φ false).range
    · obtain ⟨c, hc⟩ := hmem
      rw [← hc, of_apply_eq_base] at hk'
      exact evalAmalgam_notMem_range_base hφ hrest_ne hrest_alt hrest_notC ⟨c, hk'.symm⟩
    · have hmem' : k⁻¹ * a ∉ (φ false).range := fun h ↦ hmem (by
        have hi : (k⁻¹ * a)⁻¹ ∈ (φ false).range := inv_mem h
        simpa [mul_inv_rev] using hi)
      let w' : List (G false ⊕ G true) := .inl (k⁻¹ * a) :: rest
      have hw'_alt : w'.IsChain (fun x y ↦ x.isLeft ≠ y.isLeft) :=
        List.isChain_cons.mpr ⟨(List.isChain_cons.mp hw_alt).1, hrest_alt⟩
      have hw'_notC : ∀ x ∈ w', Sum.elim (· ∉ (φ false).range) (· ∉ (φ true).range) x := by
        intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx
        · exact hmem'
        · exact hrest_notC x hx
      have hw'_eval : evalAmalgam (of (φ := φ) false) (of (φ := φ) true) w' = 1 := by
        simp only [w', evalAmalgam_cons_inl, map_mul, map_inv, mul_assoc]
        rw [← evalAmalgam_cons_inl, hk, inv_mul_cancel]
      exact evalAmalgam_notMem_range_base hφ (List.cons_ne_nil _ _) hw'_alt hw'_notC
        ⟨1, by rw [map_one, hw'_eval]⟩
  | inr b =>
    by_cases hmem : k⁻¹ ∈ (φ false).range
    · obtain ⟨c, hc⟩ := hmem
      have hk'' : k = φ false c⁻¹ := by rw [map_inv, hc, inv_inv]
      have hk' : evalAmalgam (of (φ := φ) false) (of (φ := φ) true) (.inr b :: rest) =
          base φ c⁻¹ := by
        rw [← hk, hk'', of_apply_eq_base]
      exact evalAmalgam_notMem_range_base hφ (List.cons_ne_nil _ _) hw_alt hw_notC
        ⟨c⁻¹, hk'.symm⟩
    · let w' : List (G false ⊕ G true) := .inl k⁻¹ :: .inr b :: rest
      have hw'_alt : w'.IsChain (fun x y ↦ x.isLeft ≠ y.isLeft) :=
        isChain_cons_cons_iff.mpr ⟨by simp, hw_alt⟩
      have hw'_notC : ∀ x ∈ w', Sum.elim (· ∉ (φ false).range) (· ∉ (φ true).range) x := by
        intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx
        · exact hmem
        · exact hw_notC x hx
      have hw'_eval : evalAmalgam (of (φ := φ) false) (of (φ := φ) true) w' = 1 := by
        simp only [w', evalAmalgam_cons_inl, map_inv]
        rw [← hk, inv_mul_cancel]
      exact evalAmalgam_notMem_range_base hφ (List.cons_ne_nil _ _) hw'_alt hw'_notC
        ⟨1, by rw [map_one, hw'_eval]⟩

private theorem hasAmalgamPinch_map_swap_iff {G₀ G₁ G₂ : Type*} [Group G₀] [Group G₁] [Group G₂]
    (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂) :
    ∀ w : List (G₁ ⊕ G₂),
      HasAmalgamPinch i₂ i₁ (w.map Sum.swap) ↔ HasAmalgamPinch i₁ i₂ w
  | [] => by simp
  | [_] => by simp
  | x :: y :: rest => by
    have ih := hasAmalgamPinch_map_swap_iff i₁ i₂ (y :: rest)
    have hsw : ∀ z : G₁ ⊕ G₂,
        Sum.elim (· ∈ i₂.range) (· ∈ i₁.range) z.swap ↔
          Sum.elim (· ∈ i₁.range) (· ∈ i₂.range) z := fun z ↦ by cases z <;> simp
    have hL : x.swap.isLeft = y.swap.isLeft ↔ x.isLeft = y.isLeft := by
      cases x <;> cases y <;> simp
    rw [List.map_cons, List.map_cons, hasAmalgamPinch_cons_cons, hasAmalgamPinch_cons_cons,
      hL, hsw x, hsw y, ← List.map_cons, ih]

/-- In `Monoid.PushoutI φ` with injective span maps, a pinch-free amalgam word of length at
least `2` evaluates outside both factor images `(of false).range` and `(of true).range`. -/
theorem evalAmalgam_notMem_range_of {G₀ : Type*} {G : Bool → Type w} [Group G₀] [∀ b, Group (G b)]
    {φ : ∀ b : Bool, G₀ →* G b} (hφ : ∀ b, Function.Injective (φ b))
    {w : List (G false ⊕ G true)} (hw_len : 2 ≤ w.length)
    (hw_pinch : ¬ HasAmalgamPinch (φ false) (φ true) w) :
    evalAmalgam (of (φ := φ) false) (of (φ := φ) true) w ∉ (of (φ := φ) false).range ∧
      evalAmalgam (of (φ := φ) false) (of (φ := φ) true) w ∉ (of (φ := φ) true).range := by
  refine ⟨evalAmalgam_notMem_range_of_false hφ hw_len hw_pinch, ?_⟩
  let φ' : ∀ b : Bool, G₀ →* G !b := fun b ↦ φ !b
  have hφ' : ∀ b : Bool, Function.Injective (φ' b) := fun b ↦ hφ !b
  let toSwap : ∀ b : Bool, G b →* PushoutI φ'
    | false => of (φ := φ') true
    | true => of (φ := φ') false
  let sw : PushoutI φ →* PushoutI φ' :=
    lift toSwap (base φ') fun b ↦ by cases b <;> exact of_comp_eq_base (φ := φ') _
  have hmap : sw (evalAmalgam (of (φ := φ) false) (of (φ := φ) true) w) =
      evalAmalgam (of (φ := φ') false) (of (φ := φ') true) (w.map Sum.swap) := by
    simp only [evalAmalgam_def, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ ↦ by
      cases x
      · exact lift_of toSwap (base φ') _ (i := false) _
      · exact lift_of toSwap (base φ') _ (i := true) _
  have hnp' : ¬ HasAmalgamPinch (φ' false) (φ' true) (w.map Sum.swap) := by
    rwa [hasAmalgamPinch_map_swap_iff]
  rintro ⟨k, hk⟩
  refine evalAmalgam_notMem_range_of_false hφ' (by simpa using hw_len) hnp' ?_
  rw [← hmap, ← hk]
  exact ⟨k, (lift_of toSwap (base φ') _ (i := true) k).symm⟩

/-- **Amalgam Britton's Lemma on `Monoid.PushoutI`**: if a nonempty alternating amalgam word
evaluates to `1` in `Monoid.PushoutI φ` (with injective span maps), then either it contains an
amalgam pinch or it is a trivial single-letter word `[.inl 1]` or `[.inr 1]`. -/
theorem exists_pinch_or_trivial_of_alternating_eq_one {G₀ : Type*} {G : Bool → Type w} [Group G₀]
    [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b} (hφ : ∀ b, Function.Injective (φ b))
    {w : List (G false ⊕ G true)} (hw_ne : w ≠ [])
    (heq : evalAmalgam (of (φ := φ) false) (of (φ := φ) true) w = 1) :
    HasAmalgamPinch (φ false) (φ true) w ∨ w = [.inl 1] ∨ w = [.inr 1] := by
  rcases w with _ | ⟨x, rest⟩
  · exact absurd rfl hw_ne
  cases rest with
  | nil =>
    cases x with
    | inl a =>
      have ha : a = 1 := of_injective hφ false (by simpa [map_one] using heq)
      right; left; simp [ha]
    | inr b =>
      have hb : b = 1 := of_injective hφ true (by simpa [map_one] using heq)
      right; right; simp [hb]
  | cons y rest' =>
    left
    by_contra hnp
    exact (evalAmalgam_notMem_range_of hφ (by simp) hnp).1
      (heq ▸ (of (φ := φ) false).range.one_mem)

end AmalgamWord

end Monoid.PushoutI

namespace Group

section PushoutSquareBritton

universe u' u₀ u₁ u₂

open Monoid.PushoutI

private theorem hasAmalgamPinch_map_ulift_iff {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂}
    [Group G₀] [Group G₁] [Group G₂] (i₁ : G₀ →* G₁) (i₂ : G₀ →* G₂)
    (e₀ : ULift.{max u₁ u₂} G₀ ≃* G₀) (e₁ : ULift.{max u₀ u₂} G₁ ≃* G₁)
    (e₂ : ULift.{max u₀ u₁} G₂ ≃* G₂) :
    ∀ w : List (G₁ ⊕ G₂),
      HasAmalgamPinch (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
          (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))
          (w.map (Sum.map e₁.symm e₂.symm)) ↔
        HasAmalgamPinch i₁ i₂ w
  | [] => by simp
  | [_] => by simp
  | x :: y :: rest => by
    have ih := hasAmalgamPinch_map_ulift_iff i₁ i₂ e₀ e₁ e₂ (y :: rest)
    have hmem : ∀ z : G₁ ⊕ G₂,
        Sum.elim (· ∈ (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom)).range)
            (· ∈ (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom)).range)
            (Sum.map e₁.symm e₂.symm z) ↔
          Sum.elim (· ∈ i₁.range) (· ∈ i₂.range) z := by
      intro z
      cases z <;> simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
        MonoidHom.mem_range, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        EmbeddingLike.apply_eq_iff_eq] <;>
        exact ⟨fun ⟨c, hc⟩ ↦ ⟨e₀ c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨e₀.symm c, by simpa using hc⟩⟩
    have hisLeft : (Sum.map e₁.symm e₂.symm x).isLeft = (Sum.map e₁.symm e₂.symm y).isLeft ↔
        x.isLeft = y.isLeft := by cases x <;> cases y <;> simp
    rw [List.map_cons, List.map_cons, hasAmalgamPinch_cons_cons, hasAmalgamPinch_cons_cons,
      hisLeft, hmem x, hmem y, ← List.map_cons, ih]

private lemma pushoutSquare_evalAmalgam_notMem_range_sameUniv
    {H₀ H₁ H₂ : Type u'} {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {G : Type u}
    [Group H₀] [Group H₁] [Group H₂] [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u'} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (e₀ : H₀ ≃* G₀) (e₁ : H₁ ≃* G₁) (e₂ : H₂ ≃* G₂)
    {w : List (G₁ ⊕ G₂)} (hw_len : 2 ≤ w.length) (hw_pinch : ¬ HasAmalgamPinch i₁ i₂ w)
    (hpinch_eq : ∀ u : List (G₁ ⊕ G₂),
      HasAmalgamPinch (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
          (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))
          (u.map (Sum.map e₁.symm e₂.symm)) ↔
        HasAmalgamPinch i₁ i₂ u) :
    evalAmalgam j₁ j₂ w ∉ j₁.range ∧ evalAmalgam j₁ j₂ w ∉ j₂.range := by
  have hφ : ∀ b : Bool,
      Function.Injective
        (Bool.rec (motive := fun b ↦ H₀ →* Bool.rec H₁ H₂ b)
          (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
          (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom)) b) :=
    Bool.rec (e₁.symm.injective.comp (hi₁.comp e₀.injective))
      (e₂.symm.injective.comp (hi₂.comp e₀.injective))
  let f₁ := (Monoid.PushoutI.of (G := Bool.rec H₁ H₂)
    (φ := Bool.rec (motive := fun b ↦ H₀ →* Bool.rec H₁ H₂ b)
      (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
      (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))) false).comp
      (e₁.symm : G₁ →* H₁)
  let f₂ := (Monoid.PushoutI.of (G := Bool.rec H₁ H₂)
    (φ := Bool.rec (motive := fun b ↦ H₀ →* Bool.rec H₁ H₂ b)
      (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
      (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))) true).comp
      (e₂.symm : G₂ →* H₂)
  have hf : i₁.IsCommutingSquare i₂ f₁ f₂ := by
    rw [MonoidHom.isCommutingSquare_iff_forall]
    intro x
    have hb₀ := Monoid.PushoutI.of_apply_eq_base (G := Bool.rec H₁ H₂)
      (Bool.rec (motive := fun b ↦ H₀ →* Bool.rec H₁ H₂ b)
        (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
        (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))) false (e₀.symm x)
    have hb₁ := Monoid.PushoutI.of_apply_eq_base (G := Bool.rec H₁ H₂)
      (Bool.rec (motive := fun b ↦ H₀ →* Bool.rec H₁ H₂ b)
        (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
        (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))) true (e₀.symm x)
    have hcomm := hb₀.trans hb₁.symm
    change f₁ (i₁ (e₀ (e₀.symm x))) = f₂ (i₂ (e₀ (e₀.symm x))) at hcomm
    rwa [e₀.apply_symm_apply] at hcomm
  let Φ := h.desc f₁ f₂ hf
  have hmap : Φ (evalAmalgam j₁ j₂ w) =
      evalAmalgam
        (Monoid.PushoutI.of (G := Bool.rec H₁ H₂)
          (φ := Bool.rec (motive := fun b ↦ H₀ →* Bool.rec H₁ H₂ b)
            (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
            (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))) false)
        (Monoid.PushoutI.of (G := Bool.rec H₁ H₂)
          (φ := Bool.rec (motive := fun b ↦ H₀ →* Bool.rec H₁ H₂ b)
            (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
            (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))) true)
        (w.map (Sum.map e₁.symm e₂.symm)) := by
    simp only [evalAmalgam_def, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ ↦ by
      cases x
      · exact h.desc_apply_left f₁ f₂ hf _
      · exact h.desc_apply_right f₁ f₂ hf _
  have hnp' : ¬ HasAmalgamPinch
      ((Bool.rec (motive := fun b ↦ H₀ →* Bool.rec H₁ H₂ b)
        (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
        (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))) false)
      ((Bool.rec (motive := fun b ↦ H₀ →* Bool.rec H₁ H₂ b)
        (e₁.symm.toMonoidHom.comp (i₁.comp e₀.toMonoidHom))
        (e₂.symm.toMonoidHom.comp (i₂.comp e₀.toMonoidHom))) true)
      (w.map (Sum.map e₁.symm e₂.symm)) := by
    rwa [hpinch_eq w]
  have hnot := Monoid.PushoutI.evalAmalgam_notMem_range_of
    (G := Bool.rec H₁ H₂) hφ (by simpa using hw_len) hnp'
  exact ⟨fun ⟨a, ha⟩ ↦ hnot.1 ⟨e₁.symm a, by rw [← hmap, ← ha, h.desc_apply_left]; rfl⟩,
    fun ⟨b, hb⟩ ↦ hnot.2 ⟨e₂.symm b, by rw [← hmap, ← hb, h.desc_apply_right]; rfl⟩⟩

private lemma pushoutSquare_evalAmalgam_notMem_range_aux
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{max u₀ u₁ u₂} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {w : List (G₁ ⊕ G₂)} (hw_len : 2 ≤ w.length) (hw_pinch : ¬ HasAmalgamPinch i₁ i₂ w) :
    evalAmalgam j₁ j₂ w ∉ j₁.range ∧ evalAmalgam j₁ j₂ w ∉ j₂.range :=
  pushoutSquare_evalAmalgam_notMem_range_sameUniv h hi₁ hi₂
    (MulEquiv.ulift : ULift.{max u₁ u₂} G₀ ≃* G₀)
    (MulEquiv.ulift : ULift.{max u₀ u₂} G₁ ≃* G₁)
    (MulEquiv.ulift : ULift.{max u₀ u₁} G₂ ≃* G₂)
    hw_len hw_pinch (hasAmalgamPinch_map_ulift_iff i₁ i₂ _ _ _)

/-- In a universal pushout square of groups with injective span maps, any pinch-free amalgam word
of length at least `2` evaluates outside `j₁.range ∪ j₂.range` and is in particular
nontrivial. -/
theorem IsPushoutSquare.evalAmalgam_notMem_range_of_not_hasAmalgamPinch
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{max u₀ u₁ u₂} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {w : List (G₁ ⊕ G₂)} (hw_len : 2 ≤ w.length) (hw_pinch : ¬ HasAmalgamPinch i₁ i₂ w) :
    evalAmalgam j₁ j₂ w ≠ 1 ∧
      evalAmalgam j₁ j₂ w ∉ j₁.range ∧ evalAmalgam j₁ j₂ w ∉ j₂.range := by
  have hnot := pushoutSquare_evalAmalgam_notMem_range_aux h hi₁ hi₂ hw_len hw_pinch
  exact ⟨fun h1 ↦ hnot.1 (h1 ▸ j₁.range.one_mem), hnot.1, hnot.2⟩

/-- In a universal pushout square of groups with injective span maps, any nonempty alternating
amalgam word with no factor in the amalgamated subgroup evaluates to a nontrivial element. -/
theorem IsPushoutSquare.evalAmalgam_ne_one_of_alternating
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{max u₀ u₁ u₂} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {w : List (G₁ ⊕ G₂)} (hw_ne : w ≠ [])
    (hw_alt : w.IsChain (fun x y ↦ x.isLeft ≠ y.isLeft))
    (hw_notC : ∀ x ∈ w, Sum.elim (· ∉ i₁.range) (· ∉ i₂.range) x) :
    evalAmalgam j₁ j₂ w ≠ 1 := by
  rcases w with _ | ⟨x, rest⟩
  · exact absurd rfl hw_ne
  cases rest with
  | nil =>
    cases x with
    | inl a =>
      have ha1 : a ≠ 1 := fun ha ↦ (hw_notC (.inl a) List.mem_cons_self) (ha ▸ i₁.range.one_mem)
      simpa using (h.injective_left hi₁ hi₂).ne ha1
    | inr b =>
      have hb1 : b ≠ 1 := fun hb ↦ (hw_notC (.inr b) List.mem_cons_self) (hb ▸ i₂.range.one_mem)
      simpa using (h.injective_right hi₁ hi₂).ne hb1
  | cons y rest' =>
    have hnp : ¬ HasAmalgamPinch i₁ i₂ (x :: y :: rest') :=
      (not_hasAmalgamPinch_iff_of_two_le i₁ i₂ (by simp)).mpr ⟨hw_alt, hw_notC⟩
    exact (h.evalAmalgam_notMem_range_of_not_hasAmalgamPinch hi₁ hi₂ (by simp) hnp).1

/-- **Amalgam Britton's Lemma on `Group.IsPushoutSquare`**: if an amalgam word of length at least
`2` evaluates to `1` in a universal pushout square with injective span maps, then it contains an
amalgam pinch. -/
theorem IsPushoutSquare.exists_pinch_of_alternating_eq_one
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{max u₀ u₁ u₂} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {w : List (G₁ ⊕ G₂)} (hw_len : 2 ≤ w.length) (heq : evalAmalgam j₁ j₂ w = 1) :
    HasAmalgamPinch i₁ i₂ w := by
  by_contra hnp
  exact (h.evalAmalgam_notMem_range_of_not_hasAmalgamPinch hi₁ hi₂ hw_len hnp).1 heq

/-- **Amalgam Britton's Lemma (factor-containment form)**: if an amalgam word of length at least
`2` evaluates into `j₁.range` or `j₂.range` in a universal pushout square with injective span
maps, then it contains an amalgam pinch. -/
theorem IsPushoutSquare.exists_pinch_of_alternating_mem_range
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{max u₀ u₁ u₂} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    {w : List (G₁ ⊕ G₂)} (hw_len : 2 ≤ w.length)
    (hmem : evalAmalgam j₁ j₂ w ∈ j₁.range ∨ evalAmalgam j₁ j₂ w ∈ j₂.range) :
    HasAmalgamPinch i₁ i₂ w := by
  by_contra hnp
  have hnot := (h.evalAmalgam_notMem_range_of_not_hasAmalgamPinch hi₁ hi₂ hw_len hnp).2
  exact hmem.elim hnot.1 hnot.2

/-- Bridge connecting two-letter amalgam pinches with `IsPushoutSquare.injective_left`,
`injective_right`, and `inf_range_eq_range_comp`. -/
theorem IsPushoutSquare.pair_inl_inr_inv_eq_one_iff
    {G₀ G₁ G₂ G : Type u} [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (h : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂) (a : G₁) (b : G₂) :
    evalAmalgam j₁ j₂ [.inl a, .inr b⁻¹] = 1 ↔
      ∃ c : G₀, i₁ c = a ∧ i₂ c = b := by
  simp only [evalAmalgam_cons_inl, evalAmalgam_cons_inr, evalAmalgam_nil, mul_one, map_inv,
    mul_inv_eq_one]
  constructor
  · intro hab
    have hinf : j₁ a ∈ j₁.range ⊓ j₂.range := ⟨⟨a, rfl⟩, ⟨b, hab.symm⟩⟩
    rw [h.inf_range_eq_range_comp hi₁ hi₂] at hinf
    obtain ⟨c, hc⟩ := hinf
    refine ⟨c, h.injective_left hi₁ hi₂ hc, h.injective_right hi₁ hi₂ ?_⟩
    rw [← hab, ← hc, MonoidHom.comp_apply, h.isCommutingSquare.apply_eq c]
  · rintro ⟨c, rfl, rfl⟩
    exact h.isCommutingSquare.apply_eq c

end PushoutSquareBritton

end Group

/-! ### Section 3: Specialization to HNN extensions `G *_φ` -/

namespace TauCeti.GraphOfGroups.π₁

section LoopEquiv

variable {G : Type w} {C : Type x} [Group G] [Group C] (f g : C →* G)
  (hf : Function.Injective f) (hg : Function.Injective g)

private theorem mulEquivCast_of {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {T₁ T₂ : Set Γ.E} (h : T₁ = T₂) (v : Γ.V) (a : 𝔸.vertexGroup v) :
    MulEquiv.cast (M := π₁Tree 𝔸) h (π₁Tree.of T₁ v a) = π₁Tree.of T₂ v a := by
  subst h; rfl

private theorem mulEquivCast_edge {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    {T₁ T₂ : Set Γ.E} (h : T₁ = T₂) (e : Γ.E) :
    MulEquiv.cast (M := π₁Tree 𝔸) h (π₁Tree.edge T₁ e) = π₁Tree.edge T₂ e := by
  subst h; rfl

/-- Canonical isomorphism between `π₁ (loop f g hf hg) (default : (SerreGraph.rose Unit).V)`
and `HNNExtension G f.range g.range (loopEquiv f g hf hg)`. -/
noncomputable def loopEquivHNNExtension :
    π₁ (loop f g hf hg) (default : (SerreGraph.rose Unit).V) ≃*
      HNNExtension G f.range g.range (loopEquiv f g hf hg) :=
  ((SerreGraph.roseTree Unit).π₁Equivπ₁Tree (default : (SerreGraph.rose Unit).V)
      (loop f g hf hg)).trans
    ((MulEquiv.cast (M := π₁Tree (loop f g hf hg)) (SerreGraph.roseTree_darts Unit)).trans
      (π₁Tree.equivHNNExtension f g hf hg))

private theorem loopEquivHNNExtension_def_raw :
    loopEquivHNNExtension f g hf hg =
      ((SerreGraph.roseTree Unit).π₁Equivπ₁Tree (default : (SerreGraph.rose Unit).V)
          (loop f g hf hg)).trans
        ((MulEquiv.cast (M := π₁Tree (loop f g hf hg)) (SerreGraph.roseTree_darts Unit)).trans
          (π₁Tree.equivHNNExtension f g hf hg)) := rfl

/-- Definitional unfolding of `π₁.loopEquivHNNExtension`. -/
theorem loopEquivHNNExtension_def :
    loopEquivHNNExtension f g hf hg =
      ((SerreGraph.roseTree Unit).π₁Equivπ₁Tree (default : (SerreGraph.rose Unit).V)
          (loop f g hf hg)).trans
        ((MulEquiv.cast (M := π₁Tree (loop f g hf hg)) (SerreGraph.roseTree_darts Unit)).trans
          (π₁Tree.equivHNNExtension f g hf hg)) :=
  loopEquivHNNExtension_def_raw f g hf hg

private theorem loopEquivHNNExtension_vertexHom_nil_aux
    (g₀ : (loop f g hf hg).vertexGroup default) :
    loopEquivHNNExtension f g hf hg
        (vertexHom (.nil : (loop f g hf hg).Path
          ⟨(default : (SerreGraph.rose Unit).V)⟩ ⟨(default : (SerreGraph.rose Unit).V)⟩) g₀) =
      HNNExtension.of g₀ := by
  rw [loopEquivHNNExtension_def, MulEquiv.trans_apply, MulEquiv.trans_apply,
    SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom, Path.toπ₁Tree_nil, one_mul, inv_one,
    mul_one, mulEquivCast_of]
  exact π₁Tree.equivHNNExtension_of f g hf hg g₀

private theorem loopEquivHNNExtension_mk_ofDart_aux
    (d : (default : (SerreGraph.rose Unit).V) ⟶ (default : (SerreGraph.rose Unit).V)) :
    loopEquivHNNExtension f g hf hg (mk (Path.ofDart d)) =
      π₁Tree.equivHNNExtension f g hf hg (π₁Tree.edge ∅ d.1) := by
  rw [loopEquivHNNExtension_def, MulEquiv.trans_apply, MulEquiv.trans_apply,
    SerreGraph.SpanningTree.π₁Equivπ₁Tree_mk, Path.toπ₁Tree_ofDart, mulEquivCast_edge]

private theorem loopEquivHNNExtension_vertexHom_ofDart_aux
    (d : (default : (SerreGraph.rose Unit).V) ⟶ (default : (SerreGraph.rose Unit).V))
    (g₀ : (loop f g hf hg).vertexGroup default) :
    loopEquivHNNExtension f g hf hg (vertexHom (Path.ofDart d) g₀) =
      π₁Tree.equivHNNExtension f g hf hg (π₁Tree.edge ∅ d.1) *
          HNNExtension.of (φ := loopEquiv f g hf hg) g₀ *
        (π₁Tree.equivHNNExtension f g hf hg (π₁Tree.edge ∅ d.1))⁻¹ := by
  rw [loopEquivHNNExtension_def, MulEquiv.trans_apply, MulEquiv.trans_apply,
    SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom, Path.toπ₁Tree_ofDart, map_mul, map_mul,
    map_inv, map_mul, map_mul, map_inv, mulEquivCast_edge, mulEquivCast_of]
  exact congrArg (fun x ↦ _ * x * _) (π₁Tree.equivHNNExtension_of f g hf hg g₀)

/-- `loopEquivHNNExtension` maps `vertexHom .nil a` to `HNNExtension.of a`. -/
@[simp, grind =] theorem loopEquivHNNExtension_vertexHom_nil (a : G) :
    loopEquivHNNExtension f g hf hg
        (vertexHom (.nil : (loop f g hf hg).Path
          ⟨(default : (SerreGraph.rose Unit).V)⟩ ⟨(default : (SerreGraph.rose Unit).V)⟩) a) =
      HNNExtension.of a :=
  loopEquivHNNExtension_vertexHom_nil_aux f g hf hg a

/-- `loopEquivHNNExtension` maps `mk (Path.ofDart ⟨((), false), rfl, rfl⟩)` to
`HNNExtension.t`. -/
@[simp, grind =] theorem loopEquivHNNExtension_mk_ofDart_false :
    loopEquivHNNExtension f g hf hg
        (mk (Path.ofDart (𝔸 := loop f g hf hg) ⟨((), false), rfl, rfl⟩)) =
      HNNExtension.t :=
  (loopEquivHNNExtension_mk_ofDart_aux f g hf hg ⟨((), false), rfl, rfl⟩).trans
    (π₁Tree.equivHNNExtension_edge_false f g hf hg)

/-- `loopEquivHNNExtension` maps `mk (Path.ofDart ⟨((), true), rfl, rfl⟩)` to
`HNNExtension.t⁻¹`. -/
@[simp, grind =] theorem loopEquivHNNExtension_mk_ofDart_true :
    loopEquivHNNExtension f g hf hg
        (mk (Path.ofDart (𝔸 := loop f g hf hg) ⟨((), true), rfl, rfl⟩)) =
      HNNExtension.t⁻¹ :=
  (loopEquivHNNExtension_mk_ofDart_aux f g hf hg ⟨((), true), rfl, rfl⟩).trans
    (π₁Tree.equivHNNExtension_edge_true f g hf hg)

/-- `loopEquivHNNExtension` maps `vertexHom (Path.ofDart ⟨((), false), rfl, rfl⟩) a` to
`HNNExtension.t * HNNExtension.of a * HNNExtension.t⁻¹`. -/
theorem loopEquivHNNExtension_vertexHom_ofDart_false (a : G) :
    loopEquivHNNExtension f g hf hg
        (vertexHom (Path.ofDart (𝔸 := loop f g hf hg) ⟨((), false), rfl, rfl⟩) a) =
      HNNExtension.t * HNNExtension.of a * HNNExtension.t⁻¹ :=
  (loopEquivHNNExtension_vertexHom_ofDart_aux f g hf hg ⟨((), false), rfl, rfl⟩ a).trans
    (congrArg (fun x ↦ x * HNNExtension.of a * x⁻¹)
      (π₁Tree.equivHNNExtension_edge_false f g hf hg))

/-- `loopEquivHNNExtension` maps `vertexHom (Path.ofDart ⟨((), true), rfl, rfl⟩) a` to
`HNNExtension.t⁻¹ * HNNExtension.of a * HNNExtension.t`. -/
theorem loopEquivHNNExtension_vertexHom_ofDart_true (a : G) :
    loopEquivHNNExtension f g hf hg
        (vertexHom (Path.ofDart (𝔸 := loop f g hf hg) ⟨((), true), rfl, rfl⟩) a) =
      HNNExtension.t⁻¹ * HNNExtension.of a * HNNExtension.t :=
  (loopEquivHNNExtension_vertexHom_ofDart_aux f g hf hg ⟨((), true), rfl, rfl⟩ a).trans
    ((congrArg (fun x ↦ x * HNNExtension.of a * x⁻¹)
      (π₁Tree.equivHNNExtension_edge_true f g hf hg)).trans (by rw [inv_inv]))

/-- Inverse evaluation of `loopEquivHNNExtension` on `HNNExtension.of a`. -/
@[simp, grind =] theorem loopEquivHNNExtension_symm_of (a : G) :
    (loopEquivHNNExtension f g hf hg).symm (HNNExtension.of a) =
      vertexHom (.nil : (loop f g hf hg).Path
        ⟨(default : (SerreGraph.rose Unit).V)⟩ ⟨(default : (SerreGraph.rose Unit).V)⟩) a :=
  (MulEquiv.symm_apply_eq _).2 (loopEquivHNNExtension_vertexHom_nil f g hf hg a).symm

/-- Inverse evaluation of `loopEquivHNNExtension` on `HNNExtension.t`. -/
@[simp, grind =] theorem loopEquivHNNExtension_symm_t :
    (loopEquivHNNExtension f g hf hg).symm HNNExtension.t =
      mk (Path.ofDart (𝔸 := loop f g hf hg) ⟨((), false), rfl, rfl⟩) :=
  (MulEquiv.symm_apply_eq _).2 (loopEquivHNNExtension_mk_ofDart_false f g hf hg).symm

/-- Inverse evaluation of `loopEquivHNNExtension` on `HNNExtension.t⁻¹`. -/
@[simp, grind =] theorem loopEquivHNNExtension_symm_t_inv :
    (loopEquivHNNExtension f g hf hg).symm HNNExtension.t⁻¹ =
      mk (Path.ofDart (𝔸 := loop f g hf hg) ⟨((), true), rfl, rfl⟩) :=
  (MulEquiv.symm_apply_eq _).2 (loopEquivHNNExtension_mk_ofDart_true f g hf hg).symm

end LoopEquiv

end TauCeti.GraphOfGroups.π₁

namespace HNNExtension

section RawWordBritton

/-- An unreduced raw word in an HNN extension over a group `G`, consisting of a leading element
`head : G` followed by a list of signed stable-letter pairs `(u, g) : ℤˣ × G` representing
`t ^ u * of g`. -/
@[ext]
structure RawWord (G : Type u) where
  /-- The leading base-group element before the first stable letter. -/
  head : G
  /-- The list of pairs `(u, g)` representing `t ^ (u : ℤ) * of g`. -/
  toList : List (ℤˣ × G)

namespace RawWord

section Constructors

variable {G : Type u}

/-- The empty raw HNN word representing `1`. -/
def empty (G : Type u) [One G] : RawWord G := ⟨1, []⟩

private theorem empty_def_raw [One G] : (empty G) = ⟨1, []⟩ := rfl

private theorem empty_head_raw [One G] : (empty G).head = 1 := rfl

private theorem empty_toList_raw [One G] : (empty G).toList = [] := rfl

/-- Definitional unfolding of `HNNExtension.RawWord.empty`. -/
theorem empty_def [One G] : (empty G) = ⟨1, []⟩ := empty_def_raw

/-- Head of `RawWord.empty`. -/
@[simp, grind =] theorem empty_head [One G] : (empty G).head = 1 := empty_head_raw

/-- List of `RawWord.empty`. -/
@[simp, grind =] theorem empty_toList [One G] : (empty G).toList = [] := empty_toList_raw

/-- The length-`0` raw HNN word representing a base element `g : G`. -/
def ofGroup (g : G) : RawWord G := ⟨g, []⟩

private theorem ofGroup_def_raw (g : G) : ofGroup g = ⟨g, []⟩ := rfl

private theorem ofGroup_head_raw (g : G) : (ofGroup g).head = g := rfl

private theorem ofGroup_toList_raw (g : G) : (ofGroup g).toList = [] := rfl

/-- Definitional unfolding of `HNNExtension.RawWord.ofGroup`. -/
theorem ofGroup_def (g : G) : ofGroup g = ⟨g, []⟩ := ofGroup_def_raw g

/-- Head of `RawWord.ofGroup`. -/
@[simp, grind =] theorem ofGroup_head (g : G) : (ofGroup g).head = g := ofGroup_head_raw g

/-- List of `RawWord.ofGroup`. -/
@[simp, grind =] theorem ofGroup_toList (g : G) : (ofGroup g).toList = [] := ofGroup_toList_raw g

end Constructors

variable {G : Type u} [Group G] {A B : Subgroup G} (φ : A ≃* B)

/-- Evaluate a raw HNN word in `HNNExtension G A B φ`. -/
def eval (w : RawWord G) : HNNExtension G A B φ :=
  of w.head * (w.toList.map fun x ↦ t ^ (x.1 : ℤ) * of x.2).prod

private theorem eval_def_raw (w : RawWord G) :
    w.eval φ = of w.head * (w.toList.map fun x ↦ t ^ (x.1 : ℤ) * of x.2).prod := rfl

/-- Definitional unfolding of `HNNExtension.RawWord.eval`. -/
theorem eval_def (w : RawWord G) :
    w.eval φ = of w.head * (w.toList.map fun x ↦ t ^ (x.1 : ℤ) * of x.2).prod :=
  eval_def_raw φ w

/-- Evaluating a zero-step raw HNN word `⟨g, []⟩`. -/
@[simp, grind =] theorem eval_nil (g : G) : (⟨g, []⟩ : RawWord G).eval φ = of g := by
  simp [eval_def]

/-- Evaluating a `cons`-step raw HNN word `⟨g, (u, h) :: L⟩`. -/
@[simp, grind =] theorem eval_cons (g : G) (u : ℤˣ) (h : G) (L : List (ℤˣ × G)) :
    (⟨g, (u, h) :: L⟩ : RawWord G).eval φ =
      of g * t ^ (u : ℤ) * (⟨h, L⟩ : RawWord G).eval φ := by
  simp [eval_def, mul_assoc]

/-- Evaluating `RawWord.empty` yields `1`. -/
@[simp, grind =] theorem eval_empty : (empty G).eval φ = 1 := by simp [empty_def]

/-- Evaluating `RawWord.ofGroup g` yields `of g`. -/
@[simp, grind =] theorem eval_ofGroup (g : G) : (ofGroup g).eval φ = of g := by simp [ofGroup_def]

/-- A raw HNN word `w` has a **Britton pinch** relative to subgroups `A, B ≤ G` if its list
contains a consecutive pair `(1, g)` followed by `(-1, _)` with `g ∈ A`, or `(-1, g)` followed by
`(1, _)` with `g ∈ B`. -/
def HasPinch (A B : Subgroup G) (w : RawWord G) : Prop :=
  ¬ w.toList.IsChain (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1)

private theorem hasPinch_def_raw (A B : Subgroup G) (w : RawWord G) :
    w.HasPinch A B = ¬ w.toList.IsChain (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := rfl

/-- Definitional unfolding of `HNNExtension.RawWord.HasPinch`. -/
theorem hasPinch_def (A B : Subgroup G) (w : RawWord G) :
    w.HasPinch A B = ¬ w.toList.IsChain (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) :=
  hasPinch_def_raw A B w

/-- Absence of a Britton pinch is equivalent to Mathlib's `IsChain` reducedness condition. -/
theorem not_hasPinch_iff_isChain (A B : Subgroup G) (w : RawWord G) :
    ¬ w.HasPinch A B ↔ w.toList.IsChain (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
  rw [hasPinch_def, not_not]

/-- Changing the head of a raw word does not affect `HasPinch`. -/
theorem hasPinch_mk_eq (A B : Subgroup G) (h₁ h₂ : G) (L : List (ℤˣ × G)) :
    (⟨h₁, L⟩ : RawWord G).HasPinch A B ↔ (⟨h₂, L⟩ : RawWord G).HasPinch A B := by
  simp [hasPinch_def]

/-- An empty-list raw word has no Britton pinch. -/
@[simp, grind =] theorem hasPinch_nil (A B : Subgroup G) (h : G) :
    (⟨h, []⟩ : RawWord G).HasPinch A B ↔ False := by
  simp [hasPinch_def]

/-- A single-letter raw word has no Britton pinch. -/
@[simp, grind =] theorem hasPinch_singleton (A B : Subgroup G) (h : G) (u : ℤˣ) (g : G) :
    (⟨h, [(u, g)]⟩ : RawWord G).HasPinch A B ↔ False := by
  simp [hasPinch_def]

/-- Unfolding `RawWord.HasPinch` on a word with at least two stable letters. -/
@[simp, grind =] theorem hasPinch_cons_cons (A B : Subgroup G) (h : G) (u₁ : ℤˣ) (g : G)
    (u₂ : ℤˣ) (g' : G) (L : List (ℤˣ × G)) :
    (⟨h, (u₁, g) :: (u₂, g') :: L⟩ : RawWord G).HasPinch A B ↔
      (u₁ = 1 ∧ g ∈ A ∧ u₂ = -1) ∨ (u₁ = -1 ∧ g ∈ B ∧ u₂ = 1) ∨
        (⟨h, (u₂, g') :: L⟩ : RawWord G).HasPinch A B := by
  rw [hasPinch_def, hasPinch_def]
  dsimp only
  simp only [List.isChain_cons, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq',
    not_and_or]
  conv_rhs => rw [← or_assoc]
  refine or_congr_left ?_
  rw [Classical.not_imp]
  rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₂ with rfl | rfl <;> simp

/-- Any pinch-free raw HNN word with nonempty `toList` evaluates outside `of.range`. -/
theorem eval_notMem_of_range_of_not_hasPinch {w : RawWord G} (hw_ne : w.toList ≠ [])
    (hnp : ¬ w.HasPinch A B) :
    w.eval φ ∉ (of : G →* HNNExtension G A B φ).range := by
  let w' : NormalWord.ReducedWord G A B :=
    ⟨w.head, w.toList, (not_hasPinch_iff_isChain A B w).mp hnp⟩
  intro hmem
  exact hw_ne (ReducedWord.toList_eq_nil_of_mem_of_range φ w' hmem)

/-- Any pinch-free raw HNN word with nonempty `toList` evaluates to a nontrivial element. -/
theorem eval_ne_one_of_not_hasPinch {w : RawWord G} (hw_ne : w.toList ≠ [])
    (hnp : ¬ w.HasPinch A B) : w.eval φ ≠ 1 :=
  fun h1 ↦ eval_notMem_of_range_of_not_hasPinch φ hw_ne hnp
    (h1 ▸ (of : G →* HNNExtension G A B φ).range.one_mem)

end RawWord

/-- **Britton's Lemma for HNN extensions (base-group containment form)**: if a raw HNN word
with nonempty `toList` evaluates into `(of : G →* HNNExtension G A B φ).range`, then it contains
a Britton pinch. -/
theorem exists_pinch_of_eval_mem_of_range {G : Type u} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) {w : RawWord G} (hw_ne : w.toList ≠ [])
    (hmem : w.eval φ ∈ (of : G →* HNNExtension G A B φ).range) : w.HasPinch A B := by
  by_contra hnp
  exact RawWord.eval_notMem_of_range_of_not_hasPinch φ hw_ne hnp hmem

/-- **Britton's Lemma for HNN extensions (trivial-evaluation form)**: if a raw HNN word with
nonempty `toList` evaluates to `1` in `HNNExtension G A B φ`, then it contains a Britton
pinch. -/
theorem exists_pinch_of_eval_eq_one {G : Type u} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    {w : RawWord G} (hw_ne : w.toList ≠ []) (h1 : w.eval φ = 1) : w.HasPinch A B :=
  exists_pinch_of_eval_mem_of_range φ hw_ne (h1 ▸ (of : G →* HNNExtension G A B φ).range.one_mem)

/-- Two pinch-free raw HNN words evaluating to the same element have the exact same sequence of
stable-letter exponents. -/
theorem map_fst_eq_of_not_hasPinch_eval_eq {G : Type u} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) {w₁ w₂ : RawWord G} (hnp₁ : ¬ w₁.HasPinch A B) (hnp₂ : ¬ w₂.HasPinch A B)
    (heq : w₁.eval φ = w₂.eval φ) : w₁.toList.map Prod.fst = w₂.toList.map Prod.fst :=
  (ReducedWord.map_fst_eq_and_of_prod_eq φ (w₁ := ⟨w₁.head, w₁.toList,
      (RawWord.not_hasPinch_iff_isChain A B w₁).mp hnp₁⟩)
    (w₂ := ⟨w₂.head, w₂.toList, (RawWord.not_hasPinch_iff_isChain A B w₂).mp hnp₂⟩) heq).1

/-- In `HNNExtension G A B φ`, the intersection of the base group `of.range` with its
`t`-conjugate `t * of.range * t⁻¹` equals the image `B.map of`. -/
theorem inf_of_range_conj_t {G : Type u} [Group G] {A B : Subgroup G} (φ : A ≃* B) :
    (of : G →* HNNExtension G A B φ).range ⊓
        ((of : G →* HNNExtension G A B φ).range.map (MulAut.conj t).toMonoidHom) =
      B.map (of : G →* HNNExtension G A B φ) := by
  apply le_antisymm
  · rintro x ⟨hx, ⟨y, ⟨a, rfl⟩, hy⟩⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hy
    have ha : a ∈ A := t_mul_of_mul_inv_t_mem_range_iff.mp (hy.symm ▸ hx)
    refine ⟨φ ⟨a, ha⟩, (φ ⟨a, ha⟩).2, ?_⟩
    rw [equiv_eq_conj (φ := φ) ⟨a, ha⟩, hy]
  · rintro x ⟨b, hb, rfl⟩
    refine ⟨⟨b, rfl⟩, ⟨of (φ.symm ⟨b, hb⟩ : G), ⟨_, rfl⟩, ?_⟩⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    simpa only [MulEquiv.apply_symm_apply] using (equiv_eq_conj (φ := φ) (φ.symm ⟨b, hb⟩)).symm

/-- In `HNNExtension G A B φ`, the intersection of the base group `of.range` with its
`t⁻¹`-conjugate `t⁻¹ * of.range * t` equals the image `A.map of`. -/
theorem inf_of_range_conj_t_inv {G : Type u} [Group G] {A B : Subgroup G} (φ : A ≃* B) :
    (of : G →* HNNExtension G A B φ).range ⊓
        ((of : G →* HNNExtension G A B φ).range.map (MulAut.conj t⁻¹).toMonoidHom) =
      A.map (of : G →* HNNExtension G A B φ) := by
  apply le_antisymm
  · rintro x ⟨hx, ⟨y, ⟨b, rfl⟩, hy⟩⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hy
    have hb : b ∈ B := inv_t_mul_of_mul_t_mem_range_iff.mp (hy.symm ▸ hx)
    refine ⟨φ.symm ⟨b, hb⟩, (φ.symm ⟨b, hb⟩).2, ?_⟩
    rw [equiv_symm_eq_conj (φ := φ) ⟨b, hb⟩, hy]
  · rintro x ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ⟨of (φ ⟨a, ha⟩ : G), ⟨_, rfl⟩, ?_⟩⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    simpa only [MulEquiv.symm_apply_apply] using (equiv_symm_eq_conj (φ := φ) (φ ⟨a, ha⟩)).symm

end RawWordBritton

end HNNExtension

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

section Witnesses

private def zmod2ToZMod4 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) where
  toFun x := Multiplicative.ofAdd (if Multiplicative.toAdd x = 0 then 0 else 2)
  map_one' := rfl
  map_mul' x y := by
    have hdec : ∀ a b : ZMod 2, (if a + b = 0 then 0 else 2 : ZMod 4) =
        (if a = 0 then 0 else 2) + (if b = 0 then 0 else 2) := by decide
    exact congrArg Multiplicative.ofAdd (hdec (Multiplicative.toAdd x) (Multiplicative.toAdd y))

private def zmod2ToZMod6 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 6) where
  toFun x := Multiplicative.ofAdd (if Multiplicative.toAdd x = 0 then 0 else 3)
  map_one' := rfl
  map_mul' x y := by
    have hdec : ∀ a b : ZMod 2, (if a + b = 0 then 0 else 3 : ZMod 6) =
        (if a = 0 then 0 else 3) + (if b = 0 then 0 else 3) := by decide
    exact congrArg Multiplicative.ofAdd (hdec (Multiplicative.toAdd x) (Multiplicative.toAdd y))

private theorem zmod2ToZMod4_injective : Function.Injective zmod2ToZMod4 := by
  intro x y h
  have hdec : ∀ a b : ZMod 2,
      (if a = 0 then 0 else 2 : ZMod 4) = (if b = 0 then 0 else 2) → a = b := by decide
  exact Multiplicative.toAdd.injective (hdec _ _ (congrArg Multiplicative.toAdd h))

private theorem zmod2ToZMod6_injective : Function.Injective zmod2ToZMod6 := by
  intro x y h
  have hdec : ∀ a b : ZMod 2,
      (if a = 0 then 0 else 3 : ZMod 6) = (if b = 0 then 0 else 3) → a = b := by decide
  exact Multiplicative.toAdd.injective (hdec _ _ (congrArg Multiplicative.toAdd h))

/-- Positive and negative amalgam non-vacuity witness on
`Multiplicative (ZMod 4) *_{Multiplicative (ZMod 2)} Multiplicative (ZMod 6)`: a pinch-free
length-`2` product `j₁ a * j₂ b` is nontrivial and lies outside `j₁.range` and `j₂.range`,
whereas a pinched length-`2` product vanishes. -/
theorem Group.IsPushoutSquare.exists_reduced_amalgam_witness :
    ∃ (C A B G : Type) (_ : Group C) (_ : Group A) (_ : Group B) (_ : Group G)
      (_ : Nontrivial C) (_ : Nontrivial A) (_ : Nontrivial B)
      (i₁ : C →* A) (i₂ : C →* B) (j₁ : A →* G) (j₂ : B →* G),
      Group.IsPushoutSquare.{0} i₁ i₂ j₁ j₂ ∧
        Function.Injective i₁ ∧ Function.Injective i₂ ∧
        ∃ (a : A) (b : B),
          ¬ Monoid.PushoutI.HasAmalgamPinch i₁ i₂ [.inl a, .inr b] ∧
          j₁ a * j₂ b ≠ 1 ∧ j₁ a * j₂ b ∉ j₁.range ∧ j₁ a * j₂ b ∉ j₂.range ∧
          ∃ (a' : A) (b' : B),
            Monoid.PushoutI.HasAmalgamPinch i₁ i₂ [.inl a', .inr b'] ∧ j₁ a' * j₂ b' = 1 := by
  let j₁ := Monoid.PushoutI.of (G := Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)))
    (φ := Bool.rec (motive := fun b ↦ Multiplicative (ZMod 2) →*
      Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) b)
      zmod2ToZMod4 zmod2ToZMod6) false
  let j₂ := Monoid.PushoutI.of (G := Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)))
    (φ := Bool.rec (motive := fun b ↦ Multiplicative (ZMod 2) →*
      Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) b)
      zmod2ToZMod4 zmod2ToZMod6) true
  have hsq := Group.isPushoutSquare_pushoutI.{0}
    (G := Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)))
    (Bool.rec (motive := fun b ↦ Multiplicative (ZMod 2) →*
      Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) b)
      zmod2ToZMod4 zmod2ToZMod6)
  change Group.IsPushoutSquare.{0} zmod2ToZMod4 zmod2ToZMod6 j₁ j₂ at hsq
  let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
  let b : Multiplicative (ZMod 6) := Multiplicative.ofAdd (1 : ZMod 6)
  have ha : a ∉ zmod2ToZMod4.range := by
    rintro ⟨c, hc⟩
    have hdec : ∀ d : ZMod 2, (if d = 0 then 0 else 2 : ZMod 4) ≠ 1 := by decide
    exact hdec (Multiplicative.toAdd c) (congrArg Multiplicative.toAdd hc)
  have hb : b ∉ zmod2ToZMod6.range := by
    rintro ⟨c, hc⟩
    have hdec : ∀ d : ZMod 2, (if d = 0 then 0 else 3 : ZMod 6) ≠ 1 := by decide
    exact hdec (Multiplicative.toAdd c) (congrArg Multiplicative.toAdd hc)
  have hnp : ¬ Monoid.PushoutI.HasAmalgamPinch zmod2ToZMod4 zmod2ToZMod6 [.inl a, .inr b] := by
    simp only [Monoid.PushoutI.hasAmalgamPinch_cons_cons,
      Monoid.PushoutI.hasAmalgamPinch_singleton, Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.true_eq_false, Sum.elim_inl, Sum.elim_inr, false_or, or_false, not_or]
    exact ⟨ha, hb⟩
  have hred := hsq.evalAmalgam_notMem_range_of_not_hasAmalgamPinch
    zmod2ToZMod4_injective zmod2ToZMod6_injective (w := [.inl a, .inr b]) (by simp) hnp
  simp only [Monoid.PushoutI.evalAmalgam_cons_inl, Monoid.PushoutI.evalAmalgam_cons_inr,
    Monoid.PushoutI.evalAmalgam_nil, mul_one] at hred
  let c₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hpinch : Monoid.PushoutI.HasAmalgamPinch zmod2ToZMod4 zmod2ToZMod6
      [.inl (zmod2ToZMod4 c₁), .inr (zmod2ToZMod6 c₁⁻¹)] := by
    simp only [Monoid.PushoutI.hasAmalgamPinch_cons_cons,
      Monoid.PushoutI.hasAmalgamPinch_singleton, Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.true_eq_false, Sum.elim_inl, Sum.elim_inr, false_or, or_false]
    exact Or.inl ⟨c₁, rfl⟩
  have hvan : j₁ (zmod2ToZMod4 c₁) * j₂ (zmod2ToZMod6 c₁⁻¹) = 1 := by
    change Monoid.PushoutI.of (G := Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)))
        (φ := Bool.rec (motive := fun b ↦ Multiplicative (ZMod 2) →*
          Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) b)
          zmod2ToZMod4 zmod2ToZMod6) false
        ((Bool.rec (motive := fun b ↦ Multiplicative (ZMod 2) →*
          Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) b)
          zmod2ToZMod4 zmod2ToZMod6) false c₁) *
      Monoid.PushoutI.of (G := Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)))
        (φ := Bool.rec (motive := fun b ↦ Multiplicative (ZMod 2) →*
          Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) b)
          zmod2ToZMod4 zmod2ToZMod6) true
        ((Bool.rec (motive := fun b ↦ Multiplicative (ZMod 2) →*
          Bool.rec (Multiplicative (ZMod 4)) (Multiplicative (ZMod 6)) b)
          zmod2ToZMod4 zmod2ToZMod6) true c₁⁻¹) = 1
    rw [Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base, ← map_mul,
      mul_inv_cancel, map_one]
  refine ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 4), Multiplicative (ZMod 6), _,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    zmod2ToZMod4, zmod2ToZMod6, j₁, j₂, hsq, zmod2ToZMod4_injective, zmod2ToZMod6_injective,
    a, b, hnp, hred.1, hred.2.1, hred.2.2,
    zmod2ToZMod4 c₁, zmod2ToZMod6 c₁⁻¹, hpinch, hvan⟩

/-- Non-vacuity and sharpness witness on
`HNNExtension (Multiplicative ℤ) (zpowers (ofAdd 2)) (zpowers (ofAdd 2)) (.refl _)`:
the pinch-free word `t * of (ofAdd 1) * t⁻¹ * of (ofAdd 1)` is nontrivial and lies outside
`of.range`, while the pinched word `t * of (ofAdd 2) * t⁻¹` equals `of (ofAdd 2)`. -/
theorem HNNExtension.zpowersTwo_britton_witness :
    let A : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
    let wFree : HNNExtension.RawWord (Multiplicative ℤ) :=
      ⟨1, [(1, Multiplicative.ofAdd 1), (-1, Multiplicative.ofAdd 1)]⟩
    let wPinch : HNNExtension.RawWord (Multiplicative ℤ) :=
      ⟨1, [(1, Multiplicative.ofAdd 2), (-1, 1)]⟩
    ¬ wFree.HasPinch A A ∧
      wFree.eval (MulEquiv.refl A) ∉ (of : Multiplicative ℤ →*
        HNNExtension (Multiplicative ℤ) A A (MulEquiv.refl A)).range ∧
      (t * of (Multiplicative.ofAdd (1 : ℤ)) * t⁻¹ * of (Multiplicative.ofAdd (1 : ℤ)) :
        HNNExtension (Multiplicative ℤ) A A (MulEquiv.refl A)) ≠ 1 ∧
      wPinch.HasPinch A A ∧
      (t * of (Multiplicative.ofAdd (2 : ℤ)) * t⁻¹ :
        HNNExtension (Multiplicative ℤ) A A (MulEquiv.refl A)) =
        of (Multiplicative.ofAdd (2 : ℤ)) := by
  intro A wFree wPinch
  have h1notA : Multiplicative.ofAdd (1 : ℤ) ∉ A := by
    rintro ⟨k, hk⟩
    have hk' : k * (2 : ℤ) = 1 := by
      simpa only [← ofAdd_zsmul, smul_eq_mul, toAdd_ofAdd] using
        congrArg Multiplicative.toAdd hk
    omega
  have hnp : ¬ wFree.HasPinch A A := by simp [wFree, h1notA]
  have hnotMem : wFree.eval (MulEquiv.refl A) ∉ (of : Multiplicative ℤ →*
      HNNExtension (Multiplicative ℤ) A A (MulEquiv.refl A)).range :=
    RawWord.eval_notMem_of_range_of_not_hasPinch (MulEquiv.refl A) (by simp [wFree]) hnp
  have hevalFree : wFree.eval (MulEquiv.refl A) =
      t * of (Multiplicative.ofAdd (1 : ℤ)) * t⁻¹ * of (Multiplicative.ofAdd (1 : ℤ)) := by
    simp [wFree, mul_assoc]
  have hne1 : (t * of (Multiplicative.ofAdd (1 : ℤ)) * t⁻¹ * of (Multiplicative.ofAdd (1 : ℤ)) :
      HNNExtension (Multiplicative ℤ) A A (MulEquiv.refl A)) ≠ 1 := by
    rw [← hevalFree]
    exact RawWord.eval_ne_one_of_not_hasPinch (MulEquiv.refl A) (by simp [wFree]) hnp
  have hp : wPinch.HasPinch A A := by simp [wPinch, A, Subgroup.mem_zpowers]
  have heq : (t * of (Multiplicative.ofAdd (2 : ℤ)) * t⁻¹ :
      HNNExtension (Multiplicative ℤ) A A (MulEquiv.refl A)) =
      of (Multiplicative.ofAdd (2 : ℤ)) :=
    (equiv_eq_conj (φ := MulEquiv.refl A) ⟨Multiplicative.ofAdd 2,
      Subgroup.mem_zpowers (Multiplicative.ofAdd (2 : ℤ))⟩).symm
  exact ⟨hnp, hnotMem, hne1, hp, heq⟩

end Witnesses
