/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.ArcSpace.GowardSmith
public import PaperLib.AlgebraicGeometry.Singularity.ArcSpace.Polarization

/-!
# Single-Edge Jet Vertex Covers and Coordinate Jet Subschemes

For a squarefree monomial $m_e = \prod_{x \in e} X_x$, minimal prime ideals over
$\mathcal{J}_s(\langle m_e \rangle)$ correspond to minimal vertex covers of the $s$-jet hyperedges
$e_\alpha$ of weight $w_e(\alpha) \le s$, cut out geometrically by coordinate linear subschemes.

This module formalizes single-edge $s$-jet vertex covers, minimal covers, downward thresholds
$u_W(x)$, downward-closed cores $\mathrm{core}_{s, e}(W)$, jet vertex ideals $I_s(W)$, and their
Goward–Smith combinatorial and ideal-containment characterizations, together with affine jet
coordinate linear subschemes $L_s(W)$ and closed-immersion factorization criteria through
$Z_s(\{e\})$ and $J_s(I(\{e\}))$.

All results below are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.IsSingleEdgeJetCover`,
  `PaperLib.AlgebraicGeometry.IsMinimalSingleEdgeJetCover`,
  `PaperLib.AlgebraicGeometry.singleEdgeThreshold`,
  `PaperLib.AlgebraicGeometry.singleEdgeCore`,
  `PaperLib.AlgebraicGeometry.jetVertexIdeal`,
  `PaperLib.AlgebraicGeometry.jetVertexQuotAlgEquiv`: single-edge $s$-jet vertex covers, minimal
  covers, downward thresholds, downward-closed cores, jet vertex ideals, and complementary
  polynomial quotient isomorphism.
- `PaperLib.AlgebraicGeometry.jetVertexSubscheme`,
  `PaperLib.AlgebraicGeometry.jetVertexSubschemeOver`,
  `PaperLib.AlgebraicGeometry.jetVertexSubschemeClosedImmersion`,
  `PaperLib.AlgebraicGeometry.jetVertexSubschemeMapOfSubset`,
  `PaperLib.AlgebraicGeometry.jetVertexSubschemeComplIso`,
  `PaperLib.AlgebraicGeometry.jetVertexToMonomialJet`: affine jet coordinate linear subschemes
  $L_s(W)$, their contravariant closed immersions, and comparison morphisms into $Z_s(\{e\})$.

## Main results

- `PaperLib.AlgebraicGeometry.isSingleEdgeJetCover_iff_sum_threshold`,
  `PaperLib.AlgebraicGeometry.IsSingleEdgeJetCover.card_ge`,
  `PaperLib.AlgebraicGeometry.isMinimalSingleEdgeJetCover_iff_downwardClosed_and_sum`,
  `PaperLib.AlgebraicGeometry.isPrime_jetVertexIdeal`,
  `PaperLib.AlgebraicGeometry.isSingleEdgeJetCover_iff_le_jetVertexIdeal`: Goward–Smith
  threshold-sum and ideal-containment characterizations of single-edge and minimal single-edge
  $s$-jet vertex covers.
- `PaperLib.AlgebraicGeometry.exists_comp_monomialJetSchemeClosedImmersion_iff`,
  `PaperLib.AlgebraicGeometry.exists_comp_jetSchemeClosedImmersion_iff`: closed-immersion
  factorization criteria for $L_s(W)$ through $Z_s(\{e\})$ and $J_s(I(\{e\}))$.

## References

* R. A. Goward and K. E. Smith, *The Jet Scheme of a Monomial Scheme*, Communications in Algebra
  (2006), Section 3, Theorem 3.2, doi:10.1080/00927870500454927.
* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics 260, Springer (2010),
  Ch. 1 & Ch. 9, doi:10.1007/978-0-85729-106-6.

## Tags

jet scheme, arc space, monomial ideal, vertex cover, minimal prime, coordinate linear subscheme
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section SingleEdgeJetCover

open scoped BigOperators

/-- A finite subset $W \subseteq \mathcal{J}_s(V)$ is a single-edge $s$-jet vertex cover of a
finite subset $e \subseteq V$ if for every $\alpha : V \to \{0, \dots, s\}$ with
$w_e(\alpha) \le s$, some $x \in e$ satisfies $(x, \alpha(x)) \in W$. -/
@[expose]
def IsSingleEdgeJetCover {V : Type*} (s : ℕ) (e : Finset V) (W : Finset (JetVar V s)) : Prop :=
  ∀ α : V → Fin (s + 1), jetWeight e α ≤ s → ∃ x ∈ e, (x, α x) ∈ W

/-- Definitional unfolding of `IsSingleEdgeJetCover`. -/
@[grind =]
lemma isSingleEdgeJetCover_iff {V : Type*} (s : ℕ) (e : Finset V) (W : Finset (JetVar V s)) :
    IsSingleEdgeJetCover s e W ↔
      ∀ α : V → Fin (s + 1), jetWeight e α ≤ s → ∃ x ∈ e, (x, α x) ∈ W := Iff.rfl

/-- Equivalent formulation of `IsSingleEdgeJetCover` via nonemptiness of $e_\alpha \cap W$ for all
$\alpha$ of weight $w_e(\alpha) \le s$. -/
lemma isSingleEdgeJetCover_iff_inter_nonempty {V : Type*} [DecidableEq V] (s : ℕ) (e : Finset V)
    (W : Finset (JetVar V s)) :
    IsSingleEdgeJetCover s e W ↔
      ∀ α : V → Fin (s + 1), jetWeight e α ≤ s → (jetIndexedFinset e α ∩ W).Nonempty := by
  rw [isSingleEdgeJetCover_iff]
  refine forall₂_congr fun α _ ↦ ?_
  simp only [Finset.Nonempty, Finset.mem_inter, mem_jetIndexedFinset]
  exact ⟨fun ⟨x, hx, hxW⟩ ↦ ⟨(x, α x), ⟨hx, rfl⟩, hxW⟩,
    fun ⟨⟨x, _⟩, ⟨hx, hi⟩, hxW⟩ ↦ ⟨x, hx, hi ▸ hxW⟩⟩

/-- The empty subset of $\mathcal{J}_s(V)$ never covers any finite subset $e \subseteq V$. -/
lemma not_isSingleEdgeJetCover_empty {V : Type*} (s : ℕ) (e : Finset V) :
    ¬ IsSingleEdgeJetCover s e ∅ := by
  rw [isSingleEdgeJetCover_iff]
  intro h
  obtain ⟨x, _, hx⟩ := h 0 (by simp)
  exact Finset.notMem_empty _ hx

/-- A single-edge $s$-jet vertex cover $W$ of $e$ is minimal if no proper subset $W' \subsetneq W$
covers $e$. -/
@[expose]
def IsMinimalSingleEdgeJetCover {V : Type*} (s : ℕ) (e : Finset V)
    (W : Finset (JetVar V s)) : Prop :=
  IsSingleEdgeJetCover s e W ∧ ∀ W' ⊆ W, IsSingleEdgeJetCover s e W' → W' = W

/-- Definitional unfolding of `IsMinimalSingleEdgeJetCover`. -/
@[grind =]
lemma isMinimalSingleEdgeJetCover_iff {V : Type*} (s : ℕ) (e : Finset V)
    (W : Finset (JetVar V s)) :
    IsMinimalSingleEdgeJetCover s e W ↔
      IsSingleEdgeJetCover s e W ∧ ∀ W' ⊆ W, IsSingleEdgeJetCover s e W' → W' = W := Iff.rfl

/-- Every minimal single-edge $s$-jet vertex cover is a single-edge $s$-jet vertex cover. -/
lemma IsMinimalSingleEdgeJetCover.isSingleEdgeJetCover {V : Type*} {s : ℕ} {e : Finset V}
    {W : Finset (JetVar V s)} (h : IsMinimalSingleEdgeJetCover s e W) :
    IsSingleEdgeJetCover s e W := h.1

/-- The single-edge jet threshold $u_W(x) = \max\{m \le s + 1 \mid \forall j \le s,\, j < m
\implies (x, j) \in W\}$ of $W \subseteq \mathcal{J}_s(V)$ at $x \in V$. -/
@[expose]
noncomputable def singleEdgeThreshold {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) (x : V) : ℕ :=
  let _ := Classical.decEq V
  ((Finset.range (s + 2)).filter fun m ↦ ∀ j : Fin (s + 1), (j : ℕ) < m → (x, j) ∈ W).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩⟩

/-- Definitional unfolding of `singleEdgeThreshold` via `Finset.max'`. -/
lemma singleEdgeThreshold_def {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) (x : V) :
    singleEdgeThreshold W x =
      (let _ := Classical.decEq V
      ((Finset.range (s + 2)).filter fun m ↦ ∀ j : Fin (s + 1), (j : ℕ) < m → (x, j) ∈ W).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
          fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩⟩) := rfl

/-- Every single-edge jet threshold $u_W(x)$ is bounded above by $s + 1$. -/
lemma singleEdgeThreshold_le_succ {V : Type*} {s : ℕ} (W : Finset (JetVar V s)) (x : V) :
    singleEdgeThreshold W x ≤ s + 1 := by
  let _ := Classical.decEq V
  have hmem := Finset.max'_mem
    ((Finset.range (s + 2)).filter fun m ↦ ∀ j : Fin (s + 1), (j : ℕ) < m → (x, j) ∈ W)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

/-- For every $j \in \{0, \dots, s\}$ with $j < u_W(x)$, the jet variable $(x, j)$ lies in $W$. -/
lemma mem_of_lt_singleEdgeThreshold {V : Type*} {s : ℕ} {W : Finset (JetVar V s)} {x : V}
    {j : Fin (s + 1)} (hj : (j : ℕ) < singleEdgeThreshold W x) : (x, j) ∈ W := by
  let _ := Classical.decEq V
  have hmem := Finset.max'_mem
    ((Finset.range (s + 2)).filter fun m ↦ ∀ j : Fin (s + 1), (j : ℕ) < m → (x, j) ∈ W)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩⟩
  exact (Finset.mem_filter.mp hmem).2 j hj

/-- Any $m \le s + 1$ such that $(x, j) \in W$ for all $j < m$ satisfies $m \le u_W(x)$. -/
lemma le_singleEdgeThreshold_of_forall_lt {V : Type*} {s : ℕ} {W : Finset (JetVar V s)} {x : V}
    {m : ℕ} (hm : m ≤ s + 1) (h : ∀ j : Fin (s + 1), (j : ℕ) < m → (x, j) ∈ W) :
    m ≤ singleEdgeThreshold W x := by
  let _ := Classical.decEq V
  exact Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), h⟩)

/-- The empty jet subset has single-edge threshold $0$ at every vertex $x \in V$. -/
@[simp]
lemma singleEdgeThreshold_empty {V : Type*} {s : ℕ} (x : V) :
    singleEdgeThreshold (∅ : Finset (JetVar V s)) x = 0 := by
  refine Nat.eq_zero_of_le_zero (le_of_not_gt fun hpos ↦ ?_)
  exact Finset.notMem_empty _ (mem_of_lt_singleEdgeThreshold (j := 0) hpos)

/-- Monotonicity of $W \mapsto u_W(x)$ under inclusion of finite jet subsets. -/
lemma singleEdgeThreshold_mono {V : Type*} {s : ℕ} {W₁ W₂ : Finset (JetVar V s)} (h : W₁ ⊆ W₂)
    (x : V) : singleEdgeThreshold W₁ x ≤ singleEdgeThreshold W₂ x :=
  le_singleEdgeThreshold_of_forall_lt (singleEdgeThreshold_le_succ W₁ x)
    fun _ hj ↦ h (mem_of_lt_singleEdgeThreshold hj)

/-- For a full jet lift $\mathcal{J}_s(U)$, $u_{\mathcal{J}_s(U)}(x)$ equals $s + 1$ if $x \in U$
and $0$ otherwise. -/
lemma singleEdgeThreshold_jetFinset {V : Type*} [DecidableEq V] (s : ℕ) (U : Finset V) (x : V) :
    singleEdgeThreshold (jetFinset s U) x = if x ∈ U then s + 1 else 0 := by
  split_ifs with hx
  · exact le_antisymm (singleEdgeThreshold_le_succ _ _)
      (le_singleEdgeThreshold_of_forall_lt le_rfl fun j _ ↦ (mem_jetFinset s U (x, j)).mpr hx)
  · refine Nat.eq_zero_of_le_zero (le_of_not_gt fun hpos ↦ hx ?_)
    exact (mem_jetFinset s U (x, 0)).mp (mem_of_lt_singleEdgeThreshold (j := 0) hpos)

/-- Whenever $u_W(x) < s + 1$, the boundary jet variable $(x, u_W(x))$ does not belong to $W$. -/
lemma notMem_of_singleEdgeThreshold_lt {V : Type*} {s : ℕ} {W : Finset (JetVar V s)} {x : V}
    (h : singleEdgeThreshold W x < s + 1) : (x, ⟨singleEdgeThreshold W x, h⟩) ∉ W := by
  intro hmem
  have hle : singleEdgeThreshold W x + 1 ≤ singleEdgeThreshold W x :=
    le_singleEdgeThreshold_of_forall_lt (Nat.succ_le_of_lt h) fun j hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact mem_of_lt_singleEdgeThreshold hlt
      · have hj' : j = ⟨singleEdgeThreshold W x, h⟩ := Fin.ext heq
        rwa [hj']
  omega

/-- The downward-closed core $\mathrm{core}_{s, e}(W) = \{(x, j) \in \mathcal{J}_s(e) \mid
j < u_W(x)\}$ of $W$ over $e$. -/
@[expose]
noncomputable def singleEdgeCore {V : Type*} (s : ℕ) (e : Finset V) (W : Finset (JetVar V s)) :
    Finset (JetVar V s) :=
  (jetFinset s e).filter fun p ↦ (p.2 : ℕ) < singleEdgeThreshold W p.1

/-- Definitional unfolding of `singleEdgeCore` as a filtered subset of `jetFinset`. -/
lemma singleEdgeCore_def {V : Type*} (s : ℕ) (e : Finset V) (W : Finset (JetVar V s)) :
    singleEdgeCore s e W =
      (jetFinset s e).filter fun p ↦ (p.2 : ℕ) < singleEdgeThreshold W p.1 := rfl

/-- A jet variable $(x, j)$ lies in $\mathrm{core}_{s, e}(W)$ iff $x \in e$ and $j < u_W(x)$. -/
@[simp, grind =]
lemma mem_singleEdgeCore {V : Type*} {s : ℕ} {e : Finset V} {W : Finset (JetVar V s)}
    {p : JetVar V s} :
    p ∈ singleEdgeCore s e W ↔ p.1 ∈ e ∧ (p.2 : ℕ) < singleEdgeThreshold W p.1 := by
  simp [singleEdgeCore]

/-- Every downward-closed core $\mathrm{core}_{s, e}(W)$ is downward jet-closed. -/
lemma isJetDownwardClosed_singleEdgeCore {V : Type*} (s : ℕ) (e : Finset V)
    (W : Finset (JetVar V s)) : IsJetDownwardClosed (singleEdgeCore s e W) :=
  fun _ _ _ hi hji ↦ mem_singleEdgeCore.mpr
    ⟨(mem_singleEdgeCore.mp hi).1,
      Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hji) (mem_singleEdgeCore.mp hi).2⟩

/-- The downward-closed core over the empty edge $\emptyset$ is empty. -/
@[simp]
lemma singleEdgeCore_empty_left {V : Type*} (s : ℕ) (W : Finset (JetVar V s)) :
    singleEdgeCore s (∅ : Finset V) W = ∅ := by simp [singleEdgeCore]

/-- The downward-closed core of the empty jet subset $\emptyset$ is empty. -/
@[simp]
lemma singleEdgeCore_empty_right {V : Type*} (s : ℕ) (e : Finset V) :
    singleEdgeCore s e (∅ : Finset (JetVar V s)) = ∅ := by ext p; simp

/-- Every downward-closed core $\mathrm{core}_{s, e}(W)$ is contained in $W$. -/
lemma singleEdgeCore_subset_left {V : Type*} (s : ℕ) (e : Finset V) (W : Finset (JetVar V s)) :
    singleEdgeCore s e W ⊆ W :=
  fun ⟨_, _⟩ hp ↦ mem_of_lt_singleEdgeThreshold (mem_singleEdgeCore.mp hp).2

/-- Every downward-closed core $\mathrm{core}_{s, e}(W)$ is contained in $\mathcal{J}_s(e)$. -/
lemma singleEdgeCore_subset_jetFinset {V : Type*} (s : ℕ) (e : Finset V)
    (W : Finset (JetVar V s)) : singleEdgeCore s e W ⊆ jetFinset s e :=
  Finset.filter_subset _ _

/-- Every downward-closed core $\mathrm{core}_{s, e}(W)$ is contained in
$W \cap \mathcal{J}_s(e)$. -/
lemma singleEdgeCore_subset_inter {V : Type*} [DecidableEq V] (s : ℕ) (e : Finset V)
    (W : Finset (JetVar V s)) : singleEdgeCore s e W ⊆ W ∩ jetFinset s e :=
  Finset.subset_inter (singleEdgeCore_subset_left s e W) (singleEdgeCore_subset_jetFinset s e W)

/-- Taking $\mathrm{core}_{s, e}(W)$ preserves single-edge thresholds at all vertices $x \in e$. -/
lemma singleEdgeThreshold_singleEdgeCore_of_mem {V : Type*} {s : ℕ} {e : Finset V}
    (W : Finset (JetVar V s)) {x : V} (hx : x ∈ e) :
    singleEdgeThreshold (singleEdgeCore s e W) x = singleEdgeThreshold W x :=
  le_antisymm (singleEdgeThreshold_mono (singleEdgeCore_subset_left s e W) x)
    (le_singleEdgeThreshold_of_forall_lt (singleEdgeThreshold_le_succ W x)
      fun _ hj ↦ mem_singleEdgeCore.mpr ⟨hx, hj⟩)

/-- The cardinality of $\mathrm{core}_{s, e}(W)$ equals $\sum_{x \in e} u_W(x)$. -/
@[simp]
lemma card_singleEdgeCore {V : Type*} (s : ℕ) (e : Finset V) (W : Finset (JetVar V s)) :
    (singleEdgeCore s e W).card = ∑ x ∈ e, singleEdgeThreshold W x := by
  classical
  induction e using Finset.induction_on with
  | empty => simp
  | insert x e hx ih =>
    have hsplit : singleEdgeCore s (insert x e) W =
        (Finset.univ.filter fun j : Fin (s + 1) ↦ (j : ℕ) < singleEdgeThreshold W x).map
          ⟨fun j ↦ (x, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ ∪ singleEdgeCore s e W := by
      ext ⟨y, j⟩
      simp only [mem_singleEdgeCore, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | hye, hj⟩
        · exact Or.inl ⟨j, hj, rfl⟩
        · exact Or.inr ⟨hye, hj⟩
      · rintro (⟨i, hi, hEq⟩ | ⟨hye, hj⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
          exact ⟨Or.inl rfl, hi⟩
        · exact ⟨Or.inr hye, hj⟩
    have hdisj : Disjoint
        ((Finset.univ.filter fun j : Fin (s + 1) ↦ (j : ℕ) < singleEdgeThreshold W x).map
          ⟨fun j ↦ (x, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) (singleEdgeCore s e W) := by
      rw [Finset.disjoint_left]
      rintro ⟨y, j⟩ hm hc
      simp only [Finset.mem_map] at hm
      obtain ⟨_, _, hEq⟩ := hm
      obtain ⟨rfl, _⟩ := Prod.ext_iff.mp hEq
      exact hx (mem_singleEdgeCore.mp hc).1
    have hcard_x :
        (Finset.univ.filter fun j : Fin (s + 1) ↦ (j : ℕ) < singleEdgeThreshold W x).card =
          singleEdgeThreshold W x := by
      trans (Finset.range (singleEdgeThreshold W x)).card
      · refine Finset.card_bij (fun j _ ↦ (j : ℕ))
          (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
        have hmu : m < singleEdgeThreshold W x := Finset.mem_range.mp hm
        exact ⟨⟨m, Nat.lt_of_lt_of_le hmu (singleEdgeThreshold_le_succ W x)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu⟩, rfl⟩
      · exact Finset.card_range _
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, hcard_x, ih,
      Finset.sum_insert hx]

/-- Goward–Smith threshold-sum criterion: $W$ covers $e$ if and only if
$\sum_{x \in e} u_W(x) \ge s + 1$. -/
theorem isSingleEdgeJetCover_iff_sum_threshold {V : Type*} (s : ℕ) (e : Finset V)
    (W : Finset (JetVar V s)) :
    IsSingleEdgeJetCover s e W ↔ s + 1 ≤ ∑ x ∈ e, singleEdgeThreshold W x := by
  rw [isSingleEdgeJetCover_iff]
  constructor
  · intro hcov
    by_contra! hlt
    have hsum_le : ∑ x ∈ e, singleEdgeThreshold W x ≤ s := Nat.lt_succ_iff.mp hlt
    have hu_le : ∀ x ∈ e, singleEdgeThreshold W x ≤ s := fun x hx ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx).trans hsum_le
    let α : V → Fin (s + 1) := fun x ↦
      ⟨min (singleEdgeThreshold W x) s, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hw : jetWeight e α ≤ s := by
      rw [jetWeight_def]
      refine (Finset.sum_le_sum fun x _ ↦ Nat.min_le_left (singleEdgeThreshold W x) s).trans hsum_le
    obtain ⟨x, hx, hxW⟩ := hcov α hw
    have hmin_eq : min (singleEdgeThreshold W x) s = singleEdgeThreshold W x :=
      Nat.min_eq_left (hu_le x hx)
    have hlt_u : singleEdgeThreshold W x < s + 1 := Nat.lt_succ_of_le (hu_le x hx)
    have hfin_eq : α x = ⟨singleEdgeThreshold W x, hlt_u⟩ := Fin.ext hmin_eq
    rw [hfin_eq] at hxW
    exact notMem_of_singleEdgeThreshold_lt hlt_u hxW
  · intro hsum α hw
    by_contra! hnot
    have hge : ∀ x ∈ e, singleEdgeThreshold W x ≤ (α x : ℕ) := fun x hx ↦
      le_of_not_gt fun hlt ↦ hnot x hx (mem_of_lt_singleEdgeThreshold hlt)
    have hle_w : ∑ x ∈ e, singleEdgeThreshold W x ≤ jetWeight e α := by
      rw [jetWeight_def]
      exact Finset.sum_le_sum hge
    omega

/-- A subset $W$ covers $e$ if and only if its downward-closed core $\mathrm{core}_{s, e}(W)$
covers $e$. -/
theorem isSingleEdgeJetCover_singleEdgeCore_iff {V : Type*} (s : ℕ) (e : Finset V)
    (W : Finset (JetVar V s)) :
    IsSingleEdgeJetCover s e (singleEdgeCore s e W) ↔ IsSingleEdgeJetCover s e W := by
  rw [isSingleEdgeJetCover_iff_sum_threshold, isSingleEdgeJetCover_iff_sum_threshold,
    Finset.sum_congr rfl fun x hx ↦ singleEdgeThreshold_singleEdgeCore_of_mem W hx]

/-- Every single-edge $s$-jet vertex cover $W$ of $e$ has cardinality at least $s + 1$. -/
theorem IsSingleEdgeJetCover.card_ge {V : Type*} {s : ℕ} {e : Finset V}
    {W : Finset (JetVar V s)} (hW : IsSingleEdgeJetCover s e W) : s + 1 ≤ W.card := by
  have h1 := (isSingleEdgeJetCover_iff_sum_threshold s e W).mp hW
  rw [← card_singleEdgeCore s e W] at h1
  exact h1.trans (Finset.card_le_card (singleEdgeCore_subset_left s e W))

/-- When $\sum_{x \in e} u_W(x) > s + 1$, removing $(x_0, i_0)$ with $x_0 \in e$ and
$u_W(x_0) \le i_0 + 1$ preserves the covering property. -/
theorem IsSingleEdgeJetCover.erase_of_lt_sum_threshold {V : Type*} [DecidableEq V] {s : ℕ}
    {e : Finset V} {W : Finset (JetVar V s)} (hsum : s + 1 < ∑ x ∈ e, singleEdgeThreshold W x)
    {x₀ : V} (hx₀ : x₀ ∈ e) {i₀ : Fin (s + 1)}
    (hi₀ : singleEdgeThreshold W x₀ ≤ (i₀ : ℕ) + 1) :
    IsSingleEdgeJetCover s e (W.erase (x₀, i₀)) := by
  rw [isSingleEdgeJetCover_iff_sum_threshold]
  have hsame : ∑ x ∈ e.erase x₀, singleEdgeThreshold (W.erase (x₀, i₀)) x =
      ∑ x ∈ e.erase x₀, singleEdgeThreshold W x :=
    Finset.sum_congr rfl fun x hx ↦
      le_antisymm (singleEdgeThreshold_mono (Finset.erase_subset _ _) x)
        (le_singleEdgeThreshold_of_forall_lt (singleEdgeThreshold_le_succ W x) fun j hj ↦
          Finset.mem_erase.mpr ⟨fun hEq ↦ Finset.ne_of_mem_erase hx (Prod.ext_iff.mp hEq).1,
            mem_of_lt_singleEdgeThreshold hj⟩)
  have hx₀_ge : singleEdgeThreshold W x₀ - 1 ≤ singleEdgeThreshold (W.erase (x₀, i₀)) x₀ := by
    refine le_singleEdgeThreshold_of_forall_lt
      (Nat.sub_le_of_le_add ((singleEdgeThreshold_le_succ W x₀).trans (Nat.le_add_right _ 1)))
      fun j hj ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, mem_of_lt_singleEdgeThreshold (by omega)⟩
    have hj_eq : j = i₀ := (Prod.ext_iff.mp hEq).2
    subst hj_eq
    omega
  rw [← Finset.add_sum_erase _ _ hx₀] at hsum ⊢
  rw [hsame]
  omega

/-- For any downward jet-closed subset $W \subseteq \mathcal{J}_s(V)$, $u_W(x) = \nu_s(W)(x)$ for
every $x \in V$. -/
theorem IsJetDownwardClosed.singleEdgeThreshold_eq_fiberCardExp {V : Type*} {s : ℕ}
    {W : Finset (JetVar V s)} (hW : IsJetDownwardClosed W) (x : V) :
    singleEdgeThreshold W x = fiberCardExp W x := by
  have hpol : polarizeFinset s (fiberCardExp W) = W :=
    (polarizeFinset_fiberCardExp_iff W).mpr hW
  have hbound : fiberCardExp W x ≤ s + 1 := isExpBounded_fiberCardExp W x
  refine le_antisymm ?_
    (le_singleEdgeThreshold_of_forall_lt hbound fun j hj ↦ hpol ▸ mem_polarizeFinset.mpr hj)
  by_contra! hlt
  have hu_lt : fiberCardExp W x < s + 1 := Nat.lt_of_lt_of_le hlt (singleEdgeThreshold_le_succ W x)
  have hmem : (x, ⟨fiberCardExp W x, hu_lt⟩) ∈ polarizeFinset s (fiberCardExp W) := by
    rw [hpol]
    exact mem_of_lt_singleEdgeThreshold hlt
  rw [mem_polarizeFinset] at hmem
  exact lt_irrefl _ hmem

/-- If $W \subseteq \mathcal{J}_s(e)$ is downward jet-closed, then $\mathrm{core}_{s, e}(W) = W$. -/
theorem IsJetDownwardClosed.singleEdgeCore_eq_self {V : Type*} {s : ℕ} {e : Finset V}
    {W : Finset (JetVar V s)} (hW : IsJetDownwardClosed W) (hsub : W ⊆ jetFinset s e) :
    singleEdgeCore s e W = W := by
  have hpol : polarizeFinset s (fiberCardExp W) = W :=
    (polarizeFinset_fiberCardExp_iff W).mpr hW
  ext ⟨x, j⟩
  rw [mem_singleEdgeCore, hW.singleEdgeThreshold_eq_fiberCardExp x, ← mem_polarizeFinset, hpol]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_jetFinset s e (x, j)).mp (hsub h), h⟩⟩

/-- Goward–Smith characterization of minimal single-edge $s$-jet vertex covers: $W$ is a minimal
cover of $e$ iff $W \subseteq \mathcal{J}_s(e)$, $W$ is downward jet-closed, and
$\sum_{x \in e} u_W(x) = s + 1$. -/
theorem isMinimalSingleEdgeJetCover_iff_downwardClosed_and_sum {V : Type*} (s : ℕ) (e : Finset V)
    (W : Finset (JetVar V s)) :
    IsMinimalSingleEdgeJetCover s e W ↔
      W ⊆ jetFinset s e ∧ IsJetDownwardClosed W ∧ ∑ x ∈ e, singleEdgeThreshold W x = s + 1 := by
  classical
  constructor
  · rintro ⟨hcov, hmin⟩
    have hcore_eq : singleEdgeCore s e W = W :=
      hmin (singleEdgeCore s e W) (singleEdgeCore_subset_left s e W)
        ((isSingleEdgeJetCover_singleEdgeCore_iff s e W).mpr hcov)
    have hsub : W ⊆ jetFinset s e := hcore_eq ▸ singleEdgeCore_subset_jetFinset s e W
    have hdown : IsJetDownwardClosed W := hcore_eq ▸ isJetDownwardClosed_singleEdgeCore s e W
    have hge : s + 1 ≤ ∑ x ∈ e, singleEdgeThreshold W x :=
      (isSingleEdgeJetCover_iff_sum_threshold s e W).mp hcov
    refine ⟨hsub, hdown, le_antisymm ?_ hge⟩
    by_contra! hgt
    have hex : ∃ x₀ ∈ e, 0 < singleEdgeThreshold W x₀ := by
      by_contra! hall0
      have hzero : ∑ x ∈ e, singleEdgeThreshold W x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ Nat.eq_zero_of_le_zero (hall0 x hx)
      omega
    obtain ⟨x₀, hx₀, hpos⟩ := hex
    have hu_le : singleEdgeThreshold W x₀ ≤ s + 1 := singleEdgeThreshold_le_succ W x₀
    let i₀ : Fin (s + 1) := ⟨singleEdgeThreshold W x₀ - 1, by omega⟩
    have hi₀_mem : (x₀, i₀) ∈ W := mem_of_lt_singleEdgeThreshold (by dsimp [i₀]; omega)
    have herase_cov : IsSingleEdgeJetCover s e (W.erase (x₀, i₀)) :=
      IsSingleEdgeJetCover.erase_of_lt_sum_threshold hgt hx₀ (by dsimp [i₀]; omega)
    have heq := hmin (W.erase (x₀, i₀)) (Finset.erase_subset _ _) herase_cov
    have hnot : (x₀, i₀) ∉ W.erase (x₀, i₀) := Finset.notMem_erase _ _
    rw [heq] at hnot
    exact hnot hi₀_mem
  · rintro ⟨hsub, hdown, hsum⟩
    have hcov : IsSingleEdgeJetCover s e W :=
      (isSingleEdgeJetCover_iff_sum_threshold s e W).mpr hsum.ge
    refine ⟨hcov, fun W' hW' hcov' ↦ ?_⟩
    have hcard_W : W.card = s + 1 := by
      rw [← hdown.singleEdgeCore_eq_self hsub, card_singleEdgeCore, hsum]
    exact Finset.eq_of_subset_of_card_le hW' (hcard_W ▸ hcov'.card_ge)

/-- For every $x \in e$, the full vertex fiber $\mathcal{J}_s(\{x\})$ is a minimal single-edge
$s$-jet vertex cover of $e$. -/
theorem isMinimalSingleEdgeJetCover_jetFinset_singleton {V : Type*} (s : ℕ) {e : Finset V}
    {x : V} (hx : x ∈ e) :
    IsMinimalSingleEdgeJetCover s e (jetFinset s {x}) := by
  classical
  rw [isMinimalSingleEdgeJetCover_iff_downwardClosed_and_sum]
  refine ⟨jetFinset_mono s (Finset.singleton_subset_iff.mpr hx),
    isJetDownwardClosed_jetFinset s {x}, ?_⟩
  rw [← Finset.add_sum_erase _ _ hx, singleEdgeThreshold_jetFinset]
  have hzero : ∑ y ∈ e.erase x, singleEdgeThreshold (jetFinset s {x}) y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      rw [singleEdgeThreshold_jetFinset]
      simp [Finset.ne_of_mem_erase hy]
  simp [hzero]

/-- For every $x \in e$, the full vertex fiber $\mathcal{J}_s(\{x\})$ covers $e$. -/
lemma isSingleEdgeJetCover_jetFinset_singleton {V : Type*} (s : ℕ) {e : Finset V} {x : V}
    (hx : x ∈ e) : IsSingleEdgeJetCover s e (jetFinset s {x}) :=
  (isMinimalSingleEdgeJetCover_jetFinset_singleton s hx).isSingleEdgeJetCover

/-- Over any nontrivial vertex type $V$ and order $s \ge 1$, there exists a $2$-element edge $e$
admitting a minimal cover, a non-minimal cover, and a nonempty subset failing to cover $e$ (and at
arbitrary $s$, a nonempty subset failing to cover a singleton edge). -/
theorem exists_minimal_and_nonminimal_and_noncover_pair {V : Type*} [Nontrivial V] (s : ℕ) :
    (∃ (e : Finset V) (W_min W_nonmin : Finset (JetVar V s)),
      e.card = 2 ∧ IsMinimalSingleEdgeJetCover s e W_min ∧
      IsSingleEdgeJetCover s e W_nonmin ∧ ¬ IsMinimalSingleEdgeJetCover s e W_nonmin) ∧
    (∃ (e : Finset V) (W_fail : Finset (JetVar V (s + 1))),
      e.card = 2 ∧ W_fail.Nonempty ∧ ¬ IsSingleEdgeJetCover (s + 1) e W_fail) ∧
    (∃ (e : Finset V) (W_fail₀ : Finset (JetVar V s)),
      e.Nonempty ∧ W_fail₀.Nonempty ∧ ¬ IsSingleEdgeJetCover s e W_fail₀) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  refine ⟨⟨{x, y}, jetFinset s {x}, jetFinset s {x, y}, Finset.card_pair hxy,
    isMinimalSingleEdgeJetCover_jetFinset_singleton s (by simp), ?_⟩,
    ⟨{x, y}, {(x, 0)}, Finset.card_pair hxy, ⟨(x, 0), by simp⟩, ?_⟩,
    ⟨{x}, {(y, 0)}, ⟨x, by simp⟩, ⟨(y, 0), by simp⟩, ?_⟩⟩
  · have hsum : ∑ z ∈ ({x, y} : Finset V), singleEdgeThreshold (jetFinset s {x, y}) z =
        2 * (s + 1) := by
      rw [Finset.sum_pair hxy, singleEdgeThreshold_jetFinset, singleEdgeThreshold_jetFinset]
      simp; omega
    refine ⟨(isSingleEdgeJetCover_iff_sum_threshold s _ _).mpr (by omega), ?_⟩
    rw [isMinimalSingleEdgeJetCover_iff_downwardClosed_and_sum, hsum]
    rintro ⟨_, _, hEq⟩
    omega
  · rw [isSingleEdgeJetCover_iff]
    intro hcov
    let α : V → Fin (s + 2) := fun v ↦
      if v = x then ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ s)⟩ else 0
    have hw : jetWeight ({x, y} : Finset V) α ≤ s + 1 := by
      rw [jetWeight_def, Finset.sum_pair hxy]
      simp [α, hxy.symm]
    obtain ⟨z, hz, hzW⟩ := hcov α hw
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · simp [α] at hzW
    · obtain rfl := Finset.mem_singleton.mp hzy
      exact hxy (Prod.ext_iff.mp (Finset.mem_singleton.mp hzW)).1.symm
  · rw [isSingleEdgeJetCover_iff]
    intro hcov
    obtain ⟨z, hz, hzW⟩ := hcov 0 (by simp)
    obtain rfl := Finset.mem_singleton.mp hz
    exact hxy (Prod.ext_iff.mp (Finset.mem_singleton.mp hzW)).1

/-- The jet vertex ideal $I_s(W) = \langle X_p \mid p \in W \rangle \subseteq
\Bbbk[\mathcal{J}_s(V)]$. -/
@[expose]
noncomputable def jetVertexIdeal (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (W : Finset (JetVar V s)) : Ideal (MvPolynomial (JetVar V s) k) :=
  coordIdeal k W

/-- Definitional unfolding of `jetVertexIdeal` via `coordIdeal`. -/
lemma jetVertexIdeal_def (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    (W : Finset (JetVar V s)) : jetVertexIdeal k s W = coordIdeal k W := rfl

/-- Every jet variable $X_p$ with $p \in W$ belongs to `jetVertexIdeal`. -/
lemma X_mem_jetVertexIdeal {k : Type*} [CommSemiring k] {V : Type*} {s : ℕ}
    {W : Finset (JetVar V s)} {p : JetVar V s} (hp : p ∈ W) :
    MvPolynomial.X p ∈ jetVertexIdeal k s W :=
  X_mem_coordIdeal hp

/-- The jet vertex ideal of the empty subset $\emptyset$ is the zero ideal $\bot$. -/
@[simp]
lemma jetVertexIdeal_empty (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ) :
    jetVertexIdeal k s (∅ : Finset (JetVar V s)) = ⊥ :=
  coordIdeal_empty k

/-- Monotonicity of $W \mapsto I_s(W)$ under inclusion of finite jet subsets. -/
lemma jetVertexIdeal_mono (k : Type*) [CommSemiring k] {V : Type*} (s : ℕ)
    {W₁ W₂ : Finset (JetVar V s)} (h : W₁ ⊆ W₂) :
    jetVertexIdeal k s W₁ ≤ jetVertexIdeal k s W₂ :=
  coordIdeal_mono k h

/-- Additivity of $W \mapsto I_s(W)$ across unions:
$I_s(W_1 \cup W_2) = I_s(W_1) \sqcup I_s(W_2)$. -/
lemma jetVertexIdeal_union (k : Type*) [CommSemiring k] {V : Type*} [DecidableEq V] (s : ℕ)
    (W₁ W₂ : Finset (JetVar V s)) :
    jetVertexIdeal k s (W₁ ∪ W₂) = jetVertexIdeal k s W₁ ⊔ jetVertexIdeal k s W₂ :=
  coordIdeal_union k W₁ W₂

/-- Canonical $\Bbbk$-algebra isomorphism $\Bbbk[\mathcal{J}_s(V)] / I_s(W) \simeqₐ[\Bbbk]
\Bbbk[\{p \in \mathcal{J}_s(V) \mid p \notin W\}]$. -/
@[expose]
noncomputable def jetVertexQuotAlgEquiv (k : Type*) [CommRing k] {V : Type*} (s : ℕ)
    (W : Finset (JetVar V s)) :
    (MvPolynomial (JetVar V s) k ⧸ jetVertexIdeal k s W) ≃ₐ[k]
      MvPolynomial { p : JetVar V s // p ∉ W } k :=
  coordQuotAlgEquiv k W

/-- Definitional unfolding of `jetVertexQuotAlgEquiv` via `coordQuotAlgEquiv`. -/
lemma jetVertexQuotAlgEquiv_def (k : Type*) [CommRing k] {V : Type*} (s : ℕ)
    (W : Finset (JetVar V s)) :
    jetVertexQuotAlgEquiv k s W = coordQuotAlgEquiv k W := rfl

/-- Over an integral domain $\Bbbk$, `jetVertexIdeal` is a prime ideal of
$\Bbbk[\mathcal{J}_s(V)]$. -/
theorem isPrime_jetVertexIdeal {k : Type*} [CommRing k] [IsDomain k] {V : Type*} (s : ℕ)
    (W : Finset (JetVar V s)) : (jetVertexIdeal k s W).IsPrime :=
  isPrime_coordIdeal W

attribute [instance] isPrime_jetVertexIdeal

/-- Over any commutative semiring $\Bbbk$, if $W$ covers $e$, then $K_s(\{e\}) \subseteq I_s(W)$. -/
theorem jetSqfreeMonomialIdeal_singleton_le_of_cover {k : Type*} [CommSemiring k] {V : Type*}
    {s : ℕ} {e : Finset V} {W : Finset (JetVar V s)} (hW : IsSingleEdgeJetCover s e W) :
    jetSqfreeMonomialIdeal k s {e} ≤ jetVertexIdeal k s W := by
  rw [jetSqfreeMonomialIdeal_singleton, Ideal.span_le]
  rintro _ ⟨α, hw, rfl⟩
  obtain ⟨x, hx, hxW⟩ := hW α hw
  have hdvd : MvPolynomial.X (x, α x) ∣ jetIndexedMonomial k e α := by
    rw [jetIndexedMonomial_def]
    exact Finset.dvd_prod_of_mem _ hx
  exact Ideal.mem_of_dvd _ hdvd (X_mem_jetVertexIdeal hxW)

/-- Over a nontrivial commutative semiring $\Bbbk$, if $(y, \alpha(y)) \notin W$ for every
$y \in e$, then $m_{e, \alpha} \notin I_s(W)$. -/
theorem jetIndexedMonomial_notMem_jetVertexIdeal {k : Type*} [CommSemiring k] [Nontrivial k]
    {V : Type*} {s : ℕ} {e : Finset V} {α : V → Fin (s + 1)} {W : Finset (JetVar V s)}
    (hdisj : ∀ y ∈ e, (y, α y) ∉ W) :
    jetIndexedMonomial k e α ∉ jetVertexIdeal k s W := by
  rw [← sqfreeMonomial_jetIndexedFinset, jetVertexIdeal_def]
  refine sqfreeMonomial_notMem_coordIdeal fun ⟨y, i⟩ hp ↦ ?_
  have hp' := (mem_jetIndexedFinset e α (y, i)).mp hp
  dsimp only at hp'
  exact hp'.2 ▸ hdisj y hp'.1

/-- Over a nontrivial commutative semiring $\Bbbk$, $W$ covers $e$ if and only if
$K_s(\{e\}) \subseteq I_s(W)$. -/
theorem isSingleEdgeJetCover_iff_le_jetVertexIdeal (k : Type*) [CommSemiring k] [Nontrivial k]
    {V : Type*} (s : ℕ) (e : Finset V) (W : Finset (JetVar V s)) :
    IsSingleEdgeJetCover s e W ↔ jetSqfreeMonomialIdeal k s {e} ≤ jetVertexIdeal k s W := by
  refine ⟨jetSqfreeMonomialIdeal_singleton_le_of_cover, fun hle α hw ↦ ?_⟩
  by_contra! hdisj
  exact jetIndexedMonomial_notMem_jetVertexIdeal (k := k) hdisj
    (hle (jetIndexedMonomial_mem_jetSqfreeMonomialIdeal (Set.mem_singleton e) hw))

end SingleEdgeJetCover

section JetVertexSubscheme

open CategoryTheory

universe u

/-- The affine jet coordinate linear subscheme
$L_s(W) = \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)] / I_s(W))$. -/
@[expose]
noncomputable def jetVertexSubscheme (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (W : Finset (JetVar V s)) : Scheme.{u} :=
  coordSubscheme k (JetVar V s) W

/-- Definitional unfolding of `jetVertexSubscheme` via `coordSubscheme`. -/
lemma jetVertexSubscheme_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (W : Finset (JetVar V s)) : jetVertexSubscheme k V s W = coordSubscheme k (JetVar V s) W := rfl

/-- Structure morphism $L_s(W) \longrightarrow \mathrm{Spec}(\Bbbk)$ of `jetVertexSubscheme`. -/
@[expose]
noncomputable def jetVertexSubschemeOver (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (W : Finset (JetVar V s)) : jetVertexSubscheme k V s W ⟶ Spec (.of k) :=
  coordSubschemeOver k (JetVar V s) W

/-- Definitional unfolding of `jetVertexSubschemeOver` via `coordSubschemeOver`. -/
lemma jetVertexSubschemeOver_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (W : Finset (JetVar V s)) :
    jetVertexSubschemeOver k V s W = coordSubschemeOver k (JetVar V s) W := rfl

/-- Canonical closed immersion $L_s(W) \hookrightarrow \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$. -/
@[expose]
noncomputable def jetVertexSubschemeClosedImmersion (k : Type u) [CommRing k] (V : Type u)
    (s : ℕ) (W : Finset (JetVar V s)) :
    jetVertexSubscheme k V s W ⟶ Spec (.of (MvPolynomial (JetVar V s) k)) :=
  coordSubschemeClosedImmersion k (JetVar V s) W

/-- Definitional unfolding of `jetVertexSubschemeClosedImmersion` via
`coordSubschemeClosedImmersion`. -/
lemma jetVertexSubschemeClosedImmersion_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (W : Finset (JetVar V s)) :
    jetVertexSubschemeClosedImmersion k V s W =
      coordSubschemeClosedImmersion k (JetVar V s) W := rfl

/-- `jetVertexSubschemeClosedImmersion` is a closed immersion of schemes. -/
@[expose]
instance instIsClosedImmersionJetVertexSubscheme (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (W : Finset (JetVar V s)) :
    IsClosedImmersion (jetVertexSubschemeClosedImmersion k V s W) :=
  inferInstanceAs (IsClosedImmersion (coordSubschemeClosedImmersion k (JetVar V s) W))

/-- The closed immersion $L_s(W) \hookrightarrow \mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$ commutes
with the structure morphisms over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetVertexSubschemeClosedImmersion_comp_over (k : Type u) [CommRing k] (V : Type u)
    (s : ℕ) (W : Finset (JetVar V s)) :
    jetVertexSubschemeClosedImmersion k V s W ≫
        Spec.algebraMap k (MvPolynomial (JetVar V s) k) =
      jetVertexSubschemeOver k V s W :=
  coordSubschemeClosedImmersion_comp_over k (JetVar V s) W

/-- Contravariant closed immersion $L_s(W_2) \hookrightarrow L_s(W_1)$ for $W_1 \subseteq W_2$. -/
@[expose]
noncomputable def jetVertexSubschemeMapOfSubset (k : Type u) [CommRing k] {V : Type u} {s : ℕ}
    {W₁ W₂ : Finset (JetVar V s)} (h : W₁ ⊆ W₂) :
    jetVertexSubscheme k V s W₂ ⟶ jetVertexSubscheme k V s W₁ :=
  coordSubschemeMapOfSubset k h

/-- Definitional unfolding of `jetVertexSubschemeMapOfSubset` via `coordSubschemeMapOfSubset`. -/
lemma jetVertexSubschemeMapOfSubset_def (k : Type u) [CommRing k] {V : Type u} {s : ℕ}
    {W₁ W₂ : Finset (JetVar V s)} (h : W₁ ⊆ W₂) :
    jetVertexSubschemeMapOfSubset k h = coordSubschemeMapOfSubset k h := rfl

/-- For $W_1 \subseteq W_2$, `jetVertexSubschemeMapOfSubset` is a closed immersion of schemes. -/
@[expose]
instance instIsClosedImmersionJetVertexSubschemeMapOfSubset (k : Type u) [CommRing k]
    {V : Type u} {s : ℕ} {W₁ W₂ : Finset (JetVar V s)} (h : W₁ ⊆ W₂) :
    IsClosedImmersion (jetVertexSubschemeMapOfSubset k h) :=
  inferInstanceAs (IsClosedImmersion (coordSubschemeMapOfSubset k h))

/-- For $W_1 \subseteq W_2$, `jetVertexSubschemeMapOfSubset` is compatible with the ambient closed
immersions into $\mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$. -/
@[reassoc (attr := simp)]
lemma jetVertexSubschemeMapOfSubset_comp_closedImmersion (k : Type u) [CommRing k] {V : Type u}
    {s : ℕ} {W₁ W₂ : Finset (JetVar V s)} (h : W₁ ⊆ W₂) :
    jetVertexSubschemeMapOfSubset k h ≫ jetVertexSubschemeClosedImmersion k V s W₁ =
      jetVertexSubschemeClosedImmersion k V s W₂ :=
  coordSubschemeMapOfSubset_comp_closedImmersion k h

/-- For $W_1 \subseteq W_2$, `jetVertexSubschemeMapOfSubset` commutes with the structure morphisms
over $\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetVertexSubschemeMapOfSubset_comp_over (k : Type u) [CommRing k] {V : Type u} {s : ℕ}
    {W₁ W₂ : Finset (JetVar V s)} (h : W₁ ⊆ W₂) :
    jetVertexSubschemeMapOfSubset k h ≫ jetVertexSubschemeOver k V s W₁ =
      jetVertexSubschemeOver k V s W₂ :=
  coordSubschemeMapOfSubset_comp_over k h

/-- Canonical isomorphism $L_s(W) \cong
\mathrm{Spec}(\Bbbk[\{p \in \mathcal{J}_s(V) \mid p \notin W\}])$. -/
@[expose]
noncomputable def jetVertexSubschemeComplIso (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (W : Finset (JetVar V s)) :
    jetVertexSubscheme k V s W ≅ Spec (.of (MvPolynomial { p : JetVar V s // p ∉ W } k)) :=
  coordSubschemeComplIso k (JetVar V s) W

/-- Definitional unfolding of `jetVertexSubschemeComplIso` via `coordSubschemeComplIso`. -/
lemma jetVertexSubschemeComplIso_def (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (W : Finset (JetVar V s)) :
    jetVertexSubschemeComplIso k V s W = coordSubschemeComplIso k (JetVar V s) W := rfl

/-- The isomorphism `jetVertexSubschemeComplIso` commutes with the structure morphisms over
$\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetVertexSubschemeComplIso_hom_comp_over (k : Type u) [CommRing k] (V : Type u) (s : ℕ)
    (W : Finset (JetVar V s)) :
    (jetVertexSubschemeComplIso k V s W).hom ≫
        Spec.algebraMap k (MvPolynomial { p : JetVar V s // p ∉ W } k) =
      jetVertexSubschemeOver k V s W :=
  coordSubschemeComplIso_hom_comp_over k (JetVar V s) W

/-- Over a reduced commutative ring $\Bbbk$, `jetVertexSubscheme` is a reduced scheme. -/
@[expose]
instance instIsReducedJetVertexSubscheme (k : Type u) [CommRing k] [_root_.IsReduced k]
    (V : Type u) (s : ℕ) (W : Finset (JetVar V s)) :
    IsReduced (jetVertexSubscheme k V s W) :=
  inferInstanceAs (IsReduced (coordSubscheme k (JetVar V s) W))

/-- Over any commutative ring $\Bbbk$ and finite $V$, $L_s(W) \to \mathrm{Spec}(\Bbbk)$ is smooth
of relative dimension $|\mathcal{J}_s(V) \setminus W|$. -/
@[expose]
instance instSmoothOfRelativeDimensionJetVertexSubschemeOver (k : Type u) [CommRing k]
    (V : Type u) [Finite V] (s : ℕ) (W : Finset (JetVar V s)) :
    SmoothOfRelativeDimension (Nat.card { p : JetVar V s // p ∉ W })
      (jetVertexSubschemeOver k V s W) :=
  inferInstanceAs (SmoothOfRelativeDimension (Nat.card { p : JetVar V s // p ∉ W })
    (coordSubschemeOver k (JetVar V s) W))

/-- Over any commutative ring $\Bbbk$ and finite $V$,
$L_s(W) \to \mathrm{Spec}(\Bbbk)$ is smooth. -/
@[expose]
instance instSmoothJetVertexSubschemeOver (k : Type u) [CommRing k] (V : Type u) [Finite V]
    (s : ℕ) (W : Finset (JetVar V s)) : Smooth (jetVertexSubschemeOver k V s W) :=
  inferInstanceAs (Smooth (coordSubschemeOver k (JetVar V s) W))

/-- Comparison closed immersion $\iota_{s, e, W} : L_s(W) \longrightarrow Z_s(\{e\})$ induced when
$W$ covers $e$. -/
@[expose]
noncomputable def jetVertexToMonomialJet (k : Type u) [CommRing k] {V : Type u} {s : ℕ}
    {e : Finset V} {W : Finset (JetVar V s)} (hW : IsSingleEdgeJetCover s e W) :
    jetVertexSubscheme k V s W ⟶ monomialJetScheme k V s {e} :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.factor (jetSqfreeMonomialIdeal_singleton_le_of_cover hW)))

/-- Definitional unfolding of `jetVertexToMonomialJet` via `Ideal.Quotient.factor`. -/
lemma jetVertexToMonomialJet_def (k : Type u) [CommRing k] {V : Type u} {s : ℕ} {e : Finset V}
    {W : Finset (JetVar V s)} (hW : IsSingleEdgeJetCover s e W) :
    jetVertexToMonomialJet k hW =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (jetSqfreeMonomialIdeal_singleton_le_of_cover hW))) := rfl

/-- When $W$ covers $e$, `jetVertexToMonomialJet` is a closed immersion of schemes. -/
@[expose]
instance instIsClosedImmersionJetVertexToMonomialJet (k : Type u) [CommRing k] {V : Type u}
    {s : ℕ} {e : Finset V} {W : Finset (JetVar V s)} (hW : IsSingleEdgeJetCover s e W) :
    IsClosedImmersion (jetVertexToMonomialJet k hW) :=
  IsClosedImmersion.spec_of_surjective _
    (Ideal.Quotient.factor_surjective (jetSqfreeMonomialIdeal_singleton_le_of_cover hW))

/-- When $W$ covers $e$, `jetVertexToMonomialJet` is compatible with the ambient closed immersions
into $\mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$. -/
@[reassoc (attr := simp)]
lemma jetVertexToMonomialJet_comp_closedImmersion (k : Type u) [CommRing k] {V : Type u} {s : ℕ}
    {e : Finset V} {W : Finset (JetVar V s)} (hW : IsSingleEdgeJetCover s e W) :
    jetVertexToMonomialJet k hW ≫ monomialJetSchemeClosedImmersion k V s {e} =
      jetVertexSubschemeClosedImmersion k V s W := by
  rw [jetVertexToMonomialJet_def, jetVertexSubschemeClosedImmersion_def,
    monomialJetSchemeClosedImmersion_def, coordSubschemeClosedImmersion_def]
  refine (Spec.map_comp _ _).symm.trans ?_
  rw [← CommRingCat.ofHom_comp]
  exact congrArg (Spec.map ∘ CommRingCat.ofHom) (Ideal.Quotient.factor_comp_mk _)

/-- When $W$ covers $e$, `jetVertexToMonomialJet` commutes with the structure morphisms over
$\mathrm{Spec}(\Bbbk)$. -/
@[reassoc (attr := simp)]
lemma jetVertexToMonomialJet_comp_over (k : Type u) [CommRing k] {V : Type u} {s : ℕ}
    {e : Finset V} {W : Finset (JetVar V s)} (hW : IsSingleEdgeJetCover s e W) :
    jetVertexToMonomialJet k hW ≫ monomialJetSchemeOver k V s {e} =
      jetVertexSubschemeOver k V s W := by
  rw [← monomialJetSchemeClosedImmersion_comp_over, ← Category.assoc,
    jetVertexToMonomialJet_comp_closedImmersion, jetVertexSubschemeClosedImmersion_comp_over]

/-- Over a nontrivial commutative ring $\Bbbk$, $L_s(W) \hookrightarrow
\mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$ factors through $Z_s(\{e\})$ if and only if $W$ covers
$e$. -/
theorem exists_comp_monomialJetSchemeClosedImmersion_iff (k : Type u) [CommRing k] [Nontrivial k]
    (V : Type u) (s : ℕ) (e : Finset V) (W : Finset (JetVar V s)) :
    (∃ f : jetVertexSubscheme k V s W ⟶ monomialJetScheme k V s {e},
        f ≫ monomialJetSchemeClosedImmersion k V s {e} =
          jetVertexSubschemeClosedImmersion k V s W) ↔
      IsSingleEdgeJetCover s e W := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hW ↦
    ⟨jetVertexToMonomialJet k hW, jetVertexToMonomialJet_comp_closedImmersion k hW⟩⟩
  rw [isSingleEdgeJetCover_iff_le_jetVertexIdeal k s e W, jetVertexIdeal_def]
  rw [monomialJetSchemeClosedImmersion_def, jetVertexSubschemeClosedImmersion_def] at hf
  exact le_coordIdeal_of_comp_closedImmersion f hf

/-- Over a nontrivial reduced commutative ring $\Bbbk$, $L_s(W) \hookrightarrow
\mathrm{Spec}(\Bbbk[\mathcal{J}_s(V)])$ factors through $J_s(I(\{e\}))$ if and only if $W$ covers
$e$. -/
theorem exists_comp_jetSchemeClosedImmersion_iff (k : Type u) [CommRing k] [Nontrivial k]
    [_root_.IsReduced k] (V : Type u) (s : ℕ) (e : Finset V) (W : Finset (JetVar V s)) :
    (∃ f : jetVertexSubscheme k V s W ⟶ jetScheme k V s (sqfreeMonomialIdeal k {e}),
        f ≫ jetSchemeClosedImmersion k V s (sqfreeMonomialIdeal k {e}) =
          jetVertexSubschemeClosedImmersion k V s W) ↔
      IsSingleEdgeJetCover s e W := by
  rw [← exists_comp_monomialJetSchemeClosedImmersion_iff k V s e W]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(monomialJetFactorEquiv k V s {e} (jetVertexSubscheme k V s W)).symm f, ?_⟩
    rw [← monomialJetComparison_comp_closedImmersion, ← Category.assoc,
      monomialJetFactorEquiv_symm_comp, hf]
  · rintro ⟨g, hg⟩
    refine ⟨g ≫ monomialJetComparison k V s {e}, ?_⟩
    rw [Category.assoc, monomialJetComparison_comp_closedImmersion, hg]

end JetVertexSubscheme

end PaperLib.AlgebraicGeometry
