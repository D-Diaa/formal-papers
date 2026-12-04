module

public import PaperLib.Combinatorics.Quiver.HigherRankGraph.Squares
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Higher-Rank Graphs: Grid Boxes $\Omega_{k, m}$, Hypercubes, and Planarity of $Q_3$

This module constructs the canonical box higher-rank graph $\Omega_{k, m}$
(`PaperLib.CategoryTheory.KGraph.OmegaBox k m`) for any dimension `k : ℕ` and bound tuple
`m : Fin k → WithTop ℕ`, including the infinite grid $\Omega_{k, \infty}$ (`m = fun _ ↦ ⊤`) and
finite cubical boxes such as the hypercube $Q_k = \Omega_{k, \mathbf{1}}$ (`m = fun _ ↦ 1`),
establishes its `KGraph` structure, single connectedness, higher-rank tree property, local
convexity, and edge-level non-degeneracy, counts the commuting squares bordering each edge of
`Q_k` (giving `k - 1`, in particular `3` for `Q_4`), and gives an explicit topological planar
drawing of `Q_3` (`oneSkeleton 3 (OmegaBox 3 (fun _ ↦ 1))`) under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.KGraph.OmegaBox`: vertex type
  `{x : Fin k → ℕ // ∀ i, (x i : WithTop ℕ) ≤ m i}` of the box $k$-graph $\Omega_{k, m}$,
  equipped with its canonical `Category` and `KGraph k` instances (morphisms `u ⟶ v` correspond
  to pairs `(u, v)` with `u ≤ v` coordinatewise and degree `v - u`).

## Main results

- `PaperLib.CategoryTheory.KGraph.OmegaBox.isSinglyConnected`,
  `PaperLib.CategoryTheory.KGraph.OmegaBox.isHigherRankTree`,
  `PaperLib.CategoryTheory.KGraph.OmegaBox.isLocallyConvex`,
  `PaperLib.CategoryTheory.KGraph.OmegaBox.isEdgeNonDegenerate`: structural properties of
  $\Omega_{k, m}$ (finite boxes satisfy `IsHigherRankTree`; every `OmegaBox k m` is singly
  connected, locally convex, and when every `1 ≤ m i`, edge-level non-degenerate).
- `PaperLib.CategoryTheory.KGraph.OmegaBox.ncard_squares_containing_edge_hypercube`: in the
  hypercube $Q_k = \Omega_{k, \mathbf{1}}$, every edge borders `k - 1` commuting squares (`3`
  when `k = 4`).
- `PaperLib.CategoryTheory.KGraph.OmegaBox.isTopologicallyPlanar_oneSkeleton_cubeThree`: explicit
  planar drawing of the $1$-skeleton of $Q_3 = \Omega_{3, \mathbf{1}}$ via concentric nested
  square embeddings in `ℂ`, proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).

## References

- G. Robertson and T. Steger, *Affine buildings, tiling systems and higher rank Cuntz-Krieger
  algebras*, J. Reine Angew. Math. 513 (1999), 115–144, DOI `10.1515/crll.1999.057`.
- I. Raeburn, A. Sims, and T. Yeend, *Higher-rank graphs and their C*-algebras*,
  Proc. Edinb. Math. Soc. 46 (2003), 99–115, DOI `10.1017/s0013091501000645`.
-/

public section

open _root_.CategoryTheory

namespace PaperLib.CategoryTheory

namespace KGraph

section OmegaBoxSection

/-- Vertex type of the box $k$-graph $\Omega_{k, m}$ for `m : Fin k → WithTop ℕ`, consisting of
coordinate tuples `x : Fin k → ℕ` with `(x i : WithTop ℕ) ≤ m i` for all `i : Fin k`. -/
@[ext]
structure OmegaBox (k : ℕ) (m : Fin k → WithTop ℕ) : Type where
  /-- Coordinate tuple `x ∈ ℕ^k`. -/
  val : Fin k → ℕ
  /-- Upper-bound condition `(x i : WithTop ℕ) ≤ m i` at every coordinate. -/
  le_bound : ∀ i : Fin k, (val i : WithTop ℕ) ≤ m i

namespace OmegaBox

/-- The origin vertex `0 ∈ Ω_{k, m}`. -/
def origin {k : ℕ} (m : Fin k → WithTop ℕ) : OmegaBox k m :=
  ⟨0, fun i ↦ by change ((0 : ℕ) : WithTop ℕ) ≤ m i; cases m i <;> simp⟩

/-- Top vertex `u ↦ (m i).untop` when every bound `m i ≠ ⊤`. -/
def topVertex {k : ℕ} {m : Fin k → WithTop ℕ} (hm : ∀ i : Fin k, m i ≠ ⊤) : OmegaBox k m :=
  ⟨fun i ↦ (m i).untop (hm i), fun i ↦ (WithTop.coe_untop (m i) (hm i)).le⟩

instance {k : ℕ} (m : Fin k → WithTop ℕ) : Inhabited (OmegaBox k m) := ⟨origin m⟩

instance {k : ℕ} (m : Fin k → WithTop ℕ) : Countable (OmegaBox k m) :=
  Function.Injective.countable (f := OmegaBox.val) fun a b h ↦ by cases a; cases b; simp_all

lemma finite_of_forall_ne_top {k : ℕ} {m : Fin k → WithTop ℕ} (hm : ∀ i : Fin k, m i ≠ ⊤) :
    Finite (OmegaBox k m) := by
  have hle : ∀ x : OmegaBox k m, ∀ i : Fin k, x.val i ≤ (m i).untop (hm i) := fun x i ↦ by
    have h := x.le_bound i
    rw [← WithTop.coe_untop (m i) (hm i)] at h
    exact WithTop.coe_le_coe.mp h
  let f : OmegaBox k m → ∀ i : Fin k, Fin ((m i).untop (hm i) + 1) :=
    fun x i ↦ ⟨x.val i, Nat.lt_succ_of_le (hle x i)⟩
  refine Finite.of_injective f fun a b hab ↦ ?_
  ext i
  exact Fin.mk.inj (congrFun hab i)

/-- Partial-order category structure on `OmegaBox k m`: there is a unique morphism `u ⟶ v` iff
`∀ i, u.val i ≤ v.val i`. Notice that `u` is the range and `v` is the source, so `u ≤ v`
matches the right-to-left convention `r(λ) ≤ s(λ)` of Kumjian–Pask `Ω_{k, m}`. -/
instance instCategory {k : ℕ} (m : Fin k → WithTop ℕ) : Category.{0} (OmegaBox k m) where
  Hom u v := ULift (PLift (∀ i : Fin k, u.val i ≤ v.val i))
  id _ := ⟨⟨fun _ ↦ le_rfl⟩⟩
  comp f g := ⟨⟨fun i ↦ (f.down.down i).trans (g.down.down i)⟩⟩

/-- Canonical morphism in `OmegaBox k m` whenever `∀ i, u.val i ≤ v.val i`. -/
def homMk {k : ℕ} {m : Fin k → WithTop ℕ} {u v : OmegaBox k m}
    (h : ∀ i : Fin k, u.val i ≤ v.val i) : u ⟶ v :=
  ⟨⟨h⟩⟩

lemma hom_down {k : ℕ} {m : Fin k → WithTop ℕ} {u v : OmegaBox k m} (f : u ⟶ v) :
    ∀ i : Fin k, u.val i ≤ v.val i := f.down.down

instance {k : ℕ} (m : Fin k → WithTop ℕ) (u v : OmegaBox k m) : Subsingleton (u ⟶ v) :=
  ⟨fun f g ↦ by rcases f with ⟨⟨_⟩⟩; rcases g with ⟨⟨_⟩⟩; rfl⟩

/-- Every `OmegaBox k m` is a $k$-graph with degree `d(u ⟶ v) = v.val - u.val`. -/
instance instKGraph {k : ℕ} (m : Fin k → WithTop ℕ) : KGraph k (OmegaBox k m) where
  countableObj := inferInstance
  countableHom _ _ := inferInstance
  degree {u v} _ := fun i ↦ v.val i - u.val i
  degree_id v := by ext i; simp
  degree_comp {u v w} μ ν := by
    ext i
    have h1 : u.val i ≤ v.val i := μ.down.down i
    have h2 : v.val i ≤ w.val i := ν.down.down i
    simp only [Pi.add_apply]
    omega
  factorisation {u w} f p q hdeg := by
    let v : OmegaBox k m :=
      ⟨fun i ↦ u.val i + p i, fun i ↦ by
        have hwi : (w.val i : WithTop ℕ) ≤ m i := w.le_bound i
        have huw : u.val i ≤ w.val i := f.down.down i
        have hpq : w.val i - u.val i = p i + q i := congrFun hdeg i
        have hle : u.val i + p i ≤ w.val i := by omega
        exact le_trans (WithTop.coe_le_coe.mpr hle) hwi⟩
    have huv : u ⟶ v := ⟨⟨fun i ↦ Nat.le_add_right _ _⟩⟩
    have hvw : v ⟶ w := ⟨⟨fun i ↦ by
      have huw : u.val i ≤ w.val i := f.down.down i
      have hpq : w.val i - u.val i = p i + q i := congrFun hdeg i
      dsimp [v]; omega⟩⟩
    refine ⟨⟨v, huv, hvw⟩, ⟨by ext i; dsimp [v]; omega, ?_, Subsingleton.elim _ _⟩, ?_⟩
    · ext i
      have huw : u.val i ≤ w.val i := f.down.down i
      have hpq : w.val i - u.val i = p i + q i := congrFun hdeg i
      dsimp [v]; omega
    · rintro ⟨v', μ', ν'⟩ ⟨hμ', _, _⟩
      have hv_eq : v' = v := by
        ext i
        have h1 : u.val i ≤ v'.val i := μ'.down.down i
        have h2 : v'.val i - u.val i = p i := congrFun hμ' i
        dsimp [v]; omega
      subst hv_eq
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))

@[simp, grind =]
lemma degree_homMk {k : ℕ} {m : Fin k → WithTop ℕ} {u v : OmegaBox k m}
    (h : ∀ i : Fin k, u.val i ≤ v.val i) :
    degree (k := k) (homMk h) = fun i ↦ v.val i - u.val i := by rfl

/-- Characterization of colour-`i` edges in `OmegaBox k m`: `degree e = basisVec i` iff `v` adds
`1` at coordinate `i` and agrees with `u` elsewhere. -/
theorem degree_eq_basisVec_iff {k : ℕ} {m : Fin k → WithTop ℕ} {u v : OmegaBox k m}
    (e : u ⟶ v) {i : Fin k} :
    degree (k := k) e = basisVec i ↔
      v.val i = u.val i + 1 ∧ ∀ j : Fin k, j ≠ i → v.val j = u.val j := by
  have he : ∀ j : Fin k, u.val j ≤ v.val j := e.down.down
  constructor
  · intro hdeg
    refine ⟨?_, fun j hji ↦ ?_⟩
    · have hi := congrFun hdeg i
      change v.val i - u.val i = basisVec i i at hi
      rw [basisVec_self] at hi
      have := he i
      omega
    · have hj := congrFun hdeg j
      change v.val j - u.val j = basisVec i j at hj
      rw [basisVec_ne hji] at hj
      have := he j
      omega
  · rintro ⟨hi, hj⟩
    ext j
    change v.val j - u.val j = basisVec i j
    by_cases hji : j = i
    · subst hji; rw [basisVec_self]; omega
    · rw [basisVec_ne hji, hj j hji]; omega

/-- Every `OmegaBox k m` is singly connected. -/
theorem isSinglyConnected {k : ℕ} (m : Fin k → WithTop ℕ) :
    IsSinglyConnected (OmegaBox k m) :=
  isSinglyConnected_iff.mpr fun _ _ ↦ inferInstance

/-- Every `OmegaBox k m` is a higher-rank tree (via initial object `origin m`). -/
theorem isHigherRankTree {k : ℕ} (m : Fin k → WithTop ℕ) :
    IsHigherRankTree (OmegaBox k m) :=
  isHigherRankTree_of_initial (origin m) fun x ↦
    ⟨⟨homMk fun i ↦ show (origin m).val i ≤ x.val i from Nat.zero_le _⟩, inferInstance⟩

/-- Every `OmegaBox k m` is locally convex. -/
theorem isLocallyConvex {k : ℕ} (m : Fin k → WithTop ℕ) :
    IsLocallyConvex k (OmegaBox k m) := by
  rw [isLocallyConvex_iff]
  intro i j hij v w₁ w₂ e f he hf
  obtain ⟨hw1_i, hw1_rest⟩ := (degree_eq_basisVec_iff e).mp he
  obtain ⟨hw2_j, hw2_rest⟩ := (degree_eq_basisVec_iff f).mp hf
  let d : OmegaBox k m :=
    ⟨fun t ↦ if t = i then w₁.val i else if t = j then w₂.val j else v.val t, fun t ↦ by
      split_ifs with hti htj
      · exact hti ▸ w₁.le_bound i
      · exact htj ▸ w₂.le_bound j
      · exact v.le_bound t⟩
  have hf' : w₁ ⟶ d := homMk fun t ↦ by
    dsimp [d]
    split_ifs with hti htj
    · rw [hti]
    · rw [htj, hw1_rest j hij.symm, hw2_j]; exact Nat.le_succ _
    · rw [hw1_rest t hti]
  refine ⟨d, hf', (degree_eq_basisVec_iff hf').mpr ⟨?_, fun t htj ↦ ?_⟩⟩
  · dsimp [d]; rw [ite_eq_right hij.symm, ite_eq_left rfl, hw2_j, hw1_rest j hij.symm]
  · dsimp [d]; split_ifs with hti
    · subst hti; rfl
    · rw [hw1_rest t hti]

/-- When every box bound satisfies `1 ≤ m i`, `OmegaBox k m` is edge-level non-degenerate. -/
theorem isEdgeNonDegenerate {k : ℕ} {m : Fin k → WithTop ℕ} (hm : ∀ i : Fin k, 1 ≤ m i) :
    IsEdgeNonDegenerate k (OmegaBox k m) := by
  rw [isEdgeNonDegenerate_iff]
  intro i j hij e he
  rcases e with ⟨u, v, eh⟩
  rw [TotalHom.degree_mk] at he
  obtain ⟨hv_i, hv_rest⟩ := (degree_eq_basisVec_iff eh).mp he
  by_cases huj : u.val j = 0
  · let x : OmegaBox k m :=
      ⟨fun t ↦ if t = j then 1 else v.val t, fun t ↦ by
        split_ifs with htj
        · exact htj ▸ hm j
        · exact v.le_bound t⟩
    have hvx : v ⟶ x := homMk fun t ↦ by
      dsimp [x]
      split_ifs with htj
      · rw [htj, hv_rest j hij.symm, huj]; exact Nat.zero_le 1
      · exact le_rfl
    have hvx_deg : degree (k := k) hvx = basisVec j := by
      refine (degree_eq_basisVec_iff hvx).mpr ⟨?_, fun t htj ↦ ?_⟩
      · dsimp [x]; rw [ite_eq_left rfl, hv_rest j hij.symm, huj]
      · dsimp [x]; rw [ite_eq_right htj]
    have he_deg : TotalHom.degree k ⟨u, v, eh⟩ = basisVec i :=
      (TotalHom.degree_mk k u v eh).trans he
    exact (exists_square_iff_mem_emittedColors_or_receivedColors hij he_deg).mpr
      (Or.inl (mem_emittedColors_iff.mpr ⟨x, hvx, hvx_deg⟩))
  · let w : OmegaBox k m :=
      ⟨fun t ↦ if t = j then u.val j - 1 else u.val t, fun t ↦ by
        split_ifs with htj
        · exact le_trans (WithTop.coe_le_coe.mpr (Nat.sub_le _ _)) (htj ▸ u.le_bound j)
        · exact u.le_bound t⟩
    have hwu : w ⟶ u := homMk fun t ↦ by
      dsimp [w]
      split_ifs with htj
      · subst htj; exact Nat.sub_le _ _
      · exact le_rfl
    have hwu_deg : degree (k := k) hwu = basisVec j := by
      refine (degree_eq_basisVec_iff hwu).mpr ⟨?_, fun t htj ↦ ?_⟩
      · dsimp [w]; rw [ite_eq_left rfl]; omega
      · dsimp [w]; rw [ite_eq_right htj]
    have he_deg : TotalHom.degree k ⟨u, v, eh⟩ = basisVec i :=
      (TotalHom.degree_mk k u v eh).trans he
    exact (exists_square_iff_mem_emittedColors_or_receivedColors hij he_deg).mpr
      (Or.inr (mem_receivedColors_iff.mpr ⟨w, hwu, hwu_deg⟩))

/-- The $k$-dimensional hypercube `Q_k = OmegaBox k (fun _ ↦ 1)`. -/
abbrev hypercube (k : ℕ) : Type := OmegaBox k (fun _ ↦ 1)

/-- In `hypercube k`, every coordinate of a vertex is `0` or `1`. -/
lemma hypercube_val_le_one {k : ℕ} (x : hypercube k) (i : Fin k) : x.val i ≤ 1 := by
  have h := x.le_bound i
  exact WithTop.coe_le_coe.mp h

/-- Equivalence between `hypercube k` and `Fin k → Bool`, sending `x` to `fun i ↦ x.val i = 1`. -/
def hypercubeEquivBoolFun (k : ℕ) : hypercube k ≃ (Fin k → Bool) where
  toFun x i := decide (x.val i = 1)
  invFun b := ⟨fun i ↦ if b i then 1 else 0, fun i ↦ by cases b i <;> simp⟩
  left_inv x := by
    ext i
    have hx := hypercube_val_le_one x i
    dsimp
    split_ifs with h
    · exact (decide_eq_true_eq.mp h).symm
    · have : x.val i ≠ 1 := fun h1 ↦ h (decide_eq_true h1)
      omega
  right_inv b := by
    funext i
    cases hb : b i <;> simp [hb]

/-- Evaluation of `hypercubeEquivBoolFun`. -/
@[simp, grind =]
lemma hypercubeEquivBoolFun_apply {k : ℕ} (x : hypercube k) (i : Fin k) :
    hypercubeEquivBoolFun k x i = decide (x.val i = 1) := by rfl

/-- Evaluation of `(hypercubeEquivBoolFun k).symm` at coordinate `i`. -/
@[simp, grind =]
lemma hypercubeEquivBoolFun_symm_apply {k : ℕ} (b : Fin k → Bool) (i : Fin k) :
    ((hypercubeEquivBoolFun k).symm b).val i = if b i then 1 else 0 := by rfl

/-- Explicit vertex coordinates for the concentric nested-square planar embedding of the
$3$-cube $Q_3$ in `ℂ`: vertices with third coordinate `0` lie on the inner square `(±1, ±1)`,
and vertices with third coordinate `1` lie on the outer square `(±3, ±3)`. -/
def q3PlanarVertex (v : hypercube 3) : ℂ :=
  let r : ℝ := if v.val 2 = 1 then 3 else 1
  let x : ℝ := if v.val 0 = 1 then r else -r
  let y : ℝ := if v.val 1 = 1 then r else -r
  ⟨x, y⟩

/-- Definitional unfolding of `q3PlanarVertex`. -/
lemma q3PlanarVertex_def (v : hypercube 3) :
    q3PlanarVertex v =
      ⟨if v.val 0 = 1 then (if v.val 2 = 1 then 3 else 1) else -(if v.val 2 = 1 then 3 else 1),
       if v.val 1 = 1 then (if v.val 2 = 1 then 3 else 1) else -(if v.val 2 = 1 then 3 else 1)⟩ :=
  by rfl

private lemma q3_val_zero_or_one (v : hypercube 3) (i : Fin 3) :
    v.val i = 0 ∨ v.val i = 1 := by
  have h := hypercube_val_le_one v i
  omega

private lemma q3PlanarVertex_re_eq (v : hypercube 3) :
    (q3PlanarVertex v).re =
      if v.val 0 = 1 then (if v.val 2 = 1 then (3 : ℝ) else 1)
      else -(if v.val 2 = 1 then (3 : ℝ) else 1) := by
  rw [q3PlanarVertex_def]

private lemma q3PlanarVertex_im_eq (v : hypercube 3) :
    (q3PlanarVertex v).im =
      if v.val 1 = 1 then (if v.val 2 = 1 then (3 : ℝ) else 1)
      else -(if v.val 2 = 1 then (3 : ℝ) else 1) := by
  rw [q3PlanarVertex_def]

private lemma q3PlanarVertex_abs_re (v : hypercube 3) :
    |(q3PlanarVertex v).re| = if v.val 2 = 1 then 3 else 1 := by
  rw [q3PlanarVertex_re_eq]
  split_ifs <;> norm_num

private lemma q3PlanarVertex_abs_im (v : hypercube 3) :
    |(q3PlanarVertex v).im| = if v.val 2 = 1 then 3 else 1 := by
  rw [q3PlanarVertex_im_eq]
  split_ifs <;> norm_num

private lemma q3PlanarVertex_re_sign (v : hypercube 3) :
    (0 < (q3PlanarVertex v).re ↔ v.val 0 = 1) ∧
    ((q3PlanarVertex v).re < 0 ↔ v.val 0 ≠ 1) := by
  rw [q3PlanarVertex_re_eq]
  by_cases h0 : v.val 0 = 1 <;> by_cases h2 : v.val 2 = 1 <;>
    simp [h0, h2]

private lemma q3PlanarVertex_im_sign (v : hypercube 3) :
    (0 < (q3PlanarVertex v).im ↔ v.val 1 = 1) ∧
    ((q3PlanarVertex v).im < 0 ↔ v.val 1 ≠ 1) := by
  rw [q3PlanarVertex_im_eq]
  by_cases h1 : v.val 1 = 1 <;> by_cases h2 : v.val 2 = 1 <;>
    simp [h1, h2]

private lemma q3_ext {a b : hypercube 3}
    (h0 : a.val 0 = b.val 0) (h1 : a.val 1 = b.val 1) (h2 : a.val 2 = b.val 2) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma injective_q3PlanarVertex : Function.Injective q3PlanarVertex := by
  intro u v huv
  have hre := congrArg Complex.re huv
  have him := congrArg Complex.im huv
  have h0 : u.val 0 = v.val 0 := by
    rcases q3_val_zero_or_one u 0 with hu | hu <;> rcases q3_val_zero_or_one v 0 with hv | hv
    · exact hu.trans hv.symm
    · exfalso
      have h1 : (q3PlanarVertex u).re < 0 := (q3PlanarVertex_re_sign u).2.mpr (by omega)
      have h2 : 0 < (q3PlanarVertex v).re := (q3PlanarVertex_re_sign v).1.mpr hv
      linarith
    · exfalso
      have h1 : 0 < (q3PlanarVertex u).re := (q3PlanarVertex_re_sign u).1.mpr hu
      have h2 : (q3PlanarVertex v).re < 0 := (q3PlanarVertex_re_sign v).2.mpr (by omega)
      linarith
    · exact hu.trans hv.symm
  have h1 : u.val 1 = v.val 1 := by
    rcases q3_val_zero_or_one u 1 with hu | hu <;> rcases q3_val_zero_or_one v 1 with hv | hv
    · exact hu.trans hv.symm
    · exfalso
      have ha : (q3PlanarVertex u).im < 0 := (q3PlanarVertex_im_sign u).2.mpr (by omega)
      have hb : 0 < (q3PlanarVertex v).im := (q3PlanarVertex_im_sign v).1.mpr hv
      linarith
    · exfalso
      have ha : 0 < (q3PlanarVertex u).im := (q3PlanarVertex_im_sign u).1.mpr hu
      have hb : (q3PlanarVertex v).im < 0 := (q3PlanarVertex_im_sign v).2.mpr (by omega)
      linarith
    · exact hu.trans hv.symm
  have h2 : u.val 2 = v.val 2 := by
    have habs := congrArg abs hre
    rw [q3PlanarVertex_abs_re u, q3PlanarVertex_abs_re v] at habs
    rcases q3_val_zero_or_one u 2 with hu | hu <;> rcases q3_val_zero_or_one v 2 with hv | hv
    · exact hu.trans hv.symm
    · exfalso; rw [ite_eq_right (by omega : u.val 2 ≠ 1), ite_eq_left hv] at habs
      norm_num at habs
    · exfalso; rw [ite_eq_left hu, ite_eq_right (by omega : v.val 2 ≠ 1)] at habs
      norm_num at habs
    · exact hu.trans hv.symm
  exact q3_ext h0 h1 h2

private lemma oneSkeleton_cubeThree_adj_iff (u v : hypercube 3) :
    (oneSkeleton 3 (hypercube 3)).Adj u v ↔
      ∃ i : Fin 3, u.val i ≠ v.val i ∧ ∀ j : Fin 3, j ≠ i → u.val j = v.val j := by
  rw [oneSkeleton_adj]
  constructor
  · rintro ⟨_, ⟨i, e, he⟩ | ⟨i, e, he⟩⟩
    · obtain ⟨hi, hrest⟩ := (degree_eq_basisVec_iff e).mp he
      exact ⟨i, by omega, fun j hji ↦ (hrest j hji).symm⟩
    · obtain ⟨hi, hrest⟩ := (degree_eq_basisVec_iff e).mp he
      exact ⟨i, by omega, hrest⟩
  · rintro ⟨i, hne, hrest⟩
    have hu1 := q3_val_zero_or_one u i
    have hv1 := q3_val_zero_or_one v i
    have huv_ne : u ≠ v := fun heq ↦ hne (by rw [heq])
    rcases hu1 with hu0 | hu1 <;> rcases hv1 with hv0 | hv1
    · exact (hne (hu0.trans hv0.symm)).elim
    · let e : u ⟶ v := homMk fun j ↦ by
        by_cases hji : j = i
        · subst hji; omega
        · rw [hrest j hji]
      exact ⟨huv_ne, Or.inl ⟨i, e, (degree_eq_basisVec_iff e).mpr
        ⟨by omega, fun j hji ↦ (hrest j hji).symm⟩⟩⟩
    · let e : v ⟶ u := homMk fun j ↦ by
        by_cases hji : j = i
        · subst hji; omega
        · rw [hrest j hji]
      exact ⟨huv_ne, Or.inr ⟨i, e, (degree_eq_basisVec_iff e).mpr ⟨by omega, hrest⟩⟩⟩
    · exact (hne (hu1.trans hv1.symm)).elim

/-- Every colour-`i` edge `e` in `hypercube k` (`Q_k`) lies in a commuting `(i, j)`-square for
every `j ≠ i`, and the set of `(j, sq)` pairs `(j : Fin k) × CommutingSquare k (hypercube k) i j`
containing `e` has cardinality `k - 1` (`3` when `k = 4`). -/
theorem ncard_squares_containing_edge_hypercube {k : ℕ} {i : Fin k}
    (e : TotalHom (hypercube k)) (he : e.degree k = basisVec i) :
    ({x : Σ j : Fin k, CommutingSquare k (hypercube k) i j | x.2.containsEdge e}).ncard =
      k - 1 := by
  classical
  have hmem : ∀ j : Fin k, j ≠ i →
      ∃! sq : CommutingSquare k (hypercube k) i j, sq.containsEdge e := by
    intro j hji
    have hij : i ≠ j := hji.symm
    rcases e with ⟨u, v, eh⟩
    rw [TotalHom.degree_mk] at he
    obtain ⟨hv_i, hv_rest⟩ := (degree_eq_basisVec_iff eh).mp he
    have huv_j : u.val j = v.val j := (hv_rest j hji).symm
    have he' : TotalHom.degree k ⟨u, v, eh⟩ = basisVec i :=
      (TotalHom.degree_mk k u v eh).trans he
    by_cases huj0 : u.val j = 0
    · let x : hypercube k :=
        ⟨fun t ↦ if t = j then 1 else v.val t, fun t ↦ by
          split_ifs with htj
          · exact le_rfl
          · exact v.le_bound t⟩
      have hvx : v ⟶ x := homMk fun t ↦ by
        dsimp [x]; split_ifs with htj
        · rw [htj, ← huv_j, huj0]; exact Nat.zero_le 1
        · exact le_rfl
      have hvx_deg : degree (k := k) hvx = basisVec j :=
        (degree_eq_basisVec_iff hvx).mpr
          ⟨by dsimp [x]; rw [ite_eq_left rfl, ← huv_j, huj0],
            fun t htj ↦ by dsimp [x]; rw [ite_eq_right htj]⟩
      let sq : CommutingSquare k (hypercube k) i j :=
        { ne := hij
          rge := u
          src := x
          hom := eh ≫ hvx
          degree_eq := by rw [degree_comp', he, hvx_deg] }
      refine ⟨sq, ?_, ?_⟩
      · change sq.containsEdge ⟨u, v, eh⟩
        rw [sq.containsEdge_iff_sideI_of_degree he']
        left
        have hfac := sq.factorIJ_eq he hvx_deg rfl
        rw [CommutingSquare.sideIOut_def, ← hfac]
      · intro sq' hsq'
        change sq'.containsEdge ⟨u, v, eh⟩ at hsq'
        rw [sq'.containsEdge_iff_sideI_of_degree he'] at hsq'
        rcases hsq' with hOut | hIn
        · rw [CommutingSquare.sideIOut_def] at hOut
          have hsrc_eq : sq'.rge = u := congrArg TotalHom.rge hOut.symm
          have hv_eq : sq'.factorIJ.1 = v := congrArg TotalHom.src hOut.symm
          have hsrc' : sq'.src = x := by
            ext t
            have hj_deg := congrFun sq'.factorIJ_spec.2.1 t
            change sq'.src.val t - sq'.factorIJ.1.val t = basisVec j t at hj_deg
            have hle : sq'.factorIJ.1.val t ≤ sq'.src.val t := sq'.factorIJ.2.2.down.down t
            rw [hv_eq] at hj_deg hle
            by_cases htj : t = j
            · subst htj
              rw [basisVec_self] at hj_deg
              dsimp [x]; rw [ite_eq_left rfl]; omega
            · rw [basisVec_ne htj] at hj_deg
              dsimp [x]; rw [ite_eq_right htj]; omega
          cases sq' with | mk sne srge ssrc shom sdeg =>
          dsimp at hsrc_eq hsrc'
          subst srge ssrc
          have hhom : shom = eh ≫ hvx := Subsingleton.elim _ _
          subst hhom
          rfl
        · exfalso
          rw [CommutingSquare.sideIIn_def] at hIn
          have hrge_eq : sq'.factorJI.1 = u := congrArg TotalHom.rge hIn.symm
          have hj_deg := congrFun sq'.factorJI_spec.1 j
          change sq'.factorJI.1.val j - sq'.rge.val j = basisVec j j at hj_deg
          have hle : sq'.rge.val j ≤ sq'.factorJI.1.val j := sq'.factorJI.2.1.down.down j
          rw [hrge_eq, huj0] at hj_deg hle
          rw [basisVec_self] at hj_deg
          omega
    · have huj1 : u.val j = 1 := by
        have := hypercube_val_le_one u j
        omega
      let w : hypercube k :=
        ⟨fun t ↦ if t = j then 0 else u.val t, fun t ↦ by
          split_ifs with htj
          · exact WithTop.coe_le_coe.mpr (Nat.zero_le 1)
          · exact u.le_bound t⟩
      have hwu : w ⟶ u := homMk fun t ↦ by
        dsimp [w]; split_ifs with htj
        · exact Nat.zero_le _
        · exact le_rfl
      have hwu_deg : degree (k := k) hwu = basisVec j :=
        (degree_eq_basisVec_iff hwu).mpr
          ⟨by dsimp [w]; rw [ite_eq_left rfl, huj1],
            fun t htj ↦ by dsimp [w]; rw [ite_eq_right htj]⟩
      let sq : CommutingSquare k (hypercube k) i j :=
        { ne := hij
          rge := w
          src := v
          hom := hwu ≫ eh
          degree_eq := by rw [degree_comp', hwu_deg, he, add_comm] }
      refine ⟨sq, ?_, ?_⟩
      · change sq.containsEdge ⟨u, v, eh⟩
        rw [sq.containsEdge_iff_sideI_of_degree he']
        right
        have hfac := sq.factorJI_eq hwu_deg he rfl
        rw [CommutingSquare.sideIIn_def, ← hfac]
      · intro sq' hsq'
        change sq'.containsEdge ⟨u, v, eh⟩ at hsq'
        rw [sq'.containsEdge_iff_sideI_of_degree he'] at hsq'
        rcases hsq' with hOut | hIn
        · exfalso
          rw [CommutingSquare.sideIOut_def] at hOut
          have hsrc_eq : sq'.factorIJ.1 = v := congrArg TotalHom.src hOut.symm
          have hj_deg := congrFun sq'.factorIJ_spec.2.1 j
          change sq'.src.val j - sq'.factorIJ.1.val j = basisVec j j at hj_deg
          have hle : sq'.factorIJ.1.val j ≤ sq'.src.val j := sq'.factorIJ.2.2.down.down j
          have hv1 := hypercube_val_le_one sq'.src j
          rw [hsrc_eq, ← huv_j, huj1] at hj_deg hle
          rw [basisVec_self] at hj_deg
          omega
        · rw [CommutingSquare.sideIIn_def] at hIn
          have hrge_eq : sq'.rge = w := by
            have hv_eq : sq'.factorJI.1 = u := congrArg TotalHom.rge hIn.symm
            ext t
            have hj_deg := congrFun sq'.factorJI_spec.1 t
            change sq'.factorJI.1.val t - sq'.rge.val t = basisVec j t at hj_deg
            have hle : sq'.rge.val t ≤ sq'.factorJI.1.val t := sq'.factorJI.2.1.down.down t
            rw [hv_eq] at hj_deg hle
            by_cases htj : t = j
            · subst htj
              rw [huj1, basisVec_self] at hj_deg
              dsimp [w]; rw [ite_eq_left rfl]; omega
            · rw [basisVec_ne htj] at hj_deg
              dsimp [w]; rw [ite_eq_right htj]; omega
          have hsrc_eq : sq'.src = v := congrArg TotalHom.src hIn.symm
          cases sq' with | mk sne srge ssrc shom sdeg =>
          dsimp at hrge_eq hsrc_eq
          subst srge ssrc
          have hhom : shom = hwu ≫ eh := Subsingleton.elim _ _
          subst hhom
          rfl
  let S : Set (Σ j : Fin k, CommutingSquare k (hypercube k) i j) :=
    {x | x.2.containsEdge e}
  let g : {j : Fin k // j ≠ i} ≃ S :=
    { toFun := fun j ↦ ⟨⟨j.1, (hmem j.1 j.2).choose⟩, (hmem j.1 j.2).choose_spec.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2.ne.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        apply Subtype.ext
        have huniq := (hmem x.1.1 x.1.2.ne.symm).choose_spec.2 x.1.2 x.2
        exact Sigma.ext rfl (heq_of_eq huniq.symm) }
  rw [show ({x : Σ j : Fin k, CommutingSquare k (hypercube k) i j | x.2.containsEdge e} :
      Set _).ncard = Nat.card S from (Nat.card_coe_set_eq S).symm]
  rw [← Nat.card_congr g]
  have hfin_eq : Nat.card {j : Fin k // j ≠ i} = (Finset.univ.erase i).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      ({ toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
         invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } : {j : Fin k // j ≠ i} ≃ ↑(Finset.univ.erase i))
  rw [hfin_eq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private noncomputable def segPt (u v : hypercube 3) (t : ℝ) : ℂ :=
  (1 - t) • q3PlanarVertex u + t • q3PlanarVertex v

private lemma segPt_re (u v : hypercube 3) (t : ℝ) :
    (segPt u v t).re = (1 - t) * (q3PlanarVertex u).re + t * (q3PlanarVertex v).re := by
  simp [segPt, Complex.real_smul]

private lemma segPt_im (u v : hypercube 3) (t : ℝ) :
    (segPt u v t).im = (1 - t) * (q3PlanarVertex u).im + t * (q3PlanarVertex v).im := by
  simp [segPt, Complex.real_smul]

private lemma segPt_eq_segment (u v : hypercube 3) (t : unitInterval) :
    _root_.Path.segment (q3PlanarVertex u) (q3PlanarVertex v) t = segPt u v (t : ℝ) := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, segPt]

private lemma q3_spoke_bounds {u v : hypercube 3}
    (hu0 : u.val 0 = v.val 0) (hu1 : u.val 1 = v.val 1) (h2 : u.val 2 ≠ v.val 2)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 < |(segPt u v t).re| ∧ |(segPt u v t).re| < 3 ∧
      |(segPt u v t).re| = |(segPt u v t).im| ∧
      (0 < (segPt u v t).re ↔ u.val 0 = 1) ∧
      (0 < (segPt u v t).im ↔ u.val 1 = 1) := by
  have hcoord :
      ∃ r : ℝ, 1 < r ∧ r < 3 ∧
        (segPt u v t).re = (if u.val 0 = 1 then r else -r) ∧
        (segPt u v t).im = (if u.val 1 = 1 then r else -r) := by
    rcases q3_val_zero_or_one u 2 with hu2 | hu2 <;> rcases q3_val_zero_or_one v 2 with hv2 | hv2
    · exact (h2 (hu2.trans hv2.symm)).elim
    · refine ⟨1 + 2 * t, by linarith, by linarith, ?_, ?_⟩
      · rw [segPt_re, q3PlanarVertex_re_eq u, q3PlanarVertex_re_eq v, ← hu0, hu2, hv2]
        by_cases h0 : u.val 0 = 1 <;> simp [h0] <;> ring
      · rw [segPt_im, q3PlanarVertex_im_eq u, q3PlanarVertex_im_eq v, ← hu1, hu2, hv2]
        by_cases h1 : u.val 1 = 1 <;> simp [h1] <;> ring
    · refine ⟨3 - 2 * t, by linarith, by linarith, ?_, ?_⟩
      · rw [segPt_re, q3PlanarVertex_re_eq u, q3PlanarVertex_re_eq v, ← hu0, hu2, hv2]
        by_cases h0 : u.val 0 = 1 <;> simp [h0] <;> ring
      · rw [segPt_im, q3PlanarVertex_im_eq u, q3PlanarVertex_im_eq v, ← hu1, hu2, hv2]
        by_cases h1 : u.val 1 = 1 <;> simp [h1] <;> ring
    · exact (h2 (hu2.trans hv2.symm)).elim
  obtain ⟨r, hr1, hr3, hre, him⟩ := hcoord
  rw [hre, him]
  have habs_ite : ∀ b : Prop, ∀ [Decidable b], |if b then r else -r| = r := by
    intro b _
    split_ifs
    · exact abs_of_pos (by linarith)
    · rw [abs_neg, abs_of_pos (by linarith)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [habs_ite]; exact hr1
  · rw [habs_ite]; exact hr3
  · rw [habs_ite, habs_ite]
  · split_ifs with h0
    · exact ⟨fun _ ↦ h0, fun _ ↦ by linarith⟩
    · exact ⟨fun hpos ↦ by linarith, fun h0' ↦ (h0 h0').elim⟩
  · split_ifs with h1
    · exact ⟨fun _ ↦ h1, fun _ ↦ by linarith⟩
    · exact ⟨fun hpos ↦ by linarith, fun h1' ↦ (h1 h1').elim⟩

private lemma q3_layer_edge_strict {u v : hypercube 3}
    (hadj : (oneSkeleton 3 (hypercube 3)).Adj u v)
    (b : ℕ) (hb2 : u.val 2 = b) (hv2 : v.val 2 = b) (hb : b = 0 ∨ b = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let r : ℝ := if b = 1 then 3 else 1
    ((segPt u v t).re = (q3PlanarVertex u).re ∧ |(segPt u v t).re| = r ∧
      |(segPt u v t).im| < r ∧ u.val 0 = v.val 0) ∨
    ((segPt u v t).im = (q3PlanarVertex u).im ∧ |(segPt u v t).im| = r ∧
      |(segPt u v t).re| < r ∧ u.val 1 = v.val 1) := by
  intro r
  have hr_eq_u : (if u.val 2 = 1 then (3 : ℝ) else 1) = r := by rw [hb2]
  have hr_eq_v : (if v.val 2 = 1 then (3 : ℝ) else 1) = r := by rw [hv2]
  have hr_nonneg : 0 ≤ r := by dsimp [r]; split_ifs <;> norm_num
  obtain ⟨i, hi, hrest⟩ := (oneSkeleton_cubeThree_adj_iff u v).mp hadj
  have hure : |(q3PlanarVertex u).re| = r := by rw [q3PlanarVertex_abs_re u, hr_eq_u]
  have hvre : |(q3PlanarVertex v).re| = r := by rw [q3PlanarVertex_abs_re v, hr_eq_v]
  have huim : |(q3PlanarVertex u).im| = r := by rw [q3PlanarVertex_abs_im u, hr_eq_u]
  have hvim : |(q3PlanarVertex v).im| = r := by rw [q3PlanarVertex_abs_im v, hr_eq_v]
  rw [abs_eq hr_nonneg] at hure hvre huim hvim
  fin_cases i
  · right
    have h0ne : u.val 0 ≠ v.val 0 := hi
    have h1eq : u.val 1 = v.val 1 := hrest 1 (by decide)
    have hneq_re : (q3PlanarVertex u).re ≠ (q3PlanarVertex v).re := by
      intro heq
      rcases q3_val_zero_or_one u 0 with hu0 | hu0 <;>
        rcases q3_val_zero_or_one v 0 with hv0 | hv0
      · exact h0ne (hu0.trans hv0.symm)
      · have a1 : (q3PlanarVertex u).re < 0 := (q3PlanarVertex_re_sign u).2.mpr (by omega)
        have a2 : 0 < (q3PlanarVertex v).re := (q3PlanarVertex_re_sign v).1.mpr hv0
        linarith
      · have a1 : 0 < (q3PlanarVertex u).re := (q3PlanarVertex_re_sign u).1.mpr hu0
        have a2 : (q3PlanarVertex v).re < 0 := (q3PlanarVertex_re_sign v).2.mpr (by omega)
        linarith
      · exact h0ne (hu0.trans hv0.symm)
    have him_eq : (q3PlanarVertex u).im = (q3PlanarVertex v).im := by
      rw [q3PlanarVertex_im_eq u, q3PlanarVertex_im_eq v, h1eq, hb2, hv2]
    rw [segPt_re, segPt_im, ← him_eq]
    refine ⟨by ring, ?_, ?_, h1eq⟩
    · rw [show (1 - t) * (q3PlanarVertex u).im + t * (q3PlanarVertex u).im =
          (q3PlanarVertex u).im by ring, q3PlanarVertex_abs_im u, hr_eq_u]
    · have hr_pos : 0 < r := by rcases hb with rfl | rfl <;> norm_num [r]
      rcases hure with ha | ha <;> rcases hvre with hb' | hb'
      · exact (hneq_re (ha.trans hb'.symm)).elim
      · rw [ha, hb']; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      · rw [ha, hb']; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      · exact (hneq_re (ha.trans hb'.symm)).elim
  · left
    have h1ne : u.val 1 ≠ v.val 1 := hi
    have h0eq : u.val 0 = v.val 0 := hrest 0 (by decide)
    have hneq_im : (q3PlanarVertex u).im ≠ (q3PlanarVertex v).im := by
      intro heq
      rcases q3_val_zero_or_one u 1 with hu1 | hu1 <;>
        rcases q3_val_zero_or_one v 1 with hv1 | hv1
      · exact h1ne (hu1.trans hv1.symm)
      · have a1 : (q3PlanarVertex u).im < 0 := (q3PlanarVertex_im_sign u).2.mpr (by omega)
        have a2 : 0 < (q3PlanarVertex v).im := (q3PlanarVertex_im_sign v).1.mpr hv1
        linarith
      · have a1 : 0 < (q3PlanarVertex u).im := (q3PlanarVertex_im_sign u).1.mpr hu1
        have a2 : (q3PlanarVertex v).im < 0 := (q3PlanarVertex_im_sign v).2.mpr (by omega)
        linarith
      · exact h1ne (hu1.trans hv1.symm)
    have hre_eq : (q3PlanarVertex u).re = (q3PlanarVertex v).re := by
      rw [q3PlanarVertex_re_eq u, q3PlanarVertex_re_eq v, h0eq, hb2, hv2]
    rw [segPt_re, segPt_im, ← hre_eq]
    refine ⟨by ring, ?_, ?_, h0eq⟩
    · rw [show (1 - t) * (q3PlanarVertex u).re + t * (q3PlanarVertex u).re =
          (q3PlanarVertex u).re by ring, q3PlanarVertex_abs_re u, hr_eq_u]
    · have hr_pos : 0 < r := by rcases hb with rfl | rfl <;> norm_num [r]
      rcases huim with ha | ha <;> rcases hvim with hb' | hb'
      · exact (hneq_im (ha.trans hb'.symm)).elim
      · rw [ha, hb']; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      · rw [ha, hb']; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      · exact (hneq_im (ha.trans hb'.symm)).elim
  · exfalso
    exact hi (hb2.trans hv2.symm)

private lemma q3_inner_edge_strict' {u v : hypercube 3}
    (hadj : (oneSkeleton 3 (hypercube 3)).Adj u v)
    (hu2 : u.val 2 = 0) (hv2 : v.val 2 = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((segPt u v t).re = (q3PlanarVertex u).re ∧ |(segPt u v t).re| = 1 ∧
      |(segPt u v t).im| < 1 ∧ u.val 0 = v.val 0) ∨
    ((segPt u v t).im = (q3PlanarVertex u).im ∧ |(segPt u v t).im| = 1 ∧
      |(segPt u v t).re| < 1 ∧ u.val 1 = v.val 1) := by
  simpa using q3_layer_edge_strict hadj 0 hu2 hv2 (Or.inl rfl) ht0 ht1

private lemma q3_outer_edge_strict {u v : hypercube 3}
    (hadj : (oneSkeleton 3 (hypercube 3)).Adj u v)
    (hu2 : u.val 2 = 1) (hv2 : v.val 2 = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((segPt u v t).re = (q3PlanarVertex u).re ∧ |(segPt u v t).re| = 3 ∧
      |(segPt u v t).im| < 3 ∧ u.val 0 = v.val 0) ∨
    ((segPt u v t).im = (q3PlanarVertex u).im ∧ |(segPt u v t).im| = 3 ∧
      |(segPt u v t).re| < 3 ∧ u.val 1 = v.val 1) := by
  simpa using q3_layer_edge_strict hadj 1 hu2 hv2 (Or.inr rfl) ht0 ht1

private lemma q3_edge_cases {u v : hypercube 3} (hadj : (oneSkeleton 3 (hypercube 3)).Adj u v) :
    (u.val 2 = 0 ∧ v.val 2 = 0) ∨ (u.val 2 = 1 ∧ v.val 2 = 1) ∨
      (u.val 0 = v.val 0 ∧ u.val 1 = v.val 1 ∧ u.val 2 ≠ v.val 2) := by
  obtain ⟨i, _, hrest⟩ := (oneSkeleton_cubeThree_adj_iff u v).mp hadj
  rcases q3_val_zero_or_one u 2 with hu2 | hu2 <;> rcases q3_val_zero_or_one v 2 with hv2 | hv2
  · left; exact ⟨hu2, hv2⟩
  · right; right
    have hi2 : i = 2 := by
      by_contra hne
      have := hrest 2 (Ne.symm hne)
      omega
    exact ⟨hrest 0 (by rw [hi2]; decide), hrest 1 (by rw [hi2]; decide), by omega⟩
  · right; right
    have hi2 : i = 2 := by
      by_contra hne
      have := hrest 2 (Ne.symm hne)
      omega
    exact ⟨hrest 0 (by rw [hi2]; decide), hrest 1 (by rw [hi2]; decide), by omega⟩
  · right; left; exact ⟨hu2, hv2⟩

private lemma max_abs_eq_inner {z : ℂ} (h1 : (|z.re| = 1 ∧ |z.im| < 1) ∨
    (|z.im| = 1 ∧ |z.re| < 1)) : max |z.re| |z.im| = 1 := by
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [max_eq_left (ha ▸ hb.le), ha]
  · rw [max_eq_right (ha ▸ hb.le), ha]

private lemma max_abs_eq_outer {z : ℂ} (h1 : (|z.re| = 3 ∧ |z.im| < 3) ∨
    (|z.im| = 3 ∧ |z.re| < 3)) : max |z.re| |z.im| = 3 := by
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [max_eq_left (ha ▸ hb.le), ha]
  · rw [max_eq_right (ha ▸ hb.le), ha]

private lemma q3_edge_notMem_vertex {u v : hypercube 3}
    (hadj : (oneSkeleton 3 (hypercube 3)).Adj u v) (w : hypercube 3) :
    q3PlanarVertex w ∉ _root_.Path.segment (q3PlanarVertex u) (q3PlanarVertex v) ''
      Set.Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ht, htw⟩
  rw [segPt_eq_segment] at htw
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hw_eq : |(q3PlanarVertex w).re| = |(q3PlanarVertex w).im| := by
    rw [q3PlanarVertex_abs_re w, q3PlanarVertex_abs_im w]
  have hz_eq : |(segPt u v t).re| = |(segPt u v t).im| := by rw [htw]; exact hw_eq
  rcases q3_edge_cases hadj with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ | ⟨hu0, hu1, h2⟩
  · rcases q3_inner_edge_strict' hadj hu2 hv2 ht0 ht1 with ⟨_, hre, him, _⟩ | ⟨_, him, hre, _⟩
    · linarith
    · linarith
  · rcases q3_outer_edge_strict hadj hu2 hv2 ht0 ht1 with ⟨_, hre, him, _⟩ | ⟨_, him, hre, _⟩
    · linarith
    · linarith
  · obtain ⟨h1, h3, _⟩ := q3_spoke_bounds hu0 hu1 h2 ht0 ht1
    have hre_w : |(segPt u v t).re| = |(q3PlanarVertex w).re| := by rw [htw]
    rw [hre_w, q3PlanarVertex_abs_re w] at h1 h3
    split_ifs at h1 h3 <;> linarith

private lemma q3_same_layer_eq {u v u' v' : hypercube 3}
    (hu2 : u.val 2 = u'.val 2) (hv2 : v.val 2 = u.val 2) (hv2' : v'.val 2 = u'.val 2)
    (hu0 : u.val 0 = v.val 0) (hu0' : u'.val 0 = v'.val 0)
    (h1ne : u.val 1 ≠ v.val 1) (h1ne' : u'.val 1 ≠ v'.val 1)
    (hre : (q3PlanarVertex u).re = (q3PlanarVertex u').re) :
    s(u, v) = s(u', v') := by
  have h0eq : u.val 0 = u'.val 0 := by
    rcases q3_val_zero_or_one u 0 with h | h <;> rcases q3_val_zero_or_one u' 0 with h' | h'
    · exact h.trans h'.symm
    · exfalso; have := (q3PlanarVertex_re_sign u).2.mpr (by omega)
      have := (q3PlanarVertex_re_sign u').1.mpr h'; linarith
    · exfalso; have := (q3PlanarVertex_re_sign u).1.mpr h
      have := (q3PlanarVertex_re_sign u').2.mpr (by omega); linarith
    · exact h.trans h'.symm
  have hsame : ∀ a b : hypercube 3, a.val 0 = u.val 0 → a.val 2 = u.val 2 →
      b.val 0 = u.val 0 → b.val 2 = u.val 2 → a.val 1 ≠ b.val 1 →
      s(a, b) = s(u, v) := by
    intro a b ha0 ha2 hb0 hb2 hab1
    have hset : ∀ x : hypercube 3, x.val 0 = u.val 0 → x.val 2 = u.val 2 →
        x = u ∨ x = v := fun x hx0 hx2 ↦ by
      rcases q3_val_zero_or_one x 1 with hx1 | hx1 <;>
        rcases q3_val_zero_or_one u 1 with hu1 | hu1 <;>
        rcases q3_val_zero_or_one v 1 with hv1 | hv1
      · left; exact q3_ext hx0 (hx1.trans hu1.symm) hx2
      · left; exact q3_ext hx0 (hx1.trans hu1.symm) hx2
      · right; exact q3_ext (hx0.trans hu0) (hx1.trans hv1.symm) (hx2.trans hv2.symm)
      · exact (h1ne (hu1.trans hv1.symm)).elim
      · exact (h1ne (hu1.trans hv1.symm)).elim
      · right; exact q3_ext (hx0.trans hu0) (hx1.trans hv1.symm) (hx2.trans hv2.symm)
      · left; exact q3_ext hx0 (hx1.trans hu1.symm) hx2
      · left; exact q3_ext hx0 (hx1.trans hu1.symm) hx2
    rcases hset a ha0 ha2 with rfl | rfl <;> rcases hset b hb0 hb2 with rfl | rfl
    · exact (hab1 rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab1 rfl).elim
  exact (hsame u' v' h0eq.symm hu2.symm (hu0'.symm.trans h0eq.symm)
    (hv2'.trans hu2.symm) h1ne').symm

private lemma q3_same_layer_eq_im {u v u' v' : hypercube 3}
    (hu2 : u.val 2 = u'.val 2) (hv2 : v.val 2 = u.val 2) (hv2' : v'.val 2 = u'.val 2)
    (hu1 : u.val 1 = v.val 1) (hu1' : u'.val 1 = v'.val 1)
    (h0ne : u.val 0 ≠ v.val 0) (h0ne' : u'.val 0 ≠ v'.val 0)
    (him : (q3PlanarVertex u).im = (q3PlanarVertex u').im) :
    s(u, v) = s(u', v') := by
  have h1eq : u.val 1 = u'.val 1 := by
    rcases q3_val_zero_or_one u 1 with h | h <;> rcases q3_val_zero_or_one u' 1 with h' | h'
    · exact h.trans h'.symm
    · exfalso; have := (q3PlanarVertex_im_sign u).2.mpr (by omega)
      have := (q3PlanarVertex_im_sign u').1.mpr h'; linarith
    · exfalso; have := (q3PlanarVertex_im_sign u).1.mpr h
      have := (q3PlanarVertex_im_sign u').2.mpr (by omega); linarith
    · exact h.trans h'.symm
  have hsame : ∀ a b : hypercube 3, a.val 1 = u.val 1 → a.val 2 = u.val 2 →
      b.val 1 = u.val 1 → b.val 2 = u.val 2 → a.val 0 ≠ b.val 0 →
      s(a, b) = s(u, v) := by
    intro a b ha1 ha2 hb1 hb2 hab0
    have hset : ∀ x : hypercube 3, x.val 1 = u.val 1 → x.val 2 = u.val 2 →
        x = u ∨ x = v := fun x hx1 hx2 ↦ by
      rcases q3_val_zero_or_one x 0 with hx0 | hx0 <;>
        rcases q3_val_zero_or_one u 0 with hu0 | hu0 <;>
        rcases q3_val_zero_or_one v 0 with hv0 | hv0
      · left; exact q3_ext (hx0.trans hu0.symm) hx1 hx2
      · left; exact q3_ext (hx0.trans hu0.symm) hx1 hx2
      · right; exact q3_ext (hx0.trans hv0.symm) (hx1.trans hu1) (hx2.trans hv2.symm)
      · exact (h0ne (hu0.trans hv0.symm)).elim
      · exact (h0ne (hu0.trans hv0.symm)).elim
      · right; exact q3_ext (hx0.trans hv0.symm) (hx1.trans hu1) (hx2.trans hv2.symm)
      · left; exact q3_ext (hx0.trans hu0.symm) hx1 hx2
      · left; exact q3_ext (hx0.trans hu0.symm) hx1 hx2
    rcases hset a ha1 ha2 with rfl | rfl <;> rcases hset b hb1 hb2 with rfl | rfl
    · exact (hab0 rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab0 rfl).elim
  exact (hsame u' v' h1eq.symm hu2.symm (hu1'.symm.trans h1eq.symm)
    (hv2'.trans hu2.symm) h0ne').symm

private lemma q3_edges_disjoint {u v u' v' : hypercube 3}
    (h : (oneSkeleton 3 (hypercube 3)).Adj u v)
    (h' : (oneSkeleton 3 (hypercube 3)).Adj u' v') (hne : s(u, v) ≠ s(u', v')) :
    Disjoint (_root_.Path.segment (q3PlanarVertex u) (q3PlanarVertex v) '' Set.Ioo 0 1)
      (_root_.Path.segment (q3PlanarVertex u') (q3PlanarVertex v') '' Set.Ioo 0 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨s, hs, hsz⟩ ⟨t, ht, htz⟩
  rw [segPt_eq_segment] at hsz htz
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hz_eq : segPt u v s = segPt u' v' t := hsz.trans htz.symm
  have hre_eq := congrArg Complex.re hz_eq
  have him_eq := congrArg Complex.im hz_eq
  rcases q3_edge_cases h with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ | ⟨hu0, hu1, h2⟩ <;>
    rcases q3_edge_cases h' with ⟨hu2', hv2'⟩ | ⟨hu2', hv2'⟩ | ⟨hu0', hu1', h2'⟩
  · have hA := q3_inner_edge_strict' h hu2 hv2 hs0 hs1
    have hB := q3_inner_edge_strict' h' hu2' hv2' ht0 ht1
    rcases hA with ⟨hreA, hre_absA, him_ltA, h0A⟩ | ⟨himA, him_absA, hre_ltA, h1A⟩ <;>
      rcases hB with ⟨hreB, hre_absB, him_ltB, h0B⟩ | ⟨himB, him_absB, hre_ltB, h1B⟩
    · apply hne
      have h1ne : u.val 1 ≠ v.val 1 := fun h1eq ↦ h.ne (q3_ext h0A h1eq (hu2.trans hv2.symm))
      have h1ne' : u'.val 1 ≠ v'.val 1 :=
        fun h1eq ↦ h'.ne (q3_ext h0B h1eq (hu2'.trans hv2'.symm))
      exact q3_same_layer_eq (hu2.trans hu2'.symm) (hv2.trans hu2.symm)
        (hv2'.trans hu2'.symm) h0A h0B h1ne h1ne' (hreA.symm.trans (hre_eq.trans hreB))
    · rw [hre_eq] at hre_absA; linarith
    · rw [← hre_eq] at hre_absB; linarith
    · apply hne
      have h0ne : u.val 0 ≠ v.val 0 := fun h0eq ↦ h.ne (q3_ext h0eq h1A (hu2.trans hv2.symm))
      have h0ne' : u'.val 0 ≠ v'.val 0 :=
        fun h0eq ↦ h'.ne (q3_ext h0eq h1B (hu2'.trans hv2'.symm))
      exact q3_same_layer_eq_im (hu2.trans hu2'.symm) (hv2.trans hu2.symm)
        (hv2'.trans hu2'.symm) h1A h1B h0ne h0ne' (himA.symm.trans (him_eq.trans himB))
  · have hA := q3_inner_edge_strict' h hu2 hv2 hs0 hs1
    have hB := q3_outer_edge_strict h' hu2' hv2' ht0 ht1
    have hmA := max_abs_eq_inner (hA.imp (fun x ↦ ⟨x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.2.1, x.2.2.1⟩))
    have hmB := max_abs_eq_outer (hB.imp (fun x ↦ ⟨x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.2.1, x.2.2.1⟩))
    rw [hre_eq, him_eq] at hmA
    linarith
  · have hA := q3_inner_edge_strict' h hu2 hv2 hs0 hs1
    have hmA := max_abs_eq_inner (hA.imp (fun x ↦ ⟨x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.2.1, x.2.2.1⟩))
    obtain ⟨h1, _, habs, _⟩ := q3_spoke_bounds hu0' hu1' h2' ht0 ht1
    have hmB : max |(segPt u' v' t).re| |(segPt u' v' t).im| = |(segPt u' v' t).re| := by
      rw [← habs, max_self]
    rw [← hre_eq, ← him_eq, hmA] at hmB
    rw [← hre_eq] at h1
    linarith
  · have hA := q3_outer_edge_strict h hu2 hv2 hs0 hs1
    have hB := q3_inner_edge_strict' h' hu2' hv2' ht0 ht1
    have hmA := max_abs_eq_outer (hA.imp (fun x ↦ ⟨x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.2.1, x.2.2.1⟩))
    have hmB := max_abs_eq_inner (hB.imp (fun x ↦ ⟨x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.2.1, x.2.2.1⟩))
    rw [hre_eq, him_eq] at hmA
    linarith
  · have hA := q3_outer_edge_strict h hu2 hv2 hs0 hs1
    have hB := q3_outer_edge_strict h' hu2' hv2' ht0 ht1
    rcases hA with ⟨hreA, hre_absA, him_ltA, h0A⟩ | ⟨himA, him_absA, hre_ltA, h1A⟩ <;>
      rcases hB with ⟨hreB, hre_absB, him_ltB, h0B⟩ | ⟨himB, him_absB, hre_ltB, h1B⟩
    · apply hne
      have h1ne : u.val 1 ≠ v.val 1 := fun h1eq ↦ h.ne (q3_ext h0A h1eq (hu2.trans hv2.symm))
      have h1ne' : u'.val 1 ≠ v'.val 1 :=
        fun h1eq ↦ h'.ne (q3_ext h0B h1eq (hu2'.trans hv2'.symm))
      exact q3_same_layer_eq (hu2.trans hu2'.symm) (hv2.trans hu2.symm)
        (hv2'.trans hu2'.symm) h0A h0B h1ne h1ne' (hreA.symm.trans (hre_eq.trans hreB))
    · rw [hre_eq] at hre_absA; linarith
    · rw [← hre_eq] at hre_absB; linarith
    · apply hne
      have h0ne : u.val 0 ≠ v.val 0 := fun h0eq ↦ h.ne (q3_ext h0eq h1A (hu2.trans hv2.symm))
      have h0ne' : u'.val 0 ≠ v'.val 0 :=
        fun h0eq ↦ h'.ne (q3_ext h0eq h1B (hu2'.trans hv2'.symm))
      exact q3_same_layer_eq_im (hu2.trans hu2'.symm) (hv2.trans hu2.symm)
        (hv2'.trans hu2'.symm) h1A h1B h0ne h0ne' (himA.symm.trans (him_eq.trans himB))
  · have hA := q3_outer_edge_strict h hu2 hv2 hs0 hs1
    have hmA := max_abs_eq_outer (hA.imp (fun x ↦ ⟨x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.2.1, x.2.2.1⟩))
    obtain ⟨_, h3, habs, _⟩ := q3_spoke_bounds hu0' hu1' h2' ht0 ht1
    have hmB : max |(segPt u' v' t).re| |(segPt u' v' t).im| = |(segPt u' v' t).re| := by
      rw [← habs, max_self]
    rw [← hre_eq, ← him_eq, hmA] at hmB
    rw [← hre_eq] at h3
    linarith
  · have hB := q3_inner_edge_strict' h' hu2' hv2' ht0 ht1
    have hmB := max_abs_eq_inner (hB.imp (fun x ↦ ⟨x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.2.1, x.2.2.1⟩))
    obtain ⟨h1, _, habs, _⟩ := q3_spoke_bounds hu0 hu1 h2 hs0 hs1
    have hmA : max |(segPt u v s).re| |(segPt u v s).im| = |(segPt u v s).re| := by
      rw [← habs, max_self]
    rw [hre_eq, him_eq, hmB] at hmA
    rw [hre_eq] at h1
    linarith
  · have hB := q3_outer_edge_strict h' hu2' hv2' ht0 ht1
    have hmB := max_abs_eq_outer (hB.imp (fun x ↦ ⟨x.2.1, x.2.2.1⟩) (fun x ↦ ⟨x.2.1, x.2.2.1⟩))
    obtain ⟨_, h3, habs, _⟩ := q3_spoke_bounds hu0 hu1 h2 hs0 hs1
    have hmA : max |(segPt u v s).re| |(segPt u v s).im| = |(segPt u v s).re| := by
      rw [← habs, max_self]
    rw [hre_eq, him_eq, hmB] at hmA
    rw [hre_eq] at h3
    linarith
  · obtain ⟨_, _, _, h0A, h1A⟩ := q3_spoke_bounds hu0 hu1 h2 hs0 hs1
    obtain ⟨_, _, _, h0B, h1B⟩ := q3_spoke_bounds hu0' hu1' h2' ht0 ht1
    have h0eq : u.val 0 = u'.val 0 := by
      rcases q3_val_zero_or_one u 0 with h0 | h0 <;> rcases q3_val_zero_or_one u' 0 with h0' | h0'
      · exact h0.trans h0'.symm
      · exfalso
        have hpos : 0 < (segPt u' v' t).re := h0B.mpr h0'
        rw [← hre_eq] at hpos
        have := h0A.mp hpos; omega
      · exfalso
        have hpos : 0 < (segPt u v s).re := h0A.mpr h0
        rw [hre_eq] at hpos
        have := h0B.mp hpos; omega
      · exact h0.trans h0'.symm
    have h1eq : u.val 1 = u'.val 1 := by
      rcases q3_val_zero_or_one u 1 with h1 | h1 <;> rcases q3_val_zero_or_one u' 1 with h1' | h1'
      · exact h1.trans h1'.symm
      · exfalso
        have hpos : 0 < (segPt u' v' t).im := h1B.mpr h1'
        rw [← him_eq] at hpos
        have := h1A.mp hpos; omega
      · exfalso
        have hpos : 0 < (segPt u v s).im := h1A.mpr h1
        rw [him_eq] at hpos
        have := h1B.mp hpos; omega
      · exact h1.trans h1'.symm
    have hset : ∀ a : hypercube 3, a.val 0 = u.val 0 → a.val 1 = u.val 1 →
        a = u ∨ a = v := fun a ha0 ha1 ↦ by
      rcases q3_val_zero_or_one a 2 with ha2 | ha2 <;>
        rcases q3_val_zero_or_one u 2 with hu2 | hu2 <;>
        rcases q3_val_zero_or_one v 2 with hv2 | hv2
      · left; exact q3_ext ha0 ha1 (ha2.trans hu2.symm)
      · left; exact q3_ext ha0 ha1 (ha2.trans hu2.symm)
      · right; exact q3_ext (ha0.trans hu0) (ha1.trans hu1) (ha2.trans hv2.symm)
      · exact (h2 (hu2.trans hv2.symm)).elim
      · exact (h2 (hu2.trans hv2.symm)).elim
      · right; exact q3_ext (ha0.trans hu0) (ha1.trans hu1) (ha2.trans hv2.symm)
      · left; exact q3_ext ha0 ha1 (ha2.trans hu2.symm)
      · left; exact q3_ext ha0 ha1 (ha2.trans hu2.symm)
    apply hne
    rcases hset u' h0eq.symm h1eq.symm with rfl | rfl <;>
      rcases hset v' (hu0'.symm.trans h0eq.symm) (hu1'.symm.trans h1eq.symm) with rfl | rfl
    · exact (h'.ne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (h'.ne rfl).elim

/-- The $1$-skeleton of the $3$-cube $k$-graph $Q_3 = \Omega_{3, \mathbf{1}}$ admits an
explicit straight-line topological planar drawing in `ℂ` via `q3PlanarVertex` and is therefore
topologically planar under standard Lean axioms. -/
theorem isTopologicallyPlanar_oneSkeleton_cubeThree :
    (oneSkeleton 3 (hypercube 3)).IsTopologicallyPlanar := by
  classical
  refine SimpleGraph.IsPlanarDrawing.of_unsymmetrized injective_q3PlanarVertex
    (fun u v _ ↦ _root_.Path.segment (q3PlanarVertex u) (q3PlanarVertex v))
    (fun u v h ↦ _root_.Path.segment_injective_of_ne (injective_q3PlanarVertex.ne h.ne))
    (fun _ _ h w ↦ q3_edge_notMem_vertex h w)
    (fun _ _ _ _ h h' hne ↦ q3_edges_disjoint h h' hne)

end OmegaBox

end OmegaBoxSection

end KGraph

end PaperLib.CategoryTheory

end
