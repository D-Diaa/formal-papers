module

public import PaperLib.Analysis.MetricGraph.Metric
public import PaperLib.Analysis.MetricGraph.IntrinsicCechNerve

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Segment-Walk Winding Chains, Dyadic Subdivision, and Quarter-Length Čech Kernel

Intrinsic Čech winding theory on metric multigraphs over `ZMod 2`:

1. **Segment-walk winding chains** (`segWalkSignedWinding`, `segWalkWinding`): signed integer
   crossing count along bounded edges, modulo-`2` reduction into `BEdge → ZMod 2`, boundary
   telescoping, cycle-space membership, length bound, and short-loop uniqueness.
2. **Dyadic edge-subdivision homomorphism** (`dyadicSubdivDepth`, `edgeSubdivChain`,
   `intrinsicCechSubdivMap`): the canonical map
   $\Psi_r : Z_1(\mathcal{G}; \mathbb{F}_2) \to H_1(\check{C}_r(\mathcal{G}); \mathbb{F}_2)$
   ($r > 0$), scale-inclusion naturality $i_*^{r_1, r_2} \circ \Psi_{r_1} = \Psi_{r_2}$, and
   `CombIso` naturality.
3. **Eulerian subcycle extraction** (`exists_closed_walk_subset_chainSupport`,
   `mem_span_walk_toChain_of_chainLength_le`): decomposing any cycle of length $\le L$ into closed
   combinatorial walks of length $\le L$.
4. **Quarter-length killing & sharp kernel** (`intrinsicCechSubdivMap_walk_toChain_eq_zero_of_le`,
   `ker_intrinsicCechSubdivMap_le`, `ker_intrinsicCechSubdivMap_eq`,
   `injective_intrinsicCechSubdivMap_of_four_mul_lt`):
   $\ker(\Psi_r) = \mathrm{span}_{\mathbb{F}_2}\{z \in Z_1(\mathcal{G}; \mathbb{F}_2) :
   \ell(z) \le 4 r\}$, witnessed on the single-loop metric graph of perimeter `4`.

## Main declarations

- `MetricGraph.segWalkSignedWinding`, `MetricGraph.segWalkWinding`,
  `MetricGraph.edgeBoundary_segWalkWinding`, `MetricGraph.segWalkWinding_mem_cycleSpace`,
  `MetricGraph.chainLength_segWalkWinding_le`, `MetricGraph.segWalkWinding_eq_of_length_add_lt`
- `MetricGraph.cechStep1`, `MetricGraph.dyadicSubdivDepth`, `MetricGraph.edgeSubdivChainAt`,
  `MetricGraph.edgeSubdivChain`, `MetricGraph.edgeSubdivLinearMap`,
  `MetricGraph.intrinsicCechSubdivMap`,
  `MetricGraph.intrinsicCechH1Map_comp_intrinsicCechSubdivMap`,
  `MetricGraph.intrinsicCechH1IsoOfIsometryEquiv_comp_intrinsicCechSubdivMap`
- `MetricGraph.exists_closed_walk_subset_chainSupport`,
  `MetricGraph.mem_span_walk_toChain_of_chainLength_le`
- `MetricGraph.intrinsicCechSubdivMap_walk_toChain_eq_zero_of_le`,
  `MetricGraph.ker_intrinsicCechSubdivMap_le`, `MetricGraph.ker_intrinsicCechSubdivMap_eq`,
  `MetricGraph.injective_intrinsicCechSubdivMap_of_four_mul_lt`,
  `MetricGraph.exists_unitLoop4_intrinsicCechSubdivMap_witness`
-/

@[expose] public section

namespace MetricGraph

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a : M) :
    a + a = 0 := by
  rw [show a + a = ((1 : ZMod 2) + 1) • a by rw [add_smul, one_smul],
    show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private lemma zmod2_sub_eq_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a b : M) :
    a - b = a + b := by
  rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_left (zmod2_add_self b)).symm]

private lemma zmod2_cancel_mid {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a b x m y : M) :
    (a + (x + m)) + (b + (m + y)) = (a + b) + (x + y) := by
  calc (a + (x + m)) + (b + (m + y)) = (a + b) + (x + y) + (m + m) := by abel
    _ = (a + b) + (x + y) := by rw [zmod2_add_self, add_zero]

/-! ### 1. Segment-Walk Winding Chains -/

section SegWalkWinding
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

/-- Signed integer crossing count $w_e(p) \in \mathbb{Z}$ along bounded edge `e`, counting steps
arriving at `G.edgeLen e` positively and steps departing `G.edgeLen e` negatively. -/
noncomputable def segWalkSignedWinding (e : BEdge) : ∀ {x y : G.Point}, G.SegWalk x y → ℤ
  | _, _, .nil _ => 0
  | _, _, .edgeSeg e' s t _ _ p => by
    classical
    exact (if e' = e then
        (if t = G.edgeLen e then (1 : ℤ) else 0) - (if s = G.edgeLen e then 1 else 0)
      else 0) + segWalkSignedWinding e p
  | _, _, .raySeg _ _ _ _ _ p => segWalkSignedWinding e p

lemma segWalkSignedWinding_def [DecidableEq BEdge] (e : BEdge) [DecidablePred (· = G.edgeLen e)]
    {x y : G.Point} (p : G.SegWalk x y) :
    segWalkSignedWinding e p = match p with
      | .nil _ => 0
      | .edgeSeg e' s t _ _ q =>
        (if e' = e then
          (if t = G.edgeLen e then (1 : ℤ) else 0) - (if s = G.edgeLen e then 1 else 0)
        else 0) + segWalkSignedWinding e q
      | .raySeg _ _ _ _ _ q => segWalkSignedWinding e q := by
  classical cases p with
  | nil _ | raySeg _ _ _ _ _ _ => rfl
  | edgeSeg _ _ _ _ _ _ => dsimp only [segWalkSignedWinding]; split_ifs <;> rfl

@[simp, grind =] lemma segWalkSignedWinding_nil (e : BEdge) (x : G.Point) :
    segWalkSignedWinding e (SegWalk.nil (G := G) x) = 0 := rfl

@[simp, grind =] lemma segWalkSignedWinding_cast (e : BEdge) {x x' y y' : G.Point}
    (p : G.SegWalk x y) (hx : x = x') (hy : y = y') :
    segWalkSignedWinding e (p.cast hx hy) = segWalkSignedWinding e p := by subst hx; subst hy; rfl

@[simp, grind =] lemma segWalkSignedWinding_raySeg (e : BEdge) (r : Ray) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {z : G.Point} (p : G.SegWalk (G.rayMap r t) z) :
    segWalkSignedWinding e (SegWalk.raySeg r s t hs ht p) = segWalkSignedWinding e p := rfl

@[simp, grind =] lemma segWalkSignedWinding_append (e : BEdge) {x y z : G.Point}
    (p : G.SegWalk x y) (q : G.SegWalk y z) :
    segWalkSignedWinding e (p.append q) = segWalkSignedWinding e p + segWalkSignedWinding e q := by
  induction p with
  | nil _ => simp
  | edgeSeg _ _ _ _ _ _ ih =>
    rw [SegWalk.edgeSeg_append, segWalkSignedWinding, segWalkSignedWinding, ih, add_assoc]
  | raySeg _ _ _ _ _ _ ih =>
    rw [SegWalk.raySeg_append, segWalkSignedWinding_raySeg, segWalkSignedWinding_raySeg, ih]

@[simp, grind =] lemma segWalkSignedWinding_reverse (e : BEdge) {x y : G.Point}
    (p : G.SegWalk x y) : segWalkSignedWinding e p.reverse = -segWalkSignedWinding e p := by
  classical
  induction p with
  | nil _ => simp
  | edgeSeg _ _ _ _ _ _ ih =>
    rw [SegWalk.reverse_def, segWalkSignedWinding_append, ih]
    simp only [segWalkSignedWinding, add_zero]; split_ifs <;> omega
  | raySeg _ _ _ _ _ _ ih =>
    rw [SegWalk.reverse_def, segWalkSignedWinding_append, ih, segWalkSignedWinding_raySeg,
      segWalkSignedWinding_raySeg, segWalkSignedWinding_nil, add_zero]

/-- Modulo-`2` winding `1`-chain $\varpi(p) \in \mathbb{F}_2^{\mathcal{E}_{\mathrm{b}}}$ of a
piecewise segment walk `p : G.SegWalk x y`. -/
noncomputable def segWalkWinding {x y : G.Point} (p : G.SegWalk x y) : BEdge → ZMod 2 :=
  fun e ↦ (segWalkSignedWinding e p : ZMod 2)

lemma segWalkWinding_def {x y : G.Point} (p : G.SegWalk x y) (e : BEdge) :
    segWalkWinding p e = (segWalkSignedWinding e p : ZMod 2) := rfl

@[simp, grind =] lemma segWalkWinding_nil (x : G.Point) :
    segWalkWinding (SegWalk.nil (G := G) x) = 0 := by ext e; simp [segWalkWinding]

@[simp, grind =] lemma segWalkWinding_cast {x x' y y' : G.Point} (p : G.SegWalk x y)
    (hx : x = x') (hy : y = y') : segWalkWinding (p.cast hx hy) = segWalkWinding p := by
  subst hx; subst hy; rfl

@[simp, grind =] lemma segWalkWinding_append {x y z : G.Point} (p : G.SegWalk x y)
    (q : G.SegWalk y z) : segWalkWinding (p.append q) = segWalkWinding p + segWalkWinding q := by
  ext e; simp [segWalkWinding]

@[simp, grind =] lemma segWalkWinding_reverse {x y : G.Point} (p : G.SegWalk x y) :
    segWalkWinding p.reverse = segWalkWinding p := by
  ext e; simp [segWalkWinding, CharTwo.neg_eq]

private lemma segWalkWinding_edgeSeg (e : BEdge) {s t : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e))
    (ht : t ∈ Set.Icc 0 (G.edgeLen e)) {z : G.Point} (q : G.SegWalk (G.edgeMap e t) z)
    [Decidable (s = G.edgeLen e)] [Decidable (t = G.edgeLen e)] :
    segWalkWinding (SegWalk.edgeSeg e s t hs ht q) =
      ((if t = G.edgeLen e then (1 : ZMod 2) else 0) +
        (if s = G.edgeLen e then 1 else 0)) • singleChain e + segWalkWinding q := by
  classical
  ext e'
  rw [segWalkWinding_def, segWalkSignedWinding_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_add, ← segWalkWinding_def]
  by_cases he : e = e'
  · subst he; simp only [↓reduceIte, Int.cast_sub, singleChain_self, mul_one]
    congr 1; split_ifs <;> decide
  · simp [he, singleChain_of_ne (Ne.symm he)]

/-- On any combinatorial walk `p : G.Walk u v`, the winding chain of `p.toSegWalk` coincides with
the modulo-`2` walk chain `p.toChain`. -/
@[simp, grind =] theorem segWalkWinding_walk_toSegWalk {u v : V} (p : G.Walk u v) :
    segWalkWinding p.toSegWalk = p.toChain := by
  classical
  induction p with
  | nil _ => simp [Walk.toSegWalk_nil]
  | consFwd e _ _ q ih | consBwd e _ _ q ih =>
    change segWalkWinding (SegWalk.cast _ _ _) = _
    rw [segWalkWinding_cast, segWalkWinding_edgeSeg, segWalkWinding_cast, ih]
    simp [(G.edgeLen_pos e).ne, add_comm]

private lemma anchorVertex_edgeMap (e : BEdge) {u : ℝ} (hu : u ∈ Set.Icc 0 (G.edgeLen e)) :
    (G.edgeMap e u).anchorVertex =
      by classical exact if u = G.edgeLen e then G.tgt e else G.src e := by
  classical
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · simp [G.edgeMap_edgeLen]
  · rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp [G.edgeMap_zero, hlt.ne]
    · simp [G.edgeMap_of_mem_Ioo e ⟨hpos, hlt⟩, hlt.ne]

private lemma anchorVertex_rayMap (r : Ray) {u : ℝ} (hu : 0 ≤ u) :
    (G.rayMap r u).anchorVertex = G.rayOrigin r := by
  rcases eq_or_lt_of_le hu with rfl | hpos <;> simp [G.rayMap_zero, G.rayMap_of_pos, *]

/-- Exact incidence boundary of `segWalkWinding p`: for every segment walk `p : G.SegWalk x y`,
$\partial_1(\varpi(p)) = e_{v(x)} + e_{v(y)}$ where $v(x)$ is `Point.anchorVertex x`. -/
theorem edgeBoundary_segWalkWinding [Fintype BEdge] {x y : G.Point} (p : G.SegWalk x y) :
    G.edgeBoundary (segWalkWinding p) =
      Finsupp.single x.anchorVertex 1 + Finsupp.single y.anchorVertex 1 := by
  classical
  induction p with
  | nil _ => rw [segWalkWinding_nil, map_zero]; exact (zmod2_add_self _).symm
  | edgeSeg e s t hs ht q ih =>
    rw [segWalkWinding_edgeSeg, map_add, map_smul, G.edgeBoundary_singleChain, ih]
    have hstep : ((if t = G.edgeLen e then (1 : ZMod 2) else 0) +
          (if s = G.edgeLen e then 1 else 0)) •
        (Finsupp.single (G.src e) (1 : ZMod 2) + Finsupp.single (G.tgt e) 1) =
        Finsupp.single (G.edgeMap e s).anchorVertex 1 +
          Finsupp.single (G.edgeMap e t).anchorVertex 1 := by
      rw [anchorVertex_edgeMap e hs, anchorVertex_edgeMap e ht]
      by_cases ht' : t = G.edgeLen e <;> by_cases hs' : s = G.edgeLen e <;>
        simp [ht', hs', add_comm, zmod2_add_self]
    rw [hstep, show ∀ a b c : V →₀ ZMod 2, (a + b) + (b + c) = a + c + (b + b) by intros; abel,
      zmod2_add_self, add_zero]
  | raySeg r s t hs ht q ih =>
    rw [show segWalkWinding (SegWalk.raySeg r s t hs ht q) = segWalkWinding q from rfl,
      ih, anchorVertex_rayMap r hs, anchorVertex_rayMap r ht]

/-- Every closed segment walk `p : G.SegWalk x x` defines a binary cycle in `G.cycleSpace`. -/
theorem segWalkWinding_mem_cycleSpace [Fintype BEdge] {x : G.Point} (p : G.SegWalk x x) :
    segWalkWinding p ∈ G.cycleSpace := by
  rw [G.mem_cycleSpace_iff, edgeBoundary_segWalkWinding]; ext v; exact CharTwo.add_self_eq_zero _

private noncomputable def edgeCoord (G : MetricGraph V BEdge Ray) (e : BEdge) : G.Point → ℝ
  | .vertex _ | .ray _ _ => 0
  | .edge e' t => by classical exact if e' = e then t.1 else 0

private lemma edgeCoord_edgeMap (e e' : BEdge) {u : ℝ} (hu : u ∈ Set.Icc 0 (G.edgeLen e')) :
    edgeCoord G e (G.edgeMap e' u) = by
      classical exact if e' = e then
        u - (if u = G.edgeLen e' then (1 : ℝ) else 0) * G.edgeLen e' else 0 := by
  classical
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · simp [G.edgeMap_edgeLen, edgeCoord]
  · rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp [G.edgeMap_zero, edgeCoord, (G.edgeLen_pos e').ne]
    · simp [G.edgeMap_of_mem_Ioo e' ⟨hpos, hlt⟩, edgeCoord, hlt.ne]

private lemma edgeCoord_rayMap (e : BEdge) (r : Ray) {u : ℝ} (hu : 0 ≤ u) :
    edgeCoord G e (G.rayMap r u) = 0 := by
  rcases eq_or_lt_of_le hu with rfl | hpos <;> simp [G.rayMap_zero, G.rayMap_of_pos, edgeCoord, *]

private noncomputable def segWalkSignedDisp (e : BEdge) : ∀ {x y : G.Point}, G.SegWalk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .edgeSeg e' s t _ _ p => by
    classical exact (if e' = e then t - s else 0) + segWalkSignedDisp e p
  | _, _, .raySeg _ _ _ _ _ p => segWalkSignedDisp e p

private noncomputable def segWalkEdgeLen (e : BEdge) : ∀ {x y : G.Point}, G.SegWalk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .edgeSeg e' s t _ _ p => by
    classical exact (if e' = e then |t - s| else 0) + segWalkEdgeLen e p
  | _, _, .raySeg _ _ _ _ _ p => segWalkEdgeLen e p

private lemma segWalkEdgeLen_nonneg (e : BEdge) {x y : G.Point} (p : G.SegWalk x y) :
    0 ≤ segWalkEdgeLen e p := by
  classical induction p with
  | nil _ => exact le_rfl
  | edgeSeg _ s t _ _ _ ih => dsimp [segWalkEdgeLen]; split_ifs <;> linarith [abs_nonneg (t - s)]
  | raySeg _ _ _ _ _ _ ih => exact ih

private lemma segWalkEdgeLen_le_length (e : BEdge) {x y : G.Point} (p : G.SegWalk x y) :
    segWalkEdgeLen e p ≤ p.length := by
  classical induction p with
  | nil _ => exact le_rfl
  | edgeSeg _ s t _ _ _ ih =>
    dsimp [segWalkEdgeLen, SegWalk.length_edgeSeg]; split_ifs <;> linarith [abs_nonneg (t - s)]
  | raySeg _ _ _ _ _ _ ih => exact ih.trans (le_add_of_nonneg_left (abs_nonneg _))

private lemma abs_segWalkSignedDisp_le (e : BEdge) {x y : G.Point} (p : G.SegWalk x y) :
    |segWalkSignedDisp e p| ≤ segWalkEdgeLen e p := by
  classical induction p with
  | nil _ => simp [segWalkSignedDisp, segWalkEdgeLen]
  | edgeSeg _ _ _ _ _ _ ih =>
    dsimp [segWalkSignedDisp, segWalkEdgeLen]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih); split_ifs <;> simp
  | raySeg _ _ _ _ _ _ ih => exact ih

private lemma sum_segWalkEdgeLen_le [Fintype BEdge] {x y : G.Point} (p : G.SegWalk x y) :
    ∑ e : BEdge, segWalkEdgeLen e p ≤ p.length := by
  classical induction p with
  | nil _ => simp [segWalkEdgeLen]
  | edgeSeg _ _ _ _ _ _ ih =>
    simp only [segWalkEdgeLen, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, SegWalk.length_edgeSeg]; exact add_le_add le_rfl ih
  | raySeg _ _ _ _ _ _ ih => exact ih.trans (le_add_of_nonneg_left (abs_nonneg _))

private lemma segWalkSignedDisp_eq (e : BEdge) {x y : G.Point} (p : G.SegWalk x y) :
    segWalkSignedDisp e p =
      (edgeCoord G e y - edgeCoord G e x) + (segWalkSignedWinding e p : ℝ) * G.edgeLen e := by
  classical induction p with
  | nil _ => simp [segWalkSignedDisp]
  | edgeSeg e' s t hs ht _ ih =>
    dsimp only [segWalkSignedDisp]
    rw [segWalkSignedWinding_def, ih, edgeCoord_edgeMap e e' hs, edgeCoord_edgeMap e e' ht]
    by_cases he : e' = e
    · subst he; simp only [↓reduceIte, Int.cast_add, Int.cast_sub]; split_ifs <;> push_cast <;> ring
    · simp [he]
  | raySeg r _ _ hs ht _ ih =>
    dsimp only [segWalkSignedDisp]
    rw [segWalkSignedWinding_raySeg, ih, edgeCoord_rayMap e r hs, edgeCoord_rayMap e r ht]

private lemma edgeLen_le_segWalkEdgeLen_of_ne_zero {e : BEdge} {x : G.Point} (p : G.SegWalk x x)
    (hne : segWalkSignedWinding e p ≠ 0) : G.edgeLen e ≤ segWalkEdgeLen e p := by
  have h1 : (1 : ℝ) ≤ |(segWalkSignedWinding e p : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hdisp : segWalkSignedDisp e p = (segWalkSignedWinding e p : ℝ) * G.edgeLen e := by
    linarith [segWalkSignedDisp_eq e p]
  refine (le_mul_of_one_le_left (G.edgeLen_nonneg e) h1).trans ?_
  rw [← abs_of_pos (G.edgeLen_pos e), ← abs_mul, ← hdisp]; exact abs_segWalkSignedDisp_le e p

/-- For every closed segment walk `p : G.SegWalk x x`, the modulo-`2` chain length of
`segWalkWinding p` is bounded above by `p.length`. -/
theorem chainLength_segWalkWinding_le [Fintype BEdge] {x : G.Point} (p : G.SegWalk x x) :
    G.chainLength (segWalkWinding p) ≤ p.length := by
  rw [G.chainLength_def]
  exact (Finset.sum_le_sum fun e he ↦ edgeLen_le_segWalkEdgeLen_of_ne_zero p
      fun h0 ↦ (mem_chainSupport_iff.mp he) (by simp [segWalkWinding, h0])).trans <|
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun e _ _ ↦ segWalkEdgeLen_nonneg e p).trans (sum_segWalkEdgeLen_le p)

/-- Two coterminal segment walks `p q : G.SegWalk x y` whose combined length is strictly less than
every bounded-edge length have identical modulo-`2` winding chains. -/
theorem segWalkWinding_eq_of_length_add_lt {x y : G.Point} (p q : G.SegWalk x y)
    (hlen : ∀ e : BEdge, p.length + q.length < G.edgeLen e) :
    segWalkWinding p = segWalkWinding q := by
  ext e; by_contra hne
  have hne_int : segWalkSignedWinding e (p.append q.reverse) ≠ 0 := fun h0 ↦ hne <| by
    have hsum := congrArg (fun k : ℤ ↦ (k : ZMod 2)) h0
    rw [segWalkSignedWinding_append, segWalkSignedWinding_reverse, Int.cast_add, Int.cast_neg,
      CharTwo.neg_eq] at hsum
    exact CharTwo.add_eq_zero.mp hsum
  have hle := (edgeLen_le_segWalkEdgeLen_of_ne_zero (p.append q.reverse) hne_int).trans
    (segWalkEdgeLen_le_length e (p.append q.reverse))
  rw [SegWalk.length_append, SegWalk.length_reverse] at hle; linarith [hlen e]
end SegWalkWinding

/-! ### 2. Dyadic Edge-Subdivision Homomorphism -/

section DyadicSubdivision

private lemma sum_range_pair_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : ℕ → M) (n : ℕ) : ∑ k ∈ Finset.range n, (f k + f (k + 1)) = f 0 + f n := by
  induction n with
  | zero => simp [zmod2_add_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih,
      show (f 0 + f n) + (f n + f (n + 1)) = f 0 + (f n + f n) + f (n + 1) by abel,
      zmod2_add_self, add_zero]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma reflect_dyadic_step (L : ℝ) {d k : ℕ} (hk : k < 2 ^ d) :
    let h := L / (2 : ℝ) ^ d
    ((2 ^ d - 1 - k : ℕ) : ℝ) * h = L - ((k + 1 : ℕ) : ℝ) * h ∧
    ((2 ^ d - 1 - k + 1 : ℕ) : ℝ) * h = L - (k : ℝ) * h := by
  have hsub : ∀ j ≤ 2 ^ d, ((2 ^ d - j : ℕ) : ℝ) * (L / (2 : ℝ) ^ d) =
      L - (j : ℝ) * (L / (2 : ℝ) ^ d) := fun j hj ↦ by
    rw [Nat.cast_sub hj]; push_cast; field_simp
  exact ⟨by rw [show 2 ^ d - 1 - k = 2 ^ d - (k + 1) by omega]; exact hsub (k + 1) (by omega),
    by rw [show 2 ^ d - 1 - k + 1 = 2 ^ d - k by omega]; exact hsub k (by omega)⟩

section CechStep
variable {X : Type*} [PseudoMetricSpace X]

private lemma intrinsicCechH1Mk_eq_of_mem_boundaries {r : ℝ}
    {z₁ z₂ : Metric.intrinsicCechCycles1 X r}
    (h : ∃ d : Metric.IntrinsicCechSimplex X r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 X r d = z₁.1 + z₂.1) :
    Metric.intrinsicCechH1Mk X r z₁ = Metric.intrinsicCechH1Mk X r z₂ := by
  rw [← sub_eq_zero, ← map_sub, Metric.intrinsicCechH1Mk_eq_zero_iff]
  obtain ⟨d, hd⟩ := h; exact ⟨d, hd.trans (zmod2_sub_eq_add z₁.1 z₂.1).symm⟩

/-- Elementary simplicial `1`-chain for `{a, b}` in $\check{C}_r(X)$, returning `0` if `a = b`. -/
noncomputable def cechStep1 {r : ℝ} (a b : X) (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    Metric.IntrinsicCechSimplex X r 1 →₀ ZMod 2 := by
  classical
  exact if hab : a ≠ b then Finsupp.single (Metric.mkIntrinsicCech1Simplex hab hw) 1 else 0

lemma cechStep1_def {r : ℝ} (a b : X) (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    cechStep1 a b hw = by
      classical
      exact if hab : a ≠ b then Finsupp.single (Metric.mkIntrinsicCech1Simplex hab hw) 1 else 0 :=
  rfl

private lemma cechStep1_self {r : ℝ} (a : X) (hw : ∃ w : X, dist a w ≤ r ∧ dist a w ≤ r) :
    cechStep1 a a hw = 0 := by simp [cechStep1]

private lemma cechStep1_of_ne {r : ℝ} {a b : X} (hab : a ≠ b)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    cechStep1 a b hw = Finsupp.single (Metric.mkIntrinsicCech1Simplex hab hw) 1 := by
  simp [cechStep1, hab]

private lemma cechStep1_comm {r : ℝ} (a b : X) (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    cechStep1 a b hw = cechStep1 b a (let ⟨w, haw, hbw⟩ := hw; ⟨w, hbw, haw⟩) := by
  by_cases hab : a ≠ b
  · rw [cechStep1_of_ne hab, cechStep1_of_ne hab.symm, Metric.mkIntrinsicCech1Simplex_comm]
  · push Not at hab; subst hab; simp [cechStep1]

private lemma cechStep1_congr {r : ℝ} {a b a' b' : X} (ha : a = a') (hb : b = b')
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) (hw' : ∃ w : X, dist a' w ≤ r ∧ dist b' w ≤ r) :
    cechStep1 a b hw = cechStep1 a' b' hw' := by subst ha; subst hb; rfl

private lemma intrinsicCechBoundary1_cechStep1 {r : ℝ} (a b : X)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    Metric.intrinsicCechBoundary1 X r (cechStep1 a b hw) =
      Finsupp.single a 1 + Finsupp.single b 1 := by
  by_cases hab : a ≠ b
  · rw [cechStep1_of_ne hab, Metric.intrinsicCechBoundary1_mkIntrinsicCech1Simplex]
  · push Not at hab; subst hab; rw [cechStep1_self, map_zero]; exact (zmod2_add_self _).symm

private lemma intrinsicCechChain1Map_cechStep1 {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (a b : X)
    (hw : ∃ w : X, dist a w ≤ r₁ ∧ dist b w ≤ r₁) :
    Metric.intrinsicCechChain1Map X hr (cechStep1 a b hw) =
      cechStep1 a b (let ⟨w, ha, hb⟩ := hw; ⟨w, ha.trans hr, hb.trans hr⟩) := by
  by_cases hab : a ≠ b
  · rw [cechStep1_of_ne hab, cechStep1_of_ne hab, Metric.intrinsicCechChain1Map_single]; rfl
  · push Not at hab; subst hab; simp [cechStep1]

private lemma intrinsicCechChain1Iso_cechStep1 {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y)
    {r : ℝ} (a b : X) (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    Metric.intrinsicCechChain1IsoOfIsometryEquiv e r (cechStep1 a b hw) =
      cechStep1 (e a) (e b) (let ⟨w, ha, hb⟩ := hw;
        ⟨e w, (e.dist_eq a w).trans_le ha, (e.dist_eq b w).trans_le hb⟩) := by
  by_cases hab : a ≠ b
  · rw [cechStep1_of_ne hab, cechStep1_of_ne (fun h ↦ hab (e.injective h)),
      Metric.intrinsicCechChain1IsoOfIsometryEquiv_single]
    congr 1; classical apply Subtype.ext; ext y
    simp [Metric.mem_intrinsicCechSimplexEquivOfIsometryEquiv,
      Metric.mem_mkIntrinsicCech1Simplex, eq_comm]
  · push Not at hab; subst hab; simp [cechStep1]

private lemma exists_boundary2_cechStep1_split {r : ℝ} (hr : 0 ≤ r) {a q b : X}
    (haq : dist a q ≤ r) (hbq : dist b q ≤ r) :
    ∃ d : Metric.IntrinsicCechSimplex X r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 X r d =
        cechStep1 a b ⟨q, haq, hbq⟩ +
          (cechStep1 a q ⟨q, haq, (dist_self q).trans_le hr⟩ +
            cechStep1 q b ⟨q, (dist_self q).trans_le hr, hbq⟩) := by
  by_cases haq_eq : a = q
  · subst haq_eq; exact ⟨0, by rw [map_zero, cechStep1_self, zero_add, zmod2_add_self]⟩
  · by_cases hbq_eq : b = q
    · subst hbq_eq; exact ⟨0, by rw [map_zero, cechStep1_self, add_zero, zmod2_add_self]⟩
    · by_cases hab_eq : a = b
      · subst hab_eq
        exact ⟨0, by rw [map_zero, cechStep1_self, zero_add, cechStep1_comm q a, zmod2_add_self]⟩
      · refine ⟨Finsupp.single (Metric.mkIntrinsicCech2Simplex haq_eq hab_eq (Ne.symm hbq_eq)
          ⟨q, haq, (dist_self q).trans_le hr, hbq⟩) 1, ?_⟩
        rw [Metric.intrinsicCechBoundary2_mkIntrinsicCech2Simplex, cechStep1_of_ne hab_eq,
          cechStep1_of_ne haq_eq, cechStep1_of_ne (Ne.symm hbq_eq)]; abel
end CechStep

section GraphSubdiv
variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)

/-- For every `r > 0` and edge `e`, some dyadic power satisfies `G.edgeLen e ≤ 2 ^ d * r`. -/
lemma exists_edgeLen_le_two_pow_mul {r : ℝ} (hr : 0 < r) (e : BEdge) :
    ∃ d : ℕ, G.edgeLen e ≤ (2 : ℝ) ^ d * r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (G.edgeLen e / r)
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact ⟨n, by nlinarith [(div_lt_iff₀ hr).mp hn]⟩

/-- Least dyadic subdivision depth $d_r(e) \in \mathbb{N}$ such that
$\ell_e \le 2^{d_r(e)} \cdot r$ (equivalently $\ell_e / 2^{d_r(e)} \le r$) for $r > 0$. -/
noncomputable def dyadicSubdivDepth (r : ℝ) (hr : 0 < r) (e : BEdge) : ℕ := by
  classical exact Nat.find (G.exists_edgeLen_le_two_pow_mul hr e)

lemma dyadicSubdivDepth_def (r : ℝ) (hr : 0 < r) (e : BEdge) :
    G.dyadicSubdivDepth r hr e =
      by classical exact Nat.find (G.exists_edgeLen_le_two_pow_mul hr e) := rfl

theorem edgeLen_le_two_pow_dyadicSubdivDepth_mul {r : ℝ} (hr : 0 < r) (e : BEdge) :
    G.edgeLen e ≤ (2 : ℝ) ^ G.dyadicSubdivDepth r hr e * r := by
  classical exact Nat.find_spec (G.exists_edgeLen_le_two_pow_mul hr e)

theorem edgeLen_div_two_pow_dyadicSubdivDepth_le {r : ℝ} (hr : 0 < r) (e : BEdge) :
    G.edgeLen e / (2 : ℝ) ^ G.dyadicSubdivDepth r hr e ≤ r :=
  (div_le_iff₀ (by positivity)).mpr <| by
    rw [mul_comm]; exact G.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr e

theorem dyadicSubdivDepth_le_of_le {r : ℝ} (hr : 0 < r) {e : BEdge} {d : ℕ}
    (hd : G.edgeLen e ≤ (2 : ℝ) ^ d * r) : G.dyadicSubdivDepth r hr e ≤ d := by
  classical exact Nat.find_min' (G.exists_edgeLen_le_two_pow_mul hr e) hd

theorem dyadicSubdivDepth_antitone {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (e : BEdge) :
    G.dyadicSubdivDepth r₂ (hr₁.trans_le hr₁₂) e ≤ G.dyadicSubdivDepth r₁ hr₁ e :=
  G.dyadicSubdivDepth_le_of_le (hr₁.trans_le hr₁₂) <|
    (G.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr₁ e).trans
      (mul_le_mul_of_nonneg_left hr₁₂ (by positivity))

private lemma dist_edgeMap_half_step [Fact G.IsPreconnected] {r : ℝ} (e : BEdge) (d : ℕ)
    (hd : G.edgeLen e ≤ (2 : ℝ) ^ d * r) (k : ℕ) :
    let h := G.edgeLen e / (2 : ℝ) ^ d
    dist (G.edgeMap e ((k : ℝ) * h)) (G.edgeMap e (((k : ℝ) + 1 / 2) * h)) ≤ r ∧
      dist (G.edgeMap e (((k + 1 : ℕ) : ℝ) * h)) (G.edgeMap e (((k : ℝ) + 1 / 2) * h)) ≤ r := by
  intro h
  have hpos : 0 < h := div_pos (G.edgeLen_pos e) (by positivity)
  have hle : h ≤ r := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨(G.dist_edgeMap_le e _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩),
    (G.dist_edgeMap_le e _ _).trans (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩

/-- Midpoint witness showing consecutive dyadic subdivision points along `e` lie in an `r`-ball. -/
lemma edgeMap_subdiv_witness [Fact G.IsPreconnected] {r : ℝ} (e : BEdge) (d : ℕ)
    (hd : G.edgeLen e ≤ (2 : ℝ) ^ d * r) (k : ℕ) :
    let h := G.edgeLen e / (2 : ℝ) ^ d
    ∃ w : G.Point, dist (G.edgeMap e ((k : ℝ) * h)) w ≤ r ∧
      dist (G.edgeMap e (((k + 1 : ℕ) : ℝ) * h)) w ≤ r :=
  ⟨G.edgeMap e (((k : ℝ) + 1 / 2) * (G.edgeLen e / (2 : ℝ) ^ d)),
    G.dist_edgeMap_half_step e d hd k⟩

/-- Dyadic subdivision simplicial `1`-chain along bounded edge `e` at depth `d` with
`G.edgeLen e ≤ 2 ^ d * r`. -/
noncomputable def edgeSubdivChainAt [Fact G.IsPreconnected] (r : ℝ) (e : BEdge) (d : ℕ)
    (hd : G.edgeLen e ≤ (2 : ℝ) ^ d * r) :
    Metric.IntrinsicCechSimplex G.Point r 1 →₀ ZMod 2 :=
  let h := G.edgeLen e / (2 : ℝ) ^ d
  ∑ k ∈ Finset.range (2 ^ d),
    cechStep1 (G.edgeMap e ((k : ℝ) * h)) (G.edgeMap e (((k + 1 : ℕ) : ℝ) * h))
      (G.edgeMap_subdiv_witness e d hd k)

private lemma edgeSubdivChainAt_congr {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    {r : ℝ} {e : BEdge} {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h₁ : G.edgeLen e ≤ (2 : ℝ) ^ d₁ * r) (h₂ : G.edgeLen e ≤ (2 : ℝ) ^ d₂ * r) :
    G.edgeSubdivChainAt r e d₁ h₁ = G.edgeSubdivChainAt r e d₂ h₂ := by subst hd; rfl

private lemma intrinsicCechBoundary1_edgeSubdivChainAt [Fact G.IsPreconnected] (r : ℝ) (e : BEdge)
    (d : ℕ) (hd : G.edgeLen e ≤ (2 : ℝ) ^ d * r) :
    Metric.intrinsicCechBoundary1 G.Point r (G.edgeSubdivChainAt r e d hd) =
      Finsupp.single (.vertex (G.src e)) 1 + Finsupp.single (.vertex (G.tgt e)) 1 := by
  dsimp only [edgeSubdivChainAt]
  rw [map_sum, Finset.sum_congr rfl fun k _ ↦ intrinsicCechBoundary1_cechStep1 _ _ _,
    sum_range_pair_zmod2 (fun k ↦
      Finsupp.single (G.edgeMap e ((k : ℝ) * (G.edgeLen e / (2 : ℝ) ^ d))) (1 : ZMod 2))]
  have hn : (((2 ^ d : ℕ) : ℝ)) * (G.edgeLen e / (2 : ℝ) ^ d) = G.edgeLen e := by
    push_cast; field_simp
  simp only [Nat.cast_zero, zero_mul, hn, G.edgeMap_zero, G.edgeMap_edgeLen]

private lemma exists_boundary2_edgeSubdivChainAt_succ [Fact G.IsPreconnected] {r : ℝ} (hr : 0 < r)
    (e : BEdge) (d : ℕ) (hd : G.edgeLen e ≤ (2 : ℝ) ^ d * r)
    (hd' : G.edgeLen e ≤ (2 : ℝ) ^ (d + 1) * r) :
    ∃ c₂ : Metric.IntrinsicCechSimplex G.Point r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 G.Point r c₂ =
        G.edgeSubdivChainAt r e d hd + G.edgeSubdivChainAt r e (d + 1) hd' := by
  set h := G.edgeLen e / (2 : ℝ) ^ d; set h' := G.edgeLen e / (2 : ℝ) ^ (d + 1)
  choose f hf using fun k : ℕ ↦ show ∃ c₂,
      Metric.intrinsicCechBoundary2 G.Point r c₂ =
        cechStep1 (G.edgeMap e ((k : ℝ) * h)) (G.edgeMap e (((k + 1 : ℕ) : ℝ) * h))
          (G.edgeMap_subdiv_witness e d hd k) +
        (cechStep1 (G.edgeMap e (((2 * k : ℕ) : ℝ) * h'))
            (G.edgeMap e (((2 * k + 1 : ℕ) : ℝ) * h'))
            (G.edgeMap_subdiv_witness e (d + 1) hd' (2 * k)) +
          cechStep1 (G.edgeMap e (((2 * k + 1 : ℕ) : ℝ) * h'))
            (G.edgeMap e (((2 * k + 1 + 1 : ℕ) : ℝ) * h'))
            (G.edgeMap_subdiv_witness e (d + 1) hd' (2 * k + 1))) from by
    obtain ⟨haq, hbq⟩ := G.dist_edgeMap_half_step e d hd k
    obtain ⟨c₂, hc₂⟩ := exists_boundary2_cechStep1_split hr.le haq hbq
    refine ⟨c₂, hc₂.trans ?_⟩; congr 1; exact congrArg₂ (· + ·)
      (cechStep1_congr (congrArg _ (by push_cast; dsimp [h']; rw [pow_succ]; ring))
        (congrArg _ (by push_cast; dsimp [h']; rw [pow_succ]; ring)) _ _)
      (cechStep1_congr (congrArg _ (by push_cast; dsimp [h']; rw [pow_succ]; ring))
        (congrArg _ (by push_cast; dsimp [h']; rw [pow_succ]; ring)) _ _)
  exact ⟨∑ k ∈ Finset.range (2 ^ d), f k, by
    rw [map_sum, Finset.sum_congr rfl fun k _ ↦ hf k, Finset.sum_add_distrib]
    congr 1; dsimp only [edgeSubdivChainAt]
    rw [show 2 ^ (d + 1) = 2 * 2 ^ d by ring, sum_range_two_mul]⟩

private lemma exists_boundary2_edgeSubdivChainAt_le [Fact G.IsPreconnected] {r : ℝ} (hr : 0 < r)
    (e : BEdge) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (hd₁ : G.edgeLen e ≤ (2 : ℝ) ^ d₁ * r)
    (hd₂ : G.edgeLen e ≤ (2 : ℝ) ^ d₂ * r) :
    ∃ c₂ : Metric.IntrinsicCechSimplex G.Point r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 G.Point r c₂ =
        G.edgeSubdivChainAt r e d₁ hd₁ + G.edgeSubdivChainAt r e d₂ hd₂ := by
  induction d₂, hle using Nat.le_induction with
  | base => exact ⟨0, by rw [map_zero]; exact (zmod2_add_self _).symm⟩
  | succ k hk ih =>
    have hdk : G.edgeLen e ≤ (2 : ℝ) ^ k * r :=
      hd₁.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hr.le)
    obtain ⟨c₁, hc₁⟩ := ih hdk
    obtain ⟨c₂, hc₂⟩ := G.exists_boundary2_edgeSubdivChainAt_succ hr e k hdk hd₂
    exact ⟨c₁ + c₂, by
      rw [map_add, hc₁, hc₂, show ∀ a b c : Metric.IntrinsicCechSimplex G.Point r 1 →₀ ZMod 2,
        (a + b) + (b + c) = a + (b + b) + c by intros; abel, zmod2_add_self, add_zero]⟩

/-- Dyadic subdivision simplicial `1`-chain along bounded edge `e` at scale `r > 0`, summing the
$2^{d_r(e)}$ consecutive `1`-simplices of length $\ell_e / 2^{d_r(e)} \le r$. -/
noncomputable def edgeSubdivChain [Fact G.IsPreconnected] (r : ℝ) (hr : 0 < r) (e : BEdge) :
    Metric.IntrinsicCechSimplex G.Point r 1 →₀ ZMod 2 :=
  G.edgeSubdivChainAt r e (G.dyadicSubdivDepth r hr e)
    (G.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr e)

lemma edgeSubdivChain_def [Fact G.IsPreconnected] (r : ℝ) (hr : 0 < r) (e : BEdge) :
    G.edgeSubdivChain r hr e = G.edgeSubdivChainAt r e (G.dyadicSubdivDepth r hr e)
      (G.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr e) := rfl

@[simp, grind =] theorem intrinsicCechBoundary1_edgeSubdivChain [Fact G.IsPreconnected]
    (r : ℝ) (hr : 0 < r) (e : BEdge) :
    Metric.intrinsicCechBoundary1 G.Point r (G.edgeSubdivChain r hr e) =
      Finsupp.single (.vertex (G.src e)) 1 + Finsupp.single (.vertex (G.tgt e)) 1 :=
  G.intrinsicCechBoundary1_edgeSubdivChainAt r e _ _

/-- Linear extension of `edgeSubdivChain` from binary `1`-chains `BEdge → ZMod 2` to simplicial
`1`-chains in $\check{C}_r(\mathcal{G})$. -/
noncomputable def edgeSubdivLinearMap [Fintype BEdge] [Fact G.IsPreconnected] (r : ℝ)
    (hr : 0 < r) :
    (BEdge → ZMod 2) →ₗ[ZMod 2] (Metric.IntrinsicCechSimplex G.Point r 1 →₀ ZMod 2) where
  toFun c := ∑ e : BEdge, c e • G.edgeSubdivChain r hr e
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

lemma edgeSubdivLinearMap_def [Fintype BEdge] [Fact G.IsPreconnected] (r : ℝ) (hr : 0 < r)
    (c : BEdge → ZMod 2) :
    G.edgeSubdivLinearMap r hr c = ∑ e : BEdge, c e • G.edgeSubdivChain r hr e := rfl

@[simp, grind =] lemma edgeSubdivLinearMap_singleChain [Fintype BEdge] [Fact G.IsPreconnected]
    (r : ℝ) (hr : 0 < r) (e : BEdge) :
    G.edgeSubdivLinearMap r hr (singleChain e) = G.edgeSubdivChain r hr e := by
  classical
  rw [edgeSubdivLinearMap_def]
  simp [Finset.sum_congr rfl fun e' _ ↦ show singleChain e e' • G.edgeSubdivChain r hr e' =
    if e' = e then G.edgeSubdivChain r hr e else 0 from by by_cases he : e' = e <;> simp [he]]

theorem intrinsicCechBoundary1_edgeSubdivLinearMap [Fintype BEdge] [Fact G.IsPreconnected]
    (r : ℝ) (hr : 0 < r) (c : BEdge → ZMod 2) :
    Metric.intrinsicCechBoundary1 G.Point r (G.edgeSubdivLinearMap r hr c) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) Point.vertex (G.edgeBoundary c) := by
  rw [edgeSubdivLinearMap_def, G.edgeBoundary_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, map_smul, G.intrinsicCechBoundary1_edgeSubdivChain r hr e, map_add]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem edgeSubdivLinearMap_mem_intrinsicCechCycles1 [Fintype BEdge] [Fact G.IsPreconnected]
    (r : ℝ) (hr : 0 < r) {c : BEdge → ZMod 2} (hc : c ∈ G.cycleSpace) :
    G.edgeSubdivLinearMap r hr c ∈ Metric.intrinsicCechCycles1 G.Point r := by
  rw [Metric.mem_intrinsicCechCycles1_iff, G.intrinsicCechBoundary1_edgeSubdivLinearMap,
    (G.mem_cycleSpace_iff c).mp hc, map_zero]

/-- Dyadic edge-subdivision homomorphism
$\Psi_r : Z_1(\mathcal{G}; \mathbb{F}_2) \to_{\mathbb{F}_2} H_1(\check{C}_r(\mathcal{G});
\mathbb{F}_2)$ for $r > 0$. -/
noncomputable def intrinsicCechSubdivMap [Fintype BEdge] [Fact G.IsPreconnected] (r : ℝ)
    (hr : 0 < r) : G.cycleSpace →ₗ[ZMod 2] Metric.IntrinsicCechH1 G.Point r :=
  (Metric.intrinsicCechH1Mk G.Point r).comp <|
    (G.edgeSubdivLinearMap r hr).restrict (p := G.cycleSpace)
      (q := Metric.intrinsicCechCycles1 G.Point r)
      fun _ hc ↦ G.edgeSubdivLinearMap_mem_intrinsicCechCycles1 r hr hc

lemma intrinsicCechSubdivMap_apply [Fintype BEdge] [Fact G.IsPreconnected] (r : ℝ) (hr : 0 < r)
    (z : G.cycleSpace) :
    G.intrinsicCechSubdivMap r hr z =
      Metric.intrinsicCechH1Mk G.Point r
        ⟨G.edgeSubdivLinearMap r hr z.1,
          G.edgeSubdivLinearMap_mem_intrinsicCechCycles1 r hr z.2⟩ := rfl

/-- Scale-inclusion naturality: for $0 < r_1 \le r_2$,
$i_*^{r_1, r_2} \circ \Psi_{r_1} = \Psi_{r_2}$. -/
theorem intrinsicCechH1Map_comp_intrinsicCechSubdivMap [Fintype BEdge] [Fact G.IsPreconnected]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    (Metric.intrinsicCechH1Map G.Point hr₁₂).comp (G.intrinsicCechSubdivMap r₁ hr₁) =
      G.intrinsicCechSubdivMap r₂ (hr₁.trans_le hr₁₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂; ext z
  rw [LinearMap.comp_apply, G.intrinsicCechSubdivMap_apply, Metric.intrinsicCechH1Map_mk,
    G.intrinsicCechSubdivMap_apply]
  apply intrinsicCechH1Mk_eq_of_mem_boundaries
  choose c2 hc2 using fun e : BEdge ↦ show ∃ c₂,
      Metric.intrinsicCechBoundary2 G.Point r₂ c₂ =
        Metric.intrinsicCechChain1Map G.Point hr₁₂ (G.edgeSubdivChain r₁ hr₁ e) +
          G.edgeSubdivChain r₂ hr₂ e from by
    have hd₁_r₂ : G.edgeLen e ≤ (2 : ℝ) ^ G.dyadicSubdivDepth r₁ hr₁ e * r₂ :=
      (G.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr₁ e).trans
        (mul_le_mul_of_nonneg_left hr₁₂ (by positivity))
    obtain ⟨c₂, hc₂⟩ := G.exists_boundary2_edgeSubdivChainAt_le hr₂ e
      (G.dyadicSubdivDepth_antitone hr₁ hr₁₂ e)
      (G.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr₂ e) hd₁_r₂
    exact ⟨c₂, by
      rw [hc₂, edgeSubdivChain_def, add_comm]; congr 1
      dsimp only [edgeSubdivChain, edgeSubdivChainAt]; rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (intrinsicCechChain1Map_cechStep1 ..).symm⟩
  exact ⟨∑ e : BEdge, z.1 e • c2 e, by
    rw [map_sum, Metric.coe_intrinsicCechCycles1Map]; dsimp only
    rw [G.edgeSubdivLinearMap_def, G.edgeSubdivLinearMap_def, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, map_smul, hc2 e, smul_add]⟩
end GraphSubdiv

@[simp, grind =] theorem dyadicSubdivDepth_combIso {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) (r : ℝ) (hr : 0 < r) (e : BEdge₁) :
    G₂.dyadicSubdivDepth r hr (φ.bEdgeEquiv e) = G₁.dyadicSubdivDepth r hr e :=
  le_antisymm
    (G₂.dyadicSubdivDepth_le_of_le hr
      ((φ.edgeLen_eq e).trans_le (G₁.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr e)))
    (G₁.dyadicSubdivDepth_le_of_le hr
      ((φ.edgeLen_eq e).symm.trans_le (G₂.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr _)))

/-- Combinatorial isomorphism naturality: `CombIso.toIsometryEquiv` intertwines
`intrinsicCechSubdivMap` with `CombIso.cycleSpaceEquiv`. -/
theorem intrinsicCechH1IsoOfIsometryEquiv_comp_intrinsicCechSubdivMap
    {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*} [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    [Fact G₁.IsPreconnected] [Fact G₂.IsPreconnected]
    (φ : G₁.CombIso G₂) (r : ℝ) (hr : 0 < r) :
    (Metric.intrinsicCechH1IsoOfIsometryEquiv φ.toIsometryEquiv r).toLinearMap.comp
        (G₁.intrinsicCechSubdivMap r hr) =
      (G₂.intrinsicCechSubdivMap r hr).comp φ.cycleSpaceEquiv.toLinearMap := by
  classical
  have hedge : ∀ e₁ : BEdge₁,
      Metric.intrinsicCechChain1IsoOfIsometryEquiv φ.toIsometryEquiv r
        (G₁.edgeSubdivChain r hr e₁) = G₂.edgeSubdivChain r hr (φ.bEdgeEquiv e₁) := fun e₁ ↦ by
    set e₂ := φ.bEdgeEquiv e₁; set d := G₁.dyadicSubdivDepth r hr e₁
    have hlen : G₂.edgeLen e₂ = G₁.edgeLen e₁ := φ.edgeLen_eq e₁
    rw [edgeSubdivChain_def, edgeSubdivChain_def,
      edgeSubdivChainAt_congr (dyadicSubdivDepth_combIso φ r hr e₁) _
        (hlen.trans_le (G₁.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr e₁))]
    dsimp only [edgeSubdivChainAt]; rw [map_sum]
    by_cases hc : G₂.src e₂ = φ.vEquiv (G₁.src e₁) ∧ G₂.tgt e₂ = φ.vEquiv (G₁.tgt e₁)
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [intrinsicCechChain1Iso_cechStep1]
        exact cechStep1_congr
          (by rw [CombIso.toIsometryEquiv_def, φ.pointEquiv_edgeMap_of_preserve e₁ hc, hlen])
          (by rw [CombIso.toIsometryEquiv_def, φ.pointEquiv_edgeMap_of_preserve e₁ hc, hlen]) _ _
    · rw [← Finset.sum_range_reflect]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [intrinsicCechChain1Iso_cechStep1, cechStep1_comm]
        obtain ⟨h2, h1⟩ := reflect_dyadic_step (G₁.edgeLen e₁) (Finset.mem_range.mp hk)
        exact cechStep1_congr
          (by rw [CombIso.toIsometryEquiv_def, φ.pointEquiv_edgeMap_of_reverse e₁ hc, hlen, h1,
            sub_sub_cancel])
          (by rw [CombIso.toIsometryEquiv_def, φ.pointEquiv_edgeMap_of_reverse e₁ hc, hlen, h2,
            sub_sub_cancel]) _ _
  ext z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, G₁.intrinsicCechSubdivMap_apply,
    G₂.intrinsicCechSubdivMap_apply, Metric.intrinsicCechH1IsoOfIsometryEquiv_mk]
  congr 1; apply Subtype.ext; rw [Metric.coe_intrinsicCechCycles1IsoOfIsometryEquiv_apply]
  dsimp only; rw [G₁.edgeSubdivLinearMap_def, G₂.edgeSubdivLinearMap_def, map_sum,
    ← Equiv.sum_comp φ.bEdgeEquiv]
  exact Finset.sum_congr rfl fun e₁ _ ↦ by
    rw [map_smul, hedge e₁, CombIso.coe_cycleSpaceEquiv_apply, Equiv.symm_apply_apply]
end DyadicSubdivision

/-! ### 3. Eulerian Subcycle Extraction -/

section EulerianSubcycle
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

private lemma chainSupport_add_singleChain_of_notMem [Fintype BEdge] [DecidableEq BEdge]
    {c : BEdge → ZMod 2} {e : BEdge} (he : e ∉ chainSupport c) :
    chainSupport (c + singleChain e) = insert e (chainSupport c) := by
  ext e'; rw [mem_chainSupport_iff, Finset.mem_insert, mem_chainSupport_iff, Pi.add_apply]
  by_cases h : e' = e
  · subst h; simp [not_not.mp (mt mem_chainSupport_iff.mpr he), singleChain_self]
  · simp [h]

private lemma chainSupport_add_subset_erase [Fintype BEdge] [DecidableEq BEdge]
    {c d : BEdge → ZMod 2} (hsub : chainSupport d ⊆ chainSupport c) :
    chainSupport (c + d) = chainSupport c \ chainSupport d := by
  ext e; rw [mem_chainSupport_iff, Finset.mem_sdiff, mem_chainSupport_iff, mem_chainSupport_iff,
    Pi.add_apply]
  have himp : c e = 0 → d e = 0 := fun hc ↦ by
    by_contra hne; exact mem_chainSupport_iff.mp (hsub (mem_chainSupport_iff.mpr hne)) hc
  have key : ∀ x y : ZMod 2, (x = 0 → y = 0) → (x + y ≠ 0 ↔ x ≠ 0 ∧ ¬y ≠ 0) := by decide
  exact key (c e) (d e) himp

private lemma exists_closed_walk_from_walk [Fintype BEdge] {c : BEdge → ZMod 2}
    (hc : c ∈ G.cycleSpace) {u : V} :
    ∀ n : ℕ, ∀ {v : V} (p : G.Walk u v), (chainSupport (c + p.toChain)).card ≤ n →
      p.toChain ≠ 0 → chainSupport p.toChain ⊆ chainSupport c →
      p.length = G.chainLength p.toChain →
      ∃ q : G.Walk u u, q.toChain ≠ 0 ∧ chainSupport q.toChain ⊆ chainSupport c ∧
        q.length = G.chainLength q.toChain := by
  classical intro n; induction n with
  | zero =>
    intro v p hcard hp_ne hsub hlen
    have hzero := (chainSupport_eq_empty_iff _).mp
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
    have hp_eq : p.toChain = c :=
      funext fun e ↦ (CharTwo.add_eq_zero.mp (by simpa using congrFun hzero e)).symm
    have hbd : G.edgeBoundary p.toChain = 0 := hp_eq ▸ (G.mem_cycleSpace_iff c).mp hc
    rw [edgeBoundary_walk_toChain] at hbd
    obtain rfl : u = v := by_contra fun hne ↦ by simpa [hne] using DFunLike.congr_fun hbd v
    exact ⟨p, hp_ne, hsub, hlen⟩
  | succ n ih =>
    intro v p hcard hp_ne hsub hlen
    by_cases huv : u = v
    · subst huv; exact ⟨p, hp_ne, hsub, hlen⟩
    · have hbd_v : G.edgeBoundary (c + p.toChain) v = 1 := by
        rw [map_add, (G.mem_cycleSpace_iff c).mp hc, zero_add, edgeBoundary_walk_toChain]
        simp [huv]
      rw [G.edgeBoundary_apply] at hbd_v
      obtain ⟨e, he_ne⟩ : ∃ e : BEdge, (if G.src e = v then (c + p.toChain) e else 0) +
          (if G.tgt e = v then (c + p.toChain) e else 0) ≠ 0 := by_contra fun hall ↦ by
        push Not at hall; rw [Finset.sum_eq_zero fun e _ ↦ hall e] at hbd_v; exact zero_ne_one hbd_v
      have he_sum : (c + p.toChain) e ≠ 0 := fun h0 ↦ by simp [h0] at he_ne
      have he_inc : G.src e = v ∨ G.tgt e = v := by_contra fun hni ↦ by
        push Not at hni; simp [hni.1, hni.2] at he_ne
      have ⟨he_c, he_notp⟩ := Finset.mem_sdiff.mp
        (chainSupport_add_subset_erase hsub ▸ mem_chainSupport_iff.mpr he_sum)
      have hstep : ∀ {w : V} (p' : G.Walk u w),
          p'.toChain = p.toChain + singleChain e → p'.length = p.length + G.edgeLen e →
          ∃ q : G.Walk u u, q.toChain ≠ 0 ∧ chainSupport q.toChain ⊆ chainSupport c ∧
            q.length = G.chainLength q.toChain := fun p' hch hln ↦ by
        have hsupp' : chainSupport p'.toChain = insert e (chainSupport p.toChain) :=
          hch ▸ chainSupport_add_singleChain_of_notMem he_notp
        have hsub' : chainSupport p'.toChain ⊆ chainSupport c :=
          hsupp' ▸ Finset.insert_subset he_c hsub
        have hp'_ne : p'.toChain ≠ 0 := fun h0 ↦
          Finset.notMem_empty e (by rw [← chainSupport_zero (BEdge := BEdge), ← h0, hsupp']; simp)
        have hlen' : p'.length = G.chainLength p'.toChain := by
          rw [hln, hlen, G.chainLength_def, G.chainLength_def, hsupp',
            Finset.sum_insert he_notp, add_comm]
        refine ih p' ?_ hp'_ne hsub' hlen'
        have hs_eq : chainSupport (c + p'.toChain) = (chainSupport (c + p.toChain)).erase e := by
          rw [chainSupport_add_subset_erase hsub', chainSupport_add_subset_erase hsub, hsupp']
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have he_mem : e ∈ chainSupport (c + p.toChain) := mem_chainSupport_iff.mpr he_sum
        rw [hs_eq, Finset.card_erase_of_mem he_mem]
        have := Finset.card_pos.mpr ⟨e, he_mem⟩; omega
      rcases he_inc with hsrc | htgt
      · exact hstep (p.append (.consFwd e hsrc rfl (.nil _))) (by simp) (by simp)
      · exact hstep (p.append (.consBwd e htgt rfl (.nil _))) (by simp) (by simp)

/-- Eulerian subcycle extraction: every nonzero cycle `c ∈ G.cycleSpace` contains a closed
combinatorial walk `q : G.Walk v v` supported in `chainSupport c` with `q.toChain ≠ 0` and
`q.length = G.chainLength q.toChain ≤ G.chainLength c`. -/
theorem exists_closed_walk_subset_chainSupport [Fintype BEdge] {c : BEdge → ZMod 2}
    (hc : c ∈ G.cycleSpace) (hne : c ≠ 0) :
    ∃ (v : V) (q : G.Walk v v),
      q.toChain ≠ 0 ∧ chainSupport q.toChain ⊆ chainSupport c ∧
      q.length = G.chainLength q.toChain ∧ G.chainLength q.toChain ≤ G.chainLength c := by
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt (chainSupport_eq_empty_iff c).mp hne)
  let p₀ : G.Walk (G.src e₀) (G.tgt e₀) := .consFwd e₀ rfl rfl (.nil _)
  have hp₀_ch : p₀.toChain = singleChain e₀ := by simp [p₀]
  obtain ⟨q, hq_ne, hq_sub, hq_len⟩ := exists_closed_walk_from_walk hc
    (chainSupport (c + p₀.toChain)).card p₀ le_rfl
    (by rw [hp₀_ch]; intro h; have := congrFun h e₀; simp [singleChain_self] at this)
    (by rw [hp₀_ch, chainSupport_singleChain]; exact Finset.singleton_subset_iff.mpr he₀)
    (by rw [hp₀_ch, G.chainLength_singleChain]; simp [p₀])
  exact ⟨G.src e₀, q, hq_ne, hq_sub, hq_len, by
    rw [G.chainLength_def, G.chainLength_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hq_sub fun e _ _ ↦ G.edgeLen_nonneg e⟩

/-- Every binary cycle `z ∈ G.cycleSpace` of chain length `≤ L` lies in the `ZMod 2`-span of
closed combinatorial walks of length `≤ L`. -/
theorem mem_span_walk_toChain_of_chainLength_le [Fintype BEdge] {L : ℝ} (z : G.cycleSpace)
    (hz : G.chainLength z.1 ≤ L) :
    z ∈ Submodule.span (ZMod 2)
      {w : G.cycleSpace | ∃ (v : V) (q : G.Walk v v), w.1 = q.toChain ∧ q.length ≤ L} := by
  classical
  set S := Submodule.span (ZMod 2)
    {w : G.cycleSpace | ∃ (v : V) (q : G.Walk v v), w.1 = q.toChain ∧ q.length ≤ L}
  suffices h : ∀ n : ℕ, ∀ w : G.cycleSpace, (chainSupport w.1).card ≤ n →
      G.chainLength w.1 ≤ L → w ∈ S from h (chainSupport z.1).card z le_rfl hz
  intro n; induction n with
  | zero =>
    intro w hcard _
    exact (Subtype.ext ((chainSupport_eq_empty_iff _).mp
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))) : w = 0) ▸ S.zero_mem
  | succ n ih =>
    intro w hcard hwL
    by_cases hw0 : w.1 = 0
    · exact (Subtype.ext hw0 : w = 0) ▸ S.zero_mem
    · obtain ⟨v, q, hq_ne, hq_sub, hq_len, hq_le⟩ := exists_closed_walk_subset_chainSupport w.2 hw0
      let qz : G.cycleSpace := ⟨q.toChain, q.toChain_mem_cycleSpace⟩; let w' := w + qz
      have hw'_supp : chainSupport w'.1 = chainSupport w.1 \ chainSupport q.toChain :=
        chainSupport_add_subset_erase hq_sub
      have hw'_card : (chainSupport w'.1).card ≤ n := by
        rw [hw'_supp, Finset.card_sdiff_of_subset hq_sub]
        have := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (mt (chainSupport_eq_empty_iff _).mp hq_ne)); omega
      have hw'_len : G.chainLength w'.1 ≤ L :=
        (Finset.sum_le_sum_of_subset_of_nonneg (hw'_supp ▸ Finset.sdiff_subset)
          fun e _ _ ↦ G.edgeLen_nonneg e).trans hwL
      have hw_eq : w = w' + qz := Subtype.ext <| by
        dsimp [w', qz]; rw [add_assoc, zmod2_add_self, add_zero]
      rw [hw_eq]; exact S.add_mem (ih w' hw'_card hw'_len)
        (Submodule.subset_span ⟨v, q, rfl, hq_len.trans_le (hq_le.trans hwL)⟩)
end EulerianSubcycle

/-! ### 4. Quarter-Length Killing and Sharp Kernel Characterization -/

section QuarterKilling
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

private noncomputable def walkParam : ∀ {u v : V}, G.Walk u v → ℝ → G.Point
  | u, _, .nil _ => fun _ ↦ .vertex u
  | _, _, .consFwd e _ _ q => fun t ↦
    if t ≤ G.edgeLen e then G.edgeMap e t else walkParam q (t - G.edgeLen e)
  | _, _, .consBwd e _ _ q => fun t ↦
    if t ≤ G.edgeLen e then G.edgeMap e (G.edgeLen e - t) else walkParam q (t - G.edgeLen e)

private lemma walkParam_of_le_zero {u v : V} (p : G.Walk u v) {t : ℝ} (ht : t ≤ 0) :
    walkParam p t = .vertex u := by
  cases p with
  | nil _ => rfl
  | consFwd e hs _ _ =>
    simp [walkParam, ht.trans (G.edgeLen_nonneg e), G.edgeMap_of_le_zero e ht, hs]
  | consBwd e ht' _ _ =>
    simp only [walkParam, ht.trans (G.edgeLen_nonneg e), ↓reduceIte]
    rw [G.edgeMap_of_ge_edgeLen e (by linarith), ht']

private lemma walkParam_consFwd_of_ge {u w v : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = w) (q : G.Walk w v) {t : ℝ} (hle : G.edgeLen e ≤ t) :
    walkParam (.consFwd e hs ht q) t = walkParam q (t - G.edgeLen e) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp [walkParam, G.edgeMap_edgeLen, ht, (walkParam_of_le_zero q le_rfl).symm]
  · simp [walkParam, not_le.mpr hlt]

private lemma walkParam_consBwd_of_ge {u w v : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = w) (q : G.Walk w v) {t : ℝ} (hle : G.edgeLen e ≤ t) :
    walkParam (.consBwd e ht hs q) t = walkParam q (t - G.edgeLen e) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp [walkParam, G.edgeMap_zero, hs, (walkParam_of_le_zero q le_rfl).symm]
  · simp [walkParam, not_le.mpr hlt]

private lemma walkParam_of_length_le {u v : V} (p : G.Walk u v) {t : ℝ} (ht : p.length ≤ t) :
    walkParam p t = .vertex v := by
  induction p generalizing t with
  | nil _ => rfl
  | consFwd e hs ht' q ih =>
    rw [Walk.length_consFwd] at ht
    rw [walkParam_consFwd_of_ge e hs ht' q (by linarith [q.length_nonneg])]; exact ih (by linarith)
  | consBwd e ht' hs q ih =>
    rw [Walk.length_consBwd] at ht
    rw [walkParam_consBwd_of_ge e ht' hs q (by linarith [q.length_nonneg])]; exact ih (by linarith)

private lemma dist_piecewise_le {X : Type*} [PseudoMetricSpace X] {f g : ℝ → X} {c : ℝ}
    (hf : ∀ s t, s ≤ t → t ≤ c → dist (f s) (f t) ≤ t - s)
    (hg : ∀ s t, s ≤ t → c ≤ s → dist (f s) (f t) = dist (g (s - c)) (g (t - c)))
    (hgl : ∀ s t, s ≤ t → dist (g s) (g t) ≤ t - s) {s t : ℝ} (hst : s ≤ t) :
    dist (f s) (f t) ≤ t - s := by
  by_cases ht : t ≤ c
  · exact hf s t hst ht
  · by_cases hs : s ≤ c
    · have h2 : dist (f c) (f t) ≤ t - c := by
        rw [hg c t (not_le.mp ht).le le_rfl, sub_self]
        exact (hgl 0 (t - c) (by linarith [not_le.mp ht])).trans (by linarith)
      exact (dist_triangle _ (f c) _).trans (by linarith [hf s c hs le_rfl])
    · rw [hg s t hst (not_le.mp hs).le]; exact (hgl _ _ (by linarith)).trans (by linarith)

private lemma dist_walkParam_le [Fact G.IsPreconnected] {u v : V} (p : G.Walk u v) (s t : ℝ) :
    dist (walkParam p s) (walkParam p t) ≤ |t - s| := by
  suffices h : ∀ {a b : V} (q : G.Walk a b) (s t : ℝ), s ≤ t →
      dist (walkParam q s) (walkParam q t) ≤ t - s by
    rcases le_total s t with hst | hts
    · exact (h p s t hst).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hst)])
    · rw [dist_comm, abs_sub_comm]
      exact (h p t s hts).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hts)])
  intro a b q; induction q with
  | nil _ => intro s t hst; simp [walkParam, sub_nonneg.mpr hst]
  | consFwd e hs ht q ih =>
    intro s t hst
    refine dist_piecewise_le (c := G.edgeLen e) (g := walkParam q) (fun x y hxy hy ↦ ?_)
      (fun x y hxy hx ↦ by rw [walkParam_consFwd_of_ge e hs ht q hx,
        walkParam_consFwd_of_ge e hs ht q (hx.trans hxy)]) ih hst
    simp only [walkParam, hxy.trans hy, hy, ↓reduceIte]
    exact (G.dist_edgeMap_le e x y).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hxy)])
  | consBwd e ht hs q ih =>
    intro s t hst
    refine dist_piecewise_le (c := G.edgeLen e) (g := walkParam q) (fun x y hxy hy ↦ ?_)
      (fun x y hxy hx ↦ by rw [walkParam_consBwd_of_ge e ht hs q hx,
        walkParam_consBwd_of_ge e ht hs q (hx.trans hxy)]) ih hst
    simp only [walkParam, hxy.trans hy, hy, ↓reduceIte]
    exact (G.dist_edgeMap_le e _ _).trans <| by
      rw [show (G.edgeLen e - y) - (G.edgeLen e - x) = -(y - x) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hxy)]

private lemma dist_clamp_half {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : ∀ s t, dist (γ s) (γ t) ≤ |t - s|) {a b c r : ℝ} (hab : a ≤ b)
    (hc : c = (a + b) / 2) (hlen : b - a ≤ 2 * r) (x : ℝ) :
    dist (γ (max a (min x b))) (γ c) ≤ r :=
  (hγ _ _).trans (abs_le.mpr ⟨by linarith [le_max_left a (min x b), max_le hab (min_le_right x b)],
    by linarith [le_max_left a (min x b), max_le hab (min_le_right x b)]⟩)

private noncomputable def halfRay {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : ∀ s t, dist (γ s) (γ t) ≤ |t - s|) {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hlen : b - a ≤ 2 * r) (x : ℝ) : Metric.IntrinsicCechSimplex X r 1 →₀ ZMod 2 :=
  cechStep1 (γ (max a (min x b))) (γ ((a + b) / 2))
    ⟨γ ((a + b) / 2), dist_clamp_half hγ hab rfl hlen x, (dist_self _).trans_le hr.le⟩

private lemma exists_boundary2_halfRay {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : ∀ s t, dist (γ s) (γ t) ≤ |t - s|) {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hlen : b - a ≤ 2 * r) {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (hw : ∃ w : X, dist (γ u) w ≤ r ∧ dist (γ v) w ≤ r) :
    ∃ d : Metric.IntrinsicCechSimplex X r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 X r d =
        cechStep1 (γ u) (γ v) hw +
          (halfRay hγ hr hab hlen u + halfRay hγ hr hab hlen v) := by
  have cu : max a (min u b) = u := by rw [min_eq_left hu.2, max_eq_right hu.1]
  have cv : max a (min v b) = v := by rw [min_eq_left hv.2, max_eq_right hv.1]
  have haq : dist (γ u) (γ ((a + b) / 2)) ≤ r := cu ▸ dist_clamp_half hγ hab rfl hlen u
  have hbq : dist (γ v) (γ ((a + b) / 2)) ≤ r := cv ▸ dist_clamp_half hγ hab rfl hlen v
  obtain ⟨d, hd⟩ := exists_boundary2_cechStep1_split hr.le haq hbq
  refine ⟨d, hd.trans ?_⟩
  rw [cechStep1_congr (hw := ⟨γ ((a + b) / 2), haq, hbq⟩) (hw' := hw) rfl rfl]
  congr 1; dsimp only [halfRay]; rw [cechStep1_comm (γ ((a + b) / 2)) (γ v)]
  exact congrArg₂ (· + ·) (cechStep1_congr (congrArg γ cu.symm) rfl _ _)
    (cechStep1_congr (congrArg γ cv.symm) rfl _ _)

private noncomputable def quarterCone {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : ∀ s t, dist (γ s) (γ t) ≤ |t - s|) {L r : ℝ} (hr : 0 < r) (hL0 : 0 ≤ L)
    (hLr : L ≤ 4 * r) (x : ℝ) : Metric.IntrinsicCechSimplex X r 1 →₀ ZMod 2 :=
  let r1 := halfRay hγ hr (a := 0) (b := L / 2) (by linarith) (by linarith)
  let r2 := halfRay hγ hr (a := L / 2) (b := L) (by linarith) (by linarith)
  if x ≤ L / 2 then r1 x else r2 x + (r1 (L / 2) + r2 (L / 2))

private lemma exists_boundary2_step_cone {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : ∀ s t, dist (γ s) (γ t) ≤ |t - s|) {L r : ℝ} (hr : 0 < r) (hL0 : 0 ≤ L)
    (hLr : L ≤ 4 * r) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htL : t ≤ L) (hstep : t - s ≤ r)
    (hw : ∃ w : X, dist (γ s) w ≤ r ∧ dist (γ t) w ≤ r) :
    ∃ d : Metric.IntrinsicCechSimplex X r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 X r d =
        cechStep1 (γ s) (γ t) hw +
          (quarterCone hγ hr hL0 hLr s + quarterCone hγ hr hL0 hLr t) := by
  by_cases ht_half : t ≤ L / 2
  · simp only [quarterCone, hst.trans ht_half, ht_half, ↓reduceIte]
    exact exists_boundary2_halfRay hγ hr (by linarith) (by linarith)
      ⟨hs0, hst.trans ht_half⟩ ⟨hs0.trans hst, ht_half⟩ hw
  · by_cases hs_half : s ≤ L / 2
    · have hmid : ∀ x, |L / 2 - x| ≤ r → dist (γ x) (γ (L / 2)) ≤ r := fun _ hx ↦ (hγ _ _).trans hx
      have hsm := hmid s (abs_le.mpr ⟨by linarith, by linarith⟩)
      have htm := hmid t (abs_le.mpr ⟨by linarith, by linarith⟩)
      obtain ⟨d₀, hd₀⟩ := exists_boundary2_cechStep1_split hr.le hsm htm
      obtain ⟨d₁, hd₁⟩ := exists_boundary2_halfRay hγ hr (a := 0) (b := L / 2)
        (by linarith) (by linarith) ⟨hs0, hs_half⟩ ⟨by linarith, le_rfl⟩
        ⟨γ (L / 2), hsm, (dist_self _).trans_le hr.le⟩
      obtain ⟨d₂, hd₂⟩ := exists_boundary2_halfRay hγ hr (a := L / 2) (b := L)
        (by linarith) (by linarith) ⟨le_rfl, by linarith⟩ ⟨(not_le.mp ht_half).le, htL⟩
        ⟨γ (L / 2), (dist_self _).trans_le hr.le, htm⟩
      exact ⟨d₀ + d₁ + d₂, by
        rw [map_add, map_add, hd₀, hd₁, hd₂]; simp only [quarterCone, hs_half, ht_half, ↓reduceIte]
        rw [cechStep1_congr (hw := ⟨γ (L / 2), hsm, htm⟩) (hw' := hw) rfl rfl]
        rw [show ∀ a b c d e x1 x2 : Metric.IntrinsicCechSimplex X r 1 →₀ ZMod 2,
          a + (x1 + x2) + (x1 + (b + c)) + (x2 + (d + e)) =
            a + (b + (e + (c + d))) + ((x1 + x1) + (x2 + x2)) by intros; abel]
        simp only [zmod2_add_self, add_zero]⟩
    · obtain ⟨d, hd⟩ := exists_boundary2_halfRay hγ hr (a := L / 2) (b := L)
        (by linarith) (by linarith) ⟨(not_le.mp hs_half).le, hst.trans htL⟩
        ⟨(not_le.mp ht_half).le, htL⟩ hw
      refine ⟨d, hd.trans ?_⟩; simp only [quarterCone, hs_half, ht_half, ↓reduceIte]
      rw [show ∀ a b c e : Metric.IntrinsicCechSimplex X r 1 →₀ ZMod 2,
        a + ((b + c) + (e + c)) = a + (b + e) + (c + c) by intros; abel, zmod2_add_self]
      exact (add_zero _).symm

private lemma exists_boundary2_sum_cone {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : ∀ s t, dist (γ s) (γ t) ≤ |t - s|) {L r : ℝ} (hr : 0 < r) (hL0 : 0 ≤ L)
    (hLr : L ≤ 4 * r) {off h : ℝ} {n : ℕ} (hoff : 0 ≤ off) (hh0 : 0 ≤ h) (hhr : h ≤ r)
    (hend : off + (n : ℝ) * h ≤ L)
    (hw : ∀ k : ℕ, ∃ w : X,
      dist (γ (off + (k : ℝ) * h)) w ≤ r ∧ dist (γ (off + ((k + 1 : ℕ) : ℝ) * h)) w ≤ r) :
    ∃ d : Metric.IntrinsicCechSimplex X r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 X r d =
        (∑ k ∈ Finset.range n,
          cechStep1 (γ (off + (k : ℝ) * h)) (γ (off + ((k + 1 : ℕ) : ℝ) * h)) (hw k)) +
          (quarterCone hγ hr hL0 hLr off + quarterCone hγ hr hL0 hLr (off + (n : ℝ) * h)) := by
  choose f hf using fun k : ℕ ↦ show ∃ d : Metric.IntrinsicCechSimplex X r 2 →₀ ZMod 2,
      k < n → Metric.intrinsicCechBoundary2 X r d =
        cechStep1 (γ (off + (k : ℝ) * h)) (γ (off + ((k + 1 : ℕ) : ℝ) * h)) (hw k) +
        (quarterCone hγ hr hL0 hLr (off + (k : ℝ) * h) +
          quarterCone hγ hr hL0 hLr (off + ((k + 1 : ℕ) : ℝ) * h)) from by
    by_cases hk : k < n
    · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      obtain ⟨d, hd⟩ := exists_boundary2_step_cone hγ hr hL0 hLr (by positivity)
        (by push_cast; nlinarith) (by nlinarith) (by push_cast; linarith) (hw k)
      exact ⟨d, fun _ ↦ hd⟩
    · exact ⟨0, fun h' ↦ absurd h' hk⟩
  exact ⟨∑ k ∈ Finset.range n, f k, by
    rw [map_sum, Finset.sum_congr rfl fun k hk ↦ hf k (Finset.mem_range.mp hk),
      Finset.sum_add_distrib,
      sum_range_pair_zmod2 (fun k ↦ quarterCone hγ hr hL0 hLr (off + (k : ℝ) * h))]
    simp only [Nat.cast_zero, zero_mul, add_zero]⟩

private lemma exists_boundary2_edgeSubdivChain_cone [Fact G.IsPreconnected] {γ : ℝ → G.Point}
    (hγ : ∀ s t, dist (γ s) (γ t) ≤ |t - s|) {L r : ℝ} (hr : 0 < r) (hL0 : 0 ≤ L)
    (hLr : L ≤ 4 * r) (e : BEdge) (rev : Bool) {off : ℝ} (hoff : 0 ≤ off)
    (hend : off + G.edgeLen e ≤ L)
    (heq : ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      γ (off + t) = G.edgeMap e (if rev then G.edgeLen e - t else t)) :
    ∃ d : Metric.IntrinsicCechSimplex G.Point r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 G.Point r d =
        G.edgeSubdivChain r hr e +
          (quarterCone hγ hr hL0 hLr off + quarterCone hγ hr hL0 hLr (off + G.edgeLen e)) := by
  set d := G.dyadicSubdivDepth r hr e; set h := G.edgeLen e / (2 : ℝ) ^ d
  have hh0 : 0 ≤ h := div_nonneg (G.edgeLen_nonneg e) (by positivity)
  have hhr : h ≤ r := G.edgeLen_div_two_pow_dyadicSubdivDepth_le hr e
  have hnh : ((2 ^ d : ℕ) : ℝ) * h = G.edgeLen e := by dsimp [h]; push_cast; field_simp
  have hw : ∀ k : ℕ, ∃ w : G.Point,
      dist (γ (off + (k : ℝ) * h)) w ≤ r ∧ dist (γ (off + ((k + 1 : ℕ) : ℝ) * h)) w ≤ r :=
    fun k ↦ ⟨γ (off + ((k : ℝ) + 1 / 2) * h),
      (hγ _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩),
      (hγ _ _).trans (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
  obtain ⟨c₂, hc₂⟩ := exists_boundary2_sum_cone hγ hr hL0 hLr hoff hh0 hhr (hnh.symm ▸ hend) hw
  refine ⟨c₂, hc₂.trans ?_⟩; rw [hnh]; congr 1; dsimp only [edgeSubdivChain, edgeSubdivChainAt]
  cases rev
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) * h ≤ G.edgeLen e :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hk) hh0).trans hnh.le
    exact cechStep1_congr
      (heq _ ⟨by positivity, (mul_le_mul_of_nonneg_right (by push_cast; linarith) hh0).trans hk1⟩)
      (heq _ ⟨by positivity, hk1⟩) _ _
  · rw [← Finset.sum_range_reflect (fun k ↦
        cechStep1 (γ (off + (k : ℝ) * h)) (γ (off + ((k + 1 : ℕ) : ℝ) * h)) (hw k))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨ht1, ht2⟩ := reflect_dyadic_step (G.edgeLen e) (Finset.mem_range.mp hk)
    rw [cechStep1_comm]; refine cechStep1_congr ?_ ?_ _ _
    · rw [heq _ ⟨by positivity, by rw [ht2]; linarith [mul_nonneg (Nat.cast_nonneg k) hh0]⟩, ht2]
      simp only [↓reduceIte, sub_sub_cancel]
    · rw [heq _ ⟨by positivity, by rw [ht1]; linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hh0]⟩,
        ht1]; simp only [↓reduceIte, sub_sub_cancel]

private lemma exists_boundary2_walk_cone [Fintype BEdge] [Fact G.IsPreconnected]
    {γ : ℝ → G.Point} (hγ : ∀ s t, dist (γ s) (γ t) ≤ |t - s|) {L r : ℝ} (hr : 0 < r)
    (hL0 : 0 ≤ L) (hLr : L ≤ 4 * r) {u v : V} (p : G.Walk u v) (off : ℝ) (hoff : 0 ≤ off)
    (hend : off + p.length ≤ L)
    (hmatch : ∀ t ∈ Set.Icc 0 p.length, γ (off + t) = walkParam p t) :
    ∃ d : Metric.IntrinsicCechSimplex G.Point r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 G.Point r d = G.edgeSubdivLinearMap r hr p.toChain +
        (quarterCone hγ hr hL0 hLr off + quarterCone hγ hr hL0 hLr (off + p.length)) := by
  let P {a b : V} (q : G.Walk a b) (off : ℝ) : Prop :=
    0 ≤ off → off + q.length ≤ L → (∀ t ∈ Set.Icc 0 q.length, γ (off + t) = walkParam q t) →
    ∃ d : Metric.IntrinsicCechSimplex G.Point r 2 →₀ ZMod 2,
      Metric.intrinsicCechBoundary2 G.Point r d = G.edgeSubdivLinearMap r hr q.toChain +
        (quarterCone hγ hr hL0 hLr off + quarterCone hγ hr hL0 hLr (off + q.length))
  have step : ∀ {u w v : V} (e : BEdge) (rev : Bool) {p : G.Walk u v} (q : G.Walk w v),
      p.length = G.edgeLen e + q.length → p.toChain = q.toChain + singleChain e →
      (∀ t ∈ Set.Icc 0 (G.edgeLen e),
        walkParam p t = G.edgeMap e (if rev then G.edgeLen e - t else t)) →
      (∀ t, G.edgeLen e ≤ t → walkParam p t = walkParam q (t - G.edgeLen e)) →
      (∀ off, P q off) → ∀ off, P p off := by
    intro _ _ _ e rev p q hlen hch hle hge ih off hoff hend hmatch
    obtain ⟨d₁, hd₁⟩ := exists_boundary2_edgeSubdivChain_cone hγ hr hL0 hLr e rev hoff
      (by linarith [q.length_nonneg]) fun t ht ↦ by
        rw [hmatch t ⟨ht.1, by linarith [ht.2, q.length_nonneg]⟩, hle t ht]
    obtain ⟨d₂, hd₂⟩ := ih (off + G.edgeLen e) (by linarith [G.edgeLen_nonneg e]) (by linarith)
      fun t ht ↦ by
        rw [add_assoc, hmatch _ ⟨by linarith [G.edgeLen_nonneg e, ht.1], by linarith [ht.2]⟩,
          hge _ (by linarith [ht.1]), add_sub_cancel_left]
    refine ⟨d₁ + d₂, ?_⟩
    rw [map_add, hd₁, hd₂, hch, hlen, map_add, edgeSubdivLinearMap_singleChain,
      ← add_assoc off (G.edgeLen e) q.length,
      add_comm (G.edgeSubdivLinearMap r hr q.toChain) (G.edgeSubdivChain r hr e)]
    apply zmod2_cancel_mid
  suffices ∀ {a b : V} (q : G.Walk a b) (off : ℝ), P q off from this p off hoff hend hmatch
  intro a b q; induction q with
  | nil _ => exact fun _ _ _ _ ↦ ⟨0, by simp [zmod2_add_self]⟩
  | consFwd e hs ht q ih =>
    exact step e false q (Walk.length_consFwd ..) (Walk.toChain_consFwd ..)
      (fun _ ht' ↦ by simp [walkParam, ht'.2]) (fun _ ↦ walkParam_consFwd_of_ge e hs ht q) ih
  | consBwd e ht hs q ih =>
    exact step e true q (Walk.length_consBwd ..) (Walk.toChain_consBwd ..)
      (fun _ ht' ↦ by simp [walkParam, ht'.2]) (fun _ ↦ walkParam_consBwd_of_ge e ht hs q) ih

/-- Quarter-length homological killing: every closed combinatorial walk `p : G.Walk v v` of length
`p.length ≤ 4 * r` is annihilated by $\Psi_r$ in $H_1(\check{C}_r(\mathcal{G}); \mathbb{F}_2)$. -/
theorem intrinsicCechSubdivMap_walk_toChain_eq_zero_of_le [Fintype BEdge] [Fact G.IsPreconnected]
    {r : ℝ} (hr : 0 < r) {v : V} (p : G.Walk v v) (hlen : p.length ≤ 4 * r) :
    G.intrinsicCechSubdivMap r hr ⟨p.toChain, p.toChain_mem_cycleSpace⟩ = 0 := by
  rw [G.intrinsicCechSubdivMap_apply, Metric.intrinsicCechH1Mk_eq_zero_iff]
  set γ := walkParam p
  have hγ : ∀ s t, dist (γ s) (γ t) ≤ |t - s| := dist_walkParam_le p
  have hL0 : 0 ≤ p.length := p.length_nonneg
  obtain ⟨d₀, hd₀⟩ := exists_boundary2_walk_cone hγ hr hL0 hlen p 0 le_rfl (by linarith)
    (fun t _ ↦ by simp [γ])
  rw [zero_add] at hd₀
  rcases eq_or_lt_of_le hL0 with h0 | hpos
  · exact ⟨d₀, hd₀.trans (by
      rw [show quarterCone hγ hr hL0 hlen p.length = quarterCone hγ hr hL0 hlen 0 from
        congrArg _ h0.symm, zmod2_add_self, add_zero])⟩
  · have h0_half : (0 : ℝ) ≤ p.length / 2 := by linarith
    have hL_half : ¬ (p.length ≤ p.length / 2) := by linarith
    have hw : ∀ a b m : ℝ, |m - a| ≤ r → |m - b| ≤ r →
        ∃ w : G.Point, dist (γ a) w ≤ r ∧ dist (γ b) w ≤ r := fun a b m ha hb ↦
      ⟨γ m, (hγ a m).trans ha, (hγ b m).trans hb⟩
    have hw1 := hw 0 (p.length / 2) (p.length / 4)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hw2 := hw p.length (p.length / 2) (3 * p.length / 4)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    obtain ⟨d₁, hd₁⟩ := exists_boundary2_halfRay hγ hr (a := 0) (b := p.length / 2)
      h0_half (by linarith) ⟨le_rfl, h0_half⟩ ⟨h0_half, le_rfl⟩ hw1
    obtain ⟨d₂, hd₂⟩ := exists_boundary2_halfRay hγ hr (a := p.length / 2) (b := p.length)
      (by linarith) (by linarith) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ hw2
    refine ⟨d₀ + d₁ + d₂, ?_⟩
    rw [map_add, map_add, hd₀, hd₁, hd₂]; simp only [quarterCone, h0_half, hL_half, ↓reduceIte]
    rw [cechStep1_congr (hw := hw1) (hw' := hw2)
      ((walkParam_of_le_zero p le_rfl).trans (walkParam_of_length_le p le_rfl).symm) rfl]
    rw [show ∀ x q0 qm1 qL qm2 ch : Metric.IntrinsicCechSimplex G.Point r 1 →₀ ZMod 2,
      x + (q0 + (qL + (qm1 + qm2))) + (ch + (q0 + qm1)) + (ch + (qL + qm2)) =
        x + ((q0 + q0) + (qL + qL) + (qm1 + qm1) + (qm2 + qm2) + (ch + ch)) by intros; abel]
    simp only [zmod2_add_self, add_zero]

private lemma exists_gap_pos [Fintype BEdge] (G : MetricGraph V BEdge Ray) (r ℓ₀ : ℝ)
    (hℓ₀ : 0 < ℓ₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ℓ₀ / 2 ∧
      ∀ c : BEdge → ZMod 2, G.chainLength c < 4 * r + ε → G.chainLength c ≤ 4 * r := by
  classical
  let bad := Finset.univ.filter fun c : BEdge → ZMod 2 ↦ 4 * r < G.chainLength c
  by_cases hne : bad.Nonempty
  · let m := (bad.image G.chainLength).min' (hne.image _)
    obtain ⟨c₀, hc₀, hmc₀⟩ := Finset.mem_image.mp
      (Finset.min'_mem (bad.image G.chainLength) (hne.image _))
    refine ⟨min (ℓ₀ / 2) (m - 4 * r), lt_min (half_pos hℓ₀)
      (sub_pos.mpr (by dsimp [m]; rw [← hmc₀]; exact (Finset.mem_filter.mp hc₀).2)),
      min_le_left _ _, fun c hc ↦ by_contra fun hgt ↦ ?_⟩
    linarith [min_le_right (ℓ₀ / 2) (m - 4 * r), Finset.min'_le (bad.image G.chainLength) _
      (Finset.mem_image_of_mem G.chainLength (Finset.mem_filter.mpr ⟨Finset.mem_univ c,
        not_le.mp hgt⟩))]
  · refine ⟨ℓ₀ / 2, half_pos hℓ₀, le_rfl, fun c _ ↦ by_contra fun hgt ↦
      hne ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, not_le.mp hgt⟩⟩⟩

private lemma edgeMap_ne_of_subdiv {e : BEdge} {t₀ t₁ : ℝ} (h0 : 0 ≤ t₀) (hlt : t₀ < t₁)
    (h1 : t₁ ≤ G.edgeLen e) (hspan : t₁ - t₀ < G.edgeLen e) :
    G.edgeMap e t₀ ≠ G.edgeMap e t₁ := by
  rcases eq_or_lt_of_le h0 with rfl | ht₀
  · rw [G.edgeMap_zero, G.edgeMap_of_mem_Ioo e ⟨hlt, by linarith⟩]; intro h; cases h
  · rcases eq_or_lt_of_le h1 with rfl | ht₁
    · rw [G.edgeMap_edgeLen, G.edgeMap_of_mem_Ioo e ⟨ht₀, hlt⟩]; intro h; cases h
    · rw [G.edgeMap_of_mem_Ioo e ⟨ht₀, hlt.trans ht₁⟩, G.edgeMap_of_mem_Ioo e ⟨ht₀.trans hlt, ht₁⟩]
      intro h; cases h; linarith

/-- Converse kernel bound: every cycle in $\ker(\Psi_r)$ lies in the $\mathbb{F}_2$-span of cycles
of chain length $\le 4 r$. -/
theorem ker_intrinsicCechSubdivMap_le (G : MetricGraph V BEdge Ray) [Fintype BEdge]
    [Fact G.IsPreconnected] (r : ℝ) (hr : 0 < r) :
    LinearMap.ker (G.intrinsicCechSubdivMap r hr) ≤
      Submodule.span (ZMod 2) {z : G.cycleSpace | G.chainLength z.1 ≤ 4 * r} := by
  classical
  obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := G.hasPosInfEdgeLen_of_finite
  obtain ⟨ε, hε_pos, hε_le, hgap⟩ := G.exists_gap_pos r ℓ₀ hℓ₀_pos
  set r₀ := min r (ℓ₀ / 8)
  have hr₀_pos : 0 < r₀ := lt_min hr (by positivity)
  have hr₀_le : r₀ ≤ r := min_le_left _ _; have hr₀_edge : r₀ ≤ ℓ₀ / 8 := min_le_right _ _
  choose pA pB hpAB hpEq using fun σ : Metric.IntrinsicCechSimplex G.Point r 1 ↦
    Finset.card_eq_two.mp σ.2.1
  choose γ1 hγ1 using fun σ : Metric.IntrinsicCechSimplex G.Point r 1 ↦
    G.exists_segWalk_length_lt (pA σ) (pB σ) (ε := dist (pA σ) (pB σ) + ε / 4) (by linarith)
  let wVal := fun σ : Metric.IntrinsicCechSimplex G.Point r 1 ↦ segWalkWinding (γ1 σ)
  let W := Finsupp.linearCombination (ZMod 2) wVal
  have hwVal_spec : ∀ (σ : Metric.IntrinsicCechSimplex G.Point r 1) {u v : G.Point},
      σ.1 = {u, v} → ∃ γ : G.SegWalk u v, γ.length < dist u v + ε / 4 ∧
        wVal σ = segWalkWinding γ := by
    intro σ u v huv
    have heq : ({pA σ, pB σ} : Finset G.Point) = {u, v} := (hpEq σ).symm.trans huv
    rcases Finset.mem_insert.mp (heq ▸ by simp : pA σ ∈ ({u, v} : Finset G.Point)) with ha | ha <;>
      rcases Finset.mem_insert.mp (heq ▸ by simp : pB σ ∈ ({u, v} : Finset G.Point)) with hb | hb
    · exact absurd (ha.trans hb.symm) (hpAB σ)
    · rw [Finset.mem_singleton] at hb
      exact ⟨(γ1 σ).cast ha hb, by simpa [ha, hb] using hγ1 σ, by simp [wVal]⟩
    · rw [Finset.mem_singleton] at ha
      exact ⟨(γ1 σ).reverse.cast hb ha,
        by rw [SegWalk.length_cast, SegWalk.length_reverse, ← hb, ← ha, dist_comm]; exact hγ1 σ,
        by simp [wVal]⟩
    · rw [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) (hpAB σ)
  set S : Submodule (ZMod 2) G.cycleSpace :=
    Submodule.span (ZMod 2) {w : G.cycleSpace | G.chainLength w.1 ≤ 4 * r}
  have hW_bd2 : ∀ d : Metric.IntrinsicCechSimplex G.Point r 2 →₀ ZMod 2,
      ∃ w ∈ S, w.1 = W (Metric.intrinsicCechBoundary2 G.Point r d) := by
    intro d; induction d using Finsupp.induction_linear with
    | zero => exact ⟨0, S.zero_mem, by simp⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁, he₁⟩ := ih₁; obtain ⟨w₂, hw₂, he₂⟩ := ih₂
      exact ⟨w₁ + w₂, S.add_mem hw₁ hw₂, by simp [he₁, he₂]⟩
    | single τ c =>
      suffices h1 : ∃ w ∈ S,
          w.1 = W (Metric.intrinsicCechBoundary2 G.Point r (Finsupp.single τ 1)) by
        obtain ⟨w, hw, he⟩ := h1
        exact ⟨c • w, S.smul_mem c hw, by
          rw [Submodule.coe_smul, he, ← map_smul, ← map_smul, Finsupp.smul_single]; simp⟩
      obtain ⟨a, b, c', hab, hac, hbc, hτ_eq⟩ := Finset.card_eq_three.mp τ.2.1
      obtain ⟨w₀, hw₀⟩ := τ.2.2.exists_witness
      have haw := hw₀ a (hτ_eq ▸ by simp); have hbw := hw₀ b (hτ_eq ▸ by simp)
      have hcw := hw₀ c' (hτ_eq ▸ by simp)
      rw [show τ = Metric.mkIntrinsicCech2Simplex hab hac hbc ⟨w₀, haw, hbw, hcw⟩ from
        Subtype.ext (hτ_eq.trans (Metric.coe_mkIntrinsicCech2Simplex hab hac hbc _).symm),
        Metric.intrinsicCechBoundary2_mkIntrinsicCech2Simplex, map_add, map_add]
      have hsp {x y : G.Point} (hxy : x ≠ y) (hx : dist x w₀ ≤ r) (hy : dist y w₀ ≤ r) :=
        hwVal_spec (Metric.mkIntrinsicCech1Simplex hxy ⟨w₀, hx, hy⟩)
          (Metric.coe_mkIntrinsicCech1Simplex hxy _)
      obtain ⟨γbc, hγbc, hwbc⟩ := hsp hbc hbw hcw; obtain ⟨γac, hγac, hwac⟩ := hsp hac haw hcw
      obtain ⟨γab, hγab, hwab⟩ := hsp hab haw hbw
      have hδ : ∀ x, dist x w₀ ≤ r → ∃ δ : G.SegWalk w₀ x, δ.length < r + ε / 4 :=
        fun x hx ↦ G.exists_segWalk_length_lt w₀ x (by rw [dist_comm]; linarith)
      obtain ⟨δa, hδa⟩ := hδ a haw; obtain ⟨δb, hδb⟩ := hδ b hbw; obtain ⟨δc, hδc⟩ := hδ c' hcw
      have htri : ∀ {u v : G.Point} (δu : G.SegWalk w₀ u) (δv : G.SegWalk w₀ v)
          (γ : G.SegWalk u v), dist u w₀ ≤ r → dist v w₀ ≤ r →
          δu.length < r + ε / 4 → δv.length < r + ε / 4 → γ.length < dist u v + ε / 4 →
          ∃ t ∈ S, t.1 = segWalkWinding δu + segWalkWinding γ + segWalkWinding δv := by
        intro u v δu δv γ hu hv hdu hdv hg
        let loop : G.SegWalk w₀ w₀ := δu.append (γ.append δv.reverse)
        have hlen : loop.length < 4 * r + ε := by
          simp only [loop, SegWalk.length_append, SegWalk.length_reverse]
          linarith [dist_triangle u w₀ v, dist_comm w₀ v]
        exact ⟨⟨segWalkWinding loop, segWalkWinding_mem_cycleSpace loop⟩,
          Submodule.subset_span (hgap _ ((chainLength_segWalkWinding_le loop).trans_lt hlen)),
          by simp [loop, add_assoc]⟩
      obtain ⟨tbc, htbc, htbc_eq⟩ := htri δb δc γbc hbw hcw hδb hδc hγbc
      obtain ⟨tac, htac, htac_eq⟩ := htri δa δc γac haw hcw hδa hδc hγac
      obtain ⟨tab, htab, htab_eq⟩ := htri δa δb γab haw hbw hδa hδb hγab
      refine ⟨tbc + tac + tab, S.add_mem (S.add_mem htbc htac) htab, ?_⟩
      simp only [Submodule.coe_add, htbc_eq, htac_eq, htab_eq, W,
        Finsupp.linearCombination_single, one_smul, hwbc, hwac, hwab]
      rw [show ∀ wa wb wc x y z : BEdge → ZMod 2,
        wb + x + wc + (wa + y + wc) + (wa + z + wb) =
          x + y + z + ((wa + wa) + (wb + wb) + (wc + wc)) by intros; abel]
      simp only [zmod2_add_self, add_zero]
  have hW_edge : ∀ e : BEdge,
      W (Metric.intrinsicCechChain1Map G.Point hr₀_le (G.edgeSubdivChain r₀ hr₀_pos e)) =
        singleChain e := by
    intro e
    set d := G.dyadicSubdivDepth r₀ hr₀_pos e; set h := G.edgeLen e / (2 : ℝ) ^ d
    have hh_pos : 0 < h := div_pos (G.edgeLen_pos e) (by positivity)
    have hh_le : h ≤ r₀ := G.edgeLen_div_two_pow_dyadicSubdivDepth_le hr₀_pos e
    have hnh : ((2 ^ d : ℕ) : ℝ) * h = G.edgeLen e := by dsimp [h]; push_cast; field_simp
    dsimp only [edgeSubdivChain, edgeSubdivChainAt]; rw [map_sum, map_sum]
    have hterm : ∀ k ∈ Finset.range (2 ^ d),
        W (Metric.intrinsicCechChain1Map G.Point hr₀_le
          (cechStep1 (G.edgeMap e ((k : ℝ) * h)) (G.edgeMap e (((k + 1 : ℕ) : ℝ) * h))
            (G.edgeMap_subdiv_witness e d
              (G.edgeLen_le_two_pow_dyadicSubdivDepth_mul hr₀_pos e) k))) =
        if k = 2 ^ d - 1 then singleChain e else 0 := fun k hk ↦ by
      have hk_lt : k < 2 ^ d := Finset.mem_range.mp hk
      set t₀ := (k : ℝ) * h; set t₁ := ((k + 1 : ℕ) : ℝ) * h
      have ht₀0 : 0 ≤ t₀ := by positivity
      have ht_lt : t₀ < t₁ := by dsimp [t₀, t₁]; push_cast; linarith
      have ht₁_le : t₁ ≤ G.edgeLen e :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt) hh_pos.le).trans hnh.le
      have hspan : t₁ - t₀ = h := by dsimp [t₀, t₁]; push_cast; ring
      have hne : G.edgeMap e t₀ ≠ G.edgeMap e t₁ :=
        edgeMap_ne_of_subdiv ht₀0 ht_lt ht₁_le (by linarith [hℓ₀ e])
      rw [intrinsicCechChain1Map_cechStep1, cechStep1_of_ne hne]
      simp only [W, Finsupp.linearCombination_single, one_smul]
      obtain ⟨γ, hγ_len, hγ_w⟩ := hwVal_spec (Metric.mkIntrinsicCech1Simplex hne _)
        (Metric.coe_mkIntrinsicCech1Simplex hne _)
      have ht₀_mem : t₀ ∈ Set.Icc 0 (G.edgeLen e) := ⟨ht₀0, ht_lt.le.trans ht₁_le⟩
      have ht₁_mem : t₁ ∈ Set.Icc 0 (G.edgeLen e) := ⟨ht₀0.trans ht_lt.le, ht₁_le⟩
      let seg : G.SegWalk (G.edgeMap e t₀) (G.edgeMap e t₁) :=
        .edgeSeg e t₀ t₁ ht₀_mem ht₁_mem (.nil _)
      have hseg_len : seg.length = h := by
        rw [show seg.length = |t₁ - t₀| + 0 from rfl, add_zero, hspan, abs_of_pos hh_pos]
      have hdist_le : dist (G.edgeMap e t₀) (G.edgeMap e t₁) ≤ h :=
        (G.dist_le_segWalk_length seg).trans hseg_len.le
      rw [hγ_w, segWalkWinding_eq_of_length_add_lt γ seg fun e' ↦ by linarith [hℓ₀ e'],
        show segWalkWinding seg = _ from segWalkWinding_edgeSeg e _ _ (.nil _)]
      have ht₁_iff : t₁ = G.edgeLen e ↔ k = 2 ^ d - 1 := by
        dsimp [t₁]; rw [← hnh, mul_left_inj' hh_pos.ne', Nat.cast_inj]; omega
      simp [(ht_lt.trans_le ht₁_le).ne, ht₁_iff]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.sum_ite_eq', Nat.sub_lt (Nat.two_pow_pos d) Nat.zero_lt_one]
  intro z hz
  have hz' : Metric.intrinsicCechH1Map G.Point hr₀_le (G.intrinsicCechSubdivMap r₀ hr₀_pos z) = 0 :=
    (congrFun (congrArg DFunLike.coe
      (G.intrinsicCechH1Map_comp_intrinsicCechSubdivMap hr₀_pos hr₀_le)) z).trans
      (LinearMap.mem_ker.mp hz)
  rw [G.intrinsicCechSubdivMap_apply, Metric.intrinsicCechH1Map_mk,
    Metric.intrinsicCechH1Mk_eq_zero_iff] at hz'
  obtain ⟨d, hd⟩ := hz'; obtain ⟨w, hwS, hw_eq⟩ := hW_bd2 d
  have hrec : W (Metric.intrinsicCechChain1Map G.Point hr₀_le
      (G.edgeSubdivLinearMap r₀ hr₀_pos z.1)) = z.1 := by
    rw [G.edgeSubdivLinearMap_def, map_sum, map_sum]; ext e'
    simp only [map_smul, hW_edge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun e _ ↦ show z.1 e * singleChain e e' =
      if e = e' then z.1 e' else 0 from by
        by_cases h : e = e'; · subst h; simp [singleChain_self]
        · simp [h, singleChain_of_ne (Ne.symm h)]]; simp
  exact (Subtype.ext (by rw [hw_eq, hd, Metric.coe_intrinsicCechCycles1Map]; exact hrec.symm) :
    z = w) ▸ hwS

/-- Sharp kernel characterization of $\Psi_r$: for every $r > 0$,
$\ker(\Psi_r) = \mathrm{span}_{\mathbb{F}_2}\{z \in Z_1(\mathcal{G}; \mathbb{F}_2) :
\ell(z) \le 4 r\}$. -/
theorem ker_intrinsicCechSubdivMap_eq (G : MetricGraph V BEdge Ray) [Fintype BEdge]
    [Fact G.IsPreconnected] (r : ℝ) (hr : 0 < r) :
    LinearMap.ker (G.intrinsicCechSubdivMap r hr) =
      Submodule.span (ZMod 2) {z : G.cycleSpace | G.chainLength z.1 ≤ 4 * r} := by
  refine le_antisymm (G.ker_intrinsicCechSubdivMap_le r hr) (Submodule.span_le.mpr fun z hz ↦ ?_)
  refine Submodule.span_le.mpr ?_ (mem_span_walk_toChain_of_chainLength_le z hz)
  rintro ⟨_, _⟩ ⟨_, q, rfl, hlen⟩
  exact intrinsicCechSubdivMap_walk_toChain_eq_zero_of_le hr q hlen

/-- If $4 r < \ell_e$ for every bounded edge $e$, then $\Psi_r$ is injective. -/
theorem injective_intrinsicCechSubdivMap_of_four_mul_lt (G : MetricGraph V BEdge Ray)
    [Fintype BEdge] [Fact G.IsPreconnected] (r : ℝ) (hr : 0 < r)
    (hlt : ∀ e : BEdge, 4 * r < G.edgeLen e) :
    Function.Injective (G.intrinsicCechSubdivMap r hr) := by
  rw [← LinearMap.ker_eq_bot, G.ker_intrinsicCechSubdivMap_eq r hr, Submodule.span_eq_bot]
  intro z hz; by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr
    (mt (chainSupport_eq_empty_iff z.1).mp (fun h0 ↦ hne (Subtype.ext h0)))
  have hle : G.edgeLen e ≤ G.chainLength z.1 := by
    rw [G.chainLength_def]; exact Finset.single_le_sum (fun e' _ ↦ G.edgeLen_nonneg e') he
  linarith [hlt e, hz.out]

/-- Non-vacuity witness on the single-loop metric graph of perimeter `4`: the underlying point
space is `Nontrivial`, $\Psi_{1/2} \ne 0$, and $\Psi_1 = 0$. -/
theorem exists_unitLoop4_intrinsicCechSubdivMap_witness :
    ∃ (G : MetricGraph Unit Unit Empty) (_ : Fact G.IsPreconnected),
      Nontrivial G.Point ∧
      G.intrinsicCechSubdivMap (1 / 2) (by norm_num) ≠ 0 ∧
      G.intrinsicCechSubdivMap 1 (by norm_num) = 0 := by
  let G : MetricGraph Unit Unit Empty :=
    ofEdgeLen (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ 4) (fun _ ↦ by norm_num) Empty.elim
  have hpre : Fact G.IsPreconnected := ⟨fun () () ↦ ⟨.nil ()⟩⟩
  refine ⟨G, hpre,
    ⟨⟨.vertex (), G.edgeMidpoint (), by rw [G.edgeMidpoint_def]; intro h; cases h⟩⟩, ?_, ?_⟩
  · intro h0
    have hinj := G.injective_intrinsicCechSubdivMap_of_four_mul_lt (1 / 2) (by norm_num)
      fun _ ↦ by simp [G]; norm_num
    let z : G.cycleSpace := ⟨singleChain (), (G.mem_cycleSpace_iff _).mpr
      (G.edgeBoundary_singleChain_of_loop rfl)⟩
    have : singleChain (BEdge := Unit) () () = 0 :=
      congrFun (congrArg Subtype.val (hinj (by simp [h0]) : z = 0)) ()
    simp [singleChain_self] at this
  · ext z
    exact LinearMap.mem_ker.mp <| (G.ker_intrinsicCechSubdivMap_eq 1 (by norm_num)).symm ▸
      Submodule.subset_span (show G.chainLength z.1 ≤ 4 * (1 : ℝ) from by
        rw [G.chainLength_def]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun e _ _ ↦ G.edgeLen_nonneg e).trans_eq (by simp [G]))
end QuarterKilling

end MetricGraph
