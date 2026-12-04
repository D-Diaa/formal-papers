module

public import PaperLib.Combinatorics.Enumerative.ConwayCoxeterFrieze.Basic
public import PaperLib.Combinatorics.Polytope.PolygonTriangulation.Flip

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Conway–Coxeter Triangulation Correspondence

Canonical bijection `(CC2)` between classical Conway–Coxeter frieze patterns of width `m`
(`ClassicalFrieze m`) and triangulations of a convex `(m + 3)`-gon
(`PaperLib.PolygonTriangulation (m + 3)`), together with vertex diagonal degrees, triangle counts,
ear-clipping degree updates, symmetry equivariance, the `entry = 1` diagonal skeleton
characterization, and Catalan enumeration.

Under the standard Conway–Coxeter chord indexing convention, a frieze entry `W(i, j)` corresponds
to the chord `[v_i, v_j]`, so the quiddity entry `a_i = W(i, i + 2)` counts the triangles incident
to vertex `v_{i + 1}` (`triangleCount T (i + 1)`), and an interior entry `W(d.lo, d.hi)` equals `1`
if and only if `d` is a diagonal of the associated triangulation.

## Main declarations

- `PaperLib.PolygonTriangulation.diagDegree`, `PaperLib.PolygonTriangulation.triangleCount`,
  `PaperLib.PolygonTriangulation.sum_diagDegree`, `PaperLib.PolygonTriangulation.sum_triangleCount`,
  `PaperLib.PolygonTriangulation.triangleCount_rotate`,
  `PaperLib.PolygonTriangulation.triangleCount_rotateInv`,
  `PaperLib.PolygonTriangulation.triangleCount_reflect`,
  `PaperLib.PolygonTriangulation.triangleCount_fan`,
  `PaperLib.PolygonTriangulation.ear_mem_iff_triangleCount_eq_one`,
  `PaperLib.PolygonTriangulation.triangleCount_cutVertexEquiv`,
  `PaperLib.PolygonTriangulation.eq_of_triangleCount_eq`:
  combinatorial vertex degrees and triangle counts on convex polygon triangulations, dihedral
  covariance, fan formula, ear detection, vertex-clipping updates, and degree uniqueness.
- `PaperLib.Combinatorics.ClassicalFrieze.exists_two_quiddityFin_eq_one`,
  `PaperLib.PolygonTriangulation.exists_two_triangleCount_eq_one`,
  `PaperLib.PolygonTriangulation.exists_two_ear_mem`:
  existence of at least two ear vertices (`quiddity = 1` / `triangleCount = 1`) for `1 ≤ m`.
- `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation`,
  `PaperLib.PolygonTriangulation.toFrieze`,
  `PaperLib.Combinatorics.ClassicalFrieze.triangulationEquiv`,
  `PaperLib.Combinatorics.ClassicalFrieze.quiddityFin_eq_triangleCount`,
  `PaperLib.Combinatorics.ClassicalFrieze.quiddityFin_eq_triangleCount_rotateInv`,
  `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation_eq_iff`,
  `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation_extendAtZero`,
  `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation_reduceAtZero`,
  `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation_shift`,
  `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation_reflect`:
  the classical Conway–Coxeter bijection `(CC2)`, order-independent characterization, cutting and
  gluing compatibility, and dihedral covariance.
- `PaperLib.Combinatorics.ClassicalFrieze.entry_eq_one_iff_mem_triangulation`,
  `PaperLib.Combinatorics.ClassicalFrieze.one_lt_entry_iff_notMem_triangulation`,
  `PaperLib.PolygonTriangulation.mem_iff_toFrieze_entry_eq_one`,
  `PaperLib.Combinatorics.ClassicalFrieze.card_filter_entry_eq_one`:
  exact identification of interior entries equal to `1` with triangulation diagonals.
- `PaperLib.Combinatorics.ClassicalFrieze.instFintype`,
  `PaperLib.Combinatorics.ClassicalFrieze.card_classicalFrieze`,
  `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation_triangleFrieze`,
  `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation_quadFriezeZero`,
  `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation_quadFriezeOne`,
  `PaperLib.Combinatorics.ClassicalFrieze.toTriangulation_pentagonFrieze`:
  Catalan enumeration `catalan (m + 1)` and concrete witnesses for `m = 0, 1, 2`.

## References

- J. H. Conway and H. S. M. Coxeter, *Triangulated polygons and frieze patterns*, The Mathematical
  Gazette 57 (1973), no. 401, 175–183, DOI `10.2307/3615561`.
- H. S. M. Coxeter, *Frieze patterns*, Acta Arithmetica 18 (1971), 297–310,
  DOI `10.4064/aa-18-1-297-310`.
- S. Morier-Genoud, *Coxeter's frieze patterns at the crossroads of algebra, geometry and
  combinatorics*, Bulletin of the London Mathematical Society 47 (2015), no. 6, 895–938,
  DOI `10.1112/blms/bdv070`.
- R. P. Stanley, *Catalan Numbers*, Cambridge University Press (2015),
  DOI `10.1017/cbo9781139871495`.
- T. Koshy, *Catalan Numbers with Applications*, Oxford University Press (2008),
  DOI `10.1093/acprof:oso/9780195334548.001.0001`.
-/

public section

open PaperLib

/-! ### 1. Vertex Diagonal Degrees, Triangle Counts, and Ear-Clipping Updates -/

private lemma fin_add_one_val {n : ℕ} [NeZero n] (v : Fin n) :
    (v + 1 : Fin n).val = if v.val + 1 < n then v.val + 1 else 0 := by
  have hv := v.isLt; have hn0 := NeZero.ne n
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have h1 : (1 : Fin n).val = 1 := by
      change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : v.val + 1 = n := by omega
      rw [this, Nat.mod_self]

private lemma fin_sub_one_val {n : ℕ} [NeZero n] (v : Fin n) :
    (v - 1 : Fin n).val = if v.val = 0 then n - 1 else v.val - 1 := by
  have hv := v.isLt; have hn0 := NeZero.ne n
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have h1 : (1 : Fin n).val = 1 := by
      change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.sub_def, h1]
    split_ifs with h0
    · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    · dsimp only
      rw [show n - 1 + v.val = (v.val - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

namespace PaperLib.PolygonDiagonal

private lemma rotate_lo_val' {n : ℕ} (d : PolygonDiagonal n) :
    d.rotate.lo.val = if d.hi.val + 1 < n then d.lo.val + 1 else 0 := by
  change (if h : d.hi.val + 1 < n then (⟨⟨d.lo.val + 1, _⟩, ⟨d.hi.val + 1, h⟩, _, _⟩ :
    PolygonDiagonal n) else ⟨⟨0, _⟩, ⟨d.lo.val + 1, _⟩, _, _⟩).lo.val = _
  split_ifs <;> rfl

private lemma rotate_hi_val' {n : ℕ} (d : PolygonDiagonal n) :
    d.rotate.hi.val = if d.hi.val + 1 < n then d.hi.val + 1 else d.lo.val + 1 := by
  change (if h : d.hi.val + 1 < n then (⟨⟨d.lo.val + 1, _⟩, ⟨d.hi.val + 1, h⟩, _, _⟩ :
    PolygonDiagonal n) else ⟨⟨0, _⟩, ⟨d.lo.val + 1, _⟩, _, _⟩).hi.val = _
  split_ifs <;> rfl

private lemma reflect_lo_val' {n : ℕ} (d : PolygonDiagonal n) :
    d.reflect.lo.val = n - 1 - d.hi.val := rfl

private lemma reflect_hi_val' {n : ℕ} (d : PolygonDiagonal n) :
    d.reflect.hi.val = n - 1 - d.lo.val := rfl

private lemma rotateInv_lo_val' {n : ℕ} (d : PolygonDiagonal n) :
    d.rotateInv.lo.val = if d.lo.val = 0 then d.hi.val - 1 else d.lo.val - 1 := by
  change (if h : d.lo.val = 0 then (⟨⟨d.hi.val - 1, _⟩, ⟨n - 1, _⟩, _, _⟩ :
    PolygonDiagonal n) else ⟨⟨d.lo.val - 1, _⟩, ⟨d.hi.val - 1, _⟩, _, _⟩).lo.val = _
  split_ifs <;> rfl

private lemma rotateInv_hi_val' {n : ℕ} (d : PolygonDiagonal n) :
    d.rotateInv.hi.val = if d.lo.val = 0 then n - 1 else d.hi.val - 1 := by
  change (if h : d.lo.val = 0 then (⟨⟨d.hi.val - 1, _⟩, ⟨n - 1, _⟩, _, _⟩ :
    PolygonDiagonal n) else ⟨⟨d.lo.val - 1, _⟩, ⟨d.hi.val - 1, _⟩, _, _⟩).hi.val = _
  split_ifs <;> rfl

private lemma ear_lo_val' {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (ear hn i).lo.val = if i.val = 0 then 1 else if i.val + 1 = n then 0 else i.val - 1 := by
  rw [ear_def]; split_ifs <;> rfl

private lemma ear_hi_val' {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (ear hn i).hi.val = if i.val = 0 then n - 1 else if i.val + 1 = n then n - 2 else i.val + 1 :=
  by rw [ear_def]; split_ifs <;> rfl

/-- Rotating a diagonal by `+1 (mod n)` shifts endpoint incidence by `+1 (mod n)`. -/
theorem rotate_incident_add_one_iff {n : ℕ} [NeZero n] (d : PolygonDiagonal n) (v : Fin n) :
    d.rotate.lo = v + 1 ∨ d.rotate.hi = v + 1 ↔ d.lo = v ∨ d.hi = v := by
  have h1 := d.lo_add_one_lt_hi; have hv := v.isLt
  by_cases hhi : d.hi.val + 1 < n <;> by_cases hv1 : v.val + 1 < n <;>
    simp only [Fin.ext_iff, rotate_lo_val', rotate_hi_val', fin_add_one_val, hhi, hv1, ↓reduceIte]
  · omega
  · omega
  · omega
  · have hdhiv : d.hi.val = v.val := by omega
    simp [hdhiv]

/-- Rotating a diagonal by `-1 (mod n)` shifts endpoint incidence by `-1 (mod n)`. -/
theorem rotateInv_incident_iff {n : ℕ} [NeZero n] (d : PolygonDiagonal n) (v : Fin n) :
    d.rotateInv.lo = v ∨ d.rotateInv.hi = v ↔ d.lo = v + 1 ∨ d.hi = v + 1 := by
  simpa only [_root_.PolygonDiagonal.rotate_rotateInv] using
    (rotate_incident_add_one_iff d.rotateInv v).symm

/-- Reflecting a diagonal across `i ↦ n - 1 - i` reflects endpoint incidence via `Fin.rev`. -/
theorem reflect_incident_iff {n : ℕ} (d : PolygonDiagonal n) (v : Fin n) :
    d.reflect.lo = v ∨ d.reflect.hi = v ↔ d.lo = Fin.rev v ∨ d.hi = Fin.rev v := by
  have h1 := d.lo_add_one_lt_hi; have hv := v.isLt
  simp only [Fin.ext_iff, reflect_lo_val', reflect_hi_val', Fin.val_rev]; omega

/-- A vertex `v` is an endpoint of `ear hn i` iff `v` is a cyclic neighbor `i - 1` or `i + 1`. -/
theorem ear_incident_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i v : Fin n) :
    (ear hn i).lo = v ∨ (ear hn i).hi = v ↔ v = i - 1 ∨ v = i + 1 := by
  have hi := i.isLt; have hv := v.isLt
  simp only [Fin.ext_iff, ear_lo_val', ear_hi_val', fin_sub_one_val, fin_add_one_val]
  split_ifs <;> omega

/-- Vertex map `Fin (n - 1) ↪ Fin n` skipping vertex `i`, matching `cutVertexLift`. -/
def cutVertexMap {n : ℕ} (i : Fin n) : Fin (n - 1) ↪ Fin n where
  toFun u := ⟨if u.val < i.val then u.val else u.val + 1, by
    have := u.isLt; have := i.isLt; split_ifs <;> omega⟩
  inj' u₁ u₂ h := by
    have hv := congrArg Fin.val h; dsimp only at hv
    ext; split_ifs at hv <;> omega

lemma cutVertexMap_def {n : ℕ} (i : Fin n) (u : Fin (n - 1)) :
    (cutVertexMap i u).val = if u.val < i.val then u.val else u.val + 1 := by
  unfold cutVertexMap; rfl

@[simp, grind =] lemma cutVertexMap_val {n : ℕ} (i : Fin n) (u : Fin (n - 1)) :
    (cutVertexMap i u).val = if u.val < i.val then u.val else u.val + 1 := by
  rw [cutVertexMap_def]

theorem cutVertexMap_ne {n : ℕ} (i : Fin n) (u : Fin (n - 1)) : cutVertexMap i u ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [cutVertexMap_val] at hv; split_ifs at hv <;> omega

@[simp] theorem cutVertexLift_lo_eq {n : ℕ} (hn : 4 ≤ n) (i : Fin n)
    (e : PolygonDiagonal (n - 1)) : (cutVertexLift hn i e).lo = cutVertexMap i e.lo := by
  ext; simp

@[simp] theorem cutVertexLift_hi_eq {n : ℕ} (hn : 4 ≤ n) (i : Fin n)
    (e : PolygonDiagonal (n - 1)) : (cutVertexLift hn i e).hi = cutVertexMap i e.hi := by
  ext; simp

theorem exists_cutVertexMap_eq {n : ℕ} {i v : Fin n} (hvi : v ≠ i) :
    ∃ u : Fin (n - 1), cutVertexMap i u = v := by
  have hi := i.isLt; have hv := v.isLt
  have hne : v.val ≠ i.val := fun h ↦ hvi (Fin.ext h)
  refine ⟨⟨if v.val < i.val then v.val else v.val - 1, by split_ifs <;> omega⟩, ?_⟩
  ext; rw [cutVertexMap_val]; dsimp only; split_ifs <;> omega

end PaperLib.PolygonDiagonal

namespace PaperLib.PolygonTriangulation

/-- The number of diagonals in `T.diagonals` incident to vertex `v`. -/
def diagDegree {n : ℕ} (T : PolygonTriangulation n) (v : Fin n) : ℕ :=
  (T.diagonals.filter fun d ↦ d.lo = v ∨ d.hi = v).card

lemma diagDegree_def {n : ℕ} (T : PolygonTriangulation n) (v : Fin n) :
    T.diagDegree v = (T.diagonals.filter fun d ↦ d.lo = v ∨ d.hi = v).card := by
  unfold diagDegree; rfl

theorem diagDegree_eq_card_inter_chordsFromVertex {n : ℕ} (T : PolygonTriangulation n)
    (v : Fin n) :
    T.diagDegree v = (T.diagonals ∩ PolygonDiagonal.chordsFromVertex n v).card := by
  rw [diagDegree_def]; congr 1; ext d
  simp [Finset.mem_filter, Finset.mem_inter, PolygonDiagonal.mem_chordsFromVertex]

/-- The number of triangles incident to vertex `v` in `T`, equal to `T.diagDegree v + 1`. -/
def triangleCount {n : ℕ} (T : PolygonTriangulation n) (v : Fin n) : ℕ :=
  T.diagDegree v + 1

lemma triangleCount_def {n : ℕ} (T : PolygonTriangulation n) (v : Fin n) :
    T.triangleCount v = T.diagDegree v + 1 := by
  unfold triangleCount; rfl

theorem triangleCount_pos {n : ℕ} (T : PolygonTriangulation n) (v : Fin n) :
    0 < T.triangleCount v := by rw [triangleCount_def]; omega

theorem one_le_triangleCount {n : ℕ} (T : PolygonTriangulation n) (v : Fin n) :
    1 ≤ T.triangleCount v := T.triangleCount_pos v

@[simp, grind =] theorem diagDegree_of_le_three {n : ℕ} (hn : n ≤ 3)
    (T : PolygonTriangulation n) (v : Fin n) : T.diagDegree v = 0 := by
  have := PolygonDiagonal.isEmpty_of_lt_four (n := n) (by omega)
  rw [diagDegree_def, Finset.eq_empty_of_isEmpty (T.diagonals.filter _), Finset.card_empty]

@[simp, grind =] theorem triangleCount_of_le_three {n : ℕ} (hn : n ≤ 3)
    (T : PolygonTriangulation n) (v : Fin n) : T.triangleCount v = 1 := by
  rw [triangleCount_def, diagDegree_of_le_three hn]

/-- Handshaking sum of vertex diagonal degrees: `∑ v, T.diagDegree v = 2 * (n - 3)`. -/
theorem sum_diagDegree {n : ℕ} (T : PolygonTriangulation n) :
    ∑ v : Fin n, T.diagDegree v = 2 * (n - 3) := by
  simp only [diagDegree_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ d ∈ T.diagonals,
      (∑ v : Fin n, if d.lo = v ∨ d.hi = v then 1 else 0) = 2 := fun d _ ↦ by
    have hsplit : ∀ v : Fin n,
        (if d.lo = v ∨ d.hi = v then 1 else 0) =
          (if v = d.lo then 1 else 0) + (if v = d.hi then 1 else 0) := fun v ↦ by
      have hne := d.lo_ne_hi
      by_cases h1 : d.lo = v <;> by_cases h2 : d.hi = v <;> simp_all [eq_comm]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, T.card_diagonals, mul_comm]

theorem sum_triangleCount {n : ℕ} (T : PolygonTriangulation n) :
    ∑ v : Fin n, T.triangleCount v = 2 * (n - 3) + n := by
  simp only [triangleCount_def, Finset.sum_add_distrib, sum_diagDegree, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem sum_triangleCount_of_three_le {n : ℕ} (hn : 3 ≤ n) (T : PolygonTriangulation n) :
    ∑ v : Fin n, T.triangleCount v = 3 * (n - 2) := by rw [sum_triangleCount]; omega

private theorem card_filter_map_equiv {n : ℕ} (T : PolygonTriangulation n)
    (e : PolygonDiagonal n ≃ PolygonDiagonal n) (p : PolygonDiagonal n → Prop)
    [DecidablePred p] (q : PolygonDiagonal n → Prop) [DecidablePred q]
    (hpq : ∀ d : PolygonDiagonal n, p (e d) ↔ q d) :
    ((T.diagonals.map e.toEmbedding).filter p).card = (T.diagonals.filter q).card := by
  rw [Finset.filter_map, Finset.card_map]; congr 1; ext d; simp [hpq]

theorem diagDegree_rotate_add_one {n : ℕ} [NeZero n] (T : PolygonTriangulation n) (v : Fin n) :
    T.rotate.diagDegree (v + 1) = T.diagDegree v := by
  rw [diagDegree_def, rotate_def, diagDegree_def]
  exact card_filter_map_equiv T (PolygonDiagonal.rotateEquiv n) _ _
    fun d ↦ PolygonDiagonal.rotate_incident_add_one_iff d v

@[simp] theorem diagDegree_rotate {n : ℕ} [NeZero n] (T : PolygonTriangulation n) (v : Fin n) :
    T.rotate.diagDegree v = T.diagDegree (v - 1) := by
  simpa only [sub_add_cancel] using diagDegree_rotate_add_one T (v - 1)

@[simp] theorem diagDegree_rotateInv {n : ℕ} [NeZero n] (T : PolygonTriangulation n) (v : Fin n) :
    T.rotateInv.diagDegree v = T.diagDegree (v + 1) := by
  rw [diagDegree_def, rotateInv_def, diagDegree_def]
  exact card_filter_map_equiv T (PolygonDiagonal.rotateEquiv n).symm _ _
    fun d ↦ PolygonDiagonal.rotateInv_incident_iff d v

@[simp] theorem diagDegree_reflect {n : ℕ} (T : PolygonTriangulation n) (v : Fin n) :
    T.reflect.diagDegree v = T.diagDegree (Fin.rev v) := by
  rw [diagDegree_def, reflect_def, diagDegree_def]
  exact card_filter_map_equiv T (PolygonDiagonal.reflectEquiv n) _ _
    fun d ↦ PolygonDiagonal.reflect_incident_iff d v

theorem triangleCount_rotate_add_one {n : ℕ} [NeZero n] (T : PolygonTriangulation n) (v : Fin n) :
    T.rotate.triangleCount (v + 1) = T.triangleCount v := by
  simp only [triangleCount_def, diagDegree_rotate_add_one]

@[simp] theorem triangleCount_rotate {n : ℕ} [NeZero n] (T : PolygonTriangulation n) (v : Fin n) :
    T.rotate.triangleCount v = T.triangleCount (v - 1) := by
  simp only [triangleCount_def, diagDegree_rotate]

@[simp] theorem triangleCount_rotateInv {n : ℕ} [NeZero n]
    (T : PolygonTriangulation n) (v : Fin n) :
    T.rotateInv.triangleCount v = T.triangleCount (v + 1) := by
  simp only [triangleCount_def, diagDegree_rotateInv]

@[simp] theorem triangleCount_reflect {n : ℕ} (T : PolygonTriangulation n) (v : Fin n) :
    T.reflect.triangleCount v = T.triangleCount (Fin.rev v) := by
  simp only [triangleCount_def, diagDegree_reflect]

theorem triangleCount_iterate_rotateInv {n : ℕ} [NeZero n]
    (T : PolygonTriangulation n) (k : ℕ) (v : Fin n) :
    ((rotateEquiv n).symm^[k] T).triangleCount v =
      T.triangleCount ⟨(v.val + k) % n, Nat.mod_lt _ v.pos⟩ := by
  induction k generalizing v with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero, Nat.mod_eq_of_lt v.isLt, Fin.eta]
  | succ k ih =>
    rw [Function.iterate_succ_apply', rotateEquiv_symm_apply, triangleCount_rotateInv, ih]
    congr 1; ext; dsimp only
    have hv := v.isLt; rw [fin_add_one_val]
    split_ifs with h
    · rw [add_assoc, add_comm 1 k]
    · rw [zero_add, show v.val + (k + 1) = n + k by omega, Nat.add_mod_left]

theorem triangleCount_iterate_rotateInv_fin {n : ℕ} [NeZero n]
    (T : PolygonTriangulation n) (k v : Fin n) :
    ((rotateEquiv n).symm^[k.val] T).triangleCount v = T.triangleCount (v + k) := by
  rw [triangleCount_iterate_rotateInv]; rfl

theorem triangleCount_iterate_rotate_fin {n : ℕ} [NeZero n]
    (T : PolygonTriangulation n) (k v : Fin n) :
    ((rotateEquiv n)^[k.val] T).triangleCount (v + k) = T.triangleCount v := by
  have hid : ∀ m (T' : PolygonTriangulation n),
      (rotateEquiv n).symm^[m] ((rotateEquiv n)^[m] T') = T' := fun m ↦ by
    induction m with
    | zero => intro T'; rfl
    | succ m ih =>
      intro T'
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Equiv.symm_apply_apply, ih]
  have h := triangleCount_iterate_rotateInv_fin ((rotateEquiv n)^[k.val] T) k v
  rw [hid k.val T] at h; exact h.symm

theorem triangleCount_iterate_rotate_sub_fin {n : ℕ} [NeZero n]
    (T : PolygonTriangulation n) (k v : Fin n) :
    ((rotateEquiv n)^[k.val] T).triangleCount v = T.triangleCount (v - k) := by
  simpa only [sub_add_cancel] using triangleCount_iterate_rotate_fin T k (v - k)

theorem diagDegree_fan_self {n : ℕ} (v : Fin n) : (fan n v).diagDegree v = n - 3 := by
  rw [diagDegree_def, fan_diagonals, Finset.filter_true_of_mem fun d hd ↦
    PolygonDiagonal.mem_chordsFromVertex.mp hd, PolygonDiagonal.card_chordsFromVertex]

theorem triangleCount_fan_self {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    (fan n v).triangleCount v = n - 2 := by rw [triangleCount_def, diagDegree_fan_self]; omega

private theorem diagDegree_fan_adj {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v w : Fin n)
    (hw : w = v + 1 ∨ w = v - 1) : (fan n v).diagDegree w = 0 := by
  rw [diagDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd
  simp only [fan_diagonals, PolygonDiagonal.mem_chordsFromVertex] at hd
  have h1 := d.lo_add_one_lt_hi; have h3 := d.not_wrap
  rcases hw with hweq | hweq <;> rw [hweq] <;>
    simp only [Fin.ext_iff, fin_add_one_val, fin_sub_one_val] <;>
    rcases hd with hlo | hhi <;>
    (have := congrArg Fin.val (by first | exact hlo | exact hhi);
      split_ifs <;> omega)

theorem diagDegree_fan_add_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin n) :
    (fan n v).diagDegree (v + 1) = 0 := diagDegree_fan_adj hn v (v + 1) (Or.inl rfl)

theorem triangleCount_fan_add_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin n) :
    (fan n v).triangleCount (v + 1) = 1 := by rw [triangleCount_def, diagDegree_fan_add_one hn]

theorem diagDegree_fan_sub_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin n) :
    (fan n v).diagDegree (v - 1) = 0 := diagDegree_fan_adj hn v (v - 1) (Or.inr rfl)

theorem triangleCount_fan_sub_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin n) :
    (fan n v).triangleCount (v - 1) = 1 := by rw [triangleCount_def, diagDegree_fan_sub_one hn]

theorem diagDegree_fan_of_ne {n : ℕ} [NeZero n] (hn : 4 ≤ n) {v w : Fin n}
    (h0 : w ≠ v) (h1 : w ≠ v + 1) (h2 : w ≠ v - 1) : (fan n v).diagDegree w = 1 := by
  have hv := v.isLt; have hw := w.isLt
  have h0' : w.val ≠ v.val := fun h ↦ h0 (Fin.ext h)
  have h1' : w.val ≠ (v + 1).val := fun h ↦ h1 (Fin.ext h)
  have h2' : w.val ≠ (v - 1).val := fun h ↦ h2 (Fin.ext h)
  rw [fin_add_one_val] at h1'; rw [fin_sub_one_val] at h2'
  have hsep : v.val + 1 < w.val ∨ w.val + 1 < v.val := by split_ifs at h1' h2' <;> omega
  have hwrap : ¬ (v.val = 0 ∧ w.val + 1 = n) ∧ ¬ (w.val = 0 ∧ v.val + 1 = n) := by
    split_ifs at h1' h2' <;> omega
  let d0 := PolygonDiagonal.ofPair v w hsep hwrap
  have hsing : ((fan n v).diagonals.filter fun d ↦ d.lo = w ∨ d.hi = w) = {d0} := by
    ext d
    simp only [Finset.mem_filter, fan_diagonals, PolygonDiagonal.mem_chordsFromVertex,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hv_mem, hw_mem⟩
      rcases hsep with hlt | hgt
      · have hlo : d.lo = v := by
          rcases hv_mem with rfl | rfl
          · rfl
          · exfalso; rcases hw_mem with rfl | rfl
            · have := d.lo_lt_hi; omega
            · exact h0' rfl
        have hhi : d.hi = w := by
          rcases hw_mem with hdw | rfl
          · have := d.lo_lt_hi; rw [hlo] at this; omega
          · rfl
        ext <;> simp [d0, hlo, hhi, hlt]
      · have hlo : d.lo = w := by
          rcases hw_mem with rfl | rfl
          · rfl
          · exfalso; rcases hv_mem with rfl | rfl
            · have := d.lo_lt_hi; omega
            · exact h0' rfl
        have hhi : d.hi = v := by
          rcases hv_mem with hdv | rfl
          · have := d.lo_lt_hi; rw [hlo] at this; omega
          · rfl
        ext <;> simp [d0, hlo, hhi, hgt]
    · rintro rfl
      rcases hsep with hlt | hgt
      · exact ⟨Or.inl (PolygonDiagonal.ofPair_lo_of_lt v w _ hwrap hlt),
          Or.inr (PolygonDiagonal.ofPair_hi_of_lt v w _ hwrap hlt)⟩
      · exact ⟨Or.inr (PolygonDiagonal.ofPair_hi_of_gt v w _ hwrap hgt),
          Or.inl (PolygonDiagonal.ofPair_lo_of_gt v w _ hwrap hgt)⟩
  rw [diagDegree_def, hsing, Finset.card_singleton]

theorem triangleCount_fan_of_ne {n : ℕ} [NeZero n] (hn : 4 ≤ n) {v w : Fin n}
    (h0 : w ≠ v) (h1 : w ≠ v + 1) (h2 : w ≠ v - 1) : (fan n v).triangleCount w = 2 := by
  rw [triangleCount_def, diagDegree_fan_of_ne hn h0 h1 h2]

/-- Explicit piecewise formula for `(fan n v).triangleCount w` when `4 ≤ n`. -/
theorem triangleCount_fan {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v w : Fin n) :
    (fan n v).triangleCount w =
      if w = v then n - 2 else if w = v + 1 ∨ w = v - 1 then 1 else 2 := by
  split_ifs with h0 hadj
  · rw [h0]; exact triangleCount_fan_self hn v
  · rcases hadj with hadj | hadj <;> rw [hadj]
    · exact triangleCount_fan_add_one hn v
    · exact triangleCount_fan_sub_one hn v
  · push Not at hadj
    exact triangleCount_fan_of_ne hn h0 hadj.1 hadj.2

/-- Ear diagonal membership criterion: `ear hn i ∈ T.diagonals` iff `T.diagDegree i = 0`. -/
theorem ear_mem_iff_diagDegree_eq_zero {n : ℕ} (hn : 4 ≤ n)
    (T : PolygonTriangulation n) (i : Fin n) :
    PolygonDiagonal.ear hn i ∈ T.diagonals ↔ T.diagDegree i = 0 := by
  rw [diagDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hmem d hdT
    have hnc := T.not_crosses_of_mem hmem hdT
    rwa [PolygonDiagonal.ear_crosses_iff] at hnc
  · intro hno
    refine T.mem_of_not_crosses fun d hdT hc ↦ ?_
    rw [PolygonDiagonal.ear_crosses_iff] at hc
    exact hno hdT hc

/-- Ear diagonal membership criterion: `ear hn i ∈ T.diagonals` iff `T.triangleCount i = 1`. -/
theorem ear_mem_iff_triangleCount_eq_one {n : ℕ} (hn : 4 ≤ n)
    (T : PolygonTriangulation n) (i : Fin n) :
    PolygonDiagonal.ear hn i ∈ T.diagonals ↔ T.triangleCount i = 1 := by
  rw [triangleCount_def, ear_mem_iff_diagDegree_eq_zero]; omega

theorem exists_triangleCount_eq_one {n : ℕ} (hn : 3 ≤ n) (T : PolygonTriangulation n) :
    ∃ i : Fin n, T.triangleCount i = 1 := by
  by_cases hn4 : n < 4
  · exact ⟨⟨0, by omega⟩, T.triangleCount_of_le_three (by omega) _⟩
  · push Not at hn4
    obtain ⟨d, hdT, hdEar⟩ := exists_ear_mem hn4 T
    obtain ⟨_, i, rfl⟩ := (PolygonDiagonal.isEar_def d).mp hdEar
    exact ⟨i, (ear_mem_iff_triangleCount_eq_one hn4 T i).mp hdT⟩

theorem two_le_triangleCount_sub_one_of_ear_mem {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {T : PolygonTriangulation n} {i : Fin n} (h : PolygonDiagonal.ear hn i ∈ T.diagonals) :
    2 ≤ T.triangleCount (i - 1) := by
  have hmem : PolygonDiagonal.ear hn i ∈ T.diagonals.filter
      fun d ↦ d.lo = i - 1 ∨ d.hi = i - 1 :=
    Finset.mem_filter.mpr ⟨h, (PolygonDiagonal.ear_incident_iff hn i (i - 1)).mpr (Or.inl rfl)⟩
  have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [triangleCount_def, diagDegree_def]; omega

theorem two_le_triangleCount_add_one_of_ear_mem {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {T : PolygonTriangulation n} {i : Fin n} (h : PolygonDiagonal.ear hn i ∈ T.diagonals) :
    2 ≤ T.triangleCount (i + 1) := by
  have hmem : PolygonDiagonal.ear hn i ∈ T.diagonals.filter
      fun d ↦ d.lo = i + 1 ∨ d.hi = i + 1 :=
    Finset.mem_filter.mpr ⟨h, (PolygonDiagonal.ear_incident_iff hn i (i + 1)).mpr (Or.inr rfl)⟩
  have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [triangleCount_def, diagDegree_def]; omega

private theorem filter_cutVertexEquiv_symm_eq {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i : Fin n)
    (T' : PolygonTriangulation (n - 1)) (u : Fin (n - 1)) :
    ((cutVertexEquiv hn i).symm T').1.diagonals.filter
        (fun d ↦ d.lo = PolygonDiagonal.cutVertexMap i u ∨
          d.hi = PolygonDiagonal.cutVertexMap i u) =
      (if PolygonDiagonal.cutVertexMap i u = i - 1 ∨ PolygonDiagonal.cutVertexMap i u = i + 1 then
        {PolygonDiagonal.ear hn i} else ∅) ∪
      (T'.diagonals.filter fun e ↦ e.lo = u ∨ e.hi = u).map
        (PolygonDiagonal.cutVertexLift hn i) := by
  have hmem_iff : ∀ e : PolygonDiagonal (n - 1),
      PolygonDiagonal.cutVertexLift hn i e ∈ ((cutVertexEquiv hn i).symm T').1.diagonals ↔
        e ∈ T'.diagonals := fun e ↦ by
    rw [← mem_cutVertexEquiv_iff hn i ((cutVertexEquiv hn i).symm T').2, Equiv.apply_symm_apply]
  have hsymm : ((cutVertexEquiv hn i).symm T').1.diagonals =
      insert (PolygonDiagonal.ear hn i)
        (T'.diagonals.map (PolygonDiagonal.cutVertexLift hn i)) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_map]
    constructor
    · intro hd
      by_cases hed : d = PolygonDiagonal.ear hn i
      · exact Or.inl hed
      · have hnc := ((cutVertexEquiv hn i).symm T').1.not_crosses_of_mem
          ((cutVertexEquiv hn i).symm T').2 hd
        rw [PolygonDiagonal.ear_crosses_iff, not_or] at hnc
        obtain ⟨e, rfl⟩ := (PolygonDiagonal.exists_cutVertexLift_iff hn i).mpr ⟨hed, hnc.1, hnc.2⟩
        exact Or.inr ⟨e, (hmem_iff e).mp hd, rfl⟩
    · rintro (rfl | ⟨e, he, rfl⟩)
      · exact ((cutVertexEquiv hn i).symm T').2
      · exact (hmem_iff e).mpr he
  rw [hsymm]
  ext d
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨rfl | ⟨e, he, hd1⟩, hinc⟩
    · left; rw [PolygonDiagonal.ear_incident_iff] at hinc
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hinc h]
      exact Finset.mem_singleton_self _
    · right; refine ⟨e, ⟨he, ?_⟩, hd1⟩
      rw [← hd1, PolygonDiagonal.cutVertexLift_lo_eq, PolygonDiagonal.cutVertexLift_hi_eq] at hinc
      simpa only [(PolygonDiagonal.cutVertexMap i).injective.eq_iff] using hinc
  · rintro (h | ⟨e, ⟨he, hinc⟩, rfl⟩)
    · split_ifs at h with hadj
      · rw [Finset.mem_singleton] at h; subst h
        exact ⟨Or.inl rfl, (PolygonDiagonal.ear_incident_iff hn i _).mpr hadj⟩
      · simp at h
    · refine ⟨Or.inr ⟨e, he, rfl⟩, ?_⟩
      simpa only [PolygonDiagonal.cutVertexLift_lo_eq, PolygonDiagonal.cutVertexLift_hi_eq,
        (PolygonDiagonal.cutVertexMap i).injective.eq_iff] using hinc

theorem diagDegree_cutVertexEquiv_symm {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i : Fin n)
    (T' : PolygonTriangulation (n - 1)) (u : Fin (n - 1)) :
    ((cutVertexEquiv hn i).symm T').1.diagDegree (PolygonDiagonal.cutVertexMap i u) =
      T'.diagDegree u +
        if PolygonDiagonal.cutVertexMap i u = i - 1 ∨
            PolygonDiagonal.cutVertexMap i u = i + 1 then 1 else 0 := by
  rw [diagDegree_def, filter_cutVertexEquiv_symm_eq, diagDegree_def]
  have hdisj : Disjoint
      (if PolygonDiagonal.cutVertexMap i u = i - 1 ∨ PolygonDiagonal.cutVertexMap i u = i + 1 then
        {PolygonDiagonal.ear hn i} else (∅ : Finset (PolygonDiagonal n)))
      ((T'.diagonals.filter fun e ↦ e.lo = u ∨ e.hi = u).map
        (PolygonDiagonal.cutVertexLift hn i)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_map, Finset.mem_filter] at hd2
    obtain ⟨e, _, rfl⟩ := hd2
    split_ifs at hd1
    · rw [Finset.mem_singleton] at hd1; exact PolygonDiagonal.cutVertexLift_ne_ear hn i e hd1
    · simp at hd1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, add_comm]
  split_ifs <;> simp

theorem triangleCount_cutVertexEquiv_symm {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i : Fin n)
    (T' : PolygonTriangulation (n - 1)) (u : Fin (n - 1)) :
    ((cutVertexEquiv hn i).symm T').1.triangleCount (PolygonDiagonal.cutVertexMap i u) =
      T'.triangleCount u +
        if PolygonDiagonal.cutVertexMap i u = i - 1 ∨
            PolygonDiagonal.cutVertexMap i u = i + 1 then 1 else 0 := by
  simp only [triangleCount_def, diagDegree_cutVertexEquiv_symm]; omega

theorem diagDegree_cutVertexEquiv {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i : Fin n)
    {T : PolygonTriangulation n} (h : PolygonDiagonal.ear hn i ∈ T.diagonals)
    (u : Fin (n - 1)) :
    (cutVertexEquiv hn i ⟨T, h⟩).diagDegree u =
      if PolygonDiagonal.cutVertexMap i u = i - 1 ∨ PolygonDiagonal.cutVertexMap i u = i + 1 then
        T.diagDegree (PolygonDiagonal.cutVertexMap i u) - 1
      else
        T.diagDegree (PolygonDiagonal.cutVertexMap i u) := by
  have heq := diagDegree_cutVertexEquiv_symm hn i (cutVertexEquiv hn i ⟨T, h⟩) u
  simp only [Equiv.symm_apply_apply] at heq
  rw [heq]; split_ifs <;> omega

theorem triangleCount_cutVertexEquiv {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i : Fin n)
    {T : PolygonTriangulation n} (h : PolygonDiagonal.ear hn i ∈ T.diagonals)
    (u : Fin (n - 1)) :
    (cutVertexEquiv hn i ⟨T, h⟩).triangleCount u =
      if PolygonDiagonal.cutVertexMap i u = i - 1 ∨ PolygonDiagonal.cutVertexMap i u = i + 1 then
        T.triangleCount (PolygonDiagonal.cutVertexMap i u) - 1
      else
        T.triangleCount (PolygonDiagonal.cutVertexMap i u) := by
  have heq := triangleCount_cutVertexEquiv_symm hn i (cutVertexEquiv hn i ⟨T, h⟩) u
  simp only [Equiv.symm_apply_apply] at heq
  rw [heq]; split_ifs <;> omega

/-- Uniqueness of triangulations from vertex triangle counts. -/
theorem eq_of_triangleCount_eq {n : ℕ} {T₁ T₂ : PolygonTriangulation n}
    (h : ∀ v : Fin n, T₁.triangleCount v = T₂.triangleCount v) : T₁ = T₂ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn4 : n < 4
    · obtain ⟨T₀, huniq⟩ := Fintype.card_eq_one_iff.mp
        (card_polygonTriangulation_of_le_three (n := n) (by omega))
      exact (huniq T₁).trans (huniq T₂).symm
    · push Not at hn4
      have : NeZero n := ⟨by omega⟩
      obtain ⟨i, hi₁⟩ := exists_triangleCount_eq_one (by omega) T₁
      have hi₂ : T₂.triangleCount i = 1 := (h i).symm.trans hi₁
      have he₁ : PolygonDiagonal.ear hn4 i ∈ T₁.diagonals :=
        (ear_mem_iff_triangleCount_eq_one hn4 T₁ i).mpr hi₁
      have he₂ : PolygonDiagonal.ear hn4 i ∈ T₂.diagonals :=
        (ear_mem_iff_triangleCount_eq_one hn4 T₂ i).mpr hi₂
      have hcut : cutVertexEquiv hn4 i ⟨T₁, he₁⟩ = cutVertexEquiv hn4 i ⟨T₂, he₂⟩ := by
        refine ih (n - 1) (by omega) fun u ↦ ?_
        rw [triangleCount_cutVertexEquiv hn4 i he₁ u, triangleCount_cutVertexEquiv hn4 i he₂ u,
          h (PolygonDiagonal.cutVertexMap i u)]
      exact congrArg Subtype.val ((cutVertexEquiv hn4 i).injective hcut)

end PaperLib.PolygonTriangulation

/-! ### 2. Classical Conway–Coxeter Triangulation Correspondence (`CC2`) -/

private lemma triangleCount_extendAtZero_step {m : ℕ}
    (F' : PaperLib.Combinatorics.ClassicalFrieze m) (T' : PolygonTriangulation (m + 3))
    (hT' : ∀ u : Fin (m + 3), F'.quiddityFin u = (T'.triangleCount (u + 1) : ℤ))
    (j : Fin (m + 4)) :
    (PaperLib.Combinatorics.ClassicalFrieze.extendAtZero F').quiddityFin j =
      (((PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4)
        ⟨1, by omega⟩).symm T').1.triangleCount (j + 1) : ℤ) := by
  let i₁ : Fin (m + 4) := ⟨1, by omega⟩
  let T₀ := ((PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4) i₁).symm T').1
  have hT0_ear : PolygonDiagonal.ear (by omega : 4 ≤ m + 4) i₁ ∈ T₀.diagonals :=
    ((PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4) i₁).symm T').2
  have hT0_one : T₀.triangleCount i₁ = 1 :=
    (PolygonTriangulation.ear_mem_iff_triangleCount_eq_one (by omega) T₀ i₁).mp hT0_ear
  have hjlt := j.isLt
  by_cases hj0 : j.val = 0
  · have hj1 : j + 1 = i₁ := by ext; rw [fin_add_one_val, hj0]; simp [i₁]
    rw [hj1, hT0_one, PaperLib.Combinatorics.ClassicalFrieze.quiddityFin_def, hj0]; simp
  · by_cases hj1 : j.val = 1
    · have hj2 : j + 1 = PolygonDiagonal.cutVertexMap i₁ ⟨1, by omega⟩ := by
        ext; rw [fin_add_one_val, hj1, PolygonDiagonal.cutVertexMap_val]; simp [i₁]
      have hadj : PolygonDiagonal.cutVertexMap i₁ ⟨1, by omega⟩ = i₁ + 1 := by
        ext; rw [PolygonDiagonal.cutVertexMap_val, fin_add_one_val]; simp [i₁]
      rw [hj2, PolygonTriangulation.triangleCount_cutVertexEquiv_symm (by omega)
          i₁ T' ⟨1, by omega⟩,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hadj) h]
      have h0 : (⟨1, by omega⟩ : Fin (m + 3)) = ⟨0, by omega⟩ + 1 := by
        ext; rw [fin_add_one_val]; simp
      have hIH := hT' ⟨0, by omega⟩
      rw [← h0, PaperLib.Combinatorics.ClassicalFrieze.quiddityFin_def] at hIH
      dsimp only [Fin.val_zero] at hIH
      rw [Nat.cast_zero] at hIH
      rw [PaperLib.Combinatorics.ClassicalFrieze.quiddityFin_def, hj1, Nat.cast_one,
        PaperLib.Combinatorics.ClassicalFrieze.quiddity_extendAtZero_one, hIH]; push_cast; ring
    · by_cases hjtop : j.val ≤ m + 2
      · let u : Fin (m + 3) := ⟨j.val, by omega⟩
        have hju : j + 1 = PolygonDiagonal.cutVertexMap i₁ u := by
          ext; rw [fin_add_one_val, PolygonDiagonal.cutVertexMap_val]
          simp only [u, i₁]; split_ifs <;> omega
        have hne_sub : PolygonDiagonal.cutVertexMap i₁ u ≠ i₁ - 1 := by
          intro h; have hv := congrArg Fin.val h
          rw [PolygonDiagonal.cutVertexMap_val, fin_sub_one_val] at hv
          simp only [u, i₁] at hv; split_ifs at hv <;> omega
        have hne_add : PolygonDiagonal.cutVertexMap i₁ u ≠ i₁ + 1 := by
          intro h; have hv := congrArg Fin.val h
          rw [PolygonDiagonal.cutVertexMap_val, fin_add_one_val] at hv
          simp only [u, i₁] at hv; split_ifs at hv <;> omega
        rw [hju, PolygonTriangulation.triangleCount_cutVertexEquiv_symm (by omega) i₁ T' u,
          ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> contradiction, add_zero]
        have hu1 : u = ⟨j.val - 1, by omega⟩ + 1 := by
          ext; rw [fin_add_one_val]; dsimp only [u]; split_ifs <;> omega
        have hIH := hT' ⟨j.val - 1, by omega⟩
        rw [← hu1, PaperLib.Combinatorics.ClassicalFrieze.quiddityFin_def] at hIH
        dsimp only at hIH
        rw [PaperLib.Combinatorics.ClassicalFrieze.quiddityFin_def,
          PaperLib.Combinatorics.ClassicalFrieze.quiddity_extendAtZero_of_two_le
            _ (by omega) (by omega),
          ← hIH]
        congr 1; omega
      · have hjval : j.val = m + 3 := by omega
        have hj0' : j + 1 = PolygonDiagonal.cutVertexMap i₁ ⟨0, by omega⟩ := by
          ext; rw [fin_add_one_val, hjval, PolygonDiagonal.cutVertexMap_val]; simp [i₁]
        have hadj : PolygonDiagonal.cutVertexMap i₁ ⟨0, by omega⟩ = i₁ - 1 := by
          ext; rw [PolygonDiagonal.cutVertexMap_val, fin_sub_one_val]; simp [i₁]
        rw [hj0', PolygonTriangulation.triangleCount_cutVertexEquiv_symm (by omega) i₁ T'
            ⟨0, by omega⟩,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hadj) h]
        have h0' : (⟨0, by omega⟩ : Fin (m + 3)) = ⟨m + 2, by omega⟩ + 1 := by
          ext; rw [fin_add_one_val]; simp
        have hIH := hT' ⟨m + 2, by omega⟩
        rw [← h0', PaperLib.Combinatorics.ClassicalFrieze.quiddityFin_def] at hIH
        dsimp only at hIH
        have hper' := F'.quiddity_add_period (-1)
        rw [show (-1 : ℤ) + ((m : ℤ) + 3) = ((m + 2 : ℕ) : ℤ) by push_cast; ring] at hper'
        have hper :=
          (PaperLib.Combinatorics.ClassicalFrieze.extendAtZero F').quiddity_add_period (-1)
        push_cast at hper
        rw [show (-1 : ℤ) + ((m : ℤ) + 1 + 3) = ((m + 3 : ℕ) : ℤ) by push_cast; ring] at hper
        rw [PaperLib.Combinatorics.ClassicalFrieze.quiddityFin_def, hjval, hper,
          PaperLib.Combinatorics.ClassicalFrieze.quiddity_extendAtZero_neg_one, ← hper']
        push_cast at hIH ⊢; linarith

namespace PaperLib.Combinatorics
namespace ClassicalFrieze

/-- Shifting a frieze by `k : Fin (m + 3)` shifts `quiddityFin` forward by `+k`. -/
theorem quiddityFin_shift {m : ℕ} (F : ClassicalFrieze m) (i k : Fin (m + 3)) :
    (F.shift k.val).quiddityFin i = F.quiddityFin (i + k) := by
  simp only [quiddityFin_def, shift_quiddity]
  rw [← F.quiddity_emod_period (i.val + k.val), ← F.quiddity_emod_period (i + k).val]
  have hval : ((i + k).val : ℤ) % ((m : ℤ) + 3) = ((i.val : ℤ) + k.val) % ((m : ℤ) + 3) := by
    rw [Fin.val_add]; push_cast; rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
  rw [hval]

/-- Shifting a frieze by `-k` shifts `quiddityFin` backward by `-k`. -/
theorem quiddityFin_shift_neg {m : ℕ} (F : ClassicalFrieze m) (i k : Fin (m + 3)) :
    (F.shift (-(k.val : ℤ))).quiddityFin i = F.quiddityFin (i - k) := by
  have h := quiddityFin_shift (F.shift (-(k.val : ℤ))) (i - k) k
  rw [shift_add, neg_add_cancel, shift_zero, sub_add_cancel] at h; exact h.symm

/-- Every classical frieze pattern of width `m ≥ 1` has at least two distinct indices in
`Fin (m + 3)` with quiddity equal to `1`. -/
theorem exists_two_quiddityFin_eq_one {m : ℕ} (hm : 1 ≤ m) (F : ClassicalFrieze m) :
    ∃ i j : Fin (m + 3), i ≠ j ∧ F.quiddityFin i = 1 ∧ F.quiddityFin j = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨k, hk⟩ := F.exists_quiddityFin_eq_one
    have hk0 : (F.shift k.val).quiddity 0 = 1 := by
      rw [quiddityFin_def] at hk; simpa only [shift_quiddity, zero_add] using hk
    suffices h : ∃ i j : Fin (m + 4), i ≠ j ∧
        (F.shift k.val).quiddityFin i = 1 ∧ (F.shift k.val).quiddityFin j = 1 by
      obtain ⟨i₀, j₀, hne, hi₀, hj₀⟩ := h
      refine ⟨i₀ + k, j₀ + k, fun h ↦ hne (add_right_cancel h), ?_, ?_⟩
      · simpa only [quiddityFin_shift] using hi₀
      · simpa only [quiddityFin_shift] using hj₀
    cases m with
    | zero =>
      have hF : F.shift k.val = quadFriezeZero := by
        have he := (F.shift k.val).extendAtZero_reduceAtZero hk0
        rw [eq_of_zero (F₁ := (F.shift k.val).reduceAtZero hk0) (F₂ := triangleFrieze)] at he
        exact he.symm
      refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega,
        by simpa only [quiddityFin_def, Fin.val_zero, Nat.cast_zero] using hk0, ?_⟩
      rw [quiddityFin_def, hF]; exact quadFriezeZero_quiddity_two
    | succ m =>
      let F' : ClassicalFrieze (m + 1) := (F.shift k.val).reduceAtZero hk0
      obtain ⟨u₁, u₂, hne, hu₁, hu₂⟩ := ih (by omega) F'
      have hq0 : F'.quiddity 0 = 1 → F'.quiddity (m + 3) ≠ 1 := by
        intro hz htop
        have hper := F'.quiddity_add_period 0; push_cast at hper; rw [zero_add] at hper
        have hnext := quiddity_add_one_ne_one_of_eq_one htop
        rw [show (m : ℤ) + 3 + 1 = (m : ℤ) + 1 + 3 by ring, hper] at hnext
        exact hnext hz
      have hmid : ∃ u : Fin (m + 4), 1 ≤ u.val ∧ u.val ≤ m + 2 ∧ F'.quiddityFin u = 1 := by
        by_cases hm1 : 1 ≤ u₁.val ∧ u₁.val ≤ m + 2
        · exact ⟨u₁, hm1.1, hm1.2, hu₁⟩
        · by_cases hm2 : 1 ≤ u₂.val ∧ u₂.val ≤ m + 2
          · exact ⟨u₂, hm2.1, hm2.2, hu₂⟩
          · exfalso
            have hu1lt := u₁.isLt; have hu2lt := u₂.isLt
            rcases show u₁.val = 0 ∨ u₁.val = m + 3 by omega with h1 | h1 <;>
              rcases show u₂.val = 0 ∨ u₂.val = m + 3 by omega with h2 | h2
            · exact hne (Fin.ext (by omega))
            · exact hq0 (by simpa [quiddityFin_def, h1] using hu₁)
                (by simpa [quiddityFin_def, h2] using hu₂)
            · exact hq0 (by simpa [quiddityFin_def, h2] using hu₂)
                (by simpa [quiddityFin_def, h1] using hu₁)
            · exact hne (Fin.ext (by omega))
      obtain ⟨u, hu_lo, hu_hi, hu_eq⟩ := hmid
      refine ⟨⟨0, by omega⟩, ⟨u.val + 1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega,
        by simpa only [quiddityFin_def, Fin.val_zero, Nat.cast_zero] using hk0, ?_⟩
      rw [quiddityFin_def]; dsimp only
      rw [← (F.shift k.val).extendAtZero_reduceAtZero hk0,
        quiddity_extendAtZero_of_two_le _ (by omega) (by omega)]
      simpa [quiddityFin_def, show ((u.val + 1 : ℕ) : ℤ) - 1 = u.val by omega] using hu_eq

/-- Map a classical frieze pattern of width `m` to a triangulation of a convex `(m + 3)`-gon via
recursive inverse V-strip reduction and ear attachment. -/
def toTriangulation : {m : ℕ} → ClassicalFrieze m → PolygonTriangulation (m + 3)
  | 0, _ => PolygonTriangulation.fan 3 ⟨0, by omega⟩
  | m + 1, F =>
    let S := Finset.univ.filter fun i : Fin (m + 4) ↦ F.quiddityFin i = 1
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := F.exists_quiddityFin_eq_one
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := S.min' hSne
    have hi : F.quiddity i.val = 1 := by
      rw [← quiddityFin_def]; exact (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    let T' := (F.reduce i.val hi).toTriangulation
    let T₀ := ((PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4)
      ⟨1, by omega⟩).symm T').1
    (PolygonTriangulation.rotateEquiv (m + 4))^[i.val] T₀

/-- Quiddity–triangle-count identity `(CC2)`: for every `F : ClassicalFrieze m` and
`i : Fin (m + 3)`, `F.quiddityFin i = (F.toTriangulation.triangleCount (i + 1) : ℤ)`. -/
theorem quiddityFin_eq_triangleCount :
    ∀ {m : ℕ} (F : ClassicalFrieze m) (i : Fin (m + 3)),
      F.quiddityFin i = (F.toTriangulation.triangleCount (i + 1) : ℤ)
  | 0, F, i => by
    rw [toTriangulation, PolygonTriangulation.triangleCount_of_le_three (by omega),
      quiddityFin_def, F.quiddity_eq_one_of_zero, Nat.cast_one]
  | m + 1, F, k => by
    let S := Finset.univ.filter fun i : Fin (m + 4) ↦ F.quiddityFin i = 1
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := F.exists_quiddityFin_eq_one
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := S.min' hSne
    have hi : F.quiddity i.val = 1 := by
      rw [← quiddityFin_def]; exact (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    let F₀ := F.shift i.val
    have h0 : F₀.quiddity 0 = 1 := by simpa only [F₀, shift_quiddity, zero_add] using hi
    let F' := F.reduce i.val hi
    have hExt : extendAtZero F' = F₀ := by
      dsimp only [F']; rw [reduce_def]; exact F₀.extendAtZero_reduceAtZero h0
    have hIH : ∀ u : Fin (m + 3),
        F'.quiddityFin u = (F'.toTriangulation.triangleCount (u + 1) : ℤ) :=
      fun u ↦ quiddityFin_eq_triangleCount F' u
    have hstep := triangleCount_extendAtZero_step F' F'.toTriangulation hIH (k - i)
    rw [hExt] at hstep
    rw [toTriangulation]
    change F.quiddityFin k =
      (((PolygonTriangulation.rotateEquiv (m + 4))^[i.val]
        ((PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4)
          ⟨1, by omega⟩).symm F'.toTriangulation).1).triangleCount (k + 1) : ℤ)
    rw [show k + 1 = ((k - i) + 1) + i by abel,
      PolygonTriangulation.triangleCount_iterate_rotate_fin, ← hstep]
    change F.quiddityFin k = (F.shift i.val).quiddityFin (k - i)
    rw [quiddityFin_shift, sub_add_cancel]

end ClassicalFrieze
end PaperLib.Combinatorics

namespace PaperLib.PolygonTriangulation

open PaperLib.Combinatorics (ClassicalFrieze)

/-- Map a triangulation of a convex `(m + 3)`-gon to a classical frieze pattern of width `m` via
recursive ear clipping and inverse V-strip extension. -/
def toFrieze : {m : ℕ} → PolygonTriangulation (m + 3) → ClassicalFrieze m
  | 0, _ => ClassicalFrieze.triangleFrieze
  | m + 1, T =>
    let S := Finset.univ.filter fun i : Fin (m + 4) ↦ T.triangleCount (i + 1) = 1
    have hSne : S.Nonempty := by
      obtain ⟨v, hv⟩ := T.exists_triangleCount_eq_one (by omega)
      exact ⟨v - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩⟩
    let i := S.min' hSne
    have hi : T.triangleCount (i + 1) = 1 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    let T₀ := (rotateEquiv (m + 4)).symm^[i.val] T
    have hEar : PolygonDiagonal.ear (by omega : 4 ≤ m + 4) ⟨1, by omega⟩ ∈ T₀.diagonals := by
      rw [ear_mem_iff_triangleCount_eq_one, triangleCount_iterate_rotateInv_fin]
      have h1 : (⟨1, by omega⟩ : Fin (m + 4)) = 1 :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m + 4)).symm
      exact (congrArg T.triangleCount (h1 ▸ add_comm (1 : Fin (m + 4)) i)).trans hi
    let T' : PolygonTriangulation (m + 3) :=
      cutVertexEquiv (by omega : 4 ≤ m + 4) ⟨1, by omega⟩ ⟨T₀, hEar⟩
    (ClassicalFrieze.extendAtZero T'.toFrieze).shift (-(i.val : ℤ))

/-- Quiddity–triangle-count identity for `PaperLib.PolygonTriangulation.toFrieze`. -/
theorem toFrieze_quiddityFin :
    ∀ {m : ℕ} (T : PolygonTriangulation (m + 3)) (i : Fin (m + 3)),
      T.toFrieze.quiddityFin i = (T.triangleCount (i + 1) : ℤ)
  | 0, T, i => by
    rw [toFrieze, ClassicalFrieze.quiddityFin_def, ClassicalFrieze.triangleFrieze_quiddity,
      triangleCount_of_le_three (by omega), Nat.cast_one]
  | m + 1, T, k => by
    let S := Finset.univ.filter fun i : Fin (m + 4) ↦ T.triangleCount (i + 1) = 1
    have hSne : S.Nonempty := by
      obtain ⟨v, hv⟩ := T.exists_triangleCount_eq_one (by omega)
      exact ⟨v - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩⟩
    let i := S.min' hSne
    have hi : T.triangleCount (i + 1) = 1 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    let T₀ := (rotateEquiv (m + 4)).symm^[i.val] T
    have hEar : PolygonDiagonal.ear (by omega : 4 ≤ m + 4) ⟨1, by omega⟩ ∈ T₀.diagonals := by
      rw [ear_mem_iff_triangleCount_eq_one, triangleCount_iterate_rotateInv_fin]
      have h1 : (⟨1, by omega⟩ : Fin (m + 4)) = 1 :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m + 4)).symm
      exact (congrArg T.triangleCount (h1 ▸ add_comm (1 : Fin (m + 4)) i)).trans hi
    let T' : PolygonTriangulation (m + 3) :=
      cutVertexEquiv (by omega : 4 ≤ m + 4) ⟨1, by omega⟩ ⟨T₀, hEar⟩
    have hT₀ : ((cutVertexEquiv (by omega : 4 ≤ m + 4) ⟨1, by omega⟩).symm T').1 = T₀ :=
      congrArg Subtype.val ((cutVertexEquiv (by omega : 4 ≤ m + 4) ⟨1, by omega⟩).symm_apply_apply
        ⟨T₀, hEar⟩)
    have hIH : ∀ u : Fin (m + 3),
        T'.toFrieze.quiddityFin u = (T'.triangleCount (u + 1) : ℤ) :=
      fun u ↦ toFrieze_quiddityFin T' u
    have hstep := triangleCount_extendAtZero_step T'.toFrieze T' hIH (k - i)
    rw [hT₀] at hstep
    rw [toFrieze]
    change ((ClassicalFrieze.extendAtZero T'.toFrieze).shift (-(i.val : ℤ))).quiddityFin k =
      (T.triangleCount (k + 1) : ℤ)
    rw [ClassicalFrieze.quiddityFin_shift_neg, hstep, triangleCount_iterate_rotateInv_fin]
    congr 2; abel

end PaperLib.PolygonTriangulation

namespace PaperLib.Combinatorics
namespace ClassicalFrieze

@[simp] theorem toFrieze_toTriangulation
    {m : ℕ} (F : ClassicalFrieze m) : F.toTriangulation.toFrieze = F :=
  ClassicalFrieze.eq_of_quiddityFin_eq fun i ↦ by
    rw [PolygonTriangulation.toFrieze_quiddityFin, ← ClassicalFrieze.quiddityFin_eq_triangleCount]

end ClassicalFrieze
end PaperLib.Combinatorics

namespace PaperLib.PolygonTriangulation

open PaperLib.Combinatorics (ClassicalFrieze)

@[simp] theorem toTriangulation_toFrieze {m : ℕ} (T : PolygonTriangulation (m + 3)) :
    T.toFrieze.toTriangulation = T :=
  eq_of_triangleCount_eq fun v ↦ by
    have h := ClassicalFrieze.quiddityFin_eq_triangleCount T.toFrieze (v - 1)
    rw [toFrieze_quiddityFin, sub_add_cancel] at h
    exact Int.ofNat.inj h.symm

end PaperLib.PolygonTriangulation

namespace PaperLib.Combinatorics
namespace ClassicalFrieze

/-- Classical Conway–Coxeter bijection `(CC2)` between `ClassicalFrieze m` and
`PaperLib.PolygonTriangulation (m + 3)`. -/
def triangulationEquiv (m : ℕ) : ClassicalFrieze m ≃ PolygonTriangulation (m + 3) where
  toFun := toTriangulation
  invFun := PolygonTriangulation.toFrieze
  left_inv := toFrieze_toTriangulation
  right_inv := PolygonTriangulation.toTriangulation_toFrieze

lemma triangulationEquiv_def (m : ℕ) :
    triangulationEquiv m =
      ⟨toTriangulation, PolygonTriangulation.toFrieze,
        toFrieze_toTriangulation, PolygonTriangulation.toTriangulation_toFrieze⟩ := by
  unfold triangulationEquiv; rfl

@[simp, grind =] lemma triangulationEquiv_apply {m : ℕ} (F : ClassicalFrieze m) :
    triangulationEquiv m F = F.toTriangulation := by rw [triangulationEquiv_def]; rfl

@[simp, grind =] lemma triangulationEquiv_symm_apply {m : ℕ}
    (T : PolygonTriangulation (m + 3)) :
    (triangulationEquiv m).symm T = T.toFrieze := by rw [triangulationEquiv_def]; rfl

theorem toTriangulation_injective (m : ℕ) : Function.Injective (toTriangulation (m := m)) :=
  (triangulationEquiv m).injective

/-- Order-independent characterization of `F.toTriangulation = T` via matching quiddity and
shifted vertex triangle counts. -/
theorem toTriangulation_eq_iff {m : ℕ} {F : ClassicalFrieze m}
    {T : PolygonTriangulation (m + 3)} :
    F.toTriangulation = T ↔
      ∀ i : Fin (m + 3), F.quiddityFin i = (T.triangleCount (i + 1) : ℤ) := by
  constructor
  · rintro rfl i; exact F.quiddityFin_eq_triangleCount i
  · intro h
    refine PolygonTriangulation.eq_of_triangleCount_eq fun v ↦ ?_
    have hv := h (v - 1)
    rw [F.quiddityFin_eq_triangleCount (v - 1), sub_add_cancel] at hv
    exact Int.ofNat.inj hv

theorem eq_of_quiddityFin_eq_triangleCount {m : ℕ} {F : ClassicalFrieze m}
    {T : PolygonTriangulation (m + 3)}
    (h : ∀ i : Fin (m + 3), F.quiddityFin i = (T.triangleCount (i + 1) : ℤ)) :
    T = F.toTriangulation ∧ F = T.toFrieze :=
  ⟨(toTriangulation_eq_iff.mpr h).symm,
    eq_of_quiddityFin_eq fun i ↦ by rw [T.toFrieze_quiddityFin i, h i]⟩

/-- Unshifted degree comparison after inverse rotation:
`F.quiddityFin v = (F.toTriangulation.rotateInv.triangleCount v : ℤ)`. -/
theorem quiddityFin_eq_triangleCount_rotateInv {m : ℕ} (F : ClassicalFrieze m)
    (v : Fin (m + 3)) :
    F.quiddityFin v = (F.toTriangulation.rotateInv.triangleCount v : ℤ) := by
  rw [PolygonTriangulation.triangleCount_rotateInv, F.quiddityFin_eq_triangleCount]

theorem triangleCount_toTriangulation {m : ℕ} (F : ClassicalFrieze m) (v : Fin (m + 3)) :
    (F.toTriangulation.triangleCount v : ℤ) = F.quiddityFin (v - 1) := by
  have h := F.quiddityFin_eq_triangleCount (v - 1)
  rw [sub_add_cancel] at h; exact h.symm

theorem triangleCount_toTriangulation_eq_toNat {m : ℕ} (F : ClassicalFrieze m)
    (v : Fin (m + 3)) :
    F.toTriangulation.triangleCount v = (F.quiddityFin (v - 1)).toNat := by
  have h := F.triangleCount_toTriangulation v; omega

theorem toTriangulation_extendAtZero {m : ℕ} (F' : ClassicalFrieze m) :
    (extendAtZero F').toTriangulation =
      ((PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4) ⟨1, by omega⟩).symm
        F'.toTriangulation).1 :=
  toTriangulation_eq_iff.mpr fun j ↦
    triangleCount_extendAtZero_step F' F'.toTriangulation
      (fun u ↦ F'.quiddityFin_eq_triangleCount u) j

theorem ear_one_mem_toTriangulation_of_quiddity_zero {m : ℕ} {F : ClassicalFrieze (m + 1)}
    (h0 : F.quiddity 0 = 1) :
    PolygonDiagonal.ear (by omega : 4 ≤ m + 4) ⟨1, by omega⟩ ∈ F.toTriangulation.diagonals := by
  rw [PolygonTriangulation.ear_mem_iff_triangleCount_eq_one]
  have hq := F.quiddityFin_eq_triangleCount ⟨0, by omega⟩
  rw [quiddityFin_def] at hq
  dsimp only [Fin.val_zero] at hq
  rw [Nat.cast_zero] at hq
  have h01 : (⟨0, by omega⟩ : Fin (m + 4)) + 1 = ⟨1, by omega⟩ := by
    ext; rw [fin_add_one_val]; simp
  rw [h01, h0] at hq; omega

theorem toTriangulation_reduceAtZero {m : ℕ} (F : ClassicalFrieze (m + 1))
    (h0 : F.quiddity 0 = 1) :
    (F.reduceAtZero h0).toTriangulation =
      PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4) ⟨1, by omega⟩
        ⟨F.toTriangulation, ear_one_mem_toTriangulation_of_quiddity_zero h0⟩ := by
  have hExt : ((PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4) ⟨1, by omega⟩).symm
      (F.reduceAtZero h0).toTriangulation) =
      ⟨F.toTriangulation, ear_one_mem_toTriangulation_of_quiddity_zero h0⟩ := by
    ext : 1; rw [← toTriangulation_extendAtZero, F.extendAtZero_reduceAtZero h0]
  rw [← hExt, Equiv.apply_symm_apply]

@[simp] theorem toTriangulation_shift_one {m : ℕ} (F : ClassicalFrieze m) :
    (F.shift 1).toTriangulation = F.toTriangulation.rotateInv := by
  refine toTriangulation_eq_iff.mpr fun i ↦ ?_
  rw [PolygonTriangulation.triangleCount_rotateInv]
  have hs := quiddityFin_shift F i ⟨1, by omega⟩
  rw [Nat.cast_one] at hs
  have hfin : (⟨1, by omega⟩ : Fin (m + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m + 3)).symm
  rw [hfin] at hs
  rw [hs, F.quiddityFin_eq_triangleCount (i + 1), add_assoc]

@[simp] theorem toTriangulation_shift_neg_one {m : ℕ} (F : ClassicalFrieze m) :
    (F.shift (-1)).toTriangulation = F.toTriangulation.rotate := by
  have h := toTriangulation_shift_one (F.shift (-1))
  rw [shift_add, neg_add_cancel, shift_zero] at h
  have hrot := congrArg PolygonTriangulation.rotate h
  simpa only [PolygonTriangulation.rotate_rotateInv] using hrot.symm

theorem toTriangulation_shift_nat {m : ℕ} (F : ClassicalFrieze m) (k : ℕ) :
    (F.shift (k : ℤ)).toTriangulation =
      (PolygonTriangulation.rotateEquiv (m + 3)).symm^[k] F.toTriangulation := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← shift_add, toTriangulation_shift_one, ih,
      Function.iterate_succ_apply', PolygonTriangulation.rotateEquiv_symm_apply]

theorem toTriangulation_shift {m : ℕ} (F : ClassicalFrieze m) (k : ℤ) :
    (F.shift k).toTriangulation =
      (PolygonTriangulation.rotateEquiv (m + 3)).symm^[(k % ((m : ℤ) + 3)).toNat]
        F.toTriangulation := by
  have hper : ∀ (t : ℤ) (G : ClassicalFrieze m), G.shift (t * ((m : ℤ) + 3)) = G := by
    intro t G; ext a b; simp [G.entry_add_zsmul_period]
  have hsplit : k = k % ((m : ℤ) + 3) + (k / ((m : ℤ) + 3)) * ((m : ℤ) + 3) := by
    have := Int.emod_add_mul_ediv k ((m : ℤ) + 3); linarith
  have hmod : F.shift k = F.shift ((k % ((m : ℤ) + 3)).toNat : ℤ) := by
    conv_lhs => rw [hsplit, ← shift_add, hper]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))]
  rw [hmod, toTriangulation_shift_nat]

theorem toTriangulation_reduce {m : ℕ} (F : ClassicalFrieze (m + 1)) (i : Fin (m + 4))
    (hi : F.quiddity i.val = 1) :
    (F.reduce i.val hi).toTriangulation =
      PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4) ⟨1, by omega⟩
        ⟨(PolygonTriangulation.rotateEquiv (m + 4)).symm^[i.val] F.toTriangulation, by
          rw [← toTriangulation_shift_nat]
          exact ear_one_mem_toTriangulation_of_quiddity_zero
            (by simpa only [shift_quiddity, zero_add] using hi)⟩ := by
  have h := toTriangulation_reduceAtZero (F.shift i.val)
    (by simpa only [shift_quiddity, zero_add] using hi)
  have heq : (PolygonTriangulation.rotateEquiv (m + 4)).symm^[i.val] F.toTriangulation =
      (F.shift i.val).toTriangulation := (toTriangulation_shift_nat F i.val).symm
  rw [reduce_def]; convert h using 3

theorem toTriangulation_reflect {m : ℕ} (F : ClassicalFrieze m) :
    F.reflect.toTriangulation = F.toTriangulation.reflect.rotate := by
  refine toTriangulation_eq_iff.mpr fun i ↦ ?_
  rw [PolygonTriangulation.triangleCount_rotate, add_sub_cancel_right,
    PolygonTriangulation.triangleCount_reflect, F.triangleCount_toTriangulation (Fin.rev i),
    quiddityFin_def, quiddityFin_def, reflect_quiddity]
  have hper := F.quiddity_emod_period (-i.val - 2)
  have hper2 := F.quiddity_emod_period ((Fin.rev i - 1).val : ℤ)
  have hmod : (-((i.val : ℤ)) - 2) % ((m : ℤ) + 3) =
      ((Fin.rev i - 1).val : ℤ) % ((m : ℤ) + 3) := by
    rw [fin_sub_one_val, Fin.val_rev]; have hilt := i.isLt
    split_ifs with h0
    · have him : i.val = m + 2 := by omega
      rw [him]
      have h1 : (((m + 3 - 1 : ℕ) : ℤ)) = (-((m + 2 : ℕ) : ℤ) - 2) + 2 * ((m : ℤ) + 3) := by
        push_cast; ring
      rw [h1, Int.add_mul_emod_self_right]
    · have h1 : ((m + 3 - (i.val + 1) - 1 : ℕ) : ℤ) =
          (-((i.val : ℤ)) - 2) + ((m : ℤ) + 3) := by omega
      rw [h1, Int.add_emod_right]
  rw [← hper, hmod, hper2]

end ClassicalFrieze
end PaperLib.Combinatorics

namespace PaperLib.PolygonTriangulation

open PaperLib.Combinatorics (ClassicalFrieze)

theorem toFrieze_injective (m : ℕ) :
    Function.Injective (toFrieze (m := m)) :=
  (ClassicalFrieze.triangulationEquiv m).symm.injective

/-- Order-independent characterization of `T.toFrieze = F`. -/
theorem toFrieze_eq_iff {m : ℕ}
    {T : PolygonTriangulation (m + 3)} {F : ClassicalFrieze m} :
    T.toFrieze = F ↔
      ∀ i : Fin (m + 3), F.quiddityFin i = (T.triangleCount (i + 1) : ℤ) := by
  constructor
  · rintro rfl i; exact T.toFrieze_quiddityFin i
  · intro h
    exact ClassicalFrieze.eq_of_quiddityFin_eq fun i ↦ by rw [T.toFrieze_quiddityFin i, h i]

theorem toFrieze_cutVertexEquiv_one {m : ℕ}
    (T : PolygonTriangulation (m + 4))
    (h1 : PolygonDiagonal.ear (by omega : 4 ≤ m + 4) ⟨1, by omega⟩ ∈ T.diagonals) :
    (cutVertexEquiv (by omega : 4 ≤ m + 4) ⟨1, by omega⟩ ⟨T, h1⟩).toFrieze =
      T.toFrieze.reduceAtZero (by
        have hq := T.toFrieze_quiddityFin ⟨0, by omega⟩
        have h01 : (⟨0, by omega⟩ : Fin (m + 4)) + 1 = ⟨1, by omega⟩ := by
          ext; rw [fin_add_one_val]; simp
        have htc := (ear_mem_iff_triangleCount_eq_one
          (by omega) T ⟨1, by omega⟩).mp h1
        rw [h01, htc, Nat.cast_one, ClassicalFrieze.quiddityFin_def] at hq; exact hq) := by
  apply (ClassicalFrieze.triangulationEquiv m).injective
  simp only [ClassicalFrieze.triangulationEquiv_apply, toTriangulation_toFrieze]
  symm
  have hres := ClassicalFrieze.toTriangulation_reduceAtZero T.toFrieze (by
    have hq := T.toFrieze_quiddityFin ⟨0, by omega⟩
    have h01 : (⟨0, by omega⟩ : Fin (m + 4)) + 1 = ⟨1, by omega⟩ := by
      ext; rw [fin_add_one_val]; simp
    have htc := (ear_mem_iff_triangleCount_eq_one
      (by omega) T ⟨1, by omega⟩).mp h1
    rw [h01, htc, Nat.cast_one, ClassicalFrieze.quiddityFin_def] at hq; exact hq)
  simpa only [toTriangulation_toFrieze] using hres

@[simp] theorem toFrieze_rotate {m : ℕ}
    (T : PolygonTriangulation (m + 3)) : T.rotate.toFrieze = T.toFrieze.shift (-1) := by
  apply ClassicalFrieze.toTriangulation_injective m
  rw [toTriangulation_toFrieze, ClassicalFrieze.toTriangulation_shift_neg_one,
    toTriangulation_toFrieze]

@[simp] theorem toFrieze_rotateInv {m : ℕ}
    (T : PolygonTriangulation (m + 3)) : T.rotateInv.toFrieze = T.toFrieze.shift 1 := by
  apply ClassicalFrieze.toTriangulation_injective m
  rw [toTriangulation_toFrieze, ClassicalFrieze.toTriangulation_shift_one,
    toTriangulation_toFrieze]

theorem toFrieze_reflect {m : ℕ}
    (T : PolygonTriangulation (m + 3)) : T.reflect.toFrieze = T.toFrieze.reflect.shift 1 := by
  apply ClassicalFrieze.toTriangulation_injective m
  rw [toTriangulation_toFrieze, ClassicalFrieze.toTriangulation_shift_one,
    ClassicalFrieze.toTriangulation_reflect, toTriangulation_toFrieze,
    rotateInv_rotate]

theorem exists_two_triangleCount_eq_one {n : ℕ} (hn : 4 ≤ n) (T : PolygonTriangulation n) :
    ∃ i j : Fin n, i ≠ j ∧ T.triangleCount i = 1 ∧ T.triangleCount j = 1 := by
  obtain ⟨m, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨u₁, u₂, hne, hu₁, hu₂⟩ := T.toFrieze.exists_two_quiddityFin_eq_one (m := m + 1) (by omega)
  refine ⟨u₁ + 1, u₂ + 1, fun h ↦ hne (add_right_cancel h), ?_, ?_⟩
  · have h1 := T.toFrieze_quiddityFin u₁; omega
  · have h2 := T.toFrieze_quiddityFin u₂; omega

theorem exists_two_ear_mem {n : ℕ} (hn : 5 ≤ n) (T : PolygonTriangulation n) :
    ∃ d₁ ∈ T.diagonals, ∃ d₂ ∈ T.diagonals,
      d₁ ≠ d₂ ∧ PolygonDiagonal.IsEar d₁ ∧ PolygonDiagonal.IsEar d₂ := by
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_triangleCount_eq_one (by omega) T
  have hn4 : 4 ≤ n := by omega
  refine ⟨PolygonDiagonal.ear hn4 i, (ear_mem_iff_triangleCount_eq_one hn4 T i).mpr hi,
    PolygonDiagonal.ear hn4 j, (ear_mem_iff_triangleCount_eq_one hn4 T j).mpr hj,
    fun h ↦ hij (PolygonDiagonal.ear_injective hn h),
    PolygonDiagonal.isEar_ear hn4 i, PolygonDiagonal.isEar_ear hn4 j⟩

end PaperLib.PolygonTriangulation

/-! ### 3. Interior Entries Equal to 1 and Triangulation Diagonals -/

namespace PaperLib.Combinatorics
namespace ClassicalFrieze

theorem entry_shift_one_rotateInv {m : ℕ} (F : ClassicalFrieze m) (d : PolygonDiagonal (m + 3)) :
    (F.shift 1).entry d.rotateInv.lo.val d.rotateInv.hi.val = F.entry d.lo.val d.hi.val := by
  have h1 := d.lo_add_one_lt_hi
  have h4 := d.four_le
  by_cases h0 : d.lo.val = 0
  · have hlo : d.rotateInv.lo.val = d.hi.val - 1 := by
      rw [PolygonDiagonal.rotateInv_lo_val', ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    have hhi : d.rotateInv.hi.val = m + 3 - 1 := by
      rw [PolygonDiagonal.rotateInv_hi_val', ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    rw [shift_entry, hlo, hhi]
    have hlo' : ((d.hi.val - 1 : ℕ) : ℤ) + 1 = d.hi.val := by omega
    have hhi' : ((m + 3 - 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 3 := by omega
    rw [hlo', hhi', ← zero_add ((m : ℤ) + 3), ← F.glide 0 d.hi.val,
      show (0 : ℤ) = (d.lo.val : ℤ) by rw [h0, Nat.cast_zero]]
  · have hlo : d.rotateInv.lo.val = d.lo.val - 1 := by
      rw [PolygonDiagonal.rotateInv_lo_val', ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    have hhi : d.rotateInv.hi.val = d.hi.val - 1 := by
      rw [PolygonDiagonal.rotateInv_hi_val', ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    rw [shift_entry, hlo, hhi]
    have hlo' : ((d.lo.val - 1 : ℕ) : ℤ) + 1 = d.lo.val := by omega
    have hhi' : ((d.hi.val - 1 : ℕ) : ℤ) + 1 = d.hi.val := by omega
    rw [hlo', hhi']

theorem entry_shift_neg_one_rotate {m : ℕ} (F : ClassicalFrieze m) (d : PolygonDiagonal (m + 3)) :
    (F.shift (-1)).entry d.rotate.lo.val d.rotate.hi.val = F.entry d.lo.val d.hi.val := by
  have h := entry_shift_one_rotateInv (F.shift (-1)) d.rotate
  simpa only [shift_add, neg_add_cancel, shift_zero, PolygonDiagonal.rotateInv_rotate] using h.symm

theorem entry_shift_nat_iterate_rotateInv {m : ℕ} (F : ClassicalFrieze m)
    (k : ℕ) (d : PolygonDiagonal (m + 3)) :
    (F.shift (k : ℤ)).entry
        ((PolygonDiagonal.rotateEquiv (m + 3)).symm^[k] d).lo.val
        ((PolygonDiagonal.rotateEquiv (m + 3)).symm^[k] d).hi.val =
      F.entry d.lo.val d.hi.val := by
  induction k generalizing F d with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_comm (k : ℤ) 1, ← shift_add, Function.iterate_succ_apply,
      PolygonDiagonal.rotateEquiv_symm_apply, ih, entry_shift_one_rotateInv]

private lemma mem_iterate_rotateInv_iff {n : ℕ} (T : PolygonTriangulation n)
    (k : ℕ) (d : PolygonDiagonal n) :
    ((PolygonDiagonal.rotateEquiv n).symm^[k] d) ∈
        ((PolygonTriangulation.rotateEquiv n).symm^[k] T).diagonals ↔
      d ∈ T.diagonals := by
  induction k generalizing T d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      PolygonDiagonal.rotateEquiv_symm_apply, PolygonTriangulation.rotateEquiv_symm_apply,
      PolygonTriangulation.mem_rotateInv_iff, PolygonDiagonal.rotate_rotateInv, ih]

private lemma entry_eq_one_iff_mem_triangulation_of_zero {m : ℕ}
    (ih : ∀ (F' : ClassicalFrieze m) (e : PolygonDiagonal (m + 3)),
      F'.entry e.lo.val e.hi.val = 1 ↔ e ∈ F'.toTriangulation.diagonals)
    (F : ClassicalFrieze (m + 1)) (h0 : F.quiddity 0 = 1) (d : PolygonDiagonal (m + 4)) :
    F.entry d.lo.val d.hi.val = 1 ↔ d ∈ F.toTriangulation.diagonals := by
  let i₁ : Fin (m + 4) := ⟨1, by omega⟩
  let e₀ := PolygonDiagonal.ear (by omega : 4 ≤ m + 4) i₁
  let F' := F.reduceAtZero h0
  have hT : F.toTriangulation =
      ((PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4) i₁).symm
        F'.toTriangulation).1 := by
    rw [← toTriangulation_extendAtZero, F.extendAtZero_reduceAtZero h0]
  have he₀ : e₀ ∈ F.toTriangulation.diagonals := ear_one_mem_toTriangulation_of_quiddity_zero h0
  by_cases hde : d = e₀
  · subst hde
    have hlo : e₀.lo.val = 0 := by rw [PolygonDiagonal.ear_lo_val']; simp [i₁]
    have hhi : e₀.hi.val = 2 := by rw [PolygonDiagonal.ear_hi_val']; simp [i₁]
    rw [hlo, hhi, Nat.cast_zero, Nat.cast_ofNat, show (2 : ℤ) = 0 + 2 by ring,
      ← F.quiddity_def, h0]
    exact iff_of_true rfl he₀
  · by_cases h1 : d.lo = i₁ ∨ d.hi = i₁
    · have hcross : e₀.Crosses d := (PolygonDiagonal.ear_crosses_iff (by omega) i₁ d).mpr h1
      have hnotMem : d ∉ F.toTriangulation.diagonals :=
        fun hd ↦ F.toTriangulation.not_crosses_of_mem he₀ hd hcross
      have hlo1 : d.lo.val = 1 := by
        rcases h1 with hlo | hhi
        · exact congrArg Fin.val hlo
        · have := d.lo_add_one_lt_hi
          have hhi1 : d.hi.val = 1 := congrArg Fin.val hhi
          omega
      have hd1 := d.lo_add_one_lt_hi
      have hpt := F.ptolemy (i := 0) (j := 1) (k := 2) (l := d.hi.val)
        (by omega) (by omega) (by omega) (by push_cast; omega)
      have h02 : F.entry 0 2 = 1 := by simpa only [quiddity_def, zero_add] using h0
      have h01 : F.entry 0 1 = 1 := F.one_top 0
      have h12 : F.entry 1 2 = 1 := F.one_top 1
      rw [h02, h01, h12, one_mul, one_mul, mul_one] at hpt
      have hp1 := F.pos 2 d.hi.val (by omega) (by push_cast; omega)
      have hp2 := F.pos 0 d.hi.val (by omega) (by push_cast; omega)
      have hne1 : F.entry d.lo.val d.hi.val ≠ 1 := by rw [hlo1, Nat.cast_one, hpt]; omega
      exact iff_of_false hne1 hnotMem
    · push Not at h1
      obtain ⟨e, rfl⟩ := (PolygonDiagonal.exists_cutVertexLift_iff (by omega) i₁).mpr
        ⟨hde, h1.1, h1.2⟩
      have hmem_iff : PolygonDiagonal.cutVertexLift (by omega) i₁ e ∈ F.toTriangulation.diagonals ↔
          e ∈ F'.toTriangulation.diagonals := by
        rw [hT, ← PolygonTriangulation.mem_cutVertexEquiv_iff (by omega) i₁
          ((PolygonTriangulation.cutVertexEquiv (by omega : 4 ≤ m + 4) i₁).symm
            F'.toTriangulation).2,
          Equiv.apply_symm_apply]
      have helo : ((PolygonDiagonal.cutVertexLift (by omega) i₁ e).lo.val : ℤ) =
          skipIndex m e.lo.val := by
        rw [PolygonDiagonal.cutVertexLift_lo]; dsimp only [i₁]
        have he0 := e.lo.isLt
        by_cases h0' : e.lo.val = 0
        · rw [ite_eq_left_iff.mpr (by intro h; omega), h0', Nat.cast_zero, skipIndex_zero]
        · rw [ite_eq_right_iff.mpr (by intro h; omega),
            skipIndex_of_pos_le (by omega) (by omega)]; push_cast; ring
      have hehi : ((PolygonDiagonal.cutVertexLift (by omega) i₁ e).hi.val : ℤ) =
          skipIndex m e.hi.val := by
        rw [PolygonDiagonal.cutVertexLift_hi]; dsimp only [i₁]
        have he1 := e.lo_add_one_lt_hi
        rw [ite_eq_right_iff.mpr (by intro h; omega),
          skipIndex_of_pos_le (by omega) (by omega)]; push_cast; ring
      have hred : F'.entry e.lo.val e.hi.val =
          F.entry (PolygonDiagonal.cutVertexLift (by omega) i₁ e).lo.val
            (PolygonDiagonal.cutVertexLift (by omega) i₁ e).hi.val := by
        have := e.lo_add_one_lt_hi; have := e.hi.isLt
        rw [helo, hehi, reduceAtZero_entry _ _ (by omega) (by omega)]
      rw [← hred, hmem_iff]
      exact ih F' e

/-- Key classical Conway–Coxeter diagonal criterion: for every `F : ClassicalFrieze m` and every
diagonal `d : PolygonDiagonal (m + 3)`, `F.entry d.lo.val d.hi.val = 1` iff
`d ∈ F.toTriangulation.diagonals`. -/
theorem entry_eq_one_iff_mem_triangulation :
    ∀ {m : ℕ} (F : ClassicalFrieze m) (d : PolygonDiagonal (m + 3)),
      F.entry d.lo.val d.hi.val = 1 ↔ d ∈ F.toTriangulation.diagonals
  | 0, _, d => (PolygonDiagonal.isEmpty_of_lt_four (n := 3) (by omega)).false d |>.elim
  | m + 1, F, d => by
    obtain ⟨k, hk⟩ := F.exists_quiddityFin_eq_one
    have hk0 : (F.shift k.val).quiddity 0 = 1 := by
      rw [quiddityFin_def] at hk; simpa only [shift_quiddity, zero_add] using hk
    let d₀ := (PolygonDiagonal.rotateEquiv (m + 4)).symm^[k.val] d
    have hentry : (F.shift k.val).entry d₀.lo.val d₀.hi.val = F.entry d.lo.val d.hi.val :=
      entry_shift_nat_iterate_rotateInv F k.val d
    have hmem : d₀ ∈ (F.shift k.val).toTriangulation.diagonals ↔
        d ∈ F.toTriangulation.diagonals := by
      rw [toTriangulation_shift_nat]
      exact mem_iterate_rotateInv_iff F.toTriangulation k.val d
    rw [← hentry, ← hmem]
    exact entry_eq_one_iff_mem_triangulation_of_zero
      (fun F' e ↦ entry_eq_one_iff_mem_triangulation F' e) (F.shift k.val) hk0 d₀

theorem one_lt_entry_iff_notMem_triangulation {m : ℕ} (F : ClassicalFrieze m)
    (d : PolygonDiagonal (m + 3)) :
    1 < F.entry d.lo.val d.hi.val ↔ d ∉ F.toTriangulation.diagonals := by
  have hd1 := d.lo_add_one_lt_hi
  have hpos := F.pos d.lo.val d.hi.val (by omega) (by omega)
  rw [← entry_eq_one_iff_mem_triangulation]; omega

end ClassicalFrieze
end PaperLib.Combinatorics

namespace PaperLib.PolygonTriangulation

open PaperLib.Combinatorics (ClassicalFrieze)

theorem mem_iff_toFrieze_entry_eq_one {m : ℕ}
    (T : PolygonTriangulation (m + 3)) (d : PolygonDiagonal (m + 3)) :
    d ∈ T.diagonals ↔ T.toFrieze.entry d.lo.val d.hi.val = 1 := by
  have h := ClassicalFrieze.entry_eq_one_iff_mem_triangulation T.toFrieze d
  rw [toTriangulation_toFrieze] at h; exact h.symm

theorem notMem_iff_one_lt_toFrieze_entry {m : ℕ}
    (T : PolygonTriangulation (m + 3)) (d : PolygonDiagonal (m + 3)) :
    d ∉ T.diagonals ↔ 1 < T.toFrieze.entry d.lo.val d.hi.val := by
  have h := ClassicalFrieze.one_lt_entry_iff_notMem_triangulation T.toFrieze d
  rw [toTriangulation_toFrieze] at h; exact h.symm

end PaperLib.PolygonTriangulation

namespace PaperLib.Combinatorics
namespace ClassicalFrieze

theorem not_crosses_of_entry_eq_one {m : ℕ} (F : ClassicalFrieze m)
    {d₁ d₂ : PolygonDiagonal (m + 3)}
    (h₁ : F.entry d₁.lo.val d₁.hi.val = 1) (h₂ : F.entry d₂.lo.val d₂.hi.val = 1) :
    ¬ d₁.Crosses d₂ :=
  F.toTriangulation.not_crosses_of_mem
    ((entry_eq_one_iff_mem_triangulation F d₁).mp h₁)
    ((entry_eq_one_iff_mem_triangulation F d₂).mp h₂)

theorem filter_entry_eq_one_eq_toTriangulation {m : ℕ} (F : ClassicalFrieze m) :
    Finset.univ.filter (fun d : PolygonDiagonal (m + 3) ↦ F.entry d.lo.val d.hi.val = 1) =
      F.toTriangulation.diagonals := by
  ext d; simp [entry_eq_one_iff_mem_triangulation]

theorem card_filter_entry_eq_one {m : ℕ} (F : ClassicalFrieze m) :
    (Finset.univ.filter (fun d : PolygonDiagonal (m + 3) ↦
      F.entry d.lo.val d.hi.val = 1)).card = m := by
  rw [filter_entry_eq_one_eq_toTriangulation, F.toTriangulation.card_diagonals]; omega

/-! ### 4. Finiteness, Catalan Enumeration, and Small Witnesses -/

/-- `ClassicalFrieze m` is finite for every width `m`, via `triangulationEquiv m`. -/
noncomputable instance instFintype (m : ℕ) : Fintype (ClassicalFrieze m) :=
  Fintype.ofEquiv _ (triangulationEquiv m).symm

/-- Catalan enumeration of classical Conway–Coxeter frieze patterns:
`Fintype.card (ClassicalFrieze m) = catalan (m + 1)`. -/
theorem card_classicalFrieze (m : ℕ) : Fintype.card (ClassicalFrieze m) = catalan (m + 1) := by
  rw [Fintype.card_congr (triangulationEquiv m),
    PolygonTriangulation.card_polygonTriangulation (by omega),
    show m + 3 - 2 = m + 1 by omega]

theorem card_classicalFrieze_zero : Fintype.card (ClassicalFrieze 0) = 1 := by
  rw [card_classicalFrieze]; exact catalan_one

theorem card_classicalFrieze_one : Fintype.card (ClassicalFrieze 1) = 2 := by
  rw [card_classicalFrieze]; exact catalan_two

theorem card_classicalFrieze_two : Fintype.card (ClassicalFrieze 2) = 5 := by
  rw [card_classicalFrieze]; exact catalan_three

theorem card_classicalFrieze_three : Fintype.card (ClassicalFrieze 3) = 14 := by
  rw [card_classicalFrieze]
  exact PolygonTriangulation.card_polygonTriangulation (by omega) |>.symm.trans
    PolygonTriangulation.card_polygonTriangulation_six

@[simp] theorem toTriangulation_triangleFrieze :
    triangleFrieze.toTriangulation = PolygonTriangulation.fan 3 0 := by
  rw [toTriangulation]; rfl

theorem toTriangulation_quadFriezeZero :
    quadFriezeZero.toTriangulation = PolygonTriangulation.fan 4 0 := by
  refine toTriangulation_eq_iff.mpr fun i ↦ ?_
  rw [quiddityFin_def, PolygonTriangulation.triangleCount_fan (by omega)]
  have h2 : (2 : Fin 4) ≠ -1 := by decide
  have h3 : (3 : Fin 4) = -1 := by decide
  fin_cases i <;> simp [h2, h3]

theorem toTriangulation_quadFriezeOne :
    quadFriezeOne.toTriangulation = PolygonTriangulation.fan 4 1 := by
  refine toTriangulation_eq_iff.mpr fun i ↦ ?_
  change (quadFriezeZero.shift 1).quiddityFin i =
    ((PolygonTriangulation.fan 4 1).triangleCount (i + 1) : ℤ)
  rw [quiddityFin_def, PolygonTriangulation.triangleCount_fan (by omega)]
  have h4 := quadFriezeZero.quiddity_add_period 0
  rw [show (0 : ℤ) + ((1 : ℕ) + 3) = 4 by norm_num] at h4
  fin_cases i <;> simp [h4]

theorem toTriangulation_pentagonFrieze :
    pentagonFrieze.toTriangulation = PolygonTriangulation.fan 5 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := pentagonFrieze_quiddity_values
  refine toTriangulation_eq_iff.mpr fun i ↦ ?_
  rw [quiddityFin_def, PolygonTriangulation.triangleCount_fan (by omega)]
  have hn2 : (2 : Fin 5) ≠ -1 := by decide
  have hn3 : (3 : Fin 5) ≠ -1 := by decide
  have hn4 : (4 : Fin 5) = -1 := by decide
  fin_cases i <;> simp [h0, h1, h2, h3, h4, hn2, hn3, hn4]

end ClassicalFrieze
end PaperLib.Combinatorics

namespace PaperLib.PolygonTriangulation

open PaperLib.Combinatorics (ClassicalFrieze)

@[simp] theorem toFrieze_fan_three :
    (fan 3 0).toFrieze = ClassicalFrieze.triangleFrieze := by
  rw [toFrieze]

theorem toFrieze_fan_four_zero :
    (fan 4 0).toFrieze = ClassicalFrieze.quadFriezeZero := by
  rw [← ClassicalFrieze.toTriangulation_quadFriezeZero, ClassicalFrieze.toFrieze_toTriangulation]

theorem toFrieze_fan_four_one :
    (fan 4 1).toFrieze = ClassicalFrieze.quadFriezeOne := by
  rw [← ClassicalFrieze.toTriangulation_quadFriezeOne, ClassicalFrieze.toFrieze_toTriangulation]

theorem toFrieze_fan_five_zero :
    (fan 5 0).toFrieze = ClassicalFrieze.pentagonFrieze := by
  rw [← ClassicalFrieze.toTriangulation_pentagonFrieze, ClassicalFrieze.toFrieze_toTriangulation]

end PaperLib.PolygonTriangulation
