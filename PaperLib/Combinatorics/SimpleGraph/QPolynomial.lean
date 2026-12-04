module

public import PaperLib.Combinatorics.SimpleGraph.Antipodal
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bose–Mesner $Q$-Polynomiality for Antipodal Diameter-$3$ Distance-Regular Graphs

This module proves Brouwer–Cohen–Neumaier Proposition 8.2.3 on top of the genuine Bose–Mesner /
dual-eigenmatrix predicate `SimpleGraph.IsQPolynomial` (from
`PaperLib.Combinatorics.SimpleGraph.DistanceRegular`) and antipodal diameter-$3$ parameters
(from `PaperLib.Combinatorics.SimpleGraph.Antipodal`):

1. **Distance-matrix multiplication table**: computes the exact Bose–Mesner relations among
   `G.distMatrix 0`, `G.distMatrix 1`, `G.distMatrix 2`, `G.distMatrix 3`, and the all-ones
   matrix `J` for any antipodal distance-regular graph `G` of diameter `3`.
2. **Primitive idempotents and second eigenmatrix**: explicitly constructs all four nonzero
   symmetric pairwise orthogonal idempotents summing to `1`, proves uniqueness up to permutation
   in the $4$-dimensional Bose–Mesner algebra, and computes the exact dual eigenmatrix `Q`.
3. **Brouwer–Cohen–Neumaier Proposition 8.2.3**: proves
   `SimpleGraph.isQPolynomial_iff_taylor_array`, showing that an antipodal diameter-$3$
   distance-regular graph satisfies `SimpleGraph.IsQPolynomial G 3` if and only if it has a
   Taylor intersection array $(k, \mu, 1; 1, \mu, k)$ (equivalently `b_1 = c_2`, i.e., antipodal
   fiber size `r = 2`).
4. **Non-vacuity and sharpness witnesses**: `SimpleGraph.isQPolynomial_cubeThreeGraph` ($Q_3$ is
   $Q$-polynomial of diameter $3$) and `SimpleGraph.not_isQPolynomial_bot_fin_three` (`⊥` on
   `Fin 3` is not $Q$-polynomial).

## Main declarations

- `SimpleGraph.isQPolynomial_iff_taylor_array`
- `SimpleGraph.isQPolynomial_cubeThreeGraph`
- `SimpleGraph.not_isQPolynomial_bot_fin_three`
-/

@[expose] public section

namespace SimpleGraph

section QPolynomial

variable {V : Type*}

private lemma cVal_two_pos_of_isDistanceRegular [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular k 3 arr) : 0 < arr.cVal 2 := by
  obtain ⟨a, b, hab⟩ :=
    hDR.connected.exists_dist_eq_of_le_diam (l := 2) (by rw [hDR.diam_eq]; decide)
  obtain ⟨p, hp⟩ := (hDR.connected a b).exists_walk_length_eq_dist
  rw [hab] at hp
  cases p with
  | nil => simp at hp
  | @cons _ m _ ham p₁ =>
    cases p₁ with
    | nil => simp at hp
    | @cons _ b' _ hmb p₂ =>
      cases p₂ with
      | nil =>
        have hne : a ≠ m := fun heq ↦ by
          subst heq
          have := dist_le (Walk.cons hmb .nil); simp at this; omega
        have hle1 : G.dist a m ≤ 1 := by simpa using dist_le (Walk.cons ham .nil)
        have hpos1 : 0 < G.dist a m := hDR.connected.pos_dist_of_ne hne
        have hmem : m ∈ G.neighborSet b ∩ G.distSphere a 1 :=
          ⟨hmb.symm, (hDR.connected.mem_distSphere_iff).mpr (by omega)⟩
        have hpos : 0 < G.neighborSphereCount a b 1 :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨m, hmem⟩
        have hspec := hDR.cVal_spec (u := a) (v := b) (l := 2) (by decide) hab
        simpa [hspec] using hpos
      | cons _ _ => simp at hp

private lemma antipodal_diam3_fiber_const [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular k 3 arr) (hAnt : G.IsAntipodal) :
    ∃ r : ℕ, 2 ≤ r ∧
      (∀ u : V, (G.distSphereFinset u 3).card = r - 1) ∧
      (∀ u : V, (G.antipodalFiberFinset u).card = r) ∧
      Fintype.card V = r * (k + 1) ∧
      arr.bVal 1 = (r - 1) * arr.cVal 2 := by
  obtain ⟨hb0, hc1, hb2, hc3, hrel⟩ := hDR.antipodal_diam3_params hAnt
  have hc2_pos : 0 < arr.cVal 2 := cVal_two_pos_of_isDistanceRegular hDR
  obtain ⟨u₀⟩ := hDR.connected.nonempty
  set k₃ : ℕ := (G.distSphereFinset u₀ 3).card
  have hk₃_pos : 0 < k₃ := by
    obtain ⟨a, b, hab⟩ := hDR.connected.exists_dist_eq_of_le_diam (l := 3) (by rw [hDR.diam_eq])
    have ha : 0 < (G.distSphereFinset a 3).card :=
      Finset.card_pos.mpr ⟨b, (hDR.connected.mem_distSphereFinset_iff).mpr hab⟩
    have heq : (G.distSphereFinset a 3).card * arr.cVal 2 = k₃ * arr.cVal 2 := by
      rw [← hrel a, hrel u₀]
    have hcard : (G.distSphereFinset a 3).card = k₃ := Nat.eq_of_mul_eq_mul_right hc2_pos heq
    omega
  refine ⟨k₃ + 1, by omega, fun u ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
  · have heq : (G.distSphereFinset u 3).card * arr.cVal 2 = k₃ * arr.cVal 2 := by
      rw [← hrel u, hrel u₀]
    have hcard : (G.distSphereFinset u 3).card = k₃ := Nat.eq_of_mul_eq_mul_right hc2_pos heq
    omega
  · have heq : (G.distSphereFinset u 3).card * arr.cVal 2 = k₃ * arr.cVal 2 := by
      rw [← hrel u, hrel u₀]
    have hcard : (G.distSphereFinset u 3).card = k₃ := Nat.eq_of_mul_eq_mul_right hc2_pos heq
    rw [hDR.connected.card_antipodalFiberFinset (by rw [hDR.diam_eq]; decide) u, hDR.diam_eq, hcard]
    omega
  · have hsum := hDR.connected.sum_card_distSphereFinset u₀
    rw [hDR.diam_eq] at hsum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
    have h0 : (G.distSphereFinset u₀ 0).card = 1 := by simp
    have h1 : (G.distSphereFinset u₀ 1).card = k := hDR.card_distSphereFinset_one u₀
    have hrec2 := hDR.card_distSphereFinset_mul_bVal u₀ 2
    rw [hb2, hc3, mul_one] at hrec2
    rw [h0, h1, hrec2] at hsum
    change 1 + k + k₃ * k + k₃ = Fintype.card V at hsum
    linarith
  · simpa [k₃] using hrel u₀

private lemma antipodal_diam3_bose_mesner [Fintype V] {G : SimpleGraph V} {k r : ℕ}
    {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular k 3 arr) (hAnt : G.IsAntipodal)
    (hfib : ∀ u : V, (G.antipodalFiberFinset u).card = r) :
    let A0 := G.distMatrix 0
    let A1 := G.distMatrix 1
    let A2 := G.distMatrix 2
    let A3 := G.distMatrix 3
    let J : Matrix V V ℝ := Matrix.of (fun _ _ ↦ 1)
    A0 + A1 + A2 + A3 = J ∧
    (A0 + A3) * (A0 + A3) = (r : ℝ) • (A0 + A3) ∧
    (A0 + A3) * J = (r : ℝ) • J ∧
    J * (A0 + A3) = (r : ℝ) • J ∧
    A1 * A3 = A2 ∧
    A3 * A1 = A2 ∧
    A1 * A1 = (k : ℝ) • A0 + (arr.aVal k 1 : ℝ) • A1 + (arr.cVal 2 : ℝ) • A2 ∧
    A1 * J = (k : ℝ) • J ∧
    J * A1 = (k : ℝ) • J ∧
    J * J = (Fintype.card V : ℝ) • J := by
  classical
  obtain ⟨hb0, hc1, hb2, hc3, _⟩ := hDR.antipodal_diam3_params hAnt
  have hsumJ : G.distMatrix 0 + G.distMatrix 1 + G.distMatrix 2 + G.distMatrix 3 =
      Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    have h := hDR.connected.sum_distMatrix hDR.diam_eq
    simpa [Fin.sum_univ_four, add_assoc] using h
  have h03_apply : ∀ u v : V, (G.distMatrix 0 + G.distMatrix 3) u v =
      if G.antipodalRel u v then (1 : ℝ) else 0 := by
    intro u v
    rw [Matrix.add_apply, distMatrix_apply, distMatrix_apply, hDR.connected.antipodalRel_iff,
      hDR.diam_eq]
    have hed : G.edist u v = (G.dist u v : ℕ∞) := (hDR.connected u v).coe_dist_eq_edist.symm
    rw [hed]
    by_cases h0 : u = v
    · subst h0; simp
    · have hne0 : (G.dist u v : ℕ∞) ≠ 0 := by
        have hp : 0 < G.dist u v := hDR.connected.pos_dist_of_ne h0
        exact_mod_cast hp.ne'
      by_cases h3 : G.dist u v = 3
      · simp [h0, h3]
      · have hne3 : (G.dist u v : ℕ∞) ≠ (3 : ℕ∞) := by exact_mod_cast h3
        simp [h0, hne0, h3, hne3]
  have h03_sq : (G.distMatrix 0 + G.distMatrix 3) * (G.distMatrix 0 + G.distMatrix 3) =
      (r : ℝ) • (G.distMatrix 0 + G.distMatrix 3) := by
    ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, h03_apply u v]
    simp_rw [h03_apply]
    by_cases huv : G.antipodalRel u v
    · simp only [huv, ↓reduceIte, mul_one]
      have hfilt : (∑ x : V, (if G.antipodalRel u x then (1 : ℝ) else 0) *
            if G.antipodalRel x v then 1 else 0) =
          ((G.antipodalFiberFinset u).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        rw [← Finset.sum_subset (Finset.subset_univ (G.antipodalFiberFinset u))]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hux : G.antipodalRel u x := (mem_antipodalFiberFinset).mp hx
          have hxv : G.antipodalRel x v := hAnt.equivalence.trans (G.antipodalRel_symm hux) huv
          simp [hux, hxv]
        · intro x _ hx
          have hnot : ¬ G.antipodalRel u x := fun h ↦ hx ((mem_antipodalFiberFinset).mpr h)
          simp [hnot]
      rw [hfilt, hfib u]
    · simp only [huv, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hux : G.antipodalRel u x
      · have hnxv : ¬ G.antipodalRel x v := fun hxv ↦ huv (hAnt.equivalence.trans hux hxv)
        simp [hux, hnxv]
      · simp [hux]
  have h03J : (G.distMatrix 0 + G.distMatrix 3) * Matrix.of (fun _ _ ↦ (1 : ℝ)) =
      (r : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    simp_rw [h03_apply, Matrix.of_apply, mul_one]
    rw [← hfib u, Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (G.antipodalFiberFinset u))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [(mem_antipodalFiberFinset).mp hx]
    · intro x _ hx
      have hnot : ¬ G.antipodalRel u x := fun h ↦ hx ((mem_antipodalFiberFinset).mpr h)
      simp [hnot]
  have hJ_tr : (Matrix.of (fun _ _ : V ↦ (1 : ℝ))).transpose = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext u v; rfl
  have hJ03 : Matrix.of (fun _ _ ↦ (1 : ℝ)) * (G.distMatrix 0 + G.distMatrix 3) =
      (r : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    have htr := congrArg Matrix.transpose h03J
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul,
      distMatrix_transpose, distMatrix_transpose, hJ_tr] at htr
    exact htr
  have hA1A3 : G.distMatrix 1 * G.distMatrix 3 = G.distMatrix 2 := by
    ext u v
    rw [distMatrix_one_mul_apply, distMatrix_apply]
    have hdle : G.dist v u ≤ 3 := by
      rw [← hDR.diam_eq]; exact hDR.connected.dist_le_diam_of_finite v u
    have hed : G.edist u v = (G.dist v u : ℕ∞) := by
      rw [edist_comm, ← (hDR.connected v u).coe_dist_eq_edist]
    rw [hed]
    have hcases : G.dist v u = 0 ∨ G.dist v u = 1 ∨ G.dist v u = 2 ∨ G.dist v u = 3 := by omega
    rcases hcases with hd | hd | hd | hd
    · rw [hd]; rw [ite_eq_right (by decide)]
      have hcnt : G.neighborSphereCount v u 3 = 0 := by
        rw [neighborSphereCount_def, Set.ncard_eq_zero]
        ext w; simp only [Set.mem_inter_iff, mem_neighborSet, mem_distSphere,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hadj hdw
        have hvu : v = u := (hDR.connected.dist_eq_zero_iff).mp hd
        subst hvu
        have h1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj
        have h3 : G.dist v w = 3 := (hDR.connected.mem_distSphere_iff).mp hdw
        omega
      simp [hcnt]
    · rw [hd]; rw [ite_eq_right (by decide)]
      have hcnt : G.neighborSphereCount v u 3 = 0 := by
        rw [neighborSphereCount_def, Set.ncard_eq_zero]
        ext w; simp only [Set.mem_inter_iff, mem_neighborSet, mem_distSphere,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hadj hdw
        have htri := hDR.connected.dist_triangle (u := v) (v := u) (w := w)
        have h1 : G.dist u w = 1 := dist_eq_one_iff_adj.mpr hadj
        have h3 : G.dist v w = 3 := (hDR.connected.mem_distSphere_iff).mp hdw
        omega
      simp [hcnt]
    · rw [hd]; simp only [Nat.cast_ofNat, ↓reduceIte]
      have hb := hDR.bVal_spec (u := v) (v := u) (l := 2) hd
      rw [hb, hb2]; norm_num
    · have hne : (3 : ℕ∞) ≠ (2 : ℕ∞) := by decide
      rw [hd]; simp only [Nat.cast_ofNat, hne, ↓reduceIte]
      have ha := hDR.aVal_spec (u := v) (v := u) (l := 3) hd
      have hsum := hDR.bVal_add_cVal_add_aVal 3
      rw [arr.bVal_self, hc3] at hsum
      have ha3 : arr.aVal k 3 = 0 := by omega
      rw [ha, ha3]; norm_num
  have hA3A1 : G.distMatrix 3 * G.distMatrix 1 = G.distMatrix 2 := by
    have htr := congrArg Matrix.transpose hA1A3
    simpa [Matrix.transpose_mul, distMatrix_transpose] using htr
  have hA1sq : G.distMatrix 1 * G.distMatrix 1 =
      (k : ℝ) • G.distMatrix 0 + (arr.aVal k 1 : ℝ) • G.distMatrix 1 +
        (arr.cVal 2 : ℝ) • G.distMatrix 2 := by
    ext u v
    rw [distMatrix_one_mul_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hdle : G.dist v u ≤ 3 := by
      rw [← hDR.diam_eq]; exact hDR.connected.dist_le_diam_of_finite v u
    have hed : G.edist u v = (G.dist v u : ℕ∞) := by
      rw [edist_comm, ← (hDR.connected v u).coe_dist_eq_edist]
    have hcases : G.dist v u = 0 ∨ G.dist v u = 1 ∨ G.dist v u = 2 ∨ G.dist v u = 3 := by omega
    rcases hcases with hd | hd | hd | hd
    · have hvu : v = u := (hDR.connected.dist_eq_zero_iff).mp hd
      subst hvu
      have hb := hDR.bVal_spec (u := v) (v := v) (l := 0) (by simp)
      rw [hb, hb0, distMatrix_apply_of_edist_eq (by simp),
        distMatrix_apply_of_edist_ne (by simp), distMatrix_apply_of_edist_ne (by simp)]
      ring
    · have ha := hDR.aVal_spec (u := v) (v := u) (l := 1) hd
      have hed1 : G.edist u v = (1 : ℕ∞) := by rw [hed, hd]; rfl
      rw [ha, distMatrix_apply_of_edist_ne (by rw [hed1]; decide),
        distMatrix_apply_of_edist_eq hed1, distMatrix_apply_of_edist_ne (by rw [hed1]; decide)]
      ring
    · have hc := hDR.cVal_spec (u := v) (v := u) (l := 2) (by decide) hd
      have hed2 : G.edist u v = (2 : ℕ∞) := by rw [hed, hd]; rfl
      rw [hc, distMatrix_apply_of_edist_ne (by rw [hed2]; decide),
        distMatrix_apply_of_edist_ne (by rw [hed2]; decide), distMatrix_apply_of_edist_eq hed2]
      ring
    · have hed3 : G.edist u v = (3 : ℕ∞) := by rw [hed, hd]; rfl
      have hcnt : G.neighborSphereCount v u 1 = 0 := by
        rw [neighborSphereCount_def, Set.ncard_eq_zero]
        ext w; simp only [Set.mem_inter_iff, mem_neighborSet, mem_distSphere,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hadj hdw
        have htri := hDR.connected.dist_triangle (u := v) (v := w) (w := u)
        have h1 : G.dist w u = 1 := dist_eq_one_iff_adj.mpr hadj.symm
        have h1' : G.dist v w = 1 := (hDR.connected.mem_distSphere_iff).mp hdw
        omega
      rw [hcnt, distMatrix_apply_of_edist_ne (by rw [hed3]; decide),
        distMatrix_apply_of_edist_ne (by rw [hed3]; decide),
        distMatrix_apply_of_edist_ne (by rw [hed3]; decide)]
      norm_num
  have hA1J : G.distMatrix 1 * Matrix.of (fun _ _ ↦ (1 : ℝ)) =
      (k : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    simp_rw [Matrix.of_apply, mul_one, distMatrix_apply]
    have hdeg : (Finset.univ.filter fun w : V ↦ G.edist u w = ((1 : ℕ) : ℕ∞)).card = k := by
      have h1 : (Finset.univ.filter fun w : V ↦ G.edist u w = ((1 : ℕ) : ℕ∞)) =
          G.distSphereFinset u 1 := by
        ext w; simp [mem_distSphereFinset]
      rw [h1, hDR.card_distSphereFinset_one u]
    rw [← hdeg, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> norm_num
  have hJA1 : Matrix.of (fun _ _ ↦ (1 : ℝ)) * G.distMatrix 1 =
      (k : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    have htr := congrArg Matrix.transpose hA1J
    rw [Matrix.transpose_mul, Matrix.transpose_smul, distMatrix_transpose, hJ_tr] at htr
    exact htr
  have hJJ : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) * Matrix.of (fun _ _ : V ↦ (1 : ℝ)) =
      (Fintype.card V : ℝ) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) := by
    ext u v
    simp [Matrix.mul_apply]
  exact ⟨hsumJ, h03_sq, h03J, hJ03, hA1A3, hA3A1, hA1sq, hA1J, hJA1, hJJ⟩

private lemma unique_four_orth_idempotents [Fintype V]
    {E F : Fin 4 → Matrix V V ℝ}
    (hE_ne : ∀ j, E j ≠ 0)
    (hE_orth : ∀ j k, E j * E k = if j = k then E j else 0)
    (hF_ne : ∀ a, F a ≠ 0)
    (hF_orth : ∀ a b, F a * F b = if a = b then F a else 0)
    (hF_span : ∀ a, ∃ c : Fin 4 → ℝ, F a = ∑ j, c j • E j) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ a, F a = E (σ a) := by
  classical
  have hcoef : ∀ a, ∃ c : Fin 4 → ℝ, F a = ∑ j, c j • E j ∧ ∀ j, c j = 0 ∨ c j = 1 := by
    intro a
    obtain ⟨c, hc⟩ := hF_span a
    refine ⟨c, hc, fun j ↦ ?_⟩
    have hmul : F a * E j = c j • E j := by
      rw [hc, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, hE_orth j j, ite_eq_left rfl]
      · intro l _ hlj
        rw [Matrix.smul_mul, hE_orth l j, ite_eq_right hlj, smul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    have hsq : (F a * F a) * E j = (c j * c j) • E j := by
      rw [mul_assoc, hmul, Matrix.mul_smul, hmul, smul_smul]
    rw [hF_orth a a, ite_eq_left rfl, hmul] at hsq
    have hsub : (c j * c j - c j) • E j = 0 := by
      rw [sub_smul, hsq, sub_self]
    by_cases hz : c j * c j - c j = 0
    · have : c j * (c j - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    · exfalso
      have hE0 : E j = 0 := by
        have := congrArg ((c j * c j - c j)⁻¹ • ·) hsub
        rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_zero] at this
      exact hE_ne j hE0
  choose c hc_eq hc_bin using hcoef
  let S : Fin 4 → Finset (Fin 4) := fun a ↦ Finset.univ.filter fun j ↦ c a j = 1
  have hS_ne : ∀ a, (S a).Nonempty := by
    intro a
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ j, c a j = 0 := fun j ↦ by
      rcases hc_bin a j with h0 | h1
      · exact h0
      · exfalso
        have : j ∈ S a := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
        rw [hemp] at this; exact Finset.notMem_empty j this
    have hF0 : F a = 0 := by rw [hc_eq a]; simp [hall0]
    exact hF_ne a hF0
  have hS_disj : ∀ a b, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro j hja hjb
    have hca : c a j = 1 := (Finset.mem_filter.mp hja).2
    have hcb : c b j = 1 := (Finset.mem_filter.mp hjb).2
    have hmul : F a * E j = E j := by
      rw [hc_eq a, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, hE_orth j j, ite_eq_left rfl, hca, one_smul]
      · intro l _ hlj; rw [Matrix.smul_mul, hE_orth l j, ite_eq_right hlj, smul_zero]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    have hmulb : F b * E j = E j := by
      rw [hc_eq b, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, hE_orth j j, ite_eq_left rfl, hcb, one_smul]
      · intro l _ hlj; rw [Matrix.smul_mul, hE_orth l j, ite_eq_right hlj, smul_zero]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    have h0 : (F a * F b) * E j = 0 := by rw [hF_orth a b, ite_eq_right hab, zero_mul]
    rw [mul_assoc, hmulb, hmul] at h0
    exact hE_ne j h0
  have hsum_le : (∑ a : Fin 4, (S a).card) ≤ 4 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) S := fun a _ b _ hab ↦
      hS_disj a b hab
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hcard1 : ∀ a, (S a).card = 1 := by
    have hge1 : ∀ a, 1 ≤ (S a).card := fun a ↦ Finset.card_pos.mpr (hS_ne a)
    intro a
    by_contra hne1
    have hge2 : 2 ≤ (S a).card := by have := hge1 a; omega
    have hrest : 3 ≤ ∑ b ∈ Finset.univ.erase a, (S b).card := by
      have := Finset.sum_le_sum (s := Finset.univ.erase a) (fun b _ ↦ hge1 b)
      have hcard_er : (Finset.univ.erase a).card = 3 := by simp
      simpa [hcard_er] using this
    have hsplit : ∑ b : Fin 4, (S b).card = (S a).card + ∑ b ∈ Finset.univ.erase a, (S b).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    omega
  choose f hf using fun a ↦ Finset.card_eq_one.mp (hcard1 a)
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hmem_a : f a ∈ S a := by rw [hf a]; exact Finset.mem_singleton_self _
    have hmem_b : f a ∈ S b := by rw [hab, hf b]; exact Finset.mem_singleton_self _
    exact Finset.disjoint_left.mp (hS_disj a b hne) hmem_a hmem_b
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj)
  refine ⟨σ, fun a ↦ ?_⟩
  rw [hc_eq a, Finset.sum_eq_single (f a)]
  · have hmem : f a ∈ S a := by rw [hf a]; exact Finset.mem_singleton_self _
    rw [(Finset.mem_filter.mp hmem).2, one_smul]; rfl
  · intro j _ hjne
    have hnot : j ∉ S a := by rw [hf a, Finset.mem_singleton]; exact hjne
    rcases hc_bin a j with h0 | h1
    · rw [h0, zero_smul]
    · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)).elim
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma antipodal_diam3_idempotents_of_bm [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k r : ℕ} {d θp θm v mp mm : ℝ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular k 3 arr)
    (hkpos : 0 < k) (hr2 : 2 ≤ r)
    (hv_eq : v = (r : ℝ) * ((k : ℝ) + 1))
    (hdiff_pos : 0 < θp - θm)
    (hsum_roots : θp + θm = d) (hprod_roots : θp * θm = -(k : ℝ))
    (hd_eq : d = (arr.aVal k 1 : ℝ) - (arr.cVal 2 : ℝ))
    (hmp_eq : mp = ((r : ℝ) - 1) * ((k : ℝ) + 1) * (-θm) / (θp - θm))
    (hmm_eq : mm = ((r : ℝ) - 1) * ((k : ℝ) + 1) * θp / (θp - θm))
    (hmp_pos : 0 < mp) (hmm_pos : 0 < mm)
    (hsumJ : G.distMatrix 0 + G.distMatrix 1 + G.distMatrix 2 + G.distMatrix 3 =
      Matrix.of (fun _ _ ↦ (1 : ℝ)))
    (h03_sq : (G.distMatrix 0 + G.distMatrix 3) * (G.distMatrix 0 + G.distMatrix 3) =
      (r : ℝ) • (G.distMatrix 0 + G.distMatrix 3))
    (h03J : (G.distMatrix 0 + G.distMatrix 3) * Matrix.of (fun _ _ ↦ (1 : ℝ)) =
      (r : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)))
    (hJ03 : Matrix.of (fun _ _ ↦ (1 : ℝ)) * (G.distMatrix 0 + G.distMatrix 3) =
      (r : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)))
    (hA1A3 : G.distMatrix 1 * G.distMatrix 3 = G.distMatrix 2)
    (hA3A1 : G.distMatrix 3 * G.distMatrix 1 = G.distMatrix 2)
    (hA1sq : G.distMatrix 1 * G.distMatrix 1 = (k : ℝ) • G.distMatrix 0 +
      (arr.aVal k 1 : ℝ) • G.distMatrix 1 + (arr.cVal 2 : ℝ) • G.distMatrix 2)
    (hJA1 : Matrix.of (fun _ _ ↦ (1 : ℝ)) * G.distMatrix 1 =
      (k : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)))
    (hJJ : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) * Matrix.of (fun _ _ : V ↦ (1 : ℝ)) =
      v • Matrix.of (fun _ _ : V ↦ (1 : ℝ))) :
    ∃ (F : Fin 4 → Matrix V V ℝ) (Q0 : Fin 4 → Fin 4 → ℝ),
      (∀ a, F a ≠ 0) ∧
      (∀ a, (F a).transpose = F a) ∧
      (∀ a b, F a * F b = if a = b then F a else 0) ∧
      (∑ a, F a = (1 : Matrix V V ℝ)) ∧
      (F 0 = v⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))) ∧
      (∀ a, v • F a = ∑ i : Fin 4, Q0 i a • G.distMatrix i.val) ∧
      (∀ i : Fin 4, ∃ c : Fin 4 → ℝ, G.distMatrix i.val = ∑ a, c a • F a) ∧
      (Q0 0 0 = 1 ∧ Q0 1 0 = 1 ∧ Q0 2 0 = 1 ∧ Q0 3 0 = 1) ∧
      (Q0 0 1 = mp ∧ Q0 1 1 = mp * (θp / (k : ℝ)) ∧
        Q0 2 1 = mp * (-θp / ((k : ℝ) * ((r : ℝ) - 1))) ∧
        Q0 3 1 = mp * (-1 / ((r : ℝ) - 1))) ∧
      (Q0 0 2 = (k : ℝ) ∧ Q0 1 2 = -1 ∧ Q0 2 2 = -1 ∧ Q0 3 2 = (k : ℝ)) ∧
      (Q0 0 3 = mm ∧ Q0 1 3 = mm * (θm / (k : ℝ)) ∧
        Q0 2 3 = mm * (-θm / ((k : ℝ) * ((r : ℝ) - 1))) ∧
        Q0 3 3 = mm * (-1 / ((r : ℝ) - 1))) := by
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hkR_ne : (k : ℝ) ≠ 0 := hkR_pos.ne'
  have hrR_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrR_ne : (r : ℝ) ≠ 0 := hrR_pos.ne'
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := hr1_pos.ne'
  have hv_pos : (0 : ℝ) < v := by rw [hv_eq]; positivity
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hdiff_ne : θp - θm ≠ 0 := hdiff_pos.ne'
  set A0 : Matrix V V ℝ := G.distMatrix 0
  set A1 : Matrix V V ℝ := G.distMatrix 1
  set A2 : Matrix V V ℝ := G.distMatrix 2
  set A3 : Matrix V V ℝ := G.distMatrix 3
  set J : Matrix V V ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hA0_one : A0 = 1 := distMatrix_zero G
  let P_fib : Matrix V V ℝ := (r : ℝ)⁻¹ • (A0 + A3)
  let E0 : Matrix V V ℝ := v⁻¹ • J
  let E_ev : Matrix V V ℝ := P_fib - E0
  let P_odd : Matrix V V ℝ := A0 - P_fib
  let B : Matrix V V ℝ := A1 * P_odd
  let Ep : Matrix V V ℝ := (θp - θm)⁻¹ • (B - θm • P_odd)
  let Em : Matrix V V ℝ := (θp - θm)⁻¹ • (θp • P_odd - B)
  have hPfib_sq : P_fib * P_fib = P_fib := by
    dsimp only [P_fib]
    rw [Matrix.smul_mul, Matrix.mul_smul, h03_sq, smul_smul, smul_smul]
    congr 1; field_simp
  have hPfib_J : P_fib * J = J := by
    dsimp only [P_fib]
    rw [Matrix.smul_mul, h03J, smul_smul, inv_mul_cancel₀ hrR_ne, one_smul]
  have hJ_Pfib : J * P_fib = J := by
    dsimp only [P_fib]
    rw [Matrix.mul_smul, hJ03, smul_smul, inv_mul_cancel₀ hrR_ne, one_smul]
  have hE0_sq : E0 * E0 = E0 := by
    dsimp only [E0]
    rw [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
    congr 1; field_simp
  have hPfib_E0 : P_fib * E0 = E0 := by dsimp only [E0]; rw [Matrix.mul_smul, hPfib_J]
  have hE0_Pfib : E0 * P_fib = E0 := by dsimp only [E0]; rw [Matrix.smul_mul, hJ_Pfib]
  have hEev_sq : E_ev * E_ev = E_ev := by
    dsimp only [E_ev]; rw [sub_mul, mul_sub, mul_sub, hPfib_sq, hPfib_E0, hE0_Pfib, hE0_sq]; abel
  have hE0_Eev : E0 * E_ev = 0 := by dsimp only [E_ev]; rw [mul_sub, hE0_Pfib, hE0_sq, sub_self]
  have hEev_E0 : E_ev * E0 = 0 := by dsimp only [E_ev]; rw [sub_mul, hPfib_E0, hE0_sq, sub_self]
  have hPodd_sq : P_odd * P_odd = P_odd := by
    dsimp only [P_odd]
    rw [sub_mul, mul_sub, mul_sub, hA0_one, one_mul, one_mul, mul_one, hPfib_sq]; abel
  have hPfib_Podd : P_fib * P_odd = 0 := by
    dsimp only [P_odd]; rw [mul_sub, hA0_one, mul_one, hPfib_sq, sub_self]
  have hPodd_Pfib : P_odd * P_fib = 0 := by
    dsimp only [P_odd]; rw [sub_mul, hA0_one, one_mul, hPfib_sq, sub_self]
  have hE0_Podd : E0 * P_odd = 0 := by
    dsimp only [P_odd]; rw [mul_sub, hA0_one, mul_one, hE0_Pfib, sub_self]
  have hPodd_E0 : P_odd * E0 = 0 := by
    dsimp only [P_odd]; rw [sub_mul, hA0_one, one_mul, hPfib_E0, sub_self]
  have hEev_Podd : E_ev * P_odd = 0 := by
    dsimp only [E_ev]; rw [sub_mul, hPfib_Podd, hE0_Podd, sub_self]
  have hPodd_Eev : P_odd * E_ev = 0 := by
    dsimp only [E_ev]; rw [mul_sub, hPodd_Pfib, hPodd_E0, sub_self]
  have hA1_Pfib : A1 * P_fib = (r : ℝ)⁻¹ • (A1 + A2) := by
    dsimp only [P_fib]; rw [Matrix.mul_smul, mul_add, hA0_one, mul_one, hA1A3]
  have hPfib_A1 : P_fib * A1 = (r : ℝ)⁻¹ • (A1 + A2) := by
    dsimp only [P_fib]; rw [Matrix.smul_mul, add_mul, hA0_one, one_mul, hA3A1]
  have hA1_comm_Podd : A1 * P_odd = P_odd * A1 := by
    dsimp only [P_odd]; rw [mul_sub, sub_mul, hA0_one, mul_one, one_mul, hA1_Pfib, hPfib_A1]
  have hA3_Podd : A3 * P_odd = -P_odd := by
    have h0 : (A0 + A3) * P_odd = 0 := by
      have h1 : (r : ℝ) • (P_fib * P_odd) = 0 := by rw [hPfib_Podd, smul_zero]
      dsimp only [P_fib] at h1
      rwa [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hrR_ne, one_smul] at h1
    rw [add_mul, hA0_one, one_mul] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hA2_Podd : A2 * P_odd = -B := by
    dsimp only [B]; rw [← hA1A3, mul_assoc, hA3_Podd, mul_neg]
  have hB_Podd : B * P_odd = B := by dsimp only [B]; rw [mul_assoc, hPodd_sq]
  have hPodd_B : P_odd * B = B := by
    dsimp only [B]; rw [← mul_assoc, ← hA1_comm_Podd, mul_assoc, hPodd_sq]
  have hB_sq : B * B = d • B + (k : ℝ) • P_odd := by
    have h1 : B * B = (A1 * A1) * P_odd := by
      dsimp only [B]; rw [mul_assoc, ← mul_assoc P_odd A1 P_odd, ← hA1_comm_Podd,
        mul_assoc A1 P_odd P_odd, hPodd_sq, ← mul_assoc]
    rw [h1, hA1sq, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      hA0_one, one_mul, hA2_Podd, smul_neg]
    change (k : ℝ) • P_odd + (arr.aVal k 1 : ℝ) • B + -((arr.cVal 2 : ℝ) • B) =
      d • B + (k : ℝ) • P_odd
    rw [hd_eq, sub_smul]; abel
  have hd_eq_sum : d = θp + θm := hsum_roots.symm
  have hk_eq_negprod : (k : ℝ) = -(θp * θm) := by linarith [hprod_roots]
  have hEp_sq : Ep * Ep = Ep := by
    have hmul : (B - θm • P_odd) * (B - θm • P_odd) = (θp - θm) • (B - θm • P_odd) := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, hB_sq, hB_Podd, hPodd_B, hPodd_sq, smul_smul, hd_eq_sum, hk_eq_negprod]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    dsimp only [Ep]; rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
    congr 1; field_simp
  have hEm_sq : Em * Em = Em := by
    have hmul : (θp • P_odd - B) * (θp • P_odd - B) = (θp - θm) • (θp • P_odd - B) := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, hB_sq, hB_Podd, hPodd_B, hPodd_sq, smul_smul, hd_eq_sum, hk_eq_negprod]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    dsimp only [Em]; rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
    congr 1; field_simp
  have hEp_Em : Ep * Em = 0 := by
    have hmul : (B - θm • P_odd) * (θp • P_odd - B) = 0 := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, hB_sq, hB_Podd, hPodd_B, hPodd_sq, smul_smul, hd_eq_sum, hk_eq_negprod]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]; ring
    dsimp only [Ep, Em]; rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_zero, smul_zero]
  have hEm_Ep : Em * Ep = 0 := by
    have hmul : (θp • P_odd - B) * (B - θm • P_odd) = 0 := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, hB_sq, hB_Podd, hPodd_B, hPodd_sq, smul_smul, hd_eq_sum, hk_eq_negprod]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]; ring
    dsimp only [Ep, Em]; rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_zero, smul_zero]
  have hEp_add_Em : Ep + Em = P_odd := by
    dsimp only [Ep, Em]; rw [← smul_add]
    have h1 : (B - θm • P_odd) + (θp • P_odd - B) = (θp - θm) • P_odd := by
      rw [sub_smul]; abel
    rw [h1, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]
  have hB_comb : θp • Ep + θm • Em = B := by
    dsimp only [Ep, Em]; ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp; ring
  have hE0_B : E0 * B = 0 := by
    have hJP : J * P_odd = 0 := by
      dsimp only [P_odd]; rw [mul_sub, hA0_one, mul_one, hJ_Pfib, sub_self]
    dsimp only [B, E0]
    rw [← mul_assoc, Matrix.smul_mul, hJA1, Matrix.smul_mul, Matrix.smul_mul, hJP,
      smul_zero, smul_zero]
  have hB_E0 : B * E0 = 0 := by dsimp only [B]; rw [mul_assoc, hPodd_E0, mul_zero]
  have hEev_B : E_ev * B = 0 := by
    dsimp only [B]; rw [hA1_comm_Podd, ← mul_assoc, hEev_Podd, zero_mul]
  have hB_Eev : B * E_ev = 0 := by dsimp only [B]; rw [mul_assoc, hPodd_Eev, mul_zero]
  have hJ_tr : J.transpose = J := by ext u v; rfl
  have hPfib_tr : P_fib.transpose = P_fib := by
    dsimp only [P_fib]
    rw [Matrix.transpose_smul, Matrix.transpose_add, distMatrix_transpose, distMatrix_transpose]
  have hE0_tr : E0.transpose = E0 := by dsimp only [E0]; rw [Matrix.transpose_smul, hJ_tr]
  have hEev_tr : E_ev.transpose = E_ev := by
    dsimp only [E_ev]; rw [Matrix.transpose_sub, hPfib_tr, hE0_tr]
  have hPodd_tr : P_odd.transpose = P_odd := by
    dsimp only [P_odd]; rw [Matrix.transpose_sub, distMatrix_transpose, hPfib_tr]
  have hB_tr : B.transpose = B := by
    dsimp only [B]; rw [Matrix.transpose_mul, hPodd_tr, distMatrix_transpose, ← hA1_comm_Podd]
  have hEp_tr : Ep.transpose = Ep := by
    dsimp only [Ep]
    rw [Matrix.transpose_smul, Matrix.transpose_sub, hB_tr, Matrix.transpose_smul, hPodd_tr]
  have hEm_tr : Em.transpose = Em := by
    dsimp only [Em]
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul, hPodd_tr, hB_tr]
  let F : Fin 4 → Matrix V V ℝ := ![E0, Ep, E_ev, Em]
  let Q0 : Fin 4 → Fin 4 → ℝ := fun i a ↦
    match a with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ =>
      match i with
      | ⟨0, _⟩ => mp
      | ⟨1, _⟩ => mp * (θp / (k : ℝ))
      | ⟨2, _⟩ => mp * (-θp / ((k : ℝ) * ((r : ℝ) - 1)))
      | ⟨3, _⟩ => mp * (-1 / ((r : ℝ) - 1))
    | ⟨2, _⟩ =>
      match i with
      | ⟨0, _⟩ => (k : ℝ)
      | ⟨1, _⟩ => -1
      | ⟨2, _⟩ => -1
      | ⟨3, _⟩ => (k : ℝ)
    | ⟨3, _⟩ =>
      match i with
      | ⟨0, _⟩ => mm
      | ⟨1, _⟩ => mm * (θm / (k : ℝ))
      | ⟨2, _⟩ => mm * (-θm / ((k : ℝ) * ((r : ℝ) - 1)))
      | ⟨3, _⟩ => mm * (-1 / ((r : ℝ) - 1))
  have hPodd_exp : P_odd = (((r : ℝ) - 1) / (r : ℝ)) • A0 + (-(1 / (r : ℝ))) • A3 := by
    dsimp only [P_odd, P_fib]; ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp; ring
  have hB_exp : B = (((r : ℝ) - 1) / (r : ℝ)) • A1 + (-(1 / (r : ℝ))) • A2 := by
    dsimp only [B, P_odd]; rw [mul_sub, hA0_one, mul_one, hA1_Pfib]; ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp; ring
  have hF_exp : ∀ a : Fin 4, v • F a = ∑ i : Fin 4, Q0 i a • G.distMatrix i.val := by
    intro a; rw [Fin.sum_univ_four]; fin_cases a
    · change v • E0 = (1 : ℝ) • A0 + (1 : ℝ) • A1 + (1 : ℝ) • A2 + (1 : ℝ) • A3
      dsimp only [E0]
      rw [smul_smul, mul_inv_cancel₀ hv_ne, one_smul, one_smul, one_smul, one_smul, one_smul,
        hsumJ]
    · change v • Ep = mp • A0 + (mp * (θp / (k : ℝ))) • A1 +
          (mp * (-θp / ((k : ℝ) * ((r : ℝ) - 1)))) • A2 + (mp * (-1 / ((r : ℝ) - 1))) • A3
      dsimp only [Ep]; rw [hB_exp, hPodd_exp]; ext x y
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      rw [hv_eq, hmp_eq]
      have hc0 : (r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (-θm * (((r : ℝ) - 1) / (r : ℝ)))) =
          ((r : ℝ) - 1) * ((k : ℝ) + 1) * (-θm) / (θp - θm) := by field_simp
      have hc1 : (r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (((r : ℝ) - 1) / (r : ℝ))) =
          ((r : ℝ) - 1) * ((k : ℝ) + 1) * (-θm) / (θp - θm) * (θp / (k : ℝ)) := by
        field_simp; rw [hk_eq_negprod]
      have hc2 : (r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * -(1 / (r : ℝ))) =
          ((r : ℝ) - 1) * ((k : ℝ) + 1) * (-θm) / (θp - θm) *
            (-θp / ((k : ℝ) * ((r : ℝ) - 1))) := by
        field_simp; rw [hk_eq_negprod]; ring
      have hc3 : (r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * -(θm * -(1 / (r : ℝ)))) =
          ((r : ℝ) - 1) * ((k : ℝ) + 1) * (-θm) / (θp - θm) * (-1 / ((r : ℝ) - 1)) := by
        field_simp
      have hlhs : (r : ℝ) * ((k : ℝ) + 1) *
          ((θp - θm)⁻¹ * ((((r : ℝ) - 1) / (r : ℝ)) * A1 x y + -(1 / (r : ℝ)) * A2 x y -
            θm * ((((r : ℝ) - 1) / (r : ℝ)) * A0 x y + -(1 / (r : ℝ)) * A3 x y))) =
          ((r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (-θm * (((r : ℝ) - 1) / (r : ℝ))))) * A0 x y +
          ((r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (((r : ℝ) - 1) / (r : ℝ)))) * A1 x y +
          ((r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * -(1 / (r : ℝ)))) * A2 x y +
          ((r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * -(θm * -(1 / (r : ℝ))))) * A3 x y := by ring
      rw [hlhs, hc0, hc1, hc2, hc3]
    · change v • E_ev = (k : ℝ) • A0 + (-1 : ℝ) • A1 + (-1 : ℝ) • A2 + (k : ℝ) • A3
      dsimp only [E_ev, P_fib, E0]
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hv_ne, one_smul, ← hsumJ, hv_eq]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp; ring
    · change v • Em = mm • A0 + (mm * (θm / (k : ℝ))) • A1 +
          (mm * (-θm / ((k : ℝ) * ((r : ℝ) - 1)))) • A2 + (mm * (-1 / ((r : ℝ) - 1))) • A3
      dsimp only [Em]; rw [hB_exp, hPodd_exp]; ext x y
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      rw [hv_eq, hmm_eq]
      have hc0 : (r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (θp * (((r : ℝ) - 1) / (r : ℝ)))) =
          ((r : ℝ) - 1) * ((k : ℝ) + 1) * θp / (θp - θm) := by field_simp
      have hc1 : (r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * -(((r : ℝ) - 1) / (r : ℝ))) =
          ((r : ℝ) - 1) * ((k : ℝ) + 1) * θp / (θp - θm) * (θm / (k : ℝ)) := by
        field_simp; rw [hk_eq_negprod]; ring
      have hc2 : (r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (1 / (r : ℝ))) =
          ((r : ℝ) - 1) * ((k : ℝ) + 1) * θp / (θp - θm) *
            (-θm / ((k : ℝ) * ((r : ℝ) - 1))) := by
        field_simp; rw [hk_eq_negprod]
      have hc3 : (r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (θp * -(1 / (r : ℝ)))) =
          ((r : ℝ) - 1) * ((k : ℝ) + 1) * θp / (θp - θm) * (-1 / ((r : ℝ) - 1)) := by
        field_simp
      have hlhs : (r : ℝ) * ((k : ℝ) + 1) *
          ((θp - θm)⁻¹ * (θp * ((((r : ℝ) - 1) / (r : ℝ)) * A0 x y + -(1 / (r : ℝ)) * A3 x y) -
            ((((r : ℝ) - 1) / (r : ℝ)) * A1 x y + -(1 / (r : ℝ)) * A2 x y))) =
          ((r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (θp * (((r : ℝ) - 1) / (r : ℝ))))) * A0 x y +
          ((r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * -(((r : ℝ) - 1) / (r : ℝ)))) * A1 x y +
          ((r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (1 / (r : ℝ)))) * A2 x y +
          ((r : ℝ) * ((k : ℝ) + 1) * ((θp - θm)⁻¹ * (θp * -(1 / (r : ℝ))))) * A3 x y := by ring
      rw [hlhs, hc0, hc1, hc2, hc3]
  have hF_ne : ∀ a : Fin 4, F a ≠ 0 := by
    intro a hFa
    have h0 : ∑ i : Fin 4, Q0 i a • G.distMatrix i.val = 0 := by
      rw [← hF_exp a, hFa, smul_zero]
    have hall := (hDR.connected.distMatrix_linear_eq_zero_iff hDR.diam_eq (fun i ↦ Q0 i a)).mp h0
    have hq0 := hall 0
    fin_cases a
    · exact one_ne_zero hq0
    · exact hmp_pos.ne' hq0
    · exact hkR_ne hq0
    · exact hmm_pos.ne' hq0
  have hF_tr : ∀ a : Fin 4, (F a).transpose = F a := by
    intro a; fin_cases a
    · exact hE0_tr
    · exact hEp_tr
    · exact hEev_tr
    · exact hEm_tr
  have hE0_Ep : E0 * Ep = 0 := by
    dsimp only [Ep]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, hE0_B, hE0_Podd, smul_zero,
      sub_self, smul_zero]
  have hE0_Em : E0 * Em = 0 := by
    dsimp only [Em]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, hE0_Podd, hE0_B, smul_zero,
      sub_self, smul_zero]
  have hEp_E0 : Ep * E0 = 0 := by
    dsimp only [Ep]; rw [Matrix.smul_mul, sub_mul, Matrix.smul_mul, hB_E0, hPodd_E0, smul_zero,
      sub_self, smul_zero]
  have hEp_Eev : Ep * E_ev = 0 := by
    dsimp only [Ep]; rw [Matrix.smul_mul, sub_mul, Matrix.smul_mul, hB_Eev, hPodd_Eev, smul_zero,
      sub_self, smul_zero]
  have hEev_Ep : E_ev * Ep = 0 := by
    dsimp only [Ep]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, hEev_B, hEev_Podd, smul_zero,
      sub_self, smul_zero]
  have hEev_Em : E_ev * Em = 0 := by
    dsimp only [Em]; rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul, hEev_Podd, hEev_B, smul_zero,
      sub_self, smul_zero]
  have hEm_E0 : Em * E0 = 0 := by
    dsimp only [Em]; rw [Matrix.smul_mul, sub_mul, Matrix.smul_mul, hPodd_E0, hB_E0, smul_zero,
      sub_self, smul_zero]
  have hEm_Eev : Em * E_ev = 0 := by
    dsimp only [Em]; rw [Matrix.smul_mul, sub_mul, Matrix.smul_mul, hPodd_Eev, hB_Eev, smul_zero,
      sub_self, smul_zero]
  have hF_orth : ∀ a b : Fin 4, F a * F b = if a = b then F a else 0 := by
    intro a b
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hE0_sq
    | ⟨0, _⟩, ⟨1, _⟩ => exact hE0_Ep
    | ⟨0, _⟩, ⟨2, _⟩ => exact hE0_Eev
    | ⟨0, _⟩, ⟨3, _⟩ => exact hE0_Em
    | ⟨1, _⟩, ⟨0, _⟩ => exact hEp_E0
    | ⟨1, _⟩, ⟨1, _⟩ => exact hEp_sq
    | ⟨1, _⟩, ⟨2, _⟩ => exact hEp_Eev
    | ⟨1, _⟩, ⟨3, _⟩ => exact hEp_Em
    | ⟨2, _⟩, ⟨0, _⟩ => exact hEev_E0
    | ⟨2, _⟩, ⟨1, _⟩ => exact hEev_Ep
    | ⟨2, _⟩, ⟨2, _⟩ => exact hEev_sq
    | ⟨2, _⟩, ⟨3, _⟩ => exact hEev_Em
    | ⟨3, _⟩, ⟨0, _⟩ => exact hEm_E0
    | ⟨3, _⟩, ⟨1, _⟩ => exact hEm_Ep
    | ⟨3, _⟩, ⟨2, _⟩ => exact hEm_Eev
    | ⟨3, _⟩, ⟨3, _⟩ => exact hEm_sq
  have hF_sum : ∑ a : Fin 4, F a = (1 : Matrix V V ℝ) := by
    rw [Fin.sum_univ_four]
    change E0 + Ep + E_ev + Em = 1
    have h1 : E0 + Ep + E_ev + Em = (E0 + E_ev) + (Ep + Em) := by abel
    rw [h1, hEp_add_Em]; dsimp only [E_ev, P_odd]; rw [← hA0_one]; abel
  have hA_span : ∀ i : Fin 4, ∃ c : Fin 4 → ℝ, G.distMatrix i.val = ∑ a, c a • F a := by
    have hA0_sp : A0 = E0 + Ep + E_ev + Em := by
      rw [hA0_one, ← hF_sum, Fin.sum_univ_four]; rfl
    have h03_E : A0 + A3 = (r : ℝ) • (E0 + E_ev) := by
      have h1 : E0 + E_ev = P_fib := by dsimp only [E_ev]; abel
      rw [h1]; dsimp only [P_fib]; rw [smul_smul, mul_inv_cancel₀ hrR_ne, one_smul]
    have hA3_sp : A3 = ((r : ℝ) - 1) • E0 + (-1 : ℝ) • Ep +
        ((r : ℝ) - 1) • E_ev + (-1 : ℝ) • Em := by
      ext x y
      have h03' := congrFun (congrFun h03_E x) y
      have h0' := congrFun (congrFun hA0_sp x) y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h03' h0' ⊢; linarith
    have hA12 : A1 + A2 = ((r : ℝ) * (k : ℝ)) • E0 + (-(r : ℝ)) • E_ev := by
      have h2 : J = ((r : ℝ) * ((k : ℝ) + 1)) • E0 := by
        rw [← hv_eq]; dsimp only [E0]; rw [smul_smul, mul_inv_cancel₀ hv_ne, one_smul]
      ext x y
      have hs := congrFun (congrFun hsumJ x) y
      have h1' := congrFun (congrFun h03_E x) y
      have h2' := congrFun (congrFun h2 x) y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hs h1' h2' ⊢
      have hdiff : A1 x y + A2 x y = J x y - (A0 x y + A3 x y) := by linarith
      rw [hdiff, h2', h1']; ring
    have hA1_sp : A1 = (k : ℝ) • E0 + θp • Ep + (-1 : ℝ) • E_ev + θm • Em := by
      ext x y
      have hB1 := congrFun (congrFun hB_exp x) y
      have hB2 := congrFun (congrFun hB_comb x) y
      have h12 := congrFun (congrFun hA12 x) y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hB1 hB2 h12 ⊢
      have hcomb : (r : ℝ) * B x y + (A1 x y + A2 x y) = (r : ℝ) * A1 x y := by
        rw [hB1]; field_simp; ring
      have hres : (r : ℝ) * A1 x y =
          (r : ℝ) * ((k : ℝ) * E0 x y + θp * Ep x y + -1 * E_ev x y + θm * Em x y) := by
        rw [← hcomb, ← hB2, h12]; ring
      exact mul_left_cancel₀ hrR_ne hres
    have hA2_sp : A2 = (((r : ℝ) - 1) * (k : ℝ)) • E0 + (-θp) • Ep +
        (-((r : ℝ) - 1)) • E_ev + (-θm) • Em := by
      ext x y
      have h12 := congrFun (congrFun hA12 x) y
      have h1 := congrFun (congrFun hA1_sp x) y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h12 h1 ⊢
      have hdiff : A2 x y = (A1 x y + A2 x y) - A1 x y := by ring
      rw [hdiff, h12, h1]; ring
    intro i; fin_cases i
    · refine ⟨![1, 1, 1, 1], ?_⟩
      rw [Fin.sum_univ_four]; simpa [F, hA0_one] using hA0_sp
    · refine ⟨![(k : ℝ), θp, -1, θm], ?_⟩
      rw [Fin.sum_univ_four]; simpa [F] using hA1_sp
    · refine ⟨![((r : ℝ) - 1) * (k : ℝ), -θp, -((r : ℝ) - 1), -θm], ?_⟩
      rw [Fin.sum_univ_four]; simpa [F] using hA2_sp
    · refine ⟨![(r : ℝ) - 1, -1, (r : ℝ) - 1, -1], ?_⟩
      rw [Fin.sum_univ_four]; simpa [F] using hA3_sp
  exact ⟨F, Q0, hF_ne, hF_tr, hF_orth, hF_sum, rfl, hF_exp, hA_span,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma antipodal_diam3_four_idempotents [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k r : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular k 3 arr) (hAnt : G.IsAntipodal)
    (hr2 : 2 ≤ r) (hfib : ∀ u : V, (G.antipodalFiberFinset u).card = r)
    (hcardV : Fintype.card V = r * (k + 1)) :
    let d : ℝ := (arr.aVal k 1 : ℝ) - (arr.cVal 2 : ℝ)
    let disc : ℝ := d ^ 2 + 4 * (k : ℝ)
    let θp : ℝ := (d + Real.sqrt disc) / 2
    let θm : ℝ := (d - Real.sqrt disc) / 2
    let v : ℝ := (Fintype.card V : ℝ)
    let mp : ℝ := ((r : ℝ) - 1) * ((k : ℝ) + 1) * (-θm) / (θp - θm)
    let mm : ℝ := ((r : ℝ) - 1) * ((k : ℝ) + 1) * θp / (θp - θm)
    ∃ (F : Fin 4 → Matrix V V ℝ) (Q0 : Fin 4 → Fin 4 → ℝ),
      0 < k ∧ 0 < θp ∧ θm < 0 ∧ θp * θm = -(k : ℝ) ∧ θp < (k : ℝ) ∧ -(k : ℝ) ≤ θm ∧
      (r ≠ 2 → -(k : ℝ) < θm) ∧
      0 < mp ∧ 0 < mm ∧
      (∀ a, F a ≠ 0) ∧
      (∀ a, (F a).transpose = F a) ∧
      (∀ a b, F a * F b = if a = b then F a else 0) ∧
      (∑ a, F a = (1 : Matrix V V ℝ)) ∧
      (F 0 = v⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))) ∧
      (∀ a, v • F a = ∑ i : Fin 4, Q0 i a • G.distMatrix i.val) ∧
      (∀ i : Fin 4, ∃ c : Fin 4 → ℝ, G.distMatrix i.val = ∑ a, c a • F a) ∧
      (Q0 0 0 = 1 ∧ Q0 1 0 = 1 ∧ Q0 2 0 = 1 ∧ Q0 3 0 = 1) ∧
      (Q0 0 1 = mp ∧ Q0 1 1 = mp * (θp / (k : ℝ)) ∧
        Q0 2 1 = mp * (-θp / ((k : ℝ) * ((r : ℝ) - 1))) ∧
        Q0 3 1 = mp * (-1 / ((r : ℝ) - 1))) ∧
      (Q0 0 2 = (k : ℝ) ∧ Q0 1 2 = -1 ∧ Q0 2 2 = -1 ∧ Q0 3 2 = (k : ℝ)) ∧
      (Q0 0 3 = mm ∧ Q0 1 3 = mm * (θm / (k : ℝ)) ∧
        Q0 2 3 = mm * (-θm / ((k : ℝ) * ((r : ℝ) - 1))) ∧
        Q0 3 3 = mm * (-1 / ((r : ℝ) - 1))) := by
  classical
  obtain ⟨hb0, hc1, hb2, hc3, hrel⟩ := hDR.antipodal_diam3_params hAnt
  have hkpos : 0 < k := by
    obtain ⟨x, y, hxy⟩ :=
      hDR.connected.exists_dist_eq_of_le_diam (l := 1) (by rw [hDR.diam_eq]; decide)
    have hpos : 0 < (G.neighborSet x).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, dist_eq_one_iff_adj.mp hxy⟩
    rwa [hDR.regular x] at hpos
  have hc2_pos : 0 < arr.cVal 2 := cVal_two_pos_of_isDistanceRegular hDR
  obtain ⟨u₀⟩ := hDR.connected.nonempty
  have h3card : (G.distSphereFinset u₀ 3).card = r - 1 := by
    have h := hfib u₀
    rw [hDR.connected.card_antipodalFiberFinset (by rw [hDR.diam_eq]; decide) u₀,
      hDR.diam_eq] at h
    omega
  have hb1_eq : arr.bVal 1 = (r - 1) * arr.cVal 2 := by rw [hrel u₀, h3card]
  have ha1_sum : arr.aVal k 1 + arr.bVal 1 + 1 = k := by
    have h := hDR.bVal_add_cVal_add_aVal 1; rw [hc1] at h; omega
  have ha2_sum : arr.aVal k 2 + 1 + arr.cVal 2 = k := by
    have h := hDR.bVal_add_cVal_add_aVal 2; rw [hb2] at h; omega
  set d : ℝ := (arr.aVal k 1 : ℝ) - (arr.cVal 2 : ℝ)
  set disc : ℝ := d ^ 2 + 4 * (k : ℝ)
  set θp : ℝ := (d + Real.sqrt disc) / 2
  set θm : ℝ := (d - Real.sqrt disc) / 2
  set v : ℝ := (Fintype.card V : ℝ)
  set mp : ℝ := ((r : ℝ) - 1) * ((k : ℝ) + 1) * (-θm) / (θp - θm)
  set mm : ℝ := ((r : ℝ) - 1) * ((k : ℝ) + 1) * θp / (θp - θm)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hkR_ne : (k : ℝ) ≠ 0 := hkR_pos.ne'
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hv_eq : v = (r : ℝ) * ((k : ℝ) + 1) := by dsimp only [v]; exact_mod_cast hcardV
  have hdisc_pos : 0 < disc := by dsimp only [disc]; nlinarith [sq_nonneg d]
  have hsqrt_pos : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc_pos
  have hsq_sqrt : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hdiff_eq : θp - θm = Real.sqrt disc := by dsimp only [θp, θm]; ring
  have hdiff_pos : 0 < θp - θm := by rw [hdiff_eq]; exact hsqrt_pos
  have hsum_roots : θp + θm = d := by dsimp only [θp, θm]; ring
  have hprod_roots : θp * θm = -(k : ℝ) := by
    dsimp only [θp, θm]
    have : (d + Real.sqrt disc) / 2 * ((d - Real.sqrt disc) / 2) =
        (d ^ 2 - Real.sqrt disc ^ 2) / 4 := by ring
    rw [this, hsq_sqrt]; dsimp only [disc]; ring
  have habs_d_lt : |d| < Real.sqrt disc := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg d) (by dsimp only [disc]; linarith)
  have hθp_pos : 0 < θp := by have := (abs_lt.mp habs_d_lt).1; dsimp only [θp]; linarith
  have hθm_neg : θm < 0 := by have := (abs_lt.mp habs_d_lt).2; dsimp only [θm]; linarith
  have hd_lt : d < (k : ℝ) - 1 := by
    have ha1R : (arr.aVal k 1 : ℝ) + (arr.bVal 1 : ℝ) + 1 = (k : ℝ) := by exact_mod_cast ha1_sum
    have hb1_ge : arr.cVal 2 ≤ arr.bVal 1 := by
      rw [hb1_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hb1R : (arr.cVal 2 : ℝ) ≤ (arr.bVal 1 : ℝ) := by exact_mod_cast hb1_ge
    have hc2R : (1 : ℝ) ≤ (arr.cVal 2 : ℝ) := by exact_mod_cast hc2_pos
    dsimp only [d]; linarith
  have hd_ge : -((k : ℝ) - 1) ≤ d := by
    have ha2R : (arr.aVal k 2 : ℝ) + 1 + (arr.cVal 2 : ℝ) = (k : ℝ) := by exact_mod_cast ha2_sum
    have ha2_nn : (0 : ℝ) ≤ (arr.aVal k 2 : ℝ) := Nat.cast_nonneg _
    have ha1_nn : (0 : ℝ) ≤ (arr.aVal k 1 : ℝ) := Nat.cast_nonneg _
    dsimp only [d]; linarith
  have hθp_lt_k : θp < (k : ℝ) := by
    have h2kd_pos : 0 < 2 * (k : ℝ) - d := by linarith
    have hsq_lt : disc < (2 * (k : ℝ) - d) ^ 2 := by
      have : (2 * (k : ℝ) - d) ^ 2 - disc = 4 * (k : ℝ) * ((k : ℝ) - 1 - d) := by
        dsimp only [disc]; ring
      have hpos_rhs : 0 < 4 * (k : ℝ) * ((k : ℝ) - 1 - d) := by
        have : 0 < (k : ℝ) - 1 - d := by linarith
        positivity
      linarith
    have hsqrt_lt : Real.sqrt disc < 2 * (k : ℝ) - d := by
      rw [← Real.sqrt_sq h2kd_pos.le]; exact Real.sqrt_lt_sqrt hdisc_pos.le hsq_lt
    dsimp only [θp]; linarith
  have hθm_ge : -(k : ℝ) ≤ θm := by
    have h2kd_pos : 0 < 2 * (k : ℝ) + d := by linarith
    have hsq_le : disc ≤ (2 * (k : ℝ) + d) ^ 2 := by
      have : (2 * (k : ℝ) + d) ^ 2 - disc = 4 * (k : ℝ) * ((k : ℝ) - 1 + d) := by
        dsimp only [disc]; ring
      have hnn : 0 ≤ 4 * (k : ℝ) * ((k : ℝ) - 1 + d) := by
        have : 0 ≤ (k : ℝ) - 1 + d := by linarith
        positivity
      linarith
    have hsqrt_le : Real.sqrt disc ≤ 2 * (k : ℝ) + d := by
      rw [← Real.sqrt_sq h2kd_pos.le]; exact Real.sqrt_le_sqrt hsq_le
    dsimp only [θm]; linarith
  have hθm_gt_of_ne2 : r ≠ 2 → -(k : ℝ) < θm := by
    intro hrne
    refine lt_of_le_of_ne hθm_ge ?_
    intro heq
    have hθm_eq : θm = -(k : ℝ) := heq.symm
    have hθp_eq : θp = 1 := by
      have h1 : θp * (-(k : ℝ)) = -(k : ℝ) := hθm_eq ▸ hprod_roots
      have h2 : (θp - 1) * (k : ℝ) = 0 := by linarith
      have := (mul_eq_zero.mp h2).resolve_right hkR_ne
      linarith
    have hd_eq : d = 1 - (k : ℝ) := by linarith [hsum_roots]
    have ha1_eq_nat : arr.aVal k 1 + k = arr.cVal 2 + 1 := by
      have : (arr.aVal k 1 : ℝ) + (k : ℝ) = (arr.cVal 2 : ℝ) + 1 := by
        dsimp only [d] at hd_eq; linarith
      exact_mod_cast this
    have hc2_eq : arr.cVal 2 = k - 1 := by omega
    have hb1_le : arr.bVal 1 ≤ k - 1 := by omega
    have hmul_le : (r - 1) * (k - 1) ≤ k - 1 := by
      calc (r - 1) * (k - 1) = (r - 1) * arr.cVal 2 := by rw [hc2_eq]
        _ = arr.bVal 1 := hb1_eq.symm
        _ ≤ k - 1 := hb1_le
    have hk1_pos : 0 < k - 1 := by omega
    have hr1_le : r - 1 ≤ 1 := by nlinarith
    omega
  have hmp_pos : 0 < mp := by
    dsimp only [mp]; have : 0 < -θm := by linarith
    positivity
  have hmm_pos : 0 < mm := by dsimp only [mm]; positivity
  obtain ⟨hsumJ, h03_sq, h03J, hJ03, hA1A3, hA3A1, hA1sq, _, hJA1, hJJ⟩ :=
    antipodal_diam3_bose_mesner hDR hAnt hfib
  obtain ⟨F, Q0, hF_ne, hF_tr, hF_orth, hF_sum, hF0, hF_exp, hA_span, hQ0, hQ1, hQ2, hQ3⟩ :=
    antipodal_diam3_idempotents_of_bm hDR hkpos hr2 hv_eq hdiff_pos hsum_roots hprod_roots rfl
      rfl rfl hmp_pos hmm_pos hsumJ h03_sq h03J hJ03 hA1A3 hA3A1 hA1sq hJA1 hJJ
  exact ⟨F, Q0, hkpos, hθp_pos, hθm_neg, hprod_roots, hθp_lt_k, hθm_ge, hθm_gt_of_ne2,
    hmp_pos, hmm_pos, hF_ne, hF_tr, hF_orth, hF_sum, hF0, hF_exp, hA_span, hQ0, hQ1, hQ2, hQ3⟩

private lemma poly_natDegree_two_eval {q : Polynomial ℝ} (hq : q.natDegree = 2) :
    ∃ a b c : ℝ, a ≠ 0 ∧ ∀ x : ℝ, q.eval x = a * x ^ 2 + b * x + c := by
  refine ⟨q.coeff 2, q.coeff 1, q.coeff 0, ?_, fun x ↦ ?_⟩
  · intro h0
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hq0; simp [hq0] at hq)
    rw [Polynomial.leadingCoeff, hq] at hlc
    exact hlc h0
  · rw [Polynomial.eval_eq_sum_range, hq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring

private lemma no_quadratic_odd_to_odd {k r : ℕ} {θ₁ θ₂ m₁ m₂ : ℝ}
    (hk : (0 : ℝ) < (k : ℝ)) (hr : (2 : ℝ) ≤ (r : ℝ))
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hprod : θ₁ * θ₂ = -(k : ℝ))
    (hθ₁_lt : θ₁ < (k : ℝ)) (hθ₁_gt_negk : r ≠ 2 → -(k : ℝ) < θ₁)
    (q : Polynomial ℝ) (hq : q.natDegree = 2)
    (h0 : m₂ = q.eval m₁)
    (h1 : m₂ * (θ₂ / (k : ℝ)) = q.eval (m₁ * (θ₁ / (k : ℝ))))
    (h2 : m₂ * (-θ₂ / ((k : ℝ) * ((r : ℝ) - 1))) =
      q.eval (m₁ * (-θ₁ / ((k : ℝ) * ((r : ℝ) - 1)))))
    (h3 : m₂ * (-1 / ((r : ℝ) - 1)) = q.eval (m₁ * (-1 / ((r : ℝ) - 1)))) : False := by
  obtain ⟨a, b, c, ha, heval⟩ := poly_natDegree_two_eval hq
  rw [heval] at h0 h1 h2 h3
  set s : ℝ := (r : ℝ) - 1
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := hk.ne'
  have hm₁_ne : m₁ ≠ 0 := hm₁.ne'
  have hm₂_ne : m₂ ≠ 0 := hm₂.ne'
  set x₁ : ℝ := θ₁ / (k : ℝ)
  set y₁ : ℝ := θ₂ / (k : ℝ)
  have hx₁_lt : x₁ < 1 := (div_lt_one hk).mpr hθ₁_lt
  have hx₁_ne_y₁ : x₁ ≠ y₁ := by
    intro heq
    have hθeq : θ₁ = θ₂ := by
      have := congrArg (· * (k : ℝ)) heq
      dsimp only [x₁, y₁] at this; field_simp at this; exact this
    rw [hθeq] at hprod
    nlinarith [sq_nonneg θ₂]
  have hsum03 : a * m₁ ^ 2 * (1 + 1 / s) + c * (1 + s) = 0 := by
    have hcalc : m₂ + s * (m₂ * (-1 / s)) = 0 := by field_simp; ring
    have hrhs : (a * m₁ ^ 2 + b * m₁ + c) +
        s * (a * (m₁ * (-1 / s)) ^ 2 + b * (m₁ * (-1 / s)) + c) =
        a * m₁ ^ 2 * (1 + 1 / s) + c * (1 + s) := by field_simp; ring
    have hlin : m₂ + s * (m₂ * (-1 / s)) = (a * m₁ ^ 2 + b * m₁ + c) +
        s * (a * (m₁ * (-1 / s)) ^ 2 + b * (m₁ * (-1 / s)) + c) :=
      congrArg₂ (fun x y ↦ x + s * y) h0 h3
    linarith [hcalc, hrhs, hlin]
  have hsum12 : a * m₁ ^ 2 * x₁ ^ 2 * (1 + 1 / s) + c * (1 + s) = 0 := by
    have hcalc : m₂ * y₁ + s * (m₂ * (-θ₂ / ((k : ℝ) * s))) = 0 := by
      dsimp only [y₁]; field_simp; ring
    have hrhs : (a * (m₁ * x₁) ^ 2 + b * (m₁ * x₁) + c) +
        s * (a * (m₁ * (-θ₁ / ((k : ℝ) * s))) ^ 2 + b * (m₁ * (-θ₁ / ((k : ℝ) * s))) + c) =
        a * m₁ ^ 2 * x₁ ^ 2 * (1 + 1 / s) + c * (1 + s) := by
      dsimp only [x₁]; field_simp; ring
    have hlin : m₂ * y₁ + s * (m₂ * (-θ₂ / ((k : ℝ) * s))) =
        (a * (m₁ * x₁) ^ 2 + b * (m₁ * x₁) + c) +
        s * (a * (m₁ * (-θ₁ / ((k : ℝ) * s))) ^ 2 + b * (m₁ * (-θ₁ / ((k : ℝ) * s))) + c) :=
      congrArg₂ (fun x y ↦ x + s * y) h1 h2
    linarith [hcalc, hrhs, hlin]
  have hdiff : a * m₁ ^ 2 * (1 - x₁ ^ 2) * (1 + 1 / s) = 0 := by linarith
  have hpos1 : (0 : ℝ) < 1 + 1 / s := by positivity
  have hx₁_sq : 1 - x₁ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hdiff with h1a | h1b
    · rcases mul_eq_zero.mp h1a with h2a | h2b
      · exfalso
        rcases mul_eq_zero.mp h2a with h3a | h3b
        · exact ha h3a
        · exact (pow_ne_zero 2 hm₁_ne) h3b
      · exact h2b
    · exact (hpos1.ne' h1b).elim
  have hx₁_neg1 : x₁ = -1 := by
    have hfac : (1 - x₁) * (1 + x₁) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1a | h1b
    · linarith
    · linarith
  by_cases hr2 : r = 2
  · have hs1 : s = 1 := by dsimp only [s]; rw [hr2]; norm_num
    have h3' : m₂ * (-1) = a * (-m₁) ^ 2 + b * (-m₁) + c := by
      simpa [hs1] using h3
    have h1' : m₂ * y₁ = a * (-m₁) ^ 2 + b * (-m₁) + c := by
      have harg : m₁ * x₁ = -m₁ := by rw [hx₁_neg1]; ring
      change m₂ * y₁ = a * (m₁ * x₁) ^ 2 + b * (m₁ * x₁) + c at h1
      rw [harg] at h1
      exact h1
    have hy1 : y₁ = -1 := mul_left_cancel₀ hm₂_ne (h1'.trans h3'.symm)
    exact hx₁_ne_y₁ (hx₁_neg1.trans hy1.symm)
  · have hgt : -(k : ℝ) < θ₁ := hθ₁_gt_negk hr2
    have hθ₁_eq : θ₁ = -(k : ℝ) := by
      have := congrArg (· * (k : ℝ)) hx₁_neg1
      dsimp only [x₁] at this; field_simp at this; linarith
    linarith

private lemma quadratic_odd_to_even_forces_r_eq_two {k r : ℕ} {θ m : ℝ}
    (hk : (0 : ℝ) < (k : ℝ)) (hr : (2 : ℝ) ≤ (r : ℝ))
    (hm : 0 < m) (hθ_ne : θ ≠ 0) (hθ_lt : θ < (k : ℝ))
    (q : Polynomial ℝ) (hq : q.natDegree = 2)
    (h0 : (k : ℝ) = q.eval m)
    (h1 : (-1 : ℝ) = q.eval (m * (θ / (k : ℝ))))
    (h2 : (-1 : ℝ) = q.eval (m * (-θ / ((k : ℝ) * ((r : ℝ) - 1)))))
    (h3 : (k : ℝ) = q.eval (m * (-1 / ((r : ℝ) - 1)))) : r = 2 := by
  obtain ⟨a, b, c, ha, heval⟩ := poly_natDegree_two_eval hq
  rw [heval] at h0 h1 h2 h3
  set s : ℝ := (r : ℝ) - 1
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  set x₁ : ℝ := θ / (k : ℝ)
  have hx₁_ne : x₁ ≠ 0 := div_ne_zero hθ_ne hk.ne'
  have hx₁_lt : x₁ < 1 := (div_lt_one hk).mpr hθ_lt
  have hx₁_ne1 : 1 - x₁ ≠ 0 := by linarith
  have heq03 : (1 + 1 / s) * m * (a * m * (1 - 1 / s) + b) = 0 := by
    have : (1 + 1 / s) * m * (a * m * (1 - 1 / s) + b) =
        (a * m ^ 2 + b * m + c) - (a * (m * (-1 / s)) ^ 2 + b * (m * (-1 / s)) + c) := by
      field_simp; ring
    rw [this]; linarith
  have hpos_m : (0 : ℝ) < (1 + 1 / s) * m := by positivity
  have hb_eq : a * m * (1 - 1 / s) + b = 0 := (mul_eq_zero.mp heq03).resolve_left hpos_m.ne'
  have heq12 : (1 + 1 / s) * m * x₁ * (a * m * x₁ * (1 - 1 / s) + b) = 0 := by
    have : (1 + 1 / s) * m * x₁ * (a * m * x₁ * (1 - 1 / s) + b) =
        (a * (m * x₁) ^ 2 + b * (m * x₁) + c) -
        (a * (m * (-θ / ((k : ℝ) * s))) ^ 2 + b * (m * (-θ / ((k : ℝ) * s))) + c) := by
      dsimp only [x₁]; field_simp; ring
    rw [this]; linarith
  have hfac : (1 + 1 / s) * m * x₁ ≠ 0 := mul_ne_zero hpos_m.ne' hx₁_ne
  have hb_eq2 : a * m * x₁ * (1 - 1 / s) + b = 0 := (mul_eq_zero.mp heq12).resolve_left hfac
  have hprod0 : a * m * (1 - x₁) * (1 - 1 / s) = 0 := by linarith
  have hs1 : 1 - 1 / s = 0 := by
    rcases mul_eq_zero.mp hprod0 with h1a | h1b
    · exfalso
      rcases mul_eq_zero.mp h1a with h2a | h2b
      · rcases mul_eq_zero.mp h2a with h3a | h3b
        · exact ha h3a
        · exact hm.ne' h3b
      · exact hx₁_ne1 h2b
    · exact h1b
  have hs_eq1 : s = 1 := by
    have : 1 / s = 1 := by linarith
    field_simp at this; linarith
  have hr_real : (r : ℝ) = 2 := by dsimp only [s] at hs_eq1; linarith
  exact_mod_cast hr_real

private lemma taylor_dual_eigenmatrix_polys {k x₁ y₁ mp mm : ℝ}
    (hk : 0 < k) (hx₁_pos : 0 < x₁) (hx₁_lt1 : x₁ < 1) (hy₁_neg : y₁ < 0)
    (hmp : 0 < mp) (hmm : 0 < mm) (Q0 : Fin 4 → Fin 4 → ℝ)
    (hQ0 : Q0 0 0 = 1 ∧ Q0 1 0 = 1 ∧ Q0 2 0 = 1 ∧ Q0 3 0 = 1)
    (hQ1 : Q0 0 1 = mp ∧ Q0 1 1 = mp * x₁ ∧ Q0 2 1 = -(mp * x₁) ∧ Q0 3 1 = -mp)
    (hQ2 : Q0 0 2 = k ∧ Q0 1 2 = -1 ∧ Q0 2 2 = -1 ∧ Q0 3 2 = k)
    (hQ3 : Q0 0 3 = mm ∧ Q0 1 3 = mm * y₁ ∧ Q0 2 3 = -(mm * y₁) ∧ Q0 3 3 = -mm) :
    ∀ j : Fin 4, ∃ q : Polynomial ℝ, q.natDegree = j.val ∧
      ∀ i : Fin 4, Q0 i j = q.eval (Q0 i 1) := by
  have h1mx₁_pos : 0 < 1 - x₁ ^ 2 := by nlinarith
  have h1m : 1 - x₁ ^ 2 ≠ 0 := h1mx₁_pos.ne'
  have hden : x₁ ^ 2 - 1 ≠ 0 := by linarith
  have hx₁_ne : x₁ ≠ 0 := hx₁_pos.ne'
  have hne_xy : y₁ - x₁ ≠ 0 := by linarith
  have hmp_ne : mp ≠ 0 := hmp.ne'
  have hmm_ne : mm ≠ 0 := hmm.ne'
  intro j
  fin_cases j
  · refine ⟨Polynomial.C 1, Polynomial.natDegree_C 1, fun i ↦ ?_⟩
    fin_cases i <;> simp [hQ0.1, hQ0.2.1, hQ0.2.2.1, hQ0.2.2.2]
  · exact ⟨Polynomial.X, Polynomial.natDegree_X, fun _ ↦ by simp⟩
  · let a : ℝ := (k + 1) / (mp ^ 2 * (1 - x₁ ^ 2))
    let c : ℝ := k - a * mp ^ 2
    have ha_ne : a ≠ 0 := by dsimp only [a]; positivity
    refine ⟨Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C c, ?_, fun i ↦ ?_⟩
    · have hdeg1 : (Polynomial.C a * Polynomial.X ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr ha_ne)
          (pow_ne_zero 2 Polynomial.X_ne_zero), Polynomial.natDegree_C, Polynomial.natDegree_X_pow,
          zero_add]
      have hdeg2 : (Polynomial.C c).natDegree < (Polynomial.C a * Polynomial.X ^ 2).natDegree := by
        rw [Polynomial.natDegree_C, hdeg1]; decide
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2, hdeg1]
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      fin_cases i
      · change Q0 0 2 = a * Q0 0 1 ^ 2 + c
        rw [hQ2.1, hQ1.1]; dsimp only [c]; ring
      · change Q0 1 2 = a * Q0 1 1 ^ 2 + c
        rw [hQ2.2.1, hQ1.2.1]; dsimp only [c, a]; field_simp; ring
      · change Q0 2 2 = a * Q0 2 1 ^ 2 + c
        rw [hQ2.2.2.1, hQ1.2.2.1]; dsimp only [c, a]; field_simp; ring
      · change Q0 3 2 = a * Q0 3 1 ^ 2 + c
        rw [hQ2.2.2.2, hQ1.2.2.2]; dsimp only [c]; ring
  · let α : ℝ := mm * (y₁ - x₁) / (mp ^ 3 * x₁ * (x₁ ^ 2 - 1))
    let β : ℝ := mm / mp - α * mp ^ 2
    have hα_ne : α ≠ 0 := div_ne_zero (mul_ne_zero hmm_ne hne_xy)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hmp_ne) hx₁_ne) hden)
    refine ⟨Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X, ?_, fun i ↦ ?_⟩
    · have hdeg1 : (Polynomial.C α * Polynomial.X ^ 3).natDegree = 3 := by
        rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hα_ne)
          (pow_ne_zero 3 Polynomial.X_ne_zero), Polynomial.natDegree_C, Polynomial.natDegree_X_pow,
          zero_add]
      have hdeg2 : (Polynomial.C β * Polynomial.X).natDegree <
          (Polynomial.C α * Polynomial.X ^ 3).natDegree := by
        rw [hdeg1]
        calc (Polynomial.C β * Polynomial.X).natDegree
            ≤ (Polynomial.C β).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
          _ = 1 := by simp
          _ < 3 := by decide
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2, hdeg1]
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      fin_cases i
      · change Q0 0 3 = α * Q0 0 1 ^ 3 + β * Q0 0 1
        rw [hQ3.1, hQ1.1]; dsimp only [β]; field_simp; ring
      · change Q0 1 3 = α * Q0 1 1 ^ 3 + β * Q0 1 1
        rw [hQ3.2.1, hQ1.2.1]; dsimp only [β, α]; field_simp; ring
      · change Q0 2 3 = α * Q0 2 1 ^ 3 + β * Q0 2 1
        rw [hQ3.2.2.1, hQ1.2.2.1]; dsimp only [β, α]; field_simp; ring
      · change Q0 3 3 = α * Q0 3 1 ^ 3 + β * Q0 3 1
        rw [hQ3.2.2.2, hQ1.2.2.2]; dsimp only [β]; field_simp; ring

/-- **Brouwer–Cohen–Neumaier Proposition 8.2.3**: an antipodal distance-regular graph `G` of
diameter `3` with valency `k` and intersection array `arr` is $Q$-polynomial (in the genuine
Bose–Mesner / dual-eigenmatrix sense `SimpleGraph.IsQPolynomial G 3`) if and only if it has a
Taylor intersection array `(k, μ, 1; 1, μ, k)` (equivalently `b_1 = c_2`, i.e., antipodal fiber
size `r = 2`). -/
theorem isQPolynomial_iff_taylor_array [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular k 3 arr) (hAnt : G.IsAntipodal) :
    G.IsQPolynomial 3 ↔
      arr.bVal 0 = k ∧ arr.bVal 2 = 1 ∧ arr.cVal 1 = 1 ∧ arr.cVal 3 = k ∧
        arr.bVal 1 = arr.cVal 2 := by
  classical
  obtain ⟨hb0, hc1, hb2, hc3, _⟩ := hDR.antipodal_diam3_params hAnt
  obtain ⟨r, hr2, _, hfib, hcardV, hb1_eq⟩ := antipodal_diam3_fiber_const hDR hAnt
  obtain ⟨F, Q0, hkpos, hθp_pos, hθm_neg, hprod_roots, hθp_lt_k, _, hθm_gt_of_ne2,
    hmp_pos, hmm_pos, hF_ne, hF_tr, hF_orth, hF_sum, hF0, hF_exp, hA_span,
    ⟨hQ00, hQ10, hQ20, hQ30⟩,
    ⟨hQ01, hQ11, hQ21, hQ31⟩,
    ⟨hQ02, hQ12, hQ22, hQ32⟩,
    ⟨hQ03, hQ13, hQ23, hQ33⟩⟩ :=
    antipodal_diam3_four_idempotents hDR hAnt hr2 hfib hcardV
  set d : ℝ := (arr.aVal k 1 : ℝ) - (arr.cVal 2 : ℝ)
  set disc : ℝ := d ^ 2 + 4 * (k : ℝ)
  set θp : ℝ := (d + Real.sqrt disc) / 2
  set θm : ℝ := (d - Real.sqrt disc) / 2
  set v : ℝ := (Fintype.card V : ℝ)
  set mp : ℝ := ((r : ℝ) - 1) * ((k : ℝ) + 1) * (-θm) / (θp - θm)
  set mm : ℝ := ((r : ℝ) - 1) * ((k : ℝ) + 1) * θp / (θp - θm)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hkR_ne : (k : ℝ) ≠ 0 := hkR_pos.ne'
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hv_pos : (0 : ℝ) < v := by
    have : v = (r : ℝ) * ((k : ℝ) + 1) := by dsimp only [v]; exact_mod_cast hcardV
    rw [this]; positivity
  have hv_ne : v ≠ 0 := hv_pos.ne'
  constructor
  · rintro ⟨_, _, E, Q, hE_ne, _, hE_orth, _, hE0, hE_exp, hQpoly⟩
    choose cA hcA using hA_span
    have hE_span : ∀ j : Fin 4, ∃ c : Fin 4 → ℝ, E j = ∑ a, c a • F a := by
      intro j
      refine ⟨fun a ↦ v⁻¹ * ∑ i : Fin 4, Q i j * cA i a, ?_⟩
      have h1 : E j = v⁻¹ • ∑ i : Fin 4, Q i j • G.distMatrix i.val := by
        rw [← hE_exp j, smul_smul, inv_mul_cancel₀ hv_ne, one_smul]
      rw [h1]
      simp_rw [hcA, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
    obtain ⟨σ, hσ⟩ := unique_four_orth_idempotents hF_ne hF_orth hE_ne hE_orth hE_span
    have hQ_eq : ∀ i j : Fin 4, Q i j = Q0 i (σ j) := by
      intro i j
      have hsum : ∑ l : Fin 4, (Q l j - Q0 l (σ j)) • G.distMatrix l.val = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← hE_exp j, ← hF_exp (σ j), hσ j, sub_self]
      have hall := (hDR.connected.distMatrix_linear_eq_zero_iff hDR.diam_eq _).mp hsum
      linarith [hall i]
    have hσ0 : σ 0 = 0 := by
      by_contra hne
      have h0 : E 0 * F 0 = 0 := by
        rw [hσ 0, hF_orth (σ 0) 0, ite_eq_right hne]
      have hsq : E 0 * F 0 = F 0 := by
        have hEq : E 0 = F 0 := hE0.trans hF0.symm
        rw [hEq, hF_orth 0 0, ite_eq_left rfl]
      exact hF_ne 0 (hsq.symm.trans h0)
    have hσ1_ne0 : σ 1 ≠ 0 := fun h ↦ by
      have := σ.injective (h.trans hσ0.symm); exact absurd this (by decide)
    have hσ2_ne0 : σ 2 ≠ 0 := fun h ↦ by
      have := σ.injective (h.trans hσ0.symm); exact absurd this (by decide)
    have hσ1_ne2 : σ 1 ≠ 2 := by
      intro h12
      let j1 : Fin 4 := σ.symm 1
      obtain ⟨q, _, hq⟩ := hQpoly (by decide) j1
      have h0 : Q0 0 1 = q.eval (k : ℝ) := by
        have hq0 : Q 0 j1 = q.eval (Q 0 1) := hq 0
        rw [hQ_eq 0 j1, hQ_eq 0 1, Equiv.apply_symm_apply, h12, hQ02] at hq0
        exact hq0
      have h3 : Q0 3 1 = q.eval (k : ℝ) := by
        have hq3 : Q 3 j1 = q.eval (Q 3 1) := hq 3
        rw [hQ_eq 3 j1, hQ_eq 3 1, Equiv.apply_symm_apply, h12, hQ32] at hq3
        exact hq3
      have hmp_eq : mp = mp * (-1 / ((r : ℝ) - 1)) :=
        hQ01.symm.trans (h0.trans (h3.symm.trans hQ31))
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hneg : mp * (-1 / ((r : ℝ) - 1)) < 0 := by
        have : -1 / ((r : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hr1_pos
        nlinarith
      linarith
    have hσ1_cases : σ 1 = 1 ∨ σ 1 = 3 := by
      match h : σ 1 with
      | ⟨0, _⟩ => exact (hσ1_ne0 h).elim
      | ⟨1, _⟩ => exact Or.inl rfl
      | ⟨2, _⟩ => exact (hσ1_ne2 h).elim
      | ⟨3, _⟩ => exact Or.inr rfl
    obtain ⟨q2, hq2_deg, hq2_eval⟩ := hQpoly (by decide) 2
    have hq2_at : ∀ i : Fin 4, Q0 i (σ 2) = q2.eval (Q0 i (σ 1)) := fun i ↦ by
      simpa [hQ_eq] using hq2_eval i
    have hr_eq2 : r = 2 := by
      rcases hσ1_cases with hσ1 | hσ1
      · have hσ2_ne1 : σ 2 ≠ 1 := fun h ↦ by
          have := σ.injective (h.trans hσ1.symm); exact absurd this (by decide)
        have hσ2_cases : σ 2 = 2 ∨ σ 2 = 3 := by
          match h : σ 2 with
          | ⟨0, _⟩ => exact (hσ2_ne0 h).elim
          | ⟨1, _⟩ => exact (hσ2_ne1 h).elim
          | ⟨2, _⟩ => exact Or.inl rfl
          | ⟨3, _⟩ => exact Or.inr rfl
        rcases hσ2_cases with hσ2 | hσ2
        · refine quadratic_odd_to_even_forces_r_eq_two hkR_pos hrR hmp_pos hθp_pos.ne' hθp_lt_k q2
            hq2_deg ?_ ?_ ?_ ?_
          · simpa [hσ1, hσ2, hQ02, hQ01] using hq2_at 0
          · simpa [hσ1, hσ2, hQ12, hQ11] using hq2_at 1
          · simpa [hσ1, hσ2, hQ22, hQ21] using hq2_at 2
          · simpa [hσ1, hσ2, hQ32, hQ31] using hq2_at 3
        · exfalso
          exact no_quadratic_odd_to_odd hkR_pos hrR hmp_pos hmm_pos hprod_roots
            hθp_lt_k (fun _ ↦ by linarith) q2 hq2_deg
            (by simpa [hσ1, hσ2, hQ03, hQ01] using hq2_at 0)
            (by simpa [hσ1, hσ2, hQ13, hQ11] using hq2_at 1)
            (by simpa [hσ1, hσ2, hQ23, hQ21] using hq2_at 2)
            (by simpa [hσ1, hσ2, hQ33, hQ31] using hq2_at 3)
      · have hσ2_ne3 : σ 2 ≠ 3 := fun h ↦ by
          have := σ.injective (h.trans hσ1.symm); exact absurd this (by decide)
        have hσ2_cases : σ 2 = 1 ∨ σ 2 = 2 := by
          match h : σ 2 with
          | ⟨0, _⟩ => exact (hσ2_ne0 h).elim
          | ⟨1, _⟩ => exact Or.inl rfl
          | ⟨2, _⟩ => exact Or.inr rfl
          | ⟨3, _⟩ => exact (hσ2_ne3 h).elim
        rcases hσ2_cases with hσ2 | hσ2
        · exfalso
          exact no_quadratic_odd_to_odd (θ₁ := θm) (θ₂ := θp) hkR_pos hrR hmm_pos hmp_pos
            (by rw [mul_comm]; exact hprod_roots) (by linarith) hθm_gt_of_ne2 q2 hq2_deg
            (by simpa [hσ1, hσ2, hQ01, hQ03] using hq2_at 0)
            (by simpa [hσ1, hσ2, hQ11, hQ13] using hq2_at 1)
            (by simpa [hσ1, hσ2, hQ21, hQ23] using hq2_at 2)
            (by simpa [hσ1, hσ2, hQ31, hQ33] using hq2_at 3)
        · refine quadratic_odd_to_even_forces_r_eq_two hkR_pos hrR hmm_pos hθm_neg.ne (by linarith)
            q2 hq2_deg ?_ ?_ ?_ ?_
          · simpa [hσ1, hσ2, hQ02, hQ03] using hq2_at 0
          · simpa [hσ1, hσ2, hQ12, hQ13] using hq2_at 1
          · simpa [hσ1, hσ2, hQ22, hQ23] using hq2_at 2
          · simpa [hσ1, hσ2, hQ32, hQ33] using hq2_at 3
    refine ⟨hb0, hb2, hc1, hc3, ?_⟩
    rw [hb1_eq, hr_eq2]; simp
  · rintro ⟨_, _, _, _, hb1c2⟩
    have hc2_pos : 0 < arr.cVal 2 := cVal_two_pos_of_isDistanceRegular hDR
    have hr_eq2 : r = 2 := by
      have : (r - 1) * arr.cVal 2 = 1 * arr.cVal 2 := by rw [← hb1_eq, one_mul, hb1c2]
      have h1 : r - 1 = 1 := Nat.eq_of_mul_eq_mul_right hc2_pos this
      omega
    have hr1_eq1 : (r : ℝ) - 1 = 1 := by rw [hr_eq2]; norm_num
    refine ⟨hDR.connected, hDR.diam_eq, F, Q0, hF_ne, hF_tr, hF_orth,
      hF_sum.trans (distMatrix_zero G).symm, hF0, hF_exp,
      fun _ ↦ taylor_dual_eigenmatrix_polys hkR_pos (div_pos hθp_pos hkR_pos)
        ((div_lt_one hkR_pos).mpr hθp_lt_k) (div_neg_of_neg_of_pos hθm_neg hkR_pos) hmp_pos hmm_pos
        Q0 ⟨hQ00, hQ10, hQ20, hQ30⟩
        ⟨hQ01, hQ11, by rw [hQ21, hr1_eq1]; ring, by rw [hQ31, hr1_eq1]; ring⟩
        ⟨hQ02, hQ12, hQ22, hQ32⟩
        ⟨hQ03, hQ13, by rw [hQ23, hr1_eq1]; ring, by rw [hQ33, hr1_eq1]; ring⟩⟩

/-- Positive `[Nontrivial]` $Q$-polynomial witness: the $3$-cube $Q_3$ is $Q$-polynomial of
diameter `3`. -/
theorem isQPolynomial_cubeThreeGraph : cubeThreeGraph.IsQPolynomial 3 := by
  rw [isQPolynomial_iff_taylor_array isDistanceRegular_cubeThreeGraph
    isTaylorGraph_cubeThreeGraph.isAntipodal]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Negative `[Nontrivial]` witness: `⊥ : SimpleGraph (Fin 3)` is not $Q$-polynomial (not
connected). -/
theorem not_isQPolynomial_bot_fin_three (ρ : ℕ) : ¬ (⊥ : SimpleGraph (Fin 3)).IsQPolynomial ρ :=
  fun h ↦ not_connected_bot h.1

end QPolynomial

end SimpleGraph
