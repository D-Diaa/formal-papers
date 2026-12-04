module

public import PaperLib.Combinatorics.SimpleGraph.KreinTriple
public import PaperLib.Combinatorics.SimpleGraph.Pseudoquotient

import PaperLib.LinearAlgebra.LeonardPair.TridiagonalRelations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Leonard's Four-Term Recurrence for $Q$-Polynomial Distance-Regular Graphs

This module proves Leonard's four-term recurrence theorem
(`IsQSequence.exists_leonard_param_of_isDistanceRegular`) under standard Lean axioms by
constructing the Terwilliger/Bose–Mesner Leonard pair on `Fin (d + 1) → ℝ`:
1. Strict positivity of forward intersection numbers `b_r > 0` for `r < d`
   (`IsDistanceRegular.bVal_pos_of_lt_diam`).
2. Recovery of the first eigenmatrix `P` from Bose–Mesner idempotents and `Q`
   (`IsBoseMesnerBasis.exists_of_idemp`).
3. Krein tridiagonality for the $Q$-polynomial generator `E_1`: `q^l_{1,j} = 0` when
   `|j - l| > 1` and `q^l_{1,j} ≠ 0` when `|j - l| = 1`.
4. Construction of the dual Leonard bases (the distance-matrix basis and the primitive-idempotent
   basis) and invocation of `FormsLeonardPair.exists_isTridiagonalRelationPair` together with
   `IsTridiagonalRelationPair.ratio_dual_basisDiag_eq`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

section IntersectionPositivity

/-- For any finite distance-regular graph `G` of diameter `ρ`, every forward intersection number
`arr.bVal r` with `r < ρ` is strictly positive. -/
theorem IsDistanceRegular.bVal_pos_of_lt_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) {r : ℕ}
    (hr : r < ρ) : 0 < arr.bVal r := by
  obtain ⟨u, v, huv⟩ :=
    hG.connected.exists_dist_eq_of_le_diam (l := r + 1) (by rw [hG.diam_eq]; omega)
  obtain ⟨p, hp⟩ := (hG.connected u v).exists_walk_length_eq_dist
  have hplen : p.length = r + 1 := hp.trans huv
  let w := p.getVert r
  have hdist_w : G.dist u w = r := by
    have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take r)
    rw [Walk.take_length, hplen, Nat.min_eq_left (by omega)] at hsub
    exact hsub.symm
  have hadj : G.Adj w v := by
    have h1 := p.adj_getVert_succ (i := r) (by omega)
    have hlast : p.getVert (r + 1) = v := by rw [← hplen]; exact p.getVert_length
    rwa [hlast] at h1
  have hmem : v ∈ G.neighborSet w ∩ G.distSphere u (r + 1) :=
    ⟨hadj, hG.connected.mem_distSphere_iff.mpr huv⟩
  have hpos : 0 < G.neighborSphereCount u w (r + 1) :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hmem⟩
  rwa [hG.bVal_spec hdist_w] at hpos

end IntersectionPositivity

section BoseMesnerRecovery

/-- Any family of nonzero symmetric pairwise orthogonal idempotents `E` summing to `A_0 = I` with
`E 0 = |V|⁻¹ • J` and spanning the distance matrices via `|V| • E j = ∑ i, Q i j • A_i` induces
a unique first eigenmatrix `P` forming a `SimpleGraph.IsBoseMesnerBasis`. -/
theorem IsBoseMesnerBasis.exists_of_idemp {V : Type*} [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    (hconn : G.Connected) (hdiam : G.diam = ρ)
    (E : Fin (ρ + 1) → Matrix V V ℝ) (Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ)
    (hne : ∀ j, E j ≠ 0) (htr : ∀ j, (E j).transpose = E j)
    (horth : ∀ j k, E j * E k = if j = k then E j else 0)
    (hsum : ∑ j, E j = G.distMatrix 0)
    (hE0 : E ⟨0, Nat.zero_lt_succ ρ⟩ = ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ 1))
    (hExp : ∀ j, (Fintype.card V : ℝ) • E j = ∑ i : Fin (ρ + 1), Q i j • G.distMatrix i.val) :
    ∃ P : Fin (ρ + 1) → Fin (ρ + 1) → ℝ, G.IsBoseMesnerBasis ρ E P Q := by
  have _ : Nonempty V := hconn.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hQ_inj : Function.Injective (Matrix.mulVecLin (Matrix.of Q)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsumE : (∑ j : Fin (ρ + 1), v j • E j) = 0 := by
      have hsc : (Fintype.card V : ℝ) • (∑ j : Fin (ρ + 1), v j • E j) = 0 := by
        calc (Fintype.card V : ℝ) • (∑ j : Fin (ρ + 1), v j • E j)
            = ∑ j : Fin (ρ + 1), v j • ((Fintype.card V : ℝ) • E j) := by
              simp only [Finset.smul_sum, smul_comm (Fintype.card V : ℝ)]
          _ = ∑ j : Fin (ρ + 1), v j • ∑ i : Fin (ρ + 1), Q i j • G.distMatrix i.val :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hExp j]
          _ = ∑ i : Fin (ρ + 1), (∑ j : Fin (ρ + 1), Q i j * v j) • G.distMatrix i.val := by
              simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_smul]
              exact congrArg (· • G.distMatrix i.val) (Finset.sum_congr rfl fun _ _ ↦ by ring)
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
              have hi := congrFun hv i
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
                Pi.zero_apply] at hi
              rw [hi, zero_smul]
      exact (smul_eq_zero.mp hsc).resolve_left hcard_ne
    ext k
    have hmul : (∑ j : Fin (ρ + 1), v j • E j) * E k = 0 := by rw [hsumE, Matrix.zero_mul]
    rw [Finset.sum_mul, Finset.sum_eq_single k] at hmul
    · rw [Matrix.smul_mul, horth k k, ite_eq_left rfl] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right (hne k)
    · intro j _ hjk; rw [Matrix.smul_mul, horth j k, ite_eq_right hjk, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  have hQ_surj := LinearMap.injective_iff_surjective.mp hQ_inj
  let v : Fin (ρ + 1) → Fin (ρ + 1) → ℝ := fun j ↦ (hQ_surj (Pi.single j (1 : ℝ))).choose
  have hv : ∀ j r : Fin (ρ + 1), (∑ i : Fin (ρ + 1), Q r i * v j i) = if r = j then 1 else 0 :=
    fun j r ↦ by
      have hr := congrFun (hQ_surj (Pi.single j (1 : ℝ))).choose_spec r
      simpa [v, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hr
  let P : Fin (ρ + 1) → Fin (ρ + 1) → ℝ := fun i j ↦ (Fintype.card V : ℝ) * v j i
  refine ⟨P, hconn, hdiam, hne, htr, horth, hsum, hE0, fun j ↦ ?_, hExp⟩
  calc G.distMatrix j.val
      = ∑ r : Fin (ρ + 1), (if r = j then (1 : ℝ) else 0) • G.distMatrix r.val := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hrj; simp [hrj]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
    _ = ∑ r : Fin (ρ + 1), (∑ i : Fin (ρ + 1), Q r i * v j i) • G.distMatrix r.val := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [hv j r]
    _ = ∑ i : Fin (ρ + 1), v j i • ∑ r : Fin (ρ + 1), Q r i • G.distMatrix r.val := by
        simp_rw [Finset.sum_smul, mul_comm (Q _ _) (v j _), mul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.smul_sum).symm
    _ = ∑ i : Fin (ρ + 1), P i j • E i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hExp i, smul_smul, mul_comm (v j i)]

end BoseMesnerRecovery

section KreinTridiagonality

private lemma qPoly_span_deg {ρ : ℕ} (q : Fin (ρ + 1) → Polynomial ℝ)
    (hq_deg : ∀ j, (q j).natDegree = j.val) (hq0 : q ⟨0, Nat.zero_lt_succ ρ⟩ ≠ 0) :
    ∀ (n : ℕ) (hn : n ≤ ρ) (f : Polynomial ℝ), f.natDegree ≤ n →
      ∃ c : Fin (ρ + 1) → ℝ,
        f = ∑ j : Fin (ρ + 1), Polynomial.C (c j) * q j ∧
        (∀ j : Fin (ρ + 1), n < j.val → c j = 0) ∧
        (f.natDegree = n → c ⟨n, Nat.lt_succ_of_le hn⟩ *
          (q ⟨n, Nat.lt_succ_of_le hn⟩).leadingCoeff = f.leadingCoeff) := by
  intro n
  induction n with
  | zero =>
    intro hn f hf
    let j0 : Fin (ρ + 1) := ⟨0, Nat.lt_succ_of_le hn⟩
    have hlc0 : (q j0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hq0_eq : q j0 = Polynomial.C ((q j0).leadingCoeff) := by
      have := Polynomial.eq_C_of_natDegree_le_zero (hq_deg j0).le
      rwa [Polynomial.leadingCoeff, hq_deg j0]
    have hf_eq : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hf
    let α : ℝ := f.coeff 0 / (q j0).leadingCoeff
    refine ⟨fun j ↦ if j = j0 then α else 0, ?_, ?_, ?_⟩
    · rw [Finset.sum_eq_single j0]
      · simp only [↓reduceIte]; conv_rhs => rw [hq0_eq, ← Polynomial.C_mul]
        dsimp only [α]; rw [div_mul_cancel₀ _ hlc0, ← hf_eq]
      · intro j _ hj; simp [hj]
      · intro hm; exact (hm (Finset.mem_univ j0)).elim
    · intro j hj
      have hne : j ≠ j0 := fun h ↦ by subst h; simp [j0] at hj
      simp [hne]
    · intro hdeg
      change (if (⟨0, Nat.lt_succ_of_le hn⟩ : Fin (ρ + 1)) = j0 then α else 0) *
          (q j0).leadingCoeff = f.leadingCoeff
      rw [ite_eq_left rfl]
      simp only [α, Polynomial.leadingCoeff, hdeg]
      exact div_mul_cancel₀ _ hlc0
  | succ n ih =>
    intro hn f hf
    let n1 : Fin (ρ + 1) := ⟨n + 1, Nat.lt_succ_of_le hn⟩
    have hq_ne : q n1 ≠ 0 := by
      intro h0
      have hdeg := hq_deg n1
      rw [h0, Polynomial.natDegree_zero] at hdeg
      exact Nat.succ_ne_zero n hdeg.symm
    have hq_lc : (q n1).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    let α : ℝ := f.coeff (n + 1) / (q n1).leadingCoeff
    let g : Polynomial ℝ := f - Polynomial.C α * q n1
    have hg_deg : g.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hm1 : m = n + 1
      · subst hm1
        have hqc : (q n1).coeff (n + 1) = (q n1).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hq_deg n1]
        rw [hqc]; dsimp only [α]; rw [div_mul_cancel₀ _ hq_lc, sub_self]
      · have hfm : f.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hqm : (q n1).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq_deg n1]; dsimp only [n1]; omega)
        rw [hfm, hqm, mul_zero, sub_zero]
    obtain ⟨c', hg_eq, hc'_supp, _⟩ := ih (Nat.le_of_succ_le hn) g hg_deg
    have hc'_n1 : c' n1 = 0 := hc'_supp n1 (by dsimp only [n1]; omega)
    refine ⟨fun j ↦ if j = n1 then α else c' j, ?_, ?_, ?_⟩
    · have hsum : (∑ j : Fin (ρ + 1), Polynomial.C (if j = n1 then α else c' j) * q j) =
          Polynomial.C α * q n1 + ∑ j : Fin (ρ + 1), Polynomial.C (c' j) * q j := by
        have hdiff : ∀ j : Fin (ρ + 1),
            Polynomial.C (if j = n1 then α else c' j) * q j =
              (if j = n1 then Polynomial.C α * q n1 else 0) + Polynomial.C (c' j) * q j :=
          fun j ↦ by
            by_cases hj : j = n1
            · subst hj; simp [hc'_n1]
            · simp [hj]
        simp_rw [hdiff, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      rw [hsum, ← hg_eq]
      dsimp only [g]
      abel
    · intro j hj
      have hne : j ≠ n1 := fun h ↦ by subst h; simp [n1] at hj
      dsimp only
      rw [ite_eq_right hne]
      exact hc'_supp j (by omega)
    · intro hdeg
      change (if (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (ρ + 1)) = n1 then α else c' n1) *
          (q n1).leadingCoeff = f.leadingCoeff
      rw [ite_eq_left rfl]
      simp only [α, Polynomial.leadingCoeff, hdeg]
      exact div_mul_cancel₀ _ hq_lc

private lemma qPoly_krein_upper {V : Type*} [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hDR : G.IsDistanceRegular k ρ arr)
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis ρ E P Q) (hρ : 0 < ρ)
    (hpoly : ∀ j : Fin (ρ + 1), ∃ q : Polynomial ℝ, q.natDegree = j.val ∧
      ∀ i : Fin (ρ + 1), Q i j = q.eval (Q i ⟨1, Nat.succ_lt_succ hρ⟩))
    (j : Fin (ρ + 1)) (hj : j.val + 1 ≤ ρ) :
    (∀ l : Fin (ρ + 1), j.val + 1 < l.val →
      G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ j l = 0) ∧
    G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ j ⟨j.val + 1, Nat.lt_succ_of_le hj⟩ ≠ 0 := by
  have _ : Nonempty V := hBM.connected.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  let q : Fin (ρ + 1) → Polynomial ℝ := fun r ↦ (hpoly r).choose
  have hq_deg : ∀ r, (q r).natDegree = r.val := fun r ↦ (hpoly r).choose_spec.1
  have hq_eval : ∀ r i, Q i r = (q r).eval (Q i ⟨1, Nat.succ_lt_succ hρ⟩) :=
    fun r i ↦ (hpoly r).choose_spec.2 i
  have hq0_ne : q ⟨0, Nat.zero_lt_succ ρ⟩ ≠ 0 := by
    intro h0
    have hpos := hBM.Q_zero_row_pos ⟨0, Nat.zero_lt_succ ρ⟩
    rw [hq_eval ⟨0, Nat.zero_lt_succ ρ⟩ ⟨0, Nat.zero_lt_succ ρ⟩, h0, Polynomial.eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hqj_ne : q j ≠ 0 := by
    by_cases hj0 : j.val = 0
    · obtain rfl : j = ⟨0, Nat.zero_lt_succ ρ⟩ := Fin.ext hj0
      exact hq0_ne
    · intro h0
      have hdeg := hq_deg j
      rw [h0, Polynomial.natDegree_zero] at hdeg
      exact hj0 hdeg.symm
  let f : Polynomial ℝ := Polynomial.X * q j
  have hf_deg : f.natDegree = j.val + 1 := by
    simpa [f, hq_deg j] using Polynomial.natDegree_X_mul hqj_ne
  obtain ⟨c, hf_eq, hc_supp, hc_top⟩ :=
    qPoly_span_deg q hq_deg hq0_ne (j.val + 1) hj f hf_deg.le
  have hkrein_eq : ∀ l : Fin (ρ + 1),
      G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ j l = c l := by
    intro l
    rw [hBM.kreinParam_eq_sum_Q_mul_P hDR ⟨1, Nat.succ_lt_succ hρ⟩ j l]
    have hprod : ∀ r : Fin (ρ + 1),
        Q r ⟨1, Nat.succ_lt_succ hρ⟩ * Q r j = ∑ h : Fin (ρ + 1), c h * Q r h := fun r ↦ by
      have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval (Q r ⟨1, Nat.succ_lt_succ hρ⟩)) hf_eq
      dsimp only [f] at hev
      rw [Polynomial.eval_mul, Polynomial.eval_X, ← hq_eval j r,
        ← Polynomial.coe_evalRingHom, map_sum] at hev
      simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        ← hq_eval _ r] at hev
      exact hev
    calc (Fintype.card V : ℝ)⁻¹ * ∑ r : Fin (ρ + 1), Q r ⟨1, Nat.succ_lt_succ hρ⟩ * Q r j * P l r
        = (Fintype.card V : ℝ)⁻¹ *
            ∑ r : Fin (ρ + 1), (∑ h : Fin (ρ + 1), c h * Q r h) * P l r := by
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [hprod r]
      _ = (Fintype.card V : ℝ)⁻¹ *
            ∑ h : Fin (ρ + 1), c h * ∑ r : Fin (ρ + 1), P l r * Q r h := by
          congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (Fintype.card V : ℝ)⁻¹ * (c l * (Fintype.card V : ℝ)) := by
          congr 1
          rw [Finset.sum_eq_single l]
          · rw [hBM.P_mul_Q l l, ite_eq_left rfl]
          · intro h _ hhl; rw [hBM.P_mul_Q l h, ite_eq_right hhl.symm, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ l)).elim
      _ = c l := by field_simp [hcard_ne]
  refine ⟨fun l hl ↦ (hkrein_eq l).trans (hc_supp l hl), ?_⟩
  rw [hkrein_eq ⟨j.val + 1, Nat.lt_succ_of_le hj⟩]
  have hmul_ne : c ⟨j.val + 1, Nat.lt_succ_of_le hj⟩ *
      (q ⟨j.val + 1, Nat.lt_succ_of_le hj⟩).leadingCoeff ≠ 0 := by
    rw [hc_top hf_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero Polynomial.X_ne_zero hqj_ne)
  exact left_ne_zero_of_mul hmul_ne

/-- Vanishing of off-tridiagonal $Q$-polynomial Krein parameters `q^l_{1, j} = 0` whenever
`1 < |j - l|`. -/
theorem IsDistanceRegular.kreinParam_one_eq_zero_of_dist_gt_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k ρ : ℕ} {arr : IntersectionArray ρ}
    (hDR : G.IsDistanceRegular k ρ arr) {E : Fin (ρ + 1) → Matrix V V ℝ}
    {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ} (hBM : G.IsBoseMesnerBasis ρ E P Q) (hρ : 0 < ρ)
    (hpoly : ∀ j : Fin (ρ + 1), ∃ q : Polynomial ℝ, q.natDegree = j.val ∧
      ∀ i : Fin (ρ + 1), Q i j = q.eval (Q i ⟨1, Nat.succ_lt_succ hρ⟩))
    {j l : Fin (ρ + 1)} (hjl : 1 < |(j : ℤ) - (l : ℤ)|) :
    G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ j l = 0 := by
  have hsplit : j.val + 1 < l.val ∨ l.val + 1 < j.val := by
    rcases lt_abs.mp hjl with h | h <;> omega
  rcases hsplit with hlt | hgt
  · have hj : j.val + 1 ≤ ρ := by have := l.isLt; omega
    exact (qPoly_krein_upper hDR hBM hρ hpoly j hj).1 l hlt
  · have hl : l.val + 1 ≤ ρ := by have := j.isLt; omega
    have h0 : G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ l j = 0 :=
      (qPoly_krein_upper hDR hBM hρ hpoly l hl).1 j hgt
    have hql : Q ⟨0, Nat.zero_lt_succ ρ⟩ l ≠ 0 := (hBM.Q_zero_row_pos l).ne'
    have hqj : Q ⟨0, Nat.zero_lt_succ ρ⟩ j ≠ 0 := (hBM.Q_zero_row_pos j).ne'
    have hrel : Q ⟨0, Nat.zero_lt_succ ρ⟩ l * G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ j l =
        Q ⟨0, Nat.zero_lt_succ ρ⟩ j * G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ l j := by
      simp only [kreinParam_def]
      calc Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
            ((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
              ∑ u : V, ∑ v : V, E ⟨1, Nat.succ_lt_succ hρ⟩ u v * E j u v * E l u v)
          = (Fintype.card V : ℝ) *
              ∑ u : V, ∑ v : V, E ⟨1, Nat.succ_lt_succ hρ⟩ u v * E j u v * E l u v := by
            field_simp [hql]
        _ = (Fintype.card V : ℝ) *
              ∑ u : V, ∑ v : V, E ⟨1, Nat.succ_lt_succ hρ⟩ u v * E l u v * E j u v := by
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = Q ⟨0, Nat.zero_lt_succ ρ⟩ j *
            ((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ j *
              ∑ u : V, ∑ v : V, E ⟨1, Nat.succ_lt_succ hρ⟩ u v * E l u v * E j u v) := by
            field_simp [hqj]
    rw [h0, mul_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left hql

/-- Nonvanishing of sub- and super-diagonal $Q$-polynomial Krein parameters `q^l_{1, j} ≠ 0`
whenever `|j - l| = 1`. -/
theorem IsDistanceRegular.kreinParam_one_ne_zero_of_dist_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k ρ : ℕ} {arr : IntersectionArray ρ}
    (hDR : G.IsDistanceRegular k ρ arr) {E : Fin (ρ + 1) → Matrix V V ℝ}
    {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ} (hBM : G.IsBoseMesnerBasis ρ E P Q) (hρ : 0 < ρ)
    (hpoly : ∀ j : Fin (ρ + 1), ∃ q : Polynomial ℝ, q.natDegree = j.val ∧
      ∀ i : Fin (ρ + 1), Q i j = q.eval (Q i ⟨1, Nat.succ_lt_succ hρ⟩))
    {j l : Fin (ρ + 1)} (hjl : |(j : ℤ) - (l : ℤ)| = 1) :
    G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ j l ≠ 0 := by
  have hsplit : j.val + 1 = l.val ∨ l.val + 1 = j.val := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hjl with h | h <;> omega
  rcases hsplit with heq | hrev
  · have hj : j.val + 1 ≤ ρ := by have := l.isLt; omega
    have hneq := (qPoly_krein_upper hDR hBM hρ hpoly j hj).2
    rwa [show (⟨j.val + 1, Nat.lt_succ_of_le hj⟩ : Fin (ρ + 1)) = l from Fin.ext heq] at hneq
  · have hl : l.val + 1 ≤ ρ := by have := j.isLt; omega
    have hneq := (qPoly_krein_upper hDR hBM hρ hpoly l hl).2
    rw [show (⟨l.val + 1, Nat.lt_succ_of_le hl⟩ : Fin (ρ + 1)) = j from Fin.ext hrev] at hneq
    have hql : Q ⟨0, Nat.zero_lt_succ ρ⟩ l ≠ 0 := (hBM.Q_zero_row_pos l).ne'
    have hqj : Q ⟨0, Nat.zero_lt_succ ρ⟩ j ≠ 0 := (hBM.Q_zero_row_pos j).ne'
    have hrel : Q ⟨0, Nat.zero_lt_succ ρ⟩ l * G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ j l =
        Q ⟨0, Nat.zero_lt_succ ρ⟩ j * G.kreinParam ρ E Q ⟨1, Nat.succ_lt_succ hρ⟩ l j := by
      simp only [kreinParam_def]
      calc Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
            ((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
              ∑ u : V, ∑ v : V, E ⟨1, Nat.succ_lt_succ hρ⟩ u v * E j u v * E l u v)
          = (Fintype.card V : ℝ) *
              ∑ u : V, ∑ v : V, E ⟨1, Nat.succ_lt_succ hρ⟩ u v * E j u v * E l u v := by
            field_simp [hql]
        _ = (Fintype.card V : ℝ) *
              ∑ u : V, ∑ v : V, E ⟨1, Nat.succ_lt_succ hρ⟩ u v * E l u v * E j u v := by
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = Q ⟨0, Nat.zero_lt_succ ρ⟩ j *
            ((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ j *
              ∑ u : V, ∑ v : V, E ⟨1, Nat.succ_lt_succ hρ⟩ u v * E l u v * E j u v) := by
            field_simp [hqj]
    intro h0
    rw [h0, mul_zero] at hrel
    exact hneq ((mul_eq_zero.mp hrel.symm).resolve_left hqj)

end KreinTridiagonality

section LeonardRecurrenceProof

/-- **Leonard's Four-Term Recurrence Theorem**: every $Q$-sequence `θ` of a finite distance-regular
graph `G` of diameter `d ≥ 3` satisfies `PaperLib.SimpleGraph.SatisfiesLeonardRecurrence d θ lam`
for some nonzero `lam : ℝ`. -/
theorem IsQSequence.exists_leonard_param_of_isDistanceRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ}
    (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ) :
    ∃ lam : ℝ, SatisfiesLeonardRecurrence d θ lam := by
  have hd_pos : 0 < d := by omega
  have hθdef := hθ
  rw [isQSequence_def] at hθdef
  rcases hθdef with ⟨hconn, hdiam, E, Q, hord, hE1⟩
  rw [qPolynomialOrdering_def] at hord
  rcases hord with ⟨hne, htr, horth, hsum, hE0, hExp, hpoly⟩
  obtain ⟨P, hBM⟩ := IsBoseMesnerBasis.exists_of_idemp hconn hdiam E Q hne htr horth hsum hE0 hExp
  have _ : Nonempty V := hconn.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
  have hE1' : E ⟨1, Nat.succ_lt_succ hd_pos⟩ = ∑ i : Fin (d + 1), θ i • G.distMatrix i.val := by
    have hidx : (⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ : Fin (d + 1)) =
        ⟨1, Nat.succ_lt_succ hd_pos⟩ := Fin.ext (Nat.min_eq_left (by omega))
    rwa [hidx] at hE1
  have hθ_eq : ∀ i : Fin (d + 1), θ i = (Fintype.card V : ℝ)⁻¹ * Q i ⟨1, Nat.succ_lt_succ hd_pos⟩ :=
    fun i ↦ by
      rw [eq_div_card_of_distMatrix hconn hdiam hE1' (hExp ⟨1, Nat.succ_lt_succ hd_pos⟩) i,
        div_eq_inv_mul]
  let bstar : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) := Pi.basisFun ℝ (Fin (d + 1))
  let M_Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦ (Fintype.card V : ℝ)⁻¹ * Q i j
  let M_P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of P
  have hQP_id : M_Q * M_P = 1 := by
    ext r j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [M_Q, M_P, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hBM.Q_mul_P r j]
    split_ifs <;> simp [hcard_ne]
  have hPQ_id : M_P * M_Q = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [M_Q, M_P, Matrix.of_apply]
    calc ∑ j : Fin (d + 1), P i j * ((Fintype.card V : ℝ)⁻¹ * Q j k)
        = (Fintype.card V : ℝ)⁻¹ * ∑ j : Fin (d + 1), P i j * Q j k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (Fintype.card V : ℝ)⁻¹ * (if i = k then (Fintype.card V : ℝ) else 0) := by
          rw [hBM.P_mul_Q i k]
      _ = if i = k then 1 else 0 := by split_ifs <;> simp [hcard_ne]
  let e : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin M_Q) (Matrix.mulVecLin M_P)
      (LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, hQP_id, Matrix.one_mulVec, LinearMap.id_apply])
      (LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, hPQ_id, Matrix.one_mulVec, LinearMap.id_apply])
  let b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) := bstar.map e
  let evalA : (Fin (d + 1) → ℝ) →ₗ[ℝ] Matrix V V ℝ :=
    { toFun := fun v ↦ ∑ i : Fin (d + 1), v i • G.distMatrix i.val
      map_add' := fun u v ↦ by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp_rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum] }
  have hevalA_inj : Function.Injective evalA := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext i
    exact (hconn.distMatrix_linear_eq_zero_iff hdiam v).mp hv i
  have hevalA_bstar : ∀ j : Fin (d + 1), evalA (bstar j) = G.distMatrix j.val := fun j ↦ by
    simp only [evalA, bstar, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · rw [Pi.basisFun_apply, Pi.single_eq_same, one_smul]
    · intro i _ hij; rw [Pi.basisFun_apply, Pi.single_eq_of_ne hij, zero_smul]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have mulVec_bstar_apply : ∀ (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (j i : Fin (d + 1)),
      M.mulVec (bstar j) i = M i j := fun M j i ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · rw [Pi.basisFun_apply, Pi.single_eq_same, mul_one]
    · intro l _ hlj; rw [Pi.basisFun_apply, Pi.single_eq_of_ne hlj, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hbj_eq : ∀ (r i : Fin (d + 1)), b r i = (Fintype.card V : ℝ)⁻¹ * Q i r := fun r i ↦ by
    change M_Q.mulVec (bstar r) i = _
    rw [mulVec_bstar_apply]; dsimp only [M_Q]; rw [Matrix.of_apply]
  have hevalA_b : ∀ j : Fin (d + 1), evalA (b j) = E j := fun j ↦ by
    change ∑ i : Fin (d + 1), b j i • G.distMatrix i.val = E j
    simp_rw [hbj_eq j, ← smul_smul, ← Finset.smul_sum, ← hExp j, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  let M_A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i j ↦
    (if i.val + 1 = j.val then (arr.bVal i.val : ℝ) else 0) +
    (if i = j then (arr.aVal k j.val : ℝ) else 0) +
    (if j.val + 1 = i.val then (arr.cVal i.val : ℝ) else 0)
  let A : Module.End ℝ (Fin (d + 1) → ℝ) := Matrix.mulVecLin M_A
  let Astar : Module.End ℝ (Fin (d + 1) → ℝ) := Matrix.mulVecLin (Matrix.diagonal θ)
  have hA_bstar_mat : LinearMap.toMatrix bstar bstar A = M_A := by
    ext i j
    dsimp only [bstar]
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    change M_A.mulVec (bstar j) i = M_A i j
    exact mulVec_bstar_apply M_A j i
  have hA_bstar_irred : (LinearMap.toMatrix bstar bstar A).IsIrredTridiagonal := by
    rw [hA_bstar_mat, Matrix.isIrredTridiagonal_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [M_A, Matrix.of_apply]
      have h1 : ¬ (i.val + 1 = j.val) := by omega
      have h2 : i ≠ j := fun h ↦ by subst h; simp at hij
      have h3 : ¬ (j.val + 1 = i.val) := by omega
      simp [h1, h2, h3]
    · simp only [M_A, Matrix.of_apply, hij, ↓reduceIte]
      have h2 : i ≠ j := Fin.ne_of_val_ne (by omega)
      have h3 : ¬ (j.val + 1 = i.val) := by omega
      simp only [h2, ↓reduceIte, h3, add_zero]
      exact (Nat.cast_pos.mpr (hDR.bVal_pos_of_lt_diam (by have := j.isLt; omega))).ne'
    · simp only [M_A, Matrix.of_apply, hij, ↓reduceIte]
      have h1 : ¬ (i.val + 1 = j.val) := by omega
      have h2 : i ≠ j := Fin.ne_of_val_ne (by omega)
      simp only [h1, h2, ↓reduceIte, zero_add]
      exact (Nat.cast_pos.mpr (hDR.cVal_pos_of_pos_le (by omega) (by omega))).ne'
  have hAstar_bstar_mat : LinearMap.toMatrix bstar bstar Astar = Matrix.diagonal θ := by
    ext i j
    dsimp only [bstar]
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    change (Matrix.diagonal θ).mulVec (bstar j) i = Matrix.diagonal θ i j
    exact mulVec_bstar_apply (Matrix.diagonal θ) j i
  have hAstar_bstar_diag : (LinearMap.toMatrix bstar bstar Astar).IsDiag := by
    rw [hAstar_bstar_mat]; exact Matrix.isDiag_diagonal θ
  have hevalA_A_bstar : ∀ j : Fin (d + 1),
      evalA (A (bstar j)) = G.distMatrix 1 * evalA (bstar j) := fun j ↦ by
    have hAb : A (bstar j) = ∑ i : Fin (d + 1), M_A i j • bstar i := by
      ext i
      change M_A.mulVec (bstar j) i = (∑ l : Fin (d + 1), M_A l j • bstar l) i
      rw [mulVec_bstar_apply, Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro l _ hli
        rw [Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_of_ne hli.symm, smul_eq_mul, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    rw [hAb, map_sum]
    simp_rw [map_smul, hevalA_bstar, hDR.distMatrix_one_mul j.val]
    have hb_sum : (∑ i : Fin (d + 1), (if i.val + 1 = j.val then (arr.bVal i.val : ℝ) else 0) •
          G.distMatrix i.val) =
        if 0 < j.val then (arr.bVal (j.val - 1) : ℝ) • G.distMatrix (j.val - 1) else 0 := by
      by_cases hj0 : 0 < j.val
      · simp only [hj0, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
        · have hsub : (j.val - 1) + 1 = j.val := by omega
          simp [hsub]
        · intro i _ hi
          have hne : ¬ (i.val + 1 = j.val) := fun h ↦ hi (Fin.ext (by dsimp only; omega))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp only [hj0, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hne : ¬ (i.val + 1 = j.val) := by omega
          simp [hne]
    have ha_sum : (∑ i : Fin (d + 1), (if i = j then (arr.aVal k j.val : ℝ) else 0) •
          G.distMatrix i.val) = (arr.aVal k j.val : ℝ) • G.distMatrix j.val := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    have hc_sum : (∑ i : Fin (d + 1), (if j.val + 1 = i.val then (arr.cVal i.val : ℝ) else 0) •
          G.distMatrix i.val) = (arr.cVal (j.val + 1) : ℝ) • G.distMatrix (j.val + 1) := by
      by_cases hjρ : j.val + 1 ≤ d
      · rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
        · simp
        · intro i _ hi
          have hne : ¬ (j.val + 1 = i.val) := fun h ↦ hi (Fin.ext (by dsimp only; exact h.symm))
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [arr.cVal_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hne : ¬ (j.val + 1 = i.val) := by have := i.isLt; omega
          simp [hne]
    simp_rw [M_A, Matrix.of_apply, add_smul, Finset.sum_add_distrib]
    rw [hb_sum, ha_sum, hc_sum]
  have hevalA_A : ∀ v : Fin (d + 1) → ℝ, evalA (A v) = G.distMatrix 1 * evalA v := fun v ↦ by
    have hv : v = ∑ j : Fin (d + 1), v j • bstar j := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_of_ne hji.symm, smul_eq_mul, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    conv_lhs => rw [hv, map_sum, map_sum]
    conv_rhs => rw [hv, map_sum]
    simp_rw [map_smul, hevalA_A_bstar, Finset.mul_sum, Matrix.mul_smul]
  have hA_b : ∀ j : Fin (d + 1), A (b j) = P j ⟨1, Nat.succ_lt_succ hd_pos⟩ • b j := fun j ↦ by
    apply hevalA_inj
    rw [hevalA_A, map_smul, hevalA_b, hBM.distMatrix_eq_sum ⟨1, Nat.succ_lt_succ hd_pos⟩,
      Finset.sum_mul, Finset.sum_eq_single j]
    · rw [Matrix.smul_mul, horth j j, ite_eq_left rfl]
    · intro r _ hr; rw [Matrix.smul_mul, horth r j, ite_eq_right hr, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hA_b_mat : LinearMap.toMatrix b b A =
      Matrix.diagonal (fun j ↦ P j ⟨1, Nat.succ_lt_succ hd_pos⟩) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hA_b j, map_smul, Module.Basis.repr_self]
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    split_ifs with h₁ h₂ h₂ <;> simp_all
  have hA_b_diag : (LinearMap.toMatrix b b A).IsDiag := by
    rw [hA_b_mat]; exact Matrix.isDiag_diagonal _
  let M_K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun l j ↦ (Fintype.card V : ℝ)⁻¹ * G.kreinParam d E Q ⟨1, Nat.succ_lt_succ hd_pos⟩ j l
  have hAstar_b : ∀ j : Fin (d + 1), Astar (b j) = ∑ l : Fin (d + 1), M_K l j • b l := fun j ↦ by
    ext i
    have hAb : Astar (b j) i = θ i * ((Fintype.card V : ℝ)⁻¹ * Q i j) := by
      change (Matrix.diagonal θ).mulVec (b j) i = _
      rw [Matrix.mulVec_diagonal, hbj_eq j i]
    have hRHS : (∑ l : Fin (d + 1), M_K l j • b l) i =
        ∑ l : Fin (d + 1), M_K l j * ((Fintype.card V : ℝ)⁻¹ * Q i l) := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, hbj_eq l i]
    rw [hAb, hRHS]
    obtain ⟨u, v, huv⟩ := hconn.exists_dist_eq_of_le_diam (l := i.val) (by rw [hdiam]; omega)
    have hed : G.edist u v = (i.val : ℕ∞) := by
      rw [← (hconn u v).coe_dist_eq_edist, huv]
    have hE_uv : ∀ r : Fin (d + 1), E r u v = (Fintype.card V : ℝ)⁻¹ * Q i r := fun r ↦ by
      have hr := congrFun (congrFun (hExp r) u) v
      rw [Matrix.smul_apply, smul_eq_mul] at hr
      have hsum_uv : (∑ s : Fin (d + 1), Q s r • G.distMatrix s.val) u v = Q i r := by
        simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · rw [distMatrix_apply_of_edist_eq hed, mul_one]
        · intro s _ hs
          have hne_s : G.edist u v ≠ (s.val : ℕ∞) := by
            rw [hed]; intro h; exact hs (Fin.ext (Nat.cast_injective h).symm)
          rw [distMatrix_apply_of_edist_ne hne_s, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      rw [hsum_uv] at hr
      calc E r u v = (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * E r u v) := by
            rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
        _ = (Fintype.card V : ℝ)⁻¹ * Q i r := by rw [hr]
    have hhad := hBM.hadamard_idemp hDR ⟨1, Nat.succ_lt_succ hd_pos⟩ j u v
    rw [hE_uv ⟨1, Nat.succ_lt_succ hd_pos⟩, hE_uv j, ← hθ_eq i] at hhad
    simp_rw [hE_uv] at hhad
    calc θ i * ((Fintype.card V : ℝ)⁻¹ * Q i j)
        = (Fintype.card V : ℝ)⁻¹ *
            ∑ l : Fin (d + 1), G.kreinParam d E Q ⟨1, Nat.succ_lt_succ hd_pos⟩ j l *
              ((Fintype.card V : ℝ)⁻¹ * Q i l) := hhad
      _ = ∑ l : Fin (d + 1), M_K l j * ((Fintype.card V : ℝ)⁻¹ * Q i l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [M_K, Matrix.of_apply]
          ring
  have hAstar_b_mat : LinearMap.toMatrix b b Astar = M_K := by
    ext i j
    rw [LinearMap.toMatrix_apply, hAstar_b j, map_sum]
    simp [Finsupp.single_apply, Finset.sum_apply]
  have hAstar_b_irred : (LinearMap.toMatrix b b Astar).IsIrredTridiagonal := by
    rw [hAstar_b_mat, Matrix.isIrredTridiagonal_iff]
    refine ⟨fun l j hlj ↦ ?_, fun l j hlj ↦ ?_, fun l j hlj ↦ ?_⟩
    · simp only [M_K, Matrix.of_apply]
      have hgt : (1 : ℤ) < |(j : ℤ) - (l : ℤ)| := by
        rcases hlj with h | h
        · rw [abs_of_nonneg (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      rw [hDR.kreinParam_one_eq_zero_of_dist_gt_one hBM hd_pos (hpoly hd_pos) hgt, mul_zero]
    · simp only [M_K, Matrix.of_apply]
      have heq1 : |(j : ℤ) - (l : ℤ)| = 1 := by
        have : (j : ℤ) = (l : ℤ) + 1 := by exact_mod_cast hlj.symm
        rw [this]; norm_num
      exact mul_ne_zero (inv_ne_zero hcard_ne)
        (hDR.kreinParam_one_ne_zero_of_dist_eq_one hBM hd_pos (hpoly hd_pos) heq1)
    · simp only [M_K, Matrix.of_apply]
      have heq1 : |(j : ℤ) - (l : ℤ)| = 1 := by
        have : (l : ℤ) = (j : ℤ) + 1 := by exact_mod_cast hlj.symm
        rw [this]; norm_num
      exact mul_ne_zero (inv_ne_zero hcard_ne)
        (hDR.kreinParam_one_ne_zero_of_dist_eq_one hBM hd_pos (hpoly hd_pos) heq1)
  have hb_leo : Module.End.IsLeonardBasis A Astar b :=
    (Module.End.isLeonardBasis_iff).mpr ⟨hA_b_diag, hAstar_b_irred⟩
  have hbstar_leo : Module.End.IsLeonardBasis Astar A bstar :=
    (Module.End.isLeonardBasis_iff).mpr ⟨hAstar_bstar_diag, hA_bstar_irred⟩
  have hLP : Module.End.FormsLeonardPair A Astar :=
    Module.End.formsLeonardPair_of_exists_bases bstar ⟨hA_bstar_irred, hAstar_bstar_diag⟩
      b ⟨hAstar_b_irred, hA_b_diag⟩
  obtain ⟨β, γ, γstar, ϱ, ϱstar, htri⟩ := hLP.exists_isTridiagonalRelationPair
  have hθ_diag : ∀ j : Fin (d + 1), Module.End.basisDiag Astar bstar j = θ j := fun j ↦ by
    rw [Module.End.basisDiag_apply, hAstar_bstar_mat, Matrix.diagonal_apply_eq]
  have hθ_inj : Function.Injective θ := by
    have hdiag_inj := Module.End.injective_basisDiag_of_isLeonardBasis hbstar_leo hb_leo
    intro i j hij
    apply hdiag_inj
    rwa [hθ_diag i, hθ_diag j]
  have hratio0 := htri.ratio_dual_basisDiag_eq hb_leo hbstar_leo 0 (by omega)
  simp only [hθ_diag] at hratio0
  have h12_ne : θ ⟨1, by omega⟩ - θ ⟨2, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (hθ_inj.ne (Fin.ne_of_val_ne (by simp)))
  have h03_ne : θ ⟨0, by omega⟩ - θ ⟨3, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (hθ_inj.ne (Fin.ne_of_val_ne (by simp)))
  have hβ1_ne : β + 1 ≠ 0 := by
    rw [← hratio0]
    exact div_ne_zero h03_ne h12_ne
  refine ⟨(β + 1)⁻¹, ?_⟩
  rw [satisfiesLeonardRecurrence_iff]
  refine ⟨inv_ne_zero hβ1_ne, fun i hi ↦ ?_⟩
  have hrat := htri.ratio_dual_basisDiag_eq hb_leo hbstar_leo i hi
  simp only [hθ_diag] at hrat
  have hden : θ ⟨i + 1, by omega⟩ - θ ⟨i + 2, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (hθ_inj.ne (Fin.ne_of_val_ne (by dsimp only; omega)))
  have hmul : θ ⟨i, by omega⟩ - θ ⟨i + 3, by omega⟩ =
      (β + 1) * (θ ⟨i + 1, by omega⟩ - θ ⟨i + 2, by omega⟩) := by
    rw [← hrat, div_mul_cancel₀ _ hden]
  rw [hmul, ← mul_assoc, inv_mul_cancel₀ hβ1_ne, one_mul]

end LeonardRecurrenceProof

end SimpleGraph

end
