module

public import PaperLib.Combinatorics.AssociationScheme.PQPolynomial
public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Distance-Regular Graphs and P- and Q-Polynomial Association Schemes

Establishes the bidirectional correspondence between distance-regular simple graphs and
$P$-polynomial symmetric association schemes on top of
`PaperLib.Combinatorics.AssociationScheme.PQPolynomial` and
`PaperLib.Combinatorics.SimpleGraph.DistanceRegular`:
1. `SimpleGraph.distSchemeAdj` and forward $P$-polynomial realization from
   `SimpleGraph.IsDistanceRegular`.
2. Metric correspondence (`edist_toSimpleGraph_eq_iff`, `distMatrix_toSimpleGraph`), connectedness,
   diameter, and backward distance-regular realization from `IsPPolynomial`.
3. Exact equivalence between `SimpleGraph.IsQPolynomial d` and `IsQPolynomialOrder (Equiv.refl)`
   across the bridge.
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

private lemma eq_of_sum_smul_eq_drg {V ι : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    {b : ι → V} (hb : LinearIndependent ℂ b) {c d : ι → ℂ}
    (h : ∑ i, c i • b i = ∑ i, d i • b i) (i : ι) : c i = d i :=
  sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb (c - d)
    (by simp_rw [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact h) i)

private lemma aeval_eq_sum_range_drg {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] (a : A)
    {p : Polynomial R} {n : ℕ} (hn : p.natDegree < n) :
    Polynomial.aeval a p = ∑ m ∈ Finset.range n, p.coeff m • a ^ m := by
  conv_lhs => rw [Polynomial.as_sum_range' p n hn, map_sum]
  simp [Polynomial.aeval_monomial, Algebra.smul_def]

private lemma exists_poly_of_three_term_rec_drg {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {d : ℕ} (B : ℕ → A) (hB0 : B 0 = 1) (a b c : ℕ → K)
    (hrec : ∀ m, m + 2 ≤ d →
      B 1 * B (m + 1) = a m • B m + b m • B (m + 1) + c m • B (m + 2))
    (hc : ∀ m, m + 2 ≤ d → c m ≠ 0) :
    ∀ n ≤ d, ∃ p : Polynomial K, p.natDegree = n ∧ B n = Polynomial.aeval (B 1) p := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; rcases Nat.lt_trichotomy n 1 with h0 | rfl | _
    · obtain rfl : n = 0 := by omega
      exact ⟨1, Polynomial.natDegree_one, by simpa using hB0⟩
    · exact ⟨Polynomial.X, Polynomial.natDegree_X, by simp⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨p₀, hp₀_d, hp₀_e⟩ := ih m (by omega) (by omega)
      obtain ⟨p₁, hp₁_d, hp₁_e⟩ := ih (m + 1) (by omega) (by omega)
      have hp₁0 : p₁ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp₁_d; omega
      have hx : (Polynomial.X * p₁).natDegree = m + 2 := by
        rw [Polynomial.natDegree_X_mul hp₁0, hp₁_d]
      let q := Polynomial.X * p₁ - (Polynomial.C (a m) * p₀ + Polynomial.C (b m) * p₁)
      have hdeg : q.natDegree = m + 2 := (Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt
          ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [hp₀_d, hx]; omega))
          ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [hp₁_d, hx]; omega))))).trans hx
      have hqa : Polynomial.aeval (B 1) q = c m • B (m + 2) := by
        simp only [q, map_sub, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
          ← Algebra.smul_def, ← hp₀_e, ← hp₁_e, hrec m hn]; abel
      refine ⟨Polynomial.C (c m)⁻¹ * q,
        (Polynomial.natDegree_C_mul (inv_ne_zero (hc m hn))).trans hdeg, ?_⟩
      rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, hqa, smul_smul,
        inv_mul_cancel₀ (hc m hn), one_smul]

private noncomputable def ofRealMat (V : Type*) [Fintype V] [DecidableEq V] :
    Matrix V V ℝ →ₐ[ℝ] Matrix V V ℂ :=
  { Complex.ofRealHom.mapMatrix with
    commutes' := fun _ ↦ Matrix.ext fun _ _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]; split_ifs <;> simp }

private lemma ofRealMat_apply {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    ofRealMat V M = M.map Complex.ofReal := rfl

private lemma ofRealMat_injective {V : Type*} [Fintype V] [DecidableEq V] :
    Function.Injective (ofRealMat V) := fun _ _ h ↦
  Matrix.ext fun x y ↦ Complex.ofReal_injective (congr_fun (congr_fun h x) y)

private lemma ofRealMat_smul {V : Type*} [Fintype V] [DecidableEq V] (r : ℝ)
    (M : Matrix V V ℝ) : ofRealMat V (r • M) = (r : ℂ) • ofRealMat V M := by
  ext; simp [ofRealMat_apply]

private lemma eval_map_ofReal (q : Polynomial ℝ) (x : ℝ) :
    (q.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((q.eval x : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p r ihp ihr => simp [ihp, ihr] | monomial n a => simp [Complex.coe_algebraMap]

private lemma exists_real_poly_of_real_eval {n : ℕ} {f g : Fin n → ℂ} (hf : Function.Injective f)
    (hf_re : ∀ i, (f i).im = 0) (hg_re : ∀ i, (g i).im = 0) {q : Polynomial ℂ}
    (hq_deg : q.natDegree < n) (hq : ∀ i, g i = q.eval (f i)) :
    ∃ qR : Polynomial ℝ, qR.natDegree = q.natDegree ∧ ∀ i, (g i).re = qR.eval (f i).re := by
  let qc := q.map (starRingEnd ℂ)
  have hev0 : ∀ i : Fin n, (qc - q).eval (f i) = 0 := fun i ↦ by
    have hfr : starRingEnd ℂ (f i) = f i := Complex.conj_eq_iff_im.mpr (hf_re i)
    have hqr : starRingEnd ℂ (q.eval (f i)) = q.eval (f i) :=
      hq i ▸ Complex.conj_eq_iff_im.mpr (hg_re i)
    rw [Polynomial.eval_sub, sub_eq_zero, ← hqr]
    change (q.map (starRingEnd ℂ)).eval (f i) = starRingEnd ℂ (q.eval (f i))
    rw [Polynomial.eval_map]; simpa [hfr] using
      (Polynomial.hom_eval₂ q (RingHom.id ℂ) (starRingEnd ℂ) (f i)).symm
  have hqc : qc = q := sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf
    hev0 ((Polynomial.natDegree_sub_le _ _).trans_lt (by
      rw [Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, max_self,
        Fintype.card_fin]; exact hq_deg)))
  let qR : Polynomial ℝ := q.sum fun m c ↦ Polynomial.monomial m c.re
  have hmap : qR.map (algebraMap ℝ ℂ) = q := by
    have him : ∀ m, ((q.coeff m).re : ℂ) = q.coeff m := fun m ↦ Complex.ext rfl (by
      have hc := congr_arg (fun p : Polynomial ℂ ↦ p.coeff m) hqc
      rw [Polynomial.coeff_map] at hc; exact (Complex.conj_eq_iff_im.mp hc).symm)
    dsimp only [qR]; rw [Polynomial.sum_def, Polynomial.map_sum]
    simp_rw [Polynomial.map_monomial, Complex.coe_algebraMap, him]
    rw [← Polynomial.sum_def]; exact Polynomial.sum_monomial_eq q
  refine ⟨qR, (Polynomial.natDegree_map_eq_of_injective
    (RingHom.injective (algebraMap ℝ ℂ)) qR).symm.trans (by rw [hmap]), fun i ↦ ?_⟩
  apply Complex.ofReal_injective
  rw [show ((g i).re : ℂ) = g i from Complex.ext rfl (hg_re i).symm, hq i, ← hmap,
    ← show ((f i).re : ℂ) = f i from Complex.ext rfl (hf_re i).symm, eval_map_ofReal,
    Complex.ofReal_re]

namespace SimpleGraph
/-- Complex distance-$i$ adjacency matrix of `G`, lifting `G.distMatrix i.val` to `ℂ`. -/
noncomputable def distSchemeAdj {V : Type*} (G : SimpleGraph V) {d : ℕ} (i : Fin (d + 1)) :
    Matrix V V ℂ := (G.distMatrix i.val).map Complex.ofReal

/-- Definitional unfolding of `SimpleGraph.distSchemeAdj`. -/
lemma distSchemeAdj_def {V : Type*} (G : SimpleGraph V) {d : ℕ} (i : Fin (d + 1)) :
    G.distSchemeAdj i = (G.distMatrix i.val).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `SimpleGraph.distSchemeAdj`. -/
@[grind =] lemma distSchemeAdj_apply {V : Type*} (G : SimpleGraph V) {d : ℕ} (i : Fin (d + 1))
    (u v : V) : G.distSchemeAdj i u v = Complex.ofReal (G.distMatrix i.val u v) := by rfl

/-- Entry `(u, v)` of `G.distSchemeAdj i` equals `1` when `G.edist u v = i.val`. -/
@[simp] lemma distSchemeAdj_apply_of_edist_eq {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {i : Fin (d + 1)} {u v : V} (h : G.edist u v = (i.val : ℕ∞)) :
    G.distSchemeAdj i u v = 1 := by simp [distSchemeAdj_apply, h]

/-- Entry `(u, v)` of `G.distSchemeAdj i` equals `0` when `G.edist u v ≠ i.val`. -/
@[simp] lemma distSchemeAdj_apply_of_edist_ne {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {i : Fin (d + 1)} {u v : V} (h : G.edist u v ≠ (i.val : ℕ∞)) :
    G.distSchemeAdj i u v = 0 := by simp [distSchemeAdj_apply, h]

/-- The `0`-th distance scheme adjacency matrix equals the identity matrix. -/
@[simp] lemma distSchemeAdj_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V) {d : ℕ} :
    G.distSchemeAdj (0 : Fin (d + 1)) = 1 := by simp [distSchemeAdj, Matrix.map_one]

private lemma distMatrix_one_mul_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {k d : ℕ}
    {arr : SimpleGraph.IntersectionArray d} (hG : G.IsDistanceRegular k d arr) (m : ℕ) :
    G.distMatrix 1 * G.distMatrix (m + 1) = (arr.bVal m : ℝ) • G.distMatrix m +
      (arr.aVal k (m + 1) : ℝ) • G.distMatrix (m + 1) +
        (arr.cVal (m + 2) : ℝ) • G.distMatrix (m + 2) := by
  classical
  ext u v; rw [G.distMatrix_one_mul_apply (m + 1) u v]
  have hed : ∀ r : ℕ, G.edist u v = (r : ℕ∞) ↔ G.dist v u = r := fun r ↦ by
    rw [edist_comm, ← (hG.connected v u).coe_dist_eq_edist, Nat.cast_inj]
  have hne : ∀ r : ℕ, G.dist v u ≠ r → G.edist u v ≠ (r : ℕ∞) := fun r hr h ↦ hr ((hed r).mp h)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hm : G.dist v u = m
  · rw [← hG.bVal_spec hm, distMatrix_apply_of_edist_eq ((hed m).mpr hm),
      distMatrix_apply_of_edist_ne (hne (m + 1) (by omega)),
      distMatrix_apply_of_edist_ne (hne (m + 2) (by omega))]; ring
  · by_cases hm1 : G.dist v u = m + 1
    · rw [← hG.aVal_spec hm1, distMatrix_apply_of_edist_ne (hne m hm),
        distMatrix_apply_of_edist_eq ((hed (m + 1)).mpr hm1),
        distMatrix_apply_of_edist_ne (hne (m + 2) (by omega))]; ring
    · by_cases hm2 : G.dist v u = m + 2
      · have hc := hG.cVal_spec (u := v) (v := u) (l := m + 2) (by omega) hm2
        rw [show m + 2 - 1 = m + 1 from by omega] at hc
        rw [← hc, distMatrix_apply_of_edist_ne (hne m hm), distMatrix_apply_of_edist_ne
          (hne (m + 1) hm1), distMatrix_apply_of_edist_eq ((hed (m + 2)).mpr hm2)]; ring
      · rw [distMatrix_apply_of_edist_ne (hne m hm), distMatrix_apply_of_edist_ne
          (hne (m + 1) hm1), distMatrix_apply_of_edist_ne (hne (m + 2) hm2)]
        have hemp : G.neighborSphereFinset v u (m + 1) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
            obtain ⟨hadj, _⟩ := hG.connected.mem_neighborSphereFinset_iff.mp hw
            rcases hadj.diff_dist_adj (u := v) with h | h | h <;> omega
        rw [neighborSphereCount_eq_card_neighborSphereFinset, hemp, Finset.card_empty]; norm_num

private lemma cVal_pos_of_isDistanceRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} {arr : SimpleGraph.IntersectionArray d} (hG : G.IsDistanceRegular k d arr)
    {r : ℕ} (hr : r < d) : 0 < arr.cVal (r + 1) := by
  obtain ⟨u, v, huv⟩ := hG.connected.exists_dist_eq_of_le_diam (hG.diam_eq ▸ Nat.succ_le_of_lt hr)
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist u v
  have hplen : p.length = r + 1 := hp.trans huv
  have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take r)
  rw [Walk.take_length, hplen, Nat.min_eq_left (Nat.le_succ r)] at hsub
  have hadj : G.Adj v (p.getVert r) := by
    have hstep := (p.adj_getVert_succ (i := r) (by omega)).symm
    rwa [show p.getVert (r + 1) = v from by simpa [hplen] using p.getVert_length] at hstep
  rw [← hG.cVal_spec (by omega) huv, neighborSphereCount_eq_card_neighborSphereFinset]
  exact Finset.card_pos.mpr ⟨_, hG.connected.mem_neighborSphereFinset_iff.mpr ⟨hadj, hsub.symm⟩⟩

private lemma distMatrix_exists_poly {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {arr : SimpleGraph.IntersectionArray d} (hG : G.IsDistanceRegular k d arr) :
    ∀ n ≤ d, ∃ p : Polynomial ℝ,
      p.natDegree = n ∧ G.distMatrix n = Polynomial.aeval (G.distMatrix 1) p :=
  exists_poly_of_three_term_rec_drg G.distMatrix G.distMatrix_zero (fun m ↦ (arr.bVal m : ℝ))
    (fun m ↦ (arr.aVal k (m + 1) : ℝ)) (fun m ↦ (arr.cVal (m + 2) : ℝ))
    (fun m _ ↦ distMatrix_one_mul_eq hG m)
    fun m hm ↦ (Nat.cast_pos.mpr (cVal_pos_of_isDistanceRegular hG (by omega))).ne'

private lemma distMatrix_mul_mem_span {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} {arr : SimpleGraph.IntersectionArray d} (hG : G.IsDistanceRegular k d arr)
    (i j : Fin (d + 1)) : G.distMatrix i.val * G.distMatrix j.val ∈
      Submodule.span ℝ (Set.range fun r : Fin (d + 1) ↦ G.distMatrix r.val) := by
  classical
  let S := Submodule.span ℝ (Set.range fun r : Fin (d + 1) ↦ G.distMatrix r.val)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
    rw [Fin.val_zero, G.distMatrix_zero, mul_one]; exact Submodule.subset_span ⟨0, by simp⟩
  · have hstep : ∀ r : Fin (d + 1), G.distMatrix 1 * G.distMatrix r.val ∈ S := fun r ↦ by
      rcases hr : r.val with _ | m
      · rw [G.distMatrix_zero, mul_one]; exact Submodule.subset_span ⟨⟨1, Nat.succ_lt_succ hd⟩, rfl⟩
      · rw [distMatrix_one_mul_eq hG m]
        refine S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩))
          (S.smul_mem _ (Submodule.subset_span ⟨⟨m + 1, by omega⟩, rfl⟩))) ?_
        by_cases hm2 : m + 2 ≤ d
        · exact S.smul_mem _ (Submodule.subset_span ⟨⟨m + 2, Nat.lt_succ_of_le hm2⟩, rfl⟩)
        · rw [arr.cVal_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]; exact S.zero_mem
    have hclosed : ∀ M ∈ S, G.distMatrix 1 * M ∈ S := fun M hM ↦ Submodule.span_induction
      (fun _ ⟨r, e⟩ ↦ e ▸ hstep r) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [Matrix.mul_add]; exact S.add_mem ha hb)
      (fun a _ _ ha ↦ by rw [Matrix.mul_smul]; exact S.smul_mem a ha) hM
    obtain ⟨pi, _, hpi⟩ := distMatrix_exists_poly hG i.val (Nat.lt_succ_iff.mp i.isLt)
    obtain ⟨pj, _, hpj⟩ := distMatrix_exists_poly hG j.val (Nat.lt_succ_iff.mp j.isLt)
    rw [hpi, hpj, ← map_mul, aeval_eq_sum_range_drg (G.distMatrix 1) (Nat.lt_succ_self _)]
    exact Submodule.sum_mem _ fun n _ ↦ S.smul_mem _ (Nat.rec
      (by rw [pow_zero, ← G.distMatrix_zero]; exact Submodule.subset_span ⟨0, by simp⟩)
      (fun _ ihn ↦ by rw [pow_succ']; exact hclosed _ ihn) n)

/-- **Forward distance-regular bridge**: `distSchemeAdj G` forms a symmetric scheme. -/
theorem IsDistanceRegular.isSymmAssociationScheme_distSchemeAdj {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {k d : ℕ} {arr : SimpleGraph.IntersectionArray d}
    (hG : G.IsDistanceRegular k d arr) :
    IsSymmAssociationScheme (0 : Fin (d + 1)) (distSchemeAdj G) := by
  have hsym : ∀ i : Fin (d + 1), (G.distSchemeAdj i).IsSymm := fun i ↦ Matrix.ext fun u v ↦ by
    simpa [Matrix.transpose_apply, distSchemeAdj_apply] using
      congr_fun (congr_fun (G.distMatrix_transpose i.val) u) v
  refine ⟨⟨fun i u v ↦ by by_cases h : G.edist u v = (i.val : ℕ∞) <;> simp [h],
    fun i h0 ↦ by
      obtain ⟨u, v, huv⟩ := hG.connected.exists_dist_eq_of_le_diam (l := i.val)
        (by rw [hG.diam_eq]; exact Nat.lt_succ_iff.mp i.isLt)
      have hed : G.edist u v = (i.val : ℕ∞) := by rw [← (hG.connected u v).coe_dist_eq_edist, huv]
      have h1 := congr_fun (congr_fun h0 u) v; simp [hed] at h1,
    G.distSchemeAdj_zero,
    by have hR := congr_arg (ofRealMat V) (hG.connected.sum_distMatrix hG.diam_eq)
       rw [map_sum] at hR; exact hR.trans (Matrix.ext fun u v ↦ by simp [ofRealMat_apply]),
    fun i ↦ ⟨i, (hsym i).eq⟩,
    fun i j ↦ by
      obtain ⟨c, hc⟩ :=
        (Submodule.mem_span_range_iff_exists_fun ℝ).mp (distMatrix_mul_mem_span hG i j)
      exact ⟨fun r ↦ (c r : ℂ), by
        simpa [ofRealMat_apply, distSchemeAdj, map_mul, map_sum, map_smul] using
          congr_arg (ofRealMat V) hc.symm⟩⟩, hsym⟩

/-- **Forward P-polynomial theorem**: `distSchemeAdj G` is $P$-polynomial for `Equiv.refl`. -/
theorem IsDistanceRegular.isPPolynomial_distSchemeAdj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {arr : SimpleGraph.IntersectionArray d}
    (hG : G.IsDistanceRegular k d arr) :
    hG.isSymmAssociationScheme_distSchemeAdj.IsPPolynomial (Equiv.refl (Fin (d + 1))) := by
  rw [IsSymmAssociationScheme.isPPolynomial_iff]; refine ⟨rfl, fun hd r ↦ ?_⟩
  obtain ⟨p, hdeg, hp_eq⟩ := distMatrix_exists_poly hG r.val (Nat.lt_succ_iff.mp r.isLt)
  have ha : ofRealMat V (G.distMatrix 1) =
      G.distSchemeAdj ((Equiv.refl (Fin (d + 1))) ⟨1, Nat.succ_lt_succ hd⟩) := by
    ext; simp [ofRealMat_apply, distSchemeAdj]
  exact ⟨p.map (algebraMap ℝ ℂ),
    (Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)) p).trans hdeg,
    by rw [Polynomial.aeval_map_algebraMap, ← ha,
      Polynomial.aeval_algHom_apply (ofRealMat V) (G.distMatrix 1) p, ← hp_eq]; rfl⟩
end SimpleGraph

namespace IsSymmAssociationScheme.IsPPolynomial
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
  {i₀ : I} {A : I → Matrix X X ℂ}

/-- For `0 < d`, index `ord 1` in a $P$-polynomial ordering is distinct from `i₀`. -/
lemma ord_one_ne_i₀ {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A} {ord : Fin (d + 1) ≃ I}
    (hp : hsym.IsPPolynomial ord) (hd : 0 < d) : ord ⟨1, Nat.succ_lt_succ hd⟩ ≠ i₀ := by
  rw [← IsSymmAssociationScheme.isPPolynomial_i₀ hp]
  exact ord.injective.ne (Fin.ne_of_val_ne (by simp))

private lemma pow_mem_span_of_poly_drg {d : ℕ} (hd : 0 < d)
    {B : Fin (d + 1) → Matrix X X ℂ} (hne : ∀ r, B r ≠ 0) (hpoly : ∀ r : Fin (d + 1),
      ∃ p : Polynomial ℂ, p.natDegree = r.val ∧
        B r = Polynomial.aeval (B ⟨1, Nat.succ_lt_succ hd⟩) p) :
    ∀ n ≤ d, B ⟨1, Nat.succ_lt_succ hd⟩ ^ n ∈
      Submodule.span ℂ (B '' {s : Fin (d + 1) | s.val ≤ n}) := by
  let B₁ := B ⟨1, Nat.succ_lt_succ hd⟩; intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnd; let rn : Fin (d + 1) := ⟨n, Nat.lt_succ_of_le hnd⟩
    obtain ⟨pn, hdn, hpe⟩ := hpoly rn; have hdn' : pn.natDegree = n := by simpa [rn] using hdn
    have hcn : pn.coeff n ≠ 0 :=
      hdn' ▸ Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ hne rn (by rw [hpe, h0, map_zero])
    rw [show B₁ ^ n = (pn.coeff n)⁻¹ • (B rn - ∑ m ∈ Finset.range n, pn.coeff m • B₁ ^ m) by
      rw [hpe, aeval_eq_sum_range_drg B₁ (hdn' ▸ Nat.lt_succ_self n), hdn', Finset.sum_range_succ,
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hcn, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨rn, by simp [rn],
      rfl⟩) (Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (Submodule.span_mono
        (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, le_trans hs (Finset.mem_range.mp hm).le, rfl⟩)
        (ih m (Finset.mem_range.mp hm) (by have := Finset.mem_range.mp hm; omega)))))

private lemma pow_adj_eq_natCast_and_walk_iff {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A}
    {ord : Fin (d + 1) ≃ I} (hp : hsym.IsPPolynomial ord) (hd : 0 < d) :
    ∀ m : ℕ, (∀ x y : X, ∃ n : ℕ, (A (ord ⟨1, Nat.succ_lt_succ hd⟩) ^ m) x y = (n : ℂ)) ∧
      (∀ x y : X, (∃ w : (hsym.1.toSimpleGraph
          (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)).Walk x y, w.length = m) ↔
        (A (ord ⟨1, Nat.succ_lt_succ hd⟩) ^ m) x y ≠ 0) := by
  let G := hsym.1.toSimpleGraph (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)
  let i₁ := ord ⟨1, Nat.succ_lt_succ hd⟩; intro m; induction m with
  | zero =>
    refine ⟨fun x y ↦ if h : x = y then ⟨1, by simp [h]⟩ else ⟨0, by simp [h]⟩, fun x y ↦ ?_⟩
    by_cases h : x = y
    · subst h; simp
    · simp only [pow_zero, Matrix.one_apply_ne h, ne_eq, not_true_eq_false, iff_false]
      rintro ⟨w, hw⟩; cases w with | nil => exact h rfl | cons _ _ => simp at hw
  | succ m ih =>
    have hsum : ∀ x y : X, ∃ f : X → ℕ, (∀ z, (A i₁ ^ m) z y = (f z : ℂ)) ∧
        (A i₁ ^ (m + 1)) x y = ((∑ z : X, if A i₁ x z = 1 then f z else 0 : ℕ) : ℂ) := by
      intro x y; choose f hf using fun z ↦ ih.1 z y; refine ⟨f, hf, ?_⟩
      rw [pow_succ', Matrix.mul_apply, Nat.cast_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hf z]; rcases hsym.1.isZeroOneMatrix i₁ x z with h | h <;> simp [h]
    refine ⟨fun x y ↦ let ⟨f, _, hs⟩ := hsum x y; ⟨_, hs⟩, fun x y ↦ ?_⟩
    obtain ⟨f, hf, hs⟩ := hsum x y
    rw [hs, ne_eq, Nat.cast_eq_zero, Finset.sum_eq_zero_iff]; push Not; constructor
    · rintro ⟨w, hw⟩; cases w with
      | nil => simp at hw
      | @cons _ z _ hadj w' =>
        have hnz := (ih.2 z y).mp ⟨w', by simpa using hw⟩
        rw [hf z, ne_eq, Nat.cast_eq_zero] at hnz
        exact ⟨z, Finset.mem_univ z, by simp [show A i₁ x z = 1 from hadj, hnz]⟩
    · rintro ⟨z, _, hz⟩
      have h1 : A i₁ x z = 1 := by by_contra hne; simp [hne] at hz
      obtain ⟨w', hw'⟩ := (ih.2 z y).mpr (by rw [hf z]; exact Nat.cast_ne_zero.mpr (by
        simpa [h1] using hz))
      exact ⟨SimpleGraph.Walk.cons (show G.Adj x z from h1) w', by simp [hw']⟩

/-- **Metric correspondence**: in `G = toSimpleGraph (ord 1)` (`0 < d`), `G.edist x y = r` iff
`A (ord r) x y = 1`. -/
theorem edist_toSimpleGraph_eq_iff {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A}
    {ord : Fin (d + 1) ≃ I} (hp : hsym.IsPPolynomial ord) (hd : 0 < d) (x y : X)
    (r : Fin (d + 1)) : (hsym.isAssociationScheme.toSimpleGraph (hp.ord_one_ne_i₀ hd)
      (hsym.isSymm _)).edist x y = (r.val : ℕ∞) ↔ A (ord r) x y = 1 := by
  let G := hsym.1.toSimpleGraph (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)
  let i₁ := ord ⟨1, Nat.succ_lt_succ hd⟩
  have hwalk := fun m ↦ (pow_adj_eq_natCast_and_walk_iff hp hd m).2 x y
  have hfwd : ∀ s : Fin (d + 1), A (ord s) x y = 1 → G.edist x y = (s.val : ℕ∞) := fun s hs ↦ by
    obtain ⟨ps, hps_d, hps_e⟩ := hp.exists_poly hd s; refine le_antisymm ?_ ?_
    · have hne0 : A (ord s) x y ≠ 0 := by simp [hs]
      rw [hps_e, aeval_eq_sum_range_drg (A i₁) (by rw [hps_d]; exact Nat.lt_succ_self _),
        Matrix.sum_apply] at hne0
      obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      rw [Matrix.smul_apply, smul_eq_mul] at hm0
      obtain ⟨w, hw⟩ := (hwalk m).mpr (right_ne_zero_of_mul hm0)
      exact w.edist_le.trans (by exact_mod_cast
        (hw ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm) : w.length ≤ s.val))
    · by_contra! hlt
      have hr : G.Reachable x y := SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_lt hlt)
      have hm_lt : G.dist x y < s.val := by
        rw [← hr.coe_dist_eq_edist] at hlt; exact_mod_cast hlt
      obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
      obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp
        (pow_mem_span_of_poly_drg hd (fun u ↦ hsym.1.ne_zero (ord u))
          (fun u ↦ hp.exists_poly hd u) (G.dist x y) (by have := s.isLt; omega))
      exact (hwalk (G.dist x y)).mp ⟨w, hw⟩ ((by rw [← hc, Matrix.sum_apply] :
        (A i₁ ^ G.dist x y) x y = ∑ u : t, (c u • A (ord u.1)) x y).trans (Finset.sum_eq_zero
          fun u _ ↦ by
            simp [apply_eq_zero_of_ne_of_sum_allOnes hsym.1.isZeroOneMatrix hsym.1.sum_eq_allOnes
              hs (ord.injective.ne (Fin.ne_of_val_ne (lt_of_le_of_lt (ht u.2) hm_lt).ne))]))
  refine ⟨fun hed ↦ ?_, hfwd r⟩
  obtain ⟨k, hk, _⟩ := hsym.1.existsUnique_apply_eq_one x y
  have hreq : r = ord.symm k :=
    Fin.ext (Nat.cast_injective (hed.symm.trans (hfwd (ord.symm k) (by simpa using hk))))
  simpa [hreq] using hk

/-- Under `IsPPolynomial` (`0 < d`), the lifted distance matrices recover `A (ord r)`. -/
theorem distMatrix_toSimpleGraph {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A}
    {ord : Fin (d + 1) ≃ I} (hp : hsym.IsPPolynomial ord) (hd : 0 < d) (r : Fin (d + 1)) :
    ((hsym.isAssociationScheme.toSimpleGraph
        (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)).distMatrix r.val).map Complex.ofReal =
      A (ord r) := by
  ext x y; simp only [Matrix.map_apply]
  by_cases h : (hsym.1.toSimpleGraph (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)).edist x y =
      (r.val : ℕ∞)
  · simp [h, ((hp.edist_toSimpleGraph_eq_iff hd x y r).mp h).symm]
  · simp [h, ((hsym.1.isZeroOneMatrix (ord r) x y).resolve_right
      (mt (hp.edist_toSimpleGraph_eq_iff hd x y r).mpr h)).symm]

/-- Relation graph `toSimpleGraph (ord 1)` of a $P$-polynomial scheme (`0 < d`) is connected. -/
theorem connected_toSimpleGraph {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A}
    {ord : Fin (d + 1) ≃ I} (hp : hsym.IsPPolynomial ord) (hd : 0 < d) :
    (hsym.isAssociationScheme.toSimpleGraph (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)).Connected := by
  have := hsym.1.nonempty_vertex; refine ⟨fun x y ↦ ?_⟩
  obtain ⟨k, hk, _⟩ := hsym.1.existsUnique_apply_eq_one x y
  exact SimpleGraph.edist_ne_top_iff_reachable.mp (by
    rw [(hp.edist_toSimpleGraph_eq_iff hd x y (ord.symm k)).mpr (by simpa using hk)]
    exact ENat.natCast_ne_top _)

/-- Relation graph `toSimpleGraph (ord 1)` of a $P$-polynomial scheme (`0 < d`) has diam `d`. -/
theorem diam_toSimpleGraph {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A} {ord : Fin (d + 1) ≃ I}
    (hp : hsym.IsPPolynomial ord) (hd : 0 < d) :
    (hsym.isAssociationScheme.toSimpleGraph (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)).diam = d := by
  let G := hsym.1.toSimpleGraph (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)
  have hediam : G.ediam = d := le_antisymm (SimpleGraph.ediam_le_of_edist_le fun x y ↦ by
    obtain ⟨k, hk, _⟩ := hsym.1.existsUnique_apply_eq_one x y
    rw [(hp.edist_toSimpleGraph_eq_iff hd x y (ord.symm k)).mpr (by simpa using hk)]
    exact_mod_cast Nat.lt_succ_iff.mp (ord.symm k).isLt) (by
    obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero
      (hsym.1.isZeroOneMatrix (ord ⟨d, Nat.lt_succ_self d⟩)) (hsym.1.ne_zero _)
    exact (hp.edist_toSimpleGraph_eq_iff hd x y ⟨d, Nat.lt_succ_self d⟩).mpr hxy ▸
      SimpleGraph.edist_le_ediam)
  rw [SimpleGraph.diam, hediam, ENat.toNat_natCast]

/-- **Backward distance-regular bridge**: `toSimpleGraph (ord 1)` is distance-regular of valency
`valency A (ord 1)` and diameter `d`. -/
theorem isDistanceRegular_toSimpleGraph {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A}
    {ord : Fin (d + 1) ≃ I} (hp : hsym.IsPPolynomial ord) (hd : 0 < d) :
    ∃ arr : SimpleGraph.IntersectionArray d, (hsym.isAssociationScheme.toSimpleGraph
      (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)).IsDistanceRegular
        (valency A (ord ⟨1, Nat.succ_lt_succ hd⟩)) d arr := by
  classical
  let G := hsym.1.toSimpleGraph (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)
  let i₁ := ord ⟨1, Nat.succ_lt_succ hd⟩; have hconn := hp.connected_toSimpleGraph hd
  have hcnt : ∀ (u v : X) (a b : Fin (d + 1)), G.dist u v = a.val →
      G.neighborSphereCount u v b.val = intersectionNumber A i₁ (ord b) (ord a) :=
    fun u v a b huv ↦ by
      have hs : (G.neighborSphereFinset u v b.val).card =
          (Finset.univ.filter fun w : X ↦ A (ord b) u w = 1 ∧ A i₁ w v = 1).card :=
        congrArg Finset.card (Finset.ext fun w ↦ by
          rw [SimpleGraph.mem_neighborSphereFinset, Finset.mem_filter,
            and_iff_right (Finset.mem_univ w), and_comm]
          exact and_congr (hp.edist_toSimpleGraph_eq_iff hd u w b)
            (by simp [G, i₁, (hsym.isSymm _).apply]))
      rw [SimpleGraph.neighborSphereCount_eq_card_neighborSphereFinset, hs,
        hsym.1.card_filter_eq_intersectionNumber ((hp.edist_toSimpleGraph_eq_iff hd u v a).mp
          (by rw [← (hconn u v).coe_dist_eq_edist, huv])),
        hsym.isCommAssociationScheme.intersectionNumber_comm]
  refine ⟨⟨fun l ↦ intersectionNumber A i₁ (ord ⟨l.val + 1, by omega⟩) (ord ⟨l.val, by omega⟩),
    fun l ↦ intersectionNumber A i₁ (ord ⟨l.val, by omega⟩) (ord ⟨l.val + 1, by omega⟩)⟩,
    ⟨hconn, fun v ↦ ?_, hp.diam_toSimpleGraph hd,
      fun u v l h ↦ hcnt u v ⟨l.val + 1, by omega⟩ ⟨l.val, by omega⟩ h,
      fun u v l h ↦ hcnt u v ⟨l.val, by omega⟩ ⟨l.val + 1, by omega⟩ h⟩⟩
  have hset : G.neighborSet v = ((Finset.univ.filter fun y : X ↦ A i₁ v y = 1) : Set X) := by
    ext y; simp [G, i₁]
  rw [hset, Set.ncard_coe_finset, hsym.1.card_row_eq_valency i₁ v]

/-- **Q-polynomial equivalence across the DRG bridge**: `toSimpleGraph (ord 1)` is
`SimpleGraph.IsQPolynomial d` iff `E` has `IsQPolynomialOrder (Equiv.refl)`. -/
theorem isQPolynomial_toSimpleGraph_iff {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A}
    {ord : Fin (d + 1) ≃ I} (hp : hsym.IsPPolynomial ord) (hd : 0 < d) :
    (hsym.isAssociationScheme.toSimpleGraph (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)).IsQPolynomial d ↔
      ∃ (j₀ : Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℂ)
        (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E),
        hE.IsQPolynomialOrder (Equiv.refl (Fin (d + 1))) := by
  classical
  let G := hsym.1.toSimpleGraph (hp.ord_one_ne_i₀ hd) (hsym.isSymm _)
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hsym.1.nonempty_vertex).ne'
  have hdist : ∀ i : Fin (d + 1), ofRealMat X (G.distMatrix i.val) = A (ord i) :=
    hp.distMatrix_toSimpleGraph hd
  constructor
  · rintro ⟨_, _, ER, QR, hER_ne, hER_symm, hER_mul, hER_sum, hER0, hEQ, hpoly⟩
    let E : Fin (d + 1) → Matrix X X ℂ := fun j ↦ ofRealMat X (ER j)
    have hEQ_c : ∀ j, (Fintype.card X : ℂ) • E j =
        ∑ i : Fin (d + 1), (QR i j : ℂ) • A (ord i) := fun j ↦ by
      have hm := congr_arg (ofRealMat X) (hEQ j)
      rw [ofRealMat_smul, Complex.ofReal_natCast, map_sum] at hm
      exact hm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [ofRealMat_smul, hdist])
    have hE_mem : ∀ j, E j ∈ hsym.1.boseMesnerSubmodule := fun j ↦ by
      rw [hsym.1.mem_boseMesnerSubmodule_iff]
      refine ⟨fun r ↦ ((Fintype.card X : ℂ)⁻¹) * (QR (ord.symm r) j : ℂ), ?_⟩
      have hEj := congr_arg (((Fintype.card X : ℂ)⁻¹) • ·) (hEQ_c j)
      rw [smul_smul, inv_mul_cancel₀ hcard_ne, one_smul, Finset.smul_sum] at hEj
      simp_rw [smul_smul] at hEj; rw [← Equiv.sum_comp ord fun r ↦
        (((Fintype.card X : ℂ)⁻¹) * (QR (ord.symm r) j : ℂ)) • A r]; simpa using hEj
    have hE_ne : ∀ j, E j ≠ 0 := fun j h0 ↦ hER_ne j (ofRealMat_injective (by simpa [E] using h0))
    have hE_mul : ∀ j k, E j * E k = if j = k then E j else 0 := fun j k ↦ by
      have hm := congr_arg (ofRealMat X) (hER_mul j k); rw [map_mul] at hm
      split_ifs at hm ⊢ <;> simpa [E] using hm
    have hE_span : Submodule.span ℂ (Set.range E) = hsym.1.boseMesnerSubmodule := by
      have : FiniteDimensional ℂ hsym.1.boseMesnerSubmodule := inferInstance
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr hE_mem))
        (by rw [finrank_span_eq_card (linearIndependent_of_orthogonal_idempotents hE_ne hE_mul),
          hsym.1.finrank_boseMesnerSubmodule, Fintype.card_congr ord])
    have hE : hsym.1.IsPrimitiveIdempotentBasis 0 E :=
      ⟨hE_mem, hE_span, hE_ne, fun j ↦ Matrix.ext fun x y ↦ by
          have hs := congr_fun (congr_fun (hER_symm j) y) x
          simp only [Matrix.conjTranspose_apply, E, ofRealMat_apply, Matrix.map_apply,
            Matrix.transpose_apply] at hs ⊢; rw [Complex.star_def, Complex.conj_ofReal, hs],
        hE_mul, by have hs := congr_arg (ofRealMat X) hER_sum; rwa [map_sum, G.distMatrix_zero,
          map_one] at hs,
        by ext x y; simpa [E, ofRealMat_apply] using
          congr_arg Complex.ofReal (congr_fun (congr_fun hER0 x) y)⟩
    have hQ_eq : ∀ i j : Fin (d + 1), secondEigenmatrix A E (ord i) j = (QR i j : ℂ) :=
      fun i j ↦ by
        have h1 := congr_arg ((Fintype.card X : ℂ) • ·) (hE.idempotent_eq_sum_secondEigenmatrix j)
        rw [smul_smul, mul_inv_cancel₀ hcard_ne, one_smul, ← Equiv.sum_comp ord] at h1
        exact eq_of_sum_smul_eq_drg (hsym.1.linearIndependent.comp ord ord.injective)
          (h1.symm.trans (hEQ_c j)) i
    refine ⟨0, E, hE, ?_⟩
    rw [IsAssociationScheme.IsPrimitiveIdempotentBasis.isQPolynomialOrder_iff]
    refine ⟨rfl, fun _ j ↦ ?_⟩; obtain ⟨qR, hqR_d, hqR_e⟩ := hpoly hd j
    refine ⟨qR.map (algebraMap ℝ ℂ), (Polynomial.natDegree_map_eq_of_injective
      (RingHom.injective (algebraMap ℝ ℂ)) qR).trans hqR_d, fun i ↦ ?_⟩
    dsimp only [Equiv.refl_apply]
    rw [← ord.apply_symm_apply i, hQ_eq (ord.symm i) j, hQ_eq (ord.symm i), hqR_e (ord.symm i)]
    exact (eval_map_ofReal qR _).symm
  · rintro ⟨j₀, E, hE, hQ⟩
    obtain rfl : (0 : Fin (d + 1)) = j₀ :=
      IsAssociationScheme.IsPrimitiveIdempotentBasis.isQPolynomialOrder_j₀ hQ
    let ER : Fin (d + 1) → Matrix X X ℝ := fun j ↦ (E j).map Complex.re
    let QR : Fin (d + 1) → Fin (d + 1) → ℝ := fun i j ↦ (secondEigenmatrix A E (ord i) j).re
    have hE_real : ∀ j, ofRealMat X (ER j) = E j := fun j ↦ Matrix.ext fun x y ↦ Complex.ext rfl
      (hsym.im_apply_eq_zero_of_isIdempotentElem (hE.mem_boseMesner j) (hE.mul_self j) x y).symm
    have hQ_real : ∀ i j, ((QR i j : ℝ) : ℂ) = secondEigenmatrix A E (ord i) j := fun i j ↦
      Complex.ext rfl (hE.im_secondEigenmatrix_eq_zero_of_isSymm hsym (ord i) j).symm
    refine ⟨hp.connected_toSimpleGraph hd, hp.diam_toSimpleGraph hd, ER, QR,
      fun j h0 ↦ hE.ne_zero j (by rw [← hE_real j, h0, map_zero]),
      fun j ↦ Matrix.ext fun x y ↦ congr_arg Complex.re
        ((hsym.isSymm_of_mem_boseMesnerSubmodule (hE.mem_boseMesner j)).apply x y),
      fun j k ↦ ofRealMat_injective (by
        rw [map_mul, hE_real, hE_real, hE.mul_eq]; split_ifs <;> simp [hE_real]),
      ofRealMat_injective (by
        rw [map_sum, Finset.sum_congr rfl fun j _ ↦ hE_real j, hE.sum_eq_one,
          G.distMatrix_zero, map_one]),
      ofRealMat_injective (by
        rw [hE_real, show (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 from rfl, hE.apply_j₀]
        ext; simp [ofRealMat_apply]),
      fun j ↦ ofRealMat_injective (by
        rw [ofRealMat_smul, hE_real, Complex.ofReal_natCast, hE.idempotent_eq_sum_secondEigenmatrix,
          smul_smul, mul_inv_cancel₀ hcard_ne, one_smul, ← Equiv.sum_comp ord, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [ofRealMat_smul, hQ_real, hdist]),
      fun _ j ↦ by
        obtain ⟨q, hq_d, hq_e⟩ := hQ.exists_poly hd j
        obtain ⟨qR, hqR_d, hqR_ev⟩ := exists_real_poly_of_real_eval
          ((hQ.injective_secondEigenmatrix hd).comp ord.injective)
          (fun i ↦ hE.im_secondEigenmatrix_eq_zero_of_isSymm hsym (ord i) _)
          (fun i ↦ hE.im_secondEigenmatrix_eq_zero_of_isSymm hsym (ord i) j)
          (hq_d.symm ▸ j.isLt) fun i ↦ by simpa using hq_e (ord i)
        exact ⟨qR, hqR_d.trans hq_d, hqR_ev⟩⟩

end IsSymmAssociationScheme.IsPPolynomial
