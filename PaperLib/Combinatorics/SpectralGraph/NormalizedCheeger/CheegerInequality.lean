/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger.Basic

/-!
# Normalized Cheeger Inequalities and Complete-Graph Spectral Gaps

This module proves the two-sided normalized Cheeger inequality relating the edge Cheeger constant
`PaperLib.SimpleGraph.edgeCheegerConstant` ($h(G)$) and the second-smallest normalized Laplacian
eigenvalue `PaperLib.SimpleGraph.normLapSecondEigenvalue` ($\nu_2(G)$) on every connected finite
simple graph $G$ with at least two vertices:

1. **Complete-graph spectral gaps**: exact evaluations
   `PaperLib.SimpleGraph.completeGraph_algebraicConnectivity` ($a(K_V) = |V|$) and
   `PaperLib.SimpleGraph.normLapSecondEigenvalue_top` ($\nu_2(K_V) = |V| / (|V| - 1)$) for every
   nontrivial finite vertex type `V`.
2. **Upper normalized Cheeger inequality**:
   `PaperLib.SimpleGraph.Connected.normLapSecondEigenvalue_le_two_mul_edgeCheegerConstant`
   ($\nu_2(G) \le 2\, h(G)$), proved by testing the Rayleigh quotient against a
   degree-orthogonal two-valued cut function supported on an optimal Cheeger cut.
3. **Discrete coarea inequality & Chung's lower normalized Cheeger inequality**:
   - `PaperLib.SimpleGraph.Connected.two_mul_edgeCheegerConstant_mul_sum_degree_le`: discrete
     coarea inequality $2\, h(G) \sum_v \deg_G(v)\, h(v) \le \sum_{u \sim v} |h(u) - h(v)|$
     for nonnegative $h$ with $\mathrm{vol}_G(\{h > 0\}) \le \mathrm{vol}_G(\{h = 0\})$,
     proved by strong induction on $|\{h > 0\}|$.
   - `PaperLib.SimpleGraph.Connected.one_sub_sqrt_one_sub_sq_le_normLapSecondEigenvalue`: Chung's
     sharp radical lower bound $1 - \sqrt{1 - h(G)^2} \le \nu_2(G)$ via positive-part truncation
     of a generalized $\nu_2(G)$-eigenfunction, discrete coarea on $g^2$, and Cauchy--Schwarz.
   - `PaperLib.SimpleGraph.Connected.half_sq_edgeCheegerConstant_lt_normLapSecondEigenvalue`: strict
     quadratic lower bound $h(G)^2 / 2 < \nu_2(G)$.
4. **Concrete `[Nontrivial]` witnesses**: complete evaluations and Cheeger-inequality sharpness
   witnesses on $K_2$ (`⊤ : SimpleGraph (Fin 2)`), $K_3$ (`⊤ : SimpleGraph (Fin 3)`), and $P_3$
   (`SimpleGraph.pathGraph 3`), demonstrating equality in the upper bound on $K_2$ and equality in
   Chung's radical lower bound on $P_3$.

## Main results

- **Complete graphs**: `PaperLib.SimpleGraph.completeGraph_algebraicConnectivity`,
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_top`.
- **Upper Cheeger inequality**:
  `PaperLib.SimpleGraph.Connected.normLapSecondEigenvalue_le_two_mul_edgeCheegerConstant`.
- **Discrete coarea & lower Cheeger inequalities**:
  `PaperLib.SimpleGraph.Connected.two_mul_edgeCheegerConstant_mul_sum_degree_le`,
  `PaperLib.SimpleGraph.Connected.one_sub_sqrt_one_sub_sq_le_normLapSecondEigenvalue`,
  `PaperLib.SimpleGraph.Connected.half_sq_edgeCheegerConstant_lt_normLapSecondEigenvalue`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.cheeger_inequality_top_fin_two`,
  `PaperLib.SimpleGraph.completeGraph_algebraicConnectivity_fin_three`,
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_top_fin_three`,
  `PaperLib.SimpleGraph.edgeCheegerConstant_top_fin_three`,
  `PaperLib.SimpleGraph.cheeger_inequality_top_fin_three`,
  `PaperLib.SimpleGraph.edgeCheegerConstant_pathGraph_three`,
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_pathGraph_three`,
  `PaperLib.SimpleGraph.cheeger_inequality_pathGraph_three`.

## References

- N. Alon and V. D. Milman, *λ₁, isoperimetric inequalities for graphs, and superconcentrators*,
  J. Combin. Theory Ser. B 38 (1985), no. 1, 73–88, DOI 10.1016/0095-8956(85)90092-9.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998,
  DOI 10.1007/978-1-4612-0619-4.
- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics,
  vol. 92, AMS, 1997, DOI 10.1090/cbms/092.
- F. Chung, *Laplacians and the Cheeger inequality for directed graphs*, Ann. Comb. 9 (2005),
  no. 1, 1–19, DOI 10.1007/s00026-005-0237-z.
- B. Mohar, *Isoperimetric numbers of graphs*, J. Combin. Theory Ser. B 47 (1989), no. 3,
  274–291, DOI 10.1016/0095-8956(89)90029-4.
- B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics,
  EMS Press, 2018, DOI 10.4171/188.
-/

public section

open Finset Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Complete-Graph Algebraic Connectivity and Normalized Second Eigenvalue -/

section CompleteGraphs

/-- The algebraic connectivity (Fiedler value) of the complete graph `⊤` on a nontrivial finite
vertex set `V` equals `Fintype.card V`. -/
theorem completeGraph_algebraicConnectivity {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).algebraicConnectivity = Fintype.card V := by
  classical
  have hsum_top : ∀ u : V → ℝ,
      (∑ x : V, ∑ y : V, if (⊤ : SimpleGraph V).Adj x y then (u x - u y) ^ 2 else 0) =
        2 * (Fintype.card V : ℝ) * (∑ x : V, u x ^ 2) - 2 * (∑ x : V, u x) ^ 2 := by
    intro u
    have hite : ∀ x y : V,
        (if (⊤ : SimpleGraph V).Adj x y then (u x - u y) ^ 2 else 0) = (u x - u y) ^ 2 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    calc ∑ x : V, ∑ y : V, (if (⊤ : SimpleGraph V).Adj x y then (u x - u y) ^ 2 else 0)
        = ∑ x : V, ∑ y : V, (u x - u y) ^ 2 :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hite x y
      _ = ∑ x : V, ∑ y : V, (u x ^ 2 - 2 * (u x * u y) + u y ^ 2) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ = 2 * (Fintype.card V : ℝ) * (∑ x : V, u x ^ 2) - 2 * (∑ x : V, u x) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
  obtain ⟨u₀, hu₀1, hu₀0, -⟩ :=
    exists_unit_eigenvector_algebraicConnectivity (⊤ : SimpleGraph V)
  have hset :
      {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
          if (⊤ : SimpleGraph V).Adj x y then (u x - u y) ^ 2 else 0} =
        {(Fintype.card V : ℝ)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu1, hu0, rfl⟩
      rw [hsum_top u, hu1, hu0]
      ring
    · rintro rfl
      refine ⟨u₀, hu₀1, hu₀0, ?_⟩
      rw [hsum_top u₀, hu₀1, hu₀0]
      ring
  rw [algebraicConnectivity_def, hset, csInf_singleton]

/-- The second-smallest normalized Laplacian eigenvalue of the complete graph `⊤` on a nontrivial
finite vertex set `V` equals `Fintype.card V / (Fintype.card V - 1)`. -/
theorem normLapSecondEigenvalue_top {V : Type*} [Fintype V] [Nontrivial V] :
    normLapSecondEigenvalue (⊤ : SimpleGraph V) =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  classical
  have hV : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hk : 1 ≤ Fintype.card V - 1 := by omega
  rw [IsRegularOfDegree.normLapSecondEigenvalue_eq_div (IsRegularOfDegree.top (V := V)) hV hk,
    completeGraph_algebraicConnectivity, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]

end CompleteGraphs

/-! ### 2. Upper Normalized Cheeger Inequality -/

section UpperCheeger

/-- Upper normalized Cheeger inequality: on any connected finite simple graph `G` with at least two
vertices, the second-smallest normalized Laplacian eigenvalue satisfies `ν₂(G) ≤ 2 * h(G)`. -/
theorem Connected.normLapSecondEigenvalue_le_two_mul_edgeCheegerConstant
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    normLapSecondEigenvalue G ≤ 2 * edgeCheegerConstant G := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S, hS, hSc, hEq⟩ := exists_finset_cheegerCutRatio_eq_edgeCheegerConstant G hV
  set a : ℝ := (volume G S : ℝ)
  set b : ℝ := (volume G Sᶜ : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (Connected.volume_pos_of_nonempty hconn hS)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (Connected.volume_pos_of_nonempty hconn hSc)
  let f : V → ℝ := fun v ↦ if v ∈ S then b else -a
  have hf_S : ∑ v ∈ S, (G.degree v : ℝ) * f v = a * b := by
    calc ∑ v ∈ S, (G.degree v : ℝ) * f v
        = ∑ v ∈ S, (G.degree v : ℝ) * b :=
          Finset.sum_congr rfl fun v hv ↦ by simp [f, hv]
      _ = (∑ v ∈ S, (G.degree v : ℝ)) * b := by rw [← Finset.sum_mul]
      _ = a * b := by rw [← Nat.cast_sum, ← volume_def G S]
  have hf_Sc : ∑ v ∈ Sᶜ, (G.degree v : ℝ) * f v = -(b * a) := by
    calc ∑ v ∈ Sᶜ, (G.degree v : ℝ) * f v
        = ∑ v ∈ Sᶜ, (G.degree v : ℝ) * (-a) :=
          Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv]
      _ = (∑ v ∈ Sᶜ, (G.degree v : ℝ)) * (-a) := by rw [← Finset.sum_mul]
      _ = -(b * a) := by rw [← Nat.cast_sum, ← volume_def G Sᶜ]; ring
  have hf_orth : ∑ v : V, (G.degree v : ℝ) * f v = 0 := by
    rw [← Finset.sum_add_sum_compl S (fun v ↦ (G.degree v : ℝ) * f v), hf_S, hf_Sc]
    ring
  have hf_sq : ∑ v : V, (G.degree v : ℝ) * f v ^ 2 = a * b * (a + b) := by
    have h1 : ∑ v ∈ S, (G.degree v : ℝ) * f v ^ 2 = a * b ^ 2 := by
      calc ∑ v ∈ S, (G.degree v : ℝ) * f v ^ 2
          = ∑ v ∈ S, (G.degree v : ℝ) * b ^ 2 :=
            Finset.sum_congr rfl fun v hv ↦ by simp [f, hv]
        _ = (∑ v ∈ S, (G.degree v : ℝ)) * b ^ 2 := by rw [← Finset.sum_mul]
        _ = a * b ^ 2 := by rw [← Nat.cast_sum, ← volume_def G S]
    have h2 : ∑ v ∈ Sᶜ, (G.degree v : ℝ) * f v ^ 2 = b * a ^ 2 := by
      calc ∑ v ∈ Sᶜ, (G.degree v : ℝ) * f v ^ 2
          = ∑ v ∈ Sᶜ, (G.degree v : ℝ) * a ^ 2 :=
            Finset.sum_congr rfl fun v hv ↦ by simp [f, Finset.mem_compl.mp hv]
        _ = (∑ v ∈ Sᶜ, (G.degree v : ℝ)) * a ^ 2 := by rw [← Finset.sum_mul]
        _ = b * a ^ 2 := by rw [← Nat.cast_sum, ← volume_def G Sᶜ]
    rw [← Finset.sum_add_sum_compl S (fun v ↦ (G.degree v : ℝ) * f v ^ 2), h1, h2]
    ring
  have hf_quad :
      f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = ((G.edgeBoundaryFinset S).card : ℝ) * (a + b) ^ 2 := by
    rw [G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset f]
    let term : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun u v ↦ by ring⟩
    have hterm_mem : ∀ e ∈ G.edgeFinset,
        term e = if e ∈ G.edgeBoundaryFinset S then (a + b) ^ 2 else 0 := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        change (f u - f v) ^ 2 =
          if s(u, v) ∈ G.edgeBoundaryFinset S then (a + b) ^ 2 else 0
        by_cases hbd : s(u, v) ∈ G.edgeBoundaryFinset S
        · simp only [hbd, ↓reduceIte]
          obtain ⟨_, (⟨hu, hv⟩ | ⟨hv, hu⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp hbd
          · simp only [f, hu, hv, ↓reduceIte]; ring
          · simp only [f, hu, hv, ↓reduceIte]; ring
        · simp only [hbd, ↓reduceIte]
          rw [mem_edgeBoundaryFinset_iff, not_and] at hbd
          have hnc : ¬ s(u, v).Crosses (S : Set V) := hbd (mem_edgeFinset.mp he)
          rw [Sym2.crosses_mk_iff] at hnc
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
          · simp only [f, hu, hv, ↓reduceIte]; ring
          · exact False.elim (hnc (Or.inl ⟨hu, hv⟩))
          · exact False.elim (hnc (Or.inr ⟨hv, hu⟩))
          · simp only [f, hu, hv, ↓reduceIte]; ring
    have hsub : G.edgeBoundaryFinset S ⊆ G.edgeFinset := fun e he ↦
      mem_edgeFinset.mpr (mem_edgeBoundaryFinset_iff.mp he).1
    calc ∑ e ∈ G.edgeFinset, term e
        = ∑ e ∈ G.edgeFinset, if e ∈ G.edgeBoundaryFinset S then (a + b) ^ 2 else 0 :=
          Finset.sum_congr rfl hterm_mem
      _ = ∑ e ∈ G.edgeBoundaryFinset S, (a + b) ^ 2 := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      _ = ((G.edgeBoundaryFinset S).card : ℝ) * (a + b) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hray := Connected.normLapSecondEigenvalue_mul_sum_degree_sq_le hconn hV f hf_orth
  rw [hf_sq, hf_quad] at hray
  have hmin_pos : 0 < min a b := lt_min ha_pos hb_pos
  have hcut : ((G.edgeBoundaryFinset S).card : ℝ) = edgeCheegerConstant G * min a b := by
    have hratio : cheegerCutRatio G S = ((G.edgeBoundaryFinset S).card : ℝ) / min a b := by
      rw [cheegerCutRatio_def, ← Nat.cast_min]
    rw [← hEq, hratio, div_mul_cancel₀ _ hmin_pos.ne']
  have hmin_prod : min a b * (a + b) ≤ 2 * (a * b) := by
    nlinarith [min_le_left a b, min_le_right a b]
  have hcheeger_nn : 0 ≤ edgeCheegerConstant G := edgeCheegerConstant_nonneg G
  have hupper :
      ((G.edgeBoundaryFinset S).card : ℝ) * (a + b) ^ 2 ≤
        (2 * edgeCheegerConstant G) * (a * b * (a + b)) := by
    calc ((G.edgeBoundaryFinset S).card : ℝ) * (a + b) ^ 2
        = edgeCheegerConstant G * (min a b * (a + b)) * (a + b) := by
          rw [hcut]; ring
      _ ≤ edgeCheegerConstant G * (2 * (a * b)) * (a + b) := by
          gcongr
      _ = (2 * edgeCheegerConstant G) * (a * b * (a + b)) := by ring
  have hden_pos : 0 < a * b * (a + b) := mul_pos (mul_pos ha_pos hb_pos) (add_pos ha_pos hb_pos)
  exact le_of_mul_le_mul_right (hray.trans hupper) hden_pos

end UpperCheeger

/-! ### 3. Discrete Coarea and Chung's Lower Normalized Cheeger Inequality -/

section LowerCheeger

/-- Discrete coarea inequality for graph volume: if `h : V → ℝ` is nonnegative and its positive
support `S₀ = {v | 0 < h v}` satisfies `volume G S₀ ≤ volume G S₀ᶜ`, then
`2 * h(G) * ∑ v, deg_G(v) * h(v) ≤ ∑_{u ~ v} |h(u) - h(v)|`. -/
theorem Connected.two_mul_edgeCheegerConstant_mul_sum_degree_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) {h : V → ℝ} (hh_nonneg : ∀ v, 0 ≤ h v)
    (hvol : volume G (Finset.univ.filter fun v ↦ 0 < h v) ≤
      volume G (Finset.univ.filter fun v ↦ 0 < h v)ᶜ) :
    2 * edgeCheegerConstant G * ∑ v : V, (G.degree v : ℝ) * h v ≤
      ∑ u : V, ∑ v : V, if G.Adj u v then |h u - h v| else 0 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  suffices key : ∀ (n : ℕ) (h : V → ℝ),
      (Finset.univ.filter fun v ↦ 0 < h v).card = n → (∀ v, 0 ≤ h v) →
      volume G (Finset.univ.filter fun v ↦ 0 < h v) ≤
        volume G (Finset.univ.filter fun v ↦ 0 < h v)ᶜ →
      2 * edgeCheegerConstant G * ∑ v : V, (G.degree v : ℝ) * h v ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then |h u - h v| else 0 from
    key _ h rfl hh_nonneg hvol
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h hcard hh_nonneg hvol
    set S₀ : Finset V := Finset.univ.filter fun v ↦ 0 < h v
    by_cases hS₀ : S₀.Nonempty
    · let m : ℝ := (S₀.image h).min' (hS₀.image h)
      obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS₀.image h))
      have hm_eq : h v₀ = m := hv₀_eq
      have hm_pos : 0 < m := by
        rw [← hm_eq]
        exact (Finset.mem_filter.mp hv₀_mem).2
      have hm_le : ∀ v ∈ S₀, m ≤ h v := fun v hv ↦
        Finset.min'_le _ _ (Finset.mem_image_of_mem h hv)
      have hh_zero_out : ∀ v ∉ S₀, h v = 0 := fun v hv ↦ by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
        exact le_antisymm hv (hh_nonneg v)
      let h' : V → ℝ := fun v ↦ max (h v - m) 0
      have hh'_nonneg : ∀ v : V, 0 ≤ h' v := fun v ↦ le_max_right _ _
      have hh_split : ∀ v : V, h v = h' v + if v ∈ S₀ then m else 0 := fun v ↦ by
        by_cases hv : v ∈ S₀
        · have hsub : 0 ≤ h v - m := sub_nonneg.mpr (hm_le v hv)
          simp only [h', max_eq_left hsub, hv, ↓reduceIte]
          ring
        · have hv0 : h v = 0 := hh_zero_out v hv
          have hsub : h v - m ≤ 0 := by linarith
          simp only [h', max_eq_right hsub, hv, ↓reduceIte, hv0, zero_add]
      have hdiff_split : ∀ u v : V,
          |h u - h v| = |h' u - h' v| + if (u ∈ S₀ ↔ v ∈ S₀) then 0 else m := fun u v ↦ by
        by_cases hu : u ∈ S₀ <;> by_cases hv : v ∈ S₀
        · simp [hh_split u, hh_split v, hu, hv]
        · have hv' : h' v = 0 := by
            have : h v = 0 := hh_zero_out v hv
            simp [h', this, hm_pos.le]
          rw [hh_split u, hh_split v]
          simp only [hu, hv, hv', true_iff, ↓reduceIte, add_zero, sub_zero]
          rw [abs_of_nonneg (add_nonneg (hh'_nonneg u) hm_pos.le), abs_of_nonneg (hh'_nonneg u)]
        · have hu' : h' u = 0 := by
            have : h u = 0 := hh_zero_out u hu
            simp [h', this, hm_pos.le]
          rw [hh_split u, hh_split v]
          simp only [hu, hv, hu', false_iff, not_true_eq_false, ↓reduceIte, zero_add, zero_sub,
            abs_neg]
          rw [abs_of_nonneg (add_nonneg (hh'_nonneg v) hm_pos.le), abs_of_nonneg (hh'_nonneg v)]
        · simp [hh_split u, hh_split v, hu, hv]
      set S₁ : Finset V := Finset.univ.filter fun v ↦ 0 < h' v
      have hS₁_sub : S₁ ⊆ S₀ := fun v hv ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, h'] at hv
        have hlt : 0 < h v - m := by
          rcases lt_max_iff.mp hv with h1 | h1
          · exact h1
          · linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by linarith⟩
      have hv₀_nmem : v₀ ∉ S₁ := by
        simp [S₁, h', hm_eq]
      have hS₁_lt : S₁.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hS₁_sub, fun heq ↦ hv₀_nmem (heq ▸ hv₀_mem)⟩)
      have hvol₁ : volume G S₁ ≤ volume G S₁ᶜ :=
        (volume_mono G hS₁_sub).trans
          (hvol.trans (volume_mono G (Finset.compl_subset_compl.mpr hS₁_sub)))
      have hih := ih S₁.card hS₁_lt h' rfl hh'_nonneg hvol₁
      have hlhs_eq :
          ∑ v : V, (G.degree v : ℝ) * h v =
            (∑ v : V, (G.degree v : ℝ) * h' v) + m * (volume G S₀ : ℝ) := by
        calc ∑ v : V, (G.degree v : ℝ) * h v
            = ∑ v : V, ((G.degree v : ℝ) * h' v +
                (G.degree v : ℝ) * (if v ∈ S₀ then m else 0)) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [hh_split v, mul_add]
          _ = (∑ v : V, (G.degree v : ℝ) * h' v) +
                ∑ v : V, (G.degree v : ℝ) * (if v ∈ S₀ then m else 0) := Finset.sum_add_distrib
          _ = (∑ v : V, (G.degree v : ℝ) * h' v) + m * (volume G S₀ : ℝ) := by
              congr 1
              have hS₀_sum :
                  ∑ v : V, (G.degree v : ℝ) * (if v ∈ S₀ then m else 0) =
                    ∑ v ∈ S₀, (G.degree v : ℝ) * m := by
                calc ∑ v : V, (G.degree v : ℝ) * (if v ∈ S₀ then m else 0)
                    = ∑ v : V, (if v ∈ S₀ then (G.degree v : ℝ) * m else 0) :=
                      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
                  _ = ∑ v ∈ S₀, (G.degree v : ℝ) * m := by
                      rw [Finset.sum_ite_mem, Finset.univ_inter]
              rw [hS₀_sum, ← Finset.sum_mul, ← Nat.cast_sum, ← volume_def G S₀, mul_comm]
      have hcross_S₀ :
          ∑ u ∈ S₀, ∑ v : V,
            (if G.Adj u v then (if (u ∈ S₀ ↔ v ∈ S₀) then (0 : ℝ) else m) else 0) =
              ((G.edgeBoundaryFinset S₀).card : ℝ) * m := by
        have hinner : ∀ u ∈ S₀,
            ∑ v : V, (if G.Adj u v then (if (u ∈ S₀ ↔ v ∈ S₀) then (0 : ℝ) else m) else 0) =
              ((G.neighborFinset u \ S₀).card : ℝ) * m := fun u hu ↦ by
          have hite : ∀ v : V,
              (if G.Adj u v then (if (u ∈ S₀ ↔ v ∈ S₀) then (0 : ℝ) else m) else 0) =
                if v ∈ G.neighborFinset u \ S₀ then m else 0 := fun v ↦ by
            by_cases hadj : G.Adj u v <;> by_cases hv : v ∈ S₀ <;>
              simp [hadj, hu, hv, Finset.mem_sdiff, G.mem_neighborFinset]
          rw [Finset.sum_congr rfl fun v _ ↦ hite v, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Nat.cast_sum,
          ← G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff S₀]
      have hcross_S₀c :
          ∑ u ∈ S₀ᶜ, ∑ v : V,
            (if G.Adj u v then (if (u ∈ S₀ ↔ v ∈ S₀) then (0 : ℝ) else m) else 0) =
              ((G.edgeBoundaryFinset S₀).card : ℝ) * m := by
        have hinner : ∀ u ∈ S₀ᶜ,
            ∑ v : V, (if G.Adj u v then (if (u ∈ S₀ ↔ v ∈ S₀) then (0 : ℝ) else m) else 0) =
              ((G.neighborFinset u \ S₀ᶜ).card : ℝ) * m := fun u hu ↦ by
          have hu' : u ∉ S₀ := Finset.mem_compl.mp hu
          have hite : ∀ v : V,
              (if G.Adj u v then (if (u ∈ S₀ ↔ v ∈ S₀) then (0 : ℝ) else m) else 0) =
                if v ∈ G.neighborFinset u \ S₀ᶜ then m else 0 := fun v ↦ by
            by_cases hadj : G.Adj u v <;> by_cases hv : v ∈ S₀ <;>
              simp [hadj, hu', hv, G.mem_neighborFinset]
          rw [Finset.sum_congr rfl fun v _ ↦ hite v, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Nat.cast_sum,
          ← G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff S₀ᶜ,
          G.edgeBoundaryFinset_compl S₀]
      have hrhs_eq :
          ∑ u : V, ∑ v : V, (if G.Adj u v then |h u - h v| else 0) =
            (∑ u : V, ∑ v : V, if G.Adj u v then |h' u - h' v| else 0) +
              2 * m * ((G.edgeBoundaryFinset S₀).card : ℝ) := by
        calc ∑ u : V, ∑ v : V, (if G.Adj u v then |h u - h v| else 0)
            = ∑ u : V, ∑ v : V, ((if G.Adj u v then |h' u - h' v| else 0) +
                (if G.Adj u v then (if (u ∈ S₀ ↔ v ∈ S₀) then (0 : ℝ) else m) else 0)) := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases hadj : G.Adj u v
              · simp [hadj, hdiff_split u v]
              · simp [hadj]
          _ = (∑ u : V, ∑ v : V, if G.Adj u v then |h' u - h' v| else 0) +
                ∑ u : V, ∑ v : V,
                  if G.Adj u v then (if (u ∈ S₀ ↔ v ∈ S₀) then (0 : ℝ) else m) else 0 := by
              simp only [Finset.sum_add_distrib]
          _ = (∑ u : V, ∑ v : V, if G.Adj u v then |h' u - h' v| else 0) +
                2 * m * ((G.edgeBoundaryFinset S₀).card : ℝ) := by
              congr 1
              rw [← Finset.sum_add_sum_compl S₀, hcross_S₀, hcross_S₀c]
              ring
      have hvolS₀_pos : 0 < volume G S₀ := Connected.volume_pos_of_nonempty hconn hS₀
      have hS₀c : S₀ᶜ.Nonempty := by
        refine Finset.nonempty_iff_ne_empty.mpr fun h_empty ↦ ?_
        have h0 : volume G S₀ᶜ = 0 := by rw [h_empty, volume_empty]
        omega
      have hcheeger_step :
          edgeCheegerConstant G * (volume G S₀ : ℝ) ≤ ((G.edgeBoundaryFinset S₀).card : ℝ) := by
        have hle := edgeCheegerConstant_le_cheegerCutRatio G hS₀ hS₀c
        rw [cheegerCutRatio_def, min_eq_left (Nat.cast_le.mpr hvol)] at hle
        have hpos_r : (0 : ℝ) < (volume G S₀ : ℝ) := Nat.cast_pos.mpr hvolS₀_pos
        exact (le_div_iff₀ hpos_r).mp hle
      have hm_step :
          2 * edgeCheegerConstant G * (m * (volume G S₀ : ℝ)) ≤
            2 * m * ((G.edgeBoundaryFinset S₀).card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hcheeger_step (by linarith : 0 ≤ 2 * m)
        linarith
      rw [hlhs_eq, hrhs_eq]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS₀
      have hh0 : ∀ v : V, h v = 0 := fun v ↦ by
        have hmem : v ∉ S₀ := hS₀ ▸ Finset.notMem_empty v
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
        exact le_antisymm hmem (hh_nonneg v)
      simp [hh0]

private lemma lapMatrix_mulVec_posPart_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : V → ℝ} {ν : ℝ}
    (hf : G.lapMatrix ℝ *ᵥ f = ν • fun v ↦ (G.degree v : ℝ) * f v) :
    let g : V → ℝ := fun v ↦ max (f v) 0
    g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) ≤ ν * ∑ u : V, (G.degree u : ℝ) * g u ^ 2 := by
  intro g
  simp only [dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hu : 0 < f u
  · have hgu : g u = f u := max_eq_left hu.le
    have hmul : (G.lapMatrix ℝ *ᵥ g) u ≤ (G.lapMatrix ℝ *ᵥ f) u := by
      rw [G.lapMatrix_mulVec_apply', G.lapMatrix_mulVec_apply']
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hgv : f v ≤ g v := le_max_left _ _
      linarith
    have hfeig : (G.lapMatrix ℝ *ᵥ f) u = ν * ((G.degree u : ℝ) * f u) := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hf u
    have hstep := mul_le_mul_of_nonneg_left (hmul.trans_eq hfeig) (by linarith : 0 ≤ g u)
    refine hstep.trans_eq ?_
    rw [hgu]
    ring
  · have hgu : g u = 0 := max_eq_right (not_lt.mp hu)
    simp [hgu]

/-- Chung's lower normalized Cheeger inequality (sharp radical form): on every connected finite
simple graph `G` with `2 ≤ Fintype.card V`, `1 - √(1 - h(G)^2) ≤ ν₂(G)`. -/
theorem Connected.one_sub_sqrt_one_sub_sq_le_normLapSecondEigenvalue
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    1 - Real.sqrt (1 - edgeCheegerConstant G ^ 2) ≤ normLapSecondEigenvalue G := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨f₀, hf₀_ne, hf₀_orth, hf₀_eig⟩ :=
    Connected.exists_eigenfunction_normLapSecondEigenvalue hconn hV
  set S_pos₀ : Finset V := Finset.univ.filter fun v ↦ 0 < f₀ v
  obtain ⟨f, hf_ne, hf_orth, hf_eig, hf_vol⟩ :
      ∃ f : V → ℝ, f ≠ 0 ∧ ∑ v : V, (G.degree v : ℝ) * f v = 0 ∧
        G.lapMatrix ℝ *ᵥ f = normLapSecondEigenvalue G • (fun v ↦ (G.degree v : ℝ) * f v) ∧
        volume G (Finset.univ.filter fun v ↦ 0 < f v) ≤
          volume G (Finset.univ.filter fun v ↦ 0 < f v)ᶜ := by
    by_cases hle : volume G S_pos₀ ≤ volume G S_pos₀ᶜ
    · exact ⟨f₀, hf₀_ne, hf₀_orth, hf₀_eig, hle⟩
    · refine ⟨-f₀, neg_ne_zero.mpr hf₀_ne, ?_, ?_, ?_⟩
      · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hf₀_orth, neg_zero]
      · rw [Matrix.mulVec_neg, hf₀_eig, ← smul_neg]
        congr 1; ext v; simp [mul_neg]
      · set S_neg₀ : Finset V := Finset.univ.filter fun v ↦ 0 < (-f₀) v
        have hsub1 : S_neg₀ ⊆ S_pos₀ᶜ := fun v hv ↦ by
          simp only [S_neg₀, S_pos₀, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
            true_and, Pi.neg_apply, neg_pos, not_lt] at hv ⊢
          exact hv.le
        have hsub2 : S_pos₀ ⊆ S_neg₀ᶜ := fun v hv ↦ by
          simp only [S_neg₀, S_pos₀, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
            true_and, Pi.neg_apply, neg_pos, not_lt] at hv ⊢
          exact hv.le
        have h1 : volume G S_neg₀ ≤ volume G S_pos₀ᶜ := volume_mono G hsub1
        have h2 : volume G S_pos₀ ≤ volume G S_neg₀ᶜ := volume_mono G hsub2
        omega
  let g : V → ℝ := fun v ↦ max (f v) 0
  have hdeg_pos : ∀ v : V, 0 < (G.degree v : ℝ) := fun v ↦
    Nat.cast_pos.mpr (hconn.preconnected.degree_pos_of_nontrivial v)
  have hex_pos : ∃ u₀ : V, 0 < g u₀ := by
    by_contra hnone; push Not at hnone
    have hf_nonpos : ∀ v : V, f v ≤ 0 := fun v ↦ le_trans (le_max_left _ _) (hnone v)
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hf_ne
    have hv₀_lt : f v₀ < 0 := lt_of_le_of_ne (hf_nonpos v₀) hv₀
    have hsum_lt : ∑ v : V, (G.degree v : ℝ) * f v < 0 :=
      (Finset.sum_lt_sum (fun v _ ↦ mul_nonpos_of_nonneg_of_nonpos (hdeg_pos v).le (hf_nonpos v))
        ⟨v₀, Finset.mem_univ v₀, mul_neg_of_pos_of_neg (hdeg_pos v₀) hv₀_lt⟩).trans_eq
        (by simp)
    exact hsum_lt.ne hf_orth
  have hex_zero : ∃ w₀ : V, g w₀ = 0 := by
    by_contra hnone; push Not at hnone
    have hg_pos : ∀ v : V, 0 < g v := fun v ↦
      lt_of_le_of_ne (le_max_right _ _) (Ne.symm (hnone v))
    have hf_pos : ∀ v : V, 0 < f v := fun v ↦ by
      by_contra hle; push Not at hle
      exact (hg_pos v).ne' (max_eq_right hle)
    obtain ⟨u₀⟩ := hconn.nonempty
    have hsum_pos : 0 < ∑ v : V, (G.degree v : ℝ) * f v :=
      Finset.sum_pos (fun v _ ↦ mul_pos (hdeg_pos v) (hf_pos v)) ⟨u₀, Finset.mem_univ u₀⟩
    exact hsum_pos.ne' hf_orth
  obtain ⟨u₀, hu₀⟩ := hex_pos
  obtain ⟨w₀, hw₀⟩ := hex_zero
  set D : ℝ := ∑ u : V, (G.degree u : ℝ) * g u ^ 2
  have hD_pos : 0 < D :=
    Finset.sum_pos' (fun v _ ↦ mul_nonneg (hdeg_pos v).le (sq_nonneg _))
      ⟨u₀, Finset.mem_univ u₀, mul_pos (hdeg_pos u₀) (sq_pos_of_pos hu₀)⟩
  have hquad_pos : 0 < g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) := by
    have hnn : 0 ≤ g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) := by
      simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg g
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
    have hconst := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ g).mp
      (by simpa [Matrix.toLinearMap₂'_apply'] using h0)
    have heq := hconst u₀ w₀ (hconn u₀ w₀)
    linarith
  have hquad_le : g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) ≤ normLapSecondEigenvalue G * D :=
    lapMatrix_mulVec_posPart_le G hf_eig
  set R : ℝ := (g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g)) / D
  have hR_pos : 0 < R := div_pos hquad_pos hD_pos
  have hR_le : R ≤ normLapSecondEigenvalue G := (div_le_iff₀ hD_pos).mpr hquad_le
  have hfilter_eq :
      (Finset.univ.filter fun v ↦ 0 < g v ^ 2) = Finset.univ.filter fun v ↦ 0 < f v := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    constructor
    · intro hv
      by_contra hle; push Not at hle
      simp [max_eq_right hle] at hv
    · intro hv
      rw [max_eq_left hv.le]
      exact sq_pos_of_pos hv
  have hcoarea :
      2 * edgeCheegerConstant G * D ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then |g u ^ 2 - g v ^ 2| else 0 := by
    have hco := Connected.two_mul_edgeCheegerConstant_mul_sum_degree_le hconn hV
      (h := fun v ↦ g v ^ 2) (fun v ↦ sq_nonneg _) (by simpa only [hfilter_eq] using hf_vol)
    exact hco
  set A : ℝ := ∑ u : V, ∑ v : V, if G.Adj u v then (g u - g v) ^ 2 else 0
  set B : ℝ := ∑ u : V, ∑ v : V, if G.Adj u v then (g u + g v) ^ 2 else 0
  have hA_eq : A = 2 * R * D := by
    have hhalf := G.dotProduct_lapMatrix_mulVec_eq_half_sum g
    have hRD : R * D = g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) := div_mul_cancel₀ _ hD_pos.ne'
    change g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) = 2⁻¹ * A at hhalf
    linarith
  have hAB_eq : A + B = 4 * D := by
    have hpair :
        A + B = 2 * (∑ u : V, ∑ v : V, if G.Adj u v then g u ^ 2 else 0) +
          2 * (∑ u : V, ∑ v : V, if G.Adj u v then g v ^ 2 else 0) := by
      simp only [A, B, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    have hsymm :
        ∑ u : V, ∑ v : V, (if G.Adj u v then g v ^ 2 else 0) =
          ∑ u : V, ∑ v : V, (if G.Adj u v then g u ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp [G.adj_comm]
    have hsingle :
        ∑ u : V, ∑ v : V, (if G.Adj u v then g u ^ 2 else 0) = D := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hite : ∀ v : V, (if G.Adj u v then g u ^ 2 else 0) =
          (if G.Adj u v then (1 : ℝ) else 0) * g u ^ 2 := fun v ↦ by split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_mul, ← G.degree_eq_sum_if_adj]
    rw [hpair, hsymm, hsingle]
    ring
  have hB_eq : B = 2 * (2 - R) * D := by linarith
  have hCS :
      (∑ u : V, ∑ v : V, if G.Adj u v then |g u ^ 2 - g v ^ 2| else 0) ^ 2 ≤ A * B := by
    let p : V × V → ℝ := fun e ↦ if G.Adj e.1 e.2 then |g e.1 - g e.2| else 0
    let q : V × V → ℝ := fun e ↦ if G.Adj e.1 e.2 then |g e.1 + g e.2| else 0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
    have hpq :
        ∑ e : V × V, p e * q e =
          ∑ u : V, ∑ v : V, if G.Adj u v then |g u ^ 2 - g v ^ 2| else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v
      · simp only [p, q, hadj, ↓reduceIte, ← abs_mul]
        congr 1; ring
      · simp [p, q, hadj]
    have hp2 : ∑ e : V × V, p e ^ 2 = A := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v <;> simp [p, hadj, sq_abs]
    have hq2 : ∑ e : V × V, q e ^ 2 = B := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v <;> simp [q, hadj, sq_abs]
    rwa [hpq, hp2, hq2] at hcs
  have hcoarea_sq :
      (2 * edgeCheegerConstant G * D) ^ 2 ≤
        (∑ u : V, ∑ v : V, if G.Adj u v then |g u ^ 2 - g v ^ 2| else 0) ^ 2 := by
    have hnn : 0 ≤ 2 * edgeCheegerConstant G * D :=
      mul_nonneg (mul_nonneg (by norm_num) (edgeCheegerConstant_nonneg G)) hD_pos.le
    nlinarith
  have hmain_sq : 4 * edgeCheegerConstant G ^ 2 * D ^ 2 ≤ 4 * R * (2 - R) * D ^ 2 := by
    calc 4 * edgeCheegerConstant G ^ 2 * D ^ 2
        = (2 * edgeCheegerConstant G * D) ^ 2 := by ring
      _ ≤ (∑ u : V, ∑ v : V, if G.Adj u v then |g u ^ 2 - g v ^ 2| else 0) ^ 2 := hcoarea_sq
      _ ≤ A * B := hCS
      _ = 4 * R * (2 - R) * D ^ 2 := by rw [hA_eq, hB_eq]; ring
  have hD2_pos : 0 < 4 * D ^ 2 := by positivity
  have hquad_ineq : edgeCheegerConstant G ^ 2 ≤ R * (2 - R) :=
    le_of_mul_le_mul_right (by linarith) hD2_pos
  have hsq_le : (1 - R) ^ 2 ≤ 1 - edgeCheegerConstant G ^ 2 := by linarith
  have hsqrt_le : 1 - R ≤ Real.sqrt (1 - edgeCheegerConstant G ^ 2) := by
    calc 1 - R ≤ |1 - R| := le_abs_self _
      _ = Real.sqrt ((1 - R) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (1 - edgeCheegerConstant G ^ 2) := Real.sqrt_le_sqrt hsq_le
  linarith

/-- Chung's lower normalized Cheeger inequality (strict quadratic form): on every connected finite
simple graph `G` with `2 ≤ Fintype.card V`, `h(G)^2 / 2 < ν₂(G)`. -/
theorem Connected.half_sq_edgeCheegerConstant_lt_normLapSecondEigenvalue
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    edgeCheegerConstant G ^ 2 / 2 < normLapSecondEigenvalue G := by
  have hpos : 0 < edgeCheegerConstant G := Connected.edgeCheegerConstant_pos hconn hV
  have hle : edgeCheegerConstant G ≤ 1 := edgeCheegerConstant_le_one G
  have h1 : 0 ≤ 1 - edgeCheegerConstant G ^ 2 := by nlinarith
  have hlt1 : 1 - edgeCheegerConstant G ^ 2 < 1 := by nlinarith
  set s : ℝ := Real.sqrt (1 - edgeCheegerConstant G ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h1 hlt1
  have hs_sq : s ^ 2 = 1 - edgeCheegerConstant G ^ 2 := Real.sq_sqrt h1
  have hlow := Connected.one_sub_sqrt_one_sub_sq_le_normLapSecondEigenvalue hconn hV
  have hstrict : edgeCheegerConstant G ^ 2 / 2 < 1 - s := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hs_lt)]
  exact hstrict.trans_le hlow

end LowerCheeger

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Cheeger-inequality witness on `K₂ = (⊤ : SimpleGraph (Fin 2))`: both lower bounds hold
strictly (`1/2 < 2`) and the upper Cheeger bound `ν₂(K₂) = 2 * h(K₂) = 2` is attained with
equality. -/
theorem cheeger_inequality_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity = 2 ∧
      normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 2)) = 2 ∧
      1 - Real.sqrt (1 - edgeCheegerConstant (⊤ : SimpleGraph (Fin 2)) ^ 2) ≤
        normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 2)) ∧
      edgeCheegerConstant (⊤ : SimpleGraph (Fin 2)) ^ 2 / 2 <
        normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 2)) ∧
      normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 2)) =
        2 * edgeCheegerConstant (⊤ : SimpleGraph (Fin 2)) := by
  have ha : (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity = 2 := by
    simpa using completeGraph_algebraicConnectivity (V := Fin 2)
  have hnu : normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 2)) = 2 := by
    rw [normLapSecondEigenvalue_top (V := Fin 2)]
    norm_num
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := connected_top
  refine ⟨ha, hnu,
    Connected.one_sub_sqrt_one_sub_sq_le_normLapSecondEigenvalue hconn (by simp),
    Connected.half_sq_edgeCheegerConstant_lt_normLapSecondEigenvalue hconn (by simp), ?_⟩
  rw [hnu, edgeCheegerConstant_top_fin_two]
  norm_num

/-- On `Fin 3`, the complete graph `K₃` has algebraic connectivity `3`. -/
theorem completeGraph_algebraicConnectivity_fin_three :
    (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 := by
  simpa using completeGraph_algebraicConnectivity (V := Fin 3)

/-- On `Fin 3`, the complete graph `K₃` has second-smallest normalized Laplacian eigenvalue `3 / 2`.
-/
theorem normLapSecondEigenvalue_top_fin_three :
    normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 3)) = 3 / 2 := by
  rw [normLapSecondEigenvalue_top (V := Fin 3)]
  norm_num

/-- On `Fin 3`, the complete graph `K₃` has edge Cheeger constant `1`. -/
theorem edgeCheegerConstant_top_fin_three :
    edgeCheegerConstant (⊤ : SimpleGraph (Fin 3)) = 1 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hV : 2 ≤ Fintype.card (Fin 3) := by simp
  obtain ⟨S, hS, hSc, hEq⟩ := exists_finset_cheegerCutRatio_eq_edgeCheegerConstant G hV
  rw [← hEq]
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hcardc_pos : 0 < Sᶜ.card := Finset.card_pos.mpr hSc
  have hsum : S.card + Sᶜ.card = 3 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hsingleton : ∀ u : Fin 3, cheegerCutRatio G {u} = 1 := fun u ↦ by
    have hvol_sing : volume G {u} = 2 := by
      rw [volume_singleton]
      exact IsRegularOfDegree.top.degree_eq u
    have hvol_compl : volume G ({u} : Finset (Fin 3))ᶜ = 4 := by
      have htot : volume G {u} + volume G ({u} : Finset (Fin 3))ᶜ = volume G Finset.univ :=
        volume_add_volume_compl G {u}
      have huniv : volume G Finset.univ = 6 := by
        rw [volume_univ]
        decide
      omega
    have hbd : (G.edgeBoundaryFinset {u}).card = 2 := by
      rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_singleton]
      fin_cases u <;> decide
    rw [cheegerCutRatio_def, hvol_sing, hvol_compl, hbd]
    norm_num
  rcases (by omega : S.card = 1 ∨ Sᶜ.card = 1) with h1 | h1c
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    exact hsingleton u
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1c
    rw [← cheegerCutRatio_compl G S, hu]
    exact hsingleton u

/-- Cheeger-inequality witness on `K₃ = (⊤ : SimpleGraph (Fin 3))`: all three Cheeger bounds hold
strictly (`1/2 < 1 < 3/2 < 2`). -/
theorem cheeger_inequality_top_fin_three :
    1 - Real.sqrt (1 - edgeCheegerConstant (⊤ : SimpleGraph (Fin 3)) ^ 2) <
      normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 3)) ∧
      edgeCheegerConstant (⊤ : SimpleGraph (Fin 3)) ^ 2 / 2 <
        normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 3)) ∧
      normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 3)) <
        2 * edgeCheegerConstant (⊤ : SimpleGraph (Fin 3)) := by
  rw [edgeCheegerConstant_top_fin_three, normLapSecondEigenvalue_top_fin_three]
  norm_num

/-- On `Fin 3`, the path graph `P₃ = pathGraph 3` has edge Cheeger constant `1`. -/
theorem edgeCheegerConstant_pathGraph_three :
    edgeCheegerConstant (pathGraph 3) = 1 := by
  let G : SimpleGraph (Fin 3) := pathGraph 3
  have hV : 2 ≤ Fintype.card (Fin 3) := by simp
  obtain ⟨S, hS, hSc, hEq⟩ := exists_finset_cheegerCutRatio_eq_edgeCheegerConstant G hV
  rw [← hEq]
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hcardc_pos : 0 < Sᶜ.card := Finset.card_pos.mpr hSc
  have hsum : S.card + Sᶜ.card = 3 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hsingleton : ∀ u : Fin 3, cheegerCutRatio G {u} = 1 := fun u ↦ by
    have huniv : volume G Finset.univ = 4 := by
      rw [volume_univ]
      decide
    have hvol_sing : volume G {u} = G.degree u := volume_singleton G u
    have hvol_compl : volume G ({u} : Finset (Fin 3))ᶜ = 4 - G.degree u := by
      have htot := volume_add_volume_compl G {u}
      omega
    have hdeg0 : G.degree 0 = 1 := by decide
    have hdeg1 : G.degree 1 = 2 := by decide
    have hdeg2 : G.degree 2 = 1 := by decide
    have hbd0 : (G.edgeBoundaryFinset {0}).card = 1 := by
      rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_singleton]
      decide
    have hbd1 : (G.edgeBoundaryFinset {1}).card = 2 := by
      rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_singleton]
      decide
    have hbd2 : (G.edgeBoundaryFinset {2}).card = 1 := by
      rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_singleton]
      decide
    rw [cheegerCutRatio_def, hvol_sing, hvol_compl]
    rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
    · rw [hdeg0, hbd0]; norm_num
    · rw [hdeg1, hbd1]; norm_num
    · rw [hdeg2, hbd2]; norm_num
  rcases (by omega : S.card = 1 ∨ Sᶜ.card = 1) with h1 | h1c
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    exact hsingleton u
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1c
    rw [← cheegerCutRatio_compl G S, hu]
    exact hsingleton u

/-- On `Fin 3`, the path graph `P₃ = pathGraph 3` has second-smallest normalized Laplacian
eigenvalue `1`. -/
theorem normLapSecondEigenvalue_pathGraph_three :
    normLapSecondEigenvalue (pathGraph 3) = 1 := by
  let G : SimpleGraph (Fin 3) := pathGraph 3
  have hdeg0 : G.degree 0 = 1 := by decide
  have hdeg1 : G.degree 1 = 2 := by decide
  have hdeg2 : G.degree 2 = 1 := by decide
  have h00 : G.normLapMatrix 0 0 = 1 := by
    rw [normLapMatrix_apply_self, hdeg0]; simp
  have h11 : G.normLapMatrix 1 1 = 1 := by
    rw [normLapMatrix_apply_self, hdeg1]; simp
  have h22 : G.normLapMatrix 2 2 = 1 := by
    rw [normLapMatrix_apply_self, hdeg2]; simp
  have h01 : G.normLapMatrix 0 1 = -(Real.sqrt 2)⁻¹ := by
    rw [normLapMatrix_apply_of_adj _ (by decide), hdeg0, hdeg1]; norm_num
  have h10 : G.normLapMatrix 1 0 = -(Real.sqrt 2)⁻¹ := by
    rw [normLapMatrix_apply_of_adj _ (by decide), hdeg1, hdeg0]; norm_num
  have h12 : G.normLapMatrix 1 2 = -(Real.sqrt 2)⁻¹ := by
    rw [normLapMatrix_apply_of_adj _ (by decide), hdeg1, hdeg2]; norm_num
  have h21 : G.normLapMatrix 2 1 = -(Real.sqrt 2)⁻¹ := by
    rw [normLapMatrix_apply_of_adj _ (by decide), hdeg2, hdeg1]; norm_num
  have h02 : G.normLapMatrix 0 2 = 0 :=
    G.normLapMatrix_apply_of_ne_not_adj (by decide) (by decide)
  have h20 : G.normLapMatrix 2 0 = 0 :=
    G.normLapMatrix_apply_of_ne_not_adj (by decide) (by decide)
  have hsqrt2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt_sq :
      (Polynomial.C (Real.sqrt 2)⁻¹ : Polynomial ℝ) ^ 2 = Polynomial.C (1 / 2 : ℝ) := by
    rw [sq, ← Polynomial.C_mul, hsqrt2]
  have hc12 : Polynomial.C (1 / 2 : ℝ) * 2 = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
    norm_num
  have hc2 : (Polynomial.C 2 : Polynomial ℝ) = 2 := map_ofNat Polynomial.C 2
  have hchar : G.normLapMatrix.charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 0) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.isValue,
      Fin.reduceEq, not_false_eq_true, h00, h11, h22, h01, h10, h12, h21, h02, h20, map_one,
      map_zero, map_neg]
    ring_nf
    rw [hsqrt_sq, hc2]
    linear_combination (1 - Polynomial.X) * hc12
  have hroots : G.normLapMatrix.charpoly.roots = {2, 1, 0} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero (2 : ℝ)) (Polynomial.X_sub_C_ne_zero (1 : ℝ)))
        (Polynomial.X_sub_C_ne_zero (0 : ℝ))),
      Polynomial.roots_mul (mul_ne_zero
        (Polynomial.X_sub_C_ne_zero (2 : ℝ)) (Polynomial.X_sub_C_ne_zero (1 : ℝ))),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hsort : (G.normLapMatrix.charpoly.roots.map RCLike.re).sort (· ≥ ·) = [2, 1, 0] := by
    rw [hroots]
    have hcoe : (({2, 1, 0} : Multiset ℝ).map RCLike.re) =
        (([2, 1, 0] : List ℝ) : Multiset ℝ) := by
      simp [Multiset.insert_eq_cons]
      rfl
    rw [hcoe, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have heig : G.isHermitian_normLapMatrix.eigenvalues₀ = ![2, 1, 0] := by
    apply List.ofFn_inj.mp
    rw [← G.isHermitian_normLapMatrix.sort_roots_charpoly_eq_eigenvalues₀, hsort]
    rfl
  rw [normLapSecondEigenvalue_def, dite_eq_left (by simp), heig]
  rfl

/-- Sharpness witness for Chung's lower normalized Cheeger inequality on `P₃ = pathGraph 3`:
`ν₂(P₃) = 1 = 1 - √(1 - h(P₃)^2)` attains equality in the radical lower bound while satisfying
both the strict quadratic lower bound (`1/2 < 1`) and the strict upper bound (`1 < 2`). -/
theorem cheeger_inequality_pathGraph_three :
    1 - Real.sqrt (1 - edgeCheegerConstant (pathGraph 3) ^ 2) =
      normLapSecondEigenvalue (pathGraph 3) ∧
      edgeCheegerConstant (pathGraph 3) ^ 2 / 2 < normLapSecondEigenvalue (pathGraph 3) ∧
      normLapSecondEigenvalue (pathGraph 3) < 2 * edgeCheegerConstant (pathGraph 3) := by
  rw [edgeCheegerConstant_pathGraph_three, normLapSecondEigenvalue_pathGraph_three]
  norm_num

end Witnesses

end PaperLib.SimpleGraph
