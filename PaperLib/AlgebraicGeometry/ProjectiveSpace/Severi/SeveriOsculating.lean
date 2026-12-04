module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriJets

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Second-Osculating Matrices and Generic Second Fundamental Form Rank

Intrinsic second-osculating rank and generic second fundamental form locus on an
`IsClosedSeveriSurface` in characteristic zero.

## Main definitions

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.quadJetW`: quadratic homogeneous part
  $q_b(u) = -\mathrm{hom}_2(f_b(u, 0)) \in K[u_0, u_1]$ of the local implicit jet.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.sffQuadRank`: second fundamental form rank
  $\dim_K \mathrm{span}_K\{q_0, q_1, q_2\} \le 3$.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.osc2Mat`: $12 \times 6$ second-osculating matrix built
  from a local polynomial tangent frame $w$ and its directional derivatives.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.homogeneousComponent_two_jetW`: for all $N \ge 1$, the
  homogeneous degree-$2$ component of `jetW f N b` equals `quadJetW f b`.
- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_generic_sffRank_locus`: existence of a nonempty
  Zariski-open dense locus $\{h_{\mathrm{II}} \neq 0\}$ on $\widehat{X}$ on which `osc2Mat w v` has
  constant maximal rank $3 + r_{\max}$ and every coordinate normalization has
  `sffQuadRank K f = r_max`.

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

section SecondFundamentalForm

private lemma pderiv_aeval_sum_elim_zero {K : Type*} [CommRing K] (i : Fin 2)
    (H : MvPolynomial (Fin 2 ⊕ Fin 3) K) :
    pderiv i (aeval (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K)) H) =
      aeval (Sum.elim MvPolynomial.X 0) (pderiv (Sum.inl i) H) := by
  simpa using pderiv_aeval_sum_elim (0 : Fin 3 → MvPolynomial (Fin 2) K) i H

private lemma exists_submatrix_row_li_osc {K α β : Type*} [Field K] [Finite α] [Fintype β]
    (M : Matrix α β K) :
    ∃ e : Fin M.rank → α, LinearIndependent K (M.submatrix e id).row := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range M.row)
  let : Fintype s := ((Set.finite_range M.row).subset hs_sub).fintype
  have hcard : Fintype.card s = M.rank := by
    have h := finrank_span_eq_card hs_li
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, ← M.rank_eq_finrank_span_row,
      eq_comm] at h
  let eqv : Fin M.rank ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose e he using fun a : Fin M.rank ↦ hs_sub (eqv a).2
  exact ⟨e, (by ext a j; exact congrFun (he a) j :
      (M.submatrix e id).row = fun a ↦ (eqv a).1) ▸
    hs_li.comp eqv eqv.injective⟩

private lemma exists_submatrix_det_ne_zero_of_rank_eq_osc {K α β : Type*} [Field K] [Finite α]
    [Fintype β] {M : Matrix α β K} {r : ℕ} (hr : M.rank = r) :
    ∃ (e₁ : Fin r → α) (e₂ : Fin r → β), (M.submatrix e₁ e₂).det ≠ 0 := by
  classical
  obtain ⟨e₁', hli₁⟩ := exists_submatrix_row_li_osc M
  let e₁ := e₁' ∘ finCongr hr.symm
  let B := M.submatrix e₁ id
  have hB_li : LinearIndependent K B.row := hli₁.comp (finCongr hr.symm) (finCongr _).injective
  have hB_rk : B.transpose.rank = r := by
    rw [Matrix.rank_transpose, B.rank_eq_finrank_span_row, finrank_span_eq_card hB_li,
      Fintype.card_fin]
  obtain ⟨e₂', hli₂⟩ := exists_submatrix_row_li_osc B.transpose
  refine ⟨e₁, e₂' ∘ finCongr hB_rk.symm, ?_⟩
  rw [← Matrix.det_transpose]
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp
    (hli₂.comp (finCongr hB_rk.symm) (finCongr _).injective))

private lemma rank_ge_of_submatrix_det_ne_zero_osc {K α β : Type*} [Field K] [Finite α] [Fintype β]
    {M : Matrix α β K} {r : ℕ} {e₁ : Fin r → α} {e₂ : Fin r → β}
    (hdet : (M.submatrix e₁ e₂).det ≠ 0) : r ≤ M.rank := by
  have := Fintype.ofFinite α
  have hli := Matrix.linearIndependent_row_iff.mpr (Matrix.nonsingular_iff_det_ne_zero.mpr hdet)
  have h1 : r = (M.submatrix e₁ e₂).rank := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]
  have h2 : (M.submatrix e₁ e₂).rank ≤ (M.submatrix e₁ id).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨b, hb⟩ ↦ ⟨e₂ b, hb⟩)
  refine h1.le.trans (h2.trans ?_)
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨a, ha⟩ ↦ ⟨e₁ a, ha⟩)

/-- Quadratic part $q_b(u) = -\mathrm{hom}_2(f_b(u, 0)) \in K[u_0, u_1]$ of the local jet at the
origin. -/
@[expose]
noncomputable def quadJetW {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (b : Fin 3) : MvPolynomial (Fin 2) K :=
  -MvPolynomial.homogeneousComponent 2 (aeval (Sum.elim MvPolynomial.X 0) (f b))

/-- `quadJetW f b` is homogeneous of degree $2$. -/
theorem isHomogeneous_two_quadJetW {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (b : Fin 3) :
    (quadJetW f b).IsHomogeneous 2 :=
  (MvPolynomial.homogeneousComponent_isHomogeneous 2 _).neg

/-- `quadJetW f b` vanishes at the origin $0 \in K^2$. -/
theorem eval_zero_quadJetW {K : Type*} [CommRing K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) (b : Fin 3) :
    eval 0 (quadJetW f b) = 0 := by
  have h := (isHomogeneous_two_quadJetW f b).eval_smul (0 : K) 0
  rw [zero_smul, zero_pow two_ne_zero, zero_mul] at h
  exact h

/-- For every $N \ge 1$, the homogeneous degree-$2$ part of `jetW f N b` equals `quadJetW f b`. -/
theorem homogeneousComponent_two_jetW {K : Type*} [Field K] {X : Set (ℙ K (Fin 6 → K))}
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f)
    {N : ℕ} (hN : 1 ≤ N) (b : Fin 3) :
    MvPolynomial.homogeneousComponent 2 (jetW f N b) = quadJetW f b := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction k with
  | zero =>
    simp [quadJetW]
  | succ k ih =>
    have hdiff := (hasMinDeg_iff_homogeneousComponent (k + 3)
      (jetW f (k + 2) b - jetW f (k + 1) b)).mp (hasMinDeg_jetW_sub hf (k + 1) b) 2 (by omega)
    have hsplit : jetW f (k + 2) b =
        jetW f (k + 1) b + (jetW f (k + 2) b - jetW f (k + 1) b) := by abel
    rw [hsplit, map_add, hdiff, add_zero, ih]

/-- Rank $\mathrm{rk}_{\mathrm{II}}(f) = \dim_K \mathrm{span}_K\{q_0, q_1, q_2\} \le 3$ of the
second fundamental form at the normalized origin. -/
@[expose]
noncomputable def sffQuadRank (K : Type*) [Field K]
    (f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K) : ℕ :=
  Module.finrank K ↥(Submodule.span K (Set.range (quadJetW f)))

/-- The $12 \times 6$ second-osculating matrix formed from a local polynomial tangent basis $w$ and
its $9$ directional derivatives $\sum_i w_{a, i} \partial_i w_{b, j}$. -/
@[expose]
noncomputable def osc2Mat {K : Type*} [CommRing K]
    (w : Fin 3 → Fin 6 → MvPolynomial (Fin 6) K) (v : Fin 6 → K) :
    Matrix (Fin 3 ⊕ (Fin 3 × Fin 3)) (Fin 6) K :=
  Matrix.of (Sum.elim (fun s j ↦ eval v (w s j))
    (fun ab j ↦ eval v (∑ i : Fin 6, w ab.1 i * pderiv i (w ab.2 j))))

/-- First-order row entry `Sum.inl s` of `osc2Mat w v`. -/
@[simp]
theorem osc2Mat_inl {K : Type*} [CommRing K]
    (w : Fin 3 → Fin 6 → MvPolynomial (Fin 6) K) (v : Fin 6 → K) (s : Fin 3) (j : Fin 6) :
    osc2Mat w v (Sum.inl s) j = eval v (w s j) :=
  rfl

/-- Second-order row entry `Sum.inr ab` of `osc2Mat w v`. -/
@[simp]
theorem osc2Mat_inr {K : Type*} [CommRing K]
    (w : Fin 3 → Fin 6 → MvPolynomial (Fin 6) K) (v : Fin 6 → K)
    (ab : Fin 3 × Fin 3) (j : Fin 6) :
    osc2Mat w v (Sum.inr ab) j = eval v (∑ i : Fin 6, w ab.1 i * pderiv i (w ab.2 j)) :=
  rfl

private noncomputable def linPullback6 {K : Type*} [Field K]
    (e : (Fin 6 → K) →ₗ[K] (Fin 6 → K)) :
    MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
  aeval fun b : Fin 6 ↦ ∑ a : Fin 6, C (e (Pi.single a 1) b) * MvPolynomial.X a

private lemma eval_linPullback6 {K : Type*} [Field K]
    (e : (Fin 6 → K) →ₗ[K] (Fin 6 → K)) (F : MvPolynomial (Fin 6) K) (z : Fin 6 → K) :
    eval z (linPullback6 e F) = eval (e z) F := by
  have hex : ∀ b : Fin 6, (∑ a : Fin 6, e (Pi.single a 1) b * z a) = e z b := fun b ↦ by
    conv_rhs => rw [show z = ∑ a : Fin 6, z a • Pi.single a (1 : K) by
      ext a; simp [Pi.single_apply]]
    simp [Finset.sum_apply, mul_comm]
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p b hp => rw [map_mul, eval_mul, hp, linPullback6, aeval_X]; simp [hex b]

private lemma pderiv_linPullback6 {K : Type*} [Field K]
    (e : (Fin 6 → K) →ₗ[K] (Fin 6 → K)) (i : Fin 6) (F : MvPolynomial (Fin 6) K) :
    pderiv i (linPullback6 e F) =
      ∑ l : Fin 6, C (e (Pi.single i 1) l) * linPullback6 e (pderiv l F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p b hp =>
    rw [map_mul, pderiv_mul, hp]
    have hpb : pderiv i (linPullback6 e (MvPolynomial.X b)) = C (e (Pi.single i 1) b) := by
      dsimp only [linPullback6]; rw [aeval_X, map_sum]; simp [pderiv_X, Pi.single_apply]
    rw [hpb]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    · rw [Finset.sum_eq_single b (fun l _ hlb ↦ by simp [hlb.symm]) (by simp)]
      simp [mul_comm]

private lemma osc2Mat_rank_eq_three_add_sffQuadRank_at_origin {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsNormalizedSeveriAtOrigin K X)
    {Δ : MvPolynomial (Fin 6) K} {w : Fin 3 → Fin 6 → MvPolynomial (Fin 6) K}
    (hΔ0 : eval (Pi.single 0 (1 : K)) Δ ≠ 0)
    (hw_span : ∀ q ∈ Projectivization.affineCone X, eval q Δ ≠ 0 → ∀ hq : q ≠ 0,
      Projectivization.affineTangentSpace X (Projectivization.mk K q hq) =
        Submodule.span K (Set.range fun s : Fin 3 ↦ fun j ↦ eval q (w s j)))
    {f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K} (hf : IsLocalImplicitFrame K X f) :
    (osc2Mat w (Pi.single 0 1)).rank = 3 + sffQuadRank K f := by
  classical
  let e₀ : Fin 6 → K := Pi.single 0 1
  have he0 : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  let T₀ : Submodule K (Fin 6 → K) := Projectivization.affineTangentSpace X
    (Projectivization.mk K e₀ he0)
  have hmem_T₀ : ∀ z : Fin 6 → K, z ∈ T₀ ↔ z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := fun z ↦ by
    change z ∈ (T₀ : Set (Fin 6 → K)) ↔ _
    rw [hX.2.2 he0]; rfl
  have hw_e₀ : T₀ = Submodule.span K (Set.range fun s : Fin 3 ↦ fun j ↦ eval e₀ (w s j)) :=
    hw_span e₀ hX.2.1 hΔ0 he0
  have hw_e₀_345 : ∀ (s : Fin 3) (c : Fin 3), eval e₀ (w s (liftIdx (Sum.inr c))) = 0 := by
    intro s c
    have hm : (fun j ↦ eval e₀ (w s j)) ∈ T₀ := by
      rw [hw_e₀]; exact Submodule.subset_span ⟨s, rfl⟩
    rw [hmem_T₀] at hm
    fin_cases c
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2
  have hp0_345 : ∀ (b : Fin 3) (c : Fin 3), eval e₀ (pderiv 0 (w b (liftIdx (Sum.inr c)))) = 0 := by
    intro b c
    let g_line : Fin 6 → Polynomial K :=
      fun j ↦ if j = 0 then Polynomial.C 1 + Polynomial.X else 0
    have hev_line : ∀ (s : K) (P : MvPolynomial (Fin 6) K),
        Polynomial.eval s (aeval g_line P) = eval ((1 + s) • e₀) P := fun s P ↦ by
      have hc := AlgHom.congr_fun (comp_aeval g_line (Polynomial.aeval s)) P
      simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hc
      have hfg : (fun j ↦ Polynomial.eval s (g_line j)) = (1 + s) • e₀ := by
        ext j; fin_cases j <;> simp [g_line, e₀]
      rw [hc, hfg]
    let QΔ : Polynomial K := (Polynomial.C 1 + Polynomial.X) * aeval g_line Δ
    have hQΔ_ne0 : QΔ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (Polynomial.eval 0) h0
      simp only [QΔ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, add_zero, one_mul, hev_line 0 Δ, one_smul,
        Polynomial.eval_zero] at h1
      exact hΔ0 h1
    let Qw : Polynomial K := aeval g_line (w b (liftIdx (Sum.inr c)))
    have hQw0 : Qw = 0 := Polynomial.eq_zero_of_infinite_isRoot Qw <|
      (QΔ.roots.toFinset.finite_toSet).infinite_compl.mono fun s hs ↦ by
        have hsQ : Polynomial.eval s QΔ ≠ 0 := fun hr ↦
          hs (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQΔ_ne0).mpr hr))
        simp only [QΔ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, hev_line] at hsQ
        have h1s : 1 + s ≠ 0 := left_ne_zero_of_mul hsQ
        have hΔs : eval ((1 + s) • e₀) Δ ≠ 0 := right_ne_zero_of_mul hsQ
        have hsmul0 : (1 + s) • e₀ ≠ 0 := smul_ne_zero h1s he0
        have hmk : Projectivization.mk K ((1 + s) • e₀) hsmul0 =
            Projectivization.mk K e₀ he0 :=
          (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1 + s, rfl⟩
        have hm : (fun j ↦ eval ((1 + s) • e₀) (w b j)) ∈ T₀ := by
          change _ ∈ Projectivization.affineTangentSpace X (Projectivization.mk K e₀ he0)
          rw [← hmk, hw_span ((1 + s) • e₀)
            (Projectivization.smul_mem_affineCone (1 + s) hX.2.1) hΔs hsmul0]
          exact Submodule.subset_span ⟨b, rfl⟩
        rw [hmem_T₀] at hm
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, show Qw.eval s = _ from hev_line s _]
        fin_cases c
        · exact hm.1
        · exact hm.2.1
        · exact hm.2.2
    have hc1 : Qw.coeff 1 = eval e₀ (pderiv 0 (w b (liftIdx (Sum.inr c)))) := by
      have h0_aux : ∀ P : MvPolynomial (Fin 6) K, (aeval g_line P).coeff 0 = eval e₀ P := fun P ↦ by
        have h := hev_line 0 P
        rw [add_zero, one_smul, ← Polynomial.coeff_zero_eq_eval_zero] at h; exact h
      have h1_aux : ∀ P : MvPolynomial (Fin 6) K,
          (aeval g_line P).coeff 1 = eval e₀ (pderiv 0 P) := fun P ↦ by
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p j hp =>
          rw [map_mul, aeval_X, pderiv_mul, eval_add, eval_mul, eval_mul]
          fin_cases j
          · dsimp only [Fin.zero_eta]
            rw [show g_line 0 = Polynomial.C 1 + Polynomial.X from rfl]
            simp only [pderiv_X, Pi.single_apply, ↓reduceIte, map_one, eval_X, e₀, mul_add,
              mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X, hp, h0_aux p]
          all_goals
            rw [show g_line _ = 0 by simp [g_line]]
            simp [pderiv_X, e₀]
      exact h1_aux _
    rw [← hc1, hQw0, Polynomial.coeff_zero]
  let L_hess (Q : MvPolynomial (Fin 2) K) (ij : Fin 2 × Fin 2) : K :=
    eval 0 (pderiv ij.1 (pderiv ij.2 Q))
  have hp12_345 : ∀ (b : Fin 3) (j : Fin 2) (c : Fin 3),
      eval e₀ (pderiv (liftIdx (Sum.inl j)) (w b (liftIdx (Sum.inr c)))) =
        eval e₀ (w b 1) * L_hess (quadJetW f c) (j, 0) +
          eval e₀ (w b 2) * L_hess (quadJetW f c) (j, 1) := by
    intro b j c
    let Waff : Fin 6 → MvPolynomial (Fin 2 ⊕ Fin 3) K := fun m ↦ dehomAlgHom K (w b m)
    let Pbc : MvPolynomial (Fin 2 ⊕ Fin 3) K :=
      (jacW f).det * Waff (liftIdx (Sum.inr c)) -
        ((jacW f).det * Waff 0 * MvPolynomial.X (Sum.inr c) +
          (Waff 1 - MvPolynomial.X (Sum.inl 0) * Waff 0) * cramerVec f 0 (Sum.inr c) +
          (Waff 2 - MvPolynomial.X (Sum.inl 1) * Waff 0) * cramerVec f 1 (Sum.inr c))
    have hPbc_mem : Pbc ∈ affIdeal K X := by
      have hΔ_not : dehomAlgHom K Δ ∉ affIdeal K X := fun hm ↦ hΔ0 <| by
        have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hm 0 (zero_mem_affChart hX)
        rwa [aeval_eq_eval, eval_dehomAlgHom, affLift_zero] at h0
      have hdet_not : (jacW f).det ∉ affIdeal K X := fun hm ↦ by
        have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hm 0 (zero_mem_affChart hX)
        rw [aeval_eq_eval, eval_zero_jacW_det hf] at h0; exact one_ne_zero h0
      have hprod : dehomAlgHom K Δ * (jacW f).det * Pbc ∈ affIdeal K X :=
        MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw huw ↦ by
          rw [aeval_eq_eval, eval_mul, eval_mul]
          by_cases hΔuw : eval uw (dehomAlgHom K Δ) = 0
          · simp [hΔuw]
          · by_cases hdet_uw : eval uw (jacW f).det = 0
            · simp [hdet_uw]
            · have hlift0 : affLift uw ≠ 0 := affLift_ne_zero uw
              have hΔ_lift : eval (affLift uw) Δ ≠ 0 := by rwa [← eval_dehomAlgHom]
              have hmemT : (fun m ↦ eval (affLift uw) (w b m)) ∈
                  Projectivization.affineTangentSpace X
                    (Projectivization.mk K (affLift uw) hlift0) := by
                rw [hw_span (affLift uw) huw hΔ_lift hlift0]
                exact Submodule.subset_span ⟨b, rfl⟩
              rw [affineTangentSpace_affLift_eq hX hf huw hdet_uw hlift0] at hmemT
              let vtan : Fin 2 → Fin 6 → K := fun i ↦
                ![0, if 0 = i then 1 else 0, if 1 = i then 1 else 0,
                  (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 0)),
                  (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 1)),
                  (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f i (Sum.inr 2))]
              have hsub_span : Submodule.span K {affLift uw, vtan 0, vtan 1} ≤
                  Submodule.span K (Set.range ![affLift uw, vtan 0, vtan 1]) :=
                Submodule.span_mono fun x hx ↦ by
                  rcases hx with rfl | rfl | rfl
                  · exact ⟨0, rfl⟩
                  · exact ⟨1, rfl⟩
                  · exact ⟨2, rfl⟩
              have hm2 := hsub_span hmemT
              rw [← Fintype.range_linearCombination] at hm2
              obtain ⟨α, hα⟩ := hm2
              rw [Fintype.linearCombination_apply, Fin.sum_univ_three] at hα
              have hα0 := congrFun hα 0
              have hα1 := congrFun hα (liftIdx (Sum.inl 0))
              have hα2 := congrFun hα (liftIdx (Sum.inl 1))
              have hαc := congrFun hα (liftIdx (Sum.inr c))
              simp only [show ![affLift uw, vtan 0, vtan 1] 2 = vtan 1 from rfl,
                Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, affLift_zero_coord, affLift_liftIdx] at hα0 hα1 hα2 hαc
              have hv00 : vtan 0 0 = 0 := rfl
              have hv10 : vtan 1 0 = 0 := rfl
              have hv01 : vtan 0 (liftIdx (Sum.inl 0)) = 1 := by simp [vtan]
              have hv11 : vtan 1 (liftIdx (Sum.inl 0)) = 0 := by simp [vtan]
              have hv02 : vtan 0 (liftIdx (Sum.inl 1)) = 0 := by simp [vtan]
              have hv12 : vtan 1 (liftIdx (Sum.inl 1)) = 1 := by simp [vtan]
              have hv0c : vtan 0 (liftIdx (Sum.inr c)) =
                  (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f 0 (Sum.inr c)) := by
                fin_cases c <;> simp [vtan]
              have hv1c : vtan 1 (liftIdx (Sum.inr c)) =
                  (eval uw (jacW f).det)⁻¹ * eval uw (cramerVec f 1 (Sum.inr c)) := by
                fin_cases c <;> simp [vtan]
              rw [hv00, hv10] at hα0
              rw [hv01, hv11] at hα1
              rw [hv02, hv12] at hα2
              rw [hv0c, hv1c] at hαc
              have hP0 : eval uw Pbc = 0 := by
                simp only [Pbc, Waff, map_sub, map_add, map_mul, eval_dehomAlgHom, eval_X]
                simp only [liftIdx_inl_zero, liftIdx_inl_one] at hα1 hα2
                rw [← hαc, ← hα1, ← hα2, ← hα0]
                field_simp [hdet_uw]; ring
              rw [hP0, mul_zero]
      rcases (isPrime_affIdeal hX).mem_or_mem hprod with h12 | h3
      · exact False.elim ((isPrime_affIdeal hX).mem_or_mem h12 |>.elim hΔ_not hdet_not)
      · exact h3
    have h0 := eval_zero_pderiv_inl_of_mem_affIdeal hX hPbc_mem j
    have hquad_hess : ∀ i : Fin 2,
        L_hess (quadJetW f c) (j, i) =
          -eval 0 (pderiv (Sum.inl j) (pderiv (Sum.inl i) (f c))) := fun i ↦ by
      let g0 := aeval (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K)) (f c)
      have hg0_min : HasMinDeg 2 g0 := by
        have h := hasMinDeg_neg (hasMinDeg_jetW_two hf 1 c)
        rw [jetW_succ, jetW_zero, show (0 : Fin 3 → MvPolynomial (Fin 2) K) c = 0 from rfl,
          zero_sub, neg_neg] at h
        exact h
      have hrem3 : HasMinDeg 3 (g0 - MvPolynomial.homogeneousComponent 2 g0) := by
        rw [hasMinDeg_iff_homogeneousComponent]
        intro d hd
        rw [map_sub]
        by_cases hd2 : d = 2
        · subst hd2
          ext s; simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent]
          split_ifs <;> simp
        · have hd_lt2 : d < 2 := by omega
          rw [(hasMinDeg_iff_homogeneousComponent 2 g0).mp hg0_min d hd_lt2, zero_sub, neg_eq_zero]
          ext s
          have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent, hz0]
          split_ifs with h1 h2
          · omega
          all_goals rfl
      have hp2_rem : eval 0 (pderiv j (pderiv i (g0 - MvPolynomial.homogeneousComponent 2 g0))) =
          0 :=
        (hasMinDeg_one_iff_eval_zero _).mp
          (hasMinDeg_pderiv j (hasMinDeg_pderiv i hrem3))
      have hp2_eq : eval 0 (pderiv j (pderiv i (MvPolynomial.homogeneousComponent 2 g0))) =
          eval 0 (pderiv j (pderiv i g0)) := by
        rw [map_sub, map_sub, map_sub] at hp2_rem
        exact (sub_eq_zero.mp hp2_rem).symm
      dsimp only [L_hess, quadJetW]
      rw [map_neg, map_neg, map_neg, hp2_eq]
      have hp_g0 : pderiv j (pderiv i g0) =
          aeval (Sum.elim MvPolynomial.X 0) (pderiv (Sum.inl j) (pderiv (Sum.inl i) (f c))) := by
        dsimp only [g0]
        rw [pderiv_aeval_sum_elim_zero, pderiv_aeval_sum_elim_zero]
      rw [hp_g0]
      have hc0 := comp_aeval (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K))
        (aeval (0 : Fin 2 → K))
      have hfn := AlgHom.congr_fun hc0 (pderiv (Sum.inl j) (pderiv (Sum.inl i) (f c)))
      simp only [AlgHom.comp_apply, aeval_eq_eval] at hfn
      have hz_eq : (fun k : Fin 2 ⊕ Fin 3 ↦ eval (0 : Fin 2 → K)
          (Sum.elim MvPolynomial.X (0 : Fin 3 → MvPolynomial (Fin 2) K) k)) = 0 := by
        ext (k | _) <;> simp
      rw [hz_eq] at hfn
      rw [hfn]
    simp only [Pbc, Waff, map_sub, map_add, pderiv_mul, eval_mul,
      eval_zero_jacW_det hf, pderiv_dehomAlgHom, eval_dehomAlgHom, affLift_zero,
      show Pi.single 0 (1 : K) = e₀ from rfl, hw_e₀_345 b c, mul_zero, one_mul, add_zero, eval_X,
      Pi.zero_apply, eval_zero_cramerVec_inr hf, zero_mul, pderiv_X, Pi.single_apply,
      reduceCtorEq, ↓reduceIte, eval_zero_pderiv_inl_cramerVec_inr hf] at h0
    rw [hquad_hess 0, hquad_hess 1]
    linear_combination h0
  have hrow_osc : ∀ (a b : Fin 3) (c : Fin 3),
      osc2Mat w e₀ (Sum.inr (a, b)) (liftIdx (Sum.inr c)) =
        ∑ j : Fin 2, ∑ i : Fin 2,
          eval e₀ (w a (liftIdx (Sum.inl j))) * eval e₀ (w b (liftIdx (Sum.inl i))) *
            L_hess (quadJetW f c) (j, i) := by
    intro a b c
    rw [osc2Mat_inr, Fin.sum_univ_six]
    simp only [map_add, eval_mul, hp0_345 b c, mul_zero, zero_add]
    have hw3 := hw_e₀_345 a 0; have hw4 := hw_e₀_345 a 1; have hw5 := hw_e₀_345 a 2
    have hp1 := hp12_345 b 0 c; have hp2 := hp12_345 b 1 c
    simp only [liftIdx_inr_zero, liftIdx_inr_one, liftIdx_inr_two, liftIdx_inl_zero,
      liftIdx_inl_one] at hw3 hw4 hw5 hp1 hp2
    rw [hw3, hw4, hw5, hp1, hp2]
    simp only [Fin.sum_univ_two, liftIdx_inl_zero, liftIdx_inl_one]; ring
  let projN : (Fin 6 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun z c ↦ z (liftIdx (Sum.inr c))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let S_osc := Submodule.span K (Set.range (osc2Mat w e₀).row)
  have hT₀_le : T₀ ≤ S_osc := by
    rw [hw_e₀]
    exact Submodule.span_mono fun _ ⟨s, hs⟩ ↦ ⟨Sum.inl s, hs⟩
  have hker_projN : LinearMap.ker projN = T₀ := by
    ext z; rw [LinearMap.mem_ker, hmem_T₀]
    constructor
    · intro hz
      exact ⟨congrFun hz 0, congrFun hz 1, congrFun hz 2⟩
    · rintro ⟨h3, h4, h5⟩; ext c; fin_cases c <;> simp [projN, h3, h4, h5]
  have hrn := LinearMap.finrank_range_add_finrank_ker (projN.domRestrict S_osc)
  have hker_iso : LinearMap.ker (projN.domRestrict S_osc) ≃ₗ[K] T₀ :=
    { toFun := fun x ↦ ⟨x.1.1, hker_projN ▸ LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
      invFun := fun y ↦ ⟨⟨y.1, hT₀_le y.2⟩, by
        change projN y.1 = 0
        have hy : y.1 ∈ LinearMap.ker projN := hker_projN.symm ▸ y.2
        exact LinearMap.mem_ker.mp hy⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hT₀_dim : Module.finrank K T₀ = 3 := hX.1.2.2.2.2.2.1 _
    ((Projectivization.mem_affineCone_iff_mk_mem he0).mp hX.2.1)
  have hrange_eq : LinearMap.range (projN.domRestrict S_osc) =
      Submodule.span K (Set.range fun ab : Fin 3 × Fin 3 ↦
        fun c : Fin 3 ↦ osc2Mat w e₀ (Sum.inr ab) (liftIdx (Sum.inr c))) := by
    have hmap : LinearMap.range (projN.domRestrict S_osc) = S_osc.map projN := by
      ext y; simp [S_osc]
    rw [hmap, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
      rcases idx with s | ab
      · have h0 : projN ((osc2Mat w e₀).row (Sum.inl s)) = 0 := by
          ext c; exact hw_e₀_345 s c
        rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨ab, rfl⟩
    · rintro _ ⟨ab, rfl⟩
      exact Submodule.subset_span ⟨(osc2Mat w e₀).row (Sum.inr ab), ⟨Sum.inr ab, rfl⟩, rfl⟩
  have hγ_exists : ∀ i₀ : Fin 2, ∃ γ : Fin 3 → K,
      ∀ j : Fin 2, ∑ a : Fin 3, γ a * eval e₀ (w a (liftIdx (Sum.inl j))) =
        if j = i₀ then 1 else 0 := fun i₀ ↦ by
    have he_mem : (Pi.single (liftIdx (Sum.inl i₀)) (1 : K) : Fin 6 → K) ∈ T₀ := by
      rw [hmem_T₀]; fin_cases i₀ <;> simp
    rw [hw_e₀, ← Fintype.range_linearCombination] at he_mem
    obtain ⟨γ, hγ⟩ := he_mem
    refine ⟨γ, fun j ↦ ?_⟩
    have hj := congrFun hγ (liftIdx (Sum.inl j))
    rw [Fintype.linearCombination_apply] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj]
    fin_cases i₀ <;> fin_cases j <;> simp
  choose γ hγ using hγ_exists
  have hspan_hess_eq :
      Submodule.span K (Set.range fun ab : Fin 3 × Fin 3 ↦
        fun c : Fin 3 ↦ osc2Mat w e₀ (Sum.inr ab) (liftIdx (Sum.inr c))) =
      Submodule.span K (Set.range fun ji : Fin 2 × Fin 2 ↦
        fun c : Fin 3 ↦ L_hess (quadJetW f c) ji) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      have heq_vec : (fun c : Fin 3 ↦ osc2Mat w e₀ (Sum.inr (a, b)) (liftIdx (Sum.inr c))) =
          ∑ ji : Fin 2 × Fin 2,
            (eval e₀ (w a (liftIdx (Sum.inl ji.1))) * eval e₀ (w b (liftIdx (Sum.inl ji.2)))) •
              (fun c : Fin 3 ↦ L_hess (quadJetW f c) ji) := by
        ext c
        rw [hrow_osc a b c, Fintype.sum_prod_type]
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change (fun c : Fin 3 ↦ osc2Mat w e₀ (Sum.inr (a, b)) (liftIdx (Sum.inr c))) ∈ _
      rw [heq_vec]
      exact Submodule.sum_mem _ fun ji _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨ji, rfl⟩)
    · rintro _ ⟨⟨j₀, i₀⟩, rfl⟩
      have heq_inv : (fun c : Fin 3 ↦ L_hess (quadJetW f c) (j₀, i₀)) =
          ∑ ab : Fin 3 × Fin 3, (γ j₀ ab.1 * γ i₀ ab.2) •
            (fun c : Fin 3 ↦ osc2Mat w e₀ (Sum.inr ab) (liftIdx (Sum.inr c))) := by
        ext c
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow_osc]
        have hcalc : (∑ x : Fin 3, ∑ y : Fin 3, γ j₀ x * γ i₀ y *
            (∑ j : Fin 2, ∑ i : Fin 2,
              eval e₀ (w x (liftIdx (Sum.inl j))) * eval e₀ (w y (liftIdx (Sum.inl i))) *
                L_hess (quadJetW f c) (j, i))) =
            ∑ j : Fin 2, ∑ i : Fin 2,
              (∑ x : Fin 3, γ j₀ x * eval e₀ (w x (liftIdx (Sum.inl j)))) *
                (∑ y : Fin 3, γ i₀ y * eval e₀ (w y (liftIdx (Sum.inl i)))) *
                  L_hess (quadJetW f c) (j, i) := by
          simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
        rw [hcalc]
        simp [hγ]
      change (fun c : Fin 3 ↦ L_hess (quadJetW f c) (j₀, i₀)) ∈ _
      rw [heq_inv]
      exact Submodule.sum_mem _ fun ab _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab, rfl⟩)
  let L_hess_lin : MvPolynomial (Fin 2) K →ₗ[K] (Fin 2 × Fin 2 → K) :=
    { toFun := L_hess
      map_add' := fun _ _ ↦ by ext ij; simp [L_hess]
      map_smul' := fun _ _ ↦ by ext ij; simp [L_hess] }
  let A_mat : Matrix (Fin 3) (Fin 2 × Fin 2) K := fun c ij ↦ L_hess (quadJetW f c) ij
  have hhess_dim : Module.finrank K ↥(Submodule.span K (Set.range fun ji : Fin 2 × Fin 2 ↦
      fun c : Fin 3 ↦ L_hess (quadJetW f c) ji)) = sffQuadRank K f := by
    have htr : Module.finrank K ↥(Submodule.span K (Set.range fun ji : Fin 2 × Fin 2 ↦
        fun c : Fin 3 ↦ L_hess (quadJetW f c) ji)) = A_matᵀ.rank :=
      (Matrix.rank_eq_finrank_span_row A_matᵀ).symm
    rw [htr, Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
    let U := Submodule.span K (Set.range (quadJetW f))
    have hmap_U : Submodule.span K (Set.range A_mat.row) = U.map L_hess_lin := by
      rw [Submodule.map_span]; congr 1; ext v; simp [A_mat, L_hess_lin, Matrix.row]
    rw [hmap_U]
    have hinj_U : Function.Injective (L_hess_lin.domRestrict U) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨Q, hQU⟩ hker
      rw [Submodule.mem_bot]; ext1
      have hQ_hom : Q.IsHomogeneous 2 := by
        have hle : U ≤ homogeneousSubmodule (Fin 2) K 2 := Submodule.span_le.mpr <| by
          rintro _ ⟨c, rfl⟩
          exact isHomogeneous_two_quadJetW f c
        exact hle hQU
      have hQ_min2 : HasMinDeg 2 Q := by
        rw [hasMinDeg_iff_homogeneousComponent]
        intro d hd
        ext s
        have hz0 : (0 : MvPolynomial (Fin 2) K).coeff s = 0 := by simp
        rw [MvPolynomial.coeff_homogeneousComponent, hz0]
        split_ifs with hs
        · by_contra hc0
          have h2 := hQ_hom hc0
          change (s.sum fun _ e ↦ e) = d at hs
          rw [Finsupp.weight_apply] at h2
          have hsum : (s.sum fun i c ↦ c • (1 : Fin 2 → ℕ) i) = s.sum fun _ e ↦ e := by simp
          rw [hsum] at h2
          omega
        · rfl
      have hQ0 : eval 0 Q = 0 :=
        (hasMinDeg_one_iff_eval_zero Q).mp (hasMinDeg_mono (by decide) hQ_min2)
      have hp1_0 : ∀ i : Fin 2, eval 0 (pderiv i Q) = 0 := fun i ↦
        (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_pderiv i hQ_min2)
      have hp2_0 : ∀ (i j : Fin 2), eval 0 (pderiv j (pderiv i Q)) = 0 := fun i j ↦
        congrFun (LinearMap.mem_ker.mp hker) (j, i)
      have hp1_min2 : ∀ i : Fin 2, HasMinDeg 2 (pderiv i Q) := fun i ↦
        hasMinDeg_succ_of_pderiv (hp1_0 i) fun j ↦
          (hasMinDeg_one_iff_eval_zero _).mpr (hp2_0 i j)
      have hQ_min3 : HasMinDeg 3 Q := hasMinDeg_succ_of_pderiv hQ0 hp1_min2
      have hhom2_zero := (hasMinDeg_iff_homogeneousComponent 3 Q).mp hQ_min3 2 (by decide)
      rwa [MvPolynomial.homogeneousComponent_of_mem hQ_hom] at hhom2_zero
    have hrange_dom : U.map L_hess_lin = LinearMap.range (L_hess_lin.domRestrict U) := by
      ext y; simp
    rw [hrange_dom, LinearMap.finrank_range_of_inj hinj_U]; rfl
  rw [Matrix.rank_eq_finrank_span_row, ← hrn, hker_iso.finrank_eq, hT₀_dim, hrange_eq,
    hspan_hess_eq, hhess_dim, add_comm]

/-- **Generic Second Fundamental Form Rank Locus**: there exist $r_{\max} \le 3$, a local
polynomial tangent basis $(\Delta, w)$ on $\widehat{X}$, and $h_{\mathrm{II}} \notin
I(\widehat{X})$ such that on $\{v \in \widehat{X} \setminus \{0\} : h_{\mathrm{II}}(v) \neq 0\}$
the second-osculating matrix `osc2Mat w v` has constant maximal rank $3 + r_{\max}$ and every
normalization of $X$ at $[v]$ has `sffQuadRank K f = r_max`. -/
theorem exists_generic_sffRank_locus {K : Type*} [Field K] [CharZero K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X) :
    ∃ (r_max : ℕ) (Δ h_II : MvPolynomial (Fin 6) K)
      (w : Fin 3 → Fin 6 → MvPolynomial (Fin 6) K),
      r_max ≤ 3 ∧
      Δ ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) ∧
      h_II ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) ∧
      (∀ q ∈ Projectivization.affineCone X, eval q Δ ≠ 0 → ∀ hq : q ≠ 0,
        Projectivization.affineTangentSpace X (Projectivization.mk K q hq) =
          Submodule.span K (Set.range fun s : Fin 3 ↦ fun j ↦ eval q (w s j))) ∧
      (∀ q ∈ Projectivization.affineCone X, q ≠ 0 → eval q Δ ≠ 0 →
        (osc2Mat w q).rank ≤ 3 + r_max) ∧
      (∀ v ∈ Projectivization.affineCone X, v ≠ 0 → eval v h_II ≠ 0 →
        eval v Δ ≠ 0 ∧ (osc2Mat w v).rank = 3 + r_max ∧
        ∀ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K)),
          e (Pi.single 0 1) = v →
          let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
          IsNormalizedSeveriAtOrigin K X' →
          ∀ f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K,
            IsLocalImplicitFrame K X' f → sffQuadRank K f = r_max) := by
  classical
  let cone := Projectivization.affineCone X
  let I := MvPolynomial.vanishingIdeal K cone
  obtain ⟨x₀, hx₀⟩ := hX.2.1
  have hu₀C : x₀.rep ∈ cone := Projectivization.rep_mem_affineCone_iff.mpr hx₀
  have hu₀0 : x₀.rep ≠ 0 := x₀.rep_ne_zero
  have hd_eq : ((ringKrullDim (MvPolynomial (Fin 6) K ⧸ I)).unbotD 0).toNat = 3 := by
    rw [← Projectivization.affineConeDim_def]; exact hX.2.2.2.2.1
  have hu₀_sm : Module.finrank K (MvPolynomial.zariskiTangentSubspace (fun f : I ↦ f.1) x₀.rep) =
      ((ringKrullDim (MvPolynomial (Fin 6) K ⧸ I)).unbotD 0).toNat := by
    rw [← Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hu₀0 x₀.mk_rep,
      hd_eq]
    exact hX.2.2.2.2.2.1 x₀ hx₀
  obtain ⟨Δ, w_raw, hΔ_u₀, hw_raw⟩ :=
    MvPolynomial.exists_local_poly_tangentBasis_of_finrank_eq cone hX.2.2.1 hu₀_sm
  let w : Fin 3 → Fin 6 → MvPolynomial (Fin 6) K := w_raw ∘ finCongr hd_eq.symm
  have hΔ_notI : Δ ∉ I := fun hm ↦ hΔ_u₀ <| by
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hm x₀.rep hu₀C
  have hw_span : ∀ q ∈ cone, eval q Δ ≠ 0 → ∀ hq : q ≠ 0,
      Projectivization.affineTangentSpace X (Projectivization.mk K q hq) =
        Submodule.span K (Set.range fun s : Fin 3 ↦ fun j ↦ eval q (w s j)) := by
    intro q hqC hqΔ hq0
    rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X hq0 rfl,
      (hw_raw q hqC hqΔ).2]
    congr 1; ext v; simp only [Set.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨(finCongr hd_eq.symm).symm y, by simpa [w] using hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨finCongr hd_eq.symm y, hy⟩⟩
  have hosc_equiv : ∀ (v : Fin 6 → K) (_hvC : v ∈ cone) (_hv0 : v ≠ 0) (_hvΔ : eval v Δ ≠ 0)
      (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K)) (_he0 : e (Pi.single 0 1) = v),
      let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
      IsNormalizedSeveriAtOrigin K X' →
      ∀ f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K,
        IsLocalImplicitFrame K X' f → (osc2Mat w v).rank = 3 + sffQuadRank K f := by
    intro v _hvC _hv0 hvΔ e he0_eq X' hX' f hf
    let Δ' : MvPolynomial (Fin 6) K := linPullback6 e.toLinearMap Δ
    let w' : Fin 3 → Fin 6 → MvPolynomial (Fin 6) K := fun s j ↦
      ∑ k : Fin 6, C (e.symm (Pi.single k 1) j) * linPullback6 e.toLinearMap (w s k)
    have hw'_eval : ∀ (z : Fin 6 → K) (s : Fin 3),
        (fun j ↦ eval z (w' s j)) = e.symm (fun k ↦ eval (e z) (w s k)) := fun z s ↦ by
      ext j
      conv_rhs => rw [show (fun k ↦ eval (e z) (w s k)) =
        ∑ k : Fin 6, eval (e z) (w s k) • Pi.single k (1 : K) by
          ext k; simp [Pi.single_apply]]
      simp [w', map_sum, eval_linPullback6, Finset.sum_apply, mul_comm]
    have hd2w'_eval : ∀ (z : Fin 6 → K) (a b : Fin 3),
        (fun j ↦ eval z (∑ i : Fin 6, w' a i * pderiv i (w' b j))) =
          e.symm (fun k ↦ eval (e z) (∑ l : Fin 6, w a l * pderiv l (w b k))) := fun z a b ↦ by
      have he_w' : ∀ l : Fin 6,
          (∑ i : Fin 6, eval z (w' a i) * e (Pi.single i 1) l) = eval (e z) (w a l) := fun l ↦ by
        have hsum_vec : (∑ i : Fin 6, eval z (w' a i) • Pi.single i (1 : K)) =
            fun i ↦ eval z (w' a i) := by ext i; simp [Pi.single_apply]
        have hlin := congrFun (congrArg e hsum_vec) l
        rw [map_sum, Finset.sum_apply] at hlin
        simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hlin
        rw [hlin, hw'_eval z a, e.apply_symm_apply]
      ext j
      conv_rhs => rw [show (fun k ↦ eval (e z) (∑ l : Fin 6, w a l * pderiv l (w b k))) =
        ∑ k : Fin 6, eval (e z) (∑ l : Fin 6, w a l * pderiv l (w b k)) • Pi.single k (1 : K) by
          ext k; simp [Pi.single_apply]]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hp_wbj : ∀ i : Fin 6,
          eval z (w' a i * pderiv i (w' b j)) =
            ∑ k : Fin 6, e.symm (Pi.single k 1) j *
              ∑ l : Fin 6, eval z (w' a i) * e (Pi.single i 1) l *
                eval (e z) (pderiv l (w b k)) := fun i ↦ by
        rw [eval_mul]
        have hpbj : eval z (pderiv i (w' b j)) =
            ∑ k : Fin 6, e.symm (Pi.single k 1) j *
              ∑ l : Fin 6, e (Pi.single i 1) l * eval (e z) (pderiv l (w b k)) := by
          dsimp only [w']
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_linPullback6, eval_mul, eval_C,
            map_sum]
          congr 1
          exact Finset.sum_congr rfl fun l _ ↦ by rw [eval_mul, eval_C, eval_linPullback6]; rfl
        rw [hpbj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, mul_comm (eval z (w' a i)), mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm
      have hlhs : (∑ i : Fin 6, eval z (w' a i * pderiv i (w' b j))) =
          ∑ k : Fin 6, e.symm (Pi.single k 1) j *
            ∑ l : Fin 6, (∑ i : Fin 6, eval z (w' a i) * e (Pi.single i 1) l) *
              eval (e z) (pderiv l (w b k)) := by
        simp_rw [hp_wbj]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hlhs]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [he_w', eval_mul]; ring
    have hrk_eq : (osc2Mat w v).rank = (osc2Mat w' (Pi.single 0 1)).rank := by
      rw [← he0_eq, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hmap_span : Submodule.span K (Set.range (osc2Mat w' (Pi.single 0 1)).row) =
          (Submodule.span K (Set.range (osc2Mat w (e (Pi.single 0 1))).row)).map
            e.symm.toLinearMap := by
        rw [Submodule.map_span]; congr 1; ext u; simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨s | ⟨a, b⟩, rfl⟩
          · exact ⟨_, ⟨Sum.inl s, rfl⟩, (hw'_eval _ s).symm⟩
          · exact ⟨_, ⟨Sum.inr (a, b), rfl⟩, (hd2w'_eval _ a b).symm⟩
        · rintro ⟨_, ⟨s | ⟨a, b⟩, rfl⟩, rfl⟩
          · exact ⟨Sum.inl s, hw'_eval _ s⟩
          · exact ⟨Sum.inr (a, b), hd2w'_eval _ a b⟩
      rw [hmap_span, e.symm.finrank_map_eq]
    have hΔ'0 : eval (Pi.single 0 1) Δ' ≠ 0 := by
      rw [eval_linPullback6]
      change eval (e (Pi.single 0 1)) Δ ≠ 0
      rwa [he0_eq]
    have hw'_span : ∀ q ∈ Projectivization.affineCone X', eval q Δ' ≠ 0 → ∀ hq : q ≠ 0,
        Projectivization.affineTangentSpace X' (Projectivization.mk K q hq) =
          Submodule.span K (Set.range fun s : Fin 3 ↦ fun j ↦ eval q (w' s j)) := by
      intro q hqC hqΔ' hq0
      rw [eval_linPullback6] at hqΔ'
      change eval (e q) Δ ≠ 0 at hqΔ'
      have heq_mk : Projectivization.mk K q hq0 =
          Projectivization.map e.symm.toLinearMap e.symm.injective
            (Projectivization.mk K (e q) (e.map_ne_zero_iff.mpr hq0)) := by
        rw [Projectivization.map_mk]; congr 1; exact (e.symm_apply_apply q).symm
      have heq_cone : e q ∈ cone := by
        rw [Projectivization.affineCone_image_map_linearEquiv] at hqC
        obtain ⟨u, huC, hu_eq⟩ := hqC
        have : e q = u := by rw [← hu_eq, e.apply_symm_apply]
        exact this ▸ huC
      rw [heq_mk, Projectivization.affineTangentSpace_image_map_linearEquiv,
        hw_span (e q) heq_cone hqΔ' (e.map_ne_zero_iff.mpr hq0), Submodule.map_span]
      congr 1; ext u; simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨s, hw'_eval q s⟩
      · rintro ⟨s, rfl⟩
        exact ⟨_, ⟨s, rfl⟩, (hw'_eval q s).symm⟩
    rw [hrk_eq, osc2Mat_rank_eq_three_add_sffQuadRank_at_origin hX' hΔ'0 hw'_span hf]
  let rkSet : Set ℕ :=
    {k : ℕ | ∃ q ∈ cone, q ≠ 0 ∧ eval q Δ ≠ 0 ∧ (osc2Mat w q).rank = k}
  have hrk_ne : rkSet.Nonempty := ⟨_, x₀.rep, hu₀C, hu₀0, hΔ_u₀, rfl⟩
  have hrk_bdd : BddAbove rkSet := ⟨6, by
    rintro _ ⟨q, -, -, -, rfl⟩
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.finrank_le _).trans (by simp)⟩
  let k_max : ℕ := sSup rkSet
  obtain ⟨v_max, hv_maxC, hv_max0, hv_maxΔ, hv_maxrk⟩ :
      ∃ q ∈ cone, q ≠ 0 ∧ eval q Δ ≠ 0 ∧ (osc2Mat w q).rank = k_max :=
    Nat.sSup_mem hrk_ne hrk_bdd
  obtain ⟨e_max, he_max0, _, hX'_max1, hX'_max2, hX'_max3⟩ :=
    exists_coord_normalization_at_point hX hv_maxC hv_max0
  have hX'_max : IsNormalizedSeveriAtOrigin K
      (Projectivization.map e_max.symm.toLinearMap e_max.symm.injective '' X) :=
    ⟨hX'_max1, hX'_max2, hX'_max3⟩
  obtain ⟨f_max, hf_max⟩ := exists_localImplicitFrame hX'_max
  have hk_eq : k_max = 3 + sffQuadRank K f_max :=
    hv_maxrk.symm.trans (hosc_equiv v_max hv_maxC hv_max0 hv_maxΔ e_max he_max0 hX'_max f_max
      hf_max)
  have hsff_le3 : sffQuadRank K f_max ≤ 3 := by
    dsimp only [sffQuadRank]
    rw [← Fintype.range_linearCombination]
    exact (LinearMap.finrank_range_le _).trans (by simp)
  let r_max : ℕ := sffQuadRank K f_max
  have hk_rmax : k_max = 3 + r_max := hk_eq
  obtain ⟨g₁, g₂, hdet_max⟩ := exists_submatrix_det_ne_zero_of_rank_eq_osc hv_maxrk
  let oscPoly (r : Fin 3 ⊕ (Fin 3 × Fin 3)) (j : Fin 6) : MvPolynomial (Fin 6) K :=
    match r with
    | Sum.inl s => w s j
    | Sum.inr ab => ∑ i : Fin 6, w ab.1 i * pderiv i (w ab.2 j)
  let M_osc : Matrix (Fin k_max) (Fin k_max) (MvPolynomial (Fin 6) K) :=
    Matrix.of fun a b ↦ oscPoly (g₁ a) (g₂ b)
  have hM_eval : ∀ q : Fin 6 → K,
      eval q M_osc.det = ((osc2Mat w q).submatrix g₁ g₂).det := fun q ↦ by
    rw [RingHom.map_det]
    congr 1; ext a b
    rcases h : g₁ a with s | ab <;> simp [M_osc, oscPoly, h]
  have hM_notI : M_osc.det ∉ I := fun hm ↦ hdet_max <| (hM_eval v_max).symm.trans <| by
    simpa [aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp hm v_max hv_maxC
  let h_II : MvPolynomial (Fin 6) K := Δ * M_osc.det
  have hh_II_notI : h_II ∉ I := fun hm ↦
    (hX.2.2.1.mem_or_mem hm).elim hΔ_notI hM_notI
  have hle_all : ∀ q ∈ cone, q ≠ 0 → eval q Δ ≠ 0 → (osc2Mat w q).rank ≤ 3 + r_max :=
    fun q hqC hq0 hqΔ ↦ hk_rmax ▸ le_csSup hrk_bdd ⟨q, hqC, hq0, hqΔ, rfl⟩
  refine ⟨r_max, Δ, h_II, w, hsff_le3, hΔ_notI, hh_II_notI, hw_span, hle_all, ?_⟩
  intro v hvC hv0 hvh
  rw [show h_II = Δ * M_osc.det from rfl, eval_mul] at hvh
  have hvΔ : eval v Δ ≠ 0 := left_ne_zero_of_mul hvh
  have hvM : ((osc2Mat w v).submatrix g₁ g₂).det ≠ 0 := by
    rw [← hM_eval]; exact right_ne_zero_of_mul hvh
  have hv_rk : (osc2Mat w v).rank = 3 + r_max := by
    have hge : k_max ≤ (osc2Mat w v).rank := rank_ge_of_submatrix_det_ne_zero_osc hvM
    have hle : (osc2Mat w v).rank ≤ 3 + r_max := hle_all v hvC hv0 hvΔ
    omega
  refine ⟨hvΔ, hv_rk, fun e he0_eq hX' f hf ↦ ?_⟩
  have heq := hv_rk.symm.trans (hosc_equiv v hvC hv0 hvΔ e he0_eq hX' f hf)
  omega

end SecondFundamentalForm

end PaperLib.AlgebraicGeometry.ProjectiveSpace
