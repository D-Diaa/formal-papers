module

public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtBlock

/-!
# Completely Dirichlet Forms and Completely Markovian Semigroups

This module develops matrix-amplified closed accretive forms `matrixAmplifyHS`, `n`-Dirichlet
and completely Dirichlet forms (`IsNDirichletFormHS`, `IsCompletelyDirichletFormHS`), matrix
amplifications of contraction semigroups (`matrixAmplifySemigroup`), and completely Markovian
semigroups (`IsCompletelyMarkovSemigroupHS`) on the Hilbert–Schmidt algebra `𝒯₂(H)`.

## Main declarations

* `PaperLib.OperatorIdeal.matrixAmplifyDomain`, `PaperLib.OperatorIdeal.matrixAmplifyHS`:
  `n`-fold matrix amplification of a closed accretive form on `𝒯₂(H)` to
  `𝒯₂(PiLp 2 (fun _ : Fin n ↦ H))`.
* `PaperLib.OperatorIdeal.IsNDirichletFormHS`, `PaperLib.OperatorIdeal.IsCompletelyDirichletFormHS`,
  `PaperLib.OperatorIdeal.IsCompletelyDirichletFormHS.isDirichletFormHS`: `n`-Dirichlet and
  completely Dirichlet forms relative to `ω`.
* `PaperLib.OperatorIdeal.matrixAmplifySemigroup`,
  `PaperLib.OperatorIdeal.IsCompletelyMarkovSemigroupHS`,
  `PaperLib.OperatorIdeal.IsCompletelyMarkovSemigroupHS.isMarkovSemigroupHS`: `n`-fold
  matrix-amplified contraction semigroups and completely Markovian semigroups relative to `ω`.

## References

* F. Cipriani and J.-L. Sauvageot, *Derivations as square roots of Dirichlet forms*,
  J. Funct. Anal. (2003), doi:10.1016/s0022-1236(03)00085-5.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press
  (2003), doi:10.1017/cbo9780511546631.
* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press (1989),
  doi:10.1017/cbo9780511566158.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Academic Press (1972),
  doi:10.1016/b978-0-12-585001-8.x5001-6.
* B. Sz.-Nagy, C. Foias, H. Bercovici, and L. Kérchy, *Harmonic Analysis of Operators on Hilbert
  Space*, Springer (2010), doi:10.1007/978-1-4419-6094-8.

All results are proved under standard Lean axioms.
-/

open scoped InnerProductSpace NNReal
open PaperLib.OperatorIdeal (HilbertSchmidtOp)
open TauCeti (OperatorGauge)

namespace PaperLib.OperatorIdeal

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Matrix Amplification of Closed Accretive Forms -/

/-- The `n`-fold matrix-amplification domain consisting of Hilbert–Schmidt block matrices whose
entries all belong to `a.domain`. -/
def matrixAmplifyDomain (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) :
    Submodule ℂ
      (HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H))) where
  carrier := {X | ∀ i j : Fin n, hsBlockEntry n X i j ∈ a.domain}
  add_mem' hX hY i j := by
    rw [hsBlockEntry_add]; exact a.domain.add_mem (hX i j) (hY i j)
  zero_mem' i j := by
    rw [hsBlockEntry_zero]; exact a.domain.zero_mem
  smul_mem' c X hX i j := by
    rw [hsBlockEntry_smul]; exact a.domain.smul_mem c (hX i j)

/-- Unfolding identity for `matrixAmplifyDomain`. -/
theorem matrixAmplifyDomain_def (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) :
    (matrixAmplifyDomain n a :
      Set (HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)))) =
      {X | ∀ i j : Fin n, hsBlockEntry n X i j ∈ a.domain} := by rfl

/-- Membership characterization for `matrixAmplifyDomain`. -/
@[grind =]
theorem mem_matrixAmplifyDomain_iff {n : ℕ}
    {a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)}
    {X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H))} :
    X ∈ matrixAmplifyDomain n a ↔ ∀ i j : Fin n, hsBlockEntry n X i j ∈ a.domain := by rfl

private noncomputable def blockSub (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H))
    (X : matrixAmplifyDomain n a) (i j : Fin n) : a.domain :=
  ⟨hsBlockEntry n X.1 i j, X.2 i j⟩

private theorem blockSub_add (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H))
    (X Y : matrixAmplifyDomain n a) (i j : Fin n) :
    blockSub n a (X + Y) i j = blockSub n a X i j + blockSub n a Y i j :=
  Subtype.ext (hsBlockEntry_add n X.1 Y.1 i j)

private theorem blockSub_sub (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H))
    (X Y : matrixAmplifyDomain n a) (i j : Fin n) :
    blockSub n a (X - Y) i j = blockSub n a X i j - blockSub n a Y i j :=
  Subtype.ext (hsBlockEntry_sub n X.1 Y.1 i j)

private theorem blockSub_smul (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H))
    (c : ℂ) (X : matrixAmplifyDomain n a) (i j : Fin n) :
    blockSub n a (c • X) i j = c • blockSub n a X i j :=
  Subtype.ext (hsBlockEntry_smul n c X.1 i j)

private theorem matrixAmplifyDomain_dense (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) :
    Dense (matrixAmplifyDomain n a).carrier := by
  rw [Metric.dense_iff]
  intro X ε hε
  by_cases hn : n = 0
  · refine ⟨0, ?_, (matrixAmplifyDomain n a).zero_mem⟩
    have hX0 : X = 0 := by
      rw [← norm_eq_zero]
      have hsq : ‖X‖ ^ 2 = 0 := by
        rw [norm_sq_eq_sum_hsBlockEntry]
        subst hn
        simp
      exact sq_eq_zero_iff.mp hsq
    simpa [hX0] using hε
  · have _hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hδ : 0 < ε / (2 * (n : ℝ)) := by positivity
    have hex : ∀ i j : Fin n, ∃ y ∈ a.domain, dist y (hsBlockEntry n X i j) < ε / (2 * n) :=
      fun i j ↦ by
        obtain ⟨y, hy_ball, hy_dom⟩ := Metric.dense_iff.1 a.dense_domain (hsBlockEntry n X i j)
          (ε / (2 * n)) hδ
        exact ⟨y, hy_dom, Metric.mem_ball.1 hy_ball⟩
    choose M hM_dom hM_dist using hex
    refine ⟨hsOfBlock n M, ?_, fun i j ↦ by rw [hsBlockEntry_hsOfBlock]; exact hM_dom i j⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖hsOfBlock n M - X‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_eq_sum_hsBlockEntry]
      calc ∑ i : Fin n, ∑ j : Fin n, ‖hsBlockEntry n (hsOfBlock n M - X) i j‖ ^ 2
          = ∑ i : Fin n, ∑ j : Fin n, ‖M i j - hsBlockEntry n X i j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsBlockEntry_sub, hsBlockEntry_hsOfBlock]
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (ε / (2 * n)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hlt := hM_dist i j
            rw [dist_eq_norm] at hlt
            exact sq_le_sq' (by linarith [norm_nonneg (M i j - hsBlockEntry n X i j)]) hlt.le
        _ = (n : ℝ) * ((n : ℝ) * (ε / (2 * n)) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ε ^ 2 / 4 := by field_simp; ring
        _ < ε ^ 2 := by nlinarith
    nlinarith [norm_nonneg (hsOfBlock n M - X)]

private noncomputable def matrixAmplifySesq (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) :
    matrixAmplifyDomain n a →ₗ[ℂ] matrixAmplifyDomain n a →ₗ⋆[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y ↦ ∑ i : Fin n, ∑ j : Fin n, a.form (blockSub n a X i j) (blockSub n a Y i j)
      map_add' := fun Y₁ Y₂ ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockSub_add, map_add]
      map_smul' := fun c Y ↦ by
        simp only [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockSub_smul, map_smulₛₗ, smul_eq_mul] }
  map_add' X₁ X₂ := by
    ext Y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockSub_add, map_add, LinearMap.add_apply]
  map_smul' c X := by
    ext Y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockSub_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]

private theorem matrixAmplifySesq_apply (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H))
    (X Y : matrixAmplifyDomain n a) :
    matrixAmplifySesq n a X Y =
      ∑ i : Fin n, ∑ j : Fin n, a.form (blockSub n a X i j) (blockSub n a Y i j) := rfl

private theorem matrixAmplifyHS_continuous_bound (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H))
    (X Y : matrixAmplifyDomain n a) :
    ‖matrixAmplifySesq n a X Y‖ ≤
      a.continuityConst *
        Real.sqrt ((matrixAmplifySesq n a X X).re + ‖(X : _)‖ ^ 2) *
        Real.sqrt ((matrixAmplifySesq n a Y Y).re + ‖(Y : _)‖ ^ 2) := by
  rw [matrixAmplifySesq_apply, matrixAmplifySesq_apply, matrixAmplifySesq_apply]
  let f : Fin n × Fin n → ℝ := fun p ↦
    Real.sqrt ((a.form (blockSub n a X p.1 p.2) (blockSub n a X p.1 p.2)).re +
      ‖(blockSub n a X p.1 p.2).1‖ ^ 2)
  let g : Fin n × Fin n → ℝ := fun p ↦
    Real.sqrt ((a.form (blockSub n a Y p.1 p.2) (blockSub n a Y p.1 p.2)).re +
      ‖(blockSub n a Y p.1 p.2).1‖ ^ 2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n)) f g
  have hsq_eq (Z : matrixAmplifyDomain n a) :
      ∑ p : Fin n × Fin n,
        (Real.sqrt ((a.form (blockSub n a Z p.1 p.2) (blockSub n a Z p.1 p.2)).re +
          ‖(blockSub n a Z p.1 p.2).1‖ ^ 2)) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n,
        (a.form (blockSub n a Z i j) (blockSub n a Z i j)).re) + ‖Z.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type, norm_sq_eq_sum_hsBlockEntry, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Real.sq_sqrt (add_nonneg (a.accretive _) (sq_nonneg _))
  have hprod_le : ∑ p : Fin n × Fin n, f p * g p ≤
      Real.sqrt (∑ p : Fin n × Fin n, f p ^ 2) * Real.sqrt (∑ p : Fin n × Fin n, g p ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  calc ‖∑ i : Fin n, ∑ j : Fin n, a.form (blockSub n a X i j) (blockSub n a Y i j)‖
      ≤ ∑ i : Fin n, ∑ j : Fin n, ‖a.form (blockSub n a X i j) (blockSub n a Y i j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, a.continuityConst * (f (i, j) * g (i, j)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        simpa [f, g, mul_assoc] using a.continuous_bound (blockSub n a X i j) (blockSub n a Y i j)
    _ = a.continuityConst * ∑ p : Fin n × Fin n, f p * g p := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ a.continuityConst *
          (Real.sqrt (∑ p : Fin n × Fin n, f p ^ 2) * Real.sqrt (∑ p : Fin n × Fin n, g p ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_le a.continuityConst_pos.le
    _ = a.continuityConst *
          Real.sqrt ((∑ i : Fin n, ∑ j : Fin n,
            a.form (blockSub n a X i j) (blockSub n a X i j)).re + ‖X.1‖ ^ 2) *
          Real.sqrt ((∑ i : Fin n, ∑ j : Fin n,
            a.form (blockSub n a Y i j) (blockSub n a Y i j)).re + ‖Y.1‖ ^ 2) := by
        simp only [Complex.re_sum, ← hsq_eq X, ← hsq_eq Y, f, g, mul_assoc]

private theorem matrixAmplifyHS_isClosed (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H))
    (u : ℕ → matrixAmplifyDomain n a)
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
      (matrixAmplifySesq n a (u m - u k) (u m - u k)).re + ‖((u m - u k : _) : _)‖ ^ 2 < ε) :
    ∃ v : matrixAmplifyDomain n a, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
      (matrixAmplifySesq n a (u k - v) (u k - v)).re + ‖((u k - v : _) : _)‖ ^ 2 < ε := by
  have hentry_cauchy (i j : Fin n) :
      ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
        (a.form (blockSub n a (u m) i j - blockSub n a (u k) i j)
          (blockSub n a (u m) i j - blockSub n a (u k) i j)).re +
          ‖((blockSub n a (u m) i j - blockSub n a (u k) i j : a.domain) : _)‖ ^ 2 < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    set d : matrixAmplifyDomain n a := u m - u k
    have htot := hN m hm k hk
    rw [matrixAmplifySesq_apply, Complex.re_sum] at htot
    simp_rw [Complex.re_sum] at htot
    have hnormd : ‖u m - u k‖ ^ 2 =
        ∑ r : Fin n, ∑ s : Fin n, ‖hsBlockEntry n d.1 r s‖ ^ 2 :=
      norm_sq_eq_sum_hsBlockEntry n d.1
    rw [hnormd] at htot
    have hnorm_entry : ‖(blockSub n a d i j).1‖ ^ 2 = ‖hsBlockEntry n d.1 i j‖ ^ 2 := rfl
    have hterm_le :
        (a.form (blockSub n a d i j) (blockSub n a d i j)).re + ‖(blockSub n a d i j).1‖ ^ 2 ≤
        (∑ r : Fin n, ∑ s : Fin n, (a.form (blockSub n a d r s) (blockSub n a d r s)).re) +
          ∑ r : Fin n, ∑ s : Fin n, ‖hsBlockEntry n d.1 r s‖ ^ 2 := by
      rw [hnorm_entry]
      apply add_le_add
      · exact (Finset.single_le_sum (fun s _ ↦ a.accretive _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ a.accretive _)
            (Finset.mem_univ i))
      · exact (Finset.single_le_sum (fun s _ ↦ sq_nonneg (‖hsBlockEntry n d.1 i s‖))
            (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦
            sq_nonneg (‖hsBlockEntry n d.1 r s‖)) (Finset.mem_univ i))
    have hsub : blockSub n a d i j = blockSub n a (u m) i j - blockSub n a (u k) i j :=
      blockSub_sub n a (u m) (u k) i j
    rw [hsub] at hterm_le
    exact hterm_le.trans_lt htot
  have hex_lim : ∀ i j : Fin n, ∃ v : a.domain, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
      (a.form (blockSub n a (u k) i j - v) (blockSub n a (u k) i j - v)).re +
        ‖((blockSub n a (u k) i j - v : a.domain) : _)‖ ^ 2 < ε :=
    fun i j ↦ a.isClosed_form (fun k ↦ blockSub n a (u k) i j) (hentry_cauchy i j)
  choose V hV using hex_lim
  let v : matrixAmplifyDomain n a :=
    ⟨hsOfBlock n (fun i j ↦ (V i j).1), fun i j ↦ by rw [hsBlockEntry_hsOfBlock]; exact (V i j).2⟩
  refine ⟨v, fun ε hε ↦ ?_⟩
  by_cases hn : n = 0
  · refine ⟨0, fun k _ ↦ ?_⟩
    subst hn
    have hnorm0 : ‖u k - v‖ ^ 2 = 0 := by
      have h1 : ‖u k - v‖ = ‖((u k - v : matrixAmplifyDomain 0 a) :
          HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin 0 ↦ H)) (PiLp 2 (fun _ : Fin 0 ↦ H)))‖ := rfl
      rw [h1, norm_sq_eq_sum_hsBlockEntry, Finset.sum_eq_zero (fun i _ ↦ Fin.elim0 i)]
    have hsesq0 : (matrixAmplifySesq 0 a (u k - v) (u k - v)).re = 0 := by
      rw [matrixAmplifySesq_apply, Finset.sum_eq_zero (fun i _ ↦ Fin.elim0 i), Complex.zero_re]
    rw [hsesq0, hnorm0, zero_add]
    exact hε
  · have hnpos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by
      have _hnpos1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      positivity
    have hε' : 0 < ε / ((n : ℝ) * (n : ℝ)) := div_pos hε hnpos
    choose N hN using fun p : Fin n × Fin n ↦ hV p.1 p.2 (ε / ((n : ℝ) * (n : ℝ))) hε'
    refine ⟨Finset.univ.sup N, fun k hk ↦ ?_⟩
    set d : matrixAmplifyDomain n a := u k - v
    rw [matrixAmplifySesq_apply, Complex.re_sum]
    simp_rw [Complex.re_sum]
    have hnormd : ‖u k - v‖ ^ 2 =
        ∑ r : Fin n, ∑ s : Fin n, ‖hsBlockEntry n d.1 r s‖ ^ 2 :=
      norm_sq_eq_sum_hsBlockEntry n d.1
    rw [hnormd, ← Finset.sum_add_distrib]
    have hsub (i j : Fin n) : blockSub n a d i j = blockSub n a (u k) i j - V i j := by
      apply Subtype.ext
      change hsBlockEntry n ((u k).1 - v.1) i j = hsBlockEntry n (u k).1 i j - (V i j).1
      rw [hsBlockEntry_sub, hsBlockEntry_hsOfBlock]
    calc ∑ i : Fin n, ((∑ j : Fin n, (a.form (blockSub n a d i j) (blockSub n a d i j)).re) +
            ∑ j : Fin n, ‖hsBlockEntry n d.1 i j‖ ^ 2)
        = ∑ i : Fin n, ∑ j : Fin n,
            ((a.form (blockSub n a (u k) i j - V i j) (blockSub n a (u k) i j - V i j)).re +
              ‖((blockSub n a (u k) i j - V i j : a.domain) : _)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hval : hsBlockEntry n d.1 i j = ((blockSub n a (u k) i j - V i j : a.domain) : _) :=
            congrArg Subtype.val (hsub i j)
          rw [hsub i j, hval]
          rfl
      _ < ∑ _i : Fin n, ∑ _j : Fin n, (ε / ((n : ℝ) * (n : ℝ))) := by
          have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
          refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦
            Finset.sum_lt_sum_of_nonempty hne fun j _ ↦
              hN (i, j) k ((Finset.le_sup (Finset.mem_univ (i, j))).trans hk)
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

/-- The `n`-fold matrix amplification of a closed accretive form `a` on `𝒯₂(H)`, acting on
`𝒯₂(PiLp 2 (fun _ : Fin n ↦ H))` by summing `a` over all `n²` matrix blocks. -/
noncomputable def matrixAmplifyHS (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) :
    SectorialForm.ClosedAccretiveForm
      (HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H))) where
  domain := matrixAmplifyDomain n a
  dense_domain := matrixAmplifyDomain_dense n a
  form := matrixAmplifySesq n a
  accretive X := by
    rw [matrixAmplifySesq_apply, Complex.re_sum]
    simp_rw [Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ a.accretive _
  continuityConst := a.continuityConst
  continuityConst_pos := a.continuityConst_pos
  continuous_bound := matrixAmplifyHS_continuous_bound n a
  isClosed_form := matrixAmplifyHS_isClosed n a

/-- Domain unfolding identity for `matrixAmplifyHS`. -/
theorem matrixAmplifyHS_def (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) :
    (matrixAmplifyHS n a).domain = matrixAmplifyDomain n a := by rfl

/-- Membership characterization for the domain of `matrixAmplifyHS n a`. -/
@[grind =]
theorem matrixAmplifyHS_domain_iff (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H))
    (X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H))) :
    X ∈ (matrixAmplifyHS n a).domain ↔ ∀ i j : Fin n, hsBlockEntry n X i j ∈ a.domain := by rfl

/-- Evaluation of the amplified form `matrixAmplifyHS n a`. -/
theorem matrixAmplifyHS_form_apply (n : ℕ)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H))
    (X Y : (matrixAmplifyHS n a).domain) :
    (matrixAmplifyHS n a).form X Y =
      ∑ i : Fin n, ∑ j : Fin n,
        a.form ⟨hsBlockEntry n X.1 i j, (matrixAmplifyHS_domain_iff n a X.1).1 X.2 i j⟩
          ⟨hsBlockEntry n Y.1 i j, (matrixAmplifyHS_domain_iff n a Y.1).1 Y.2 i j⟩ := by rfl

/-! ### 2. `n`-Dirichlet and Completely Dirichlet Forms -/

/-- A closed accretive form `a` on `𝒯₂(H)` is **`n`-Dirichlet** relative to `ω` if its `n`-fold
matrix amplification is a Dirichlet form relative to `τ_n ⊗ ω`. -/
def IsNDirichletFormHS (n : ℕ) (hn : 0 < n) (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) : Prop :=
  IsDirichletFormHS (matrixAmplifyState n hn ω)
    (isTraceClassPositive_matrixAmplifyState n hn hω) (matrixAmplifyHS n a)

/-- Unfolding identity for `IsNDirichletFormHS`. -/
theorem isNDirichletFormHS_def (n : ℕ) (hn : 0 < n) (ω : TraceClassEnd H)
    (hω : IsTraceClassPositive ω)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) :
    IsNDirichletFormHS n hn ω hω a ↔
      IsDirichletFormHS (matrixAmplifyState n hn ω)
        (isTraceClassPositive_matrixAmplifyState n hn hω) (matrixAmplifyHS n a) := by rfl

/-- Characterization of `IsNDirichletFormHS`. -/
@[grind =]
theorem isNDirichletFormHS_iff {n : ℕ} {hn : 0 < n} {ω : TraceClassEnd H}
    {hω : IsTraceClassPositive ω}
    {a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)} :
    IsNDirichletFormHS n hn ω hω a ↔
      IsDirichletFormHS (matrixAmplifyState n hn ω)
        (isTraceClassPositive_matrixAmplifyState n hn hω) (matrixAmplifyHS n a) := by rfl

/-- A closed accretive form `a` on `𝒯₂(H)` is **completely Dirichlet** relative to `ω` if it is
`n`-Dirichlet for every `n > 0`. -/
def IsCompletelyDirichletFormHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), IsNDirichletFormHS n hn ω hω a

/-- Unfolding identity for `IsCompletelyDirichletFormHS`. -/
theorem isCompletelyDirichletFormHS_def (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) :
    IsCompletelyDirichletFormHS ω hω a ↔
      ∀ (n : ℕ) (hn : 0 < n), IsNDirichletFormHS n hn ω hω a := by rfl

/-- Characterization of `IsCompletelyDirichletFormHS`. -/
@[grind =]
theorem isCompletelyDirichletFormHS_iff {ω : TraceClassEnd H} {hω : IsTraceClassPositive ω}
    {a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)} :
    IsCompletelyDirichletFormHS ω hω a ↔
      ∀ (n : ℕ) (hn : 0 < n), IsNDirichletFormHS n hn ω hω a := by rfl

/-- Every completely Dirichlet form is a Dirichlet form (by specializing to `n = 1`). -/
theorem IsCompletelyDirichletFormHS.isDirichletFormHS {ω : TraceClassEnd H}
    {hω : IsTraceClassPositive ω}
    {a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)}
    (ha : IsCompletelyDirichletFormHS ω hω a) : IsDirichletFormHS ω hω a := by
  have h1 := isDirichletFormHS_iff.mp (ha 1 Nat.one_pos)
  rw [isSymmetricClosedForm_iff] at h1
  obtain ⟨hsym, hreal, hpos, htr⟩ := h1
  let lift : a.domain → (matrixAmplifyHS 1 a).domain := fun u ↦
    ⟨hsOfBlock 1 (fun _ _ ↦ u.1), fun i j ↦ by rw [hsBlockEntry_hsOfBlock]; exact u.2⟩
  have hform_lift (u v : a.domain) : (matrixAmplifyHS 1 a).form (lift u) (lift v) = a.form u v := by
    rw [matrixAmplifyHS_form_apply]
    simp only [Fin.sum_univ_one]
    have hl : ∀ w : a.domain,
        (⟨hsBlockEntry 1 (lift w).1 0 0,
          (matrixAmplifyHS_domain_iff 1 a (lift w).1).1 (lift w).2 0 0⟩ : a.domain) = w :=
      fun w ↦ Subtype.ext (hsBlockEntry_hsOfBlock 1 _ 0 0)
    rw [hl u, hl v]
  rw [isDirichletFormHS_iff, isSymmetricClosedForm_iff]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← hform_lift u v, ← hform_lift v u]
    exact hsym (lift u) (lift v)
  · obtain ⟨hu', heq⟩ := hreal (lift u)
    have hmem : star u.1 ∈ a.domain := by
      have h0 := hu' 0 0
      simpa [lift, finOne_star] using h0
    refine ⟨hmem, ?_⟩
    have hst : (⟨star (lift u).1, hu'⟩ : (matrixAmplifyHS 1 a).domain) = lift ⟨star u.1, hmem⟩ :=
      Subtype.ext (finOne_star u.1)
    rw [hst, hform_lift, hform_lift] at heq
    exact heq
  · have hlift_sa : IsSelfAdjoint (lift u).1 := by
      change star (hsOfBlock 1 (fun _ _ ↦ u.1)) = hsOfBlock 1 (fun _ _ ↦ u.1)
      rw [finOne_star, hu.star_eq]
    obtain ⟨hpos', hle⟩ := hpos (lift u) hlift_sa
    have hmem : hsPosPart u.1 ∈ a.domain := by
      have h0 := hpos' 0 0
      simpa [lift, finOne_hsPosPart] using h0
    refine ⟨hmem, ?_⟩
    have hst : (⟨hsPosPart (lift u).1, hpos'⟩ : (matrixAmplifyHS 1 a).domain) =
        lift ⟨hsPosPart u.1, hmem⟩ := Subtype.ext (finOne_hsPosPart u.1)
    rw [hst, hform_lift, hform_lift] at hle
    exact hle
  · have hlift_sa : IsSelfAdjoint (lift u).1 := by
      change star (hsOfBlock 1 (fun _ _ ↦ u.1)) = hsOfBlock 1 (fun _ _ ↦ u.1)
      rw [finOne_star, hu.star_eq]
    obtain ⟨htr', hle⟩ := htr (lift u) hlift_sa
    have hmem : hsTruncate ω hω u.1 ∈ a.domain := by
      have h0 := htr' 0 0
      dsimp only [lift] at h0
      rw [finOne_hsTruncate ω hω u.1, hsBlockEntry_hsOfBlock] at h0
      exact h0
    refine ⟨hmem, ?_⟩
    have hst : (⟨hsTruncate (matrixAmplifyState 1 Nat.one_pos ω)
        (isTraceClassPositive_matrixAmplifyState 1 Nat.one_pos hω) (lift u).1, htr'⟩ :
        (matrixAmplifyHS 1 a).domain) = lift ⟨hsTruncate ω hω u.1, hmem⟩ :=
      Subtype.ext (finOne_hsTruncate ω hω u.1)
    rw [hst, hform_lift, hform_lift] at hle
    exact hle

/-! ### 3. Matrix-Amplified Contraction Semigroups and Complete Markovianity -/

private noncomputable def matrixAmplifyOp (n : ℕ)
    (T : HilbertSchmidtOp ℂ H H →L[ℝ] HilbertSchmidtOp ℂ H H) (hT : ‖T‖ ≤ 1) :
    HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)) →L[ℝ]
      HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H)) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ hsOfBlock n (fun i j ↦ T (hsBlockEntry n X i j))
      map_add' := fun X Y ↦ by
        rw [← hsOfBlock_hsBlockEntry n (hsOfBlock n (fun i j ↦ T (hsBlockEntry n X i j)) +
          hsOfBlock n (fun i j ↦ T (hsBlockEntry n Y i j)))]
        congr 1; ext i j
        simp [hsBlockEntry_add, map_add]
      map_smul' := fun r X ↦ by
        have hblock (i j : Fin n) : hsBlockEntry n (r • X) i j = r • hsBlockEntry n X i j := by
          rw [← Complex.coe_smul r X, hsBlockEntry_smul, Complex.coe_smul]
        rw [RingHom.id_apply,
          ← hsOfBlock_hsBlockEntry n (r • hsOfBlock n (fun i j ↦ T (hsBlockEntry n X i j)))]
        congr 1; ext i j
        have hsmul : hsBlockEntry n (r • hsOfBlock n (fun i j ↦ T (hsBlockEntry n X i j))) i j =
            r • T (hsBlockEntry n X i j) := by
          rw [← Complex.coe_smul r _, hsBlockEntry_smul, hsBlockEntry_hsOfBlock, Complex.coe_smul]
        rw [hblock i j, map_smul, hsmul] }
    1 fun X ↦ by
      rw [one_mul]
      change ‖hsOfBlock n (fun i j ↦ T (hsBlockEntry n X i j))‖ ≤ ‖X‖
      have hsq : ‖hsOfBlock n (fun i j ↦ T (hsBlockEntry n X i j))‖ ^ 2 ≤ ‖X‖ ^ 2 := by
        rw [norm_sq_eq_sum_hsBlockEntry, norm_sq_eq_sum_hsBlockEntry]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [hsBlockEntry_hsOfBlock]
        have hle : ‖T (hsBlockEntry n X i j)‖ ≤ ‖hsBlockEntry n X i j‖ :=
          (T.le_opNorm _).trans (by
            have hmul := mul_le_mul_of_nonneg_right hT (norm_nonneg (hsBlockEntry n X i j))
            rwa [one_mul] at hmul)
        exact sq_le_sq' (by linarith [norm_nonneg (T (hsBlockEntry n X i j))]) hle
      nlinarith [norm_nonneg (hsOfBlock n (fun i j ↦ T (hsBlockEntry n X i j))), norm_nonneg X]

/-- The `n`-fold matrix amplification `id_n ⊗ S_t` of a contraction semigroup `S` on `𝒯₂(H)`. -/
noncomputable def matrixAmplifySemigroup (n : ℕ)
    (S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)) :
    TauCeti.Semigroups.ContractionSemigroup
      (HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H))) where
  toFun t := matrixAmplifyOp n (S t) (S.contracting t)
  map_zero' := ContinuousLinearMap.ext fun X ↦ by
    change hsOfBlock n (fun i j ↦ S 0 (hsBlockEntry n X i j)) = X
    have h0 (i j : Fin n) : S 0 (hsBlockEntry n X i j) = hsBlockEntry n X i j := by
      rw [← S.toStronglyContinuousSemigroup_apply 0,
        S.toStronglyContinuousSemigroup.map_zero_apply]
    simp_rw [h0]
    exact hsOfBlock_hsBlockEntry n X
  map_add' s t := ContinuousLinearMap.ext fun X ↦ by
    change hsOfBlock n (fun i j ↦ S (s + t) (hsBlockEntry n X i j)) =
      hsOfBlock n (fun i j ↦ S s (hsBlockEntry n
        (hsOfBlock n (fun r c ↦ S t (hsBlockEntry n X r c))) i j))
    congr 1; ext i j
    rw [hsBlockEntry_hsOfBlock, ← S.toStronglyContinuousSemigroup_apply (s + t),
      S.toStronglyContinuousSemigroup.map_add_apply,
      S.toStronglyContinuousSemigroup_apply, S.toStronglyContinuousSemigroup_apply]
  continuousAt_zero' X := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    by_cases hn : n = 0
    · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
      have h0 : matrixAmplifyOp n (S t) (S.contracting t) X -
          matrixAmplifyOp n (S 0) (S.contracting 0) X = 0 := by
        rw [← norm_eq_zero]
        have hsq : ‖matrixAmplifyOp n (S t) (S.contracting t) X -
            matrixAmplifyOp n (S 0) (S.contracting 0) X‖ ^ 2 = 0 := by
          rw [norm_sq_eq_sum_hsBlockEntry]
          subst hn
          simp
        exact sq_eq_zero_iff.mp hsq
      simpa [dist_eq_norm, h0] using hε
    · have _hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hε' : 0 < ε / (2 * (n : ℝ)) := by positivity
      have hex : ∀ p : Fin n × Fin n, ∃ δ > 0, ∀ t : ℝ≥0, dist t 0 < δ →
          dist (S t (hsBlockEntry n X p.1 p.2)) (S 0 (hsBlockEntry n X p.1 p.2)) <
            ε / (2 * (n : ℝ)) := fun p ↦
        Metric.continuousAt_iff.1 (S.toStronglyContinuousSemigroup.continuousAt_zero _) _ hε'
      choose δ hδ_pos hδ using hex
      have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨(⟨0, Nat.pos_of_ne_zero hn⟩, ⟨0, Nat.pos_of_ne_zero hn⟩)⟩
      refine ⟨Finset.univ.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun p _ ↦ hδ_pos p, fun t ht ↦ ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖matrixAmplifyOp n (S t) (S.contracting t) X -
          matrixAmplifyOp n (S 0) (S.contracting 0) X‖ ^ 2 < ε ^ 2 := by
        rw [norm_sq_eq_sum_hsBlockEntry]
        calc ∑ i : Fin n, ∑ j : Fin n,
              ‖hsBlockEntry n (matrixAmplifyOp n (S t) (S.contracting t) X -
                matrixAmplifyOp n (S 0) (S.contracting 0) X) i j‖ ^ 2
            = ∑ i : Fin n, ∑ j : Fin n,
                ‖S t (hsBlockEntry n X i j) - S 0 (hsBlockEntry n X i j)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hsBlockEntry_sub]; simp [matrixAmplifyOp]
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (ε / (2 * (n : ℝ))) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hlt := hδ (i, j) t (ht.trans_le (Finset.inf'_le δ (Finset.mem_univ (i, j))))
              rw [dist_eq_norm] at hlt
              exact sq_le_sq' (by linarith [norm_nonneg (S t (hsBlockEntry n X i j) -
                S 0 (hsBlockEntry n X i j))]) hlt.le
          _ = ε ^ 2 / 4 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp; ring
          _ < ε ^ 2 := by nlinarith
      nlinarith [norm_nonneg (matrixAmplifyOp n (S t) (S.contracting t) X -
        matrixAmplifyOp n (S 0) (S.contracting 0) X)]
  contracting t := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Unfolding identity for `matrixAmplifySemigroup`. -/
theorem matrixAmplifySemigroup_def (n : ℕ)
    (S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)) (t : ℝ≥0) :
    ⇑(matrixAmplifySemigroup n S t) =
      fun X ↦ hsOfBlock n (fun i j ↦ S t (hsBlockEntry n X i j)) := by rfl

/-- Pointwise evaluation of `matrixAmplifySemigroup`. -/
theorem matrixAmplifySemigroup_apply (n : ℕ)
    (S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H))
    (t : ℝ≥0)
    (X : HilbertSchmidtOp ℂ (PiLp 2 (fun _ : Fin n ↦ H)) (PiLp 2 (fun _ : Fin n ↦ H))) :
    matrixAmplifySemigroup n S t X = hsOfBlock n (fun i j ↦ S t (hsBlockEntry n X i j)) := by rfl

/-- A contraction semigroup `S` on `𝒯₂(H)` is **completely Markovian** relative to `ω` if its
`n`-fold matrix amplification is Markovian relative to `τ_n ⊗ ω` for all `n > 0`. -/
def IsCompletelyMarkovSemigroupHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
    IsMarkovSemigroupHS (matrixAmplifyState n hn ω)
      (isTraceClassPositive_matrixAmplifyState n hn hω) (matrixAmplifySemigroup n S)

/-- Unfolding identity for `IsCompletelyMarkovSemigroupHS`. -/
theorem isCompletelyMarkovSemigroupHS_def (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)) :
    IsCompletelyMarkovSemigroupHS ω hω S ↔
      ∀ (n : ℕ) (hn : 0 < n),
        IsMarkovSemigroupHS (matrixAmplifyState n hn ω)
          (isTraceClassPositive_matrixAmplifyState n hn hω) (matrixAmplifySemigroup n S) := by rfl

/-- Characterization of `IsCompletelyMarkovSemigroupHS`. -/
@[grind =]
theorem isCompletelyMarkovSemigroupHS_iff {ω : TraceClassEnd H} {hω : IsTraceClassPositive ω}
    {S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)} :
    IsCompletelyMarkovSemigroupHS ω hω S ↔
      ∀ (n : ℕ) (hn : 0 < n),
        IsMarkovSemigroupHS (matrixAmplifyState n hn ω)
          (isTraceClassPositive_matrixAmplifyState n hn hω) (matrixAmplifySemigroup n S) := by rfl

/-- Every completely Markovian semigroup is Markovian (by specializing to `n = 1`). -/
theorem IsCompletelyMarkovSemigroupHS.isMarkovSemigroupHS {ω : TraceClassEnd H}
    {hω : IsTraceClassPositive ω}
    {S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)}
    (hS : IsCompletelyMarkovSemigroupHS ω hω S) : IsMarkovSemigroupHS ω hω S := by
  rw [isCompletelyMarkovSemigroupHS_iff] at hS
  rw [isMarkovSemigroupHS_iff]
  intro t x hx0 hxle
  set e := (finOneEquiv (H := H)).conjStarAlgEquiv
  have h10 : 0 ≤ (hsOfBlock 1 (fun _ _ ↦ x)).toContinuousLinearMap := by
    rw [finOne_hsOfBlock_toCLM]; exact map_nonneg e hx0
  have h1le : (hsOfBlock 1 (fun _ _ ↦ x)).toContinuousLinearMap ≤
      (stateSqrtHS (matrixAmplifyState 1 Nat.one_pos ω)
        (isTraceClassPositive_matrixAmplifyState 1 Nat.one_pos hω)).toContinuousLinearMap := by
    rw [finOne_stateSqrtHS ω hω, finOne_hsOfBlock_toCLM, finOne_hsOfBlock_toCLM]
    exact sub_nonneg.mp (by rw [← map_sub]; exact map_nonneg e (sub_nonneg.mpr hxle))
  obtain ⟨hres0, hresle⟩ :=
    (isMarkovSemigroupHS_iff.mp (hS 1 Nat.one_pos)) t (hsOfBlock 1 (fun _ _ ↦ x)) h10 h1le
  have happly : matrixAmplifySemigroup 1 S t (hsOfBlock 1 (fun _ _ ↦ x)) =
      hsOfBlock 1 (fun _ _ ↦ S t x) := by
    rw [matrixAmplifySemigroup_apply]; simp
  rw [happly, finOne_hsOfBlock_toCLM] at hres0 hresle
  rw [finOne_stateSqrtHS ω hω, finOne_hsOfBlock_toCLM] at hresle
  constructor
  · have h := map_nonneg e.symm hres0
    rwa [e.symm_apply_apply] at h
  · have h := map_nonneg e.symm (sub_nonneg.mpr hresle)
    rw [map_sub, e.symm_apply_apply, e.symm_apply_apply] at h
    exact sub_nonneg.mp h

/-! ### 4. Non-Degenerate Witness on `EuclideanSpace ℂ (Fin 2)` -/

private noncomputable def zeroClosedForm (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    SectorialForm.ClosedAccretiveForm E where
  domain := ⊤
  dense_domain := by simp
  form := 0
  accretive _ := le_rfl
  continuityConst := 1
  continuityConst_pos := zero_lt_one
  continuous_bound _ _ := by
    simp only [LinearMap.zero_apply, norm_zero]
    positivity
  isClosed_form u hu := by
    have hc : CauchySeq (fun k ↦ (u k : E)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      have h := hN m hm k hk
      simp only [LinearMap.zero_apply, Complex.zero_re, zero_add, Submodule.coe_sub] at h
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((u m : E) - (u k : E))]
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨v, Submodule.mem_top⟩, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    simp only [LinearMap.zero_apply, Complex.zero_re, zero_add, Submodule.coe_sub]
    have h := hN k hk
    rw [dist_eq_norm] at h
    calc ‖(u k : E) - v‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg ((u k : E) - v), Real.sqrt_nonneg ε]) h
      _ = ε := Real.sq_sqrt hε.le

private def idContractionSemigroup (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TauCeti.Semigroups.ContractionSemigroup E where
  toFun _ := ContinuousLinearMap.id ℝ E
  map_zero' := rfl
  map_add' _ _ := rfl
  continuousAt_zero' _ := continuousAt_const
  contracting _ := ContinuousLinearMap.norm_id_le

/-- Non-degenerate joint witness on `EuclideanSpace ℂ (Fin 2)` showing that faithful density
states, completely Dirichlet forms (hence Dirichlet forms), and completely Markovian
Hilbert–Schmidt semigroups (hence Markovian semigroups) are jointly inhabited. -/
private theorem exists_completelyDirichletForm_euclidFinTwo_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
    ∃ (ω : TraceClassEnd (EuclideanSpace ℂ (Fin 2)))
      (hω : IsFaithfulDensityState ω)
      (a : SectorialForm.ClosedAccretiveForm
        (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))))
      (S : TauCeti.Semigroups.ContractionSemigroup
        (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)))),
      IsCompletelyDirichletFormHS ω hω.isTraceClassPositive a ∧
      IsDirichletFormHS ω hω.isTraceClassPositive a ∧
      IsCompletelyMarkovSemigroupHS ω hω.isTraceClassPositive S ∧
      IsMarkovSemigroupHS ω hω.isTraceClassPositive S := by
  obtain ⟨hnt, _, _, _, _, ω, hω, _⟩ :=
    exists_isGibbsTraceClass_and_isFaithfulDensityState
  let a := zeroClosedForm (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2)))
  let S := idContractionSemigroup (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2)))
  have hCD : IsCompletelyDirichletFormHS ω hω.isTraceClassPositive a := by
    intro n hn
    rw [isNDirichletFormHS_iff, isDirichletFormHS_iff, isSymmetricClosedForm_iff]
    have hzero (u v : (matrixAmplifyHS n a).domain) : (matrixAmplifyHS n a).form u v = 0 := by
      rw [matrixAmplifyHS_form_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ rfl
    refine ⟨fun u v ↦ by simp [hzero],
      fun u ↦ ⟨fun _ _ ↦ Submodule.mem_top, by simp [hzero]⟩,
      fun u _ ↦ ⟨fun _ _ ↦ Submodule.mem_top, by simp [hzero]⟩,
      fun u _ ↦ ⟨fun _ _ ↦ Submodule.mem_top, by simp [hzero]⟩⟩
  have hCM : IsCompletelyMarkovSemigroupHS ω hω.isTraceClassPositive S := by
    rw [isCompletelyMarkovSemigroupHS_iff]
    intro n hn
    rw [isMarkovSemigroupHS_iff]
    intro t X hX0 hXle
    have hSX : matrixAmplifySemigroup n S t X = X := by
      rw [matrixAmplifySemigroup_apply]
      change hsOfBlock n (fun i j ↦ hsBlockEntry n X i j) = X
      exact hsOfBlock_hsBlockEntry n X
    rw [hSX]
    exact ⟨hX0, hXle⟩
  exact ⟨hnt, ω, hω, a, S, hCD, hCD.isDirichletFormHS, hCM, hCM.isMarkovSemigroupHS⟩

end

end PaperLib.OperatorIdeal
