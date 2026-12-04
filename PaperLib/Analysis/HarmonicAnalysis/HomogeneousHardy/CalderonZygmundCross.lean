module

public import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.CalderonZygmundPoly
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Cross-Level Calderón–Zygmund Correction Polynomials on $\mathbb{H}^n$

This module constructs the cross-level correction polynomials
$c_{i,j} \in \mathcal{P}_s(\mathbb{H}^n)$ linking two nested Whitney coverings $W_1$ of $\Omega_1$
and $W_2$ of $\Omega_2 \subseteq \Omega_1$ in the Folland–Stein atomic decomposition of
$H^p(\mathbb{H}^n)$ (Folland–Stein 1982, Theorem 3.30, pp. 104–114):

1. `PaperLib.CRHeisenberg.czCrossPoly`: unique polynomial $c_{i,j} \in \mathcal{P}_s(\mathbb{H}^n)$
   satisfying $\int c_{i,j} Q \eta_j^{(2)}\,dV = f(Q \eta_i^{(1)} \eta_j^{(2)}) -
   \int P_j^{(2)} Q \eta_i^{(1)} \eta_j^{(2)}\,dV$ for all $Q \in \mathcal{P}_s(\mathbb{H}^n)$.
2. `PaperLib.CRHeisenberg.czCrossPoly_eq_zero_of_disjoint`: $c_{i,j} = 0$ whenever
   $B(x_i^{(1)}, 2 r_i^{(1)}) \cap B(x_j^{(2)}, 2 r_j^{(2)}) = \emptyset$.
3. `PaperLib.CRHeisenberg.czCross_radius_lt_and_subset`: whenever
   $B(x_i^{(1)}, 2 r_i^{(1)}) \cap B(x_j^{(2)}, 2 r_j^{(2)}) \ne \emptyset$, one has
   $r_j^{(2)} < \frac{13}{8} r_i^{(1)}$ and
   $B(x_j^{(2)}, 2 r_j^{(2)}) \subseteq B(x_i^{(1)}, 9 r_i^{(1)})$.
4. `PaperLib.CRHeisenberg.finite_cross_overlap` and
   `PaperLib.CRHeisenberg.tsum_czCrossPoly_eq_zero`: finitely many $i$ overlap each $j$, and
   $\sum_i c_{i,j}(x) = 0$.
5. `PaperLib.CRHeisenberg.exists_czCrossPoly_norm_bound`: uniform pointwise bound
   $\|c_{i,j}(x)\| \le C(n, s, N)\,\lambda_2$ on $\overline{B}(x_j^{(2)}, 2 r_j^{(2)})$.

## References

* G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes,
  Vol. 28, Princeton University Press, Princeton, NJ, 1982, Chapter 3, Theorem 3.30, pp. 104–114.
  ISBN: 978-0-691-08295-0; DOI: `10.1515/9780691222455`.

## Tags

Heisenberg group, Hardy space, Calderon-Zygmund decomposition, cross-level polynomials,
Whitney partition of unity
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

private lemma schwartzEval_finset_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    (φ : ι → SchwartzSpace n) (x : CRHeisenberg n) :
    schwartzEval (∑ i ∈ S, φ i) x = ∑ i ∈ S, schwartzEval (φ i) x := by
  let ev : SchwartzSpace n →+ ℂ :=
    { toFun := fun ψ ↦ schwartzEval ψ x
      map_zero' := by simp [schwartzEval_zero]
      map_add' := fun ψ₁ ψ₂ ↦ schwartzEval_add ψ₁ ψ₂ x }
  exact map_sum ev φ S

private lemma czCross_functional_linear {n s : ℕ} {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂)
    (f : TemperedDist n) (i : W₁.idx) (j : W₂.idx) :
    ∃ ℓ : homogPolySubmodule n s →ₗ[ℂ] ℂ,
      ∀ Q : homogPolySubmodule n s,
        ℓ Q = f (schwartzMulPou W₂ j (fun x ↦ Q.1 x * (W₁.pou i x : ℂ))
          ((contDiff_of_mem_homogPolySubmodule Q.2).mul
            (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i)))) -
          ∫ x : CRHeisenberg n,
            czPoly n s W₂ f j x * Q.1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ)
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let P₂ := czPoly n s W₂ f j
  have hP₂_cont : Continuous P₂ := continuous_of_mem_homogPolySubmodule (czPoly_mem n s W₂ f j)
  have hη₁_cont : Continuous (fun x ↦ (W₁.pou i x : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_pou W₁ i)
  refine ⟨{
    toFun := fun Q ↦
      f (schwartzMulPou W₂ j (fun x ↦ Q.1 x * (W₁.pou i x : ℂ))
        ((contDiff_of_mem_homogPolySubmodule Q.2).mul
          (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i)))) -
        ∫ x : CRHeisenberg n,
          P₂ x * Q.1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ) ∂μ
    map_add' := fun Q₁ Q₂ ↦ by
      have hsch : schwartzMulPou W₂ j (fun x ↦ (Q₁ + Q₂).1 x * (W₁.pou i x : ℂ))
            ((contDiff_of_mem_homogPolySubmodule (Q₁ + Q₂).2).mul
              (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))) =
          schwartzMulPou W₂ j (fun x ↦ Q₁.1 x * (W₁.pou i x : ℂ))
            ((contDiff_of_mem_homogPolySubmodule Q₁.2).mul
              (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))) +
          schwartzMulPou W₂ j (fun x ↦ Q₂.1 x * (W₁.pou i x : ℂ))
            ((contDiff_of_mem_homogPolySubmodule Q₂.2).mul
              (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))) := by
        apply schwartzEval_injective; funext x
        simp only [schwartzEval_add, schwartzEval_schwartzMulPou, Submodule.coe_add,
          Pi.add_apply]
        ring
      have hint1 : Integrable (fun x ↦ P₂ x * Q₁.1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ)) μ :=
        integrable_mul_pou W₂ j
          ((hP₂_cont.mul (continuous_of_mem_homogPolySubmodule Q₁.2)).mul hη₁_cont)
      have hint2 : Integrable (fun x ↦ P₂ x * Q₂.1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ)) μ :=
        integrable_mul_pou W₂ j
          ((hP₂_cont.mul (continuous_of_mem_homogPolySubmodule Q₂.2)).mul hη₁_cont)
      have hint_eq : ∫ x : CRHeisenberg n,
            P₂ x * (Q₁ + Q₂).1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ) ∂μ =
          (∫ x : CRHeisenberg n, P₂ x * Q₁.1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ) ∂μ) +
          (∫ x : CRHeisenberg n, P₂ x * Q₂.1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ) ∂μ) := by
        rw [← integral_add hint1 hint2]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [Submodule.coe_add, Pi.add_apply]; ring
      rw [hsch, map_add, hint_eq]; ring
    map_smul' := fun c Q ↦ by
      have hsch : schwartzMulPou W₂ j (fun x ↦ (c • Q).1 x * (W₁.pou i x : ℂ))
            ((contDiff_of_mem_homogPolySubmodule (c • Q).2).mul
              (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))) =
          c • schwartzMulPou W₂ j (fun x ↦ Q.1 x * (W₁.pou i x : ℂ))
            ((contDiff_of_mem_homogPolySubmodule Q.2).mul
              (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))) := by
        apply schwartzEval_injective; funext x
        simp only [schwartzEval_smul, schwartzEval_schwartzMulPou, SetLike.val_smul,
          Pi.smul_apply, smul_eq_mul]
        ring
      have hint_eq : ∫ x : CRHeisenberg n,
            P₂ x * (c • Q).1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ) ∂μ =
          c * ∫ x : CRHeisenberg n, P₂ x * Q.1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ) ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsch, map_smul, hint_eq]
      simp only [RingHom.id_apply, smul_eq_mul]; ring
  }, fun _ ↦ rfl⟩

/-- The cross-level correction polynomial $c_{i,j} \in \mathcal{P}_s(\mathbb{H}^n)$ associated to
two Whitney coverings $W_1, W_2$, uniquely determined by
$\int c_{i,j} Q \eta_j^{(2)}\,dV = f(Q \eta_i^{(1)} \eta_j^{(2)}) -
\int P_j^{(2)} Q \eta_i^{(1)} \eta_j^{(2)}\,dV$ for all $Q \in \mathcal{P}_s(\mathbb{H}^n)$. -/
def czCrossPoly (n s : ℕ) {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂)
    (f : TemperedDist n) (i : W₁.idx) (j : W₂.idx) : CRHeisenberg n → ℂ :=
  (existsUnique_weighted_l2_rep_homogPoly W₂ j
    (czCross_functional_linear (s := s) W₁ W₂ f i j).choose).choose.1

theorem czCrossPoly_mem (n s : ℕ) {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂)
    (f : TemperedDist n) (i : W₁.idx) (j : W₂.idx) :
    czCrossPoly n s W₁ W₂ f i j ∈ homogPolySubmodule n s :=
  (existsUnique_weighted_l2_rep_homogPoly W₂ j
    (czCross_functional_linear (s := s) W₁ W₂ f i j).choose).choose.2

theorem integral_czCrossPoly_mul_pou (n s : ℕ) {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂)
    (f : TemperedDist n) (i : W₁.idx) (j : W₂.idx)
    {Q : CRHeisenberg n → ℂ} (hQ : Q ∈ homogPolySubmodule n s) :
    ∫ x : CRHeisenberg n, czCrossPoly n s W₁ W₂ f i j x * Q x * (W₂.pou j x : ℂ)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      f (schwartzMulPou W₂ j (fun x ↦ Q x * (W₁.pou i x : ℂ))
        ((contDiff_of_mem_homogPolySubmodule hQ).mul
          (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i)))) -
      ∫ x : CRHeisenberg n,
        czPoly n s W₂ f j x * Q x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  have h1 := (existsUnique_weighted_l2_rep_homogPoly W₂ j
    (czCross_functional_linear (s := s) W₁ W₂ f i j).choose).choose_spec.1 ⟨Q, hQ⟩
  exact h1.trans ((czCross_functional_linear (s := s) W₁ W₂ f i j).choose_spec ⟨Q, hQ⟩)

/-- If $B(x_i^{(1)}, 2 r_i^{(1)}) \cap B(x_j^{(2)}, 2 r_j^{(2)}) = \emptyset$, then
$c_{i,j} = 0$. -/
theorem czCrossPoly_eq_zero_of_disjoint (n s : ℕ) {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂)
    (f : TemperedDist n) (i : W₁.idx) (j : W₂.idx)
    (hdisj : Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
      Metric.ball (W₂.center j) (2 * W₂.radius j) = ∅) :
    czCrossPoly n s W₁ W₂ f i j = 0 := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hprod0 : ∀ x : CRHeisenberg n, W₁.pou i x * W₂.pou j x = 0 := fun x ↦ by
    by_cases hx1 : x ∈ Metric.ball (W₁.center i) (2 * W₁.radius i)
    · have hx2 : x ∉ Metric.ball (W₂.center j) (2 * W₂.radius j) := fun hx2 ↦ by
        have hmem : x ∈ Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
            Metric.ball (W₂.center j) (2 * W₂.radius j) := ⟨hx1, hx2⟩
        rw [hdisj] at hmem
        exact hmem
      rw [W₂.pou_eq_zero_of_notMem j hx2, mul_zero]
    · rw [W₁.pou_eq_zero_of_notMem i hx1, zero_mul]
  have hzero_rep : ∀ Q : homogPolySubmodule n s,
      ∫ x : CRHeisenberg n, czCrossPoly n s W₁ W₂ f i j x * Q.1 x * (W₂.pou j x : ℂ) ∂μ = 0 := by
    intro Q
    rw [integral_czCrossPoly_mul_pou n s W₁ W₂ f i j Q.2]
    have hψ0 : schwartzMulPou W₂ j (fun x ↦ Q.1 x * (W₁.pou i x : ℂ))
          ((contDiff_of_mem_homogPolySubmodule Q.2).mul
            (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))) = 0 := by
      apply schwartzEval_injective; funext x
      rw [schwartzEval_schwartzMulPou, schwartzEval_zero, mul_assoc, ← Complex.ofReal_mul,
        hprod0 x, Complex.ofReal_zero, mul_zero]
    have hint0 : ∫ x : CRHeisenberg n,
        czPoly n s W₂ f j x * Q.1 x * (W₁.pou i x : ℂ) * (W₂.pou j x : ℂ) ∂μ = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Pi.zero_apply, mul_assoc, ← Complex.ofReal_mul, hprod0 x, Complex.ofReal_zero, mul_zero]
    rw [hψ0, map_zero, hint0, sub_zero]
  have huniq := existsUnique_weighted_l2_rep_homogPoly W₂ j (0 : homogPolySubmodule n s →ₗ[ℂ] ℂ)
  have h0_rep : ∀ Q : homogPolySubmodule n s,
      ∫ x : CRHeisenberg n, (0 : homogPolySubmodule n s).1 x * Q.1 x * (W₂.pou j x : ℂ) ∂μ =
        0 := fun Q ↦ by simp
  have heq : (⟨czCrossPoly n s W₁ W₂ f i j, czCrossPoly_mem n s W₁ W₂ f i j⟩ :
      homogPolySubmodule n s) = 0 :=
    huniq.unique hzero_rep h0_rep
  exact congrArg Subtype.val heq

/-- Geometric radius comparison and ball inclusion for overlapping cross-level Whitney balls
when $\Omega_2 \subseteq \Omega_1$: if
$B(x_i^{(1)}, 2 r_i^{(1)}) \cap B(x_j^{(2)}, 2 r_j^{(2)}) \ne \emptyset$, then
$r_j^{(2)} < \frac{13}{8} r_i^{(1)}$ and
$B(x_j^{(2)}, 2 r_j^{(2)}) \subseteq B(x_i^{(1)}, 9 r_i^{(1)})$. -/
theorem czCross_radius_lt_and_subset {n : ℕ} {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (hsub : Ω₂ ⊆ Ω₁) (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂)
    (i : W₁.idx) (j : W₂.idx)
    (hinter : (Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
      Metric.ball (W₂.center j) (2 * W₂.radius j)).Nonempty) :
    W₂.radius j < (13 / 8 : ℝ) * W₁.radius i ∧
      Metric.ball (W₂.center j) (2 * W₂.radius j) ⊆
        Metric.ball (W₁.center i) (9 * W₁.radius i) := by
  obtain ⟨z, hz1, hz2⟩ := hinter
  have hdist_centers : dist (W₂.center j) (W₁.center i) < 2 * W₁.radius i + 2 * W₂.radius j := by
    calc dist (W₂.center j) (W₁.center i)
        ≤ dist (W₂.center j) z + dist z (W₁.center i) := dist_triangle _ _ _
      _ = dist z (W₂.center j) + dist z (W₁.center i) := by rw [dist_comm (W₂.center j) z]
      _ < 2 * W₂.radius j + 2 * W₁.radius i :=
          add_lt_add (Metric.mem_ball.mp hz2) (Metric.mem_ball.mp hz1)
      _ = 2 * W₁.radius i + 2 * W₂.radius j := by ring
  obtain ⟨x_star, hx_star_not1, hx_star_dist⟩ := W₁.exists_compl_near i
  have hx_star_not2 : x_star ∈ Ω₂ᶜ := fun h2 ↦ hx_star_not1 (hsub h2)
  have h10r2 : 10 * W₂.radius j ≤ dist (W₂.center j) x_star := by
    have hinf : Metric.infDist (W₂.center j) Ω₂ᶜ ≤ dist (W₂.center j) x_star :=
      Metric.infDist_le_dist_of_mem hx_star_not2
    have hrad : W₂.radius j = Metric.infDist (W₂.center j) Ω₂ᶜ / 10 := W₂.radius_eq j
    linarith
  have htri : dist (W₂.center j) x_star < 13 * W₁.radius i + 2 * W₂.radius j := by
    calc dist (W₂.center j) x_star
        ≤ dist (W₂.center j) (W₁.center i) + dist (W₁.center i) x_star := dist_triangle _ _ _
      _ < (2 * W₁.radius i + 2 * W₂.radius j) + 11 * W₁.radius i :=
          add_lt_add hdist_centers hx_star_dist
      _ = 13 * W₁.radius i + 2 * W₂.radius j := by ring
  have hr2_lt : W₂.radius j < (13 / 8 : ℝ) * W₁.radius i := by linarith
  refine ⟨hr2_lt, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball] at hx ⊢
  calc dist x (W₁.center i)
      ≤ dist x (W₂.center j) + dist (W₂.center j) (W₁.center i) := dist_triangle _ _ _
    _ < 2 * W₂.radius j + (2 * W₁.radius i + 2 * W₂.radius j) :=
        add_lt_add hx hdist_centers
    _ = 2 * W₁.radius i + 4 * W₂.radius j := by ring
    _ < 2 * W₁.radius i + 4 * ((13 / 8 : ℝ) * W₁.radius i) := by linarith
    _ < 9 * W₁.radius i := by linarith [W₁.radius_pos i]

/-- For nested open sets $\Omega_2 \subseteq \Omega_1$ and any $j : W_2.\text{idx}$, only finitely
many $i : W_1.\text{idx}$ have $B(x_i^{(1)}, 2 r_i^{(1)})$ intersecting
$B(x_j^{(2)}, 2 r_j^{(2)})$. -/
theorem finite_cross_overlap {n : ℕ} {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (hsub : Ω₂ ⊆ Ω₁) (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂) (j : W₂.idx) :
    {i : W₁.idx | (Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
      Metric.ball (W₂.center j) (2 * W₂.radius j)).Nonempty}.Finite := by
  let K := Metric.closedBall (W₂.center j) (2 * W₂.radius j)
  have hK_comp : IsCompact K := by
    have hcomp1 := isCompact_koranyiClosedBall n (2 * W₂.radius j)
    have himg : K = (fun u ↦ W₂.center j * u) '' {u | koranyiNorm u ≤ 2 * W₂.radius j} := by
      ext x; constructor
      · intro hx
        refine ⟨(W₂.center j)⁻¹ * x, ?_, by simp⟩
        change koranyiNorm ((W₂.center j)⁻¹ * x) ≤ 2 * W₂.radius j
        rwa [Metric.mem_closedBall, dist_comm, dist_def] at hx
      · rintro ⟨u, hu, rfl⟩
        rw [Metric.mem_closedBall, dist_comm, dist_def, inv_mul_cancel_left]
        exact hu
    rw [himg]; exact hcomp1.image (continuous_const.mul continuous_id)
  have hK_sub : K ⊆ Ω₁ := fun x hx ↦ hsub (W₂.ball_four_subset j (by
    rw [Metric.mem_ball]
    have hx' : dist x (W₂.center j) ≤ 2 * W₂.radius j := Metric.mem_closedBall.mp hx
    linarith [W₂.radius_pos j]))
  have hcov : K ⊆ ⋃ k : W₁.idx, Metric.ball (W₁.center k) (W₁.radius k) :=
    hK_sub.trans W₁.cover
  obtain ⟨F, hKF⟩ := hK_comp.elim_finite_subcover
    (fun k : W₁.idx ↦ Metric.ball (W₁.center k) (W₁.radius k))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have hfin_union : (⋃ k ∈ F, {i : W₁.idx |
      (Metric.ball (W₁.center k) (3 * W₁.radius k) ∩
        Metric.ball (W₁.center i) (3 * W₁.radius i)).Nonempty}).Finite :=
    F.finite_toSet.biUnion fun k _ ↦ W₁.overlap_three_finite k
  refine hfin_union.subset fun i hi ↦ ?_
  obtain ⟨z, hz1, hz2⟩ := hi
  have hzK : z ∈ K := Metric.ball_subset_closedBall hz2
  obtain ⟨k, hkF, hzk⟩ := Set.mem_iUnion₂.mp (hKF hzK)
  exact Set.mem_iUnion₂.mpr ⟨k, hkF, ⟨z,
    Metric.ball_subset_ball (by linarith [W₁.radius_pos k]) hzk,
    Metric.ball_subset_ball (by linarith [W₁.radius_pos i]) hz1⟩⟩

/-- For nested open sets $\Omega_2 \subseteq \Omega_1$ and every $j : W_2.\text{idx}$,
$\sum_{i : W_1.\text{idx}} c_{i,j}(x) = 0$ identically. -/
theorem tsum_czCrossPoly_eq_zero (n s : ℕ) {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (hsub : Ω₂ ⊆ Ω₁) (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂)
    (f : TemperedDist n) (j : W₂.idx) (x : CRHeisenberg n) :
    ∑' i : W₁.idx, czCrossPoly n s W₁ W₂ f i j x = 0 := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hfin := finite_cross_overlap hsub W₁ W₂ j
  let S : Finset W₁.idx := hfin.toFinset
  have hzero_out : ∀ i : W₁.idx, i ∉ S → czCrossPoly n s W₁ W₂ f i j = 0 := fun i hi ↦ by
    apply czCrossPoly_eq_zero_of_disjoint
    exact Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hi (hfin.mem_toFinset.mpr hne)
  have htsum_eq : ∑' i : W₁.idx, czCrossPoly n s W₁ W₂ f i j x =
      ∑ i ∈ S, czCrossPoly n s W₁ W₂ f i j x :=
    tsum_eq_sum fun i hi ↦ by rw [hzero_out i hi]; rfl
  rw [htsum_eq]
  let Psum : homogPolySubmodule n s :=
    ∑ i ∈ S, ⟨czCrossPoly n s W₁ W₂ f i j, czCrossPoly_mem n s W₁ W₂ f i j⟩
  have hPsum_apply : ∀ y : CRHeisenberg n, Psum.1 y = ∑ i ∈ S, czCrossPoly n s W₁ W₂ f i j y :=
    fun y ↦ by simp [Psum, Finset.sum_apply]
  have hsum_pou : ∀ y ∈ Metric.ball (W₂.center j) (2 * W₂.radius j),
      ∑ i ∈ S, W₁.pou i y = 1 := fun y hy ↦ by
    have hy1 : y ∈ Ω₁ := hsub (W₂.ball_two_subset j hy)
    have h1 : ∑' i : W₁.idx, W₁.pou i y = 1 := W₁.tsum_pou_eq_one hy1
    rw [← h1]
    symm
    refine tsum_eq_sum fun i hi ↦ ?_
    apply W₁.pou_eq_zero_of_notMem i
    intro hyi
    exact hi (hfin.mem_toFinset.mpr ⟨y, hyi, hy⟩)
  have hPsum_zero_rep : ∀ Q : homogPolySubmodule n s,
      ∫ y : CRHeisenberg n, Psum.1 y * Q.1 y * (W₂.pou j y : ℂ) ∂μ = 0 := by
    intro Q
    have h1 : ∫ y : CRHeisenberg n, Psum.1 y * Q.1 y * (W₂.pou j y : ℂ) ∂μ =
        ∑ i ∈ S, ∫ y : CRHeisenberg n,
          czCrossPoly n s W₁ W₂ f i j y * Q.1 y * (W₂.pou j y : ℂ) ∂μ := by
      have hint : ∀ i ∈ S, Integrable
          (fun y ↦ czCrossPoly n s W₁ W₂ f i j y * Q.1 y * (W₂.pou j y : ℂ)) μ := fun i _ ↦
        integrable_mul_pou W₂ j
          ((continuous_of_mem_homogPolySubmodule (czCrossPoly_mem n s W₁ W₂ f i j)).mul
            (continuous_of_mem_homogPolySubmodule Q.2))
      rw [← integral_finsetSum S hint]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [hPsum_apply y, Finset.sum_mul, Finset.sum_mul]
    rw [h1]
    have hsub_term : ∑ i ∈ S, ∫ y : CRHeisenberg n,
          czCrossPoly n s W₁ W₂ f i j y * Q.1 y * (W₂.pou j y : ℂ) ∂μ =
        (∑ i ∈ S, f (schwartzMulPou W₂ j (fun y ↦ Q.1 y * (W₁.pou i y : ℂ))
          ((contDiff_of_mem_homogPolySubmodule Q.2).mul
            (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))))) -
        (∑ i ∈ S, ∫ y : CRHeisenberg n,
          czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ) ∂μ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ integral_czCrossPoly_mul_pou n s W₁ W₂ f i j Q.2
    rw [hsub_term]
    have hsch_sum : ∑ i ∈ S,
          schwartzMulPou W₂ j (fun y ↦ Q.1 y * (W₁.pou i y : ℂ))
            ((contDiff_of_mem_homogPolySubmodule Q.2).mul
              (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))) =
        schwartzMulPou W₂ j Q.1 (contDiff_of_mem_homogPolySubmodule Q.2) := by
      apply schwartzEval_injective; funext y
      rw [schwartzEval_finset_sum]
      simp only [schwartzEval_schwartzMulPou]
      by_cases hy : y ∈ Metric.ball (W₂.center j) (2 * W₂.radius j)
      · calc ∑ i ∈ S, Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ)
            = Q.1 y * (∑ i ∈ S, (W₁.pou i y : ℂ)) * (W₂.pou j y : ℂ) := by
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = Q.1 y * ((∑ i ∈ S, W₁.pou i y : ℝ) : ℂ) * (W₂.pou j y : ℂ) := by
                rw [Complex.ofReal_sum]
          _ = Q.1 y * (W₂.pou j y : ℂ) := by
                rw [hsum_pou y hy, Complex.ofReal_one, mul_one]
      · simp [W₂.pou_eq_zero_of_notMem j hy]
    have hf_sum : ∑ i ∈ S,
          f (schwartzMulPou W₂ j (fun y ↦ Q.1 y * (W₁.pou i y : ℂ))
            ((contDiff_of_mem_homogPolySubmodule Q.2).mul
              (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i)))) =
        f (schwartzMulPou W₂ j Q.1 (contDiff_of_mem_homogPolySubmodule Q.2)) := by
      rw [← map_sum, hsch_sum]
    have hint_P₂ : ∑ i ∈ S, ∫ y : CRHeisenberg n,
          czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ) ∂μ =
        ∫ y : CRHeisenberg n, czPoly n s W₂ f j y * Q.1 y * (W₂.pou j y : ℂ) ∂μ := by
      have hint : ∀ i ∈ S, Integrable
          (fun y ↦ czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ)) μ :=
        fun i _ ↦ integrable_mul_pou W₂ j
          (((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W₂ f j)).mul
            (continuous_of_mem_homogPolySubmodule Q.2)).mul
              (Complex.continuous_ofReal.comp (continuous_pou W₁ i)))
      rw [← integral_finsetSum S hint]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Metric.ball (W₂.center j) (2 * W₂.radius j)
      · calc ∑ i ∈ S, czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ)
            = czPoly n s W₂ f j y * Q.1 y * (∑ i ∈ S, (W₁.pou i y : ℂ)) * (W₂.pou j y : ℂ) := by
                rw [Finset.mul_sum, Finset.sum_mul]
          _ = czPoly n s W₂ f j y * Q.1 y * ((∑ i ∈ S, W₁.pou i y : ℝ) : ℂ) *
                (W₂.pou j y : ℂ) := by rw [Complex.ofReal_sum]
          _ = czPoly n s W₂ f j y * Q.1 y * (W₂.pou j y : ℂ) := by
                rw [hsum_pou y hy, Complex.ofReal_one, mul_one]
      · simp [W₂.pou_eq_zero_of_notMem j hy]
    rw [hf_sum, hint_P₂, integral_czPoly_mul_pou n s W₂ f j Q.2, sub_self]
  have huniq := existsUnique_weighted_l2_rep_homogPoly W₂ j (0 : homogPolySubmodule n s →ₗ[ℂ] ℂ)
  have h0_rep : ∀ Q : homogPolySubmodule n s,
      ∫ y : CRHeisenberg n, (0 : homogPolySubmodule n s).1 y * Q.1 y * (W₂.pou j y : ℂ) ∂μ =
        0 := fun Q ↦ by simp
  have hPsum_eq0 : Psum = 0 := huniq.unique hPsum_zero_rep h0_rep
  have hx0 : Psum.1 x = 0 := by rw [hPsum_eq0]; rfl
  rwa [hPsum_apply x] at hx0

private lemma integral_norm_mul_pou_le_sqrt {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (j : W.idx) {Q : CRHeisenberg n → ℂ} (hQ : Continuous Q) :
    ∫ y : CRHeisenberg n, ‖Q y‖ * W.pou j y ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
      Real.sqrt (∫ y : CRHeisenberg n, ‖Q y‖ ^ 2 * W.pou j y
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) *
      Real.sqrt (∫ y : CRHeisenberg n, W.pou j y
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let I : ℝ := ∫ y : CRHeisenberg n, ‖Q y‖ ^ 2 * W.pou j y ∂μ
  let J : ℝ := ∫ y : CRHeisenberg n, ‖Q y‖ * W.pou j y ∂μ
  let K : ℝ := ∫ y : CRHeisenberg n, W.pou j y ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (W.pou_nonneg j y)
  have hJ_nn : 0 ≤ J := integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (W.pou_nonneg j y)
  have hK_nn : 0 ≤ K := integral_nonneg fun y ↦ W.pou_nonneg j y
  have hint_real : ∀ {g : CRHeisenberg n → ℝ}, Continuous g →
      Integrable (fun y ↦ g y * W.pou j y) μ := fun {g} hg ↦ by
    have hc : Integrable (fun y ↦ (g y : ℂ) * (W.pou j y : ℂ)) μ :=
      integrable_mul_pou W j (Complex.continuous_ofReal.comp hg)
    have hre := hc.re
    refine hre.congr (.of_forall fun y ↦ ?_)
    simp
  have hintI : Integrable (fun y ↦ ‖Q y‖ ^ 2 * W.pou j y) μ :=
    hint_real (hQ.norm.pow 2)
  have hintJ : Integrable (fun y ↦ ‖Q y‖ * W.pou j y) μ :=
    hint_real hQ.norm
  have hintK : Integrable (fun y ↦ W.pou j y) μ := by
    simpa [one_mul] using hint_real (g := fun _ ↦ (1 : ℝ)) continuous_const
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I - 2 * t * J + K := fun t ↦ by
    have hnn : 0 ≤ ∫ y : CRHeisenberg n, (t * ‖Q y‖ - 1) ^ 2 * W.pou j y ∂μ :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (W.pou_nonneg j y)
    have hexp : ∫ y : CRHeisenberg n, (t * ‖Q y‖ - 1) ^ 2 * W.pou j y ∂μ =
        t ^ 2 * I - 2 * t * J + K := by
      have h1 : Integrable (fun y ↦ t ^ 2 * (‖Q y‖ ^ 2 * W.pou j y)) μ := hintI.const_mul _
      have h2 : Integrable (fun y ↦ (2 * t) * (‖Q y‖ * W.pou j y)) μ := hintJ.const_mul _
      have heq : (fun y ↦ (t * ‖Q y‖ - 1) ^ 2 * W.pou j y) =
          fun y ↦ (t ^ 2 * (‖Q y‖ ^ 2 * W.pou j y) - (2 * t) * (‖Q y‖ * W.pou j y)) +
            W.pou j y := funext fun y ↦ by ring
      rw [heq]
      calc ∫ y, (t ^ 2 * (‖Q y‖ ^ 2 * W.pou j y) - (2 * t) * (‖Q y‖ * W.pou j y)) +
              W.pou j y ∂μ
          = (∫ y, t ^ 2 * (‖Q y‖ ^ 2 * W.pou j y) - (2 * t) * (‖Q y‖ * W.pou j y) ∂μ) +
              ∫ y, W.pou j y ∂μ := integral_add (h1.sub h2) hintK
        _ = ((∫ y, t ^ 2 * (‖Q y‖ ^ 2 * W.pou j y) ∂μ) -
              ∫ y, (2 * t) * (‖Q y‖ * W.pou j y) ∂μ) + K := by rw [integral_sub h1 h2]
        _ = t ^ 2 * I - 2 * t * J + K := by rw [integral_const_mul, integral_const_mul]
    linarith
  have hsq_le : J ^ 2 ≤ I * K := by
    by_cases hI0 : I = 0
    · have hJ0 : J = 0 := by
        by_contra hJne
        have hpos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hJne)
        have hq := hquad ((K + 1) / (2 * J))
        rw [hI0, mul_zero, zero_sub] at hq
        have hcalc : 2 * ((K + 1) / (2 * J)) * J = K + 1 := by field_simp [hpos.ne']
        linarith
      rw [hI0, hJ0]; ring_nf; rfl
    · have hIpos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
      have hq := hquad (J / I)
      have hmul := mul_nonneg hq hIpos.le
      have hcalc : ((J / I) ^ 2 * I - 2 * (J / I) * J + K) * I = I * K - J ^ 2 := by
        field_simp [hIpos.ne']; ring
      linarith
  have h1 : Real.sqrt (J ^ 2) ≤ Real.sqrt (I * K) := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hJ_nn, Real.sqrt_mul hI_nn] at h1

private lemma integral_pou_le_ball_vol {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (j : W.idx) :
    ∫ y : CRHeisenberg n, W.pou j y ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
      (2 * W.radius j) ^ homogDim n *
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)
          (Metric.ball (1 : CRHeisenberg n) 1)).toReal := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B := Metric.ball (W.center j) (2 * W.radius j)
  have h2r : 0 < 2 * W.radius j := mul_pos two_pos (W.radius_pos j)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : μ B < ⊤ := by
    rw [haarMeasure_ball (W.center j) h2r]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top)
  have hint_pou : Integrable (W.pou j) μ := by
    have hc : Integrable (fun y ↦ ((1 : ℝ) : ℂ) * (W.pou j y : ℂ)) μ :=
      integrable_mul_pou W j continuous_const
    exact hc.re.congr (.of_forall fun y ↦ by simp)
  have hint_ind : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrableOn_const hB_fin.ne).integrable_indicator hB_meas
  have hle : ∫ y : CRHeisenberg n, W.pou j y ∂μ ≤
      ∫ y : CRHeisenberg n, B.indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
    refine integral_mono hint_pou hint_ind fun y ↦ ?_
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy]
      exact W.pou_le_one j y
    · simp only [Set.indicator_of_notMem hy]
      rw [W.pou_eq_zero_of_notMem j hy]
  calc ∫ y : CRHeisenberg n, W.pou j y ∂μ
      ≤ ∫ y : CRHeisenberg n, B.indicator (fun _ ↦ (1 : ℝ)) y ∂μ := hle
    _ = (μ B).toReal := by
        rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_one, Measure.real]
    _ = (2 * W.radius j) ^ homogDim n *
          (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal := by
        rw [haarMeasure_ball (W.center j) h2r, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg h2r.le _)]

/-- Uniform $L^\infty$ bound on the cross-level correction polynomials $c_{i,j}$ for heights
$0 < \lambda_1 \le \lambda_2$:
$\sup_{x \in \overline{B}(x_j^{(2)}, 2 r_j^{(2)})} \|c_{i,j}(x)\| \le C(n, s, N)\,\lambda_2$. -/
theorem exists_czCrossPoly_norm_bound (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam₁ lam₂ : ℝ}, 0 < lam₁ → lam₁ ≤ lam₂ →
        ∀ (W₁ : WhitneyCover n (grandLevelSet n N f lam₁))
          (W₂ : WhitneyCover n (grandLevelSet n N f lam₂))
          (i : W₁.idx) (j : W₂.idx) (x : CRHeisenberg n),
          dist x (W₂.center j) ≤ 2 * W₂.radius j →
            ‖czCrossPoly n s W₁ W₂ f i j x‖ ≤ C * lam₂ := by
  obtain ⟨A, hA, hA_bnd⟩ := exists_norm_le_of_weighted_l2_pou n s
  obtain ⟨C₁, hC₁, hC₁_bnd⟩ := enorm_apply_mul_pou_le_of_factor_bound n s N
  obtain ⟨Cp, hCp, hCp_bnd⟩ := exists_czPoly_norm_bound n s N
  obtain ⟨Cpou, hCpou, hpou⟩ := WhitneyCover.exists_rescaledPou_deriv_bound n N
  let Lcross : ℝ := (1 + (2 * n + 1 : ℝ) * (1 + 6 : ℝ) ^ 2) * ((13 / 8 : ℝ) ^ 2)
  have hLcross_ge1 : 1 ≤ Lcross := by
    have h1 : (1 : ℝ) ≤ 1 + (2 * n + 1 : ℝ) * (1 + 6 : ℝ) ^ 2 := by
      linarith [show (0 : ℝ) ≤ (2 * n + 1 : ℝ) * (1 + 6 : ℝ) ^ 2 by positivity]
    have h2 : (1 : ℝ) ≤ (13 / 8 : ℝ) ^ 2 := by norm_num
    dsimp only [Lcross]
    nlinarith
  let Mχ : ℝ := Cpou * Lcross ^ N
  have hMχ_pos : 0 < Mχ := by dsimp [Mχ]; positivity
  let vol1 : ℝ := (HomogeneousGroup.haarMeasure (CRHeisenberg n)
    (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  have hvol1_nn : 0 ≤ vol1 := ENNReal.toReal_nonneg
  let Cvol : ℝ := Real.sqrt ((2 : ℝ) ^ homogDim n * vol1)
  have hCvol_nn : 0 ≤ Cvol := Real.sqrt_nonneg _
  let C : ℝ := A * (C₁ * Mχ + Cp * Cvol)
  have hC_pos : 0 < C := by
    have : 0 < C₁ * Mχ := mul_pos hC₁ hMχ_pos
    have : 0 ≤ Cp * Cvol := mul_nonneg hCp.le hCvol_nn
    dsimp [C]; nlinarith
  refine ⟨C, hC_pos, fun {f} {lam₁} {lam₂} hlam₁ hlam₁₂ W₁ W₂ i j x hx ↦ ?_⟩
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam₁ hlam₁₂
  by_cases hinter : (Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
      Metric.ball (W₂.center j) (2 * W₂.radius j)).Nonempty
  · let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
    let r₁ := W₁.radius i
    let r₂ := W₂.radius j
    have hr₁ : 0 < r₁ := W₁.radius_pos i
    have hr₂ : 0 < r₂ := W₂.radius_pos j
    have hsub : grandLevelSet n N f lam₂ ⊆ grandLevelSet n N f lam₁ :=
      grandLevelSet_antitone f hlam₁₂
    have ⟨hr2_lt, _⟩ := czCross_radius_lt_and_subset hsub W₁ W₂ i j hinter
    obtain ⟨z, hz1, hz2⟩ := hinter
    have hdist_centers : dist (W₁.center i) (W₂.center j) < 6 * r₁ := by
      have hd : dist (W₁.center i) (W₂.center j) < 2 * r₁ + 2 * r₂ := by
        calc dist (W₁.center i) (W₂.center j)
            ≤ dist (W₁.center i) z + dist z (W₂.center j) := dist_triangle _ _ _
          _ = dist z (W₁.center i) + dist z (W₂.center j) := by rw [dist_comm (W₁.center i) z]
          _ < 2 * r₁ + 2 * r₂ := add_lt_add (Metric.mem_ball.mp hz1) (Metric.mem_ball.mp hz2)
      linarith
    let b : CRHeisenberg n := dilation r₁⁻¹ ((W₁.center i)⁻¹ * W₂.center j)
    have hb_norm : koranyiNorm b < 6 := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr₁)]
      have h1 : koranyiNorm ((W₁.center i)⁻¹ * W₂.center j) < 6 * r₁ := by
        rwa [dist_def] at hdist_centers
      calc r₁⁻¹ * koranyiNorm ((W₁.center i)⁻¹ * W₂.center j)
          < r₁⁻¹ * (6 * r₁) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hr₁)
        _ = 6 := by field_simp [hr₁.ne']
    let ρ : ℝ := r₂ / r₁
    have hρ_pos : 0 < ρ := div_pos hr₂ hr₁
    have hρ_lt : ρ < 13 / 8 := (div_lt_iff₀ hr₁).mpr hr2_lt
    let L := (leftMulCLM b).comp (dilationCLM n ρ)
    have hL_norm : ‖L‖ ≤ Lcross := by
      have h1 : ‖leftMulCLM b‖ ≤ 1 + (2 * n + 1 : ℝ) * (1 + 6 : ℝ) ^ 2 := by
        refine (norm_leftMulCLM_le b).trans ?_
        have hsq : (1 + koranyiNorm b) ^ 2 ≤ (1 + 6 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg b]) (by linarith) 2
        nlinarith [Nat.cast_nonneg (α := ℝ) (2 * n + 1)]
      have h2 : ‖dilationCLM n ρ‖ ≤ (13 / 8 : ℝ) ^ 2 := by
        refine (norm_dilationCLM_le n ρ).trans ?_
        rw [abs_of_pos hρ_pos]
        exact max_le (by nlinarith) (pow_le_pow_left₀ hρ_pos.le hρ_lt.le 2)
      calc ‖L‖ ≤ ‖leftMulCLM b‖ * ‖dilationCLM n ρ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 + (2 * n + 1 : ℝ) * (1 + 6 : ℝ) ^ 2) * (13 / 8 : ℝ) ^ 2 :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = Lcross := rfl
    have hcomp_eq : (fun v : Euc n ↦
          W₁.pou i (W₂.center j * dilation r₂ ((euclidCoords n).symm v))) =
        fun v : Euc n ↦ (W₁.rescaledPou i ∘ (euclidCoords n).symm) (L v + euclidCoords n b) := by
      funext v
      simp only [Function.comp_apply]
      rw [W₁.rescaledPou_def]
      congr 1
      let u := (euclidCoords n).symm v
      have hcoord : L v + euclidCoords n b = euclidCoords n (b * dilation ρ u) := by
        rw [euclidCoords_mul_left, euclidCoords_dilation ρ u]
        simp only [L, u, ContinuousLinearMap.comp_apply, (euclidCoords n).apply_symm_apply]
      rw [hcoord, (euclidCoords n).symm_apply_apply, map_mul, ← mul_assoc]
      have hb_dil : dilation r₁ b = (W₁.center i)⁻¹ * W₂.center j := by
        simp [b, dilation_dilation, mul_inv_cancel₀ hr₁.ne']
      have hmul_ρ : r₁ * ρ = r₂ := mul_div_cancel₀ r₂ hr₁.ne'
      change W₂.center j * dilation r₂ u =
        W₁.center i * dilation r₁ b * dilation r₁ (dilation ρ u)
      rw [hb_dil, dilation_dilation, hmul_ρ, mul_inv_cancel_left]
    have hχ_deriv : ∀ m : ℕ, m ≤ N → ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
        ‖iteratedFDeriv ℝ m (fun v : Euc n ↦
          W₁.pou i (W₂.center j * dilation r₂ ((euclidCoords n).symm v)))
          (euclidCoords n w)‖ ≤ Mχ := by
      intro m hm w _
      rw [hcomp_eq]
      have h1 := norm_iteratedFDeriv_comp_affine_le (W₁.contDiff_rescaledPou i) L
        (euclidCoords n b) m (euclidCoords n w)
      have h2 := hpou _ W₁ i m hm (L (euclidCoords n w) + euclidCoords n b)
      have h3 : ‖L‖ ^ m ≤ Lcross ^ N :=
        (pow_le_pow_left₀ (norm_nonneg _) hL_norm m).trans
          (pow_le_pow_right₀ hLcross_ge1 hm)
      calc ‖iteratedFDeriv ℝ m (fun v ↦
              (W₁.rescaledPou i ∘ (euclidCoords n).symm) (L v + euclidCoords n b))
              (euclidCoords n w)‖
          ≤ ‖iteratedFDeriv ℝ m (W₁.rescaledPou i ∘ (euclidCoords n).symm)
              (L (euclidCoords n w) + euclidCoords n b)‖ * ‖L‖ ^ m := h1
        _ ≤ Cpou * Lcross ^ N := mul_le_mul h2 h3 (pow_nonneg (norm_nonneg _) _) hCpou.le
        _ = Mχ := rfl
    have hℓ_bnd : ∀ Q : homogPolySubmodule n s,
        ‖(czCross_functional_linear (s := s) W₁ W₂ f i j).choose Q‖ ≤
          ((C₁ * Mχ + Cp * Cvol) * lam₂ * r₂ ^ ((homogDim n : ℝ) / 2)) *
            Real.sqrt (∫ y : CRHeisenberg n, ‖Q.1 y‖ ^ 2 * W₂.pou j y ∂μ) := by
      intro Q
      rw [(czCross_functional_linear (s := s) W₁ W₂ f i j).choose_spec Q]
      have hterm1 := hC₁_bnd hlam₂ W₂ j (W₁.pou i) (W₁.contDiff_pou i) hMχ_pos.le hχ_deriv Q
      have hterm2 : ‖∫ y : CRHeisenberg n,
            czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ) ∂μ‖ ≤
          Cp * Cvol * lam₂ * r₂ ^ ((homogDim n : ℝ) / 2) *
            Real.sqrt (∫ y : CRHeisenberg n, ‖Q.1 y‖ ^ 2 * W₂.pou j y ∂μ) := by
        have hint_lhs : Integrable
            (fun y ↦ ‖czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ)‖) μ :=
          (integrable_mul_pou W₂ j
            (((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W₂ f j)).mul
              (continuous_of_mem_homogPolySubmodule Q.2)).mul
                (Complex.continuous_ofReal.comp (continuous_pou W₁ i)))).norm
        have hint_rhs : Integrable (fun y ↦ (Cp * lam₂) * (‖Q.1 y‖ * W₂.pou j y)) μ := by
          have hc : Integrable (fun y ↦ ((‖Q.1 y‖ : ℝ) : ℂ) * (W₂.pou j y : ℂ)) μ :=
            integrable_mul_pou W₂ j
              (Complex.continuous_ofReal.comp (continuous_of_mem_homogPolySubmodule Q.2).norm)
          exact (hc.re.congr (.of_forall fun y ↦ by simp)).const_mul _
        have hpt : ∀ y : CRHeisenberg n,
            ‖czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ)‖ ≤
              (Cp * lam₂) * (‖Q.1 y‖ * W₂.pou j y) := fun y ↦ by
          by_cases hy : y ∈ Metric.ball (W₂.center j) (2 * r₂)
          · have hP2 : ‖czPoly n s W₂ f j y‖ ≤ Cp * lam₂ :=
              hCp_bnd hlam₂ W₂ j y (le_of_lt (Metric.mem_ball.mp hy))
            have hη1 : ‖(W₁.pou i y : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_real, Real.norm_of_nonneg (W₁.pou_nonneg i y)]
              exact W₁.pou_le_one i y
            have hη2 : ‖(W₂.pou j y : ℂ)‖ = W₂.pou j y := by
              rw [Complex.norm_real, Real.norm_of_nonneg (W₂.pou_nonneg j y)]
            simp only [norm_mul, hη2]
            have h1 : ‖czPoly n s W₂ f j y‖ * ‖Q.1 y‖ * ‖(W₁.pou i y : ℂ)‖ ≤
                (Cp * lam₂) * ‖Q.1 y‖ * 1 := by
              have hnn1 : 0 ≤ ‖czPoly n s W₂ f j y‖ * ‖Q.1 y‖ :=
                mul_nonneg (norm_nonneg _) (norm_nonneg _)
              exact mul_le_mul (mul_le_mul_of_nonneg_right hP2 (norm_nonneg _)) hη1
                (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
            have h2 := mul_le_mul_of_nonneg_right h1 (W₂.pou_nonneg j y)
            linarith
          · rw [W₂.pou_eq_zero_of_notMem j hy, Complex.ofReal_zero, mul_zero, norm_zero,
              mul_zero, mul_zero]
        have hcs := integral_norm_mul_pou_le_sqrt W₂ j
          (continuous_of_mem_homogPolySubmodule Q.2)
        have hvol := integral_pou_le_ball_vol W₂ j
        have hsqrt_vol : Real.sqrt (∫ y : CRHeisenberg n, W₂.pou j y ∂μ) ≤
            Cvol * r₂ ^ ((homogDim n : ℝ) / 2) := by
          have h1 : Real.sqrt (∫ y : CRHeisenberg n, W₂.pou j y ∂μ) ≤
              Real.sqrt ((2 * r₂) ^ homogDim n * vol1) := Real.sqrt_le_sqrt hvol
          have h2 : (2 * r₂) ^ homogDim n * vol1 =
              ((2 : ℝ) ^ homogDim n * vol1) * r₂ ^ homogDim n := by
            rw [mul_pow]; ring
          rw [h2, Real.sqrt_mul (by positivity)] at h1
          have hr_sqrt : Real.sqrt (r₂ ^ homogDim n) = r₂ ^ ((homogDim n : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r₂ (homogDim n), ← Real.rpow_mul hr₂.le]
            congr 1; ring
          rwa [hr_sqrt] at h1
        calc ‖∫ y : CRHeisenberg n,
                czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ) ∂μ‖
            ≤ ∫ y : CRHeisenberg n,
                ‖czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ)‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y : CRHeisenberg n, (Cp * lam₂) * (‖Q.1 y‖ * W₂.pou j y) ∂μ :=
              integral_mono hint_lhs hint_rhs hpt
          _ = (Cp * lam₂) * ∫ y : CRHeisenberg n, ‖Q.1 y‖ * W₂.pou j y ∂μ :=
              integral_const_mul _ _
          _ ≤ (Cp * lam₂) *
                (Real.sqrt (∫ y : CRHeisenberg n, ‖Q.1 y‖ ^ 2 * W₂.pou j y ∂μ) *
                  Real.sqrt (∫ y : CRHeisenberg n, W₂.pou j y ∂μ)) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ ≤ (Cp * lam₂) *
                (Real.sqrt (∫ y : CRHeisenberg n, ‖Q.1 y‖ ^ 2 * W₂.pou j y ∂μ) *
                  (Cvol * r₂ ^ ((homogDim n : ℝ) / 2))) := by
              gcongr
          _ = Cp * Cvol * lam₂ * r₂ ^ ((homogDim n : ℝ) / 2) *
                Real.sqrt (∫ y : CRHeisenberg n, ‖Q.1 y‖ ^ 2 * W₂.pou j y ∂μ) := by ring
      calc ‖f (schwartzMulPou W₂ j (fun y ↦ Q.1 y * (W₁.pou i y : ℂ))
              ((contDiff_of_mem_homogPolySubmodule Q.2).mul
                (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i)))) -
            ∫ y : CRHeisenberg n,
              czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ) ∂μ‖
          ≤ ‖f (schwartzMulPou W₂ j (fun y ↦ Q.1 y * (W₁.pou i y : ℂ))
              ((contDiff_of_mem_homogPolySubmodule Q.2).mul
                (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))))‖ +
            ‖∫ y : CRHeisenberg n,
              czPoly n s W₂ f j y * Q.1 y * (W₁.pou i y : ℂ) * (W₂.pou j y : ℂ) ∂μ‖ :=
            norm_sub_le _ _
        _ ≤ C₁ * Mχ * lam₂ * r₂ ^ ((homogDim n : ℝ) / 2) *
              Real.sqrt (∫ y : CRHeisenberg n, ‖Q.1 y‖ ^ 2 * W₂.pou j y ∂μ) +
            Cp * Cvol * lam₂ * r₂ ^ ((homogDim n : ℝ) / 2) *
              Real.sqrt (∫ y : CRHeisenberg n, ‖Q.1 y‖ ^ 2 * W₂.pou j y ∂μ) :=
            add_le_add hterm1 hterm2
        _ = ((C₁ * Mχ + Cp * Cvol) * lam₂ * r₂ ^ ((homogDim n : ℝ) / 2)) *
              Real.sqrt (∫ y : CRHeisenberg n, ‖Q.1 y‖ ^ 2 * W₂.pou j y ∂μ) := by ring
    have hrep_cross : ∀ Q : homogPolySubmodule n s,
        ∫ y : CRHeisenberg n, czCrossPoly n s W₁ W₂ f i j y * Q.1 y * (W₂.pou j y : ℂ) ∂μ =
          (czCross_functional_linear (s := s) W₁ W₂ f i j).choose Q := fun Q ↦
      (existsUnique_weighted_l2_rep_homogPoly W₂ j
        (czCross_functional_linear (s := s) W₁ W₂ f i j).choose).choose_spec.1 Q
    have hl2 := sqrt_weighted_l2_le_of_bound W₂ j (czCrossPoly_mem n s W₁ W₂ f i j)
      hrep_cross (by positivity) hℓ_bnd
    have hlinf := hA_bnd W₂ j (czCrossPoly n s W₁ W₂ f i j)
      (czCrossPoly_mem n s W₁ W₂ f i j) x hx
    have hr_cancel : r₂ ^ (-(homogDim n : ℝ) / 2) * r₂ ^ ((homogDim n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hr₂]
      have h0 : -(homogDim n : ℝ) / 2 + (homogDim n : ℝ) / 2 = 0 := by ring
      rw [h0, Real.rpow_zero]
    calc ‖czCrossPoly n s W₁ W₂ f i j x‖
        ≤ A * r₂ ^ (-(homogDim n : ℝ) / 2) *
            Real.sqrt (∫ y, ‖czCrossPoly n s W₁ W₂ f i j y‖ ^ 2 * W₂.pou j y ∂μ) := hlinf
      _ ≤ A * r₂ ^ (-(homogDim n : ℝ) / 2) *
            ((C₁ * Mχ + Cp * Cvol) * lam₂ * r₂ ^ ((homogDim n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = C * lam₂ * (r₂ ^ (-(homogDim n : ℝ) / 2) * r₂ ^ ((homogDim n : ℝ) / 2)) := by
          dsimp [C]; ring
      _ = C * lam₂ := by rw [hr_cancel, mul_one]
  · have hdisj : Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
        Metric.ball (W₂.center j) (2 * W₂.radius j) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hinter
    rw [czCrossPoly_eq_zero_of_disjoint n s W₁ W₂ f i j hdisj, Pi.zero_apply, norm_zero]
    positivity

end PaperLib.CRHeisenberg
