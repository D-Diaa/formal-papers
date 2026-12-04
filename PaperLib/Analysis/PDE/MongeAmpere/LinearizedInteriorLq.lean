module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedGreen

import PaperLib.Analysis.PDE.MongeAmpere.DirichletBarrier
import PaperLib.Analysis.PDE.MongeAmpere.LinearizedHarnack
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-!
# Interior `C^{0, β}` Regularity for Linearized Monge–Ampère with `L^q` (`q > n / 2`) RHS

Pure-proof under standard Lean axioms of the Le–Nguyen interior Hölder estimate for classical `C²`
solutions of the
driftless linearized Monge–Ampère equation `L_{u, 0} v = f` with `f ∈ L^q` (`q > n / 2`, `n ≥ 2`)
on normalized sections `S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`):

* **Section 1**: Auxiliary smoothness, uniform convergence, affine-subtraction, and dyadic
  contraction lemmas (`contDiffOn_linearizedOp_smooth`, `tendstoUniformlyOn_linearizedOp`,
  `mongeAmpere_sub_affine_identities`, `dyadic_osc_induction`).
* **Section 2**: One-step oscillation decay (`one_step_osc_decay_smooth`) for `C^∞` pairs `(u, v)`,
  splitting `v = v_hom + w` via `exists_classical_dirichlet_zero_of_smooth`, bounding `|w|` via
  `linearizedMongeAmpere_interior_lq_max_principle`, and contracting `osc v_hom` via
  `linearizedMongeAmpere_hom_osc_decay`.
* **Section 3**: Dyadic oscillation-to-Hölder theorem (`dyadic_holder_smooth`) for `C^∞` pairs
  `(u, v)`, normalizing dyadic sections via `mongeAmpere_interior_section_normalize` and
  `mongeAmpereSectionRHS_memLp_and_eLpNorm_lq`.
* **Section 4**: Main public theorem `linearizedMongeAmpere_interior_lq_holder` for classical `C²`
  pairs `(u, v)`, obtained by a single smooth mollification pass via
  `exists_smooth_mongeAmpere_approx_on_compact`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereCofactor mongeAmpereCofactor_def mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace _root_.MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section AuxLemmas

/-- Smoothness of `L_{u, 0} v` on an open set `U` when `u, v ∈ C^∞(U)`. -/
private lemma contDiffOn_linearizedOp_smooth {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun x ↦ linearizedMongeAmpereDriftOp u 0 v x) U := by
  have heq : (fun x ↦ linearizedMongeAmpereDriftOp u 0 v x) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j := by
    ext x
    rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left, add_zero]
    simp only [← mongeAmpereHessian_apply]
  rw [heq]
  have hinf : ((∞ : WithTop ℕ∞) + 2) = (∞ : WithTop ℕ∞) := by
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((2 : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add, top_add]
  have hu' : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 2) u U := hinf.symm ▸ hu
  have hv' : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 2) v U := hinf.symm ▸ hv
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (contDiffOn_mongeAmpereCofactor_entry hUo hu' i j).mul
      (contDiffOn_mongeAmpereHessian_entry hUo hv' i j)

/-- Subtracting an affine function `x ↦ c + ⟪p, x⟫_ℝ` leaves `mongeAmpereHessian`,
`mongeAmpereDet`, `mongeAmpereCofactor`, and `linearizedMongeAmpereDriftOp · 0` unchanged. -/
private lemma mongeAmpere_sub_affine_identities {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u y - (c + ⟪p, y⟫_ℝ)
    mongeAmpereHessian g x = mongeAmpereHessian u x ∧
    mongeAmpereDet g x = mongeAmpereDet u x ∧
    mongeAmpereCofactor g x = mongeAmpereCofactor u x ∧
    linearizedMongeAmpereDriftOp g 0 v x = linearizedMongeAmpereDriftOp u 0 v x := by
  intro g
  have hfderiv : fderiv ℝ g = fun y ↦ fderiv ℝ u y - innerSL ℝ p := by
    ext y w
    have hdu : HasFDerivAt u (fderiv ℝ u y) y := (hu.differentiable two_ne_zero y).hasFDerivAt
    have hda : HasFDerivAt (fun z ↦ c + ⟪p, z⟫_ℝ) (innerSL ℝ p) y :=
      (innerSL ℝ p).hasFDerivAt.const_add c
    have hdg : HasFDerivAt g (fderiv ℝ u y - innerSL ℝ p) y := hdu.sub hda
    simpa using congrArg (· w) hdg.fderiv
  have hH : mongeAmpereHessian g x = mongeAmpereHessian u x := by
    ext i j
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, hfderiv]
    have heq : fderiv ℝ (fun y ↦ fderiv ℝ u y - innerSL ℝ p) x = fderiv ℝ (fderiv ℝ u) x :=
      fderiv_sub_const (innerSL ℝ p)
    rw [heq]
  have hdet : mongeAmpereDet g x = mongeAmpereDet u x := by
    rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian, hH]
  have hcof : mongeAmpereCofactor g x = mongeAmpereCofactor u x := by
    rw [mongeAmpereCofactor_def, mongeAmpereCofactor_def, hH]
  have hop : linearizedMongeAmpereDriftOp g 0 v x = linearizedMongeAmpereDriftOp u 0 v x := by
    rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner,
      linearizedMongeAmpereDriftOp_eq_sum_add_inner, hcof]
  exact ⟨hH, hdet, hcof, hop⟩

/-- Uniform convergence of `L_{u_k, 0} v_k → L_{u, 0} v` on a compact set `L ⊆ S`. -/
private lemma tendstoUniformlyOn_linearizedOp {n : ℕ}
    {S L : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hLc : IsCompact L) (hLS : L ⊆ S)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u S) (hv_cd : ContDiffOn ℝ 2 v S)
    {u_seq v_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcof_lim : ∀ i j, TendstoUniformlyOn (fun k x ↦ mongeAmpereCofactor (u_seq k) x i j)
      (fun x ↦ mongeAmpereCofactor u x i j) atTop L)
    (hv2_lim : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 (v_seq k))
      (iteratedFDeriv ℝ 2 v) atTop L) :
    TendstoUniformlyOn (fun k x ↦ linearizedMongeAmpereDriftOp (u_seq k) 0 (v_seq k) x)
      (fun x ↦ linearizedMongeAmpereDriftOp u 0 v x) atTop L := by
  have hhess_lim : ∀ i j : Fin n, TendstoUniformlyOn
      (fun k x ↦ mongeAmpereHessian (v_seq k) x i j)
      (fun x ↦ mongeAmpereHessian v x i j) atTop L := fun i j ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv2_lim ε hε] with k hk x hx
    have hdiff : mongeAmpereHessian v x i j - mongeAmpereHessian (v_seq k) x i j =
        (iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 (v_seq k) x)
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      simp [mongeAmpereHessian_apply, iteratedFDeriv_two_apply]
    rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
    calc ‖(iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 (v_seq k) x)
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖
        ≤ ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 (v_seq k) x‖ *
            ∏ r : Fin 2, ‖(![EuclideanSpace.single i (1 : ℝ),
              EuclideanSpace.single j 1] : Fin 2 → _) r‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 (v_seq k) x‖ := by
          simp [Fin.prod_univ_two, PiLp.norm_single]
      _ < ε := by simpa [dist_eq_norm] using hk x hx
  have hprod_lim : ∀ i j : Fin n, TendstoUniformlyOn
      (fun k x ↦ mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j)
      (fun x ↦ mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j) atTop L := fun i j ↦ by
    have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u S := by simpa using hu_cd
    have hv0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) v S := by simpa using hv_cd
    have hc_cont : ContinuousOn (fun x ↦ mongeAmpereCofactor u x i j) L :=
      ((contDiffOn_mongeAmpereCofactor_entry (m := 0) hSo hu0 i j).continuousOn).mono hLS
    have hh_cont : ContinuousOn (fun x ↦ mongeAmpereHessian v x i j) L :=
      ((contDiffOn_mongeAmpereHessian_entry (m := 0) hSo hv0 i j).continuousOn).mono hLS
    obtain ⟨M₁, hM₁⟩ := hLc.exists_bound_of_continuousOn hc_cont
    obtain ⟨M₂, hM₂⟩ := hLc.exists_bound_of_continuousOn hh_cont
    set M : ℝ := max (max M₁ M₂) 0 + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ max (max M₁ M₂) 0 := le_max_right _ _
      linarith only [this]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set δ : ℝ := min 1 (ε / (4 * M))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hcof_lim i j) δ hδ_pos,
      Metric.tendstoUniformlyOn_iff.mp (hhess_lim i j) δ hδ_pos] with k hck hhk x hx
    rw [Real.dist_eq]
    have hc_d : |mongeAmpereCofactor u x i j - mongeAmpereCofactor (u_seq k) x i j| < δ := by
      simpa [Real.dist_eq] using hck x hx
    have hh_d : |mongeAmpereHessian v x i j - mongeAmpereHessian (v_seq k) x i j| < δ := by
      simpa [Real.dist_eq] using hhk x hx
    have hc_bd : |mongeAmpereCofactor u x i j| ≤ M := by
      have h1 : |mongeAmpereCofactor u x i j| ≤ M₁ := by
        simpa [Real.norm_eq_abs] using hM₁ x hx
      have h2 : M₁ ≤ max (max M₁ M₂) 0 := (le_max_left _ _).trans (le_max_left _ _)
      linarith only [h1, h2]
    have hh_bd : |mongeAmpereHessian v x i j| ≤ M := by
      have h1 : |mongeAmpereHessian v x i j| ≤ M₂ := by
        simpa [Real.norm_eq_abs] using hM₂ x hx
      have h2 : M₂ ≤ max (max M₁ M₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
      linarith only [h1, h2]
    have hck_bd : |mongeAmpereCofactor (u_seq k) x i j| ≤ M + 1 := by
      have htri : |mongeAmpereCofactor (u_seq k) x i j| - |mongeAmpereCofactor u x i j| ≤
          |mongeAmpereCofactor u x i j - mongeAmpereCofactor (u_seq k) x i j| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      have hδ1 : δ ≤ 1 := min_le_left _ _
      linarith only [htri, hc_d, hc_bd, hδ1]
    have hsplit : mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j -
        mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j =
        (mongeAmpereCofactor u x i j - mongeAmpereCofactor (u_seq k) x i j) *
          mongeAmpereHessian v x i j +
        mongeAmpereCofactor (u_seq k) x i j *
          (mongeAmpereHessian v x i j - mongeAmpereHessian (v_seq k) x i j) := by ring
    rw [hsplit]
    have ht1 : |(mongeAmpereCofactor u x i j - mongeAmpereCofactor (u_seq k) x i j) *
        mongeAmpereHessian v x i j| ≤ δ * M := by
      rw [abs_mul]; exact mul_le_mul hc_d.le hh_bd (abs_nonneg _) hδ_pos.le
    have ht2 : |mongeAmpereCofactor (u_seq k) x i j *
        (mongeAmpereHessian v x i j - mongeAmpereHessian (v_seq k) x i j)| ≤ (M + 1) * δ := by
      rw [abs_mul]; exact mul_le_mul hck_bd hh_d.le (abs_nonneg _) (by positivity)
    have hM_ge1 : 1 ≤ M := by
      have : 0 ≤ max (max M₁ M₂) 0 := le_max_right _ _
      simp only [M]; linarith only [this]
    have h3 : (M + (M + 1)) * δ < ε := by
      have hδ_le : δ ≤ ε / (4 * M) := min_le_right _ _
      have hmul : (2 * M + 1) * δ ≤ (2 * M + 1) * (ε / (4 * M)) :=
        mul_le_mul_of_nonneg_left hδ_le (by positivity)
      have hlt : (2 * M + 1) * (ε / (4 * M)) < ε := by
        have hlt' : (2 * M + 1) / (4 * M) < 1 := by
          rw [div_lt_one (by positivity)]; linarith only [hM_ge1]
        have heq : (2 * M + 1) * (ε / (4 * M)) = ((2 * M + 1) / (4 * M)) * ε := by ring
        rw [heq]; exact (mul_lt_iff_lt_one_left hε).mpr hlt'
      have hsum : M + (M + 1) = 2 * M + 1 := by ring
      rw [hsum]; exact lt_of_le_of_lt hmul hlt
    exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add ht1 ht2)) (by linarith only [h3])
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall fun k x _ ↦ by simp [hε]
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set N2 : ℝ := ((n : ℝ) * (n : ℝ))
  have hN2_pos : 0 < N2 := by positivity
  have hpair : ∀ p : Fin n × Fin n, ∀ᶠ k in atTop, ∀ x ∈ L,
      dist (mongeAmpereCofactor u x p.1 p.2 * mongeAmpereHessian v x p.1 p.2)
        (mongeAmpereCofactor (u_seq k) x p.1 p.2 * mongeAmpereHessian (v_seq k) x p.1 p.2) <
        ε / N2 := fun p ↦
    Metric.tendstoUniformlyOn_iff.mp (hprod_lim p.1 p.2) (ε / N2) (div_pos hε hN2_pos)
  filter_upwards [Filter.eventually_all.mpr hpair] with k hk x hx
  simp only [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left,
    add_zero, ← mongeAmpereHessian_apply]
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (∑ j : Fin n, mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j -
          ∑ j : Fin n, mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j)|
      ≤ ∑ i : Fin n, |∑ j : Fin n, (mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j -
          mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          |mongeAmpereCofactor u x i j * mongeAmpereHessian v x i j -
            mongeAmpereCofactor (u_seq k) x i j * mongeAmpereHessian (v_seq k) x i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _i : Fin n, ∑ _j : Fin n, (ε / N2) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
          simpa [Real.dist_eq] using hk (i, j) x hx
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N2]
        field_simp [hN2_pos.ne']

/-- Dyadic oscillation contraction lemma: if `a 0 ≤ A` and `a (k + 1) ≤ θ * a k + B * ρ_f ^ k`
with `θ, ρ_f ∈ (0, 1)`, then `a k ≤ η ^ k * (A + B / (η - θ))` where
`η = max (3 / 4) (max ((1 + θ) / 2) ((1 + ρ_f) / 2)) ∈ [3 / 4, 1)`. -/
private lemma dyadic_osc_induction {a : ℕ → ℝ} {A B θ ρ_f : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hρ0 : 0 ≤ ρ_f) (hρ1 : ρ_f < 1)
    (ha0 : a 0 ≤ A) (hstep : ∀ k, a (k + 1) ≤ θ * a k + B * ρ_f ^ k) :
    let η : ℝ := max (3 / 4) (max ((1 + θ) / 2) ((1 + ρ_f) / 2))
    3 / 4 ≤ η ∧ η < 1 ∧ θ < η ∧ ρ_f < η ∧
    ∀ k : ℕ, a k ≤ η ^ k * (A + B / (η - θ)) := by
  intro η
  have hη_ge : 3 / 4 ≤ η := le_max_left _ _
  have hη_lt1 : η < 1 :=
    max_lt (by norm_num) (max_lt (by linarith only [hθ1]) (by linarith only [hρ1]))
  have hθ_lt : θ < η :=
    lt_of_lt_of_le (by linarith only [hθ1]) ((le_max_left _ _).trans (le_max_right _ _))
  have hρ_lt : ρ_f < η :=
    lt_of_lt_of_le (by linarith only [hρ1]) ((le_max_right _ _).trans (le_max_right _ _))
  have hη_pos : 0 < η := by linarith only [hη_ge]
  have hdiff_pos : 0 < η - θ := sub_pos.mpr hθ_lt
  refine ⟨hη_ge, hη_lt1, hθ_lt, hρ_lt, fun k ↦ ?_⟩
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    have hnn : 0 ≤ B / (η - θ) := div_nonneg hB hdiff_pos.le
    linarith only [ha0, hnn]
  | succ k ih =>
    have h1 := hstep k
    have h2 : θ * a k ≤ θ * (η ^ k * (A + B / (η - θ))) :=
      mul_le_mul_of_nonneg_left ih hθ0
    have h3 : B * ρ_f ^ k ≤ B * η ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ_lt.le k) hB
    have h4 : θ * (η ^ k * (A + B / (η - θ))) + B * η ^ k =
        η ^ k * (θ * A + η * (B / (η - θ))) := by
      field_simp [hdiff_pos.ne']; ring
    have h5 : η ^ k * (θ * A + η * (B / (η - θ))) ≤
        η ^ k * (η * A + η * (B / (η - θ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hη_pos.le k)
      have := mul_le_mul_of_nonneg_right hθ_lt.le hA
      linarith only [this]
    have h6 : η ^ k * (η * A + η * (B / (η - θ))) = η ^ (k + 1) * (A + B / (η - θ)) := by
      rw [pow_succ]; ring
    linarith only [h1, h2, h3, h4, h5, h6]

/-- Convert `‖u_k - u‖` uniform convergence from `iteratedFDeriv ℝ 0`. -/
private lemma tendstoUniformlyOn_val_of_iteratedFDeriv {n : ℕ}
    {L : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {u_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (h0 : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 0 (u_seq k))
      (iteratedFDeriv ℝ 0 u) atTop L) :
    TendstoUniformlyOn u_seq u atTop L := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h0 ε hε] with k hk x hx
  have h0x := hk x hx
  rw [dist_eq_norm] at h0x ⊢
  have heq : u x - u_seq k x =
      (iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 (u_seq k) x) ![] := by
    simp [iteratedFDeriv_zero_apply]
  have hle : ‖u x - u_seq k x‖ ≤
      ‖iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 (u_seq k) x‖ := by
    rw [heq]
    simpa using ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 (u_seq k) x) ![]
  exact lt_of_le_of_lt hle h0x

end AuxLemmas

section SmoothDecay

/-- **One-step oscillation decay for smooth solutions `(u, v) ∈ C^∞(S)`** on a normalized section
`S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`, `n ≥ 2`, `q > n / 2`, `q ≠ ⊤`):
splitting `v = v_hom + w` on `D_{3/4} = {x ∈ S | u x < 3 / 4}` with `w = 0` on `frontier D_{3/4}`,
`L_{u, 0} w = L_{u, 0} v = f`, the oscillation of `v` on `{x ∈ S | u x ≤ 1 / 2}` satisfies
`|v x - v y| ≤ θ * (M - m) + C₁ * (eLpNorm f q (volume.restrict S)).toReal`. -/
private theorem one_step_osc_decay_smooth {n : ℕ} (hn : 2 ≤ n)
    {r₁ r₂ lam Lam : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ (θ C₁ : ℝ), 0 < θ ∧ θ < 1 ∧ 0 < C₁ ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))}
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u v f : EuclideanSpace ℝ (Fin n) → ℝ} {m M : ℝ},
        ContinuousOn u (closure S) → ContDiffOn ℝ ∞ u S → ConvexOn ℝ S u →
        u 0 = 0 → (∀ x ∈ S, 0 ≤ u x) → (∀ x ∈ S, u x ≤ 1) →
        (∀ z ∈ frontier S, u z = 1) →
        (∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContDiffOn ℝ ∞ v S →
        (∀ x ∈ S, m ≤ v x ∧ v x ≤ M) →
        (∀ x ∈ S, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        eLpNorm f q (volume.restrict S) ≠ ⊤ →
        ∀ x ∈ S, u x ≤ 1 / 2 → ∀ y ∈ S, u y ≤ 1 / 2 →
          |v x - v y| ≤ θ * (M - m) + C₁ * (eLpNorm f q (volume.restrict S)).toReal := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  obtain ⟨C_q, hCq_pos, hmaxp⟩ :=
    linearizedMongeAmpere_interior_lq_max_principle hn hr₁ hr₁r₂ hlam hlamLam
      (show (3 / 4 : ℝ) < 1 by norm_num) hq hq_top
  set c_sc : ℝ := 4 / 3
  have hc_pos : 0 < c_sc := by norm_num
  have hlam' : 0 < c_sc ^ n * lam := by positivity
  have hlamLam' : c_sc ^ n * lam ≤ c_sc ^ n * Lam :=
    mul_le_mul_of_nonneg_left hlamLam (by positivity)
  obtain ⟨θ, hθ0, hθ1, hhom⟩ :=
    linearizedMongeAmpere_hom_osc_decay hn1 (half_pos hr₁) hlam' hlamLam'
      (show (0 : ℝ) < 2 / 3 by norm_num) (show (2 / 3 : ℝ) < 1 by norm_num) (r₂ := r₂)
  refine ⟨θ, 4 * C_q, hθ0, hθ1, by positivity, ?_⟩
  intro S hSo hSc hball₁ hball₂ u v f m M hu_cont hu_cd hu_conv hu0 hu_nn hu_le1 hu_fr hdet
    hv_cd hv_bd hf_eq hf_ne x hxS hux y hyS huy
  classical
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  have hu_cd2 : ContDiffOn ℝ 2 u S := hu_cd.of_le (by simp)
  set D : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ S | u z < 3 / 4}
  obtain ⟨hDo, hDb, hDc, hDcl, hDcl_u, hDfr_u⟩ :=
    sublevel_props hSo hSc hSb hu_cont hu_conv hu_fr (show (3 / 4 : ℝ) < 1 by norm_num)
  have hDS : D ⊆ S := fun _ hz ↦ hz.1
  have hD_ball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) (r₁ / 2) ⊆ D := fun z hz ↦ by
    have h2z : (2 : ℝ) • z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [hz]
    have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hball₁ (mem_ball_self hr₁)
    have h2zS : (2 : ℝ) • z ∈ S := hball₁ h2z
    have hz_comb :
        z = (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) + (1 / 2 : ℝ) • ((2 : ℝ) • z) := by
      rw [smul_zero, zero_add, smul_smul]; norm_num
    have hzS : z ∈ S := hz_comb ▸ hSc h0S h2zS (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hzS, ?_⟩
    have hcv := hu_conv.2 h0S h2zS (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [← hz_comb, hu0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcv
    linarith only [hcv, hu_le1 _ h2zS]
  have hD_ball₂ : D ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := hDS.trans hball₂
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ linearizedMongeAmpereDriftOp u 0 v z
  have hF_cd : ContDiffOn ℝ ∞ F S := contDiffOn_linearizedOp_smooth hSo hu_cd hv_cd
  obtain ⟨MF, hMF⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn
    (hF_cd.continuousOn.mono hDcl)
  set MF' : ℝ := max MF 0
  have hMF'_nn : 0 ≤ MF' := le_max_right _ _
  have hF_bd : ∀ z ∈ D, |F z| ≤ MF' := fun z hz ↦ by
    have h1 : |F z| ≤ MF := by simpa only [Real.norm_eq_abs] using hMF z (subset_closure hz)
    exact h1.trans (le_max_left _ _)
  have hu_psd : ∀ z ∈ S, (mongeAmpereHessian u z).PosSemidef := fun z hz ↦
    mongeAmpereHessian_posSemidef_of_convexOn hSo hu_conv hu_cd2 hz
  have hρ_cd : ContDiffOn ℝ 2 (fun z ↦ u z - 3 / 4) S := hu_cd2.sub contDiffOn_const
  have hρ_op : ∀ z ∈ D,
      (n : ℝ) * lam ≤ linearizedMongeAmpereDriftOp u 0 (fun w ↦ u w - 3 / 4) z := fun z hz ↦ by
    have hzS : z ∈ S := hz.1
    rw [show (fun w ↦ u w - (3 / 4 : ℝ)) = u - fun _ ↦ (3 / 4 : ℝ) from rfl,
      linearizedMongeAmpereDriftOp_sub u 0 (hu_cd2.contDiffAt (hSo.mem_nhds hzS))
        contDiffAt_const,
      (linearizedMongeAmpereDriftOp_const u 0 (3 / 4) D 1).1 z, sub_zero,
      linearizedMongeAmpereDriftOp_self (hu_cd2.contDiffAt (hSo.mem_nhds hzS))]
    exact mul_le_mul_of_nonneg_left (hdet z hzS).1 hn_pos.le
  obtain ⟨w, hw_cd_inf, hw_cont, hw_fr, hw_pde, -⟩ :=
    exists_classical_dirichlet_zero_of_smooth hn1 hDo hDb hSo hDcl hlam hMF'_nn
      (show 0 < (n : ℝ) * lam by positivity) hu_cd hu_psd (fun z hz ↦ (hdet z hz).1)
      hF_cd hF_bd hρ_cd (fun z hz ↦ sub_neg.mpr hz.2)
      (fun z hz ↦ sub_eq_zero.mpr (hDfr_u z hz)) hρ_op
  have hw_cd : ContDiffOn ℝ 2 w D := hw_cd_inf.of_le (by simp)
  have hf_ne_D : eLpNorm f q (volume.restrict D) ≠ ⊤ :=
    ne_top_of_le_ne_top hf_ne (eLpNorm_mono_measure f (Measure.restrict_mono hDS le_rfl))
  have hw_pde_f : ∀ z ∈ D, linearizedMongeAmpereDriftOp u 0 w z = f z := fun z hz ↦ by
    rw [hw_pde z hz]; exact hf_eq z hz.1
  have hw_bd_D : ∀ z ∈ closure D, |w z| ≤ C_q * (eLpNorm f q (volume.restrict D)).toReal := by
    intro z hz
    have h := hmaxp hSo hSc hball₁ hball₂ hu_cont hu_cd hu_conv hu_nn hu_fr hdet
      hw_cont hw_cd (fun p hp ↦ by rw [hw_fr p hp, abs_zero]) hw_pde_f hf_ne_D z hz
    simpa only [zero_add] using h
  set E : ℝ := C_q * (eLpNorm f q (volume.restrict S)).toReal
  have hE_nn : 0 ≤ E := mul_nonneg hCq_pos.le ENNReal.toReal_nonneg
  have hnorm_mono : (eLpNorm f q (volume.restrict D)).toReal ≤
      (eLpNorm f q (volume.restrict S)).toReal :=
    ENNReal.toReal_mono hf_ne (eLpNorm_mono_measure f (Measure.restrict_mono hDS le_rfl))
  have hw_bd : ∀ z ∈ D, |w z| ≤ E := fun z hz ↦
    (hw_bd_D z (subset_closure hz)).trans (mul_le_mul_of_nonneg_left hnorm_mono hCq_pos.le)
  let v_hom : EuclideanSpace ℝ (Fin n) → ℝ := v - w
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := c_sc • u
  have hu'_cd3 : ContDiffOn ℝ 3 u' D :=
    ((hu_cd.of_le (by simp)).mono hDS).const_smul c_sc
  have hu'_conv : ConvexOn ℝ D u' := (hu_conv.subset hDS hDc).smul hc_pos.le
  have hu'_cont : ContinuousOn u' (closure D) :=
    (hu_cont.mono (hDcl.trans subset_closure)).const_smul c_sc
  have hu'_zero : u' 0 = 0 := by simp [u', hu0]
  have hu'_nn : ∀ z ∈ D, 0 ≤ u' z := fun z hz ↦
    mul_nonneg hc_pos.le (hu_nn z hz.1)
  have hu'_fr : ∀ z ∈ frontier D, u' z = 1 := fun z hz ↦ by
    simp only [u', Pi.smul_apply, smul_eq_mul, hDfr_u z hz, c_sc]; norm_num
  have hu'_le1 : ∀ z ∈ D, u' z ≤ 1 := fun z hz ↦ by
    simp only [u', Pi.smul_apply, smul_eq_mul, c_sc]; linarith only [hz.2]
  have hu'_det : ∀ z ∈ D, c_sc ^ n * lam ≤ mongeAmpereDet u' z ∧
      mongeAmpereDet u' z ≤ c_sc ^ n * Lam := fun z hz ↦ by
    rw [(mongeAmpere_const_smul_identities (u := u) (v := v_hom) (c := c_sc) z).2.1]
    exact ⟨mul_le_mul_of_nonneg_left (hdet z hz.1).1 (by positivity),
      mul_le_mul_of_nonneg_left (hdet z hz.1).2 (by positivity)⟩
  have hvhom_cd : ContDiffOn ℝ 2 v_hom D :=
    ((hv_cd.of_le (by simp)).mono hDS).sub hw_cd
  have hvhom_pde : ∀ z ∈ D, linearizedMongeAmpereDriftOp u' 0 v_hom z = 0 := fun z hz ↦ by
    rw [(mongeAmpere_const_smul_identities (u := u) (v := v_hom) (c := c_sc) z).2.2.2]
    have hv_at : ContDiffAt ℝ 2 v z :=
      ((hv_cd.of_le (by simp)).contDiffAt (hSo.mem_nhds hz.1))
    have hw_at : ContDiffAt ℝ 2 w z := hw_cd.contDiffAt (hDo.mem_nhds hz)
    rw [show v_hom = v - w from rfl, linearizedMongeAmpereDriftOp_sub u 0 hv_at hw_at,
      hw_pde z hz, sub_self, mul_zero]
  have hvhom_lo : ∀ z ∈ D, m - E ≤ v_hom z := fun z hz ↦ by
    have h1 := (hv_bd z hz.1).1
    have h2 := (abs_le.mp (hw_bd z hz)).2
    simp only [v_hom, Pi.sub_apply]; linarith only [h1, h2]
  have hvhom_hi : ∀ z ∈ D, v_hom z ≤ M + E := fun z hz ↦ by
    have h1 := (hv_bd z hz.1).2
    have h2 := (abs_le.mp (hw_bd z hz)).1
    simp only [v_hom, Pi.sub_apply]; linarith only [h1, h2]
  have hxD : x ∈ D := ⟨hxS, by linarith only [hux]⟩
  have hyD : y ∈ D := ⟨hyS, by linarith only [huy]⟩
  have hux' : u' x ≤ 2 / 3 := by
    simp only [u', Pi.smul_apply, smul_eq_mul, c_sc]; linarith only [hux]
  have huy' : u' y ≤ 2 / 3 := by
    simp only [u', Pi.smul_apply, smul_eq_mul, c_sc]; linarith only [huy]
  have hosc := hhom hDo hDc hD_ball₁ hD_ball₂ hu'_cd3 hu'_conv hu'_cont hu'_zero hu'_nn hu'_fr
    hu'_le1 hu'_det hvhom_cd hvhom_pde hvhom_lo hvhom_hi x hxD hux' y hyD huy'
  have hwx := hw_bd x hxD
  have hwy := hw_bd y hyD
  have hrew : v x - v y = (v_hom x - v_hom y) + (w x - w y) := by
    simp only [v_hom, Pi.sub_apply]; ring
  have htri : |v x - v y| ≤ |v_hom x - v_hom y| + |w x| + |w y| := by
    rw [hrew]
    calc |(v_hom x - v_hom y) + (w x - w y)|
        ≤ |v_hom x - v_hom y| + |w x - w y| := abs_add_le _ _
      _ ≤ |v_hom x - v_hom y| + (|w x| + |w y|) := add_le_add le_rfl (abs_sub _ _)
      _ = |v_hom x - v_hom y| + |w x| + |w y| := by ring
  have hcalc : θ * ((M + E) - (m - E)) + E + E = θ * (M - m) + (2 * θ + 2) * E := by ring
  have h4E : (2 * θ + 2) * E ≤ 4 * E :=
    mul_le_mul_of_nonneg_right (by linarith only [hθ1]) hE_nn
  have h4eq : 4 * E = 4 * C_q * (eLpNorm f q (volume.restrict S)).toReal := by simp only [E]; ring
  linarith only [htri, hosc, hwx, hwy, hcalc, h4E, h4eq]

/-- Euclidean buffer for `{x ∈ S | u x ≤ s}` inside a normalized section `S`. -/
private lemma sublevel_euclidean_buffer {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ Lam s : ℝ} (hr₁ : 0 < r₁) (hLam : 0 < Lam) (hs1 : s < 1) :
    ∃ δ_s : ℝ, 0 < δ_s ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_conv : ConvexOn ℝ S u) (_hu_cont : ContinuousOn u (closure S))
        (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hMA_hi : TauCeti.mongeAmpereMeasure volume
            (fun x ↦ if x ∈ S then (u x : EReal) else ⊤) ≤
          (ENNReal.ofReal Lam) • volume.restrict S),
        ∀ x₀ ∈ S, u x₀ ≤ s → closedBall x₀ (2 * δ_s) ⊆ S := by
  obtain ⟨C_b, hCb_pos, hCb⟩ := normalizedSection_boundary_modulus hn (r₂ := r₂) hLam.le
  set τ_s : ℝ := min (1 / 2) (((1 - s) / C_b) ^ n)
  have hτ_pos : 0 < τ_s := lt_min (by norm_num) (pow_pos (div_pos (sub_pos.mpr hs1) hCb_pos) n)
  set δ_s : ℝ := r₁ * τ_s / 4
  have hδ_pos : 0 < δ_s := by positivity
  refine ⟨δ_s, hδ_pos, ?_⟩
  intro S _ hSo hSc hball₁ hball₂ u hu_conv hu_cont hu_fr hMA_hi x₀ hx₀ hux₀ z hz
  have hμ_le : minkowskiGauge S x₀ ≤ 1 - τ_s := by
    by_cases hhalf : 1 / 2 ≤ minkowskiGauge S x₀
    · have hmod := hCb hr₁ hSo hSc hball₁ hball₂ hu_conv hu_cont hu_fr hMA_hi x₀ hx₀ hhalf
      have hμ_lt : minkowskiGauge S x₀ < 1 :=
        (mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁).mp hx₀
      have h1 : (1 - s) / C_b ≤ (1 - minkowskiGauge S x₀) ^ ((n : ℝ)⁻¹) := by
        rw [div_le_iff₀' hCb_pos]
        exact (by linarith only [hux₀] : 1 - s ≤ 1 - u x₀).trans hmod
      have hpow := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hs1.le) hCb_pos.le) h1 n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hrpow : ((1 - minkowskiGauge S x₀) ^ ((n : ℝ)⁻¹)) ^ n = 1 - minkowskiGauge S x₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hμ_lt.le),
          inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
      rw [hrpow] at hpow
      have hmin : τ_s ≤ ((1 - s) / C_b) ^ n := min_le_right _ _
      linarith only [hpow, hmin]
    · have hmin : τ_s ≤ 1 / 2 := min_le_left _ _
      linarith only [hhalf, hmin]
  rw [mem_iff_minkowskiGauge_lt_one hSo hSc hr₁ hball₁]
  have hlip := abs_minkowskiGauge_sub_le hSc hr₁ hball₁ z x₀
  have hdist : ‖z - x₀‖ ≤ 2 * δ_s := by simpa [mem_closedBall, dist_eq_norm] using hz
  have h2 : (1 / r₁) * ‖z - x₀‖ ≤ τ_s / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 1 / r₁)
    have heq : (1 / r₁) * (2 * δ_s) = τ_s / 2 := by
      simp only [δ_s]; field_simp [hr₁.ne']; ring
    linarith only [hmul, heq]
  linarith only [hμ_le, (abs_le.mp hlip).2, h2, hτ_pos]

/-- **Dyadic oscillation-to-Hölder theorem for smooth pairs `(u, v) ∈ C^∞(S)`** on normalized
sections `S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`, `n ≥ 2`, `0 < s < 1`, `q > n / 2`, `q ≠ ⊤`). -/
private theorem dyadic_holder_smooth {n : ℕ} (hn : 2 ≤ n)
    {r₁ r₂ lam Lam s : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam) (hs1 : s < 1)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ (β C : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))}
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u v f : EuclideanSpace ℝ (Fin n) → ℝ} {m M : ℝ},
        ContinuousOn u (closure S) → ContDiffOn ℝ ∞ u S → ConvexOn ℝ S u →
        (∀ x ∈ S, 0 ≤ u x) → (∀ x ∈ S, u x ≤ 1) →
        (∀ z ∈ frontier S, u z = 1) →
        (∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContDiffOn ℝ ∞ v S →
        (∀ x ∈ S, m ≤ v x ∧ v x ≤ M) →
        (∀ x ∈ S, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        eLpNorm f q (volume.restrict S) ≠ ⊤ →
        ∀ x₀ ∈ S, u x₀ ≤ s → ∀ y ∈ S, u y ≤ s →
          |v x₀ - v y| ≤ C * ‖x₀ - y‖ ^ β *
            ((M - m) + (eLpNorm f q (volume.restrict S)).toReal) := by
  have hn1 : 1 ≤ n := by omega
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hq1 : 1 ≤ q := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) / 2) := by
      have h2 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [this]
      simpa using ENNReal.ofReal_le_ofReal h2
    exact h1.trans hq.le
  set qr : ℝ := q.toReal
  have hqr_gt : (n : ℝ) / 2 < qr := by
    have h1 := ENNReal.toReal_strict_mono hq_top hq
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (n : ℝ) / 2)] at h1
  have hqr_pos : 0 < qr := lt_of_le_of_lt (by positivity) hqr_gt
  set σ : ℝ := 1 - (n : ℝ) / (2 * qr)
  have hσ_pos : 0 < σ := by
    have hdiv : (n : ℝ) / (2 * qr) < 1 := by
      rw [div_lt_one (by positivity)]; linarith only [hqr_gt]
    linarith only [hdiv]
  obtain ⟨r₁', r₂', hr₁'_pos, hr₁'r₂', hnorm⟩ :=
    mongeAmpere_interior_section_normalize (by omega : 0 < n) hlam hlamLam
  obtain ⟨θ, C₁, hθ0, hθ1, hC₁_pos, honestep⟩ :=
    one_step_osc_decay_smooth hn hr₁'_pos hr₁'r₂' hlam hlamLam hq hq_top
  obtain ⟨c_s, _θ_s, hcs_pos, _, hengulf⟩ :=
    interior_section_uniform_engulfing hn1 hr₁ hr₁r₂ hlam hlamLam hs1
  obtain ⟨δ_s, hδs_pos, hbuf_euc⟩ := sublevel_euclidean_buffer hn1 hr₁ (r₂ := r₂) hLam hs1
  set ρ_f : ℝ := (1 / 2 : ℝ) ^ σ
  have hρf_pos : 0 < ρ_f := Real.rpow_pos_of_pos (by norm_num) σ
  have hρf_lt1 : ρ_f < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hσ_pos
  set η : ℝ := max (3 / 4) (max ((1 + θ) / 2) ((1 + ρ_f) / 2))
  have hη_ge : 3 / 4 ≤ η := le_max_left _ _
  have hη_lt1 : η < 1 :=
    max_lt (by norm_num) (max_lt (by linarith only [hθ1]) (by linarith only [hρf_lt1]))
  have hη_pos : 0 < η := by linarith only [hη_ge]
  have hθ_lt : θ < η :=
    lt_of_lt_of_le (by linarith only [hθ1]) ((le_max_left _ _).trans (le_max_right _ _))
  set β : ℝ := -Real.log η / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogη_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt1
  have hlogη_gt : -Real.log 2 < Real.log η := by
    have hlt : (1 / 2 : ℝ) < η := by linarith only [hη_ge]
    have h1 := Real.log_lt_log (by norm_num) hlt
    rwa [one_div, Real.log_inv] at h1
  have hβ0 : 0 < β := div_pos (neg_pos.mpr hlogη_neg) hlog2
  have hβ1 : β < 1 := (div_lt_one hlog2).mpr (by linarith only [hlogη_gt])
  have hη_eq : (1 / 2 : ℝ) ^ β = η := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
    have heq : -Real.log 2 * β = Real.log η := by
      simp only [β]; field_simp [hlog2.ne']
    rw [heq, Real.exp_log hη_pos]
  set L_s : ℝ := 2 / δ_s
  have hLs_pos : 0 < L_s := by positivity
  set r_cut : ℝ := min δ_s (c_s / (2 * L_s))
  have hrcut_pos : 0 < r_cut := lt_min hδs_pos (by positivity)
  set K_rhs : ℝ := max 1 (C₁ * c_s ^ σ / (η - θ))
  have hKrhs_pos : 0 < K_rhs := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C : ℝ := max ((1 / r_cut) ^ β) (((2 * L_s / c_s) ^ β) * K_rhs)
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) β) (le_max_left _ _)
  refine ⟨β, C, hβ0, hβ1, hC_pos, ?_⟩
  intro S hSo hSc hball₁ hball₂ u v f m M hu_cont hu_cd hu_conv hu_nn hu_le1 hu_fr hdet
    hv_cd hv_bd hf_eq hf_ne x₀ hx₀ hux₀ y hyS huy
  classical
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  have hu_cd2 : ContDiffOn ℝ 2 u S := hu_cd.of_le (by simp)
  have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hball₁ (mem_ball_self hr₁)
  have hmM : 0 ≤ M - m := by linarith only [(hv_bd 0 h0S).1, (hv_bd 0 h0S).2]
  have hMA := ln_maMeas_bds_of_det_bds hSo hu_cd2 hu_conv hlam.le hLam.le hdet
  have hMA_lo : ENNReal.ofReal lam • volume.restrict S ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S then (u x : EReal) else ⊤) := hMA.1
  have hMA_hi : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S then (u x : EReal) else ⊤) ≤
      ENNReal.ofReal Lam • volume.restrict S := hMA.2
  obtain ⟨hbuf, -⟩ := hengulf hSo hSc hball₁ hball₂ hu_conv hu_cont hu_nn hu_fr hMA_lo hMA_hi
  set F_norm : ℝ := (eLpNorm f q (volume.restrict S)).toReal
  have hF_nn : 0 ≤ F_norm := ENNReal.toReal_nonneg
  by_cases hfar : r_cut ≤ ‖x₀ - y‖
  · have hdiff : |v x₀ - v y| ≤ M - m := by
      have h1 := hv_bd x₀ hx₀
      have h2 := hv_bd y hyS
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
    have hpow_ge : 1 ≤ (1 / r_cut) ^ β * ‖x₀ - y‖ ^ β := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ 1 / r_cut) (norm_nonneg _)]
      refine Real.one_le_rpow ?_ hβ0.le
      rw [one_div_mul_eq_div, one_le_div hrcut_pos]; exact hfar
    have hle1 : (1 / r_cut) ^ β ≤ C := le_max_left _ _
    have hCnorm : 1 ≤ C * ‖x₀ - y‖ ^ β :=
      hpow_ge.trans (mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg (norm_nonneg _) _))
    calc |v x₀ - v y| ≤ M - m := hdiff
      _ ≤ (M - m) + F_norm := le_add_of_nonneg_right hF_nn
      _ = 1 * ((M - m) + F_norm) := (one_mul _).symm
      _ ≤ C * ‖x₀ - y‖ ^ β * ((M - m) + F_norm) :=
          mul_le_mul_of_nonneg_right hCnorm (add_nonneg hmM hF_nn)
  push Not at hfar
  by_cases heq_xy : x₀ = y
  · subst heq_xy; simp [sub_self, Real.zero_rpow hβ0.ne']
  have hdist_pos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq_xy)
  -- Dyadic section sequence `S_k = S_u(x₀, c_s * (1/2)^k)`.
  let ℓ₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)
  let hseq : ℕ → ℝ := fun k ↦ c_s * (1 / 2 : ℝ) ^ k
  have hh_pos : ∀ k, 0 < hseq k := fun k ↦ mul_pos hcs_pos (pow_pos (by norm_num) k)
  let Sseq : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    TauCeti.convexSection S u x₀ ℓ₀ (hseq k)
  have hSseq_open : ∀ k, IsOpen (Sseq k) := fun k ↦
    TauCeti.isOpen_convexSection hSo hu_cd2.continuousOn ℓ₀.continuous_of_finiteDimensional
  have hSseq_ne : ∀ k, (Sseq k).Nonempty := fun k ↦
    ⟨x₀, TauCeti.mem_convexSection_iff.mpr ⟨hx₀, by simp [ℓ₀, hh_pos k]⟩⟩
  have hSseq_cl : ∀ k, closure (Sseq k) ⊆ S := fun k ↦ by
    have hsub : Sseq k ⊆ TauCeti.convexSection S u x₀ ℓ₀ c_s := fun z hz ↦ by
      rw [TauCeti.mem_convexSection_iff] at hz ⊢
      have hle : hseq k ≤ c_s := mul_le_of_le_one_right hcs_pos.le
        (pow_le_one₀ (by norm_num) (by norm_num))
      exact ⟨hz.1, lt_of_lt_of_le hz.2 (by linarith only [hle])⟩
    exact (closure_mono hsub).trans (hbuf hx₀ hux₀ fun w hw ↦ by
      dsimp only [ℓ₀]; rw [innerₗ_apply_apply]
      exact supporting_gradient_le hSo hu_cd2 hu_conv hx₀ w hw)
  have hbdd_hi : ∀ k, BddAbove (v '' Sseq k) := fun k ↦
    ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact (hv_bd z (TauCeti.convexSection_subset hz)).2⟩
  have hbdd_lo : ∀ k, BddBelow (v '' Sseq k) := fun k ↦
    ⟨m, by rintro _ ⟨z, hz, rfl⟩; exact (hv_bd z (TauCeti.convexSection_subset hz)).1⟩
  let mseq : ℕ → ℝ := fun k ↦ sInf (v '' Sseq k)
  let Mseq : ℕ → ℝ := fun k ↦ sSup (v '' Sseq k)
  let a : ℕ → ℝ := fun k ↦ Mseq k - mseq k
  have ha0 : a 0 ≤ M - m := by
    have hM0 : Mseq 0 ≤ M := csSup_le ((hSseq_ne 0).image v)
      (by rintro _ ⟨z, hz, rfl⟩; exact (hv_bd z (TauCeti.convexSection_subset hz)).2)
    have hm0 : m ≤ mseq 0 := le_csInf ((hSseq_ne 0).image v)
      (by rintro _ ⟨z, hz, rfl⟩; exact (hv_bd z (TauCeti.convexSection_subset hz)).1)
    linarith only [hM0, hm0]
  -- One-step recurrence `a (k + 1) ≤ θ * a k + (C₁ * c_s ^ σ * F_norm) * ρ_f ^ k`.
  have hstep : ∀ k, a (k + 1) ≤ θ * a k + (C₁ * c_s ^ σ * F_norm) * ρ_f ^ k := by
    intro k
    obtain ⟨A, hdetA, hball₁', hball₂'⟩ :=
      hnorm hSo hSb hSc hu_cd2 hu_conv hdet hx₀ (hh_pos k) (hSseq_cl k)
    set T := mongeAmpereSectionMap x₀ (hseq k) A
    set S' := T ⁻¹' Sseq k
    obtain ⟨eT, heT⟩ := sectionMap_homeomorph x₀ (hh_pos k) A
    have heT' : ⇑eT = T := heT
    have hT_cont : Continuous T := heT' ▸ eT.continuous
    have hT_cd : ContDiff ℝ ∞ T := by
      have : T = fun z ↦ x₀ + Real.sqrt (hseq k) • A.symm z :=
        funext fun z ↦ mongeAmpereSectionMap_apply x₀ (hseq k) A z
      rw [this]; exact contDiff_const.add ((A.symm.contDiff.of_le le_top).const_smul _)
    have hS'_open : IsOpen S' := (hSseq_open k).preimage hT_cont
    have hS'_sub_pre : S' ⊆ T ⁻¹' S := preimage_mono TauCeti.convexSection_subset
    have hS'_cl_eq : closure S' = T ⁻¹' closure (Sseq k) := by
      change closure (T ⁻¹' Sseq k) = T ⁻¹' closure (Sseq k)
      rw [← heT']; exact (eT.preimage_closure (Sseq k)).symm
    have hS'_fr_eq : frontier S' = T ⁻¹' frontier (Sseq k) := by
      change frontier (T ⁻¹' Sseq k) = T ⁻¹' frontier (Sseq k)
      rw [← heT']; exact (eT.preimage_frontier (Sseq k)).symm
    have hS'_conv : Convex ℝ S' := by
      have heq := mongeAmpereSection_convexSection S u x₀ (hh_pos k) A 1
      rw [one_mul] at heq
      rw [show S' = T ⁻¹' Sseq k from rfl, ← heq]
      exact TauCeti.convex_convexSection
        (mongeAmpereSectionPotential_props hSo hx₀ (hh_pos k) A hu_cd2 hu_conv).2.2.2
    let u' := mongeAmpereSectionPotential u x₀ (hseq k) A
    let v' := mongeAmpereSectionSol v x₀ (hseq k) A 0
    let f' := mongeAmpereSectionRHS f x₀ (hseq k) A
    obtain ⟨hu'0, -, -, hu'_conv_pre⟩ :=
      mongeAmpereSectionPotential_props hSo hx₀ (hh_pos k) A hu_cd2 hu_conv
    have hu'_cd_inf : ContDiffOn ℝ ∞ u' (T ⁻¹' S) := by
      have hlin : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦
          Real.sqrt (hseq k) * ⟪∇ u x₀, A.symm z⟫_ℝ) :=
        contDiff_const.mul
          (((innerSL ℝ (∇ u x₀)).comp A.symm.toContinuousLinearMap).contDiff.of_le le_top)
      have heq : u' = fun z ↦ (hseq k)⁻¹ * (u (T z) - u x₀ -
          Real.sqrt (hseq k) * ⟪∇ u x₀, A.symm z⟫_ℝ) := by
        ext z
        simp only [u', T, mongeAmpereSectionPotential_apply, real_inner_smul_right]
      rw [heq]
      exact contDiffOn_const.mul
        (((hu_cd.comp hT_cd.contDiffOn (mapsTo_preimage _ _)).sub contDiffOn_const).sub
          hlin.contDiffOn)
    have hu'_cont : ContinuousOn u' (closure S') := by
      refine (hu'_cd_inf.continuousOn).mono ?_
      rw [hS'_cl_eq]; exact preimage_mono (hSseq_cl k)
    have hu'_conv : ConvexOn ℝ S' u' := hu'_conv_pre.subset hS'_sub_pre hS'_conv
    have hu'_nn : ∀ z ∈ S', 0 ≤ u' z := fun z hz ↦ by
      simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
      have hsup := supporting_gradient_le hSo hu_cd2 hu_conv hx₀ (T z)
        (TauCeti.convexSection_subset hz)
      have hsub : T z - x₀ = Real.sqrt (hseq k) • A.symm z := by
        simp only [T, mongeAmpereSectionMap_apply]; abel
      rw [hsub, real_inner_smul_right] at hsup
      exact mul_nonneg (inv_nonneg.mpr (hh_pos k).le) (by linarith only [hsup])
    have hu'_le1 : ∀ z ∈ S', u' z ≤ 1 := fun z hz ↦ by
      simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
      have hmem := (TauCeti.mem_convexSection_iff.mp hz).2
      have hsub : T z - x₀ = Real.sqrt (hseq k) • A.symm z := by
        simp only [T, mongeAmpereSectionMap_apply]; abel
      simp only [ℓ₀, innerₗ_apply_apply, hsub, real_inner_smul_right] at hmem
      have hmul := mul_le_mul_of_nonneg_left (by linarith only [hmem] :
          u (T z) - u x₀ - Real.sqrt (hseq k) * ⟪∇ u x₀, A.symm z⟫_ℝ ≤ hseq k)
        (inv_nonneg.mpr (hh_pos k).le)
      rwa [inv_mul_cancel₀ (hh_pos k).ne'] at hmul
    have hu'_fr : ∀ z ∈ frontier S', u' z = 1 := fun z hz ↦ by
      rw [hS'_fr_eq] at hz
      have hfr_eq := ((closure_and_frontier_convexSection hSo hSc hu_cd2 hu_conv hx₀
        (hh_pos k) (hSseq_cl k)).2 (T z)).mp hz
      simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
      have hsub : T z - x₀ = Real.sqrt (hseq k) • A.symm z := by
        simp only [T, mongeAmpereSectionMap_apply]; abel
      rw [hsub, real_inner_smul_right] at hfr_eq
      rw [show u (T z) - u x₀ - Real.sqrt (hseq k) * ⟪∇ u x₀, A.symm z⟫_ℝ = hseq k by
        linarith only [hfr_eq.2], inv_mul_cancel₀ (hh_pos k).ne']
    have hu'_det : ∀ z ∈ S', lam ≤ mongeAmpereDet u' z ∧ mongeAmpereDet u' z ≤ Lam := fun z hz ↦ by
      have hzS : T z ∈ S := TauCeti.convexSection_subset hz
      have hid := (mongeAmpere_sectionPotential_identities (u := u) (hh_pos k) hdetA
        (hu_cd2.contDiffAt (hSo.mem_nhds hzS))).2.1
      rw [hid]; exact hdet (T z) hzS
    have hv'_cd : ContDiffOn ℝ ∞ v' S' := by
      have heq : v' = fun z ↦ v (T z) - 0 := by
        ext z; exact mongeAmpereSectionSol_apply v x₀ (hseq k) A 0 z
      rw [heq]
      exact (hv_cd.comp hT_cd.contDiffOn ((mapsTo_preimage T S).mono_left hS'_sub_pre)).sub
        contDiffOn_const
    have hv'_bd : ∀ z ∈ S', mseq k ≤ v' z ∧ v' z ≤ Mseq k := fun z hz ↦ by
      simp only [v', mongeAmpereSectionSol_apply, sub_zero]
      exact ⟨csInf_le (hbdd_lo k) ⟨T z, hz, rfl⟩, le_csSup (hbdd_hi k) ⟨T z, hz, rfl⟩⟩
    have hv'_pde : ∀ z ∈ S', linearizedMongeAmpereDriftOp u' 0 v' z = f' z := fun z hz ↦ by
      have hzS : T z ∈ S := TauCeti.convexSection_subset hz
      have hdrift0 : mongeAmpereSectionDrift (0 : EuclideanSpace ℝ (Fin n) → _) x₀ (hseq k) A =
          0 := by
        ext w; simp [mongeAmpereSectionDrift_apply]
      have hres := linearizedMongeAmpereDriftOp_sectionRescale (u := u) (v := v) 0 x₀ (hh_pos k)
        hdetA 0 (hu_cd2.contDiffAt (hSo.mem_nhds hzS))
        ((hv_cd.of_le (by simp)).contDiffAt (hSo.mem_nhds hzS))
      rw [hdrift0, hf_eq (T z) hzS] at hres
      simpa only [u', v', f', mongeAmpereSectionRHS_apply] using hres
    have hf'_scale := (mongeAmpereSectionRHS_memLp_and_eLpNorm_lq x₀ (hh_pos k) hdetA
      (hSseq_open k).measurableSet hq1 hq_top (f := f)).2
    have hf_ne_k : eLpNorm f q (volume.restrict (Sseq k)) ≠ ⊤ :=
      ne_top_of_le_ne_top hf_ne
        (eLpNorm_mono_measure f (Measure.restrict_mono TauCeti.convexSection_subset le_rfl))
    have hf'_ne : eLpNorm f' q (volume.restrict S') ≠ ⊤ := by
      change eLpNorm (mongeAmpereSectionRHS f x₀ (hseq k) A) q (volume.restrict (T ⁻¹' Sseq k)) ≠ ⊤
      rw [hf'_scale]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_ne_k
    have hf'_toReal : (eLpNorm f' q (volume.restrict S')).toReal ≤
        c_s ^ σ * ρ_f ^ k * F_norm := by
      change (eLpNorm (mongeAmpereSectionRHS f x₀ (hseq k) A) q
        (volume.restrict (T ⁻¹' Sseq k))).toReal ≤ _
      rw [hf'_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hmono : (eLpNorm f q (volume.restrict (Sseq k))).toReal ≤ F_norm :=
        ENNReal.toReal_mono hf_ne
          (eLpNorm_mono_measure f (Measure.restrict_mono TauCeti.convexSection_subset le_rfl))
      have hpow : (hseq k) ^ σ = c_s ^ σ * ρ_f ^ k := by
        simp only [hseq, ρ_f]
        rw [Real.mul_rpow hcs_pos.le (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) k,
          ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) σ, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
      rw [show 1 - (n : ℝ) / (2 * q.toReal) = σ from rfl, hpow]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have hpair_diff : ∀ z₁ ∈ Sseq (k + 1), ∀ z₂ ∈ Sseq (k + 1),
        v z₁ - v z₂ ≤ θ * a k + (C₁ * c_s ^ σ * F_norm) * ρ_f ^ k := fun z₁ hz₁ z₂ hz₂ ↦ by
      have hmem_pre : ∀ z ∈ Sseq (k + 1), ∃ w ∈ S', T w = z ∧ u' w ≤ 1 / 2 := fun z hz ↦ by
        obtain ⟨w, hw⟩ : ∃ w, T w = z := ⟨eT.symm z, by rw [← heT', eT.apply_symm_apply]⟩
        have hlt_next := (TauCeti.mem_convexSection_iff.mp hz).2
        have hh_half : hseq (k + 1) = hseq k / 2 := by
          simp only [hseq, pow_succ]; ring
        have hzS : z ∈ S := TauCeti.convexSection_subset hz
        have hw_in : w ∈ S' := by
          change T w ∈ Sseq k
          rw [hw, TauCeti.mem_convexSection_iff]
          exact ⟨hzS, hlt_next.trans (by linarith only [hh_half, hh_pos k])⟩
        have hu'_half : u' w ≤ 1 / 2 := by
          simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
          have hsub : T w - x₀ = Real.sqrt (hseq k) • A.symm w := by
            simp only [T, mongeAmpereSectionMap_apply]; abel
          simp only [ℓ₀, innerₗ_apply_apply] at hlt_next
          rw [← hw, hsub, real_inner_smul_right] at hlt_next
          have h1 : u (T w) - u x₀ - Real.sqrt (hseq k) * ⟪∇ u x₀, A.symm w⟫_ℝ ≤ hseq k / 2 := by
            linarith only [hlt_next, hh_half]
          have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hh_pos k).le)
          have heq : (hseq k)⁻¹ * (hseq k / 2) = 1 / 2 := by
            field_simp [(hh_pos k).ne']
          linarith only [hmul, heq]
        exact ⟨w, hw_in, hw, hu'_half⟩
      obtain ⟨w₁, hw₁, hTw₁, hu'₁⟩ := hmem_pre z₁ hz₁
      obtain ⟨w₂, hw₂, hTw₂, hu'₂⟩ := hmem_pre z₂ hz₂
      have hdec := honestep hS'_open hS'_conv hball₁' hball₂' hu'_cont (hu'_cd_inf.mono hS'_sub_pre)
        hu'_conv hu'0 hu'_nn hu'_le1 hu'_fr hu'_det hv'_cd hv'_bd hv'_pde hf'_ne
        w₁ hw₁ hu'₁ w₂ hw₂ hu'₂
      have hv_eq : v' w₁ - v' w₂ = v z₁ - v z₂ := by
        simp only [v', mongeAmpereSectionSol_apply, sub_zero]
        change v (T w₁) - v (T w₂) = v z₁ - v z₂
        rw [hTw₁, hTw₂]
      have hle_abs : v z₁ - v z₂ ≤ |v' w₁ - v' w₂| := hv_eq ▸ le_abs_self _
      have hrhs : C₁ * (eLpNorm f' q (volume.restrict S')).toReal ≤
          (C₁ * c_s ^ σ * F_norm) * ρ_f ^ k := by
        have hm := mul_le_mul_of_nonneg_left hf'_toReal hC₁_pos.le
        linarith only [hm, (show C₁ * (c_s ^ σ * ρ_f ^ k * F_norm) =
          (C₁ * c_s ^ σ * F_norm) * ρ_f ^ k by ring)]
      linarith only [hle_abs, hdec, hrhs]
    have hM_le : Mseq (k + 1) ≤ mseq (k + 1) + (θ * a k + (C₁ * c_s ^ σ * F_norm) * ρ_f ^ k) := by
      refine csSup_le ((hSseq_ne (k + 1)).image v) ?_
      rintro _ ⟨z₁, hz₁, rfl⟩
      have hlow : ∀ r ∈ v '' Sseq (k + 1),
          v z₁ - (θ * a k + (C₁ * c_s ^ σ * F_norm) * ρ_f ^ k) ≤ r := by
        rintro _ ⟨z₂, hz₂, rfl⟩
        linarith only [hpair_diff z₁ hz₁ z₂ hz₂]
      have hinf := le_csInf ((hSseq_ne (k + 1)).image v) hlow
      linarith only [hinf]
    linarith only [hM_le]
  have hind := (dyadic_osc_induction hmM (by positivity : 0 ≤ C₁ * c_s ^ σ * F_norm) hθ0.le hθ1
    hρf_pos.le hρf_lt1 ha0 hstep).2.2.2.2
  -- Euclidean Lipschitz bound for `u - u x₀ - ⟪∇ u x₀, · - x₀⟫` on `closedBall x₀ δ_s`.
  have hcb_sub : closedBall x₀ (2 * δ_s) ⊆ S :=
    hbuf_euc hSo hSc hball₁ hball₂ hu_conv hu_cont hu_fr hMA_hi x₀ hx₀ hux₀
  have hgrad_bd : ‖∇ u x₀‖ ≤ 1 / δ_s := by
    by_cases hg0 : ∇ u x₀ = 0
    · rw [hg0, norm_zero]; positivity
    have hg_pos : 0 < ‖∇ u x₀‖ := norm_pos_iff.mpr hg0
    set z := x₀ + (δ_s / ‖∇ u x₀‖) • ∇ u x₀
    have hz_ball : z ∈ closedBall x₀ (2 * δ_s) := by
      rw [mem_closedBall, dist_eq_norm, show z - x₀ = (δ_s / ‖∇ u x₀‖) • ∇ u x₀ by simp [z],
        norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ δ_s hg_pos.ne']
      linarith only [hδs_pos]
    have hsup := supporting_gradient_le hSo hu_cd2 hu_conv hx₀ z (hcb_sub hz_ball)
    have hinner : ⟪∇ u x₀, z - x₀⟫_ℝ = δ_s * ‖∇ u x₀‖ := by
      rw [show z - x₀ = (δ_s / ‖∇ u x₀‖) • ∇ u x₀ by simp [z], real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    have hle1 : δ_s * ‖∇ u x₀‖ ≤ 1 := by
      linarith only [hsup, hinner, hu_le1 z (hcb_sub hz_ball), hu_nn x₀ hx₀]
    rw [le_div_iff₀' hδs_pos]; exact hle1
  have hy_cb : y ∈ closedBall x₀ δ_s := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hfar.le.trans (min_le_left _ _)
  have hlip_u : |u y - u x₀| ≤ (1 / δ_s) * ‖y - x₀‖ := by
    have h1 := convexOn_lipschitz_on_closedBall hu_conv hδs_pos hcb_sub
      (fun z hz ↦ ⟨hu_nn z (hcb_sub hz), hu_le1 z (hcb_sub hz)⟩) y hy_cb x₀
      (mem_closedBall_self hδs_pos.le)
    simpa only [sub_zero] using h1
  have hsec_dist : u y - u x₀ - ⟪∇ u x₀, y - x₀⟫_ℝ ≤ L_s * ‖x₀ - y‖ := by
    have hcs : |⟪∇ u x₀, y - x₀⟫_ℝ| ≤ ‖∇ u x₀‖ * ‖y - x₀‖ := abs_real_inner_le_norm _ _
    have hg : ‖∇ u x₀‖ * ‖y - x₀‖ ≤ (1 / δ_s) * ‖y - x₀‖ :=
      mul_le_mul_of_nonneg_right hgrad_bd (norm_nonneg _)
    have h1 : u y - u x₀ ≤ (1 / δ_s) * ‖y - x₀‖ := (le_abs_self _).trans hlip_u
    have h2 : -⟪∇ u x₀, y - x₀⟫_ℝ ≤ (1 / δ_s) * ‖y - x₀‖ := by
      have := (abs_le.mp hcs).1; linarith only [this, hg]
    have h3 : (1 / δ_s) * ‖y - x₀‖ + (1 / δ_s) * ‖y - x₀‖ = L_s * ‖x₀ - y‖ := by
      rw [norm_sub_rev]; simp only [L_s]; ring
    linarith only [h1, h2, h3]
  set d_y : ℝ := L_s * ‖x₀ - y‖
  have hdy_pos : 0 < d_y := mul_pos hLs_pos hdist_pos
  have hdy_lt : d_y < c_s := by
    have h1 : ‖x₀ - y‖ < c_s / (2 * L_s) := lt_of_lt_of_le hfar (min_le_right _ _)
    have h2 : L_s * ‖x₀ - y‖ < c_s / 2 := by
      have hm := mul_lt_mul_of_pos_left h1 hLs_pos
      have heq : L_s * (c_s / (2 * L_s)) = c_s / 2 := by field_simp [hLs_pos.ne']
      linarith only [hm, heq]
    linarith only [h2, hcs_pos]
  -- Pick `k : ℕ` with `c_s * (1 / 2) ^ (k + 1) ≤ d_y < c_s * (1 / 2) ^ k`.
  have hex_m : ∃ j : ℕ, c_s * (1 / 2 : ℝ) ^ j ≤ d_y := by
    obtain ⟨j, hj⟩ :=
      exists_pow_lt_of_lt_one (div_pos hdy_pos hcs_pos) (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨j, ((lt_div_iff₀' hcs_pos).mp hj).le⟩
  let m₀ := Nat.find hex_m
  have hm₀_le : c_s * (1 / 2 : ℝ) ^ m₀ ≤ d_y := Nat.find_spec hex_m
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0, pow_zero, mul_one] at hm₀_le
    linarith only [hm₀_le, hdy_lt]
  set k := m₀ - 1
  have hk_succ : k + 1 = m₀ := by omega
  have hdy_lt_hk : d_y < hseq k := by
    by_contra hle
    push Not at hle
    exact Nat.find_min hex_m (show k < m₀ by omega) hle
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ (2 * L_s / c_s) * ‖x₀ - y‖ := by
    have h1 : c_s * ((1 / 2 : ℝ) ^ k * (1 / 2)) ≤ d_y := by
      rwa [← pow_succ, hk_succ]
    have h2 : (1 / 2 : ℝ) ^ k ≤ 2 * d_y / c_s := by
      rw [le_div_iff₀' hcs_pos]; linarith only [h1]
    have h3 : 2 * d_y / c_s = (2 * L_s / c_s) * ‖x₀ - y‖ := by simp only [d_y]; ring
    linarith only [h2, h3]
  have hy_Sk : y ∈ Sseq k := by
    rw [TauCeti.mem_convexSection_iff]
    refine ⟨hyS, ?_⟩
    simp only [ℓ₀, innerₗ_apply_apply]; linarith only [hsec_dist, hdy_lt_hk]
  have hx₀_Sk : x₀ ∈ Sseq k :=
    TauCeti.mem_convexSection_iff.mpr ⟨hx₀, by simp [ℓ₀, hh_pos k]⟩
  have hv_osc : |v x₀ - v y| ≤ a k := by
    have h1 := csInf_le (hbdd_lo k) ⟨x₀, hx₀_Sk, rfl⟩
    have h2 := le_csSup (hbdd_hi k) ⟨x₀, hx₀_Sk, rfl⟩
    have h3 := csInf_le (hbdd_lo k) ⟨y, hy_Sk, rfl⟩
    have h4 := le_csSup (hbdd_hi k) ⟨y, hy_Sk, rfl⟩
    exact abs_le.mpr ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
  have hηk_le : η ^ k ≤ (2 * L_s / c_s) ^ β * ‖x₀ - y‖ ^ β := by
    calc η ^ k = ((1 / 2 : ℝ) ^ β) ^ k := by rw [hη_eq]
      _ = ((1 / 2 : ℝ) ^ k) ^ β := by
          rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ β) k, ← Real.rpow_mul (by norm_num),
            mul_comm β (k : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ ((2 * L_s / c_s) * ‖x₀ - y‖) ^ β :=
          Real.rpow_le_rpow (by positivity) hpow_le hβ0.le
      _ = (2 * L_s / c_s) ^ β * ‖x₀ - y‖ ^ β :=
          Real.mul_rpow (by positivity) (norm_nonneg _)
  have hD_le : (M - m) + (C₁ * c_s ^ σ * F_norm) / (η - θ) ≤ K_rhs * ((M - m) + F_norm) := by
    have h1 : (M - m) ≤ K_rhs * (M - m) := by
      have : 1 ≤ K_rhs := le_max_left _ _
      nlinarith only [this, hmM]
    have h2 : (C₁ * c_s ^ σ * F_norm) / (η - θ) ≤ K_rhs * F_norm := by
      have : C₁ * c_s ^ σ / (η - θ) ≤ K_rhs := le_max_right _ _
      have heq : (C₁ * c_s ^ σ * F_norm) / (η - θ) = (C₁ * c_s ^ σ / (η - θ)) * F_norm := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right this hF_nn
    linarith only [h1, h2]
  have hC_ge : (2 * L_s / c_s) ^ β * K_rhs ≤ C := le_max_right _ _
  calc |v x₀ - v y| ≤ a k := hv_osc
    _ ≤ η ^ k * ((M - m) + (C₁ * c_s ^ σ * F_norm) / (η - θ)) := hind k
    _ ≤ ((2 * L_s / c_s) ^ β * ‖x₀ - y‖ ^ β) * (K_rhs * ((M - m) + F_norm)) :=
        mul_le_mul hηk_le hD_le
          (add_nonneg hmM (div_nonneg (by positivity) (sub_pos.mpr hθ_lt).le)) (by positivity)
    _ = ((2 * L_s / c_s) ^ β * K_rhs) * ‖x₀ - y‖ ^ β * ((M - m) + F_norm) := by ring
    _ ≤ C * ‖x₀ - y‖ ^ β * ((M - m) + F_norm) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (norm_nonneg _) _))
          (add_nonneg hmM hF_nn)

end SmoothDecay

section MainTheorem

/-- **Interior `C^{0, β}` regularity for classical `C²` linearized Monge–Ampère solutions with
`L^q` (`q > n / 2`) right-hand side** on normalized sections `S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`,
`n ≥ 2`). Universal constants `β ∈ (0, 1)` and `C > 0` depend ONLY on `(n, r₁, r₂, lam, Lam, s, q)`.
-/
theorem linearizedMongeAmpere_interior_lq_holder {n : ℕ} (hn : 2 ≤ n)
    {r₁ r₂ lam Lam s : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam) (hs0 : 0 < s) (hs1 : s < 1)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ (β C : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))}
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u v f : EuclideanSpace ℝ (Fin n) → ℝ} {m M : ℝ},
        ContinuousOn u (closure S) → ContDiffOn ℝ 2 u S → ConvexOn ℝ S u →
        u 0 = 0 → (∀ x ∈ S, 0 ≤ u x) → (∀ x ∈ S, u x ≤ 1) →
        (∀ z ∈ frontier S, u z = 1) →
        (∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContDiffOn ℝ 2 v S →
        (∀ x ∈ S, m ≤ v x ∧ v x ≤ M) →
        (∀ x ∈ S, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        eLpNorm f q (volume.restrict S) ≠ ⊤ →
        ∀ x ∈ S, u x ≤ s → ∀ y ∈ S, u y ≤ s →
          |v x - v y| ≤ C * ‖x - y‖ ^ β *
            ((M - m) + (eLpNorm f q (volume.restrict S)).toReal) := by
  have hn1 : 1 ≤ n := by omega
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hq1 : 1 ≤ q := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) / 2) := by
      have h2 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [this]
      simpa using ENNReal.ofReal_le_ofReal h2
    exact h1.trans hq.le
  set t₁ : ℝ := (1 + s) / 2
  set t₂ : ℝ := (1 + t₁) / 2
  set s' : ℝ := (1 + s / t₁) / 2
  have ht₁0 : 0 < t₁ := by simp only [t₁]; linarith only [hs0]
  have hst₁ : s < t₁ := by simp only [t₁]; linarith only [hs1]
  have ht₁1 : t₁ < 1 := by simp only [t₁]; linarith only [hs1]
  have ht₂1 : t₂ < 1 := by simp only [t₂]; linarith only [ht₁1]
  have ht₁t₂ : t₁ < t₂ := by simp only [t₂]; linarith only [ht₁1]
  have hs_div_lt1 : s / t₁ < 1 := (div_lt_one ht₁0).mpr hst₁
  have hs'1 : s' < 1 := by simp only [s']; linarith only [hs_div_lt1]
  have hs_lt_s' : s / t₁ < s' := by simp only [s']; linarith only [hs_div_lt1]
  set r₁_eff : ℝ := t₁ * r₁ / 2
  have hr₁_eff : 0 < r₁_eff := by positivity
  have hr₁_eff_le : r₁_eff ≤ r₂ := by
    have h1 : t₁ * r₁ / 2 ≤ r₁ := by nlinarith only [ht₁1, hr₁]
    exact h1.trans hr₁r₂
  set lam_eff : ℝ := (t₁⁻¹) ^ n * (lam / 2)
  set Lam_eff : ℝ := (t₁⁻¹) ^ n * (Lam + lam / 2)
  have hlam_eff : 0 < lam_eff := by positivity
  have hlamLam_eff : lam_eff ≤ Lam_eff :=
    mul_le_mul_of_nonneg_left (by linarith only [hlam, hlamLam]) (by positivity)
  obtain ⟨β, C₀, hβ0, hβ1, hC₀_pos, hsmooth⟩ :=
    dyadic_holder_smooth hn hr₁_eff hr₁_eff_le hlam_eff hlamLam_eff hs'1 hq hq_top
  set C : ℝ := C₀ * max 1 ((t₁⁻¹) ^ (n - 1))
  have hC_pos : 0 < C := mul_pos hC₀_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨β, C, hβ0, hβ1, hC_pos, ?_⟩
  intro S hSo hSc hball₁ hball₂ u v f m M hu_cont hu_cd hu_conv hu0 hu_nn hu_le1 hu_fr hdet
    hv_cd hv_bd hf_eq hf_ne x hxS hux y hyS huy
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  set D₂ : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ S | u z < t₂}
  obtain ⟨hD₂o, hD₂b, hD₂c, hD₂cl, hD₂cl_u, hD₂fr_u⟩ :=
    sublevel_props hSo hSc hSb hu_cont hu_conv hu_fr ht₂1
  have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hball₁ (mem_ball_self hr₁)
  have h0D₂ : (0 : EuclideanSpace ℝ (Fin n)) ∈ D₂ := ⟨h0S, by linarith only [hu0, ht₁0, ht₁t₂]⟩
  -- `∇ u 0 = 0` since `0` is an interior minimum of `u`.
  have hfderiv_u0 : fderiv ℝ u 0 = 0 := by
    have hloc : IsLocalMin u 0 := Filter.eventually_of_mem (hSo.mem_nhds h0S) fun z hz ↦ by
      rw [hu0]; exact hu_nn z hz
    exact hloc.fderiv_eq_zero
  -- Smooth approximations `u_seq` and `v_seq` on a compact neighborhood `L` of `closure D₂`.
  obtain ⟨U, L, u_seq, -, hLc, hD₂U, hUL, hLS, hu_seq_cd, hu_seq_pd, hu_seq_0, hu_seq_1, -,
      hu_seq_det, hu_seq_cof⟩ :=
    exists_smooth_mongeAmpere_approx_on_compact hn1 hSo hD₂b.isCompact_closure hD₂cl
      hu_conv hu_cd hlam (fun z hz ↦ (hdet z hz).1)
  have hD₂cl_L : closure D₂ ⊆ L := hD₂U.trans hUL
  obtain ⟨v_seq, _L', -, -, hv_seq_cd, hv_seq_lim⟩ :=
    hv_cd.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hSo hLc hLS
  have hv_seq_0 : TendstoUniformlyOn v_seq v atTop L :=
    tendstoUniformlyOn_val_of_iteratedFDeriv (hv_seq_lim 0 (by simp))
  have hv_seq_2 : TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 (v_seq k))
      (iteratedFDeriv ℝ 2 v) atTop L := hv_seq_lim 2 le_rfl
  have hop_lim := tendstoUniformlyOn_linearizedOp hSo hLc hLS hu_cd hv_cd hu_seq_cof hv_seq_2
  -- Rescaled smooth potential `w_k(z) = t₁⁻¹ * (u_seq k z - u_seq k 0 - ⟪∇(u_seq k) 0, z⟫)`.
  let w_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k z ↦
    t₁⁻¹ * (u_seq k z - (u_seq k 0 + ⟪∇ (u_seq k) 0, z⟫_ℝ))
  have hw_lim : TendstoUniformlyOn w_seq (fun z ↦ t₁⁻¹ * u z) atTop L := by
    obtain ⟨R, hR_pos, hL_ball⟩ := hLc.isBounded.subset_ball_lt 0 0
    have hR1 : 0 < R + 1 := by linarith only [hR_pos]
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set δ : ℝ := ε * t₁ / (3 * (R + 1))
    have hδ_pos : 0 < δ := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu_seq_0 δ hδ_pos,
      Metric.tendstoUniformlyOn_iff.mp hu_seq_1 δ hδ_pos] with k hk0 hk1 z hz
    have h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L := hD₂cl_L (subset_closure h0D₂)
    have hd_z : |u z - u_seq k z| < δ := by simpa [Real.dist_eq] using hk0 z hz
    have hd_0 : |u 0 - u_seq k 0| < δ := by simpa [Real.dist_eq] using hk0 0 h0L
    have hg_0 : ‖∇ (u_seq k) 0‖ < δ := by
      have h1 : ‖fderiv ℝ u 0 - fderiv ℝ (u_seq k) 0‖ < δ := by
        simpa [dist_eq_norm] using hk1 0 h0L
      rw [hfderiv_u0, zero_sub, norm_neg] at h1
      simpa [gradient, LinearIsometryEquiv.norm_map] using h1
    have hznorm : ‖z‖ ≤ R := (mem_ball_zero_iff.mp (hL_ball hz)).le
    have hinner : |⟪∇ (u_seq k) 0, z⟫_ℝ| ≤ δ * R :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hg_0.le hznorm (norm_nonneg _) hδ_pos.le)
    have hrew : t₁⁻¹ * u z - w_seq k z =
        t₁⁻¹ * ((u z - u_seq k z) + (u_seq k 0 - u 0) + ⟪∇ (u_seq k) 0, z⟫_ℝ) := by
      simp only [w_seq, hu0]; ring
    rw [Real.dist_eq, hrew, abs_mul, abs_of_pos (inv_pos.mpr ht₁0)]
    have hsum : |(u z - u_seq k z) + (u_seq k 0 - u 0) + ⟪∇ (u_seq k) 0, z⟫_ℝ| <
        δ * (R + 2) := by
      have h0' : |u_seq k 0 - u 0| < δ := by rwa [abs_sub_comm]
      have htri : |(u z - u_seq k z) + (u_seq k 0 - u 0) + ⟪∇ (u_seq k) 0, z⟫_ℝ| ≤
          |u z - u_seq k z| + |u_seq k 0 - u 0| + |⟪∇ (u_seq k) 0, z⟫_ℝ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [htri, hd_z, h0', hinner]
    have hmul : t₁⁻¹ * (δ * (R + 2)) ≤ ε := by
      simp only [δ]
      have : (R + 2) / (3 * (R + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hR_pos]
      have heq : t₁⁻¹ * (ε * t₁ / (3 * (R + 1)) * (R + 2)) = ε * ((R + 2) / (3 * (R + 1))) := by
        field_simp [ht₁0.ne', hR1.ne']
      rw [heq]; exact mul_le_of_le_one_right hε.le this
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hsum (inv_pos.mpr ht₁0)) hmul
  -- Take `ε → 0⁺` via `le_of_forall_pos_le_add`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set V_ball : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) ^ (1 / q.toReal)).toReal
  have hV_nn : 0 ≤ V_ball := ENNReal.toReal_nonneg
  have hq_ne0 : q ≠ 0 := by intro h0; subst h0; simp at hq1
  have hvol_lt : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) ^ (1 / q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  set coeff : ℝ := 2 + C * ‖x - y‖ ^ β * (2 + V_ball)
  have hcoeff_pos : 0 < coeff := by
    have : 0 ≤ C * ‖x - y‖ ^ β * (2 + V_ball) :=
      mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
    linarith only [this]
  set δ_e : ℝ := ε / (2 * coeff)
  have hδe_pos : 0 < δ_e := by positivity
  set δ_w : ℝ := min ((t₂ / t₁ - 1) / 2) (min ((s' - s / t₁) / 2) (1 / 4))
  have hδw_pos : 0 < δ_w := by
    have h1 : 0 < t₂ / t₁ - 1 := sub_pos.mpr ((one_lt_div ht₁0).mpr ht₁t₂)
    exact lt_min (half_pos h1) (lt_min (half_pos (sub_pos.mpr hs_lt_s')) (by norm_num))
  have hcomb : ∀ᶠ k in atTop,
      (∀ z ∈ L, |t₁⁻¹ * u z - w_seq k z| < δ_w) ∧
      (∀ z ∈ L, |mongeAmpereDet u z - mongeAmpereDet (u_seq k) z| < lam / 2) ∧
      (∀ z ∈ L, |v z - v_seq k z| < δ_e) ∧
      (∀ z ∈ L, |linearizedMongeAmpereDriftOp u 0 v z -
          linearizedMongeAmpereDriftOp (u_seq k) 0 (v_seq k) z| < δ_e) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw_lim δ_w hδw_pos,
      Metric.tendstoUniformlyOn_iff.mp hu_seq_det (lam / 2) (half_pos hlam),
      Metric.tendstoUniformlyOn_iff.mp hv_seq_0 δ_e hδe_pos,
      Metric.tendstoUniformlyOn_iff.mp hop_lim δ_e hδe_pos] with k h1 h2 h3 h4
    exact ⟨fun z hz ↦ by simpa [Real.dist_eq] using h1 z hz,
      fun z hz ↦ by simpa [Real.dist_eq] using h2 z hz,
      fun z hz ↦ by simpa [Real.dist_eq] using h3 z hz,
      fun z hz ↦ by simpa [Real.dist_eq] using h4 z hz⟩
  obtain ⟨k, hwk, hdetk, hvk, hopk⟩ := hcomb.exists
  set w := w_seq k
  have hw_cd : ContDiff ℝ ∞ w := by
    have hlin : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦
        u_seq k 0 + ⟪∇ (u_seq k) 0, z⟫_ℝ) :=
      contDiff_const.add ((innerSL ℝ (∇ (u_seq k) 0)).contDiff.of_le le_top)
    exact contDiff_const.mul ((hu_seq_cd k).sub hlin)
  have hw_id : ∀ z, mongeAmpereHessian w z = t₁⁻¹ • mongeAmpereHessian (u_seq k) z ∧
      mongeAmpereDet w z = (t₁⁻¹) ^ n * mongeAmpereDet (u_seq k) z ∧
      linearizedMongeAmpereDriftOp w 0 (v_seq k) z =
        (t₁⁻¹) ^ (n - 1) * linearizedMongeAmpereDriftOp (u_seq k) 0 (v_seq k) z := fun z ↦ by
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ u_seq k p - (u_seq k 0 + ⟪∇ (u_seq k) 0, p⟫_ℝ)
    have hwg : w = t₁⁻¹ • g := funext fun p ↦ rfl
    rw [hwg]
    have hsm := mongeAmpere_const_smul_identities (u := g) (v := v_seq k) (c := t₁⁻¹) z
    have hsub := mongeAmpere_sub_affine_identities ((hu_seq_cd k).of_le (by simp))
      (u_seq k 0) (∇ (u_seq k) 0) z (v := v_seq k)
    exact ⟨hsm.1.trans (by rw [hsub.1]), hsm.2.1.trans (by rw [hsub.2.1]),
      hsm.2.2.2.trans (by rw [hsub.2.2.2])⟩
  have hw_conv_D₂ : ConvexOn ℝ D₂ w := by
    refine convexOn_of_mongeAmpereHessian_posDef hD₂o hD₂c
      (hw_cd.of_le (by simp)).contDiffOn fun z hz ↦ ?_
    rw [(hw_id z).1]
    have hpd := hu_seq_pd k z (hD₂cl_L (subset_closure hz))
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hpd ⊢
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hpd.1.eq]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr ht₁0) (hpd.2 hv)
  have hw0 : w 0 = 0 := by simp [w, w_seq]
  have hgrad_w0 : ∇ w 0 = 0 := by
    have hdu : HasFDerivAt (u_seq k) (fderiv ℝ (u_seq k) 0) 0 :=
      ((hu_seq_cd k).differentiable (by simp) 0).hasFDerivAt
    have hda : HasFDerivAt (fun z ↦ u_seq k 0 + ⟪∇ (u_seq k) 0, z⟫_ℝ)
        (innerSL ℝ (∇ (u_seq k) 0)) 0 :=
      (innerSL ℝ (∇ (u_seq k) 0)).hasFDerivAt.const_add _
    have hdiff : HasFDerivAt w (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
      convert (hdu.sub hda).const_mul t₁⁻¹ using 1
      ext z; simp [gradient, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
    rw [gradient, hdiff.fderiv, map_zero]
  have hw_nn_D₂ : ∀ z ∈ D₂, 0 ≤ w z := fun z hz ↦ by
    have hsup := supporting_gradient_le hD₂o (hw_cd.of_le (by simp)).contDiffOn hw_conv_D₂ h0D₂ z hz
    simp only [hw0, hgrad_w0, inner_zero_left, add_zero] at hsup
    exact hsup
  set S_k : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ D₂ | w z < 1}
  have hSk_sub_D₂ : S_k ⊆ D₂ := fun _ hz ↦ hz.1
  have hSk_sub_S : S_k ⊆ S := hSk_sub_D₂.trans fun _ hz ↦ hz.1
  have hSk_open : IsOpen S_k :=
    (hw_cd.continuous.continuousOn).isOpen_inter_preimage hD₂o isOpen_Iio
  have hSk_conv : Convex ℝ S_k := by
    intro a ha b hb c d hc hd hcd
    refine ⟨hD₂c ha.1 hb.1 hc hd hcd, ?_⟩
    have hcv := hw_conv_D₂.2 ha.1 hb.1 hc hd hcd
    simp only [smul_eq_mul] at hcv
    rcases eq_or_lt_of_le hc with rfl | hc'
    · have hd1 : d = 1 := by linarith only [hcd]
      subst hd1
      rw [zero_mul, zero_add, one_mul] at hcv
      linarith only [hcv, hb.2]
    · have h1 : c * w a < c * 1 := mul_lt_mul_of_pos_left ha.2 hc'
      have h2 : d * w b ≤ d * 1 := mul_le_mul_of_nonneg_left hb.2.le hd
      linarith only [hcv, h1, h2, hcd]
  have hSk_cl_le : ∀ z ∈ closure S_k, w z ≤ 1 := fun z hz ↦ by
    have hmem : closure S_k ⊆ w ⁻¹' Iic 1 :=
      closure_minimal (fun p hp ↦ hp.2.le) (isClosed_Iic.preimage hw_cd.continuous)
    exact hmem hz
  have hSk_cl_sub_D₂ : closure S_k ⊆ D₂ := fun z hz ↦ by
    have hz_clD₂ : z ∈ closure D₂ := closure_mono hSk_sub_D₂ hz
    by_contra hnotD₂
    have hz_fr : z ∈ frontier D₂ := hD₂o.frontier_eq.symm ▸ ⟨hz_clD₂, hnotD₂⟩
    have huz : u z = t₂ := hD₂fr_u z hz_fr
    have h1 := (abs_lt.mp (hwk z (hD₂cl_L hz_clD₂))).2
    have h2 : δ_w ≤ (t₂ / t₁ - 1) / 2 := min_le_left _ _
    have h3 : t₁⁻¹ * u z = t₂ / t₁ := by rw [huz, inv_mul_eq_div]
    linarith only [h1, h2, h3, hSk_cl_le z hz, (one_lt_div ht₁0).mpr ht₁t₂]
  have hSk_fr : ∀ z ∈ frontier S_k, w z = 1 := fun z hz ↦ by
    have hz_D₂ : z ∈ D₂ := hSk_cl_sub_D₂ hz.1
    have hz_not : z ∉ S_k := (hSk_open.frontier_eq.symm ▸ hz).2
    refine le_antisymm (hSk_cl_le z hz.1) ?_
    by_contra hlt; exact hz_not ⟨hz_D₂, not_le.mp hlt⟩
  have hSk_ball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁_eff ⊆ S_k := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    have hsc_pos : 0 < t₁ / 2 := half_pos ht₁0
    have hsc_lt1 : t₁ / 2 < 1 := by linarith only [ht₁1]
    set p : EuclideanSpace ℝ (Fin n) := (2 / t₁) • z
    have hp_ball : p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hz (show 0 < 2 / t₁ by positivity)
      have heq : (2 / t₁) * r₁_eff = r₁ := by simp only [r₁_eff]; field_simp [ht₁0.ne']
      linarith only [hmul, heq]
    have hpS : p ∈ S := hball₁ hp_ball
    have hz_comb : z = (1 - t₁ / 2) • (0 : EuclideanSpace ℝ (Fin n)) + (t₁ / 2) • p := by
      simp only [p, smul_zero, zero_add, smul_smul]
      have : (t₁ / 2) * (2 / t₁) = 1 := by field_simp [ht₁0.ne']
      rw [this, one_smul]
    have h1m_nn : 0 ≤ 1 - t₁ / 2 := by linarith only [hsc_lt1]
    have hzS : z ∈ S := hz_comb ▸ hSc h0S hpS h1m_nn hsc_pos.le (by ring)
    have huz_le : u z ≤ t₁ / 2 := by
      have hcv := hu_conv.2 h0S hpS h1m_nn hsc_pos.le (by ring)
      rw [← hz_comb, hu0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hcv
      have := mul_le_mul_of_nonneg_left (hu_le1 p hpS) hsc_pos.le
      linarith only [hcv, this]
    have hzD₂ : z ∈ D₂ := ⟨hzS, by linarith only [huz_le, ht₁0, ht₁t₂]⟩
    refine ⟨hzD₂, ?_⟩
    have h1 := (abs_lt.mp (hwk z (hD₂cl_L (subset_closure hzD₂)))).1
    have h2 : δ_w ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : t₁⁻¹ * u z ≤ 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_left huz_le (inv_nonneg.mpr ht₁0.le)
      have heq : t₁⁻¹ * (t₁ / 2) = 1 / 2 := by field_simp [ht₁0.ne']
      linarith only [hm, heq]
    linarith only [h1, h2, h3]
  have hSk_ball₂ : S_k ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := hSk_sub_S.trans hball₂
  have hw_det : ∀ z ∈ S_k, lam_eff ≤ mongeAmpereDet w z ∧ mongeAmpereDet w z ≤ Lam_eff := by
    intro z hz
    rw [(hw_id z).2.1]
    have hzL : z ∈ L := hD₂cl_L (subset_closure hz.1)
    have hdu := hdet z hz.1.1
    have hnear := abs_lt.mp (hdetk z hzL)
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hdu.1, hnear.2]) (by positivity),
      mul_le_mul_of_nonneg_left (by linarith only [hdu.2, hnear.1]) (by positivity)⟩
  have hsub_s' : ∀ z ∈ S, u z ≤ s → z ∈ S_k ∧ w z ≤ s' := fun z hzS huz ↦ by
    have hzD₂ : z ∈ D₂ := ⟨hzS, by linarith only [huz, hst₁, ht₁t₂]⟩
    have h1 := (abs_lt.mp (hwk z (hD₂cl_L (subset_closure hzD₂)))).1
    have h2 : δ_w ≤ (s' - s / t₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : t₁⁻¹ * u z ≤ s / t₁ := by
      rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right huz ht₁0.le
    have hw_lt : w z < s' := by linarith only [h1, h2, h3, hs_lt_s']
    exact ⟨⟨hzD₂, hw_lt.trans hs'1⟩, hw_lt.le⟩
  obtain ⟨hxSk, hwx_le⟩ := hsub_s' x hxS hux
  obtain ⟨hySk, hwy_le⟩ := hsub_s' y hyS huy
  -- Bound `eLpNorm g_k q (volume.restrict S_k)` via `eLpNorm_add_le`.
  let g_k : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ linearizedMongeAmpereDriftOp w 0 (v_seq k) z
  let r_k : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ linearizedMongeAmpereDriftOp (u_seq k) 0 (v_seq k) z - f z
  have hgk_eq : ∀ z ∈ S_k, g_k z = (t₁⁻¹) ^ (n - 1) * (f z + r_k z) := fun z _ ↦ by
    simp only [g_k, r_k, (hw_id z).2.2]; ring
  have hrk_bd : ∀ z ∈ S_k, ‖r_k z‖ ≤ δ_e := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_sub_comm]
    have h1 := hopk z (hD₂cl_L (subset_closure hz.1))
    rw [hf_eq z hz.1.1] at h1
    exact h1.le
  have hf_aem : AEStronglyMeasurable f (volume.restrict S_k) :=
    ((continuousOn_linearizedOp hSo hu_cd hv_cd).congr fun z hz ↦
      (hf_eq z hz).symm).mono hSk_sub_S |>.aestronglyMeasurable hSk_open.measurableSet
  have hrk_aem : AEStronglyMeasurable r_k (volume.restrict S_k) := by
    have h1 : AEStronglyMeasurable
        (fun x ↦ linearizedMongeAmpereDriftOp (u_seq k) 0 (v_seq k) x) (volume.restrict S_k) :=
      ((contDiffOn_linearizedOp_smooth isOpen_univ (hu_seq_cd k).contDiffOn
        (hv_seq_cd k).1.contDiffOn).continuousOn.mono (subset_univ _)).aestronglyMeasurable
        hSk_open.measurableSet
    exact h1.sub hf_aem
  have hrk_lp : eLpNorm r_k q (volume.restrict S_k) ≤
      ENNReal.ofReal δ_e * volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) ^ (1 / q.toReal) := by
    have hae : ∀ᵐ z ∂volume.restrict S_k, ‖r_k z‖ ≤ δ_e := by
      filter_upwards [ae_restrict_mem hSk_open.measurableSet] with z hz
      exact hrk_bd z hz
    have h1 := eLpNorm_le_of_ae_bound (p := q) hrk_aem hae
    rw [Measure.restrict_apply_univ, mul_comm, ← one_div] at h1
    refine h1.trans ?_
    gcongr
  have hgk_lp : eLpNorm g_k q (volume.restrict S_k) ≤
      ENNReal.ofReal ((t₁⁻¹) ^ (n - 1)) *
        (eLpNorm f q (volume.restrict S) +
          ENNReal.ofReal δ_e *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) ^ (1 / q.toReal)) := by
    have hfg : eLpNorm g_k q (volume.restrict S_k) =
        eLpNorm (((t₁⁻¹) ^ (n - 1)) • (f + r_k)) q (volume.restrict S_k) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hSk_open.measurableSet] with z hz
      exact hgk_eq z hz
    rw [hfg, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity : 0 ≤ (t₁⁻¹) ^ (n - 1))]
    have hadd : eLpNorm (f + r_k) q (volume.restrict S_k) ≤
        eLpNorm f q (volume.restrict S_k) + eLpNorm r_k q (volume.restrict S_k) :=
      eLpNorm_add_le hq1
    gcongr
    refine hadd.trans (add_le_add ?_ hrk_lp)
    exact eLpNorm_mono_measure f (Measure.restrict_mono hSk_sub_S le_rfl)
  have hgk_ne : eLpNorm g_k q (volume.restrict S_k) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hf_ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt⟩))
      hgk_lp
  have hgk_real : (eLpNorm g_k q (volume.restrict S_k)).toReal ≤
      (t₁⁻¹) ^ (n - 1) * ((eLpNorm f q (volume.restrict S)).toReal + δ_e * V_ball) := by
    have htop : ENNReal.ofReal ((t₁⁻¹) ^ (n - 1)) *
        (eLpNorm f q (volume.restrict S) +
          ENNReal.ofReal δ_e *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) ^ (1 / q.toReal)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hf_ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt⟩)
    have h1 := ENNReal.toReal_mono htop hgk_lp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add hf_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hδe_pos.le] at h1
  -- Apply `dyadic_holder_smooth` to `(w, v_seq k)` on `S_k`.
  have hvk_bd : ∀ z ∈ S_k, m - δ_e ≤ v_seq k z ∧ v_seq k z ≤ M + δ_e := fun z hz ↦ by
    have hvz := hv_bd z (hSk_sub_S hz)
    have hd := abs_lt.mp (hvk z (hD₂cl_L (subset_closure hz.1)))
    exact ⟨by linarith only [hvz.1, hd.2], by linarith only [hvz.2, hd.1]⟩
  have hdec := hsmooth hSk_open hSk_conv hSk_ball₁ hSk_ball₂ hw_cd.continuous.continuousOn
    hw_cd.contDiffOn (hw_conv_D₂.subset hSk_sub_D₂ hSk_conv)
    (fun z hz ↦ hw_nn_D₂ z hz.1) (fun z hz ↦ hz.2.le) hSk_fr hw_det
    (hv_seq_cd k).1.contDiffOn hvk_bd (fun _ _ ↦ rfl) hgk_ne x hxSk hwx_le y hySk hwy_le
  have hfactor : C₀ * ‖x - y‖ ^ β *
      (((M + δ_e) - (m - δ_e)) + (eLpNorm g_k q (volume.restrict S_k)).toReal) ≤
      C * ‖x - y‖ ^ β *
        (((M - m) + (eLpNorm f q (volume.restrict S)).toReal) + δ_e * (2 + V_ball)) := by
    set K_m := max 1 ((t₁⁻¹) ^ (n - 1))
    have hK_ge1 : 1 ≤ K_m := le_max_left _ _
    have hK_ge_t : (t₁⁻¹) ^ (n - 1) ≤ K_m := le_max_right _ _
    have hmM : 0 ≤ M - m := by linarith only [(hv_bd 0 h0S).1, (hv_bd 0 h0S).2]
    have h2 : ((M + δ_e) - (m - δ_e)) + (eLpNorm g_k q (volume.restrict S_k)).toReal ≤
        K_m * (((M - m) + (eLpNorm f q (volume.restrict S)).toReal) + δ_e * (2 + V_ball)) := by
      have ha : (M + δ_e) - (m - δ_e) ≤ K_m * ((M - m) + 2 * δ_e) := by
        nlinarith only [hK_ge1, hmM, hδe_pos]
      have hb : (eLpNorm g_k q (volume.restrict S_k)).toReal ≤
          K_m * ((eLpNorm f q (volume.restrict S)).toReal + δ_e * V_ball) :=
        hgk_real.trans (mul_le_mul_of_nonneg_right hK_ge_t
          (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hδe_pos.le hV_nn)))
      linarith only [ha, hb]
    have hmul := mul_le_mul_of_nonneg_left h2
      (mul_nonneg hC₀_pos.le (Real.rpow_nonneg (norm_nonneg (x - y)) β))
    calc C₀ * ‖x - y‖ ^ β *
            (((M + δ_e) - (m - δ_e)) + (eLpNorm g_k q (volume.restrict S_k)).toReal)
        ≤ C₀ * ‖x - y‖ ^ β *
            (K_m * (((M - m) + (eLpNorm f q (volume.restrict S)).toReal) +
              δ_e * (2 + V_ball))) := hmul
      _ = C * ‖x - y‖ ^ β *
            (((M - m) + (eLpNorm f q (volume.restrict S)).toReal) + δ_e * (2 + V_ball)) := by
          simp only [C, K_m]; ring
  have hdx := hvk x (hD₂cl_L (subset_closure hxSk.1))
  have hdy := hvk y (hD₂cl_L (subset_closure hySk.1))
  have htri : |v x - v y| ≤ |v_seq k x - v_seq k y| + 2 * δ_e := by
    have hrew : v x - v y = (v_seq k x - v_seq k y) + ((v x - v_seq k x) - (v y - v_seq k y)) := by
      ring
    rw [hrew]
    calc |(v_seq k x - v_seq k y) + ((v x - v_seq k x) - (v y - v_seq k y))|
        ≤ |v_seq k x - v_seq k y| + |(v x - v_seq k x) - (v y - v_seq k y)| := abs_add_le _ _
      _ ≤ |v_seq k x - v_seq k y| + (|v x - v_seq k x| + |v y - v_seq k y|) :=
          add_le_add le_rfl (abs_sub _ _)
      _ ≤ |v_seq k x - v_seq k y| + 2 * δ_e := by linarith only [hdx, hdy]
  have herr : 2 * δ_e + C * ‖x - y‖ ^ β * (δ_e * (2 + V_ball)) = ε / 2 := by
    have heq : 2 * δ_e + C * ‖x - y‖ ^ β * (δ_e * (2 + V_ball)) = δ_e * coeff := by
      simp only [coeff]; ring
    rw [heq]; simp only [δ_e]; field_simp [hcoeff_pos.ne']
  have hexp : C * ‖x - y‖ ^ β *
      (((M - m) + (eLpNorm f q (volume.restrict S)).toReal) + δ_e * (2 + V_ball)) =
      C * ‖x - y‖ ^ β * ((M - m) + (eLpNorm f q (volume.restrict S)).toReal) +
      C * ‖x - y‖ ^ β * (δ_e * (2 + V_ball)) := by ring
  linarith only [htri, hdec, hfactor, hexp, herr, hε]

end MainTheorem

end TauCeti.PDE
