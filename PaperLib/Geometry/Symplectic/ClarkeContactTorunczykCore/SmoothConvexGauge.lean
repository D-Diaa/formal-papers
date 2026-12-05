module

public import PaperLib.Geometry.SymplecticFloer.ClarkeDualAction
public import Mathlib.Analysis.Convex.Gauge

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Smooth Strictly Convex Gauges and Legendre Duality

Smooth strictly convex bodies $K \subseteq \mathbb{R}^n \times \mathbb{R}^n$ with
$0 \in \mathrm{int}(K)$, their $C^\infty$-off-origin Minkowski gauges $j_K$, strongly convex
quadratic Hamiltonians $H(z) = \frac{1}{2} j_K(z)^2$, Legendre dual Hamiltonians
$H^*(w) = \frac{1}{2} h_K(w)^2$, globally Lipschitz inverse gradients
$\nabla H^* = (\nabla H)^{-1}$, and positive/negative witnesses, proved entirely under
standard Lean axioms.

## Main definitions

- `symplecticInnerCLM`, `symplecticGrad`: Riesz representation and phase-space gradient for
  `TauCeti.symplecticInner`.
- `SmoothConvexGauge`: compact convex body $K$ with $0 \in \mathrm{int}(K)$, $C^\infty$
  off-origin Minkowski gauge, and strongly convex quadratic Hamiltonian $H = \frac{1}{2} j_K^2$.
- `SmoothConvexGauge.j`, `SmoothConvexGauge.H`, `SmoothConvexGauge.gradH`,
  `SmoothConvexGauge.HStar`, `SmoothConvexGauge.gradHStar`: Minkowski gauge, primal/dual
  quadratic Hamiltonians, and primal/inverse gradient maps.

## Main results

- `SmoothConvexGauge.contDiff_one_H`, `SmoothConvexGauge.bijective_gradH`,
  `SmoothConvexGauge.hasFDerivAt_HStar`, `SmoothConvexGauge.norm_gradHStar_sub_le`,
  `SmoothConvexGauge.symplecticInner_le_H_add_HStar`,
  `SmoothConvexGauge.symplecticInner_eq_H_add_HStar_iff`: Legendre–Fenchel duality and regularity.
- `unitBallSmoothConvexGauge`: non-degenerate Euclidean unit-ball instantiation.

## References

- F. H. Clarke, *Periodic solutions to Hamiltonian inclusions*, J. Differential Equations 40
  (1981), 1–6.
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

/-! ### 1. Hilbert identification and `symplecticInner`-gradients on phase space -/

section HilbertGradient

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Phase (n : ℕ) := E n × E n

private abbrev PhaseEuc (n : ℕ) := EuclideanSpace ℝ (Fin (n + n))

private noncomputable def phaseEquiv (n : ℕ) : PhaseEuc n ≃L[ℝ] Phase n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ (WithLp.toLp 2 (fun i : Fin n ↦ w (Fin.castAdd n i)),
        WithLp.toLp 2 (fun i : Fin n ↦ w (Fin.natAdd n i)))
      invFun := fun z ↦ WithLp.toLp 2 fun k : Fin (n + n) ↦
        if h : k.1 < n then z.1 ⟨k.1, h⟩ else z.2 ⟨k.1 - n, by omega⟩
      map_add' := fun _ _ ↦ by ext i <;> rfl
      map_smul' := fun _ _ ↦ by ext i <;> rfl
      left_inv := fun w ↦ by
        ext k; dsimp only [WithLp.ofLp_toLp]; split_ifs with h
        · exact congrArg (fun j ↦ w j) (Fin.ext rfl)
        · exact congrArg (fun j ↦ w j) (Fin.ext (by dsimp; omega))
      right_inv := fun z ↦ by ext i <;> simp }

private lemma inner_phaseEquiv_symm {n : ℕ} (u v : Phase n) :
    ⟪(phaseEquiv n).symm u, (phaseEquiv n).symm v⟫_ℝ = TauCeti.symplecticInner u v := by
  simp only [TauCeti.symplecticInner_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · simp [phaseEquiv, i.isLt]
  · simp [phaseEquiv]

private lemma norm_sq_phaseEquiv_symm {n : ℕ} (u : Phase n) :
    ‖(phaseEquiv n).symm u‖ ^ 2 = TauCeti.symplecticInner u u := by
  rw [← real_inner_self_eq_norm_sq, inner_phaseEquiv_symm]

private lemma symplecticInner_sub_left {n : ℕ} (u v w : Phase n) :
    TauCeti.symplecticInner (u - v) w =
      TauCeti.symplecticInner u w - TauCeti.symplecticInner v w := by
  rw [sub_eq_add_neg, TauCeti.symplecticInner_add_left, TauCeti.symplecticInner_neg_left,
    sub_eq_add_neg]

private lemma symplecticInner_sub_right {n : ℕ} (u v w : Phase n) :
    TauCeti.symplecticInner u (v - w) =
      TauCeti.symplecticInner u v - TauCeti.symplecticInner u w := by
  rw [sub_eq_add_neg, TauCeti.symplecticInner_add_right, TauCeti.symplecticInner_neg_right,
    sub_eq_add_neg]

private lemma symplecticInner_parallelogram {n : ℕ} (u v : Phase n) :
    TauCeti.symplecticInner u u + TauCeti.symplecticInner v v -
      2 * TauCeti.symplecticInner ((1 / 2 : ℝ) • (u + v)) ((1 / 2 : ℝ) • (u + v)) =
      (1 / 2 : ℝ) * TauCeti.symplecticInner (u - v) (u - v) := by
  simp only [← norm_sq_phaseEquiv_symm, map_smul, map_add, map_sub]
  have h1 := parallelogram_law_with_norm ℝ ((phaseEquiv n).symm u) ((phaseEquiv n).symm v)
  have h2 : ‖(1 / 2 : ℝ) • ((phaseEquiv n).symm u + (phaseEquiv n).symm v)‖ ^ 2 =
      (1 / 4 : ℝ) * ‖(phaseEquiv n).symm u + (phaseEquiv n).symm v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
  linarith

private lemma norm_le_norm_phaseEquiv_symm {n : ℕ} (u : Phase n) :
    ‖u‖ ≤ ‖(phaseEquiv n).symm u‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖(phaseEquiv n).symm u‖ ^ 2 := by
    rw [norm_sq_phaseEquiv_symm, TauCeti.symplecticInner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, Prod.norm_def]
    rcases le_total ‖u.1‖ ‖u.2‖ with h | h
    · rw [max_eq_right h]; linarith [sq_nonneg ‖u.1‖]
    · rw [max_eq_left h]; linarith [sq_nonneg ‖u.2‖]
  nlinarith [norm_nonneg u, norm_nonneg ((phaseEquiv n).symm u)]

private lemma norm_phaseEquiv_symm_le {n : ℕ} (u : Phase n) :
    ‖(phaseEquiv n).symm u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : ‖(phaseEquiv n).symm u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [norm_sq_phaseEquiv_symm, TauCeti.symplecticInner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [sq_le_sq' (by linarith [norm_nonneg u.1, norm_nonneg u]) (norm_fst_le u),
      sq_le_sq' (by linarith [norm_nonneg u.2, norm_nonneg u]) (norm_snd_le u)]
  nlinarith [norm_nonneg ((phaseEquiv n).symm u), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)]

private lemma abs_symplecticInner_le_norm_phaseEquiv_symm {n : ℕ} (u v : Phase n) :
    |TauCeti.symplecticInner u v| ≤ ‖(phaseEquiv n).symm u‖ * ‖(phaseEquiv n).symm v‖ := by
  rw [← inner_phaseEquiv_symm]; exact abs_real_inner_le_norm _ _

private lemma phaseEquiv_symm_eq_zero_iff {n : ℕ} {z : Phase n} :
    ‖(phaseEquiv n).symm z‖ = 0 ↔ z = 0 :=
  ⟨fun h ↦ (phaseEquiv n).symm.injective (by simpa using norm_eq_zero.mp h),
   fun h ↦ by simp [h]⟩

section GradPublic
variable {n : ℕ}

/-- The continuous linear functional `v ↦ TauCeti.symplecticInner u v` on phase space. -/
noncomputable def symplecticInnerCLM
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
  (innerSL ℝ u.1).comp (ContinuousLinearMap.fst ℝ _ _) +
    (innerSL ℝ u.2).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Definitional unfolding of `symplecticInnerCLM`. -/
theorem symplecticInnerCLM_def (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticInnerCLM u = (innerSL ℝ u.1).comp (ContinuousLinearMap.fst ℝ _ _) +
      (innerSL ℝ u.2).comp (ContinuousLinearMap.snd ℝ _ _) := by rfl

/-- Evaluation of `symplecticInnerCLM u` on `v`. -/
@[simp, grind =] theorem symplecticInnerCLM_apply
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    symplecticInnerCLM u v = TauCeti.symplecticInner u v := by
  simp [symplecticInnerCLM_def, TauCeti.symplecticInner_apply]

/-- Injectivity of `symplecticInnerCLM`. -/
theorem symplecticInnerCLM_injective : Injective (symplecticInnerCLM (n := n)) := by
  intro u₁ u₂ h
  have h1 := congrArg (fun L : Phase n →L[ℝ] ℝ ↦ L (u₁ - u₂)) h
  simp only [symplecticInnerCLM_apply] at h1
  have hsub : TauCeti.symplecticInner (u₁ - u₂) (u₁ - u₂) = 0 := by
    rw [symplecticInner_sub_left]; linarith
  exact sub_eq_zero.mp (phaseEquiv_symm_eq_zero_iff.mp
    (by nlinarith [norm_sq_phaseEquiv_symm (u₁ - u₂), norm_nonneg ((phaseEquiv n).symm (u₁ - u₂))]))

/-- The `symplecticInner`-gradient of a function `F` at `z`. -/
noncomputable def symplecticGrad
    (F : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  phaseEquiv n ((InnerProductSpace.toDual ℝ (PhaseEuc n)).symm
    ((fderiv ℝ F z).comp (phaseEquiv n).toContinuousLinearMap))

/-- If `F` is differentiable at `z`, its Fréchet derivative is
`symplecticInnerCLM (symplecticGrad F z)`. -/
theorem hasFDerivAt_symplecticGrad
    {F : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F z) :
    HasFDerivAt F (symplecticInnerCLM (symplecticGrad F z)) z := by
  refine hF.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [symplecticInnerCLM_apply, ← inner_phaseEquiv_symm]
  change fderiv ℝ F z v = ⟪(phaseEquiv n).symm (phaseEquiv n
    ((InnerProductSpace.toDual ℝ (PhaseEuc n)).symm
      ((fderiv ℝ F z).comp (phaseEquiv n).toContinuousLinearMap))), (phaseEquiv n).symm v⟫_ℝ
  rw [(phaseEquiv n).symm_apply_apply]
  change fderiv ℝ F z v = (InnerProductSpace.toDual ℝ (PhaseEuc n))
    ((InnerProductSpace.toDual ℝ (PhaseEuc n)).symm
      ((fderiv ℝ F z).comp (phaseEquiv n).toContinuousLinearMap)) ((phaseEquiv n).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply]; simp

/-- Uniqueness characterization of `symplecticGrad`. -/
theorem symplecticGrad_eq_of_hasFDerivAt
    {F : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ}
    {z g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hF : HasFDerivAt F (symplecticInnerCLM g) z) : symplecticGrad F z = g :=
  symplecticInnerCLM_injective <| (hasFDerivAt_symplecticGrad hF.differentiableAt).unique hF

end GradPublic

end HilbertGradient

/-! ### 2. Smooth strictly convex bodies, quadratic Hamiltonians, and Legendre duality -/

section SmoothConvexGaugeTheory

/-- A compact convex body $K \subseteq \mathbb{R}^n \times \mathbb{R}^n$ with
$0 \in \mathrm{int}(K)$ whose Minkowski gauge $j_K$ is $C^\infty$ away from $0$ and whose
quadratic Hamiltonian $H(z) = \frac{1}{2} j_K(z)^2$ is strongly convex in the Hilbert norm. -/
structure SmoothConvexGauge (n : ℕ) where
  /-- The underlying compact convex body $K \subseteq \mathbb{R}^n \times \mathbb{R}^n$. -/
  K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  /-- Compactness of $K$. -/
  isCompact_K : IsCompact K
  /-- Convexity of $K$. -/
  convex_K : Convex ℝ K
  /-- The origin lies in the interior of $K$. -/
  zero_mem_interior_K : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ interior K
  /-- Smoothness of the Minkowski gauge $j_K$ away from the origin. -/
  contDiffOn_gauge : ContDiffOn ℝ ∞ (gauge K) {z | z ≠ 0}
  /-- The strong convexity constant of $H(z) = \frac{1}{2} j_K(z)^2$. -/
  strongConvexConst : ℝ
  /-- Positivity of the strong convexity constant. -/
  strongConvexConst_pos : 0 < strongConvexConst
  /-- Midpoint strong convexity of $H(z) = \frac{1}{2} j_K(z)^2$ in the Hilbert norm. -/
  hamiltonian_strongly_convex : ∀ z₁ z₂,
    (1 / 2 : ℝ) * (gauge K z₁) ^ 2 + (1 / 2 : ℝ) * (gauge K z₂) ^ 2 -
      2 * ((1 / 2 : ℝ) * (gauge K ((1 / 2 : ℝ) • (z₁ + z₂))) ^ 2) ≥
      (strongConvexConst / 4) * TauCeti.symplecticInner (z₁ - z₂) (z₁ - z₂)

private lemma gauge_preimage_equiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) (S : Set W) (x : V) :
    gauge (e ⁻¹' S) x = gauge S (e x) := by
  simp only [gauge_def']; congr 1; ext t; simp [map_smul]

private lemma mem_closed_convex_iff_gauge_le_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : Set V} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (h0 : (0 : V) ∈ interior K) (z : V) : z ∈ K ↔ gauge K z ≤ 1 := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  refine ⟨gauge_le_one_of_mem, fun hz ↦ ?_⟩
  have hseq : ∀ k : ℕ, (1 - ((k : ℝ) + 2)⁻¹) • z ∈ K := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hinv : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith))
    refine setOfPred_gauge_lt_one_subset_self hconv (interior_subset h0) habs ?_
    change gauge K ((1 - ((k : ℝ) + 2)⁻¹) • z) < 1
    rw [gauge_smul_of_nonneg (by linarith), smul_eq_mul]
    nlinarith [gauge_nonneg (s := K) z, inv_pos.mpr hk]
  have ht1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact hclosed.mem_of_tendsto
    (by simpa [sub_zero, one_smul] using ht1.smul (tendsto_const_nhds (x := z)))
    (Eventually.of_forall hseq)

private lemma gauge_le_inv_mul_norm_of_closedBall_sub {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} {r : ℝ} (hr : 0 < r) (hsub : closedBall (0 : V) r ⊆ S) (z : V) :
    gauge S z ≤ r⁻¹ * ‖z‖ := by
  have h := gauge_mono (absorbent_nhds_zero (closedBall_mem_nhds (0 : V) hr)) hsub z
  rwa [gauge_closedBall hr.le, div_eq_inv_mul] at h

private lemma inv_mul_norm_le_gauge_of_sub_closedBall {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} {R : ℝ} (hR : 0 < R) (habs : Absorbent ℝ S)
    (hsub : ∀ x ∈ S, ‖x‖ ≤ R) (z : V) : R⁻¹ * ‖z‖ ≤ gauge S z := by
  have h := gauge_mono habs (fun x hx ↦ mem_closedBall_zero_iff.mpr (hsub x hx)) z
  rwa [gauge_closedBall hR.le, div_eq_inv_mul] at h

namespace SmoothConvexGauge

variable {n : ℕ} (G : SmoothConvexGauge n)
  (z z₁ z₂ w w₁ w₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- The Minkowski gauge $j_K(z) = \inf \{t > 0 \mid z \in t K\}$. -/
noncomputable def j : ℝ := gauge G.K z

theorem j_def : G.j = gauge G.K := by rfl

@[grind =] theorem j_apply : G.j z = gauge G.K z := by rfl

/-- The quadratic Hamiltonian $H(z) = \frac{1}{2} j_K(z)^2$. -/
noncomputable def H : ℝ := (1 / 2 : ℝ) * (G.j z) ^ 2

theorem H_def : G.H = fun x ↦ (1 / 2 : ℝ) * (G.j x) ^ 2 := by rfl

@[grind =] theorem H_apply : G.H z = (1 / 2 : ℝ) * (G.j z) ^ 2 := by rfl

/-- The `symplecticInner`-gradient of `G.H`. -/
noncomputable def gradH : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  symplecticGrad G.H z

theorem gradH_def : G.gradH = symplecticGrad G.H := by rfl

@[grind =] theorem gradH_apply : G.gradH z = symplecticGrad G.H z := by rfl

/-- The Legendre dual quadratic Hamiltonian $H^*(w) = \frac{1}{2} h_K(w)^2$. -/
noncomputable def HStar : ℝ := (1 / 2 : ℝ) * (TauCeti.symplecticSupportFun G.K w) ^ 2

theorem HStar_def :
    G.HStar = fun x ↦ (1 / 2 : ℝ) * (TauCeti.symplecticSupportFun G.K x) ^ 2 := by rfl

@[grind =] theorem HStar_apply :
    G.HStar w = (1 / 2 : ℝ) * (TauCeti.symplecticSupportFun G.K w) ^ 2 := by rfl

/-- The inverse of `G.gradH`, equal to the `symplecticInner`-gradient of `G.HStar`. -/
noncomputable def gradHStar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  Function.invFun G.gradH w

theorem gradHStar_def : G.gradHStar = Function.invFun G.gradH := by rfl

theorem zero_mem_K : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ G.K :=
  interior_subset G.zero_mem_interior_K

theorem nonempty_K : G.K.Nonempty := ⟨0, G.zero_mem_K⟩

theorem isBounded_K : Bornology.IsBounded G.K := G.isCompact_K.isBounded

theorem isClosed_K : IsClosed G.K := G.isCompact_K.isClosed

theorem absorbent_K : Absorbent ℝ G.K :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp G.zero_mem_interior_K)

theorem j_nonneg : 0 ≤ G.j z := by rw [j_apply]; exact gauge_nonneg z

@[simp] theorem j_zero : G.j 0 = 0 := by rw [j_apply, gauge_zero]

@[simp] theorem H_zero : G.H 0 = 0 := by rw [H_apply, j_zero]; norm_num

@[simp] theorem HStar_zero : G.HStar 0 = 0 := by
  have h0 : TauCeti.symplecticSupportFun G.K 0 = 0 := by
    simpa using TauCeti.symplecticSupportFun_smul_right G.nonempty_K G.isBounded_K
      (le_refl (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  rw [HStar_apply, h0]; norm_num

theorem j_smul {c : ℝ} (hc : 0 ≤ c) : G.j (c • z) = c * G.j z := by
  simpa [j_apply, smul_eq_mul] using gauge_smul_of_nonneg (s := G.K) hc z

theorem j_add_le : G.j (z₁ + z₂) ≤ G.j z₁ + G.j z₂ := by
  simp only [j_apply]; exact gauge_add_le G.convex_K G.absorbent_K z₁ z₂

theorem mem_K_iff : z ∈ G.K ↔ G.j z ≤ 1 :=
  mem_closed_convex_iff_gauge_le_one G.isClosed_K G.convex_K G.zero_mem_interior_K z

/-- Two-sided linear norm equivalence for the Minkowski gauge $j_K$. -/
theorem exists_norm_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        c₁ * ‖x‖ ≤ G.j x ∧ G.j x ≤ c₂ * ‖x‖ := by
  obtain ⟨r, hr, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp G.zero_mem_interior_K)
  obtain ⟨R, hR, hR_sub⟩ := G.isBounded_K.exists_pos_norm_le
  refine ⟨R⁻¹, max R⁻¹ (r / 2)⁻¹, inv_pos.mpr hR, le_max_left _ _, fun x ↦
    ⟨inv_mul_norm_le_gauge_of_sub_closedBall hR G.absorbent_K hR_sub x,
      (gauge_le_inv_mul_norm_of_closedBall_sub (half_pos hr)
        ((closedBall_subset_ball (half_lt_self hr)).trans hr_sub) x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))⟩⟩

theorem j_eq_zero_iff : G.j z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, j_zero]⟩
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := G.exists_norm_bounds; have h1 := (hbd z).1; rw [hz] at h1
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg z]) (norm_nonneg z))

theorem continuous_j : Continuous G.j := by
  obtain ⟨_, c₂, hc₁, hc₁₂, hbd⟩ := G.exists_norm_bounds
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c₂) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal c₂ (hc₁.le.trans hc₁₂), dist_eq_norm, abs_sub_le_iff]
  have h1 := G.j_add_le y (x - y); rw [add_sub_cancel] at h1
  have h2 := G.j_add_le x (y - x); rw [add_sub_cancel] at h2
  exact ⟨by linarith [(hbd (x - y)).2], by rw [norm_sub_rev]; linarith [(hbd (y - x)).2]⟩

theorem contDiffAt_j {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ G.j z := G.j_def ▸ G.contDiffOn_gauge.contDiffAt (isOpen_ne.mem_nhds hz)

theorem H_nonneg : 0 ≤ G.H z := by rw [H_apply]; positivity

theorem H_smul {c : ℝ} (hc : 0 ≤ c) : G.H (c • z) = c ^ 2 * G.H z := by
  rw [H_apply, H_apply, G.j_smul z hc]; ring

theorem contDiffOn_H : ContDiffOn ℝ ∞ G.H {x | x ≠ 0} := by
  rw [G.H_def, G.j_def]; exact contDiffOn_const.mul (G.contDiffOn_gauge.pow 2)

theorem contDiffAt_H {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ G.H z := G.contDiffOn_H.contDiffAt (isOpen_ne.mem_nhds hz)

theorem hasFDerivAt_H_zero :
    HasFDerivAt G.H (0 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) 0 := by
  obtain ⟨_, c₂, hc₁, hc₁₂, hbd⟩ := G.exists_norm_bounds; have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Phase n)
      (show 0 < ε / ((1 / 2 : ℝ) * c₂ ^ 2) by positivity)] with x hx
  rw [mem_ball_zero_iff, lt_div_iff₀' (by positivity)] at hx
  simp only [zero_add, H_apply, j_zero, zero_pow two_ne_zero, mul_zero, sub_zero, zero_apply,
    Real.norm_eq_abs]; rw [abs_of_nonneg (by positivity)]
  have hjx := sq_le_sq' (by linarith [G.j_nonneg x, mul_nonneg hc₂.le (norm_nonneg x)]) (hbd x).2
  nlinarith [norm_nonneg x]

theorem differentiable_H : Differentiable ℝ G.H := fun x ↦
  if hx : x = 0 then hx ▸ G.hasFDerivAt_H_zero.differentiableAt
  else (G.contDiffAt_H hx).differentiableAt (by simp)

theorem hasFDerivAt_H : HasFDerivAt G.H (symplecticInnerCLM (G.gradH z)) z :=
  G.gradH_apply z ▸ hasFDerivAt_symplecticGrad (G.differentiable_H z)

@[simp] theorem gradH_zero : G.gradH 0 = 0 := by
  rw [gradH_apply]; refine symplecticGrad_eq_of_hasFDerivAt ?_
  convert G.hasFDerivAt_H_zero using 1; exact ContinuousLinearMap.ext fun v ↦ by simp

theorem gradH_smul {c : ℝ} (hc : 0 ≤ c) : G.gradH (c • z) = c • G.gradH z := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_smul, zero_smul, G.gradH_zero]
  · have h1 := (G.hasFDerivAt_H (c • z)).comp z (c • ContinuousLinearMap.id ℝ (Phase n)).hasFDerivAt
    rw [show (G.H ∘ HSMul.hSMul c) = fun x ↦ c ^ 2 * G.H x from
      funext fun x ↦ G.H_smul x hc] at h1
    refine symplecticInnerCLM_injective (ContinuousLinearMap.ext fun v ↦ ?_)
    have hv := congrArg (fun L : Phase n →L[ℝ] ℝ ↦ L v)
      (h1.unique ((G.hasFDerivAt_H z).const_mul (c ^ 2)))
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      symplecticInnerCLM_apply, TauCeti.symplecticInner_smul_right,
      TauCeti.symplecticInner_smul_left, smul_eq_mul] at hv ⊢; nlinarith

/-- The quadratic Hamiltonian $H(z) = \frac{1}{2} j_K(z)^2$ is $C^1$ everywhere on phase space. -/
theorem contDiff_one_H : ContDiff ℝ 1 G.H := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨G.differentiable_H, continuous_iff_continuousAt.mpr fun x₀ ↦ ?_⟩
  by_cases hx₀ : x₀ ≠ 0
  · exact ((G.contDiffAt_H hx₀).fderiv_right (m := 0) (by simp)).continuousAt
  · push Not at hx₀; subst hx₀
    have hco : ContinuousOn (fun u : Phase n ↦ ‖fderiv ℝ G.H u‖) (Metric.sphere 0 1) :=
      fun u hu ↦ ((G.contDiffAt_H (norm_ne_zero_iff.mp (by
        rw [mem_sphere_zero_iff_norm] at hu; linarith))).fderiv_right (m := 0)
        (by simp)).continuousAt.continuousWithinAt.norm
    obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧
        ∀ u ∈ Metric.sphere (0 : Phase n) 1, ‖fderiv ℝ G.H u‖ ≤ M := by
      rcases (Metric.sphere (0 : Phase n) 1).eq_empty_or_nonempty with hemp | hne
      · exact ⟨0, le_rfl, fun _ hu ↦ False.elim (hemp.subset hu)⟩
      · obtain ⟨u₀, _, hmax⟩ := (isCompact_sphere (0 : Phase n) 1).exists_isMaxOn hne hco
        exact ⟨‖fderiv ℝ G.H u₀‖, norm_nonneg _, fun _ hu ↦ hmax hu⟩
    rw [ContinuousAt, G.hasFDerivAt_H_zero.fderiv, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : Phase n) (show 0 < ε / (M + 1) by positivity)]
      with x hx
    rw [mem_ball_zero_iff, lt_div_iff₀' (by positivity)] at hx; rw [dist_zero_right]
    by_cases hx0 : x = 0
    · simp [hx0, G.hasFDerivAt_H_zero.fderiv, hε]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Phase n) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
          inv_mul_cancel₀ hnx.ne']
      have hfd : fderiv ℝ G.H x = ‖x‖ • fderiv ℝ G.H (‖x‖⁻¹ • x) := by
        rw [(G.hasFDerivAt_H x).fderiv, (G.hasFDerivAt_H (‖x‖⁻¹ • x)).fderiv]
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [symplecticInnerCLM_apply, smul_apply, smul_eq_mul]
        rw [show G.gradH x = ‖x‖ • G.gradH (‖x‖⁻¹ • x) by
          rw [← G.gradH_smul _ hnx.le, smul_inv_smul₀ hnx.ne'], TauCeti.symplecticInner_smul_left]
      rw [hfd, norm_smul, Real.norm_of_nonneg hnx.le]; nlinarith [hM _ hunit]

/-- Euler's homogeneous function identity: $\langle \nabla H(z), z \rangle = j_K(z)^2$. -/
theorem symplecticInner_gradH_self :
    TauCeti.symplecticInner (G.gradH z) z = (G.j z) ^ 2 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ G.H (t • z))
      (TauCeti.symplecticInner (G.gradH z) z) (1 : ℝ) := by
    have h := (G.hasFDerivAt_H ((1 : ℝ) • z)).comp_hasDerivAt (1 : ℝ)
      (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const z)
    rw [one_smul] at h; exact h.congr_deriv (symplecticInnerCLM_apply _ _)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * G.H z) (2 * G.H z) (1 : ℝ) := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (G.H z)
  have hev : (fun t : ℝ ↦ G.H (t • z)) =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ ↦ t ^ 2 * G.H z) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using G.H_smul z ht.le
  rw [h1.unique (h2.congr_of_eventuallyEq hev), H_apply]; ring

private lemma convex_of_continuous_midpoint {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hmid : ∀ a b, 2 * ψ ((a + b) / 2) ≤ ψ a + ψ b) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≤ (1 - t) * ψ 0 + t * ψ 1 := by
  have hdy : ∀ (m k : ℕ), k ≤ 2 ^ m →
      ψ ((k : ℝ) / (2 ^ m : ℝ)) ≤
        (1 - (k : ℝ) / (2 ^ m : ℝ)) * ψ 0 + ((k : ℝ) / (2 ^ m : ℝ)) * ψ 1 := by
    intro m; induction m with
    | zero => intro k hk; interval_cases k <;> simp
    | succ m ih =>
      intro k hk; rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show ((j + j : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) = (j : ℝ) / (2 ^ m : ℝ) by
          push_cast; rw [pow_succ]; ring]; exact ih j (by omega)
      · rw [show ((2 * j + 1 : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) =
          ((j : ℝ) / (2 ^ m : ℝ) + ((j + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) / 2 by
          push_cast; rw [pow_succ]; ring]
        linarith [hmid ((j : ℝ) / (2 ^ m : ℝ)) (((j + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)),
          ih j (by omega), ih (j + 1) (by omega)]
  intro t ⟨ht0, ht1⟩
  let seq : ℕ → ℝ := fun m ↦ ((Nat.floor (t * (2 ^ m : ℝ)) : ℕ) : ℝ) / (2 ^ m : ℝ)
  have htend : Tendsto seq atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm ↦ ?_⟩; rw [Real.dist_eq]; have h2p : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hdiff : |seq m - t| < (2 ^ m : ℝ)⁻¹ := by
      have heq : seq m - t =
          ((Nat.floor (t * (2 ^ m : ℝ)) : ℝ) - t * (2 ^ m : ℝ)) / (2 ^ m : ℝ) := by
        dsimp [seq]; field_simp [h2p.ne']
      rw [heq, abs_div, abs_of_pos h2p, div_lt_iff₀ h2p, inv_mul_cancel₀ h2p.ne', abs_lt]
      exact ⟨by linarith [Nat.lt_floor_add_one (t * (2 ^ m : ℝ))],
        by linarith [Nat.floor_le (mul_nonneg ht0 h2p.le)]⟩
    have hm2 : (m : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    exact hdiff.trans (by
      rw [inv_lt_comm₀ h2p hε, ← one_div]; linarith [Nat.cast_le (α := ℝ).mpr hm])
  exact le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp htend)
    (((continuous_const.sub continuous_id).mul continuous_const |>.add
      (continuous_id.mul continuous_const)).continuousAt.tendsto.comp htend)
    (Eventually.of_forall fun m ↦ hdy m _ (Nat.floor_le_of_le (by
      simpa using mul_le_mul_of_nonneg_right ht1 (by positivity : (0 : ℝ) ≤ (2 ^ m : ℝ)))))

private lemma hasFDerivAt_symplecticInner_self {n : ℕ} (z : Phase n) :
    HasFDerivAt (fun x : Phase n ↦ TauCeti.symplecticInner x x)
      (symplecticInnerCLM ((2 : ℝ) • z)) z := by
  have hsq : HasFDerivAt (fun x : PhaseEuc n ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ ((phaseEquiv n).symm z)) ((phaseEquiv n).symm z) := by
    have hi := (hasFDerivAt_id ((phaseEquiv n).symm z)).inner ℝ
      (hasFDerivAt_id ((phaseEquiv n).symm z))
    rw [show (fun x : PhaseEuc n ↦ ⟪id x, id x⟫_ℝ) = fun x ↦ ‖x‖ ^ 2 from
      funext fun x ↦ real_inner_self_eq_norm_sq x] at hi
    exact hi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [real_inner_comm]; ring)
  rw [show (fun x : Phase n ↦ TauCeti.symplecticInner x x) =
      fun x ↦ ‖(phaseEquiv n).symm x‖ ^ 2 from funext fun x ↦ (norm_sq_phaseEquiv_symm x).symm]
  refine (hsq.comp z (phaseEquiv n).symm.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    ContinuousLinearEquiv.coe_coe, inner_phaseEquiv_symm, symplecticInnerCLM_apply,
    TauCeti.symplecticInner_smul_left, smul_eq_mul]

/-- First-order strong convexity of $H$:
$H(z_1) \ge H(z_2) + \langle \nabla H(z_2), z_1 - z_2 \rangle + \frac{c_0}{2}\|z_1 - z_2\|_2^2$. -/
theorem H_ge_add_symplecticInner_gradH_add_strong :
    G.H z₁ ≥ G.H z₂ + TauCeti.symplecticInner (G.gradH z₂) (z₁ - z₂) +
      (G.strongConvexConst / 2) * TauCeti.symplecticInner (z₁ - z₂) (z₁ - z₂) := by
  let φ : Phase n → ℝ := fun x ↦ G.H x - (G.strongConvexConst / 2) * TauCeti.symplecticInner x x
  let ψ : ℝ → ℝ := fun t ↦ φ (z₂ + t • (z₁ - z₂))
  have hφ_mid : ∀ u v : Phase n, 2 * φ ((1 / 2 : ℝ) • (u + v)) ≤ φ u + φ v := fun u v ↦ by
    have hsc := G.hamiltonian_strongly_convex u v
    have hpar' : (G.strongConvexConst / 2) * (TauCeti.symplecticInner u u +
        TauCeti.symplecticInner v v -
        2 * TauCeti.symplecticInner ((1 / 2 : ℝ) • (u + v)) ((1 / 2 : ℝ) • (u + v))) =
        (G.strongConvexConst / 4) * TauCeti.symplecticInner (u - v) (u - v) := by
      linear_combination (G.strongConvexConst / 2) * symplecticInner_parallelogram u v
    dsimp [φ]; rw [H_apply, H_apply, H_apply, j_apply, j_apply, j_apply]; linarith
  have hinner_cont : Continuous (fun x : Phase n ↦ TauCeti.symplecticInner x x) := by
    simp_rw [TauCeti.symplecticInner_apply]
    exact (continuous_fst.inner continuous_fst).add (continuous_snd.inner continuous_snd)
  have hψ_cont : Continuous ψ :=
    (G.contDiff_one_H.continuous.sub (continuous_const.mul hinner_cont)
    ).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hψ_conv := convex_of_continuous_midpoint hψ_cont fun a b ↦ by
    have hcomb : z₂ + ((a + b) / 2) • (z₁ - z₂) =
        (1 / 2 : ℝ) • ((z₂ + a • (z₁ - z₂)) + (z₂ + b • (z₁ - z₂))) := by
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul]; module
    dsimp [ψ]; rw [hcomb]; exact hφ_mid _ _
  have hψ_d0 : HasDerivAt ψ (TauCeti.symplecticInner (G.gradH z₂) (z₁ - z₂) -
      G.strongConvexConst * TauCeti.symplecticInner z₂ (z₁ - z₂)) 0 := by
    have hφ_fd : HasFDerivAt φ (symplecticInnerCLM (G.gradH z₂) -
        (G.strongConvexConst / 2) • symplecticInnerCLM ((2 : ℝ) • z₂))
        (z₂ + (0 : ℝ) • (z₁ - z₂)) := by
      rw [zero_smul, add_zero]
      exact (G.hasFDerivAt_H z₂).fun_sub
        ((hasFDerivAt_symplecticInner_self z₂).const_mul (G.strongConvexConst / 2))
    have hline : HasDerivAt (fun t : ℝ ↦ z₂ + t • (z₁ - z₂)) (z₁ - z₂) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) z₂).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (z₁ - z₂))
    refine (hφ_fd.comp_hasDerivAt (0 : ℝ) hline).congr_deriv ?_
    simp only [sub_apply, smul_apply, symplecticInnerCLM_apply,
      TauCeti.symplecticInner_smul_left, smul_eq_mul]; ring
  have hslope : Tendsto (fun t : ℝ ↦ (ψ t - ψ 0) / t) (𝓝[>] 0)
      (𝓝 (TauCeti.symplecticInner (G.gradH z₂) (z₁ - z₂) -
        G.strongConvexConst * TauCeti.symplecticInner z₂ (z₁ - z₂))) :=
    ((hasDerivAt_iff_tendsto_slope.mp hψ_d0).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)).congr fun t ↦ by
        rw [slope_def_field, sub_zero]
  have hlim : TauCeti.symplecticInner (G.gradH z₂) (z₁ - z₂) -
      G.strongConvexConst * TauCeti.symplecticInner z₂ (z₁ - z₂) ≤ ψ 1 - ψ 0 :=
    le_of_tendsto hslope <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      rw [div_le_iff₀ ht0]; linarith [hψ_conv t ⟨ht0.le, ht1.le⟩]
  have hexp : TauCeti.symplecticInner z₁ z₁ - TauCeti.symplecticInner z₂ z₂ -
      2 * TauCeti.symplecticInner z₂ (z₁ - z₂) = TauCeti.symplecticInner (z₁ - z₂) (z₁ - z₂) := by
    simp only [← norm_sq_phaseEquiv_symm, ← inner_phaseEquiv_symm, map_sub]
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]; ring
  have hexp' : (G.strongConvexConst / 2) * (TauCeti.symplecticInner z₁ z₁ -
      TauCeti.symplecticInner z₂ z₂ - 2 * TauCeti.symplecticInner z₂ (z₁ - z₂)) =
      (G.strongConvexConst / 2) * TauCeti.symplecticInner (z₁ - z₂) (z₁ - z₂) := by rw [hexp]
  simp only [ψ, one_smul, add_sub_cancel, zero_smul, add_zero, φ] at hlim; linarith

/-- Strong monotonicity of `G.gradH`. -/
theorem strong_mono_gradH :
    TauCeti.symplecticInner (G.gradH z₁ - G.gradH z₂) (z₁ - z₂) ≥
      G.strongConvexConst * TauCeti.symplecticInner (z₁ - z₂) (z₁ - z₂) := by
  have h1 := G.H_ge_add_symplecticInner_gradH_add_strong z₁ z₂
  have h2 := G.H_ge_add_symplecticInner_gradH_add_strong z₂ z₁
  rw [show TauCeti.symplecticInner (z₂ - z₁) (z₂ - z₁) = TauCeti.symplecticInner (z₁ - z₂) (z₁ - z₂)
    by rw [← neg_sub z₁ z₂, TauCeti.symplecticInner_neg_left, TauCeti.symplecticInner_neg_right,
      neg_neg]] at h2
  have hlin : TauCeti.symplecticInner (G.gradH z₁ - G.gradH z₂) (z₁ - z₂) =
      -(TauCeti.symplecticInner (G.gradH z₁) (z₂ - z₁) +
        TauCeti.symplecticInner (G.gradH z₂) (z₁ - z₂)) := by
    rw [symplecticInner_sub_left, ← neg_sub z₁ z₂, TauCeti.symplecticInner_neg_right]; ring
  nlinarith

/-- Polar support identity: $h_K(\nabla H(z)) = j_K(z)$. -/
theorem symplecticSupportFun_gradH : TauCeti.symplecticSupportFun G.K (G.gradH z) = G.j z := by
  by_cases hz : z = 0
  · subst hz; rw [gradH_zero, j_zero]
    exact le_antisymm ((TauCeti.symplecticSupportFun_le_iff G.nonempty_K G.isBounded_K).mpr
      fun _ _ ↦ by simp) (by simpa using
        TauCeti.symplecticInner_le_symplecticSupportFun G.isBounded_K G.zero_mem_K 0)
  · have hj_pos : 0 < G.j z :=
      lt_of_le_of_ne (G.j_nonneg z) (Ne.symm ((G.j_eq_zero_iff z).not.mpr hz))
    let x₀ : Phase n := (G.j z)⁻¹ • z
    have hjx₀ : G.j x₀ = 1 := by
      dsimp [x₀]; rw [G.j_smul _ (inv_nonneg.mpr hj_pos.le), inv_mul_cancel₀ hj_pos.ne']
    rw [show G.gradH z = G.j z • G.gradH x₀ by
      rw [← G.gradH_smul _ hj_pos.le]; dsimp [x₀]; rw [smul_inv_smul₀ hj_pos.ne'],
      TauCeti.symplecticSupportFun_smul_right G.nonempty_K G.isBounded_K hj_pos.le]
    suffices h1 : TauCeti.symplecticSupportFun G.K (G.gradH x₀) = 1 by rw [h1, mul_one]
    refine le_antisymm ((TauCeti.symplecticSupportFun_le_iff G.nonempty_K G.isBounded_K).mpr
        fun x hx ↦ ?_) ?_
    · have hHx : G.H x ≤ G.H x₀ := by
        rw [H_apply, H_apply, hjx₀]; nlinarith [(G.mem_K_iff x).mp hx, G.j_nonneg x]
      have hconv := G.H_ge_add_symplecticInner_gradH_add_strong x x₀
      rw [← norm_sq_phaseEquiv_symm, symplecticInner_sub_right,
        TauCeti.symplecticInner_comm (G.gradH x₀) x, G.symplecticInner_gradH_self x₀, hjx₀] at hconv
      nlinarith [G.strongConvexConst_pos, sq_nonneg ‖(phaseEquiv n).symm (x - x₀)‖]
    · have hle := TauCeti.symplecticInner_le_symplecticSupportFun G.isBounded_K
        ((G.mem_K_iff x₀).mpr hjx₀.le) (G.gradH x₀)
      rwa [TauCeti.symplecticInner_comm, G.symplecticInner_gradH_self x₀, hjx₀, one_pow] at hle

/-- Bijectivity of `G.gradH`. -/
theorem bijective_gradH : Bijective G.gradH := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · have hmono := G.strong_mono_gradH x y
    rw [h, sub_self, ← norm_sq_phaseEquiv_symm] at hmono
    simp only [TauCeti.symplecticInner_apply, Prod.fst_zero, Prod.snd_zero, inner_zero_left,
      add_zero] at hmono
    exact sub_eq_zero.mp (phaseEquiv_symm_eq_zero_iff.mp (by
      by_contra hne; linarith [mul_pos G.strongConvexConst_pos
        (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))]))
  · let F : Phase n → ℝ := fun x ↦ G.H x - TauCeti.symplecticInner x y
    obtain ⟨c₁, _, hc₁, _, hbd⟩ := G.exists_norm_bounds
    let R : ℝ := (4 * ‖y‖ + 1) / ((1 / 2 : ℝ) * c₁ ^ 2) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hF_cont : Continuous F := by
      simp only [F, TauCeti.symplecticInner_apply]
      exact G.contDiff_one_H.continuous.sub
        ((continuous_fst.inner continuous_const).add (continuous_snd.inner continuous_const))
    obtain ⟨z₀, _, hz₀_min⟩ := (isCompact_closedBall (0 : Phase n) R).exists_isMinOn
      ⟨0, mem_closedBall_self hR.le⟩ hF_cont.continuousOn
    have hloc : IsLocalMin F z₀ := Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ closedBall (0 : Phase n) R
      · exact hz₀_min hx
      · rw [mem_closedBall_zero_iff, not_le] at hx
        have hF0 : F z₀ ≤ 0 := by simpa [F] using hz₀_min (mem_closedBall_self hR.le)
        have h1 : (1 / 2 : ℝ) * c₁ ^ 2 * ‖x‖ ^ 2 ≤ G.H x := by
          rw [H_apply]
          nlinarith [sq_le_sq' (by linarith [G.j_nonneg x, mul_nonneg hc₁.le (norm_nonneg x)])
            (hbd x).1]
        have h2 : TauCeti.symplecticInner x y ≤ 2 * ‖x‖ * ‖y‖ := by
          have hmul := mul_le_mul (norm_phaseEquiv_symm_le x) (norm_phaseEquiv_symm_le y)
            (norm_nonneg _) (by positivity)
          linarith [(abs_le.mp (abs_symplecticInner_le_norm_phaseEquiv_symm x y)).2, hmul,
            show (Real.sqrt 2 * ‖x‖) * (Real.sqrt 2 * ‖y‖) = 2 * ‖x‖ * ‖y‖ by
              linear_combination ‖x‖ * ‖y‖ * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h3 : 4 * ‖y‖ + 1 < (1 / 2 : ℝ) * c₁ ^ 2 * ‖x‖ := by
          rw [← div_lt_iff₀' (by positivity)]; dsimp [R] at hx; linarith
        dsimp [F] at hF0 ⊢; nlinarith [norm_nonneg x, norm_nonneg y]
    have hw_fd : HasFDerivAt (fun x : Phase n ↦ TauCeti.symplecticInner x y)
        (symplecticInnerCLM y) z₀ := by
      rw [show (fun x : Phase n ↦ TauCeti.symplecticInner x y) = ⇑(symplecticInnerCLM y) from
        funext fun x ↦ by rw [symplecticInnerCLM_apply, TauCeti.symplecticInner_comm]]
      exact (symplecticInnerCLM y).hasFDerivAt
    exact ⟨z₀, symplecticInnerCLM_injective (sub_eq_zero.mp
      (((G.hasFDerivAt_H z₀).sub hw_fd).fderiv ▸ hloc.fderiv_eq_zero))⟩

@[simp] theorem gradH_gradHStar : G.gradH (G.gradHStar w) = w :=
  Function.rightInverse_invFun G.bijective_gradH.surjective w

@[simp] theorem gradHStar_gradH : G.gradHStar (G.gradH z) = z :=
  Function.leftInverse_invFun G.bijective_gradH.injective z

theorem gradHStar_smul {c : ℝ} (hc : 0 ≤ c) : G.gradHStar (c • w) = c • G.gradHStar w :=
  G.bijective_gradH.injective (by rw [G.gradH_gradHStar, G.gradH_smul _ hc, G.gradH_gradHStar])

private lemma norm_phaseEquiv_symm_gradHStar_sub_le :
    ‖(phaseEquiv n).symm (G.gradHStar w₁ - G.gradHStar w₂)‖ ≤
      G.strongConvexConst⁻¹ * ‖(phaseEquiv n).symm (w₁ - w₂)‖ := by
  have hmono := G.strong_mono_gradH (G.gradHStar w₁) (G.gradHStar w₂)
  rw [G.gradH_gradHStar, G.gradH_gradHStar, ← norm_sq_phaseEquiv_symm] at hmono
  have hcs := (abs_le.mp (abs_symplecticInner_le_norm_phaseEquiv_symm
    (w₁ - w₂) (G.gradHStar w₁ - G.gradHStar w₂))).2
  by_cases h0 : ‖(phaseEquiv n).symm (G.gradHStar w₁ - G.gradHStar w₂)‖ = 0
  · rw [h0]; exact mul_nonneg (inv_nonneg.mpr G.strongConvexConst_pos.le) (norm_nonneg _)
  · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [inv_mul_eq_div, le_div_iff₀' G.strongConvexConst_pos]; nlinarith

/-- Global Lipschitz bound for `G.gradHStar`. -/
theorem norm_gradHStar_sub_le :
    ‖G.gradHStar w₁ - G.gradHStar w₂‖ ≤ (Real.sqrt 2 / G.strongConvexConst) * ‖w₁ - w₂‖ := by
  calc ‖G.gradHStar w₁ - G.gradHStar w₂‖
      ≤ ‖(phaseEquiv n).symm (G.gradHStar w₁ - G.gradHStar w₂)‖ := norm_le_norm_phaseEquiv_symm _
    _ ≤ G.strongConvexConst⁻¹ * ‖(phaseEquiv n).symm (w₁ - w₂)‖ :=
        G.norm_phaseEquiv_symm_gradHStar_sub_le w₁ w₂
    _ ≤ G.strongConvexConst⁻¹ * (Real.sqrt 2 * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left (norm_phaseEquiv_symm_le _)
          (inv_nonneg.mpr G.strongConvexConst_pos.le)
    _ = (Real.sqrt 2 / G.strongConvexConst) * ‖w₁ - w₂‖ := by ring

/-- Dual Euler identity: $\langle \nabla H^*(w), w \rangle = h_K(w)^2$. -/
theorem symplecticInner_gradHStar_self :
    TauCeti.symplecticInner (G.gradHStar w) w = (TauCeti.symplecticSupportFun G.K w) ^ 2 := by
  have hj : TauCeti.symplecticSupportFun G.K w = G.j (G.gradHStar w) := by
    rw [← G.symplecticSupportFun_gradH (G.gradHStar w), G.gradH_gradHStar]
  rw [hj, ← G.symplecticInner_gradH_self (G.gradHStar w), G.gradH_gradHStar,
    TauCeti.symplecticInner_comm]

theorem H_gradHStar : G.H (G.gradHStar w) = G.HStar w := by
  rw [H_apply, HStar_apply, ← G.symplecticSupportFun_gradH (G.gradHStar w), G.gradH_gradHStar]

private lemma fenchel_young_strong :
    TauCeti.symplecticInner z w +
      (G.strongConvexConst / 2) * ‖(phaseEquiv n).symm (z - G.gradHStar w)‖ ^ 2 ≤
      G.H z + G.HStar w := by
  have hconv := G.H_ge_add_symplecticInner_gradH_add_strong z (G.gradHStar w)
  rw [G.gradH_gradHStar, G.H_gradHStar, ← norm_sq_phaseEquiv_symm, symplecticInner_sub_right,
    TauCeti.symplecticInner_comm w z, TauCeti.symplecticInner_comm w (G.gradHStar w),
    G.symplecticInner_gradHStar_self] at hconv
  rw [HStar_apply] at hconv ⊢; linarith

/-- Fenchel–Young inequality: $\langle z, w \rangle \le H(z) + H^*(w)$. -/
theorem symplecticInner_le_H_add_HStar : TauCeti.symplecticInner z w ≤ G.H z + G.HStar w := by
  linarith [G.fenchel_young_strong z w,
    mul_nonneg (half_pos G.strongConvexConst_pos).le
      (sq_nonneg ‖(phaseEquiv n).symm (z - G.gradHStar w)‖)]

/-- Fenchel–Young equality at $z = \nabla H^*(w)$. -/
theorem symplecticInner_gradHStar_eq_H_add_HStar :
    TauCeti.symplecticInner (G.gradHStar w) w = G.H (G.gradHStar w) + G.HStar w := by
  rw [G.symplecticInner_gradHStar_self, G.H_gradHStar, HStar_apply]; ring

/-- Uniqueness of Fenchel–Young equality: $\langle z, w \rangle = H(z) + H^*(w) \iff
z = \nabla H^*(w)$. -/
theorem symplecticInner_eq_H_add_HStar_iff :
    TauCeti.symplecticInner z w = G.H z + G.HStar w ↔ z = G.gradHStar w := by
  refine ⟨fun heq ↦ sub_eq_zero.mp (phaseEquiv_symm_eq_zero_iff.mp (by
    by_contra hne
    linarith [G.fenchel_young_strong z w, mul_pos (half_pos G.strongConvexConst_pos)
      (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))])),
    fun hz ↦ hz ▸ G.symplecticInner_gradHStar_eq_H_add_HStar w⟩

/-- Legendre transform identity: $H^*(w) = \sup_z (\langle z, w \rangle - H(z))$. -/
theorem HStar_eq_sSup :
    G.HStar w = sSup {r : ℝ | ∃ x, r = TauCeti.symplecticInner x w - G.H x} :=
  le_antisymm
    (le_csSup ⟨G.HStar w, by rintro _ ⟨x, rfl⟩; linarith [G.symplecticInner_le_H_add_HStar x w]⟩
      ⟨G.gradHStar w, by linarith [G.symplecticInner_gradHStar_eq_H_add_HStar w]⟩)
    (csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ by linarith [G.symplecticInner_le_H_add_HStar x w])

/-- Differentiability of $H^*$ with `symplecticInner`-gradient `G.gradHStar`. -/
theorem hasFDerivAt_HStar : HasFDerivAt G.HStar (symplecticInnerCLM (G.gradHStar w)) w := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  let z₀ := G.gradHStar w; let C : ℝ := 2 / G.strongConvexConst
  have hC : 0 < C := div_pos zero_lt_two G.strongConvexConst_pos
  filter_upwards [Metric.ball_mem_nhds (0 : Phase n) (div_pos hε hC)] with h hh
  rw [mem_ball_zero_iff, lt_div_iff₀' hC] at hh; let z₁ := G.gradHStar (w + h)
  have hlow : 0 ≤ G.HStar (w + h) - G.HStar w - TauCeti.symplecticInner z₀ h := by
    have hfy := G.symplecticInner_le_H_add_HStar z₀ (w + h)
    rw [TauCeti.symplecticInner_add_right, G.symplecticInner_gradHStar_eq_H_add_HStar w] at hfy
    linarith
  have hup : G.HStar (w + h) - G.HStar w - TauCeti.symplecticInner z₀ h ≤
      TauCeti.symplecticInner (z₁ - z₀) h := by
    have hfy := G.symplecticInner_le_H_add_HStar z₁ w
    have heq := G.symplecticInner_gradHStar_eq_H_add_HStar (w + h)
    rw [TauCeti.symplecticInner_add_right] at heq; rw [symplecticInner_sub_left]; linarith
  have hL2 := G.norm_phaseEquiv_symm_gradHStar_sub_le (w + h) w; rw [add_sub_cancel_left] at hL2
  have hh_sq : ‖(phaseEquiv n).symm h‖ ^ 2 ≤ 2 * ‖h‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_phaseEquiv_symm_le h) 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hbound : TauCeti.symplecticInner (z₁ - z₀) h ≤ C * ‖h‖ ^ 2 := by
    calc TauCeti.symplecticInner (z₁ - z₀) h
        ≤ ‖(phaseEquiv n).symm (z₁ - z₀)‖ * ‖(phaseEquiv n).symm h‖ :=
            (abs_le.mp (abs_symplecticInner_le_norm_phaseEquiv_symm (z₁ - z₀) h)).2
      _ ≤ (G.strongConvexConst⁻¹ * ‖(phaseEquiv n).symm h‖) * ‖(phaseEquiv n).symm h‖ :=
            mul_le_mul_of_nonneg_right hL2 (norm_nonneg _)
      _ = G.strongConvexConst⁻¹ * ‖(phaseEquiv n).symm h‖ ^ 2 := by ring
      _ ≤ G.strongConvexConst⁻¹ * (2 * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hh_sq (inv_nonneg.mpr G.strongConvexConst_pos.le)
      _ = C * ‖h‖ ^ 2 := by dsimp [C]; ring
  rw [symplecticInnerCLM_apply, Real.norm_eq_abs, abs_of_nonneg hlow]; nlinarith [norm_nonneg h]

end SmoothConvexGauge

end SmoothConvexGaugeTheory

/-! ### 3. Positive and negative witnesses -/

section Witnesses

private lemma hilbertUnitBall_eq_preimage (n : ℕ) :
    {z : Phase n | TauCeti.symplecticInner z z ≤ 1} =
      (phaseEquiv n).symm ⁻¹' closedBall (0 : PhaseEuc n) 1 := by
  ext z; rw [mem_ofPred_eq, mem_preimage, mem_closedBall_zero_iff, ← norm_sq_phaseEquiv_symm]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg ((phaseEquiv n).symm z)],
    fun h ↦ by nlinarith [norm_nonneg ((phaseEquiv n).symm z)]⟩

private lemma gauge_hilbertUnitBall {n : ℕ} (z : Phase n) :
    gauge {x : Phase n | TauCeti.symplecticInner x x ≤ 1} z = ‖(phaseEquiv n).symm z‖ := by
  rw [hilbertUnitBall_eq_preimage, gauge_preimage_equiv, gauge_closedBall zero_le_one, div_one]

/-- The Euclidean Hilbert unit ball $\{z \mid \langle z, z \rangle \le 1\}$ as a
`SmoothConvexGauge`. -/
noncomputable def unitBallSmoothConvexGauge (n : ℕ) : SmoothConvexGauge n where
  K := {z : Phase n | TauCeti.symplecticInner z z ≤ 1}
  isCompact_K := hilbertUnitBall_eq_preimage n ▸
    (phaseEquiv n).symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 1)
  convex_K := hilbertUnitBall_eq_preimage n ▸
    (convex_closedBall (0 : PhaseEuc n) 1).linear_preimage (phaseEquiv n).symm.toLinearMap
  zero_mem_interior_K := mem_interior.mpr ⟨(phaseEquiv n).symm ⁻¹' ball (0 : PhaseEuc n) 1,
    fun z hz ↦ by
      rw [mem_preimage, mem_ball_zero_iff] at hz
      rw [mem_ofPred_eq,
        ← norm_sq_phaseEquiv_symm]; nlinarith [norm_nonneg ((phaseEquiv n).symm z)],
    isOpen_ball.preimage (phaseEquiv n).symm.continuous, by simp⟩
  contDiffOn_gauge := by
    rw [show gauge {x : Phase n | TauCeti.symplecticInner x x ≤ 1} =
        fun z ↦ ‖(phaseEquiv n).symm z‖ from funext gauge_hilbertUnitBall]
    intro z hz
    exact ((contDiffAt_id.norm ℝ (fun h ↦ hz ((phaseEquiv n).symm.injective (by simpa using h)))
      ).comp z (phaseEquiv n).symm.contDiff.contDiffAt).contDiffWithinAt
  strongConvexConst := 1
  strongConvexConst_pos := zero_lt_one
  hamiltonian_strongly_convex := fun z₁ z₂ ↦ by
    simp only [gauge_hilbertUnitBall, norm_sq_phaseEquiv_symm]
    linarith [symplecticInner_parallelogram z₁ z₂]

/-- Positive witness: the Hilbert unit ball carries a `SmoothConvexGauge`. -/
theorem exists_smoothConvexGauge_unitBall (n : ℕ) :
    ∃ G : SmoothConvexGauge n,
      G.K = {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        TauCeti.symplecticInner z z ≤ 1} ∧
      ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        G.j z = Real.sqrt (TauCeti.symplecticInner z z) := by
  refine ⟨unitBallSmoothConvexGauge n, rfl, fun z ↦ ?_⟩
  change gauge {x : Phase n | TauCeti.symplecticInner x x ≤ 1} z = _
  rw [gauge_hilbertUnitBall, ← norm_sq_phaseEquiv_symm, Real.sqrt_sq (norm_nonneg _)]

/-- Negative sharpness witness: for $n \ge 1$, $\{0\}$ has empty interior and cannot underlie a
`SmoothConvexGauge`. -/
theorem not_exists_smoothConvexGauge_singleton_zero {n : ℕ} [NeZero n] :
    ¬ ∃ G : SmoothConvexGauge n,
      G.K = {(0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} := by
  rintro ⟨G, hK⟩; have h0 := G.zero_mem_interior_K; rw [hK] at h0
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let e₀ : E n := EuclideanSpace.single (0 : Fin n) (1 : ℝ); have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hz_mem : ((r / 2) • e₀, (0 : E n)) ∈ ball (0 : Phase n) r := by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (by linarith)]; exact max_lt (half_lt_self hr) hr
  have hfst : (r / 2) • e₀ = 0 := congrArg Prod.fst (mem_singleton_iff.mp (hr_sub hz_mem))
  have hnorm : ‖(r / 2) • e₀‖ = 0 := by rw [hfst, norm_zero]
  rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by linarith)] at hnorm; linarith

/-- Negative sharpness witness: for $n \ge 1$, the product unit ball has a corner at $(e_0, e_0)$
and cannot underlie a `SmoothConvexGauge`. -/
theorem not_exists_smoothConvexGauge_closedBall_prod {n : ℕ} [NeZero n] :
    ¬ ∃ G : SmoothConvexGauge n,
      G.K = closedBall (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 1 := by
  rintro ⟨G, hK⟩
  have hgn : ∀ z : Phase n, G.j z = ‖z‖ := fun z ↦ by
    rw [SmoothConvexGauge.j_apply, hK, gauge_closedBall zero_le_one, div_one]
  let e₀ : E n := EuclideanSpace.single (0 : Fin n) (1 : ℝ); have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hz₀ : ((e₀, e₀) : Phase n) ≠ 0 := fun h ↦ by
    have := congrArg (fun p : Phase n ↦ ‖p.1‖) h; simp [he₀] at this
  let γ : ℝ → ℝ := fun t ↦ G.j (e₀, (1 + t) • e₀)
  have hj : DifferentiableAt ℝ G.j (e₀, (1 + (0 : ℝ)) • e₀) := by
    simpa using (G.contDiffAt_j hz₀).differentiableAt (by simp)
  have hdiff : DifferentiableAt ℝ γ 0 := hj.comp (0 : ℝ) ((differentiableAt_const e₀).prodMk
    (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).smul (differentiableAt_const e₀)))
  have hval : ∀ t : ℝ, γ t = max 1 |1 + t| := fun t ↦ by
    dsimp [γ]; rw [hgn, Prod.norm_def, he₀, norm_smul, he₀, mul_one, Real.norm_eq_abs]
  have hd_left : HasDerivWithinAt γ 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (1 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
            self_mem_nhdsWithin] with t ht1 ht0
          rw [hval t, abs_of_nonneg (by linarith [mem_Ioi.mp ht1]),
            max_eq_left (by linarith [mem_Iic.mp ht0])]) (by rw [hval 0]; norm_num)
  have hd_right : HasDerivWithinAt γ 1 (Ici 0) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id 0)).congr_deriv (by ring)
      |>.hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with t ht0
          rw [hval t, abs_of_nonneg (by linarith [mem_Ici.mp ht0]),
            max_eq_right (by linarith [mem_Ici.mp ht0])]; rfl) (by rw [hval 0]; norm_num)
  linarith [hd_left.derivWithin (uniqueDiffWithinAt_Iic 0),
    hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0),
    hd_right.derivWithin (uniqueDiffWithinAt_Ici 0),
    hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]

end Witnesses

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
