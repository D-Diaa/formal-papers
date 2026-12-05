module

public import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.SmoothConvexGauge
public import PaperLib.Geometry.SymplecticFloer.ClarkeDualAction

import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.ClarkeGalerkin
import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.ClarkeMinimizer
import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.SmoothConvexApprox
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Akopyan–Karasev Polar Capacity Bounds and Gołąb's Theorem

Establishes origin-symmetric smooth strictly convex approximations of origin-symmetric bounded
convex bodies, speed and curve-length lower bounds for Clarke minimizing closed characteristics,
the universal polar symplectic lower bound
$\frac{2}{\|J_0\|_{T^\circ \to T}} \le c_{\mathrm{EHZ}}(T)$ in all dimensions $n \ge 1$, and
the sharp $n = 1$ Akopyan–Karasev bound
$\frac{3}{\|J_0\|_{T^\circ \to T}} \le c_{\mathrm{EHZ}}(T)$ via Gołąb's inscribed affinely
regular hexagon theorem, proved entirely under standard Lean axioms.

## Main results

- `exists_symmetric_smoothConvexGauge_between`: origin-symmetric smooth strictly convex inner
  approximation $\lambda \overline{T} \subseteq G.K \subseteq T$ for every origin-symmetric
  bounded convex body $T \subseteq \mathbb{R}^n \times \mathbb{R}^n$ with $0 \in \mathrm{int}(T)$.
- `gauge_deriv_le_two_mul_polarSymplecticOpNorm_mul_ehzCapacity`: pointwise Minkowski-speed bound
  $j_K(\dot z(t)) \le 2 \|J_0\|_{K^\circ \to K} c_{\mathrm{EHZ}}(K)$ along any Clarke
  characteristic on $\partial K$.
- `one_le_integral_gauge_sub`: universal average-distance lower bound
  $1 \le \int_0^1 j_K(z(t) - a)\,dt$ for every $a \in \mathbb{R}^n \times \mathbb{R}^n$.
- `four_le_integral_gauge_deriv`: universal length lower bound
  $4 \le \int_0^1 j_K(\dot z(t))\,dt$ for origin-symmetric smooth strictly convex bodies.
- `two_div_polarSymplecticOpNorm_le_ehzCapacity`: unconditional polar lower bound
  $\frac{2}{\|J_0\|_{T^\circ \to T}} \le c_{\mathrm{EHZ}}(T)$ for all $n \ge 1$.
- `six_le_integral_gauge_deriv_one`: Gołąb's length lower bound
  $6 \le \int_0^1 j_K(\dot z(t))\,dt$ on origin-symmetric smooth convex bodies in $\mathbb{R}^2$.
- `akopyan_karasev_ehzCapacity_lower_bound_one`: sharp $n = 1$ Akopyan–Karasev lower bound
  $\frac{2 + 1/1}{\|J_0\|_{T^\circ \to T}} \le c_{\mathrm{EHZ}}(T)$.
- `two_div_polarSymplecticOpNorm_le_ehzCapacity_symplecticBall` and
  `akopyan_karasev_ehzCapacity_lower_bound_one_symplecticBall`: concrete Euclidean unit-ball
  instantiations ($2 / 1 \le \pi$ and $3 / 1 \le \pi$).

## References

- A. Akopyan and R. Karasev, *Estimating symplectic capacities from lengths of closed curves on
  the unit spheres*, Discrete Comput. Geom. 58 (2017), 927–940.
- S. Gołąb, *Quelques problèmes métriques de la géométrie de Minkowski*, Trav. Acad. Mines
  Cracovie 6 (1932), 1–79.
- F. H. Clarke, *Periodic solutions to Hamiltonian inclusions*, J. Differential Equations 40
  (1981), 1–6.
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti Topology intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Phase (n : ℕ) := E n × E n

/-! ### 1. Origin-symmetric smooth strictly convex approximation -/

section SymmetricApprox

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  simpa [sub_zero] using h

private lemma smul_closure_subset_interior_of_convex {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : Set V} (hTconv : Convex ℝ T) (hT0 : (0 : V) ∈ interior T)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : θ • closure T ⊆ interior T := by
  rintro _ ⟨x, hx, rfl⟩
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · simpa using hT0
  · obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hT0)
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    obtain ⟨z, hzT, hdist⟩ := Metric.mem_closure_iff.mp hx ((1 - θ) * r / θ) (by positivity)
    refine mem_interior.mpr ⟨{y | (1 - θ)⁻¹ • (y - θ • z) ∈ ball (0 : V) r}, ?_,
      isOpen_ball.preimage ((continuous_id.sub continuous_const).const_smul _), ?_⟩
    · intro y hy
      rw [show y = θ • z + (1 - θ) • ((1 - θ)⁻¹ • (y - θ • z)) by
        rw [smul_smul, mul_inv_cancel₀ h1θ.ne', one_smul, add_sub_cancel]]
      exact hTconv hzT (hr_sub hy) hθ_pos.le h1θ.le (by ring)
    · change (1 - θ)⁻¹ • (θ • x - θ • z) ∈ ball (0 : V) r
      rw [mem_ball_zero_iff, ← smul_sub, smul_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      calc (1 - θ)⁻¹ * θ * dist x z < (1 - θ)⁻¹ * θ * ((1 - θ) * r / θ) :=
            mul_lt_mul_of_pos_left hdist (by positivity)
        _ = r := by field_simp [h1θ.ne', hθ_pos.ne']

private lemma closure_interior_eq_of_convex {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : Set V} (hTconv : Convex ℝ T) (hT0 : (0 : V) ∈ interior T) :
    closure (interior T) = closure T := by
  refine subset_antisymm (closure_mono interior_subset) fun x hx ↦
    isClosed_closure.mem_of_tendsto
      (by simpa using tendsto_one_sub_inv_add_two.smul (tendsto_const_nhds (x := x)))
      (Eventually.of_forall fun k ↦ subset_closure ?_)
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hinv : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith))
  exact smul_closure_subset_interior_of_convex hTconv hT0 (by linarith)
    (sub_lt_self 1 (inv_pos.mpr hk)) ⟨x, hx, rfl⟩

private lemma neg_mem_closure_of_symm {V : Type*} [NormedAddCommGroup V] {T : Set V}
    (hTsymm : ∀ z ∈ T, -z ∈ T) {x : V} (hx : x ∈ closure T) : -x ∈ closure T := by
  have himg : Neg.neg '' T ⊆ T := by rintro _ ⟨y, hy, rfl⟩; exact hTsymm y hy
  exact closure_mono himg (((Homeomorph.neg V).image_closure T) ▸ ⟨x, hx, rfl⟩)

private lemma gauge_neg_of_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (hSsymm : ∀ z ∈ S, -z ∈ S) (z : V) : gauge S (-z) = gauge S z := by
  simp only [gauge_def']; congr 1; ext r; simp only [mem_ofPred_eq, smul_neg]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by simpa using hSsymm _ h, hSsymm _⟩

private lemma mem_closure_of_gauge_le_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (hSconv : Convex ℝ S) (hS0 : (0 : V) ∈ interior S) {z : V}
    (hz : gauge S z ≤ 1) : z ∈ closure S := by
  have habs : Absorbent ℝ S := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hS0)
  refine isClosed_closure.mem_of_tendsto
    (by simpa using tendsto_one_sub_inv_add_two.smul (tendsto_const_nhds (x := z)))
    (Eventually.of_forall fun k ↦ subset_closure ?_)
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hinv : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith))
  refine setOfPred_gauge_lt_one_subset_self hSconv (interior_subset hS0) habs ?_
  change gauge S ((1 - ((k : ℝ) + 2)⁻¹) • z) < 1
  rw [gauge_smul_of_nonneg (by linarith), smul_eq_mul]
  nlinarith [gauge_nonneg (s := S) z, inv_pos.mpr hk]

private lemma exists_symmetrizeGauge {n : ℕ} (G₀ : SmoothConvexGauge n) :
    ∃ G : SmoothConvexGauge n,
      ∀ z, (G.j z) ^ 2 = (1 / 2 : ℝ) * ((G₀.j z) ^ 2 + (G₀.j (-z)) ^ 2) := by
  let q : Phase n → ℝ := fun z ↦ (1 / 2 : ℝ) * ((G₀.j z) ^ 2 + (G₀.j (-z)) ^ 2)
  let jS : Phase n → ℝ := fun z ↦ Real.sqrt (q z)
  let KS : Set (Phase n) := {z | jS z ≤ 1}
  have hjS_nn (z : Phase n) : 0 ≤ jS z := Real.sqrt_nonneg _
  have hjS_sq (z : Phase n) : (jS z) ^ 2 = q z := Real.sq_sqrt (by dsimp [q]; positivity)
  have hjS_smul (c : ℝ) (hc : 0 ≤ c) (z : Phase n) : jS (c • z) = c * jS z := by
    dsimp [jS, q]
    rw [show -(c • z) = c • (-z) by rw [smul_neg], G₀.j_smul _ hc, G₀.j_smul _ hc,
      show (1 / 2 : ℝ) * ((c * G₀.j z) ^ 2 + (c * G₀.j (-z)) ^ 2) =
        c ^ 2 * ((1 / 2 : ℝ) * ((G₀.j z) ^ 2 + (G₀.j (-z)) ^ 2)) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hjS_add (z₁ z₂ : Phase n) : jS (z₁ + z₂) ≤ jS z₁ + jS z₂ := by
    have h1 := G₀.j_add_le z₁ z₂
    have h2 : G₀.j (-(z₁ + z₂)) ≤ G₀.j (-z₁) + G₀.j (-z₂) :=
      neg_add z₁ z₂ ▸ G₀.j_add_le (-z₁) (-z₂)
    have hcs : G₀.j z₁ * G₀.j z₂ + G₀.j (-z₁) * G₀.j (-z₂) ≤ 2 * (jS z₁ * jS z₂) := by
      have hsq : (G₀.j z₁ * G₀.j z₂ + G₀.j (-z₁) * G₀.j (-z₂)) ^ 2 ≤
          (2 * (jS z₁ * jS z₂)) ^ 2 := by
        rw [mul_pow, mul_pow, hjS_sq, hjS_sq]; dsimp [q]
        nlinarith [sq_nonneg (G₀.j z₁ * G₀.j (-z₂) - G₀.j (-z₁) * G₀.j z₂)]
      nlinarith [mul_nonneg (hjS_nn z₁) (hjS_nn z₂),
        G₀.j_nonneg z₁, G₀.j_nonneg z₂, G₀.j_nonneg (-z₁), G₀.j_nonneg (-z₂)]
    have hsq2 : (jS (z₁ + z₂)) ^ 2 ≤ (jS z₁ + jS z₂) ^ 2 := by
      rw [hjS_sq, add_sq, hjS_sq, hjS_sq]; dsimp [q]
      have ha := sq_le_sq' (by linarith [G₀.j_nonneg (z₁ + z₂), G₀.j_nonneg z₁, G₀.j_nonneg z₂]) h1
      have hb := sq_le_sq'
        (by linarith [G₀.j_nonneg (-(z₁ + z₂)), G₀.j_nonneg (-z₁), G₀.j_nonneg (-z₂)]) h2
      linarith
    nlinarith [hjS_nn (z₁ + z₂), hjS_nn z₁, hjS_nn z₂]
  have hjS_cont : Continuous jS := Real.continuous_sqrt.comp (continuous_const.mul
    ((G₀.continuous_j.pow 2).add ((G₀.continuous_j.comp continuous_neg).pow 2)))
  have hgauge_eq (z : Phase n) : gauge KS z = jS z := by
    by_cases hz : z = 0
    · subst hz; rw [gauge_zero]; simp [jS, q]
    · have hjz_pos : 0 < G₀.j z :=
        lt_of_le_of_ne (G₀.j_nonneg z) (Ne.symm ((G₀.j_eq_zero_iff z).not.mpr hz))
      have hpos : 0 < jS z := Real.sqrt_pos.mpr (by dsimp [q]; positivity)
      have hset : {r : ℝ | r ∈ Ioi (0 : ℝ) ∧ r⁻¹ • z ∈ KS} = Ici (jS z) := by
        ext r; simp only [mem_ofPred_eq, mem_Ioi, mem_Ici]
        refine ⟨fun ⟨hr, hle⟩ ↦ ?_, fun hle ↦ ⟨hpos.trans_le hle, ?_⟩⟩
        · change jS (r⁻¹ • z) ≤ 1 at hle
          rwa [hjS_smul r⁻¹ (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one] at hle
        · change jS (r⁻¹ • z) ≤ 1
          have hr : 0 < r := hpos.trans_le hle
          rwa [hjS_smul r⁻¹ (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
      rw [gauge_def', hset, csInf_Ici]
  have hKS_bdd : Bornology.IsBounded KS := by
    obtain ⟨c₁, _, hc₁, _, hbd⟩ := G₀.exists_norm_bounds
    refine (Metric.isBounded_closedBall (x := (0 : Phase n)) (r := Real.sqrt 2 / c₁)).subset ?_
    intro z hz; rw [mem_closedBall_zero_iff]
    have hsq : (G₀.j z) ^ 2 ≤ 2 := by
      have hle : q z ≤ 1 := by rw [← hjS_sq]; nlinarith [hjS_nn z, show jS z ≤ 1 from hz]
      dsimp [q] at hle; linarith [sq_nonneg (G₀.j (-z))]
    have hj_le : G₀.j z ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), G₀.j_nonneg z, Real.sqrt_nonneg 2]
    rw [le_div_iff₀ hc₁]; linarith [(hbd z).1]
  refine ⟨
    { K := KS
      isCompact_K := Metric.isCompact_of_isClosed_isBounded
        (isClosed_le hjS_cont continuous_const) hKS_bdd
      convex_K := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
        change jS (a • z₁ + b • z₂) ≤ 1
        calc jS (a • z₁ + b • z₂) ≤ jS (a • z₁) + jS (b • z₂) := hjS_add _ _
          _ = a * jS z₁ + b * jS z₂ := by rw [hjS_smul a ha, hjS_smul b hb]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hz₁ ha)
                (mul_le_mul_of_nonneg_left hz₂ hb)
          _ = 1 := by linarith
      zero_mem_interior_K := mem_interior.mpr ⟨{z | jS z < 1}, fun _ (hz : jS _ < 1) ↦ le_of_lt hz,
        isOpen_lt hjS_cont continuous_const, by simp [jS, q]⟩
      contDiffOn_gauge := by
        rw [show gauge KS = jS from funext hgauge_eq]; intro z hz
        have hq_cd : ContDiffAt ℝ ∞ q z :=
          contDiffAt_const.mul (((G₀.contDiffAt_j hz).pow 2).add
            (((G₀.contDiffAt_j (neg_ne_zero.mpr hz)).comp z contDiff_neg.contDiffAt).pow 2))
        have hq_pos : 0 < q z := by
          have hj_pos : 0 < G₀.j z :=
            lt_of_le_of_ne (G₀.j_nonneg z) (Ne.symm ((G₀.j_eq_zero_iff z).not.mpr hz))
          dsimp [q]; positivity
        exact ((Real.contDiffAt_sqrt hq_pos.ne').comp z hq_cd).contDiffWithinAt
      strongConvexConst := G₀.strongConvexConst
      strongConvexConst_pos := G₀.strongConvexConst_pos
      hamiltonian_strongly_convex := fun z₁ z₂ ↦ by
        simp only [hgauge_eq, hjS_sq, q, SmoothConvexGauge.j_apply]
        have h1 := G₀.hamiltonian_strongly_convex z₁ z₂
        have h2 := G₀.hamiltonian_strongly_convex (-z₁) (-z₂)
        have hmid : -((1 / 2 : ℝ) • (z₁ + z₂)) = (1 / 2 : ℝ) • (-z₁ + -z₂) := by module
        have hdiff : symplecticInner (-z₁ - -z₂) (-z₁ - -z₂) =
            symplecticInner (z₁ - z₂) (z₁ - z₂) := by
          rw [show -z₁ - -z₂ = -(z₁ - z₂) by abel, symplecticInner_neg_left,
            symplecticInner_neg_right, neg_neg]
        rw [hdiff] at h2; rw [hmid]; linarith },
    fun z ↦ by rw [SmoothConvexGauge.j_apply, hgauge_eq z, hjS_sq z]⟩

/-- **Origin-symmetric smooth strictly convex inner approximation**: for every origin-symmetric
bounded convex set $T \subseteq \mathbb{R}^n \times \mathbb{R}^n$ with $0 \in \mathrm{int}(T)$
and every $\lambda \in (0, 1)$, there exists a `SmoothConvexGauge` $G$ whose gauge and body are
origin-symmetric and satisfy $\lambda \cdot \overline{T} \subseteq G.K \subseteq T$. -/
theorem exists_symmetric_smoothConvexGauge_between {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hTconv : Convex ℝ T) (hTbdd : Bornology.IsBounded T)
    (hT0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ interior T)
    (hTsymm : ∀ z ∈ T, -z ∈ T) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ G : SmoothConvexGauge n,
      (∀ z, G.j (-z) = G.j z) ∧ (∀ z ∈ G.K, -z ∈ G.K) ∧
      lam • closure T ⊆ G.K ∧ G.K ⊆ T := by
  let lam₁ : ℝ := (1 + lam) / 2
  have hlam₁_pos : 0 < lam₁ := by dsimp [lam₁]; linarith
  have hlam₁_lt : lam₁ < 1 := by dsimp [lam₁]; linarith
  let lam₂ : ℝ := lam / lam₁
  let U : Set (Phase n) := lam₁ • interior T
  obtain ⟨G₀, hG₀_in, hG₀_out⟩ := exists_smoothConvexGauge_between (U := U)
    ((hTbdd.subset interior_subset).smul₀ lam₁) (isOpen_interior.smul₀ hlam₁_pos.ne')
    (hTconv.interior.smul lam₁) ⟨0, hT0, smul_zero lam₁⟩ (div_pos hlam0 hlam₁_pos)
    ((div_lt_one hlam₁_pos).mpr (by dsimp [lam₁]; linarith))
  have hcl_U : closure U = lam₁ • closure T := by
    have hcl1 : closure (lam₁ • interior T) = lam₁ • closure (interior T) :=
      ((Homeomorph.smulOfNeZero lam₁ hlam₁_pos.ne').image_closure (interior T)).symm
    dsimp [U]; rw [hcl1, closure_interior_eq_of_convex hTconv hT0]
  have hlam_sub_G₀ : lam • closure T ⊆ G₀.K := by
    rw [show lam • closure T = lam₂ • closure U by
      rw [hcl_U, smul_smul, show lam₂ * lam₁ = lam by dsimp [lam₂]; field_simp [hlam₁_pos.ne']]]
    exact hG₀_in
  obtain ⟨G, hG_sq⟩ := exists_symmetrizeGauge G₀
  have hG_sym_j : ∀ z, G.j (-z) = G.j z := fun z ↦ by
    have hsq : (G.j (-z)) ^ 2 = (G.j z) ^ 2 := by rw [hG_sq, hG_sq, neg_neg, add_comm]
    nlinarith [G.j_nonneg (-z), G.j_nonneg z]
  refine ⟨G, hG_sym_j, fun z hz ↦
      (G.mem_K_iff (-z)).mpr ((hG_sym_j z).trans_le ((G.mem_K_iff z).mp hz)), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : G₀.j (lam • x) ≤ 1 := (G₀.mem_K_iff _).mp (hlam_sub_G₀ ⟨x, hx, rfl⟩)
    have h2 : G₀.j (-(lam • x)) ≤ 1 := (G₀.mem_K_iff _).mp
      (hlam_sub_G₀ ⟨-x, neg_mem_closure_of_symm hTsymm hx, by dsimp only; rw [smul_neg]⟩)
    refine (G.mem_K_iff _).mpr ?_
    have hsq : (G.j (lam • x)) ^ 2 ≤ 1 := by
      rw [hG_sq]; nlinarith [G₀.j_nonneg (lam • x), G₀.j_nonneg (-(lam • x))]
    nlinarith [G.j_nonneg (lam • x)]
  · intro z hz
    let S : Set (Phase n) := lam₁ • T
    have hSsymm : ∀ w ∈ S, -w ∈ S := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hTsymm x hx, by dsimp only; rw [smul_neg]⟩
    have hU_sub_S : U ⊆ S := Set.smul_set_mono interior_subset
    have hS0 : (0 : Phase n) ∈ interior S :=
      mem_interior.mpr ⟨U, hU_sub_S, isOpen_interior.smul₀ hlam₁_pos.ne', ⟨0, hT0, smul_zero lam₁⟩⟩
    have hle_j : ∀ w, gauge S w ≤ G₀.j w := fun w ↦ by
      rw [SmoothConvexGauge.j_apply]; exact gauge_mono G₀.absorbent_K (hG₀_out.trans hU_sub_S) w
    have hgz_sq : (gauge S z) ^ 2 ≤ 1 := by
      have h1 := sq_le_sq' (by linarith [gauge_nonneg (s := S) z, G₀.j_nonneg z]) (hle_j z)
      have h2 : (gauge S z) ^ 2 ≤ (G₀.j (-z)) ^ 2 := by
        rw [← gauge_neg_of_symm hSsymm z]
        exact sq_le_sq' (by linarith [gauge_nonneg (s := S) (-z), G₀.j_nonneg (-z)]) (hle_j (-z))
      have hGsq : (G.j z) ^ 2 ≤ 1 := by nlinarith [(G.mem_K_iff z).mp hz, G.j_nonneg z]
      rw [hG_sq] at hGsq; linarith
    have hz_cl : z ∈ closure S :=
      mem_closure_of_gauge_le_one (hTconv.smul lam₁) hS0 (by nlinarith [gauge_nonneg (s := S) z])
    have hcl_S : closure S = lam₁ • closure T :=
      ((Homeomorph.smulOfNeZero lam₁ hlam₁_pos.ne').image_closure T).symm
    rw [hcl_S] at hz_cl
    exact interior_subset
      (smul_closure_subset_interior_of_convex hTconv hT0 hlam₁_pos.le hlam₁_lt hz_cl)

end SymmetricApprox

/-! ### 2. Speed bound, arc-length FTC bound, and universal length lower bound -/

section SpeedAndLength

private lemma symplecticInner_le_gauge_mul_supportFun {n : ℕ} (G : SmoothConvexGauge n)
    (x w : Phase n) : symplecticInner x w ≤ G.j x * symplecticSupportFun G.K w := by
  by_cases hx : x = 0
  · subst hx; simp [symplecticInner_apply]
  · have hj_pos : 0 < G.j x :=
      lt_of_le_of_ne (G.j_nonneg x) (Ne.symm ((G.j_eq_zero_iff x).not.mpr hx))
    have hmem : (G.j x)⁻¹ • x ∈ G.K := (G.mem_K_iff _).mpr <| by
      rw [G.j_smul _ (inv_nonneg.mpr hj_pos.le), inv_mul_cancel₀ hj_pos.ne']
    have hle := symplecticInner_le_symplecticSupportFun G.isBounded_K hmem w
    rwa [symplecticInner_smul_left, inv_mul_le_iff₀ hj_pos] at hle

private lemma gradH_mem_symplecticPolar_of_j_le_one {n : ℕ} (G : SmoothConvexGauge n)
    {v : Phase n} (hv : G.j v ≤ 1) : G.gradH v ∈ symplecticPolar G.K := by
  rw [mem_symplecticPolar_iff]; intro x hx; rw [symplecticInner_comm]
  exact (symplecticInner_le_symplecticSupportFun G.isBounded_K hx (G.gradH v)).trans
    (G.symplecticSupportFun_gradH v ▸ hv)

/-- **Pointwise Minkowski speed bound along a Clarke characteristic**: for any smooth strictly
convex body $K = G.K$ ($n \ge 1$) and any curve $z$ on $\partial K$ solving
$(-J_0 \dot z)(t) = 2 c_{\mathrm{EHZ}}(K) \nabla H(z(t))$, the Minkowski speed satisfies
$j_K(\dot z(t)) \le 2 \|J_0\|_{K^\circ \to K} c_{\mathrm{EHZ}}(K)$. -/
theorem gauge_deriv_le_two_mul_polarSymplecticOpNorm_mul_ehzCapacity {n : ℕ} [NeZero n]
    (G : SmoothConvexGauge n)
    {z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz_ode : ∀ t, ((deriv z t).2, -(deriv z t).1) =
      (2 * (TauCeti.ehzCapacity G.K).toReal) • G.gradH (z t))
    (hz_j : ∀ t, G.j (z t) = 1) (t : ℝ) :
    G.j (deriv z t) ≤
      2 * TauCeti.polarSymplecticOpNorm G.K * (TauCeti.ehzCapacity G.K).toReal := by
  set cK : ℝ := (ehzCapacity G.K).toReal
  have hcK_nn : 0 ≤ cK := ENNReal.toReal_nonneg
  have hM_pos : 0 < polarSymplecticOpNorm G.K :=
    polarSymplecticOpNorm_pos G.isBounded_K G.zero_mem_interior_K
  set v : Phase n := deriv z t
  by_cases hv0 : v = 0
  · rw [hv0, G.j_zero]; positivity
  · have hjv_pos : 0 < G.j v :=
      lt_of_le_of_ne (G.j_nonneg v) (Ne.symm ((G.j_eq_zero_iff v).not.mpr hv0))
    let u : Phase n := (G.j v)⁻¹ • G.gradH v
    have hu_pol : u ∈ symplecticPolar G.K := by
      have hju : G.j ((G.j v)⁻¹ • v) = 1 := by
        rw [G.j_smul _ (inv_nonneg.mpr hjv_pos.le), inv_mul_cancel₀ hjv_pos.ne']
      rw [show u = G.gradH ((G.j v)⁻¹ • v) from (G.gradH_smul v (inv_nonneg.mpr hjv_pos.le)).symm]
      exact gradH_mem_symplecticPolar_of_j_le_one G hju.le
    let w : Phase n := G.gradH (z t)
    have hv_eq : v = (2 * cK) • AlmostComplexStructure.product (E n) w := by
      have h1 := congrArg Prod.fst (hz_ode t); have h2 := congrArg Prod.snd (hz_ode t)
      dsimp only [Prod.smul_fst, Prod.smul_snd] at h1 h2
      refine Prod.ext ?_ (by rw [AlmostComplexStructure.product_apply, Prod.smul_snd]; exact h1)
      rw [AlmostComplexStructure.product_apply, Prod.smul_fst, smul_neg]
      exact neg_eq_iff_eq_neg.mp h2
    have hpair : G.j v = (2 * cK) * symplecticInner (AlmostComplexStructure.product (E n) w) u := by
      have hlhs : symplecticInner u v = G.j v := by
        dsimp [u]; rw [symplecticInner_smul_left, G.symplecticInner_gradH_self v, sq,
          ← mul_assoc, inv_mul_cancel₀ hjv_pos.ne', one_mul]
      rw [← hlhs, hv_eq, symplecticInner_smul_right, symplecticInner_comm]
    have hsup : symplecticInner (AlmostComplexStructure.product (E n) w) u ≤
        polarSymplecticOpNorm G.K := by
      rw [polarSymplecticOpNorm_def]
      exact le_csSup (bddAbove_polarSymplecticOpNorm_set G.zero_mem_interior_K)
        ⟨w, gradH_mem_symplecticPolar_of_j_le_one G (hz_j t).le, u, hu_pol, rfl⟩
    rw [hpair]; nlinarith

private lemma gauge_sub_le_integral_gauge_deriv {n : ℕ} (G : SmoothConvexGauge n)
    {z : ℝ → Phase n} (hz_c1 : ContDiff ℝ 1 z) {a b : ℝ} (hab : a ≤ b) :
    G.j (z b - z a) ≤ ∫ t in a..b, G.j (deriv z t) := by
  set v : Phase n := z b - z a
  by_cases hv0 : v = 0
  · rw [hv0, G.j_zero]; exact integral_nonneg hab fun _ _ ↦ G.j_nonneg _
  · have hjv_pos : 0 < G.j v :=
      lt_of_le_of_ne (G.j_nonneg v) (Ne.symm ((G.j_eq_zero_iff v).not.mpr hv0))
    let u : Phase n := (G.j v)⁻¹ • G.gradH v
    have hsup_u : symplecticSupportFun G.K u = 1 := by
      dsimp [u]
      rw [symplecticSupportFun_smul_right G.nonempty_K G.isBounded_K (inv_nonneg.mpr hjv_pos.le),
        G.symplecticSupportFun_gradH, inv_mul_cancel₀ hjv_pos.ne']
    have hint1 : IntervalIntegrable (fun t ↦ symplecticInner u (deriv z t)) volume a b :=
      (((symplecticInnerCLM u).continuous.comp hz_c1.continuous_deriv_one).congr fun t ↦
        symplecticInnerCLM_apply u (deriv z t)).intervalIntegrable a b
    have hftc : ∫ t in a..b, symplecticInner u (deriv z t) = G.j v := by
      have hderiv : ∀ t ∈ uIcc a b,
          HasDerivAt (fun s ↦ symplecticInnerCLM u (z s)) (symplecticInner u (deriv z t)) t :=
        fun t _ ↦ ((symplecticInnerCLM u).hasFDerivAt.comp_hasDerivAt t
          (((hz_c1.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt)).congr_deriv
          (symplecticInnerCLM_apply u (deriv z t))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1,
        ← map_sub (symplecticInnerCLM u), symplecticInnerCLM_apply]
      dsimp [u, v]; rw [symplecticInner_smul_left, G.symplecticInner_gradH_self, sq, ← mul_assoc,
        inv_mul_cancel₀ hjv_pos.ne', one_mul]
    rw [← hftc]
    refine integral_mono_on hab hint1
      ((G.continuous_j.comp hz_c1.continuous_deriv_one).intervalIntegrable a b) fun t _ ↦ ?_
    rw [symplecticInner_comm]
    exact (symplecticInner_le_gauge_mul_supportFun G (deriv z t) u).trans_eq (by rw [hsup_u,
      mul_one])

/-- **Universal average-distance lower bound**: for any Clarke characteristic $z$ on $\partial K$
($n \ge 1$) and every center $a \in \mathbb{R}^n \times \mathbb{R}^n$,
$1 \le \int_0^1 j_K(z(t) - a)\,dt$. -/
theorem one_le_integral_gauge_sub {n : ℕ} [NeZero n] (G : SmoothConvexGauge n)
    {z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz_c1 : ContDiff ℝ 1 z) (hz_per : Function.Periodic z 1)
    (hz_j : ∀ t, G.j (z t) = 1)
    (hz_ode : ∀ t, ((deriv z t).2, -(deriv z t).1) =
      (2 * (TauCeti.ehzCapacity G.K).toReal) • G.gradH (z t))
    (a : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    1 ≤ ∫ t in (0 : ℝ)..1, G.j (z t - a) := by
  set cK : ℝ := (ehzCapacity G.K).toReal
  have hcap := ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G
  have hcK_pos : 0 < cK := ENNReal.toReal_pos hcap.1.ne' hcap.2
  have hpair_z (t : ℝ) : symplecticInner (z t) ((deriv z t).2, -(deriv z t).1) = 2 * cK := by
    rw [hz_ode t, symplecticInner_smul_right, symplecticInner_comm,
      G.symplecticInner_gradH_self, hz_j t, one_pow, mul_one]
  have hsplit (t : ℝ) : symplecticInner (z t - a) ((deriv z t).2, -(deriv z t).1) =
      2 * cK - symplecticInner a ((deriv z t).2, -(deriv z t).1) := by
    rw [sub_eq_add_neg, symplecticInner_add_left, symplecticInner_neg_left, hpair_z t,
      sub_eq_add_neg]
  have hpair_sub : ∫ t in (0 : ℝ)..1, symplecticInner (z t - a) ((deriv z t).2, -(deriv z t).1) =
      2 * cK := by
    rw [integral_congr fun t _ ↦ hsplit t,
      integral_sub (intervalIntegrable_const (μ := volume))
        (intervalIntegrable_symplecticInner_rot hz_c1 a),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      integral_symplecticInner_const_deriv_eq_zero hz_c1 hz_per a, sub_zero]
  have hpt (t : ℝ) : symplecticInner (z t - a) ((deriv z t).2, -(deriv z t).1) ≤
      G.j (z t - a) * (2 * cK) := by
    have hsup : symplecticSupportFun G.K ((deriv z t).2, -(deriv z t).1) = 2 * cK := by
      rw [hz_ode t, symplecticSupportFun_smul_right G.nonempty_K G.isBounded_K (by positivity),
        G.symplecticSupportFun_gradH, hz_j t, mul_one]
    exact (symplecticInner_le_gauge_mul_supportFun G (z t - a) _).trans_eq (by rw [hsup])
  have hint_l : IntervalIntegrable
      (fun t ↦ symplecticInner (z t - a) ((deriv z t).2, -(deriv z t).1)) volume 0 1 := by
    rw [show (fun t ↦ symplecticInner (z t - a) ((deriv z t).2, -(deriv z t).1)) =
      fun t ↦ 2 * cK - symplecticInner a ((deriv z t).2, -(deriv z t).1) from funext hsplit]
    exact (intervalIntegrable_const (μ := volume)).sub
      (intervalIntegrable_symplecticInner_rot hz_c1 a)
  have hint_r : IntervalIntegrable (fun t ↦ G.j (z t - a) * (2 * cK)) volume 0 1 :=
    ((G.continuous_j.comp (hz_c1.continuous.sub continuous_const)).mul
      continuous_const).intervalIntegrable 0 1
  have hmono := integral_mono_on zero_le_one hint_l hint_r fun t _ ↦ hpt t
  rw [hpair_sub, intervalIntegral.integral_mul_const] at hmono
  nlinarith

/-- **Universal Minkowski curve-length lower bound**: for any origin-symmetric smooth strictly
convex body $K = G.K$ ($n \ge 1$) and any Clarke characteristic $z$ on $\partial K$,
$4 \le \int_0^1 j_K(\dot z(t))\,dt$. -/
theorem four_le_integral_gauge_deriv {n : ℕ} [NeZero n] (G : SmoothConvexGauge n)
    (hsym : ∀ x, G.j (-x) = G.j x)
    {z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz_c1 : ContDiff ℝ 1 z) (hz_per : Function.Periodic z 1)
    (hz_j : ∀ t, G.j (z t) = 1)
    (hz_ode : ∀ t, ((deriv z t).2, -(deriv z t).1) =
      (2 * (TauCeti.ehzCapacity G.K).toReal) • G.gradH (z t)) :
    4 ≤ ∫ t in (0 : ℝ)..1, G.j (deriv z t) := by
  let v : ℝ → ℝ := fun t ↦ G.j (deriv z t)
  have hv_cont : Continuous v := G.continuous_j.comp hz_c1.continuous_deriv_one
  set L : ℝ := ∫ t in (0 : ℝ)..1, v t
  have hL_nn : 0 ≤ L := integral_nonneg zero_le_one fun _ _ ↦ G.j_nonneg _
  let F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, v t
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun s ↦
    (hv_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  obtain ⟨t₀, ⟨_, _⟩, ht₀_eq⟩ := intermediate_value_Icc zero_le_one hF_cont.continuousOn
    (show L / 2 ∈ Icc (F 0) (F 1) by dsimp [F]; rw [integral_same]; exact ⟨by linarith,
      by linarith⟩)
  have hint_second : ∫ t in t₀..1, v t = L / 2 := by
    have hadd := integral_add_adjacent_intervals
      (hv_cont.intervalIntegrable (μ := volume) 0 t₀)
      (hv_cont.intervalIntegrable (μ := volume) t₀ 1)
    change F t₀ + ∫ t in t₀..1, v t = L at hadd; linarith
  let a : Phase n := (1 / 2 : ℝ) • (z 0 + z t₀)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, G.j (z t - a) ≤ L / 4 := fun t ⟨ht0, ht1⟩ ↦ by
    have htri : G.j (z t - a) ≤ (1 / 2 : ℝ) * (G.j (z t - z 0) + G.j (z t - z t₀)) := by
      rw [show z t - a = (1 / 2 : ℝ) • (z t - z 0) + (1 / 2 : ℝ) • (z t - z t₀) by
        dsimp [a]; module]
      exact (G.j_add_le _ _).trans_eq (by
        rw [G.j_smul _ (by norm_num), G.j_smul _ (by norm_num)]; ring)
    have hsum : G.j (z t - z 0) + G.j (z t - z t₀) ≤ L / 2 := by
      rcases le_total t t₀ with htt₀ | ht₀t
      · have h1 := gauge_sub_le_integral_gauge_deriv G hz_c1 ht0
        have h2 : G.j (z t - z t₀) ≤ ∫ s in t..t₀, v s := by
          rw [show z t - z t₀ = -(z t₀ - z t) by abel, hsym]
          exact gauge_sub_le_integral_gauge_deriv G hz_c1 htt₀
        have hadd := integral_add_adjacent_intervals
          (hv_cont.intervalIntegrable (μ := volume) 0 t)
          (hv_cont.intervalIntegrable (μ := volume) t t₀)
        change (∫ s in (0 : ℝ)..t, v s) + (∫ s in t..t₀, v s) = F t₀ at hadd; linarith
      · have h1 := gauge_sub_le_integral_gauge_deriv G hz_c1 ht₀t
        have hz10 : z 1 = z 0 := by simpa using hz_per 0
        have h2 : G.j (z t - z 0) ≤ ∫ s in t..1, v s := by
          rw [← hz10, show z t - z 1 = -(z 1 - z t) by abel, hsym]
          exact gauge_sub_le_integral_gauge_deriv G hz_c1 ht1
        have hadd := integral_add_adjacent_intervals
          (hv_cont.intervalIntegrable (μ := volume) t₀ t)
          (hv_cont.intervalIntegrable (μ := volume) t 1)
        linarith
    linarith
  have havg := one_le_integral_gauge_sub G hz_c1 hz_per hz_j hz_ode a
  have hint_r : IntervalIntegrable (fun t ↦ G.j (z t - a)) volume 0 1 :=
    (G.continuous_j.comp (hz_c1.continuous.sub continuous_const)).intervalIntegrable 0 1
  have hint_le := integral_mono_on zero_le_one hint_r (intervalIntegrable_const (μ := volume)) hpt
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_le
  linarith

end SpeedAndLength

/-! ### 3. Polar operator norm scaling and universal lower bound for all $n \ge 1$ -/

section UniversalLowerBound

private lemma zero_mem_symplecticPolar {n : ℕ} (A : Set (Phase n)) :
    (0 : Phase n) ∈ symplecticPolar A :=
  mem_symplecticPolar_iff.mpr fun _ _ ↦ by simp [symplecticInner_apply]

private lemma zero_mem_interior_smul {n : ℕ} {T : Set (Phase n)}
    (hT0 : (0 : Phase n) ∈ interior T) {r : ℝ} (hr : 0 < r) : (0 : Phase n) ∈ interior (r • T) := by
  have himg : interior (r • T) = r • interior T :=
    ((Homeomorph.smulOfNeZero r hr.ne').image_interior T).symm
  rw [himg]; exact ⟨0, hT0, smul_zero r⟩

private lemma polarSymplecticOpNorm_anti {n : ℕ} {A B : Set (Phase n)} (hAB : A ⊆ B)
    (hA0 : (0 : Phase n) ∈ interior A) : polarSymplecticOpNorm B ≤ polarSymplecticOpNorm A := by
  rw [polarSymplecticOpNorm_def, polarSymplecticOpNorm_def]
  refine csSup_le_csSup (bddAbove_polarSymplecticOpNorm_set hA0)
    ⟨0, 0, zero_mem_symplecticPolar B, 0, zero_mem_symplecticPolar B, by
      simp [symplecticInner_apply]⟩ ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, mem_symplecticPolar_iff.mpr fun z hz ↦ mem_symplecticPolar_iff.mp hu z (hAB hz),
    v, mem_symplecticPolar_iff.mpr fun z hz ↦ mem_symplecticPolar_iff.mp hv z (hAB hz), rfl⟩

private lemma polarSymplecticOpNorm_smul_le {n : ℕ} {T : Set (Phase n)}
    (hT0 : (0 : Phase n) ∈ interior T) {r : ℝ} (hr : 0 < r) :
    polarSymplecticOpNorm (r • T) ≤ (r ^ 2)⁻¹ * polarSymplecticOpNorm T := by
  have hmem (w : Phase n) (hw : w ∈ symplecticPolar (r • T)) : r • w ∈ symplecticPolar T := by
    rw [mem_symplecticPolar_iff] at hw ⊢; intro x hx
    rw [symplecticInner_smul_left, ← symplecticInner_smul_right]; exact hw (r • x) ⟨x, hx, rfl⟩
  have hJ_smul (u : Phase n) :
      AlmostComplexStructure.product (E n) (r • u) =
        r • AlmostComplexStructure.product (E n) u := by
    ext <;> simp [AlmostComplexStructure.product_apply, smul_neg]
  rw [polarSymplecticOpNorm_def]
  refine csSup_le ⟨0, 0, zero_mem_symplecticPolar _, 0, zero_mem_symplecticPolar _, by
      simp [symplecticInner_apply]⟩ ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  have hle : symplecticInner (AlmostComplexStructure.product (E n) (r • u)) (r • v) ≤
      polarSymplecticOpNorm T := by
    rw [polarSymplecticOpNorm_def]
    exact le_csSup (bddAbove_polarSymplecticOpNorm_set hT0) ⟨r • u, hmem u hu, r • v, hmem v hv,
      rfl⟩
  rw [hJ_smul, symplecticInner_smul_left, symplecticInner_smul_right] at hle
  rw [inv_mul_eq_div, le_div_iff₀' (sq_pos_of_pos hr)]; linarith

private lemma ofReal_div_polarSymplecticOpNorm_le_ehzCapacity_of_length {n : ℕ} [NeZero n]
    {T : Set (Phase n)} (hTconv : Convex ℝ T) (hTbdd : Bornology.IsBounded T)
    (hT0 : (0 : Phase n) ∈ interior T) (hTsymm : ∀ z ∈ T, -z ∈ T) {C : ℝ} (hC : 0 ≤ C)
    (hlen_bound : ∀ G : SmoothConvexGauge n, (∀ z, G.j (-z) = G.j z) →
      ∀ z : ℝ → Phase n, ContDiff ℝ 1 z → Function.Periodic z 1 → (∀ t, G.j (z t) = 1) →
        (∀ t, ((deriv z t).2, -(deriv z t).1) = (2 * (ehzCapacity G.K).toReal) • G.gradH (z t)) →
        2 * C ≤ ∫ t in (0 : ℝ)..1, G.j (deriv z t)) :
    ENNReal.ofReal (C / polarSymplecticOpNorm T) ≤ ehzCapacity T := by
  have hMT_pos : 0 < polarSymplecticOpNorm T := polarSymplecticOpNorm_pos hTbdd hT0
  have hlam_bound : ∀ {lam : ℝ}, 0 < lam → lam < 1 →
      ENNReal.ofReal (lam ^ 2 * (C / polarSymplecticOpNorm T)) ≤ ehzCapacity T := by
    intro lam hlam0 hlam1
    obtain ⟨G, hG_sym, _, hsub1, hsub2⟩ :=
      exists_symmetric_smoothConvexGauge_between hTconv hTbdd hT0 hTsymm hlam0 hlam1
    have hMG_pos : 0 < polarSymplecticOpNorm G.K :=
      polarSymplecticOpNorm_pos G.isBounded_K G.zero_mem_interior_K
    have hMG_le : polarSymplecticOpNorm G.K ≤ (lam ^ 2)⁻¹ * polarSymplecticOpNorm T := by
      calc polarSymplecticOpNorm G.K ≤ polarSymplecticOpNorm (lam • closure T) :=
            polarSymplecticOpNorm_anti hsub1
              (zero_mem_interior_smul (interior_mono subset_closure hT0) hlam0)
        _ ≤ (lam ^ 2)⁻¹ * polarSymplecticOpNorm (closure T) :=
            polarSymplecticOpNorm_smul_le (interior_mono subset_closure hT0) hlam0
        _ = (lam ^ 2)⁻¹ * polarSymplecticOpNorm T := by rw [polarSymplecticOpNorm_closure]
    have hdiv_le : lam ^ 2 * (C / polarSymplecticOpNorm T) ≤ C / polarSymplecticOpNorm G.K := by
      rw [show lam ^ 2 * (C / polarSymplecticOpNorm T) =
          C / ((lam ^ 2)⁻¹ * polarSymplecticOpNorm T) by field_simp [hlam0.ne', hMT_pos.ne']]
      exact div_le_div_of_nonneg_left hC hMG_pos hMG_le
    have hsmooth : C / polarSymplecticOpNorm G.K ≤ (ehzCapacity G.K).toReal := by
      obtain ⟨z, hz_c1, hz_per, hz_j, hz_ode, _⟩ := exists_clarke_minimizing_characteristic G
      have hlen := hlen_bound G hG_sym z hz_c1 hz_per hz_j hz_ode
      have hint : IntervalIntegrable (fun t ↦ G.j (deriv z t)) volume 0 1 :=
        (G.continuous_j.comp hz_c1.continuous_deriv_one).intervalIntegrable 0 1
      have hspd := integral_mono_on zero_le_one hint (intervalIntegrable_const (μ := volume))
        fun t _ ↦ gauge_deriv_le_two_mul_polarSymplecticOpNorm_mul_ehzCapacity G hz_ode hz_j t
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hspd
      rw [div_le_iff₀ hMG_pos]; linarith
    have hcapG : ENNReal.ofReal (C / polarSymplecticOpNorm G.K) ≤ ehzCapacity G.K := by
      rw [← ENNReal.ofReal_toReal (ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G).2]
      exact ENNReal.ofReal_le_ofReal hsmooth
    exact (ENNReal.ofReal_le_ofReal hdiv_le).trans
      (hcapG.trans (ehzCapacity_mono hsub2 G.nonempty_K hTbdd))
  have htend_real : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) ^ 2 *
      (C / polarSymplecticOpNorm T)) atTop (𝓝 (C / polarSymplecticOpNorm T)) := by
    simpa using (tendsto_one_sub_inv_add_two.pow 2).mul tendsto_const_nhds
  exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real) <|
    Eventually.of_forall fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hinv : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith))
      exact hlam_bound (by linarith) (sub_lt_self 1 (inv_pos.mpr hk))

/-- **Universal polar lower bound on $c_{\mathrm{EHZ}}$**: for every $n \ge 1$ and every
origin-symmetric bounded convex set $T \subseteq \mathbb{R}^n \times \mathbb{R}^n$ with
$0 \in \mathrm{int}(T)$,
$\frac{2}{\|J_0\|_{T^\circ \to T}} \le c_{\mathrm{EHZ}}(T)$. -/
theorem two_div_polarSymplecticOpNorm_le_ehzCapacity {n : ℕ} [NeZero n]
    {T : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hTconv : Convex ℝ T) (hTbdd : Bornology.IsBounded T)
    (hT0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ interior T)
    (hTsymm : ∀ z ∈ T, -z ∈ T) :
    ENNReal.ofReal (2 / TauCeti.polarSymplecticOpNorm T) ≤ TauCeti.ehzCapacity T :=
  ofReal_div_polarSymplecticOpNorm_le_ehzCapacity_of_length hTconv hTbdd hT0 hTsymm zero_le_two
    fun G hG_sym _ hz_c1 hz_per hz_j hz_ode ↦ by
      have h4 := four_le_integral_gauge_deriv G hG_sym hz_c1 hz_per hz_j hz_ode; linarith

end UniversalLowerBound

/-! ### 4. Gołąb's theorem and the sharp $n = 1$ Akopyan–Karasev lower bound -/

section PlanarGolab

private noncomputable def unitVec1 (α : ℝ) : Phase 1 :=
  (EuclideanSpace.single (0 : Fin 1) (Real.cos α), EuclideanSpace.single (0 : Fin 1) (Real.sin α))

private lemma unitVec1_fst (α : ℝ) : (unitVec1 α).1 0 = Real.cos α := by simp [unitVec1]

private lemma unitVec1_snd (α : ℝ) : (unitVec1 α).2 0 = Real.sin α := by simp [unitVec1]

private lemma phase1_ext {u v : Phase 1} (h1 : u.1 0 = v.1 0) (h2 : u.2 0 = v.2 0) : u = v :=
  Prod.ext (PiLp.ext fun i ↦ by rwa [Fin.eq_zero i]) (PiLp.ext fun i ↦ by rwa [Fin.eq_zero i])

private lemma unitVec1_ne_zero (α : ℝ) : unitVec1 α ≠ 0 := fun h ↦ by
  have h1 : Real.cos α = 0 := by simpa [unitVec1] using congrArg (fun p : Phase 1 ↦ p.1 0) h
  have h2 : Real.sin α = 0 := by simpa [unitVec1] using congrArg (fun p : Phase 1 ↦ p.2 0) h
  have hsq := Real.sin_sq_add_cos_sq α; rw [h1, h2] at hsq; norm_num at hsq

private lemma continuous_unitVec1 : Continuous unitVec1 := by
  have heq : unitVec1 = fun α ↦
      (Real.cos α • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        Real.sin α • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := funext fun α ↦
    phase1_ext (by simp [unitVec1]) (by simp [unitVec1])
  rw [heq]
  exact (Real.continuous_cos.smul continuous_const).prodMk
    (Real.continuous_sin.smul continuous_const)

private lemma unitVec1_add_pi (α : ℝ) : unitVec1 (α + Real.pi) = -unitVec1 α :=
  phase1_ext (by simp [unitVec1_fst, Real.cos_add_pi]) (by simp [unitVec1_snd, Real.sin_add_pi])

private lemma unitVec1_add_two_pi (α : ℝ) : unitVec1 (α + 2 * Real.pi) = unitVec1 α :=
  phase1_ext (by simp [unitVec1_fst, Real.cos_add_two_pi])
    (by simp [unitVec1_snd, Real.sin_add_two_pi])

private lemma symplecticInner_phase1 (u v : Phase 1) :
    symplecticInner u v = u.1 0 * v.1 0 + u.2 0 * v.2 0 := by
  simp only [symplecticInner_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, Fin.sum_univ_one]; ring

private lemma stdSymplecticForm_phase1 (u v : Phase 1) :
    stdSymplecticForm u v = u.1 0 * v.2 0 - u.2 0 * v.1 0 := by
  simp only [stdSymplecticForm_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, Fin.sum_univ_one]; ring

private lemma eq_smul_unitVec1_of_stdSymplecticForm_eq_zero {α : ℝ} {v : Phase 1}
    (h : stdSymplecticForm (unitVec1 α) v = 0) :
    v = (symplecticInner (unitVec1 α) v) • unitVec1 α := by
  rw [stdSymplecticForm_phase1, unitVec1_fst, unitVec1_snd] at h
  rw [symplecticInner_phase1, unitVec1_fst, unitVec1_snd]
  refine phase1_ext ?_ ?_
  · simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, unitVec1_fst]
    linear_combination -(v.1 0) * Real.sin_sq_add_cos_sq α - Real.sin α * h
  · simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, unitVec1_snd]
    linear_combination -(v.2 0) * Real.sin_sq_add_cos_sq α + Real.cos α * h

private lemma two_pi_le_of_cos_eq_one {d : ℝ} (hd : 0 < d) (hcos : Real.cos d = 1) :
    2 * Real.pi ≤ d := by
  by_contra hlt; push Not at hlt
  rcases le_or_gt d Real.pi with hle | hgt
  · have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hd.le, hle⟩ hd
    rw [Real.cos_zero, hcos] at this; exact lt_irrefl 1 this
  · have hd' : 0 < 2 * Real.pi - d := sub_pos.mpr hlt
    have hcos' : Real.cos (2 * Real.pi - d) = 1 := by
      rw [show 2 * Real.pi - d = -d + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg, hcos]
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hd'.le, by linarith⟩ hd'
    rw [Real.cos_zero, hcos'] at this; exact lt_irrefl 1 this

private lemma exists_angle_lift_planar (G : SmoothConvexGauge 1)
    {z : ℝ → Phase 1} (hz_c1 : ContDiff ℝ 1 z) (hz_per : Function.Periodic z 1)
    (hz_j : ∀ t, G.j (z t) = 1)
    (hz_ode : ∀ t, ((deriv z t).2, -(deriv z t).1) =
      (2 * (ehzCapacity G.K).toReal) • G.gradH (z t)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ θ 0 + 2 * Real.pi ≤ θ 1 ∧
      ∀ t, z t = (G.j (unitVec1 (θ t)))⁻¹ • unitVec1 (θ t) := by
  set cK : ℝ := (ehzCapacity G.K).toReal
  have hcap := ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G
  have hcK_pos : 0 < cK := ENNReal.toReal_pos hcap.1.ne' hcap.2
  let p1 : Phase 1 →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)
  let p2 : Phase 1 →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
  let x : ℝ → ℝ := fun t ↦ (z t).1 0; let y : ℝ → ℝ := fun t ↦ (z t).2 0
  let x' : ℝ → ℝ := fun t ↦ (deriv z t).1 0; let y' : ℝ → ℝ := fun t ↦ (deriv z t).2 0
  have hx_hd (t : ℝ) : HasDerivAt x (x' t) t := p1.hasFDerivAt.comp_hasDerivAt t
    (((hz_c1.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt)
  have hy_hd (t : ℝ) : HasDerivAt y (y' t) t := p2.hasFDerivAt.comp_hasDerivAt t
    (((hz_c1.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt)
  have hdet (t : ℝ) : x t * y' t - y t * x' t = 2 * cK := by
    change (z t).1 0 * (deriv z t).2 0 - (z t).2 0 * (deriv z t).1 0 = 2 * cK
    rw [← stdSymplecticForm_phase1, stdSymplecticForm_eq_symplecticInner, hz_ode t,
      symplecticInner_smul_right, symplecticInner_comm, G.symplecticInner_gradH_self, hz_j t]; ring
  let r2 : ℝ → ℝ := fun t ↦ (x t) ^ 2 + (y t) ^ 2
  have hr2_pos (t : ℝ) : 0 < r2 t := by
    by_contra hle; push Not at hle
    have hz0 : z t = 0 := phase1_ext (by simp only [Prod.fst_zero, PiLp.zero_apply]
                                         nlinarith [sq_nonneg (x t), sq_nonneg (y t)])
      (by simp only [Prod.snd_zero, PiLp.zero_apply]; nlinarith [sq_nonneg (x t), sq_nonneg (y t)])
    have := hz_j t; rw [hz0, G.j_zero] at this; norm_num at this
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (r2 t)
  have hr_pos (t : ℝ) : 0 < r t := Real.sqrt_pos.mpr (hr2_pos t)
  have hr_sq (t : ℝ) : (r t) ^ 2 = r2 t := Real.sq_sqrt (hr2_pos t).le
  have hr2_hd (t : ℝ) : HasDerivAt r2 (2 * x t * x' t + 2 * y t * y' t) t :=
    (((hx_hd t).pow 2).add ((hy_hd t).pow 2)).congr_deriv (by ring)
  have hr_hd (t : ℝ) : HasDerivAt r ((x t * x' t + y t * y' t) / r t) t :=
    ((Real.hasDerivAt_sqrt (hr2_pos t).ne').comp t (hr2_hd t)).congr_deriv
      (by dsimp [r]; field_simp [(hr_pos t).ne'])
  let c : ℝ → ℝ := fun t ↦ x t / r t; let s : ℝ → ℝ := fun t ↦ y t / r t
  have hcs_sq (t : ℝ) : (c t) ^ 2 + (s t) ^ 2 = 1 := by
    dsimp [c, s]; rw [div_pow, div_pow, ← add_div, hr_sq t, div_self (hr2_pos t).ne']
  let dθ : ℝ → ℝ := fun t ↦ (2 * cK) / r2 t
  have hdθ_cont : Continuous dθ := continuous_const.div
    (((p1.continuous.comp hz_c1.continuous).pow 2).add
      ((p2.continuous.comp hz_c1.continuous).pow 2)) fun t ↦ (hr2_pos t).ne'
  have hc_hd (t : ℝ) : HasDerivAt c (-(s t * dθ t)) t := by
    refine ((hx_hd t).div (hr_hd t) (hr_pos t).ne').congr_deriv ?_
    dsimp [s, dθ]; rw [← hr_sq t]; field_simp [(hr_pos t).ne']
    linear_combination x' t * hr_sq t - y t * hdet t
  have hs_hd (t : ℝ) : HasDerivAt s (c t * dθ t) t := by
    refine ((hy_hd t).div (hr_hd t) (hr_pos t).ne').congr_deriv ?_
    dsimp [c, dθ]; rw [← hr_sq t]; field_simp [(hr_pos t).ne']
    linear_combination y' t * hr_sq t + x t * hdet t
  let w0 : ℂ := ⟨c 0, s 0⟩
  have hw0_norm : ‖w0‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp [w0]
    rw [show c 0 * c 0 + s 0 * s 0 = (c 0) ^ 2 + (s 0) ^ 2 by ring, hcs_sq 0, Real.sqrt_one]
  have hw0_ne : w0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hw0_norm]; exact one_ne_zero)
  let θ₀ : ℝ := w0.arg
  have hcos0 : Real.cos θ₀ = c 0 := by rw [Complex.cos_arg hw0_ne, hw0_norm, div_one]
  have hsin0 : Real.sin θ₀ = s 0 := by rw [Complex.sin_arg, hw0_norm, div_one]
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ u in (0 : ℝ)..t, dθ u
  have hθ_hd (t : ℝ) : HasDerivAt θ (dθ t) t :=
    (hdθ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add θ₀
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ_hd t).continuousAt
  have hθ_mono : StrictMono θ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hθ_hd t).deriv]; exact div_pos (by positivity) (hr2_pos t)
  let A : ℝ → ℝ := fun t ↦ c t * Real.cos (θ t) + s t * Real.sin (θ t)
  have hA_hd (t : ℝ) : HasDerivAt A 0 t :=
    (((hc_hd t).mul (hθ_hd t).cos).add ((hs_hd t).mul (hθ_hd t).sin)).congr_deriv (by ring)
  have hA_one (t : ℝ) : A t = 1 := by
    rw [is_const_of_deriv_eq_zero (fun u ↦ (hA_hd u).differentiableAt)
      (fun u ↦ (hA_hd u).deriv) t 0]
    dsimp [A, θ]; rw [integral_same, add_zero, hcos0, hsin0]; linarith [hcs_sq 0]
  have hcs_eq (t : ℝ) : c t = Real.cos (θ t) ∧ s t = Real.sin (θ t) := by
    have hzero : (c t - Real.cos (θ t)) ^ 2 + (s t - Real.sin (θ t)) ^ 2 = 0 := by
      have hA := hA_one t; dsimp [A] at hA
      linear_combination hcs_sq t + Real.cos_sq_add_sin_sq (θ t) - 2 * hA
    have h1 := sq_nonneg (c t - Real.cos (θ t)); have h2 := sq_nonneg (s t - Real.sin (θ t))
    exact ⟨sub_eq_zero.mp (by nlinarith [h1, h2]), sub_eq_zero.mp (by nlinarith [h1, h2])⟩
  have hθ_wind : θ 0 + 2 * Real.pi ≤ θ 1 := by
    have hz10 : z 1 = z 0 := by simpa using hz_per 0
    have hcos_eq : Real.cos (θ 1) = Real.cos (θ 0) := by
      rw [← (hcs_eq 1).1, ← (hcs_eq 0).1]; dsimp [c, r, r2, x, y]; rw [hz10]
    have hsin_eq : Real.sin (θ 1) = Real.sin (θ 0) := by
      rw [← (hcs_eq 1).2, ← (hcs_eq 0).2]; dsimp [s, r, r2, x, y]; rw [hz10]
    have hcos_sub : Real.cos (θ 1 - θ 0) = 1 := by
      rw [Real.cos_sub, hcos_eq, hsin_eq]; linarith [Real.cos_sq_add_sin_sq (θ 0)]
    linarith [two_pi_le_of_cos_eq_one (sub_pos.mpr (hθ_mono zero_lt_one)) hcos_sub]
  refine ⟨θ, hθ_cont, hθ_mono, hθ_wind, fun t ↦ ?_⟩
  have hz_ray : z t = r t • unitVec1 (θ t) := phase1_ext
    (by simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, unitVec1_fst]
        rw [← (hcs_eq t).1]; dsimp [c, x]; exact (mul_div_cancel₀ _ (hr_pos t).ne').symm)
    (by simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, unitVec1_snd]
        rw [← (hcs_eq t).2]; dsimp [s, y]; exact (mul_div_cancel₀ _ (hr_pos t).ne').symm)
  have hr_inv : r t = (G.j (unitVec1 (θ t)))⁻¹ := by
    have h1 := hz_j t; rw [hz_ray, G.j_smul _ (hr_pos t).le] at h1
    exact eq_inv_of_mul_eq_one_left h1
  rw [hz_ray, hr_inv]

/-- **Gołąb's theorem on planar Clarke characteristics**: for every origin-symmetric smooth
strictly convex body $K = G.K \subseteq \mathbb{R}^1 \times \mathbb{R}^1$ and every Clarke
minimizing characteristic $z$ on $\partial K$, the Minkowski perimeter satisfies
$6 \le \int_0^1 j_K(\dot z(t))\,dt$. -/
theorem six_le_integral_gauge_deriv_one (G : SmoothConvexGauge 1)
    (hsym : ∀ x, G.j (-x) = G.j x)
    {z : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (hz_c1 : ContDiff ℝ 1 z) (hz_per : Function.Periodic z 1)
    (hz_j : ∀ t, G.j (z t) = 1)
    (hz_ode : ∀ t, ((deriv z t).2, -(deriv z t).1) =
      (2 * (TauCeti.ehzCapacity G.K).toReal) • G.gradH (z t)) :
    6 ≤ ∫ t in (0 : ℝ)..1, G.j (deriv z t) := by
  let p : ℝ → Phase 1 := fun α ↦ (G.j (unitVec1 α))⁻¹ • unitVec1 α
  have hju_pos (α : ℝ) : 0 < G.j (unitVec1 α) :=
    lt_of_le_of_ne (G.j_nonneg _) (Ne.symm ((G.j_eq_zero_iff _).not.mpr (unitVec1_ne_zero α)))
  have hp_cont : Continuous p :=
    ((G.continuous_j.comp continuous_unitVec1).inv₀ fun α ↦ (hju_pos α).ne').smul
      continuous_unitVec1
  have hp_j (α : ℝ) : G.j (p α) = 1 := by
    dsimp [p]; rw [G.j_smul _ (inv_nonneg.mpr (hju_pos α).le), inv_mul_cancel₀ (hju_pos α).ne']
  have hp_add_pi (α : ℝ) : p (α + Real.pi) = -p α := by
    dsimp [p]; rw [unitVec1_add_pi, hsym, smul_neg]
  have hp_add_two_pi (α : ℝ) : p (α + 2 * Real.pi) = p α := by dsimp [p]; rw [unitVec1_add_two_pi]
  obtain ⟨θ, hθ_cont, hθ_mono, hθ_wind, hz_eq⟩ :=
    exists_angle_lift_planar G hz_c1 hz_per hz_j hz_ode
  have hz_p (t : ℝ) : z t = p (θ t) := hz_eq t
  let α₀ : ℝ := θ 0; let f : ℝ → ℝ := fun δ ↦ G.j (p (α₀ + δ) - p α₀)
  have hf_cont : Continuous f :=
    G.continuous_j.comp ((hp_cont.comp (continuous_const.add continuous_id)).sub continuous_const)
  have hf0 : f 0 = 0 := by simp [f]
  have hfpi : f Real.pi = 2 := by
    dsimp [f]; rw [hp_add_pi, show -p α₀ - p α₀ = -((2 : ℝ) • p α₀) by module,
      hsym, G.j_smul _ zero_le_two, hp_j, mul_one]
  obtain ⟨δ, ⟨hδ0, hδpi⟩, hδ_eq⟩ := intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn
    (show (1 : ℝ) ∈ Icc (f 0) (f Real.pi) by rw [hf0, hfpi]; norm_num)
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 fun h ↦ by rw [← h, hf0] at hδ_eq; norm_num at hδ_eq
  have hδ_lt : δ < Real.pi := lt_of_le_of_ne hδpi fun h ↦ by
    rw [h, hfpi] at hδ_eq; norm_num at hδ_eq
  let v₀ : Phase 1 := p α₀; let v₁ : Phase 1 := p (α₀ + δ); let v₂ : Phase 1 := v₁ - v₀
  have hv₂_j : G.j v₂ = 1 := hδ_eq
  let r₀ : ℝ := (G.j (unitVec1 α₀))⁻¹; let r₁ : ℝ := (G.j (unitVec1 (α₀ + δ)))⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (hju_pos α₀)
  have hr₁_pos : 0 < r₁ := inv_pos.mpr (hju_pos (α₀ + δ))
  let h : ℝ → ℝ := fun β ↦ stdSymplecticForm (unitVec1 (α₀ + β)) v₂
  have hh_eq (β : ℝ) : h β = r₁ * Real.sin (δ - β) + r₀ * Real.sin β := by
    change stdSymplecticForm (unitVec1 (α₀ + β)) (r₁ • unitVec1 (α₀ + δ) - r₀ • unitVec1 α₀) = _
    rw [stdSymplecticForm_phase1]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, unitVec1_fst, unitVec1_snd]
    have h1 := Real.sin_sub (α₀ + δ) (α₀ + β); have h2 := Real.sin_sub α₀ (α₀ + β)
    rw [show α₀ + δ - (α₀ + β) = δ - β by ring] at h1
    rw [show α₀ - (α₀ + β) = -β by ring, Real.sin_neg] at h2
    linear_combination r₁ * h1.symm - r₀ * h2.symm
  have hh_cont : Continuous h := by
    rw [show h = fun β ↦ r₁ * Real.sin (δ - β) + r₀ * Real.sin β from funext hh_eq]
    exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id))).add
      (continuous_const.mul Real.continuous_sin)
  have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt
  have hh_δ : 0 < h δ := by rw [hh_eq, sub_self, Real.sin_zero, mul_zero, zero_add]; positivity
  have hh_pi : h Real.pi < 0 := by
    rw [hh_eq, Real.sin_pi, mul_zero, add_zero,
      show δ - Real.pi = -(Real.pi - δ) by ring, Real.sin_neg, Real.sin_pi_sub]; nlinarith
  obtain ⟨β₂, ⟨hβ₂_ge, hβ₂_le⟩, hβ₂_eq⟩ :=
    intermediate_value_Icc' hδ_lt.le hh_cont.continuousOn ⟨hh_pi.le, hh_δ.le⟩
  have hδ_lt_β₂ : δ < β₂ := lt_of_le_of_ne hβ₂_ge fun h0 ↦ by linarith [h0 ▸ hβ₂_eq]
  have hβ₂_lt_pi : β₂ < Real.pi := lt_of_le_of_ne hβ₂_le fun h0 ↦ by linarith [h0 ▸ hβ₂_eq]
  have hv₂_eq : v₂ = p (α₀ + β₂) := by
    have hv₂_par := eq_smul_unitVec1_of_stdSymplecticForm_eq_zero hβ₂_eq
    set c₂ : ℝ := symplecticInner (unitVec1 (α₀ + β₂)) v₂
    have hdet2 : stdSymplecticForm (unitVec1 α₀) v₂ = r₁ * Real.sin δ := by
      have h0 := hh_eq 0; dsimp [h] at h0; simpa using h0
    have hdet2' : stdSymplecticForm (unitVec1 α₀) v₂ = c₂ * Real.sin β₂ := by
      rw [hv₂_par, stdSymplecticForm_phase1]
      simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, unitVec1_fst,
        unitVec1_snd]
      have h1 := Real.sin_sub (α₀ + β₂) α₀; rw [show α₀ + β₂ - α₀ = β₂ by ring] at h1
      linear_combination c₂ * h1.symm
    have hsinβ₂_pos : 0 < Real.sin β₂ :=
      Real.sin_pos_of_pos_of_lt_pi (hδ_pos.trans hδ_lt_β₂) hβ₂_lt_pi
    have hc₂_pos : 0 < c₂ := by nlinarith [mul_pos hr₁_pos hsinδ_pos]
    have hc₂_inv : c₂ = (G.j (unitVec1 (α₀ + β₂)))⁻¹ := by
      have h1 := hv₂_j; rw [hv₂_par, G.j_smul _ hc₂_pos.le] at h1
      exact eq_inv_of_mul_eq_one_left h1
    rw [hv₂_par, hc₂_inv]
  have hit (α : ℝ) (h1 : α₀ ≤ α) (h2 : α ≤ α₀ + 2 * Real.pi) :
      ∃ t ∈ Icc (0 : ℝ) 1, θ t = α :=
    intermediate_value_Icc zero_le_one hθ_cont.continuousOn ⟨h1, h2.trans hθ_wind⟩
  obtain ⟨t₁, ⟨ht₁0, _⟩, ht₁⟩ := hit (α₀ + δ) (by linarith) (by linarith)
  obtain ⟨t₂, _, ht₂⟩ := hit (α₀ + β₂) (by linarith) (by linarith)
  obtain ⟨t₃, _, ht₃⟩ := hit (α₀ + Real.pi) (by linarith) (by linarith)
  obtain ⟨t₄, _, ht₄⟩ := hit (α₀ + δ + Real.pi) (by linarith) (by linarith)
  obtain ⟨t₅, _, ht₅⟩ := hit (α₀ + β₂ + Real.pi) (by linarith) (by linarith)
  obtain ⟨t₆, ⟨_, ht₆1⟩, ht₆⟩ := hit (α₀ + 2 * Real.pi) (by linarith) le_rfl
  have hz0 : z 0 = v₀ := hz_p 0; have hz1 : z t₁ = v₁ := by rw [hz_p, ht₁]
  have hz2 : z t₂ = v₂ := by rw [hz_p, ht₂, ← hv₂_eq]
  have hz3 : z t₃ = -v₀ := by rw [hz_p, ht₃, hp_add_pi]
  have hz4 : z t₄ = -v₁ := by rw [hz_p, ht₄, hp_add_pi]
  have hz5 : z t₅ = -v₂ := by rw [hz_p, ht₅, hp_add_pi, ← hv₂_eq]
  have hz6 : z t₆ = v₀ := by rw [hz_p, ht₆, hp_add_two_pi]
  have hchord (a b : ℝ) (hab : a ≤ b) (h1 : G.j (z b - z a) = 1) :
      1 ≤ ∫ t in a..b, G.j (deriv z t) := h1 ▸ gauge_sub_le_integral_gauge_deriv G hz_c1 hab
  have hs1 := hchord 0 t₁ ht₁0 (by rw [hz1, hz0]; exact hv₂_j)
  have hs2 := hchord t₁ t₂ (hθ_mono.le_iff_le.mp (by linarith))
    (by rw [hz2, hz1, show v₂ - v₁ = -v₀ by dsimp [v₂]; abel, hsym, hp_j])
  have hs3 := hchord t₂ t₃ (hθ_mono.le_iff_le.mp (by linarith))
    (by rw [hz3, hz2, show -v₀ - v₂ = -v₁ by dsimp [v₂]; abel, hsym, hp_j])
  have hs4 := hchord t₃ t₄ (hθ_mono.le_iff_le.mp (by linarith))
    (by rw [hz4, hz3, show -v₁ - -v₀ = -v₂ by dsimp [v₂]; abel, hsym, hv₂_j])
  have hs5 := hchord t₄ t₅ (hθ_mono.le_iff_le.mp (by linarith))
    (by rw [hz5, hz4, show -v₂ - -v₁ = v₀ by dsimp [v₂]; abel, hp_j])
  have hs6 := hchord t₅ t₆ (hθ_mono.le_iff_le.mp (by linarith))
    (by rw [hz6, hz5, show v₀ - -v₂ = v₁ by dsimp [v₂]; abel, hp_j])
  have hs7 : 0 ≤ ∫ t in t₆..1, G.j (deriv z t) := integral_nonneg ht₆1 fun _ _ ↦ G.j_nonneg _
  have hint (a b : ℝ) : IntervalIntegrable (fun t ↦ G.j (deriv z t)) volume a b :=
    (G.continuous_j.comp hz_c1.continuous_deriv_one).intervalIntegrable a b
  have ha1 := integral_add_adjacent_intervals (hint 0 t₁) (hint t₁ t₂)
  have ha2 := integral_add_adjacent_intervals (hint 0 t₂) (hint t₂ t₃)
  have ha3 := integral_add_adjacent_intervals (hint 0 t₃) (hint t₃ t₄)
  have ha4 := integral_add_adjacent_intervals (hint 0 t₄) (hint t₄ t₅)
  have ha5 := integral_add_adjacent_intervals (hint 0 t₅) (hint t₅ t₆)
  have ha6 := integral_add_adjacent_intervals (hint 0 t₆) (hint t₆ 1)
  linarith

/-- **Sharp $n = 1$ Akopyan–Karasev symplectic capacity lower bound**: for every origin-symmetric
bounded convex set $T \subseteq \mathbb{R}^1 \times \mathbb{R}^1$ with $0 \in \mathrm{int}(T)$,
$\frac{2 + 1/1}{\|J_0\|_{T^\circ \to T}} \le c_{\mathrm{EHZ}}(T)$. -/
theorem akopyan_karasev_ehzCapacity_lower_bound_one
    {T : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hTconv : Convex ℝ T) (hTbdd : Bornology.IsBounded T)
    (hT0 : (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∈ interior T)
    (hTsymm : ∀ z ∈ T, -z ∈ T) :
    ENNReal.ofReal ((2 + 1 / (1 : ℝ)) / TauCeti.polarSymplecticOpNorm T) ≤
      TauCeti.ehzCapacity T :=
  ofReal_div_polarSymplecticOpNorm_le_ehzCapacity_of_length hTconv hTbdd hT0 hTsymm (by norm_num)
    fun G hG_sym _ hz_c1 hz_per hz_j hz_ode ↦ by
      have h6 := six_le_integral_gauge_deriv_one G hG_sym hz_c1 hz_per hz_j hz_ode; linarith

end PlanarGolab

/-! ### 5. Concrete unit-ball witnesses -/

section UnitBallWitnesses

private lemma convex_symplecticBall_one (n : ℕ) : Convex ℝ (symplecticBall n 1) := by
  intro x hx y hy a b ha hb hab
  have hx' := (mem_symplecticBall_iff_sq zero_lt_one).mp hx
  have hy' := (mem_symplecticBall_iff_sq zero_lt_one).mp hy
  refine (mem_symplecticBall_iff_sq zero_lt_one).mpr ?_
  have hcomp (u v : E n) : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
    have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq := sq_le_sq' (by nlinarith [norm_nonneg (a • u + b • v), norm_nonneg u, norm_nonneg v])
      htri
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * ‖u‖ * ‖v‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 by
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]) (mul_nonneg ha hb)]
  have hlt : a * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) + b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) < 1 := by
    rcases ha.eq_or_lt with rfl | ha_pos <;> nlinarith
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  linarith [hcomp x.1 y.1, hcomp x.2 y.2]

/-- Concrete witness on the Euclidean unit ball $B^{2n}(1)$ ($n \ge 1$): the universal polar lower
bound evaluates to $2 / 1 \le \pi$. -/
theorem two_div_polarSymplecticOpNorm_le_ehzCapacity_symplecticBall (n : ℕ) [NeZero n] :
    ENNReal.ofReal (2 / TauCeti.polarSymplecticOpNorm (TauCeti.symplecticBall n 1)) ≤
      TauCeti.ehzCapacity (TauCeti.symplecticBall n 1) ∧
    TauCeti.polarSymplecticOpNorm (TauCeti.symplecticBall n 1) = 1 ∧
    TauCeti.ehzCapacity (TauCeti.symplecticBall n 1) = ENNReal.ofReal Real.pi :=
  ⟨two_div_polarSymplecticOpNorm_le_ehzCapacity (convex_symplecticBall_one n)
      (isBounded_symplecticBall n zero_lt_one)
      ((isOpen_symplecticBall n 1).interior_eq.symm ▸ zero_mem_symplecticBall zero_lt_one)
      (fun _ hz ↦ by simpa [mem_symplecticBall_iff] using hz),
    by simpa using polarSymplecticOpNorm_symplecticBall (n := n) zero_lt_one,
    by simpa using ehzCapacity_symplecticBall (n := n) zero_lt_one⟩

/-- Concrete witness on the planar Euclidean unit disk $B^2(1)$: the sharp $n = 1$ Akopyan–Karasev
lower bound evaluates to $3 / 1 \le \pi$. -/
theorem akopyan_karasev_ehzCapacity_lower_bound_one_symplecticBall :
    ENNReal.ofReal ((2 + 1 / (1 : ℝ)) /
        TauCeti.polarSymplecticOpNorm (TauCeti.symplecticBall 1 1)) ≤
      TauCeti.ehzCapacity (TauCeti.symplecticBall 1 1) ∧
    TauCeti.polarSymplecticOpNorm (TauCeti.symplecticBall 1 1) = 1 ∧
    TauCeti.ehzCapacity (TauCeti.symplecticBall 1 1) = ENNReal.ofReal Real.pi :=
  ⟨akopyan_karasev_ehzCapacity_lower_bound_one (convex_symplecticBall_one 1)
      (isBounded_symplecticBall 1 zero_lt_one)
      ((isOpen_symplecticBall 1 1).interior_eq.symm ▸ zero_mem_symplecticBall zero_lt_one)
      (fun _ hz ↦ by simpa [mem_symplecticBall_iff] using hz),
    by simpa using polarSymplecticOpNorm_symplecticBall (n := 1) zero_lt_one,
    by simpa using ehzCapacity_symplecticBall (n := 1) zero_lt_one⟩

end UnitBallWitnesses

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
