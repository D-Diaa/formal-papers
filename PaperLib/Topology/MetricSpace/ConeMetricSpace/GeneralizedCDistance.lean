module

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.ConeBMetric
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Generalized $c$-Distances in Cone Metric Spaces and Finite-Dimensional $\ell^\infty$ Cone Models

This module develops generalized $c$-distances on cone metric and cone $b$-metric spaces
(extending Cho–Saadati–Wang $c$-distances to Hussain–Shah cone $b$-metric spaces, as in
Bao–Xu–Shi–Rajić) together with the finite-dimensional $\ell^\infty$ Banach cone model and
matrix operators acting on it:

1. **Generalized $c$-distances (`PaperLib.ConeMetric.IsGeneralizedCDistance`)**: axioms,
   projections (`coneLe_zero`, `mem_cone`, `triangle`, `lim_le`, `lim_le_of_ge_one`,
   `ball_control`), self-distance instance
   `PaperLib.ConeMetric.IsConeBMetric.isGeneralizedCDistance`, uniqueness of limits from vanishing
   upper bounds (`eq_of_tendsto_zero`, `eq_of_eq_zero`), convergence from joint vanishing upper
   bounds (`convergesTo_of_tendsto_zero`), and Cauchy criteria
   (`isCauchySeq_of_tendsto_zero_of_lt`, `isCauchySeq_of_tendsto_zero_of_le`,
   `isCauchySeq_of_tendsto_zero_left`, plus legacy wrappers retaining an unused `1 ≤ b`
   parameter).
2. **Finite-dimensional $\ell^\infty$ Banach cone model (`PiLp ⊤ (fun _ : ι ↦ ℝ)`)**: the
   coordinatewise nonnegative orthant cone `PaperLib.ConeMetric.posConePiLp`, characterizations of
   `coneLe`, topological interior, `coneLl`, solidity, and normality with constant $1$, together
   with finite real matrix continuous linear operators `PaperLib.ConeMetric.matrixPiLpCLM`,
   cone invariance, exact row-sum operator norm `PaperLib.ConeMetric.norm_matrixPiLpCLM_eq`,
   general upper-triangular spectral radius bound
   `PaperLib.ConeMetric.gelfandRadius_matrixPiLpCLM_le_of_upperTriangular`, and their
   two-dimensional specializations (`posConePiLpTwo`, `mat2CLM`).

## Main definitions

- `PaperLib.ConeMetric.IsGeneralizedCDistance`: generalized $c$-distance predicate on cone
  $b$-metric spaces.
- `PaperLib.ConeMetric.posConePiLp`, `PaperLib.ConeMetric.posConePiLpTwo`: coordinatewise
  nonnegative orthant cones in `PiLp ⊤ (fun _ : ι ↦ ℝ)` and `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`.
- `PaperLib.ConeMetric.matrixPiLpCLM`, `PaperLib.ConeMetric.mat2CLM`: real matrix continuous
  linear operators on `PiLp ⊤ (fun _ : ι ↦ ℝ)` and `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`.

## Main results

- `PaperLib.ConeMetric.IsConeBMetric.isGeneralizedCDistance`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.eq_of_tendsto_zero`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.eq_of_eq_zero`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.convergesTo_of_tendsto_zero`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_lt`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_le`,
  `PaperLib.ConeMetric.IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_left`.
- `PaperLib.ConeMetric.isCone_posConePiLp`,
  `PaperLib.ConeMetric.interior_posConePiLp_nonempty`,
  `PaperLib.ConeMetric.isNormalConeWith_posConePiLp`,
  `PaperLib.ConeMetric.matrixPiLpCLM_mapsTo_posCone`,
  `PaperLib.ConeMetric.norm_matrixPiLpCLM_eq`,
  `PaperLib.ConeMetric.gelfandRadius_matrixPiLpCLM_le_of_upperTriangular`,
  `PaperLib.ConeMetric.gelfandRadius_upperTriMat2CLM_le`.

## References

- Y. J. Cho, R. Saadati, and S. Wang, *Common fixed point theorems on generalized distance in
  ordered cone metric spaces*, Comput. Math. Appl. **61** (2011), 1254–1260,
  doi:10.1016/j.camwa.2011.01.004.
- N. Hussain and M. H. Shah, *KKM mappings in cone $b$-metric spaces*, Comput. Math. Appl. **62**
  (2011), 1677–1684, doi:10.1016/j.camwa.2011.06.004.
- B. Bao, S. Xu, L. Shi, and V. Č. Rajić, generalized $c$-distances on cone $b$-metric spaces
  over Banach algebras.
-/

public section

open Filter Metric Set
open scoped Topology

namespace PaperLib.ConeMetric

/-! ### Generalized $c$-Distances -/

section GeneralizedCDistanceDef

variable {X E : Type*} [TopologicalSpace E] [AddCommGroup E] [SMul ℝ E]

/-- A mapping $q : X \times X \to E$ is a *generalized $c$-distance* with parameter
$b \in \mathbb{R}$ on $(X, d)$ with respect to $P \subseteq E$ if:
(1) $0 \le_P q(x, y)$ for all $x, y \in X$;
(2) $q(x, z) \le_P b \cdot (q(x, y) + q(y, z))$ for all $x, y, z \in X$;
(3) whenever $(v_n)$ converges to $v_0$ in $(X, d)$ and $q(u, v_n) \le_P e \in P$ for all $n$,
    one has $q(u, v_0) \le_P b \cdot e$;
(4) for every $e^* \in \mathrm{int}(P)$ there exists $e \in \mathrm{int}(P)$ such that
    $q(z, x) \ll_P e$ and $q(z, y) \ll_P e$ imply $d(x, y) \ll_P e^*$ for all $x, y, z \in X$. -/
@[expose]
def IsGeneralizedCDistance (P : Set E) (b : ℝ) (d q : X → X → E) : Prop :=
  (∀ x y, coneLe P 0 (q x y)) ∧
  (∀ x y z, coneLe P (q x z) (b • (q x y + q y z))) ∧
  (∀ u : X, ∀ v : ℕ → X, ∀ v₀ : X, ∀ e ∈ P,
    ConvergesTo P d v v₀ → (∀ n : ℕ, coneLe P (q u (v n)) e) →
      coneLe P (q u v₀) (b • e)) ∧
  ∀ eStar ∈ interior P, ∃ e ∈ interior P, ∀ x y z : X,
    coneLl P (q z x) e → coneLl P (q z y) e → coneLl P (d x y) eStar

/-- Definitional unfolding of `PaperLib.ConeMetric.IsGeneralizedCDistance`. -/
lemma isGeneralizedCDistance_def (P : Set E) (b : ℝ) (d q : X → X → E) :
    IsGeneralizedCDistance P b d q =
      ((∀ x y, coneLe P 0 (q x y)) ∧
      (∀ x y z, coneLe P (q x z) (b • (q x y + q y z))) ∧
      (∀ u : X, ∀ v : ℕ → X, ∀ v₀ : X, ∀ e ∈ P,
        ConvergesTo P d v v₀ → (∀ n : ℕ, coneLe P (q u (v n)) e) →
          coneLe P (q u v₀) (b • e)) ∧
      ∀ eStar ∈ interior P, ∃ e ∈ interior P, ∀ x y z : X,
        coneLl P (q z x) e → coneLl P (q z y) e → coneLl P (d x y) eStar) := rfl

lemma isGeneralizedCDistance_iff {P : Set E} {b : ℝ} {d q : X → X → E} :
    IsGeneralizedCDistance P b d q ↔
      (∀ x y, coneLe P 0 (q x y)) ∧
      (∀ x y z, coneLe P (q x z) (b • (q x y + q y z))) ∧
      (∀ u : X, ∀ v : ℕ → X, ∀ v₀ : X, ∀ e ∈ P,
        ConvergesTo P d v v₀ → (∀ n : ℕ, coneLe P (q u (v n)) e) →
          coneLe P (q u v₀) (b • e)) ∧
      ∀ eStar ∈ interior P, ∃ e ∈ interior P, ∀ x y z : X,
        coneLl P (q z x) e → coneLl P (q z y) e → coneLl P (d x y) eStar := Iff.rfl

/-- Cone nonnegativity $0 \le_P q(x, y)$ of a generalized $c$-distance. -/
lemma IsGeneralizedCDistance.coneLe_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) (x y : X) : coneLe P 0 (q x y) :=
  hq.1 x y

/-- Every value $q(x, y)$ of a generalized $c$-distance belongs to the cone $P$. -/
lemma IsGeneralizedCDistance.mem_cone {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) (x y : X) : q x y ∈ P :=
  coneLe_zero_left.mp (hq.coneLe_zero x y)

/-- Scaled triangle inequality $q(x, z) \le_P b \cdot (q(x, y) + q(y, z))$ of a generalized
$c$-distance. -/
lemma IsGeneralizedCDistance.triangle {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) (x y z : X) :
    coneLe P (q x z) (b • (q x y + q y z)) :=
  hq.2.1 x y z

/-- Sequential right-argument closedness of a generalized $c$-distance: if $(v_n)$ converges to
$v_0$ and $q(u, v_n) \le_P e \in P$ for all $n \in \mathbb{N}$, then $q(u, v_0) \le_P b \cdot e$. -/
lemma IsGeneralizedCDistance.lim_le {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) {u : X} {v : ℕ → X} {v₀ : X} {e : E}
    (he : e ∈ P) (hv : ConvergesTo P d v v₀) (huv : ∀ n : ℕ, coneLe P (q u (v n)) e) :
    coneLe P (q u v₀) (b • e) :=
  hq.2.2.1 u v v₀ e he hv huv

/-- Tail variant ($n \ge 1$) of sequential right-argument closedness for a generalized
$c$-distance. -/
lemma IsGeneralizedCDistance.lim_le_of_ge_one {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) {u : X} {v : ℕ → X} {v₀ : X} {e : E}
    (he : e ∈ P) (hv : ConvergesTo P d v v₀) (huv : ∀ n ≥ 1, coneLe P (q u (v n)) e) :
    coneLe P (q u v₀) (b • e) := by
  refine hq.lim_le he (fun c hc ↦ ?_) (fun n ↦ huv (n + 1) (Nat.succ_pos n))
  obtain ⟨k, hk⟩ := hv c hc
  exact ⟨k, fun n hn ↦ hk (n + 1) (by omega)⟩

/-- Interior ball-control property of a generalized $c$-distance: for every
$e^* \in \mathrm{int}(P)$ there exists $e \in \mathrm{int}(P)$ such that $q(z, x) \ll_P e$ and
$q(z, y) \ll_P e$ imply $d(x, y) \ll_P e^*$. -/
lemma IsGeneralizedCDistance.ball_control {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) {eStar : E} (heStar : eStar ∈ interior P) :
    ∃ e ∈ interior P, ∀ x y z : X,
      coneLl P (q z x) e → coneLl P (q z y) e → coneLl P (d x y) eStar :=
  hq.2.2.2 eStar heStar

end GeneralizedCDistanceDef

section GeneralizedCDistanceConvergence

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every cone $b$-metric $d$ on a space $X$ over a real normed space $E$ equipped with a solid
cone $P \subseteq E$ is itself a generalized $c$-distance on $(X, d)$ with parameter $b$. -/
theorem IsConeBMetric.isGeneralizedCDistance {P : Set E} (hP : IsCone P)
    (hsolid : (interior P).Nonempty) {b : ℝ} {d : X → X → E}
    (hd : IsConeBMetric P b d) : IsGeneralizedCDistance P b d d := by
  refine ⟨hd.coneLe_zero, hd.triangle, ?_, ?_⟩
  · intro u v v₀ e _ hv huv
    obtain ⟨c₀, hc₀⟩ := hsolid
    have hmem : ∀ k : ℕ, (((k : ℝ) + 1)⁻¹ : ℝ) • c₀ - (d u v₀ - b • e) ∈ P := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hc_int : coneLl P 0 ((((k : ℝ) + 1)⁻¹ * b⁻¹) • c₀) :=
        coneLl_zero_left.mpr
          (smul_mem_interior_of_pos hP hc₀ (mul_pos (inv_pos.mpr hk_pos) (inv_pos.mpr hd.pos)))
      obtain ⟨n, hn⟩ := hv _ hc_int
      have hvn : coneLe P (d (v (n + 1)) v₀) ((((k : ℝ) + 1)⁻¹ * b⁻¹) • c₀) :=
        coneLl_imp_coneLe (hn (n + 1) (Nat.lt_succ_self n))
      have htri : coneLe P (d u v₀) (b • (d u (v (n + 1)) + d (v (n + 1)) v₀)) :=
        hd.triangle u (v (n + 1)) v₀
      have hsum : coneLe P (b • (d u (v (n + 1)) + d (v (n + 1)) v₀))
          (b • (e + (((k : ℝ) + 1)⁻¹ * b⁻¹) • c₀)) :=
        hP.coneLe_smul hd.b_nonneg (hP.coneLe_add_add (huv (n + 1)) hvn)
      have hscale : b • (e + (((k : ℝ) + 1)⁻¹ * b⁻¹) • c₀) =
          b • e + (((k : ℝ) + 1)⁻¹ : ℝ) • c₀ := by
        rw [smul_add, smul_smul, mul_comm ((k : ℝ) + 1)⁻¹ b⁻¹,
          mul_inv_cancel_left₀ hd.pos.ne']
      have hle := hP.coneLe_trans htri (hscale ▸ hsum)
      rw [coneLe_iff] at hle
      have heq : (((k : ℝ) + 1)⁻¹ : ℝ) • c₀ - (d u v₀ - b • e) =
          (b • e + (((k : ℝ) + 1)⁻¹ : ℝ) • c₀) - d u v₀ := by abel
      exact heq ▸ hle
    have htend :
        Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ) • c₀ - (d u v₀ - b • e))
          atTop (𝓝 (-(d u v₀ - b • e))) := by
      have hinv : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp
      simpa only [zero_smul, zero_sub] using (hinv.smul_const c₀).sub_const (d u v₀ - b • e)
    have hneg : -(d u v₀ - b • e) ∈ P :=
      hP.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem)
    rw [coneLe_iff]
    simpa only [neg_sub] using hneg
  · intro eStar heStar
    have hhalf_pos : (0 : ℝ) < (2 * b)⁻¹ := inv_pos.mpr (mul_pos zero_lt_two hd.pos)
    let e : E := (2 * b)⁻¹ • eStar
    refine ⟨e, smul_mem_interior_of_pos hP heStar hhalf_pos, fun x y z hzx hzy ↦ ?_⟩
    have hxz : e - d x z ∈ interior P := by
      simpa only [coneLl_iff, hd.symm x z] using hzx
    have hzy' : e - d z y ∈ interior P := coneLl_iff.mp hzy
    have hadd : (e - d x z) + (e - d z y) ∈ interior P := add_mem_interior hP hxz hzy'
    have hscale : b • ((e - d x z) + (e - d z y)) ∈ interior P :=
      smul_mem_interior_of_pos hP hadd hd.pos
    have hid : b • ((e - d x z) + (e - d z y)) = eStar - b • (d x z + d z y) := by
      dsimp only [e]
      rw [sub_add_sub_comm, ← two_smul ℝ, smul_sub, smul_smul, smul_smul]
      have hcoeff : b * 2 * (2 * b)⁻¹ = 1 := by
        field_simp [hd.pos.ne']
      rw [hcoeff, one_smul]
    rw [hid] at hscale
    exact hP.coneLl_of_coneLe_of_coneLl (hd.triangle x z y) (coneLl_iff.mpr hscale)

private lemma eventually_ball_control {P : Set E} {b : ℝ} {d q : X → X → E}
    (hq : IsGeneralizedCDistance P b d q) {a bseq : ℕ → E}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto bseq atTop (𝓝 0))
    {eStar : E} (heStar : eStar ∈ interior P) :
    ∃ e ∈ interior P, ∃ N : ℕ,
      (∀ n ≥ N, coneLl P (a n) e ∧ coneLl P (bseq n) e) ∧
      ∀ u v z : X, coneLl P (q z u) e → coneLl P (q z v) e → coneLl P (d u v) eStar := by
  obtain ⟨e, he, hball⟩ := hq.ball_control heStar
  obtain ⟨N₁, hN₁⟩ := eventually_coneLl_of_tendsto_zero ha (coneLl_zero_left.mpr he)
  obtain ⟨N₂, hN₂⟩ := eventually_coneLl_of_tendsto_zero hb (coneLl_zero_left.mpr he)
  exact ⟨e, he, max N₁ N₂,
    fun n hn ↦ ⟨hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)⟩,
    hball⟩

private lemma eq_zero_of_mem_of_forall_coneLl {P : Set E} (hP : IsCone P)
    (hsolid : (interior P).Nonempty) {w : E} (hw : w ∈ P)
    (hll : ∀ eStar ∈ interior P, coneLl P w eStar) : w = 0 := by
  obtain ⟨c₀, hc₀⟩ := hsolid
  have hmem : ∀ n : ℕ, (((n : ℝ) + 1)⁻¹ : ℝ) • c₀ - w ∈ P := fun n ↦
    coneLl_imp_coneLe (hll _ (smul_mem_interior_of_pos hP hc₀ (by positivity)))
  have htend : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ) • c₀ - w) atTop (𝓝 (-w)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp
    simpa using (hinv.smul_const c₀).sub_const w
  exact hP.eq_zero_of_neg_mem hw (hP.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem))

/-- Over a solid cone $P$, if $0 \le_P d(u_1, u_2)$, $d(x, y) = 0 \implies x = y$, and
$q(x_n, u_1) \le_P a_n$, $q(x_n, u_2) \le_P b_n$ for sequences $a_n, b_n \to 0$, then
$u_1 = u_2$. -/
theorem IsGeneralizedCDistance.eq_of_tendsto_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : ∀ x y, coneLe P 0 (d x y)) (hd0 : ∀ x y, d x y = 0 → x = y)
    (hq : IsGeneralizedCDistance P b d q) {a bseq : ℕ → E} {x : ℕ → X} {u₁ u₂ : X}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto bseq atTop (𝓝 0))
    (hxa : ∀ n, coneLe P (q (x n) u₁) (a n)) (hxb : ∀ n, coneLe P (q (x n) u₂) (bseq n)) :
    u₁ = u₂ := by
  refine hd0 u₁ u₂ (eq_zero_of_mem_of_forall_coneLl hP hsolid (coneLe_zero_left.mp (hd u₁ u₂))
    fun eStar heStar ↦ ?_)
  obtain ⟨e, _, N, hN, hball⟩ := eventually_ball_control hq ha hb heStar
  exact hball u₁ u₂ (x N)
    (hP.coneLl_of_coneLe_of_coneLl (hxa N) (hN N le_rfl).1)
    (hP.coneLl_of_coneLe_of_coneLl (hxb N) (hN N le_rfl).2)

/-- Over a solid cone $P$, if $0 \le_P d(u_1, u_2)$, $d(x, y) = 0 \implies x = y$, and
$q(u_3, u_1) = q(u_3, u_2) = 0$, then $u_1 = u_2$. -/
theorem IsGeneralizedCDistance.eq_of_eq_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : ∀ x y, coneLe P 0 (d x y)) (hd0 : ∀ x y, d x y = 0 → x = y)
    (hq : IsGeneralizedCDistance P b d q) {u₁ u₂ u₃ : X}
    (h1 : q u₃ u₁ = 0) (h2 : q u₃ u₂ = 0) : u₁ = u₂ :=
  hq.eq_of_tendsto_zero hP hsolid hd hd0 (a := fun _ ↦ 0) (bseq := fun _ ↦ 0)
    (x := fun _ ↦ u₃) tendsto_const_nhds tendsto_const_nhds
    (fun _ ↦ by rw [h1]; exact hP.coneLe_refl 0)
    (fun _ ↦ by rw [h2]; exact hP.coneLe_refl 0)

/-- If $q(x_n, y_n) \le_P a_n$ and $q(x_n, u_1) \le_P b_n$ with $a_n \to 0$ and $b_n \to 0$ in
norm, then $(y_n)$ converges to $u_1$ in $(X, d)$. -/
theorem IsGeneralizedCDistance.convergesTo_of_tendsto_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hP : IsCone P) (hq : IsGeneralizedCDistance P b d q) {a bseq : ℕ → E} {x y : ℕ → X}
    {u₁ : X} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto bseq atTop (𝓝 0))
    (hxy : ∀ n, coneLe P (q (x n) (y n)) (a n)) (hx : ∀ n, coneLe P (q (x n) u₁) (bseq n)) :
    ConvergesTo P d y u₁ := by
  intro eStar heStar
  obtain ⟨e, _, N, hN, hball⟩ := eventually_ball_control hq ha hb (coneLl_zero_left.mp heStar)
  exact ⟨N, fun n hn ↦ hball (y n) u₁ (x n)
    (hP.coneLl_of_coneLe_of_coneLl (hxy n) (hN n hn.le).1)
    (hP.coneLl_of_coneLe_of_coneLl (hx n) (hN n hn.le).2)⟩

/-- If $q(x_n, x_m) \le_P a_n$ for all $n < m$ with $a_n \to 0$ in norm, then $(x_n)$ is a Cauchy
sequence in $(X, d)$. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_lt {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hq : IsGeneralizedCDistance P b d q) {a : ℕ → E}
    {x : ℕ → X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n m, n < m → coneLe P (q (x n) (x m)) (a n)) : IsCauchySeq P d x := by
  intro ε hε
  obtain ⟨e, _, N, hN, hball⟩ := eventually_ball_control hq ha ha (coneLl_zero_left.mp hε)
  refine ⟨N + 1, fun i hi j hj ↦ hball (x i) (x j) (x N) ?_ ?_⟩
  · exact hP.coneLl_of_coneLe_of_coneLl (hx N i (by omega)) (hN N le_rfl).1
  · exact hP.coneLl_of_coneLe_of_coneLl (hx N j (by omega)) (hN N le_rfl).1

/-- Non-strict index variant ($n \le m$) of
`IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_lt`. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_le {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hq : IsGeneralizedCDistance P b d q) {a : ℕ → E}
    {x : ℕ → X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n m, n ≤ m → coneLe P (q (x n) (x m)) (a n)) : IsCauchySeq P d x :=
  hq.isCauchySeq_of_tendsto_zero_of_lt hP ha fun n m hnm ↦ hx n m hnm.le

/-- If $q(u_1, x_n) \le_P a_n$ for all $n \in \mathbb{N}$ with $a_n \to 0$ in norm, then $(x_n)$
is a Cauchy sequence in $(X, d)$. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_left {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hq : IsGeneralizedCDistance P b d q) {a : ℕ → E}
    {x : ℕ → X} {u₁ : X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n, coneLe P (q u₁ (x n)) (a n)) : IsCauchySeq P d x := by
  intro ε hε
  obtain ⟨e, _, N, hN, hball⟩ := eventually_ball_control hq ha ha (coneLl_zero_left.mp hε)
  exact ⟨N, fun i hi j hj ↦ hball (x i) (x j) u₁
    (hP.coneLl_of_coneLe_of_coneLl (hx i) (hN i hi).1)
    (hP.coneLl_of_coneLe_of_coneLl (hx j) (hN j hj).1)⟩

/-- Compatibility wrapper for `IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_lt` with an
unused $1 \le b$ hypothesis. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero {P : Set E} {b : ℝ} {d q : X → X → E}
    (hP : IsCone P) (hb1 : 1 ≤ b) (hq : IsGeneralizedCDistance P b d q) {a : ℕ → E}
    {x : ℕ → X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n m, n < m → coneLe P (q (x n) (x m)) (a n)) : IsCauchySeq P d x :=
  (fun _ ↦ hq.isCauchySeq_of_tendsto_zero_of_lt hP ha hx) hb1

/-- Compatibility wrapper for `IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_of_le` with an
unused $1 \le b$ hypothesis. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_le_tendsto_zero {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hb1 : 1 ≤ b) (hq : IsGeneralizedCDistance P b d q)
    {a : ℕ → E} {x : ℕ → X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n m, n ≤ m → coneLe P (q (x n) (x m)) (a n)) : IsCauchySeq P d x :=
  (fun _ ↦ hq.isCauchySeq_of_tendsto_zero_of_le hP ha hx) hb1

/-- Compatibility wrapper for `IsGeneralizedCDistance.isCauchySeq_of_tendsto_zero_left` with an
unused $1 \le b$ hypothesis. -/
theorem IsGeneralizedCDistance.isCauchySeq_of_left_tendsto_zero {P : Set E} {b : ℝ}
    {d q : X → X → E} (hP : IsCone P) (hb1 : 1 ≤ b) (hq : IsGeneralizedCDistance P b d q)
    {a : ℕ → E} {x : ℕ → X} {u₁ : X} (ha : Tendsto a atTop (𝓝 0))
    (hx : ∀ n, coneLe P (q u₁ (x n)) (a n)) : IsCauchySeq P d x :=
  (fun _ ↦ hq.isCauchySeq_of_tendsto_zero_left hP ha hx) hb1

end GeneralizedCDistanceConvergence

/-! ### Standard 2D $\ell^\infty$ Banach Cone Model and Matrix Operators -/

section PiLpTwoModel

/-- The coordinatewise nonnegative cone $\{x \in \ell^\infty(\mathrm{Fin}\ 2) : \forall i,\;
0 \le x_i\}$ in `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`. -/
@[expose]
def posConePiLpTwo : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :=
  {x | ∀ i : Fin 2, 0 ≤ x i}

/-- Definitional unfolding of `PaperLib.ConeMetric.posConePiLpTwo`. -/
lemma posConePiLpTwo_def :
    posConePiLpTwo = {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) | ∀ i : Fin 2, 0 ≤ x i} := rfl

@[grind =]
lemma mem_posConePiLpTwo_iff {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    x ∈ posConePiLpTwo ↔ ∀ i : Fin 2, 0 ≤ x i := Iff.rfl

/-- Over `posConePiLpTwo`, the cone order `coneLe posConePiLpTwo x y` holds if and only if
$x_i \le y_i$ for all $i \in \mathrm{Fin}\ 2$. -/
theorem coneLe_posConePiLpTwo_iff {x y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    coneLe posConePiLpTwo x y ↔ ∀ i : Fin 2, x i ≤ y i := by
  simp [coneLe_iff, mem_posConePiLpTwo_iff, sub_nonneg]

/-- The coordinatewise nonnegative set `posConePiLpTwo` is a cone in
`PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`. -/
theorem isCone_posConePiLpTwo : IsCone posConePiLpTwo := by
  refine ⟨?_, ⟨0, fun _ ↦ le_rfl⟩, ?_, fun a b ha hb x hx y hy i ↦ ?_, fun x hx hnx ↦ ?_⟩
  · have hset : posConePiLpTwo =
        ⋂ i : Fin 2, (fun x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ x i) ⁻¹' Set.Ici 0 := by
      ext x; simp [mem_posConePiLpTwo_iff]
    rw [hset]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply ⊤ _ i)
  · intro h
    have h1 : WithLp.toLp ⊤ (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ posConePiLpTwo := fun _ ↦ zero_le_one
    rw [h, Set.mem_singleton_iff] at h1
    have h0 := congr_arg (fun z : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ z 0) h1
    norm_num at h0
  · exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · exact PiLp.ext fun i ↦ le_antisymm (neg_nonneg.mp (hnx i)) (hx i)

/-- The topological interior of `posConePiLpTwo` consists of all vectors in
`PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` with strictly positive coordinates. -/
theorem mem_interior_posConePiLpTwo_iff {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    x ∈ interior posConePiLpTwo ↔ ∀ i : Fin 2, 0 < x i := by
  constructor
  · intro hx i
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ (fun j : Fin 2 ↦ x j - r / 2)
    have hy_dist : dist y x < r := by
      rw [dist_eq_norm, ← PiLp.norm_ofLp]
      have hle : ‖WithLp.ofLp (y - x)‖ ≤ r / 2 :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
          change ‖(x j - r / 2) - x j‖ ≤ r / 2
          rw [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact hle.trans_lt (half_lt_self hr)
    have hy_mem := interior_subset (hball hy_dist) i
    change 0 ≤ x i - r / 2 at hy_mem
    linarith
  · intro hx
    let m : ℝ := min (x 0) (x 1)
    have hm_pos : 0 < m := lt_min (hx 0) (hx 1)
    have hm_le : ∀ i : Fin 2, m ≤ x i :=
      Fin.forall_fin_two.mpr ⟨min_le_left _ _, min_le_right _ _⟩
    refine mem_interior.mpr ⟨Metric.ball x m, fun y hy i ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hm_pos⟩
    have hnorm : |y i - x i| < m := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact (PiLp.norm_apply_le (y - x) i).trans_lt hy
    linarith [abs_lt.mp hnorm, hm_le i]

/-- Over `posConePiLpTwo`, the interior relation `coneLl posConePiLpTwo x y` holds if and only if
$x_i < y_i$ for all $i \in \mathrm{Fin}\ 2$. -/
theorem coneLl_posConePiLpTwo_iff {x y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    coneLl posConePiLpTwo x y ↔ ∀ i : Fin 2, x i < y i := by
  simp [coneLl_iff, mem_interior_posConePiLpTwo_iff, sub_pos]

/-- The coordinatewise nonnegative cone `posConePiLpTwo` has nonempty interior. -/
theorem interior_posConePiLpTwo_nonempty : (interior posConePiLpTwo).Nonempty :=
  ⟨WithLp.toLp ⊤ (fun _ : Fin 2 ↦ (1 : ℝ)),
    mem_interior_posConePiLpTwo_iff.mpr fun _ ↦ zero_lt_one⟩

/-- The coordinatewise nonnegative cone `posConePiLpTwo` is normal with constant $1$. -/
theorem isNormalConeWith_posConePiLpTwo : IsNormalConeWith posConePiLpTwo 1 := by
  refine ⟨zero_lt_one, fun x y hx hxy ↦ ?_⟩
  rw [coneLe_zero_left, mem_posConePiLpTwo_iff] at hx
  rw [coneLe_posConePiLpTwo_iff] at hxy
  rw [one_mul, ← PiLp.norm_ofLp x]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i ↦ ?_
  rw [Real.norm_of_nonneg (hx i)]
  exact (hxy i).trans ((le_abs_self (y i)).trans (PiLp.norm_apply_le y i))

/-- The coordinatewise nonnegative cone `posConePiLpTwo` is a normal cone. -/
theorem isNormalCone_posConePiLpTwo : IsNormalCone posConePiLpTwo :=
  ⟨1, isNormalConeWith_posConePiLpTwo⟩

/-- The continuous linear operator on `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` induced by the $2 \times 2$
real matrix $\begin{pmatrix} a_{11} & a_{12} \\ a_{21} & a_{22} \end{pmatrix}$. -/
@[expose]
noncomputable def mat2CLM (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp ⊤ ![a₁₁ * x 0 + a₁₂ * x 1, a₂₁ * x 0 + a₂₂ * x 1]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp]
lemma mat2CLM_apply_zero (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ x 0 = a₁₁ * x 0 + a₁₂ * x 1 := rfl

@[simp]
lemma mat2CLM_apply_one (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ x 1 = a₂₁ * x 0 + a₂₂ * x 1 := rfl

/-- An entrywise nonnegative $2 \times 2$ matrix operator maps `posConePiLpTwo` into itself. -/
theorem mat2CLM_mapsTo_posCone {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (h₁₁ : 0 ≤ a₁₁) (h₁₂ : 0 ≤ a₁₂) (h₂₁ : 0 ≤ a₂₁) (h₂₂ : 0 ≤ a₂₂) :
    Set.MapsTo (mat2CLM a₁₁ a₁₂ a₂₁ a₂₂) posConePiLpTwo posConePiLpTwo := by
  intro x hx i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, mat2CLM_apply_zero]
    exact add_nonneg (mul_nonneg h₁₁ (hx 0)) (mul_nonneg h₁₂ (hx 1))
  · simp only [Fin.mk_one, Fin.isValue, mat2CLM_apply_one]
    exact add_nonneg (mul_nonneg h₂₁ (hx 0)) (mul_nonneg h₂₂ (hx 1))

/-- Upper bound on the $\ell^\infty \to \ell^\infty$ operator norm of `mat2CLM`:
$\|A\| \le \max(|a_{11}| + |a_{12}|, |a_{21}| + |a_{22}|)$. -/
theorem norm_mat2CLM_le (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂‖ ≤ max (|a₁₁| + |a₁₂|) (|a₂₁| + |a₂₂|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [← PiLp.norm_ofLp (mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ x)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hx0 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have hx1 : |x 1| ≤ ‖x‖ := PiLp.norm_apply_le x 1
  fin_cases i
  · change |a₁₁ * x 0 + a₁₂ * x 1| ≤ max (|a₁₁| + |a₁₂|) (|a₂₁| + |a₂₂|) * ‖x‖
    calc |a₁₁ * x 0 + a₁₂ * x 1|
        ≤ |a₁₁| * |x 0| + |a₁₂| * |x 1| := by
          simpa [abs_mul] using abs_add_le (a₁₁ * x 0) (a₁₂ * x 1)
      _ ≤ |a₁₁| * ‖x‖ + |a₁₂| * ‖x‖ := by gcongr
      _ = (|a₁₁| + |a₁₂|) * ‖x‖ := by ring
      _ ≤ max (|a₁₁| + |a₁₂|) (|a₂₁| + |a₂₂|) * ‖x‖ := by
          gcongr; exact le_max_left _ _
  · change |a₂₁ * x 0 + a₂₂ * x 1| ≤ max (|a₁₁| + |a₁₂|) (|a₂₁| + |a₂₂|) * ‖x‖
    calc |a₂₁ * x 0 + a₂₂ * x 1|
        ≤ |a₂₁| * |x 0| + |a₂₂| * |x 1| := by
          simpa [abs_mul] using abs_add_le (a₂₁ * x 0) (a₂₂ * x 1)
      _ ≤ |a₂₁| * ‖x‖ + |a₂₂| * ‖x‖ := by gcongr
      _ = (|a₂₁| + |a₂₂|) * ‖x‖ := by ring
      _ ≤ max (|a₁₁| + |a₁₂|) (|a₂₁| + |a₂₂|) * ‖x‖ := by
          gcongr; exact le_max_right _ _

/-- Exact $\ell^\infty \to \ell^\infty$ operator norm of an entrywise nonnegative $2 \times 2$
matrix operator: $\|A\| = \max(a_{11} + a_{12}, a_{21} + a_{22})$. -/
theorem norm_mat2CLM_eq {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ}
    (h₁₁ : 0 ≤ a₁₁) (h₁₂ : 0 ≤ a₁₂) (h₂₁ : 0 ≤ a₂₁) (h₂₂ : 0 ≤ a₂₂) :
    ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂‖ = max (a₁₁ + a₁₂) (a₂₁ + a₂₂) := by
  refine le_antisymm ?_ ?_
  · simpa [abs_of_nonneg h₁₁, abs_of_nonneg h₁₂, abs_of_nonneg h₂₁, abs_of_nonneg h₂₂] using
      norm_mat2CLM_le a₁₁ a₁₂ a₂₁ a₂₂
  · let e : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ (fun _ : Fin 2 ↦ (1 : ℝ))
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hle_op : ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ e‖ ≤ ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂‖ := by
      simpa [he_norm] using ContinuousLinearMap.le_opNorm (mat2CLM a₁₁ a₁₂ a₂₁ a₂₂) e
    have h0 : a₁₁ + a₁₂ ≤ ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂‖ := by
      have hcoord : a₁₁ + a₁₂ = ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ e 0‖ := by
        simp [e, Real.norm_of_nonneg (add_nonneg h₁₁ h₁₂)]
      exact hcoord.symm ▸ (PiLp.norm_apply_le _ 0).trans hle_op
    have h1 : a₂₁ + a₂₂ ≤ ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂‖ := by
      have hcoord : a₂₁ + a₂₂ = ‖mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ e 1‖ := by
        simp [e, Real.norm_of_nonneg (add_nonneg h₂₁ h₂₂)]
      exact hcoord.symm ▸ (PiLp.norm_apply_le _ 1).trans hle_op
    exact max_le h0 h1

private lemma mat2CLM_mul (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) :
    mat2CLM a₁₁ a₁₂ a₂₁ a₂₂ * mat2CLM b₁₁ b₁₂ b₂₁ b₂₂ =
      mat2CLM (a₁₁ * b₁₁ + a₁₂ * b₂₁) (a₁₁ * b₁₂ + a₁₂ * b₂₂)
        (a₂₁ * b₁₁ + a₂₂ * b₂₁) (a₂₁ * b₁₂ + a₂₂ * b₂₂) := by
  ext x i
  fin_cases i <;> simp <;> ring

private lemma upperTriMat2CLM_pow (d₁ c d₂ : ℝ) (n : ℕ) :
    (mat2CLM d₁ c 0 d₂) ^ n =
      mat2CLM (d₁ ^ n) (c * ∑ k ∈ Finset.range n, d₁ ^ k * d₂ ^ (n - 1 - k)) 0 (d₂ ^ n) := by
  induction n with
  | zero =>
    ext x i
    fin_cases i <;> simp
  | succ n ih =>
    rw [pow_succ, ih, mat2CLM_mul]
    congr 1
    · ring
    · have hsum : ∑ k ∈ Finset.range (n + 1), d₁ ^ k * d₂ ^ (n + 1 - 1 - k) =
          d₁ ^ n + (∑ k ∈ Finset.range n, d₁ ^ k * d₂ ^ (n - 1 - k)) * d₂ := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
          Finset.sum_mul, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hexp : n - k = (n - 1 - k) + 1 := by omega
        rw [hexp, pow_succ, mul_assoc]
      rw [hsum]
      ring
    · ring
    · rw [pow_succ]
      ring

/-- The Gelfand spectral radius of a nonnegative upper-triangular $2 \times 2$ matrix operator
$\begin{pmatrix} d_1 & c \\ 0 & d_2 \end{pmatrix}$ with $0 \le d_1 < 1$, $0 \le d_2 < 1$, and
$c \ge 0$ is strictly less than $1$. -/
theorem gelfandRadius_upperTriMat2CLM_lt_one {d₁ d₂ c : ℝ}
    (hd₁0 : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hd₂0 : 0 ≤ d₂) (hd₂1 : d₂ < 1) (hc : 0 ≤ c) :
    gelfandRadius (mat2CLM d₁ c 0 d₂) < 1 := by
  let r₀ : ℝ := max d₁ d₂
  have hr₀_nonneg : 0 ≤ r₀ := le_max_of_le_left hd₁0
  have hr₀_lt : r₀ < 1 := max_lt hd₁1 hd₂1
  let δ : ℝ := (1 - r₀) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let r : ℝ := r₀ + δ
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by dsimp [r, δ]; linarith
  have hr₀_le_r : r₀ ≤ r := by dsimp [r]; linarith
  let C : ℝ := 1 + c * δ⁻¹
  have hbound : ∀ n : ℕ, ‖(mat2CLM d₁ c 0 d₂) ^ n‖ ≤ C * r ^ n := by
    intro n
    rw [upperTriMat2CLM_pow]
    set s : ℝ := ∑ k ∈ Finset.range n, d₁ ^ k * d₂ ^ (n - 1 - k)
    have hs_nonneg : 0 ≤ s :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hd₁0 k) (pow_nonneg hd₂0 _)
    rw [norm_mat2CLM_eq (pow_nonneg hd₁0 n) (mul_nonneg hc hs_nonneg) le_rfl (pow_nonneg hd₂0 n),
      zero_add]
    have hd₁_pow : d₁ ^ n ≤ r ^ n := pow_le_pow_left₀ hd₁0 ((le_max_left d₁ d₂).trans hr₀_le_r) n
    have hd₂_pow : d₂ ^ n ≤ r ^ n := pow_le_pow_left₀ hd₂0 ((le_max_right d₁ d₂).trans hr₀_le_r) n
    have hs_le : s ≤ δ⁻¹ * r ^ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [s, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one]
        exact inv_nonneg.mpr hδ_pos.le
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hs_sum : s ≤ (n : ℝ) * r₀ ^ (n - 1) := by
          calc s = ∑ k ∈ Finset.range n, d₁ ^ k * d₂ ^ (n - 1 - k) := rfl
            _ ≤ ∑ _k ∈ Finset.range n, r₀ ^ (n - 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkn : k < n := Finset.mem_range.mp hk
              calc d₁ ^ k * d₂ ^ (n - 1 - k)
                  ≤ r₀ ^ k * r₀ ^ (n - 1 - k) :=
                    mul_le_mul (pow_le_pow_left₀ hd₁0 (le_max_left d₁ d₂) k)
                      (pow_le_pow_left₀ hd₂0 (le_max_right d₁ d₂) _)
                      (pow_nonneg hd₂0 _) (pow_nonneg hr₀_nonneg k)
                _ = r₀ ^ (k + (n - 1 - k)) := (pow_add r₀ k (n - 1 - k)).symm
                _ = r₀ ^ (n - 1) := by rw [Nat.add_sub_cancel' (by omega)]
            _ = (n : ℝ) * r₀ ^ (n - 1) := by simp
        have hbin : (n : ℝ) * r₀ ^ (n - 1) * δ ≤ r ^ n := by
          have hpow : r ^ n = ∑ j ∈ Finset.range (n + 1), r₀ ^ j * δ ^ (n - j) * (n.choose j) :=
            add_pow r₀ δ n
          have hmem : n - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have hsingle := Finset.single_le_sum
            (f := fun j ↦ r₀ ^ j * δ ^ (n - j) * (n.choose j))
            (fun j _ ↦ by positivity) hmem
          have hexp : n - (n - 1) = 1 := by omega
          have hchoose : n.choose (n - 1) = n := by
            rw [Nat.choose_symm hn1, Nat.choose_one_right]
          rw [hexp, pow_one, hchoose] at hsingle
          linarith
        calc s ≤ (n : ℝ) * r₀ ^ (n - 1) := hs_sum
          _ ≤ δ⁻¹ * r ^ n := (le_inv_mul_iff₀' hδ_pos).mpr (by linarith)
    refine max_le ?_ ?_
    · calc d₁ ^ n + c * s
          ≤ r ^ n + c * (δ⁻¹ * r ^ n) := by gcongr
        _ = C * r ^ n := by dsimp [C]; ring
    · calc d₂ ^ n
          ≤ r ^ n := hd₂_pow
        _ ≤ (1 + c * δ⁻¹) * r ^ n :=
          le_mul_of_one_le_left (pow_nonneg hr_nonneg n) (le_add_of_nonneg_right (by positivity))
  exact (gelfandRadius_le_of_bound hr_nonneg hbound).trans_lt hr_lt

end PiLpTwoModel

end PaperLib.ConeMetric
