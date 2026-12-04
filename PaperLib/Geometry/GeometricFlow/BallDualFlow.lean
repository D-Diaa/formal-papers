module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs

import PaperLib.Geometry.SpaceForm.Quermassintegral.BallCurvatures
import PaperLib.Geometry.SpaceForm.Quermassintegral.DualBalls
import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls
import PaperLib.Geometry.SpaceForm.Quermassintegral.SliceCurvatures
import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereProfiles
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Sphere.Connected

/-!
# Moving Geodesic-Ball Dual Curvature Flow in Hyperbolic and de Sitter Space

Under standard Lean axioms (zero megatheorems), this module develops the explicit expanding
hyperbolic geodesic-ball family $K(t) = B_{r_0 + t}(e_0) \subset \mathbb{H}^{n+1}$ ($n \ge 1$,
$r_0 > 0$) on $I = (-r_0/2, r_0/2)$ together with its smooth ambient boundary parametrization
$X(t, (v_0, v')) = (\cosh(r_0 + t), \frac{\sinh(r_0 + t)}{\sinh r_0} v')$ and its de Sitter polar
dual family $\rho(t, \theta) = r_0 + t$.

## Main results

* `PaperLib.SpaceForm.expandingGeodesicBall_hypDeSitterDual_variation`: for every $n \ge 1$ and
  $r_0 > 0$, proves under standard Lean axioms that the expanding geodesic-ball family forms a
  smooth strictly convex hyperbolic variation with connected boundary and
  $e_0 \in \mathrm{int}(K_t)$ whose polar dual radial height defines a smooth de Sitter family
  satisfying the strictly positive dual normal-speed curvature-integral pairing identity for all
  $0 \le k \le n$.

## References

* P. Bryan, M. N. Ivaki, and J. Scheuer, *Harnack inequalities for curvatures in Riemannian and
  Lorentzian manifolds*, J. Reine Angew. Math. **764** (2020), 71–109, Sec. 4, (4.3)–(4.4).
* C. Gerhardt, *Curvature Problems*, Series in Geometry and Topology, vol. 39, International Press,
  Somerville, MA, 2006, Ch. 10.
* M. Makowski, *Volume preserving curvature flows in Lorentzian manifolds*, Calc. Var. Partial
  Differ. Equ. **46** (2013), no. 1–2, 213–252, Sec. 4.
-/

public section
open PaperLib.Geometry.GeometricFlow
noncomputable section

open Filter Function MeasureTheory Metric Set SpaceForm TauCeti
open scoped Nat RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

private lemma hypGeodesicBall_origin_eq_preimage {n : ℕ} {r : ℝ} (hr : 0 < r) :
    hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r =
      (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)) ⁻¹'
        Metric.closedBall (0 : EuclideanAmbient n) (Real.sinh r) := by
  ext p
  simp only [hypGeodesicBall_def, mem_closedBall, mem_preimage, dist_zero_right,
    HyperbolicSpace.homeomorphEuclidean_apply]
  have hch := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0)
    p HyperbolicSpace.origin
  simp only [neg_neg, Real.sqrt_one, one_mul, HyperbolicSpace.coe_toHyperboloid_origin,
    TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at hch
  have hsq := hyp_time_sq p
  have hp1 : 0 < (p.toHyperboloid : DeSitterAmbient n).1 :=
    (TauCeti.mem_hyperboloid.mp p.toHyperboloid.2).1
  rw [show dist p HyperbolicSpace.origin ≤ r ↔ (p.toHyperboloid : DeSitterAmbient n).1 ≤ Real.cosh r
    by rw [← hch, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr.le]]
  constructor <;> intro h <;> nlinarith [norm_nonneg (p.toHyperboloid : DeSitterAmbient n).2,
    Real.cosh_pos r, Real.cosh_sq_sub_sinh_sq r, Real.sinh_pos_iff.mpr hr]

private lemma mem_frontier_hypGeodesicBall_origin_coords {n : ℕ} {r : ℝ} (hr : 0 < r)
    {p : HypAmbient n} :
    p ∈ frontier (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r) ↔
      (p.toHyperboloid : DeSitterAmbient n).1 = Real.cosh r ∧
      ‖(p.toHyperboloid : DeSitterAmbient n).2‖ = Real.sinh r := by
  let e := HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)
  rw [hypGeodesicBall_origin_eq_preimage hr, ← e.preimage_frontier,
    frontier_closedBall (0 : EuclideanAmbient n) (Real.sinh_pos_iff.mpr hr).ne', mem_preimage,
    mem_sphere_zero_iff_norm, HyperbolicSpace.homeomorphEuclidean_apply]
  have hsq := hyp_time_sq p
  have hp1 : 0 < (p.toHyperboloid : DeSitterAmbient n).1 :=
    (TauCeti.mem_hyperboloid.mp p.toHyperboloid.2).1
  exact ⟨fun h ↦ ⟨by rw [h] at hsq; nlinarith [Real.cosh_sq_sub_sinh_sq r, Real.cosh_pos r], h⟩,
    And.right⟩

private lemma lorentzForm_lin_comb_sq {n : ℕ} {a b : DeSitterAmbient n}
    (ha : TauCeti.lorentzForm a a = -1) (hb : TauCeti.lorentzForm b b = 1)
    (hab : TauCeti.lorentzForm a b = 0) (α β : ℝ) :
    TauCeti.lorentzForm (α • a + β • b) (α • a + β • b) = β ^ 2 - α ^ 2 := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ha, hb, hab,
    TauCeti.lorentzForm_comm b a]; ring

private lemma hypBoundaryChart_ball_origin_fst {n : ℕ} {r₀ rc δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {ψ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hψν : ∀ y ∈ Metric.ball 0 rc,
      ψ y ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) ∧
        TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (ψ y) (ν y) = 0 ∧
        ∀ v, TauCeti.lorentzForm (fderiv ℝ ψ y v) (ν y) = 0)
    (hmem : ∀ y ∈ Metric.ball 0 rc, ∀ s ∈ Ioo (-δ) δ, ∀ x : HypAmbient n,
      (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • ψ y + Real.sinh s • ν y →
        (x ∈ hypGeodesicBall HyperbolicSpace.origin r₀ ↔ s ≤ 0)) :
    ∀ y ∈ Metric.ball 0 rc, (ψ y).1 = Real.cosh r₀ := fun y hy ↦ by
  have hmem_h := (hψν y hy).1
  have hxy_in : hypOfMem (ψ y) hmem_h ∈ hypGeodesicBall HyperbolicSpace.origin r₀ :=
    (hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ _
      (by simp [coe_toHyperboloid_hypOfMem hmem_h])).mpr le_rfl
  have hle : (ψ y).1 ≤ Real.cosh r₀ := by
    rw [hypGeodesicBall_origin_eq_preimage hr₀, mem_preimage, mem_closedBall, dist_zero_right,
      HyperbolicSpace.homeomorphEuclidean_apply, coe_toHyperboloid_hypOfMem hmem_h] at hxy_in
    have hsq := hyp_time_sq (hypOfMem (ψ y) hmem_h); rw [coe_toHyperboloid_hypOfMem hmem_h] at hsq
    nlinarith [Real.cosh_sq_sub_sinh_sq r₀, Real.cosh_pos r₀,
      (TauCeti.mem_hyperboloid.mp hmem_h).1, norm_nonneg (ψ y).2]
  have hge : Real.cosh r₀ ≤ (ψ y).1 := by
    have hψy_lor : TauCeti.lorentzForm (ψ y) (ψ y) = -1 := by
      have hm := (TauCeti.mem_hyperboloid.mp hmem_h).2; rw [TauCeti.minkowskiNormSq_def] at hm
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
    have htend : Tendsto (fun s : ℝ ↦ Real.cosh s * (ψ y).1 + Real.sinh s * (ν y).1)
        (𝓝[>] 0) (𝓝 (ψ y).1) := by
      simpa using (by fun_prop : ContinuousAt
        (fun s : ℝ ↦ Real.cosh s * (ψ y).1 + Real.sinh s * (ν y).1) 0).tendsto.mono_left
          nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hδ,
      htend.eventually (lt_mem_nhds (TauCeti.mem_hyperboloid.mp hmem_h).1)] with s hs hpos
    let v := Real.cosh s • ψ y + Real.sinh s • ν y
    have hv_mem : v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) :=
      TauCeti.mem_hyperboloid.mpr ⟨hpos, by
        have hl := lorentzForm_lin_comb_sq hψy_lor (hψν y hy).2.1 (hψν y hy).2.2.1
          (Real.cosh s) (Real.sinh s)
        rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hl
        rw [TauCeti.minkowskiNormSq_def]; linarith [Real.cosh_sq_sub_sinh_sq s]⟩
    have hxs_out : hypOfMem v hv_mem ∉ hypGeodesicBall HyperbolicSpace.origin r₀ := by
      rw [hmem y hy s ⟨by linarith [hs.1], hs.2⟩ _ (coe_toHyperboloid_hypOfMem hv_mem)]
      linarith [hs.1]
    rw [hypGeodesicBall_origin_eq_preimage hr₀, mem_preimage, mem_closedBall, dist_zero_right,
      HyperbolicSpace.homeomorphEuclidean_apply, coe_toHyperboloid_hypOfMem hv_mem,
      not_le] at hxs_out
    have hm := (TauCeti.mem_hyperboloid.mp hv_mem).2; rw [TauCeti.minkowskiNormSq_def] at hm
    have hv1_pos : 0 < v.1 := hpos
    change Real.cosh r₀ ≤ v.1
    nlinarith [Real.cosh_sq_sub_sinh_sq r₀, Real.cosh_pos r₀, norm_nonneg v.2,
      Real.sinh_pos_iff.mpr hr₀, hv1_pos]
  exact le_antisymm hle hge

private lemma lorentzForm_ball_vel_of_chart {n : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀) {p : HypAmbient n}
    {ψ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n}
    (hc : IsHypBoundaryChart (hypGeodesicBall HyperbolicSpace.origin r₀) p ψ ν) :
    TauCeti.lorentzForm
      (Real.sinh r₀, (Real.cosh r₀ / Real.sinh r₀) • (p.toHyperboloid : DeSitterAmbient n).2)
      (ν 0) = 1 := by
  rcases hc with ⟨rc, hrc, δ, hδ, _, _, _, hψ0, hψdiff, _, hψν, hIso, _, hmem⟩
  have hsinh : 0 < Real.sinh r₀ := Real.sinh_pos_iff.mpr hr₀
  have hpr0 := hψν 0 (Metric.mem_ball_self hrc)
  have hψ0_lor : TauCeti.lorentzForm (ψ 0) (ψ 0) = -1 := by
    have hm := (TauCeti.mem_hyperboloid.mp hpr0.1).2; rw [TauCeti.minkowskiNormSq_def] at hm
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
  have hψ_self := fun v w ↦ snd_fderiv_lorentzForm_self hrc hψdiff (c := -1) (fun y hy ↦ by
    have hm := (TauCeti.mem_hyperboloid.mp (hψν y hy).1).2; rw [TauCeti.minkowskiNormSq_def] at hm
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith) v w
  have hψ_fst := hypBoundaryChart_ball_origin_fst hr₀ hδ hψν fun y hy s hs x hx ↦
    (hmem y hy s hs x hx).2
  let e0 : DeSitterAmbient n := (1, 0)
  have hz_deriv := fun v w ↦ fderiv_linear_comp_const_zero hrc hψdiff (TauCeti.lorentzForm e0)
    (fun y hy ↦ by rw [TauCeti.lorentzForm_apply, inner_zero_left, zero_sub, one_mul, hψ_fst y hy])
    v w
  have he0_ψ0 : TauCeti.lorentzForm e0 (ψ 0) = -Real.cosh r₀ := by
    rw [TauCeti.lorentzForm_apply, inner_zero_left, zero_sub, one_mul, hψ_fst 0 (mem_ball_self hrc)]
  have he0_decomp : e0 = Real.cosh r₀ • ψ 0 + TauCeti.lorentzForm e0 (ν 0) • ν 0 := by
    let d : DeSitterAmbient n := e0 - (Real.cosh r₀ • ψ 0 + TauCeti.lorentzForm e0 (ν 0) • ν 0)
    exact sub_eq_zero.mp (eq_zero_of_lorentzForm_orth_frame (a := ψ 0) (b := ν 0) (d := d)
      (F := fderiv ℝ ψ 0) hψ0_lor hpr0.2.1 hpr0.2.2.1 (fun v ↦ (hψ_self v v).1)
      (fun v ↦ by rw [TauCeti.lorentzForm_comm]; exact hpr0.2.2.2 v) hIso
      (by simp only [d, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
            hψ0_lor, TauCeti.lorentzForm_comm (ν 0) (ψ 0), hpr0.2.2.1, he0_ψ0]; ring)
      (by simp only [d, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
            hpr0.2.2.1, hpr0.2.1]; ring)
      (fun v ↦ by simp only [d, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply,
            smul_eq_mul, (hz_deriv v v).1, (hψ_self v v).1, TauCeti.lorentzForm_comm (ν 0),
            hpr0.2.2.2 v]; ring))
  have he0_ν0 : TauCeti.lorentzForm e0 (ν 0) = -Real.sinh r₀ := by
    have hsq : TauCeti.lorentzForm e0 (ν 0) ^ 2 = Real.sinh r₀ ^ 2 := by
      have h : TauCeti.lorentzForm e0 e0 = -1 := by
        rw [TauCeti.lorentzForm_apply, inner_zero_right]; norm_num
      rw [he0_decomp, lorentzForm_lin_comb_sq hψ0_lor hpr0.2.1 hpr0.2.2.1] at h
      linarith [Real.cosh_sq_sub_sinh_sq r₀]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exfalso
      have hν1 : (ν 0).1 = -Real.sinh r₀ := by
        have h1 := h; rw [TauCeti.lorentzForm_apply, inner_zero_left] at h1; linarith
      let s := min (δ / 2) (r₀ / 2)
      have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hr₀)
      have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hs_lt_r₀ : s < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
      let v := Real.cosh s • ψ 0 + Real.sinh s • ν 0
      have hv1 : v.1 = Real.cosh (r₀ - s) := by
        change Real.cosh s * (ψ 0).1 + Real.sinh s * (ν 0).1 = _
        rw [hψ_fst 0 (mem_ball_self hrc), hν1, Real.cosh_sub]; ring
      have hv_mem : v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) :=
        TauCeti.mem_hyperboloid.mpr ⟨hv1 ▸ Real.cosh_pos _, by
          have hl := lorentzForm_lin_comb_sq hψ0_lor hpr0.2.1 hpr0.2.2.1 (Real.cosh s) (Real.sinh s)
          rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hl
          rw [TauCeti.minkowskiNormSq_def]; linarith [Real.cosh_sq_sub_sinh_sq s]⟩
      have hxs_out : hypOfMem v hv_mem ∉ hypGeodesicBall HyperbolicSpace.origin r₀ := by
        rw [(hmem 0 (mem_ball_self hrc) s ⟨by linarith, hs_lt_δ⟩ _
          (coe_toHyperboloid_hypOfMem hv_mem)).2]; linarith
      apply hxs_out
      rw [hypGeodesicBall_origin_eq_preimage hr₀, mem_preimage, mem_closedBall, dist_zero_right,
        HyperbolicSpace.homeomorphEuclidean_apply, coe_toHyperboloid_hypOfMem hv_mem]
      have hm := (TauCeti.mem_hyperboloid.mp hv_mem).2; rw [TauCeti.minkowskiNormSq_def, hv1] at hm
      have hch_le : Real.cosh (r₀ - s) ≤ Real.cosh r₀ := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg hr₀.le]; linarith
      nlinarith [Real.cosh_sq_sub_sinh_sq r₀, Real.cosh_pos r₀, Real.cosh_pos (r₀ - s),
        norm_nonneg v.2]
    · exact h
  have hvel_eq :
      (Real.sinh r₀, (Real.cosh r₀ / Real.sinh r₀) • (p.toHyperboloid : DeSitterAmbient n).2) =
        (Real.sinh r₀)⁻¹ • (Real.cosh r₀ • ψ 0 - e0) := by
    apply Prod.ext
    · change Real.sinh r₀ = (Real.sinh r₀)⁻¹ * (Real.cosh r₀ * (ψ 0).1 - 1)
      rw [hψ_fst 0 (mem_ball_self hrc)]; field_simp [hsinh.ne']
      linarith [Real.cosh_sq_sub_sinh_sq r₀]
    · change (Real.cosh r₀ / Real.sinh r₀) • (p.toHyperboloid : DeSitterAmbient n).2 =
        (Real.sinh r₀)⁻¹ • (Real.cosh r₀ • (ψ 0).2 - 0)
      rw [hψ0, sub_zero, smul_smul, div_eq_inv_mul]
  rw [hvel_eq, map_smul, smul_apply, smul_eq_mul, map_sub, sub_apply, map_smul, smul_apply,
    smul_eq_mul, hpr0.2.2.1, he0_ν0]; field_simp [hsinh.ne']; ring

private lemma lorentzForm_ball_vel_hypUnitNormal {n : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {p : HypAmbient n}
    (hp : p ∈ frontier (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r₀)) :
    TauCeti.lorentzForm
      (Real.sinh r₀, (Real.cosh r₀ / Real.sinh r₀) • (p.toHyperboloid : DeSitterAmbient n).2)
      (hypUnitNormal (hypGeodesicBall HyperbolicSpace.origin r₀) p) = 1 := by
  classical
  have hEx : ∃ ψ ν, IsHypBoundaryChart (hypGeodesicBall HyperbolicSpace.origin r₀) p ψ ν :=
    (isSmoothHypDomain_geodesicBall HyperbolicSpace.origin hr₀).2.2 p hp
  have heq : hypUnitNormal (hypGeodesicBall HyperbolicSpace.origin r₀) p =
      hEx.choose_spec.choose 0 := by
    change (if h : ∃ ψ ν, IsHypBoundaryChart _ p ψ ν then h.choose_spec.choose 0 else 0) = _
    split_ifs; rfl
  rw [heq]
  exact lorentzForm_ball_vel_of_chart hr₀ hEx.choose_spec.choose_spec

private lemma isSmoothHypFamily_expandingBall {n : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let I : Set ℝ := Ioo (-(r₀ / 2)) (r₀ / 2)
    let K : ℝ → Set (HypAmbient n) :=
      fun t ↦ hypGeodesicBall HyperbolicSpace.origin (r₀ + t)
    let X : ℝ → DeSitterAmbient n → DeSitterAmbient n :=
      fun t v ↦ (Real.cosh (r₀ + t), (Real.sinh (r₀ + t) / Real.sinh r₀) • v.2)
    IsSmoothHypFamily I 0 K X := by
  intro I K X
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have hr_pos : ∀ t ∈ I, 0 < r₀ + t := fun t ht ↦ by linarith [ht.1]
  have hsinh0 : 0 < Real.sinh r₀ := Real.sinh_pos_iff.mpr hr₀
  have hK0 : K 0 = hypGeodesicBall HyperbolicSpace.origin r₀ := by simp [K]
  refine ⟨h0I, fun t ht ↦ isSmoothHypDomain_geodesicBall HyperbolicSpace.origin (hr_pos t ht),
    ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpc := (mem_frontier_hypGeodesicBall_origin_coords hr₀).mp (hK0 ▸ hp)
    exact Prod.ext (by simp [X, hpc.1]) (by simp [X, div_self hsinh0.ne'])
  · intro t ht
    have hrt := hr_pos t ht; have hsinht := Real.sinh_pos_iff.mpr hrt
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hpc := (mem_frontier_hypGeodesicBall_origin_coords hr₀).mp (hK0 ▸ hp)
      let w : DeSitterAmbient n := X t p.toHyperboloid
      have hw_n : ‖w.2‖ = Real.sinh (r₀ + t) := by
        dsimp only [w, X]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsinht.le hsinh0.le),
          hpc.2, div_mul_cancel₀ _ hsinh0.ne']
      have hw_m : w ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) :=
        TauCeti.mem_hyperboloid.mpr ⟨Real.cosh_pos _, by
          rw [TauCeti.minkowskiNormSq_def, hw_n]; dsimp only [w, X]
          linarith [Real.cosh_sq_sub_sinh_sq (r₀ + t)]⟩
      exact ⟨hypOfMem w hw_m, (mem_frontier_hypGeodesicBall_origin_coords hrt).mpr
        ⟨by simp [coe_toHyperboloid_hypOfMem hw_m, w, X],
          by rw [coe_toHyperboloid_hypOfMem hw_m]; exact hw_n⟩, coe_toHyperboloid_hypOfMem hw_m⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq
      have hpc := (mem_frontier_hypGeodesicBall_origin_coords hr₀).mp (hK0 ▸ hp)
      have hqc := (mem_frontier_hypGeodesicBall_origin_coords hr₀).mp (hK0 ▸ hq)
      exact Prod.ext (hpc.1.trans hqc.1.symm)
        (smul_right_injective _ (div_ne_zero hsinht.ne' hsinh0.ne') (congrArg Prod.snd heq))
    · rintro _ ⟨q, hq, rfl⟩
      have hqc := (mem_frontier_hypGeodesicBall_origin_coords hrt).mp hq
      let v : DeSitterAmbient n := (Real.cosh r₀,
        (Real.sinh r₀ / Real.sinh (r₀ + t)) • (q.toHyperboloid : DeSitterAmbient n).2)
      have hv_n : ‖v.2‖ = Real.sinh r₀ := by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hsinh0.le hsinht.le),
          hqc.2, div_mul_cancel₀ _ hsinht.ne']
      have hv_m : v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) :=
        TauCeti.mem_hyperboloid.mpr ⟨Real.cosh_pos _, by
          rw [TauCeti.minkowskiNormSq_def, hv_n]; dsimp only [v]
          linarith [Real.cosh_sq_sub_sinh_sq r₀]⟩
      refine ⟨v, ⟨hypOfMem v hv_m, hK0.symm ▸ (mem_frontier_hypGeodesicBall_origin_coords hr₀).mpr
        ⟨by simp [coe_toHyperboloid_hypOfMem hv_m, v],
          by rw [coe_toHyperboloid_hypOfMem hv_m]; exact hv_n⟩, coe_toHyperboloid_hypOfMem hv_m⟩,
        Prod.ext (by simp [X, hqc.1]) (by
          dsimp only [X, v]; rw [smul_smul, div_mul_div_cancel₀ hsinh0.ne', div_self hsinht.ne',
            one_smul])⟩
  · intro t _ p _
    exact (by fun_prop : ContDiff ℝ ⊤ fun q : ℝ × DeSitterAmbient n ↦
      (Real.cosh (r₀ + q.1), (Real.sinh (r₀ + q.1) / Real.sinh r₀) • q.2.2)).contDiffAt
  · intro t ht p _ ψ ν hc
    have hsinht := Real.sinh_pos_iff.mpr (hr_pos t ht)
    rcases hc with ⟨rc, hrc, δ, hδ, _, _, _, _, hψdiff, _, hψν, hIso, _, hmem⟩
    have hψ_fst := hypBoundaryChart_ball_origin_fst hr₀ hδ hψν fun y hy s hs x hx ↦ by
      rw [← hK0]; exact (hmem y hy s hs x hx).2
    have hψ_at : DifferentiableAt ℝ ψ 0 :=
      (hψdiff.differentiableOn (by simp)).differentiableAt (Metric.ball_mem_nhds 0 hrc)
    have hfst0 : ∀ v, (fderiv ℝ ψ 0 v).1 = 0 := fun v ↦ by
      simpa using (fderiv_linear_comp_const_zero hrc hψdiff
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanAmbient n)) hψ_fst v v).1
    let c : ℝ := Real.sinh (r₀ + t) / Real.sinh r₀
    have hXt : HasFDerivAt (X t) ((0 : DeSitterAmbient n →L[ℝ] ℝ).prod
        (c • ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n))) (ψ 0) :=
      (hasFDerivAt_const _ _).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanAmbient n)).hasFDerivAt.const_smul c)
    intro u₁ u₂ heq
    rw [(hXt.comp 0 hψ_at.hasFDerivAt).fderiv] at heq
    have h2 := congrArg Prod.snd heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_snd'] at h2
    have hψ_eq : fderiv ℝ ψ 0 u₁ = fderiv ℝ ψ 0 u₂ := Prod.ext
      ((hfst0 u₁).trans (hfst0 u₂).symm)
      (smul_right_injective _ (div_ne_zero hsinht.ne' hsinh0.ne') h2)
    have hsub : fderiv ℝ ψ 0 (u₁ - u₂) = 0 := by rw [map_sub, hψ_eq, sub_self]
    have h := hIso (u₁ - u₂) (u₁ - u₂)
    simp only [hsub, TauCeti.lorentzForm_apply, Prod.fst_zero, Prod.snd_zero, inner_zero_right,
      mul_zero, sub_self, real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))

private lemma expandingBall_cont_and_conv {n : ℕ} (hn : 1 ≤ n) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let I : Set ℝ := Ioo (-(r₀ / 2)) (r₀ / 2)
    let K : ℝ → Set (HypAmbient n) := fun t ↦ hypGeodesicBall HyperbolicSpace.origin (r₀ + t)
    ((∀ x ∈ interior (K 0), ∀ᶠ t in 𝓝[I] 0, x ∈ K t) ∧
      (∀ x ∈ (K 0)ᶜ, ∀ᶠ t in 𝓝[I] 0, x ∉ K t)) ∧
    ∀ t ∈ I, IsHypStrictConvex (K t) ∧ IsConnected (frontier (K t)) ∧
      (HyperbolicSpace.origin : HypAmbient n) ∈ interior (K t) := by
  intro I K
  have hr_pos : ∀ t ∈ I, 0 < r₀ + t := fun t ht ↦ by linarith [ht.1]
  have hsinh0 : 0 < Real.sinh r₀ := Real.sinh_pos_iff.mpr hr₀
  let e := HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)
  have hK0 : K 0 = hypGeodesicBall HyperbolicSpace.origin r₀ := by simp [K]
  have hcs : ContinuousAt (fun t : ℝ ↦ Real.sinh (r₀ + t)) 0 := by fun_prop
  refine ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [hK0, hypGeodesicBall_origin_eq_preimage hr₀, ← e.preimage_interior,
      interior_closedBall (0 : EuclideanAmbient n) hsinh0.ne', mem_preimage, mem_ball,
      dist_zero_right, HyperbolicSpace.homeomorphEuclidean_apply] at hx
    filter_upwards [(hcs.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simpa using hx)), self_mem_nhdsWithin] with t ht hti
    rw [show K t = hypGeodesicBall HyperbolicSpace.origin (r₀ + t) from rfl,
      hypGeodesicBall_origin_eq_preimage (hr_pos t hti), mem_preimage, mem_closedBall,
      dist_zero_right, HyperbolicSpace.homeomorphEuclidean_apply]; exact ht.le
  · rw [mem_compl_iff, hK0, hypGeodesicBall_origin_eq_preimage hr₀, mem_preimage, mem_closedBall,
      dist_zero_right, HyperbolicSpace.homeomorphEuclidean_apply, not_le] at hx
    filter_upwards [(hcs.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hx)), self_mem_nhdsWithin] with t ht hti
    rw [show K t = hypGeodesicBall HyperbolicSpace.origin (r₀ + t) from rfl,
      hypGeodesicBall_origin_eq_preimage (hr_pos t hti), mem_preimage, mem_closedBall,
      dist_zero_right, HyperbolicSpace.homeomorphEuclidean_apply, not_le]; exact ht
  · have hrt := hr_pos t ht; have hsp := Real.sinh_pos_iff.mpr hrt
    refine ⟨⟨isSmoothHypDomain_geodesicBall HyperbolicSpace.origin hrt, fun p hp i ↦ by
      rw [hypPrincipalCurvatures_geodesicBall HyperbolicSpace.origin hrt hp i]
      exact div_pos (Real.cosh_pos _) hsp⟩, ?_,
      Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hrt)⟩
    have hfr : frontier (K t) =
        e.symm '' Metric.sphere (0 : EuclideanAmbient n) (Real.sinh (r₀ + t)) := by
      rw [show K t = hypGeodesicBall HyperbolicSpace.origin (r₀ + t) from rfl,
        hypGeodesicBall_origin_eq_preimage hrt, ← e.preimage_frontier,
        frontier_closedBall (0 : EuclideanAmbient n) hsp.ne']
      exact (e.image_symm_eq_preimage _).symm
    have himg : (fun x : EuclideanAmbient n ↦ Real.sinh (r₀ + t) • x) ''
        Metric.sphere (0 : EuclideanAmbient n) 1 =
        Metric.sphere (0 : EuclideanAmbient n) (Real.sinh (r₀ + t)) := by
      ext y; simp only [mem_image, mem_sphere_zero_iff_norm]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, norm_smul, Real.norm_of_nonneg hsp.le, hx, mul_one],
        fun hy ↦ ⟨(Real.sinh (r₀ + t))⁻¹ • y, by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsp.le), hy, inv_mul_cancel₀ hsp.ne'],
          by rw [smul_smul, mul_inv_cancel₀ hsp.ne', one_smul]⟩⟩
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    rw [hfr, ← himg]
    exact ((TauCeti.isConnected_sphere_of_one_le (n := n) hn).image _
      (continuous_const_smul _).continuousOn).image _ e.symm.continuous.continuousOn

/-- **Moving geodesic-ball dual variation identity**: for every $n \ge 1$ and $r_0 > 0$, the
expanding hyperbolic geodesic ball family $K(t) = B_{r_0 + t}(e_0)$ on $I = (-r_0/2, r_0/2)$ at
$t_0 = 0$ forms a smooth strictly convex hyperbolic variation with connected boundary and
$e_0 \in \mathrm{int}(K_t)$, its polar dual radial height $\rho(t, \theta)$ forms a smooth de
Sitter family, and for every $0 \le k \le n$ the dual de Sitter and hyperbolic normal-speed
curvature-integral pairings coincide and are strictly positive. -/
theorem expandingGeodesicBall_hypDeSitterDual_variation {n : ℕ} (hn : 1 ≤ n) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    let I : Set ℝ := Ioo (-(r₀ / 2)) (r₀ / 2)
    let K : ℝ → Set (HypAmbient n) :=
      fun t ↦ hypGeodesicBall HyperbolicSpace.origin (r₀ + t)
    let X : ℝ → DeSitterAmbient n → DeSitterAmbient n :=
      fun t v ↦ (Real.cosh (r₀ + t), (Real.sinh (r₀ + t) / Real.sinh r₀) • v.2)
    let ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
      fun t θ ↦ deSitterRadialHeight (hypDeSitterDual (K t)) θ
    IsSmoothHypFamily I 0 K X ∧
    ((∀ x ∈ interior (K 0), ∀ᶠ t in 𝓝[I] 0, x ∈ K t) ∧
      (∀ x ∈ (K 0)ᶜ, ∀ᶠ t in 𝓝[I] 0, x ∉ K t)) ∧
    (∀ t ∈ I, IsHypStrictConvex (K t) ∧ IsConnected (frontier (K t)) ∧
      (HyperbolicSpace.origin : HypAmbient n) ∈ interior (K t)) ∧
    IsSmoothDeSitterFamily I ρ ∧
    ∀ k : ℕ, k ≤ n →
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        normElemSymm (n - k)
            (deSitterPrincipalCurvatures (hypDeSitterDual (K 0)) θ) *
          (derivWithin (fun t ↦ ρ t θ) I 0 * Real.cosh (ρ 0 θ) ^ n)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      (∫ p in frontier (K 0),
        normElemSymm k (hypPrincipalCurvatures (K 0) p) *
          TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I 0)
            (hypUnitNormal (K 0) p)
        ∂(μHE[n] : Measure (HypAmbient n))) ∧
      0 < ∫ p in frontier (K 0),
        normElemSymm k (hypPrincipalCurvatures (K 0) p) *
          TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I 0)
            (hypUnitNormal (K 0) p)
        ∂(μHE[n] : Measure (HypAmbient n)) := by
  intro I K X ρ
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have hr_pos : ∀ t ∈ I, 0 < r₀ + t := fun t ht ↦ by linarith [ht.1]
  have hsinh0 : 0 < Real.sinh r₀ := Real.sinh_pos_iff.mpr hr₀
  have huniq : UniqueDiffWithinAt ℝ I 0 := isOpen_Ioo.uniqueDiffWithinAt h0I
  have hK0 : K 0 = hypGeodesicBall HyperbolicSpace.origin r₀ := by simp [K]
  obtain ⟨hcont, hconv⟩ := expandingBall_cont_and_conv hn hr₀
  have hρ_eq : ∀ t ∈ I, ∀ θ, ρ t θ = r₀ + t := fun t ht θ ↦ by
    dsimp only [ρ, K]
    rw [hypDeSitterDual_geodesicBall_origin n (hr_pos t ht).le, deSitterCoordSlabConst_def,
      deSitterRadialHeight_coordSlab (fun _ ↦ (hr_pos t ht).le)]
  have hds_fam : IsSmoothDeSitterFamily I ρ := by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · refine ((contDiffOn_const (c := r₀)).add contDiffOn_fst).congr fun q hq ↦ ?_
      change sphereRadialExt (ρ q.1) q.2 = r₀ + q.1
      rw [sphereRadialExt_def]
      split_ifs with h
      · exact absurd h hq.2
      · exact hρ_eq q.1 hq.1 _
    · have hfun : ρ t = fun _ ↦ r₀ + t := funext (hρ_eq t ht)
      rw [hfun]; exact isSmoothDeSitterGraph_const (hr_pos t ht)
  refine ⟨isSmoothHypFamily_expandingBall hr₀, hcont, hconv, hds_fam, fun k hk ↦ ?_⟩
  have hadd : HasDerivAt (fun t : ℝ ↦ r₀ + t) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) r₀).add (hasDerivAt_id (0 : ℝ))).congr_deriv (zero_add 1)
  have hdρ : ∀ θ, derivWithin (fun t ↦ ρ t θ) I 0 = 1 := fun θ ↦ by
    have hhd : HasDerivWithinAt (fun t ↦ ρ t θ) 1 I 0 :=
      hadd.hasDerivWithinAt.congr (fun t ht ↦ hρ_eq t ht θ) (hρ_eq 0 h0I θ)
    exact hhd.derivWithin huniq
  have hdX : ∀ p : HypAmbient n, derivWithin (fun t ↦ X t p.toHyperboloid) I 0 =
      (Real.sinh r₀, (Real.cosh r₀ / Real.sinh r₀) • (p.toHyperboloid : DeSitterAmbient n).2) := by
    intro p
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cosh (r₀ + t)) (Real.sinh r₀) 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh (r₀ + 0)).comp 0 hadd
    have h2 : HasDerivAt (fun t : ℝ ↦ (Real.sinh (r₀ + t) / Real.sinh r₀) •
        (p.toHyperboloid : DeSitterAmbient n).2)
        ((Real.cosh r₀ / Real.sinh r₀) • (p.toHyperboloid : DeSitterAmbient n).2) 0 := by
      simpa [Function.comp_def] using
        (((Real.hasDerivAt_sinh (r₀ + 0)).comp 0 hadd).div_const (Real.sinh r₀)).smul_const
          (p.toHyperboloid : DeSitterAmbient n).2
    have hprod : HasDerivAt (fun t ↦ X t p.toHyperboloid)
        (Real.sinh r₀, (Real.cosh r₀ / Real.sinh r₀) • (p.toHyperboloid : DeSitterAmbient n).2) 0 :=
      hasDerivAt_iff_hasFDerivAt.mpr (by
        convert h1.hasFDerivAt.prodMk h2.hasFDerivAt using 1
        ext <;> simp)
    exact hprod.hasDerivWithinAt.derivWithin huniq
  have hRHS : (∫ p in frontier (K 0),
      normElemSymm k (hypPrincipalCurvatures (K 0) p) *
        TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I 0)
          (hypUnitNormal (K 0) p)
      ∂(μHE[n] : Measure (HypAmbient n))) =
      TauCeti.roundSphereVolume n * (Real.sinh r₀ ^ (n - k) * Real.cosh r₀ ^ k) := by
    have hcongr : (∫ p in frontier (K 0),
        normElemSymm k (hypPrincipalCurvatures (K 0) p) *
          TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I 0)
            (hypUnitNormal (K 0) p) ∂(μHE[n] : Measure (HypAmbient n))) =
        hypCurvIntegral k (K 0) := by
      rw [hypCurvIntegral_def]
      exact setIntegral_congr_fun measurableSet_frontier fun p hp ↦ by
        rw [hdX p, hK0, lorentzForm_ball_vel_hypUnitNormal hr₀ (hK0 ▸ hp), mul_one]
    rw [hcongr, hK0, hypCurvIntegral_geodesicBall hn hk HyperbolicSpace.origin hr₀]
  have hLHS : (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      normElemSymm (n - k) (deSitterPrincipalCurvatures (hypDeSitterDual (K 0)) θ) *
        (derivWithin (fun t ↦ ρ t θ) I 0 * Real.cosh (ρ 0 θ) ^ n)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
      TauCeti.roundSphereVolume n * (Real.sinh r₀ ^ (n - k) * Real.cosh r₀ ^ k) := by
    have hcongr : ∀ θ,
        normElemSymm (n - k) (deSitterPrincipalCurvatures (hypDeSitterDual (K 0)) θ) *
          (derivWithin (fun t ↦ ρ t θ) I 0 * Real.cosh (ρ 0 θ) ^ n) =
        Real.sinh r₀ ^ (n - k) * Real.cosh r₀ ^ k := fun θ ↦ by
      rw [hdρ θ, hρ_eq 0 h0I θ, add_zero, one_mul, hK0,
        hypDeSitterDual_geodesicBall_origin n hr₀.le,
        show deSitterPrincipalCurvatures (deSitterCoordSlabConst n r₀) θ = fun _ ↦ Real.tanh r₀ from
          funext fun i ↦ deSitterPrincipalCurvatures_coordSlabConst n hr₀.le θ i,
        normElemSymm_const (Nat.sub_le n k), Real.tanh_eq_sinh_div_cosh, div_pow,
        show Real.cosh r₀ ^ n = Real.cosh r₀ ^ (n - k) * Real.cosh r₀ ^ k by
          rw [← pow_add, Nat.sub_add_cancel hk]]
      field_simp [(Real.cosh_pos r₀).ne']
    simp_rw [hcongr]
    rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal n]
  exact ⟨hLHS.trans hRHS.symm, hRHS ▸ mul_pos (TauCeti.roundSphereVolume_pos n)
    (mul_pos (pow_pos hsinh0 _) (pow_pos (Real.cosh_pos r₀) _))⟩

end PaperLib.SpaceForm
