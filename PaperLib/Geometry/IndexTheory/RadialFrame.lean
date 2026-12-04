/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.FormWeitzenbock
public import TauCeti.Analysis.ODE.SmoothParameter
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radially Parallel Orthonormal Frame and 1-Jet of Connection Forms

On a normal neighbourhood `exp_p '' U` centred at `p : M`, parallel transport of an orthonormal
basis `b` of `T_p M` along radial geodesics defines a canonical orthonormal frame
`radialParallelFrame h b`. Using `ODE.exists_contDiffOn_picard_solution`, we prove that this frame
is `C^∞` on a shrunk normal ball `exp_p '' Metric.ball 0 r₁`, and establish its radial gauge
condition, vanishing connection at `p`, and 1-jet
`∂_k ω_{l, j, a}(0) = (1 / 2) R_{k, l, j, a}(p)`.

## Main declarations

- `TauCeti.radialParallelCoeff`, `TauCeti.radialParallelFrame`: radial parallel transport
  propagator and radially parallel orthonormal frame on a normal neighbourhood.
- `TauCeti.exists_isLocalFrameOn_radialParallelFrame`: `C^∞` smoothness on a normal ball.
- `TauCeti.radialParallelFrame_radial_gauge`, `TauCeti.frameConn_radialParallelFrame_self`,
  `TauCeti.fderiv_frameConn_radialParallelFrame_zero`: radial gauge, 0-jet, and 1-jet of the
  connection 1-form.
-/

public section

noncomputable section

open Bundle Finset Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace TauCeti

/-! ### 1. Skew-symmetric ODE uniqueness and radially parallel orthonormal frame -/

section RadialParallelFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem eq_zero_of_hasDerivAt_skew {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] {A : ℝ → P →L[ℝ] P} {y : ℝ → P} {b : ℝ}
    (hcont : ContinuousOn y (Icc 0 b))
    (hskew : ∀ t ∈ Ioo 0 b, ∀ x : P, ⟪x, A t x⟫_ℝ = 0)
    (hderiv : ∀ t ∈ Ioo 0 b, HasDerivAt y (A t (y t)) t) (h0 : y 0 = 0) :
    ∀ t ∈ Icc 0 b, y t = 0 := by
  intro t ht
  by_cases ht0 : t = 0
  · rw [ht0, h0]
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let φ : ℝ → ℝ := fun s ↦ ⟪y s, y s⟫_ℝ
    have hφc : ContinuousOn φ (Icc 0 t) :=
      (hcont.mono (Icc_subset_Icc_right ht.2)).inner (hcont.mono (Icc_subset_Icc_right ht.2))
    have hφd : ∀ s ∈ Ioo 0 t, HasDerivAt φ 0 s := fun s hs ↦ by
      have hs' : s ∈ Ioo 0 b := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      have hd := (hderiv s hs').inner ℝ (hderiv s hs')
      have hzero : ⟪y s, A s (y s)⟫_ℝ + ⟪A s (y s), y s⟫_ℝ = 0 := by
        rw [real_inner_comm (y s) (A s (y s)), hskew s hs' (y s), add_zero]
      exact hd.congr_deriv hzero
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) htpos hφc hφd
    have hφ0 : φ 0 = 0 := by simp [φ, h0]
    rw [hφ0, sub_zero, sub_zero] at hc
    have hφt : φ t = 0 := by
      have hne : t ≠ 0 := ne_of_gt htpos
      exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
    exact inner_self_eq_zero.mp hφt

omit [I.Boundaryless] [T2Space M] in
private theorem normalFrameConnectionOperator_skew {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (v : TangentSpace I p) {q : M} (hq : q ∈ riemannianExp I M p '' U) (x : TangentSpace I p) :
    ⟪x, b.normalFrameConnectionOperator (U := U) v q x⟫_ℝ = 0 := by
  have hexp : ⟪x, b.normalFrameConnectionOperator (U := U) v q x⟫_ℝ =
      ∑ i : Fin n, ⟪b i, x⟫_ℝ *
        ∑ j : Fin n, b.normalFrameConnectionCoefficient (U := U) v i j q * ⟪b j, x⟫_ℝ := by
    calc ⟪x, b.normalFrameConnectionOperator (U := U) v q x⟫_ℝ
        = ⟪∑ i : Fin n, ⟪b i, x⟫_ℝ • b i,
            b.normalFrameConnectionOperator (U := U) v q x⟫_ℝ := by
            rw [b.sum_repr' x]
      _ = ∑ i : Fin n, ⟪b i, x⟫_ℝ *
            ∑ j : Fin n,
              b.normalFrameConnectionCoefficient (U := U) v i j q * ⟪b j, x⟫_ℝ := by
            rw [sum_inner]
            simp_rw [real_inner_smul_left, b.inner_normalFrameConnectionOperator]
  rw [hexp]
  have h1 : (∑ i : Fin n, ⟪b i, x⟫_ℝ *
        ∑ j : Fin n, b.normalFrameConnectionCoefficient (U := U) v i j q * ⟪b j, x⟫_ℝ) =
      ∑ i : Fin n, ∑ j : Fin n,
        b.normalFrameConnectionCoefficient (U := U) v i j q *
          (⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  have hneg : (∑ i : Fin n, ∑ j : Fin n,
        b.normalFrameConnectionCoefficient (U := U) v i j q *
          (⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ)) =
      -(∑ i : Fin n, ∑ j : Fin n,
        b.normalFrameConnectionCoefficient (U := U) v i j q *
          (⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ)) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have hswap := h.normalFrameConnectionCoefficient_add_swap b v j i hq
    have hji : b.normalFrameConnectionCoefficient (U := U) v j i q =
        -b.normalFrameConnectionCoefficient (U := U) v i j q := by linarith
    rw [hji]; ring
  linarith

omit [I.Boundaryless] [T2Space M] in
private theorem normalFrameConnectionOperator_eq_sum {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (v : TangentSpace I p) (q : M) :
    b.normalFrameConnectionOperator (U := U) v q =
      ∑ i : Fin n, ⟪b i, v⟫_ℝ • b.normalFrameConnectionOperator (U := U) (b i) q := by
  have hsum : ∀ (s : Finset (Fin n)) (c : Fin n → ℝ),
      b.normalFrameConnectionOperator (U := U) (∑ i ∈ s, c i • b i) q =
        ∑ i ∈ s, c i • b.normalFrameConnectionOperator (U := U) (b i) q := by
    intro s c
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons, b.normalFrameConnectionOperator_add,
        b.normalFrameConnectionOperator_smul, ih]
  conv_lhs => rw [← b.sum_repr' v]
  exact hsum Finset.univ (fun i ↦ ⟪b i, v⟫_ℝ)

/-- The radial parallel transport coefficient propagator from `p` to `exp_p v` in the normal
orthonormal frame associated to `b`. -/
def radialParallelCoeff {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (v : TangentSpace I p) : TangentSpace I p →L[ℝ] TangentSpace I p := by
  classical
  exact if hv : v ∈ U then
    h.radialParallelCoefficients b v zero_le_one (fun _ ht ↦ h.smul_mem hv ht.1 ht.2) 1
  else 1

/-- The canonical radially parallel orthonormal frame obtained by parallel transporting `b` along
radial geodesics from `p` across `exp_p '' U`. -/
def radialParallelFrame {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (a : Fin n) (q : M) : TangentSpace I q :=
  b.normalFrameExpansion (U := U) q
    (radialParallelCoeff h b (riemannianLog I M p U q) (b a))

theorem radialParallelFrame_def {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (a : Fin n) (q : M) :
    radialParallelFrame h b a q =
      b.normalFrameExpansion (U := U) q
        (radialParallelCoeff h b (riemannianLog I M p U q) (b a)) := by rfl

/-- Scaling invariance of the radial parallel propagator: for `v ∈ U` and `s ∈ [0, 1]`,
`radialParallelCoeff h b (s • v)` equals the propagator along `v` evaluated at time `s`. -/
theorem radialParallelCoeff_smul {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {v : TangentSpace I p} (hv : v ∈ U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    radialParallelCoeff h b (s • v) =
      h.radialParallelCoefficients b v zero_le_one (fun _ ht ↦ h.smul_mem hv ht.1 ht.2) s := by
  have hsv : s • v ∈ U := h.smul_mem hv hs.1 hs.2
  rw [radialParallelCoeff, dite_eq_left hsv]
  ext a
  let y₁ : ℝ → TangentSpace I p := fun t ↦
    h.radialParallelCoefficients b (s • v) zero_le_one (fun _ ht ↦ h.smul_mem hsv ht.1 ht.2) t a
  let y₂ : ℝ → TangentSpace I p := fun t ↦
    h.radialParallelCoefficients b v zero_le_one (fun _ ht ↦ h.smul_mem hv ht.1 ht.2) (t * s) a
  have hy₁_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt y₁ ((-b.normalFrameConnectionOperator (U := U) (s • v)
        (riemannianExp I M p (t • (s • v)))) (y₁ t)) t := fun t ht ↦
    (h.hasDerivAt_radialParallelCoefficients_apply b (s • v) zero_le_one
      (fun _ hr ↦ h.smul_mem hsv hr.1 hr.2) a ht).congr_deriv (by rw [neg_apply])
  have hy₂_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt y₂ ((-b.normalFrameConnectionOperator (U := U) (s • v)
        (riemannianExp I M p (t • (s • v)))) (y₂ t)) t := fun t ht ↦ by
    have hts : t * s ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 hs.1, by
        calc t * s ≤ 1 * 1 := mul_le_mul ht.2 hs.2 hs.1 zero_le_one
          _ = 1 := one_mul 1⟩
    have hinner := h.hasDerivAt_radialParallelCoefficients_apply b v zero_le_one
      (fun _ hr ↦ h.smul_mem hv hr.1 hr.2) a hts
    have hmul : HasDerivAt (fun r : ℝ ↦ r * s) s t := by
      simpa using (hasDerivAt_id t).mul_const s
    have hcomp := hinner.scomp t hmul
    have heq_rhs : s • (-b.normalFrameConnectionOperator (U := U) v
          (riemannianExp I M p ((t * s) • v)) (y₂ t)) =
        (-b.normalFrameConnectionOperator (U := U) (s • v)
          (riemannianExp I M p (t • (s • v)))) (y₂ t) := by
      rw [smul_neg, ← smul_apply, ← b.normalFrameConnectionOperator_smul,
        mul_smul, neg_apply]
    exact hcomp.congr_deriv heq_rhs
  have hy₁_c : ContinuousOn y₁ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hy₁_d t ht).continuousAt.continuousWithinAt
  have hy₂_c : ContinuousOn y₂ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hy₂_d t ht).continuousAt.continuousWithinAt
  have hzero := eq_zero_of_hasDerivAt_skew (b := 1)
    (y := fun t ↦ y₁ t - y₂ t)
    (A := fun t ↦ -b.normalFrameConnectionOperator (U := U) (s • v)
      (riemannianExp I M p (t • (s • v))))
    (hy₁_c.sub hy₂_c)
    (fun t ht x ↦ by
      have ht' : t • (s • v) ∈ U := h.smul_mem hsv ht.1.le ht.2.le
      simp only [neg_apply, inner_neg_right, neg_eq_zero]
      exact normalFrameConnectionOperator_skew h b (s • v) (mem_image_of_mem _ ht') x)
    (fun t ht ↦ ((hy₁_d t ⟨ht.1.le, ht.2.le⟩).sub
      (hy₂_d t ⟨ht.1.le, ht.2.le⟩)).congr_deriv (map_sub _ _ _).symm)
    (by simp [y₁, y₂])
    1 ⟨zero_le_one, le_rfl⟩
  have h1 : y₁ 1 = y₂ 1 := sub_eq_zero.mp hzero
  simpa only [y₁, y₂, one_mul] using h1

/-- At the origin, the radial parallel propagator is the identity. -/
@[simp]
theorem radialParallelCoeff_zero {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    radialParallelCoeff h b 0 = 1 := by
  have h0 := radialParallelCoeff_smul h b h.zero_mem ⟨le_rfl, zero_le_one⟩
  simpa using h0

/-- At the base point `p`, `radialParallelFrame h b` recovers the initial basis `b`. -/
@[simp]
theorem radialParallelFrame_self {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (a : Fin n) :
    radialParallelFrame h b a p = b a := by
  rw [radialParallelFrame_def, h.riemannianLog_self, radialParallelCoeff_zero,
    one_apply_eq_self, h.normalFrameExpansion_self]

/-- Evaluating `radialParallelFrame` at `exp_p (s • v)` recovers `radialParallelLinearMap`. -/
theorem radialParallelFrame_riemannianExp_smul {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {v : TangentSpace I p} (hv : v ∈ U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a : Fin n) :
    radialParallelFrame h b a (riemannianExp I M p (s • v)) =
      h.radialParallelLinearMap b v zero_le_one (fun _ ht ↦ h.smul_mem hv ht.1 ht.2) s (b a) := by
  rw [radialParallelFrame_def, h.riemannianLog_riemannianExp (h.smul_mem hv hs.1 hs.2),
    radialParallelCoeff_smul h b hv hs, IsNormalDomain.radialParallelLinearMap_apply]

/-- `radialParallelFrame h b` is orthonormal at every point of `exp_p '' U`. -/
theorem orthonormal_radialParallelFrame {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {q : M} (hq : q ∈ riemannianExp I M p '' U) :
    Orthonormal ℝ (fun a : Fin n ↦ radialParallelFrame h b a q) := by
  obtain ⟨v, hv, rfl⟩ := hq
  rw [orthonormal_iff_ite]
  intro i j
  have h1 : ∀ a : Fin n,
      radialParallelFrame h b a (riemannianExp I M p ((1 : ℝ) • v)) =
        b.normalFrameExpansion (U := U) (riemannianExp I M p ((1 : ℝ) • v))
          (h.radialParallelCoefficients b v zero_le_one
            (fun _ ht ↦ h.smul_mem hv ht.1 ht.2) 1 (b a)) := fun a ↦ by
    rw [radialParallelFrame_riemannianExp_smul h b hv ⟨zero_le_one, le_rfl⟩ a,
      IsNormalDomain.radialParallelLinearMap_apply]
  have h2 := h.inner_radialParallel b v zero_lt_one (fun _ ht ↦ h.smul_mem hv ht.1 ht.2)
    ⟨le_rfl, zero_le_one⟩ (b i) (b j) ⟨zero_le_one, le_rfl⟩
  rw [← h1 i, ← h1 j, one_smul] at h2
  rw [h2]
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-- Radial velocity identity: `d(exp_p)_v v = ∑ a, ⟪b a, v⟫ • F_a(exp_p v)`. -/
theorem mfderiv_riemannianExp_self_eq_sum_radialParallelFrame {n : ℕ} {p : M}
    {U : Set (TangentSpace I p)} (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) {v : TangentSpace I p} (hv : v ∈ U) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v =
      ∑ a : Fin n, ⟪b a, v⟫_ℝ • radialParallelFrame h b a (riemannianExp I M p v) := by
  have hrad := h.radialParallelLinearMap_radial b v zero_lt_one
    (fun _ ht ↦ h.smul_mem hv ht.1 ht.2) ⟨le_rfl, zero_le_one⟩ (t := 1)
    ⟨zero_le_one, le_rfl⟩
  rw [h.curveVelocity_riemannianExp_smul_eq_normalCoordinateField (by simpa using hv),
    one_smul, h.normalCoordinateField_riemannianExp hv] at hrad
  rw [← hrad]
  let L := h.radialParallelLinearMap b v zero_le_one (fun _ ht ↦ h.smul_mem hv ht.1 ht.2) 1
  have hLv : L v = ∑ a : Fin n, ⟪b a, v⟫_ℝ • L (b a) := by
    have h1 := (congrArg L (b.sum_repr' v)).symm
    rw [map_sum] at h1
    exact h1.trans (sum_congr rfl fun a _ ↦ map_smul L _ _)
  refine hLv.trans (sum_congr rfl fun a _ ↦ ?_)
  congr 1
  have hba := (radialParallelFrame_riemannianExp_smul h b hv ⟨zero_le_one, le_rfl⟩ a).symm
  rw [one_smul] at hba
  exact hba

/-- **Smoothness of radial parallel transport on a shrunk normal ball**: using the autonomous
Picard smooth-parameter theorem, `radialParallelCoeff h b` is `C^∞` on `Metric.ball 0 r₁` for
some `0 < r₁` with `Metric.ball 0 r₁ ⊆ U`. -/
theorem exists_contDiffOn_radialParallelCoeff {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ Metric.ball (0 : TangentSpace I p) r₁ ⊆ U ∧
      ContDiffOn ℝ ∞ (radialParallelCoeff h b) (Metric.ball 0 r₁) := by
  let P := TangentSpace I p
  let F := P × (P →L[ℝ] P)
  let s : Set (P × F) := Set.univ ×ˢ (U ×ˢ Set.univ)
  let f : P × F → F := fun x ↦
    (x.1, -(b.normalFrameConnectionOperator (U := U) x.1 (riemannianExp I M p x.2.1)).comp x.2.2)
  have hs : IsOpen s := isOpen_univ.prod (h.isOpen.prod isOpen_univ)
  have hbase : ((0 : P), ((0 : P), (1 : P →L[ℝ] P))) ∈ s := ⟨trivial, h.zero_mem, trivial⟩
  have hA_cd : ∀ i : Fin n,
      ContDiffOn ℝ ∞ (fun w : P ↦
        b.normalFrameConnectionOperator (U := U) (b i) (riemannianExp I M p w)) U := fun i ↦ by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (h.contMDiffOn_normalFrameConnectionOperator b (b i)).comp
      ((contMDiffOn_riemannianExp p).mono h.subset_expDomain)
      (fun w hw ↦ mem_image_of_mem _ hw)
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) f s := by
    have hinf : (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = ∞ := by simp
    have hf_inf : ContDiffOn ℝ ∞ f s := by
      refine contDiffOn_fst.prodMk ?_
      have hA_joint : ContDiffOn ℝ ∞
          (fun x : P × F ↦
            b.normalFrameConnectionOperator (U := U) x.1 (riemannianExp I M p x.2.1)) s := by
        have hsum : (fun x : P × F ↦
              b.normalFrameConnectionOperator (U := U) x.1 (riemannianExp I M p x.2.1)) =
            fun x ↦ ∑ i : Fin n, ⟪b i, x.1⟫_ℝ •
              b.normalFrameConnectionOperator (U := U) (b i) (riemannianExp I M p x.2.1) := by
          funext x; exact normalFrameConnectionOperator_eq_sum b x.1 _
        rw [hsum]
        refine ContDiffOn.sum fun i _ ↦ ?_
        have h1 : ContDiffOn ℝ ∞ (fun x : P × F ↦ ⟪b i, x.1⟫_ℝ) s :=
          ((innerSL ℝ (b i)).contDiff.comp contDiff_fst).contDiffOn
        have h2 : ContDiffOn ℝ ∞
            (fun x : P × F ↦
              b.normalFrameConnectionOperator (U := U) (b i) (riemannianExp I M p x.2.1)) s :=
          (hA_cd i).comp (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _))
            (fun x hx ↦ hx.2.1)
        exact h1.smul h2
      exact hA_joint.neg.clm_comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _))
    exact hf_inf.of_le (by simp)
  have hzero : ∀ᶠ y in 𝓝 ((0 : P), (1 : P →L[ℝ] P)), f (0, y) = 0 :=
    Filter.Eventually.of_forall fun y ↦ Prod.ext rfl (by simp [f])
  obtain ⟨γ, W, hWopen, h0W, hγ_cd, _, hprop⟩ :=
    ODE.exists_contDiffOn_picard_solution (n := (⊤ : ℕ∞)) f (0 : P)
      ((0 : P), (1 : P →L[ℝ] P)) hs hbase hf hzero
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.isOpen_iff.mp (hWopen.inter h.isOpen) 0 ⟨h0W, h.zero_mem⟩
  refine ⟨r₀ / 2, half_pos hr₀,
    (Metric.ball_subset_ball (by linarith)).trans (hball₀.trans inter_subset_right), ?_⟩
  let evalHalf : C(Icc (0 : ℝ) 1, F) →L[ℝ] P →L[ℝ] P :=
    (ContinuousLinearMap.snd ℝ P (P →L[ℝ] P)).comp
      (ContinuousMap.evalCLM ℝ (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
  have hΦ_cd : ContDiffOn ℝ ∞ (fun v : P ↦ evalHalf (γ ((2 : ℝ) • v)))
      (Metric.ball 0 (r₀ / 2)) := by
    have hγ_inf : ContDiffOn ℝ ∞ γ W := hγ_cd.of_le (by simp)
    have hmaps : MapsTo (fun v : P ↦ (2 : ℝ) • v) (Metric.ball 0 (r₀ / 2)) W :=
      fun v hv ↦ by
        apply (hball₀ _).1
        rw [Metric.mem_ball, dist_zero_right] at hv ⊢
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
    exact evalHalf.contDiff.comp_contDiffOn
      (hγ_inf.comp (contDiff_const.smul contDiff_id).contDiffOn hmaps)
  refine hΦ_cd.congr fun v hv ↦ ?_
  have h2v_ball : (2 : ℝ) • v ∈ Metric.ball 0 r₀ := by
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h2vW : (2 : ℝ) • v ∈ W := (hball₀ h2v_ball).1
  have h2vU : (2 : ℝ) • v ∈ U := (hball₀ h2v_ball).2
  have hp := hprop ((2 : ℝ) • v) h2vW
  have hfst : ∀ t : Icc (0 : ℝ) 1,
      (γ ((2 : ℝ) • v) t).1 = (t : ℝ) • ((2 : ℝ) • v) := by
    intro t
    have hpic := congrArg Prod.fst (hp.2.1 t)
    have hfst_int : (∫ r in (0 : ℝ)..t, f ((2 : ℝ) • v, γ ((2 : ℝ) • v)
          (projIcc 0 1 zero_le_one r))).1 =
        ∫ r in (0 : ℝ)..t, ((2 : ℝ) • v) := by
      have hint : IntervalIntegrable
          (fun r : ℝ ↦ f ((2 : ℝ) • v, γ ((2 : ℝ) • v) (projIcc 0 1 zero_le_one r)))
          MeasureTheory.volume (0 : ℝ) t :=
        (hf.continuousOn.comp_continuous (by fun_prop) (fun r ↦ hp.1 _)).intervalIntegrable _ _
      exact ((ContinuousLinearMap.fst ℝ P (P →L[ℝ] P)).intervalIntegral_comp_comm hint).symm
    rw [Prod.fst_add, hfst_int, intervalIntegral.integral_const, sub_zero, zero_add] at hpic
    exact hpic
  have hv_eq : radialParallelCoeff h b v =
      h.radialParallelCoefficients b ((2 : ℝ) • v) zero_le_one
        (fun _ ht ↦ h.smul_mem h2vU ht.1 ht.2) (1 / 2) := by
    have hsm := radialParallelCoeff_smul h b h2vU (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using hsm
  rw [hv_eq]
  ext a
  let Y : ℝ → P := fun t ↦ (γ ((2 : ℝ) • v) (projIcc 0 1 zero_le_one t)).2 a
  let Z : ℝ → P := fun t ↦
    h.radialParallelCoefficients b ((2 : ℝ) • v) zero_le_one
      (fun _ ht ↦ h.smul_mem h2vU ht.1 ht.2) t a
  have hY0 : Y 0 = a := by
    have hpic0 := congrArg (fun z : F ↦ z.2 a) (hp.2.1 ⟨0, le_rfl, zero_le_one⟩)
    simp only [intervalIntegral.integral_same, add_zero, one_apply_eq_self] at hpic0
    change (γ ((2 : ℝ) • v) (projIcc 0 1 zero_le_one 0)).2 a = a
    rwa [projIcc_left zero_le_one]
  have hZ0 : Z 0 = a := by simp [Z]
  have hYcont : ContinuousOn Y (Icc 0 1) := by
    have h1 : Continuous (fun t : ℝ ↦ γ ((2 : ℝ) • v) (projIcc 0 1 zero_le_one t)) :=
      (γ ((2 : ℝ) • v)).continuous.comp continuous_projIcc
    exact ((ContinuousLinearMap.apply ℝ P a).continuous.comp
      (continuous_snd.comp h1)).continuousOn
  have hZcont : ContinuousOn Z (Icc 0 1) :=
    ((ContinuousLinearMap.apply ℝ P a).continuous.comp
      (h.contDiff_radialParallelCoefficients b ((2 : ℝ) • v) zero_le_one
        (fun _ ht ↦ h.smul_mem h2vU ht.1 ht.2)).continuous).continuousOn
  have hYd : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt Y ((-b.normalFrameConnectionOperator (U := U) ((2 : ℝ) • v)
        (riemannianExp I M p (t • ((2 : ℝ) • v)))) (Y t)) t := fun t ht ↦ by
    have hd := hp.2.2.1 t ht
    have hclm := ((ContinuousLinearMap.apply ℝ P a).comp
      (ContinuousLinearMap.snd ℝ P (P →L[ℝ] P))).hasFDerivAt.comp_hasDerivAt t hd
    have hpt : (γ ((2 : ℝ) • v) (projIcc 0 1 zero_le_one t)).1 = t • ((2 : ℝ) • v) := by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      simpa only [projIcc_of_mem zero_le_one ht'] using hfst ⟨t, ht'⟩
    refine hclm.congr_deriv ?_
    change ((-b.normalFrameConnectionOperator (U := U) ((2 : ℝ) • v)
      (riemannianExp I M p (γ ((2 : ℝ) • v) (projIcc 0 1 zero_le_one t)).1)).comp
        (γ ((2 : ℝ) • v) (projIcc 0 1 zero_le_one t)).2) a = _
    rw [hpt, ContinuousLinearMap.comp_apply]
  have hZd : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt Z ((-b.normalFrameConnectionOperator (U := U) ((2 : ℝ) • v)
        (riemannianExp I M p (t • ((2 : ℝ) • v)))) (Z t)) t := fun t ht ↦ by
    have hd := h.hasDerivAt_radialParallelCoefficients_apply b ((2 : ℝ) • v) zero_le_one
      (fun _ hr ↦ h.smul_mem h2vU hr.1 hr.2) a ⟨ht.1.le, ht.2.le⟩
    exact hd.congr_deriv (by rw [neg_apply])
  have heq := eq_zero_of_hasDerivAt_skew (b := 1)
    (y := fun t ↦ Y t - Z t)
    (A := fun t ↦ -b.normalFrameConnectionOperator (U := U) ((2 : ℝ) • v)
      (riemannianExp I M p (t • ((2 : ℝ) • v))))
    (hYcont.sub hZcont)
    (fun t ht x ↦ by
      have ht' : t • ((2 : ℝ) • v) ∈ U := h.smul_mem h2vU ht.1.le ht.2.le
      simp only [neg_apply, inner_neg_right, neg_eq_zero]
      exact normalFrameConnectionOperator_skew h b ((2 : ℝ) • v) (mem_image_of_mem _ ht') x)
    (fun t ht ↦ ((hYd t ht).sub (hZd t ht)).congr_deriv (map_sub _ _ _).symm)
    (by simp [hY0, hZ0])
    (1 / 2) ⟨by norm_num, by norm_num⟩
  have hYZ : Y (1 / 2) = Z (1 / 2) := sub_eq_zero.mp heq
  change Z (1 / 2) = (γ ((2 : ℝ) • v) ⟨1 / 2, by norm_num, by norm_num⟩).2 a
  rw [← hYZ]
  change (γ ((2 : ℝ) • v) (projIcc 0 1 zero_le_one (1 / 2))).2 a = _
  rw [projIcc_of_mem zero_le_one
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)]

/-- On a sufficiently small normal ball `Metric.ball 0 r₁ ⊆ U`, `radialParallelFrame h b` is a
smooth (`C^∞`) local orthonormal frame. -/
theorem exists_isLocalFrameOn_radialParallelFrame {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ Metric.ball (0 : TangentSpace I p) r₁ ⊆ U ∧
      IsLocalFrameOn I E ∞ (radialParallelFrame h b)
        (riemannianExp I M p '' Metric.ball 0 r₁) := by
  obtain ⟨r₁, hr₁, hsub, hcd⟩ := exists_contDiffOn_radialParallelCoeff h b
  refine ⟨r₁, hr₁, hsub, ?_⟩
  have hsub_img : riemannianExp I M p '' Metric.ball 0 r₁ ⊆ riemannianExp I M p '' U :=
    image_mono hsub
  refine ⟨fun hq ↦ (orthonormal_radialParallelFrame h b (hsub_img hq)).linearIndependent,
    fun {x} hq ↦ ?_, fun a ↦ ?_⟩
  · have hli := (orthonormal_radialParallelFrame h b (hsub_img hq)).linearIndependent
    apply (hli.span_eq_top_of_card_eq_finrank' ?_).ge
    rw [← Module.finrank_eq_card_basis b.toBasis]
    exact (TauCeti.finrank_tangentSpace (I := I) p).trans
      (TauCeti.finrank_tangentSpace (I := I) x).symm
  · have hlog : ContMDiffOn I 𝓘(ℝ, TangentSpace I p) ∞ (riemannianLog I M p U)
        (riemannianExp I M p '' Metric.ball 0 r₁) :=
      h.contMDiffOn_riemannianLog.mono hsub_img
    have hmaps : MapsTo (riemannianLog I M p U) (riemannianExp I M p '' Metric.ball 0 r₁)
        (Metric.ball 0 r₁) := by
      rintro _ ⟨v, hv, rfl⟩
      rwa [h.riemannianLog_riemannianExp (hsub hv)]
    have hcoeff_m : ContMDiffOn I 𝓘(ℝ, TangentSpace I p) ∞
        (fun q ↦ radialParallelCoeff h b (riemannianLog I M p U q) (b a))
        (riemannianExp I M p '' Metric.ball 0 r₁) := by
      have hvec : ContDiffOn ℝ ∞
          (fun v ↦ radialParallelCoeff h b v (b a)) (Metric.ball 0 r₁) :=
        hcd.clm_apply contDiffOn_const
      exact (contMDiffOn_iff_contDiffOn.mpr hvec).comp hlog hmaps
    have hexp : (fun q ↦ TotalSpace.mk' E q (radialParallelFrame h b a q)) =
        fun q ↦ TotalSpace.mk' E q (∑ i : Fin n,
          ⟪b i, radialParallelCoeff h b (riemannianLog I M p U q) (b a)⟫_ℝ •
            normalOrthonormalFrame I M p U b i q) := by
      funext q
      rw [radialParallelFrame_def, OrthonormalBasis.normalFrameExpansion_apply]
    rw [hexp]
    intro q hq
    refine (ContMDiffAt.sum_section fun i _ ↦ ?_).contMDiffWithinAt
    have hopen : IsOpen (riemannianExp I M p '' Metric.ball 0 r₁) :=
      (h.ball hsub hr₁).isOpen_image
    have hsc : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ ⟪b i, radialParallelCoeff h b (riemannianLog I M p U y) (b a)⟫_ℝ) q :=
      ((innerSL ℝ (b i)).contDiff.contMDiff.contMDiffAt).comp q
        (hcoeff_m.contMDiffAt (hopen.mem_nhds hq))
    exact hsc.smul_section ((h.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
      (h.isOpen_image.mem_nhds (hsub_img hq)))

/-- If the initial basis `b` is positively oriented with respect to `o`, then `radialParallelFrame`
remains positively oriented throughout the smooth normal ball `exp_p '' Metric.ball 0 r₁`. -/
theorem riemannianVolumeForm_radialParallelFrame_eq_one {n : ℕ} {p : M}
    {U : Set (TangentSpace I p)} (h : IsNormalDomain I M p U)
    (o : Manifold.Orientation I M (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (hb : riemannianVolumeForm o p b = 1) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {q : M} (hq : q ∈ riemannianExp I M p '' Metric.ball 0 r₁) :
    riemannianVolumeForm o q
      (frameOrthonormalBasis hF
        (fun _ hy ↦ orthonormal_radialParallelFrame h b (image_mono hsub hy))
        hq) = 1 := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  let horth : ∀ y ∈ V, Orthonormal ℝ (fun i ↦ radialParallelFrame h b i y) :=
    fun y hy ↦ orthonormal_radialParallelFrame h b (image_mono hsub hy)
  let φ : M → ℝ := fun y ↦ riemannianVolumeForm o y (fun i ↦ radialParallelFrame h b i y)
  have hφ_cont : ContinuousOn φ V := by
    have hvol' : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ)
          (E := fun x ↦ TangentSpace I x [⋀^Fin n]→L[ℝ] (Bundle.Trivial M ℝ x)) y
          (riemannianVolumeForm o y)) V :=
      ((isSmoothForm_riemannianVolumeForm (n := ∞) o).contMDiff.of_le (by simp)).contMDiffOn
    have happ := ContMDiffOn.continuousAlternatingMap_bundle_apply
      (b := id) (v := fun i y ↦ radialParallelFrame h b i y) hvol'
      (fun i ↦ (hF.contMDiffOn i).of_le (by simp))
    have hmd : ContMDiffOn I 𝓘(ℝ) 1 φ V :=
      fun y hy ↦ (contMDiffWithinAt_totalSpace_iff.1 (happ y hy)).2
    exact hmd.continuousOn
  have hV_conn : IsPreconnected V :=
    (convex_ball (0 : TangentSpace I p) r₁).isPreconnected.image _
      ((contMDiffOn_riemannianExp p).continuousOn.mono (hsub.trans h.subset_expDomain))
  have hpV : p ∈ V := ⟨0, Metric.mem_ball_self hr₁, riemannianExp_zero p⟩
  have hφp : φ p = 1 := by
    simpa only [φ, radialParallelFrame_self] using hb
  have hφ_val : ∀ y ∈ V, φ y = 1 ∨ φ y = -1 := fun y hy ↦ by
    have habs := abs_riemannianVolumeForm_apply_orthonormal o y (frameOrthonormalBasis hF horth hy)
    have hcoe : (⇑(frameOrthonormalBasis hF horth hy) : Fin n → TangentSpace I y) =
        fun i ↦ radialParallelFrame h b i y := funext (frameOrthonormalBasis_apply hF horth hy)
    rw [hcoe] at habs
    exact eq_or_eq_neg_of_abs_eq habs
  have hφq : φ q = 1 := by
    by_contra hne
    have hneg : φ q = -1 := (hφ_val q hq).resolve_left hne
    have hzero_mem : (0 : ℝ) ∈ φ '' V := by
      have hconn := hV_conn.image φ hφ_cont
      exact hconn.Icc_subset ⟨q, hq, hneg⟩ ⟨p, hpV, hφp⟩ ⟨by norm_num, by norm_num⟩
    obtain ⟨y, hyV, hy0⟩ := hzero_mem
    rcases hφ_val y hyV with h1 | h1 <;> linarith
  have hcoe : (⇑(frameOrthonormalBasis hF horth hq) : Fin n → TangentSpace I q) =
      fun i ↦ radialParallelFrame h b i q := funext (frameOrthonormalBasis_apply hF horth hq)
  simpa only [hcoe, φ] using hφq

/-! ### 2. Radial gauge, 0-jet, and 1-jet of the connection 1-form -/

/-- **Radial gauge**: in the radially parallel orthonormal frame, the radial contraction of the
connection 1-form vanishes identically: `∑ i, ⟪b i, v⟫ * ω_{i, j, a}(exp_p v) = 0`. -/
theorem radialParallelFrame_radial_gauge {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {v : TangentSpace I p} (hv : v ∈ Metric.ball 0 r₁) (j a : Fin n) :
    ∑ i : Fin n, ⟪b i, v⟫_ℝ *
      frameConn (radialParallelFrame h b) i j a (riemannianExp I M p v) = 0 := by
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  have hvU : v ∈ U := hsub hv
  have hqv : riemannianExp I M p v ∈ V := mem_image_of_mem _ hv
  have hFa_md : MDiffAt (T% (radialParallelFrame h b a)) (riemannianExp I M p v) :=
    ((hF.contMDiffOn a).contMDiffAt (hVopen.mem_nhds hqv)).mdifferentiableAt (by simp)
  have hγ_md : MDiffAt (fun s : ℝ ↦ riemannianExp I M p (s • v)) 1 := by
    have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ s • v) := contDiff_id.smul contDiff_const
    exact ((contMDiffAt_riemannianExp (h.subset_expDomain (by simpa using hvU))).comp 1
      hlin.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hpar_along : CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I M)
      (fun s : ℝ ↦ riemannianExp I M p (s • v))
      (fun s : ℝ ↦ radialParallelFrame h b a (riemannianExp I M p (s • v))) 1 = 0 := by
    obtain ⟨δ, hδ, hδ_ball⟩ :
        ∃ δ : ℝ, 0 < δ ∧ (1 + δ) • v ∈ Metric.ball 0 r₁ := by
      have hnorm : ‖v‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hv
      by_cases hv0 : v = 0
      · exact ⟨1, zero_lt_one, by simpa [hv0, Metric.mem_ball] using hr₁⟩
      · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        refine ⟨(r₁ - ‖v‖) / (2 * ‖v‖),
          div_pos (sub_pos.mpr hnorm) (mul_pos two_pos hpos), ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : (1 + (r₁ - ‖v‖) / (2 * ‖v‖)) * ‖v‖ = (r₁ + ‖v‖) / 2 := by
          field_simp; ring
        linarith
    have hseg : ∀ s ∈ Icc (0 : ℝ) (1 + δ), s • v ∈ U := fun s hs ↦ by
      apply hsub
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
      have h1 : (1 + δ) * ‖v‖ < r₁ := by
        simpa [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ)] using hδ_ball
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)) h1
    have hnear : ∀ᶠ s in 𝓝 (1 : ℝ),
        radialParallelFrame h b a (riemannianExp I M p (s • v)) =
          b.normalFrameExpansion (U := U) (riemannianExp I M p (s • v))
            (h.radialParallelCoefficients b v (by linarith) hseg s (b a)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) < 1 + δ)]
        with s hs
      have hratio : s / (1 + δ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1.le (by linarith), (div_le_one (by linarith)).mpr hs.2.le⟩
      have hpt : (s / (1 + δ)) • ((1 + δ) • v) = s • v := by
        rw [smul_smul, div_mul_cancel₀ _ (by linarith)]
      have h1 := radialParallelFrame_riemannianExp_smul h b (hsub hδ_ball) hratio a
      rw [IsNormalDomain.radialParallelLinearMap_apply, hpt] at h1
      rw [h1]
      congr 1
      have hcoeff_eq :
          h.radialParallelCoefficients b ((1 + δ) • v) zero_le_one
            (fun _ ht ↦ h.smul_mem (hsub hδ_ball) ht.1 ht.2) (s / (1 + δ)) =
          h.radialParallelCoefficients b v (by linarith) hseg s := by
        have hseg' : ∀ t ∈ Icc (0 : ℝ) (1 + δ), t • v ∈ U := hseg
        ext c
        let y₁ : ℝ → TangentSpace I p := fun t ↦
          h.radialParallelCoefficients b ((1 + δ) • v) zero_le_one
            (fun _ ht ↦ h.smul_mem (hsub hδ_ball) ht.1 ht.2) (t / (1 + δ)) c
        let y₂ : ℝ → TangentSpace I p := fun t ↦
          h.radialParallelCoefficients b v (by linarith) hseg' t c
        have hy₁_d : ∀ t ∈ Icc (0 : ℝ) (1 + δ),
            HasDerivAt y₁ ((-b.normalFrameConnectionOperator (U := U) v
              (riemannianExp I M p (t • v))) (y₁ t)) t := fun t ht ↦ by
          have ht' : t / (1 + δ) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 (by linarith), (div_le_one (by linarith)).mpr ht.2⟩
          have hd := (h.hasDerivAt_radialParallelCoefficients_apply b ((1 + δ) • v) zero_le_one
            (fun _ hr ↦ h.smul_mem (hsub hδ_ball) hr.1 hr.2) c ht').scomp t
              (by simpa using (hasDerivAt_id t).div_const (1 + δ))
          have hsc : (1 / (1 + δ)) • (-b.normalFrameConnectionOperator (U := U) ((1 + δ) • v)
                (riemannianExp I M p ((t / (1 + δ)) • ((1 + δ) • v))) (y₁ t)) =
              (-b.normalFrameConnectionOperator (U := U) v (riemannianExp I M p (t • v)))
                (y₁ t) := by
            rw [smul_smul, div_mul_cancel₀ _ (by linarith), smul_neg,
              ← smul_apply, b.normalFrameConnectionOperator_smul, smul_smul,
              one_div_mul_cancel (by linarith), one_smul, neg_apply]
          exact hd.congr_deriv (by simpa only [one_div] using hsc)
        have hy₂_d : ∀ t ∈ Icc (0 : ℝ) (1 + δ),
            HasDerivAt y₂ ((-b.normalFrameConnectionOperator (U := U) v
              (riemannianExp I M p (t • v))) (y₂ t)) t := fun t ht ↦
          (h.hasDerivAt_radialParallelCoefficients_apply b v (by linarith) hseg' c ht).congr_deriv
            (by rw [neg_apply])
        have hy₁_c : ContinuousOn y₁ (Icc (0 : ℝ) (1 + δ)) :=
          fun t ht ↦ (hy₁_d t ht).continuousAt.continuousWithinAt
        have hy₂_c : ContinuousOn y₂ (Icc (0 : ℝ) (1 + δ)) :=
          fun t ht ↦ (hy₂_d t ht).continuousAt.continuousWithinAt
        have hzero := eq_zero_of_hasDerivAt_skew (b := 1 + δ)
          (y := fun t ↦ y₁ t - y₂ t)
          (A := fun t ↦ -b.normalFrameConnectionOperator (U := U) v
            (riemannianExp I M p (t • v)))
          (hy₁_c.sub hy₂_c)
          (fun t ht x ↦ by
            simp only [neg_apply, inner_neg_right, neg_eq_zero]
            exact normalFrameConnectionOperator_skew h b v
              (mem_image_of_mem _ (hseg t ⟨ht.1.le, ht.2.le⟩)) x)
          (fun t ht ↦ ((hy₁_d t ⟨ht.1.le, ht.2.le⟩).sub
            (hy₂_d t ⟨ht.1.le, ht.2.le⟩)).congr_deriv (map_sub _ _ _).symm)
          (by simp [y₁, y₂])
          s ⟨hs.1.le, hs.2.le⟩
        exact sub_eq_zero.mp hzero
      rw [hcoeff_eq]
    rw [CovariantDerivative.alongCurve_congr _ _ _ hnear]
    exact h.alongCurve_radialParallel_eq_zero b v (by linarith) hseg (b a)
      ⟨zero_le_one, by linarith⟩
  have hpull := CovariantDerivative.alongCurve_pullback
    (CovariantDerivative.leviCivitaConnection I M)
    (fun s : ℝ ↦ riemannianExp I M p (s • v)) (radialParallelFrame h b a)
    (hasMFDerivAt_curveVelocity hγ_md) (by simpa only [one_smul] using hFa_md)
  rw [hpar_along, h.curveVelocity_riemannianExp_smul_eq_normalCoordinateField (by simpa using hvU),
    one_smul, h.normalCoordinateField_riemannianExp hvU,
    mfderiv_riemannianExp_self_eq_sum_radialParallelFrame h b hvU, map_sum] at hpull
  have h0 := congrArg (fun w ↦
    ⟪w, radialParallelFrame h b j (riemannianExp I M p v)⟫_ℝ) hpull.symm
  simpa only [inner_zero_left, sum_inner, map_smul, real_inner_smul_left, frameConn_def] using h0

/-- The connection 1-form of `radialParallelFrame` vanishes at the centre `p`. -/
theorem frameConn_radialParallelFrame_self {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    (k j a : Fin n) :
    frameConn (radialParallelFrame h b) k j a p = 0 := by
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  have hω_cont : ContinuousAt
      (fun t : ℝ ↦ frameConn (radialParallelFrame h b) k j a
        (riemannianExp I M p (t • b k))) 0 := by
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (frameConn (radialParallelFrame h b) k j a)
        (riemannianExp I M p ((0 : ℝ) • b k)) := by
      rw [zero_smul, riemannianExp_zero]
      exact (contMDiffOn_frameConn hVopen hF k j a).contMDiffAt
        (hVopen.mem_nhds ⟨0, Metric.mem_ball_self hr₁, riemannianExp_zero p⟩)
    have h2 : ContMDiffAt 𝓘(ℝ) I ∞ (fun t : ℝ ↦ riemannianExp I M p (t • b k)) 0 :=
      (contMDiffAt_riemannianExp (by simp)).comp 0
        (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
    exact (h1.comp (0 : ℝ) h2).continuousAt
  have hzero_near : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      frameConn (radialParallelFrame h b) k j a (riemannianExp I M p (t • b k)) = 0 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr₁),
      self_mem_nhdsWithin] with t ht ht0
    have htb : t • b k ∈ Metric.ball (0 : TangentSpace I p) r₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, b.orthonormal.1 k, mul_one]
      simpa [Metric.mem_ball, dist_zero_right] using ht
    have hgauge := radialParallelFrame_radial_gauge h b hr₁ hsub hF htb j a
    have hinner : ∀ i : Fin n, ⟪b i, t • b k⟫_ℝ = if i = k then t else 0 := fun i ↦ by
      rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i k]
      split_ifs <;> ring
    simp only [hinner, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hgauge
    exact (mul_eq_zero.mp hgauge).resolve_left ht0
  have htend : Filter.Tendsto
      (fun t : ℝ ↦ frameConn (radialParallelFrame h b) k j a (riemannianExp I M p (t • b k)))
      (𝓝[≠] 0) (𝓝 (frameConn (radialParallelFrame h b) k j a p)) := by
    simpa only [zero_smul, riemannianExp_zero] using hω_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hzero_near.mono fun _ ht ↦ ht.symm))

/-- **1-jet of the connection 1-form in the radially parallel frame**:
`∂_k ω_{l, j, a}(0) = (1 / 2) * R_{k, l, j, a}(p)`. -/
theorem fderiv_frameConn_radialParallelFrame_zero {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    (k l j a : Fin n) :
    fderiv ℝ (fun v ↦ frameConn (radialParallelFrame h b) l j a
        (riemannianExp I M p v)) 0 (b k) =
      (1 / 2 : ℝ) * frameCurv (radialParallelFrame h b) k l j a p := by
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  have hpV : p ∈ V := ⟨0, Metric.mem_ball_self hr₁, riemannianExp_zero p⟩
  let F := radialParallelFrame h b
  let conn : Fin n → TangentSpace I p → ℝ :=
    fun i v ↦ frameConn F i j a (riemannianExp I M p v)
  have hconn_cd : ∀ i : Fin n, ContDiffOn ℝ ∞ (conn i) (Metric.ball 0 r₁) := fun i ↦ by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_frameConn hVopen hF i j a).comp
      ((contMDiffOn_riemannianExp p).mono (hsub.trans h.subset_expDomain))
      (fun v hv ↦ mem_image_of_mem _ hv)
  have hconn_diff : ∀ i : Fin n, DifferentiableAt ℝ (conn i) 0 := fun i ↦
    ((hconn_cd i).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))).differentiableAt (by simp)
  -- Step 1: Differentiating the radial gauge gives the vanishing symmetric part.
  have hsym_w : ∀ w : TangentSpace I p,
      ∑ i : Fin n, ⟪b i, w⟫_ℝ * fderiv ℝ (conn i) 0 w = 0 := by
    intro w
    let ψ : ℝ → ℝ := fun t ↦ ∑ i : Fin n, ⟪b i, w⟫_ℝ * conn i (t • w)
    have hψ_zero : ψ =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hopen : IsOpen {t : ℝ | t • w ∈ Metric.ball (0 : TangentSpace I p) r₁} :=
        Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
      have h0mem : (0 : ℝ) ∈ {t : ℝ | t • w ∈ Metric.ball (0 : TangentSpace I p) r₁} :=
        by
          change (0 : ℝ) • w ∈ Metric.ball (0 : TangentSpace I p) r₁
          rw [zero_smul]
          exact Metric.mem_ball_self hr₁
      filter_upwards [hopen.mem_nhds h0mem] with t ht
      by_cases ht0 : t = 0
      · subst ht0
        simp only [ψ, zero_smul, conn, F, riemannianExp_zero,
          frameConn_radialParallelFrame_self h b hr₁ hsub hF, mul_zero, sum_const_zero,
          Pi.zero_apply]
      · have hgauge := radialParallelFrame_radial_gauge h b hr₁ hsub hF ht j a
        have hfac : t * ψ t = 0 := by
          rw [mul_sum]
          simpa only [ψ, conn, real_inner_smul_right, mul_assoc] using hgauge
        exact (mul_eq_zero.mp hfac).resolve_left ht0
    have hψ_deriv :
        HasDerivAt ψ (∑ i : Fin n, ⟪b i, w⟫_ℝ * fderiv ℝ (conn i) 0 w) 0 := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hline : HasDerivAt (fun t : ℝ ↦ t • w) w (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have hfd : HasFDerivAt (conn i) (fderiv ℝ (conn i) 0) ((0 : ℝ) • w) := by
        simpa only [zero_smul] using (hconn_diff i).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
      exact hcomp.const_mul ⟪b i, w⟫_ℝ
    have h0 : HasDerivAt ψ 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hψ_zero
    exact hψ_deriv.unique h0
  have hsym : fderiv ℝ (conn l) 0 (b k) + fderiv ℝ (conn k) 0 (b l) = 0 := by
    have h1 := hsym_w (b k + b l)
    have h2 := hsym_w (b k)
    have h3 := hsym_w (b l)
    have hbasis : ∀ c : Fin n, ∑ i : Fin n, ⟪b i, b c⟫_ℝ * fderiv ℝ (conn i) 0 (b c) =
        fderiv ℝ (conn c) 0 (b c) := fun c ↦ by
      simp [orthonormal_iff_ite.mp b.orthonormal]
    rw [hbasis k] at h2
    rw [hbasis l] at h3
    have h1' : ∑ i : Fin n, ⟪b i, b k + b l⟫_ℝ * fderiv ℝ (conn i) 0 (b k + b l) =
        fderiv ℝ (conn k) 0 (b k) + fderiv ℝ (conn k) 0 (b l) +
          fderiv ℝ (conn l) 0 (b k) + fderiv ℝ (conn l) 0 (b l) := by
      simp only [inner_add_right, map_add, add_mul, mul_add, sum_add_distrib,
        orthonormal_iff_ite.mp b.orthonormal, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [h1', h2, h3] at h1
    linarith
  -- Step 2: Evaluate `frameExtCovDeriv₂_sub_swap` on `const (extBasis {a})`.
  have hmvf_eq : ∀ i m : Fin n,
      mvfderiv I (frameConn F i j a) p (F m p) = fderiv ℝ (conn i) 0 (b m) := fun i m ↦ by
    let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • b m)
    have hγ0 : γ 0 = p := by simp [γ]
    have hγ_md : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
      (contMDiffAt_riemannianExp_smul_zero p (b m)).mdifferentiableAt (by simp)
    have h1 : MDifferentiableAt I 𝓘(ℝ) (frameConn F i j a) (γ 0) := by
      rw [hγ0]
      exact ((contMDiffOn_frameConn hVopen hF i j a).contMDiffAt
        (hVopen.mem_nhds hpV)).mdifferentiableAt (by simp)
    have hdm := hasDerivAt_comp_curve h1 (hasMFDerivAt_curveVelocity hγ_md)
    have hderiv_f :
        HasDerivAt (fun t : ℝ ↦ conn i (t • b m)) (fderiv ℝ (conn i) 0 (b m)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ t • b m) (b m) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (b m)
      have hfd : HasFDerivAt (conn i) (fderiv ℝ (conn i) 0) ((0 : ℝ) • b m) := by
        simpa only [zero_smul] using (hconn_diff i).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hline
    have huniq : mvfderiv I (frameConn F i j a) (γ 0) (curveVelocity I γ 0) =
        fderiv ℝ (conn i) 0 (b m) := hdm.unique hderiv_f
    have hvel : curveVelocity I γ 0 = b m := curveVelocity_riemannianExp_smul_zero p (b m)
    have hrad0 : F m p = b m := radialParallelFrame_self h b m
    have hpt : mvfderiv I (frameConn F i j a) (γ 0) (curveVelocity I γ 0) =
        mvfderiv I (frameConn F i j a) p (F m p) := by
      rw [hrad0, ← hvel]
      have hmvf : mvfderiv I (frameConn F i j a) (γ 0) (curveVelocity I γ 0) =
          mfderiv I 𝓘(ℝ) (frameConn F i j a) (γ 0) (curveVelocity I γ 0) :=
        mvfderiv_apply_eq_mfderiv_apply _ _ _
      have hmvf' : mvfderiv I (frameConn F i j a) p (curveVelocity I γ 0) =
          mfderiv I 𝓘(ℝ) (frameConn F i j a) p (curveVelocity I γ 0) :=
        mvfderiv_apply_eq_mfderiv_apply _ _ _
      rw [hmvf, hmvf']
      exact DFunLike.congr_fun (mfderiv_congr_point (I := I) (I' := 𝓘(ℝ))
        (f := frameConn F i j a) hγ0) (curveVelocity I γ 0)
    exact hpt.symm.trans huniq
  have hanti :
      fderiv ℝ (conn l) 0 (b k) - fderiv ℝ (conn k) 0 (b l) = frameCurv F k l j a p := by
    let fconst : M → ExteriorSpace n := fun _ ↦ extBasis ({a} : Finset (Fin n))
    have hswap := frameExtCovDeriv₂_sub_swap hVopen hF
      (fun y hy ↦ orthonormal_radialParallelFrame h b (image_mono hsub hy))
      (f := fconst) contMDiffOn_const hpV k l
    have hinner_so : ∀ (A : Fin n → Fin n → ℝ),
        ⟪extBasis ({j} : Finset (Fin n)),
          soAction A (extBasis ({a} : Finset (Fin n)))⟫_ℝ = A j a := fun A ↦ by
      simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
        real_inner_smul_right, mul_apply_eq_comp]
      have hterm : ∀ r s : Fin n,
          ⟪extBasis ({j} : Finset (Fin n)),
            extWedge r (extContract s (extBasis ({a} : Finset (Fin n))))⟫_ℝ =
          if r = j ∧ s = a then 1 else 0 := fun r s ↦ by
        rw [extContract_extBasis]
        by_cases hs : s = a
        · subst hs
          simp only [Finset.mem_singleton, ↓reduceIte, Finset.erase_singleton, koszulSign_def,
            Finset.filter_singleton, lt_self_iff_false, Finset.card_empty, pow_zero, one_smul,
            extWedge_extBasis, Finset.notMem_empty, not_false_eq_true, Finset.filter_empty,
            and_true]
          rw [inner_extBasis]
          change (if ({j} : Finset (Fin n)) = {r} then (1 : ℝ) else 0) = if r = j then 1 else 0
          simp [Finset.singleton_inj, eq_comm]
        · have hnot : s ∉ ({a} : Finset (Fin n)) := by simpa using hs
          simp [hnot, hs]
      simp_rw [hterm, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj; simp [hrj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hstep : ∀ u v : Fin n,
        ⟪extBasis ({j} : Finset (Fin n)), frameExtCovDeriv₂ F u v fconst p⟫_ℝ =
          fderiv ℝ (conn v) 0 (b u) := fun u v ↦ by
      have h0p : ∀ m : Fin n, frameConn F u m v p = 0 :=
        fun m ↦ frameConn_radialParallelFrame_self h b hr₁ hsub hF u m v
      have h0p' : ∀ r s : Fin n, frameConn F u r s p = 0 :=
        fun r s ↦ frameConn_radialParallelFrame_self h b hr₁ hsub hF u r s
      have h0p'' : ∀ r s : Fin n, frameConn F v r s p = 0 :=
        fun r s ↦ frameConn_radialParallelFrame_self h b hr₁ hsub hF v r s
      have hcov_v : frameExtCovDeriv F v fconst =
          fun y ↦ soAction (fun r s ↦ frameConn F v r s y)
            (extBasis ({a} : Finset (Fin n))) := by
        funext y
        rw [frameExtCovDeriv_def]
        simp only [fconst, mvfderiv_const, zero_apply, zero_add]
      have hcov_vp : frameExtCovDeriv F v fconst p = 0 := by
        rw [hcov_v]
        simp only [h0p'', soAction_def, zero_smul, sum_const_zero, LinearMap.zero_apply]
      rw [frameExtCovDeriv₂_def]
      simp only [h0p, zero_smul, sum_const_zero, sub_zero]
      rw [frameExtCovDeriv_def]
      simp only [hcov_vp, map_zero, add_zero, hcov_v]
      have hA_md : ∀ r s : Fin n,
          MDifferentiableAt I 𝓘(ℝ) (frameConn F v r s) p := fun r s ↦
        ((contMDiffOn_frameConn hVopen hF v r s).contMDiffAt
          (hVopen.mem_nhds hpV)).mdifferentiableAt (by simp)
      let L : Fin n → Fin n → ExteriorSpace n →L[ℝ] ExteriorSpace n :=
        fun r s ↦ LinearMap.toContinuousLinearMap (extWedge r * extContract s)
      have hsum_md : ∀ r : Fin n, MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n)
          (fun y ↦ ∑ s : Fin n, frameConn F v r s y • L r s (extBasis {a})) p := fun r ↦ by
        have hcd : ContMDiffOn I 𝓘(ℝ, ExteriorSpace n) ∞
            (fun y ↦ ∑ s : Fin n, frameConn F v r s y • L r s (extBasis {a})) V := by
          classical
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simpa using contMDiffOn_const
          | insert x s hx ih =>
            have hs' : (fun y ↦ ∑ q ∈ insert x s,
                  frameConn F v r q y • L r q (extBasis {a})) =
                fun y ↦ frameConn F v r x y • L r x (extBasis {a}) +
                  ∑ q ∈ s, frameConn F v r q y • L r q (extBasis {a}) := by
              funext y; exact sum_insert hx
            rw [hs']
            exact ((contMDiffOn_frameConn hVopen hF v r x).smul contMDiffOn_const).add ih
        exact (hcd.contMDiffAt (hVopen.mem_nhds hpV)).mdifferentiableAt (by simp)
      have hfun : (fun y ↦ soAction (fun r s ↦ frameConn F v r s y) (extBasis {a})) =
          fun y ↦ ∑ r : Fin n, ∑ s : Fin n, frameConn F v r s y • L r s (extBasis {a}) := by
        funext y; simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, L]; rfl
      rw [hfun, mvfderiv_fun_sum (fun r _ ↦ hsum_md r), sum_apply, inner_sum]
      have hterm_md : ∀ r s : Fin n, MDifferentiableAt I 𝓘(ℝ, ExteriorSpace n)
          (fun y ↦ frameConn F v r s y • L r s (extBasis {a})) p := fun r s ↦
        (hA_md r s).smul (mdifferentiableAt_const (c := L r s (extBasis {a})))
      have heval : (∑ r : Fin n, ⟪extBasis ({j} : Finset (Fin n)),
            mvfderiv I (fun y ↦ ∑ s : Fin n, frameConn F v r s y • L r s (extBasis {a})) p
              (F u p)⟫_ℝ) =
          ⟪extBasis ({j} : Finset (Fin n)),
            soAction (fun r s ↦ mvfderiv I (frameConn F v r s) p (F u p))
              (extBasis {a})⟫_ℝ := by
        simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [mvfderiv_fun_sum (fun s _ ↦ hterm_md r s), sum_apply, inner_sum]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [mvfderiv_fun_smul (hA_md r s) (mdifferentiableAt_const (c := L r s (extBasis {a}))),
          mvfderiv_const, add_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, zero_apply, smul_zero, zero_add]
        rfl
      rw [heval, hinner_so, hmvf_eq v u]
    have hinner := congrArg (fun w ↦ ⟪extBasis ({j} : Finset (Fin n)), w⟫_ℝ) hswap
    rw [inner_sub_right, hstep k l, hstep l k, hinner_so] at hinner
    exact hinner
  linarith

end RadialParallelFrame

end TauCeti

end
