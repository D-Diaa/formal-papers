module

public import PaperLib.Geometry.Riemannian.NashKuiperAtlas

public section

open Bundle Function Set
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold
noncomputable section

namespace TauCeti
namespace NashKuiper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {n N : ℕ} (hn : 0 < n) (hN : n + 1 ≤ N)
  {f₀ : M → EuclideanSpace ℝ (Fin N)}
  (hf₀_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f₀)
  (hf₀_ss : IsStrictlyShortEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 f₀)
  (A : AdaptedAtlas I n f₀)

private abbrev amp (a : Fin A.m → Fin n × Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (q : Fin A.m × Fin n × Fin n) : M → ℝ :=
  indicator (A.chartDom q.1) fun z ↦ a q.1 q.2 (A.chart q.1 z)

private abbrev dir (q : Fin A.m × Fin n × Fin n) (x : M) (v : TangentSpace I x) : ℝ :=
  inner ℝ (rankOneDir q.2) (A.dChart q.1 x v)

private abbrev dMat (f : M → EuclideanSpace ℝ (Fin N)) (θ : ℝ) (k : ℕ) (i : Fin A.m)
    (y : EuclideanSpace ℝ (Fin n)) (a b : Fin n) : ℝ :=
  let u c := A.dChartSymm i y (EuclideanSpace.basisFun (Fin n) ℝ c)
  (1 / (θ * (1 - θ) ^ k)) * (defectBilin I f (A.chartSymm i y) (u a) (u b) -
    (1 - θ) ^ (k + 1) * defectBilin I f₀ (A.chartSymm i y) (u a) (u b))

omit [I.Boundaryless] [CompactSpace M] [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
include hn in
private theorem matClose {f : M → EuclideanSpace ℝ (Fin N)} {θ : ℝ} {k : ℕ}
    (hθ : 0 < θ) (h1θ : 0 < 1 - θ)
    (hf : ∀ x (v : TangentSpace I x),
      |defectQuad I f x v - (1 - θ) ^ k * defectQuad I f₀ x v| ≤
        (θ * (1 - θ) ^ k / (32 * (n : ℝ))) * defectQuad I f₀ x v)
    (i : Fin A.m) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A.ball i) (a b : Fin n) :
    |dMat A f θ k i y a b - (if a = b then 1 else 0)| ≤ 1 / (4 * (n : ℝ)) := by
  let eb := EuclideanSpace.basisFun (Fin n) ℝ
  let x := A.chartSymm i y
  let u c := A.dChartSymm i y (eb c)
  let r := θ * (1 - θ) ^ k
  have hr : 0 < r := by positivity
  have hsum : defectQuad I f₀ x (u a + u b) + defectQuad I f₀ x (u a - u b) ≤ 9 / 2 := by
    have h1 := (A.defectQuad_chartSymm_bounds hn i hy (eb a + eb b)).2
    have h2 := (A.defectQuad_chartSymm_bounds hn i hy (eb a - eb b)).2
    rw [A.dChartSymm_add, norm_add_sq_real, eb.orthonormal.1 a, eb.orthonormal.1 b] at h1
    rw [eq_sub_of_add_eq (by rw [← A.dChartSymm_add, sub_add_cancel] :
      A.dChartSymm i y (eb a - eb b) + u b = u a),
      norm_sub_sq_real, eb.orthonormal.1 a, eb.orthonormal.1 b] at h2
    linarith
  have h1 : |defectBilin I f₀ x (u a) (u b) - if a = b then 1 else 0| ≤ 1 / (8 * (n : ℝ)) :=
    A.defectBilin_close i hy a b
  have hsp : 4 * r * (dMat A f θ k i y a b - if a = b then 1 else 0) =
      4 * r * (defectBilin I f₀ x (u a) (u b) - if a = b then 1 else 0) +
      ((defectQuad I f x (u a + u b) - (1 - θ) ^ k * defectQuad I f₀ x (u a + u b)) -
       (defectQuad I f x (u a - u b) - (1 - θ) ^ k * defectQuad I f₀ x (u a - u b))) := by
    simp only [dMat, defectBilin_polar, pow_succ, r]; field_simp; ring
  rw [abs_le]
  constructor <;> nlinarith only [hr, hsum, hsp, abs_le.mp h1,
    abs_le.mp (hf x (u a + u b)), abs_le.mp (hf x (u a - u b)),
    show (0 : ℝ) ≤ r / (32 * n) by positivity,
    show 4 * r * (1 / (8 * (n : ℝ))) = 16 * (r / (32 * n)) by ring,
    show 4 * r * (1 / (4 * (n : ℝ))) = 32 * (r / (32 * n)) by ring]

include hn hf₀_sm in
private theorem smoothAmp {f : M → EuclideanSpace ℝ (Fin N)} {θ : ℝ} (hθ : 0 < θ)
    (h1θ : 0 < 1 - θ) (k : ℕ) (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinv : ∀ x (v : TangentSpace I x),
      |defectQuad I f x v - (1 - θ) ^ k * defectQuad I f₀ x v| ≤
        (θ * (1 - θ) ^ k / (32 * (n : ℝ))) * defectQuad I f₀ x v) :
    ∃ a : Fin A.m → Fin n × Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i p, ContDiff ℝ ∞ (a i p) ∧ tsupport (a i p) ⊆ A.chart i '' tsupport (A.psi i) ∧
        ∀ y, 0 ≤ a i p y ∧ a i p y ≤ Real.sqrt (3 * (θ * (1 - θ) ^ k))) ∧
      (∀ x, ∑ q, amp A a q x ^ 2 ≤ 3 * (n : ℝ) ^ 2 * (θ * (1 - θ) ^ k)) ∧
      (∀ x (v : TangentSpace I x),
        |∑ q, amp A a q x ^ 2 * dir A q x v ^ 2 -
            (defectQuad I f x v - (1 - θ) ^ (k + 1) * defectQuad I f₀ x v)| ≤
          (θ * (1 - θ) ^ (k + 1) / (32 * (n : ℝ)) / 4) * defectQuad I f₀ x v) := by
  classical
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let η₁ := (1 - θ) ^ (k + 1)
  let r := θ * (1 - θ) ^ k
  have hr : 0 < r := by positivity
  let eb := EuclideanSpace.basisFun (Fin n) ℝ
  let c i p y := rankOneCoeff p (dMat A f θ k i y)
  let ε := 7 * (1 - θ) / (1024 * (n : ℝ) ^ 3)
  have hε : 0 < ε := by positivity
  have h4n : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by field_simp; linarith
  have hε4 : ε ≤ 1 / (4 * (n : ℝ)) := by
    simp only [ε]; field_simp; nlinarith only [hθ, h1n]
  have hsq (i p) : ∃ s : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ s ∧
      ∀ y ∈ A.chart i '' tsupport (A.psi i),
        0 ≤ s y ∧ s y ^ 2 ≤ 3 ∧ |s y ^ 2 - c i p y| ≤ ε := by
    have hBc (a b) : ContinuousOn (fun y ↦ dMat A f θ k i y a b) (A.ball i) :=
      (((A.continuousOn_defectBilin_chartSymm i (hf.of_le (by simp)) (eb a) (eb b)).sub
        ((A.continuousOn_defectBilin_chartSymm i (hf₀_sm.of_le (by simp)) (eb a) (eb b))
          |>.const_smul η₁)).const_smul (1 / r))
    obtain ⟨s, hsm, hbd⟩ := exists_contDiff_approx_c0_on_compact (A.isOpen_ball i)
      (A.isCompact_chart_image_tsupport i) (A.chart_image_tsupport_subset_ball i)
      (ContinuousOn.sqrt (by
        simp only [c, rankOneCoeff_apply]; split_ifs
        · exact ContinuousOn.sub (hBc _ _) continuousOn_const
        · exact ContinuousOn.add continuousOn_const (hBc _ _)
        · exact ContinuousOn.sub continuousOn_const (hBc _ _)) :
        ContinuousOn (fun y ↦ Real.sqrt (c i p y)) (A.ball i))
      (by positivity : 0 < ε / 4)
    refine ⟨s, hsm, fun y hy ↦ ?_⟩
    have hcb : 1 / (4 * (n : ℝ)) ≤ c i p y ∧ c i p y ≤ 2 := rankOneCoeff_bounds hn _
      (matClose hn A hθ h1θ hinv i (A.chart_image_tsupport_subset_ball i hy)) p
    have hd := abs_le.mp (show |s y - Real.sqrt (c i p y)| < ε / 4 by
      simpa [Real.norm_eq_abs] using hbd y hy).le
    have hsqc := Real.sq_sqrt (le_trans (by positivity) hcb.1)
    have hunn := Real.sqrt_nonneg (c i p y)
    have hu : Real.sqrt (c i p y) ≤ 3 / 2 := by nlinarith only [hcb.2, hsqc, hunn]
    have hsnn : 0 ≤ s y := by nlinarith only [hd.1, hcb.1, hε4, h4n, hε, hsqc, hunn]
    have hse : |s y ^ 2 - c i p y| ≤ ε := by
      rw [abs_le]; constructor <;> nlinarith only [hd, hsnn, hu, hε, hε4, h4n, hunn, hsqc]
    exact ⟨hsnn, by linarith [(abs_le.mp hse).2, hcb.2, hε4, h4n], hse⟩
  choose s hs_sm hs_bd using hsq
  let a i p y := Real.sqrt r * A.psiChart i y * s i p y
  have h0 {i p y} (hy : y ∉ A.chart i '' tsupport (A.psi i)) : a i p y = 0 := by
    simp [a, A.psiChart_eq_zero_of_notMem i hy]
  have hamp (i p x) : amp A a (i, p) x ^ 2 = r * A.psi i x ^ 2 * s i p (A.chart i x) ^ 2 := by
    by_cases hD : x ∈ A.chartDom i
    · simp [amp, hD, a, A.psiChart_comp_chart i hD, mul_pow, hr.le]
    · simp [amp, hD, image_eq_zero_of_notMem_tsupport
        (mt (A.tsupport_psi_subset_chartDom i ·) hD)]
  have hcn (t : ℝ) : ∑ _p : Fin n × Fin n, t = (n : ℝ) ^ 2 * t := by simp [sq]
  refine ⟨a, fun i p ↦ ⟨by have := A.contDiff_psiChart i; have := hs_sm i p; fun_prop,
    closure_minimal (fun y hy ↦ by_contra fun h ↦ hy (h0 h))
      (A.isCompact_chart_image_tsupport i).isClosed,
    fun y ↦ if hy : y ∈ A.chart i '' tsupport (A.psi i) then by
      have h := hs_bd i p y hy; have hψ := A.psiChart_nonneg i y
      have ha2 : a i p y ^ 2 ≤ r * 1 * 3 := by
        rw [show a i p y ^ 2 = r * A.psiChart i y ^ 2 * s i p y ^ 2 by simp [a, mul_pow, hr.le]]
        gcongr; exacts [by nlinarith only [hψ, A.psiChart_le_one i y], h.2.1]
      exact ⟨by have := h.1; positivity,
        by nlinarith only [ha2, Real.sq_sqrt (by positivity : 0 ≤ 3 * r), Real.sqrt_nonneg (3 * r)]⟩
    else by simp [h0 hy, Real.sqrt_nonneg]⟩,
    fun x ↦ ?_, fun x v ↦ ?_⟩
  · rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ ?_ :
        _ ≤ ∑ i, ∑ _p : Fin n × Fin n, r * A.psi i x ^ 2 * 3).trans_eq ?_
    · by_cases hx : x ∈ tsupport (A.psi i)
      · rw [hamp]; gcongr; exact (hs_bd i p _ ⟨x, hx, rfl⟩).2.1
      · simp [hamp, image_eq_zero_of_notMem_tsupport hx]
    · simp only [hcn, ← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, A.hpsi_sum_sq, mul_one]; ring
  · rw [Fintype.sum_prod_type, ← one_mul (defectQuad I f x v - _)]
    nth_rw 1 [← A.hpsi_sum_sq x]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_ :
        _ ≤ ∑ i, A.psi i x ^ 2 * (r * ((n : ℝ) ^ 2 * (ε * ((8 / 7) * defectQuad I f₀ x v)))))
      |>.trans_eq ?_)
    · by_cases hx : x ∈ tsupport (A.psi i)
      · have hD := A.tsupport_psi_subset_chartDom i hx
        have hex : defectQuad I f x v - η₁ * defectQuad I f₀ x v =
            r * ∑ p, c i p (A.chart i x) * dir A (i, p) x v ^ 2 := by
          rw [sum_rankOneCoeff_mul_inner_sq hn (dMat A f θ k i (A.chart i x))
            (fun a b ↦ by simp only [dMat, defectBilin_symm]) (A.dChart i x v),
            ← A.defectQuad_dChart_eq i hD (hf.mdifferentiable (by simp) x) v,
            ← A.defectQuad_dChart_eq i hD (hf₀_sm.mdifferentiable (by simp) x) v,
            A.defectQuad_chartSymm_eq_sum, A.defectQuad_chartSymm_eq_sum]
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [dMat, r, η₁]; field_simp
        rw [show ∑ p, amp A a (i, p) x ^ 2 * dir A (i, p) x v ^ 2 -
              A.psi i x ^ 2 * (defectQuad I f x v - η₁ * defectQuad I f₀ x v) =
            A.psi i x ^ 2 * r * ∑ p, (s i p (A.chart i x) ^ 2 - c i p (A.chart i x)) *
              dir A (i, p) x v ^ 2 by
            rw [hex]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [hamp]; ring,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ A.psi i x ^ 2 * r), mul_assoc]
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦ ?_ :
            _ ≤ ∑ _p : Fin n × Fin n, ε * ((8 / 7) * defectQuad I f₀ x v)).trans_eq (hcn _))
        rw [abs_mul, abs_of_nonneg (sq_nonneg (dir A (i, p) x v))]
        gcongr
        · exact (hs_bd i p _ ⟨x, hx, rfl⟩).2.2
        · exact le_trans (show _ ≤ ‖A.dChart i x v‖ ^ 2 by
            simpa [dir, norm_rankOneDir, sq_le_sq] using
              abs_real_inner_le_norm (rankOneDir p) (A.dChart i x v))
            (by linarith [(A.defectQuad_bounds hn i hD (hf₀_sm.mdifferentiable (by simp) x) v).1])
      · simp [hamp, image_eq_zero_of_notMem_tsupport hx]
    · rw [← Finset.sum_mul, A.hpsi_sum_sq, one_mul]
      simp only [ε, r, pow_succ]; field_simp; ring

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
include hn hN hf₀_sm hf₀_ss in
private theorem iterSteps {f : M → EuclideanSpace ℝ (Fin N)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f) (hfinj : Injective f)
    (hstart : ∀ x (v : TangentSpace I x),
      (3 / 4 : ℝ) * c₀ ^ 2 * defectQuad I f₀ x v ≤ ‖mvfderiv I f x v‖ ^ 2)
    {rk : ℝ} (hrk : 0 < rk) (hMa : Real.sqrt (3 * rk) ≤ (c₀ / 2) / (16 * (2 : ℝ) ^ n))
    (a : Fin A.m → Fin n × Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i p, ContDiff ℝ ∞ (a i p) ∧ tsupport (a i p) ⊆ A.chart i '' tsupport (A.psi i) ∧
      ∀ y, 0 ≤ a i p y ∧ a i p y ≤ Real.sqrt (3 * rk))
    {νs τs : ℝ} (hνs : 0 < νs) (hτs : 0 < τs)
    (hτc : (A.m : ℝ) * (n : ℝ) ^ 2 * τs ≤ (7 / 96 : ℝ) * c₀ ^ 2)
    (S : Finset (Fin A.m × Fin n × Fin n)) :
    ∃ fS : M → EuclideanSpace ℝ (Fin N),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ fS ∧
      Injective fS ∧
      (∀ x, ‖fS x - f x‖ ≤ (S.card : ℝ) * νs) ∧
      (∀ x (v : TangentSpace I x),
        ‖mvfderiv I fS x v - mvfderiv I f x v‖ ≤
          (S.card : ℝ) * (((2 : ℝ) ^ n * 6 + 2) * Real.sqrt rk) * ‖v‖) ∧
      (∀ x (v : TangentSpace I x),
        |‖mvfderiv I fS x v‖ ^ 2 - ‖mvfderiv I f x v‖ ^ 2 -
            ∑ q ∈ S, amp A a q x ^ 2 * dir A q x v ^ 2| ≤
          ((3 * rk / c₀ ^ 2) * (∑ q ∈ S, amp A a q x ^ 2) + (S.card : ℝ) * τs) *
            (8 / 7 : ℝ) * defectQuad I f₀ x v) ∧
      (∀ x (v : TangentSpace I x),
        ‖mvfderiv I f x v‖ ^ 2 - (S.card : ℝ) * τs * (8 / 7 : ℝ) * defectQuad I f₀ x v ≤
          ‖mvfderiv I fS x v‖ ^ 2) := by
  have hMeq : Real.sqrt (3 * rk) ^ 2 / (4 * (c₀ / 2) ^ 2) = 3 * rk / c₀ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hC1 : ((2 : ℝ) ^ n * ((3 / 2 : ℝ) * Real.sqrt (3 * rk)) + Real.sqrt rk) * 2 ≤
      ((2 : ℝ) ^ n * 6 + 2) * Real.sqrt rk := by
    have hM2 : Real.sqrt (3 * rk) ≤ 2 * Real.sqrt rk := by
      nlinarith only [hrk, Real.sq_sqrt (by positivity : 0 ≤ 3 * rk), Real.sq_sqrt hrk.le,
        Real.sqrt_nonneg (3 * rk), Real.sqrt_nonneg rk]
    nlinarith only [hM2, show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, hfinj, by simp, fun _ _ ↦ by rw [sub_self]; simp, by simp, by simp⟩
  | @insert q S hqS ih =>
    obtain ⟨fS, hfS, hfSinj, hfSc0, hfSc1, hfSq, hfSlb⟩ := ih
    have hSτ : (S.card : ℝ) * τs ≤ (7 / 96 : ℝ) * c₀ ^ 2 :=
      le_trans (by gcongr; simpa [Fintype.card_prod, sq] using
        (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ S)) hτc
    obtain ⟨h1, h2, h3⟩ := ha q.1 q.2
    obtain ⟨f', hf', _, hfinj', hc0', hc1', hq', hlb'⟩ :=
      exists_manifoldPrimitiveStep hn hN hf₀_sm hf₀_ss A q.1 q.2 hfS hfSinj (by positivity)
        (by linarith : c₀ / 2 < (3 / 4 : ℝ) * c₀) (fun y hy w ↦ by
          rw [A.fderiv_comp_chartSymm q.1 hy (hfS.mdifferentiable (by simp) _)]
          let v := A.dChartSymm q.1 y w; have hdq := A.defectQuad_chartSymm_bounds hn q.1 hy w
          have hsq : (((3 / 4 : ℝ) * c₀) * ‖w‖) ^ 2 ≤ ‖mvfderiv I fS _ v‖ ^ 2 := by
            nlinarith only [hfSlb _ v, hstart _ v, hdq.1, hdq.2, hSτ, sq_nonneg c₀,
              sq_nonneg ‖w‖, show 0 ≤ (S.card : ℝ) * τs by positivity]
          nlinarith only [hsq, norm_nonneg (mvfderiv I fS _ v)])
        h1 h2 (fun y ↦ (h3 y).1) (Real.sqrt_nonneg _) hMa (fun y ↦ (h3 y).2) hνs hτs
        (by positivity : 0 < Real.sqrt rk)
    have hins : ((insert q S).card : ℝ) = S.card + 1 := by simp [hqS]
    refine ⟨f', hf', hfinj', fun x ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_⟩ <;> rw [hins]
    · rw [add_mul, one_mul]
      linarith [norm_sub_le_norm_sub_add_norm_sub (f' x) (fS x) (f x), hc0' x, hfSc0 x]
    · rw [add_mul, add_mul, one_mul]
      nlinarith only [norm_sub_le_norm_sub_add_norm_sub (mvfderiv I f' x v) (mvfderiv I fS x v)
        (mvfderiv I f x v), hfSc1 x v, hc1' x v, hC1, norm_nonneg v]
    · rw [Finset.sum_insert hqS, Finset.sum_insert hqS, abs_le]
      have h1 := abs_le.mp (hMeq ▸ hq' x v)
      have h2 := abs_le.mp (hfSq x v)
      simp only [mul_add, add_mul, one_mul] at h1 h2 ⊢; constructor <;> linarith
    · rw [add_mul, one_mul, add_mul, add_mul]; linarith [hlb' x v, hfSlb x v]

include hn hN hf₀_sm hf₀_ss in
theorem exists_nashKuiperStage
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀_lb : ∀ x (v : TangentSpace I x), c₀ * ‖v‖ ≤ ‖mvfderiv I f₀ x v‖)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    (hθ_c0 : θ / (32 * (n : ℝ)) ≤ c₀ ^ 2 / 4)
    (hθ_Ma : Real.sqrt (3 * θ) ≤ (c₀ / 2) / (16 * (2 : ℝ) ^ n))
    (hθ_quart : (72 * (n : ℝ) ^ 2 / (7 * c₀ ^ 2)) * θ ≤ 1 / (128 * (n : ℝ)))
    (k : ℕ)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hf_inj : Injective f)
    (hf_inv : ∀ x (v : TangentSpace I x),
      |defectQuad I f x v - (1 - θ) ^ k * defectQuad I f₀ x v| ≤
        (θ * (1 - θ) ^ k / (32 * (n : ℝ))) * defectQuad I f₀ x v)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ f_next : M → EuclideanSpace ℝ (Fin N),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f_next ∧
      Injective f_next ∧
      (∀ x, ‖f_next x - f x‖ < ν) ∧
      (∀ x (v : TangentSpace I x),
        ‖mvfderiv I f_next x v - mvfderiv I f x v‖ ≤
          ((A.m : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ n * 6 + 2)) *
            Real.sqrt (θ * (1 - θ) ^ k) * ‖v‖) ∧
      (∀ x (v : TangentSpace I x),
        |defectQuad I f_next x v - (1 - θ) ^ (k + 1) * defectQuad I f₀ x v| ≤
          (θ * (1 - θ) ^ (k + 1) / (32 * (n : ℝ))) * defectQuad I f₀ x v) := by
  have hm₀ : (0 : ℝ) < A.m := Nat.cast_pos.mpr A.hm
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1θ : 0 < 1 - θ := by linarith
  let η₁ := (1 - θ) ^ (k + 1)
  let r := θ * (1 - θ) ^ k
  let σ₁ := θ * η₁ / (32 * (n : ℝ))
  let K : ℝ := (A.m : ℝ) * (n : ℝ) ^ 2
  have hK : 0 < K := by positivity
  have hη1 : (1 - θ) ^ k ≤ 1 := pow_le_one₀ h1θ.le (by linarith)
  have hr : 0 < r := by positivity
  have hrθ : r ≤ θ := by nlinarith only [hθ_pos, hη1]
  have hσ : r / (32 * (n : ℝ)) ≤ c₀ ^ 2 / 4 := le_trans (by gcongr) hθ_c0
  obtain ⟨a, ha, hsum_a, herr⟩ := smoothAmp hn hf₀_sm A hθ_pos h1θ k hf_sm hf_inv
  let τ := min ((7 / 32 : ℝ) * σ₁) ((7 / 96 : ℝ) * c₀ ^ 2)
  have hKτ : K * (τ / K) = τ := by field_simp
  obtain ⟨f', hf', hfinj', hc0', hc1', hq', _⟩ :=
    iterSteps hn hN hf₀_sm hf₀_ss A hc₀_pos hf_sm hf_inj (fun x v ↦ by
      have hf0 : (c₀ * ‖v‖) ^ 2 ≤ ‖mvfderiv I f₀ x v‖ ^ 2 := by gcongr; exact hc₀_lb x v
      nlinarith only [(abs_le.mp (hf_inv x v)).2, defectQuad_apply I f x v, hσ, hf0, hη1,
        defectQuad_nonneg_of_short I hf₀_ss x v, defectQuad_le_norm_sq I f₀ x v,
        sq_nonneg c₀, defectQuad_apply I f₀ x v])
      hr (le_trans (by gcongr) hθ_Ma) a ha
      (by positivity : 0 < ν / (K + 1)) (by positivity : 0 < τ / K)
      (hKτ.le.trans (min_le_right _ _)) Finset.univ
  rw [show ((Finset.univ : Finset (Fin A.m × Fin n × Fin n)).card : ℝ) = K by
    simp [K, Fintype.card_prod, sq]] at hc0' hc1' hq'
  refine ⟨f', hf', hfinj', fun x ↦ (hc0' x).trans_lt (by field_simp; nlinarith only [hν]),
    fun x v ↦ (hc1' x v).trans_eq (by simp only [K]; ring), fun x v ↦ ?_⟩
  have hqt : (3 * r / c₀ ^ 2) * (∑ q, amp A a q x ^ 2) * (8 / 7) ≤ σ₁ / 2 := by
    refine le_trans (show _ ≤ (3 * r / c₀ ^ 2) * (3 * (n : ℝ) ^ 2 * r) * (8 / 7) by
      gcongr; exact hsum_a x) ?_
    simp only [σ₁, η₁, pow_succ]; field_simp at hθ_quart ⊢
    have h1 : 9216 * (n : ℝ) ^ 3 * r ^ 2 ≤ 7 * c₀ ^ 2 * r := by
      nlinarith only [hθ_quart, hrθ, hr, show (0 : ℝ) ≤ (n : ℝ) ^ 3 * r by positivity]
    nlinarith only [h1, hθ_le, show (0 : ℝ) ≤ 7 * c₀ ^ 2 * r by positivity,
      show 7 * c₀ ^ 2 * θ * (1 - θ) * (1 - θ) ^ k = 7 * c₀ ^ 2 * r * (1 - θ) by simp only [r]; ring]
  have hτ : τ ≤ (7 / 32 : ℝ) * σ₁ := min_le_left _ _
  rw [abs_le]; dsimp only [σ₁, η₁] at hqt hτ
  constructor <;> nlinarith only [abs_le.mp (hKτ ▸ hq' x v), abs_le.mp (herr x v), hqt, hτ,
    defectQuad_apply I f x v, defectQuad_apply I f' x v, defectQuad_nonneg_of_short I hf₀_ss x v]

end NashKuiper
end TauCeti

end
