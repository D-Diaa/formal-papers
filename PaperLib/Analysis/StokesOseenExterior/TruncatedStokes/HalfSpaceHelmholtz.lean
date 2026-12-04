module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceIbp

/-!
# Half-Space Stokes Corrector: Scalar Helmholtz Boundary-Shift Operator

Constructs the scalar Helmholtz boundary-shift operator `blBShift` ($\mathcal{B}_a(v)$) on
$\mathbb{R}^3_+ = \{x_3 > 0\}$ for $\mathrm{Re}\,\lambda > 0$ and $1 < q < \infty$, together with
its weak gradient and Hessian, pointwise PDE $\lambda b - \Delta b = 0$, $\lambda$-uniform $L^q$
estimate, and $L^q$–$L^r$ compatibility.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap

/-! ### Section 3: Scalar Helmholtz Boundary-Shift Operator `blBShift` -/

section HelmholtzShift

/-- Scalar Helmholtz boundary-shift operator
$\mathcal{B}_a(v) = \mathrm{blOp3}(a e^{-(x+y)B})(\partial_2 v) -
\mathrm{blOp3}(a B e^{-(x+y)B})(v)$. -/
def blBShift {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3) : Euclid3 → ℂ :=
  fun x ↦ blOp3 hq ((hmExpB hlam).mul_left_mihlin ha)
      ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x -
    blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha) hv x

/-- Weak gradient of `blBShift`. -/
def blBShiftGrad {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3) : Euclid3 → Vec3C :=
  fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    match k with
    | ⟨0, _⟩ =>
      blOp3 hq ((hmTauExpB hlam 0).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x -
      blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDv) x
    | ⟨1, _⟩ =>
      blOp3 hq ((hmTauExpB hlam 1).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x -
      blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDv) x
    | ⟨2, _⟩ =>
      -blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x +
      blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha) (hv.const_mul (blSqrt lam)) x -
      blOp3 hq ((hmTauExpB hlam 0).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDv) x -
      blOp3 hq ((hmTauExpB hlam 1).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDv) x

private def blBShiftHessTang {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {D2v : Euclid3 → Mat3C} (hD2v : MemLp D2v (pQ3 q) μHs3) (k l : Fin 2) : Euclid3 → ℂ :=
  fun x ↦
    blOp3 hq ((hmTauExpB hlam k).mul_left_mihlin ha)
      ((EuclideanSpace.proj (𝕜 := ℂ) (2, l.castSucc)).comp_memLp' hD2v) x -
    blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
      ((EuclideanSpace.proj (𝕜 := ℂ) (k.castSucc, l.castSucc)).comp_memLp' hD2v) x

private def blBShiftHessMixed {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hDv : MemLp Dv (pQ3 q) μHs3) (hD2v : MemLp D2v (pQ3 q) μHs3) (k : Fin 2) : Euclid3 → ℂ :=
  fun x ↦
    -blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
      ((EuclideanSpace.proj (𝕜 := ℂ) (2, k.castSucc)).comp_memLp' hD2v) x +
    blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha)
      (((EuclideanSpace.proj (𝕜 := ℂ) k.castSucc).comp_memLp' hDv).const_mul (blSqrt lam)) x -
    blOp3 hq ((hmTauExpB hlam 0).mul_left_mihlin ha)
      ((EuclideanSpace.proj (𝕜 := ℂ) (0, k.castSucc)).comp_memLp' hD2v) x -
    blOp3 hq ((hmTauExpB hlam 1).mul_left_mihlin ha)
      ((EuclideanSpace.proj (𝕜 := ℂ) (1, k.castSucc)).comp_memLp' hD2v) x

/-- Weak Hessian of `blBShift`. -/
def blBShiftHess {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
    (hD2v : MemLp D2v (pQ3 q) μHs3) : Euclid3 → Mat3C :=
  fun x ↦ WithLp.toLp 2 fun kl : Fin 3 × Fin 3 ↦
    match kl.1, kl.2 with
    | ⟨0, _⟩, ⟨0, _⟩ => blBShiftHessTang hq hlam ha hD2v 0 0 x
    | ⟨0, _⟩, ⟨1, _⟩ => blBShiftHessTang hq hlam ha hD2v 0 1 x
    | ⟨1, _⟩, ⟨0, _⟩ => blBShiftHessTang hq hlam ha hD2v 1 0 x
    | ⟨1, _⟩, ⟨1, _⟩ => blBShiftHessTang hq hlam ha hD2v 1 1 x
    | ⟨2, _⟩, ⟨0, _⟩ => blBShiftHessMixed hq hlam ha hDv hD2v 0 x
    | ⟨2, _⟩, ⟨1, _⟩ => blBShiftHessMixed hq hlam ha hDv hD2v 1 x
    | ⟨0, _⟩, ⟨2, _⟩ => blBShiftHessMixed hq hlam ha hDv hD2v 0 x
    | ⟨1, _⟩, ⟨2, _⟩ => blBShiftHessMixed hq hlam ha hDv hD2v 1 x
    | ⟨2, _⟩, ⟨2, _⟩ =>
      lam * blBShift hq hlam ha hv hDv x -
        blBShiftHessTang hq hlam ha hD2v 0 0 x -
        blBShiftHessTang hq hlam ha hD2v 1 1 x

lemma blBShift_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3) :
    MemLp (blBShift hq hlam ha hv hDv) (pQ3 q) μHs3 :=
  (blOp3_memLp hq _ _).sub (blOp3_memLp hq _ _)

lemma blBShiftGrad_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3) :
    MemLp (blBShiftGrad hq hlam ha hv hDv) (pQ3 q) μHs3 := by
  refine memLp_toLp_hh fun k ↦ ?_
  fin_cases k
  · exact (blOp3_memLp hq _ _).sub (blOp3_memLp hq _ _)
  · exact (blOp3_memLp hq _ _).sub (blOp3_memLp hq _ _)
  · exact (((blOp3_memLp hq _ _).neg.add (blOp3_memLp hq _ _)).sub
      (blOp3_memLp hq _ _)).sub (blOp3_memLp hq _ _)

lemma blBShiftHess_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
    (hD2v : MemLp D2v (pQ3 q) μHs3) :
    MemLp (blBShiftHess hq hlam ha hv hDv hD2v) (pQ3 q) μHs3 := by
  have ht (k l : Fin 2) : MemLp (blBShiftHessTang hq hlam ha hD2v k l) (pQ3 q) μHs3 :=
    (blOp3_memLp hq _ _).sub (blOp3_memLp hq _ _)
  have hm (k : Fin 2) : MemLp (blBShiftHessMixed hq hlam ha hDv hD2v k) (pQ3 q) μHs3 :=
    (((blOp3_memLp hq _ _).neg.add (blOp3_memLp hq _ _)).sub
      (blOp3_memLp hq _ _)).sub (blOp3_memLp hq _ _)
  refine memLp_toLp_hh fun kl ↦ ?_
  rcases kl with ⟨k, l⟩
  fin_cases k <;> fin_cases l
  · exact ht 0 0
  · exact ht 0 1
  · exact hm 0
  · exact ht 1 0
  · exact ht 1 1
  · exact hm 1
  · exact hm 0
  · exact hm 1
  · exact (((blBShift_memLp hq hlam ha hv hDv).const_mul lam).sub (ht 0 0)).sub (ht 1 1)

/-- Pointwise Helmholtz PDE: $\lambda \mathcal{B}_a(v) - \Delta \mathcal{B}_a(v) = 0$. -/
lemma blBShift_pde {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
    (hD2v : MemLp D2v (pQ3 q) μHs3) (x : Euclid3) :
    lam * blBShift hq hlam ha hv hDv x -
      ∑ k : Fin 3, blBShiftHess hq hlam ha hv hDv hD2v x (k, k) = 0 := by
  rw [Fin.sum_univ_three]
  change lam * blBShift hq hlam ha hv hDv x -
    (blBShiftHessTang hq hlam ha hD2v 0 0 x + blBShiftHessTang hq hlam ha hD2v 1 1 x +
      (lam * blBShift hq hlam ha hv hDv x - blBShiftHessTang hq hlam ha hD2v 0 0 x -
        blBShiftHessTang hq hlam ha hD2v 1 1 x)) = 0
  ring

private lemma hasDerivAt_a_expB {lam : ℂ} (a : Euc2 → ℂ)
    (y : ℝ) (ξ' : Euc2) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ξ' * Complex.exp (-((t + y : ℝ) : ℂ) * blB lam ξ'))
      (-(a ξ' * (blB lam ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -((t + y : ℝ) : ℂ) * blB lam ξ') (-blB lam ξ') x := by
    have hadd : HasDerivAt (fun t : ℝ ↦ ((t + y : ℝ) : ℂ)) 1 x := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y : ℂ)
      simpa [Complex.ofReal_add] using h
    simpa using (hadd.neg).mul_const (blB lam ξ')
  have h2 := (h1.cexp).const_mul (a ξ')
  exact h2.congr_deriv (by ring)

private lemma hasDerivAt_a_blB_expB {lam : ℂ} (hlam : 0 < lam.re) (a : Euc2 → ℂ)
    (y : ℝ) (ξ' : Euc2) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ξ' * (blB lam ξ' * Complex.exp (-((t + y : ℝ) : ℂ) * blB lam ξ')))
      (-(a ξ' * (lam * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ'))) +
        blTau 0 ξ' * (a ξ' * (blTau 0 ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ'))) +
        blTau 1 ξ' * (a ξ' * (blTau 1 ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')))) x := by
  have h1 := (hasDerivAt_a_expB (lam := lam) a y ξ' x).const_mul (blB lam ξ')
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
  have hBsq := blB_sq hlam ξ'
  have htau := blTau_sq_sum ξ'
  let he := Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')
  linear_combination -(a ξ' * he) * hBsq - (a ξ' * he) * htau

/-- Weak gradient of `blBShift`. -/
theorem blBShift_hasWeakGrad {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
    (hgrad : HasWeakGradScalarOn halfSpace3 v Dv) :
    HasWeakGradScalarOn halfSpace3
      (blBShift hq hlam ha hv hDv) (blBShiftGrad hq hlam ha hv hDv) := by
  intro k
  have hDv2 := (EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv
  fin_cases k
  · have h1 := blOp3_hasWeakDeriv_tang hq 0 ((hmExpB hlam).mul_left_mihlin ha)
      ((hmTauExpB hlam 0).mul_left_mihlin ha) (fun _ _ _ _ _ _ ↦ by ring) hDv2
    have h2 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq ((hmBExpB hlam).mul_left_mihlin ha) 0
      hv hDv hgrad
    exact h1.sub h2
  · have h1 := blOp3_hasWeakDeriv_tang hq 1 ((hmExpB hlam).mul_left_mihlin ha)
      ((hmTauExpB hlam 1).mul_left_mihlin ha) (fun _ _ _ _ _ _ ↦ by ring) hDv2
    have h2 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq ((hmBExpB hlam).mul_left_mihlin ha) 1
      hv hDv hgrad
    exact h1.sub h2
  · have h1 := blOp3_hasWeakDeriv_norm hq ((hmExpB hlam).mul_left_mihlin ha)
      ((hmBExpB hlam).mul_left_mihlin ha).neg
      (fun y _ ξ' _ x _ ↦ hasDerivAt_a_expB a y ξ' x) hDv2
    have h2 := blOp3_hasWeakDeriv_norm_split hq ((hmBExpB hlam).mul_left_mihlin ha)
      (((hmExpB hlam).mul_left_mihlin ha).smul lam).neg
      ((hmTauExpB hlam 0).mul_left_mihlin ha) ((hmTauExpB hlam 1).mul_left_mihlin ha)
      (fun y _ ξ' _ x _ ↦ (hasDerivAt_a_blB_expB hlam a y ξ' x).congr_deriv (by ring))
      hv hDv hgrad
    have hsub := h1.sub h2
    refine hsub.congr_ae EventuallyEq.rfl ?_
    have hn1 := blOp3_neg_sym hq ((hmBExpB hlam).mul_left_mihlin ha) hDv2
    have hn2 := blOp3_neg_sym hq (((hmExpB hlam).mul_left_mihlin ha).smul lam) hv
    have hs2 := blOp3_smul_sym hq lam ((hmExpB hlam).mul_left_mihlin ha) hv
    have hlam_ae := lam_mul_blOp3_expB_ae hq hlam ha hv
    filter_upwards [hn1, hn2, hs2, hlam_ae] with x h1x h2x h3x h4x
    change blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha).neg hDv2 x -
        (blOp3 hq (((hmExpB hlam).mul_left_mihlin ha).smul lam).neg hv x + _ + _) = _
    rw [h1x, h2x, h3x, h4x]
    dsimp only [blBShiftGrad]
    ring

/-- Weak second derivatives of `blBShift` (both gradient-of-gradient and multi-index order 2). -/
theorem blBShift_hasWeakHess {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
    (hD2v : MemLp D2v (pQ3 q) μHs3)
    (hgrad : HasWeakGradScalarOn halfSpace3 v Dv)
    (hhess : ∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
      (fun x ↦ Dv x k) (fun x ↦ D2v x (k, l)))
    (hsymm : ∀ k l : Fin 3, (fun x ↦ D2v x (k, l)) =ᵐ[μHs3] (fun x ↦ D2v x (l, k))) :
    ∀ k l : Fin 3,
      HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k + unitMultiIndex l)
        (blBShift hq hlam ha hv hDv) (fun x ↦ blBShiftHess hq hlam ha hv hDv hD2v x (k, l)) ∧
      HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
        (fun x ↦ blBShiftGrad hq hlam ha hv hDv x k)
        (fun x ↦ blBShiftHess hq hlam ha hv hDv hD2v x (k, l)) := by
  have hDv_mem (k : Fin 3) : MemLp (fun x ↦ Dv x k) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) k).comp_memLp' hDv
  have hD2v_mem (k l : Fin 3) : MemLp (fun x ↦ D2v x (k, l)) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (k, l)).comp_memLp' hD2v
  have hDv_grad (k : Fin 3) : HasWeakGradScalarOn halfSpace3 (fun x ↦ Dv x k)
      (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2v x (k, l)) := fun l ↦ hhess k l
  have hDv_row (k : Fin 3) : MemLp (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2v x (k, l))
      (pQ3 q) μHs3 := memLp_toLp_hh fun l ↦ hD2v_mem k l
  have hrow_proj {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
      (k l : Fin 3) :
      blOp3 hq hm ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) l).comp_memLp' (hDv_row k)) =ᵐ[μHs3]
        blOp3 hq hm ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (k, l)).comp_memLp' hD2v) :=
    blOp3_congr_fun hq hm _ _ (Eventually.of_forall fun _ ↦ rfl)
  have hgrad_b := blBShift_hasWeakGrad hq hlam ha hv hDv hgrad
  have h2nd : ∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
      (fun x ↦ blBShiftGrad hq hlam ha hv hDv x k)
      (fun x ↦ blBShiftHess hq hlam ha hv hDv hD2v x (k, l)) := by
    intro k l
    have ht_step : ∀ (k' l' : Fin 2), HasComplexMultiIndexWeakDeriv halfSpace3
        (unitMultiIndex l'.castSucc) (fun x ↦ blBShiftGrad hq hlam ha hv hDv x k'.castSucc)
        (blBShiftHessTang hq hlam ha hD2v k' l') := fun k' l' ↦ by
      have h1 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq ((hmTauExpB hlam k').mul_left_mihlin ha)
        l' (hDv_mem 2) (hDv_row 2) (hDv_grad 2)
      have h2 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq ((hmBExpB hlam).mul_left_mihlin ha)
        l' (hDv_mem k'.castSucc) (hDv_row k'.castSucc) (hDv_grad k'.castSucc)
      refine (h1.sub h2).congr_ae ?_ ?_
      · fin_cases k' <;> exact EventuallyEq.rfl
      · filter_upwards [hrow_proj ((hmTauExpB hlam k').mul_left_mihlin ha) 2 l'.castSucc,
          hrow_proj ((hmBExpB hlam).mul_left_mihlin ha) k'.castSucc l'.castSucc] with x e1 e2
        dsimp only [blBShiftHessTang, Pi.sub_apply]
        rw [e1, e2]
    have hmix_2k : ∀ (k' : Fin 2), HasComplexMultiIndexWeakDeriv halfSpace3
        (unitMultiIndex k'.castSucc) (fun x ↦ blBShiftGrad hq hlam ha hv hDv x 2)
        (blBShiftHessMixed hq hlam ha hDv hD2v k') := fun k' ↦ by
      have h1 := (blOp3_hasWeakDeriv_tang_of_mem_w1q hq ((hmBExpB hlam).mul_left_mihlin ha) k'
        (hDv_mem 2) (hDv_row 2) (hDv_grad 2)).smul (-1)
      have h2 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq ((hmSqrtExpB hlam).mul_left_mihlin ha) k'
        (hv.const_mul (blSqrt lam)) (hDv.const_smul (blSqrt lam))
        (fun j ↦ (hgrad j).smul (blSqrt lam))
      have h3 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq ((hmTauExpB hlam 0).mul_left_mihlin ha) k'
        (hDv_mem 0) (hDv_row 0) (hDv_grad 0)
      have h4 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq ((hmTauExpB hlam 1).mul_left_mihlin ha) k'
        (hDv_mem 1) (hDv_row 1) (hDv_grad 1)
      have h2c : blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha)
            ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) k'.castSucc).comp_memLp'
              (hDv.const_smul (blSqrt lam))) =ᵐ[μHs3]
          blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha)
            (((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) k'.castSucc).comp_memLp'
              hDv).const_mul (blSqrt lam)) :=
        blOp3_congr_fun hq _ _ _ (Eventually.of_forall fun x ↦ by simp)
      refine (((h1.add h2).sub h3).sub h4).congr_ae
        (Eventually.of_forall fun x ↦ by simp [blBShiftGrad]) ?_
      filter_upwards [hrow_proj ((hmBExpB hlam).mul_left_mihlin ha) 2 k'.castSucc, h2c,
        hrow_proj ((hmTauExpB hlam 0).mul_left_mihlin ha) 0 k'.castSucc,
        hrow_proj ((hmTauExpB hlam 1).mul_left_mihlin ha) 1 k'.castSucc] with x e1 e2 e3 e4
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, blBShiftHessMixed]
      rw [e1, e2, e3, e4]
      ring
    have hmix_k2 : ∀ (k' : Fin 2), HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
        (fun x ↦ blBShiftGrad hq hlam ha hv hDv x k'.castSucc)
        (blBShiftHessMixed hq hlam ha hDv hD2v k') := fun k' ↦ by
      have h1 : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
          (blOp3 hq ((hmTauExpB hlam k').mul_left_mihlin ha) (hDv_mem 2))
          (fun x ↦ -blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
            ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (2, k'.castSucc)).comp_memLp' hD2v)
            x) := by
        fin_cases k'
        · have hd := blOp3_hasWeakDeriv_norm_split hq ((hmTauExpB hlam 0).mul_left_mihlin ha)
            isHardyMihlinSymbol_zero ((hmBExpB hlam).mul_left_mihlin ha).neg
            isHardyMihlinSymbol_zero (fun y _ ξ' _ x _ ↦
              ((hasDerivAt_a_expB a y ξ' x).const_mul (blTau 0 ξ')).congr_of_eventuallyEq
                (Eventually.of_forall fun t ↦ by ring) |>.congr_deriv (by ring))
            (hDv_mem 2) (hDv_row 2) (hDv_grad 2)
          refine hd.congr_ae EventuallyEq.rfl ?_
          have hz0 := blOp3_zero_sym hq (hDv_mem 2)
          have hz1 := blOp3_zero_sym hq
            ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 1).comp_memLp' (hDv_row 2))
          have hn := blOp3_neg_sym hq ((hmBExpB hlam).mul_left_mihlin ha)
            ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).comp_memLp' (hDv_row 2))
          have hr := hrow_proj ((hmBExpB hlam).mul_left_mihlin ha) 2 0
          filter_upwards [hz0, hz1, hn, hr] with x h0x h1x hnx hrx
          simp only [Pi.zero_apply] at h0x h1x
          rw [h0x, h1x, hnx, hrx]; ring
        · have hd := blOp3_hasWeakDeriv_norm_split hq ((hmTauExpB hlam 1).mul_left_mihlin ha)
            isHardyMihlinSymbol_zero isHardyMihlinSymbol_zero
            ((hmBExpB hlam).mul_left_mihlin ha).neg (fun y _ ξ' _ x _ ↦
              ((hasDerivAt_a_expB a y ξ' x).const_mul (blTau 1 ξ')).congr_of_eventuallyEq
                (Eventually.of_forall fun t ↦ by ring) |>.congr_deriv (by ring))
            (hDv_mem 2) (hDv_row 2) (hDv_grad 2)
          refine hd.congr_ae EventuallyEq.rfl ?_
          have hz0 := blOp3_zero_sym hq (hDv_mem 2)
          have hz1 := blOp3_zero_sym hq
            ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).comp_memLp' (hDv_row 2))
          have hn := blOp3_neg_sym hq ((hmBExpB hlam).mul_left_mihlin ha)
            ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 1).comp_memLp' (hDv_row 2))
          have hr := hrow_proj ((hmBExpB hlam).mul_left_mihlin ha) 2 1
          filter_upwards [hz0, hz1, hn, hr] with x h0x h1x hnx hrx
          simp only [Pi.zero_apply] at h0x h1x
          rw [h0x, h1x, hnx, hrx]; ring
      have h2 := blOp3_hasWeakDeriv_norm_split hq ((hmBExpB hlam).mul_left_mihlin ha)
        (((hmExpB hlam).mul_left_mihlin ha).smul lam).neg
        ((hmTauExpB hlam 0).mul_left_mihlin ha) ((hmTauExpB hlam 1).mul_left_mihlin ha)
        (fun y _ ξ' _ x _ ↦ (hasDerivAt_a_blB_expB hlam a y ξ' x).congr_deriv (by ring))
        (hDv_mem k'.castSucc) (hDv_row k'.castSucc) (hDv_grad k'.castSucc)
      have hsub := h1.sub h2
      have hsym0 := blOp3_congr_fun hq ((hmTauExpB hlam 0).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).comp_memLp' (hDv_row k'.castSucc))
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (0, k'.castSucc)).comp_memLp' hD2v)
        (hsymm k'.castSucc 0)
      have hsym1 := blOp3_congr_fun hq ((hmTauExpB hlam 1).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 1).comp_memLp' (hDv_row k'.castSucc))
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (1, k'.castSucc)).comp_memLp' hD2v)
        (hsymm k'.castSucc 1)
      have hn2 :=
        blOp3_neg_sym hq (((hmExpB hlam).mul_left_mihlin ha).smul lam) (hDv_mem k'.castSucc)
      have hs2 := blOp3_smul_sym hq lam ((hmExpB hlam).mul_left_mihlin ha) (hDv_mem k'.castSucc)
      have hlam_ae := lam_mul_blOp3_expB_ae hq hlam ha (hDv_mem k'.castSucc)
      have hlam_proj := blOp3_congr_fun hq ((hmSqrtExpB hlam).mul_left_mihlin ha)
        ((hDv_mem k'.castSucc).const_mul (blSqrt lam))
        (((EuclideanSpace.proj (𝕜 := ℂ) k'.castSucc).comp_memLp' hDv).const_mul (blSqrt lam))
        (Eventually.of_forall fun _ ↦ rfl)
      refine hsub.congr_ae (by fin_cases k' <;> exact EventuallyEq.rfl) ?_
      filter_upwards [hsym0, hsym1, hn2, hs2, hlam_ae, hlam_proj] with x h0x h1x h2x h3x h4x h5x
      change _ - (blOp3 hq (((hmExpB hlam).mul_left_mihlin ha).smul lam).neg _ x + _ + _) = _
      rw [h2x, h3x, h4x, h5x, h0x, h1x]
      dsimp only [blBShiftHessMixed]
      ring
    fin_cases k <;> fin_cases l
    · exact ht_step 0 0
    · exact ht_step 0 1
    · exact hmix_k2 0
    · exact ht_step 1 0
    · exact ht_step 1 1
    · exact hmix_k2 1
    · exact hmix_2k 0
    · exact hmix_2k 1
    · have h1 := (blOp3_hasWeakDeriv_norm_split hq ((hmBExpB hlam).mul_left_mihlin ha)
        (((hmExpB hlam).mul_left_mihlin ha).smul lam).neg
        ((hmTauExpB hlam 0).mul_left_mihlin ha) ((hmTauExpB hlam 1).mul_left_mihlin ha)
        (fun y _ ξ' _ x _ ↦ (hasDerivAt_a_blB_expB hlam a y ξ' x).congr_deriv (by ring))
        (hDv_mem 2) (hDv_row 2) (hDv_grad 2)).smul (-1)
      have h2 := blOp3_hasWeakDeriv_norm hq ((hmSqrtExpB hlam).mul_left_mihlin ha)
        (((hmBExpB hlam).mul_left_mihlin ha).smul (blSqrt lam)).neg
        (fun y _ ξ' _ x _ ↦
          ((hasDerivAt_a_expB a y ξ' x).const_mul (blSqrt lam)).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ by ring) |>.congr_deriv (by ring))
        (hv.const_mul (blSqrt lam))
      have h3 := blOp3_hasWeakDeriv_norm_split hq ((hmTauExpB hlam 0).mul_left_mihlin ha)
        isHardyMihlinSymbol_zero ((hmBExpB hlam).mul_left_mihlin ha).neg
        isHardyMihlinSymbol_zero (fun y _ ξ' _ x _ ↦
          ((hasDerivAt_a_expB a y ξ' x).const_mul (blTau 0 ξ')).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ by ring) |>.congr_deriv (by ring))
        (hDv_mem 0) (hDv_row 0) (hDv_grad 0)
      have h4 := blOp3_hasWeakDeriv_norm_split hq ((hmTauExpB hlam 1).mul_left_mihlin ha)
        isHardyMihlinSymbol_zero isHardyMihlinSymbol_zero
        ((hmBExpB hlam).mul_left_mihlin ha).neg (fun y _ ξ' _ x _ ↦
          ((hasDerivAt_a_expB a y ξ' x).const_mul (blTau 1 ξ')).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ by ring) |>.congr_deriv (by ring))
        (hDv_mem 1) (hDv_row 1) (hDv_grad 1)
      refine (((h1.add h2).sub h3).sub h4).congr_ae
        (Eventually.of_forall fun x ↦ by simp [blBShiftGrad]) ?_
      have hn1 := blOp3_neg_sym hq (((hmExpB hlam).mul_left_mihlin ha).smul lam) (hDv_mem 2)
      have hs1 := blOp3_smul_sym hq lam ((hmExpB hlam).mul_left_mihlin ha) (hDv_mem 2)
      have hr10 := hrow_proj ((hmTauExpB hlam 0).mul_left_mihlin ha) 2 0
      have hr11 := hrow_proj ((hmTauExpB hlam 1).mul_left_mihlin ha) 2 1
      have hn2 := blOp3_neg_sym hq (((hmBExpB hlam).mul_left_mihlin ha).smul (blSqrt lam))
        (hv.const_mul (blSqrt lam))
      have hs2 := blOp3_smul_sym hq (blSqrt lam) ((hmBExpB hlam).mul_left_mihlin ha)
        (hv.const_mul (blSqrt lam))
      have hf2 := blOp3_smul_fun hq (blSqrt lam) ((hmBExpB hlam).mul_left_mihlin ha) hv
      have hz30 := blOp3_zero_sym hq (hDv_mem 0)
      have hz31 := blOp3_zero_sym hq
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 1).comp_memLp' (hDv_row 0))
      have hn3 := blOp3_neg_sym hq ((hmBExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).comp_memLp' (hDv_row 0))
      have hr3 := hrow_proj ((hmBExpB hlam).mul_left_mihlin ha) 0 0
      have hz40 := blOp3_zero_sym hq (hDv_mem 1)
      have hz41 := blOp3_zero_sym hq
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).comp_memLp' (hDv_row 1))
      have hn4 := blOp3_neg_sym hq ((hmBExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 1).comp_memLp' (hDv_row 1))
      have hr4 := hrow_proj ((hmBExpB hlam).mul_left_mihlin ha) 1 1
      filter_upwards [hn1, hs1, hr10, hr11, hn2, hs2, hf2, hz30, hz31, hn3, hr3, hz40, hz41,
        hn4, hr4] with x e1 e2 er10 er11 e3 e4 e5 e6 e7 e8 er3 e9 e10 e11 er4
      simp only [Pi.zero_apply] at e6 e7 e9 e10
      change (-1 : ℂ) * (blOp3 hq (((hmExpB hlam).mul_left_mihlin ha).smul lam).neg _ x + _ + _) +
          blOp3 hq (((hmBExpB hlam).mul_left_mihlin ha).smul (blSqrt lam)).neg _ x -
          (blOp3 hq isHardyMihlinSymbol_zero _ x + _ + blOp3 hq isHardyMihlinSymbol_zero _ x) -
          (blOp3 hq isHardyMihlinSymbol_zero _ x + blOp3 hq isHardyMihlinSymbol_zero _ x + _) = _
      rw [e1, e2, er10, er11, e3, e4, e5, e6, e7, e8, er3, e9, e10, e11, er4]
      have hsq := blSqrt_sq hlam
      dsimp only [blBShiftHess, blBShift, blBShiftHessTang]
      change _ = lam * (blOp3 hq ((hmExpB hlam).mul_left_mihlin ha) (hDv_mem 2) x -
        blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha) hv x) - _ - _
      linear_combination -(blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha) hv x) * hsq
  intro k l
  exact ⟨hasComplexMultiIndexWeakDeriv_add_unit (hgrad_b k) (h2nd k l), h2nd k l⟩

/-- $\lambda$-uniform $L^q$ estimate for `blBShift` (scaled by `Ca`). -/
theorem exists_blBShift_lpNorm_le {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℂ} (hlam : 0 < lam.re) {a : Euc2 → ℂ} {Ca : ℝ≥0}
      (ha : IsOrder2MihlinEuclid2 a Ca) {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
      {D2v : Euclid3 → Mat3C} (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
      (hD2v : MemLp D2v (pQ3 q) μHs3),
      lpNorm (fun x ↦ lam * blBShift hq hlam ha hv hDv x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • blBShiftGrad hq hlam ha hv hDv x) (pQ3 q) μHs3 +
        lpNorm (blBShiftHess hq hlam ha hv hDv hD2v) (pQ3 q) μHs3 ≤
      C * (Ca : ℝ) *
        (lpNorm (fun x ↦ lam * v x) (pQ3 q) μHs3 +
          lpNorm (fun x ↦ blSqrt lam • Dv x) (pQ3 q) μHs3 +
          lpNorm D2v (pQ3 q) μHs3) := by
  obtain ⟨C₀, hC₀, hbl⟩ := exists_blOp3_lpNorm_le hq
  let M₀ : ℝ := max (blConstBExpB : ℝ) (max (blConstTauExpB : ℝ) (blConstSqrtExpB : ℝ))
  have hM₀_nn : 0 ≤ M₀ := le_trans blConstBExpB.coe_nonneg (le_max_left _ _)
  refine ⟨100 * C₀ * (4 * M₀ + 1), by positivity,
    fun {lam} hlam {a Ca} ha {v Dv D2v} hv hDv hD2v ↦ ?_⟩
  let K : ℝ := C₀ * (4 * (Ca : ℝ) * M₀)
  have hK_nn : 0 ≤ K := by positivity
  have hB_le : ∀ {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha) hf) (pQ3 q) μHs3 ≤
        K * lpNorm f (pQ3 q) μHs3 := fun hf ↦
    (hbl _ hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; gcongr
                                     exact le_max_left _ _) hC₀.le) (lpNorm_nonneg_hh _ _ _))
  have hT_le : ∀ (r : Fin 2) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq ((hmTauExpB hlam r).mul_left_mihlin ha) hf) (pQ3 q) μHs3 ≤
        K * lpNorm f (pQ3 q) μHs3 := fun r {_} hf ↦
    (hbl _ hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; gcongr
                                     exact (le_max_left _ _).trans (le_max_right _ _)) hC₀.le)
      (lpNorm_nonneg_hh _ _ _))
  have hS_le : ∀ {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha) hf) (pQ3 q) μHs3 ≤
        K * lpNorm f (pQ3 q) μHs3 := fun hf ↦
    (hbl _ hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; gcongr
                                     exact (le_max_right _ _).trans (le_max_right _ _)) hC₀.le)
      (lpNorm_nonneg_hh _ _ _))
  let Nv := lpNorm (fun x ↦ lam * v x) (pQ3 q) μHs3
  let NDv := lpNorm (fun x ↦ blSqrt lam • Dv x) (pQ3 q) μHs3
  let ND2v := lpNorm D2v (pQ3 q) μHs3
  have hNv_nn : 0 ≤ Nv := lpNorm_nonneg_hh _ _ _
  have hNDv_nn : 0 ≤ NDv := lpNorm_nonneg_hh _ _ _
  have hND2v_nn : 0 ≤ ND2v := lpNorm_nonneg_hh _ _ _
  have hDv_c (k : Fin 3) : lpNorm (fun x ↦ blSqrt lam * Dv x k) (pQ3 q) μHs3 ≤ NDv := by
    change lpNorm (fun x ↦ blSqrt lam * Dv x k) (pQ3 q) μHs3 ≤
      lpNorm (blSqrt lam • Dv) (pQ3 q) μHs3
    simpa [PiLp.smul_apply, smul_eq_mul] using lpNorm_coord_le_hh (hDv.const_smul (blSqrt lam)) k
  have hD2v_c (k l : Fin 3) : lpNorm (fun x ↦ D2v x (k, l)) (pQ3 q) μHs3 ≤ ND2v :=
    lpNorm_coord_le_hh hD2v (k, l)
  have hDv_m (k : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hDv
  have hD2v_m (k l : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) (k, l)).comp_memLp' hD2v
  have h1_bd : lpNorm (fun x ↦ lam * blBShift hq hlam ha hv hDv x) (pQ3 q) μHs3 ≤
      K * (Nv + NDv) := by
    have hae : (fun x ↦ lam * blBShift hq hlam ha hv hDv x) =ᵐ[μHs3]
        fun x ↦ blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha)
            ((hDv_m 2).const_mul (blSqrt lam)) x -
          blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha) (hv.const_mul lam) x := by
      have ha1 := lam_mul_blOp3_expB_ae hq hlam ha (hDv_m 2)
      have ha2 := blOp3_smul_fun hq lam ((hmBExpB hlam).mul_left_mihlin ha) hv
      filter_upwards [ha1, ha2] with x h1x h2x
      dsimp only [blBShift]; rw [mul_sub, h1x, ← h2x]
    rw [lpNorm_congr_ae_hh hae]
    calc _ ≤ lpNorm (blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha)
            ((hDv_m 2).const_mul (blSqrt lam))) (pQ3 q) μHs3 +
            lpNorm (blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha) (hv.const_mul lam)) (pQ3 q) μHs3 :=
          lpNorm_sub_le_hh hq (blOp3_memLp hq _ _) (blOp3_memLp hq _ _)
      _ ≤ K * lpNorm (fun x ↦ blSqrt lam * Dv x 2) (pQ3 q) μHs3 + K * Nv :=
          add_le_add (hS_le _) (hB_le _)
      _ ≤ K * NDv + K * Nv := by gcongr; exact hDv_c 2
      _ = K * (Nv + NDv) := by ring
  have h2_bd : lpNorm (fun x ↦ blSqrt lam • blBShiftGrad hq hlam ha hv hDv x) (pQ3 q) μHs3 ≤
      K * (Nv + 7 * NDv) := by
    have hsm : (fun x ↦ blSqrt lam • blBShiftGrad hq hlam ha hv hDv x) =
        fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ blSqrt lam * blBShiftGrad hq hlam ha hv hDv x k :=
      funext fun x ↦ by ext k; simp
    rw [hsm]
    refine (lpNorm_toLp_le_sum_hh hq fun k ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp'
        (blBShiftGrad_memLp hq hlam ha hv hDv)).const_mul
        (blSqrt lam)).trans ?_
    rw [Fin.sum_univ_three]
    have htang_bd : ∀ k : Fin 2, lpNorm (fun x ↦
        blSqrt lam * blBShiftGrad hq hlam ha hv hDv x k.castSucc) (pQ3 q) μHs3 ≤
        2 * K * NDv := fun k ↦ by
      have hae : (fun x ↦ blSqrt lam * blBShiftGrad hq hlam ha hv hDv x k.castSucc) =ᵐ[μHs3]
          fun x ↦ blOp3 hq ((hmTauExpB hlam k).mul_left_mihlin ha)
              ((hDv_m 2).const_mul (blSqrt lam)) x -
            blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
              ((hDv_m k.castSucc).const_mul (blSqrt lam)) x := by
        have e1 := blOp3_smul_fun hq (blSqrt lam) ((hmTauExpB hlam k).mul_left_mihlin ha) (hDv_m 2)
        have e2 := blOp3_smul_fun hq (blSqrt lam)
          ((hmBExpB hlam).mul_left_mihlin ha) (hDv_m k.castSucc)
        filter_upwards [e1, e2] with x h1x h2x
        fin_cases k <;> (change blSqrt lam * (_ - _) = _; rw [mul_sub, ← h1x, ← h2x])
      rw [lpNorm_congr_ae_hh hae]
      calc _ ≤ lpNorm _ (pQ3 q) μHs3 + lpNorm _ (pQ3 q) μHs3 :=
            lpNorm_sub_le_hh hq (blOp3_memLp hq _ _) (blOp3_memLp hq _ _)
        _ ≤ K * lpNorm (fun x ↦ blSqrt lam * Dv x 2) (pQ3 q) μHs3 +
            K * lpNorm (fun x ↦ blSqrt lam * Dv x k.castSucc) (pQ3 q) μHs3 :=
            add_le_add (hT_le k _) (hB_le _)
        _ ≤ K * NDv + K * NDv :=
            add_le_add (mul_le_mul_of_nonneg_left (hDv_c 2) hK_nn)
              (mul_le_mul_of_nonneg_left (hDv_c k.castSucc) hK_nn)
        _ = 2 * K * NDv := by ring
    have hnorm_bd : lpNorm (fun x ↦ blSqrt lam * blBShiftGrad hq hlam ha hv hDv x 2) (pQ3 q) μHs3 ≤
        K * (Nv + 3 * NDv) := by
      let g1 := blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha) ((hDv_m 2).const_mul (blSqrt lam))
      let g2 := blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha) (hv.const_mul lam)
      let g3 := blOp3 hq ((hmTauExpB hlam 0).mul_left_mihlin ha) ((hDv_m 0).const_mul (blSqrt lam))
      let g4 := blOp3 hq ((hmTauExpB hlam 1).mul_left_mihlin ha) ((hDv_m 1).const_mul (blSqrt lam))
      have hae : (fun x ↦ blSqrt lam * blBShiftGrad hq hlam ha hv hDv x 2) =ᵐ[μHs3]
          fun x ↦ -g1 x + g2 x - g3 x - g4 x := by
        have e1 := blOp3_smul_fun hq (blSqrt lam) ((hmBExpB hlam).mul_left_mihlin ha) (hDv_m 2)
        have e2 := blOp3_smul_fun hq (blSqrt lam) ((hmSqrtExpB hlam).mul_left_mihlin ha)
          (hv.const_mul (blSqrt lam))
        have e2' := blOp3_congr_fun hq ((hmSqrtExpB hlam).mul_left_mihlin ha)
          ((hv.const_mul (blSqrt lam)).const_mul (blSqrt lam)) (hv.const_mul lam)
          (Eventually.of_forall fun x ↦ by
            have hsq := blSqrt_sq hlam; linear_combination v x * hsq)
        have e3 := blOp3_smul_fun hq (blSqrt lam) ((hmTauExpB hlam 0).mul_left_mihlin ha) (hDv_m 0)
        have e4 := blOp3_smul_fun hq (blSqrt lam) ((hmTauExpB hlam 1).mul_left_mihlin ha) (hDv_m 1)
        filter_upwards [e1, e2, e2', e3, e4] with x h1x h2x h2'x h3x h4x
        dsimp only [blBShiftGrad, g1, g2, g3, g4]
        linear_combination h1x - h2x + h2'x + h3x + h4x
      rw [lpNorm_congr_ae_hh hae]
      have hg1 : MemLp g1 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg2 : MemLp g2 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg3 : MemLp g3 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg4 : MemLp g4 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hb1 : lpNorm g1 (pQ3 q) μHs3 ≤ K * NDv := (hB_le _).trans (by gcongr; exact hDv_c 2)
      have hb2 : lpNorm g2 (pQ3 q) μHs3 ≤ K * Nv := hS_le _
      have hb3 : lpNorm g3 (pQ3 q) μHs3 ≤ K * NDv := (hT_le 0 _).trans (by gcongr; exact hDv_c 0)
      have hb4 : lpNorm g4 (pQ3 q) μHs3 ≤ K * NDv := (hT_le 1 _).trans (by gcongr; exact hDv_c 1)
      calc lpNorm (fun x ↦ -g1 x + g2 x - g3 x - g4 x) (pQ3 q) μHs3
          ≤ lpNorm (fun x ↦ -g1 x + g2 x - g3 x) (pQ3 q) μHs3 + lpNorm g4 (pQ3 q) μHs3 :=
            lpNorm_sub_le_hh hq ((hg1.neg.add hg2).sub hg3) hg4
        _ ≤ (lpNorm (fun x ↦ -g1 x + g2 x) (pQ3 q) μHs3 + lpNorm g3 (pQ3 q) μHs3) +
              lpNorm g4 (pQ3 q) μHs3 := by
            gcongr; exact lpNorm_sub_le_hh hq (hg1.neg.add hg2) hg3
        _ ≤ ((lpNorm (fun x ↦ -g1 x) (pQ3 q) μHs3 + lpNorm g2 (pQ3 q) μHs3) +
              lpNorm g3 (pQ3 q) μHs3) + lpNorm g4 (pQ3 q) μHs3 := by
            gcongr; exact lpNorm_add_le_hh hq hg1.neg hg2
        _ = lpNorm g1 (pQ3 q) μHs3 + lpNorm g2 (pQ3 q) μHs3 + lpNorm g3 (pQ3 q) μHs3 +
              lpNorm g4 (pQ3 q) μHs3 := by rw [lpNorm_neg_eq_hh]
        _ ≤ K * (Nv + 3 * NDv) := by linarith
    have h0 : lpNorm (fun x ↦ blSqrt lam * blBShiftGrad hq hlam ha hv hDv x 0) (pQ3 q) μHs3 ≤
        2 * K * NDv := htang_bd 0
    have h1 : lpNorm (fun x ↦ blSqrt lam * blBShiftGrad hq hlam ha hv hDv x 1) (pQ3 q) μHs3 ≤
        2 * K * NDv := htang_bd 1
    linarith
  have h3_bd : lpNorm (blBShiftHess hq hlam ha hv hDv hD2v) (pQ3 q) μHs3 ≤
      K * (Nv + 5 * NDv + 24 * ND2v) := by
    have ht_bd : ∀ k l : Fin 2, lpNorm (blBShiftHessTang hq hlam ha hD2v k l) (pQ3 q) μHs3 ≤
        2 * K * ND2v := fun k l ↦ by
      calc _ ≤ lpNorm _ (pQ3 q) μHs3 + lpNorm _ (pQ3 q) μHs3 :=
            lpNorm_sub_le_hh hq (blOp3_memLp hq _ _) (blOp3_memLp hq _ _)
        _ ≤ K * ND2v + K * ND2v := add_le_add
          ((hT_le k _).trans (by gcongr; exact hD2v_c 2 l.castSucc))
            ((hB_le _).trans (by gcongr; exact hD2v_c k.castSucc l.castSucc))
        _ = 2 * K * ND2v := by ring
    have hm_bd : ∀ k : Fin 2, lpNorm (blBShiftHessMixed hq hlam ha hDv hD2v k) (pQ3 q) μHs3 ≤
        K * (NDv + 3 * ND2v) := fun k ↦ by
      let g1 := blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha) (hD2v_m 2 k.castSucc)
      let g2 := blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha)
        ((hDv_m k.castSucc).const_mul (blSqrt lam))
      let g3 := blOp3 hq ((hmTauExpB hlam 0).mul_left_mihlin ha) (hD2v_m 0 k.castSucc)
      let g4 := blOp3 hq ((hmTauExpB hlam 1).mul_left_mihlin ha) (hD2v_m 1 k.castSucc)
      change lpNorm (fun x ↦ -g1 x + g2 x - g3 x - g4 x) (pQ3 q) μHs3 ≤ K * (NDv + 3 * ND2v)
      have hg1 : MemLp g1 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg2 : MemLp g2 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg3 : MemLp g3 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg4 : MemLp g4 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hb1 : lpNorm g1 (pQ3 q) μHs3 ≤ K * ND2v :=
        (hB_le _).trans (by gcongr; exact hD2v_c 2 k.castSucc)
      have hb2 : lpNorm g2 (pQ3 q) μHs3 ≤ K * NDv :=
        (hS_le _).trans (by gcongr; exact hDv_c k.castSucc)
      have hb3 : lpNorm g3 (pQ3 q) μHs3 ≤ K * ND2v :=
        (hT_le 0 _).trans (by gcongr; exact hD2v_c 0 k.castSucc)
      have hb4 : lpNorm g4 (pQ3 q) μHs3 ≤ K * ND2v :=
        (hT_le 1 _).trans (by gcongr; exact hD2v_c 1 k.castSucc)
      calc lpNorm (fun x ↦ -g1 x + g2 x - g3 x - g4 x) (pQ3 q) μHs3
          ≤ lpNorm (fun x ↦ -g1 x + g2 x - g3 x) (pQ3 q) μHs3 + lpNorm g4 (pQ3 q) μHs3 :=
            lpNorm_sub_le_hh hq ((hg1.neg.add hg2).sub hg3) hg4
        _ ≤ (lpNorm (fun x ↦ -g1 x + g2 x) (pQ3 q) μHs3 + lpNorm g3 (pQ3 q) μHs3) +
              lpNorm g4 (pQ3 q) μHs3 := by
            gcongr; exact lpNorm_sub_le_hh hq (hg1.neg.add hg2) hg3
        _ ≤ ((lpNorm (fun x ↦ -g1 x) (pQ3 q) μHs3 + lpNorm g2 (pQ3 q) μHs3) +
              lpNorm g3 (pQ3 q) μHs3) + lpNorm g4 (pQ3 q) μHs3 := by
            gcongr; exact lpNorm_add_le_hh hq hg1.neg hg2
        _ = lpNorm g1 (pQ3 q) μHs3 + lpNorm g2 (pQ3 q) μHs3 + lpNorm g3 (pQ3 q) μHs3 +
              lpNorm g4 (pQ3 q) μHs3 := by rw [lpNorm_neg_eq_hh]
        _ ≤ K * (NDv + 3 * ND2v) := by linarith
    have h22_bd : lpNorm (fun x ↦ blBShiftHess hq hlam ha hv hDv hD2v x (2, 2)) (pQ3 q) μHs3 ≤
        K * (Nv + NDv + 4 * ND2v) := by
      let g0 : Euclid3 → ℂ := fun x ↦ lam * blBShift hq hlam ha hv hDv x
      let gt0 := blBShiftHessTang hq hlam ha hD2v 0 0
      let gt1 := blBShiftHessTang hq hlam ha hD2v 1 1
      change lpNorm (fun x ↦ g0 x - gt0 x - gt1 x) (pQ3 q) μHs3 ≤ K * (Nv + NDv + 4 * ND2v)
      have hg0 : MemLp g0 (pQ3 q) μHs3 := (blBShift_memLp hq hlam ha hv hDv).const_mul lam
      have hgt0 : MemLp gt0 (pQ3 q) μHs3 := (blOp3_memLp hq _ _).sub (blOp3_memLp hq _ _)
      have hgt1 : MemLp gt1 (pQ3 q) μHs3 := (blOp3_memLp hq _ _).sub (blOp3_memLp hq _ _)
      calc lpNorm (fun x ↦ g0 x - gt0 x - gt1 x) (pQ3 q) μHs3
          ≤ lpNorm (fun x ↦ g0 x - gt0 x) (pQ3 q) μHs3 + lpNorm gt1 (pQ3 q) μHs3 :=
            lpNorm_sub_le_hh hq (hg0.sub hgt0) hgt1
        _ ≤ (lpNorm g0 (pQ3 q) μHs3 + lpNorm gt0 (pQ3 q) μHs3) + lpNorm gt1 (pQ3 q) μHs3 := by
            gcongr; exact lpNorm_sub_le_hh hq hg0 hgt0
        _ ≤ K * (Nv + NDv + 4 * ND2v) := by linarith [h1_bd, ht_bd 0 0, ht_bd 1 1]
    refine (lpNorm_toLp_le_sum_hh hq fun kl ↦
      (EuclideanSpace.proj (𝕜 := ℂ) kl).comp_memLp'
        (blBShiftHess_memLp hq hlam ha hv hDv hD2v)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    have e00 := ht_bd 0 0; have e01 := ht_bd 0 1; have e10 := ht_bd 1 0; have e11 := ht_bd 1 1
    have em0 := hm_bd 0; have em1 := hm_bd 1
    change lpNorm (blBShiftHessTang hq hlam ha hD2v 0 0) (pQ3 q) μHs3 +
        lpNorm (blBShiftHessTang hq hlam ha hD2v 0 1) (pQ3 q) μHs3 +
        lpNorm (blBShiftHessMixed hq hlam ha hDv hD2v 0) (pQ3 q) μHs3 +
      (lpNorm (blBShiftHessTang hq hlam ha hD2v 1 0) (pQ3 q) μHs3 +
        lpNorm (blBShiftHessTang hq hlam ha hD2v 1 1) (pQ3 q) μHs3 +
        lpNorm (blBShiftHessMixed hq hlam ha hDv hD2v 1) (pQ3 q) μHs3) +
      (lpNorm (blBShiftHessMixed hq hlam ha hDv hD2v 0) (pQ3 q) μHs3 +
        lpNorm (blBShiftHessMixed hq hlam ha hDv hD2v 1) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blBShiftHess hq hlam ha hv hDv hD2v x (2, 2)) (pQ3 q) μHs3) ≤ _
    linarith
  have hK_le : K ≤ C₀ * (4 * M₀ + 1) * (Ca : ℝ) := by
    dsimp only [K]; nlinarith [Ca.coe_nonneg, hC₀.le]
  have htot : K * (3 * Nv + 13 * NDv + 24 * ND2v) ≤
      100 * C₀ * (4 * M₀ + 1) * (Ca : ℝ) * (Nv + NDv + ND2v) := by
    have h1 : 3 * Nv + 13 * NDv + 24 * ND2v ≤ 100 * (Nv + NDv + ND2v) := by linarith
    have h2 : K * (3 * Nv + 13 * NDv + 24 * ND2v) ≤ K * (100 * (Nv + NDv + ND2v)) :=
      mul_le_mul_of_nonneg_left h1 hK_nn
    have h3 : K * (100 * (Nv + NDv + ND2v)) ≤
        (C₀ * (4 * M₀ + 1) * (Ca : ℝ)) * (100 * (Nv + NDv + ND2v)) :=
      mul_le_mul_of_nonneg_right hK_le (by linarith)
    linarith
  linarith

/-- $L^q$–$L^r$ compatibility of `blBShift`, `blBShiftGrad`, and `blBShiftHess`. -/
lemma blBShift_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hvq : MemLp v (pQ3 q) μHs3) (hDvq : MemLp Dv (pQ3 q) μHs3) (hD2vq : MemLp D2v (pQ3 q) μHs3)
    (hvr : MemLp v (pQ3 r) μHs3) (hDvr : MemLp Dv (pQ3 r) μHs3) (hD2vr : MemLp D2v (pQ3 r) μHs3) :
    blBShift hq hlam ha hvq hDvq =ᵐ[μHs3] blBShift hr hlam ha hvr hDvr ∧
    blBShiftGrad hq hlam ha hvq hDvq =ᵐ[μHs3] blBShiftGrad hr hlam ha hvr hDvr ∧
    blBShiftHess hq hlam ha hvq hDvq hD2vq =ᵐ[μHs3] blBShiftHess hr hlam ha hvr hDvr hD2vr := by
  have hDvq_m (k : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) k).comp_memLp' hDvq
  have hDvr_m (k : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) k).comp_memLp' hDvr
  have hD2vq_m (k l : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (k, l)).comp_memLp' hD2vq
  have hD2vr_m (k l : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (k, l)).comp_memLp' hD2vr
  have hb : blBShift hq hlam ha hvq hDvq =ᵐ[μHs3] blBShift hr hlam ha hvr hDvr := by
    have e1 := blOp3_compat hq hr ((hmExpB hlam).mul_left_mihlin ha) (hDvq_m 2) (hDvr_m 2)
    have e2 := blOp3_compat hq hr ((hmBExpB hlam).mul_left_mihlin ha) hvq hvr
    filter_upwards [e1, e2] with x h1 h2; dsimp only [blBShift]; rw [h1, h2]
  have hgrad : blBShiftGrad hq hlam ha hvq hDvq =ᵐ[μHs3] blBShiftGrad hr hlam ha hvr hDvr := by
    have hcoord : ∀ k : Fin 3, (fun x ↦ blBShiftGrad hq hlam ha hvq hDvq x k) =ᵐ[μHs3]
        fun x ↦ blBShiftGrad hr hlam ha hvr hDvr x k := fun k ↦ by
      fin_cases k
      · filter_upwards [blOp3_compat hq hr ((hmTauExpB hlam 0).mul_left_mihlin ha)
            (hDvq_m 2) (hDvr_m 2),
          blOp3_compat hq hr ((hmBExpB hlam).mul_left_mihlin ha)
            (hDvq_m 0) (hDvr_m 0)] with x h1 h2
        dsimp only [blBShiftGrad]; rw [h1, h2]
      · filter_upwards [blOp3_compat hq hr ((hmTauExpB hlam 1).mul_left_mihlin ha)
            (hDvq_m 2) (hDvr_m 2),
          blOp3_compat hq hr ((hmBExpB hlam).mul_left_mihlin ha)
            (hDvq_m 1) (hDvr_m 1)] with x h1 h2
        dsimp only [blBShiftGrad]; rw [h1, h2]
      · filter_upwards [blOp3_compat hq hr ((hmBExpB hlam).mul_left_mihlin ha)
            (hDvq_m 2) (hDvr_m 2),
          blOp3_compat hq hr ((hmSqrtExpB hlam).mul_left_mihlin ha)
            (hvq.const_mul (blSqrt lam)) (hvr.const_mul (blSqrt lam)),
          blOp3_compat hq hr ((hmTauExpB hlam 0).mul_left_mihlin ha)
            (hDvq_m 0) (hDvr_m 0),
          blOp3_compat hq hr ((hmTauExpB hlam 1).mul_left_mihlin ha)
            (hDvq_m 1) (hDvr_m 1)] with x h1 h2 h3 h4
        dsimp only [blBShiftGrad]; rw [h1, h2, h3, h4]
    exact (ae_all_iff.mpr hcoord).mono fun x hx ↦ by ext k; exact hx k
  have ht (k l : Fin 2) : blBShiftHessTang hq hlam ha hD2vq k l =ᵐ[μHs3]
      blBShiftHessTang hr hlam ha hD2vr k l := by
    filter_upwards [blOp3_compat hq hr ((hmTauExpB hlam k).mul_left_mihlin ha)
        (hD2vq_m 2 l.castSucc) (hD2vr_m 2 l.castSucc),
      blOp3_compat hq hr ((hmBExpB hlam).mul_left_mihlin ha)
        (hD2vq_m k.castSucc l.castSucc) (hD2vr_m k.castSucc l.castSucc)] with x h1 h2
    dsimp only [blBShiftHessTang]; rw [h1, h2]
  have hm (k : Fin 2) : blBShiftHessMixed hq hlam ha hDvq hD2vq k =ᵐ[μHs3]
      blBShiftHessMixed hr hlam ha hDvr hD2vr k := by
    filter_upwards [blOp3_compat hq hr ((hmBExpB hlam).mul_left_mihlin ha)
        (hD2vq_m 2 k.castSucc) (hD2vr_m 2 k.castSucc),
      blOp3_compat hq hr ((hmSqrtExpB hlam).mul_left_mihlin ha)
        ((hDvq_m k.castSucc).const_mul (blSqrt lam))
        ((hDvr_m k.castSucc).const_mul (blSqrt lam)),
      blOp3_compat hq hr ((hmTauExpB hlam 0).mul_left_mihlin ha)
        (hD2vq_m 0 k.castSucc) (hD2vr_m 0 k.castSucc),
      blOp3_compat hq hr ((hmTauExpB hlam 1).mul_left_mihlin ha)
        (hD2vq_m 1 k.castSucc) (hD2vr_m 1 k.castSucc)] with x h1 h2 h3 h4
    dsimp only [blBShiftHessMixed]; rw [h1, h2, h3, h4]
  have hhess : blBShiftHess hq hlam ha hvq hDvq hD2vq =ᵐ[μHs3]
      blBShiftHess hr hlam ha hvr hDvr hD2vr := by
    have hcoord : ∀ kl : Fin 3 × Fin 3,
        (fun x ↦ blBShiftHess hq hlam ha hvq hDvq hD2vq x kl) =ᵐ[μHs3]
        fun x ↦ blBShiftHess hr hlam ha hvr hDvr hD2vr x kl := fun ⟨k, l⟩ ↦ by
      fin_cases k <;> fin_cases l
      · exact ht 0 0
      · exact ht 0 1
      · exact hm 0
      · exact ht 1 0
      · exact ht 1 1
      · exact hm 1
      · exact hm 0
      · exact hm 1
      · filter_upwards [hb, ht 0 0, ht 1 1] with x h1 h2 h3
        dsimp only [blBShiftHess]; rw [h1, h2, h3]
    exact (ae_all_iff.mpr hcoord).mono fun x hx ↦ by ext kl; exact hx kl
  exact ⟨hb, hgrad, hhess⟩

@[simp]
lemma blBShift_apply {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3) (x : Euclid3) :
    blBShift hq hlam ha hv hDv x =
      blOp3 hq ((hmExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x -
      blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha) hv x := by rfl

lemma blBShiftGrad_zero {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3) (x : Euclid3) :
    blBShiftGrad hq hlam ha hv hDv x 0 =
      blOp3 hq ((hmTauExpB hlam 0).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x -
      blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDv) x := by rfl

lemma blBShiftGrad_one {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3) (x : Euclid3) :
    blBShiftGrad hq hlam ha hv hDv x 1 =
      blOp3 hq ((hmTauExpB hlam 1).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x -
      blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDv) x := by rfl

lemma blBShiftGrad_two {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3) (x : Euclid3) :
    blBShiftGrad hq hlam ha hv hDv x 2 =
      -blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x +
      blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin ha) (hv.const_mul (blSqrt lam)) x -
      blOp3 hq ((hmTauExpB hlam 0).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDv) x -
      blOp3 hq ((hmTauExpB hlam 1).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDv) x := by rfl

end HelmholtzShift

end TauCeti.PDE

end
