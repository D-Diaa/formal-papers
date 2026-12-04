module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceIbp

/-!
# Half-Space Stokes Corrector: Divergence-Free Harmonic Potential

Constructs the divergence-free harmonic corrector `blHarm` $(H, DH, D^2 H, DQ^{(1)})$ on
$\mathbb{R}^3_+ = \{x_3 > 0\}$ for $\mathrm{Re}\,\lambda > 0$ and $1 < q < \infty$, eliminating the
divergence potential $G$, with `HasWeakSpatialHessVec`, `IsCurlFreeOn`, pointwise $\Delta H = 0$,
$\mathrm{div}\,H = 0$ a.e., $\lambda$-uniform $L^q$ estimate, and $L^q$–$L^r$ compatibility.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap

/-! ### Section 4: Divergence-Free Harmonic Corrector `blHarm` -/

section HarmonicPart

/-- Divergence-free harmonic corrector
$H_j = \sum_{m=0}^2 \mathrm{blOp3}(d_m c_j A e^{-(x+y)A})(U_m - G_m)$. -/
def blHarm {q : ℝ} (hq : 1 < q) {U G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) : Euclid3 → Vec3C :=
  fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    ∑ m : Fin 3, blOp3 hq
      ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
        ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x

/-- Divergence-eliminated weak gradient $DH$ of `blHarm` (independent of $G$). -/
def blHarmGrad {q : ℝ} (hq : 1 < q) {DU : Euclid3 → Mat3C}
    (hDU : MemLp DU (pQ3 q) μHs3) : Euclid3 → Mat3C :=
  fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
    -(blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef jk.1)).mul_left_mihlin (mihlinBlCoef jk.2))
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2)).comp_memLp' hDU) x +
      blOp3 hq (((hmAExpA.mul_left_mihlin (mihlinBlCoef jk.1)).mul_left_mihlin
        (mihlinBlCoef jk.2)).mul_left_mihlin (mihlinBlTauDivA 0))
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 0)).comp_memLp' hDU) x +
      blOp3 hq (((hmAExpA.mul_left_mihlin (mihlinBlCoef jk.1)).mul_left_mihlin
        (mihlinBlCoef jk.2)).mul_left_mihlin (mihlinBlTauDivA 1))
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 1)).comp_memLp' hDU) x)

private def blHarmHessTang {q : ℝ} (hq : 1 < q) {D2U : Euclid3 → Hess3C}
    (hD2U : MemLp D2U (pQ3 q) μHs3) (j k : Fin 3) (l : Fin 2) : Euclid3 → ℂ :=
  fun x ↦
    -(blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlCoef k))
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2, l.castSucc)).comp_memLp' hD2U) x +
      blOp3 hq (((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
        (mihlinBlCoef k)).mul_left_mihlin (mihlinBlTauDivA 0))
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 0, l.castSucc)).comp_memLp' hD2U) x +
      blOp3 hq (((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
        (mihlinBlCoef k)).mul_left_mihlin (mihlinBlTauDivA 1))
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 1, l.castSucc)).comp_memLp' hD2U) x)

/-- Weak Hessian $D^2 H$ of `blHarm` (pointwise harmonic). -/
def blHarmHess {q : ℝ} (hq : 1 < q) {D2U : Euclid3 → Hess3C}
    (hD2U : MemLp D2U (pQ3 q) μHs3) : Euclid3 → Hess3C :=
  fun x ↦ WithLp.toLp 2 fun jkl : Fin 3 × Fin 3 × Fin 3 ↦
    match jkl.2.1, jkl.2.2 with
    | k, ⟨0, _⟩ => blHarmHessTang hq hD2U jkl.1 k 0 x
    | k, ⟨1, _⟩ => blHarmHessTang hq hD2U jkl.1 k 1 x
    | ⟨0, _⟩, ⟨2, _⟩ => blHarmHessTang hq hD2U jkl.1 2 0 x
    | ⟨1, _⟩, ⟨2, _⟩ => blHarmHessTang hq hD2U jkl.1 2 1 x
    | ⟨2, _⟩, ⟨2, _⟩ =>
      -(blHarmHessTang hq hD2U jkl.1 0 0 x + blHarmHessTang hq hD2U jkl.1 1 1 x)

/-- Pressure gradient $DQ^{(1)} = -\lambda H$ paired with `blHarm`. -/
def blHarmPresGrad {q : ℝ} (hq : 1 < q) (lam : ℂ) {U G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) : Euclid3 → Vec3C :=
  fun x ↦ (-lam) • blHarm hq hU hG x

lemma blHarm_memLp {q : ℝ} (hq : 1 < q) {U G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) :
    MemLp (blHarm hq hU hG) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun _ ↦ memLp_finsetSum Finset.univ fun _ _ ↦ blOp3_memLp hq _ _

lemma blHarmGrad_memLp {q : ℝ} (hq : 1 < q) {DU : Euclid3 → Mat3C}
    (hDU : MemLp DU (pQ3 q) μHs3) :
    MemLp (blHarmGrad hq hDU) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun _ ↦ (((blOp3_memLp hq _ _).add (blOp3_memLp hq _ _)).add
    (blOp3_memLp hq _ _)).neg

lemma blHarmHess_memLp {q : ℝ} (hq : 1 < q) {D2U : Euclid3 → Hess3C}
    (hD2U : MemLp D2U (pQ3 q) μHs3) :
    MemLp (blHarmHess hq hD2U) (pQ3 q) μHs3 := by
  have ht (j k : Fin 3) (l : Fin 2) : MemLp (blHarmHessTang hq hD2U j k l) (pQ3 q) μHs3 :=
    (((blOp3_memLp hq _ _).add (blOp3_memLp hq _ _)).add (blOp3_memLp hq _ _)).neg
  refine memLp_toLp_hh fun ⟨j, k, l⟩ ↦ ?_
  fin_cases k <;> fin_cases l
  · exact ht j 0 0
  · exact ht j 0 1
  · exact ht j 2 0
  · exact ht j 1 0
  · exact ht j 1 1
  · exact ht j 2 1
  · exact ht j 2 0
  · exact ht j 2 1
  · exact ((ht j 0 0).add (ht j 1 1)).neg

lemma blHarmPresGrad_memLp {q : ℝ} (hq : 1 < q) (lam : ℂ) {U G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) :
    MemLp (blHarmPresGrad hq lam hU hG) (pQ3 q) μHs3 :=
  (blHarm_memLp hq hU hG).const_smul (-lam)

/-- Pointwise harmonic PDE $\Delta H = 0$, hence $\lambda H - \Delta H + DQ^{(1)} = 0$. -/
lemma blHarm_pde {q : ℝ} (hq : 1 < q) (lam : ℂ) {U G : Euclid3 → Vec3C} {D2U : Euclid3 → Hess3C}
    (hU : MemLp U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3)
    (x : Euclid3) :
    lam • blHarm hq hU hG x - laplacianOfHess (blHarmHess hq hD2U x) +
      blHarmPresGrad hq lam hU hG x = 0 := by
  ext j
  have hlap : laplacianOfHess (blHarmHess hq hD2U x) j = 0 := by
    rw [laplacianOfHess_apply, Fin.sum_univ_three]
    change blHarmHessTang hq hD2U j 0 0 x + blHarmHessTang hq hD2U j 1 1 x +
      -(blHarmHessTang hq hD2U j 0 0 x + blHarmHessTang hq hD2U j 1 1 x) = 0
    ring
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    blHarmPresGrad, hlap, smul_eq_mul]
  ring

private lemma hasDerivAt_expA_hh (a : Euc2 → ℂ) (y : ℝ) (ξ' : Euc2) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ξ' * (blA ξ' * Complex.exp (-((t + y : ℝ) : ℂ) * blA ξ')))
      (-(a ξ' * (blA ξ' ^ 2 * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ')))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -((t + y : ℝ) : ℂ) * blA ξ') (-blA ξ') x := by
    have hadd : HasDerivAt (fun t : ℝ ↦ ((t + y : ℝ) : ℂ)) 1 x := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (y : ℂ)
      simpa [Complex.ofReal_add] using h
    simpa using (hadd.neg).mul_const (blA ξ')
  have h2 := ((h1.cexp).const_mul (blA ξ')).const_mul (a ξ')
  exact h2.congr_deriv (by ring)

/-- `blHarm` has weak spatial Hessian `(blHarmGrad, blHarmHess)` on `halfSpace3`. -/
theorem blHarm_hasWeakHess {q : ℝ} (hq : 1 < q)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3)
    (hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U)
    (hdivG : HasDivWithZeroNormalTraceOnHalfSpace G (fun x ↦ divOfGrad (DU x))) :
    HasWeakSpatialHessVec halfSpace3
      (blHarm hq hU hG) (blHarmGrad hq hDU) (blHarmHess hq hD2U) := by
  have hgradH : HasWeakSpatialGradVec halfSpace3 (blHarm hq hU hG) (blHarmGrad hq hDU) := by
    intro j k
    exact blOp3_div_elim_weakDeriv hq
      (a := blCoef j)
      (M := fun x y ξ' ↦ blCoef j ξ' * (blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ')))
      (fun _ _ _ _ _ _ ↦ by ring)
      (fun m ↦ (hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (fun _ _ _ _ _ _ _ ↦ rfl)
      (fun k' ↦ (hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlCoef k'))
      (fun _ _ _ _ _ _ _ ↦ rfl)
      (fun k' r ↦ ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
        (mihlinBlCoef k')).mul_left_mihlin (mihlinBlTauDivA r))
      (fun _ _ _ _ _ _ _ _ ↦ rfl)
      hU hDU hG hhessU.1 hdivG k
  have hDU2_m (c : Fin 3) : MemLp (fun x ↦ DU x (2, c)) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (2, c)).comp_memLp' hDU
  have hD2U2_m (c l : Fin 3) : MemLp (fun x ↦ D2U x (2, c, l)) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3 × Fin 3) (2, c, l)).comp_memLp' hD2U
  have hDU2_row (c : Fin 3) : MemLp (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2U x (2, c, l))
      (pQ3 q) μHs3 := memLp_toLp_hh fun l ↦ hD2U2_m c l
  have hDU2_grad (c : Fin 3) : HasWeakGradScalarOn halfSpace3 (fun x ↦ DU x (2, c))
      (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2U x (2, c, l)) := fun l ↦ (hhessU.2 2 c l).2
  have hrow_p {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0} (hm : IsHardyMihlinSymbol m A)
      (c l : Fin 3) :
      blOp3 hq hm ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) l).comp_memLp' (hDU2_row c))
        =ᵐ[μHs3]
      blOp3 hq hm
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3 × Fin 3) (2, c, l)).comp_memLp' hD2U) :=
    blOp3_congr_fun hq hm _ _ (Eventually.of_forall fun _ ↦ rfl)
  have h2nd : ∀ j k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
      (fun x ↦ blHarmGrad hq hDU x (j, k)) (fun x ↦ blHarmHess hq hD2U x (j, k, l)) := by
    intro j k l
    have htang (l' : Fin 2) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l'.castSucc)
        (fun x ↦ blHarmGrad hq hDU x (j, k)) (blHarmHessTang hq hD2U j k l') := by
      have h1 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq
        ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlCoef k))
        l' (hDU2_m 2) (hDU2_row 2) (hDU2_grad 2)
      have h2 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq
        (((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
          (mihlinBlCoef k)).mul_left_mihlin (mihlinBlTauDivA 0))
        l' (hDU2_m 0) (hDU2_row 0) (hDU2_grad 0)
      have h3 := blOp3_hasWeakDeriv_tang_of_mem_w1q hq
        (((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
          (mihlinBlCoef k)).mul_left_mihlin (mihlinBlTauDivA 1))
        l' (hDU2_m 1) (hDU2_row 1) (hDU2_grad 1)
      refine (((h1.add h2).add h3).smul (-1)).congr_ae
        (Eventually.of_forall fun x ↦ by simp [blHarmGrad]) ?_
      filter_upwards [hrow_p _ 2 l'.castSucc, hrow_p _ 0 l'.castSucc,
        hrow_p _ 1 l'.castSucc] with x e2 e0 e1
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, blHarmHessTang]
      rw [e2, e0, e1]; ring
    have hnorm_of_a : ∀ {b : Euc2 → ℂ} {Cb : ℝ≥0} (hb : IsOrder2MihlinEuclid2 b Cb)
        (k' : Fin 2) (c : Fin 3),
        HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
          (blOp3 hq ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef k'.castSucc))
            (hDU2_m c))
          (blOp3 hq ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 2))
            ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3 × Fin 3)
              (2, c, k'.castSucc)).comp_memLp' hD2U)) := by
      intro b Cb hb k' c
      fin_cases k'
      · have hd := blOp3_hasWeakDeriv_norm_split hq
          ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 0))
          isHardyMihlinSymbol_zero ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 2))
          isHardyMihlinSymbol_zero (fun y _ ξ' hξ' x _ ↦ by
            have hA0 := blA_ne_zero hξ'
            have h1 := hasDerivAt_expA_hh (fun ξ ↦ blCoef 0 ξ * b ξ) y ξ' x
            refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
            simp only [blCoef_zero, blCoef_two]; field_simp [hA0]; ring)
          (hDU2_m c) (hDU2_row c) (hDU2_grad c)
        refine hd.congr_ae EventuallyEq.rfl ?_
        filter_upwards [blOp3_zero_sym hq (hDU2_m c),
          blOp3_zero_sym hq ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 1).comp_memLp'
            (hDU2_row c)),
          hrow_p ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 2)) c 0]
          with x h0 h1 hr
        simp only [Pi.zero_apply] at h0 h1
        rw [h0, h1, hr]; ring
      · have hd := blOp3_hasWeakDeriv_norm_split hq
          ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 1))
          isHardyMihlinSymbol_zero isHardyMihlinSymbol_zero
          ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 2)) (fun y _ ξ' hξ' x _ ↦ by
            have hA0 := blA_ne_zero hξ'
            have h1 := hasDerivAt_expA_hh (fun ξ ↦ blCoef 1 ξ * b ξ) y ξ' x
            refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
            simp only [blCoef_one, blCoef_two]; field_simp [hA0]; ring)
          (hDU2_m c) (hDU2_row c) (hDU2_grad c)
        refine hd.congr_ae EventuallyEq.rfl ?_
        filter_upwards [blOp3_zero_sym hq (hDU2_m c),
          blOp3_zero_sym hq ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).comp_memLp'
            (hDU2_row c)),
          hrow_p ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 2)) c 1]
          with x h0 h1 hr
        simp only [Pi.zero_apply] at h0 h1
        rw [h0, h1, hr]; ring
    have hnorm2_of_a : ∀ {b : Euc2 → ℂ} {Cb : ℝ≥0} (hb : IsOrder2MihlinEuclid2 b Cb) (c : Fin 3),
        HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
          (blOp3 hq ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 2)) (hDU2_m c))
          (fun x ↦
            -(blOp3 hq ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 0))
                ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3 × Fin 3)
                  (2, c, 0)).comp_memLp' hD2U) x +
              blOp3 hq ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 1))
                ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3 × Fin 3)
                  (2, c, 1)).comp_memLp' hD2U) x)) := by
      intro b Cb hb c
      have hd := blOp3_hasWeakDeriv_norm_split hq
        ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 2))
        isHardyMihlinSymbol_zero
        ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 0)).neg
        ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 1)).neg
        (fun y _ ξ' hξ' x _ ↦ by
          have hA0 := blA_ne_zero hξ'
          have htau := blTau_sq_sum ξ'
          have h1 := hasDerivAt_expA_hh (fun ξ ↦ blCoef 2 ξ * b ξ) y ξ' x
          refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
          have h0 : blTau 0 ξ' / blA ξ' *
              (b ξ' * (blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ'))) =
              blTau 0 ξ' * b ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ') := by
            field_simp [hA0]
          have h1' : blTau 1 ξ' / blA ξ' *
              (b ξ' * (blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ'))) =
              blTau 1 ξ' * b ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ') := by
            field_simp [hA0]
          simp only [blCoef_zero, blCoef_one, blCoef_two]
          rw [h0, h1']
          linear_combination (b ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ')) * htau)
        (hDU2_m c) (hDU2_row c) (hDU2_grad c)
      refine hd.congr_ae EventuallyEq.rfl ?_
      filter_upwards [blOp3_zero_sym hq (hDU2_m c),
        blOp3_neg_sym hq ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 0))
          ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).comp_memLp' (hDU2_row c)),
        blOp3_neg_sym hq ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 1))
          ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 1).comp_memLp' (hDU2_row c)),
        hrow_p ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 0)) c 0,
        hrow_p ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef 1)) c 1]
        with x h0 hn0 hn1 hr0 hr1
      simp only [Pi.zero_apply] at h0
      rw [h0, hn0, hn1, hr0, hr1]; ring
    have hcomm_tau : ∀ (k' : Fin 3) (r : Fin 2) (f : Euclid3 → ℂ) (hf : MemLp f (pQ3 q) μHs3),
        blOp3 hq (((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
          (mihlinBlCoef k')).mul_left_mihlin (mihlinBlTauDivA r)) hf =ᵐ[μHs3]
        blOp3 hq ((hmAExpA.mul_left_mihlin
          ((mihlinBlTauDivA r).mul (mihlinBlCoef j))).mul_left_mihlin
          (mihlinBlCoef k')) hf := fun k' r f hf ↦
      blOp3_congr_sym hq _ _ (fun _ _ _ _ _ _ ↦ by ring) hf
    fin_cases l
    · exact htang 0
    · exact htang 1
    · fin_cases k
      · have h1 := hnorm_of_a (mihlinBlCoef j) 0 2
        have h2 := (hnorm_of_a ((mihlinBlTauDivA 0).mul (mihlinBlCoef j)) 0 0).congr_ae
          (hcomm_tau 0 0 _ (hDU2_m 0)).symm (hcomm_tau 2 0 _ _).symm
        have h3 := (hnorm_of_a ((mihlinBlTauDivA 1).mul (mihlinBlCoef j)) 0 1).congr_ae
          (hcomm_tau 0 1 _ (hDU2_m 1)).symm (hcomm_tau 2 1 _ _).symm
        exact ((h1.add h2).add h3).smul (-1) |>.congr_ae
          (Eventually.of_forall fun x ↦ by simp [blHarmGrad])
          (Eventually.of_forall fun x ↦ by simp [blHarmHess, blHarmHessTang])
      · have h1 := hnorm_of_a (mihlinBlCoef j) 1 2
        have h2 := (hnorm_of_a ((mihlinBlTauDivA 0).mul (mihlinBlCoef j)) 1 0).congr_ae
          (hcomm_tau 1 0 _ (hDU2_m 0)).symm (hcomm_tau 2 0 _ _).symm
        have h3 := (hnorm_of_a ((mihlinBlTauDivA 1).mul (mihlinBlCoef j)) 1 1).congr_ae
          (hcomm_tau 1 1 _ (hDU2_m 1)).symm (hcomm_tau 2 1 _ _).symm
        exact ((h1.add h2).add h3).smul (-1) |>.congr_ae
          (Eventually.of_forall fun x ↦ by simp [blHarmGrad])
          (Eventually.of_forall fun x ↦ by simp [blHarmHess, blHarmHessTang])
      · have h1 := hnorm2_of_a (mihlinBlCoef j) 2
        have h2 := (hnorm2_of_a ((mihlinBlTauDivA 0).mul (mihlinBlCoef j)) 0).congr_ae
          (hcomm_tau 2 0 _ (hDU2_m 0)).symm (by
            filter_upwards [(hcomm_tau 0 0 _ _).symm, (hcomm_tau 1 0 _ _).symm] with x e0 e1
            rw [e0, e1])
        have h3 := (hnorm2_of_a ((mihlinBlTauDivA 1).mul (mihlinBlCoef j)) 1).congr_ae
          (hcomm_tau 2 1 _ (hDU2_m 1)).symm (by
            filter_upwards [(hcomm_tau 0 1 _ _).symm, (hcomm_tau 1 1 _ _).symm] with x e0 e1
            rw [e0, e1])
        exact ((h1.add h2).add h3).smul (-1) |>.congr_ae
          (Eventually.of_forall fun x ↦ by simp [blHarmGrad])
          (Eventually.of_forall fun x ↦ by simp [blHarmHess, blHarmHessTang]; ring)
  exact ⟨hgradH, fun j k l ↦ ⟨hasComplexMultiIndexWeakDeriv_add_unit (hgradH j k) (h2nd j k l),
    h2nd j k l⟩⟩

/-- `blHarm` is divergence-free almost everywhere on `halfSpace3`. -/
theorem blHarm_div_zero {q : ℝ} (hq : 1 < q) {DU : Euclid3 → Mat3C}
    (hDU : MemLp DU (pQ3 q) μHs3) :
    (fun x ↦ divOfGrad (blHarmGrad hq hDU x)) =ᵐ[μHs3] 0 := by
  have hsum_zero : ∀ {b : Euc2 → ℂ} {Cb : ℝ≥0} (hb : IsOrder2MihlinEuclid2 b Cb)
      {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      (fun x ↦
        blOp3 hq (((hmAExpA.mul_left_mihlin (mihlinBlCoef 0)).mul_left_mihlin
          (mihlinBlCoef 0)).mul_left_mihlin hb) hf x +
        blOp3 hq (((hmAExpA.mul_left_mihlin (mihlinBlCoef 1)).mul_left_mihlin
          (mihlinBlCoef 1)).mul_left_mihlin hb) hf x +
        blOp3 hq (((hmAExpA.mul_left_mihlin (mihlinBlCoef 2)).mul_left_mihlin
          (mihlinBlCoef 2)).mul_left_mihlin hb) hf x) =ᵐ[μHs3] 0 := by
    intro b Cb hb f hf
    let s0 := ((hmAExpA.mul_left_mihlin (mihlinBlCoef 0)).mul_left_mihlin
      (mihlinBlCoef 0)).mul_left_mihlin hb
    let s1 := ((hmAExpA.mul_left_mihlin (mihlinBlCoef 1)).mul_left_mihlin
      (mihlinBlCoef 1)).mul_left_mihlin hb
    let s2 := ((hmAExpA.mul_left_mihlin (mihlinBlCoef 2)).mul_left_mihlin
      (mihlinBlCoef 2)).mul_left_mihlin hb
    have h12 := (blOp3_add_sym hq s0 s1 hf).symm
    have h123 := (blOp3_add_sym hq (s0.add s1) s2 hf).symm
    have hcongr : blOp3 hq ((s0.add s1).add s2) hf =ᵐ[μHs3]
        blOp3 hq isHardyMihlinSymbol_zero hf := by
      refine blOp3_congr_sym hq _ _ (fun x _ y _ ξ' hξ' ↦ ?_) hf
      have hsq := blCoef_sq_sum hξ'
      linear_combination (b ξ' * (blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ'))) * hsq
    filter_upwards [h12, h123, hcongr, blOp3_zero_sym hq hf] with x e1 e2 e3 e4
    simp only [Pi.zero_apply] at e4 ⊢
    change blOp3 hq s0 hf x + blOp3 hq s1 hf x + blOp3 hq s2 hf x = 0
    rw [e1, e2, e3, e4]
  have h1 := isOrder2MihlinEuclid2_const 1
  have hz2 := hsum_zero h1 ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2)).comp_memLp' hDU)
  have hz0 := hsum_zero (mihlinBlTauDivA 0) ((EuclideanSpace.proj (𝕜 := ℂ) (2, 0)).comp_memLp' hDU)
  have hz1 := hsum_zero (mihlinBlTauDivA 1) ((EuclideanSpace.proj (𝕜 := ℂ) (2, 1)).comp_memLp' hDU)
  have h1_c (j : Fin 3) := blOp3_congr_sym hq
    (((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
      (mihlinBlCoef j)).mul_left_mihlin h1)
    ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlCoef j))
    (fun _ _ _ _ _ _ ↦ by ring) ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2)).comp_memLp' hDU)
  filter_upwards [hz2, hz0, hz1, h1_c 0, h1_c 1, h1_c 2] with x e2 e0 e1 c0 c1 c2
  simp only [Pi.zero_apply] at e2 e0 e1 ⊢
  rw [divOfGrad_def, Fin.sum_univ_three]
  dsimp only [blHarmGrad]
  rw [c0, c1, c2] at e2
  linear_combination -(e2 + e0 + e1)

/-- `blHarmPresGrad` is distributionally curl-free on `halfSpace3`. -/
theorem blHarmPresGrad_curlFree {q : ℝ} (hq : 1 < q) (lam : ℂ) {U G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) :
    IsCurlFreeOn halfSpace3 (blHarmPresGrad hq lam hU hG) := by
  have hterm : ∀ m : Fin 3, IsCurlFreeOn halfSpace3
      (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq
        ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
        (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x) := fun m ↦ by
    refine blOp3_curlFree_of_symbols hq
      (fun j ↦ (hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (fun x _ y _ ξ' _ ↦ by simp only [blCoef_zero, blCoef_one]; ring)
      (fun k y _ ξ' hξ' x _ ↦ by
        have hA0 := blA_ne_zero hξ'
        have h1 := hasDerivAt_expA_hh (fun ξ ↦ blDir m ξ * blCoef k.castSucc ξ) y ξ' x
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
        fin_cases k
        · rw [show (⟨0, by decide⟩ : Fin 2).castSucc = 0 from rfl, blCoef_zero, blCoef_two]
          field_simp [hA0]; rfl
        · rw [show (⟨1, by decide⟩ : Fin 2).castSucc = 1 from rfl, blCoef_one, blCoef_two]
          field_simp [hA0]; rfl)
      (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
        ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG))
  rw [isCurlFreeOn_iff]; intro k l φ hφ
  have hφu : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have hpull (j r : Fin 3) :
      ∫ x in halfSpace3, blHarmPresGrad hq lam hU hG x j * (partialDerivReal r φ x : ℂ) =
      (-lam) * ∑ m : Fin 3, ∫ x in halfSpace3,
        blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
          (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
            ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x *
          (partialDerivReal r φ x : ℂ) := by
    have hrew : (fun x ↦ blHarmPresGrad hq lam hU hG x j * (partialDerivReal r φ x : ℂ)) =
        fun x ↦ (-lam) * ∑ m : Fin 3,
          blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
            (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
              ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x *
            (partialDerivReal r φ x : ℂ) := funext fun x ↦ by
      simp only [blHarmPresGrad, blHarm, PiLp.smul_apply, smul_eq_mul]
      rw [mul_assoc, Finset.sum_mul]
    have hi (m : Fin 3) := integrableOn_mul_cc_hs_hh hq
      (blOp3_memLp hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
        (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)))
      (hφu.partialDerivReal r)
    have hrew2 : (fun x ↦ ∑ m : Fin 3,
        blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
          (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
            ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x *
          (partialDerivReal r φ x : ℂ)) =
        fun x ↦
          (blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 0))
            (((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hU).sub
              ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hG)) x *
            (partialDerivReal r φ x : ℂ) +
          blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 1))
            (((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hU).sub
              ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hG)) x *
            (partialDerivReal r φ x : ℂ)) +
          blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 2))
            (((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hU).sub
              ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hG)) x *
            (partialDerivReal r φ x : ℂ) :=
      funext fun x ↦ by simp only [Fin.sum_univ_three, add_assoc]
    have hi01 : Integrable (fun x ↦
        blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 0))
          (((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hU).sub
            ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hG)) x *
          (partialDerivReal r φ x : ℂ) +
        blOp3 hq ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 1))
          (((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hU).sub
            ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hG)) x *
          (partialDerivReal r φ x : ℂ)) μHs3 := (hi 0).add (hi 1)
    rw [hrew, integral_const_mul, hrew2, integral_add hi01 (hi 2), integral_add (hi 0) (hi 1)]
    simp only [Fin.sum_univ_three, add_assoc]
  rw [hpull k l, hpull l k]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by
    have hm := hterm m; rw [isCurlFreeOn_iff] at hm; exact hm k l φ hφ

/-- $\lambda$-uniform $L^q$ estimate for `blHarm` and its derivatives and pressure gradient. -/
theorem exists_blHarm_lpNorm_le {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℂ) {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
      {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
      (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
      (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3),
      lpNorm (fun x ↦ lam • blHarm hq hU hG x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • blHarmGrad hq hDU x) (pQ3 q) μHs3 +
        lpNorm (blHarmHess hq hD2U) (pQ3 q) μHs3 +
        lpNorm (blHarmPresGrad hq lam hU hG) (pQ3 q) μHs3 ≤
      C * (lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ lam • G x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 +
        lpNorm D2U (pQ3 q) μHs3) := by
  obtain ⟨C₀, hC₀, hbl⟩ := exists_blOp3_lpNorm_le hq
  let M1 : ℝ := (4 * blConstDir * (4 * blConstCoef * blConstAExpA) : ℝ≥0)
  let M2 : ℝ := max ((4 * blConstCoef * (4 * blConstCoef * blConstAExpA) : ℝ≥0) : ℝ)
    ((4 * blConstTauDivA * (4 * blConstCoef * (4 * blConstCoef * blConstAExpA)) : ℝ≥0) : ℝ)
  let K : ℝ := C₀ * (max M1 M2 + 1)
  have hK_pos : 0 < K := by
    have : 0 ≤ max M1 M2 := le_trans (NNReal.coe_nonneg _) (le_max_left _ _)
    positivity
  refine ⟨200 * K, by positivity, fun lam {U DU D2U G} hU hDU hD2U hG ↦ ?_⟩
  let NU := lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3
  let NG := lpNorm (fun x ↦ lam • G x) (pQ3 q) μHs3
  let NDU := lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3
  let ND2U := lpNorm D2U (pQ3 q) μHs3
  have hNU_nn : 0 ≤ NU := lpNorm_nonneg_hh _ _ _
  have hNG_nn : 0 ≤ NG := lpNorm_nonneg_hh _ _ _
  have hNDU_nn : 0 ≤ NDU := lpNorm_nonneg_hh _ _ _
  have hND2U_nn : 0 ≤ ND2U := lpNorm_nonneg_hh _ _ _
  have hM1_le : C₀ * M1 ≤ K := by dsimp only [K]; gcongr; linarith [le_max_left M1 M2]
  have hM2_le : C₀ * ((4 * blConstCoef * (4 * blConstCoef * blConstAExpA) : ℝ≥0) : ℝ) ≤ K := by
    dsimp only [K]; gcongr; linarith [(le_max_left _ _ : _ ≤ M2).trans (le_max_right M1 M2)]
  have hM3_le : C₀ * ((4 * blConstTauDivA *
      (4 * blConstCoef * (4 * blConstCoef * blConstAExpA)) : ℝ≥0) : ℝ) ≤ K := by
    dsimp only [K]; gcongr; linarith [(le_max_right _ _ : _ ≤ M2).trans (le_max_right M1 M2)]
  have hH_bd : lpNorm (fun x ↦ lam • blHarm hq hU hG x) (pQ3 q) μHs3 ≤ 9 * K * (NU + NG) := by
    have hsm : (fun x ↦ lam • blHarm hq hU hG x) =
        fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ lam * blHarm hq hU hG x j :=
      funext fun x ↦ by ext j; simp
    rw [hsm]
    refine (lpNorm_toLp_le_sum_hh hq fun j ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blHarm_memLp hq hU hG)).const_mul lam).trans ?_
    have hj_bd : ∀ j : Fin 3, lpNorm (fun x ↦ lam * blHarm hq hU hG x j) (pQ3 q) μHs3 ≤
        3 * K * (NU + NG) := fun j ↦ by
      have hm_le (m : Fin 3) : lpNorm (fun x ↦ lam * blOp3 hq
          ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
          (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
            ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x) (pQ3 q) μHs3 ≤
          K * (NU + NG) := by
        rw [lpNorm_congr_ae_hh (blOp3_smul_fun hq lam _ _).symm]
        calc _ ≤ C₀ * M1 * lpNorm (fun x ↦ lam * (U x m - G x m)) (pQ3 q) μHs3 := hbl _ _
          _ ≤ K * lpNorm (fun x ↦ lam * U x m - lam * G x m) (pQ3 q) μHs3 := by
              have heq : (fun x ↦ lam * (U x m - G x m)) = fun x ↦ lam * U x m - lam * G x m :=
                funext fun x ↦ by ring
              rw [heq]; exact mul_le_mul_of_nonneg_right hM1_le (lpNorm_nonneg_hh _ _ _)
          _ ≤ K * (lpNorm (fun x ↦ lam * U x m) (pQ3 q) μHs3 +
              lpNorm (fun x ↦ lam * G x m) (pQ3 q) μHs3) :=
              mul_le_mul_of_nonneg_left (lpNorm_sub_le_hh hq
                (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).const_mul lam)
                (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG).const_mul lam)) hK_pos.le
          _ ≤ K * (NU + NG) := by
              gcongr
              · change lpNorm (fun x ↦ lam * U x m) (pQ3 q) μHs3 ≤ lpNorm (lam • U) (pQ3 q) μHs3
                simpa [PiLp.smul_apply, smul_eq_mul] using lpNorm_coord_le_hh (hU.const_smul lam) m
              · change lpNorm (fun x ↦ lam * G x m) (pQ3 q) μHs3 ≤ lpNorm (lam • G) (pQ3 q) μHs3
                simpa [PiLp.smul_apply, smul_eq_mul] using lpNorm_coord_le_hh (hG.const_smul lam) m
      let f_m (m : Fin 3) : Euclid3 → ℂ := fun x ↦ lam * blOp3 hq
        ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
        (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x
      have hf_m (m : Fin 3) : MemLp (f_m m) (pQ3 q) μHs3 :=
        (blOp3_memLp hq _ _).const_mul lam
      have hrew : (fun x ↦ lam * blHarm hq hU hG x j) = fun x ↦ f_m 0 x + f_m 1 x + f_m 2 x :=
        funext fun x ↦ by dsimp only [blHarm, f_m]; rw [Fin.sum_univ_three]; ring
      rw [hrew]
      calc lpNorm (fun x ↦ f_m 0 x + f_m 1 x + f_m 2 x) (pQ3 q) μHs3
          ≤ lpNorm (fun x ↦ f_m 0 x + f_m 1 x) (pQ3 q) μHs3 + lpNorm (f_m 2) (pQ3 q) μHs3 :=
            lpNorm_add_le_hh hq ((hf_m 0).add (hf_m 1)) (hf_m 2)
        _ ≤ (lpNorm (f_m 0) (pQ3 q) μHs3 + lpNorm (f_m 1) (pQ3 q) μHs3) +
              lpNorm (f_m 2) (pQ3 q) μHs3 := by
            gcongr; exact lpNorm_add_le_hh hq (hf_m 0) (hf_m 1)
        _ ≤ 3 * K * (NU + NG) := by linarith [hm_le 0, hm_le 1, hm_le 2]
    rw [Fin.sum_univ_three]; linarith [hj_bd 0, hj_bd 1, hj_bd 2]
  have hDH_bd : lpNorm (fun x ↦ blSqrt lam • blHarmGrad hq hDU x) (pQ3 q) μHs3 ≤ 27 * K * NDU := by
    have hsm : (fun x ↦ blSqrt lam • blHarmGrad hq hDU x) =
        fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦ blSqrt lam * blHarmGrad hq hDU x jk :=
      funext fun x ↦ by ext jk; simp
    rw [hsm]
    refine (lpNorm_toLp_le_sum_hh hq fun jk ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) jk).comp_memLp' (blHarmGrad_memLp hq hDU)).const_mul
        (blSqrt lam)).trans ?_
    have hjk (j k : Fin 3) : lpNorm (fun x ↦ blSqrt lam * blHarmGrad hq hDU x (j, k)) (pQ3 q) μHs3 ≤
        3 * K * NDU := by
      let s2 := (hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlCoef k)
      let s0 := s2.mul_left_mihlin (mihlinBlTauDivA 0)
      let s1 := s2.mul_left_mihlin (mihlinBlTauDivA 1)
      let g2 := blOp3 hq s2
        (((EuclideanSpace.proj (𝕜 := ℂ) (2, 2)).comp_memLp' hDU).const_mul (blSqrt lam))
      let g0 := blOp3 hq s0
        (((EuclideanSpace.proj (𝕜 := ℂ) (2, 0)).comp_memLp' hDU).const_mul (blSqrt lam))
      let g1 := blOp3 hq s1
        (((EuclideanSpace.proj (𝕜 := ℂ) (2, 1)).comp_memLp' hDU).const_mul (blSqrt lam))
      have hae : (fun x ↦ blSqrt lam * blHarmGrad hq hDU x (j, k)) =ᵐ[μHs3] fun x ↦
          -(g2 x + g0 x + g1 x) := by
        filter_upwards [blOp3_smul_fun hq (blSqrt lam) s2
            ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2)).comp_memLp' hDU),
          blOp3_smul_fun hq (blSqrt lam) s0
            ((EuclideanSpace.proj (𝕜 := ℂ) (2, 0)).comp_memLp' hDU),
          blOp3_smul_fun hq (blSqrt lam) s1
            ((EuclideanSpace.proj (𝕜 := ℂ) (2, 1)).comp_memLp' hDU)] with x e2 e0 e1
        dsimp only [blHarmGrad, g2, g0, g1]; linear_combination e2 + e0 + e1
      rw [lpNorm_congr_ae_hh hae, lpNorm_neg_eq_hh]
      have hg2 : MemLp g2 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg0 : MemLp g0 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg1 : MemLp g1 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hc (c : Fin 3) : lpNorm (fun x ↦ blSqrt lam * DU x (2, c)) (pQ3 q) μHs3 ≤ NDU := by
        change lpNorm (fun x ↦ blSqrt lam * DU x (2, c)) (pQ3 q) μHs3 ≤
          lpNorm (blSqrt lam • DU) (pQ3 q) μHs3
        simpa [PiLp.smul_apply, smul_eq_mul] using
          lpNorm_coord_le_hh (hDU.const_smul (blSqrt lam)) (2, c)
      have hb2 : lpNorm g2 (pQ3 q) μHs3 ≤ K * NDU :=
        (hbl _ _).trans ((mul_le_mul_of_nonneg_right hM2_le (lpNorm_nonneg_hh _ _ _)).trans
          (mul_le_mul_of_nonneg_left (hc 2) hK_pos.le))
      have hb0 : lpNorm g0 (pQ3 q) μHs3 ≤ K * NDU :=
        (hbl _ _).trans ((mul_le_mul_of_nonneg_right hM3_le (lpNorm_nonneg_hh _ _ _)).trans
          (mul_le_mul_of_nonneg_left (hc 0) hK_pos.le))
      have hb1 : lpNorm g1 (pQ3 q) μHs3 ≤ K * NDU :=
        (hbl _ _).trans ((mul_le_mul_of_nonneg_right hM3_le (lpNorm_nonneg_hh _ _ _)).trans
          (mul_le_mul_of_nonneg_left (hc 1) hK_pos.le))
      calc lpNorm (fun x ↦ g2 x + g0 x + g1 x) (pQ3 q) μHs3
          ≤ lpNorm (fun x ↦ g2 x + g0 x) (pQ3 q) μHs3 + lpNorm g1 (pQ3 q) μHs3 :=
            lpNorm_add_le_hh hq (hg2.add hg0) hg1
        _ ≤ (lpNorm g2 (pQ3 q) μHs3 + lpNorm g0 (pQ3 q) μHs3) + lpNorm g1 (pQ3 q) μHs3 := by
            gcongr; exact lpNorm_add_le_hh hq hg2 hg0
        _ ≤ 3 * K * NDU := by linarith
    rw [Fintype.sum_prod_type]
    have hs : ∀ j : Fin 3, ∑ k : Fin 3, lpNorm (fun x ↦ blSqrt lam * blHarmGrad hq hDU x (j, k))
        (pQ3 q) μHs3 ≤ 9 * K * NDU := fun j ↦ by
      rw [Fin.sum_univ_three]; linarith [hjk j 0, hjk j 1, hjk j 2]
    rw [Fin.sum_univ_three]; linarith [hs 0, hs 1, hs 2]
  have hD2H_bd : lpNorm (blHarmHess hq hD2U) (pQ3 q) μHs3 ≤ 90 * K * ND2U := by
    have ht_bd (j k : Fin 3) (l : Fin 2) :
        lpNorm (blHarmHessTang hq hD2U j k l) (pQ3 q) μHs3 ≤ 3 * K * ND2U := by
      let s2 := (hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlCoef k)
      let g2 := blOp3 hq s2
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2, l.castSucc)).comp_memLp' hD2U)
      let g0 := blOp3 hq (s2.mul_left_mihlin (mihlinBlTauDivA 0))
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 0, l.castSucc)).comp_memLp' hD2U)
      let g1 := blOp3 hq (s2.mul_left_mihlin (mihlinBlTauDivA 1))
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 1, l.castSucc)).comp_memLp' hD2U)
      change lpNorm (fun x ↦ -(g2 x + g0 x + g1 x)) (pQ3 q) μHs3 ≤ 3 * K * ND2U
      rw [lpNorm_neg_eq_hh]
      have hg2 : MemLp g2 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg0 : MemLp g0 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hg1 : MemLp g1 (pQ3 q) μHs3 := blOp3_memLp hq _ _
      have hb2 : lpNorm g2 (pQ3 q) μHs3 ≤ K * ND2U :=
        (hbl _ _).trans ((mul_le_mul_of_nonneg_right hM2_le (lpNorm_nonneg_hh _ _ _)).trans
          (mul_le_mul_of_nonneg_left (lpNorm_coord_le_hh hD2U (2, 2, l.castSucc)) hK_pos.le))
      have hb0 : lpNorm g0 (pQ3 q) μHs3 ≤ K * ND2U :=
        (hbl _ _).trans ((mul_le_mul_of_nonneg_right hM3_le (lpNorm_nonneg_hh _ _ _)).trans
          (mul_le_mul_of_nonneg_left (lpNorm_coord_le_hh hD2U (2, 0, l.castSucc)) hK_pos.le))
      have hb1 : lpNorm g1 (pQ3 q) μHs3 ≤ K * ND2U :=
        (hbl _ _).trans ((mul_le_mul_of_nonneg_right hM3_le (lpNorm_nonneg_hh _ _ _)).trans
          (mul_le_mul_of_nonneg_left (lpNorm_coord_le_hh hD2U (2, 1, l.castSucc)) hK_pos.le))
      calc lpNorm (fun x ↦ g2 x + g0 x + g1 x) (pQ3 q) μHs3
          ≤ lpNorm (fun x ↦ g2 x + g0 x) (pQ3 q) μHs3 + lpNorm g1 (pQ3 q) μHs3 :=
            lpNorm_add_le_hh hq (hg2.add hg0) hg1
        _ ≤ (lpNorm g2 (pQ3 q) μHs3 + lpNorm g0 (pQ3 q) μHs3) + lpNorm g1 (pQ3 q) μHs3 := by
            gcongr; exact lpNorm_add_le_hh hq hg2 hg0
        _ ≤ 3 * K * ND2U := by linarith
    refine (lpNorm_toLp_le_sum_hh hq fun jkl ↦
      (EuclideanSpace.proj (𝕜 := ℂ) jkl).comp_memLp' (blHarmHess_memLp hq hD2U)).trans ?_
    have hj_bd (j : Fin 3) : ∑ kl : Fin 3 × Fin 3,
        lpNorm (fun x ↦ blHarmHess hq hD2U x (j, kl.1, kl.2)) (pQ3 q) μHs3 ≤ 30 * K * ND2U := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three]
      have h22 : lpNorm (fun x ↦ blHarmHess hq hD2U x (j, 2, 2)) (pQ3 q) μHs3 ≤ 6 * K * ND2U := by
        change lpNorm (fun x ↦ -(blHarmHessTang hq hD2U j 0 0 x + blHarmHessTang hq hD2U j 1 1 x))
          (pQ3 q) μHs3 ≤ 6 * K * ND2U
        rw [lpNorm_neg_eq_hh]
        have hm0 : MemLp (blHarmHessTang hq hD2U j 0 0) (pQ3 q) μHs3 :=
          (((blOp3_memLp hq _ _).add (blOp3_memLp hq _ _)).add (blOp3_memLp hq _ _)).neg
        have hm1 : MemLp (blHarmHessTang hq hD2U j 1 1) (pQ3 q) μHs3 :=
          (((blOp3_memLp hq _ _).add (blOp3_memLp hq _ _)).add (blOp3_memLp hq _ _)).neg
        have hA := lpNorm_add_le_hh hq hm0 hm1
        linarith [ht_bd j 0 0, ht_bd j 1 1]
      change lpNorm (blHarmHessTang hq hD2U j 0 0) (pQ3 q) μHs3 +
          lpNorm (blHarmHessTang hq hD2U j 0 1) (pQ3 q) μHs3 +
          lpNorm (blHarmHessTang hq hD2U j 2 0) (pQ3 q) μHs3 +
        (lpNorm (blHarmHessTang hq hD2U j 1 0) (pQ3 q) μHs3 +
          lpNorm (blHarmHessTang hq hD2U j 1 1) (pQ3 q) μHs3 +
          lpNorm (blHarmHessTang hq hD2U j 2 1) (pQ3 q) μHs3) +
        (lpNorm (blHarmHessTang hq hD2U j 2 0) (pQ3 q) μHs3 +
          lpNorm (blHarmHessTang hq hD2U j 2 1) (pQ3 q) μHs3 +
          lpNorm (fun x ↦ blHarmHess hq hD2U x (j, 2, 2)) (pQ3 q) μHs3) ≤ 30 * K * ND2U
      linarith [ht_bd j 0 0, ht_bd j 0 1, ht_bd j 1 0, ht_bd j 1 1, ht_bd j 2 0, ht_bd j 2 1, h22]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    change ∑ y : Fin 3 × Fin 3, lpNorm (fun x ↦ blHarmHess hq hD2U x (0, y.1, y.2)) (pQ3 q) μHs3 +
        ∑ y : Fin 3 × Fin 3, lpNorm (fun x ↦ blHarmHess hq hD2U x (1, y.1, y.2)) (pQ3 q) μHs3 +
        ∑ y : Fin 3 × Fin 3, lpNorm (fun x ↦ blHarmHess hq hD2U x (2, y.1, y.2)) (pQ3 q) μHs3 ≤ _
    linarith [hj_bd 0, hj_bd 1, hj_bd 2]
  have hDQ_eq : lpNorm (blHarmPresGrad hq lam hU hG) (pQ3 q) μHs3 =
      lpNorm (fun x ↦ lam • blHarm hq hU hG x) (pQ3 q) μHs3 := by
    have heq : blHarmPresGrad hq lam hU hG = fun x ↦ -(lam • blHarm hq hU hG x) :=
      funext fun x ↦ by simp [blHarmPresGrad]
    rw [heq, lpNorm_neg_eq_hh]
  rw [hDQ_eq]
  linarith [hH_bd, hDH_bd, hD2H_bd, mul_nonneg hK_pos.le hNU_nn, mul_nonneg hK_pos.le hNG_nn,
    mul_nonneg hK_pos.le hNDU_nn, mul_nonneg hK_pos.le hND2U_nn]

/-- $L^q$–$L^r$ compatibility of `blHarm`, `blHarmGrad`, `blHarmHess`, and `blHarmPresGrad`. -/
lemma blHarm_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r) (lam : ℂ)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hUq : MemLp U (pQ3 q) μHs3) (hDUq : MemLp DU (pQ3 q) μHs3)
    (hD2Uq : MemLp D2U (pQ3 q) μHs3) (hGq : MemLp G (pQ3 q) μHs3)
    (hUr : MemLp U (pQ3 r) μHs3) (hDUr : MemLp DU (pQ3 r) μHs3)
    (hD2Ur : MemLp D2U (pQ3 r) μHs3) (hGr : MemLp G (pQ3 r) μHs3) :
    blHarm hq hUq hGq =ᵐ[μHs3] blHarm hr hUr hGr ∧
    blHarmGrad hq hDUq =ᵐ[μHs3] blHarmGrad hr hDUr ∧
    blHarmHess hq hD2Uq =ᵐ[μHs3] blHarmHess hr hD2Ur ∧
    blHarmPresGrad hq lam hUq hGq =ᵐ[μHs3] blHarmPresGrad hr lam hUr hGr := by
  have hUq_m (m : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) m).comp_memLp' hUq
  have hUr_m (m : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) m).comp_memLp' hUr
  have hGq_m (m : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) m).comp_memLp' hGq
  have hGr_m (m : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) m).comp_memLp' hGr
  have hDUq_m (c : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (2, c)).comp_memLp' hDUq
  have hDUr_m (c : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3) (2, c)).comp_memLp' hDUr
  have hD2Uq_m (c l : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3 × Fin 3) (2, c, l)).comp_memLp' hD2Uq
  have hD2Ur_m (c l : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3 × Fin 3 × Fin 3) (2, c, l)).comp_memLp' hD2Ur
  have hH : blHarm hq hUq hGq =ᵐ[μHs3] blHarm hr hUr hGr := by
    have hc : ∀ j : Fin 3, (fun x ↦ blHarm hq hUq hGq x j) =ᵐ[μHs3]
        fun x ↦ blHarm hr hUr hGr x j := fun j ↦ by
      have hm (m : Fin 3) := blOp3_compat hq hr
        ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
        ((hUq_m m).sub (hGq_m m)) ((hUr_m m).sub (hGr_m m))
      filter_upwards [hm 0, hm 1, hm 2] with x e0 e1 e2
      dsimp only [blHarm]; rw [Fin.sum_univ_three, Fin.sum_univ_three, e0, e1, e2]
    exact (ae_all_iff.mpr hc).mono fun x hx ↦ by ext j; exact hx j
  have hDH : blHarmGrad hq hDUq =ᵐ[μHs3] blHarmGrad hr hDUr := by
    have hc : ∀ jk : Fin 3 × Fin 3, (fun x ↦ blHarmGrad hq hDUq x jk) =ᵐ[μHs3]
        fun x ↦ blHarmGrad hr hDUr x jk := fun ⟨j, k⟩ ↦ by
      let s2 := (hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlCoef k)
      filter_upwards [blOp3_compat hq hr s2 (hDUq_m 2) (hDUr_m 2),
        blOp3_compat hq hr (s2.mul_left_mihlin (mihlinBlTauDivA 0)) (hDUq_m 0) (hDUr_m 0),
        blOp3_compat hq hr (s2.mul_left_mihlin (mihlinBlTauDivA 1)) (hDUq_m 1) (hDUr_m 1)]
        with x e2 e0 e1
      dsimp only [blHarmGrad]; rw [e2, e0, e1]
    exact (ae_all_iff.mpr hc).mono fun x hx ↦ by ext jk; exact hx jk
  have ht (j k : Fin 3) (l : Fin 2) : blHarmHessTang hq hD2Uq j k l =ᵐ[μHs3]
      blHarmHessTang hr hD2Ur j k l := by
    let s2 := (hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlCoef k)
    filter_upwards [blOp3_compat hq hr s2 (hD2Uq_m 2 l.castSucc) (hD2Ur_m 2 l.castSucc),
      blOp3_compat hq hr (s2.mul_left_mihlin (mihlinBlTauDivA 0))
        (hD2Uq_m 0 l.castSucc) (hD2Ur_m 0 l.castSucc),
      blOp3_compat hq hr (s2.mul_left_mihlin (mihlinBlTauDivA 1))
        (hD2Uq_m 1 l.castSucc) (hD2Ur_m 1 l.castSucc)] with x e2 e0 e1
    dsimp only [blHarmHessTang]; rw [e2, e0, e1]
  have hD2H : blHarmHess hq hD2Uq =ᵐ[μHs3] blHarmHess hr hD2Ur := by
    have hc : ∀ jkl : Fin 3 × Fin 3 × Fin 3, (fun x ↦ blHarmHess hq hD2Uq x jkl) =ᵐ[μHs3]
        fun x ↦ blHarmHess hr hD2Ur x jkl := fun ⟨j, k, l⟩ ↦ by
      fin_cases k <;> fin_cases l
      · exact ht j 0 0
      · exact ht j 0 1
      · exact ht j 2 0
      · exact ht j 1 0
      · exact ht j 1 1
      · exact ht j 2 1
      · exact ht j 2 0
      · exact ht j 2 1
      · filter_upwards [ht j 0 0, ht j 1 1] with x e0 e1; dsimp only [blHarmHess]; rw [e0, e1]
    exact (ae_all_iff.mpr hc).mono fun x hx ↦ by ext jkl; exact hx jkl
  have hDQ : blHarmPresGrad hq lam hUq hGq =ᵐ[μHs3] blHarmPresGrad hr lam hUr hGr :=
    hH.mono fun x hx ↦ by simp only [blHarmPresGrad, hx]
  exact ⟨hH, hDH, hD2H, hDQ⟩

@[simp]
lemma blHarmPresGrad_apply {q : ℝ} (hq : 1 < q) (lam : ℂ) {U G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) (x : Euclid3) :
    blHarmPresGrad hq lam hU hG x = (-lam) • blHarm hq hU hG x := by rfl

lemma blHarm_apply {q : ℝ} (hq : 1 < q) {U G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) (x : Euclid3) (j : Fin 3) :
    blHarm hq hU hG x j = ∑ m : Fin 3, blOp3 hq
      ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
        ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x := by rfl

end HarmonicPart

end TauCeti.PDE

end
