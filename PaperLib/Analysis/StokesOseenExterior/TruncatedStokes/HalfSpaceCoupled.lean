module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceIbp

/-!
# Half-Space Stokes Corrector: Coupled Stokes Boundary-Layer Part

Constructs the coupled Stokes boundary-layer corrector `blCoupled`
$(W^{(2)}, DW^{(2)}, D^2 W^{(2)}, DQ^{(2)})$ on $\mathbb{R}^3_+ = \{x_3 > 0\}$ for
$\mathrm{Re}\,\lambda > 0$ and $1 < q < \infty$, with:
- `HasWeakSpatialHessVec`,
- `IsCurlFreeOn` for $DQ^{(2)}$,
- pointwise Stokes resolvent PDE $\lambda W^{(2)} - \Delta W^{(2)} + DQ^{(2)} = 0$,
- explicit divergence identity
  $\mathrm{div}\,W^{(2)} = \sum_{m=0}^2 \mathrm{blOp3}(d_m A e^{-xB} e^{-yA})(f_m)$ a.e.,
- $\lambda$-uniform $L^q$ resolvent estimate, and
- $L^q$–$L^r$ compatibility.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap

section CoupledPart

/-! ### Auxiliary Symbols and Coupled Data -/

/-- Canonical (fixed-$\lambda$) order-2 Mihlin constant for $B^{-1}$. -/
def blConstInvB {lam : ℂ} (hlam : 0 < lam.re) : ℝ≥0 :=
  (exists_mihlin_inv_blB hlam).choose

lemma mihlinBlInvB {lam : ℂ} (hlam : 0 < lam.re) :
    IsOrder2MihlinEuclid2 (fun ξ' ↦ (blB lam ξ')⁻¹) (blConstInvB hlam) :=
  (exists_mihlin_inv_blB hlam).choose_spec

lemma mihlinBlBA {lam : ℂ} (hlam : 0 < lam.re) :
    IsOrder2MihlinEuclid2 (fun ξ' ↦ blA ξ' / blB lam ξ' + 1)
      (blConstADivB + ‖(1 : ℂ)‖₊) :=
  (mihlinBlADivB hlam).add (isOrder2MihlinEuclid2_const 1)

lemma hmKDiff {lam : ℂ} (hlam : 0 < lam.re) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ') *
        Complex.exp (-(y : ℂ) * blA ξ') -
      blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ'))
    (blConstAExpBExpA + blConstAExpA) :=
  (hmAExpBExpA hlam).sub hmAExpA

lemma hmAMExpA {lam : ℂ} (hlam : 0 < lam.re) : IsHardyMihlinSymbol
    (fun x y ξ' ↦ (blB lam ξ')⁻¹ *
      (blA ξ' ^ 2 * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ') +
        (blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ') * Complex.exp (-(y : ℂ) * blA ξ') -
          blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ'))))
    (4 * blConstInvB hlam * (blConstASqMExpA + (blConstAExpBExpA + blConstAExpA))) :=
  ((hmASqMExpA hlam).add (hmKDiff hlam)).mul_left_mihlin (mihlinBlInvB hlam)

lemma symAM_eq {lam : ℂ} (hlam : 0 < lam.re) (x y : ℝ) (ξ' : Euc2) :
    (blB lam ξ')⁻¹ *
      (blA ξ' ^ 2 * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ') +
        (blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ') * Complex.exp (-(y : ℂ) * blA ξ') -
          blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ'))) =
    blA ξ' * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ') := by
  have hB : blB lam ξ' ≠ 0 := blB_ne_zero hlam ξ'
  have hbm := blB_mul_blM hlam x ξ'
  have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ') =
      Complex.exp (-(x : ℂ) * blA ξ') * Complex.exp (-(y : ℂ) * blA ξ') := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [inv_mul_eq_iff_eq_mul₀ hB, hexp]
  linear_combination -(blA ξ' * Complex.exp (-(y : ℂ) * blA ξ')) * hbm

private abbrev hmCplBase {lam : ℂ} (hlam : 0 < lam.re) (j m : Fin 3) :=
  ((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)

private abbrev hmCplTang {lam : ℂ} (hlam : 0 < lam.re) (j m : Fin 3) (k : Fin 2) :=
  (((hmASqMExpA hlam).mul_left_mihlin (mihlinBlTauDivA k)).mul_left_mihlin
    (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)

private abbrev hmCplNorm {lam : ℂ} (hlam : 0 < lam.re) (j m : Fin 3) :=
  ((((hmASqMExpA hlam).add (hmAExpBExpA hlam)).neg).mul_left_mihlin
    (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)

private abbrev hmDiffSqrt {lam : ℂ} (hlam : 0 < lam.re) (j m : Fin 3) :=
  (((hmKDiff hlam).mul_left_mihlin (mihlinBlSqrtDivB hlam)).mul_left_mihlin
    (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)

private abbrev hmDiffTang {lam : ℂ} (hlam : 0 < lam.re) (j m : Fin 3) (r : Fin 2) :=
  ((((hmKDiff hlam).mul_left_mihlin (mihlinBlTauDivA r)).mul_left_mihlin
    (mihlinBlBA hlam)).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)

private abbrev hmPresSqrt {lam : ℂ} (hlam : 0 < lam.re) (j m : Fin 3) :=
  ((hmAExpA.mul_left_mihlin (mihlinBlSqrtDivB hlam)).mul_left_mihlin
    (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)

private abbrev hmPresTang {lam : ℂ} (hlam : 0 < lam.re) (j m : Fin 3) (r : Fin 2) :=
  (((hmAExpA.mul_left_mihlin (mihlinBlTauDivA r)).mul_left_mihlin
    (mihlinBlBA hlam)).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)

/-- Auxiliary scalar coupled data $f_0 = \partial_0 U_2 - \partial_2 U_0$,
$f_1 = \partial_1 U_2 - \partial_2 U_1$, $f_2 = \mathrm{div}\,U$. -/
def blCplData (DU : Euclid3 → Mat3C) (m : Fin 3) (x : Euclid3) : ℂ :=
  match m with
  | ⟨0, _⟩ => DU x (2, 0) - DU x (0, 2)
  | ⟨1, _⟩ => DU x (2, 1) - DU x (1, 2)
  | ⟨2, _⟩ => DU x (0, 0) + DU x (1, 1) + DU x (2, 2)

/-- Weak gradient of `blCplData DU m` constructed from $D^2 U$. -/
def blCplDataGrad (D2U : Euclid3 → Hess3C) (m : Fin 3) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    match m with
    | ⟨0, _⟩ => D2U x (2, 0, k) - D2U x (0, 2, k)
    | ⟨1, _⟩ => D2U x (2, 1, k) - D2U x (1, 2, k)
    | ⟨2, _⟩ => D2U x (0, 0, k) + D2U x (1, 1, k) + D2U x (2, 2, k)

lemma blCplData_memLp {p : ℝ≥0∞} {DU : Euclid3 → Mat3C}
    (hDU : MemLp DU p μHs3) (m : Fin 3) : MemLp (blCplData DU m) p μHs3 := by
  fin_cases m
  · exact ((EuclideanSpace.proj (𝕜 := ℂ) (2, 0)).comp_memLp' hDU).sub
      ((EuclideanSpace.proj (𝕜 := ℂ) (0, 2)).comp_memLp' hDU)
  · exact ((EuclideanSpace.proj (𝕜 := ℂ) (2, 1)).comp_memLp' hDU).sub
      ((EuclideanSpace.proj (𝕜 := ℂ) (1, 2)).comp_memLp' hDU)
  · exact (((EuclideanSpace.proj (𝕜 := ℂ) (0, 0)).comp_memLp' hDU).add
      ((EuclideanSpace.proj (𝕜 := ℂ) (1, 1)).comp_memLp' hDU)).add
      ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2)).comp_memLp' hDU)

lemma blCplDataGrad_coord_memLp {p : ℝ≥0∞} {D2U : Euclid3 → Hess3C}
    (hD2U : MemLp D2U p μHs3) (m k : Fin 3) :
    MemLp (fun x ↦ blCplDataGrad D2U m x k) p μHs3 := by
  fin_cases m
  · exact ((EuclideanSpace.proj (𝕜 := ℂ) (2, 0, k)).comp_memLp' hD2U).sub
      ((EuclideanSpace.proj (𝕜 := ℂ) (0, 2, k)).comp_memLp' hD2U)
  · exact ((EuclideanSpace.proj (𝕜 := ℂ) (2, 1, k)).comp_memLp' hD2U).sub
      ((EuclideanSpace.proj (𝕜 := ℂ) (1, 2, k)).comp_memLp' hD2U)
  · exact (((EuclideanSpace.proj (𝕜 := ℂ) (0, 0, k)).comp_memLp' hD2U).add
      ((EuclideanSpace.proj (𝕜 := ℂ) (1, 1, k)).comp_memLp' hD2U)).add
      ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2, k)).comp_memLp' hD2U)

lemma blCplDataGrad_memLp {p : ℝ≥0∞} {D2U : Euclid3 → Hess3C}
    (hD2U : MemLp D2U p μHs3) (m : Fin 3) : MemLp (blCplDataGrad D2U m) p μHs3 :=
  memLp_toLp_hh fun k ↦ blCplDataGrad_coord_memLp hD2U m k

lemma blCplData_hasWeakGrad {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    {D2U : Euclid3 → Hess3C} (hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U) (m : Fin 3) :
    HasWeakGradScalarOn halfSpace3 (blCplData DU m) (blCplDataGrad D2U m) := by
  intro k
  fin_cases m
  · exact ((hhessU.2 2 0 k).2).sub ((hhessU.2 0 2 k).2)
  · exact ((hhessU.2 2 1 k).2).sub ((hhessU.2 1 2 k).2)
  · exact (((hhessU.2 0 0 k).2).add ((hhessU.2 1 1 k).2)).add ((hhessU.2 2 2 k).2)

private lemma lpNorm_blCplData_mul_le {q : ℝ} (hq : 1 < q) (c : ℂ) {DU : Euclid3 → Mat3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (m : Fin 3) :
    lpNorm (fun x ↦ c * blCplData DU m x) (pQ3 q) μHs3 ≤
      3 * lpNorm (fun x ↦ c • DU x) (pQ3 q) μHs3 := by
  have hc (jk : Fin 3 × Fin 3) :
      lpNorm (fun x ↦ c * DU x jk) (pQ3 q) μHs3 ≤
        lpNorm (fun x ↦ c • DU x) (pQ3 q) μHs3 := by
    change lpNorm (fun x ↦ c * DU x jk) (pQ3 q) μHs3 ≤ lpNorm (c • DU) (pQ3 q) μHs3
    simpa [PiLp.smul_apply, smul_eq_mul] using lpNorm_coord_le_hh (hDU.const_smul c) jk
  have hm (jk : Fin 3 × Fin 3) : MemLp (fun x ↦ c * DU x jk) (pQ3 q) μHs3 :=
    ((EuclideanSpace.proj (𝕜 := ℂ) jk).comp_memLp' hDU).const_mul c
  fin_cases m
  · change lpNorm (fun x ↦ c * blCplData DU 0 x) (pQ3 q) μHs3 ≤ _
    have hrew : (fun x ↦ c * blCplData DU 0 x) =
        fun x ↦ c * DU x (2, 0) - c * DU x (0, 2) := funext fun x ↦ by dsimp [blCplData]; ring
    rw [hrew]
    linarith [lpNorm_sub_le_hh hq (hm (2, 0)) (hm (0, 2)), hc (2, 0), hc (0, 2),
      lpNorm_nonneg_hh (fun x ↦ c • DU x) (pQ3 q) μHs3]
  · change lpNorm (fun x ↦ c * blCplData DU 1 x) (pQ3 q) μHs3 ≤ _
    have hrew : (fun x ↦ c * blCplData DU 1 x) =
        fun x ↦ c * DU x (2, 1) - c * DU x (1, 2) := funext fun x ↦ by dsimp [blCplData]; ring
    rw [hrew]
    linarith [lpNorm_sub_le_hh hq (hm (2, 1)) (hm (1, 2)), hc (2, 1), hc (1, 2),
      lpNorm_nonneg_hh (fun x ↦ c • DU x) (pQ3 q) μHs3]
  · change lpNorm (fun x ↦ c * blCplData DU 2 x) (pQ3 q) μHs3 ≤ _
    have hrew : (fun x ↦ c * blCplData DU 2 x) =
        fun x ↦ (c * DU x (0, 0) + c * DU x (1, 1)) + c * DU x (2, 2) :=
      funext fun x ↦ by dsimp [blCplData]; ring
    rw [hrew]
    calc lpNorm (fun x ↦ (c * DU x (0, 0) + c * DU x (1, 1)) + c * DU x (2, 2)) (pQ3 q) μHs3
        ≤ lpNorm (fun x ↦ c * DU x (0, 0) + c * DU x (1, 1)) (pQ3 q) μHs3 +
            lpNorm (fun x ↦ c * DU x (2, 2)) (pQ3 q) μHs3 :=
          lpNorm_add_le_hh hq ((hm (0, 0)).add (hm (1, 1))) (hm (2, 2))
      _ ≤ (lpNorm (fun x ↦ c * DU x (0, 0)) (pQ3 q) μHs3 +
            lpNorm (fun x ↦ c * DU x (1, 1)) (pQ3 q) μHs3) +
            lpNorm (fun x ↦ c * DU x (2, 2)) (pQ3 q) μHs3 := by
          gcongr; exact lpNorm_add_le_hh hq (hm (0, 0)) (hm (1, 1))
      _ ≤ 3 * lpNorm (fun x ↦ c • DU x) (pQ3 q) μHs3 := by
            linarith [hc (0, 0), hc (1, 1), hc (2, 2)]

private lemma lpNorm_blCplDataGrad_coord_le {q : ℝ} (hq : 1 < q) {D2U : Euclid3 → Hess3C}
    (hD2U : MemLp D2U (pQ3 q) μHs3) (m k : Fin 3) :
    lpNorm (fun x ↦ blCplDataGrad D2U m x k) (pQ3 q) μHs3 ≤ 3 * lpNorm D2U (pQ3 q) μHs3 := by
  have hc (jkl : Fin 3 × Fin 3 × Fin 3) :
      lpNorm (fun x ↦ D2U x jkl) (pQ3 q) μHs3 ≤ lpNorm D2U (pQ3 q) μHs3 :=
    lpNorm_coord_le_hh hD2U jkl
  have hm (jkl : Fin 3 × Fin 3 × Fin 3) : MemLp (fun x ↦ D2U x jkl) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) jkl).comp_memLp' hD2U
  fin_cases m
  · change lpNorm (fun x ↦ D2U x (2, 0, k) - D2U x (0, 2, k)) (pQ3 q) μHs3 ≤ _
    linarith [lpNorm_sub_le_hh hq (hm (2, 0, k)) (hm (0, 2, k)), hc (2, 0, k), hc (0, 2, k),
      lpNorm_nonneg_hh D2U (pQ3 q) μHs3]
  · change lpNorm (fun x ↦ D2U x (2, 1, k) - D2U x (1, 2, k)) (pQ3 q) μHs3 ≤ _
    linarith [lpNorm_sub_le_hh hq (hm (2, 1, k)) (hm (1, 2, k)), hc (2, 1, k), hc (1, 2, k),
      lpNorm_nonneg_hh D2U (pQ3 q) μHs3]
  · change lpNorm (fun x ↦ (D2U x (0, 0, k) + D2U x (1, 1, k)) + D2U x (2, 2, k)) (pQ3 q) μHs3 ≤ _
    calc lpNorm (fun x ↦ (D2U x (0, 0, k) + D2U x (1, 1, k)) + D2U x (2, 2, k)) (pQ3 q) μHs3
        ≤ lpNorm (fun x ↦ D2U x (0, 0, k) + D2U x (1, 1, k)) (pQ3 q) μHs3 +
            lpNorm (fun x ↦ D2U x (2, 2, k)) (pQ3 q) μHs3 :=
          lpNorm_add_le_hh hq ((hm (0, 0, k)).add (hm (1, 1, k))) (hm (2, 2, k))
      _ ≤ (lpNorm (fun x ↦ D2U x (0, 0, k)) (pQ3 q) μHs3 +
            lpNorm (fun x ↦ D2U x (1, 1, k)) (pQ3 q) μHs3) +
            lpNorm (fun x ↦ D2U x (2, 2, k)) (pQ3 q) μHs3 := by
          gcongr; exact lpNorm_add_le_hh hq (hm (0, 0, k)) (hm (1, 1, k))
      _ ≤ 3 * lpNorm D2U (pQ3 q) μHs3 := by linarith [hc (0, 0, k), hc (1, 1, k), hc (2, 2, k)]

/-! ### Coupled Stokes Corrector Definitions -/

/-- Coupled Stokes velocity corrector
$W^{(2)}_j = \sum_{m=0}^2 \mathrm{blOp3}(d_m c_j A M(x) e^{-yA})(f_m)$. -/
def blCoupled {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} (hDU : MemLp DU (pQ3 q) μHs3) : Euclid3 → Vec3C :=
  fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    ∑ m : Fin 3, blOp3 hq (hmCplBase hlam j m) (blCplData_memLp hDU m) x

/-- Weak gradient $DW^{(2)}$ of `blCoupled`. -/
def blCoupledGrad {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} (hDU : MemLp DU (pQ3 q) μHs3) : Euclid3 → Mat3C :=
  fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
    match jk.2 with
    | ⟨0, _⟩ => ∑ m : Fin 3, blOp3 hq (hmCplTang hlam jk.1 m 0) (blCplData_memLp hDU m) x
    | ⟨1, _⟩ => ∑ m : Fin 3, blOp3 hq (hmCplTang hlam jk.1 m 1) (blCplData_memLp hDU m) x
    | ⟨2, _⟩ => ∑ m : Fin 3, blOp3 hq (hmCplNorm hlam jk.1 m) (blCplData_memLp hDU m) x

/-- Coupled Stokes pressure gradient $DQ^{(2)}$. -/
def blCoupledPresGrad {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3) : Euclid3 → Vec3C :=
  fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    ∑ m : Fin 3,
      (blOp3 hq (hmPresSqrt hlam j m) ((blCplData_memLp hDU m).const_mul (blSqrt lam)) x -
        blOp3 hq (hmPresTang hlam j m 0) (blCplDataGrad_coord_memLp hD2U m 0) x -
        blOp3 hq (hmPresTang hlam j m 1) (blCplDataGrad_coord_memLp hD2U m 1) x)

private def blCoupledHessTang {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {D2U : Euclid3 → Hess3C} (hD2U : MemLp D2U (pQ3 q) μHs3)
    (j : Fin 3) (k l : Fin 2) : Euclid3 → ℂ :=
  fun x ↦ ∑ m : Fin 3,
    blOp3 hq (hmCplTang hlam j m k) (blCplDataGrad_coord_memLp hD2U m l.castSucc) x

private def blCoupledHessMixed {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {D2U : Euclid3 → Hess3C} (hD2U : MemLp D2U (pQ3 q) μHs3)
    (j : Fin 3) (k : Fin 2) : Euclid3 → ℂ :=
  fun x ↦ ∑ m : Fin 3,
    blOp3 hq (hmCplNorm hlam j m) (blCplDataGrad_coord_memLp hD2U m k.castSucc) x

/-- Weak Hessian $D^2 W^{(2)}$ of `blCoupled`. -/
def blCoupledHess {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3) : Euclid3 → Hess3C :=
  fun x ↦ WithLp.toLp 2 fun jkl : Fin 3 × Fin 3 × Fin 3 ↦
    match jkl.2.1, jkl.2.2 with
    | ⟨0, _⟩, ⟨0, _⟩ => blCoupledHessTang hq hlam hD2U jkl.1 0 0 x
    | ⟨0, _⟩, ⟨1, _⟩ => blCoupledHessTang hq hlam hD2U jkl.1 0 1 x
    | ⟨1, _⟩, ⟨0, _⟩ => blCoupledHessTang hq hlam hD2U jkl.1 1 0 x
    | ⟨1, _⟩, ⟨1, _⟩ => blCoupledHessTang hq hlam hD2U jkl.1 1 1 x
    | ⟨2, _⟩, ⟨0, _⟩ => blCoupledHessMixed hq hlam hD2U jkl.1 0 x
    | ⟨2, _⟩, ⟨1, _⟩ => blCoupledHessMixed hq hlam hD2U jkl.1 1 x
    | ⟨0, _⟩, ⟨2, _⟩ => blCoupledHessMixed hq hlam hD2U jkl.1 0 x
    | ⟨1, _⟩, ⟨2, _⟩ => blCoupledHessMixed hq hlam hD2U jkl.1 1 x
    | ⟨2, _⟩, ⟨2, _⟩ =>
      lam * blCoupled hq hlam hDU x jkl.1 + blCoupledPresGrad hq hlam hDU hD2U x jkl.1 -
        blCoupledHessTang hq hlam hD2U jkl.1 0 0 x -
        blCoupledHessTang hq hlam hD2U jkl.1 1 1 x

/-! ### `MemLp` and Pointwise Stokes Resolvent PDE -/

lemma blCoupled_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} (hDU : MemLp DU (pQ3 q) μHs3) :
    MemLp (blCoupled hq hlam hDU) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun j ↦ memLp_finsetSum Finset.univ fun m _ ↦
    blOp3_memLp hq (hmCplBase hlam j m) (blCplData_memLp hDU m)

lemma blCoupledGrad_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} (hDU : MemLp DU (pQ3 q) μHs3) :
    MemLp (blCoupledGrad hq hlam hDU) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun ⟨j, k⟩ ↦ by
    fin_cases k
    · exact memLp_finsetSum Finset.univ fun m _ ↦
        blOp3_memLp hq (hmCplTang hlam j m 0) (blCplData_memLp hDU m)
    · exact memLp_finsetSum Finset.univ fun m _ ↦
        blOp3_memLp hq (hmCplTang hlam j m 1) (blCplData_memLp hDU m)
    · exact memLp_finsetSum Finset.univ fun m _ ↦
        blOp3_memLp hq (hmCplNorm hlam j m) (blCplData_memLp hDU m)

lemma blCoupledPresGrad_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3) :
    MemLp (blCoupledPresGrad hq hlam hDU hD2U) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun j ↦ memLp_finsetSum Finset.univ fun m _ ↦
    ((blOp3_memLp hq (hmPresSqrt hlam j m) _).sub
      (blOp3_memLp hq (hmPresTang hlam j m 0) _)).sub
      (blOp3_memLp hq (hmPresTang hlam j m 1) _)

lemma blCoupledHess_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3) :
    MemLp (blCoupledHess hq hlam hDU hD2U) (pQ3 q) μHs3 := by
  have ht (j : Fin 3) (k l : Fin 2) :
      MemLp (blCoupledHessTang hq hlam hD2U j k l) (pQ3 q) μHs3 :=
    memLp_finsetSum Finset.univ fun m _ ↦ blOp3_memLp hq (hmCplTang hlam j m k) _
  have hm (j : Fin 3) (k : Fin 2) :
      MemLp (blCoupledHessMixed hq hlam hD2U j k) (pQ3 q) μHs3 :=
    memLp_finsetSum Finset.univ fun m _ ↦ blOp3_memLp hq (hmCplNorm hlam j m) _
  refine memLp_toLp_hh fun ⟨j, k, l⟩ ↦ ?_
  fin_cases k <;> fin_cases l
  · exact ht j 0 0
  · exact ht j 0 1
  · exact hm j 0
  · exact ht j 1 0
  · exact ht j 1 1
  · exact hm j 1
  · exact hm j 0
  · exact hm j 1
  · exact ((((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp'
        (blCoupled_memLp hq hlam hDU)).const_mul lam).add
      ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp'
        (blCoupledPresGrad_memLp hq hlam hDU hD2U))).sub (ht j 0 0) |>.sub (ht j 1 1)

/-- Pointwise Stokes resolvent equation $\lambda W^{(2)} - \Delta W^{(2)} + DQ^{(2)} = 0$. -/
lemma blCoupled_pde {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3) (x : Euclid3) :
    lam • blCoupled hq hlam hDU x - laplacianOfHess (blCoupledHess hq hlam hDU hD2U x) +
      blCoupledPresGrad hq hlam hDU hD2U x = 0 := by
  ext j
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  rw [laplacianOfHess_apply, Fin.sum_univ_three]
  change lam * blCoupled hq hlam hDU x j -
    (blCoupledHessTang hq hlam hD2U j 0 0 x + blCoupledHessTang hq hlam hD2U j 1 1 x +
      (lam * blCoupled hq hlam hDU x j + blCoupledPresGrad hq hlam hDU hD2U x j -
        blCoupledHessTang hq hlam hD2U j 0 0 x - blCoupledHessTang hq hlam hD2U j 1 1 x)) +
    blCoupledPresGrad hq hlam hDU hD2U x j = 0
  ring

/-! ### Key $\lambda W^{(2)}$ Decomposition and Weak Derivatives -/

private lemma lam_mul_blOp3_cplBase_ae {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    (j m : Fin 3) {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
    (hf : MemLp f (pQ3 q) μHs3) (hDf : MemLp Df (pQ3 q) μHs3)
    (hweak : HasWeakGradScalarOn halfSpace3 f Df) :
    (fun x ↦ lam * blOp3 hq (hmCplBase hlam j m) hf x) =ᵐ[μHs3]
      fun x ↦
        blOp3 hq (hmDiffSqrt hlam j m) (hf.const_mul (blSqrt lam)) x -
        blOp3 hq (hmDiffTang hlam j m 0) ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDf) x -
        blOp3 hq (hmDiffTang hlam j m 1) ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDf) x := by
  have hm_sq : (fun x ↦ blOp3 hq (hmDiffSqrt hlam j m) (hf.const_mul (blSqrt lam)) x) =ᵐ[μHs3]
      blOp3 hq ((hmDiffSqrt hlam j m).smul (blSqrt lam)) hf :=
    (blOp3_smul_fun hq (blSqrt lam) (hmDiffSqrt hlam j m) hf).trans
      (blOp3_smul_sym hq (blSqrt lam) (hmDiffSqrt hlam j m) hf).symm
  let hmProd (r : Fin 2) :=
    (((((hmASqMExpA hlam).mul_left_mihlin (mihlinBlSqrtDivB hlam)).smul
      (blSqrt lam)).mul_left_mihlin
      ((mihlinBlTauDivA r).mul (mihlinBlTauDivA r))).mul_left_mihlin
      (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)
  have htang (r : Fin 2) :
      blOp3 hq (hmDiffTang hlam j m r)
          ((EuclideanSpace.proj (𝕜 := ℂ) r.castSucc).comp_memLp' hDf) =ᵐ[μHs3]
        blOp3 hq (hmProd r) hf := by
    refine blOp3_tang_ibp hq (hmDiffTang hlam j m r) (hmProd r) r (fun x _ y _ ξ' hξ' ↦ ?_)
      hf hDf hweak
    have hA0 := blA_ne_zero hξ'
    have hB0 := blB_ne_zero hlam ξ'
    have hsq := blSqrt_sq hlam
    have hBsq := blB_sq hlam ξ'
    have hbm := blB_sub_blA_mul_blM hlam x ξ'
    have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ') =
        Complex.exp (-(x : ℂ) * blA ξ') * Complex.exp (-(y : ℂ) * blA ξ') := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]
    have hdiff : blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ') * Complex.exp (-(y : ℂ) * blA ξ') -
        blA ξ' * (Complex.exp (-(x : ℂ) * blA ξ') * Complex.exp (-(y : ℂ) * blA ξ')) =
        blA ξ' * (blB lam ξ' - blA ξ') * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ') := by
      linear_combination blA ξ' * Complex.exp (-(y : ℂ) * blA ξ') * hbm.symm
    rw [hdiff]
    have h1 : (blA ξ' / blB lam ξ' + 1) * (blB lam ξ' - blA ξ') =
        blSqrt lam * (blSqrt lam / blB lam ξ') := by
      field_simp [hB0]; linear_combination hBsq - hsq
    have h2 : blTau r ξ' / blA ξ' * blA ξ' = blTau r ξ' := div_mul_cancel₀ _ hA0
    linear_combination
      -(blDir m ξ' * blCoef j ξ' * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ') *
        blTau r ξ' ^ 2) * h1 -
      (blDir m ξ' * blCoef j ξ' * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ') *
        (blA ξ' / blB lam ξ' + 1) * (blB lam ξ' - blA ξ') * blTau r ξ') * h2 +
      (blDir m ξ' * blCoef j ξ' * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ') *
        blSqrt lam * (blSqrt lam / blB lam ξ') *
        (blTau r ξ' / blA ξ' * blA ξ' + blTau r ξ')) * h2
  have h1 := (blOp3_smul_sym hq lam (hmCplBase hlam j m) hf).symm
  have hsub := blOp3_sub_sym hq (((hmDiffSqrt hlam j m).smul (blSqrt lam)).sub (hmProd 0))
    (hmProd 1) hf
  have hsub0 := blOp3_sub_sym hq ((hmDiffSqrt hlam j m).smul (blSqrt lam)) (hmProd 0) hf
  have hcongr : blOp3 hq ((hmCplBase hlam j m).smul lam) hf =ᵐ[μHs3]
      blOp3 hq ((((hmDiffSqrt hlam j m).smul (blSqrt lam)).sub (hmProd 0)).sub (hmProd 1)) hf := by
    refine blOp3_congr_sym hq _ _ (fun x _ y _ ξ' hξ' ↦ ?_) hf
    have hA0 := blA_ne_zero hξ'
    have hsq := blSqrt_sq hlam
    have hlamB : lam * (blB lam ξ')⁻¹ = blSqrt lam * (blSqrt lam / blB lam ξ') := by
      rw [div_eq_mul_inv]; linear_combination -((blB lam ξ')⁻¹) * hsq
    have htauA : ((blTau 0 ξ' / blA ξ') * (blTau 0 ξ' / blA ξ') +
        (blTau 1 ξ' / blA ξ') * (blTau 1 ξ' / blA ξ')) * blA ξ' ^ 2 = -(blA ξ' ^ 2) := by
      field_simp [hA0]; linear_combination blTau_sq_sum ξ'
    linear_combination
      (blDir m ξ' * blCoef j ξ' * (blA ξ' ^ 2 * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ') +
        (blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ') * Complex.exp (-(y : ℂ) * blA ξ') -
          blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ')))) * hlamB +
      (blDir m ξ' * blCoef j ξ' * (blSqrt lam * (blSqrt lam / blB lam ξ')) *
        blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ')) * htauA
  filter_upwards [h1, hcongr, hsub, hsub0, hm_sq, htang 0, htang 1] with
      x e1 ec es es0 em ht0 ht1
  rw [e1, ec, es, es0, em, ht0, ht1]

/-- `blCoupled` has weak gradient `blCoupledGrad` and weak Hessian `blCoupledHess`. -/
theorem blCoupled_hasWeakHess {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3)
    (hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U) :
    HasWeakSpatialHessVec halfSpace3
      (blCoupled hq hlam hDU) (blCoupledGrad hq hlam hDU) (blCoupledHess hq hlam hDU hD2U) := by
  have hf_m (m : Fin 3) := blCplData_memLp hDU m
  have hDf_m (m : Fin 3) := blCplDataGrad_memLp hD2U m
  have hDf_w (m : Fin 3) := blCplData_hasWeakGrad hhessU m
  have hgradW : HasWeakSpatialGradVec halfSpace3
      (blCoupled hq hlam hDU) (blCoupledGrad hq hlam hDU) := by
    intro j k
    have hterm (m : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k)
        (blOp3 hq (hmCplBase hlam j m) (hf_m m))
        (match k with
          | ⟨0, _⟩ => blOp3 hq (hmCplTang hlam j m 0) (hf_m m)
          | ⟨1, _⟩ => blOp3 hq (hmCplTang hlam j m 1) (hf_m m)
          | ⟨2, _⟩ => blOp3 hq (hmCplNorm hlam j m) (hf_m m)) := by
      fin_cases k
      · exact blOp3_hasWeakDeriv_tang hq 0 (hmCplBase hlam j m) (hmCplTang hlam j m 0)
          (fun x _ y _ ξ' hξ' ↦ by
            have hA0 := blA_ne_zero hξ'
            rw [symAM_eq hlam x y ξ']; field_simp [hA0]) (hf_m m)
      · exact blOp3_hasWeakDeriv_tang hq 1 (hmCplBase hlam j m) (hmCplTang hlam j m 1)
          (fun x _ y _ ξ' hξ' ↦ by
            have hA0 := blA_ne_zero hξ'
            rw [symAM_eq hlam x y ξ']; field_simp [hA0]) (hf_m m)
      · refine blOp3_hasWeakDeriv_norm hq (hmCplBase hlam j m) (hmCplNorm hlam j m)
          (fun y _ ξ' _ x _ ↦ ?_) (hf_m m)
        have hdM := hasDerivAt_blM hlam ξ' x
        have hconst := (hdM.const_mul (blDir m ξ' * blCoef j ξ' * blA ξ' *
          Complex.exp (-(y : ℂ) * blA ξ')))
        refine (hconst.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
        · dsimp only; rw [symAM_eq hlam t y ξ']; ring
        · ring
    have hsum := ((hterm 0).add (hterm 1)).add (hterm 2)
    refine hsum.congr_ae
      (Eventually.of_forall fun x ↦ by simp [blCoupled, Fin.sum_univ_three, add_assoc])
      (Eventually.of_forall fun x ↦ ?_)
    fin_cases k <;> simp [blCoupledGrad, Fin.sum_univ_three, add_assoc]
  have h2nd : ∀ j k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
      (fun x ↦ blCoupledGrad hq hlam hDU x (j, k))
      (fun x ↦ blCoupledHess hq hlam hDU hD2U x (j, k, l)) := by
    intro j k l
    have htang_l (k' : Fin 2) (l' : Fin 2) :
        HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l'.castSucc)
          (fun x ↦ blCoupledGrad hq hlam hDU x (j, k'.castSucc))
          (blCoupledHessTang hq hlam hD2U j k' l') := by
      have ht (m : Fin 3) := blOp3_hasWeakDeriv_tang_of_mem_w1q hq (hmCplTang hlam j m k') l'
        (hf_m m) (hDf_m m) (hDf_w m)
      refine (((ht 0).add (ht 1)).add (ht 2)).congr_ae
        (Eventually.of_forall fun x ↦ by
          fin_cases k' <;> simp [blCoupledGrad, Fin.sum_univ_three, add_assoc])
        (Eventually.of_forall fun x ↦ by
          simp [blCoupledHessTang, Fin.sum_univ_three, add_assoc])
    have hnorm_tang (l' : Fin 2) :
        HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l'.castSucc)
          (fun x ↦ blCoupledGrad hq hlam hDU x (j, 2))
          (blCoupledHessMixed hq hlam hD2U j l') := by
      have ht (m : Fin 3) := blOp3_hasWeakDeriv_tang_of_mem_w1q hq (hmCplNorm hlam j m) l'
        (hf_m m) (hDf_m m) (hDf_w m)
      refine (((ht 0).add (ht 1)).add (ht 2)).congr_ae
        (Eventually.of_forall fun x ↦ by
          simp [blCoupledGrad, Fin.sum_univ_three, add_assoc])
        (Eventually.of_forall fun x ↦ by
          simp [blCoupledHessMixed, Fin.sum_univ_three, add_assoc])
    have htang_norm (k' : Fin 2) :
        HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
          (fun x ↦ blCoupledGrad hq hlam hDU x (j, k'.castSucc))
          (blCoupledHessMixed hq hlam hD2U j k') := by
      have ht (m : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
          (blOp3 hq (hmCplTang hlam j m k') (hf_m m))
          (blOp3 hq (hmCplNorm hlam j m) (blCplDataGrad_coord_memLp hD2U m k'.castSucc)) := by
        fin_cases k'
        · have hd := blOp3_hasWeakDeriv_norm_split hq (hmCplTang hlam j m 0)
            isHardyMihlinSymbol_zero (hmCplNorm hlam j m) isHardyMihlinSymbol_zero
            (fun y _ ξ' hξ' x _ ↦ by
              have hA0 := blA_ne_zero hξ'
              have hdM := (hasDerivAt_blM hlam ξ' x).const_mul
                (blDir m ξ' * blCoef j ξ' * (blTau 0 ξ' / blA ξ') * blA ξ' ^ 2 *
                  Complex.exp (-(y : ℂ) * blA ξ'))
              refine (hdM.congr_of_eventuallyEq
                (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
              field_simp [hA0]; ring) (hf_m m) (hDf_m m) (hDf_w m)
          refine hd.congr_ae EventuallyEq.rfl ?_
          have hpr := blOp3_congr_fun hq (hmCplNorm hlam j m)
            ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' (hDf_m m))
            (blCplDataGrad_coord_memLp hD2U m 0) (Eventually.of_forall fun _ ↦ rfl)
          filter_upwards [blOp3_zero_sym hq (hf_m m),
            blOp3_zero_sym hq ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' (hDf_m m)), hpr]
            with x e0 e1 ep
          simp only [Pi.zero_apply] at e0 e1
          rw [e0, e1, ep]; ring
        · have hd := blOp3_hasWeakDeriv_norm_split hq (hmCplTang hlam j m 1)
            isHardyMihlinSymbol_zero isHardyMihlinSymbol_zero (hmCplNorm hlam j m)
            (fun y _ ξ' hξ' x _ ↦ by
              have hA0 := blA_ne_zero hξ'
              have hdM := (hasDerivAt_blM hlam ξ' x).const_mul
                (blDir m ξ' * blCoef j ξ' * (blTau 1 ξ' / blA ξ') * blA ξ' ^ 2 *
                  Complex.exp (-(y : ℂ) * blA ξ'))
              refine (hdM.congr_of_eventuallyEq
                (Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
              field_simp [hA0]; ring) (hf_m m) (hDf_m m) (hDf_w m)
          refine hd.congr_ae EventuallyEq.rfl ?_
          have hpr := blOp3_congr_fun hq (hmCplNorm hlam j m)
            ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' (hDf_m m))
            (blCplDataGrad_coord_memLp hD2U m 1) (Eventually.of_forall fun _ ↦ rfl)
          filter_upwards [blOp3_zero_sym hq (hf_m m),
            blOp3_zero_sym hq ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' (hDf_m m)), hpr]
            with x e0 e1 ep
          simp only [Pi.zero_apply] at e0 e1
          rw [e0, e1, ep]; ring
      refine (((ht 0).add (ht 1)).add (ht 2)).congr_ae
        (Eventually.of_forall fun x ↦ by
          fin_cases k' <;> simp [blCoupledGrad, Fin.sum_univ_three, add_assoc])
        (Eventually.of_forall fun x ↦ by
          simp [blCoupledHessMixed, Fin.sum_univ_three, add_assoc])
    have hnorm2 : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
        (fun x ↦ blCoupledGrad hq hlam hDU x (j, 2))
        (fun x ↦ lam * blCoupled hq hlam hDU x j + blCoupledPresGrad hq hlam hDU hD2U x j -
          blCoupledHessTang hq hlam hD2U j 0 0 x - blCoupledHessTang hq hlam hD2U j 1 1 x) := by
      have ht (m : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2)
          (blOp3 hq (hmCplNorm hlam j m) (hf_m m))
          (fun x ↦ lam * blOp3 hq (hmCplBase hlam j m) (hf_m m) x +
            (blOp3 hq (hmPresSqrt hlam j m) ((hf_m m).const_mul (blSqrt lam)) x -
              blOp3 hq (hmPresTang hlam j m 0) (blCplDataGrad_coord_memLp hD2U m 0) x -
              blOp3 hq (hmPresTang hlam j m 1) (blCplDataGrad_coord_memLp hD2U m 1) x) -
            blOp3 hq (hmCplTang hlam j m 0) (blCplDataGrad_coord_memLp hD2U m 0) x -
            blOp3 hq (hmCplTang hlam j m 1) (blCplDataGrad_coord_memLp hD2U m 1) x) := by
        let hm0 := ((((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlSqrtDivB hlam)).mul_left_mihlin
          (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)).smul (blSqrt lam)
        let hmR (r : Fin 2) := ((((((hmAExpBExpA hlam).mul_left_mihlin
          (mihlinBlTauDivA r)).mul_left_mihlin (mihlinBlBA hlam)).mul_left_mihlin
          (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)).add (hmCplTang hlam j m r)).neg
        have hd := blOp3_hasWeakDeriv_norm_split hq (hmCplNorm hlam j m) hm0 (hmR 0) (hmR 1)
          (fun y _ ξ' hξ' x _ ↦ by
            have hA0 := blA_ne_zero hξ'
            have hB0 := blB_ne_zero hlam ξ'
            have hsq := blSqrt_sq hlam
            have htau_div : blTau 0 ξ' * (blTau 0 ξ' / blA ξ') +
                blTau 1 ξ' * (blTau 1 ξ' / blA ξ') = -blA ξ' := by
              field_simp [hA0]; linear_combination blTau_sq_sum ξ'
            have hBA_div : blSqrt lam * (blSqrt lam / blB lam ξ') +
                blA ξ' * (blA ξ' / blB lam ξ' + 1) = blA ξ' + blB lam ξ' := by
              field_simp [hB0]; linear_combination hsq - blB_sq hlam ξ'
            have hd1 := (hasDerivAt_blM hlam ξ' x).const_mul (blA ξ' ^ 2)
            have hd2 := (hasDerivAt_exp_neg_mul_const (blB lam ξ') x).const_mul (blA ξ')
            have hd12 := ((hd1.add hd2).neg.mul_const (Complex.exp (-(y : ℂ) * blA ξ'))).const_mul
              (blDir m ξ' * blCoef j ξ')
            refine (hd12.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
              simp only [Pi.neg_apply, Pi.add_apply]; ring)).congr_deriv ?_
            linear_combination
              (blDir m ξ' * blCoef j ξ' * Complex.exp (-(y : ℂ) * blA ξ') *
                (blA ξ' ^ 2 * blM x lam ξ' +
                  (blA ξ' / blB lam ξ' + 1) * blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ'))) *
                htau_div -
              (blDir m ξ' * blCoef j ξ' * Complex.exp (-(y : ℂ) * blA ξ') *
                blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ')) * hBA_div)
          (hf_m m) (hDf_m m) (hDf_w m)
        refine hd.congr_ae EventuallyEq.rfl ?_
        have hlam_m := lam_mul_blOp3_cplBase_ae hq hlam j m (hf_m m) (hDf_m m) (hDf_w m)
        have h0_a := blOp3_smul_sym hq (blSqrt lam)
          ((((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlSqrtDivB hlam)).mul_left_mihlin
            (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)) (hf_m m)
        have h0_b := (blOp3_smul_fun hq (blSqrt lam)
          ((((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlSqrtDivB hlam)).mul_left_mihlin
            (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)) (hf_m m)).symm
        have h0_sum : blOp3 hq
            ((((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlSqrtDivB hlam)).mul_left_mihlin
              (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
            ((hf_m m).const_mul (blSqrt lam)) =ᵐ[μHs3]
            fun x ↦ blOp3 hq (hmDiffSqrt hlam j m) ((hf_m m).const_mul (blSqrt lam)) x +
              blOp3 hq (hmPresSqrt hlam j m) ((hf_m m).const_mul (blSqrt lam)) x := by
          have ha := blOp3_add_sym hq (hmDiffSqrt hlam j m) (hmPresSqrt hlam j m)
            ((hf_m m).const_mul (blSqrt lam))
          have hc := blOp3_congr_sym hq
            ((((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlSqrtDivB hlam)).mul_left_mihlin
              (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
            ((hmDiffSqrt hlam j m).add (hmPresSqrt hlam j m))
            (fun _ _ _ _ _ _ ↦ by ring) ((hf_m m).const_mul (blSqrt lam))
          exact hc.trans ha
        have hr_sum (r : Fin 2) :
            blOp3 hq (hmR r) (blCplDataGrad_coord_memLp hD2U m r.castSucc) =ᵐ[μHs3]
            fun x ↦ -(blOp3 hq (hmDiffTang hlam j m r)
                (blCplDataGrad_coord_memLp hD2U m r.castSucc) x +
              blOp3 hq (hmPresTang hlam j m r) (blCplDataGrad_coord_memLp hD2U m r.castSucc) x +
              blOp3 hq (hmCplTang hlam j m r) (blCplDataGrad_coord_memLp hD2U m r.castSucc) x) := by
          have hn := blOp3_neg_sym hq
            ((((((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA r)).mul_left_mihlin
              (mihlinBlBA hlam)).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
              (mihlinBlDir m)).add (hmCplTang hlam j m r))
            (blCplDataGrad_coord_memLp hD2U m r.castSucc)
          have ha1 := blOp3_add_sym hq
            (((((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA r)).mul_left_mihlin
              (mihlinBlBA hlam)).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
            (hmCplTang hlam j m r) (blCplDataGrad_coord_memLp hD2U m r.castSucc)
          have ha2 := blOp3_add_sym hq (hmDiffTang hlam j m r) (hmPresTang hlam j m r)
            (blCplDataGrad_coord_memLp hD2U m r.castSucc)
          have hc := blOp3_congr_sym hq
            (((((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA r)).mul_left_mihlin
              (mihlinBlBA hlam)).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
            ((hmDiffTang hlam j m r).add (hmPresTang hlam j m r))
            (fun _ _ _ _ _ _ ↦ by ring) (blCplDataGrad_coord_memLp hD2U m r.castSucc)
          filter_upwards [hn, ha1, hc, ha2] with x e1 e2 e3 e4
          rw [e1, e2, e3, e4]
        have hpr0 := blOp3_congr_fun hq (hmR 0)
          ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' (hDf_m m))
          (blCplDataGrad_coord_memLp hD2U m 0) (Eventually.of_forall fun _ ↦ rfl)
        have hpr1 := blOp3_congr_fun hq (hmR 1)
          ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' (hDf_m m))
          (blCplDataGrad_coord_memLp hD2U m 1) (Eventually.of_forall fun _ ↦ rfl)
        have hpd0 := blOp3_congr_fun hq (hmDiffTang hlam j m 0)
          ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' (hDf_m m))
          (blCplDataGrad_coord_memLp hD2U m 0) (Eventually.of_forall fun _ ↦ rfl)
        have hpd1 := blOp3_congr_fun hq (hmDiffTang hlam j m 1)
          ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' (hDf_m m))
          (blCplDataGrad_coord_memLp hD2U m 1) (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [hlam_m, h0_a, h0_b, h0_sum, hr_sum 0, hr_sum 1,
            hpr0, hpr1, hpd0, hpd1] with x el ea eb es er0 er1 ep0 ep1 ed0 ed1
        rw [el, ea, eb, es, ep0, ep1, er0, er1, ed0, ed1]; ring
      refine (((ht 0).add (ht 1)).add (ht 2)).congr_ae
        (Eventually.of_forall fun x ↦ by simp [blCoupledGrad, Fin.sum_univ_three, add_assoc])
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.add_apply, blCoupled, blCoupledPresGrad, blCoupledHessTang,
            WithLp.ofLp_toLp, Fin.sum_univ_three]; ring)
    fin_cases k <;> fin_cases l
    · exact htang_l 0 0
    · exact htang_l 0 1
    · exact htang_norm 0
    · exact htang_l 1 0
    · exact htang_l 1 1
    · exact htang_norm 1
    · exact hnorm_tang 0
    · exact hnorm_tang 1
    · exact hnorm2
  exact ⟨hgradW, fun j k l ↦
    ⟨hasComplexMultiIndexWeakDeriv_add_unit (hgradW j k) (h2nd j k l), h2nd j k l⟩⟩

/-! ### Divergence of `blCoupled` and Curl-Free Property of `blCoupledPresGrad` -/

/-- Exact divergence identity for `blCoupled`:
$\mathrm{div}\,W^{(2)} = \sum_{m=0}^2 \mathrm{blOp3}(d_m A e^{-xB} e^{-yA})(f_m)$ a.e. -/
theorem blCoupled_div_ae {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} (hDU : MemLp DU (pQ3 q) μHs3) :
    (fun x ↦ divOfGrad (blCoupledGrad hq hlam hDU x)) =ᵐ[μHs3]
      fun x ↦ ∑ m : Fin 3, blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir m))
        (blCplData_memLp hDU m) x := by
  have hterm (m : Fin 3) :
      (fun x ↦ blOp3 hq (hmCplTang hlam 0 m 0) (blCplData_memLp hDU m) x +
        blOp3 hq (hmCplTang hlam 1 m 1) (blCplData_memLp hDU m) x +
        blOp3 hq (hmCplNorm hlam 2 m) (blCplData_memLp hDU m) x) =ᵐ[μHs3]
      blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir m)) (blCplData_memLp hDU m) := by
    have h12 := blOp3_add_sym hq (hmCplTang hlam 0 m 0) (hmCplTang hlam 1 m 1)
      (blCplData_memLp hDU m)
    have h123 := blOp3_add_sym hq ((hmCplTang hlam 0 m 0).add (hmCplTang hlam 1 m 1))
      (hmCplNorm hlam 2 m) (blCplData_memLp hDU m)
    have hcongr := blOp3_congr_sym hq
      (((hmCplTang hlam 0 m 0).add (hmCplTang hlam 1 m 1)).add (hmCplNorm hlam 2 m))
      ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir m))
      (fun x _ y _ ξ' hξ' ↦ by
        have hc := blCoef_sq_sum hξ'
        rw [blCoef_zero, blCoef_one, blCoef_two] at hc ⊢
        linear_combination (blDir m ξ' * (blA ξ' ^ 2 * blM x lam ξ' *
          Complex.exp (-(y : ℂ) * blA ξ'))) * hc)
      (blCplData_memLp hDU m)
    filter_upwards [h12, h123, hcongr] with x e1 e2 e3
    rw [← e1, ← e2, e3]
  filter_upwards [hterm 0, hterm 1, hterm 2] with x e0 e1 e2
  rw [divOfGrad_def]
  dsimp only [blCoupledGrad]
  simp only [Fin.sum_univ_three] at e0 e1 e2 ⊢
  linear_combination e0 + e1 + e2

/-- `blCoupledPresGrad` is distributionally curl-free on `halfSpace3`. -/
theorem blCoupledPresGrad_curlFree {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3) :
    IsCurlFreeOn halfSpace3 (blCoupledPresGrad hq hlam hDU hD2U) := by
  have hcf_of_mihlin : ∀ {b : Euc2 → ℂ} {Cb : ℝ≥0} (hb : IsOrder2MihlinEuclid2 b Cb)
      {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      IsCurlFreeOn halfSpace3 (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        blOp3 hq ((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef j)) hf x) := by
    intro b Cb hb f hf
    refine blOp3_curlFree_of_symbols hq
      (fun j ↦ (hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef j))
      (fun _ _ _ _ ξ' _ ↦ by simp only [blCoef_zero, blCoef_one]; ring)
      (fun k y _ ξ' hξ' x _ ↦ by
        have hA0 := blA_ne_zero hξ'
        have hd := ((hasDerivAt_exp_neg_mul_const (blA ξ') x).mul_const
          (Complex.exp (-(y : ℂ) * blA ξ'))).const_mul (blCoef k.castSucc ξ' * b ξ' * blA ξ')
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
        · have hexp : Complex.exp (-((t + y : ℝ) : ℂ) * blA ξ') =
              Complex.exp (-(t : ℂ) * blA ξ') * Complex.exp (-(y : ℂ) * blA ξ') := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
        · have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ') =
              Complex.exp (-(x : ℂ) * blA ξ') * Complex.exp (-(y : ℂ) * blA ξ') := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp]
          fin_cases k
          · rw [show (⟨0, by decide⟩ : Fin 2).castSucc = 0 from rfl, blCoef_zero, blCoef_two]
            field_simp [hA0]
            change -(blTau 0 ξ' * b ξ') = -(b ξ' * blTau 0 ξ'); ring
          · rw [show (⟨1, by decide⟩ : Fin 2).castSucc = 1 from rfl, blCoef_one, blCoef_two]
            field_simp [hA0]
            change -(blTau 1 ξ' * b ξ') = -(b ξ' * blTau 1 ξ'); ring) hf
  have hcf_swap : ∀ {b : Euc2 → ℂ} {Cb : ℝ≥0} (hb : IsOrder2MihlinEuclid2 b Cb)
      (m : Fin 3) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      IsCurlFreeOn halfSpace3 (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        blOp3 hq (((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
          (mihlinBlDir m)) hf x) := by
    intro b Cb hb m f hf
    have hcf := hcf_of_mihlin ((mihlinBlDir m).mul hb) hf
    have hae : ∀ j : Fin 3,
        blOp3 hq (((hmAExpA.mul_left_mihlin hb).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin
          (mihlinBlDir m)) hf =ᵐ[μHs3]
        blOp3 hq ((hmAExpA.mul_left_mihlin ((mihlinBlDir m).mul hb)).mul_left_mihlin
          (mihlinBlCoef j)) hf := fun j ↦
      blOp3_congr_sym hq _ _ (fun _ _ _ _ _ _ ↦ by ring) hf
    rw [isCurlFreeOn_iff] at hcf ⊢
    intro k l φ hφ
    have h1 : ∫ x in halfSpace3,
        (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (((hmAExpA.mul_left_mihlin hb).mul_left_mihlin
          (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)) hf x) k *
          (partialDerivReal l φ x : ℂ) =
        ∫ x in halfSpace3,
          (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq ((hmAExpA.mul_left_mihlin
            ((mihlinBlDir m).mul hb)).mul_left_mihlin (mihlinBlCoef j)) hf x) k *
            (partialDerivReal l φ x : ℂ) :=
      integral_congr_ae ((hae k).mono fun x hx ↦ by dsimp only; rw [hx])
    have h2 : ∫ x in halfSpace3,
        (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (((hmAExpA.mul_left_mihlin hb).mul_left_mihlin
          (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)) hf x) l *
          (partialDerivReal k φ x : ℂ) =
        ∫ x in halfSpace3,
          (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq ((hmAExpA.mul_left_mihlin
            ((mihlinBlDir m).mul hb)).mul_left_mihlin (mihlinBlCoef j)) hf x) l *
            (partialDerivReal k φ x : ℂ) :=
      integral_congr_ae ((hae l).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h1, h2]; exact hcf k l φ hφ
  have hcf_add : ∀ {p₁ p₂ : Euclid3 → Vec3C},
      IsCurlFreeOn halfSpace3 p₁ → IsCurlFreeOn halfSpace3 p₂ →
      (∀ k, MemLp (fun x ↦ p₁ x k) (pQ3 q) μHs3) →
      (∀ k, MemLp (fun x ↦ p₂ x k) (pQ3 q) μHs3) →
      IsCurlFreeOn halfSpace3 (fun x ↦ p₁ x + p₂ x) := by
    intro p₁ p₂ h1 h2 hm1 hm2
    rw [isCurlFreeOn_iff] at h1 h2 ⊢
    intro k l φ hφ
    have hφl : IsSmoothCompactSupportedOn Set.univ (partialDerivReal l φ) :=
      ⟨(hφ.partialDerivReal l).1, (hφ.partialDerivReal l).2.1, subset_univ _⟩
    have hφk : IsSmoothCompactSupportedOn Set.univ (partialDerivReal k φ) :=
      ⟨(hφ.partialDerivReal k).1, (hφ.partialDerivReal k).2.1, subset_univ _⟩
    have hrew (a : Fin 3) (ψ : Euclid3 → ℝ) :
        (fun x ↦ (p₁ x + p₂ x) a * (ψ x : ℂ)) =
          fun x ↦ p₁ x a * (ψ x : ℂ) + p₂ x a * (ψ x : ℂ) :=
      funext fun x ↦ by simp only [PiLp.add_apply]; ring
    rw [hrew k _, integral_add (integrableOn_mul_cc_hs_hh hq (hm1 k) hφl)
        (integrableOn_mul_cc_hs_hh hq (hm2 k) hφl),
      hrew l _, integral_add (integrableOn_mul_cc_hs_hh hq (hm1 l) hφk)
        (integrableOn_mul_cc_hs_hh hq (hm2 l) hφk),
      h1 k l φ hφ, h2 k l φ hφ]
  have hcf_m (m : Fin 3) : IsCurlFreeOn halfSpace3 (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
      blOp3 hq (hmPresSqrt hlam j m) ((blCplData_memLp hDU m).const_mul (blSqrt lam)) x -
      blOp3 hq (hmPresTang hlam j m 0) (blCplDataGrad_coord_memLp hD2U m 0) x -
      blOp3 hq (hmPresTang hlam j m 1) (blCplDataGrad_coord_memLp hD2U m 1) x) := by
    have h0 := hcf_swap (mihlinBlSqrtDivB hlam) m ((blCplData_memLp hDU m).const_mul (blSqrt lam))
    have h1 : IsCurlFreeOn halfSpace3 (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        blOp3 hq (hmPresTang hlam j m 0) (blCplDataGrad_coord_memLp hD2U m 0) x) := by
      let sym0 (j : Fin 3) :=
        ((hmAExpA.mul_left_mihlin ((mihlinBlBA hlam).mul (mihlinBlTauDivA 0))).mul_left_mihlin
          (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)
      have hbase := hcf_swap ((mihlinBlBA hlam).mul (mihlinBlTauDivA 0)) m
        (blCplDataGrad_coord_memLp hD2U m 0)
      have hae (j : Fin 3) := blOp3_congr_sym hq (hmPresTang hlam j m 0) (sym0 j)
        (fun _ _ _ _ _ _ ↦ by ring) (blCplDataGrad_coord_memLp hD2U m 0)
      rw [isCurlFreeOn_iff] at hbase ⊢
      intro k l φ hφ
      have e1 : ∫ x in halfSpace3,
          (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (hmPresTang hlam j m 0)
            (blCplDataGrad_coord_memLp hD2U m 0) x) k * (partialDerivReal l φ x : ℂ) =
          ∫ x in halfSpace3,
            (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (sym0 j)
              (blCplDataGrad_coord_memLp hD2U m 0) x) k * (partialDerivReal l φ x : ℂ) :=
        integral_congr_ae ((hae k).mono fun x hx ↦ by dsimp only; rw [hx])
      have e2 : ∫ x in halfSpace3,
          (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (hmPresTang hlam j m 0)
            (blCplDataGrad_coord_memLp hD2U m 0) x) l * (partialDerivReal k φ x : ℂ) =
          ∫ x in halfSpace3,
            (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (sym0 j)
              (blCplDataGrad_coord_memLp hD2U m 0) x) l * (partialDerivReal k φ x : ℂ) :=
        integral_congr_ae ((hae l).mono fun x hx ↦ by dsimp only; rw [hx])
      exact (e1.trans (hbase k l φ hφ)).trans e2.symm
    have h2 : IsCurlFreeOn halfSpace3 (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        blOp3 hq (hmPresTang hlam j m 1) (blCplDataGrad_coord_memLp hD2U m 1) x) := by
      let sym1 (j : Fin 3) :=
        ((hmAExpA.mul_left_mihlin ((mihlinBlBA hlam).mul (mihlinBlTauDivA 1))).mul_left_mihlin
          (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m)
      have hbase := hcf_swap ((mihlinBlBA hlam).mul (mihlinBlTauDivA 1)) m
        (blCplDataGrad_coord_memLp hD2U m 1)
      have hae (j : Fin 3) := blOp3_congr_sym hq (hmPresTang hlam j m 1) (sym1 j)
        (fun _ _ _ _ _ _ ↦ by ring) (blCplDataGrad_coord_memLp hD2U m 1)
      rw [isCurlFreeOn_iff] at hbase ⊢
      intro k l φ hφ
      have e1 : ∫ x in halfSpace3,
          (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (hmPresTang hlam j m 1)
            (blCplDataGrad_coord_memLp hD2U m 1) x) k * (partialDerivReal l φ x : ℂ) =
          ∫ x in halfSpace3,
            (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (sym1 j)
              (blCplDataGrad_coord_memLp hD2U m 1) x) k * (partialDerivReal l φ x : ℂ) :=
        integral_congr_ae ((hae k).mono fun x hx ↦ by dsimp only; rw [hx])
      have e2 : ∫ x in halfSpace3,
          (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (hmPresTang hlam j m 1)
            (blCplDataGrad_coord_memLp hD2U m 1) x) l * (partialDerivReal k φ x : ℂ) =
          ∫ x in halfSpace3,
            (WithLp.toLp 2 fun j : Fin 3 ↦ blOp3 hq (sym1 j)
              (blCplDataGrad_coord_memLp hD2U m 1) x) l * (partialDerivReal k φ x : ℂ) :=
        integral_congr_ae ((hae l).mono fun x hx ↦ by dsimp only; rw [hx])
      exact (e1.trans (hbase k l φ hφ)).trans e2.symm
    have h01 := isCurlFreeOn_sub h0 h1
      (fun k l φ hφ ↦ integrableOn_mul_cc_hs_hh hq (blOp3_memLp hq (hmPresSqrt hlam k m) _)
        ⟨(hφ.partialDerivReal l).1, (hφ.partialDerivReal l).2.1, subset_univ _⟩)
      (fun k l φ hφ ↦ integrableOn_mul_cc_hs_hh hq (blOp3_memLp hq (hmPresTang hlam k m 0) _)
        ⟨(hφ.partialDerivReal l).1, (hφ.partialDerivReal l).2.1, subset_univ _⟩)
    have h012 := isCurlFreeOn_sub h01 h2
      (fun k l φ hφ ↦ integrableOn_mul_cc_hs_hh hq
        ((blOp3_memLp hq (hmPresSqrt hlam k m) _).sub
          (blOp3_memLp hq (hmPresTang hlam k m 0) _))
        ⟨(hφ.partialDerivReal l).1, (hφ.partialDerivReal l).2.1, subset_univ _⟩)
      (fun k l φ hφ ↦ integrableOn_mul_cc_hs_hh hq (blOp3_memLp hq (hmPresTang hlam k m 1) _)
        ⟨(hφ.partialDerivReal l).1, (hφ.partialDerivReal l).2.1, subset_univ _⟩)
    exact h012
  have hmem_m (m : Fin 3) (k : Fin 3) : MemLp (fun x ↦
      (WithLp.toLp 2 fun j : Fin 3 ↦
        blOp3 hq (hmPresSqrt hlam j m) ((blCplData_memLp hDU m).const_mul (blSqrt lam)) x -
        blOp3 hq (hmPresTang hlam j m 0) (blCplDataGrad_coord_memLp hD2U m 0) x -
        blOp3 hq (hmPresTang hlam j m 1) (blCplDataGrad_coord_memLp hD2U m 1) x) k) (pQ3 q) μHs3 :=
    ((blOp3_memLp hq (hmPresSqrt hlam k m) _).sub
      (blOp3_memLp hq (hmPresTang hlam k m 0) _)).sub
      (blOp3_memLp hq (hmPresTang hlam k m 1) _)
  have h01 := hcf_add (hcf_m 0) (hcf_m 1) (hmem_m 0) (hmem_m 1)
  have h012 := hcf_add h01 (hcf_m 2)
    (fun k ↦ (hmem_m 0 k).add (hmem_m 1 k)) (hmem_m 2)
  have heq : blCoupledPresGrad hq hlam hDU hD2U = fun x ↦
      (WithLp.toLp 2 fun j : Fin 3 ↦
        blOp3 hq (hmPresSqrt hlam j 0) ((blCplData_memLp hDU 0).const_mul (blSqrt lam)) x -
        blOp3 hq (hmPresTang hlam j 0 0) (blCplDataGrad_coord_memLp hD2U 0 0) x -
        blOp3 hq (hmPresTang hlam j 0 1) (blCplDataGrad_coord_memLp hD2U 0 1) x) +
      (WithLp.toLp 2 fun j : Fin 3 ↦
        blOp3 hq (hmPresSqrt hlam j 1) ((blCplData_memLp hDU 1).const_mul (blSqrt lam)) x -
        blOp3 hq (hmPresTang hlam j 1 0) (blCplDataGrad_coord_memLp hD2U 1 0) x -
        blOp3 hq (hmPresTang hlam j 1 1) (blCplDataGrad_coord_memLp hD2U 1 1) x) +
      (WithLp.toLp 2 fun j : Fin 3 ↦
        blOp3 hq (hmPresSqrt hlam j 2) ((blCplData_memLp hDU 2).const_mul (blSqrt lam)) x -
        blOp3 hq (hmPresTang hlam j 2 0) (blCplDataGrad_coord_memLp hD2U 2 0) x -
        blOp3 hq (hmPresTang hlam j 2 1) (blCplDataGrad_coord_memLp hD2U 2 1) x) :=
    funext fun x ↦ by ext j; simp [blCoupledPresGrad, Fin.sum_univ_three]; ring
  rw [heq]; exact h012

/-! ### $\lambda$-Uniform $L^q$ Estimate and $L^q$–$L^r$ Compatibility -/

private lemma lpNorm_fin3_sum_le {q : ℝ} (hq : 1 < q) {t : Fin 3 → Euclid3 → ℂ} {B : ℝ}
    (ht : ∀ m, MemLp (t m) (pQ3 q) μHs3) (hB : ∀ m, lpNorm (t m) (pQ3 q) μHs3 ≤ B) :
    lpNorm (fun x ↦ (t 0 x + t 1 x) + t 2 x) (pQ3 q) μHs3 ≤ 3 * B := by
  calc lpNorm (fun x ↦ (t 0 x + t 1 x) + t 2 x) (pQ3 q) μHs3
      ≤ lpNorm (fun x ↦ t 0 x + t 1 x) (pQ3 q) μHs3 + lpNorm (t 2) (pQ3 q) μHs3 :=
        lpNorm_add_le_hh hq ((ht 0).add (ht 1)) (ht 2)
    _ ≤ (lpNorm (t 0) (pQ3 q) μHs3 + lpNorm (t 1) (pQ3 q) μHs3) +
          lpNorm (t 2) (pQ3 q) μHs3 := by
        gcongr; exact lpNorm_add_le_hh hq (ht 0) (ht 1)
    _ ≤ 3 * B := by linarith only [hB 0, hB 1, hB 2]

private lemma lpNorm_sub2_le {q : ℝ} (hq : 1 < q) {a b c : Euclid3 → ℂ} {A B C : ℝ}
    (ha : MemLp a (pQ3 q) μHs3) (hb : MemLp b (pQ3 q) μHs3) (hc : MemLp c (pQ3 q) μHs3)
    (hA : lpNorm a (pQ3 q) μHs3 ≤ A) (hB : lpNorm b (pQ3 q) μHs3 ≤ B)
    (hC : lpNorm c (pQ3 q) μHs3 ≤ C) :
    lpNorm (fun x ↦ (a x - b x) - c x) (pQ3 q) μHs3 ≤ A + B + C := by
  calc lpNorm (fun x ↦ (a x - b x) - c x) (pQ3 q) μHs3
      ≤ lpNorm (fun x ↦ a x - b x) (pQ3 q) μHs3 + lpNorm c (pQ3 q) μHs3 :=
        lpNorm_sub_le_hh hq (ha.sub hb) hc
    _ ≤ (lpNorm a (pQ3 q) μHs3 + lpNorm b (pQ3 q) μHs3) + lpNorm c (pQ3 q) μHs3 := by
        gcongr; exact lpNorm_sub_le_hh hq ha hb
    _ ≤ A + B + C := by linarith only [hA, hB, hC]

private lemma blCoupled_lamW_pres_coord_le {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {K : ℝ} (hK_pos : 0 < K)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3)
    (hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U)
    (hbd_ds : ∀ (j m : Fin 3) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq (hmDiffSqrt hlam j m) hf) (pQ3 q) μHs3 ≤ K * lpNorm f (pQ3 q) μHs3)
    (hbd_dt : ∀ (j m : Fin 3) (r : Fin 2) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq (hmDiffTang hlam j m r) hf) (pQ3 q) μHs3 ≤ K * lpNorm f (pQ3 q) μHs3)
    (hbd_ps : ∀ (j m : Fin 3) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq (hmPresSqrt hlam j m) hf) (pQ3 q) μHs3 ≤ K * lpNorm f (pQ3 q) μHs3)
    (hbd_pt : ∀ (j m : Fin 3) (r : Fin 2) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq (hmPresTang hlam j m r) hf) (pQ3 q) μHs3 ≤ K * lpNorm f (pQ3 q) μHs3)
    (j : Fin 3) :
    lpNorm (fun x ↦ lam * blCoupled hq hlam hDU x j) (pQ3 q) μHs3 ≤
      100 * K * (lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 + lpNorm D2U (pQ3 q) μHs3) ∧
    lpNorm (fun x ↦ blCoupledPresGrad hq hlam hDU hD2U x j) (pQ3 q) μHs3 ≤
      300 * K * (lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 +
        lpNorm D2U (pQ3 q) μHs3) := by
  let NSDU : ℝ := lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3
  let ND2U : ℝ := lpNorm D2U (pQ3 q) μHs3
  have hNSDU_nn : 0 ≤ NSDU := lpNorm_nonneg_hh _ _ _
  have hND2U_nn : 0 ≤ ND2U := lpNorm_nonneg_hh _ _ _
  constructor
  · let g_m (m : Fin 3) : Euclid3 → ℂ := fun x ↦
      blOp3 hq (hmDiffSqrt hlam j m) ((blCplData_memLp hDU m).const_mul (blSqrt lam)) x -
      blOp3 hq (hmDiffTang hlam j m 0) (blCplDataGrad_coord_memLp hD2U m 0) x -
      blOp3 hq (hmDiffTang hlam j m 1) (blCplDataGrad_coord_memLp hD2U m 1) x
    have hae : (fun x ↦ lam * blCoupled hq hlam hDU x j) =ᵐ[μHs3] fun x ↦
        (g_m 0 x + g_m 1 x) + g_m 2 x := by
      have hm (m : Fin 3) :
          (fun x ↦ lam * blOp3 hq (hmCplBase hlam j m) (blCplData_memLp hDU m) x) =ᵐ[μHs3]
            g_m m := by
        have hbase := lam_mul_blOp3_cplBase_ae hq hlam j m (blCplData_memLp hDU m)
          (blCplDataGrad_memLp hD2U m) (blCplData_hasWeakGrad hhessU m)
        have hp0 := blOp3_congr_fun hq (hmDiffTang hlam j m 0)
          ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' (blCplDataGrad_memLp hD2U m))
          (blCplDataGrad_coord_memLp hD2U m 0) (Eventually.of_forall fun _ ↦ rfl)
        have hp1 := blOp3_congr_fun hq (hmDiffTang hlam j m 1)
          ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' (blCplDataGrad_memLp hD2U m))
          (blCplDataGrad_coord_memLp hD2U m 1) (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [hbase, hp0, hp1] with x eb e0 e1
        dsimp only [g_m] at eb ⊢; rw [eb, e0, e1]
      filter_upwards [hm 0, hm 1, hm 2] with x e0 e1 e2
      simp only [blCoupled, WithLp.ofLp_toLp, Fin.sum_univ_three]
      linear_combination e0 + e1 + e2
    rw [lpNorm_congr_ae_hh hae]
    have htm (m : Fin 3) : lpNorm (g_m m) (pQ3 q) μHs3 ≤ 3 * K * NSDU + 6 * K * ND2U := by
      have b0 : lpNorm (blOp3 hq (hmDiffSqrt hlam j m)
          ((blCplData_memLp hDU m).const_mul (blSqrt lam))) (pQ3 q) μHs3 ≤ 3 * K * NSDU :=
        (hbd_ds j m _).trans ((mul_le_mul_of_nonneg_left
          (lpNorm_blCplData_mul_le hq (blSqrt lam) hDU m) hK_pos.le).trans (le_of_eq (by ring)))
      have b1 : lpNorm (blOp3 hq (hmDiffTang hlam j m 0)
          (blCplDataGrad_coord_memLp hD2U m 0)) (pQ3 q) μHs3 ≤ 3 * K * ND2U :=
        (hbd_dt j m 0 _).trans ((mul_le_mul_of_nonneg_left
          (lpNorm_blCplDataGrad_coord_le hq hD2U m 0) hK_pos.le).trans (le_of_eq (by ring)))
      have b2 : lpNorm (blOp3 hq (hmDiffTang hlam j m 1)
          (blCplDataGrad_coord_memLp hD2U m 1)) (pQ3 q) μHs3 ≤ 3 * K * ND2U :=
        (hbd_dt j m 1 _).trans ((mul_le_mul_of_nonneg_left
          (lpNorm_blCplDataGrad_coord_le hq hD2U m 1) hK_pos.le).trans (le_of_eq (by ring)))
      exact (lpNorm_sub2_le hq (blOp3_memLp hq _ _) (blOp3_memLp hq _ _) (blOp3_memLp hq _ _)
        b0 b1 b2).trans (le_of_eq (by ring))
    have hsum_mem (m : Fin 3) : MemLp (g_m m) (pQ3 q) μHs3 :=
      ((blOp3_memLp hq (hmDiffSqrt hlam j m) _).sub
        (blOp3_memLp hq (hmDiffTang hlam j m 0) _)).sub
        (blOp3_memLp hq (hmDiffTang hlam j m 1) _)
    exact (lpNorm_fin3_sum_le hq hsum_mem htm).trans (by
      nlinarith only [hK_pos, hNSDU_nn, hND2U_nn])
  · let g_m (m : Fin 3) : Euclid3 → ℂ := fun x ↦
      blOp3 hq (hmPresSqrt hlam j m) ((blCplData_memLp hDU m).const_mul (blSqrt lam)) x -
      blOp3 hq (hmPresTang hlam j m 0) (blCplDataGrad_coord_memLp hD2U m 0) x -
      blOp3 hq (hmPresTang hlam j m 1) (blCplDataGrad_coord_memLp hD2U m 1) x
    have htm (m : Fin 3) : lpNorm (g_m m) (pQ3 q) μHs3 ≤ 3 * K * NSDU + 6 * K * ND2U := by
      have b0 : lpNorm (blOp3 hq (hmPresSqrt hlam j m)
          ((blCplData_memLp hDU m).const_mul (blSqrt lam))) (pQ3 q) μHs3 ≤ 3 * K * NSDU :=
        (hbd_ps j m _).trans ((mul_le_mul_of_nonneg_left
          (lpNorm_blCplData_mul_le hq (blSqrt lam) hDU m) hK_pos.le).trans (le_of_eq (by ring)))
      have b1 : lpNorm (blOp3 hq (hmPresTang hlam j m 0)
          (blCplDataGrad_coord_memLp hD2U m 0)) (pQ3 q) μHs3 ≤ 3 * K * ND2U :=
        (hbd_pt j m 0 _).trans ((mul_le_mul_of_nonneg_left
          (lpNorm_blCplDataGrad_coord_le hq hD2U m 0) hK_pos.le).trans (le_of_eq (by ring)))
      have b2 : lpNorm (blOp3 hq (hmPresTang hlam j m 1)
          (blCplDataGrad_coord_memLp hD2U m 1)) (pQ3 q) μHs3 ≤ 3 * K * ND2U :=
        (hbd_pt j m 1 _).trans ((mul_le_mul_of_nonneg_left
          (lpNorm_blCplDataGrad_coord_le hq hD2U m 1) hK_pos.le).trans (le_of_eq (by ring)))
      exact (lpNorm_sub2_le hq (blOp3_memLp hq _ _) (blOp3_memLp hq _ _) (blOp3_memLp hq _ _)
        b0 b1 b2).trans (le_of_eq (by ring))
    have hsum_mem (m : Fin 3) : MemLp (g_m m) (pQ3 q) μHs3 :=
      ((blOp3_memLp hq (hmPresSqrt hlam j m) _).sub
        (blOp3_memLp hq (hmPresTang hlam j m 0) _)).sub
        (blOp3_memLp hq (hmPresTang hlam j m 1) _)
    have hrew : (fun x ↦ blCoupledPresGrad hq hlam hDU hD2U x j) = fun x ↦
        (g_m 0 x + g_m 1 x) + g_m 2 x :=
      funext fun x ↦ by simp only [blCoupledPresGrad, WithLp.ofLp_toLp, Fin.sum_univ_three, g_m]
    rw [hrew]
    exact (lpNorm_fin3_sum_le hq hsum_mem htm).trans (by
      nlinarith only [hK_pos, hNSDU_nn, hND2U_nn])

private lemma blCoupled_grad_hess_le {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {K : ℝ} (hK_pos : 0 < K)
    {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3)
    (hbd_tang : ∀ (j m : Fin 3) (k : Fin 2) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq (hmCplTang hlam j m k) hf) (pQ3 q) μHs3 ≤ K * lpNorm f (pQ3 q) μHs3)
    (hbd_norm : ∀ (j m : Fin 3) {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq (hmCplNorm hlam j m) hf) (pQ3 q) μHs3 ≤ K * lpNorm f (pQ3 q) μHs3)
    (hB_lamW_coord : ∀ j : Fin 3,
      lpNorm (fun x ↦ lam * blCoupled hq hlam hDU x j) (pQ3 q) μHs3 ≤
        100 * K * (lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 + lpNorm D2U (pQ3 q) μHs3))
    (hB_pres_coord : ∀ j : Fin 3,
      lpNorm (fun x ↦ blCoupledPresGrad hq hlam hDU hD2U x j) (pQ3 q) μHs3 ≤
        300 * K * (lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 + lpNorm D2U (pQ3 q) μHs3)) :
    lpNorm (fun x ↦ blSqrt lam • blCoupledGrad hq hlam hDU x) (pQ3 q) μHs3 ≤
      81 * K * lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 ∧
    lpNorm (blCoupledHess hq hlam hDU hD2U) (pQ3 q) μHs3 ≤
      12000 * K * (lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 +
        lpNorm D2U (pQ3 q) μHs3) := by
  let NSDU : ℝ := lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3
  let ND2U : ℝ := lpNorm D2U (pQ3 q) μHs3
  have hNSDU_nn : 0 ≤ NSDU := lpNorm_nonneg_hh _ _ _
  have hND2U_nn : 0 ≤ ND2U := lpNorm_nonneg_hh _ _ _
  have hB_grad_coord (j k : Fin 3) :
      lpNorm (fun x ↦ blSqrt lam * blCoupledGrad hq hlam hDU x (j, k)) (pQ3 q) μHs3 ≤
        9 * K * NSDU := by
    fin_cases k
    · let t (m : Fin 3) :=
        blOp3 hq (hmCplTang hlam j m 0) ((blCplData_memLp hDU m).const_mul (blSqrt lam))
      have hae : (fun x ↦ blSqrt lam * blCoupledGrad hq hlam hDU x (j, 0)) =ᵐ[μHs3] fun x ↦
          (t 0 x + t 1 x) + t 2 x := by
        filter_upwards [
          blOp3_smul_fun hq (blSqrt lam) (hmCplTang hlam j 0 0) (blCplData_memLp hDU 0),
          blOp3_smul_fun hq (blSqrt lam) (hmCplTang hlam j 1 0) (blCplData_memLp hDU 1),
          blOp3_smul_fun hq (blSqrt lam) (hmCplTang hlam j 2 0) (blCplData_memLp hDU 2)] with
          x e0 e1 e2
        simp only [blCoupledGrad, WithLp.ofLp_toLp, Fin.sum_univ_three, t]
        linear_combination -(e0 + e1 + e2)
      change lpNorm (fun x ↦ blSqrt lam * blCoupledGrad hq hlam hDU x (j, 0)) (pQ3 q) μHs3 ≤ _
      rw [lpNorm_congr_ae_hh hae]
      exact (lpNorm_fin3_sum_le (t := t) (B := 3 * K * NSDU) hq
        (fun m ↦ blOp3_memLp hq (hmCplTang hlam j m 0) _)
        fun m ↦ (hbd_tang j m 0 _).trans ((mul_le_mul_of_nonneg_left
          (lpNorm_blCplData_mul_le hq (blSqrt lam) hDU m) hK_pos.le).trans
          (le_of_eq (by ring)))).trans (le_of_eq (by ring))
    · let t (m : Fin 3) :=
        blOp3 hq (hmCplTang hlam j m 1) ((blCplData_memLp hDU m).const_mul (blSqrt lam))
      have hae : (fun x ↦ blSqrt lam * blCoupledGrad hq hlam hDU x (j, 1)) =ᵐ[μHs3] fun x ↦
          (t 0 x + t 1 x) + t 2 x := by
        filter_upwards [
          blOp3_smul_fun hq (blSqrt lam) (hmCplTang hlam j 0 1) (blCplData_memLp hDU 0),
          blOp3_smul_fun hq (blSqrt lam) (hmCplTang hlam j 1 1) (blCplData_memLp hDU 1),
          blOp3_smul_fun hq (blSqrt lam) (hmCplTang hlam j 2 1) (blCplData_memLp hDU 2)] with
          x e0 e1 e2
        simp only [blCoupledGrad, WithLp.ofLp_toLp, Fin.sum_univ_three, t]
        linear_combination -(e0 + e1 + e2)
      change lpNorm (fun x ↦ blSqrt lam * blCoupledGrad hq hlam hDU x (j, 1)) (pQ3 q) μHs3 ≤ _
      rw [lpNorm_congr_ae_hh hae]
      exact (lpNorm_fin3_sum_le (t := t) (B := 3 * K * NSDU) hq
        (fun m ↦ blOp3_memLp hq (hmCplTang hlam j m 1) _)
        fun m ↦ (hbd_tang j m 1 _).trans ((mul_le_mul_of_nonneg_left
          (lpNorm_blCplData_mul_le hq (blSqrt lam) hDU m) hK_pos.le).trans
          (le_of_eq (by ring)))).trans (le_of_eq (by ring))
    · let t (m : Fin 3) :=
        blOp3 hq (hmCplNorm hlam j m) ((blCplData_memLp hDU m).const_mul (blSqrt lam))
      have hae : (fun x ↦ blSqrt lam * blCoupledGrad hq hlam hDU x (j, 2)) =ᵐ[μHs3] fun x ↦
          (t 0 x + t 1 x) + t 2 x := by
        filter_upwards [blOp3_smul_fun hq (blSqrt lam) (hmCplNorm hlam j 0) (blCplData_memLp hDU 0),
          blOp3_smul_fun hq (blSqrt lam) (hmCplNorm hlam j 1) (blCplData_memLp hDU 1),
          blOp3_smul_fun hq (blSqrt lam) (hmCplNorm hlam j 2) (blCplData_memLp hDU 2)] with
          x e0 e1 e2
        simp only [blCoupledGrad, WithLp.ofLp_toLp, Fin.sum_univ_three, t]
        linear_combination -(e0 + e1 + e2)
      change lpNorm (fun x ↦ blSqrt lam * blCoupledGrad hq hlam hDU x (j, 2)) (pQ3 q) μHs3 ≤ _
      rw [lpNorm_congr_ae_hh hae]
      exact (lpNorm_fin3_sum_le (t := t) (B := 3 * K * NSDU) hq
        (fun m ↦ blOp3_memLp hq (hmCplNorm hlam j m) _)
        fun m ↦ (hbd_norm j m _).trans ((mul_le_mul_of_nonneg_left
          (lpNorm_blCplData_mul_le hq (blSqrt lam) hDU m) hK_pos.le).trans
          (le_of_eq (by ring)))).trans (le_of_eq (by ring))
  have hB_grad : lpNorm (fun x ↦ blSqrt lam • blCoupledGrad hq hlam hDU x) (pQ3 q) μHs3 ≤
      81 * K * NSDU := by
    have hrew : (fun x ↦ blSqrt lam • blCoupledGrad hq hlam hDU x) =
        fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
          blSqrt lam * blCoupledGrad hq hlam hDU x jk := funext fun x ↦ by ext jk; simp
    rw [hrew]
    calc _ ≤ ∑ jk : Fin 3 × Fin 3,
            lpNorm (fun x ↦ blSqrt lam * blCoupledGrad hq hlam hDU x jk) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun jk ↦
            ((EuclideanSpace.proj (𝕜 := ℂ) jk).comp_memLp'
              (blCoupledGrad_memLp hq hlam hDU)).const_mul (blSqrt lam)
      _ ≤ ∑ _jk : Fin 3 × Fin 3, (9 * K * NSDU) :=
          Finset.sum_le_sum fun jk _ ↦ hB_grad_coord jk.1 jk.2
      _ = 81 * K * NSDU := by simp; ring
  have hB_ht (j : Fin 3) (k l : Fin 2) :
      lpNorm (blCoupledHessTang hq hlam hD2U j k l) (pQ3 q) μHs3 ≤ 9 * K * ND2U := by
    let t (m : Fin 3) :=
      blOp3 hq (hmCplTang hlam j m k) (blCplDataGrad_coord_memLp hD2U m l.castSucc)
    have hrew : blCoupledHessTang hq hlam hD2U j k l = fun x ↦ (t 0 x + t 1 x) + t 2 x :=
      funext fun x ↦ by simp only [blCoupledHessTang, Fin.sum_univ_three, t]
    rw [hrew]
    exact (lpNorm_fin3_sum_le (t := t) (B := 3 * K * ND2U) hq
      (fun m ↦ blOp3_memLp hq (hmCplTang hlam j m k) _)
      fun m ↦ (hbd_tang j m k _).trans ((mul_le_mul_of_nonneg_left
        (lpNorm_blCplDataGrad_coord_le hq hD2U m l.castSucc) hK_pos.le).trans
        (le_of_eq (by ring)))).trans (le_of_eq (by ring))
  have hB_hm (j : Fin 3) (k : Fin 2) :
      lpNorm (blCoupledHessMixed hq hlam hD2U j k) (pQ3 q) μHs3 ≤ 9 * K * ND2U := by
    let t (m : Fin 3) :=
      blOp3 hq (hmCplNorm hlam j m) (blCplDataGrad_coord_memLp hD2U m k.castSucc)
    have hrew : blCoupledHessMixed hq hlam hD2U j k = fun x ↦ (t 0 x + t 1 x) + t 2 x :=
      funext fun x ↦ by simp only [blCoupledHessMixed, Fin.sum_univ_three, t]
    rw [hrew]
    exact (lpNorm_fin3_sum_le (t := t) (B := 3 * K * ND2U) hq
      (fun m ↦ blOp3_memLp hq (hmCplNorm hlam j m) _)
      fun m ↦ (hbd_norm j m _).trans ((mul_le_mul_of_nonneg_left
        (lpNorm_blCplDataGrad_coord_le hq hD2U m k.castSucc) hK_pos.le).trans
        (le_of_eq (by ring)))).trans (le_of_eq (by ring))
  have h9_le : 9 * K * ND2U ≤ 420 * K * (NSDU + ND2U) := by
    nlinarith only [hK_pos, hNSDU_nn, hND2U_nn]
  have hB_hess_coord (j k l : Fin 3) :
      lpNorm (fun x ↦ blCoupledHess hq hlam hDU hD2U x (j, k, l)) (pQ3 q) μHs3 ≤
        420 * K * (NSDU + ND2U) := by
    fin_cases k <;> fin_cases l
    · exact (hB_ht j 0 0).trans h9_le
    · exact (hB_ht j 0 1).trans h9_le
    · exact (hB_hm j 0).trans h9_le
    · exact (hB_ht j 1 0).trans h9_le
    · exact (hB_ht j 1 1).trans h9_le
    · exact (hB_hm j 1).trans h9_le
    · exact (hB_hm j 0).trans h9_le
    · exact (hB_hm j 1).trans h9_le
    · let gW : Euclid3 → ℂ := fun x ↦ lam * blCoupled hq hlam hDU x j
      let gQ : Euclid3 → ℂ := fun x ↦ blCoupledPresGrad hq hlam hDU hD2U x j
      let gt0 := blCoupledHessTang hq hlam hD2U j 0 0
      let gt1 := blCoupledHessTang hq hlam hD2U j 1 1
      have hmW : MemLp gW (pQ3 q) μHs3 :=
        ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blCoupled_memLp hq hlam hDU)).const_mul lam
      have hmQ : MemLp gQ (pQ3 q) μHs3 :=
        (EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blCoupledPresGrad_memLp hq hlam hDU hD2U)
      have hm0 : MemLp gt0 (pQ3 q) μHs3 :=
        memLp_finsetSum Finset.univ fun m _ ↦ blOp3_memLp hq (hmCplTang hlam j m 0) _
      have hm1 : MemLp gt1 (pQ3 q) μHs3 :=
        memLp_finsetSum Finset.univ fun m _ ↦ blOp3_memLp hq (hmCplTang hlam j m 1) _
      have hWQ : lpNorm (fun x ↦ gW x + gQ x) (pQ3 q) μHs3 ≤ 400 * K * (NSDU + ND2U) :=
        (lpNorm_add_le_hh hq hmW hmQ).trans (by
          linarith only [hB_lamW_coord j, hB_pres_coord j])
      exact (lpNorm_sub2_le hq (hmW.add hmQ) hm0 hm1 hWQ (hB_ht j 0 0) (hB_ht j 1 1)).trans (by
        nlinarith only [hK_pos, hNSDU_nn, hND2U_nn])
  have hB_hess : lpNorm (blCoupledHess hq hlam hDU hD2U) (pQ3 q) μHs3 ≤
      12000 * K * (NSDU + ND2U) := by
    have hrew : blCoupledHess hq hlam hDU hD2U =
        fun x ↦ WithLp.toLp 2 fun jkl : Fin 3 × Fin 3 × Fin 3 ↦
          blCoupledHess hq hlam hDU hD2U x jkl := funext fun x ↦ by ext jkl; rfl
    rw [hrew]
    calc _ ≤ ∑ jkl : Fin 3 × Fin 3 × Fin 3,
            lpNorm (fun x ↦ blCoupledHess hq hlam hDU hD2U x jkl) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun jkl ↦
            (EuclideanSpace.proj (𝕜 := ℂ) jkl).comp_memLp'
              (blCoupledHess_memLp hq hlam hDU hD2U)
      _ ≤ ∑ _jkl : Fin 3 × Fin 3 × Fin 3, (420 * K * (NSDU + ND2U)) :=
          Finset.sum_le_sum fun jkl _ ↦ hB_hess_coord jkl.1 jkl.2.1 jkl.2.2
      _ = 11340 * K * (NSDU + ND2U) := by simp; ring
      _ ≤ 12000 * K * (NSDU + ND2U) := by nlinarith only [hK_pos, hNSDU_nn, hND2U_nn]
  exact ⟨hB_grad, hB_hess⟩

/-- $\lambda$-uniform $L^q$ resolvent estimate for `blCoupled`
$(W^{(2)}, DW^{(2)}, D^2 W^{(2)}, DQ^{(2)})$. -/
theorem exists_blCoupled_lpNorm_le {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℂ} (hlam : 0 < lam.re)
        {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
        (hDU : MemLp DU (pQ3 q) μHs3) (hD2U : MemLp D2U (pQ3 q) μHs3)
        (_hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U),
        lpNorm (fun x ↦ lam • blCoupled hq hlam hDU x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • blCoupledGrad hq hlam hDU x) (pQ3 q) μHs3 +
        lpNorm (blCoupledHess hq hlam hDU hD2U) (pQ3 q) μHs3 +
        lpNorm (blCoupledPresGrad hq hlam hDU hD2U) (pQ3 q) μHs3 ≤
        C * (lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 +
          lpNorm D2U (pQ3 q) μHs3) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_blOp3_lpNorm_le hq
  let F1 : ℝ := 4 * ((blConstADivB : ℝ) + 1) * (blConstTauDivA : ℝ) + (blConstSqrtDivB : ℝ) +
    (blConstTauDivA : ℝ) + 1
  let F2 : ℝ := (blConstASqMExpA : ℝ) + (blConstAExpBExpA : ℝ) + (blConstAExpA : ℝ) + 1
  let M : ℝ := 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * F1 * F2
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨15000 * C₀ * (M + 1), by positivity, fun {lam} hlam {U DU D2U} hDU hD2U hhessU ↦ ?_⟩
  let K : ℝ := C₀ * (M + 1)
  have hK_pos : 0 < K := by positivity
  let NSDU : ℝ := lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3
  let ND2U : ℝ := lpNorm D2U (pQ3 q) μHs3
  have hNSDU_nn : 0 ≤ NSDU := lpNorm_nonneg_hh _ _ _
  have hND2U_nn : 0 ≤ ND2U := lpNorm_nonneg_hh _ _ _
  have hbd_sym : ∀ {sym : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
      (hsym : IsHardyMihlinSymbol sym A) (_hA : (A : ℝ) ≤ M)
      {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3),
      lpNorm (blOp3 hq hsym hf) (pQ3 q) μHs3 ≤ K * lpNorm f (pQ3 q) μHs3 := by
    intro sym A hsym hA f hf
    have hK_ge : C₀ * (A : ℝ) ≤ K := by dsimp only [K]; gcongr; linarith
    exact (hC₀ hsym hf).trans (mul_le_mul_of_nonneg_right hK_ge (lpNorm_nonneg_hh _ _ _))
  have hF1_nn : 0 ≤ F1 := by positivity
  have hF2_nn : 0 ≤ F2 := by positivity
  have hprod_nn : 0 ≤ ((blConstADivB : ℝ) + 1) * (blConstTauDivA : ℝ) := by positivity
  have hA_tang : (4 * (blConstDir : ℝ) * (4 * (blConstCoef : ℝ) *
      (4 * (blConstTauDivA : ℝ) * (blConstASqMExpA : ℝ)))) ≤ M := by
    calc _ = 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * (blConstTauDivA : ℝ) *
            (blConstASqMExpA : ℝ) := by ring
      _ ≤ 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * F1 * F2 := by
            gcongr <;> dsimp only [F1, F2] <;>
              linarith [blConstADivB.coe_nonneg, blConstTauDivA.coe_nonneg,
                blConstSqrtDivB.coe_nonneg, blConstASqMExpA.coe_nonneg,
                blConstAExpBExpA.coe_nonneg, blConstAExpA.coe_nonneg, hprod_nn]
  have hA_norm : (4 * (blConstDir : ℝ) * (4 * (blConstCoef : ℝ) *
      ((blConstASqMExpA : ℝ) + (blConstAExpBExpA : ℝ)))) ≤ M := by
    calc _ = 16 * (blConstDir : ℝ) * (blConstCoef : ℝ) * 1 *
            ((blConstASqMExpA : ℝ) + (blConstAExpBExpA : ℝ)) := by ring
      _ ≤ 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * F1 * F2 := by
            gcongr
            · linarith
            · dsimp only [F1]
              linarith [blConstTauDivA.coe_nonneg, blConstSqrtDivB.coe_nonneg, hprod_nn]
            · dsimp only [F2]; linarith [blConstAExpA.coe_nonneg]
  have hA_ds : (4 * (blConstDir : ℝ) * (4 * (blConstCoef : ℝ) *
      (4 * (blConstSqrtDivB : ℝ) * ((blConstAExpBExpA : ℝ) + (blConstAExpA : ℝ))))) ≤ M := by
    calc _ = 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * (blConstSqrtDivB : ℝ) *
            ((blConstAExpBExpA : ℝ) + (blConstAExpA : ℝ)) := by ring
      _ ≤ 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * F1 * F2 := by
            gcongr
            · dsimp only [F1]; linarith [blConstTauDivA.coe_nonneg, hprod_nn]
            · dsimp only [F2]; linarith [blConstASqMExpA.coe_nonneg]
  have hA_dt : (4 * (blConstDir : ℝ) * (4 * (blConstCoef : ℝ) *
      (4 * ((blConstADivB : ℝ) + 1) * (4 * (blConstTauDivA : ℝ) *
        ((blConstAExpBExpA : ℝ) + (blConstAExpA : ℝ)))))) ≤ M := by
    calc _ = 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) *
            (4 * ((blConstADivB : ℝ) + 1) * (blConstTauDivA : ℝ)) *
            ((blConstAExpBExpA : ℝ) + (blConstAExpA : ℝ)) := by ring
      _ ≤ 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * F1 * F2 := by
            gcongr
            · dsimp only [F1]; linarith [blConstTauDivA.coe_nonneg, blConstSqrtDivB.coe_nonneg]
            · dsimp only [F2]; linarith [blConstASqMExpA.coe_nonneg]
  have hA_ps : (4 * (blConstDir : ℝ) * (4 * (blConstCoef : ℝ) *
      (4 * (blConstSqrtDivB : ℝ) * (blConstAExpA : ℝ)))) ≤ M := by
    calc _ = 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * (blConstSqrtDivB : ℝ) *
            (blConstAExpA : ℝ) := by ring
      _ ≤ 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * F1 * F2 := by
            gcongr
            · dsimp only [F1]; linarith [blConstTauDivA.coe_nonneg, hprod_nn]
            · dsimp only [F2]; linarith [blConstASqMExpA.coe_nonneg, blConstAExpBExpA.coe_nonneg]
  have hA_pt : (4 * (blConstDir : ℝ) * (4 * (blConstCoef : ℝ) *
      (4 * ((blConstADivB : ℝ) + 1) * (4 * (blConstTauDivA : ℝ) * (blConstAExpA : ℝ))))) ≤ M := by
    calc _ = 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) *
            (4 * ((blConstADivB : ℝ) + 1) * (blConstTauDivA : ℝ)) * (blConstAExpA : ℝ) := by ring
      _ ≤ 64 * (blConstDir : ℝ) * (blConstCoef : ℝ) * F1 * F2 := by
            gcongr
            · dsimp only [F1]; linarith [blConstTauDivA.coe_nonneg, blConstSqrtDivB.coe_nonneg]
            · dsimp only [F2]; linarith [blConstASqMExpA.coe_nonneg, blConstAExpBExpA.coe_nonneg]
  have hcoord := fun j : Fin 3 ↦ blCoupled_lamW_pres_coord_le hq hlam hK_pos hDU hD2U hhessU
    (fun j m _ hf ↦ hbd_sym (hmDiffSqrt hlam j m) (by simpa using hA_ds) hf)
    (fun j m r _ hf ↦ hbd_sym (hmDiffTang hlam j m r) (by simpa using hA_dt) hf)
    (fun j m _ hf ↦ hbd_sym (hmPresSqrt hlam j m) (by simpa using hA_ps) hf)
    (fun j m r _ hf ↦ hbd_sym (hmPresTang hlam j m r) (by simpa using hA_pt) hf) j
  have hgh := blCoupled_grad_hess_le hq hlam hK_pos hDU hD2U
    (fun j m k _ hf ↦ hbd_sym (hmCplTang hlam j m k) (by simpa using hA_tang) hf)
    (fun j m _ hf ↦ hbd_sym (hmCplNorm hlam j m) (by simpa using hA_norm) hf)
    (fun j ↦ (hcoord j).1) (fun j ↦ (hcoord j).2)
  have hB_lamW : lpNorm (fun x ↦ lam • blCoupled hq hlam hDU x) (pQ3 q) μHs3 ≤
      300 * K * (NSDU + ND2U) := by
    have hrew : (fun x ↦ lam • blCoupled hq hlam hDU x) =
        fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ lam * blCoupled hq hlam hDU x j :=
      funext fun x ↦ by ext j; simp
    rw [hrew]
    calc _ ≤ ∑ j : Fin 3, lpNorm (fun x ↦ lam * blCoupled hq hlam hDU x j) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun j ↦
            ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp'
              (blCoupled_memLp hq hlam hDU)).const_mul lam
      _ ≤ ∑ _j : Fin 3, (100 * K * (NSDU + ND2U)) :=
          Finset.sum_le_sum fun j _ ↦ (hcoord j).1
      _ = 300 * K * (NSDU + ND2U) := by simp; ring
  have hB_pres : lpNorm (blCoupledPresGrad hq hlam hDU hD2U) (pQ3 q) μHs3 ≤
      900 * K * (NSDU + ND2U) := by
    have hrew : blCoupledPresGrad hq hlam hDU hD2U =
        fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ blCoupledPresGrad hq hlam hDU hD2U x j :=
      funext fun x ↦ by ext j; rfl
    rw [hrew]
    calc _ ≤ ∑ j : Fin 3, lpNorm (fun x ↦ blCoupledPresGrad hq hlam hDU hD2U x j) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun j ↦
            (EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blCoupledPresGrad_memLp hq hlam hDU hD2U)
      _ ≤ ∑ _j : Fin 3, (300 * K * (NSDU + ND2U)) :=
          Finset.sum_le_sum fun j _ ↦ (hcoord j).2
      _ = 900 * K * (NSDU + ND2U) := by simp; ring
  have h81 : 81 * K * NSDU ≤ 81 * K * (NSDU + ND2U) := by nlinarith only [hK_pos, hND2U_nn]
  have hK_eq : 15000 * C₀ * (M + 1) * (NSDU + ND2U) = 15000 * K * (NSDU + ND2U) := by
    dsimp only [K]; ring
  nlinarith only [hB_lamW, hgh.1, hgh.2, hB_pres, h81, hK_eq, hK_pos, hNSDU_nn, hND2U_nn]

/-- $L^q$–$L^r$ compatibility for `blCoupled`. -/
lemma blCoupled_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hDUq : MemLp DU (pQ3 q) μHs3) (hD2Uq : MemLp D2U (pQ3 q) μHs3)
    (hDUr : MemLp DU (pQ3 r) μHs3) (hD2Ur : MemLp D2U (pQ3 r) μHs3) :
    blCoupled hq hlam hDUq =ᵐ[μHs3] blCoupled hr hlam hDUr ∧
    blCoupledGrad hq hlam hDUq =ᵐ[μHs3] blCoupledGrad hr hlam hDUr ∧
    blCoupledHess hq hlam hDUq hD2Uq =ᵐ[μHs3] blCoupledHess hr hlam hDUr hD2Ur ∧
    blCoupledPresGrad hq hlam hDUq hD2Uq =ᵐ[μHs3] blCoupledPresGrad hr hlam hDUr hD2Ur := by
  have hW_c (j : Fin 3) :
      (fun x ↦ blCoupled hq hlam hDUq x j) =ᵐ[μHs3] fun x ↦ blCoupled hr hlam hDUr x j := by
    have hm (m : Fin 3) := blOp3_compat hq hr (hmCplBase hlam j m)
      (blCplData_memLp hDUq m) (blCplData_memLp hDUr m)
    filter_upwards [hm 0, hm 1, hm 2] with x e0 e1 e2
    simp only [blCoupled, WithLp.ofLp_toLp, Fin.sum_univ_three, e0, e1, e2]
  have hW : blCoupled hq hlam hDUq =ᵐ[μHs3] blCoupled hr hlam hDUr :=
    (ae_all_iff.mpr hW_c).mono fun x hx ↦ by ext j; exact hx j
  have hG : blCoupledGrad hq hlam hDUq =ᵐ[μHs3] blCoupledGrad hr hlam hDUr := by
    have hc (jk : Fin 3 × Fin 3) :
        (fun x ↦ blCoupledGrad hq hlam hDUq x jk) =ᵐ[μHs3]
          fun x ↦ blCoupledGrad hr hlam hDUr x jk := by
      rcases jk with ⟨j, k⟩
      fin_cases k
      · have hm (m : Fin 3) := blOp3_compat hq hr (hmCplTang hlam j m 0)
          (blCplData_memLp hDUq m) (blCplData_memLp hDUr m)
        filter_upwards [hm 0, hm 1, hm 2] with x e0 e1 e2
        simp only [blCoupledGrad, WithLp.ofLp_toLp, Fin.sum_univ_three, e0, e1, e2]
      · have hm (m : Fin 3) := blOp3_compat hq hr (hmCplTang hlam j m 1)
          (blCplData_memLp hDUq m) (blCplData_memLp hDUr m)
        filter_upwards [hm 0, hm 1, hm 2] with x e0 e1 e2
        simp only [blCoupledGrad, WithLp.ofLp_toLp, Fin.sum_univ_three, e0, e1, e2]
      · have hm (m : Fin 3) := blOp3_compat hq hr (hmCplNorm hlam j m)
          (blCplData_memLp hDUq m) (blCplData_memLp hDUr m)
        filter_upwards [hm 0, hm 1, hm 2] with x e0 e1 e2
        simp only [blCoupledGrad, WithLp.ofLp_toLp, Fin.sum_univ_three, e0, e1, e2]
    exact (ae_all_iff.mpr hc).mono fun x hx ↦ by ext jk; exact hx jk
  have hQ_c (j : Fin 3) :
      (fun x ↦ blCoupledPresGrad hq hlam hDUq hD2Uq x j) =ᵐ[μHs3]
        fun x ↦ blCoupledPresGrad hr hlam hDUr hD2Ur x j := by
    have hm (m : Fin 3) :
        (fun x ↦ blOp3 hq (hmPresSqrt hlam j m)
            ((blCplData_memLp hDUq m).const_mul (blSqrt lam)) x -
          blOp3 hq (hmPresTang hlam j m 0) (blCplDataGrad_coord_memLp hD2Uq m 0) x -
          blOp3 hq (hmPresTang hlam j m 1) (blCplDataGrad_coord_memLp hD2Uq m 1) x) =ᵐ[μHs3]
        fun x ↦ blOp3 hr (hmPresSqrt hlam j m)
            ((blCplData_memLp hDUr m).const_mul (blSqrt lam)) x -
          blOp3 hr (hmPresTang hlam j m 0) (blCplDataGrad_coord_memLp hD2Ur m 0) x -
          blOp3 hr (hmPresTang hlam j m 1) (blCplDataGrad_coord_memLp hD2Ur m 1) x := by
      filter_upwards [blOp3_compat hq hr (hmPresSqrt hlam j m)
          ((blCplData_memLp hDUq m).const_mul (blSqrt lam))
          ((blCplData_memLp hDUr m).const_mul (blSqrt lam)),
        blOp3_compat hq hr (hmPresTang hlam j m 0)
          (blCplDataGrad_coord_memLp hD2Uq m 0) (blCplDataGrad_coord_memLp hD2Ur m 0),
        blOp3_compat hq hr (hmPresTang hlam j m 1)
          (blCplDataGrad_coord_memLp hD2Uq m 1) (blCplDataGrad_coord_memLp hD2Ur m 1)] with
          x e0 e1 e2
      rw [e0, e1, e2]
    filter_upwards [hm 0, hm 1, hm 2] with x e0 e1 e2
    simp only [blCoupledPresGrad, WithLp.ofLp_toLp, Fin.sum_univ_three] at e0 e1 e2 ⊢
    rw [e0, e1, e2]
  have hQ : blCoupledPresGrad hq hlam hDUq hD2Uq =ᵐ[μHs3]
      blCoupledPresGrad hr hlam hDUr hD2Ur :=
    (ae_all_iff.mpr hQ_c).mono fun x hx ↦ by ext j; exact hx j
  have hH : blCoupledHess hq hlam hDUq hD2Uq =ᵐ[μHs3] blCoupledHess hr hlam hDUr hD2Ur := by
    have ht (j : Fin 3) (k l : Fin 2) :
        blCoupledHessTang hq hlam hD2Uq j k l =ᵐ[μHs3]
          blCoupledHessTang hr hlam hD2Ur j k l := by
      have hm (m : Fin 3) := blOp3_compat hq hr (hmCplTang hlam j m k)
        (blCplDataGrad_coord_memLp hD2Uq m l.castSucc)
        (blCplDataGrad_coord_memLp hD2Ur m l.castSucc)
      filter_upwards [hm 0, hm 1, hm 2] with x e0 e1 e2
      simp only [blCoupledHessTang, Fin.sum_univ_three, e0, e1, e2]
    have hmx (j : Fin 3) (k : Fin 2) :
        blCoupledHessMixed hq hlam hD2Uq j k =ᵐ[μHs3]
          blCoupledHessMixed hr hlam hD2Ur j k := by
      have hm (m : Fin 3) := blOp3_compat hq hr (hmCplNorm hlam j m)
        (blCplDataGrad_coord_memLp hD2Uq m k.castSucc)
        (blCplDataGrad_coord_memLp hD2Ur m k.castSucc)
      filter_upwards [hm 0, hm 1, hm 2] with x e0 e1 e2
      simp only [blCoupledHessMixed, Fin.sum_univ_three, e0, e1, e2]
    have hc (jkl : Fin 3 × Fin 3 × Fin 3) :
        (fun x ↦ blCoupledHess hq hlam hDUq hD2Uq x jkl) =ᵐ[μHs3]
          fun x ↦ blCoupledHess hr hlam hDUr hD2Ur x jkl := by
      rcases jkl with ⟨j, k, l⟩
      fin_cases k <;> fin_cases l
      · exact ht j 0 0
      · exact ht j 0 1
      · exact hmx j 0
      · exact ht j 1 0
      · exact ht j 1 1
      · exact hmx j 1
      · exact hmx j 0
      · exact hmx j 1
      · filter_upwards [hW_c j, hQ_c j, ht j 0 0, ht j 1 1] with x eW eQ e0 e1
        dsimp only [blCoupledHess]; rw [eW, eQ, e0, e1]
    exact (ae_all_iff.mpr hc).mono fun x hx ↦ by ext jkl; exact hx jkl
  exact ⟨hW, hG, hH, hQ⟩

@[simp]
lemma blCplData_zero (DU : Euclid3 → Mat3C) (x : Euclid3) :
    blCplData DU 0 x = DU x (2, 0) - DU x (0, 2) := by rfl

@[simp]
lemma blCplData_one (DU : Euclid3 → Mat3C) (x : Euclid3) :
    blCplData DU 1 x = DU x (2, 1) - DU x (1, 2) := by rfl

@[simp]
lemma blCplData_two (DU : Euclid3 → Mat3C) (x : Euclid3) :
    blCplData DU 2 x = DU x (0, 0) + DU x (1, 1) + DU x (2, 2) := by rfl

lemma blCoupled_apply {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} (hDU : MemLp DU (pQ3 q) μHs3) (x : Euclid3) (j : Fin 3) :
    blCoupled hq hlam hDU x j = ∑ m : Fin 3, blOp3 hq
      (((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (blCplData_memLp hDU m) x := by rfl

end CoupledPart

end TauCeti.PDE

end
