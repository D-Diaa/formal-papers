module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceHelmholtz
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceHarmonic
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceCoupled

/-!
# Half-Space Stokes Corrector Assembly

Assembles the full boundary-layer Stokes corrector $(W, DW, D^2 W, DQ)$ on
$\mathbb{R}^3_+ = \{x_3 > 0\}$ for $\mathrm{Re}\,\lambda > 0$ and $1 < q < \infty$ from its four
pieces:
- $W^{(1)}_j = \mathcal{B}_1(U_j)$ (`blCorrW1`),
- $V_j = \mathcal{B}_{c_j}(U_2)$ (`blCorrV`),
- $H = \mathrm{blHarm}(U, G)$ (harmonic divergence-free potential),
- $W^{(2)} = \mathrm{blCoupled}(DU)$ (coupled boundary-layer piece),

and proves `MemLp`, pointwise resolvent PDE $\lambda W - \Delta W + DQ = 0$,
`HasWeakSpatialHessVec`, exact divergence cancellation $\mathrm{div}\,W = 0$ a.e. (via four
instances of `blOp3_diff_exp_ibp_zero`), `IsCurlFreeOn` for $DQ$, $\lambda$-uniform $L^q$ bounds,
and $L^q$–$L^r$ compatibility.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap

section CorrectorAssembly

private def rowGrad (DU : Euclid3 → Mat3C) (j : Fin 3) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun k : Fin 3 ↦ DU x (j, k)

private def rowHess (D2U : Euclid3 → Hess3C) (j : Fin 3) (x : Euclid3) : Mat3C :=
  WithLp.toLp 2 fun kl : Fin 3 × Fin 3 ↦ D2U x (j, kl.1, kl.2)

private lemma rowGrad_memLp {p : ℝ≥0∞} {DU : Euclid3 → Mat3C}
    (hDU : MemLp DU p μHs3) (j : Fin 3) : MemLp (rowGrad DU j) p μHs3 :=
  memLp_toLp_hh fun k ↦ (EuclideanSpace.proj (𝕜 := ℂ) (j, k)).comp_memLp' hDU

private lemma rowHess_memLp {p : ℝ≥0∞} {D2U : Euclid3 → Hess3C}
    (hD2U : MemLp D2U p μHs3) (j : Fin 3) : MemLp (rowHess D2U j) p μHs3 :=
  memLp_toLp_hh fun kl ↦ (EuclideanSpace.proj (𝕜 := ℂ) (j, kl.1, kl.2)).comp_memLp' hD2U

private lemma vecCoord_memLp {p : ℝ≥0∞} {U : Euclid3 → Vec3C}
    (hU : MemLp U p μHs3) (j : Fin 3) : MemLp (fun x ↦ U x j) p μHs3 :=
  (EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hU

private lemma mihlinOne : IsOrder2MihlinEuclid2 (fun _ : Euc2 ↦ (1 : ℂ)) ‖(1 : ℂ)‖₊ :=
  isOrder2MihlinEuclid2_const 1

/-- First Helmholtz boundary-shift vector piece $W^{(1)}_j = \mathcal{B}_1(U_j)$. -/
def blCorrW1 {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) : Euclid3 → Vec3C :=
  fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    blBShift hq hlam mihlinOne (vecCoord_memLp hU j) (rowGrad_memLp hDU j) x

/-- Weak gradient $DW^{(1)}$ of `blCorrW1`. -/
def blCorrW1Grad {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) : Euclid3 → Mat3C :=
  fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
    blBShiftGrad hq hlam mihlinOne (vecCoord_memLp hU jk.1) (rowGrad_memLp hDU jk.1) x jk.2

/-- Weak Hessian $D^2 W^{(1)}$ of `blCorrW1`. -/
def blCorrW1Hess {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) : Euclid3 → Hess3C :=
  fun x ↦ WithLp.toLp 2 fun jkl : Fin 3 × Fin 3 × Fin 3 ↦
    blBShiftHess hq hlam mihlinOne (vecCoord_memLp hU jkl.1)
      (rowGrad_memLp hDU jkl.1) (rowHess_memLp hD2U jkl.1) x (jkl.2.1, jkl.2.2)

/-- Second Helmholtz boundary-shift vector piece $V_j = \mathcal{B}_{c_j}(U_2)$. -/
def blCorrV {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) : Euclid3 → Vec3C :=
  fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    blBShift hq hlam (mihlinBlCoef j) (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x

/-- Weak gradient $DV$ of `blCorrV`. -/
def blCorrVGrad {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) : Euclid3 → Mat3C :=
  fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
    blBShiftGrad hq hlam (mihlinBlCoef jk.1) (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x jk.2

/-- Weak Hessian $D^2 V$ of `blCorrV`. -/
def blCorrVHess {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) : Euclid3 → Hess3C :=
  fun x ↦ WithLp.toLp 2 fun jkl : Fin 3 × Fin 3 × Fin 3 ↦
    blBShiftHess hq hlam (mihlinBlCoef jkl.1) (vecCoord_memLp hU 2)
      (rowGrad_memLp hDU 2) (rowHess_memLp hD2U 2) x (jkl.2.1, jkl.2.2)

/-- Full half-space Stokes corrector velocity $W = W^{(1)} + V + H + W^{(2)}$. -/
def blCorr {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hG : MemLp G (pQ3 q) μHs3) : Euclid3 → Vec3C :=
  fun x ↦ blCorrW1 hq hlam hU hDU x + blCorrV hq hlam hU hDU x +
    blHarm hq hU hG x + blCoupled hq hlam hDU x

/-- Full half-space Stokes corrector gradient $DW = DW^{(1)} + DV + DH + DW^{(2)}$. -/
def blCorrGrad {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) : Euclid3 → Mat3C :=
  fun x ↦ blCorrW1Grad hq hlam hU hDU x + blCorrVGrad hq hlam hU hDU x +
    blHarmGrad hq hDU x + blCoupledGrad hq hlam hDU x

/-- Full half-space Stokes corrector Hessian $D^2 W = D^2 W^{(1)} + D^2 V + D^2 H + D^2 W^{(2)}$. -/
def blCorrHess {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) : Euclid3 → Hess3C :=
  fun x ↦ blCorrW1Hess hq hlam hU hDU hD2U x + blCorrVHess hq hlam hU hDU hD2U x +
    blHarmHess hq hD2U x + blCoupledHess hq hlam hDU hD2U x

/-- Full half-space Stokes corrector pressure gradient $DQ = DQ^{(1)} + DQ^{(2)}$. -/
def blCorrPresGrad {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) : Euclid3 → Vec3C :=
  fun x ↦ blHarmPresGrad hq lam hU hG x + blCoupledPresGrad hq hlam hDU hD2U x

@[simp]
lemma blCorr_apply {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hG : MemLp G (pQ3 q) μHs3) (x : Euclid3) :
    blCorr hq hlam hU hDU hG x =
      blCorrW1 hq hlam hU hDU x + blCorrV hq hlam hU hDU x +
      blHarm hq hU hG x + blCoupled hq hlam hDU x := by rfl

@[simp]
lemma blCorrGrad_apply {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) (x : Euclid3) :
    blCorrGrad hq hlam hU hDU x =
      blCorrW1Grad hq hlam hU hDU x + blCorrVGrad hq hlam hU hDU x +
      blHarmGrad hq hDU x + blCoupledGrad hq hlam hDU x := by rfl

@[simp]
lemma blCorrHess_apply {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) (x : Euclid3) :
    blCorrHess hq hlam hU hDU hD2U x =
      blCorrW1Hess hq hlam hU hDU hD2U x + blCorrVHess hq hlam hU hDU hD2U x +
      blHarmHess hq hD2U x + blCoupledHess hq hlam hDU hD2U x := by rfl

@[simp]
lemma blCorrPresGrad_apply {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) (x : Euclid3) :
    blCorrPresGrad hq hlam hU hDU hD2U hG x =
      blHarmPresGrad hq lam hU hG x + blCoupledPresGrad hq hlam hDU hD2U x := by rfl

/-! ### `MemLp` and Pointwise Resolvent PDE -/

lemma blCorrW1_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) :
    MemLp (blCorrW1 hq hlam hU hDU) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun j ↦ blBShift_memLp hq hlam mihlinOne
    (vecCoord_memLp hU j) (rowGrad_memLp hDU j)

lemma blCorrW1Grad_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) :
    MemLp (blCorrW1Grad hq hlam hU hDU) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun jk ↦ (EuclideanSpace.proj (𝕜 := ℂ) jk.2).comp_memLp'
    (blBShiftGrad_memLp hq hlam mihlinOne (vecCoord_memLp hU jk.1) (rowGrad_memLp hDU jk.1))

lemma blCorrW1Hess_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) :
    MemLp (blCorrW1Hess hq hlam hU hDU hD2U) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun jkl ↦ (EuclideanSpace.proj (𝕜 := ℂ) (jkl.2.1, jkl.2.2)).comp_memLp'
    (blBShiftHess_memLp hq hlam mihlinOne (vecCoord_memLp hU jkl.1)
      (rowGrad_memLp hDU jkl.1) (rowHess_memLp hD2U jkl.1))

lemma blCorrV_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) :
    MemLp (blCorrV hq hlam hU hDU) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun j ↦ blBShift_memLp hq hlam (mihlinBlCoef j)
    (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2)

lemma blCorrVGrad_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) :
    MemLp (blCorrVGrad hq hlam hU hDU) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun jk ↦ (EuclideanSpace.proj (𝕜 := ℂ) jk.2).comp_memLp'
    (blBShiftGrad_memLp hq hlam (mihlinBlCoef jk.1) (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2))

lemma blCorrVHess_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) :
    MemLp (blCorrVHess hq hlam hU hDU hD2U) (pQ3 q) μHs3 :=
  memLp_toLp_hh fun jkl ↦ (EuclideanSpace.proj (𝕜 := ℂ) (jkl.2.1, jkl.2.2)).comp_memLp'
    (blBShiftHess_memLp hq hlam (mihlinBlCoef jkl.1) (vecCoord_memLp hU 2)
      (rowGrad_memLp hDU 2) (rowHess_memLp hD2U 2))

lemma blCorr_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hG : MemLp G (pQ3 q) μHs3) :
    MemLp (blCorr hq hlam hU hDU hG) (pQ3 q) μHs3 :=
  (((blCorrW1_memLp hq hlam hU hDU).add (blCorrV_memLp hq hlam hU hDU)).add
    (blHarm_memLp hq hU hG)).add (blCoupled_memLp hq hlam hDU)

lemma blCorrW1_apply {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) (x : Euclid3) (j : Fin 3) :
    blCorrW1 hq hlam hU hDU x j =
      blOp3 hq ((hmExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
        ((EuclideanSpace.proj (𝕜 := ℂ) (j, 2)).comp_memLp' hDU) x -
      blOp3 hq ((hmBExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
        ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hU) x := by
  dsimp only [blCorrW1, WithLp.ofLp_toLp]; rw [blBShift_apply]; rfl

lemma blCorrV_apply {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) (x : Euclid3) (j : Fin 3) :
    blCorrV hq hlam hU hDU x j =
      blOp3 hq ((hmExpB hlam).mul_left_mihlin (mihlinBlCoef j))
        ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2)).comp_memLp' hDU) x -
      blOp3 hq ((hmBExpB hlam).mul_left_mihlin (mihlinBlCoef j))
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hU) x := by
  dsimp only [blCorrV, WithLp.ofLp_toLp]; rw [blBShift_apply]; rfl

lemma blCorrGrad_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) :
    MemLp (blCorrGrad hq hlam hU hDU) (pQ3 q) μHs3 :=
  (((blCorrW1Grad_memLp hq hlam hU hDU).add (blCorrVGrad_memLp hq hlam hU hDU)).add
    (blHarmGrad_memLp hq hDU)).add (blCoupledGrad_memLp hq hlam hDU)

lemma blCorrHess_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) :
    MemLp (blCorrHess hq hlam hU hDU hD2U) (pQ3 q) μHs3 :=
  (((blCorrW1Hess_memLp hq hlam hU hDU hD2U).add (blCorrVHess_memLp hq hlam hU hDU hD2U)).add
    (blHarmHess_memLp hq hD2U)).add (blCoupledHess_memLp hq hlam hDU hD2U)

lemma blCorrPresGrad_memLp {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) :
    MemLp (blCorrPresGrad hq hlam hU hDU hD2U hG) (pQ3 q) μHs3 :=
  (blHarmPresGrad_memLp hq lam hU hG).add (blCoupledPresGrad_memLp hq hlam hDU hD2U)

/-- Pointwise homogeneous Stokes resolvent equation $\lambda W - \Delta W + DQ = 0$. -/
lemma blCorr_pde {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) (x : Euclid3) :
    lam • blCorr hq hlam hU hDU hG x - laplacianOfHess (blCorrHess hq hlam hU hDU hD2U x) +
      blCorrPresGrad hq hlam hU hDU hD2U hG x = 0 := by
  have h1 : lam • blCorrW1 hq hlam hU hDU x -
      laplacianOfHess (blCorrW1Hess hq hlam hU hDU hD2U x) = 0 := by
    ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    rw [laplacianOfHess_apply]
    exact blBShift_pde hq hlam mihlinOne (vecCoord_memLp hU j)
      (rowGrad_memLp hDU j) (rowHess_memLp hD2U j) x
  have h2 : lam • blCorrV hq hlam hU hDU x -
      laplacianOfHess (blCorrVHess hq hlam hU hDU hD2U x) = 0 := by
    ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    rw [laplacianOfHess_apply]
    exact blBShift_pde hq hlam (mihlinBlCoef j) (vecCoord_memLp hU 2)
      (rowGrad_memLp hDU 2) (rowHess_memLp hD2U 2) x
  have h3 := blHarm_pde hq lam hU hG hD2U x
  have h4 := blCoupled_pde hq hlam hDU hD2U x
  simp only [blCorr_apply, blCorrHess_apply, blCorrPresGrad_apply, smul_add, laplacianOfHess_add]
  have hcomb : (lam • blCorrW1 hq hlam hU hDU x -
      laplacianOfHess (blCorrW1Hess hq hlam hU hDU hD2U x)) +
      (lam • blCorrV hq hlam hU hDU x -
        laplacianOfHess (blCorrVHess hq hlam hU hDU hD2U x)) +
      (lam • blHarm hq hU hG x - laplacianOfHess (blHarmHess hq hD2U x) +
        blHarmPresGrad hq lam hU hG x) +
      (lam • blCoupled hq hlam hDU x - laplacianOfHess (blCoupledHess hq hlam hDU hD2U x) +
        blCoupledPresGrad hq hlam hDU hD2U x) = 0 := by
    rw [h1, h2, h3, h4]; simp
  rw [← hcomb]; abel

/-! ### Weak Derivatives, Curl-Free Pressure Gradient, and Exact Divergence Cancellation -/

private lemma hasWeakSpatialHessVec_add {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C}
    {D2u₁ D2u₂ : Euclid3 → Hess3C}
    (h1 : HasWeakSpatialHessVec halfSpace3 u₁ Du₁ D2u₁)
    (h2 : HasWeakSpatialHessVec halfSpace3 u₂ Du₂ D2u₂) :
    HasWeakSpatialHessVec halfSpace3
      (fun x ↦ u₁ x + u₂ x) (fun x ↦ Du₁ x + Du₂ x) (fun x ↦ D2u₁ x + D2u₂ x) :=
  ⟨fun j k ↦ (h1.1 j k).add (h2.1 j k),
   fun j k l ↦ ⟨(h1.2 j k l).1.add (h2.2 j k l).1, (h1.2 j k l).2.add (h2.2 j k l).2⟩⟩

/-- `blCorr` has weak spatial Hessian `(blCorrGrad, blCorrHess)` on `halfSpace3`. -/
theorem blCorr_hasWeakHess {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3)
    (hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U)
    (hdivG : HasDivWithZeroNormalTraceOnHalfSpace G (fun x ↦ divOfGrad (DU x))) :
    HasWeakSpatialHessVec halfSpace3
      (blCorr hq hlam hU hDU hG) (blCorrGrad hq hlam hU hDU)
      (blCorrHess hq hlam hU hDU hD2U) := by
  have hW1 : HasWeakSpatialHessVec halfSpace3
      (blCorrW1 hq hlam hU hDU) (blCorrW1Grad hq hlam hU hDU)
      (blCorrW1Hess hq hlam hU hDU hD2U) :=
    ⟨fun j k ↦ blBShift_hasWeakGrad hq hlam mihlinOne (vecCoord_memLp hU j)
        (rowGrad_memLp hDU j) (fun l ↦ hhessU.1 j l) k,
     fun j k l ↦ blBShift_hasWeakHess hq hlam mihlinOne (vecCoord_memLp hU j)
        (rowGrad_memLp hDU j) (rowHess_memLp hD2U j) (fun r ↦ hhessU.1 j r)
        (fun a b ↦ (hhessU.2 j a b).2) (fun a b ↦ hess_symm_ae_hh hhessU j a b) k l⟩
  have hV : HasWeakSpatialHessVec halfSpace3
      (blCorrV hq hlam hU hDU) (blCorrVGrad hq hlam hU hDU)
      (blCorrVHess hq hlam hU hDU hD2U) :=
    ⟨fun j k ↦ blBShift_hasWeakGrad hq hlam (mihlinBlCoef j) (vecCoord_memLp hU 2)
        (rowGrad_memLp hDU 2) (fun l ↦ hhessU.1 2 l) k,
     fun j k l ↦ blBShift_hasWeakHess hq hlam (mihlinBlCoef j) (vecCoord_memLp hU 2)
        (rowGrad_memLp hDU 2) (rowHess_memLp hD2U 2) (fun r ↦ hhessU.1 2 r)
        (fun a b ↦ (hhessU.2 2 a b).2) (fun a b ↦ hess_symm_ae_hh hhessU 2 a b) k l⟩
  have hH := blHarm_hasWeakHess hq hU hDU hD2U hG hhessU hdivG
  have hW2 := blCoupled_hasWeakHess hq hlam hDU hD2U hhessU
  exact hasWeakSpatialHessVec_add (hasWeakSpatialHessVec_add (hasWeakSpatialHessVec_add hW1 hV) hH)
    hW2

/-- `blCorrPresGrad` is distributionally curl-free on `halfSpace3`. -/
theorem blCorrPresGrad_curlFree {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3) :
    IsCurlFreeOn halfSpace3 (blCorrPresGrad hq hlam hU hDU hD2U hG) := by
  have h1 := blHarmPresGrad_curlFree hq lam hU hG
  have h2 := blCoupledPresGrad_curlFree hq hlam hDU hD2U
  rw [isCurlFreeOn_iff] at h1 h2 ⊢
  intro k l φ hφ
  have hφl : IsSmoothCompactSupportedOn Set.univ (partialDerivReal l φ) :=
    ⟨(hφ.partialDerivReal l).1, (hφ.partialDerivReal l).2.1, subset_univ _⟩
  have hφk : IsSmoothCompactSupportedOn Set.univ (partialDerivReal k φ) :=
    ⟨(hφ.partialDerivReal k).1, (hφ.partialDerivReal k).2.1, subset_univ _⟩
  have hm1 (a : Fin 3) : MemLp (fun x ↦ blHarmPresGrad hq lam hU hG x a) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) a).comp_memLp' (blHarmPresGrad_memLp hq lam hU hG)
  have hm2 (a : Fin 3) : MemLp (fun x ↦ blCoupledPresGrad hq hlam hDU hD2U x a) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) a).comp_memLp' (blCoupledPresGrad_memLp hq hlam hDU hD2U)
  have hrew (a : Fin 3) (ψ : Euclid3 → ℝ) :
      (fun x ↦ blCorrPresGrad hq hlam hU hDU hD2U hG x a * (ψ x : ℂ)) =
        fun x ↦ blHarmPresGrad hq lam hU hG x a * (ψ x : ℂ) +
          blCoupledPresGrad hq hlam hDU hD2U x a * (ψ x : ℂ) :=
    funext fun x ↦ by simp only [blCorrPresGrad_apply, PiLp.add_apply]; ring
  rw [hrew k _, integral_add (integrableOn_mul_cc_hs_hh hq (hm1 k) hφl)
      (integrableOn_mul_cc_hs_hh hq (hm2 k) hφl),
    hrew l _, integral_add (integrableOn_mul_cc_hs_hh hq (hm1 l) hφk)
      (integrableOn_mul_cc_hs_hh hq (hm2 l) hφk),
    h1 k l φ hφ, h2 k l φ hφ]

private lemma diff_exp_pair_zero {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca) (r : Fin 2)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
    (hgrad : HasWeakGradScalarOn halfSpace3 v Dv) :
    (fun x ↦
      (blOp3 hq ((hmTauExpB hlam r).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x -
      blOp3 hq ((hmBExpB hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) r.castSucc).comp_memLp' hDv) x) +
      (blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) r.castSucc).comp_memLp' hDv) x -
      blOp3 hq (((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA r)).mul_left_mihlin ha)
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv) x)) =ᵐ[μHs3] 0 := by
  let hS1 := (((hmBExpB hlam).mul_left_mihlin ha).neg).add ((hmAExpBExpA hlam).mul_left_mihlin ha)
  let hS2 := ((hmTauExpB hlam r).mul_left_mihlin ha).sub
    (((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA r)).mul_left_mihlin ha)
  have hzero := blOp3_diff_exp_ibp_zero hq hlam ha r hS1 hS2
    (fun x _ y _ ξ' _ ↦ by
      have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ') =
          Complex.exp (-(y : ℂ) * blB lam ξ') * Complex.exp (-(x : ℂ) * blB lam ξ') := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring)
    (fun x _ y _ ξ' hξ' ↦ by
      have hA0 := blA_ne_zero hξ'
      have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ') =
          Complex.exp (-(y : ℂ) * blB lam ξ') * Complex.exp (-(x : ℂ) * blB lam ξ') := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]
      have hdiv : blTau r ξ' / blA ξ' * blA ξ' = blTau r ξ' := div_mul_cancel₀ _ hA0
      linear_combination -(a ξ' * Complex.exp (-(x : ℂ) * blB lam ξ') *
        Complex.exp (-(y : ℂ) * blA ξ')) * hdiv)
    hv hDv hgrad
  have e1 := blOp3_add_sym hq (((hmBExpB hlam).mul_left_mihlin ha).neg)
    ((hmAExpBExpA hlam).mul_left_mihlin ha)
    ((EuclideanSpace.proj (𝕜 := ℂ) r.castSucc).comp_memLp' hDv)
  have e1n := blOp3_neg_sym hq ((hmBExpB hlam).mul_left_mihlin ha)
    ((EuclideanSpace.proj (𝕜 := ℂ) r.castSucc).comp_memLp' hDv)
  have e2 := blOp3_sub_sym hq ((hmTauExpB hlam r).mul_left_mihlin ha)
    (((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA r)).mul_left_mihlin ha)
    ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hDv)
  filter_upwards [hzero, e1, e1n, e2] with x hz h1 h1n h2
  simp only [Pi.zero_apply] at hz ⊢
  linear_combination hz - h1 - h1n - h2

/-- Exact divergence cancellation $\mathrm{div}\,W = 0$ almost everywhere on `halfSpace3`. -/
theorem blCorr_div_zero {q : ℝ} (hq : 1 < q) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hgradU : HasWeakSpatialGradVec halfSpace3 U DU) :
    (fun x ↦ divOfGrad (blCorrGrad hq hlam hU hDU x)) =ᵐ[μHs3] 0 := by
  have hH_div := blHarm_div_zero hq hDU
  have hC_div := blCoupled_div_ae hq hlam hDU
  have h22_cancel :
      (fun x ↦ blCorrW1Grad hq hlam hU hDU x (2, 2) + blCorrVGrad hq hlam hU hDU x (2, 2)) =ᵐ[μHs3]
        0 := by
    have hs1 : blOp3 hq ((hmBExpB hlam).mul_left_mihlin (mihlinBlCoef 2))
        ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' (rowGrad_memLp hDU 2)) =ᵐ[μHs3]
        fun x ↦ -blOp3 hq ((hmBExpB hlam).mul_left_mihlin mihlinOne)
          ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' (rowGrad_memLp hDU 2)) x :=
      (blOp3_congr_sym hq _ ((hmBExpB hlam).mul_left_mihlin mihlinOne).neg
        (fun _ _ _ _ _ _ ↦ by rw [blCoef_two]; ring) _).trans
        (blOp3_neg_sym hq _ _)
    have hs2 : blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin (mihlinBlCoef 2))
        ((vecCoord_memLp hU 2).const_mul (blSqrt lam)) =ᵐ[μHs3]
        fun x ↦ -blOp3 hq ((hmSqrtExpB hlam).mul_left_mihlin mihlinOne)
          ((vecCoord_memLp hU 2).const_mul (blSqrt lam)) x :=
      (blOp3_congr_sym hq _ ((hmSqrtExpB hlam).mul_left_mihlin mihlinOne).neg
        (fun _ _ _ _ _ _ ↦ by rw [blCoef_two]; ring) _).trans
        (blOp3_neg_sym hq _ _)
    have hs3 : blOp3 hq ((hmTauExpB hlam 0).mul_left_mihlin (mihlinBlCoef 2))
        ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' (rowGrad_memLp hDU 2)) =ᵐ[μHs3]
        fun x ↦ -blOp3 hq ((hmTauExpB hlam 0).mul_left_mihlin mihlinOne)
          ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' (rowGrad_memLp hDU 2)) x :=
      (blOp3_congr_sym hq _ ((hmTauExpB hlam 0).mul_left_mihlin mihlinOne).neg
        (fun _ _ _ _ _ _ ↦ by rw [blCoef_two]; ring) _).trans
        (blOp3_neg_sym hq _ _)
    have hs4 : blOp3 hq ((hmTauExpB hlam 1).mul_left_mihlin (mihlinBlCoef 2))
        ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' (rowGrad_memLp hDU 2)) =ᵐ[μHs3]
        fun x ↦ -blOp3 hq ((hmTauExpB hlam 1).mul_left_mihlin mihlinOne)
          ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' (rowGrad_memLp hDU 2)) x :=
      (blOp3_congr_sym hq _ ((hmTauExpB hlam 1).mul_left_mihlin mihlinOne).neg
        (fun _ _ _ _ _ _ ↦ by rw [blCoef_two]; ring) _).trans
        (blOp3_neg_sym hq _ _)
    filter_upwards [hs1, hs2, hs3, hs4] with x e1 e2 e3 e4
    simp only [Pi.zero_apply]
    dsimp only [blCorrW1Grad, blCorrVGrad, WithLp.ofLp_toLp]
    rw [blBShiftGrad_two, blBShiftGrad_two, e1, e2, e3, e4]; ring
  let hDU_m (j k : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' (rowGrad_memLp hDU j)
  have hm0_split : blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 0))
      (blCplData_memLp hDU 0) =ᵐ[μHs3]
      fun x ↦
        blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlCoef 0)) (hDU_m 2 0) x -
        blOp3 hq (((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA 0)).mul_left_mihlin
          mihlinOne) (hDU_m 0 2) x := by
    have hsub := blOp3_sub_fun hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 0))
      (hDU_m 2 0) (hDU_m 0 2)
    have hcongr_f := blOp3_congr_fun hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 0))
      (blCplData_memLp hDU 0) ((hDU_m 2 0).sub (hDU_m 0 2))
      (Eventually.of_forall fun x ↦ by simp [blCplData_zero, rowGrad])
    have hc1 := blOp3_congr_sym hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 0))
      ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlCoef 0))
      (fun _ _ _ _ _ _ ↦ by rw [blDir_zero, blCoef_zero]) (hDU_m 2 0)
    have hc2 := blOp3_congr_sym hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 0))
      (((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA 0)).mul_left_mihlin mihlinOne)
      (fun _ _ _ _ _ _ ↦ by rw [blDir_zero]; ring) (hDU_m 0 2)
    filter_upwards [hcongr_f, hsub, hc1, hc2] with x ef es e1 e2
    rw [ef, es, e1, e2]
  have hm1_split : blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 1))
      (blCplData_memLp hDU 1) =ᵐ[μHs3]
      fun x ↦
        blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlCoef 1)) (hDU_m 2 1) x -
        blOp3 hq (((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA 1)).mul_left_mihlin
          mihlinOne) (hDU_m 1 2) x := by
    have hsub := blOp3_sub_fun hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 1))
      (hDU_m 2 1) (hDU_m 1 2)
    have hcongr_f := blOp3_congr_fun hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 1))
      (blCplData_memLp hDU 1) ((hDU_m 2 1).sub (hDU_m 1 2))
      (Eventually.of_forall fun x ↦ by simp [blCplData_one, rowGrad])
    have hc1 := blOp3_congr_sym hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 1))
      ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlCoef 1))
      (fun _ _ _ _ _ _ ↦ by rw [blDir_one, blCoef_one]) (hDU_m 2 1)
    have hc2 := blOp3_congr_sym hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 1))
      (((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA 1)).mul_left_mihlin mihlinOne)
      (fun _ _ _ _ _ _ ↦ by rw [blDir_one]; ring) (hDU_m 1 2)
    filter_upwards [hcongr_f, hsub, hc1, hc2] with x ef es e1 e2
    rw [ef, es, e1, e2]
  have hm2_split : blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 2))
      (blCplData_memLp hDU 2) =ᵐ[μHs3]
      fun x ↦
        blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin mihlinOne) (hDU_m 0 0) x +
        blOp3 hq ((hmAExpBExpA hlam).mul_left_mihlin mihlinOne) (hDU_m 1 1) x -
        blOp3 hq (((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA 0)).mul_left_mihlin
          (mihlinBlCoef 0)) (hDU_m 2 2) x -
        blOp3 hq (((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA 1)).mul_left_mihlin
          (mihlinBlCoef 1)) (hDU_m 2 2) x := by
    have hcf := blOp3_congr_fun hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 2))
      (blCplData_memLp hDU 2) (((hDU_m 0 0).add (hDU_m 1 1)).add (hDU_m 2 2))
      (Eventually.of_forall fun x ↦ by simp [blCplData_two, rowGrad])
    have ha12 := blOp3_add_fun hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 2))
      ((hDU_m 0 0).add (hDU_m 1 1)) (hDU_m 2 2)
    have ha01 := blOp3_add_fun hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 2))
      (hDU_m 0 0) (hDU_m 1 1)
    have hc0 := blOp3_congr_sym hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 2))
      ((hmAExpBExpA hlam).mul_left_mihlin mihlinOne)
      (fun _ _ _ _ _ _ ↦ by rw [blDir_two]) (hDU_m 0 0)
    have hc1 := blOp3_congr_sym hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 2))
      ((hmAExpBExpA hlam).mul_left_mihlin mihlinOne)
      (fun _ _ _ _ _ _ ↦ by rw [blDir_two]) (hDU_m 1 1)
    let sym0 := ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA 0)).mul_left_mihlin
      (mihlinBlCoef 0)
    let sym1 := ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlTauDivA 1)).mul_left_mihlin
      (mihlinBlCoef 1)
    have h2_sym := blOp3_congr_sym hq ((hmAExpBExpA hlam).mul_left_mihlin (mihlinBlDir 2))
      (sym0.add sym1).neg (fun x _ y _ ξ' hξ' ↦ by
        have hA0 := blA_ne_zero hξ'
        have htau : blCoef 0 ξ' * (blTau 0 ξ' / blA ξ') + blCoef 1 ξ' * (blTau 1 ξ' / blA ξ') =
            -1 := by
          rw [blCoef_zero, blCoef_one]; field_simp [hA0]; linear_combination blTau_sq_sum ξ'
        rw [blDir_two]
        linear_combination (blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ') *
          Complex.exp (-(y : ℂ) * blA ξ')) * htau) (hDU_m 2 2)
    have h2_neg := blOp3_neg_sym hq (sym0.add sym1) (hDU_m 2 2)
    have h2_add := blOp3_add_sym hq sym0 sym1 (hDU_m 2 2)
    filter_upwards [hcf, ha12, ha01, hc0, hc1, h2_sym, h2_neg, h2_add] with
        x ef e12 e01 c0 c1 s2 sn sa
    rw [ef, e12, e01, c0, c1, s2, sn, sa]; ring
  have hp0 := diff_exp_pair_zero hq hlam mihlinOne 0
    (vecCoord_memLp hU 0) (rowGrad_memLp hDU 0) (fun k ↦ hgradU 0 k)
  have hp1 := diff_exp_pair_zero hq hlam mihlinOne 1
    (vecCoord_memLp hU 1) (rowGrad_memLp hDU 1) (fun k ↦ hgradU 1 k)
  have hp20 := diff_exp_pair_zero hq hlam (mihlinBlCoef 0) 0
    (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) (fun k ↦ hgradU 2 k)
  have hp21 := diff_exp_pair_zero hq hlam (mihlinBlCoef 1) 1
    (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) (fun k ↦ hgradU 2 k)
  filter_upwards [hH_div, hC_div, h22_cancel, hm0_split, hm1_split, hm2_split,
      hp0, hp1, hp20, hp21] with x eH eC e22 e0 e1 e2 z0 z1 z20 z21
  simp only [Pi.zero_apply] at eH e22 z0 z1 z20 z21 ⊢
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at z0 z1 z20 z21
  rw [blCorrGrad_apply, divOfGrad_add, divOfGrad_add, divOfGrad_add, eH, eC,
    Fin.sum_univ_three, e0, e1, e2]
  rw [divOfGrad_def, divOfGrad_def, Fin.sum_univ_three, Fin.sum_univ_three]
  have h00 : blCorrW1Grad hq hlam hU hDU x (0, 0) =
      blBShiftGrad hq hlam mihlinOne (vecCoord_memLp hU 0) (rowGrad_memLp hDU 0) x 0 := rfl
  have h11 : blCorrW1Grad hq hlam hU hDU x (1, 1) =
      blBShiftGrad hq hlam mihlinOne (vecCoord_memLp hU 1) (rowGrad_memLp hDU 1) x 1 := rfl
  have hv00 : blCorrVGrad hq hlam hU hDU x (0, 0) =
      blBShiftGrad hq hlam (mihlinBlCoef 0) (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x 0 := rfl
  have hv11 : blCorrVGrad hq hlam hU hDU x (1, 1) =
      blBShiftGrad hq hlam (mihlinBlCoef 1) (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x 1 := rfl
  rw [h00, h11, hv00, hv11, blBShiftGrad_zero, blBShiftGrad_one, blBShiftGrad_zero,
    blBShiftGrad_one]
  linear_combination e22 + z0 + z1 + z20 + z21

/-! ### $\lambda$-Uniform $L^q$ Estimate and $L^q$–$L^r$ Compatibility -/

private lemma lpNorm_rowGrad_mul_le {q : ℝ} (hq : 1 < q) (c : ℂ) {DU : Euclid3 → Mat3C}
    (hDU : MemLp DU (pQ3 q) μHs3) (j : Fin 3) :
    lpNorm (fun x ↦ c • rowGrad DU j x) (pQ3 q) μHs3 ≤
      3 * lpNorm (fun x ↦ c • DU x) (pQ3 q) μHs3 := by
  have hrew : (fun x ↦ c • rowGrad DU j x) =
      fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ c * DU x (j, k) :=
    funext fun x ↦ by ext k; simp [rowGrad]
  rw [hrew]
  calc _ ≤ ∑ k : Fin 3, lpNorm (fun x ↦ c * DU x (j, k)) (pQ3 q) μHs3 :=
        lpNorm_toLp_le_sum_hh hq fun k ↦
          ((EuclideanSpace.proj (𝕜 := ℂ) (j, k)).comp_memLp' hDU).const_mul c
    _ ≤ ∑ _k : Fin 3, lpNorm (fun x ↦ c • DU x) (pQ3 q) μHs3 :=
        Finset.sum_le_sum fun k _ ↦ lpNorm_coord_le_hh (hDU.const_smul c) (j, k)
    _ = 3 * lpNorm (fun x ↦ c • DU x) (pQ3 q) μHs3 := by simp

private lemma lpNorm_rowHess_le {q : ℝ} (hq : 1 < q) {D2U : Euclid3 → Hess3C}
    (hD2U : MemLp D2U (pQ3 q) μHs3) (j : Fin 3) :
    lpNorm (rowHess D2U j) (pQ3 q) μHs3 ≤ 9 * lpNorm D2U (pQ3 q) μHs3 := by
  calc _ ≤ ∑ kl : Fin 3 × Fin 3, lpNorm (fun x ↦ D2U x (j, kl.1, kl.2)) (pQ3 q) μHs3 :=
        lpNorm_toLp_le_sum_hh hq fun kl ↦
          (EuclideanSpace.proj (𝕜 := ℂ) (j, kl.1, kl.2)).comp_memLp' hD2U
    _ ≤ ∑ _kl : Fin 3 × Fin 3, lpNorm D2U (pQ3 q) μHs3 :=
        Finset.sum_le_sum fun kl _ ↦ lpNorm_coord_le_hh hD2U (j, kl.1, kl.2)
    _ = 9 * lpNorm D2U (pQ3 q) μHs3 := by simp

private lemma blCorrW1_V_lpNorm_le {q : ℝ} (hq : 1 < q) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hB : ∀ {lam : ℂ} (hlam : 0 < lam.re) {a : Euc2 → ℂ} {Ca : ℝ≥0}
      (ha : IsOrder2MihlinEuclid2 a Ca) {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
      {D2v : Euclid3 → Mat3C} (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
      (hD2v : MemLp D2v (pQ3 q) μHs3),
      lpNorm (fun x ↦ lam * blBShift hq hlam ha hv hDv x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • blBShiftGrad hq hlam ha hv hDv x) (pQ3 q) μHs3 +
        lpNorm (blBShiftHess hq hlam ha hv hDv hD2v) (pQ3 q) μHs3 ≤
      C₁ * (Ca : ℝ) * (lpNorm (fun x ↦ lam * v x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • Dv x) (pQ3 q) μHs3 + lpNorm D2v (pQ3 q) μHs3))
    {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
    (hD2U : MemLp D2U (pQ3 q) μHs3) :
    (lpNorm (fun x ↦ lam • blCorrW1 hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ blSqrt lam • blCorrW1Grad hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (blCorrW1Hess hq hlam hU hDU hD2U) (pQ3 q) μHs3) +
    (lpNorm (fun x ↦ lam • blCorrV hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ blSqrt lam • blCorrVGrad hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (blCorrVHess hq hlam hU hDU hD2U) (pQ3 q) μHs3) ≤
    360 * C₁ * ((blConstCoef : ℝ) + 1) *
      (lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 + lpNorm D2U (pQ3 q) μHs3) := by
  let NU := lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3
  let NDU := lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3
  let ND2U := lpNorm D2U (pQ3 q) μHs3
  have hNU : 0 ≤ NU := lpNorm_nonneg_hh _ _ _
  have hNDU : 0 ≤ NDU := lpNorm_nonneg_hh _ _ _
  have hND2U : 0 ≤ ND2U := lpNorm_nonneg_hh _ _ _
  have hrow_rhs (j : Fin 3) :
      lpNorm (fun x ↦ lam * U x j) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • rowGrad DU j x) (pQ3 q) μHs3 +
        lpNorm (rowHess D2U j) (pQ3 q) μHs3 ≤ 9 * (NU + NDU + ND2U) := by
    have h1 : lpNorm (fun x ↦ lam * U x j) (pQ3 q) μHs3 ≤ NU :=
      lpNorm_coord_le_hh (hU.const_smul lam) j
    have h2 := lpNorm_rowGrad_mul_le hq (blSqrt lam) hDU j
    have h3 := lpNorm_rowHess_le hq hD2U j
    linarith only [h1, h2, h3, hNU, hNDU, hND2U]
  have hB1 (j : Fin 3) :
      lpNorm (fun x ↦ lam * blBShift hq hlam mihlinOne
        (vecCoord_memLp hU j) (rowGrad_memLp hDU j) x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ blSqrt lam • blBShiftGrad hq hlam mihlinOne
        (vecCoord_memLp hU j) (rowGrad_memLp hDU j) x) (pQ3 q) μHs3 +
      lpNorm (blBShiftHess hq hlam mihlinOne (vecCoord_memLp hU j)
        (rowGrad_memLp hDU j) (rowHess_memLp hD2U j)) (pQ3 q) μHs3 ≤
      9 * C₁ * (NU + NDU + ND2U) := by
    have h := hB hlam mihlinOne (vecCoord_memLp hU j) (rowGrad_memLp hDU j) (rowHess_memLp hD2U j)
    have h1 : ((‖(1 : ℂ)‖₊ : ℝ≥0) : ℝ) = 1 := by simp
    rw [h1, mul_one] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hrow_rhs j) hC₁.le).trans (le_of_eq (by ring)))
  have hBV (j : Fin 3) :
      lpNorm (fun x ↦ lam * blBShift hq hlam (mihlinBlCoef j)
        (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ blSqrt lam • blBShiftGrad hq hlam (mihlinBlCoef j)
        (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x) (pQ3 q) μHs3 +
      lpNorm (blBShiftHess hq hlam (mihlinBlCoef j) (vecCoord_memLp hU 2)
        (rowGrad_memLp hDU 2) (rowHess_memLp hD2U 2)) (pQ3 q) μHs3 ≤
      9 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U) := by
    have h := hB hlam (mihlinBlCoef j) (vecCoord_memLp hU 2)
      (rowGrad_memLp hDU 2) (rowHess_memLp hD2U 2)
    have hcc : 0 ≤ C₁ * (blConstCoef : ℝ) := mul_nonneg hC₁.le blConstCoef.coe_nonneg
    exact h.trans ((mul_le_mul_of_nonneg_left (hrow_rhs 2) hcc).trans (le_of_eq (by ring)))
  have hW1_u : lpNorm (fun x ↦ lam • blCorrW1 hq hlam hU hDU x) (pQ3 q) μHs3 ≤
      27 * C₁ * (NU + NDU + ND2U) := by
    have hrew : (fun x ↦ lam • blCorrW1 hq hlam hU hDU x) =
        fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ lam * blCorrW1 hq hlam hU hDU x j :=
      funext fun x ↦ by ext j; simp
    rw [hrew]
    calc _ ≤ ∑ j : Fin 3, lpNorm (fun x ↦ lam * blCorrW1 hq hlam hU hDU x j) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun j ↦
            ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp'
              (blCorrW1_memLp hq hlam hU hDU)).const_mul lam
      _ ≤ ∑ _j : Fin 3, (9 * C₁ * (NU + NDU + ND2U)) := Finset.sum_le_sum fun j _ ↦ by
          dsimp only [blCorrW1, WithLp.ofLp_toLp]
          have := hB1 j
          have hn1 := lpNorm_nonneg_hh (fun x ↦ blSqrt lam • blBShiftGrad hq hlam mihlinOne
            (vecCoord_memLp hU j) (rowGrad_memLp hDU j) x) (pQ3 q) μHs3
          have hn2 := lpNorm_nonneg_hh (blBShiftHess hq hlam mihlinOne (vecCoord_memLp hU j)
            (rowGrad_memLp hDU j) (rowHess_memLp hD2U j)) (pQ3 q) μHs3
          linarith only [this, hn1, hn2]
      _ = 27 * C₁ * (NU + NDU + ND2U) := by simp; ring
  have hW1_g : lpNorm (fun x ↦ blSqrt lam • blCorrW1Grad hq hlam hU hDU x) (pQ3 q) μHs3 ≤
      81 * C₁ * (NU + NDU + ND2U) := by
    have hrew : (fun x ↦ blSqrt lam • blCorrW1Grad hq hlam hU hDU x) =
        fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
          blSqrt lam * blCorrW1Grad hq hlam hU hDU x jk := funext fun x ↦ by ext jk; simp
    rw [hrew]
    calc _ ≤ ∑ jk : Fin 3 × Fin 3,
            lpNorm (fun x ↦ blSqrt lam * blCorrW1Grad hq hlam hU hDU x jk) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun jk ↦
            ((EuclideanSpace.proj (𝕜 := ℂ) jk).comp_memLp'
              (blCorrW1Grad_memLp hq hlam hU hDU)).const_mul (blSqrt lam)
      _ ≤ ∑ _jk : Fin 3 × Fin 3, (9 * C₁ * (NU + NDU + ND2U)) :=
          Finset.sum_le_sum fun ⟨j, k⟩ _ ↦ by
            dsimp only [blCorrW1Grad, WithLp.ofLp_toLp]
            have hc : lpNorm (fun x ↦ blSqrt lam * blBShiftGrad hq hlam mihlinOne
                (vecCoord_memLp hU j) (rowGrad_memLp hDU j) x k) (pQ3 q) μHs3 ≤
                lpNorm (fun x ↦ blSqrt lam • blBShiftGrad hq hlam mihlinOne
                  (vecCoord_memLp hU j) (rowGrad_memLp hDU j) x) (pQ3 q) μHs3 :=
              lpNorm_coord_le_hh ((blBShiftGrad_memLp hq hlam mihlinOne (vecCoord_memLp hU j)
                (rowGrad_memLp hDU j)).const_smul (blSqrt lam)) k
            have := hB1 j
            have hn1 := lpNorm_nonneg_hh (fun x ↦ lam * blBShift hq hlam mihlinOne
              (vecCoord_memLp hU j) (rowGrad_memLp hDU j) x) (pQ3 q) μHs3
            have hn2 := lpNorm_nonneg_hh (blBShiftHess hq hlam mihlinOne (vecCoord_memLp hU j)
              (rowGrad_memLp hDU j) (rowHess_memLp hD2U j)) (pQ3 q) μHs3
            linarith only [hc, this, hn1, hn2]
      _ = 81 * C₁ * (NU + NDU + ND2U) := by simp; ring
  have hW1_h : lpNorm (blCorrW1Hess hq hlam hU hDU hD2U) (pQ3 q) μHs3 ≤
      243 * C₁ * (NU + NDU + ND2U) := by
    calc _ ≤ ∑ jkl : Fin 3 × Fin 3 × Fin 3,
            lpNorm (fun x ↦ blCorrW1Hess hq hlam hU hDU hD2U x jkl) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun jkl ↦
            (EuclideanSpace.proj (𝕜 := ℂ) jkl).comp_memLp' (blCorrW1Hess_memLp hq hlam hU hDU hD2U)
      _ ≤ ∑ _jkl : Fin 3 × Fin 3 × Fin 3, (9 * C₁ * (NU + NDU + ND2U)) :=
          Finset.sum_le_sum fun ⟨j, k, l⟩ _ ↦ by
            dsimp only [blCorrW1Hess, WithLp.ofLp_toLp]
            have hc := lpNorm_coord_le_hh (blBShiftHess_memLp hq hlam mihlinOne
              (vecCoord_memLp hU j) (rowGrad_memLp hDU j) (rowHess_memLp hD2U j)) (k, l)
            have := hB1 j
            have hn1 := lpNorm_nonneg_hh (fun x ↦ lam * blBShift hq hlam mihlinOne
              (vecCoord_memLp hU j) (rowGrad_memLp hDU j) x) (pQ3 q) μHs3
            have hn2 := lpNorm_nonneg_hh (fun x ↦ blSqrt lam • blBShiftGrad hq hlam mihlinOne
              (vecCoord_memLp hU j) (rowGrad_memLp hDU j) x) (pQ3 q) μHs3
            linarith only [hc, this, hn1, hn2]
      _ = 243 * C₁ * (NU + NDU + ND2U) := by simp; ring
  have hV_u : lpNorm (fun x ↦ lam • blCorrV hq hlam hU hDU x) (pQ3 q) μHs3 ≤
      27 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U) := by
    have hrew : (fun x ↦ lam • blCorrV hq hlam hU hDU x) =
        fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ lam * blCorrV hq hlam hU hDU x j :=
      funext fun x ↦ by ext j; simp
    rw [hrew]
    calc _ ≤ ∑ j : Fin 3, lpNorm (fun x ↦ lam * blCorrV hq hlam hU hDU x j) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun j ↦
            ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp'
              (blCorrV_memLp hq hlam hU hDU)).const_mul lam
      _ ≤ ∑ _j : Fin 3, (9 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U)) :=
          Finset.sum_le_sum fun j _ ↦ by
            dsimp only [blCorrV, WithLp.ofLp_toLp]
            have := hBV j
            have hn1 := lpNorm_nonneg_hh (fun x ↦ blSqrt lam • blBShiftGrad hq hlam (mihlinBlCoef j)
              (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x) (pQ3 q) μHs3
            have hn2 := lpNorm_nonneg_hh (blBShiftHess hq hlam (mihlinBlCoef j)
              (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) (rowHess_memLp hD2U 2)) (pQ3 q) μHs3
            linarith only [this, hn1, hn2]
      _ = 27 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U) := by simp; ring
  have hV_g : lpNorm (fun x ↦ blSqrt lam • blCorrVGrad hq hlam hU hDU x) (pQ3 q) μHs3 ≤
      81 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U) := by
    have hrew : (fun x ↦ blSqrt lam • blCorrVGrad hq hlam hU hDU x) =
        fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
          blSqrt lam * blCorrVGrad hq hlam hU hDU x jk := funext fun x ↦ by ext jk; simp
    rw [hrew]
    calc _ ≤ ∑ jk : Fin 3 × Fin 3,
            lpNorm (fun x ↦ blSqrt lam * blCorrVGrad hq hlam hU hDU x jk) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun jk ↦
            ((EuclideanSpace.proj (𝕜 := ℂ) jk).comp_memLp'
              (blCorrVGrad_memLp hq hlam hU hDU)).const_mul (blSqrt lam)
      _ ≤ ∑ _jk : Fin 3 × Fin 3, (9 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U)) :=
          Finset.sum_le_sum fun ⟨j, k⟩ _ ↦ by
            dsimp only [blCorrVGrad, WithLp.ofLp_toLp]
            have hc : lpNorm (fun x ↦ blSqrt lam * blBShiftGrad hq hlam (mihlinBlCoef j)
                (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x k) (pQ3 q) μHs3 ≤
                lpNorm (fun x ↦ blSqrt lam • blBShiftGrad hq hlam (mihlinBlCoef j)
                  (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x) (pQ3 q) μHs3 :=
              lpNorm_coord_le_hh ((blBShiftGrad_memLp hq hlam (mihlinBlCoef j) (vecCoord_memLp hU 2)
                (rowGrad_memLp hDU 2)).const_smul (blSqrt lam)) k
            have := hBV j
            have hn1 := lpNorm_nonneg_hh (fun x ↦ lam * blBShift hq hlam (mihlinBlCoef j)
              (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x) (pQ3 q) μHs3
            have hn2 := lpNorm_nonneg_hh (blBShiftHess hq hlam (mihlinBlCoef j)
              (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) (rowHess_memLp hD2U 2)) (pQ3 q) μHs3
            linarith only [hc, this, hn1, hn2]
      _ = 81 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U) := by simp; ring
  have hV_h : lpNorm (blCorrVHess hq hlam hU hDU hD2U) (pQ3 q) μHs3 ≤
      243 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U) := by
    calc _ ≤ ∑ jkl : Fin 3 × Fin 3 × Fin 3,
            lpNorm (fun x ↦ blCorrVHess hq hlam hU hDU hD2U x jkl) (pQ3 q) μHs3 :=
          lpNorm_toLp_le_sum_hh hq fun jkl ↦
            (EuclideanSpace.proj (𝕜 := ℂ) jkl).comp_memLp' (blCorrVHess_memLp hq hlam hU hDU hD2U)
      _ ≤ ∑ _jkl : Fin 3 × Fin 3 × Fin 3, (9 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U)) :=
          Finset.sum_le_sum fun ⟨j, k, l⟩ _ ↦ by
            dsimp only [blCorrVHess, WithLp.ofLp_toLp]
            have hc := lpNorm_coord_le_hh (blBShiftHess_memLp hq hlam (mihlinBlCoef j)
              (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) (rowHess_memLp hD2U 2)) (k, l)
            have := hBV j
            have hn1 := lpNorm_nonneg_hh (fun x ↦ lam * blBShift hq hlam (mihlinBlCoef j)
              (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x) (pQ3 q) μHs3
            have hn2 := lpNorm_nonneg_hh (fun x ↦ blSqrt lam • blBShiftGrad hq hlam (mihlinBlCoef j)
              (vecCoord_memLp hU 2) (rowGrad_memLp hDU 2) x) (pQ3 q) μHs3
            linarith only [hc, this, hn1, hn2]
      _ = 243 * C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U) := by simp; ring
  have hcc : 0 ≤ (blConstCoef : ℝ) := blConstCoef.coe_nonneg
  have hS : 0 ≤ NU + NDU + ND2U := by linarith only [hNU, hNDU, hND2U]
  have hC1_S : 0 ≤ C₁ * (NU + NDU + ND2U) := mul_nonneg hC₁.le hS
  have hC1_cc_S : 0 ≤ C₁ * (blConstCoef : ℝ) * (NU + NDU + ND2U) :=
    mul_nonneg (mul_nonneg hC₁.le hcc) hS
  dsimp only [NU, NDU, ND2U] at hW1_u hW1_g hW1_h hV_u hV_g hV_h hC1_S hC1_cc_S
  linarith only [hW1_u, hW1_g, hW1_h, hV_u, hV_g, hV_h, hC1_S, hC1_cc_S]

private lemma lpNorm_add4_le {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 1 < q)
    {f₁ f₂ f₃ f₄ : Euclid3 → E}
    (hf₁ : MemLp f₁ (pQ3 q) μHs3) (hf₂ : MemLp f₂ (pQ3 q) μHs3)
    (hf₃ : MemLp f₃ (pQ3 q) μHs3) (hf₄ : MemLp f₄ (pQ3 q) μHs3) :
    lpNorm (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) (pQ3 q) μHs3 ≤
      lpNorm f₁ (pQ3 q) μHs3 + lpNorm f₂ (pQ3 q) μHs3 +
      lpNorm f₃ (pQ3 q) μHs3 + lpNorm f₄ (pQ3 q) μHs3 := by
  calc _ ≤ lpNorm (fun x ↦ f₁ x + f₂ x + f₃ x) (pQ3 q) μHs3 + lpNorm f₄ (pQ3 q) μHs3 :=
        lpNorm_add_le_hh hq ((hf₁.add hf₂).add hf₃) hf₄
    _ ≤ (lpNorm (fun x ↦ f₁ x + f₂ x) (pQ3 q) μHs3 + lpNorm f₃ (pQ3 q) μHs3) +
          lpNorm f₄ (pQ3 q) μHs3 := by
        gcongr; exact lpNorm_add_le_hh hq (hf₁.add hf₂) hf₃
    _ ≤ ((lpNorm f₁ (pQ3 q) μHs3 + lpNorm f₂ (pQ3 q) μHs3) + lpNorm f₃ (pQ3 q) μHs3) +
          lpNorm f₄ (pQ3 q) μHs3 := by
        gcongr; exact lpNorm_add_le_hh hq hf₁ hf₂

/-- $\lambda$-uniform $L^q$ resolvent estimate for the assembled half-space Stokes corrector
$(W, DW, D^2 W, DQ)$. -/
theorem exists_blCorr_lpNorm_le {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℂ} (hlam : 0 < lam.re)
        {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
        (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3)
        (hD2U : MemLp D2U (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3)
        (_hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U),
        lpNorm (fun x ↦ lam • blCorr hq hlam hU hDU hG x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • blCorrGrad hq hlam hU hDU x) (pQ3 q) μHs3 +
        lpNorm (blCorrHess hq hlam hU hDU hD2U) (pQ3 q) μHs3 +
        lpNorm (blCorrPresGrad hq hlam hU hDU hD2U hG) (pQ3 q) μHs3 ≤
        C * (lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3 +
          lpNorm (fun x ↦ lam • G x) (pQ3 q) μHs3 +
          lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 +
          lpNorm D2U (pQ3 q) μHs3) := by
  obtain ⟨C₁, hC₁, hB⟩ := exists_blBShift_lpNorm_le hq
  obtain ⟨C₂, hC₂, hH⟩ := exists_blHarm_lpNorm_le hq
  obtain ⟨C₃, hC₃, hC⟩ := exists_blCoupled_lpNorm_le hq
  refine ⟨400 * C₁ * ((blConstCoef : ℝ) + 1) + C₂ + C₃, by positivity,
    fun {lam} hlam {U DU D2U G} hU hDU hD2U hG hhessU ↦ ?_⟩
  have h12 := blCorrW1_V_lpNorm_le hq hC₁ hB hlam hU hDU hD2U
  have h3 := hH lam hU hDU hD2U hG
  have h4 := hC hlam hDU hD2U hhessU
  have hW_tri : lpNorm (fun x ↦ lam • blCorr hq hlam hU hDU hG x) (pQ3 q) μHs3 ≤
      lpNorm (fun x ↦ lam • blCorrW1 hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ lam • blCorrV hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ lam • blHarm hq hU hG x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ lam • blCoupled hq hlam hDU x) (pQ3 q) μHs3 := by
    have hrew : (fun x ↦ lam • blCorr hq hlam hU hDU hG x) = fun x ↦
        lam • blCorrW1 hq hlam hU hDU x + lam • blCorrV hq hlam hU hDU x +
        lam • blHarm hq hU hG x + lam • blCoupled hq hlam hDU x :=
      funext fun x ↦ by simp only [blCorr_apply, smul_add]
    rw [hrew]
    exact lpNorm_add4_le hq ((blCorrW1_memLp hq hlam hU hDU).const_smul lam)
      ((blCorrV_memLp hq hlam hU hDU).const_smul lam)
      ((blHarm_memLp hq hU hG).const_smul lam)
      ((blCoupled_memLp hq hlam hDU).const_smul lam)
  have hG_tri : lpNorm (fun x ↦ blSqrt lam • blCorrGrad hq hlam hU hDU x) (pQ3 q) μHs3 ≤
      lpNorm (fun x ↦ blSqrt lam • blCorrW1Grad hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ blSqrt lam • blCorrVGrad hq hlam hU hDU x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ blSqrt lam • blHarmGrad hq hDU x) (pQ3 q) μHs3 +
      lpNorm (fun x ↦ blSqrt lam • blCoupledGrad hq hlam hDU x) (pQ3 q) μHs3 := by
    have hrew : (fun x ↦ blSqrt lam • blCorrGrad hq hlam hU hDU x) = fun x ↦
        blSqrt lam • blCorrW1Grad hq hlam hU hDU x + blSqrt lam • blCorrVGrad hq hlam hU hDU x +
        blSqrt lam • blHarmGrad hq hDU x + blSqrt lam • blCoupledGrad hq hlam hDU x :=
      funext fun x ↦ by simp only [blCorrGrad_apply, smul_add]
    rw [hrew]
    exact lpNorm_add4_le hq ((blCorrW1Grad_memLp hq hlam hU hDU).const_smul (blSqrt lam))
      ((blCorrVGrad_memLp hq hlam hU hDU).const_smul (blSqrt lam))
      ((blHarmGrad_memLp hq hDU).const_smul (blSqrt lam))
      ((blCoupledGrad_memLp hq hlam hDU).const_smul (blSqrt lam))
  have hH_tri : lpNorm (blCorrHess hq hlam hU hDU hD2U) (pQ3 q) μHs3 ≤
      lpNorm (blCorrW1Hess hq hlam hU hDU hD2U) (pQ3 q) μHs3 +
      lpNorm (blCorrVHess hq hlam hU hDU hD2U) (pQ3 q) μHs3 +
      lpNorm (blHarmHess hq hD2U) (pQ3 q) μHs3 +
      lpNorm (blCoupledHess hq hlam hDU hD2U) (pQ3 q) μHs3 := by
    rw [show blCorrHess hq hlam hU hDU hD2U = fun x ↦
        blCorrW1Hess hq hlam hU hDU hD2U x + blCorrVHess hq hlam hU hDU hD2U x +
        blHarmHess hq hD2U x + blCoupledHess hq hlam hDU hD2U x from
      funext fun x ↦ blCorrHess_apply hq hlam hU hDU hD2U x]
    exact lpNorm_add4_le hq (blCorrW1Hess_memLp hq hlam hU hDU hD2U)
      (blCorrVHess_memLp hq hlam hU hDU hD2U) (blHarmHess_memLp hq hD2U)
      (blCoupledHess_memLp hq hlam hDU hD2U)
  have hQ_tri : lpNorm (blCorrPresGrad hq hlam hU hDU hD2U hG) (pQ3 q) μHs3 ≤
      lpNorm (blHarmPresGrad hq lam hU hG) (pQ3 q) μHs3 +
      lpNorm (blCoupledPresGrad hq hlam hDU hD2U) (pQ3 q) μHs3 := by
    rw [show blCorrPresGrad hq hlam hU hDU hD2U hG = fun x ↦
        blHarmPresGrad hq lam hU hG x + blCoupledPresGrad hq hlam hDU hD2U x from
      funext fun x ↦ blCorrPresGrad_apply hq hlam hU hDU hD2U hG x]
    exact lpNorm_add_le_hh hq (blHarmPresGrad_memLp hq lam hU hG)
      (blCoupledPresGrad_memLp hq hlam hDU hD2U)
  have hNU := lpNorm_nonneg_hh (fun x ↦ lam • U x) (pQ3 q) μHs3
  have hNG := lpNorm_nonneg_hh (fun x ↦ lam • G x) (pQ3 q) μHs3
  have hNDU := lpNorm_nonneg_hh (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3
  have hND2U := lpNorm_nonneg_hh D2U (pQ3 q) μHs3
  have hcc : 0 ≤ (blConstCoef : ℝ) := blConstCoef.coe_nonneg
  have hge1 : 360 * C₁ * ((blConstCoef : ℝ) + 1) *
      (lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 + lpNorm D2U (pQ3 q) μHs3) ≤
      400 * C₁ * ((blConstCoef : ℝ) + 1) *
      (lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3 + lpNorm (fun x ↦ lam • G x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 + lpNorm D2U (pQ3 q) μHs3) :=
    mul_le_mul (by nlinarith only [hC₁, hcc]) (by linarith only [hNG])
      (by linarith only [hNU, hNDU, hND2U]) (by positivity)
  have hge3 : C₃ * (lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 + lpNorm D2U (pQ3 q) μHs3) ≤
      C₃ * (lpNorm (fun x ↦ lam • U x) (pQ3 q) μHs3 + lpNorm (fun x ↦ lam • G x) (pQ3 q) μHs3 +
        lpNorm (fun x ↦ blSqrt lam • DU x) (pQ3 q) μHs3 + lpNorm D2U (pQ3 q) μHs3) :=
    mul_le_mul_of_nonneg_left (by linarith only [hNU, hNG]) hC₃.le
  linarith only [hW_tri, hG_tri, hH_tri, hQ_tri, h12, h3, h4, hge1, hge3]

/-- $L^q$–$L^r$ compatibility of the assembled half-space Stokes corrector. -/
lemma blCorr_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hUq : MemLp U (pQ3 q) μHs3) (hDUq : MemLp DU (pQ3 q) μHs3)
    (hD2Uq : MemLp D2U (pQ3 q) μHs3) (hGq : MemLp G (pQ3 q) μHs3)
    (hUr : MemLp U (pQ3 r) μHs3) (hDUr : MemLp DU (pQ3 r) μHs3)
    (hD2Ur : MemLp D2U (pQ3 r) μHs3) (hGr : MemLp G (pQ3 r) μHs3) :
    blCorr hq hlam hUq hDUq hGq =ᵐ[μHs3] blCorr hr hlam hUr hDUr hGr ∧
    blCorrGrad hq hlam hUq hDUq =ᵐ[μHs3] blCorrGrad hr hlam hUr hDUr ∧
    blCorrHess hq hlam hUq hDUq hD2Uq =ᵐ[μHs3] blCorrHess hr hlam hUr hDUr hD2Ur ∧
    blCorrPresGrad hq hlam hUq hDUq hD2Uq hGq =ᵐ[μHs3]
      blCorrPresGrad hr hlam hUr hDUr hD2Ur hGr := by
  have hB1 (j : Fin 3) := blBShift_compat hq hr hlam mihlinOne
    (vecCoord_memLp hUq j) (rowGrad_memLp hDUq j) (rowHess_memLp hD2Uq j)
    (vecCoord_memLp hUr j) (rowGrad_memLp hDUr j) (rowHess_memLp hD2Ur j)
  have hBV (j : Fin 3) := blBShift_compat hq hr hlam (mihlinBlCoef j)
    (vecCoord_memLp hUq 2) (rowGrad_memLp hDUq 2) (rowHess_memLp hD2Uq 2)
    (vecCoord_memLp hUr 2) (rowGrad_memLp hDUr 2) (rowHess_memLp hD2Ur 2)
  have hH := blHarm_compat hq hr lam hUq hDUq hD2Uq hGq hUr hDUr hD2Ur hGr
  have hC := blCoupled_compat hq hr hlam hDUq hD2Uq hDUr hD2Ur
  have hW1 : blCorrW1 hq hlam hUq hDUq =ᵐ[μHs3] blCorrW1 hr hlam hUr hDUr :=
    (ae_all_iff.mpr fun j ↦ (hB1 j).1).mono fun x hx ↦ by ext j; exact hx j
  have hV : blCorrV hq hlam hUq hDUq =ᵐ[μHs3] blCorrV hr hlam hUr hDUr :=
    (ae_all_iff.mpr fun j ↦ (hBV j).1).mono fun x hx ↦ by ext j; exact hx j
  have hW1g : blCorrW1Grad hq hlam hUq hDUq =ᵐ[μHs3] blCorrW1Grad hr hlam hUr hDUr :=
    (ae_all_iff.mpr fun j ↦ (hB1 j).2.1).mono fun x hx ↦ by
      ext ⟨j, k⟩; exact congrArg (fun v : Vec3C ↦ v k) (hx j)
  have hVg : blCorrVGrad hq hlam hUq hDUq =ᵐ[μHs3] blCorrVGrad hr hlam hUr hDUr :=
    (ae_all_iff.mpr fun j ↦ (hBV j).2.1).mono fun x hx ↦ by
      ext ⟨j, k⟩; exact congrArg (fun v : Vec3C ↦ v k) (hx j)
  have hW1h : blCorrW1Hess hq hlam hUq hDUq hD2Uq =ᵐ[μHs3] blCorrW1Hess hr hlam hUr hDUr hD2Ur :=
    (ae_all_iff.mpr fun j ↦ (hB1 j).2.2).mono fun x hx ↦ by
      ext ⟨j, k, l⟩; exact congrArg (fun m : Mat3C ↦ m (k, l)) (hx j)
  have hVh : blCorrVHess hq hlam hUq hDUq hD2Uq =ᵐ[μHs3] blCorrVHess hr hlam hUr hDUr hD2Ur :=
    (ae_all_iff.mpr fun j ↦ (hBV j).2.2).mono fun x hx ↦ by
      ext ⟨j, k, l⟩; exact congrArg (fun m : Mat3C ↦ m (k, l)) (hx j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hW1, hV, hH.1, hC.1] with x e1 e2 e3 e4
    simp only [blCorr_apply, e1, e2, e3, e4]
  · filter_upwards [hW1g, hVg, hH.2.1, hC.2.1] with x e1 e2 e3 e4
    simp only [blCorrGrad_apply, e1, e2, e3, e4]
  · filter_upwards [hW1h, hVh, hH.2.2.1, hC.2.2.1] with x e1 e2 e3 e4
    simp only [blCorrHess_apply, e1, e2, e3, e4]
  · filter_upwards [hH.2.2.2, hC.2.2.2] with x e1 e2
    simp only [blCorrPresGrad_apply, e1, e2]

end CorrectorAssembly

end TauCeti.PDE

end
