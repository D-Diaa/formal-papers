module

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.SummationByParts.LeFlochFlux

/-!
# Semi-Discrete TeCNO Entropy-Stable Schemes, MUSCL, and ENO Sign Preservation

Reusable finite-difference infrastructure for high-order entropy-stable TeCNO schemes
built from LeFloch entropy-conservative stencil fluxes and sign-preserving scaled entropy
reconstructions:

1. **Sign preservation and cell entropy dissipation**:
   general `IsSignPreserving` predicate on scalar interface reconstructions, pointwise cell
   entropy dissipation identity `cell_entropy_diss_eq`, and inequality `cell_entropy_diss_nonpos`.
2. **TeCNO entropy-stable numerical fluxes (1D & 2D)**:
   scaled entropy-variable dissipation `tecnoDissVec`, TeCNO flux `tecnoFlux`, paired numerical
   entropy flux `tecnoEntropyFlux`, nonnegativity pairing `tecnoDissVec_dotProduct_nonneg`,
   1D and 2D semi-discrete TeCNO entropy inequalities (`hasDerivAt_entropy_1d_es_le`,
   `hasDerivAt_entropy_2d_es_le`), and periodic total entropy decay.
3. **Constructive uniform-grid MUSCL and ENO sign preservation**:
   MUSCL sign-preserving theorem (`muscl_isSignPreserving`) via `SlopeLimiter`, and arbitrary-order
   uniform-grid undivided differences `undivDiff`, ENO stencil selector `enoStencilStart`, Newton
   interpolant `newtonPolyEval` (`newtonPolyEval_grid`), left/right face reconstructions
   `enoReconLeft` / `enoReconRight`, zero-jump continuity `enoReconLeft_eq_enoReconRight_of_eq`,
   and the general-order Fjordholm–Mishra–Tadmor sign-preserving theorem `eno_isSignPreserving`.
4. **Examples and counterexamples**:
   inviscid Burgers 3rd-order ENO TeCNO entropy inequality and failure of `IsSignPreserving` for
   unlimited central-quadratic reconstruction.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `IsSignPreserving`, `isSignPreserving_def`,
  `isSignPreserving_iff`, `cell_entropy_diss_eq`, `cell_entropy_diss_nonpos`, `tecnoDissVec`,
  `tecnoDissVec_def`, `tecnoFlux`, `tecnoFlux_def`, `tecnoEntropyFlux`, `tecnoEntropyFlux_def`,
  `tecnoDissVec_zero_lam`, `tecnoFlux_zero_lam`, `tecnoEntropyFlux_zero_lam`,
  `tecnoDissVec_dotProduct_nonneg`, `hasDerivAt_entropy_1d_es_le`,
  `hasDerivAt_entropy_2d_es_le`, `deriv_totalEntropy_1d_es_periodic_le`, `muscl_isSignPreserving`,
  `undivDiff`, `undivDiff_zero`, `undivDiff_succ`, `undivDiff_neg`, `enoStep`, `enoStep_def`,
  `enoStencilStart`, `enoStencilStart_zero`, `enoStencilStart_succ`, `enoStencilStart_neg`,
  `newtonPolyEval`, `newtonPolyEval_def`, `newtonPolyEval_one`, `newtonPolyEval_neg`,
  `newtonPolyEval_succ_sub`, `newtonPolyEval_grid`, `enoReconLeft`, `enoReconLeft_def`,
  `enoReconRight`, `enoReconRight_def`, `eno_isSignPreserving`,
  `enoReconLeft_eq_enoReconRight_of_eq`, `burgers_tecno_eno3_entropy_le`,
  `not_isSignPreserving_centralQuad`.
-/

open scoped Matrix

namespace NumericalAnalysis.SummationByParts

/-! ### 1. TeCNO Entropy Dissipation and 1D/2D Semi-Discrete Entropy Stability -/

section TecnoStability

variable {m : ℕ}

/-- Scalar interface sign-preserving property: at every interface `i + 1/2`, the reconstructed
interface jump `reconLeft v (i + 1) - reconRight v i` agrees in sign with `v (i + 1) - v i`. -/
@[expose] public def IsSignPreserving (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ) : Prop :=
  ∀ (v : ℤ → ℝ) (i : ℤ),
    0 ≤ (v (i + 1) - v i) * (reconLeft v (i + 1) - reconRight v i)

/-- Definitional characterization of `IsSignPreserving`. -/
public theorem isSignPreserving_def (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ) :
    IsSignPreserving reconLeft reconRight =
      (∀ (v : ℤ → ℝ) (i : ℤ),
        0 ≤ (v (i + 1) - v i) * (reconLeft v (i + 1) - reconRight v i)) :=
  rfl

/-- Equivalence characterization of `IsSignPreserving`. -/
public theorem isSignPreserving_iff (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ) :
    IsSignPreserving reconLeft reconRight ↔
      ∀ (v : ℤ → ℝ) (i : ℤ),
        0 ≤ (v (i + 1) - v i) * (reconLeft v (i + 1) - reconRight v i) :=
  Iff.rfl

/-- Exact cell-by-cell algebraic entropy dissipation identity for any dissipative perturbation
`d : ℤ → Fin m → ℝ` of an interface flux `Ftilde` paired with numerical entropy flux
`Fhat i = FtildeEnt i - (1/2) * (Vbar i ⬝ᵥ d i)` where `Vbar i = (1/2) • (V (i+1) + V i)`. -/
public theorem cell_entropy_diss_eq (V Ftilde d : ℤ → Fin m → ℝ) (FtildeEnt : ℤ → ℝ) (i : ℤ)
    (hEC : V i ⬝ᵥ (Ftilde i - Ftilde (i - 1)) = FtildeEnt i - FtildeEnt (i - 1)) :
    let F := fun k ↦ Ftilde k - (1 / 2 : ℝ) • d k
    let Fhat := fun k ↦ FtildeEnt k - (1 / 2 : ℝ) * (((1 / 2 : ℝ) • (V (k + 1) + V k)) ⬝ᵥ d k)
    V i ⬝ᵥ (-(F i - F (i - 1))) + (Fhat i - Fhat (i - 1)) =
      -((1 / 4 : ℝ) * ((V (i + 1) - V i) ⬝ᵥ d i + (V i - V (i - 1)) ⬝ᵥ d (i - 1))) := by
  dsimp only
  simp only [neg_sub, sub_sub_sub_comm, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    add_dotProduct, sub_dotProduct, smul_eq_mul, sub_add_cancel]
  have hEC' : V i ⬝ᵥ Ftilde i - V i ⬝ᵥ Ftilde (i - 1) = FtildeEnt i - FtildeEnt (i - 1) := by
    rwa [← dotProduct_sub]
  linarith

/-- Nonpositivity of cell entropy dissipation when `(V (k + 1) - V k) ⬝ᵥ d k ≥ 0` at every
interface. -/
public theorem cell_entropy_diss_nonpos (V Ftilde d : ℤ → Fin m → ℝ) (FtildeEnt : ℤ → ℝ) (i : ℤ)
    (hEC : V i ⬝ᵥ (Ftilde i - Ftilde (i - 1)) = FtildeEnt i - FtildeEnt (i - 1))
    (hd : ∀ k : ℤ, 0 ≤ (V (k + 1) - V k) ⬝ᵥ d k) :
    let F := fun k ↦ Ftilde k - (1 / 2 : ℝ) • d k
    let Fhat := fun k ↦ FtildeEnt k - (1 / 2 : ℝ) * (((1 / 2 : ℝ) • (V (k + 1) + V k)) ⬝ᵥ d k)
    V i ⬝ᵥ (-(F i - F (i - 1))) + (Fhat i - Fhat (i - 1)) ≤ 0 := by
  dsimp only
  rw [cell_entropy_diss_eq V Ftilde d FtildeEnt i hEC]
  have hdm : 0 ≤ (V i - V (i - 1)) ⬝ᵥ d (i - 1) := by
    simpa [sub_add_cancel] using hd (i - 1)
  linarith [hd i, hdm]

/-- TeCNO dissipation vector using scaled entropy variables `(R i)ᵀ *ᵥ w (u k)`,
diagonal dissipation weights `lam i`, and back-transformation `(R i)ᵀ⁻¹`. -/
noncomputable def tecnoDissVec (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lam : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ) : Fin m → ℝ :=
  let vScal : ℤ → Fin m → ℝ := fun k ↦ (R i)ᵀ *ᵥ w (u k)
  let jumpV : Fin m → ℝ := ((R i)ᵀ)⁻¹ *ᵥ
    fun c ↦ reconLeft (fun k ↦ vScal k c) (i + 1) - reconRight (fun k ↦ vScal k c) i
  (R i * Matrix.diagonal (lam i) * (R i)ᵀ) *ᵥ jumpV

/-- Definitional unfolding of `tecnoDissVec`. -/
theorem tecnoDissVec_def (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lam : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    tecnoDissVec reconLeft reconRight w R lam u i =
      (R i * Matrix.diagonal (lam i) * (R i)ᵀ) *ᵥ (((R i)ᵀ)⁻¹ *ᵥ
        fun c ↦ reconLeft (fun k ↦ ((R i)ᵀ *ᵥ w (u k)) c) (i + 1) -
          reconRight (fun k ↦ ((R i)ᵀ *ᵥ w (u k)) c) i) :=
  rfl

/-- Vanishing dissipation weights yield zero `tecnoDissVec`. -/
@[simp]
theorem tecnoDissVec_zero_lam (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (u : ℤ → Fin m → ℝ) (i : ℤ) :
    tecnoDissVec reconLeft reconRight w R (fun _ _ ↦ 0) u i = 0 := by
  simp [tecnoDissVec_def]

/-- TeCNO high-order entropy-stable numerical flux:
`stencilFlux fEC wts u i - (1/2) • D_{i+1/2} *ᵥ (Vtilde^-_{i+1} - Vtilde^+_i)`. -/
noncomputable def tecnoFlux {p : ℕ} (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (wts : Fin p → ℝ) (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lam : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ) : Fin m → ℝ :=
  stencilFlux fEC wts u i - (1 / 2 : ℝ) • tecnoDissVec reconLeft reconRight w R lam u i

/-- Definitional unfolding of `tecnoFlux`. -/
theorem tecnoFlux_def {p : ℕ} (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (wts : Fin p → ℝ) (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lam : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    tecnoFlux fEC wts reconLeft reconRight w R lam u i =
      stencilFlux fEC wts u i - (1 / 2 : ℝ) • tecnoDissVec reconLeft reconRight w R lam u i :=
  rfl

/-- With zero dissipation weights, `tecnoFlux` reduces to the LeFloch EC stencil flux. -/
@[simp]
theorem tecnoFlux_zero_lam {p : ℕ} (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (wts : Fin p → ℝ) (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (u : ℤ → Fin m → ℝ) (i : ℤ) :
    tecnoFlux fEC wts reconLeft reconRight w R (fun _ _ ↦ 0) u i = stencilFlux fEC wts u i := by
  simp [tecnoFlux_def]

/-- Consistent numerical entropy flux paired with `tecnoFlux`. -/
noncomputable def tecnoEntropyFlux {p : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (wts : Fin p → ℝ)
    (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lam : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ) : ℝ :=
  tadmorEntropyFlux f F w fEC wts u i -
    (1 / 2 : ℝ) * (((1 / 2 : ℝ) • (w (u (i + 1)) + w (u i))) ⬝ᵥ
      tecnoDissVec reconLeft reconRight w R lam u i)

/-- Definitional unfolding of `tecnoEntropyFlux`. -/
theorem tecnoEntropyFlux_def {p : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (wts : Fin p → ℝ)
    (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lam : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ) :
    tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam u i =
      tadmorEntropyFlux f F w fEC wts u i -
        (1 / 2 : ℝ) * (((1 / 2 : ℝ) • (w (u (i + 1)) + w (u i))) ⬝ᵥ
          tecnoDissVec reconLeft reconRight w R lam u i) :=
  rfl

/-- With zero dissipation weights, `tecnoEntropyFlux` reduces to `tadmorEntropyFlux`. -/
@[simp]
theorem tecnoEntropyFlux_zero_lam {p : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (wts : Fin p → ℝ)
    (reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (u : ℤ → Fin m → ℝ) (i : ℤ) :
    tecnoEntropyFlux f F w fEC wts reconLeft reconRight R (fun _ _ ↦ 0) u i =
      tadmorEntropyFlux f F w fEC wts u i := by
  simp [tecnoEntropyFlux_def]

/-- Under invertibility of `(R i)ᵀ` (`IsUnit (R i).det`), `lam ≥ 0`, and `IsSignPreserving`,
the TeCNO dissipation pairing `(w(u_{i+1}) - w(u_i)) ⬝ᵥ tecnoDissVec ... i` is nonnegative. -/
theorem tecnoDissVec_dotProduct_nonneg {reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ}
    (hSP : IsSignPreserving reconLeft reconRight)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (R : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lam : ℤ → Fin m → ℝ) (u : ℤ → Fin m → ℝ) (i : ℤ)
    (hR : IsUnit (R i).det) (hlam : ∀ c : Fin m, 0 ≤ lam i c) :
    0 ≤ (w (u (i + 1)) - w (u i)) ⬝ᵥ tecnoDissVec reconLeft reconRight w R lam u i := by
  have hRT : IsUnit ((R i)ᵀ).det := by simpa [Matrix.det_transpose] using hR
  rw [tecnoDissVec_def, Matrix.mulVec_mulVec, Matrix.mul_assoc (R i * Matrix.diagonal (lam i)),
    Matrix.mul_nonsing_inv _ hRT, Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_sub]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  have hpair := hSP (fun k ↦ ((R i)ᵀ *ᵥ w (u k)) c) i
  have hmul : (((R i)ᵀ *ᵥ w (u (i + 1))) c - ((R i)ᵀ *ᵥ w (u i)) c) *
      (lam i c *
        (reconLeft (fun k ↦ ((R i)ᵀ *ᵥ w (u k)) c) (i + 1) -
          reconRight (fun k ↦ ((R i)ᵀ *ᵥ w (u k)) c) i)) =
      lam i c *
        ((((R i)ᵀ *ᵥ w (u (i + 1))) c - ((R i)ᵀ *ᵥ w (u i)) c) *
          (reconLeft (fun k ↦ ((R i)ᵀ *ᵥ w (u k)) c) (i + 1) -
            reconRight (fun k ↦ ((R i)ᵀ *ᵥ w (u k)) c) i)) := by ring
  rw [hmul]
  exact mul_nonneg (hlam c) hpair

/-- Semi-discrete 1D TeCNO pointwise cell entropy inequality. -/
theorem hasDerivAt_entropy_1d_es_le {Ω : Set (Fin m → ℝ)} {p : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {S : (Fin m → ℝ) → ℝ} (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    (wts : Fin p → ℝ) {reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ}
    (hSP : IsSignPreserving reconLeft reconRight)
    (R : ℤ → Matrix (Fin m) (Fin m) ℝ) (lam : ℤ → Fin m → ℝ)
    (hR : ∀ k : ℤ, IsUnit (R k).det) (hlam : ∀ k : ℤ, ∀ c : Fin m, 0 ≤ lam k c)
    {u s : ℝ → ℤ → Fin m → ℝ} {t dx : ℝ} (hdx : 0 < dx) {i : ℤ}
    (hu_mem : ∀ j : ℤ, u t j ∈ Ω) (hS_diff : DifferentiableAt ℝ S (u t i))
    (hw_grad : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v)
    (hode : HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (tecnoFlux fEC wts reconLeft reconRight w R lam (u t) i -
          tecnoFlux fEC wts reconLeft reconRight w R lam (u t) (i - 1)) + s t i) t)
    (hs_orth : w (u t i) ⬝ᵥ s t i = 0) :
    deriv (fun τ ↦ S (u τ i)) t +
        dx⁻¹ * (tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) i -
          tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) (i - 1)) ≤ 0 := by
  have hcomp := hasDerivAt_comp_of_gradient hode hS_diff hw_grad
  rw [hcomp.deriv, dotProduct_add, dotProduct_smul, smul_eq_mul, hs_orth, add_zero]
  have hcell := cell_entropy_diss_nonpos (fun k ↦ w (u t k))
    (fun k ↦ stencilFlux fEC wts (u t) k)
    (fun k ↦ tecnoDissVec reconLeft reconRight w R lam (u t) k)
    (fun k ↦ tadmorEntropyFlux f F w fEC wts (u t) k) i
    (dotProduct_stencilFlux_sub_prev hEC wts hu_mem i)
    (fun k ↦ tecnoDissVec_dotProduct_nonneg hSP w R lam (u t) k (hR k) (hlam k))
  simp_rw [← tecnoFlux_def fEC wts reconLeft reconRight w R lam (u t),
    ← tecnoEntropyFlux_def f F w fEC wts reconLeft reconRight R lam (u t)] at hcell
  have hrw :
      dx⁻¹ * (w (u t i) ⬝ᵥ -(tecnoFlux fEC wts reconLeft reconRight w R lam (u t) i -
          tecnoFlux fEC wts reconLeft reconRight w R lam (u t) (i - 1))) +
        dx⁻¹ * (tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) i -
          tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) (i - 1)) =
        dx⁻¹ * (w (u t i) ⬝ᵥ -(tecnoFlux fEC wts reconLeft reconRight w R lam (u t) i -
            tecnoFlux fEC wts reconLeft reconRight w R lam (u t) (i - 1)) +
          (tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) i -
            tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) (i - 1))) := by ring
  have hlhs :
      dx⁻¹ * (w (u t i) ⬝ᵥ -(tecnoFlux fEC wts reconLeft reconRight w R lam (u t) i -
          tecnoFlux fEC wts reconLeft reconRight w R lam (u t) (i - 1))) =
        -(dx⁻¹) * (w (u t i) ⬝ᵥ (tecnoFlux fEC wts reconLeft reconRight w R lam (u t) i -
          tecnoFlux fEC wts reconLeft reconRight w R lam (u t) (i - 1))) := by
    rw [dotProduct_neg]; ring
  rw [← hlhs, hrw]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hdx).le hcell

/-- Semi-discrete 1D periodic global entropy decay over `Finset.Ico 0 N`. -/
theorem deriv_totalEntropy_1d_es_periodic_le {Ω : Set (Fin m → ℝ)} {p : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {S : (Fin m → ℝ) → ℝ} (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    (wts : Fin p → ℝ) {reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ}
    (hSP : IsSignPreserving reconLeft reconRight)
    (R : ℤ → Matrix (Fin m) (Fin m) ℝ) (lam : ℤ → Fin m → ℝ)
    (hR : ∀ k : ℤ, IsUnit (R k).det) (hlam : ∀ k : ℤ, ∀ c : Fin m, 0 ≤ lam k c)
    {u s : ℝ → ℤ → Fin m → ℝ} {t dx : ℝ} (hdx : 0 < dx) (N : ℕ)
    (hu_mem : ∀ j : ℤ, u t j ∈ Ω)
    (hS_diff : ∀ i ∈ Finset.Ico (0 : ℤ) N, DifferentiableAt ℝ S (u t i))
    (hw_grad : ∀ i ∈ Finset.Ico (0 : ℤ) N, ∀ v : Fin m → ℝ,
      fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v)
    (hu_diff : ∀ i ∈ Finset.Ico (0 : ℤ) N, DifferentiableAt ℝ (fun τ ↦ u τ i) t)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) N, HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (tecnoFlux fEC wts reconLeft reconRight w R lam (u t) i -
          tecnoFlux fEC wts reconLeft reconRight w R lam (u t) (i - 1)) + s t i) t)
    (hs_orth : ∀ i ∈ Finset.Ico (0 : ℤ) N, w (u t i) ⬝ᵥ s t i = 0)
    (hFper : tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) (N - 1) =
      tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) (-1)) :
    deriv (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) N, S (u τ i)) t ≤ 0 := by
  have hS_t_diff : ∀ i ∈ Finset.Ico (0 : ℤ) N, DifferentiableAt ℝ (fun τ ↦ S (u τ i)) t :=
    fun i hi ↦ (hS_diff i hi).comp t (hu_diff i hi)
  rw [deriv_fun_sum hS_t_diff]
  have hsum_le : ∑ i ∈ Finset.Ico (0 : ℤ) N,
      (deriv (fun τ ↦ S (u τ i)) t + dx⁻¹ *
        (tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) i -
          tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) (i - 1))) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ hasDerivAt_entropy_1d_es_le hEC wts hSP R lam hR hlam hdx
      hu_mem (hS_diff i hi) (hw_grad i hi) (hode i hi) (hs_orth i hi)
  have hflux_zero : ∑ i ∈ Finset.Ico (0 : ℤ) N, dx⁻¹ *
      (tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) i -
        tecnoEntropyFlux f F w fEC wts reconLeft reconRight R lam (u t) (i - 1)) = 0 := by
    rw [← Finset.mul_sum, sum_stencil_sub_prev_periodic _ N hFper, mul_zero]
  rw [Finset.sum_add_distrib, hflux_zero, add_zero] at hsum_le
  exact hsum_le

/-- Semi-discrete 2D TeCNO pointwise cell entropy inequality. -/
theorem hasDerivAt_entropy_2d_es_le {Ω : Set (Fin m → ℝ)} {px py : ℕ}
    {fx fy : (Fin m → ℝ) → (Fin m → ℝ)} {Fx Fy : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fECx fECy : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {S : (Fin m → ℝ) → ℝ}
    (hECx : IsEntropyConservativeFlux Ω fx Fx w fECx)
    (hECy : IsEntropyConservativeFlux Ω fy Fy w fECy)
    (wtsx : Fin px → ℝ) (wtsy : Fin py → ℝ)
    {reconLeft reconRight : (ℤ → ℝ) → ℤ → ℝ} (hSP : IsSignPreserving reconLeft reconRight)
    (Rx Ry : ℤ → ℤ → Matrix (Fin m) (Fin m) ℝ)
    (lamx lamy : ℤ → ℤ → Fin m → ℝ)
    (hRx : ∀ a b : ℤ, IsUnit (Rx a b).det) (hRy : ∀ a b : ℤ, IsUnit (Ry a b).det)
    (hlamx : ∀ a b : ℤ, ∀ c : Fin m, 0 ≤ lamx a b c)
    (hlamy : ∀ a b : ℤ, ∀ c : Fin m, 0 ≤ lamy a b c)
    {u s : ℝ → ℤ → ℤ → Fin m → ℝ} {t dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) {i j : ℤ}
    (hu_mem : ∀ a b : ℤ, u t a b ∈ Ω) (hS_diff : DifferentiableAt ℝ S (u t i j))
    (hw_grad : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i j) v = w (u t i j) ⬝ᵥ v)
    (hode : HasDerivAt (fun τ ↦ u τ i j)
      (-(dx⁻¹) • (tecnoFlux fECx wtsx reconLeft reconRight w (fun a ↦ Rx a j) (fun a ↦ lamx a j)
            (fun a ↦ u t a j) i -
          tecnoFlux fECx wtsx reconLeft reconRight w (fun a ↦ Rx a j) (fun a ↦ lamx a j)
            (fun a ↦ u t a j) (i - 1)) -
        (dy⁻¹) • (tecnoFlux fECy wtsy reconLeft reconRight w (Ry i) (lamy i) (u t i) j -
          tecnoFlux fECy wtsy reconLeft reconRight w (Ry i) (lamy i) (u t i) (j - 1)) +
        s t i j) t)
    (hs_orth : w (u t i j) ⬝ᵥ s t i j = 0) :
    deriv (fun τ ↦ S (u τ i j)) t +
        dx⁻¹ * (tecnoEntropyFlux fx Fx w fECx wtsx reconLeft reconRight
            (fun a ↦ Rx a j) (fun a ↦ lamx a j) (fun a ↦ u t a j) i -
          tecnoEntropyFlux fx Fx w fECx wtsx reconLeft reconRight
            (fun a ↦ Rx a j) (fun a ↦ lamx a j) (fun a ↦ u t a j) (i - 1)) +
        dy⁻¹ * (tecnoEntropyFlux fy Fy w fECy wtsy reconLeft reconRight
            (Ry i) (lamy i) (u t i) j -
          tecnoEntropyFlux fy Fy w fECy wtsy reconLeft reconRight
            (Ry i) (lamy i) (u t i) (j - 1)) ≤ 0 := by
  have hcomp := hasDerivAt_comp_of_gradient hode hS_diff hw_grad
  rw [hcomp.deriv, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hs_orth, add_zero]
  have hcellX := cell_entropy_diss_nonpos (fun a ↦ w (u t a j))
    (fun a ↦ stencilFlux fECx wtsx (fun p ↦ u t p j) a)
    (fun a ↦ tecnoDissVec reconLeft reconRight w (fun p ↦ Rx p j) (fun p ↦ lamx p j)
      (fun p ↦ u t p j) a)
    (fun a ↦ tadmorEntropyFlux fx Fx w fECx wtsx (fun p ↦ u t p j) a) i
    (dotProduct_stencilFlux_sub_prev hECx wtsx (fun a ↦ hu_mem a j) i)
    (fun a ↦ tecnoDissVec_dotProduct_nonneg hSP w (fun p ↦ Rx p j) (fun p ↦ lamx p j)
      (fun p ↦ u t p j) a (hRx a j) (hlamx a j))
  have hcellY := cell_entropy_diss_nonpos (fun b ↦ w (u t i b))
    (fun b ↦ stencilFlux fECy wtsy (u t i) b)
    (fun b ↦ tecnoDissVec reconLeft reconRight w (Ry i) (lamy i) (u t i) b)
    (fun b ↦ tadmorEntropyFlux fy Fy w fECy wtsy (u t i) b) j
    (dotProduct_stencilFlux_sub_prev hECy wtsy (fun b ↦ hu_mem i b) j)
    (fun b ↦ tecnoDissVec_dotProduct_nonneg hSP w (Ry i) (lamy i) (u t i) b (hRy i b) (hlamy i b))
  simp_rw [← tecnoFlux_def fECx wtsx reconLeft reconRight w (fun p ↦ Rx p j) (fun p ↦ lamx p j)
      (fun p ↦ u t p j),
    ← tecnoEntropyFlux_def fx Fx w fECx wtsx reconLeft reconRight
      (fun p ↦ Rx p j) (fun p ↦ lamx p j) (fun p ↦ u t p j)] at hcellX
  simp_rw [← tecnoFlux_def fECy wtsy reconLeft reconRight w (Ry i) (lamy i) (u t i),
    ← tecnoEntropyFlux_def fy Fy w fECy wtsy reconLeft reconRight
      (Ry i) (lamy i) (u t i)] at hcellY
  have hx0 : dx⁻¹ * (w (u t i j) ⬝ᵥ -(tecnoFlux fECx wtsx reconLeft reconRight w
        (fun a ↦ Rx a j) (fun a ↦ lamx a j) (fun a ↦ u t a j) i -
      tecnoFlux fECx wtsx reconLeft reconRight w (fun a ↦ Rx a j) (fun a ↦ lamx a j)
        (fun a ↦ u t a j) (i - 1)) +
      (tecnoEntropyFlux fx Fx w fECx wtsx reconLeft reconRight (fun a ↦ Rx a j) (fun a ↦ lamx a j)
        (fun a ↦ u t a j) i -
      tecnoEntropyFlux fx Fx w fECx wtsx reconLeft reconRight (fun a ↦ Rx a j) (fun a ↦ lamx a j)
        (fun a ↦ u t a j) (i - 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hdx).le hcellX
  have hy0 : dy⁻¹ * (w (u t i j) ⬝ᵥ -(tecnoFlux fECy wtsy reconLeft reconRight w
        (Ry i) (lamy i) (u t i) j -
      tecnoFlux fECy wtsy reconLeft reconRight w (Ry i) (lamy i) (u t i) (j - 1)) +
      (tecnoEntropyFlux fy Fy w fECy wtsy reconLeft reconRight (Ry i) (lamy i) (u t i) j -
      tecnoEntropyFlux fy Fy w fECy wtsy reconLeft reconRight (Ry i) (lamy i) (u t i) (j - 1))) ≤
      0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hdy).le hcellY
  simp only [dotProduct_neg] at hx0 hy0
  linarith

end TecnoStability

/-! ### 2. MUSCL Sign Preservation and Constructive Arbitrary-Order ENO Reconstruction -/

section MUSCLAndENO

open NumericalAnalysis.FiniteVolume

/-- Second-order MUSCL reconstruction with `minmod` slope limiter satisfies `IsSignPreserving`.
-/
theorem muscl_isSignPreserving :
    IsSignPreserving
      (fun v i ↦ musclLeftPlus (v (i - 1)) (v i) (v (i + 1)))
      (fun v i ↦ musclRightMinus (v (i - 1)) (v i) (v (i + 1))) := by
  intro v i
  have hL := musclRightMinus_mem_uIcc_midpoint (v (i - 1)) (v i) (v (i + 1))
  have hR := musclLeftPlus_mem_uIcc_midpoint (v i) (v (i + 1)) (v (i + 2))
  simp only [show (i + 1 : ℤ) - 1 = i by ring, show (i + 1 : ℤ) + 1 = i + 2 by ring]
  rcases le_total (v i) (v (i + 1)) with hle | hle
  · have hL_ub : musclRightMinus (v (i - 1)) (v i) (v (i + 1)) ≤ (v i + v (i + 1)) / 2 :=
      hL.2.trans (max_le (by linarith) le_rfl)
    have hR_lb : (v i + v (i + 1)) / 2 ≤ musclLeftPlus (v i) (v (i + 1)) (v (i + 2)) :=
      le_trans (le_min (by linarith) le_rfl) hR.1
    exact mul_nonneg (sub_nonneg.mpr hle) (by linarith)
  · have hL_lb : (v i + v (i + 1)) / 2 ≤ musclRightMinus (v (i - 1)) (v i) (v (i + 1)) :=
      le_trans (le_min (by linarith) le_rfl) hL.1
    have hR_ub : musclLeftPlus (v i) (v (i + 1)) (v (i + 2)) ≤ (v i + v (i + 1)) / 2 :=
      hR.2.trans (max_le (by linarith) le_rfl)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (by linarith)

/-- Undivided forward difference of order `r` starting at cell `j` on a uniform grid:
`undivDiff v 0 j = v j`, `undivDiff v (r + 1) j = undivDiff v r (j + 1) - undivDiff v r j`. -/
def undivDiff (v : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, j => v j
  | r + 1, j => undivDiff v r (j + 1) - undivDiff v r j

/-- Zeroth undivided difference equals point value `v j`. -/
@[simp, grind =]
theorem undivDiff_zero (v : ℤ → ℝ) (j : ℤ) : undivDiff v 0 j = v j :=
  rfl

/-- Recurrence relation for `(r + 1)`-th undivided forward differences. -/
@[simp, grind =]
theorem undivDiff_succ (v : ℤ → ℝ) (r : ℕ) (j : ℤ) :
    undivDiff v (r + 1) j = undivDiff v r (j + 1) - undivDiff v r j :=
  rfl

/-- Oddness of undivided forward differences under negation of `v`. -/
theorem undivDiff_neg (v : ℤ → ℝ) (r : ℕ) (j : ℤ) :
    undivDiff (fun k ↦ -v k) r j = -undivDiff v r j := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp [undivDiff_succ, ih]; ring

/-- One-step ENO stencil extension: shifts the left endpoint `l` by `-1` iff
`|undivDiff v (r + 1) (l - 1)| < |undivDiff v (r + 1) l|`. -/
noncomputable def enoStep (v : ℤ → ℝ) (r : ℕ) (l : ℤ) : ℤ :=
  if |undivDiff v (r + 1) (l - 1)| < |undivDiff v (r + 1) l| then l - 1 else l

/-- Definitional unfolding of `enoStep`. -/
theorem enoStep_def (v : ℤ → ℝ) (r : ℕ) (l : ℤ) :
    enoStep v r l =
      if |undivDiff v (r + 1) (l - 1)| < |undivDiff v (r + 1) l| then l - 1 else l :=
  rfl

/-- Starting cell index of the `k`-point ENO stencil associated with cell `i`:
after `r` extensions (`r = k - 1` for `k ≥ 1`), returns the left endpoint `l`. -/
noncomputable def enoStencilStart (v : ℤ → ℝ) (i : ℤ) : ℕ → ℤ
  | 0 => i
  | r + 1 => enoStep v r (enoStencilStart v i r)

/-- Single-cell ENO stencil starts at `i`. -/
@[simp, grind =]
theorem enoStencilStart_zero (v : ℤ → ℝ) (i : ℤ) : enoStencilStart v i 0 = i :=
  rfl

/-- Inductive step of `enoStencilStart`. -/
@[simp, grind =]
theorem enoStencilStart_succ (v : ℤ → ℝ) (i : ℤ) (r : ℕ) :
    enoStencilStart v i (r + 1) = enoStep v r (enoStencilStart v i r) :=
  rfl

/-- Invariance of the ENO stencil choice under negation of `v`. -/
theorem enoStencilStart_neg (v : ℤ → ℝ) (i : ℤ) (r : ℕ) :
    enoStencilStart (fun k ↦ -v k) i r = enoStencilStart v i r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [enoStencilStart_succ, enoStep, undivDiff_neg, abs_neg, ih]

private lemma enoStencilStart_bounds (v : ℤ → ℝ) (i : ℤ) (r : ℕ) :
    enoStencilStart v i r ≤ i ∧ i ≤ enoStencilStart v i r + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [enoStencilStart_succ, enoStep_def]
    split_ifs <;> refine ⟨by omega, by push_cast; omega⟩

/-- Newton interpolating polynomial evaluation at `x : ℝ` using the `k`-point uniform stencil
`{l, l + 1, ..., l + k - 1}`:
`∑ r ∈ range k, (undivDiff v r l / r!) * ∏ s ∈ range r, (x - (l + s))`. -/
noncomputable def newtonPolyEval (v : ℤ → ℝ) (l : ℤ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range k,
    (undivDiff v r l / (Nat.factorial r : ℝ)) * ∏ s ∈ Finset.range r, (x - ((l : ℝ) + s))

/-- Definitional unfolding of `newtonPolyEval`. -/
theorem newtonPolyEval_def (v : ℤ → ℝ) (l : ℤ) (k : ℕ) (x : ℝ) :
    newtonPolyEval v l k x =
      ∑ r ∈ Finset.range k,
        (undivDiff v r l / (Nat.factorial r : ℝ)) * ∏ s ∈ Finset.range r, (x - ((l : ℝ) + s)) :=
  rfl

/-- First-order Newton evaluation reduces to constant `v l`. -/
@[simp, grind =]
theorem newtonPolyEval_one (v : ℤ → ℝ) (l : ℤ) (x : ℝ) : newtonPolyEval v l 1 x = v l := by
  simp [newtonPolyEval]

/-- Linearity of Newton evaluation under negation of `v`. -/
theorem newtonPolyEval_neg (v : ℤ → ℝ) (l : ℤ) (k : ℕ) (x : ℝ) :
    newtonPolyEval (fun j ↦ -v j) l k x = -newtonPolyEval v l k x := by
  simp only [newtonPolyEval_def, undivDiff_neg, neg_div, neg_mul, Finset.sum_neg_distrib]

/-- Adjacent-stencil Newton difference identity:
`Q_{l+1}^{(k)}(x) - Q_l^{(k)}(x) = (undivDiff v k l / (k - 1)!) * ∏_{m=1}^{k-1} (x - (l + m))`.
-/
theorem newtonPolyEval_succ_sub (v : ℤ → ℝ) (l : ℤ) (k : ℕ) (x : ℝ) :
    newtonPolyEval v (l + 1) (k + 1) x - newtonPolyEval v l (k + 1) x =
      (undivDiff v (k + 1) l / (Nat.factorial k : ℝ)) *
        ∏ m ∈ Finset.range k, (x - ((l : ℝ) + (m + 1))) := by
  induction k with
  | zero =>
    simp [newtonPolyEval]
  | succ k ih =>
    have hp1 : newtonPolyEval v (l + 1) (k + 1 + 1) x = newtonPolyEval v (l + 1) (k + 1) x +
        (undivDiff v (k + 1) (l + 1) / (Nat.factorial (k + 1) : ℝ)) *
          ∏ s ∈ Finset.range (k + 1), (x - ((↑(l + 1) : ℝ) + s)) := by
      rw [newtonPolyEval_def, newtonPolyEval_def, Finset.sum_range_succ]
    have hp0 : newtonPolyEval v l (k + 1 + 1) x = newtonPolyEval v l (k + 1) x +
        (undivDiff v (k + 1) l / (Nat.factorial (k + 1) : ℝ)) *
          ∏ s ∈ Finset.range (k + 1), (x - ((l : ℝ) + s)) := by
      rw [newtonPolyEval_def, newtonPolyEval_def, Finset.sum_range_succ]
    have hsplit_R :
        newtonPolyEval v (l + 1) (k + 1 + 1) x - newtonPolyEval v l (k + 1 + 1) x =
          (newtonPolyEval v (l + 1) (k + 1) x - newtonPolyEval v l (k + 1) x) +
            ((undivDiff v (k + 1) (l + 1) / (Nat.factorial (k + 1) : ℝ)) *
                ∏ s ∈ Finset.range (k + 1), (x - ((↑(l + 1) : ℝ) + s)) -
              (undivDiff v (k + 1) l / (Nat.factorial (k + 1) : ℝ)) *
                ∏ s ∈ Finset.range (k + 1), (x - ((l : ℝ) + s))) := by
      rw [hp1, hp0]
      ring
    have hprod_R :
        ∏ s ∈ Finset.range (k + 1), (x - ((↑(l + 1) : ℝ) + s)) =
          (x - ((l : ℝ) + (k + 1))) * ∏ m ∈ Finset.range k, (x - ((l : ℝ) + (m + 1))) := by
      rw [Finset.prod_range_succ, mul_comm]
      congr 1
      · push_cast; ring
      · refine Finset.prod_congr rfl fun m _ ↦ ?_
        push_cast; ring
    have hprod_L :
        ∏ s ∈ Finset.range (k + 1), (x - ((l : ℝ) + s)) =
          (x - (l : ℝ)) * ∏ m ∈ Finset.range k, (x - ((l : ℝ) + (m + 1))) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun m _ ↦ ?_
        push_cast; ring
    have hprod_goal :
        ∏ m ∈ Finset.range (k + 1), (x - ((l : ℝ) + (m + 1))) =
          (x - ((l : ℝ) + (k + 1))) * ∏ m ∈ Finset.range k, (x - ((l : ℝ) + (m + 1))) := by
      rw [Finset.prod_range_succ, mul_comm]
    rw [hsplit_R, ih, hprod_R, hprod_L, hprod_goal, undivDiff_succ v (k + 1) l]
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfk1 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    rw [hfk1]
    field_simp [hfk, show (k : ℝ) + 1 ≠ 0 by positivity]
    ring

private lemma prod_range_sub_eq_factorial (n : ℕ) :
    ∏ s ∈ Finset.range n, ((n : ℝ) - s) = (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have heq : ∏ x ∈ Finset.range n, ((n : ℝ) + 1 - ((x : ℝ) + 1)) =
        ∏ x ∈ Finset.range n, ((n : ℝ) - x) :=
      Finset.prod_congr rfl fun x _ ↦ by ring
    rw [sub_zero, heq, ih, mul_comm]

/-- Interpolation exactness: `newtonPolyEval v l k` reproduces `v` at all nodes `l + m` (`m < k`).
-/
theorem newtonPolyEval_grid (v : ℤ → ℝ) (l : ℤ) :
    ∀ k m : ℕ, m < k → newtonPolyEval v l k (l + m : ℤ) = v (l + m) := by
  intro k
  induction k generalizing l with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
  | succ k ih =>
    intro m hm
    by_cases hm_lt : m < k
    · have htop : newtonPolyEval v l (k + 1) (l + m : ℤ) = newtonPolyEval v l k (l + m : ℤ) +
          (undivDiff v k l / (Nat.factorial k : ℝ)) *
            ∏ s ∈ Finset.range k, (((l + m : ℤ) : ℝ) - ((l : ℝ) + s)) := by
        rw [newtonPolyEval_def, newtonPolyEval_def, Finset.sum_range_succ]
      have hprod0 : ∏ s ∈ Finset.range k, (((l + m : ℤ) : ℝ) - ((l : ℝ) + s)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hm_lt) (by push_cast; ring)
      rw [htop, hprod0, mul_zero, add_zero]
      exact ih l m hm_lt
    · have hmk : m = k := by omega
      subst hmk
      cases m with
      | zero => simp
      | succ r =>
        have htop :
            newtonPolyEval v l (r + 1 + 1) (l + (r + 1 : ℕ) : ℤ) =
              newtonPolyEval v l (r + 1) (l + (r + 1 : ℕ) : ℤ) +
                (undivDiff v (r + 1) l / (Nat.factorial (r + 1) : ℝ)) *
                  ∏ s ∈ Finset.range (r + 1), (((l + (r + 1 : ℕ) : ℤ) : ℝ) - ((l : ℝ) + s)) := by
          rw [newtonPolyEval_def, newtonPolyEval_def, Finset.sum_range_succ]
        have hprod1 :
            ∏ s ∈ Finset.range (r + 1), (((l + (r + 1 : ℕ) : ℤ) : ℝ) - ((l : ℝ) + s)) =
              (Nat.factorial (r + 1) : ℝ) := by
          simpa [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
            add_sub_add_left_eq_sub] using prod_range_sub_eq_factorial (r + 1)
        have hfk1 : (Nat.factorial (r + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
        rw [hprod1, div_mul_cancel₀ _ hfk1] at htop
        have hadj := newtonPolyEval_succ_sub v l r (l + (r + 1 : ℕ) : ℤ)
        have hprod2 :
            ∏ j ∈ Finset.range r, (((l + (r + 1 : ℕ) : ℤ) : ℝ) - ((l : ℝ) + (j + 1))) =
              (Nat.factorial r : ℝ) := by
          have heq : ∏ j ∈ Finset.range r, (((l + (r + 1 : ℕ) : ℤ) : ℝ) - ((l : ℝ) + (j + 1))) =
              ∏ j ∈ Finset.range r, ((r : ℝ) - j) :=
            Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
          rw [heq, prod_range_sub_eq_factorial r]
        have hfr : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        rw [hprod2, div_mul_cancel₀ _ hfr] at hadj
        have hshift : (l + (r + 1 : ℕ) : ℤ) = (l + 1) + r := by omega
        have hih := ih (l + 1) r (Nat.lt_succ_self r)
        rw [htop, show newtonPolyEval v l (r + 1) (l + (r + 1 : ℕ) : ℤ) + undivDiff v (r + 1) l =
          newtonPolyEval v (l + 1) (r + 1) (l + (r + 1 : ℕ) : ℤ) by linarith, hshift]
        exact hih

/-- Left cell-interface ENO reconstruction of order `k` (`k ≥ 1`, degree `k - 1` polynomial on the
`k`-point ENO stencil evaluated at `i - 1/2`). -/
noncomputable def enoReconLeft (k : ℕ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  newtonPolyEval v (enoStencilStart v i (k - 1)) k ((i : ℝ) - 1 / 2)

/-- Definitional unfolding of `enoReconLeft`. -/
theorem enoReconLeft_def (k : ℕ) (v : ℤ → ℝ) (i : ℤ) :
    enoReconLeft k v i = newtonPolyEval v (enoStencilStart v i (k - 1)) k ((i : ℝ) - 1 / 2) :=
  rfl

/-- Right cell-interface ENO reconstruction of order `k` (`k ≥ 1`, degree `k - 1` polynomial on
the `k`-point ENO stencil evaluated at `i + 1/2`). -/
noncomputable def enoReconRight (k : ℕ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  newtonPolyEval v (enoStencilStart v i (k - 1)) k ((i : ℝ) + 1 / 2)

/-- Definitional unfolding of `enoReconRight`. -/
theorem enoReconRight_def (k : ℕ) (v : ℤ → ℝ) (i : ℤ) :
    enoReconRight k v i = newtonPolyEval v (enoStencilStart v i (k - 1)) k ((i : ℝ) + 1 / 2) :=
  rfl

private lemma eno_step_sign_invariant (v : ℤ → ℝ) (i : ℤ) (hv : 0 ≤ v (i + 1) - v i) :
    ∀ r : ℕ, enoStencilStart v i r ≤ enoStencilStart v (i + 1) r ∧
      ∀ l : ℤ, enoStencilStart v i r ≤ l → l < enoStencilStart v (i + 1) r →
        0 ≤ (-1 : ℝ) ^ (l + r - i).toNat * undivDiff v (r + 1) l := by
  intro r
  induction r with
  | zero =>
    simp only [enoStencilStart_zero]
    refine ⟨by omega, fun l hl0 hl1 ↦ ?_⟩
    have hl : l = i := by omega
    subst hl
    simpa [undivDiff_succ, undivDiff_zero] using hv
  | succ r ih =>
    rcases ih with ⟨hle, hsign⟩
    have hstep_le : enoStencilStart v i (r + 1) ≤ enoStencilStart v (i + 1) (r + 1) := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · simp [enoStencilStart_succ, heq]
      · have hstep0 : enoStencilStart v i r - 1 ≤ enoStencilStart v i (r + 1) ∧
            enoStencilStart v i (r + 1) ≤ enoStencilStart v i r := by
          rw [enoStencilStart_succ, enoStep_def]; split_ifs <;> omega
        have hstep1 : enoStencilStart v (i + 1) r - 1 ≤ enoStencilStart v (i + 1) (r + 1) ∧
            enoStencilStart v (i + 1) (r + 1) ≤ enoStencilStart v (i + 1) r := by
          rw [enoStencilStart_succ, enoStep_def]; split_ifs <;> omega
        omega
    refine ⟨hstep_le, fun l hl0 hl1 ↦ ?_⟩
    set a := enoStencilStart v i r
    set b := enoStencilStart v (i + 1) r
    have hba_bounds := (enoStencilStart_bounds v i r).2
    have hbb_bounds := (enoStencilStart_bounds v (i + 1) r).1
    have hlt : a < b := by
      by_contra hcon
      have heq : a = b := le_antisymm hle (not_lt.mp hcon)
      have ha' : enoStencilStart v i (r + 1) = enoStencilStart v (i + 1) (r + 1) := by
        simp [enoStencilStart_succ, show enoStencilStart v i r = enoStencilStart v (i + 1) r
          from heq]
      omega
    have ha_step : enoStencilStart v i (r + 1) = a - 1 ∨ enoStencilStart v i (r + 1) = a := by
      rw [enoStencilStart_succ, enoStep_def]; split_ifs <;> simp [a]
    have hb_step : enoStencilStart v (i + 1) (r + 1) = b - 1 ∨
        enoStencilStart v (i + 1) (r + 1) = b := by
      rw [enoStencilStart_succ, enoStep_def]; split_ifs <;> simp [b]
    by_cases hl_lt : l < a
    · have hla : l = a - 1 := by omega
      have hleft : enoStencilStart v i (r + 1) = a - 1 := by omega
      have henoL : |undivDiff v (r + 1) (a - 1)| < |undivDiff v (r + 1) a| := by
        rw [enoStencilStart_succ, enoStep_def] at hleft
        split_ifs at hleft with hc
        · exact hc
        · change a = a - 1 at hleft; omega
      have ha_pos : 0 ≤ (-1 : ℝ) ^ (a + r - i).toNat * undivDiff v (r + 1) a :=
        hsign a le_rfl hlt
      have heno_abs : |undivDiff v (r + 1) a| =
          (-1 : ℝ) ^ (a + r - i).toNat * undivDiff v (r + 1) a := by
        rw [← abs_eq_self.mpr ha_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hpow_eq : (l + (r + 1 : ℕ) - i).toNat = (a + r - i).toNat := by
        congr 1; omega
      have hbound_neg : (-1 : ℝ) ^ (a + r - i).toNat * undivDiff v (r + 1) (a - 1) ≤
          |undivDiff v (r + 1) (a - 1)| := by
        have h := le_abs_self ((-1 : ℝ) ^ (a + r - i).toNat * undivDiff v (r + 1) (a - 1))
        simpa [abs_mul, abs_pow] using h
      rw [hpow_eq, hla, undivDiff_succ, sub_add_cancel, mul_sub]
      linarith [henoL, heno_abs, hbound_neg]
    · have hla : a ≤ l := not_lt.mp hl_lt
      by_cases hl_right : l + 1 < b
      · have hpow_succ : (l + (r + 1 : ℕ) - i).toNat = (l + r - i).toNat + 1 := by omega
        have hpow_next : (l + 1 + r - i).toNat = (l + r - i).toNat + 1 := by omega
        have hL := hsign l hla (by omega)
        have hR := hsign (l + 1) (by omega) hl_right
        rw [hpow_next] at hR
        rw [hpow_succ, undivDiff_succ, mul_sub]
        have hneg : (-1 : ℝ) ^ ((l + r - i).toNat + 1) * undivDiff v (r + 1) l =
            -((-1 : ℝ) ^ (l + r - i).toNat * undivDiff v (r + 1) l) := by
          rw [pow_succ, mul_neg_one, neg_mul]
        rw [hneg, sub_neg_eq_add]
        exact add_nonneg hR hL
      · have hlb : l = b - 1 := by omega
        have hright : enoStencilStart v (i + 1) (r + 1) = b := by omega
        have henoR : |undivDiff v (r + 1) b| ≤ |undivDiff v (r + 1) (b - 1)| := by
          rw [enoStencilStart_succ, enoStep_def] at hright
          split_ifs at hright with hc
          · change b - 1 = b at hright; omega
          · exact le_of_not_gt hc
        have hbm : 0 ≤ (-1 : ℝ) ^ (b - 1 + r - i).toNat * undivDiff v (r + 1) (b - 1) :=
          hsign (b - 1) (by omega) (by omega)
        have heno_abs : |undivDiff v (r + 1) (b - 1)| =
            (-1 : ℝ) ^ (b - 1 + r - i).toNat * undivDiff v (r + 1) (b - 1) := by
          rw [← abs_eq_self.mpr hbm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hpow_succ : (l + (r + 1 : ℕ) - i).toNat = (b - 1 + r - i).toNat + 1 := by omega
        have hbound_b :
            -|undivDiff v (r + 1) b| ≤
              (-1 : ℝ) ^ ((b - 1 + r - i).toNat + 1) * undivDiff v (r + 1) b := by
          have h := neg_abs_le ((-1 : ℝ) ^ ((b - 1 + r - i).toNat + 1) * undivDiff v (r + 1) b)
          simpa [abs_mul, abs_pow] using h
        rw [hpow_succ, hlb, undivDiff_succ, sub_add_cancel, mul_sub]
        have hneg : (-1 : ℝ) ^ ((b - 1 + r - i).toNat + 1) * undivDiff v (r + 1) (b - 1) =
            -((-1 : ℝ) ^ (b - 1 + r - i).toNat * undivDiff v (r + 1) (b - 1)) := by
          rw [pow_succ, mul_neg_one, neg_mul]
        rw [hneg, sub_neg_eq_add]
        linarith [henoR, heno_abs, hbound_b]

private lemma prod_half_sub_sign (i l : ℤ) (r : ℕ) (hl0 : l ≤ i) (hl1 : i ≤ l + r) :
    0 ≤ (-1 : ℝ) ^ (l + r - i).toNat *
      ∏ m ∈ Finset.range r, (((i : ℝ) + 1 / 2) - ((l : ℝ) + (m + 1))) := by
  let split : ℕ := (i - l).toNat
  have hsplit_le : split ≤ r := by omega
  have hpow_eq : (l + r - i).toNat = r - split := by omega
  have hsplit_eq : r = split + (r - split) := by omega
  rw [hpow_eq]
  conv_rhs =>
    rhs
    rw [hsplit_eq, Finset.prod_range_add]
  have hpos1 : 0 ≤ ∏ m ∈ Finset.range split, (((i : ℝ) + 1 / 2) - ((l : ℝ) + (m + 1))) := by
    refine Finset.prod_nonneg fun m hm ↦ ?_
    have hm_lt : m < split := Finset.mem_range.mp hm
    have hmi : (l : ℝ) + ((m : ℝ) + 1) ≤ i := by
      exact_mod_cast (by omega : l + (m + 1 : ℤ) ≤ i)
    linarith
  have hneg2 : 0 ≤ (-1 : ℝ) ^ (r - split) *
      ∏ k ∈ Finset.range (r - split), (((i : ℝ) + 1 / 2) - ((l : ℝ) + (↑(split + k) + 1))) := by
    rw [← Finset.card_range (r - split), ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_nonneg fun k _ ↦ ?_
    have hki : (i : ℝ) + 1 ≤ (l : ℝ) + (↑(split + k) + 1) := by
      exact_mod_cast (by omega : i + 1 ≤ l + (split + k + 1 : ℤ))
    linarith
  calc
    0 ≤ (∏ m ∈ Finset.range split, (((i : ℝ) + 1 / 2) - ((l : ℝ) + (m + 1)))) *
          ((-1 : ℝ) ^ (r - split) *
            ∏ k ∈ Finset.range (r - split),
              (((i : ℝ) + 1 / 2) - ((l : ℝ) + (↑(split + k) + 1)))) :=
        mul_nonneg hpos1 hneg2
    _ = (-1 : ℝ) ^ (r - split) *
          ((∏ m ∈ Finset.range split, (((i : ℝ) + 1 / 2) - ((l : ℝ) + (m + 1)))) *
            ∏ k ∈ Finset.range (r - split),
              (((i : ℝ) + 1 / 2) - ((l : ℝ) + (↑(split + k) + 1)))) := by ring

private lemma enoRecon_diff_nonneg_of_diff_nonneg (k : ℕ) (hk : 1 ≤ k) (v : ℤ → ℝ) (i : ℤ)
    (hv : 0 ≤ v (i + 1) - v i) :
    0 ≤ enoReconLeft k v (i + 1) - enoReconRight k v i := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  rw [enoReconLeft, enoReconRight]
  simp only [Nat.add_sub_cancel, Int.cast_add, Int.cast_one,
    show (i : ℝ) + 1 - 1 / 2 = (i : ℝ) + 1 / 2 by ring]
  obtain ⟨hle, hsign⟩ := eno_step_sign_invariant v i hv r
  let a := enoStencilStart v i r
  let b := enoStencilStart v (i + 1) r
  have ha_bounds := enoStencilStart_bounds v i r
  have hb_bounds := enoStencilStart_bounds v (i + 1) r
  have htelesc :
      newtonPolyEval v b (r + 1) ((i : ℝ) + 1 / 2) -
          newtonPolyEval v a (r + 1) ((i : ℝ) + 1 / 2) =
        ∑ l ∈ Finset.Ico a b,
          (newtonPolyEval v (l + 1) (r + 1) ((i : ℝ) + 1 / 2) -
            newtonPolyEval v l (r + 1) ((i : ℝ) + 1 / 2)) := by
    have hdiff : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    obtain ⟨n, hn⟩ := hdiff
    rw [hn]
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by push_cast; ring
      have hIco : Finset.Ico a (a + (n : ℤ) + 1) =
          insert (a + (n : ℤ)) (Finset.Ico a (a + (n : ℤ))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : a + (n : ℤ) ∉ Finset.Ico a (a + (n : ℤ)) := by simp
      rw [h1, hIco, Finset.sum_insert hnot, ← ih]
      ring
  change 0 ≤ newtonPolyEval v b (r + 1) ((i : ℝ) + 1 / 2) -
    newtonPolyEval v a (r + 1) ((i : ℝ) + 1 / 2)
  rw [htelesc]
  refine Finset.sum_nonneg fun l hl ↦ ?_
  rcases Finset.mem_Ico.mp hl with ⟨hal, hlb⟩
  rw [newtonPolyEval_succ_sub]
  have hs := hsign l hal hlb
  have hp := prod_half_sub_sign i l r (by omega) (by omega)
  have hprod_nonneg :
      0 ≤ undivDiff v (r + 1) l *
        ∏ m ∈ Finset.range r, (((i : ℝ) + 1 / 2) - ((l : ℝ) + (m + 1))) := by
    have heq : undivDiff v (r + 1) l *
          ∏ m ∈ Finset.range r, (((i : ℝ) + 1 / 2) - ((l : ℝ) + (m + 1))) =
        ((-1 : ℝ) ^ (l + r - i).toNat * undivDiff v (r + 1) l) *
          ((-1 : ℝ) ^ (l + r - i).toNat *
            ∏ m ∈ Finset.range r, (((i : ℝ) + 1 / 2) - ((l : ℝ) + (m + 1)))) := by
      rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [heq]
    exact mul_nonneg hs hp
  have hdiv : (undivDiff v (r + 1) l / (Nat.factorial r : ℝ)) *
        ∏ m ∈ Finset.range r, (((i : ℝ) + 1 / 2) - ((l : ℝ) + (m + 1))) =
      (undivDiff v (r + 1) l *
        ∏ m ∈ Finset.range r, (((i : ℝ) + 1 / 2) - ((l : ℝ) + (m + 1)))) /
          (Nat.factorial r : ℝ) := by ring
  rw [hdiv]
  exact div_nonneg hprod_nonneg (Nat.cast_nonneg _)

/-- Fjordholm–Mishra–Tadmor (2013) arbitrary-order uniform-grid ENO sign-preserving theorem:
for every reconstruction order `k ≥ 1`, `(enoReconLeft k, enoReconRight k)` is sign-preserving
on all grid functions `v : ℤ → ℝ`. -/
theorem eno_isSignPreserving {k : ℕ} (hk : 1 ≤ k) :
    IsSignPreserving (enoReconLeft k) (enoReconRight k) := by
  intro v i
  rcases le_total 0 (v (i + 1) - v i) with hv | hv
  · exact mul_nonneg hv (enoRecon_diff_nonneg_of_diff_nonneg k hk v i hv)
  · have hv_neg : 0 ≤ (-v (i + 1)) - (-v i) := by linarith
    have hdiff_neg := enoRecon_diff_nonneg_of_diff_nonneg k hk (fun j ↦ -v j) i hv_neg
    have hL : enoReconLeft k (fun j ↦ -v j) (i + 1) = -enoReconLeft k v (i + 1) := by
      simp [enoReconLeft, enoStencilStart_neg, newtonPolyEval_neg]
    have hR : enoReconRight k (fun j ↦ -v j) i = -enoReconRight k v i := by
      simp [enoReconRight, enoStencilStart_neg, newtonPolyEval_neg]
    rw [hL, hR] at hdiff_neg
    exact mul_nonneg_of_nonpos_of_nonpos hv (by linarith)

/-- Equality preservation at zero jumps: if `v (i + 1) = v i`, the `k`-th order ENO interface
reconstructions coincide at `i + 1/2`. -/
theorem enoReconLeft_eq_enoReconRight_of_eq {k : ℕ} (hk : 1 ≤ k) {v : ℤ → ℝ} {i : ℤ}
    (heq : v (i + 1) = v i) : enoReconLeft k v (i + 1) = enoReconRight k v i := by
  have hp : 0 ≤ enoReconLeft k v (i + 1) - enoReconRight k v i :=
    enoRecon_diff_nonneg_of_diff_nonneg k hk v i (by linarith)
  have hm := enoRecon_diff_nonneg_of_diff_nonneg k hk (fun j ↦ -v j) i (by linarith)
  have hL : enoReconLeft k (fun j ↦ -v j) (i + 1) = -enoReconLeft k v (i + 1) := by
    simp [enoReconLeft, enoStencilStart_neg, newtonPolyEval_neg]
  have hR : enoReconRight k (fun j ↦ -v j) i = -enoReconRight k v i := by
    simp [enoReconRight, enoStencilStart_neg, newtonPolyEval_neg]
  rw [hL, hR] at hm
  linarith

end MUSCLAndENO

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive TeCNO witness: 3rd-order ENO scalar reconstruction on Burgers' equation satisfies the
semi-discrete entropy inequality `≤ 0`. -/
theorem burgers_tecno_eno3_entropy_le (u : ℝ → ℤ → Fin 1 → ℝ) (t dx : ℝ) (hdx : 0 < dx) (i : ℤ)
    (hode : HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (tecnoFlux burgersECFlux leflochFourthWeights (enoReconLeft 3) (enoReconRight 3)
          id (fun _ ↦ 1) (fun _ _ ↦ 1) (u t) i -
        tecnoFlux burgersECFlux leflochFourthWeights (enoReconLeft 3) (enoReconRight 3)
          id (fun _ ↦ 1) (fun _ _ ↦ 1) (u t) (i - 1))) t) :
    deriv (fun τ ↦ burgersEntropy (u τ i)) t +
      dx⁻¹ * (tecnoEntropyFlux burgersFlux burgersEntropyFlux id burgersECFlux
          leflochFourthWeights (enoReconLeft 3) (enoReconRight 3) (fun _ ↦ 1) (fun _ _ ↦ 1)
          (u t) i -
        tecnoEntropyFlux burgersFlux burgersEntropyFlux id burgersECFlux
          leflochFourthWeights (enoReconLeft 3) (enoReconRight 3) (fun _ ↦ 1) (fun _ _ ↦ 1)
          (u t) (i - 1)) ≤ 0 := by
  have hode' : HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (tecnoFlux burgersECFlux leflochFourthWeights (enoReconLeft 3) (enoReconRight 3)
          id (fun _ ↦ 1) (fun _ _ ↦ 1) (u t) i -
        tecnoFlux burgersECFlux leflochFourthWeights (enoReconLeft 3) (enoReconRight 3)
          id (fun _ ↦ 1) (fun _ _ ↦ 1) (u t) (i - 1)) + 0) t := by
    simpa only [add_zero] using hode
  exact hasDerivAt_entropy_1d_es_le isEntropyConservativeFlux_burgersECFlux leflochFourthWeights
    (eno_isSignPreserving (by norm_num : 1 ≤ 3)) (fun _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ ↦ by simp) (fun _ _ ↦ zero_le_one) hdx (fun _ ↦ trivial)
    (hasFDerivAt_burgersEntropy _).differentiableAt (fun v ↦ fderiv_burgersEntropy (u t i) v)
    (s := fun _ _ _ ↦ 0) hode' (by simp)

/-- Negative sign-preservation witness: fixed unlimited central quadratic reconstruction violates
`IsSignPreserving`. -/
theorem not_isSignPreserving_centralQuad :
    ¬ IsSignPreserving
      (fun v i ↦ -(1 / 6 : ℝ) * v (i + 1) + (5 / 6 : ℝ) * v i + (1 / 3 : ℝ) * v (i - 1))
      (fun v i ↦ (1 / 3 : ℝ) * v (i + 1) + (5 / 6 : ℝ) * v i - (1 / 6 : ℝ) * v (i - 1)) := by
  intro hSP
  let v : ℤ → ℝ := fun j ↦ if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 20 else 0
  have h := hSP v 0
  simp only [v, show (0 : ℤ) + 1 = 1 by ring, show (1 : ℤ) + 1 = 2 by ring,
    show (1 : ℤ) - 1 = 0 by ring, show (0 : ℤ) - 1 = -1 by ring] at h
  norm_num at h

end Witnesses

end NumericalAnalysis.SummationByParts
