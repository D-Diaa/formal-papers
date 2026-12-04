module

public import PaperLib.Analysis.MeromorphicDifference.MatrixExponential
public import PaperLib.Analysis.MeromorphicDifference.MatrixSystem
import PaperLib.Analysis.MeromorphicDifference.EntireSystem
import PaperLib.Analysis.MeromorphicDifference.GaugeDesingularization
import PaperLib.Analysis.MeromorphicDifference.LocalFactorization

/-!
# Praagman's Fundamental Matrix Solution Theorem and Linear Closure of $\mathcal{M}(\mathbb{C})$

This module proves Praagman's fundamental matrix solution theorem over
`TauCeti.RiemannSurface.MeromorphicFunction ℂ` under standard Lean axioms, separated into two
sections:

1. **Rescaling, unconditional base cases, and sharpness obstructions**:
   rescaling equivalence reducing arbitrary nonzero step $c \neq 0$ to unit step $c = 1$;
   unconditional constant-matrix (`expMatrix`) and rational-diagonal (shifted Gamma) fundamental
   matrix solutions with a nonconstant $2 \times 2$ witness; and sharpness counterexamples for
   singular matrices, zero step $c = 0$, and the rational difference field $\mathbb{C}(X)$.
2. **Praagman's fundamental matrix solution theorem and structural consequences** (C. Praagman,
   *Compositio Math.* **59** (1986), 203–211, Theorem 2):
   universal unit-step solvability for invertible $m \times m$ meromorphic matrices (proved by
   global meromorphic gauge desingularization to an entire invertible system, horizontal-strip
   annular Cartan splitting, and Birkhoff exhaustion gluing), extended to arbitrary finite index
   sets and nonzero steps $c \neq 0$, sharp `↔ IsUnit A` characterization, companion fundamental
   solutions equal to their top-row Casorati matrix, linear difference closure of
   $(\mathcal{M}(\mathbb{C}), T_c)$, exact periodic-subfield kernel dimensions, global meromorphic
   antidifferences $\Delta_c y = b$, and inhomogeneous vector systems $T_c(v) = A v + b$.

## Main declarations

- Base cases and obstructions: `hasFundamentalMatrixSolution_shiftAlgEquiv_iff_one`,
  `hasFundamentalMatrixSolution_algebraMap_of_isUnit`,
  `hasFundamentalMatrixSolution_algebraMap_one_of_isUnit`,
  `hasFundamentalMatrixSolution_diagonal_rat`,
  `hasFundamentalMatrixSolution_diagonal_rat_of_ne_zero`,
  `hasFundamentalMatrixSolution_diagonal_ofPlaneRatFunc_of_ne_zero`,
  `hasFundamentalMatrixSolution_diagonal_ofPlaneRatFunc`,
  `exists_nontrivial_nonconst_hasFundamentalMatrixSolution`,
  `not_hasFundamentalMatrixSolution_of_not_isUnit`,
  `not_hasFundamentalMatrixSolution_diagonal_one_zero`,
  `not_hasFundamentalMatrixSolution_shiftAlgEquiv_zero`,
  `finite_ker_shiftEndAlgHom`,
  `not_hasFundamentalMatrixSolution_ratFunc`, `not_hasFundamentalMatrixSolution_ratFunc_one`.
- Main theorem: `TauCeti.RiemannSurface.MeromorphicFunction.praagman_fundamental_solution`.
- Corollaries:
  `hasFundamentalMatrixSolution_shiftAlgEquiv_one`, `exists_isUnit_shiftAlgEquiv_one`,
  `exists_generalLinearGroup_shiftAlgEquiv_one`,
  `hasFundamentalMatrixSolution_shiftAlgEquiv_one_iff_isUnit`,
  `hasFundamentalMatrixSolution_shiftAlgEquiv`, `exists_isUnit_shiftAlgEquiv`,
  `exists_generalLinearGroup_shiftAlgEquiv`,
  `hasFundamentalMatrixSolution_shiftAlgEquiv_iff_isUnit`,
  `exists_diffCompanionMatrix_fundamental`, `isLinearlyDifferenceClosed_shiftAlgEquiv`,
  `isLinearlyDifferenceClosed_shiftAlgEquiv_one`, `rank_ker_shiftEndAlgHom_eq`,
  `finrank_ker_shiftEndAlgHom_eq`, `finrank_ker_shiftEndAlgHom_eq_of_natDegree_eq`,
  `finrank_linearDiffKer_eq`, `exists_casorati_ne_zero_mem_linearDiffKer`,
  `exists_shiftEndAlgHom_eq`, `exists_ne_zero_shiftEndAlgHom_eq`, `exists_fwdDiffMap_eq`,
  `exists_shiftAlgEquiv_vec_eq_mulVec_add`.
-/

public noncomputable section

open Polynomial

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### 1. Under standard Lean axioms, rescaling transfer, unconditional base cases, and sharpness
obstructions -/

section StandardAxioms

/-- Rescaling transfer between an arbitrary nonzero step $c \in \mathbb{C} \setminus \{0\}$ and
the unit step $c = 1$: a matrix $A \in M_\iota(\mathcal{M}(\mathbb{C}))$ admits a fundamental
matrix solution under $T_c$ if and only if its rescaled matrix $R_c(A)$ admits one under $T_1$. -/
theorem hasFundamentalMatrixSolution_shiftAlgEquiv_iff_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    (A : Matrix ι ι (MeromorphicFunction ℂ)) :
    (shiftAlgEquiv c :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution A ↔
      (shiftAlgEquiv 1 :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution
        ((scaleAlgEquiv hc : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix A) := by
  have hcomm :
      ((scaleAlgEquiv hc).toRingEquiv : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).comp
          (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ) =
        (shiftAlgEquiv 1 : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).comp
          ((scaleAlgEquiv hc).toRingEquiv : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ) :=
    RingHom.ext fun f ↦ scaleAlgEquiv_shiftAlgEquiv hc f
  exact (RingHom.hasFundamentalMatrixSolution_iff_of_ringEquiv (scaleAlgEquiv hc).toRingEquiv
    hcomm A).symm

/-- Unconditional (under standard Lean axioms) constant-matrix solvability: for every nonzero step
  $c
\neq 0$ and every
invertible complex matrix $A \in \mathrm{GL}_\iota(\mathbb{C})$, the embedded constant matrix
admits an entire exponential fundamental matrix solution under $T_c$. -/
theorem hasFundamentalMatrixSolution_algebraMap_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    {A : Matrix ι ι ℂ} (hA : IsUnit A) :
    (shiftAlgEquiv c :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution
      (A.map (algebraMap ℂ (MeromorphicFunction ℂ))) := by
  obtain ⟨B, hB⟩ := exists_expMatrix_shiftAlgEquiv_eq hc hA
  exact ⟨expMatrix B, isUnit_expMatrix B, hB⟩

/-- Unconditional (under standard Lean axioms) unit-step constant-matrix solvability: every
invertible complex matrix
$A \in \mathrm{GL}_\iota(\mathbb{C})$ admits a fundamental matrix solution under $T_1$. -/
theorem hasFundamentalMatrixSolution_algebraMap_one_of_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsUnit A) :
    (shiftAlgEquiv 1 :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution
      (A.map (algebraMap ℂ (MeromorphicFunction ℂ))) :=
  hasFundamentalMatrixSolution_algebraMap_of_isUnit one_ne_zero hA

/-- Unconditional (under standard Lean axioms) unit-step solvability for diagonal rational matrices
$\mathrm{diag}(P_i(z_{\mathcal{M}}) / Q_i(z_{\mathcal{M}}))$ with nonzero complex polynomials
$P_i, Q_i \in \mathbb{C}[X] \setminus \{0\}$. -/
theorem hasFundamentalMatrixSolution_diagonal_rat
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : ι → ℂ[X]}
    (hP : ∀ i : ι, P i ≠ 0) (hQ : ∀ i : ι, Q i ≠ 0) :
    (shiftAlgEquiv 1 :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution
      (Matrix.diagonal fun i ↦
        Polynomial.aeval planeCoordinate (P i) / Polynomial.aeval planeCoordinate (Q i)) :=
  RingHom.hasFundamentalMatrixSolution_diagonal _ _ fun i ↦
    exists_unit_shiftAlgEquiv_one_eq_rat_mul (hP i) (hQ i)

/-- Unconditional (under standard Lean axioms) solvability at any nonzero step $c \neq 0$ for
diagonal rational
matrices $\mathrm{diag}(P_i(z_{\mathcal{M}}) / Q_i(z_{\mathcal{M}}))$ with nonzero complex
polynomials $P_i, Q_i \in \mathbb{C}[X] \setminus \{0\}$. -/
theorem hasFundamentalMatrixSolution_diagonal_rat_of_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0) {P Q : ι → ℂ[X]}
    (hP : ∀ i : ι, P i ≠ 0) (hQ : ∀ i : ι, Q i ≠ 0) :
    (shiftAlgEquiv c :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution
      (Matrix.diagonal fun i ↦
        Polynomial.aeval planeCoordinate (P i) / Polynomial.aeval planeCoordinate (Q i)) :=
  RingHom.hasFundamentalMatrixSolution_diagonal _ _ fun i ↦
    exists_unit_shiftAlgEquiv_eq_rat_mul hc (hP i) (hQ i)

/-- Unconditional (under standard Lean axioms) solvability at any nonzero step $c \neq 0$ for
diagonal matrices with
nonzero rational entries $\iota(R_i)$ ($R_i \in \mathbb{C}(X) \setminus \{0\}$). -/
theorem hasFundamentalMatrixSolution_diagonal_ofPlaneRatFunc_of_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    {R : ι → RatFunc ℂ} (hR : ∀ i : ι, R i ≠ 0) :
    (shiftAlgEquiv c :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution
      (Matrix.diagonal fun i ↦ ofPlaneRatFunc (R i)) :=
  RingHom.hasFundamentalMatrixSolution_diagonal _ _ fun i ↦
    exists_unit_shiftAlgEquiv_eq_ofPlaneRatFunc_mul hc (hR i)

/-- Unconditional (under standard Lean axioms) unit-step solvability for diagonal matrices with
nonzero rational
entries $\iota(R_i)$ ($R_i \in \mathbb{C}(X) \setminus \{0\}$). -/
theorem hasFundamentalMatrixSolution_diagonal_ofPlaneRatFunc
    {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → RatFunc ℂ} (hR : ∀ i : ι, R i ≠ 0) :
    (shiftAlgEquiv 1 :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution
      (Matrix.diagonal fun i ↦ ofPlaneRatFunc (R i)) :=
  hasFundamentalMatrixSolution_diagonal_ofPlaneRatFunc_of_ne_zero one_ne_zero hR

/-- Unconditional (under standard Lean axioms) non-vacuity witness: there exists a nonconstant
invertible
$2 \times 2$ matrix $A \neq 1$ over $\mathcal{M}(\mathbb{C})$ (explicitly
$\mathrm{diag}(z_{\mathcal{M}}, z_{\mathcal{M}} - 1)$, solved by
$\mathrm{diag}(\Gamma_{\mathcal{M}}, T_{-1}\Gamma_{\mathcal{M}})$) admitting a fundamental
matrix solution under $T_1$. -/
theorem exists_nontrivial_nonconst_hasFundamentalMatrixSolution :
    ∃ A : Matrix (Fin 2) (Fin 2) (MeromorphicFunction ℂ),
      IsUnit A ∧ A ≠ 1 ∧ A 0 0 ∉ Set.range (algebraMap ℂ (MeromorphicFunction ℂ)) ∧
        (shiftAlgEquiv 1 :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution A := by
  let A : Matrix (Fin 2) (Fin 2) (MeromorphicFunction ℂ) :=
    Matrix.diagonal ![planeCoordinate, planeCoordinate - 1]
  have hsol : (shiftAlgEquiv 1 :
      MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution A := by
    refine RingHom.hasFundamentalMatrixSolution_diagonal _ _ fun i ↦ ?_
    fin_cases i
    · exact ⟨Units.mk0 gamma gamma_ne_zero, by simp⟩
    · exact ⟨Units.mk0 (gammaShift 1) (gammaShift_ne_zero 1), by simp⟩
  have hnonconst : A 0 0 ∉ Set.range (algebraMap ℂ (MeromorphicFunction ℂ)) := by
    rintro ⟨w, hw⟩
    have h0 : algebraMap ℂ (MeromorphicFunction ℂ) w 0 = planeCoordinate 0 := by
      simpa [A] using congrArg (fun f : MeromorphicFunction ℂ ↦ f 0) hw
    have h1 : algebraMap ℂ (MeromorphicFunction ℂ) w 1 = planeCoordinate 1 := by
      simpa [A] using congrArg (fun f : MeromorphicFunction ℂ ↦ f 1) hw
    rw [coe_algebraMap, planeCoordinate_apply] at h0 h1
    have hw0 : w = 0 := OnePoint.coe_injective h0
    have hw1 : w = 1 := OnePoint.coe_injective h1
    exact zero_ne_one (hw0.symm.trans hw1)
  have hne1 : A ≠ 1 := fun h1 ↦ hnonconst ⟨1, by rw [h1]; simp⟩
  exact ⟨A, hsol.isUnit_of_field, hne1, hnonconst, hsol⟩

/-- Singularity obstruction (under standard Lean axioms): no singular matrix
$A \in M_\iota(\mathcal{M}(\mathbb{C})) \setminus \mathrm{GL}_\iota(\mathcal{M}(\mathbb{C}))$
admits a fundamental matrix solution under $T_c$ for any step $c \in \mathbb{C}$. -/
theorem not_hasFundamentalMatrixSolution_of_not_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ)
    {A : Matrix ι ι (MeromorphicFunction ℂ)} (hA : ¬ IsUnit A) :
    ¬ (shiftAlgEquiv c :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution A :=
  fun h ↦ hA h.isUnit_of_field

/-- Concrete singularity sharpness witness (under standard Lean axioms): the $2 \times 2$ matrix
$\mathrm{diag}(1, 0)$ is non-invertible and admits no fundamental matrix solution under $T_c$ for
any $c \in \mathbb{C}$. -/
theorem not_hasFundamentalMatrixSolution_diagonal_one_zero (c : ℂ) :
    ¬ IsUnit (Matrix.diagonal (![1, 0] : Fin 2 → MeromorphicFunction ℂ)) ∧
      ¬ (shiftAlgEquiv c :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution
        (Matrix.diagonal (![1, 0] : Fin 2 → MeromorphicFunction ℂ)) := by
  have hnot : ¬ IsUnit (Matrix.diagonal (![1, 0] : Fin 2 → MeromorphicFunction ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  exact ⟨hnot, not_hasFundamentalMatrixSolution_of_not_isUnit c hnot⟩

/-- Zero-step sharpness obstruction (under standard Lean axioms): at shift step $c = 0$, the
invertible matrix
$2 I_2 \in \mathrm{GL}_2(\mathcal{M}(\mathbb{C}))$ admits no fundamental matrix solution under
$T_0 = \mathrm{id}_{\mathcal{M}(\mathbb{C})}$. -/
theorem not_hasFundamentalMatrixSolution_shiftAlgEquiv_zero :
    IsUnit ((2 : MeromorphicFunction ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) (MeromorphicFunction ℂ))) ∧
      ¬ (shiftAlgEquiv 0 :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution
        ((2 : MeromorphicFunction ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) (MeromorphicFunction ℂ))) := by
  have hcz : CharZero (MeromorphicFunction ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (MeromorphicFunction ℂ)).injective
  have hid : (shiftAlgEquiv 0 : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ) =
      RingHom.id (MeromorphicFunction ℂ) := by
    ext f
    simp
  rw [hid]
  exact @RingHom.not_hasFundamentalMatrixSolution_id_two_smul_one (MeromorphicFunction ℂ) _ hcz

/-- Canonical module structure over `periodicSubfield c` on the kernel of any shift Ore operator
acting on $\mathcal{M}(\mathbb{C})$. -/
instance instModulePeriodicSubfieldKerShiftEndAlgHom (c : ℂ)
    (P : TauCeti.OreExtension
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom 0) :
    Module (periodicSubfield c)
      (LinearMap.ker
        ((shiftAlgEquiv c :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom.shiftEndAlgHom
          P)) :=
  (LinearMap.ker
    ((shiftAlgEquiv c :
      MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom.shiftEndAlgHom
      P)).module

/-- Every nonzero shift Ore operator $P \in \mathcal{M}(\mathbb{C})[X; T_c, 0]$ has
finite-dimensional homogeneous kernel over the periodic subfield $\mathcal{P}_c$ (in Lean with
standard axioms). -/
theorem finite_ker_shiftEndAlgHom (c : ℂ)
    {P : TauCeti.OreExtension
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom 0}
    (hP : P ≠ 0) :
    Module.Finite (periodicSubfield c)
      (LinearMap.ker
        ((shiftAlgEquiv c :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom.shiftEndAlgHom
          P)) :=
  RingHom.finite_ker_shiftEndAlgHom _ hP

/-- Rational-field sharpness obstruction at arbitrary step $c \in \mathbb{C}$ (in Lean with standard
axioms): over
$(\mathbb{C}(X), \sigma_c)$, the invertible $1 \times 1$ rational matrix $(X)$ admits no
fundamental matrix solution in $\mathrm{GL}_1(\mathbb{C}(X))$. -/
theorem not_hasFundamentalMatrixSolution_ratFunc (c : ℂ) :
    IsUnit (Matrix.diagonal (![RatFunc.X] : Fin 1 → RatFunc ℂ)) ∧
      ¬ (RatFunc.shiftAlgEquiv c : RatFunc ℂ →+* RatFunc ℂ).HasFundamentalMatrixSolution
        (Matrix.diagonal (![RatFunc.X] : Fin 1 → RatFunc ℂ)) := by
  have hAu : IsUnit (Matrix.diagonal (![RatFunc.X] : Fin 1 → RatFunc ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_one,
      Matrix.cons_val_zero, isUnit_iff_ne_zero]
    exact RatFunc.X_ne_zero
  refine ⟨hAu, ?_⟩
  rintro ⟨Y, hYu, hY⟩
  have hY00 : Y 0 0 ≠ 0 := by
    have hdet := ((Matrix.isUnit_iff_isUnit_det Y).mp hYu).ne_zero
    rwa [Matrix.det_fin_one] at hdet
  have hshift : RatFunc.shiftAlgEquiv c (Y 0 0) = RatFunc.X * Y 0 0 := by
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) (RatFunc ℂ) ↦ M 0 0) hY
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using h
  apply not_exists_ratFunc_shiftAlgEquiv_eq_mul c Polynomial.X_ne_zero one_ne_zero (by simp)
  refine ⟨Y 0 0, hY00, ?_⟩
  rw [shiftAlgEquiv_ofPlaneRatFunc, hshift, map_mul, map_one, div_one, RatFunc.algebraMap_X]

/-- Unit-step rational-field sharpness obstruction (under standard Lean axioms): over
$(\mathbb{C}(X), \sigma_1)$,
the invertible $1 \times 1$ rational matrix $(X)$ admits no fundamental matrix solution in
$\mathrm{GL}_1(\mathbb{C}(X))$. -/
theorem not_hasFundamentalMatrixSolution_ratFunc_one :
    IsUnit (Matrix.diagonal (![RatFunc.X] : Fin 1 → RatFunc ℂ)) ∧
      ¬ (RatFunc.shiftAlgEquiv (1 : ℂ) : RatFunc ℂ →+* RatFunc ℂ).HasFundamentalMatrixSolution
        (Matrix.diagonal (![RatFunc.X] : Fin 1 → RatFunc ℂ)) :=
  not_hasFundamentalMatrixSolution_ratFunc 1

end StandardAxioms

/-! ### 2. Praagman's fundamental matrix solution theorem and structural corollaries -/

section Praagman

/-- **Praagman's fundamental matrix solution theorem** (C. Praagman, *Fundamental solutions for
meromorphic linear difference equations in the complex plane*, Compositio Math. **59** (1986),
no. 2, 203–211, Theorem 2): for every $m \in \mathbb{N}$ and every invertible meromorphic matrix
$A \in \mathrm{GL}_m(\mathcal{M}(\mathbb{C}))$, there exists an invertible meromorphic matrix
$Y \in \mathrm{GL}_m(\mathcal{M}(\mathbb{C}))$ solving the unit-shift linear difference system
$T_1(Y) = A Y$. -/
theorem praagman_fundamental_solution {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) (hA : IsUnit A) :
    ∃ Y : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ),
      IsUnit Y ∧
        (shiftAlgEquiv 1 : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix Y =
          A * Y := by
  obtain ⟨P, F, hF_diff, hF_unit, hgauge⟩ := exists_gauge_entire_isUnit A hA
  obtain ⟨Y, hY_diff, hYi_diff, hY_unit, hY_eq⟩ :=
    exists_entrywise_entire_fundamental_solution hF_diff hF_unit
  let Ym : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) := ofEntireMatrix hY_diff
  let Ymi : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) := ofEntireMatrix hYi_diff
  have hYm_mul : Ym * Ymi = 1 := by
    dsimp only [Ym, Ymi]
    rw [ofEntireMatrix_mul]
    ext i j z
    rw [ofEntireMatrix_apply,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hY_unit z))]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hYmi_mul : Ymi * Ym = 1 := by
    dsimp only [Ym, Ymi]
    rw [ofEntireMatrix_mul]
    ext i j z
    rw [ofEntireMatrix_apply,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hY_unit z))]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hYm_unit : IsUnit Ym := Units.isUnit ⟨Ym, Ymi, hYm_mul, hYmi_mul⟩
  have hYm_shift :
      (shiftAlgEquiv 1 : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix Ym =
        ofEntireMatrix hF_diff * Ym := by
    dsimp only [Ym]
    rw [mapMatrix_shiftAlgEquiv_ofEntireMatrix, ofEntireMatrix_mul]
    ext i j z
    rw [ofEntireMatrix_apply, ofEntireMatrix_apply, hY_eq z]
  let σ : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) →+*
      Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
    (shiftAlgEquiv 1 : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix
  have hP_inv_mul : σ (P⁻¹).1 * σ P.1 = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  refine ⟨(P⁻¹).1 * Ym, (Units.isUnit P⁻¹).mul hYm_unit, ?_⟩
  change σ ((P⁻¹).1 * Ym) = A * ((P⁻¹).1 * Ym)
  calc σ ((P⁻¹).1 * Ym)
      = σ (P⁻¹).1 * σ Ym := map_mul σ _ _
    _ = σ (P⁻¹).1 * (ofEntireMatrix hF_diff * Ym) := by rw [hYm_shift]
    _ = σ (P⁻¹).1 * ((σ P.1 * A * (P⁻¹).1) * Ym) := by rw [← hgauge]
    _ = (σ (P⁻¹).1 * σ P.1) * (A * ((P⁻¹).1 * Ym)) := by simp only [Matrix.mul_assoc]
    _ = A * ((P⁻¹).1 * Ym) := by rw [hP_inv_mul, Matrix.one_mul]

/-- Unit-step fundamental matrix solvability over any finite decidable index type $\iota$. -/
theorem hasFundamentalMatrixSolution_shiftAlgEquiv_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A) :
    (shiftAlgEquiv 1 :
      MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution A :=
  RingHom.hasFundamentalMatrixSolution_of_fintype
    (fun _ B hB ↦ praagman_fundamental_solution B hB) hA

/-- Existential form of Praagman's unit-step theorem over any finite decidable index type. -/
theorem exists_isUnit_shiftAlgEquiv_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A) :
    ∃ Y : Matrix ι ι (MeromorphicFunction ℂ),
      IsUnit Y ∧
        (shiftAlgEquiv 1 : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix Y =
          A * Y :=
  hasFundamentalMatrixSolution_shiftAlgEquiv_one hA

/-- `Matrix.GeneralLinearGroup` form of Praagman's unit-step theorem. -/
theorem exists_generalLinearGroup_shiftAlgEquiv_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A) :
    ∃ Y : Matrix.GeneralLinearGroup ι (MeromorphicFunction ℂ),
      (shiftAlgEquiv 1 : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix Y.1 =
        A * Y.1 :=
  (RingHom.hasFundamentalMatrixSolution_iff_generalLinearGroup _ A).mp
    (hasFundamentalMatrixSolution_shiftAlgEquiv_one hA)

/-- Sharp characterization at $c = 1$: $A$ admits a fundamental matrix solution iff `IsUnit A`. -/
theorem hasFundamentalMatrixSolution_shiftAlgEquiv_one_iff_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MeromorphicFunction ℂ)) :
    (shiftAlgEquiv 1 :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution A ↔
      IsUnit A :=
  ⟨RingHom.HasFundamentalMatrixSolution.isUnit_of_field,
    hasFundamentalMatrixSolution_shiftAlgEquiv_one⟩

/-- Arbitrary nonzero-step Praagman theorem over any finite decidable index type $\iota$. -/
theorem hasFundamentalMatrixSolution_shiftAlgEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    {A : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A) :
    (shiftAlgEquiv c :
      MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution A := by
  rw [hasFundamentalMatrixSolution_shiftAlgEquiv_iff_one hc]
  exact hasFundamentalMatrixSolution_shiftAlgEquiv_one
    (hA.map (scaleAlgEquiv hc : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix)

/-- Existential form of Praagman's theorem at any nonzero step $c \neq 0$. -/
theorem exists_isUnit_shiftAlgEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    {A : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A) :
    ∃ Y : Matrix ι ι (MeromorphicFunction ℂ),
      IsUnit Y ∧
        (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix Y =
          A * Y :=
  hasFundamentalMatrixSolution_shiftAlgEquiv hc hA

/-- `Matrix.GeneralLinearGroup` form of Praagman's theorem at any nonzero step $c \neq 0$. -/
theorem exists_generalLinearGroup_shiftAlgEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    {A : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A) :
    ∃ Y : Matrix.GeneralLinearGroup ι (MeromorphicFunction ℂ),
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix Y.1 =
        A * Y.1 :=
  (RingHom.hasFundamentalMatrixSolution_iff_generalLinearGroup _ A).mp
    (hasFundamentalMatrixSolution_shiftAlgEquiv hc hA)

/-- Sharp characterization at $c \neq 0$: fundamental matrix solution exists iff `IsUnit A`. -/
theorem hasFundamentalMatrixSolution_shiftAlgEquiv_iff_isUnit
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    (A : Matrix ι ι (MeromorphicFunction ℂ)) :
    (shiftAlgEquiv c :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).HasFundamentalMatrixSolution A ↔
      IsUnit A :=
  ⟨RingHom.HasFundamentalMatrixSolution.isUnit_of_field,
    hasFundamentalMatrixSolution_shiftAlgEquiv hc⟩

/-- Companion-matrix fundamental solutions over $(\mathcal{M}(\mathbb{C}), T_c)$ ($c \neq 0$),
equal to the Casorati matrix of their top row. -/
theorem exists_diffCompanionMatrix_fundamental {c : ℂ} (hc : c ≠ 0) (m : ℕ)
    {P : TauCeti.OreExtension
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom 0}
    (hp0 : P.coeff 0 ≠ 0) (hpm : P.coeff (m + 1) ≠ 0) :
    ∃ Y : Matrix (Fin (m + 1)) (Fin (m + 1)) (MeromorphicFunction ℂ),
      IsUnit Y ∧
        (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix Y =
          (shiftAlgEquiv c :
            MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).diffCompanionMatrix P (m + 1) * Y ∧
        (shiftAlgEquiv c :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casoratiMatrix (Y 0) = Y := by
  obtain ⟨Y, hYu, hY⟩ := hasFundamentalMatrixSolution_shiftAlgEquiv hc
    (RingHom.isUnit_diffCompanionMatrix _ hp0 hpm)
  exact ⟨Y, hYu, hY,
    RingHom.casoratiMatrix_row_zero_eq_of_mapMatrix_eq_diffCompanionMatrix_mul _ hY⟩

/-- Linear difference closure of $(\mathcal{M}(\mathbb{C}), T_c)$ at any nonzero step $c \neq 0$. -/
theorem isLinearlyDifferenceClosed_shiftAlgEquiv {c : ℂ} (hc : c ≠ 0) :
    (shiftAlgEquiv c :
      MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).IsLinearlyDifferenceClosed :=
  RingHom.isLinearlyDifferenceClosed_of_isInversive_of_hasFundamentalMatrixSolution
    (isInversive_shiftAlgEquiv c)
    (fun _ _ hA ↦ hasFundamentalMatrixSolution_shiftAlgEquiv hc hA)

/-- Linear difference closure of $(\mathcal{M}(\mathbb{C}), T_1)$ at unit step $c = 1$. -/
theorem isLinearlyDifferenceClosed_shiftAlgEquiv_one :
    (shiftAlgEquiv 1 :
      MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).IsLinearlyDifferenceClosed :=
  isLinearlyDifferenceClosed_shiftAlgEquiv one_ne_zero

/-- Exact homogeneous kernel rank over $\mathcal{P}_c$ ($c \neq 0$):
$\mathrm{rank}_{\mathcal{P}_c} \ker(P) = \deg(P)$ whenever $P \neq 0$ and $p_0 \neq 0$. -/
theorem rank_ker_shiftEndAlgHom_eq {c : ℂ} (hc : c ≠ 0)
    {P : TauCeti.OreExtension
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom 0}
    (hP : P ≠ 0) (hp0 : P.coeff 0 ≠ 0) :
    Module.rank (periodicSubfield c)
      (LinearMap.ker
        ((shiftAlgEquiv c :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom.shiftEndAlgHom P)) =
      (P.natDegree : Cardinal) :=
  RingHom.rank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution
    (fun _ _ hA ↦ hasFundamentalMatrixSolution_shiftAlgEquiv hc hA) hP hp0

/-- Exact homogeneous kernel dimension over $\mathcal{P}_c$ ($c \neq 0$):
$\dim_{\mathcal{P}_c} \ker(P) = \deg(P)$ whenever $P \neq 0$ and $p_0 \neq 0$. -/
theorem finrank_ker_shiftEndAlgHom_eq {c : ℂ} (hc : c ≠ 0)
    {P : TauCeti.OreExtension
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom 0}
    (hP : P ≠ 0) (hp0 : P.coeff 0 ≠ 0) :
    Module.finrank (periodicSubfield c)
      (LinearMap.ker
        ((shiftAlgEquiv c :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom.shiftEndAlgHom P)) =
      P.natDegree :=
  RingHom.finrank_ker_shiftEndAlgHom_eq_of_hasFundamentalMatrixSolution
    (fun _ _ hA ↦ hasFundamentalMatrixSolution_shiftAlgEquiv hc hA) hP hp0

/-- Indexed degree-$n$ form of $\dim_{\mathcal{P}_c} \ker(P) = n$ ($c \neq 0$). -/
theorem finrank_ker_shiftEndAlgHom_eq_of_natDegree_eq {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    {P : TauCeti.OreExtension
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom 0}
    (hdeg : P.natDegree = n) (hp0 : P.coeff 0 ≠ 0) :
    Module.finrank (periodicSubfield c)
      (LinearMap.ker
        ((shiftAlgEquiv c :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom.shiftEndAlgHom P)) =
      n := by
  have hP : P ≠ 0 := fun h0 ↦ hp0 (by rw [h0, TauCeti.OreExtension.coeff_zero])
  exact (finrank_ker_shiftEndAlgHom_eq hc hP hp0).trans hdeg

/-- Exact periodic-subfield dimension $\dim_{\mathcal{P}_c} \mathrm{linearDiffKer}(a) = m$
($c \neq 0$, with $a_0 \neq 0$ whenever $m > 0$). -/
theorem finrank_linearDiffKer_eq {c : ℂ} (hc : c ≠ 0) {m : ℕ}
    (a : Fin m → MeromorphicFunction ℂ) (ha0 : ∀ h : 0 < m, a ⟨0, h⟩ ≠ 0) :
    Module.finrank (periodicSubfield c)
      ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) = m :=
  RingHom.finrank_linearDiffKer_eq_of_hasFundamentalMatrixSolution
    (fun _ _ hA ↦ hasFundamentalMatrixSolution_shiftAlgEquiv hc hA) a ha0

/-- Existence of a full fundamental system with nonvanishing Casorati determinant in
`linearDiffKer a` ($c \neq 0$, with $a_0 \neq 0$ whenever $m > 0$). -/
theorem exists_casorati_ne_zero_mem_linearDiffKer {c : ℂ} (hc : c ≠ 0) {m : ℕ}
    (a : Fin m → MeromorphicFunction ℂ) (ha0 : ∀ h : 0 < m, a ⟨0, h⟩ ≠ 0) :
    ∃ y : Fin m → MeromorphicFunction ℂ,
      (∀ j, y j ∈
        (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).linearDiffKer a) ∧
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).casorati y ≠ 0 :=
  (finrank_linearDiffKer_eq_iff c a).mp (finrank_linearDiffKer_eq hc a ha0)

/-- Surjectivity of every nonzero shift Ore operator $P$ on $\mathcal{M}(\mathbb{C})$
($c \neq 0$). -/
theorem exists_shiftEndAlgHom_eq {c : ℂ} (hc : c ≠ 0)
    {P : TauCeti.OreExtension
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom 0}
    (hP : P ≠ 0) (f : MeromorphicFunction ℂ) :
    ∃ y : MeromorphicFunction ℂ,
      (shiftAlgEquiv c :
        MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom.shiftEndAlgHom P y =
        f :=
  (isLinearlyDifferenceClosed_shiftAlgEquiv hc).exists_shiftEndAlgHom_eq hP f

/-- Nonzero solvability of every nontrivial scalar linear difference equation $P(y) = f$
($c \neq 0$). -/
theorem exists_ne_zero_shiftEndAlgHom_eq {c : ℂ} (hc : c ≠ 0)
    {P : TauCeti.OreExtension
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom 0}
    {f : MeromorphicFunction ℂ}
    (hnt : (shiftAlgEquiv c :
      MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).IsNontrivialDiffEq P f) :
    ∃ y : MeromorphicFunction ℂ,
      y ≠ 0 ∧
        (shiftAlgEquiv c :
          MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom.shiftEndAlgHom P y =
          f :=
  isLinearlyDifferenceClosed_shiftAlgEquiv hc P f hnt

/-- Global meromorphic antidifferences: $\Delta_c y = b$ is solvable in $\mathcal{M}(\mathbb{C})$
for every $c \neq 0$ and $b \in \mathcal{M}(\mathbb{C})$. -/
theorem exists_fwdDiffMap_eq {c : ℂ} (hc : c ≠ 0) (b : MeromorphicFunction ℂ) :
    ∃ y : MeromorphicFunction ℂ, fwdDiffMap c y = b := by
  let P : TauCeti.OreExtension
      (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).toEqLocusFieldAlgHom 0 :=
    TauCeti.OreExtension.X - 1
  have hP : P ≠ 0 := by
    intro h0
    have h1 : P.coeff 1 = 1 := by
      simp [P, TauCeti.OreExtension.coeff_sub, TauCeti.OreExtension.coeff_X,
        ← TauCeti.OreExtension.C_one]
    rw [h0, TauCeti.OreExtension.coeff_zero] at h1
    exact zero_ne_one h1
  obtain ⟨y, hy⟩ := exists_shiftEndAlgHom_eq hc hP b
  refine ⟨y, ?_⟩
  simpa [P, map_sub, AlgHom.shiftEndAlgHom_X, fwdDiffMap_apply] using hy

/-- Solvability of inhomogeneous first-order vector difference systems $T_c(v) = A v + b$
for any $c \neq 0$ and invertible $A \in \mathrm{GL}_\iota(\mathcal{M}(\mathbb{C}))$. -/
theorem exists_shiftAlgEquiv_vec_eq_mulVec_add
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0)
    {A : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A) (b : ι → MeromorphicFunction ℂ) :
    ∃ v : ι → MeromorphicFunction ℂ,
      (fun i ↦ shiftAlgEquiv c (v i)) = A.mulVec v + b :=
  RingHom.exists_map_vec_eq_mulVec_add_of_isInversive_of_hasFundamentalMatrixSolution
    (isInversive_shiftAlgEquiv c)
    (fun _ _ hB ↦ hasFundamentalMatrixSolution_shiftAlgEquiv hc hB) hA b

end Praagman

end TauCeti.RiemannSurface.MeromorphicFunction
