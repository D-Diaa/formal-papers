module

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver

/-!
# Rotational Invariance of Compressible Euler Fluxes and Einfeldt–Roe Wave-Speed Bounds

Layer 3 foundational theory of multi-dimensional rotational equivariance, rotated Harten–Lax–van
Leer (HLL) numerical fluxes, and Roe–Einfeldt acoustic wave-speed estimates for a calorically
perfect gas on canonical Euclidean state spaces `ℝ × EuclideanSpace ℝ (Fin d) × ℝ` and orthogonal
frame transformations `EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` (zero proxy
structures):

1. **Directional normal Euler flux and orthogonal conservative-state equivalence**:
   `eulerNormalFlux`, exact component evaluations (`eulerNormalFlux_fst`,
   `eulerNormalFlux_momentum`, `eulerNormalFlux_energy`), linearity in `n`, coordinate-axis
   specialization `eulerNormalFlux_single`, directional Tadmor potential identity
   `consInner_tadmorEntropyVar_eulerNormalFlux_sub`, bundled orthogonal state equivalence
   `rotateCons`, and orthogonal invariance of thermodynamic functionals and entropy variables.
2. **Orthogonal equivariance, Toro's rotational invariance theorem, and alignment geometry**:
   universal orthogonal equivariance `eulerNormalFlux_rotateCons` (without unit-norm hypotheses),
   Toro's rotational invariance identity `rotateCons_symm_eulerFlux_zero`, explicit Householder
   alignment `householderAlign` and existence `exists_linearIsometryEquiv_map_eq_single_zero` in
   every dimension `d + 1`, explicit 2D $SO(2)$ alignment `so2Align` with orientation uniqueness
   `eq_so2Align_of_map_eq_single_zero_of_det_eq_one`, and 3D $SO(3)$ tangential gauge freedom
   `exists_ne_linearIsometryEquiv_fix_single_zero_fin3`.
3. **Rotated HLL numerical flux, tangential-frame independence, and face anti-symmetry**:
   `rotatedHLLFlux`, global closed-form representation `rotatedHLLFlux_eq_hllFlux_normal`,
   tangential-frame independence `rotatedHLLFlux_congr`, diagonal consistency
   `rotatedHLLFlux_self`, opposite-normal face anti-symmetry `rotatedHLLFlux_reverse`, and
   orthogonal equivariance `rotatedHLLFlux_rotateCons`.
4. **Specific total enthalpy, Roe square-root averaging, and Einfeldt wave-speed bounds**:
   `specificTotalEnthalpy`, sound-speed-plus-kinetic decomposition and directional kinetic upper
   bound, `roeDensityRatio`, `roeAverage`, `roeSoundSpeedSq`, `roeSoundSpeed`, exact enthalpy–
   kinetic variance decomposition `roeSoundSpeedSq_eq_convex_add_sq`, strict Roe sound-speed
   positivity `roeSoundSpeed_pos`, `einfeldtLeftSpeed`, `einfeldtRightSpeed`, unconditional strict
   wave-speed ordering `einfeldtLeftSpeed_lt_einfeldtRightSpeed` and multi-dimensional admissible
   corollary `eulerEinfeldtLeft_lt_eulerEinfeldtRight`, uniform-state consistency, reflection
   anti-symmetry, orthogonal invariance, and rotated HLLE conservation corollaries.
5. **Domain-authentic 2D and 3D oblique Riemann witnesses**:
   explicit non-axis unit normals and distinct moving admissible 3D air states (`γ = 7 / 5`)
   jointly instantiating alignment, Einfeldt ordering, frame independence, and face conservation.

## Main declarations

- `CompressibleEuler.eulerNormalFlux`, `CompressibleEuler.eulerNormalFlux_fst`,
  `CompressibleEuler.eulerNormalFlux_momentum`, `CompressibleEuler.eulerNormalFlux_energy`,
  `CompressibleEuler.eulerNormalFlux_single`,
  `CompressibleEuler.consInner_tadmorEntropyVar_eulerNormalFlux_sub`
- `CompressibleEuler.rotateCons`, `CompressibleEuler.kineticEnergyOfCons_rotateCons`,
  `CompressibleEuler.internalEnergyOfCons_rotateCons`,
  `CompressibleEuler.eulerPressureOfCons_rotateCons`,
  `CompressibleEuler.rotateCons_mem_eulerAdmissibleSet_iff`,
  `CompressibleEuler.eulerMathEntropy_rotateCons`, `CompressibleEuler.tadmorEntropy_rotateCons`,
  `CompressibleEuler.velocityOfCons_rotateCons`, `CompressibleEuler.tadmorEntropyVar_rotateCons`
- `CompressibleEuler.eulerNormalFlux_rotateCons`,
  `CompressibleEuler.rotateCons_symm_eulerFlux_zero`, `CompressibleEuler.householderAlign`,
  `CompressibleEuler.householderAlign_apply_self`,
  `CompressibleEuler.exists_linearIsometryEquiv_map_eq_single_zero`,
  `CompressibleEuler.so2Align`, `CompressibleEuler.det_so2Align`,
  `CompressibleEuler.eq_so2Align_of_map_eq_single_zero_of_det_eq_one`,
  `CompressibleEuler.fin3TangentialFlip`,
  `CompressibleEuler.exists_ne_linearIsometryEquiv_fix_single_zero_fin3`
- `CompressibleEuler.rotatedHLLFlux`, `CompressibleEuler.rotatedHLLFlux_eq_hllFlux_normal`,
  `CompressibleEuler.rotatedHLLFlux_congr`, `CompressibleEuler.rotatedHLLFlux_self`,
  `CompressibleEuler.rotatedHLLFlux_reverse`, `CompressibleEuler.rotatedHLLFlux_rotateCons`
- `CompressibleEuler.specificTotalEnthalpy`,
  `CompressibleEuler.specificTotalEnthalpy_eq_soundSpeedSq_add_kinetic`,
  `CompressibleEuler.half_mul_inner_velocityOfCons_sq_lt_specificTotalEnthalpy`,
  `CompressibleEuler.roeDensityRatio`, `CompressibleEuler.roeAverage`,
  `CompressibleEuler.roeAverage_eq_sqrt`, `CompressibleEuler.roeAverage_swap`,
  `CompressibleEuler.roeSoundSpeedSq`, `CompressibleEuler.roeSoundSpeedSq_eq_convex_add_sq`,
  `CompressibleEuler.roeSoundSpeed`, `CompressibleEuler.roeSoundSpeed_pos`,
  `CompressibleEuler.roeSoundSpeed_reverse`
- `CompressibleEuler.einfeldtLeftSpeed`, `CompressibleEuler.einfeldtRightSpeed`,
  `CompressibleEuler.einfeldtLeftSpeed_lt_einfeldtRightSpeed`,
  `CompressibleEuler.eulerEinfeldtLeft`, `CompressibleEuler.eulerEinfeldtRight`,
  `CompressibleEuler.eulerEinfeldtLeft_lt_eulerEinfeldtRight`,
  `CompressibleEuler.eulerEinfeldtLeft_self`, `CompressibleEuler.eulerEinfeldtRight_self`,
  `CompressibleEuler.eulerEinfeldtLeft_neg`, `CompressibleEuler.eulerEinfeldtRight_neg`,
  `CompressibleEuler.eulerEinfeldtLeft_rotateCons`,
  `CompressibleEuler.eulerEinfeldtRight_rotateCons`,
  `CompressibleEuler.rotatedHLLFlux_eulerEinfeldt_self`,
  `CompressibleEuler.rotatedHLLFlux_eulerEinfeldt_reverse`
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

open PaperLib.CompressibleEuler

/-! ### 1. Directional Normal Compressible Euler Flux -/

section NormalFlux

/-- Directional normal compressible Euler flux
$\mathbf{F}_{\mathbf{n}}(\mathbf{U}) = \sum_{j = 1}^d n_j \mathbf{F}_j(\mathbf{U})$ along
$\mathbf{n} \in \mathbb{R}^d$. -/
def eulerNormalFlux {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  ∑ j : Fin d, n j • eulerFlux γ j U

theorem eulerNormalFlux_def {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerNormalFlux γ n U = ∑ j : Fin d, n j • eulerFlux γ j U := rfl

private lemma euclideanSpace_sum_smul_single {d : ℕ} (n : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, n j • EuclideanSpace.single j (1 : ℝ) = n := by
  ext i; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]

private lemma inner_eq_sum_mul_euclideanSpace {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = ∑ j : Fin d, x j * y j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Mass component of `eulerNormalFlux`: $(\mathbf{F}_{\mathbf{n}}(\mathbf{U}))_\rho =
\langle \mathbf{n}, \mathbf{m}\rangle$. -/
@[simp, grind =]
theorem eulerNormalFlux_fst {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerNormalFlux γ n U).1 = inner ℝ n U.2.1 := by
  rw [eulerNormalFlux_def, Prod.fst_sum, inner_eq_sum_mul_euclideanSpace]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Momentum component of `eulerNormalFlux`:
$(\mathbf{F}_{\mathbf{n}}(\mathbf{U}))_{\mathbf{m}} =
(\langle \mathbf{n}, \mathbf{m}\rangle / \rho)\mathbf{m} + p(\mathbf{U})\mathbf{n}$. -/
@[simp, grind =]
theorem eulerNormalFlux_momentum {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerNormalFlux γ n U).2.1 =
      (inner ℝ n U.2.1 / U.1) • U.2.1 + eulerPressureOfCons γ U • n := by
  rw [eulerNormalFlux_def, Prod.snd_sum, Prod.fst_sum]
  have hsplit :
      (∑ j : Fin d, (n j • eulerFlux γ j U).2.1) =
        (∑ j : Fin d, (n j * (U.2.1 j / U.1)) • U.2.1) +
          ∑ j : Fin d, (n j * eulerPressureOfCons γ U) • EuclideanSpace.single j (1 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_add, smul_smul]
  rw [hsplit, ← Finset.sum_smul]
  have h1 : ∑ j : Fin d, n j * (U.2.1 j / U.1) = inner ℝ n U.2.1 / U.1 := by
    rw [inner_eq_sum_mul_euclideanSpace, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_assoc]
  have h2 :
      (∑ j : Fin d, (n j * eulerPressureOfCons γ U) • EuclideanSpace.single j (1 : ℝ)) =
        eulerPressureOfCons γ U • n := by
    conv_rhs => rw [← euclideanSpace_sum_smul_single n, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
  rw [h1, h2]

/-- Total-energy component of `eulerNormalFlux`:
$(\mathbf{F}_{\mathbf{n}}(\mathbf{U}))_E = (E + p(\mathbf{U}))(\langle \mathbf{n}, \mathbf{m}\rangle
/ \rho)$. -/
@[simp, grind =]
theorem eulerNormalFlux_energy {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (eulerNormalFlux γ n U).2.2 =
      (U.2.2 + eulerPressureOfCons γ U) * (inner ℝ n U.2.1 / U.1) := by
  rw [eulerNormalFlux_def, Prod.snd_sum, Prod.snd_sum, inner_eq_sum_mul_euclideanSpace,
    div_eq_mul_inv, mul_comm (∑ j : Fin d, n j * U.2.1 j) U.1⁻¹, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Prod.smul_snd, eulerFlux_energy, smul_eq_mul, div_eq_mul_inv]; ring

@[simp, grind =]
theorem eulerNormalFlux_zero {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerNormalFlux γ (0 : EuclideanSpace ℝ (Fin d)) U = 0 := by simp [eulerNormalFlux_def]

@[simp, grind =]
theorem eulerNormalFlux_neg {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerNormalFlux γ (-n) U = -eulerNormalFlux γ n U := by
  simp [eulerNormalFlux_def, neg_smul, Finset.sum_neg_distrib]

/-- Additivity of `eulerNormalFlux` in the direction vector `n`. -/
theorem eulerNormalFlux_add {d : ℕ} (γ : ℝ) (n₁ n₂ : EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerNormalFlux γ (n₁ + n₂) U = eulerNormalFlux γ n₁ U + eulerNormalFlux γ n₂ U := by
  simp [eulerNormalFlux_def, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `eulerNormalFlux` in the direction vector `n`. -/
theorem eulerNormalFlux_smul {d : ℕ} (γ c : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerNormalFlux γ (c • n) U = c • eulerNormalFlux γ n U := by
  rw [eulerNormalFlux_def, eulerNormalFlux_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_smul]

/-- Evaluating `eulerNormalFlux` along the `j`-th standard basis vector recovers `eulerFlux γ j`. -/
@[simp, grind =]
theorem eulerNormalFlux_single {d : ℕ} (γ : ℝ) (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerNormalFlux γ (EuclideanSpace.single j (1 : ℝ)) U = eulerFlux γ j U := by
  rw [eulerNormalFlux_def, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Directional Tadmor entropy potential identity: contracting `tadmorEntropyVar` against
`eulerNormalFlux` minus the normal entropy flux recovers $\langle \mathbf{n}, \mathbf{m}\rangle$. -/
theorem consInner_tadmorEntropyVar_eulerNormalFlux_sub {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : γ ≠ 1) (n : EuclideanSpace ℝ (Fin d)) {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hρ : U.1 ≠ 0) (hp : eulerPressureOfCons γ U ≠ 0) :
    consInner (tadmorEntropyVar γ ρRef pRef U) (eulerNormalFlux γ n U) -
        tadmorEntropy γ ρRef pRef U * inner ℝ n (velocityOfCons U) = inner ℝ n U.2.1 := by
  have hsum :
      consInner (tadmorEntropyVar γ ρRef pRef U) (eulerNormalFlux γ n U) =
        ∑ j : Fin d, n j * consInner (tadmorEntropyVar γ ρRef pRef U) (eulerFlux γ j U) := by
    rw [eulerNormalFlux_def, ← consInnerCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, consInnerCLM_apply, smul_eq_mul]
  rw [hsum, inner_eq_sum_mul_euclideanSpace n (velocityOfCons U),
    inner_eq_sum_mul_euclideanSpace n U.2.1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := consInner_tadmorEntropyVar_eulerFlux_sub (ρRef := ρRef) (pRef := pRef) hγ j hρ hp
  rw [tadmorEntropyFlux_def, tadmorEntropyPotential_def] at hj
  calc
    n j * consInner (tadmorEntropyVar γ ρRef pRef U) (eulerFlux γ j U) -
        tadmorEntropy γ ρRef pRef U * (n j * velocityOfCons U j)
      = n j * (consInner (tadmorEntropyVar γ ρRef pRef U) (eulerFlux γ j U) -
          tadmorEntropy γ ρRef pRef U * velocityOfCons U j) := by ring
    _ = n j * U.2.1 j := by rw [hj]

end NormalFlux

/-! ### 2. Orthogonal Conservative-State Equivalence and Thermodynamic Invariance -/

section OrthogonalStateEquiv

/-- Orthogonal transformation of multi-dimensional conservative Euler states
$(\rho, \mathbf{m}, E) \mapsto (\rho, Q\mathbf{m}, E)$ induced by $Q \in O(d)$. -/
def rotateCons {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun U := (U.1, Q U.2.1, U.2.2)
  map_add' U V := Prod.ext rfl (Prod.ext (map_add Q U.2.1 V.2.1) rfl)
  map_smul' c U := Prod.ext rfl (Prod.ext (map_smul Q c U.2.1) rfl)
  invFun U := (U.1, Q.symm U.2.1, U.2.2)
  left_inv U := Prod.ext rfl (Prod.ext (Q.symm_apply_apply U.2.1) rfl)
  right_inv U := Prod.ext rfl (Prod.ext (Q.apply_symm_apply U.2.1) rfl)

theorem rotateCons_def {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : rotateCons Q U = (U.1, Q U.2.1, U.2.2) := rfl

@[simp, grind =]
theorem rotateCons_apply {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) : rotateCons Q (ρ, m, E) = (ρ, Q m, E) := rfl

@[simp, grind =]
theorem rotateCons_symm_apply {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    (rotateCons Q).symm (ρ, m, E) = (ρ, Q.symm m, E) := rfl

/-- The inverse linear equivalence of `rotateCons Q` is `rotateCons Q.symm`. -/
theorem rotateCons_symm {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (rotateCons Q).symm = rotateCons Q.symm := rfl

@[simp, grind =]
theorem rotateCons_fst {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : (rotateCons Q U).1 = U.1 := rfl

@[simp, grind =]
theorem rotateCons_momentum {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : (rotateCons Q U).2.1 = Q U.2.1 := rfl

@[simp, grind =]
theorem rotateCons_energy {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : (rotateCons Q U).2.2 = U.2.2 := rfl

@[simp, grind =]
theorem rotateCons_refl {d : ℕ} :
    rotateCons (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) =
      LinearEquiv.refl ℝ (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) := by ext U <;> rfl

@[simp, grind =]
theorem rotateCons_trans {d : ℕ}
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (rotateCons Q₁).trans (rotateCons Q₂) = rotateCons (Q₁.trans Q₂) := by ext U <;> rfl

/-- Orthogonal invariance of `consInner`. -/
@[simp, grind =]
theorem consInner_rotateCons {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner (rotateCons Q U) (rotateCons Q V) = consInner U V := by
  rw [consInner_def, consInner_def, rotateCons_fst, rotateCons_fst, rotateCons_momentum,
    rotateCons_momentum, rotateCons_energy, rotateCons_energy, Q.inner_map_map]

/-- Orthogonal invariance of `kineticEnergyOfCons`. -/
@[simp, grind =]
theorem kineticEnergyOfCons_rotateCons {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    kineticEnergyOfCons (rotateCons Q U) = kineticEnergyOfCons U := by
  rw [kineticEnergyOfCons_def, kineticEnergyOfCons_def, rotateCons_fst, rotateCons_momentum,
    Q.norm_map]

/-- Orthogonal invariance of `internalEnergyOfCons`. -/
@[simp, grind =]
theorem internalEnergyOfCons_rotateCons {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    internalEnergyOfCons (rotateCons Q U) = internalEnergyOfCons U := by
  rw [internalEnergyOfCons_def, internalEnergyOfCons_def, rotateCons_energy,
    kineticEnergyOfCons_rotateCons]

/-- Orthogonal invariance of `eulerPressureOfCons`. -/
@[simp, grind =]
theorem eulerPressureOfCons_rotateCons {d : ℕ} (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerPressureOfCons γ (rotateCons Q U) = eulerPressureOfCons γ U := by
  rw [eulerPressureOfCons_eq_mul_internalEnergyOfCons,
    eulerPressureOfCons_eq_mul_internalEnergyOfCons, internalEnergyOfCons_rotateCons]

/-- Orthogonal invariance of `eulerAdmissibleSet d`. -/
@[grind =]
theorem rotateCons_mem_eulerAdmissibleSet_iff {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    rotateCons Q U ∈ eulerAdmissibleSet d ↔ U ∈ eulerAdmissibleSet d := by
  rw [mem_eulerAdmissibleSet_iff, mem_eulerAdmissibleSet_iff, rotateCons_fst, rotateCons_momentum,
    rotateCons_energy, Q.norm_map]

/-- Orthogonal invariance of `eulerMathEntropy`. -/
@[simp, grind =]
theorem eulerMathEntropy_rotateCons {d : ℕ} (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerMathEntropy γ (rotateCons Q U) = eulerMathEntropy γ U := by
  rw [eulerMathEntropy_def, eulerMathEntropy_def, rotateCons_fst, eulerPressureOfCons_rotateCons]

/-- Orthogonal invariance of `tadmorEntropy`. -/
@[simp, grind =]
theorem tadmorEntropy_rotateCons {d : ℕ} (γ ρRef pRef : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    tadmorEntropy γ ρRef pRef (rotateCons Q U) = tadmorEntropy γ ρRef pRef U := by
  rw [tadmorEntropy_def, tadmorEntropy_def, rotateCons_fst, eulerPressureOfCons_rotateCons]

/-- Orthogonal equivariance of `velocityOfCons`. -/
@[simp, grind =]
theorem velocityOfCons_rotateCons {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    velocityOfCons (rotateCons Q U) = Q (velocityOfCons U) := by
  rw [velocityOfCons_def, velocityOfCons_def, rotateCons_fst, rotateCons_momentum, map_smul]

/-- Orthogonal equivariance of `tadmorEntropyVar`. -/
@[simp, grind =]
theorem tadmorEntropyVar_rotateCons {d : ℕ} (γ ρRef pRef : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    tadmorEntropyVar γ ρRef pRef (rotateCons Q U) =
      rotateCons Q (tadmorEntropyVar γ ρRef pRef U) :=
  Prod.ext (by simp [Q.norm_map]) (Prod.ext (by simp [map_smul]) (by simp))

end OrthogonalStateEquiv

/-! ### 3. Equivariance, Toro Rotational Invariance, Alignment, and Frame Geometry -/

section ToroRotationalInvariance

/-- **Orthogonal Equivariance of the Multi-Dimensional Normal Euler Flux**: for every $Q \in O(d)$,
direction $\mathbf{n} \in \mathbb{R}^d$, and state $\mathbf{U}$,
$\mathbf{F}_{Q\mathbf{n}}(\widehat{Q}\mathbf{U}) = \widehat{Q}\mathbf{F}_{\mathbf{n}}(\mathbf{U})$.
-/
theorem eulerNormalFlux_rotateCons {d : ℕ} (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d)) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerNormalFlux γ (Q n) (rotateCons Q U) = rotateCons Q (eulerNormalFlux γ n U) :=
  Prod.ext (by simp [Q.inner_map_map])
    (Prod.ext (by simp [Q.inner_map_map, map_add, map_smul]) (by simp [Q.inner_map_map]))

/-- **Toro's Rotational Invariance Theorem**: on $\mathbb{R}^{d + 1}$, whenever $Q \in O(d + 1)$
aligns $\mathbf{n}$ with the first coordinate axis ($Q\mathbf{n} = \mathbf{e}_0$), pulling back
$\mathbf{F}_0(\widehat{Q}\mathbf{U})$ by $\widehat{Q}^{-1}$ equals the directional normal flux
$\mathbf{F}_{\mathbf{n}}(\mathbf{U})$. -/
theorem rotateCons_symm_eulerFlux_zero {d : ℕ} (γ : ℝ) {n : EuclideanSpace ℝ (Fin (d + 1))}
    {Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hn : Q n = EuclideanSpace.single 0 (1 : ℝ)) (U : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    (rotateCons Q).symm (eulerFlux γ 0 (rotateCons Q U)) = eulerNormalFlux γ n U := by
  rw [← eulerNormalFlux_single, ← hn, eulerNormalFlux_rotateCons, LinearEquiv.symm_apply_apply]

/-- Canonical Householder reflection linear isometry equivalence across the hyperplane orthogonal to
$\mathbf{n} - \mathbf{e}_0$ in $\mathbb{R}^{d + 1}$, aligning any unit vector $\mathbf{n}$ with
$\mathbf{e}_0$ without case splits (`householderAlign e_0 = id`). -/
def householderAlign {d : ℕ} (n : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (ℝ ∙ (n - EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)))ᗮ.reflection

theorem householderAlign_def {d : ℕ} (n : EuclideanSpace ℝ (Fin (d + 1))) :
    householderAlign n =
      (ℝ ∙ (n - EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)))ᗮ.reflection := rfl

@[simp, grind =]
theorem householderAlign_symm {d : ℕ} (n : EuclideanSpace ℝ (Fin (d + 1))) :
    (householderAlign n).symm = householderAlign n := rfl

@[simp, grind =]
theorem householderAlign_involutive {d : ℕ} (n v : EuclideanSpace ℝ (Fin (d + 1))) :
    householderAlign n (householderAlign n v) = v := Submodule.reflection_reflection _ v

/-- For every unit normal $\mathbf{n} \in \mathbb{R}^{d + 1}$ ($\|\mathbf{n}\| = 1$),
`householderAlign n` maps $\mathbf{n}$ to $\mathbf{e}_0$. -/
theorem householderAlign_apply_self {d : ℕ} {n : EuclideanSpace ℝ (Fin (d + 1))} (hn : ‖n‖ = 1) :
    householderAlign n n = EuclideanSpace.single 0 (1 : ℝ) := by
  rw [householderAlign_def]; apply Submodule.reflection_sub; rw [hn, PiLp.norm_single, norm_one]

/-- **Existence of an Alignment Linear Isometry in Every Dimension**: for every unit vector
$\mathbf{n} \in \mathbb{R}^{d + 1}$ with $\|\mathbf{n}\| = 1$, there exists $Q \in O(d + 1)$
satisfying $Q\mathbf{n} = \mathbf{e}_0$. -/
theorem exists_linearIsometryEquiv_map_eq_single_zero {d : ℕ}
    {n : EuclideanSpace ℝ (Fin (d + 1))} (hn : ‖n‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      Q n = EuclideanSpace.single 0 (1 : ℝ) :=
  ⟨householderAlign n, householderAlign_apply_self hn⟩

private lemma fin2_unit_sum_sq {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    n 0 ^ 2 + n 1 ^ 2 = 1 := by
  have h := congrArg (fun x : ℝ ↦ x ^ 2) hn
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Explicit 2D proper rotation $R(\mathbf{n}) \in SO(2)$ mapping a unit normal
$\mathbf{n} = (n_0, n_1) \in \mathbb{R}^2$ to $\mathbf{e}_0 = (1, 0)$ via
$(v_0, v_1) \mapsto (n_0 v_0 + n_1 v_1,\; -n_1 v_0 + n_0 v_1)$. -/
def so2Align (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![n 0 * v 0 + n 1 * v 1, -n 1 * v 0 + n 0 * v 1]
  map_add' u v := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  invFun w := WithLp.toLp 2 ![n 0 * w 0 - n 1 * w 1, n 1 * w 0 + n 0 * w 1]
  left_inv v := by
    have hsq := fin2_unit_sum_sq hn
    ext i; fin_cases i <;> dsimp
    · calc n 0 * (n 0 * v 0 + n 1 * v 1) - n 1 * (-n 1 * v 0 + n 0 * v 1)
          = (n 0 ^ 2 + n 1 ^ 2) * v 0 := by ring
        _ = v 0 := by rw [hsq, one_mul]
    · calc n 1 * (n 0 * v 0 + n 1 * v 1) + n 0 * (-n 1 * v 0 + n 0 * v 1)
          = (n 0 ^ 2 + n 1 ^ 2) * v 1 := by ring
        _ = v 1 := by rw [hsq, one_mul]
  right_inv w := by
    have hsq := fin2_unit_sum_sq hn
    ext i; fin_cases i <;> dsimp
    · calc n 0 * (n 0 * w 0 - n 1 * w 1) + n 1 * (n 1 * w 0 + n 0 * w 1)
          = (n 0 ^ 2 + n 1 ^ 2) * w 0 := by ring
        _ = w 0 := by rw [hsq, one_mul]
    · calc -n 1 * (n 0 * w 0 - n 1 * w 1) + n 0 * (n 1 * w 0 + n 0 * w 1)
          = (n 0 ^ 2 + n 1 ^ 2) * w 1 := by ring
        _ = w 1 := by rw [hsq, one_mul]
  norm_map' v := by
    have hsq := fin2_unit_sum_sq hn
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    calc (n 0 * v 0 + n 1 * v 1) ^ 2 + (-n 1 * v 0 + n 0 * v 1) ^ 2
        = (n 0 ^ 2 + n 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hsq, one_mul]

theorem so2Align_def (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    so2Align n hn v = WithLp.toLp 2 ![n 0 * v 0 + n 1 * v 1, -n 1 * v 0 + n 0 * v 1] := rfl

@[simp, grind =]
theorem so2Align_apply_zero (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : so2Align n hn v 0 = n 0 * v 0 + n 1 * v 1 := rfl

@[simp, grind =]
theorem so2Align_apply_one (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : so2Align n hn v 1 = -n 1 * v 0 + n 0 * v 1 := rfl

@[simp, grind =]
theorem so2Align_symm_apply_zero (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) : (so2Align n hn).symm w 0 = n 0 * w 0 - n 1 * w 1 := rfl

@[simp, grind =]
theorem so2Align_symm_apply_one (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) : (so2Align n hn).symm w 1 = n 1 * w 0 + n 0 * w 1 := rfl

/-- `so2Align n hn` maps $\mathbf{n}$ to $\mathbf{e}_0 = (1, 0)$. -/
@[simp, grind =]
theorem so2Align_apply_self (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1) :
    so2Align n hn n = EuclideanSpace.single 0 (1 : ℝ) := by
  have hsq := fin2_unit_sum_sq hn
  ext i; fin_cases i
  · simp [← sq, hsq]
  · simp; ring

/-- `so2Align n hn` is orientation-preserving ($\det = 1$). -/
theorem det_so2Align (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1) :
    LinearMap.det (so2Align n hn).toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  have h00 : so2Align n hn (EuclideanSpace.single 0 (1 : ℝ)) 0 = n 0 := by simp [so2Align_def]
  have h11 : so2Align n hn (EuclideanSpace.single 1 (1 : ℝ)) 1 = n 0 := by simp [so2Align_def]
  have h10 : so2Align n hn (EuclideanSpace.single 1 (1 : ℝ)) 0 = n 1 := by simp [so2Align_def]
  have h01 : so2Align n hn (EuclideanSpace.single 0 (1 : ℝ)) 1 = -n 1 := by simp [so2Align_def]
  change so2Align n hn (EuclideanSpace.single 0 (1 : ℝ)) 0 *
      so2Align n hn (EuclideanSpace.single 1 (1 : ℝ)) 1 -
    so2Align n hn (EuclideanSpace.single 1 (1 : ℝ)) 0 *
      so2Align n hn (EuclideanSpace.single 0 (1 : ℝ)) 1 = 1
  rw [h00, h11, h10, h01]
  linarith [fin2_unit_sum_sq hn]

/-- **2D $SO(2)$ Alignment Uniqueness**: `so2Align n hn` is the unique orientation-preserving
orthogonal transformation of $\mathbb{R}^2$ mapping $\mathbf{n}$ to $\mathbf{e}_0$. -/
theorem eq_so2Align_of_map_eq_single_zero_of_det_eq_one {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) {Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hQ : Q n = EuclideanSpace.single 0 (1 : ℝ))
    (hdet : LinearMap.det Q.toLinearMap = 1) : Q = so2Align n hn := by
  let R := (so2Align n hn).symm.trans Q
  have hRe0 : R (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) := by
    have hsymm : (so2Align n hn).symm (EuclideanSpace.single 0 (1 : ℝ)) = n :=
      (so2Align n hn).symm_apply_eq.mpr (so2Align_apply_self n hn).symm
    change Q ((so2Align n hn).symm (EuclideanSpace.single 0 (1 : ℝ))) = _
    rw [hsymm, hQ]
  have hR10 : R (EuclideanSpace.single 1 (1 : ℝ)) 0 = 0 := by
    have hin := R.inner_map_map (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 (1 : ℝ))
    rw [hRe0, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at hin
    simpa using hin
  have hQcomp : Q.toLinearMap = R.toLinearMap.comp (so2Align n hn).toLinearMap := by
    apply LinearMap.ext; intro v
    exact (congrArg Q ((so2Align n hn).symm_apply_apply v)).symm
  have hdetR : LinearMap.det R.toLinearMap = 1 := by
    have hc := congrArg LinearMap.det hQcomp
    rw [hdet, LinearMap.det_comp, det_so2Align n hn, mul_one] at hc
    exact hc.symm
  have hR11 : R (EuclideanSpace.single 1 (1 : ℝ)) 1 = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two] at hdetR
    simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply] at hdetR
    change R (EuclideanSpace.single 0 (1 : ℝ)) 0 * R (EuclideanSpace.single 1 (1 : ℝ)) 1 -
      R (EuclideanSpace.single 1 (1 : ℝ)) 0 * R (EuclideanSpace.single 0 (1 : ℝ)) 1 = 1 at hdetR
    rw [hRe0, hR10] at hdetR
    simpa using hdetR
  have hRe1 : R (EuclideanSpace.single 1 (1 : ℝ)) = EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i
    · simpa using hR10
    · simpa using hR11
  have hRrefl : ∀ w, R w = w := fun w ↦ by
    have hw :
        w = w 0 • EuclideanSpace.single 0 (1 : ℝ) + w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, hRe0, hRe1, ← hw]
  ext v i
  have hv : Q v = so2Align n hn v :=
    (congrArg Q ((so2Align n hn).symm_apply_apply v)).symm.trans (hRrefl (so2Align n hn v))
  rw [hv]

/-- Explicit 3D tangential $\pi$-rotation in $SO(3)$ fixing coordinate `0` and negating tangential
coordinates `1` and `2`: $(v_0, v_1, v_2) \mapsto (v_0, -v_1, -v_2)$. -/
def fin3TangentialFlip : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2 ![v 0, -v 1, -v 2]
  map_add' u v := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp
  invFun v := WithLp.toLp 2 ![v 0, -v 1, -v 2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp

theorem fin3TangentialFlip_def (v : EuclideanSpace ℝ (Fin 3)) :
    fin3TangentialFlip v = WithLp.toLp 2 ![v 0, -v 1, -v 2] := rfl

@[simp, grind =]
theorem fin3TangentialFlip_single_zero :
    fin3TangentialFlip (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [fin3TangentialFlip_def]

/-- `fin3TangentialFlip` is orientation-preserving ($\det = (-1)(-1) = 1$). -/
theorem det_fin3TangentialFlip : LinearMap.det fin3TangentialFlip.toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply, fin3TangentialFlip_def]

/-- **3D Tangential Gauge Freedom**: in contrast to 2D $SO(2)$ uniqueness, in 3D (`Fin 3`) there
exist distinct orientation-preserving linear isometry equivalences $Q_1 \ne Q_2$ in $SO(3)$ that
both fix $\mathbf{e}_0$. -/
theorem exists_ne_linearIsometryEquiv_fix_single_zero_fin3 :
    ∃ Q₁ Q₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      Q₁ ≠ Q₂ ∧
      Q₁ (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) ∧
      Q₂ (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) ∧
      LinearMap.det Q₁.toLinearMap = 1 ∧ LinearMap.det Q₂.toLinearMap = 1 := by
  refine ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), fin3TangentialFlip, ?_, rfl,
    fin3TangentialFlip_single_zero, LinearMap.det_id, det_fin3TangentialFlip⟩
  intro h
  have h1 := congrArg (fun Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) ↦
    Q (EuclideanSpace.single 1 (1 : ℝ)) 1) h
  simp [fin3TangentialFlip_def] at h1; norm_num at h1

end ToroRotationalInvariance

/-! ### 4. Rotated HLL Numerical Flux, Frame Independence, and Face Anti-Symmetry -/

section RotatedHLL

private lemma map_hllStarFlux {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (sL sR : ℝ) (uL uR fL fR : E) :
    L (NumericalAnalysis.FiniteVolume.hllStarFlux sL sR uL uR fL fR) =
      NumericalAnalysis.FiniteVolume.hllStarFlux sL sR (L uL) (L uR) (L fL) (L fR) := by
  simp [NumericalAnalysis.FiniteVolume.hllStarFlux_def, map_smul, map_add, map_sub]

private lemma map_hllFlux {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (sL sR : ℝ) (uL uR fL fR : E) :
    L (NumericalAnalysis.FiniteVolume.hllFlux sL sR uL uR fL fR) =
      NumericalAnalysis.FiniteVolume.hllFlux sL sR (L uL) (L uR) (L fL) (L fR) := by
  rw [NumericalAnalysis.FiniteVolume.hllFlux_def, NumericalAnalysis.FiniteVolume.hllFlux_def]
  split_ifs <;> [rfl; rfl; exact map_hllStarFlux L sL sR uL uR fL fR]

/-- Rotated multi-dimensional HLL numerical flux across a face aligned by $Q \in O(d + 1)$: rotates
left/right states into the local frame via `rotateCons Q`, evaluates the 1D HLL solver on
`eulerFlux γ 0`, and pulls the resulting flux back via `(rotateCons Q).symm`. -/
def rotatedHLLFlux {d : ℕ} (γ sL sR : ℝ)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (UL UR : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ :=
  (rotateCons Q).symm
    (NumericalAnalysis.FiniteVolume.hllFlux sL sR
      (rotateCons Q UL) (rotateCons Q UR)
      (eulerFlux γ 0 (rotateCons Q UL)) (eulerFlux γ 0 (rotateCons Q UR)))

theorem rotatedHLLFlux_def {d : ℕ} (γ sL sR : ℝ)
    (Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (UL UR : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    rotatedHLLFlux γ sL sR Q UL UR =
      (rotateCons Q).symm
        (NumericalAnalysis.FiniteVolume.hllFlux sL sR
          (rotateCons Q UL) (rotateCons Q UR)
          (eulerFlux γ 0 (rotateCons Q UL)) (eulerFlux γ 0 (rotateCons Q UR))) := rfl

/-- **Global Closed-Form Identity for the Rotated HLL Flux**: whenever $Q\mathbf{n} = \mathbf{e}_0$,
linearity of `(rotateCons Q).symm` across all three wave-regime branches of `hllFlux` and Toro's
rotational invariance reduce `rotatedHLLFlux` directly to `hllFlux` on `eulerNormalFlux γ n`. -/
theorem rotatedHLLFlux_eq_hllFlux_normal {d : ℕ} (γ sL sR : ℝ)
    {n : EuclideanSpace ℝ (Fin (d + 1))}
    {Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hn : Q n = EuclideanSpace.single 0 (1 : ℝ))
    (UL UR : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    rotatedHLLFlux γ sL sR Q UL UR =
      NumericalAnalysis.FiniteVolume.hllFlux sL sR UL UR
        (eulerNormalFlux γ n UL) (eulerNormalFlux γ n UR) := by
  rw [rotatedHLLFlux_def]
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    rotateCons_symm_eulerFlux_zero γ hn] using
    map_hllFlux (rotateCons Q).symm.toLinearMap sL sR (rotateCons Q UL) (rotateCons Q UR)
      (eulerFlux γ 0 (rotateCons Q UL)) (eulerFlux γ 0 (rotateCons Q UR))

/-- **Tangential-Frame Independence of the Rotated HLL Flux**: any two orthogonal transformations
$Q_1, Q_2 \in O(d + 1)$ mapping $\mathbf{n}$ to $\mathbf{e}_0$ produce the same `rotatedHLLFlux`. -/
theorem rotatedHLLFlux_congr {d : ℕ} (γ sL sR : ℝ) {n : EuclideanSpace ℝ (Fin (d + 1))}
    {Q₁ Q₂ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hQ₁ : Q₁ n = EuclideanSpace.single 0 (1 : ℝ))
    (hQ₂ : Q₂ n = EuclideanSpace.single 0 (1 : ℝ))
    (UL UR : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    rotatedHLLFlux γ sL sR Q₁ UL UR = rotatedHLLFlux γ sL sR Q₂ UL UR := by
  rw [rotatedHLLFlux_eq_hllFlux_normal γ sL sR hQ₁, rotatedHLLFlux_eq_hllFlux_normal γ sL sR hQ₂]

/-- **Diagonal Consistency of the Rotated HLL Flux**: whenever $Q\mathbf{n} = \mathbf{e}_0$ and
$s_L < s_R$, `rotatedHLLFlux γ sL sR Q U U = eulerNormalFlux γ n U`. -/
theorem rotatedHLLFlux_self {d : ℕ} (γ : ℝ) {sL sR : ℝ} {n : EuclideanSpace ℝ (Fin (d + 1))}
    {Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hn : Q n = EuclideanSpace.single 0 (1 : ℝ)) (hs : sL < sR)
    (U : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    rotatedHLLFlux γ sL sR Q U U = eulerNormalFlux γ n U := by
  rw [rotatedHLLFlux_eq_hllFlux_normal γ sL sR hn, NumericalAnalysis.FiniteVolume.hllFlux_self hs]

/-- **Opposite-Normal Face Anti-Symmetry of the Rotated HLL Flux**: if $Q_L\mathbf{n} =
\mathbf{e}_0$ and $Q_R(-\mathbf{n}) = \mathbf{e}_0$, then for all $s_L < s_R$, reversing face
orientation negates `rotatedHLLFlux` identically even for independent cell-local frames. -/
theorem rotatedHLLFlux_reverse {d : ℕ} (γ : ℝ) {sL sR : ℝ} {n : EuclideanSpace ℝ (Fin (d + 1))}
    {QL QR : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hL : QL n = EuclideanSpace.single 0 (1 : ℝ))
    (hR : QR (-n) = EuclideanSpace.single 0 (1 : ℝ))
    (hs : sL < sR) (UL UR : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    rotatedHLLFlux γ (-sR) (-sL) QR UR UL = -rotatedHLLFlux γ sL sR QL UL UR := by
  rw [rotatedHLLFlux_eq_hllFlux_normal γ (-sR) (-sL) hR,
    rotatedHLLFlux_eq_hllFlux_normal γ sL sR hL, eulerNormalFlux_neg, eulerNormalFlux_neg,
    NumericalAnalysis.FiniteVolume.hllFlux_reverse hs]

/-- Global orthogonal equivariance of `rotatedHLLFlux` under any $R \in O(d + 1)$. -/
theorem rotatedHLLFlux_rotateCons {d : ℕ} (γ sL sR : ℝ) {n : EuclideanSpace ℝ (Fin (d + 1))}
    {Q Q' : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (R : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hQ : Q n = EuclideanSpace.single 0 (1 : ℝ))
    (hQ' : Q' (R n) = EuclideanSpace.single 0 (1 : ℝ))
    (UL UR : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :
    rotatedHLLFlux γ sL sR Q' (rotateCons R UL) (rotateCons R UR) =
      rotateCons R (rotatedHLLFlux γ sL sR Q UL UR) := by
  rw [rotatedHLLFlux_eq_hllFlux_normal γ sL sR hQ', rotatedHLLFlux_eq_hllFlux_normal γ sL sR hQ,
    eulerNormalFlux_rotateCons, eulerNormalFlux_rotateCons]
  exact (map_hllFlux (rotateCons R).toLinearMap sL sR UL UR
    (eulerNormalFlux γ n UL) (eulerNormalFlux γ n UR)).symm

end RotatedHLL

/-! ### 5. Specific Total Enthalpy, Roe Averaging, and Einfeldt Wave-Speed Bounds -/

section RoeEinfeldt

/-- Specific total enthalpy $H(\mathbf{U}) = (E + p(\mathbf{U})) / \rho$ of a conservative Euler
state $\mathbf{U} = (\rho, \mathbf{m}, E)$. -/
def specificTotalEnthalpy {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (U.2.2 + eulerPressureOfCons γ U) / U.1

theorem specificTotalEnthalpy_def {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    specificTotalEnthalpy γ U = (U.2.2 + eulerPressureOfCons γ U) / U.1 := rfl

@[simp, grind =]
theorem specificTotalEnthalpy_rotateCons {d : ℕ} (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    specificTotalEnthalpy γ (rotateCons Q U) = specificTotalEnthalpy γ U := by
  rw [specificTotalEnthalpy_def, specificTotalEnthalpy_def, rotateCons_fst, rotateCons_energy,
    eulerPressureOfCons_rotateCons]

/-- **Thermodynamic Decomposition of Specific Total Enthalpy**: for $\rho \ne 0$ and $\gamma \ne 1$,
$H(\mathbf{U}) = c(\mathbf{U})^2 / (\gamma - 1) + \frac{1}{2}\|\mathbf{u}(\mathbf{U})\|^2$. -/
theorem specificTotalEnthalpy_eq_soundSpeedSq_add_kinetic {d : ℕ} {γ : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) (hγ : γ ≠ 1) :
    specificTotalEnthalpy γ U =
      polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U) / (γ - 1) +
        (1 / 2) * ‖velocityOfCons U‖ ^ 2 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hE : U.2.2 = eulerPressureOfCons γ U / (γ - 1) + (1 / 2) * U.1 * ‖velocityOfCons U‖ ^ 2 := by
    rw [totalEnergy_eq_internal_add_kinetic U, kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ,
      show internalEnergyOfCons U = eulerPressureOfCons γ U / (γ - 1) by
        rw [eulerPressureOfCons_eq_mul_internalEnergyOfCons, mul_div_cancel_left₀ _ hγ1]]
  rw [specificTotalEnthalpy_def, polytropicSoundSpeedSq_def]; conv_lhs => rw [hE]
  field_simp [hρ, hγ1]; ring

/-- **Directional Kinetic Bound by Specific Total Enthalpy**: for every $\gamma > 1$, unit direction
$\mathbf{n} \in \mathbb{R}^d$ ($\|\mathbf{n}\| = 1$), and admissible state $\mathbf{U} \in
\mathcal{G}_d$, $\frac{1}{2}\langle \mathbf{n}, \mathbf{u}(\mathbf{U})\rangle^2 < H(\mathbf{U})$. -/
theorem half_mul_inner_velocityOfCons_sq_lt_specificTotalEnthalpy {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    (1 / 2) * (inner ℝ n (velocityOfCons U)) ^ 2 < specificTotalEnthalpy γ U := by
  have hcs : |inner ℝ n (velocityOfCons U)| ≤ ‖velocityOfCons U‖ := by
    simpa [hn] using abs_real_inner_le_norm n (velocityOfCons U)
  have hsq : (inner ℝ n (velocityOfCons U)) ^ 2 ≤ ‖velocityOfCons U‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [specificTotalEnthalpy_eq_soundSpeedSq_add_kinetic hU.1.ne' hγ.ne', polytropicSoundSpeedSq_def]
  have hp := eulerPressureOfCons_pos hγ hU
  have hρ := hU.1
  have hγ0 : 0 < γ := by linarith
  have hc2 : 0 < γ * eulerPressureOfCons γ U / U.1 / (γ - 1) :=
    div_pos (div_pos (mul_pos hγ0 hp) hρ) (sub_pos.mpr hγ)
  linarith

/-- Roe square-root density ratio $R = \sqrt{\rho_R / \rho_L}$. -/
def roeDensityRatio (ρL ρR : ℝ) : ℝ := Real.sqrt (ρR / ρL)

theorem roeDensityRatio_def (ρL ρR : ℝ) : roeDensityRatio ρL ρR = Real.sqrt (ρR / ρL) := rfl

private lemma one_add_roeDensityRatio_pos (ρL ρR : ℝ) : 0 < 1 + roeDensityRatio ρL ρR :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)

/-- Strict positivity of `roeDensityRatio` for positive left and right densities. -/
theorem roeDensityRatio_pos {ρL ρR : ℝ} (hρL : 0 < ρL) (hρR : 0 < ρR) :
    0 < roeDensityRatio ρL ρR := Real.sqrt_pos.mpr (div_pos hρR hρL)

/-- Roe square-root weighted average
$\widetilde{\varphi} = (\varphi_L + \varphi_R R) / (1 + R)$ with $R = \sqrt{\rho_R / \rho_L}$. -/
def roeAverage (ρL ρR φL φR : ℝ) : ℝ :=
  (φL + φR * roeDensityRatio ρL ρR) / (1 + roeDensityRatio ρL ρR)

theorem roeAverage_def (ρL ρR φL φR : ℝ) :
    roeAverage ρL ρR φL φR = (φL + φR * roeDensityRatio ρL ρR) / (1 + roeDensityRatio ρL ρR) := rfl

/-- Symmetric square-root representation of `roeAverage` for $\rho_L, \rho_R > 0$:
$\widetilde{\varphi} = (\sqrt{\rho_L}\varphi_L + \sqrt{\rho_R}\varphi_R) / (\sqrt{\rho_L} +
\sqrt{\rho_R})$. -/
theorem roeAverage_eq_sqrt {ρL ρR : ℝ} (hρL : 0 < ρL) (hρR : 0 < ρR) (φL φR : ℝ) :
    roeAverage ρL ρR φL φR =
      (Real.sqrt ρL * φL + Real.sqrt ρR * φR) / (Real.sqrt ρL + Real.sqrt ρR) := by
  have hsL : 0 < Real.sqrt ρL := Real.sqrt_pos.mpr hρL
  have hsR : 0 < Real.sqrt ρR := Real.sqrt_pos.mpr hρR
  rw [roeAverage_def, roeDensityRatio_def, Real.sqrt_div hρR.le]
  field_simp [hsL.ne', (add_pos hsL hsR).ne']

@[simp, grind =]
theorem roeAverage_self (ρL ρR φ : ℝ) : roeAverage ρL ρR φ φ = φ := by
  rw [roeAverage_def, show φ + φ * roeDensityRatio ρL ρR = φ * (1 + roeDensityRatio ρL ρR) by ring,
    mul_div_cancel_right₀ _ (one_add_roeDensityRatio_pos ρL ρR).ne']

@[simp, grind =]
theorem roeAverage_neg (ρL ρR φL φR : ℝ) :
    roeAverage ρL ρR (-φL) (-φR) = -roeAverage ρL ρR φL φR := by
  rw [roeAverage_def, roeAverage_def]; ring

/-- Lower convex bound `min φL φR ≤ roeAverage ρL ρR φL φR`. -/
theorem min_le_roeAverage (ρL ρR φL φR : ℝ) : min φL φR ≤ roeAverage ρL ρR φL φR := by
  rw [roeAverage_def, le_div_iff₀ (one_add_roeDensityRatio_pos ρL ρR)]
  calc
    min φL φR * (1 + roeDensityRatio ρL ρR)
      = min φL φR + min φL φR * roeDensityRatio ρL ρR := by ring
    _ ≤ φL + φR * roeDensityRatio ρL ρR :=
        add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.sqrt_nonneg _))

/-- Upper convex bound `roeAverage ρL ρR φL φR ≤ max φL φR`. -/
theorem roeAverage_le_max (ρL ρR φL φR : ℝ) : roeAverage ρL ρR φL φR ≤ max φL φR := by
  rw [roeAverage_def, div_le_iff₀ (one_add_roeDensityRatio_pos ρL ρR)]
  calc
    φL + φR * roeDensityRatio ρL ρR
      ≤ max φL φR + max φL φR * roeDensityRatio ρL ρR :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.sqrt_nonneg _))
    _ = max φL φR * (1 + roeDensityRatio ρL ρR) := by ring

/-- Joint interval bound `roeAverage ρL ρR φL φR ∈ [min φL φR, max φL φR]`. -/
theorem roeAverage_mem_Icc (ρL ρR φL φR : ℝ) :
    min φL φR ≤ roeAverage ρL ρR φL φR ∧ roeAverage ρL ρR φL φR ≤ max φL φR :=
  ⟨min_le_roeAverage ρL ρR φL φR, roeAverage_le_max ρL ρR φL φR⟩

/-- Exchange symmetry of `roeAverage` under $(\rho_L, \rho_R, \varphi_L, \varphi_R) \mapsto
(\rho_R, \rho_L, \varphi_R, \varphi_L)$ for positive densities. -/
theorem roeAverage_swap {ρL ρR : ℝ} (hρL : 0 < ρL) (hρR : 0 < ρR) (φL φR : ℝ) :
    roeAverage ρR ρL φR φL = roeAverage ρL ρR φL φR := by
  rw [roeAverage_eq_sqrt hρR hρL, roeAverage_eq_sqrt hρL hρR, add_comm (Real.sqrt ρR * φR),
    add_comm (Real.sqrt ρR)]

/-- Roe-averaged squared sound speed
$\widetilde{c}^2 = (\gamma - 1)(\widetilde{H} - \frac{1}{2}\widetilde{u}^2)$. -/
def roeSoundSpeedSq (γ ρL ρR uL uR HL HR : ℝ) : ℝ :=
  (γ - 1) * (roeAverage ρL ρR HL HR - (1 / 2) * (roeAverage ρL ρR uL uR) ^ 2)

theorem roeSoundSpeedSq_def (γ ρL ρR uL uR HL HR : ℝ) :
    roeSoundSpeedSq γ ρL ρR uL uR HL HR =
      (γ - 1) * (roeAverage ρL ρR HL HR - (1 / 2) * (roeAverage ρL ρR uL uR) ^ 2) := rfl

/-- Roe-averaged sound speed $\widetilde{c} = \sqrt{\widetilde{c}^2}$. -/
def roeSoundSpeed (γ ρL ρR uL uR HL HR : ℝ) : ℝ :=
  Real.sqrt (roeSoundSpeedSq γ ρL ρR uL uR HL HR)

theorem roeSoundSpeed_def (γ ρL ρR uL uR HL HR : ℝ) :
    roeSoundSpeed γ ρL ρR uL uR HL HR = Real.sqrt (roeSoundSpeedSq γ ρL ρR uL uR HL HR) := rfl

/-- **Exact Roe Enthalpy–Kinetic Variance Identity**: with convex weight
$\theta = R / (1 + R) \in [0, 1)$, the Roe squared sound speed decomposes into the convex
combination of left and right enthalpy-minus-kinetic gaps plus a non-negative velocity-jump
variance term $\frac{\gamma - 1}{2}\theta(1 - \theta)(u_R - u_L)^2$. -/
theorem roeSoundSpeedSq_eq_convex_add_sq (γ ρL ρR uL uR HL HR : ℝ) :
    let θ := roeDensityRatio ρL ρR / (1 + roeDensityRatio ρL ρR)
    roeSoundSpeedSq γ ρL ρR uL uR HL HR =
      (1 - θ) * ((γ - 1) * (HL - (1 / 2) * uL ^ 2)) +
        θ * ((γ - 1) * (HR - (1 / 2) * uR ^ 2)) +
        ((γ - 1) / 2) * θ * (1 - θ) * (uR - uL) ^ 2 := by
  intro θ
  have hden : 1 + roeDensityRatio ρL ρR ≠ 0 := (one_add_roeDensityRatio_pos ρL ρR).ne'
  have h1θ : 1 - θ = 1 / (1 + roeDensityRatio ρL ρR) := by dsimp [θ]; field_simp [hden]; ring
  have hH : roeAverage ρL ρR HL HR = (1 - θ) * HL + θ * HR := by
    rw [roeAverage_def, h1θ]; dsimp [θ]; field_simp [hden]
  have hu : roeAverage ρL ρR uL uR = (1 - θ) * uL + θ * uR := by
    rw [roeAverage_def, h1θ]; dsimp [θ]; field_simp [hden]
  rw [roeSoundSpeedSq_def, hH, hu]; ring

/-- Strict positivity of `roeSoundSpeedSq` whenever $\gamma > 1$, $\rho_L, \rho_R > 0$,
$\frac{1}{2} u_L^2 < H_L$, and $\frac{1}{2} u_R^2 < H_R$. -/
theorem roeSoundSpeedSq_pos {γ ρL ρR uL uR HL HR : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hρR : 0 < ρR)
    (hL : (1 / 2) * uL ^ 2 < HL) (hR : (1 / 2) * uR ^ 2 < HR) :
    0 < roeSoundSpeedSq γ ρL ρR uL uR HL HR := by
  rw [roeSoundSpeedSq_eq_convex_add_sq]
  set r := roeDensityRatio ρL ρR
  have hr : 0 < r := roeDensityRatio_pos hρL hρR
  have hden : 0 < 1 + r := by linarith
  have hθ : 0 < r / (1 + r) := div_pos hr hden
  have h1θ : 0 < 1 - r / (1 + r) := by
    rw [show 1 - r / (1 + r) = 1 / (1 + r) by field_simp [hden.ne']; ring]
    exact div_pos zero_lt_one hden
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hcL : 0 < (γ - 1) * (HL - (1 / 2) * uL ^ 2) := mul_pos hγ1 (sub_pos.mpr hL)
  have hcR : 0 < (γ - 1) * (HR - (1 / 2) * uR ^ 2) := mul_pos hγ1 (sub_pos.mpr hR)
  have hvar : 0 ≤ ((γ - 1) / 2) * (r / (1 + r)) * (1 - r / (1 + r)) * (uR - uL) ^ 2 := by
    positivity
  linarith [mul_pos h1θ hcL, mul_pos hθ hcR]

/-- **Strict Positivity of the Roe Sound Speed**: under $\frac{1}{2} u_L^2 < H_L$,
$\frac{1}{2} u_R^2 < H_R$, $\gamma > 1$, and $\rho_L, \rho_R > 0$, one has $\widetilde{c} > 0$. -/
theorem roeSoundSpeed_pos {γ ρL ρR uL uR HL HR : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρL) (hρR : 0 < ρR)
    (hL : (1 / 2) * uL ^ 2 < HL) (hR : (1 / 2) * uR ^ 2 < HR) :
    0 < roeSoundSpeed γ ρL ρR uL uR HL HR :=
  Real.sqrt_pos.mpr (roeSoundSpeedSq_pos hγ hρL hρR hL hR)

/-- Reflection invariance of `roeSoundSpeedSq` under interface orientation reversal for positive
densities. -/
theorem roeSoundSpeedSq_reverse {ρL ρR : ℝ} (γ : ℝ) (hρL : 0 < ρL) (hρR : 0 < ρR)
    (uL uR HL HR : ℝ) :
    roeSoundSpeedSq γ ρR ρL (-uR) (-uL) HR HL = roeSoundSpeedSq γ ρL ρR uL uR HL HR := by
  rw [roeSoundSpeedSq_def, roeSoundSpeedSq_def, roeAverage_swap hρL hρR HL HR,
    roeAverage_neg, roeAverage_swap hρL hρR uL uR, neg_sq]

/-- Reflection invariance of `roeSoundSpeed` under interface orientation reversal for positive
densities. -/
theorem roeSoundSpeed_reverse {ρL ρR : ℝ} (γ : ℝ) (hρL : 0 < ρL) (hρR : 0 < ρR)
    (uL uR HL HR : ℝ) :
    roeSoundSpeed γ ρR ρL (-uR) (-uL) HR HL = roeSoundSpeed γ ρL ρR uL uR HL HR := by
  rw [roeSoundSpeed_def, roeSoundSpeed_def, roeSoundSpeedSq_reverse γ hρL hρR]

/-- Einfeldt left HLL bounding wave speed $s_L^{\mathrm{E}} = \min(u_L - c_L,\;
\widetilde{u} - \widetilde{c})$. -/
def einfeldtLeftSpeed (uL cL uRoe cRoe : ℝ) : ℝ := min (uL - cL) (uRoe - cRoe)

theorem einfeldtLeftSpeed_def (uL cL uRoe cRoe : ℝ) :
    einfeldtLeftSpeed uL cL uRoe cRoe = min (uL - cL) (uRoe - cRoe) := rfl

/-- Einfeldt right HLL bounding wave speed $s_R^{\mathrm{E}} = \max(u_R + c_R,\;
\widetilde{u} + \widetilde{c})$. -/
def einfeldtRightSpeed (uR cR uRoe cRoe : ℝ) : ℝ := max (uR + cR) (uRoe + cRoe)

theorem einfeldtRightSpeed_def (uR cR uRoe cRoe : ℝ) :
    einfeldtRightSpeed uR cR uRoe cRoe = max (uR + cR) (uRoe + cRoe) := rfl

@[simp, grind =]
theorem einfeldtLeftSpeed_self (u c : ℝ) : einfeldtLeftSpeed u c u c = u - c := min_self (u - c)

@[simp, grind =]
theorem einfeldtRightSpeed_self (u c : ℝ) : einfeldtRightSpeed u c u c = u + c := max_self (u + c)

/-- **Unconditional Strict Ordering of Einfeldt Wave Speeds**: whenever $\widetilde{c} > 0$, one has
$s_L^{\mathrm{E}} < s_R^{\mathrm{E}}$ for all $u_L, c_L, u_R, c_R, \widetilde{u} \in \mathbb{R}$. -/
theorem einfeldtLeftSpeed_lt_einfeldtRightSpeed {cRoe : ℝ} (hc : 0 < cRoe)
    (uL cL uR cR uRoe : ℝ) :
    einfeldtLeftSpeed uL cL uRoe cRoe < einfeldtRightSpeed uR cR uRoe cRoe :=
  calc
    einfeldtLeftSpeed uL cL uRoe cRoe ≤ uRoe - cRoe := min_le_right _ _
    _ < uRoe + cRoe := by linarith
    _ ≤ einfeldtRightSpeed uR cR uRoe cRoe := le_max_right _ _

/-- Reflection anti-symmetry linking `einfeldtLeftSpeed` and `einfeldtRightSpeed`. -/
theorem einfeldtLeftSpeed_reverse (uR cR uRoe cRoe : ℝ) :
    einfeldtLeftSpeed (-uR) cR (-uRoe) cRoe = -einfeldtRightSpeed uR cR uRoe cRoe := by
  rw [einfeldtLeftSpeed_def, einfeldtRightSpeed_def,
    show -uR - cR = -(uR + cR) by ring, show -uRoe - cRoe = -(uRoe + cRoe) by ring, min_neg_neg]

/-- Reflection anti-symmetry linking `einfeldtRightSpeed` and `einfeldtLeftSpeed`. -/
theorem einfeldtRightSpeed_reverse (uL cL uRoe cRoe : ℝ) :
    einfeldtRightSpeed (-uL) cL (-uRoe) cRoe = -einfeldtLeftSpeed uL cL uRoe cRoe := by
  rw [einfeldtRightSpeed_def, einfeldtLeftSpeed_def,
    show -uL + cL = -(uL - cL) by ring, show -uRoe + cRoe = -(uRoe - cRoe) by ring, max_neg_neg]

/-- Directional multi-dimensional Euler Einfeldt left wave speed $s_L^{\mathrm{E}}(\gamma,
\mathbf{n}, \mathbf{U}_L, \mathbf{U}_R)$. -/
def eulerEinfeldtLeft {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  einfeldtLeftSpeed
    (inner ℝ n (velocityOfCons UL))
    (Real.sqrt (polytropicSoundSpeedSq γ UL.1 (eulerPressureOfCons γ UL)))
    (roeAverage UL.1 UR.1 (inner ℝ n (velocityOfCons UL)) (inner ℝ n (velocityOfCons UR)))
    (roeSoundSpeed γ UL.1 UR.1 (inner ℝ n (velocityOfCons UL)) (inner ℝ n (velocityOfCons UR))
      (specificTotalEnthalpy γ UL) (specificTotalEnthalpy γ UR))

theorem eulerEinfeldtLeft_def {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerEinfeldtLeft γ n UL UR =
      einfeldtLeftSpeed
        (inner ℝ n (velocityOfCons UL))
        (Real.sqrt (polytropicSoundSpeedSq γ UL.1 (eulerPressureOfCons γ UL)))
        (roeAverage UL.1 UR.1 (inner ℝ n (velocityOfCons UL)) (inner ℝ n (velocityOfCons UR)))
        (roeSoundSpeed γ UL.1 UR.1 (inner ℝ n (velocityOfCons UL)) (inner ℝ n (velocityOfCons UR))
          (specificTotalEnthalpy γ UL) (specificTotalEnthalpy γ UR)) := rfl

/-- Directional multi-dimensional Euler Einfeldt right wave speed $s_R^{\mathrm{E}}(\gamma,
\mathbf{n}, \mathbf{U}_L, \mathbf{U}_R)$. -/
def eulerEinfeldtRight {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  einfeldtRightSpeed
    (inner ℝ n (velocityOfCons UR))
    (Real.sqrt (polytropicSoundSpeedSq γ UR.1 (eulerPressureOfCons γ UR)))
    (roeAverage UL.1 UR.1 (inner ℝ n (velocityOfCons UL)) (inner ℝ n (velocityOfCons UR)))
    (roeSoundSpeed γ UL.1 UR.1 (inner ℝ n (velocityOfCons UL)) (inner ℝ n (velocityOfCons UR))
      (specificTotalEnthalpy γ UL) (specificTotalEnthalpy γ UR))

theorem eulerEinfeldtRight_def {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerEinfeldtRight γ n UL UR =
      einfeldtRightSpeed
        (inner ℝ n (velocityOfCons UR))
        (Real.sqrt (polytropicSoundSpeedSq γ UR.1 (eulerPressureOfCons γ UR)))
        (roeAverage UL.1 UR.1 (inner ℝ n (velocityOfCons UL)) (inner ℝ n (velocityOfCons UR)))
        (roeSoundSpeed γ UL.1 UR.1 (inner ℝ n (velocityOfCons UL)) (inner ℝ n (velocityOfCons UR))
          (specificTotalEnthalpy γ UL) (specificTotalEnthalpy γ UR)) := rfl

/-- **Unconditional Einfeldt Ordering on `eulerAdmissibleSet d`**: for every $\gamma > 1$, unit
normal $\mathbf{n} \in \mathbb{R}^d$ ($\|\mathbf{n}\| = 1$), and physically admissible states
$\mathbf{U}_L, \mathbf{U}_R \in \mathcal{G}_d$, one has
`eulerEinfeldtLeft γ n UL UR < eulerEinfeldtRight γ n UL UR`. -/
theorem eulerEinfeldtLeft_lt_eulerEinfeldtRight {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hUL : UL ∈ eulerAdmissibleSet d) (hUR : UR ∈ eulerAdmissibleSet d) :
    eulerEinfeldtLeft γ n UL UR < eulerEinfeldtRight γ n UL UR := by
  rw [eulerEinfeldtLeft_def, eulerEinfeldtRight_def]
  exact einfeldtLeftSpeed_lt_einfeldtRightSpeed
    (roeSoundSpeed_pos hγ hUL.1 hUR.1
      (half_mul_inner_velocityOfCons_sq_lt_specificTotalEnthalpy hγ hn hUL)
      (half_mul_inner_velocityOfCons_sq_lt_specificTotalEnthalpy hγ hn hUR)) _ _ _ _ _

private lemma sqrt_polytropicSoundSpeedSq_le_roe_self {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) ≤
      Real.sqrt ((γ - 1) *
        (specificTotalEnthalpy γ U - (1 / 2) * (inner ℝ n (velocityOfCons U)) ^ 2)) := by
  have hcs : (inner ℝ n (velocityOfCons U)) ^ 2 ≤ ‖velocityOfCons U‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [hn] using abs_real_inner_le_norm n (velocityOfCons U)) 2
  apply Real.sqrt_le_sqrt
  rw [specificTotalEnthalpy_eq_soundSpeedSq_add_kinetic hU.1.ne' hγ.ne']
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hexp :
      (γ - 1) * (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U) / (γ - 1) +
          (1 / 2) * ‖velocityOfCons U‖ ^ 2 - (1 / 2) * (inner ℝ n (velocityOfCons U)) ^ 2) =
        polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U) +
          ((γ - 1) / 2) * (‖velocityOfCons U‖ ^ 2 - (inner ℝ n (velocityOfCons U)) ^ 2) := by
    field_simp [hγ1.ne']; ring
  rw [hexp]
  linarith [mul_nonneg (by positivity : 0 ≤ (γ - 1) / 2) (sub_nonneg.mpr hcs)]

/-- General uniform-state evaluation of `eulerEinfeldtLeft` on `eulerAdmissibleSet d` for
$\gamma > 1$ and $\|\mathbf{n}\| = 1$. -/
theorem eulerEinfeldtLeft_self_eq {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerEinfeldtLeft γ n U U =
      inner ℝ n (velocityOfCons U) -
        Real.sqrt ((γ - 1) *
          (specificTotalEnthalpy γ U - (1 / 2) * (inner ℝ n (velocityOfCons U)) ^ 2)) := by
  rw [eulerEinfeldtLeft_def, einfeldtLeftSpeed_def, roeAverage_self, roeSoundSpeed_def,
    roeSoundSpeedSq_def, roeAverage_self, roeAverage_self]
  exact min_eq_right (by linarith [sqrt_polytropicSoundSpeedSq_le_roe_self hγ hn hU])

/-- General uniform-state evaluation of `eulerEinfeldtRight` on `eulerAdmissibleSet d` for
$\gamma > 1$ and $\|\mathbf{n}\| = 1$. -/
theorem eulerEinfeldtRight_self_eq {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerEinfeldtRight γ n U U =
      inner ℝ n (velocityOfCons U) +
        Real.sqrt ((γ - 1) *
          (specificTotalEnthalpy γ U - (1 / 2) * (inner ℝ n (velocityOfCons U)) ^ 2)) := by
  rw [eulerEinfeldtRight_def, einfeldtRightSpeed_def, roeAverage_self, roeSoundSpeed_def,
    roeSoundSpeedSq_def, roeAverage_self, roeAverage_self]
  exact max_eq_right (by linarith [sqrt_polytropicSoundSpeedSq_le_roe_self hγ hn hU])

private lemma roeSoundSpeed_self_of_align {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0)
    (halign : velocityOfCons U = inner ℝ n (velocityOfCons U) • n) :
    roeSoundSpeed γ U.1 U.1 (inner ℝ n (velocityOfCons U)) (inner ℝ n (velocityOfCons U))
        (specificTotalEnthalpy γ U) (specificTotalEnthalpy γ U) =
      Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) := by
  have hnorm : ‖velocityOfCons U‖ ^ 2 = (inner ℝ n (velocityOfCons U)) ^ 2 := by
    conv_lhs => rw [halign]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn, one_pow, mul_one]
  rw [roeSoundSpeed_def, roeSoundSpeedSq_def, roeAverage_self, roeAverage_self,
    specificTotalEnthalpy_eq_soundSpeedSq_add_kinetic hρ hγ, hnorm]
  congr 1; field_simp [sub_ne_zero.mpr hγ]; ring

/-- **Uniform-State Acoustic Consistency of `eulerEinfeldtLeft`**: whenever the fluid velocity is
normal-aligned ($\mathbf{u}(\mathbf{U}) = \langle \mathbf{n}, \mathbf{u}(\mathbf{U})\rangle
\mathbf{n}$, which holds unconditionally in 1D), `eulerEinfeldtLeft γ n U U` collapses to the exact
left acoustic characteristic speed $u_{\mathbf{n}} - c$. -/
theorem eulerEinfeldtLeft_self {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0)
    (halign : velocityOfCons U = inner ℝ n (velocityOfCons U) • n) :
    eulerEinfeldtLeft γ n U U =
      inner ℝ n (velocityOfCons U) -
        Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) := by
  rw [eulerEinfeldtLeft_def, roeAverage_self, roeSoundSpeed_self_of_align hγ hn hρ halign,
    einfeldtLeftSpeed_self]

/-- **Uniform-State Acoustic Consistency of `eulerEinfeldtRight`**: for normal-aligned velocity,
`eulerEinfeldtRight γ n U U` collapses to the exact right acoustic speed $u_{\mathbf{n}} + c$. -/
theorem eulerEinfeldtRight_self {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0)
    (halign : velocityOfCons U = inner ℝ n (velocityOfCons U) • n) :
    eulerEinfeldtRight γ n U U =
      inner ℝ n (velocityOfCons U) +
        Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) := by
  rw [eulerEinfeldtRight_def, roeAverage_self, roeSoundSpeed_self_of_align hγ hn hρ halign,
    einfeldtRightSpeed_self]

private lemma velocityOfCons_align_fin1 {n : EuclideanSpace ℝ (Fin 1)} (hn : ‖n‖ = 1)
    (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    velocityOfCons U = inner ℝ n (velocityOfCons U) • n := by
  have hn2 : n 0 ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hn
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_one] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  ext i; fin_cases i
  rw [PiLp.smul_apply, smul_eq_mul, inner_eq_sum_mul_euclideanSpace, Fin.sum_univ_one]
  calc
    velocityOfCons U 0 = n 0 ^ 2 * velocityOfCons U 0 := by rw [hn2, one_mul]
    _ = n 0 * velocityOfCons U 0 * n 0 := by ring

/-- Unconditional 1D uniform-state collapse on `Fin 1`: `eulerEinfeldtLeft γ n U U = u - c`. -/
theorem eulerEinfeldtLeft_self_fin1 {γ : ℝ} (hγ : γ ≠ 1)
    {n : EuclideanSpace ℝ (Fin 1)} (hn : ‖n‖ = 1)
    {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hρ : U.1 ≠ 0) :
    eulerEinfeldtLeft γ n U U =
      inner ℝ n (velocityOfCons U) -
        Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) :=
  eulerEinfeldtLeft_self hγ hn hρ (velocityOfCons_align_fin1 hn U)

/-- Unconditional 1D uniform-state collapse on `Fin 1`: `eulerEinfeldtRight γ n U U = u + c`. -/
theorem eulerEinfeldtRight_self_fin1 {γ : ℝ} (hγ : γ ≠ 1)
    {n : EuclideanSpace ℝ (Fin 1)} (hn : ‖n‖ = 1)
    {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hρ : U.1 ≠ 0) :
    eulerEinfeldtRight γ n U U =
      inner ℝ n (velocityOfCons U) +
        Real.sqrt (polytropicSoundSpeedSq γ U.1 (eulerPressureOfCons γ U)) :=
  eulerEinfeldtRight_self hγ hn hρ (velocityOfCons_align_fin1 hn U)

/-- **Exact Reflection Anti-Symmetry of `eulerEinfeldtLeft`** under face orientation reversal
$(\mathbf{n}, \mathbf{U}_L, \mathbf{U}_R) \mapsto (-\mathbf{n}, \mathbf{U}_R, \mathbf{U}_L)$ for
positive densities $\rho_L, \rho_R > 0$. -/
theorem eulerEinfeldtLeft_neg {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    {UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hUL : 0 < UL.1) (hUR : 0 < UR.1) :
    eulerEinfeldtLeft γ (-n) UR UL = -eulerEinfeldtRight γ n UL UR := by
  rw [eulerEinfeldtLeft_def, eulerEinfeldtRight_def, inner_neg_left, inner_neg_left,
    roeAverage_neg, roeAverage_swap hUL hUR, roeSoundSpeed_reverse γ hUL hUR,
    einfeldtLeftSpeed_reverse]

/-- **Exact Reflection Anti-Symmetry of `eulerEinfeldtRight`** under face orientation reversal
$(\mathbf{n}, \mathbf{U}_L, \mathbf{U}_R) \mapsto (-\mathbf{n}, \mathbf{U}_R, \mathbf{U}_L)$ for
positive densities $\rho_L, \rho_R > 0$. -/
theorem eulerEinfeldtRight_neg {d : ℕ} (γ : ℝ) (n : EuclideanSpace ℝ (Fin d))
    {UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hUL : 0 < UL.1) (hUR : 0 < UR.1) :
    eulerEinfeldtRight γ (-n) UR UL = -eulerEinfeldtLeft γ n UL UR := by
  rw [eulerEinfeldtRight_def, eulerEinfeldtLeft_def, inner_neg_left, inner_neg_left,
    roeAverage_neg, roeAverage_swap hUL hUR, roeSoundSpeed_reverse γ hUL hUR,
    einfeldtRightSpeed_reverse]

/-- **Orthogonal Invariance of `eulerEinfeldtLeft`** under any $Q \in O(d)$. -/
@[simp, grind =]
theorem eulerEinfeldtLeft_rotateCons {d : ℕ} (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d)) (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerEinfeldtLeft γ (Q n) (rotateCons Q UL) (rotateCons Q UR) =
      eulerEinfeldtLeft γ n UL UR := by
  rw [eulerEinfeldtLeft_def, eulerEinfeldtLeft_def, velocityOfCons_rotateCons,
    velocityOfCons_rotateCons, Q.inner_map_map, Q.inner_map_map, rotateCons_fst, rotateCons_fst,
    eulerPressureOfCons_rotateCons, specificTotalEnthalpy_rotateCons,
    specificTotalEnthalpy_rotateCons]

/-- **Orthogonal Invariance of `eulerEinfeldtRight`** under any $Q \in O(d)$. -/
@[simp, grind =]
theorem eulerEinfeldtRight_rotateCons {d : ℕ} (γ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d)) (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerEinfeldtRight γ (Q n) (rotateCons Q UL) (rotateCons Q UR) =
      eulerEinfeldtRight γ n UL UR := by
  rw [eulerEinfeldtRight_def, eulerEinfeldtRight_def, velocityOfCons_rotateCons,
    velocityOfCons_rotateCons, Q.inner_map_map, Q.inner_map_map, rotateCons_fst, rotateCons_fst,
    eulerPressureOfCons_rotateCons, specificTotalEnthalpy_rotateCons,
    specificTotalEnthalpy_rotateCons]

/-- **Unconditional Diagonal Consistency of the Rotated HLLE Flux** on `eulerAdmissibleSet (d + 1)`
without external wave-speed hypotheses. -/
theorem rotatedHLLFlux_eulerEinfeldt_self {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {n : EuclideanSpace ℝ (Fin (d + 1))} (hn : ‖n‖ = 1)
    {Q : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hQ : Q n = EuclideanSpace.single 0 (1 : ℝ))
    {U : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ} (hU : U ∈ eulerAdmissibleSet (d + 1)) :
    rotatedHLLFlux γ (eulerEinfeldtLeft γ n U U) (eulerEinfeldtRight γ n U U) Q U U =
      eulerNormalFlux γ n U :=
  rotatedHLLFlux_self γ hQ (eulerEinfeldtLeft_lt_eulerEinfeldtRight hγ hn hU hU) U

/-- **Unconditional Opposite-Normal Face Conservation of the Rotated HLLE Flux** on
`eulerAdmissibleSet (d + 1)` for any independent local alignments $Q_L\mathbf{n} = \mathbf{e}_0$ and
$Q_R(-\mathbf{n}) = \mathbf{e}_0$. -/
theorem rotatedHLLFlux_eulerEinfeldt_reverse {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {n : EuclideanSpace ℝ (Fin (d + 1))} (hn : ‖n‖ = 1)
    {QL QR : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    (hL : QL n = EuclideanSpace.single 0 (1 : ℝ))
    (hR : QR (-n) = EuclideanSpace.single 0 (1 : ℝ))
    {UL UR : ℝ × EuclideanSpace ℝ (Fin (d + 1)) × ℝ}
    (hUL : UL ∈ eulerAdmissibleSet (d + 1)) (hUR : UR ∈ eulerAdmissibleSet (d + 1)) :
    rotatedHLLFlux γ (eulerEinfeldtLeft γ (-n) UR UL) (eulerEinfeldtRight γ (-n) UR UL) QR UR UL =
      -rotatedHLLFlux γ (eulerEinfeldtLeft γ n UL UR) (eulerEinfeldtRight γ n UL UR) QL UL UR := by
  rw [eulerEinfeldtLeft_neg γ n hUL.1 hUR.1, eulerEinfeldtRight_neg γ n hUL.1 hUR.1]
  exact rotatedHLLFlux_reverse γ hL hR (eulerEinfeldtLeft_lt_eulerEinfeldtRight hγ hn hUL hUR) UL UR

end RoeEinfeldt

/-! ### 6. Domain-Authentic 2D and 3D Oblique Riemann Witnesses (`γ = 7 / 5`) -/

section Witnesses

/-- Non-axis oblique unit normal $\mathbf{n}_{2\mathrm{D}} = (3/5, 4/5) \in \mathbb{R}^2$. -/
def obliqueNormal2D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]

theorem obliqueNormal2D_def : obliqueNormal2D = WithLp.toLp 2 ![3 / 5, 4 / 5] := rfl

/-- `obliqueNormal2D` has unit Euclidean norm. -/
theorem norm_obliqueNormal2D : ‖obliqueNormal2D‖ = 1 := by
  rw [obliqueNormal2D_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num

/-- Concrete 2D $SO(2)$ alignment witness on `obliqueNormal2D`. -/
theorem so2Align_obliqueNormal2D_witness :
    so2Align obliqueNormal2D norm_obliqueNormal2D obliqueNormal2D =
      EuclideanSpace.single 0 (1 : ℝ) ∧
    LinearMap.det (so2Align obliqueNormal2D norm_obliqueNormal2D).toLinearMap = 1 :=
  ⟨so2Align_apply_self obliqueNormal2D norm_obliqueNormal2D,
    det_so2Align obliqueNormal2D norm_obliqueNormal2D⟩

/-- Non-axis oblique unit normal $\mathbf{n}_{3\mathrm{D}} = (3/5, 4/5, 0) \in \mathbb{R}^3$. -/
def obliqueNormal3D : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 4 / 5, 0]

theorem obliqueNormal3D_def : obliqueNormal3D = WithLp.toLp 2 ![3 / 5, 4 / 5, 0] := rfl

/-- `obliqueNormal3D` has unit Euclidean norm. -/
theorem norm_obliqueNormal3D : ‖obliqueNormal3D‖ = 1 := by
  rw [obliqueNormal3D_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num

/-- High-pressure moving 3D air left state ($\rho = 1$, $\mathbf{m} = (1, 1/2, -1/2)$, $E = 4$). -/
def obliqueLeftAir3D : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ :=
  (1, WithLp.toLp 2 ![1, 1 / 2, -(1 / 2)], 4)

theorem obliqueLeftAir3D_def :
    obliqueLeftAir3D = (1, WithLp.toLp 2 ![1, 1 / 2, -(1 / 2)], 4) := rfl

/-- Low-pressure moving 3D air right state ($\rho = 1/4$, $\mathbf{m} = (0, 1/4, 0)$, $E = 1$). -/
def obliqueRightAir3D : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ :=
  (1 / 4, WithLp.toLp 2 ![0, 1 / 4, 0], 1)

theorem obliqueRightAir3D_def :
    obliqueRightAir3D = (1 / 4, WithLp.toLp 2 ![0, 1 / 4, 0], 1) := rfl

/-- `obliqueLeftAir3D` belongs to `eulerAdmissibleSet 3`. -/
theorem obliqueLeftAir3D_mem_eulerAdmissibleSet : obliqueLeftAir3D ∈ eulerAdmissibleSet 3 := by
  rw [mem_eulerAdmissibleSet_iff, obliqueLeftAir3D_def]; refine ⟨by norm_num, ?_⟩
  have hnorm : ‖(WithLp.toLp 2 ![1, 1 / 2, -(1 / 2)] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 3 / 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_three]; norm_num
  dsimp only; rw [hnorm]; norm_num

/-- `obliqueRightAir3D` belongs to `eulerAdmissibleSet 3`. -/
theorem obliqueRightAir3D_mem_eulerAdmissibleSet : obliqueRightAir3D ∈ eulerAdmissibleSet 3 := by
  rw [mem_eulerAdmissibleSet_iff, obliqueRightAir3D_def]; refine ⟨by norm_num, ?_⟩
  have hnorm : ‖(WithLp.toLp 2 ![0, 1 / 4, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 / 16 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_three]; norm_num
  dsimp only; rw [hnorm]; norm_num

/-- Joint non-vacuity witness on 3D air ($\gamma = 7 / 5$) across `(obliqueLeftAir3D,
obliqueRightAir3D)` along `obliqueNormal3D`: distinct admissible moving states with non-collinear
tangential gauge freedom simultaneously satisfy strict Einfeldt wave-speed ordering, tangential-
frame independence, and opposite-normal HLLE face conservation. -/
theorem rotatedHLLE_oblique3D_witness :
    let γ : ℝ := 7 / 5
    let n := obliqueNormal3D
    let UL := obliqueLeftAir3D
    let UR := obliqueRightAir3D
    let QL₁ := householderAlign n
    let QL₂ := (householderAlign n).trans fin3TangentialFlip
    let QR := householderAlign (-n)
    UL ≠ UR ∧
    QL₁ ≠ QL₂ ∧
    eulerEinfeldtLeft γ n UL UR < eulerEinfeldtRight γ n UL UR ∧
    rotatedHLLFlux γ (eulerEinfeldtLeft γ n UL UR) (eulerEinfeldtRight γ n UL UR) QL₁ UL UR =
      rotatedHLLFlux γ (eulerEinfeldtLeft γ n UL UR) (eulerEinfeldtRight γ n UL UR) QL₂ UL UR ∧
    rotatedHLLFlux γ (eulerEinfeldtLeft γ (-n) UR UL) (eulerEinfeldtRight γ (-n) UR UL) QR UR UL =
      -rotatedHLLFlux γ (eulerEinfeldtLeft γ n UL UR) (eulerEinfeldtRight γ n UL UR) QL₁ UL UR := by
  intro γ n UL UR QL₁ QL₂ QR
  have hγ : (1 : ℝ) < γ := by norm_num [γ]
  have hn : ‖n‖ = 1 := norm_obliqueNormal3D
  have hmn : ‖-n‖ = 1 := by rw [norm_neg, hn]
  have hUL := obliqueLeftAir3D_mem_eulerAdmissibleSet
  have hUR := obliqueRightAir3D_mem_eulerAdmissibleSet
  have hQL₁ : QL₁ n = EuclideanSpace.single 0 (1 : ℝ) := householderAlign_apply_self hn
  have hQL₂ : QL₂ n = EuclideanSpace.single 0 (1 : ℝ) := by
    change fin3TangentialFlip (QL₁ n) = _; rw [hQL₁, fin3TangentialFlip_single_zero]
  have hQR : QR (-n) = EuclideanSpace.single 0 (1 : ℝ) := householderAlign_apply_self hmn
  refine ⟨?_, ?_, eulerEinfeldtLeft_lt_eulerEinfeldtRight hγ hn hUL hUR,
    rotatedHLLFlux_congr γ _ _ hQL₁ hQL₂ UL UR,
    rotatedHLLFlux_eulerEinfeldt_reverse hγ hn hQL₁ hQR hUL hUR⟩
  · intro heq
    have hρ := congrArg Prod.fst heq
    norm_num [UL, UR, obliqueLeftAir3D_def, obliqueRightAir3D_def] at hρ
  · intro heq
    have hv := congrArg (fun Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      Q ((householderAlign n).symm (EuclideanSpace.single 1 (1 : ℝ))) 1) heq
    dsimp only [QL₁, QL₂] at hv
    simp [fin3TangentialFlip_def] at hv; norm_num at hv

end Witnesses

end CompressibleEuler

end
