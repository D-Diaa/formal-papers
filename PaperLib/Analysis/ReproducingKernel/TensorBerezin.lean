module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.ReproducingKernel.Berezin
public import PaperLib.Analysis.ReproducingKernel.DiskMultiplierBerezin

/-!
# Tensor Product Reproducing Kernel Hilbert Spaces and Multiplicativity of Berezin Invariants

Given scalar reproducing kernel Hilbert spaces `H₁` over `X₁` and `H₂` over `X₂` (`RKHS 𝕜 H₁ X₁ 𝕜`
and `RKHS 𝕜 H₂ X₂ 𝕜` over `RCLike 𝕜`), this module equips the completed Hilbert tensor product
`HilbertTensor 𝕜 H₁ H₂` with its canonical scalar `RKHS` structure over `X₁ × X₂`, proves pure
tensor evaluation and reproducing kernel factorization identities, and establishes exact
multiplicativity of both the Berezin number and the Berezin norm under completed tensor products
`HilbertTensor.mapL` of bounded linear operators. Concrete witnesses on the bidisk Hardy space
`HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace` and tensor Jordan/Hardy shifts illustrate
both faithful and degenerate regimes.

## Main declarations

- Tensor product `RKHS` structure (`RKHS`): `instRKHSHilbertTensor`, `hilbertTensor_coe_apply`,
  `tmul_apply`, `scalarKer_hilbertTensor`, `norm_scalarKer_hilbertTensor`,
  `scalarKer_hilbertTensor_ne_zero_iff`, `normKerFun_hilbertTensor`.
- Berezin factorization and exact multiplicativity (`RKHS`): `berezinSymbol_mapL`,
  `berezinSet_mapL`, `berezinNumber_mapL`, `berezinNorm_mapL`.
- Bidisk and mixed tensor-shift witnesses (`RKHS`):
  `berezinNumber_mapL_hardyShift_hardyShift`, `berezinNorm_mapL_hardyShift_hardyShift`,
  `norm_mapL_hardyShift_hardyShift`, `mapL_jordanShiftFinTwo_hardyShift_witness`.
-/

public noncomputable section

open ContinuousLinearMap InnerProductSpace Set Submodule
open scoped ComplexConjugate InnerProductSpace TauCeti.HardySpace

namespace RKHS

/-! ### 1. Canonical Tensor Product `RKHS` Structure on `HilbertTensor 𝕜 H₁ H₂` -/

section TensorRKHS

variable {𝕜 X₁ X₂ : Type*} [RCLike 𝕜]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [RKHS 𝕜 H₁ X₁ 𝕜]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [RKHS 𝕜 H₂ X₂ 𝕜]

private lemma apply_eq_zero_of_forall_scalarKer {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]
    {L : H →L[𝕜] 𝕜} (hL : ∀ x : X, L (scalarKer H x) = 0) (f : H) : L f = 0 := by
  have hle : (Submodule.span 𝕜 (Set.range (scalarKer H))).topologicalClosure ≤ L.ker :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hL x)) L.isClosed_ker
  rw [topologicalClosure_span_scalarKer H] at hle
  exact hle Submodule.mem_top

/-- Canonical scalar `RKHS` structure on the completed Hilbert tensor product
`HilbertTensor 𝕜 H₁ H₂` over `X₁ × X₂`, evaluating `u` at `p = (x₁, x₂)` by pairing against
`HilbertTensor.tmul 𝕜 (scalarKer H₁ p.1) (scalarKer H₂ p.2)`. -/
instance instRKHSHilbertTensor : RKHS 𝕜 (HilbertTensor 𝕜 H₁ H₂) (X₁ × X₂) 𝕜 where
  coeCLM := ContinuousLinearMap.pi fun p : X₁ × X₂ ↦
    innerSL 𝕜 (HilbertTensor.tmul 𝕜 (scalarKer H₁ p.1) (scalarKer H₂ p.2))
  coeCLM_injective := by
    refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_
    have hpair : ∀ (x₁ : X₁) (x₂ : X₂),
        ⟪HilbertTensor.tmul 𝕜 (scalarKer H₁ x₁) (scalarKer H₂ x₂), u⟫_𝕜 = 0 :=
      fun x₁ x₂ ↦ congrFun hu (x₁, x₂)
    have hright : ∀ (x₁ : X₁) (f₂ : H₂),
        ⟪u, HilbertTensor.tmul 𝕜 (scalarKer H₁ x₁) f₂⟫_𝕜 = 0 := fun x₁ f₂ ↦ by
      simpa using apply_eq_zero_of_forall_scalarKer
        (L := (innerSL 𝕜 u).comp (HilbertTensor.tmulRight 𝕜 (scalarKer H₁ x₁)))
        (fun x₂ ↦ by
          simp only [comp_apply, HilbertTensor.tmulRight_apply, innerSL_apply_apply]
          rw [← inner_conj_symm, hpair x₁ x₂, map_zero])
        f₂
    refine HilbertTensor.ext_inner_tmul_right fun f₁ f₂ ↦ ?_
    rw [inner_zero_left]
    simpa using apply_eq_zero_of_forall_scalarKer
      (L := (innerSL 𝕜 u).comp (HilbertTensor.tmulLeft 𝕜 f₂))
      (fun x₁ ↦ by
        simp only [comp_apply, HilbertTensor.tmulLeft_apply, innerSL_apply_apply]
        exact hright x₁ f₂)
      f₁

/-- Pointwise evaluation of `u : HilbertTensor 𝕜 H₁ H₂` at `p : X₁ × X₂`. -/
theorem hilbertTensor_coe_apply (u : HilbertTensor 𝕜 H₁ H₂) (p : X₁ × X₂) :
    u p = ⟪HilbertTensor.tmul 𝕜 (scalarKer H₁ p.1) (scalarKer H₂ p.2), u⟫_𝕜 := by
  change (ContinuousLinearMap.pi fun q : X₁ × X₂ ↦
    innerSL 𝕜 (HilbertTensor.tmul 𝕜 (scalarKer H₁ q.1) (scalarKer H₂ q.2))) u p = _
  simp

/-- Pure tensors evaluate as pointwise products `(tmul 𝕜 f₁ f₂) p = f₁ p.1 * f₂ p.2`. -/
@[simp, grind =]
theorem tmul_apply (f₁ : H₁) (f₂ : H₂) (p : X₁ × X₂) :
    (HilbertTensor.tmul 𝕜 f₁ f₂) p = f₁ p.1 * f₂ p.2 := by
  rw [hilbertTensor_coe_apply, HilbertTensor.inner_tmul, inner_scalarKer_left, inner_scalarKer_left]

/-- Factorization of the reproducing kernel of `HilbertTensor 𝕜 H₁ H₂`:
`scalarKer (HilbertTensor 𝕜 H₁ H₂) p = tmul 𝕜 (scalarKer H₁ p.1) (scalarKer H₂ p.2)`. -/
@[simp]
theorem scalarKer_hilbertTensor (p : X₁ × X₂) :
    scalarKer (HilbertTensor 𝕜 H₁ H₂) p =
      HilbertTensor.tmul 𝕜 (scalarKer H₁ p.1) (scalarKer H₂ p.2) :=
  ext_inner_right 𝕜 fun u ↦ by rw [inner_scalarKer_left, hilbertTensor_coe_apply]

/-- Factorization of the reproducing kernel norm on `HilbertTensor 𝕜 H₁ H₂`. -/
theorem norm_scalarKer_hilbertTensor (p : X₁ × X₂) :
    ‖scalarKer (HilbertTensor 𝕜 H₁ H₂) p‖ = ‖scalarKer H₁ p.1‖ * ‖scalarKer H₂ p.2‖ := by
  rw [scalarKer_hilbertTensor, HilbertTensor.norm_tmul]

/-- Non-vanishing criterion for the reproducing kernel of `HilbertTensor 𝕜 H₁ H₂` at `p`. -/
theorem scalarKer_hilbertTensor_ne_zero_iff {p : X₁ × X₂} :
    scalarKer (HilbertTensor 𝕜 H₁ H₂) p ≠ 0 ↔
      scalarKer H₁ p.1 ≠ 0 ∧ scalarKer H₂ p.2 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_scalarKer_hilbertTensor, mul_ne_zero_iff, norm_ne_zero_iff,
    norm_ne_zero_iff]

/-- Factorization of the normalized reproducing kernel on `HilbertTensor 𝕜 H₁ H₂` (valid at all
points `p : X₁ × X₂`, including points where a factor kernel vanishes). -/
@[simp]
theorem normKerFun_hilbertTensor (p : X₁ × X₂) :
    normKerFun (HilbertTensor 𝕜 H₁ H₂) p =
      HilbertTensor.tmul 𝕜 (normKerFun H₁ p.1) (normKerFun H₂ p.2) := by
  rw [normKerFun_eq_smul, norm_scalarKer_hilbertTensor, scalarKer_hilbertTensor,
    RCLike.ofReal_mul, mul_inv_rev, mul_comm, ← smul_smul, ← HilbertTensor.smul_tmul',
    HilbertTensor.smul_tmul, ← HilbertTensor.smul_tmul', ← normKerFun_eq_smul,
    ← normKerFun_eq_smul]

/-! ### 2. Multiplicativity of Berezin Symbol, Berezin Number, and Berezin Norm -/

/-- Factorization of the Berezin symbol of a completed tensor operator
`HilbertTensor.mapL T₁ T₂` at `p : X₁ × X₂`. -/
@[grind =]
theorem berezinSymbol_mapL (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) (p : X₁ × X₂) :
    berezinSymbol (HilbertTensor.mapL T₁ T₂) p =
      berezinSymbol T₁ p.1 * berezinSymbol T₂ p.2 := by
  rw [berezinSymbol_def, normKerFun_hilbertTensor, HilbertTensor.mapL_tmul,
    HilbertTensor.inner_tmul, ← berezinSymbol_def, ← berezinSymbol_def]

/-- Setwise product formula for the Berezin set of `HilbertTensor.mapL T₁ T₂`. -/
theorem berezinSet_mapL (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) :
    berezinSet (HilbertTensor.mapL T₁ T₂) =
      Set.image2 (· * ·) (berezinSet T₁) (berezinSet T₂) := by
  ext z
  simp only [mem_berezinSet_iff, berezinSymbol_mapL, Set.mem_image2, Prod.exists]
  exact ⟨fun ⟨x₁, x₂, hz⟩ ↦ ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, hz⟩,
    fun ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, hz⟩ ↦ ⟨x₁, x₂, hz⟩⟩

/-- **Multiplicativity of the Berezin number on tensor products**:
`berezinNumber (HilbertTensor.mapL T₁ T₂) = berezinNumber T₁ * berezinNumber T₂`. -/
@[simp, grind =]
theorem berezinNumber_mapL (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) :
    berezinNumber (HilbertTensor.mapL T₁ T₂) = berezinNumber T₁ * berezinNumber T₂ := by
  refine le_antisymm ?_ ?_
  · rw [berezinNumber_le_iff (mul_nonneg (berezinNumber_nonneg T₁) (berezinNumber_nonneg T₂))]
    intro p
    rw [berezinSymbol_mapL, norm_mul]
    exact mul_le_mul (norm_berezinSymbol_le_berezinNumber T₁ p.1)
      (norm_berezinSymbol_le_berezinNumber T₂ p.2) (norm_nonneg _) (berezinNumber_nonneg T₁)
  · set C : ℝ := berezinNumber (HilbertTensor.mapL T₁ T₂)
    have hC : 0 ≤ C := berezinNumber_nonneg _
    by_cases h1 : berezinNumber T₁ = 0
    · rw [h1, zero_mul]; exact hC
    · have h1_pos : 0 < berezinNumber T₁ :=
        lt_of_le_of_ne (berezinNumber_nonneg T₁) (Ne.symm h1)
      have hpair : ∀ (x₁ : X₁) (x₂ : X₂),
          ‖berezinSymbol T₁ x₁‖ * ‖berezinSymbol T₂ x₂‖ ≤ C := fun x₁ x₂ ↦ by
        rw [← norm_mul, ← berezinSymbol_mapL T₁ T₂ (x₁, x₂)]
        exact norm_berezinSymbol_le_berezinNumber (HilbertTensor.mapL T₁ T₂) (x₁, x₂)
      have hstep : ∀ x₂ : X₂, berezinNumber T₁ * ‖berezinSymbol T₂ x₂‖ ≤ C := fun x₂ ↦ by
        by_cases hx₂ : ‖berezinSymbol T₂ x₂‖ = 0
        · rw [hx₂, mul_zero]; exact hC
        · have hx₂_pos : 0 < ‖berezinSymbol T₂ x₂‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx₂)
          rw [← le_div_iff₀ hx₂_pos, berezinNumber_le_iff (div_nonneg hC hx₂_pos.le)]
          exact fun x₁ ↦ (le_div_iff₀ hx₂_pos).mpr (hpair x₁ x₂)
      rw [mul_comm, ← le_div_iff₀ h1_pos, berezinNumber_le_iff (div_nonneg hC h1_pos.le)]
      exact fun x₂ ↦ (le_div_iff₀ h1_pos).mpr (by rw [mul_comm]; exact hstep x₂)

/-- **Multiplicativity of the Berezin norm on tensor products**:
`berezinNorm (HilbertTensor.mapL T₁ T₂) = berezinNorm T₁ * berezinNorm T₂`. -/
@[simp, grind =]
theorem berezinNorm_mapL (T₁ : H₁ →L[𝕜] H₁) (T₂ : H₂ →L[𝕜] H₂) :
    berezinNorm (HilbertTensor.mapL T₁ T₂) = berezinNorm T₁ * berezinNorm T₂ := by
  have hpt : ∀ p : X₁ × X₂,
      ‖HilbertTensor.mapL T₁ T₂ (normKerFun (HilbertTensor 𝕜 H₁ H₂) p)‖ =
        ‖T₁ (normKerFun H₁ p.1)‖ * ‖T₂ (normKerFun H₂ p.2)‖ := fun p ↦ by
    rw [normKerFun_hilbertTensor, HilbertTensor.mapL_tmul, HilbertTensor.norm_tmul]
  refine le_antisymm ?_ ?_
  · rw [berezinNorm_le_iff (mul_nonneg (berezinNorm_nonneg T₁) (berezinNorm_nonneg T₂))]
    intro p
    rw [hpt p]
    exact mul_le_mul (norm_apply_normKerFun_le_berezinNorm T₁ p.1)
      (norm_apply_normKerFun_le_berezinNorm T₂ p.2) (norm_nonneg _) (berezinNorm_nonneg T₁)
  · set C : ℝ := berezinNorm (HilbertTensor.mapL T₁ T₂)
    have hC : 0 ≤ C := berezinNorm_nonneg _
    by_cases h1 : berezinNorm T₁ = 0
    · rw [h1, zero_mul]; exact hC
    · have h1_pos : 0 < berezinNorm T₁ :=
        lt_of_le_of_ne (berezinNorm_nonneg T₁) (Ne.symm h1)
      have hpair : ∀ (x₁ : X₁) (x₂ : X₂),
          ‖T₁ (normKerFun H₁ x₁)‖ * ‖T₂ (normKerFun H₂ x₂)‖ ≤ C := fun x₁ x₂ ↦ by
        rw [← hpt (x₁, x₂)]
        exact norm_apply_normKerFun_le_berezinNorm (HilbertTensor.mapL T₁ T₂) (x₁, x₂)
      have hstep : ∀ x₂ : X₂, berezinNorm T₁ * ‖T₂ (normKerFun H₂ x₂)‖ ≤ C := fun x₂ ↦ by
        by_cases hx₂ : ‖T₂ (normKerFun H₂ x₂)‖ = 0
        · rw [hx₂, mul_zero]; exact hC
        · have hx₂_pos : 0 < ‖T₂ (normKerFun H₂ x₂)‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx₂)
          rw [← le_div_iff₀ hx₂_pos, berezinNorm_le_iff (div_nonneg hC hx₂_pos.le)]
          exact fun x₁ ↦ (le_div_iff₀ hx₂_pos).mpr (hpair x₁ x₂)
      rw [mul_comm, ← le_div_iff₀ h1_pos, berezinNorm_le_iff (div_nonneg hC h1_pos.le)]
      exact fun x₂ ↦ (le_div_iff₀ h1_pos).mpr (by rw [mul_comm]; exact hstep x₂)

end TensorRKHS

/-! ### 3. Bidisk Hardy Shift and Mixed Jordan–Hardy Tensor Witnesses -/

section TensorWitnesses

open scoped RKHS

/-- On the bidisk Hardy RKHS `HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace`, the tensor
product shift `HilbertTensor.mapL hardyShift hardyShift` has Berezin number `1`. -/
theorem berezinNumber_mapL_hardyShift_hardyShift :
    berezinNumber (HilbertTensor.mapL TauCeti.hardyShift TauCeti.hardyShift) = 1 := by
  rw [berezinNumber_mapL, berezinNumber_hardyShift, mul_one]

/-- On the bidisk Hardy RKHS `HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace`, the tensor
product shift `HilbertTensor.mapL hardyShift hardyShift` has Berezin norm `1`. -/
theorem berezinNorm_mapL_hardyShift_hardyShift :
    berezinNorm (HilbertTensor.mapL TauCeti.hardyShift TauCeti.hardyShift) = 1 := by
  rw [berezinNorm_mapL, berezinNorm_hardyShift, mul_one]

/-- On the bidisk Hardy RKHS `HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace`, the tensor
product shift `HilbertTensor.mapL hardyShift hardyShift` has operator norm `1`. -/
theorem norm_mapL_hardyShift_hardyShift :
    ‖HilbertTensor.mapL TauCeti.hardyShift TauCeti.hardyShift‖ = 1 :=
  le_antisymm
    ((HilbertTensor.norm_mapL_le _ _).trans_eq (by rw [norm_hardyShift, mul_one]))
    (berezinNorm_mapL_hardyShift_hardyShift.symm.trans_le (berezinNorm_le_opNorm _))

/-- Mixed infinite-dimensional tensor witness on
`HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) TauCeti.HardySpace`:
`HilbertTensor.mapL jordanShiftFinTwo hardyShift` is nonzero with `berezinNorm = 1` and
`‖·‖ = 1`, yet `berezinNumber = 0`. -/
theorem mapL_jordanShiftFinTwo_hardyShift_witness :
    let T := HilbertTensor.mapL ContinuousLinearMap.jordanShiftFinTwo TauCeti.hardyShift
    T ≠ 0 ∧ berezinNumber T = 0 ∧ berezinNorm T = 1 ∧ ‖T‖ = 1 := by
  intro T
  have hber : berezinNumber T = 0 := by
    dsimp [T]
    rw [berezinNumber_mapL, berezinNumber_jordanShiftFinTwo, zero_mul]
  have hbnorm : berezinNorm T = 1 := by
    dsimp [T]
    rw [berezinNorm_mapL, berezinNorm_jordanShiftFinTwo, berezinNorm_hardyShift, mul_one]
  have hnorm : ‖T‖ = 1 :=
    le_antisymm
      ((HilbertTensor.norm_mapL_le _ _).trans_eq
        (by rw [ContinuousLinearMap.norm_jordanShiftFinTwo, norm_hardyShift, mul_one]))
      (hbnorm.symm.trans_le (berezinNorm_le_opNorm T))
  have hne : T ≠ 0 := fun h0 ↦ by
    rw [h0, berezinNorm_zero] at hbnorm
    exact one_ne_zero hbnorm.symm
  exact ⟨hne, hber, hbnorm, hnorm⟩

end TensorWitnesses

end RKHS
