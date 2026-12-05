module

public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
public import PaperLib.NumericalAnalysis.HybridHighOrder.LocalOperator
public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh

/-!
# Global Hybrid High-Order Spaces, Assembled Stiffness, Stability, and Source Error Estimates

Global Layer 3 theory for Hybrid High-Order (HHO) discretizations on polytopal meshes: global
assembly & norm equivalence, DG-to-HHO discrete Poincaré & `hatTh` stability, Strang 2nd lemma
& global source error estimates, and a concrete 1D 2-cell `k = 0` HHO witness.
-/
public section
noncomputable section
open scoped InnerProductSpace
namespace HybridHighOrder
/-! ### 1. Global Hybrid Space, Assembled Bilinear Form, and Global Norm Equivalence -/
section GlobalAssembly
variable {Cell V_T V_F0 : Type*} [Fintype Cell] [AddCommGroup V_T] [Module ℝ V_T]
  [AddCommGroup V_F0] [Module ℝ V_F0] {V_K V_F P : Cell → Type*}
  [∀ K, AddCommGroup (V_K K)] [∀ K, Module ℝ (V_K K)]
  [∀ K, SeminormedAddCommGroup (V_F K)] [∀ K, InnerProductSpace ℝ (V_F K)]
  [∀ K, AddCommGroup (P K)] [∀ K, Module ℝ (P K)]
/-- Global assembled HHO bilinear form `∑ K, localBilinForm_K η (restrict K v̂) (restrict K ŵ)`. -/
def globalBilinForm (restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K)
    (gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ) (p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K)
    (S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K) (scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K) (η : ℝ) :
    (V_T × V_F0) →ₗ[ℝ] (V_T × V_F0) →ₗ[ℝ] ℝ :=
  ∑ K, (localBilinForm (gradForm K) (p_K K) (S_F K) (scaleF K) η).compl₁₂ (restrict K) (restrict K)

/-- Squared global discrete HHO energy seminorm `∑ K, localEnergyNormSq_K (restrict K v̂)`. -/
def globalEnergyNormSq (restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K)
    (cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ) (traceK : ∀ K, V_K K →ₗ[ℝ] V_F K)
    (scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K) (v : V_T × V_F0) : ℝ :=
  ∑ K, localEnergyNormSq (cellGradForm K) (traceK K) (scaleF K) (restrict K v)

/-- Global discrete HHO energy seminorm `‖v̂‖_{V̂_h} = √(globalEnergyNormSq ... v̂)`. -/
def globalEnergyNorm (restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K)
    (cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ) (traceK : ∀ K, V_K K →ₗ[ℝ] V_F K)
    (scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K) (v : V_T × V_F0) : ℝ :=
  Real.sqrt (globalEnergyNormSq restrict cellGradForm traceK scaleF v)

/-- Global HHO norm equivalence `α * ‖v̂‖^2 ≤ â_h(η; v̂, v̂) ≤ β * ‖v̂‖^2` with `α, β > 0`. -/
def HasGlobalNormEquiv (restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K)
    (cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ) (traceK : ∀ K, V_K K →ₗ[ℝ] V_F K)
    (scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K) (gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ)
    (p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K) (S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K)
    (η α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ ∀ v : V_T × V_F0,
    α * globalEnergyNormSq restrict cellGradForm traceK scaleF v ≤
      globalBilinForm restrict gradForm p_K S_F scaleF η v v ∧
    globalBilinForm restrict gradForm p_K S_F scaleF η v v ≤
      β * globalEnergyNormSq restrict cellGradForm traceK scaleF v
section BilinProps
variable {restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K}
  {gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ} {p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K}
  {S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K} {scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K}
theorem globalBilinForm_def (η : ℝ) (v w : V_T × V_F0) :
    globalBilinForm restrict gradForm p_K S_F scaleF η v w = ∑ K,
      localBilinForm (gradForm K) (p_K K) (S_F K) (scaleF K) η (restrict K v) (restrict K w) := by
  simp [globalBilinForm]

@[simp, grind =] theorem globalBilinForm_apply (η : ℝ) (v w : V_T × V_F0) :
    globalBilinForm restrict gradForm p_K S_F scaleF η v w = ∑ K,
      (gradForm K (p_K K (restrict K v)) (p_K K (restrict K w)) +
        η * ⟪scaleF K (S_F K (restrict K v)), scaleF K (S_F K (restrict K w))⟫_ℝ) := by
  simp [globalBilinForm_def]

/-- Symmetry of `globalBilinForm` when each local gradient form is symmetric. -/
theorem globalBilinForm_symm (hSymm : ∀ K (u w : P K), gradForm K u w = gradForm K w u)
    (η : ℝ) (v w : V_T × V_F0) : globalBilinForm restrict gradForm p_K S_F scaleF η v w =
      globalBilinForm restrict gradForm p_K S_F scaleF η w v := by
  rw [globalBilinForm_def, globalBilinForm_def]; exact Finset.sum_congr rfl fun K _ ↦
    localBilinForm_symm (p_K K) (S_F K) (scaleF K) (hSymm K) η (restrict K v) (restrict K w)

/-- Positive semidefiniteness of `globalBilinForm` for `0 ≤ η`. -/
theorem globalBilinForm_self_nonneg (hNonneg : ∀ K (u : P K), 0 ≤ gradForm K u u)
    {η : ℝ} (hη : 0 ≤ η) (v : V_T × V_F0) :
    0 ≤ globalBilinForm restrict gradForm p_K S_F scaleF η v v := by
  rw [globalBilinForm_def]; exact Finset.sum_nonneg fun K _ ↦
    localBilinForm_self_nonneg (p_K K) (S_F K) (scaleF K) (hNonneg K) hη (restrict K v)

/-- Cauchy–Schwarz for `globalBilinForm`: `|â_h(v̂, ŵ)| ≤ √(â_h(v̂, v̂)) * √(â_h(ŵ, ŵ))`. -/
theorem abs_globalBilinForm_le_sqrt (hSymm : ∀ K (u w : P K), gradForm K u w = gradForm K w u)
    (hNonneg : ∀ K (u : P K), 0 ≤ gradForm K u u) {η : ℝ} (hη : 0 ≤ η) (v w : V_T × V_F0) :
    |globalBilinForm restrict gradForm p_K S_F scaleF η v w| ≤
      Real.sqrt (globalBilinForm restrict gradForm p_K S_F scaleF η v v) *
        Real.sqrt (globalBilinForm restrict gradForm p_K S_F scaleF η w w) := by
  let s (x : V_T × V_F0) (K : Cell) := Real.sqrt
    (localBilinForm (gradForm K) (p_K K) (S_F K) (scaleF K) η (restrict K x) (restrict K x))
  have hs (x : V_T × V_F0) : ∑ K, s x K ^ 2 =
      globalBilinForm restrict gradForm p_K S_F scaleF η x x := by
    rw [globalBilinForm_def]; exact Finset.sum_congr rfl fun K _ ↦ Real.sq_sqrt
      (localBilinForm_self_nonneg (p_K K) (S_F K) (scaleF K) (hNonneg K) hη (restrict K x))
  have h1 : |globalBilinForm restrict gradForm p_K S_F scaleF η v w| ≤ ∑ K, s v K * s w K := by
    rw [globalBilinForm_def]; exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun K _ ↦ abs_localBilinForm_le_sqrt (p_K K) (S_F K) (scaleF K)
        (hSymm K) (hNonneg K) hη (restrict K v) (restrict K w)
  refine h1.trans ?_
  rw [← sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow,
    Real.sq_sqrt (globalBilinForm_self_nonneg hNonneg hη v),
    Real.sq_sqrt (globalBilinForm_self_nonneg hNonneg hη w), ← hs v, ← hs w]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (s v) (s w)
end BilinProps
section EnergyProps
variable {restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K}
  {cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ}
  {traceK : ∀ K, V_K K →ₗ[ℝ] V_F K} {scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K}
theorem globalEnergyNormSq_def (v : V_T × V_F0) :
    globalEnergyNormSq restrict cellGradForm traceK scaleF v =
      ∑ K, localEnergyNormSq (cellGradForm K) (traceK K) (scaleF K) (restrict K v) := by rfl

@[simp, grind =] theorem globalEnergyNormSq_apply (v : V_T × V_F0) :
    globalEnergyNormSq restrict cellGradForm traceK scaleF v = ∑ K,
      (cellGradForm K (restrict K v).1 (restrict K v).1 +
        ‖scaleF K (traceK K (restrict K v).1 - (restrict K v).2)‖ ^ 2) := by
  simp [globalEnergyNormSq_def]

theorem globalEnergyNormSq_nonneg (hNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    (v : V_T × V_F0) : 0 ≤ globalEnergyNormSq restrict cellGradForm traceK scaleF v :=
  Finset.sum_nonneg fun K _ ↦ localEnergyNormSq_nonneg (traceK K) (scaleF K) (hNonneg K) _

theorem globalEnergyNormSq_zero :
    globalEnergyNormSq restrict cellGradForm traceK scaleF 0 = 0 := by
  simp [globalEnergyNormSq_apply]

theorem globalEnergyNorm_def (v : V_T × V_F0) :
    globalEnergyNorm restrict cellGradForm traceK scaleF v =
      Real.sqrt (globalEnergyNormSq restrict cellGradForm traceK scaleF v) := by rfl

theorem globalEnergyNorm_nonneg (v : V_T × V_F0) :
    0 ≤ globalEnergyNorm restrict cellGradForm traceK scaleF v := Real.sqrt_nonneg _

@[simp, grind =] theorem globalEnergyNorm_sq (hNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    (v : V_T × V_F0) : (globalEnergyNorm restrict cellGradForm traceK scaleF v) ^ 2 =
      globalEnergyNormSq restrict cellGradForm traceK scaleF v :=
  Real.sq_sqrt (globalEnergyNormSq_nonneg hNonneg v)

@[simp] theorem globalEnergyNorm_zero :
    globalEnergyNorm restrict cellGradForm traceK scaleF 0 = 0 := by simp [globalEnergyNorm_def]

/-- `globalEnergyNorm` coincides with `brokenNorm` of the cellwise local energy norms. -/
theorem globalEnergyNorm_eq_brokenNorm (hNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    (v : V_T × V_F0) : globalEnergyNorm restrict cellGradForm traceK scaleF v = brokenNorm (fun K ↦
      localEnergyNorm (cellGradForm K) (traceK K) (scaleF K) (restrict K v)) := by
  rw [globalEnergyNorm_def, brokenNorm_def, brokenNormSq_def, globalEnergyNormSq_def]; congr 1
  exact Finset.sum_congr rfl fun K _ ↦ (localEnergyNorm_sq (traceK K) (scaleF K) (hNonneg K) _).symm

@[simp] theorem globalEnergyNorm_smul (c : ℝ) (v : V_T × V_F0) :
    globalEnergyNorm restrict cellGradForm traceK scaleF (c • v) =
      |c| * globalEnergyNorm restrict cellGradForm traceK scaleF v := by
  have hsq : globalEnergyNormSq restrict cellGradForm traceK scaleF (c • v) =
      c ^ 2 * globalEnergyNormSq restrict cellGradForm traceK scaleF v := by
    rw [globalEnergyNormSq_apply, globalEnergyNormSq_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul,
        ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [globalEnergyNorm_def, globalEnergyNorm_def, hsq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

@[simp, grind =] theorem hasGlobalNormEquiv_iff {gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ}
    {p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K} {S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K} {η α β : ℝ} :
    HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β ↔
      0 < α ∧ 0 < β ∧ ∀ v : V_T × V_F0,
        α * globalEnergyNormSq restrict cellGradForm traceK scaleF v ≤
          globalBilinForm restrict gradForm p_K S_F scaleF η v v ∧
        globalBilinForm restrict gradForm p_K S_F scaleF η v v ≤
          β * globalEnergyNormSq restrict cellGradForm traceK scaleF v := by rfl

/-- Assembly of global norm equivalence from cellwise `HasLocalNormEquiv`. -/
theorem hasGlobalNormEquiv_of_local {gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ}
    {p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K} {S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K}
    {η α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hLocal : ∀ K, HasLocalNormEquiv (gradForm K) (p_K K)
      (S_F K) (scaleF K) (cellGradForm K) (traceK K) η α β) :
    HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β := by
  refine ⟨hα, hβ, fun v ↦ ⟨?_, ?_⟩⟩ <;> rw [globalEnergyNormSq_def, globalBilinForm_def,
    Finset.mul_sum]
  · exact Finset.sum_le_sum fun K _ ↦ ((hasLocalNormEquiv_iff.mp (hLocal K)).2.2 (restrict K v)).1
  · exact Finset.sum_le_sum fun K _ ↦ ((hasLocalNormEquiv_iff.mp (hLocal K)).2.2 (restrict K v)).2

/-- Off-diagonal continuity `|â_h(η; v̂, ŵ)| ≤ β * ‖v̂‖_{V̂_h} * ‖ŵ‖_{V̂_h}`. -/
theorem abs_globalBilinForm_le {gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ}
    {p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K} {S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K}
    (hSymm : ∀ K (u w : P K), gradForm K u w = gradForm K w u)
    (hNonneg : ∀ K (u : P K), 0 ≤ gradForm K u u) {η α β : ℝ} (hη : 0 ≤ η)
    (hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β)
    (v w : V_T × V_F0) : |globalBilinForm restrict gradForm p_K S_F scaleF η v w| ≤
      β * globalEnergyNorm restrict cellGradForm traceK scaleF v *
        globalEnergyNorm restrict cellGradForm traceK scaleF w := by
  have hbd (x : V_T × V_F0) : Real.sqrt (globalBilinForm restrict gradForm p_K S_F scaleF η x x) ≤
      Real.sqrt β * globalEnergyNorm restrict cellGradForm traceK scaleF x := by
    rw [globalEnergyNorm_def, ← Real.sqrt_mul hEq.2.1.le]; exact Real.sqrt_le_sqrt (hEq.2.2 x).2
  refine ((abs_globalBilinForm_le_sqrt hSymm hNonneg hη v w).trans <| mul_le_mul (hbd v) (hbd w)
    (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (globalEnergyNorm_nonneg _))).trans_eq ?_
  calc _ = (Real.sqrt β * Real.sqrt β) * globalEnergyNorm restrict cellGradForm traceK scaleF v *
          globalEnergyNorm restrict cellGradForm traceK scaleF w := by ring
    _ = _ := by rw [Real.mul_self_sqrt hEq.2.1.le]
end EnergyProps
end GlobalAssembly

/-! ### 2. Broken DG Gradient Seminorm, Discrete Poincaré Inequality, and Coercivity -/

section DiscretePoincare
variable {Cell Face V_T V_F0 : Type*} [Fintype Cell] [Fintype Face]
  [AddCommGroup V_T] [Module ℝ V_T] [AddCommGroup V_F0] [Module ℝ V_F0]
  {V_K V_F : Cell → Type*} [∀ K, AddCommGroup (V_K K)] [∀ K, Module ℝ (V_K K)]
  [∀ K, SeminormedAddCommGroup (V_F K)] [∀ K, InnerProductSpace ℝ (V_F K)]
  {J_F : Face → Type*} [∀ F, SeminormedAddCommGroup (J_F F)]
/-- Squared broken DG gradient seminorm `∑ K, cellGradForm K (v_T|_K) + ∑ F, ‖jump F v_T‖^2`. -/
def brokenDGGradNormSq (cellComp : ∀ K, V_T →ₗ[ℝ] V_K K)
    (cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ) (faceJump : ∀ F, V_T → J_F F)
    (v_T : V_T) : ℝ :=
  (∑ K, cellGradForm K (cellComp K v_T) (cellComp K v_T)) + ∑ F, ‖faceJump F v_T‖ ^ 2

/-- Broken DG gradient seminorm `|v_T|_{DG} = √(brokenDGGradNormSq ... v_T)`. -/
def brokenDGGradNorm (cellComp : ∀ K, V_T →ₗ[ℝ] V_K K)
    (cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ) (faceJump : ∀ F, V_T → J_F F)
    (v_T : V_T) : ℝ :=
  Real.sqrt (brokenDGGradNormSq cellComp cellGradForm faceJump v_T)
section DGProps
variable {cellComp : ∀ K, V_T →ₗ[ℝ] V_K K} {cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ}
  {faceJump : ∀ F, V_T → J_F F}
theorem brokenDGGradNormSq_def (v_T : V_T) : brokenDGGradNormSq cellComp cellGradForm faceJump v_T =
    (∑ K, cellGradForm K (cellComp K v_T) (cellComp K v_T)) + ∑ F, ‖faceJump F v_T‖ ^ 2 := by rfl

theorem brokenDGGradNormSq_nonneg (hNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u) (v_T : V_T) :
    0 ≤ brokenDGGradNormSq cellComp cellGradForm faceJump v_T :=
  add_nonneg (Finset.sum_nonneg fun K _ ↦ hNonneg K _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem brokenDGGradNorm_def (v_T : V_T) : brokenDGGradNorm cellComp cellGradForm faceJump v_T =
    Real.sqrt (brokenDGGradNormSq cellComp cellGradForm faceJump v_T) := by rfl

theorem brokenDGGradNorm_nonneg (v_T : V_T) :
    0 ≤ brokenDGGradNorm cellComp cellGradForm faceJump v_T := Real.sqrt_nonneg _

@[simp, grind =] theorem brokenDGGradNorm_sq (hNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    (v_T : V_T) : (brokenDGGradNorm cellComp cellGradForm faceJump v_T) ^ 2 =
      brokenDGGradNormSq cellComp cellGradForm faceJump v_T :=
  Real.sq_sqrt (brokenDGGradNormSq_nonneg hNonneg v_T)
end DGProps
/-- Face-jump triangle control for broken DG seminorm via HHO energy: interior jumps
`diff K₁ F - diff K₂ F` and boundary jumps `diff K₁ F` yield `|v̂.1|_{DG} ≤ √2 * ‖v̂‖_{V̂_h}`. -/
theorem brokenDGGradNorm_le_of_jump_decomp (M : PolytopalMesh Cell Face)
    {restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K} {cellComp : ∀ K, V_T →ₗ[ℝ] V_K K}
    {cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ} {traceK : ∀ K, V_K K →ₗ[ℝ] V_F K}
    {scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K} {faceJump : ∀ F, V_T → J_F F}
    {cellFaceDiff : Cell → ∀ F, (V_T × V_F0) → J_F F}
    (hCell : ∀ K (v : V_T × V_F0), (restrict K v).1 = cellComp K v.1)
    (hGradNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    (hInt : ∀ F ∈ M.interiorFaces, ∃ K₁ K₂ : Cell, K₁ ≠ K₂ ∧ F ∈ M.cellFaces K₁ ∧
      F ∈ M.cellFaces K₂ ∧ ∀ v, faceJump F v.1 = cellFaceDiff K₁ F v - cellFaceDiff K₂ F v)
    (hBdry : ∀ F, F ∉ M.interiorFaces → ∃ K₁ : Cell, F ∈ M.cellFaces K₁ ∧
      ∀ v, faceJump F v.1 = cellFaceDiff K₁ F v)
    (hCellFaceBound : ∀ K (v : V_T × V_F0), ∑ F ∈ M.cellFaces K, ‖cellFaceDiff K F v‖ ^ 2 ≤
        ‖scaleF K (traceK K (restrict K v).1 - (restrict K v).2)‖ ^ 2) (v : V_T × V_F0) :
    brokenDGGradNorm cellComp cellGradForm faceJump v.1 ≤
      Real.sqrt 2 * globalEnergyNorm restrict cellGradForm traceK scaleF v := by
  classical
  have hface (F : Face) : ‖faceJump F v.1‖ ^ 2 ≤
      2 * ∑ K : Cell, if F ∈ M.cellFaces K then ‖cellFaceDiff K F v‖ ^ 2 else 0 := by
    let term (K : Cell) := if F ∈ M.cellFaces K then ‖cellFaceDiff K F v‖ ^ 2 else 0
    have hnn (K : Cell) : 0 ≤ term K := by dsimp [term]; split_ifs <;> positivity
    by_cases hF : F ∈ M.interiorFaces
    · obtain ⟨K₁, K₂, hne, hK₁, hK₂, hd⟩ := hInt F hF
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hd v ▸ norm_sub_le _ _) 2
      have hpair : ‖cellFaceDiff K₁ F v‖ ^ 2 + ‖cellFaceDiff K₂ F v‖ ^ 2 ≤ ∑ K, term K := by
        simpa [term, Finset.sum_pair hne, hK₁, hK₂] using Finset.sum_le_sum_of_subset_of_nonneg
          (f := term) (Finset.subset_univ {K₁, K₂}) fun K _ _ ↦ hnn K
      nlinarith [sq_nonneg (‖cellFaceDiff K₁ F v‖ - ‖cellFaceDiff K₂ F v‖)]
    · obtain ⟨K₁, hK₁, hd⟩ := hBdry F hF
      have h1 : ‖cellFaceDiff K₁ F v‖ ^ 2 ≤ ∑ K, term K := by
        simpa [term, hK₁] using Finset.single_le_sum (f := term) (fun K _ ↦ hnn K)
          (Finset.mem_univ K₁)
      rw [hd v]; linarith [sq_nonneg ‖cellFaceDiff K₁ F v‖]
  have hsum_faces : ∑ F, ‖faceJump F v.1‖ ^ 2 ≤
      2 * ∑ K, ‖scaleF K (traceK K (restrict K v).1 - (restrict K v).2)‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun F (_ : F ∈ Finset.univ) ↦ hface F
    rw [← Finset.mul_sum, Finset.sum_comm] at h1
    refine ((Finset.sum_congr rfl fun K _ ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] :
        (∑ K : Cell, ∑ F : Face, if F ∈ M.cellFaces K then ‖cellFaceDiff K F v‖ ^ 2 else 0) =
          ∑ K, ∑ F ∈ M.cellFaces K, ‖cellFaceDiff K F v‖ ^ 2) ▸ h1).trans <|
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K _ ↦ hCellFaceBound K v) zero_le_two
  rw [brokenDGGradNorm_def, globalEnergyNorm_def, ← Real.sqrt_mul zero_le_two]
  refine Real.sqrt_le_sqrt <| by
    rw [brokenDGGradNormSq_def, globalEnergyNormSq_apply, Finset.sum_add_distrib, mul_add]
    refine add_le_add ?_ hsum_faces
    rw [Finset.sum_congr rfl fun K _ ↦ show cellGradForm K (cellComp K v.1) (cellComp K v.1) =
      cellGradForm K (restrict K v).1 (restrict K v).1 by rw [hCell K v]]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun K _ ↦ hGradNonneg K (restrict K v).1]

/-- HHO discrete Poincaré from DG Poincaré and jump control:
`‖embedT v̂.1‖ ≤ (C_P * C_J) * globalEnergyNorm v̂`. -/
theorem discretePoincare_of_dgPoincare {H : Type*} [SeminormedAddCommGroup H]
    {embedT : V_T → H} {restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K}
    {cellComp : ∀ K, V_T →ₗ[ℝ] V_K K} {cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ}
    {traceK : ∀ K, V_K K →ₗ[ℝ] V_F K} {scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K}
    {faceJump : ∀ F, V_T → J_F F} {C_P C_J : ℝ} (hCP : 0 ≤ C_P)
    (hDG : ∀ v_T, ‖embedT v_T‖ ≤ C_P * brokenDGGradNorm cellComp cellGradForm faceJump v_T)
    (hJump : ∀ v, brokenDGGradNorm cellComp cellGradForm faceJump v.1 ≤
      C_J * globalEnergyNorm restrict cellGradForm traceK scaleF v) (v : V_T × V_F0) :
    ‖embedT v.1‖ ≤ (C_P * C_J) * globalEnergyNorm restrict cellGradForm traceK scaleF v :=
  (hDG v.1).trans <| (mul_le_mul_of_nonneg_left (hJump v) hCP).trans_eq (by ring)

/-- Positive definiteness of `globalBilinForm` from `HasGlobalNormEquiv` and a trivial kernel. -/
theorem globalBilinForm_self_pos {P : Cell → Type*} [∀ K, AddCommGroup (P K)]
    [∀ K, Module ℝ (P K)] {restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K}
    {cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ} {traceK : ∀ K, V_K K →ₗ[ℝ] V_F K}
    {scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K} {gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ}
    {p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K} {S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K} {η α β : ℝ}
    (hGradNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    (hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β)
    (hDef : ∀ v, globalEnergyNormSq restrict cellGradForm traceK scaleF v = 0 → v = 0)
    {v : V_T × V_F0} (hv : v ≠ 0) : 0 < globalBilinForm restrict gradForm p_K S_F scaleF η v v :=
  (mul_pos hEq.1 <| lt_of_le_of_ne (globalEnergyNormSq_nonneg hGradNonneg v)
    (Ne.symm fun h0 ↦ hv (hDef v h0))).trans_le (hEq.2.2 v).1
end DiscretePoincare

/-! ### 3. Discrete HHO Source Solution Operator `hatTh` and Uniform Stability -/

section SourceSolutionOperator
variable {Cell V_T V_F0 : Type*} [Fintype Cell] [NormedAddCommGroup V_T] [InnerProductSpace ℝ V_T]
  [NormedAddCommGroup V_F0] [InnerProductSpace ℝ V_F0] {V_K V_F P : Cell → Type*}
  [∀ K, AddCommGroup (V_K K)] [∀ K, Module ℝ (V_K K)]
  [∀ K, SeminormedAddCommGroup (V_F K)] [∀ K, InnerProductSpace ℝ (V_F K)]
  [∀ K, AddCommGroup (P K)] [∀ K, Module ℝ (P K)]
  {restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K}
  {cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ} {traceK : ∀ K, V_K K →ₗ[ℝ] V_F K}
  {scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K} {gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ}
  {p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K} {S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K}
/-- Uniform energy-norm stability for any discrete HHO source solution:
`‖û_h‖_{V̂_h} ≤ (C_P' / α) * ‖f‖`. -/
theorem globalEnergyNorm_le_of_source_eq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hGradNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    {η α β C_P' : ℝ}
    (hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β)
    {embedT : V_T → H} (hCP' : 0 ≤ C_P') (hPoinc : ∀ v : V_T × V_F0,
      ‖embedT v.1‖ ≤ C_P' * globalEnergyNorm restrict cellGradForm traceK scaleF v)
    {f : H} {u : V_T × V_F0} (hu : ∀ w,
      globalBilinForm restrict gradForm p_K S_F scaleF η u w = ⟪f, embedT w.1⟫_ℝ) :
    globalEnergyNorm restrict cellGradForm traceK scaleF u ≤ (C_P' / α) * ‖f‖ := by
  set E := globalEnergyNorm restrict cellGradForm traceK scaleF u
  rcases eq_or_lt_of_le (show 0 ≤ E from globalEnergyNorm_nonneg u) with h0 | hp
  · rw [← h0]; exact mul_nonneg (div_nonneg hCP' hEq.1.le) (norm_nonneg f)
  · have h1 : α * E ^ 2 ≤ ⟪f, embedT u.1⟫_ℝ := by
      rw [globalEnergyNorm_sq hGradNonneg u, ← hu u]; exact (hEq.2.2 u).1
    have h2 : ⟪f, embedT u.1⟫_ℝ ≤ ‖f‖ * (C_P' * E) :=
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans <|
        mul_le_mul_of_nonneg_left (hPoinc u) (norm_nonneg f)
    rw [div_mul_eq_mul_div, le_div_iff₀ hEq.1]
    linarith [le_of_mul_le_mul_right (by nlinarith : α * E * E ≤ (C_P' * ‖f‖) * E) hp]
section BilinCLM
variable {η α β M_E : ℝ}
/-- Assembled global HHO bilinear form as a continuous bilinear map on `WithLp 2 (V_T × V_F0)`. -/
def globalBilinCLM (hSymm : ∀ K (u w : P K), gradForm K u w = gradForm K w u)
    (hNonneg : ∀ K (u : P K), 0 ≤ gradForm K u u) (hη : 0 ≤ η)
    (hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β)
    (hEnergyUpper : ∀ v : WithLp 2 (V_T × V_F0),
      globalEnergyNorm restrict cellGradForm traceK scaleF (WithLp.ofLp v) ≤ M_E * ‖v‖) :
    WithLp 2 (V_T × V_F0) →L[ℝ] WithLp 2 (V_T × V_F0) →L[ℝ] ℝ :=
  ((globalBilinForm restrict gradForm p_K S_F scaleF η).compl₁₂
      (WithLp.linearEquiv 2 ℝ (V_T × V_F0)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (V_T × V_F0)).toLinearMap).mkContinuous₂ (β * M_E ^ 2) fun v w ↦
    ((abs_globalBilinForm_le hSymm hNonneg hη hEq (WithLp.ofLp v) (WithLp.ofLp w)).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left (hEnergyUpper v) hEq.2.1.le) (hEnergyUpper w)
        (globalEnergyNorm_nonneg _)
        (mul_nonneg hEq.2.1.le ((globalEnergyNorm_nonneg _).trans (hEnergyUpper v)))).trans_eq
      (by ring)
variable {hSymm : ∀ K (u w : P K), gradForm K u w = gradForm K w u}
  {hNonneg : ∀ K (u : P K), 0 ≤ gradForm K u u} {hη : 0 ≤ η}
  {hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β}
  {hEnergyUpper : ∀ v : WithLp 2 (V_T × V_F0),
    globalEnergyNorm restrict cellGradForm traceK scaleF (WithLp.ofLp v) ≤ M_E * ‖v‖}
@[simp, grind =] theorem globalBilinCLM_apply (v w : WithLp 2 (V_T × V_F0)) :
    globalBilinCLM hSymm hNonneg hη hEq hEnergyUpper v w =
      globalBilinForm restrict gradForm p_K S_F scaleF η (WithLp.ofLp v) (WithLp.ofLp w) := by rfl

/-- Coercivity of `globalBilinCLM` on `WithLp 2 (V_T × V_F0)` with constant `α * c_E^2`. -/
theorem isCoercive_globalBilinCLM (hGradNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    {c_E : ℝ} (hcE : 0 < c_E) (hEnergyLower : ∀ v : WithLp 2 (V_T × V_F0),
      c_E * ‖v‖ ≤ globalEnergyNorm restrict cellGradForm traceK scaleF (WithLp.ofLp v)) :
    IsCoercive (globalBilinCLM hSymm hNonneg hη hEq hEnergyUpper) := by
  refine ⟨α * c_E ^ 2, mul_pos hEq.1 (sq_pos_of_pos hcE), fun v ↦ ?_⟩; rw [globalBilinCLM_apply]
  have hsq : c_E ^ 2 * ‖v‖ ^ 2 ≤
      globalEnergyNormSq restrict cellGradForm traceK scaleF (WithLp.ofLp v) := by
    rw [← globalEnergyNorm_sq hGradNonneg (WithLp.ofLp v), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hcE.le (norm_nonneg v)) (hEnergyLower v) 2
  linarith [(mul_le_mul_of_nonneg_left hsq hEq.1.le).trans (hEq.2.2 (WithLp.ofLp v)).1]
section CompleteHatTh
variable [CompleteSpace V_T] [CompleteSpace V_F0]
  {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  (hCoer : IsCoercive (globalBilinCLM hSymm hNonneg hη hEq hEnergyUpper)) (embedT : V_T →L[ℝ] H)
/-- Discrete HHO source solution operator `hatTh : H →L[ℝ] WithLp 2 (V_T × V_F0)` via
Lax–Milgram (`IsCoercive.solutionOfFunctional`) and `ContinuousLinearMap.gelfandDual`. -/
def hatTh : H →L[ℝ] WithLp 2 (V_T × V_F0) :=
  hCoer.solutionOfFunctional.comp (embedT.comp (WithLp.fstL 2 ℝ V_T V_F0)).gelfandDual

/-- Defining variational identity `â_h(η; hatTh f, ŵ) = ⟪f, embedT ŵ.1⟫_ℝ` for `hatTh`. -/
theorem globalBilinForm_hatTh (f : H) (w : V_T × V_F0) :
    globalBilinForm restrict gradForm p_K S_F scaleF η (WithLp.ofLp (hatTh hCoer embedT f)) w =
      ⟪f, embedT w.1⟫_ℝ := by
  have h := hCoer.apply_solutionOfFunctional_eq
    ((embedT.comp (WithLp.fstL 2 ℝ V_T V_F0)).gelfandDual f) (WithLp.toLp 2 w)
  rw [globalBilinCLM_apply, ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply] at h; exact h

/-- Uniqueness characterization of `HybridHighOrder.hatTh`. -/
theorem eq_hatTh {f : H} {u : WithLp 2 (V_T × V_F0)} (hu : ∀ w,
    globalBilinForm restrict gradForm p_K S_F scaleF η (WithLp.ofLp u) w = ⟪f, embedT w.1⟫_ℝ) :
    u = hatTh hCoer embedT f := by
  refine hCoer.eq_solutionOfFunctional fun w ↦ ?_
  rw [globalBilinCLM_apply]; simpa [ContinuousLinearMap.gelfandDual_apply] using hu (WithLp.ofLp w)

include hCoer in
/-- Existence and uniqueness of the discrete HHO source solution. -/
theorem existsUnique_hatTh (f : H) : ∃! u : WithLp 2 (V_T × V_F0), ∀ w,
    globalBilinForm restrict gradForm p_K S_F scaleF η (WithLp.ofLp u) w = ⟪f, embedT w.1⟫_ℝ :=
  ⟨hatTh hCoer embedT f, globalBilinForm_hatTh hCoer embedT f, fun _ hu ↦ eq_hatTh hCoer embedT hu⟩

/-- Uniform energy-norm stability of `hatTh`: `‖hatTh f‖_{V̂_h} ≤ (C_P' / α) * ‖f‖`. -/
theorem globalEnergyNorm_hatTh_le (hGradNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    {C_P' : ℝ} (hCP' : 0 ≤ C_P') (hPoinc : ∀ v : V_T × V_F0,
      ‖embedT v.1‖ ≤ C_P' * globalEnergyNorm restrict cellGradForm traceK scaleF v) (f : H) :
    globalEnergyNorm restrict cellGradForm traceK scaleF (WithLp.ofLp (hatTh hCoer embedT f)) ≤
      (C_P' / α) * ‖f‖ :=
  globalEnergyNorm_le_of_source_eq hGradNonneg hEq hCP' hPoinc
    (globalBilinForm_hatTh hCoer embedT f)

/-- Uniform `L²` stability of `hatTh`: `‖embedT (hatTh f).1‖ ≤ (C_P'^2 / α) * ‖f‖`. -/
theorem norm_fst_hatTh_le (hGradNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    {C_P' : ℝ} (hCP' : 0 ≤ C_P') (hPoinc : ∀ v : V_T × V_F0,
      ‖embedT v.1‖ ≤ C_P' * globalEnergyNorm restrict cellGradForm traceK scaleF v) (f : H) :
    ‖embedT (WithLp.ofLp (hatTh hCoer embedT f)).1‖ ≤ (C_P' ^ 2 / α) * ‖f‖ :=
  (hPoinc (WithLp.ofLp (hatTh hCoer embedT f))).trans <| (mul_le_mul_of_nonneg_left
    (globalEnergyNorm_hatTh_le hCoer embedT hGradNonneg hCP' hPoinc f) hCP').trans_eq (by ring)
end CompleteHatTh
end BilinCLM
end SourceSolutionOperator

/-! ### 4. Strang Second Lemma, Consistency Residual, and Global HHO Source Error Estimates -/

section SourceErrorEstimates
variable {Cell V_T V_F0 H : Type*} [Fintype Cell] [AddCommGroup V_T] [Module ℝ V_T]
  [AddCommGroup V_F0] [Module ℝ V_F0] [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V_K V_F P : Cell → Type*} [∀ K, AddCommGroup (V_K K)] [∀ K, Module ℝ (V_K K)]
  [∀ K, SeminormedAddCommGroup (V_F K)] [∀ K, InnerProductSpace ℝ (V_F K)]
  [∀ K, AddCommGroup (P K)] [∀ K, Module ℝ (P K)]
/-- HHO consistency residual `δ_h(ŵ) = â_h(η; Î_h u, ŵ) - ⟪f, embedT ŵ.1⟫_ℝ` on `V_T × V_F0`. -/
def consistencyResidual (restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K)
    (gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ) (p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K)
    (S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K) (scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K)
    (η : ℝ) (embedT : V_T →ₗ[ℝ] H) (f : H) (Iu : V_T × V_F0) : (V_T × V_F0) →ₗ[ℝ] ℝ :=
  globalBilinForm restrict gradForm p_K S_F scaleF η Iu -
    ((innerSL ℝ f).toLinearMap.comp embedT).comp (LinearMap.fst ℝ V_T V_F0)
section ErrorBounds
variable {restrict : ∀ K, (V_T × V_F0) →ₗ[ℝ] V_K K × V_F K}
  {cellGradForm : ∀ K, V_K K →ₗ[ℝ] V_K K →ₗ[ℝ] ℝ} {traceK : ∀ K, V_K K →ₗ[ℝ] V_F K}
  {scaleF : ∀ K, V_F K →ₗ[ℝ] V_F K} {gradForm : ∀ K, P K →ₗ[ℝ] P K →ₗ[ℝ] ℝ}
  {p_K : ∀ K, (V_K K × V_F K) →ₗ[ℝ] P K} {S_F : ∀ K, (V_K K × V_F K) →ₗ[ℝ] V_F K}
@[simp, grind =] theorem consistencyResidual_apply (η : ℝ) (embedT : V_T →ₗ[ℝ] H) (f : H)
    (Iu w : V_T × V_F0) : consistencyResidual restrict gradForm p_K S_F scaleF η embedT f Iu w =
      globalBilinForm restrict gradForm p_K S_F scaleF η Iu w - ⟪f, embedT w.1⟫_ℝ := by rfl

/-- HHO energy error estimate via `LinearMap.norm_sub_le_strang_second` on any seminormed space
`X` linearly equivalent to `V_T × V_F0` carrying `‖e v‖ = globalEnergyNorm v`. -/
theorem globalEnergyNorm_sub_hatTh_le_of_strang {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {e : (V_T × V_F0) ≃ₗ[ℝ] X}
    (hNorm : ∀ v, ‖e v‖ = globalEnergyNorm restrict cellGradForm traceK scaleF v)
    (hSymm : ∀ K (u w : P K), gradForm K u w = gradForm K w u)
    (hNonneg : ∀ K (u : P K), 0 ≤ gradForm K u u)
    (hGradNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u) {η α β δ : ℝ} (hη : 0 ≤ η)
    (hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β)
    {embedT : V_T →ₗ[ℝ] H} {f : H} {Iu u_h : V_T × V_F0} (hu_h : ∀ w,
      globalBilinForm restrict gradForm p_K S_F scaleF η u_h w = ⟪f, embedT w.1⟫_ℝ)
    (hδ : 0 ≤ δ) (hRes : ∀ w, |consistencyResidual restrict gradForm p_K S_F scaleF η embedT f Iu w|
      ≤ δ * globalEnergyNorm restrict cellGradForm traceK scaleF w) :
    globalEnergyNorm restrict cellGradForm traceK scaleF (Iu - u_h) ≤ δ / α := by
  have hNS (x : X) : ‖x‖ = globalEnergyNorm restrict cellGradForm traceK scaleF (e.symm x) := by
    simpa only [LinearEquiv.apply_symm_apply] using hNorm (e.symm x)
  simpa [show ‖e Iu - e u_h‖ =
    globalEnergyNorm restrict cellGradForm traceK scaleF (Iu - u_h) by rw [← map_sub, hNorm]] using
    LinearMap.norm_sub_le_strang_second (W_h := (⊤ : Submodule ℝ X))
      ((globalBilinForm restrict gradForm p_K S_F scaleF η).compl₁₂
        e.symm.toLinearMap e.symm.toLinearMap)
      ((((innerSL ℝ f).toLinearMap.comp embedT).comp (LinearMap.fst ℝ V_T V_F0)).comp
        (e.symm.toLinearMap.comp (⊤ : Submodule ℝ X).subtype))
      (M := β) hEq.1 (fun z ↦ by rw [hNS z.1, globalEnergyNorm_sq hGradNonneg]; exact (hEq.2.2 _).1)
      (u := e Iu) hEq.2.1.le (fun w z ↦ by
        rw [hNS _, hNS _]; exact abs_globalBilinForm_le hSymm hNonneg hη hEq _ _)
      (u_h := ⟨e u_h, trivial⟩) (fun z ↦ by simpa using hu_h (e.symm z.1)) hδ
      (fun z ↦ by rw [hNS z.1]; simpa [consistencyResidual_apply] using hRes (e.symm z.1))
      ⟨e Iu, trivial⟩

/-- HHO discrete energy error estimate: `|δ_h(ŵ)| ≤ δ * ‖ŵ‖_{V̂_h}` (`0 ≤ δ`) implies
`‖Î_h u - û_h‖_{V̂_h} ≤ δ / α`. -/
theorem globalEnergyNorm_sub_hatTh_le (hGradNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    {η α β δ : ℝ}
    (hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β)
    {embedT : V_T →ₗ[ℝ] H} {f : H} {Iu u_h : V_T × V_F0} (hu_h : ∀ w,
      globalBilinForm restrict gradForm p_K S_F scaleF η u_h w = ⟪f, embedT w.1⟫_ℝ)
    (hδ : 0 ≤ δ) (hRes : ∀ w, |consistencyResidual restrict gradForm p_K S_F scaleF η embedT f Iu w|
      ≤ δ * globalEnergyNorm restrict cellGradForm traceK scaleF w) :
    globalEnergyNorm restrict cellGradForm traceK scaleF (Iu - u_h) ≤ δ / α := by
  set d := Iu - u_h; set E := globalEnergyNorm restrict cellGradForm traceK scaleF d
  rcases eq_or_lt_of_le (show 0 ≤ E from globalEnergyNorm_nonneg d) with h0 | hp
  · rw [← h0]; exact div_nonneg hδ hEq.1.le
  · have h1 : α * E ^ 2 ≤ δ * E := by
      rw [globalEnergyNorm_sq hGradNonneg d]
      refine (hEq.2.2 d).1.trans <| (show globalBilinForm restrict gradForm p_K S_F scaleF η d d =
        consistencyResidual restrict gradForm p_K S_F scaleF η embedT f Iu d by
        have hsub := map_sub (globalBilinForm restrict gradForm p_K S_F scaleF η) Iu u_h
        rw [consistencyResidual_apply, show d = Iu - u_h from rfl, hsub, LinearMap.sub_apply,
          hu_h]).le.trans <| (le_abs_self _).trans (hRes d)
    rw [le_div_iff₀ hEq.1, mul_comm]; exact le_of_mul_le_mul_right (by linarith) hp

/-- Cellwise-to-global broken $H^1$ HHO error estimate from cellwise residual bounds
`|e_K| ≤ C * h_K^t * |g_K|`. -/
theorem globalEnergyNorm_sub_hatTh_le_mul_meshSize_rpow {Face : Type*} [Nonempty Cell]
    (M : PolytopalMesh Cell Face) (hGradNonneg : ∀ K (u : V_K K), 0 ≤ cellGradForm K u u)
    {η α β C t : ℝ}
    (hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β)
    {embedT : V_T →ₗ[ℝ] H} {f : H} {Iu u_h : V_T × V_F0} (hu_h : ∀ w,
      globalBilinForm restrict gradForm p_K S_F scaleF η u_h w = ⟪f, embedT w.1⟫_ℝ)
    {e g : Cell → ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (hCellRes : ∀ w,
      |consistencyResidual restrict gradForm p_K S_F scaleF η embedT f Iu w| ≤
        ∑ K, |e K| * localEnergyNorm (cellGradForm K) (traceK K) (scaleF K) (restrict K w))
    (hCellRate : ∀ K, |e K| ≤ C * M.cellDiam K ^ t * |g K|) :
    globalEnergyNorm restrict cellGradForm traceK scaleF (Iu - u_h) ≤
      (C / α) * M.meshSize ^ t * brokenNorm g := by
  have h1 := (globalEnergyNorm_sub_hatTh_le hGradNonneg hEq hu_h (brokenNorm_nonneg e) fun w ↦ by
    refine (hCellRes w).trans ?_
    rw [← sq_le_sq₀ (Finset.sum_nonneg fun K _ ↦ mul_nonneg (abs_nonneg _)
        (localEnergyNorm_nonneg _ _ _ _)) (mul_nonneg (brokenNorm_nonneg e)
        (globalEnergyNorm_nonneg _)), mul_pow, brokenNorm_sq, brokenNormSq_def,
      globalEnergyNorm_sq hGradNonneg w, globalEnergyNormSq_def]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun K ↦ |e K|) (fun K ↦
      localEnergyNorm (cellGradForm K) (traceK K) (scaleF K) (restrict K w))).trans_eq <|
      congrArg₂ (· * ·) (Finset.sum_congr rfl fun K _ ↦ sq_abs (e K))
        (Finset.sum_congr rfl fun K _ ↦ localEnergyNorm_sq (traceK K) (scaleF K) (hGradNonneg K) _)
    ).trans (div_le_div_of_nonneg_right (brokenNorm_le_mul_meshSize_rpow M hC ht hCellRate)
      hEq.1.le)
  linarith [show C * M.meshSize ^ t * brokenNorm g / α = (C / α) * M.meshSize ^ t * brokenNorm g
    by ring]

/-- Aubin–Nitsche $L^2$ duality error estimate for HHO (abstract form):
`‖u - embedT u_h.1‖ ≤ ε_proj + β * C_adj * ‖Iu - u_h‖_{V̂_h} + ε_adj`. -/
theorem norm_sub_hatTh_le_aubinNitsche
    (hSymm : ∀ K (u w : P K), gradForm K u w = gradForm K w u)
    (hNonneg : ∀ K (u : P K), 0 ≤ gradForm K u u) {η α β ε_proj C_adj ε_adj : ℝ} (hη : 0 ≤ η)
    (hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β)
    {embedT : V_T →ₗ[ℝ] H} {u : H} {Iu u_h : V_T × V_F0} {adj : H → V_T × V_F0}
    {adjDefect : H → ℝ} (hDualId : ∀ g, ⟪g, embedT (Iu - u_h).1⟫_ℝ =
      globalBilinForm restrict gradForm p_K S_F scaleF η (Iu - u_h) (adj g) + adjDefect g)
    (hProj : ‖u - embedT Iu.1‖ ≤ ε_proj) (hCadj : 0 ≤ C_adj)
    (hAdjNorm : ∀ g, globalEnergyNorm restrict cellGradForm traceK scaleF (adj g) ≤ C_adj * ‖g‖)
    (hεadj : 0 ≤ ε_adj) (hAdjDefect : ∀ g, |adjDefect g| ≤ ε_adj * ‖g‖) :
    ‖u - embedT u_h.1‖ ≤
      ε_proj + β * C_adj * globalEnergyNorm restrict cellGradForm traceK scaleF (Iu - u_h) +
        ε_adj := by
  set g : H := u - embedT u_h.1
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hgpos
  · rw [← hg0]; linarith [(norm_nonneg _).trans hProj, mul_nonneg (mul_nonneg hEq.2.1.le hCadj)
      (globalEnergyNorm_nonneg (restrict := restrict) (cellGradForm := cellGradForm)
        (traceK := traceK) (scaleF := scaleF) (Iu - u_h))]
  · have h1 : ‖g‖ * ‖g‖ = ⟪g, u - embedT Iu.1⟫_ℝ + ⟪g, embedT (Iu - u_h).1⟫_ℝ := by
      rw [← real_inner_self_eq_norm_mul_norm]
      nth_rw 2 [show g = (u - embedT Iu.1) + embedT (Iu - u_h).1 by
        simp only [g, Prod.fst_sub, map_sub]; abel]; rw [inner_add_right]
    have h2 : ⟪g, u - embedT Iu.1⟫_ℝ ≤ ε_proj * ‖g‖ :=
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans <|
        (mul_le_mul_of_nonneg_left hProj (norm_nonneg g)).trans_eq (mul_comm _ _)
    have h3 : globalBilinForm restrict gradForm p_K S_F scaleF η (Iu - u_h) (adj g) ≤
        β * globalEnergyNorm restrict cellGradForm traceK scaleF (Iu - u_h) * (C_adj * ‖g‖) :=
      ((le_abs_self _).trans (abs_globalBilinForm_le hSymm hNonneg hη hEq (Iu - u_h) (adj g))).trans
        <| mul_le_mul_of_nonneg_left (hAdjNorm g)
          (mul_nonneg hEq.2.1.le (globalEnergyNorm_nonneg _))
    have h4 : adjDefect g ≤ ε_adj * ‖g‖ := (le_abs_self _).trans (hAdjDefect g)
    exact le_of_mul_le_mul_right (by rw [h1, hDualId g]; nlinarith) hgpos

/-- Aubin–Nitsche $O(h^{r + s})$ $L^2$ error estimate for HHO from energy rate `O(h^r)` and
adjoint regularity `O(h^s)`. -/
theorem norm_sub_hatTh_le_mul_meshSize_rpow_add {Face : Type*} [Nonempty Cell]
    (M : PolytopalMesh Cell Face) (hSymm : ∀ K (u w : P K), gradForm K u w = gradForm K w u)
    (hNonneg : ∀ K (u : P K), 0 ≤ gradForm K u u) {η α β r s C_proj C_E C_adj C_def regU : ℝ}
    (hη : 0 ≤ η)
    (hEq : HasGlobalNormEquiv restrict cellGradForm traceK scaleF gradForm p_K S_F η α β)
    {embedT : V_T →ₗ[ℝ] H} {u : H} {Iu u_h : V_T × V_F0} {adj : H → V_T × V_F0}
    {adjDefect : H → ℝ} (hDualId : ∀ g, ⟪g, embedT (Iu - u_h).1⟫_ℝ =
      globalBilinForm restrict gradForm p_K S_F scaleF η (Iu - u_h) (adj g) + adjDefect g)
    (hCadj : 0 ≤ C_adj) (hCdef : 0 ≤ C_def) (hregU : 0 ≤ regU)
    (hProj : ‖u - embedT Iu.1‖ ≤ C_proj * M.meshSize ^ (r + s) * regU)
    (hEnergy : globalEnergyNorm restrict cellGradForm traceK scaleF (Iu - u_h) ≤
      C_E * M.meshSize ^ r * regU)
    (hAdjNorm : ∀ g, globalEnergyNorm restrict cellGradForm traceK scaleF (adj g) ≤
      C_adj * M.meshSize ^ s * ‖g‖)
    (hAdjDefect : ∀ g, |adjDefect g| ≤ C_def * M.meshSize ^ (r + s) * regU * ‖g‖) :
    ‖u - embedT u_h.1‖ ≤ (C_proj + β * C_adj * C_E + C_def) * M.meshSize ^ (r + s) * regU := by
  have hh := M.meshSize_pos
  have h1 := norm_sub_hatTh_le_aubinNitsche hSymm hNonneg hη hEq hDualId hProj
    (mul_nonneg hCadj (Real.rpow_nonneg hh.le s)) hAdjNorm
    (mul_nonneg (mul_nonneg hCdef (Real.rpow_nonneg hh.le (r + s))) hregU) hAdjDefect
  have hmid := mul_le_mul_of_nonneg_left hEnergy
    (mul_nonneg hEq.2.1.le (mul_nonneg hCadj (Real.rpow_nonneg hh.le s)))
  have hring : β * (C_adj * M.meshSize ^ s) * (C_E * M.meshSize ^ r * regU) =
      β * C_adj * C_E * M.meshSize ^ (r + s) * regU := by
    rw [show M.meshSize ^ (r + s) = M.meshSize ^ s * M.meshSize ^ r by
      rw [← Real.rpow_add hh, add_comm]]; ring
  linarith
end ErrorBounds
/-- Cellwise Bramble–Hilbert aggregation via `LinearMap.norm_sub_le_of_eq_on_submodule` and
`brokenNorm_le_of_pointwise`. -/
theorem brokenNorm_cell_proj_error_le {U Y : Cell → Type*}
    [∀ K, SeminormedAddCommGroup (U K)] [∀ K, NormedSpace ℝ (U K)]
    [∀ K, SeminormedAddCommGroup (Y K)] [∀ K, NormedSpace ℝ (Y K)]
    {PK : ∀ K, Submodule ℝ (U K)} {ι T : ∀ K, U K →ₗ[ℝ] Y K}
    {C_ι C_T : ℝ} (hC : 0 ≤ C_ι + C_T) (hrepro : ∀ K, ∀ p ∈ PK K, T K p = ι K p)
    (hι : ∀ K (w : U K), ‖ι K w‖ ≤ C_ι * ‖w‖) (hT : ∀ K (w : U K), ‖T K w‖ ≤ C_T * ‖w‖)
    (u : ∀ K, U K) {q : ∀ K, U K} (hq : ∀ K, q K ∈ PK K) :
    brokenNorm (fun K ↦ ‖ι K (u K) - T K (u K)‖) ≤ (C_ι + C_T) * brokenNorm (fun K ↦ ‖u K - q K‖) :=
  brokenNorm_le_of_pointwise hC fun K ↦ by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact LinearMap.norm_sub_le_of_eq_on_submodule (hrepro K) (hι K) (hT K) (u K) (hq K)
end SourceErrorEstimates

/-! ### 5. Concrete `[Nontrivial]` 1D 2-Cell Global HHO Witness (`k = 0`) -/

section TwoCellP0Witness
private abbrev V2 := EuclideanSpace ℝ (Fin 2) × ℝ

private lemma hHalfPos : (0 : ℝ) < 1 / 2 := by norm_num

/-- Cell restriction `(v_T, v_m) ↦ (v_T K, boundary trace)` for the 1D 2-cell `k = 0` HHO space
`EuclideanSpace ℝ (Fin 2) × ℝ` with homogeneous boundary conditions on `uniformIntervalMesh 2`. -/
def twoCellP0Restrict (K : Fin 2) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) where
  toFun v := if K = 0 then (v.1 0, v.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    else (v.1 1, v.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  map_add' u v := by fin_cases K <;> ext <;> simp [add_smul]
  map_smul' c v := by fin_cases K <;> ext <;> simp [mul_smul]

@[simp, grind =] theorem twoCellP0Restrict_zero (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    twoCellP0Restrict 0 v = (v.1 0, v.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  simp [twoCellP0Restrict]

@[simp, grind =] theorem twoCellP0Restrict_one (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    twoCellP0Restrict 1 v = (v.1 1, v.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  simp [twoCellP0Restrict]

/-- Global assembled 1D 2-cell `k = 0` HHO bilinear form over `uniformIntervalMesh 2` (`h=1/2`). -/
def twoCellP0BilinForm (η : ℝ) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] ℝ :=
  globalBilinForm twoCellP0Restrict (fun _ ↦ oneDimP0GradForm (1 / 2))
    (fun _ ↦ oneDimP0Recon hHalfPos) (fun _ ↦ oneDimP0Stab hHalfPos)
    (fun _ ↦ oneDimP0ScaleF (1 / 2)) η

/-- Squared global discrete energy norm for the 1D 2-cell `k = 0` HHO witness. -/
def twoCellP0EnergyNormSq (v : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  globalEnergyNormSq twoCellP0Restrict (fun _ ↦ (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
    (fun _ ↦ oneDimP0TraceK) (fun _ ↦ oneDimP0ScaleF (1 / 2)) v

/-- Global discrete energy norm for the 1D 2-cell `k = 0` HHO witness. -/
def twoCellP0EnergyNorm (v : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  globalEnergyNorm twoCellP0Restrict (fun _ ↦ (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
    (fun _ ↦ oneDimP0TraceK) (fun _ ↦ oneDimP0ScaleF (1 / 2)) v

/-- Closed diagonal formula `4 m^2 + 4 η ((m/2 - u 0)^2 + (m/2 - u 1)^2)`. -/
theorem twoCellP0BilinForm_self (η : ℝ) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    twoCellP0BilinForm η v v =
      4 * v.2 ^ 2 + 4 * η * ((v.2 / 2 - v.1 0) ^ 2 + (v.2 / 2 - v.1 1) ^ 2) := by
  rw [twoCellP0BilinForm, globalBilinForm_def, Fin.sum_univ_two,
    localBilinForm_oneDimP0_self hHalfPos η, localBilinForm_oneDimP0_self hHalfPos η]
  simp only [twoCellP0Restrict_zero, twoCellP0Restrict_one, PiLp.smul_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte,
    smul_eq_mul, mul_zero, mul_one]; ring

/-- Closed bilinear formula for `HybridHighOrder.twoCellP0BilinForm`. -/
theorem twoCellP0BilinForm_apply (η : ℝ) (v w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    twoCellP0BilinForm η v w = 4 * v.2 * w.2 +
      4 * η * ((v.2 / 2 - v.1 0) * (w.2 / 2 - w.1 0) + (v.2 / 2 - v.1 1) * (w.2 / 2 - w.1 1)) := by
  have hsymm : twoCellP0BilinForm η v w = twoCellP0BilinForm η w v :=
    globalBilinForm_symm (fun _ _ _ ↦ by simp; ring) η v w
  have hadd : twoCellP0BilinForm η (v + w) (v + w) = twoCellP0BilinForm η v v +
      twoCellP0BilinForm η v w + twoCellP0BilinForm η w v + twoCellP0BilinForm η w w := by
    simp only [map_add, LinearMap.add_apply]; ring
  rw [show twoCellP0BilinForm η v w = (twoCellP0BilinForm η (v + w) (v + w) -
      twoCellP0BilinForm η v v - twoCellP0BilinForm η w w) / 2 by linarith,
    twoCellP0BilinForm_self, twoCellP0BilinForm_self, twoCellP0BilinForm_self]
  simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring

/-- Closed squared energy formula `2 ((u 0)^2 + (u 0 - m)^2 + (u 1 - m)^2 + (u 1)^2)`. -/
theorem twoCellP0EnergyNormSq_eq (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    twoCellP0EnergyNormSq v =
      2 * (v.1 0 ^ 2 + (v.1 0 - v.2) ^ 2 + (v.1 1 - v.2) ^ 2 + v.1 1 ^ 2) := by
  rw [twoCellP0EnergyNormSq, globalEnergyNormSq_def, Fin.sum_univ_two,
    localEnergyNormSq_oneDimP0 hHalfPos, localEnergyNormSq_oneDimP0 hHalfPos]
  simp only [twoCellP0Restrict_zero, twoCellP0Restrict_one, PiLp.smul_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte,
    smul_eq_mul, mul_zero, mul_one]; ring

/-- Global norm equivalence for the 1D 2-cell `k = 0` HHO witness with `(min 2 η, max 2 η)`. -/
theorem hasGlobalNormEquiv_twoCellP0 {η : ℝ} (hη : 0 < η) :
    HasGlobalNormEquiv twoCellP0Restrict (fun _ ↦ (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
      (fun _ ↦ oneDimP0TraceK) (fun _ ↦ oneDimP0ScaleF (1 / 2))
      (fun _ ↦ oneDimP0GradForm (1 / 2)) (fun _ ↦ oneDimP0Recon (by norm_num : (0 : ℝ) < 1 / 2))
      (fun _ ↦ oneDimP0Stab (by norm_num : (0 : ℝ) < 1 / 2)) η (min 2 η) (max 2 η) :=
  hasGlobalNormEquiv_of_local (lt_min two_pos hη) (lt_max_of_lt_left two_pos)
    (fun _ ↦ hasLocalNormEquiv_oneDimP0 hHalfPos hη)

/-- Negative witness (`η = 0`) for `HasGlobalNormEquiv`, witnessed by `v̂ = ((1, 0), 0)`. -/
theorem not_hasGlobalNormEquiv_twoCellP0_zero (α β : ℝ) :
    ¬ HasGlobalNormEquiv twoCellP0Restrict (fun _ ↦ (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
        (fun _ ↦ oneDimP0TraceK) (fun _ ↦ oneDimP0ScaleF (1 / 2))
        (fun _ ↦ oneDimP0GradForm (1 / 2)) (fun _ ↦ oneDimP0Recon (by norm_num : (0 : ℝ) < 1 / 2))
        (fun _ ↦ oneDimP0Stab (by norm_num : (0 : ℝ) < 1 / 2)) 0 α β := by
  intro hEq; let v : V2 := (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0)
  have hlow : α * twoCellP0EnergyNormSq v ≤ twoCellP0BilinForm 0 v v := (hEq.2.2 v).1
  rw [twoCellP0EnergyNormSq_eq, twoCellP0BilinForm_self] at hlow
  simp only [v, EuclideanSpace.single, PiLp.single_apply, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, ↓reduceIte] at hlow; linarith [hEq.1]

/-- Discrete Poincaré for the 1D 2-cell `k = 0` HHO witness over `uniformIntervalMesh 2`,
derived from broken DG Poincaré and `brokenDGGradNorm_le_of_jump_decomp`. -/
theorem discretePoincare_twoCellP0 (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ‖v.1‖ ≤ twoCellP0EnergyNorm v := by
  let M := uniformIntervalMesh 2 (by norm_num)
  let cC : Fin 2 → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    fun K ↦ (EuclideanSpace.proj (𝕜 := ℝ) K).toLinearMap
  let jF (F : Fin 3) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    if F = 0 then √2 * u 0 else if F = 1 then √2 * (u 0 - u 1) else √2 * u 1
  let dF (K : Fin 2) (F : Fin 3) (w : V2) : ℝ :=
    if K = 0 ∧ F = 0 then √2 * w.1 0 else if K = 0 ∧ F = 1 then √2 * (w.1 0 - w.2)
    else if K = 1 ∧ F = 1 then √2 * (w.1 1 - w.2) else if K = 1 ∧ F = 2 then √2 * w.1 1 else 0
  have hDG (u : EuclideanSpace ℝ (Fin 2)) :
      ‖u‖ ≤ (1 / √2) * brokenDGGradNorm cC (fun _ ↦ 0) jF u := by
    rw [← sq_le_sq₀ (norm_nonneg u) (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2))
        (brokenDGGradNorm_nonneg _)), mul_pow, one_div, inv_pow, Real.sq_sqrt zero_le_two,
      brokenDGGradNorm_sq (fun _ _ ↦ le_rfl), brokenDGGradNormSq_def,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [LinearMap.zero_apply, Finset.sum_const_zero, zero_add, jF, ↓reduceIte,
      Fin.one_eq_zero_iff, Fin.reduceEq, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt zero_le_two]; nlinarith [sq_nonneg (u 0 - u 1)]
  have hJump (w : V2) : brokenDGGradNorm cC (fun _ ↦ 0) jF w.1 ≤ √2 * twoCellP0EnergyNorm w := by
    refine brokenDGGradNorm_le_of_jump_decomp M (cellFaceDiff := dF)
      (fun K z ↦ by fin_cases K <;> simp [cC]) (fun _ _ ↦ le_rfl)
      (fun F hF ↦ ?_) (fun F hF ↦ ?_) (fun K z ↦ ?_) w
    · fin_cases F <;> [simp [M] at hF;
        exact ⟨0, 1, by decide, by simp [M], by simp [M], fun z ↦ by simp [jF, dF]; ring⟩;
        simp [M] at hF]
    · fin_cases F <;> [exact ⟨0, by simp [M], fun z ↦ by simp [jF, dF]⟩;
        exact absurd (by simp [M] : (1 : Fin 3) ∈ M.interiorFaces) hF;
        exact ⟨1, by simp [M], fun z ↦ by simp [jF, dF]⟩]
    · have hloc := localEnergyNormSq_oneDimP0 hHalfPos (twoCellP0Restrict K z)
      rw [localEnergyNormSq_apply, LinearMap.zero_apply, LinearMap.zero_apply, zero_add] at hloc
      match K with
      | 0 => rw [hloc, show M.cellFaces 0 = {0, 1} by ext j; fin_cases j <;> simp [M],
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
             simp [dF, Real.sq_sqrt zero_le_two, mul_pow, EuclideanSpace.single]; linarith
      | 1 => rw [hloc, show M.cellFaces 1 = {1, 2} by ext j; fin_cases j <;> simp [M],
          Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
             simp [dF, Real.sq_sqrt zero_le_two, mul_pow, EuclideanSpace.single]; linarith
  have hP := discretePoincare_of_dgPoincare (embedT := id)
    (div_nonneg zero_le_one (Real.sqrt_nonneg 2)) hDG hJump v
  rw [div_mul_cancel₀ 1 (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul] at hP; exact hP

/-- Positive definiteness of `twoCellP0BilinForm η` for every `η > 0`. -/
theorem twoCellP0BilinForm_self_pos {η : ℝ} (hη : 0 < η)
    {v : EuclideanSpace ℝ (Fin 2) × ℝ} (hv : v ≠ 0) : 0 < twoCellP0BilinForm η v v := by
  refine globalBilinForm_self_pos (fun _ _ ↦ le_rfl) (hasGlobalNormEquiv_twoCellP0 hη)
    (fun w hw ↦ ?_) hv
  change twoCellP0EnergyNormSq w = 0 at hw; rw [twoCellP0EnergyNormSq_eq] at hw
  have h0 : w.1 0 = 0 := by
    nlinarith [sq_nonneg (w.1 0 - w.2), sq_nonneg (w.1 1 - w.2), sq_nonneg (w.1 1)]
  have h1 : w.1 1 = 0 := by nlinarith [sq_nonneg (w.1 0 - w.2), sq_nonneg (w.1 1 - w.2)]
  have hm : w.2 = 0 := by nlinarith [sq_nonneg (w.1 1 - w.2)]
  exact Prod.ext (by ext i; fin_cases i <;> simp [h0, h1]) hm

private lemma twoCellP0EnergyNormSq_bounds (v : WithLp 2 V2) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ twoCellP0EnergyNormSq (WithLp.ofLp v) ∧
      twoCellP0EnergyNormSq (WithLp.ofLp v) ≤ 8 * ‖v‖ ^ 2 := by
  rw [twoCellP0EnergyNormSq_eq, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [show (WithLp.ofLp v).1 = v.fst from rfl, show (WithLp.ofLp v).2 = v.snd from rfl]
  exact ⟨by nlinarith [sq_nonneg (v.fst 0 - v.snd / 2), sq_nonneg (v.fst 1 - v.snd / 2),
      sq_nonneg (v.fst 0), sq_nonneg (v.fst 1)],
    by nlinarith [sq_nonneg (v.fst 0 + v.snd), sq_nonneg (v.fst 1 + v.snd),
      sq_nonneg (v.fst 0), sq_nonneg (v.fst 1)]⟩

/-- Continuous bilinear form for the 1D 2-cell `k = 0` HHO witness on `WithLp 2`. -/
def twoCellP0BilinCLM {η : ℝ} (hη : 0 < η) : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  globalBilinCLM (M_E := √8) (fun _ _ _ ↦ by simp; ring)
    (fun _ p ↦ by simp only [oneDimP0GradForm_apply]; nlinarith [sq_nonneg (p 1)])
    hη.le (hasGlobalNormEquiv_twoCellP0 hη) fun v ↦ by
      rw [globalEnergyNorm_def, ← Real.sqrt_sq (norm_nonneg v),
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_le_sqrt (twoCellP0EnergyNormSq_bounds v).2

/-- Explicit coercivity of the 1D 2-cell `k = 0` global HHO bilinear form for every `η > 0`. -/
theorem isCoercive_twoCellP0 {η : ℝ} (hη : 0 < η) : IsCoercive (twoCellP0BilinCLM hη) :=
  isCoercive_globalBilinCLM (fun _ _ ↦ le_rfl)
    (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)) fun v ↦ by
      rw [← sq_le_sq₀ (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)) (norm_nonneg v))
          (globalEnergyNorm_nonneg _), mul_pow, one_div, inv_pow, Real.sq_sqrt zero_le_two,
        globalEnergyNorm_sq (fun _ _ ↦ le_rfl)]
      change 2⁻¹ * ‖v‖ ^ 2 ≤ twoCellP0EnergyNormSq (WithLp.ofLp v)
      linarith [(twoCellP0EnergyNormSq_bounds v).1]

/-- Discrete source solution operator `hatTh` specialized to the 1D 2-cell `k = 0` HHO witness. -/
def twoCellP0HatTh {η : ℝ} (hη : 0 < η) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  hatTh (isCoercive_twoCellP0 hη) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))

/-- Exact closed-form evaluation of `twoCellP0HatTh`: interior node `m = (f 0 + f 1) / 8`,
cell values `u i = (f 0 + f 1) / 16 + f i / (4 * η)`. -/
theorem twoCellP0HatTh_apply {η : ℝ} (hη : 0 < η) (f : EuclideanSpace ℝ (Fin 2)) :
    WithLp.ofLp (twoCellP0HatTh hη f) =
      (WithLp.toLp 2 (fun i : Fin 2 ↦ (f 0 + f 1) / 16 + f i / (4 * η)), (f 0 + f 1) / 8) := by
  let u : WithLp 2 V2 := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin 2 ↦
    (f 0 + f 1) / 16 + f i / (4 * η)), (f 0 + f 1) / 8)
  suffices h : u = twoCellP0HatTh hη f by exact (congrArg WithLp.ofLp h).symm
  refine eq_hatTh (isCoercive_twoCellP0 hη) (ContinuousLinearMap.id ℝ _) fun w ↦ ?_
  change twoCellP0BilinForm η (WithLp.ofLp u) w = ⟪f, w.1⟫_ℝ
  rw [twoCellP0BilinForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [u, RCLike.inner_apply, conj_trivial]; field_simp [hη.ne']; ring
end TwoCellP0Witness
end HybridHighOrder
end
