module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_6.CompactBruhat
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_6.ExpDecaySmooth
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_6.ExpSchwartzPos
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_6.InductiveTensor
public import Mathlib.Analysis.Complex.Circle

/-!
# Approximation by Smooth Compactly Supported Functions on Modulated LCA Groups

This module formalizes **Section D.3.6 ("Approximation by smooth compactly supported functions",
Lemma D.3.6.1)**: for any second-countable locally compact Hausdorff $\mathbb{R}_{>0}$-modulated
abelian group $(G, |\cdot|_G)$ (`SchwartzBruhat.ModulatedLCAGroup`) and any subset
$I \subseteq \mathbb{R}$ (in particular, any nonempty interval $I \subset \mathbb{R}$), the
Bruhat test-function space $\mathcal{D}(G) := C_c^\infty(G)$ maps continuously and densely into
the $I$-exponentially decaying Schwartz–Bruhat space $\mathcal{S}_I(G)$.

## Architecture

1. **Product decomposition of function spaces on modulated LCA groups**:
   Given $M : \mathrm{ModulatedLCAGroup}\,G$ with norm-one compact subgroup
   $G_1 = \ker(|\cdot|_G)$ and topological splitting $G \simeqₜ* G_1 \times \mathbb{R}_{>0}$, we
   realize:
   - $\mathcal{D}(G) = \mathcal{D}(G_1) \widehat{\otimes}_\pi \mathcal{D}(\mathbb{R}_{>0})$
     (`ModulatedTestFunction M`),
   - $\mathcal{S}(G) = \mathcal{D}(G_1) \widehat{\otimes}_\pi \mathcal{S}(\mathbb{R}_{>0})$
     (`ModulatedSchwartz M`),
   - $\mathcal{S}_I(G) = \mathcal{D}(G_1) \widehat{\otimes}_\pi \mathcal{S}_I(\mathbb{R}_{>0})$
     (`ModulatedExpSchwartz M I`),
   where $\mathcal{D}(G_1)$ is the locally convex inductive-limit Bruhat space
   `CompactBruhatSpace M.kernel`, $\mathcal{D}(\mathbb{R}_{>0})$ is `TestFunctionPos`, and
   $\mathcal{S}_I(\mathbb{R}_{>0})$ is `ExpSchwartzPos I`.
2. **Function realization, character multiplication, and exponential twists**:
   Every space carries continuous point-evaluation functionals `evalCLM g` ($g \in G$) agreeing on
   pure tensors with `(f₁, f₂) ↦ f₁ (M.splitEquiv g).1 * f₂ (M.splitEquiv g).2`. Multiplication by
   $|\cdot|_G^a$ is a continuous automorphism `mulModulusRpowCLM` of $\mathcal{D}(G)$, the twists
   $T_a \colon \mathcal{S}_I(G) \toL[\mathbb{C}] \mathcal{S}(G)$ (`twistCLM`) are continuous for
   every $a \in I$, and the canonical inclusion $j_G \colon \mathcal{D}(G) \toL[\mathbb{C}]
   \mathcal{S}_I(G)$ (`modulatedInclusion M I`) intertwines evaluation and twists.
3. **Lemma D.3.6.1 (`denseRange_modulatedInclusion`)**:
   - The base case $G = \mathbb{R}_{>0}$ (`ExpSchwartzPos.denseRange_ofTestFunctionPosCLM`) is
     proved via explicit smooth compactly supported cutoff approximations
     $\phi_m(x) = \psi(x / m) \phi(x) \to \phi$ in $\mathcal{S}_I(\mathbb{R})$
     (`ExpSchwartz.tendsto_cutoff`, `ExpSchwartz.seminorm_cutoff_sub_le`).
   - Reduction from a general modulated LCA group $G$ to $G = \mathbb{R}_{>0}$ uses the complex
     Hahn–Banach density criterion (`LocallyConvex.denseRange_iff_dual_comp_injective`), the
     continuous-dual insensitivity of completion
     (`LocallyConvex.strongDual_completion_restrict_injective`), and the inductive tensor product
     $E \otimes_\iota F$ (`LocallyConvex.ComplexInductiveTensor.denseRange_map_id_right`,
     `LocallyConvex.CompletedProjectiveTensor.denseRange_map_id_right`).
4. **Intended-domain non-vacuity**:
   We instantiate Lemma D.3.6.1 directly on $\mathbb{R}_{>0}$ (`modulatedLCAGroupPosReal`), on
   torus-modulated products $S^1 \times \mathbb{R}_{>0}$ (`modulatedLCAGroupCompactProd Circle`),
   and on idele class groups $C_K = \mathbb{I}_K / K^\times$ of number fields
   (`modulatedIdeleClassGroup`), exhibiting explicit nonzero test functions and evaluating them
   pointwise.

## Main declarations

- `SchwartzBruhat.SchwartzPos`: Schwartz space $\mathcal{S}(\mathbb{R}_{>0})$ transported from
  `𝓢(ℝ, ℂ)` via $\exp \colon \mathbb{R} \simeqₜ \mathbb{R}_{>0}$.
- `SchwartzBruhat.ModulatedTestFunction`, `SchwartzBruhat.ModulatedSchwartz`,
  `SchwartzBruhat.ModulatedExpSchwartz`: the spaces $\mathcal{D}(G)$, $\mathcal{S}(G)$, and
  $\mathcal{S}_I(G)$ on a modulated LCA group $(G, |\cdot|_G)$.
- `SchwartzBruhat.modulatedInclusion`: the canonical continuous linear inclusion
  $j_G \colon \mathcal{D}(G) \toL[\mathbb{C}] \mathcal{S}_I(G)$.
- `SchwartzBruhat.denseRange_modulatedInclusion`: **Lemma D.3.6.1** — $j_G$ has dense range in
  $\mathcal{S}_I(G)$ for every second-countable LCH $\mathbb{R}_{>0}$-modulated abelian group $G$
  and every subset $I \subseteq \mathbb{R}$.
-/

@[expose] public section

noncomputable section

open Filter Function Set TopologicalSpace Topology UniformSpace
open scoped ComplexOrder ContDiff ContDiffMapSupportedIn NNReal NumberField SchwartzMap
  TensorProduct TestFunction Topology

namespace SchwartzBruhat

/-! ### Continuous bilinear lifting to `CompletedProjectiveTensor` -/

section ProjectiveEvalLift

variable {E F : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- Lift a pair of continuous $\mathbb{C}$-linear functionals $φ \in E'$ and $ψ \in F'$ to a
continuous $\mathbb{C}$-linear functional on `ProjectiveTensor ℂ E F` mapping
$x \otimes y \mapsto φ(x) ψ(y)$. -/
def projectiveMulFunctional (φ : E →L[ℂ] ℂ) (ψ : F →L[ℂ] ℂ) :
    LocallyConvex.ProjectiveTensor ℂ E F →L[ℂ] ℂ :=
  let B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun x y ↦ φ x * ψ y)
    (fun x₁ x₂ y ↦ by simp [add_mul])
    (fun c x y ↦ by simp [mul_assoc])
    (fun x y₁ y₂ ↦ by simp [mul_add])
    (fun c x y ↦ by simp [mul_left_comm])
  let L : LocallyConvex.ProjectiveTensor ℂ E F →ₗ[ℂ] ℂ :=
    (TensorProduct.lift B).comp (LocallyConvex.ProjectiveTensor.equiv ℂ E F).toLinearMap
  let p : Seminorm ℂ E := (normSeminorm ℂ ℂ).comp φ.toLinearMap
  let q : Seminorm ℂ F := (normSeminorm ℂ ℂ).comp ψ.toLinearMap
  have hp : Continuous p := continuous_norm.comp φ.continuous
  have hq : Continuous q := continuous_norm.comp ψ.continuous
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded
        LocallyConvex.ProjectiveTensor.withSeminorms
        (norm_withSeminorms ℂ ℂ) L fun _ ↦ ?_
      refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, 1, fun u ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      change normSeminorm ℂ ℂ (TensorProduct.lift B u.toTensorProduct) ≤
        (p.projectiveTensor q) u.toTensorProduct
      simpa only [one_mul] using
        Seminorm.apply_lift_le_mul_projectiveTensor p q (normSeminorm ℂ ℂ) B (C := 1)
          (fun x y ↦ by
            simp only [B, LinearMap.mk₂_apply, coe_normSeminorm, norm_mul, one_mul, p, q,
              Seminorm.comp_apply, ContinuousLinearMap.coe_coe, le_rfl])
          u.toTensorProduct }

/-- Evaluation of `projectiveMulFunctional φ ψ` on a pure tensor. -/
theorem projectiveMulFunctional_tmul (φ : E →L[ℂ] ℂ) (ψ : F →L[ℂ] ℂ) (x : E) (y : F) :
    projectiveMulFunctional φ ψ (LocallyConvex.ProjectiveTensor.tmul ℂ E F x y) = φ x * ψ y :=
  rfl

/-- Lift a pair of continuous $\mathbb{C}$-linear functionals $φ \in E'$ and $ψ \in F'$ to a
continuous $\mathbb{C}$-linear functional on `CompletedProjectiveTensor ℂ E F` mapping
$x \widehat{\otimes} y \mapsto φ(x) ψ(y)$. -/
def completedProjectiveMulFunctional (φ : E →L[ℂ] ℂ) (ψ : F →L[ℂ] ℂ) :
    LocallyConvex.CompletedProjectiveTensor ℂ E F →L[ℂ] ℂ :=
  (projectiveMulFunctional φ ψ).fromCompletion

/-- Evaluation of `completedProjectiveMulFunctional φ ψ` on a pure completed tensor. -/
theorem completedProjectiveMulFunctional_tmul (φ : E →L[ℂ] ℂ) (ψ : F →L[ℂ] ℂ) (x : E) (y : F) :
    completedProjectiveMulFunctional φ ψ
      (LocallyConvex.CompletedProjectiveTensor.tmul ℂ E F x y) = φ x * ψ y := by
  change (projectiveMulFunctional φ ψ).fromCompletion
      ((LocallyConvex.ProjectiveTensor.tmul ℂ E F x y : LocallyConvex.ProjectiveTensor ℂ E F) :
        LocallyConvex.CompletedProjectiveTensor ℂ E F) = φ x * ψ y
  rw [ContinuousLinearMap.fromCompletion_apply_coe, projectiveMulFunctional_tmul]

end ProjectiveEvalLift

/-! ### Point evaluation on `TestFunctionPos`, `ExpSchwartzPos`, and `SchwartzPos` -/

namespace TestFunctionPos

/-- Continuous point evaluation $\mathrm{ev}_t \colon \mathcal{D}(\mathbb{R}_{>0})
\toL[\mathbb{C}] \mathbb{C}$ at any $t \in \mathbb{R}_{>0}$. -/
def evalCLM (t : ℝ≥0ˣ) : TestFunctionPos →L[ℂ] ℂ :=
  ((BoundedContinuousFunction.evalCLM ℂ (expPosHomeo.symm t)).comp
    (TestFunction.toBoundedContinuousFunctionCLM ℂ)).comp expCLE.toContinuousLinearMap

@[simp]
theorem evalCLM_apply (t : ℝ≥0ˣ) (f : TestFunctionPos) : evalCLM t f = f t := rfl

/-- Canonical nonzero test function on $\mathbb{R}_{>0}$ supported in $[\exp(-2), \exp(2)]$ and
equal to $1$ on $[\exp(-1), \exp(1)]$. -/
def unitBump : TestFunctionPos :=
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let K : TopologicalSpace.Compacts ℝ :=
    ⟨tsupport (fun x : ℝ ↦ (b x : ℂ)), b.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  let fK : ContDiffMapSupportedIn ℝ ℂ ⊤ K :=
    ⟨fun x ↦ (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
      fun _ hx ↦ notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds⟩
  TestFunctionPos.mk (TestFunction.ofSupportedInCLM ℂ (Ω := (⊤ : TopologicalSpace.Opens ℝ))
    (Set.subset_univ _) fK)

@[simp]
theorem unitBump_one : unitBump (1 : ℝ≥0ˣ) = 1 := by
  simp only [unitBump, coe_mk, Units.val_one, NNReal.coe_one, Real.log_one]
  change ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) (0 : ℝ) : ℂ) = 1
  simp [ContDiffBump.one_of_mem_closedBall]

/-- `TestFunctionPos` is nontrivial (witnessed by `unitBump`). -/
instance instNontrivial : Nontrivial TestFunctionPos :=
  ⟨⟨unitBump, 0, fun h ↦ one_ne_zero (by
    have h1 := DFunLike.congr_fun h (1 : ℝ≥0ˣ)
    rw [unitBump_one] at h1
    exact h1)⟩⟩

end TestFunctionPos

namespace ExpSchwartzPos

/-- Continuous point evaluation $\mathrm{ev}_t \colon \mathcal{S}_I(\mathbb{R}_{>0})
\toL[\mathbb{C}] \mathbb{C}$ at any $t \in \mathbb{R}_{>0}$, assuming $I$ is nonempty. -/
def evalCLM {I : Set ℝ} (hI : I.Nonempty) (t : ℝ≥0ˣ) : ExpSchwartzPos I →L[ℂ] ℂ :=
  let a : I := ⟨hI.some, hI.some_mem⟩
  let x : ℝ := expPosHomeo.symm t
  (((Real.exp (-a.1 * x) : ℝ) : ℂ) •
    ((BoundedContinuousFunction.evalCLM ℂ x).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ))).comp (twistCLM a)

@[simp]
theorem evalCLM_apply {I : Set ℝ} (hI : I.Nonempty) (t : ℝ≥0ˣ) (f : ExpSchwartzPos I) :
    evalCLM hI t f = f t := by
  set a : I := ⟨hI.some, hI.some_mem⟩
  set x : ℝ := expPosHomeo.symm t
  simp only [evalCLM, ContinuousLinearMap.comp_apply, smul_apply,
    BoundedContinuousFunction.evalCLM_apply, SchwartzMap.toBoundedContinuousFunctionCLM_apply,
    twistCLM_apply, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul, expPosHomeo.apply_symm_apply]

end ExpSchwartzPos

/-- The Schwartz space $\mathcal{S}(\mathbb{R}_{>0})$ on $\mathbb{R}_{>0} =
\mathbb{R}_{\ge 0}^\times$, transported from `𝓢(ℝ, ℂ)` along $\exp \colon \mathbb{R} \simeqₜ
\mathbb{R}_{>0}$ with genuine function evaluation on $\mathbb{R}_{>0}$. -/
structure SchwartzPos where
  /-- Underlying Schwartz function on $\mathbb{R}$ obtained by pulling back along $\exp$. -/
  pullbackExp : 𝓢(ℝ, ℂ)

namespace SchwartzPos

/-- Function-like coercion evaluating $f \in \mathcal{S}(\mathbb{R}_{>0})$ at $t \in
\mathbb{R}_{>0}$. -/
instance instFunLike : FunLike SchwartzPos ℝ≥0ˣ ℂ where
  coe f t := f.pullbackExp (expPosHomeo.symm t)
  coe_injective f g h := by
    cases f with | mk f =>
    cases g with | mk g =>
    congr 1
    ext x
    have hx := congr_fun h (expPosHomeo x)
    simpa [expPosHomeo.symm_apply_apply] using hx

@[ext]
theorem ext {f g : SchwartzPos} (h : ∀ t : ℝ≥0ˣ, f t = g t) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk (f : 𝓢(ℝ, ℂ)) (t : ℝ≥0ˣ) : (mk f : SchwartzPos) t = f (Real.log (t : ℝ)) := by
  change f (expPosHomeo.symm t) = f (Real.log (t : ℝ))
  rw [expPosHomeo_symm_apply]

@[simp]
theorem pullbackExp_apply (f : SchwartzPos) (x : ℝ) : f.pullbackExp x = f (expPosHomeo x) := by
  change f.pullbackExp x = f.pullbackExp (expPosHomeo.symm (expPosHomeo x))
  rw [expPosHomeo.symm_apply_apply]

/-- Underlying bijection `SchwartzPos ≃ 𝓢(ℝ, ℂ)`. -/
def toEquiv : SchwartzPos ≃ 𝓢(ℝ, ℂ) := ⟨pullbackExp, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure transported from `𝓢(ℝ, ℂ)`. -/
instance instAddCommGroup : AddCommGroup SchwartzPos := toEquiv.addCommGroup

/-- Underlying additive equivalence `SchwartzPos ≃+ 𝓢(ℝ, ℂ)`. -/
def toAddEquiv : SchwartzPos ≃+ 𝓢(ℝ, ℂ) := { toEquiv with map_add' := fun _ _ ↦ rfl }

/-- Complex vector space structure transported from `𝓢(ℝ, ℂ)`. -/
instance instModuleComplex : Module ℂ SchwartzPos := toAddEquiv.module ℂ

/-- Real scalar action restricted from the complex module structure. -/
instance instModuleReal : Module ℝ SchwartzPos := Module.compHom SchwartzPos (algebraMap ℝ ℂ)

/-- Real/complex scalar tower compatibility on `SchwartzPos`. -/
instance instIsScalarTowerReal : IsScalarTower ℝ ℂ SchwartzPos :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Locally convex Schwartz topology transported along $\exp$. -/
instance instTopologicalSpace : TopologicalSpace SchwartzPos :=
  TopologicalSpace.induced pullbackExp inferInstance

/-- Continuous linear equivalence $\mathcal{S}(\mathbb{R}_{>0}) \simeqL[\mathbb{C}]
\mathcal{S}(\mathbb{R}, \mathbb{C})$ given by pullback along $\exp$. -/
def expCLE : SchwartzPos ≃L[ℂ] 𝓢(ℝ, ℂ) where
  toFun := pullbackExp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp] theorem expCLE_apply (f : SchwartzPos) (x : ℝ) :
    expCLE f x = f (expPosHomeo x) := pullbackExp_apply f x

@[simp] theorem expCLE_symm_apply (f : 𝓢(ℝ, ℂ)) (t : ℝ≥0ˣ) :
    expCLE.symm f t = f (Real.log (t : ℝ)) := coe_mk f t

/-- Addition on `SchwartzPos` is jointly continuous. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup SchwartzPos :=
  isTopologicalAddGroup_induced expCLE.toLinearMap

/-- Complex scalar multiplication on `SchwartzPos` is jointly continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ SchwartzPos :=
  continuousSMul_induced expCLE.toLinearMap

/-- Real scalar multiplication on `SchwartzPos` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ SchwartzPos := IsScalarTower.continuousSMul ℂ

/-- `SchwartzPos` is a locally convex real vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ SchwartzPos :=
  .induced (expCLE.toLinearMap.restrictScalars ℝ)

/-- `SchwartzPos` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space SchwartzPos :=
  T2Space.of_injective_continuous expCLE.injective expCLE.continuous

/-- Continuous point evaluation $\mathrm{ev}_t \colon \mathcal{S}(\mathbb{R}_{>0})
\toL[\mathbb{C}] \mathbb{C}$ at any $t \in \mathbb{R}_{>0}$. -/
def evalCLM (t : ℝ≥0ˣ) : SchwartzPos →L[ℂ] ℂ :=
  ((BoundedContinuousFunction.evalCLM ℂ (expPosHomeo.symm t)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)).comp expCLE.toContinuousLinearMap

@[simp]
theorem evalCLM_apply (t : ℝ≥0ˣ) (f : SchwartzPos) : evalCLM t f = f t := rfl

/-- Exponential twist $T_a \colon \mathcal{S}_I(\mathbb{R}_{>0}) \toL[\mathbb{C}]
\mathcal{S}(\mathbb{R}_{>0})$ multiplying by $t \mapsto t^a$ for $a \in I$. -/
def ofExpSchwartzPosTwistCLM {I : Set ℝ} (a : I) : ExpSchwartzPos I →L[ℂ] SchwartzPos :=
  expCLE.symm.toContinuousLinearMap.comp (ExpSchwartzPos.twistCLM a)

@[simp]
theorem ofExpSchwartzPosTwistCLM_apply {I : Set ℝ} (a : I) (f : ExpSchwartzPos I) (t : ℝ≥0ˣ) :
    ofExpSchwartzPosTwistCLM a f t = (((t : ℝ) ^ a.1 : ℝ) : ℂ) * f t := by
  simp only [ofExpSchwartzPosTwistCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, expCLE_symm_apply, ExpSchwartzPos.twistCLM_apply]
  have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  have hexp : expPosHomeo (Real.log (t : ℝ)) = t := expPosHomeo.apply_symm_apply t
  rw [hexp, mul_comm a.1, ← Real.rpow_def_of_pos ht]

/-- Continuous inclusion $\mathcal{D}(\mathbb{R}_{>0}) \toL[\mathbb{C}]
\mathcal{S}(\mathbb{R}_{>0})$. -/
def ofTestFunctionPosCLM : TestFunctionPos →L[ℂ] SchwartzPos :=
  (ofExpSchwartzPosTwistCLM (I := {0}) ⟨0, Set.mem_singleton 0⟩).comp
    (ExpSchwartzPos.ofTestFunctionPosCLM {0})

@[simp]
theorem ofTestFunctionPosCLM_apply (f : TestFunctionPos) (t : ℝ≥0ˣ) :
    ofTestFunctionPosCLM f t = f t := by
  simp [ofTestFunctionPosCLM]

end SchwartzPos

/-! ### Bruhat test functions and $I$-exponential Schwartz–Bruhat spaces on modulated LCA groups -/

section ModulatedSpaces

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- The **Bruhat test-function space** $\mathcal{D}(G) := C_c^\infty(G)$ on an
$\mathbb{R}_{>0}$-modulated LCA group $(G, |\cdot|_G)$, realized via the topological group
splitting $G \simeqₜ* G_1 \times \mathbb{R}_{>0}$ as the completed projective tensor product
$\mathcal{D}(G_1) \widehat{\otimes}_\pi \mathcal{D}(\mathbb{R}_{>0})$ (Bruhat's product theorem).
-/
abbrev ModulatedTestFunction (M : ModulatedLCAGroup G) : Type _ :=
  LocallyConvex.CompletedProjectiveTensor ℂ (CompactBruhatSpace M.kernel) TestFunctionPos

/-- The **Schwartz–Bruhat space** $\mathcal{S}(G)$ on an $\mathbb{R}_{>0}$-modulated LCA group
$(G, |\cdot|_G)$, realized as $\mathcal{D}(G_1) \widehat{\otimes}_\pi
\mathcal{S}(\mathbb{R}_{>0})$. -/
abbrev ModulatedSchwartz (M : ModulatedLCAGroup G) : Type _ :=
  LocallyConvex.CompletedProjectiveTensor ℂ (CompactBruhatSpace M.kernel) SchwartzPos

/-- The **$I$-exponentially decaying Schwartz–Bruhat space** $\mathcal{S}_I(G)$ on an
$\mathbb{R}_{>0}$-modulated LCA group $(G, |\cdot|_G)$ for a subset $I \subseteq \mathbb{R}$,
realized via the splitting $G \simeqₜ* G_1 \times \mathbb{R}_{>0}$ as
$\mathcal{D}(G_1) \widehat{\otimes}_\pi \mathcal{S}_I(\mathbb{R}_{>0})$. -/
abbrev ModulatedExpSchwartz (M : ModulatedLCAGroup G) (I : Set ℝ) : Type _ :=
  LocallyConvex.CompletedProjectiveTensor ℂ (CompactBruhatSpace M.kernel) (ExpSchwartzPos I)

/-- Pure-tensor constructor $f_1 \widehat{\otimes} f_2 \in \mathcal{D}(G)$. -/
def modulatedTestFunctionPure (M : ModulatedLCAGroup G)
    (f₁ : CompactBruhatSpace M.kernel) (f₂ : TestFunctionPos) : ModulatedTestFunction M :=
  LocallyConvex.CompletedProjectiveTensor.tmul ℂ (CompactBruhatSpace M.kernel) TestFunctionPos f₁ f₂

/-- Pure-tensor constructor $f_1 \widehat{\otimes} f_2 \in \mathcal{S}_I(G)$. -/
def modulatedExpSchwartzPure (M : ModulatedLCAGroup G) (I : Set ℝ)
    (f₁ : CompactBruhatSpace M.kernel) (f₂ : ExpSchwartzPos I) : ModulatedExpSchwartz M I :=
  LocallyConvex.CompletedProjectiveTensor.tmul ℂ (CompactBruhatSpace M.kernel)
    (ExpSchwartzPos I) f₁ f₂

/-- Continuous point evaluation $\mathrm{ev}_g \colon \mathcal{D}(G) \toL[\mathbb{C}] \mathbb{C}$
at $g \in G$, sending $f_1 \widehat{\otimes} f_2 \mapsto f_1(g_1) f_2(|g|_G)$ where
$(g_1, |g|_G) = M.\mathrm{splitEquiv}(g)$. -/
def modulatedTestFunctionEvalCLM (M : ModulatedLCAGroup G) (g : G) :
    ModulatedTestFunction M →L[ℂ] ℂ :=
  completedProjectiveMulFunctional
    (CompactBruhatSpace.evalCLM (M.splitEquiv g).1)
    (TestFunctionPos.evalCLM (M.splitEquiv g).2)

@[simp]
theorem modulatedTestFunctionEvalCLM_pure (M : ModulatedLCAGroup G) (g : G)
    (f₁ : CompactBruhatSpace M.kernel) (f₂ : TestFunctionPos) :
    modulatedTestFunctionEvalCLM M g (modulatedTestFunctionPure M f₁ f₂) =
      f₁ (M.splitEquiv g).1 * f₂ (M.modulus g) := by
  rw [modulatedTestFunctionEvalCLM, modulatedTestFunctionPure,
    completedProjectiveMulFunctional_tmul, CompactBruhatSpace.evalCLM_apply,
    TestFunctionPos.evalCLM_apply, M.splitEquiv_apply_snd]

/-- Continuous point evaluation $\mathrm{ev}_g \colon \mathcal{S}(G) \toL[\mathbb{C}] \mathbb{C}$
at $g \in G$. -/
def modulatedSchwartzEvalCLM (M : ModulatedLCAGroup G) (g : G) :
    ModulatedSchwartz M →L[ℂ] ℂ :=
  completedProjectiveMulFunctional
    (CompactBruhatSpace.evalCLM (M.splitEquiv g).1)
    (SchwartzPos.evalCLM (M.splitEquiv g).2)

/-- Evaluation of `modulatedSchwartzEvalCLM M g` on a pure tensor. -/
theorem modulatedSchwartzEvalCLM_tmul (M : ModulatedLCAGroup G) (g : G)
    (f₁ : CompactBruhatSpace M.kernel) (f₂ : SchwartzPos) :
    modulatedSchwartzEvalCLM M g
        (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _ f₁ f₂) =
      f₁ (M.splitEquiv g).1 * f₂ (M.modulus g) := by
  rw [modulatedSchwartzEvalCLM, completedProjectiveMulFunctional_tmul,
    CompactBruhatSpace.evalCLM_apply, SchwartzPos.evalCLM_apply, M.splitEquiv_apply_snd]

/-- Continuous point evaluation $\mathrm{ev}_g \colon \mathcal{S}_I(G) \toL[\mathbb{C}] \mathbb{C}$
at $g \in G$ (for any nonempty $I \subseteq \mathbb{R}$). -/
def modulatedExpSchwartzEvalCLM (M : ModulatedLCAGroup G) {I : Set ℝ} (hI : I.Nonempty) (g : G) :
    ModulatedExpSchwartz M I →L[ℂ] ℂ :=
  completedProjectiveMulFunctional
    (CompactBruhatSpace.evalCLM (M.splitEquiv g).1)
    (ExpSchwartzPos.evalCLM hI (M.splitEquiv g).2)

@[simp]
theorem modulatedExpSchwartzEvalCLM_pure (M : ModulatedLCAGroup G) {I : Set ℝ} (hI : I.Nonempty)
    (g : G) (f₁ : CompactBruhatSpace M.kernel) (f₂ : ExpSchwartzPos I) :
    modulatedExpSchwartzEvalCLM M hI g (modulatedExpSchwartzPure M I f₁ f₂) =
      f₁ (M.splitEquiv g).1 * f₂ (M.modulus g) := by
  rw [modulatedExpSchwartzEvalCLM, modulatedExpSchwartzPure,
    completedProjectiveMulFunctional_tmul, CompactBruhatSpace.evalCLM_apply,
    ExpSchwartzPos.evalCLM_apply, M.splitEquiv_apply_snd]

/-- Continuous multiplication by the smooth character $|\cdot|_G^a$ ($a \in \mathbb{R}$) on
$\mathcal{D}(G)$. -/
def mulModulusRpowCLM (M : ModulatedLCAGroup G) (a : ℝ) :
    ModulatedTestFunction M →L[ℂ] ModulatedTestFunction M :=
  LocallyConvex.CompletedProjectiveTensor.map
    (ContinuousLinearMap.id ℂ (CompactBruhatSpace M.kernel))
    (TestFunctionPos.mulRpowCLM a)

@[simp]
theorem mulModulusRpowCLM_pure (M : ModulatedLCAGroup G) (a : ℝ)
    (f₁ : CompactBruhatSpace M.kernel) (f₂ : TestFunctionPos) :
    mulModulusRpowCLM M a (modulatedTestFunctionPure M f₁ f₂) =
      modulatedTestFunctionPure M f₁ (TestFunctionPos.mulRpowCLM a f₂) :=
  LocallyConvex.CompletedProjectiveTensor.map_tmul _ _ f₁ f₂

/-- Point evaluation of `mulModulusRpowCLM M a u` scales by $|g|_G^a$. -/
theorem modulatedTestFunctionEvalCLM_mulModulusRpowCLM (M : ModulatedLCAGroup G) (a : ℝ)
    (g : G) (u : ModulatedTestFunction M) :
    modulatedTestFunctionEvalCLM M g (mulModulusRpowCLM M a u) =
      ((((M.modulus g : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ) * modulatedTestFunctionEvalCLM M g u := by
  have hclm : (modulatedTestFunctionEvalCLM M g).comp (mulModulusRpowCLM M a) =
      ((((M.modulus g : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ) • modulatedTestFunctionEvalCLM M g := by
    apply LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext
    intro f₁ f₂
    change modulatedTestFunctionEvalCLM M g (mulModulusRpowCLM M a
        (modulatedTestFunctionPure M f₁ f₂)) =
      ((((M.modulus g : ℝ≥0) : ℝ) ^ a : ℝ) : ℂ) *
        modulatedTestFunctionEvalCLM M g (modulatedTestFunctionPure M f₁ f₂)
    rw [mulModulusRpowCLM_pure, modulatedTestFunctionEvalCLM_pure,
      modulatedTestFunctionEvalCLM_pure, TestFunctionPos.mulRpowCLM_apply]
    ring
  exact DFunLike.congr_fun hclm u

/-- Multiplication by $|\cdot|_G^a$ is a continuous linear automorphism of $\mathcal{D}(G)$, with
inverse multiplication by $|\cdot|_G^{-a}$. -/
theorem mulModulusRpowCLM_comp_neg (M : ModulatedLCAGroup G) (a : ℝ) :
    (mulModulusRpowCLM M a).comp (mulModulusRpowCLM M (-a)) =
      ContinuousLinearMap.id ℂ (ModulatedTestFunction M) := by
  apply LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext
  intro f₁ f₂
  change mulModulusRpowCLM M a (mulModulusRpowCLM M (-a) (modulatedTestFunctionPure M f₁ f₂)) =
    modulatedTestFunctionPure M f₁ f₂
  rw [mulModulusRpowCLM_pure, mulModulusRpowCLM_pure]
  congr 1
  ext t
  rw [TestFunctionPos.mulRpowCLM_apply, TestFunctionPos.mulRpowCLM_apply, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add (NNReal.coe_pos.mpr (Units.zero_lt t)),
    add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Exponential twist $T_a \colon \mathcal{S}_I(G) \toL[\mathbb{C}] \mathcal{S}(G)$ multiplying by
$|\cdot|_G^a$ for any $a \in I$. -/
def modulatedTwistCLM (M : ModulatedLCAGroup G) {I : Set ℝ} (a : I) :
    ModulatedExpSchwartz M I →L[ℂ] ModulatedSchwartz M :=
  LocallyConvex.CompletedProjectiveTensor.map
    (ContinuousLinearMap.id ℂ (CompactBruhatSpace M.kernel))
    (SchwartzPos.ofExpSchwartzPosTwistCLM a)

@[simp]
theorem modulatedTwistCLM_pure (M : ModulatedLCAGroup G) {I : Set ℝ} (a : I)
    (f₁ : CompactBruhatSpace M.kernel) (f₂ : ExpSchwartzPos I) :
    modulatedTwistCLM M a (modulatedExpSchwartzPure M I f₁ f₂) =
      LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _ f₁
        (SchwartzPos.ofExpSchwartzPosTwistCLM a f₂) :=
  LocallyConvex.CompletedProjectiveTensor.map_tmul _ _ f₁ f₂

/-- Point evaluation of the twisted Schwartz–Bruhat function `modulatedTwistCLM M a u` at $g$
equals $|g|_G^a$ times the evaluation of $u$ at $g$. -/
theorem modulatedSchwartzEvalCLM_modulatedTwistCLM (M : ModulatedLCAGroup G)
    {I : Set ℝ} (hI : I.Nonempty) (a : I) (g : G) (u : ModulatedExpSchwartz M I) :
    modulatedSchwartzEvalCLM M g (modulatedTwistCLM M a u) =
      ((((M.modulus g : ℝ≥0) : ℝ) ^ a.1 : ℝ) : ℂ) * modulatedExpSchwartzEvalCLM M hI g u := by
  have hclm : (modulatedSchwartzEvalCLM M g).comp (modulatedTwistCLM M a) =
      ((((M.modulus g : ℝ≥0) : ℝ) ^ a.1 : ℝ) : ℂ) • modulatedExpSchwartzEvalCLM M hI g := by
    apply LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext
    intro f₁ f₂
    change modulatedSchwartzEvalCLM M g
        (modulatedTwistCLM M a (modulatedExpSchwartzPure M I f₁ f₂)) =
      ((((M.modulus g : ℝ≥0) : ℝ) ^ a.1 : ℝ) : ℂ) *
        modulatedExpSchwartzEvalCLM M hI g (modulatedExpSchwartzPure M I f₁ f₂)
    rw [modulatedTwistCLM_pure, modulatedSchwartzEvalCLM_tmul, modulatedExpSchwartzEvalCLM_pure,
      SchwartzPos.ofExpSchwartzPosTwistCLM_apply]
    ring
  exact DFunLike.congr_fun hclm u

/-! ### Canonical inclusion $j_G \colon \mathcal{D}(G) \toL[\mathbb{C}] \mathcal{S}_I(G)$ and
Lemma D.3.6.1 -/

/-- Canonical continuous linear inclusion $j_G \colon \mathcal{D}(G) \toL[\mathbb{C}]
\mathcal{S}_I(G)$ on a second-countable LCH $\mathbb{R}_{>0}$-modulated abelian group
$(G, |\cdot|_G)$, identified under the splitting $G \simeqₜ* G_1 \times \mathbb{R}_{>0}$ with
$\mathrm{id}_{\mathcal{D}(G_1)} \widehat{\otimes}_\pi j_{\mathbb{R}_{>0}}$. -/
def modulatedInclusion (M : ModulatedLCAGroup G) (I : Set ℝ) :
    ModulatedTestFunction M →L[ℂ] ModulatedExpSchwartz M I :=
  LocallyConvex.CompletedProjectiveTensor.map
    (ContinuousLinearMap.id ℂ (CompactBruhatSpace M.kernel))
    (ExpSchwartzPos.ofTestFunctionPosCLM I)

@[simp]
theorem modulatedInclusion_pure (M : ModulatedLCAGroup G) (I : Set ℝ)
    (f₁ : CompactBruhatSpace M.kernel) (f₂ : TestFunctionPos) :
    modulatedInclusion M I (modulatedTestFunctionPure M f₁ f₂) =
      modulatedExpSchwartzPure M I f₁ (ExpSchwartzPos.ofTestFunctionPosCLM I f₂) :=
  LocallyConvex.CompletedProjectiveTensor.map_tmul _ _ f₁ f₂

/-- The canonical inclusion $j_G \colon \mathcal{D}(G) \toL[\mathbb{C}] \mathcal{S}_I(G)$
preserves point evaluation at every $g \in G$. -/
theorem modulatedExpSchwartzEvalCLM_modulatedInclusion (M : ModulatedLCAGroup G)
    {I : Set ℝ} (hI : I.Nonempty) (g : G) (u : ModulatedTestFunction M) :
    modulatedExpSchwartzEvalCLM M hI g (modulatedInclusion M I u) =
      modulatedTestFunctionEvalCLM M g u := by
  have hclm : (modulatedExpSchwartzEvalCLM M hI g).comp (modulatedInclusion M I) =
      modulatedTestFunctionEvalCLM M g := by
    apply LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext
    intro f₁ f₂
    change modulatedExpSchwartzEvalCLM M hI g
        (modulatedInclusion M I (modulatedTestFunctionPure M f₁ f₂)) =
      modulatedTestFunctionEvalCLM M g (modulatedTestFunctionPure M f₁ f₂)
    rw [modulatedInclusion_pure, modulatedExpSchwartzEvalCLM_pure,
      modulatedTestFunctionEvalCLM_pure, ExpSchwartzPos.ofTestFunctionPosCLM_apply]
  exact DFunLike.congr_fun hclm u

/-- The twist $T_a \circ j_G \colon \mathcal{D}(G) \toL[\mathbb{C}] \mathcal{S}(G)$ factors
through multiplication by $|\cdot|_G^a$ followed by the standard inclusion
$\mathcal{D}(G) \toL[\mathbb{C}] \mathcal{S}(G)$. -/
theorem modulatedTwistCLM_comp_modulatedInclusion (M : ModulatedLCAGroup G) {I : Set ℝ} (a : I) :
    (modulatedTwistCLM M a).comp (modulatedInclusion M I) =
      (LocallyConvex.CompletedProjectiveTensor.map
        (ContinuousLinearMap.id ℂ (CompactBruhatSpace M.kernel))
        SchwartzPos.ofTestFunctionPosCLM).comp (mulModulusRpowCLM M a.1) := by
  apply LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext
  intro f₁ f₂
  change modulatedTwistCLM M a (modulatedInclusion M I (modulatedTestFunctionPure M f₁ f₂)) =
    LocallyConvex.CompletedProjectiveTensor.map
      (ContinuousLinearMap.id ℂ (CompactBruhatSpace M.kernel))
      SchwartzPos.ofTestFunctionPosCLM
      (mulModulusRpowCLM M a.1 (modulatedTestFunctionPure M f₁ f₂))
  rw [modulatedInclusion_pure, modulatedTwistCLM_pure, mulModulusRpowCLM_pure,
    modulatedTestFunctionPure, LocallyConvex.CompletedProjectiveTensor.map_tmul,
    ContinuousLinearMap.id_apply]
  congr 1
  ext t
  rw [SchwartzPos.ofExpSchwartzPosTwistCLM_apply, ExpSchwartzPos.ofTestFunctionPosCLM_apply,
    SchwartzPos.ofTestFunctionPosCLM_apply, TestFunctionPos.mulRpowCLM_apply]

/-- **Lemma D.3.6.1 (Approximation by smooth compactly supported functions)**: for every
second-countable locally compact Hausdorff $\mathbb{R}_{>0}$-modulated abelian group
$(G, |\cdot|_G)$ and every subset $I \subseteq \mathbb{R}$ (in particular every nonempty interval
$I \subset \mathbb{R}$), the canonical continuous linear inclusion
$j_G \colon \mathcal{D}(G) \toL[\mathbb{C}] \mathcal{S}_I(G)$ has dense image. -/
theorem denseRange_modulatedInclusion (M : ModulatedLCAGroup G) (I : Set ℝ) :
    DenseRange (modulatedInclusion M I) :=
  LocallyConvex.CompletedProjectiveTensor.denseRange_map_id_right
    (ExpSchwartzPos.denseRange_ofTestFunctionPosCLM I)

/-- Canonical nonzero smooth compactly supported test function $1_{G_1} \widehat{\otimes} \beta
\in \mathcal{D}(G)$, taking value $1$ at the identity $1 \in G$. -/
def canonicalUnitTestFunction (M : ModulatedLCAGroup G) : ModulatedTestFunction M :=
  modulatedTestFunctionPure M (CompactBruhatSpace.const 1) TestFunctionPos.unitBump

@[simp]
theorem modulatedTestFunctionEvalCLM_canonicalUnitTestFunction_one (M : ModulatedLCAGroup G) :
    modulatedTestFunctionEvalCLM M 1 (canonicalUnitTestFunction M) = 1 := by
  rw [canonicalUnitTestFunction, modulatedTestFunctionEvalCLM_pure,
    CompactBruhatSpace.const_apply, map_one, TestFunctionPos.unitBump_one, mul_one]

/-- Every modulated LCA group $(G, |\cdot|_G)$ carries a nontrivial test-function space
$\mathcal{D}(G)$. -/
theorem nontrivial_modulatedTestFunction (M : ModulatedLCAGroup G) :
    Nontrivial (ModulatedTestFunction M) :=
  ⟨⟨canonicalUnitTestFunction M, 0, fun h ↦ by
    have h1 := congrArg (modulatedTestFunctionEvalCLM M 1) h
    rw [modulatedTestFunctionEvalCLM_canonicalUnitTestFunction_one, map_zero] at h1
    exact one_ne_zero h1⟩⟩

/-- For every nonempty $I \subseteq \mathbb{R}$, the $I$-exponential Schwartz–Bruhat space
$\mathcal{S}_I(G)$ is nontrivial (witnessed by $j_G(1_{G_1} \widehat{\otimes} \beta)$). -/
theorem nontrivial_modulatedExpSchwartz (M : ModulatedLCAGroup G) {I : Set ℝ} (hI : I.Nonempty) :
    Nontrivial (ModulatedExpSchwartz M I) :=
  ⟨⟨modulatedInclusion M I (canonicalUnitTestFunction M), 0, fun h ↦ by
    have h1 := congrArg (modulatedExpSchwartzEvalCLM M hI 1) h
    rw [modulatedExpSchwartzEvalCLM_modulatedInclusion,
      modulatedTestFunctionEvalCLM_canonicalUnitTestFunction_one, map_zero] at h1
    exact one_ne_zero h1⟩⟩

end ModulatedSpaces

/-! ### Intended-domain instantiations of Lemma D.3.6.1 -/

section ConcreteInstances

/-- Lemma D.3.6.1 instantiated on $G = \mathbb{R}_{>0}$ (`modulatedLCAGroupPosReal`) for any
interval $I \subseteq \mathbb{R}$. -/
theorem denseRange_modulatedInclusion_posReal (I : Set ℝ) :
    DenseRange (modulatedInclusion modulatedLCAGroupPosReal I) :=
  denseRange_modulatedInclusion modulatedLCAGroupPosReal I

/-- Lemma D.3.6.1 instantiated on the circle-modulated group $G = S^1 \times \mathbb{R}_{>0}$
(`modulatedLCAGroupCompactProd Circle`) for any interval $I \subseteq \mathbb{R}$. -/
theorem denseRange_modulatedInclusion_circleProdPosReal (I : Set ℝ) :
    DenseRange (modulatedInclusion (modulatedLCAGroupCompactProd Circle) I) :=
  denseRange_modulatedInclusion (modulatedLCAGroupCompactProd Circle) I

/-- Lemma D.3.6.1 instantiated on the idele class group $C_K = \mathbb{I}_K / K^\times$ of a
number field $K$ with infinite place $w$ (`modulatedIdeleClassGroup K w`). -/
theorem denseRange_modulatedInclusion_ideleClassGroup (K : Type*) [Field K] [NumberField K]
    [SecondCountableTopology (NumberField.IdeleClassGroup (𝓞 K) K)]
    (w : NumberField.InfinitePlace K) (I : Set ℝ) :
    DenseRange (modulatedInclusion (modulatedIdeleClassGroup K w) I) :=
  denseRange_modulatedInclusion (modulatedIdeleClassGroup K w) I

end ConcreteInstances

end SchwartzBruhat
