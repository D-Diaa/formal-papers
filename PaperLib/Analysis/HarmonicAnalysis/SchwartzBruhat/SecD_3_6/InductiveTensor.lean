module

public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Locally Convex Inductive Tensor Products and Hahn–Banach Density

This module develops the complex locally convex inductive tensor product $E \otimes_\iota F$ of
complex locally convex spaces (`LocallyConvex.ComplexInductiveTensor`), its continuous dual
characterization via separately continuous bilinear forms, the Hahn–Banach density criterion
for continuous linear maps, and the general tensor-factor density theorem: if
$j : F_1 \toL[\mathbb{C}] F_2$ has dense range, then
$\mathrm{id}_E \otimes j$ has dense range in the inductive tensor product
$E \otimes_\iota F_2$, the projective tensor product $E \otimes_\pi F_2$, and their completions.

## Main declarations

- `LocallyConvex.denseRange_iff_dual_comp_injective`: complex Hahn–Banach density criterion for
  continuous linear maps into locally convex spaces.
- `LocallyConvex.IsSeparatelyContinuousBilin`: separately continuous $\mathbb{C}$-bilinear maps
  $E \times F \to G$.
- `LocallyConvex.ComplexInductiveTensor`: the algebraic tensor product $E \otimes_{\mathbb{C}} F$
  equipped with the finest locally convex topology making all slices
  $x \mapsto x \otimes y$ and $y \mapsto x \otimes y$ continuous.
- `LocallyConvex.ComplexInductiveTensor.continuous_iff_isSeparatelyContinuousBilin`: universal
  property identifying continuous linear maps $E \otimes_\iota F \to G$ with separately
  continuous bilinear maps $E \times F \to G$.
- `LocallyConvex.ComplexInductiveTensor.denseRange_map_id_right`: if
  $j : F_1 \toL[\mathbb{C}] F_2$ has dense range, then
  $\mathrm{id}_E \otimes_\iota j : E \otimes_\iota F_1 \toL[\mathbb{C}] E \otimes_\iota F_2$
  has dense range (via the Hahn–Banach dual-injectivity argument).
- `LocallyConvex.ProjectiveTensor.denseRange_map_id_right` and
  `LocallyConvex.CompletedProjectiveTensor.denseRange_map_id_right`: density of
  $\mathrm{id}_E \otimes j$ in $E \otimes_\pi F_2$ and $E \widehat{\otimes}_\pi F_2$.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal TensorProduct

namespace LocallyConvex

/-! ### Hahn–Banach density criterion for complex locally convex spaces -/

section HahnBanachDensity

variable {E F : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]
  [LocallyConvexSpace ℝ F]

/-- **Hahn–Banach density criterion (complex form)**: a $\mathbb{C}$-submodule $S \le F$ of a
complex locally convex space is dense if and only if every continuous $\mathbb{C}$-linear
functional vanishing on $S$ vanishes identically. -/
theorem dense_submodule_iff_forall_strongDual_eq_zero (S : Submodule ℂ F) :
    Dense (S : Set F) ↔ ∀ φ : StrongDual ℂ F, (∀ x ∈ S, φ x = 0) → φ = 0 := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  constructor
  · intro hS φ hφ
    ext x
    have hclosed : IsClosed {y : F | φ y = 0} := isClosed_eq φ.continuous continuous_const
    have hsub : closure (S : Set F) ⊆ {y : F | φ y = 0} :=
      closure_minimal (fun y hy ↦ hφ y hy) hclosed
    rw [hS.closure_eq] at hsub
    exact hsub (mem_univ x)
  · intro hdual
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_iff_forall.mpr fun x₀ ↦ ?_
    by_contra hx₀
    let Sc : Submodule ℂ F := S.topologicalClosure
    have hconv : Convex ℝ (Sc : Set F) := (Sc.restrictScalars ℝ).convex
    have hclosed : IsClosed (Sc : Set F) := S.isClosed_topologicalClosure
    obtain ⟨f, u, hfu, hfx⟩ := geometric_hahn_banach_closed_point hconv hclosed hx₀
    have hfS : ∀ y ∈ Sc, f y = 0 := by
      intro y hy
      by_contra hne
      have hscaled : f (((u + 1) / f y) • y) < u :=
        hfu _ ((Sc.restrictScalars ℝ).smul_mem ((u + 1) / f y) hy)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hscaled
      linarith
    have hfx_pos : 0 < f x₀ := by
      have hu : 0 < u := by simpa using hfu 0 (zero_mem Sc)
      linarith
    let φ : StrongDual ℂ F :=
      { toFun := fun y ↦ (f y : ℂ) - Complex.I * (f (Complex.I • y) : ℂ)
        map_add' := fun y z ↦ by
          simp only [smul_add, map_add, Complex.ofReal_add]
          ring
        map_smul' := fun c y ↦ by
          have hreal (r : ℝ) (z : F) : (r : ℂ) • z = r • z := by
            rw [← algebraMap_smul ℂ r z]; rfl
          have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
          have hsm : c • y = c.re • y + c.im • (Complex.I • y) := by
            calc c • y = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • y := by rw [← hc]
              _ = (c.re : ℂ) • y + ((c.im : ℂ) * Complex.I) • y := add_smul _ _ _
              _ = c.re • y + c.im • (Complex.I • y) := by rw [hreal, mul_smul, hreal]
          have hIsm : Complex.I • (c • y) = (-c.im) • y + c.re • (Complex.I • y) := by
            have h1 : Complex.I * c = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            calc Complex.I • (c • y) = (Complex.I * c) • y := (mul_smul _ _ _).symm
              _ = (((-c.im : ℝ) : ℂ) + (c.re : ℂ) * Complex.I) • y := by rw [h1]
              _ = ((-c.im : ℝ) : ℂ) • y + ((c.re : ℂ) * Complex.I) • y := add_smul _ _ _
              _ = (-c.im) • y + c.re • (Complex.I • y) := by rw [hreal, mul_smul, hreal]
          calc (f (c • y) : ℂ) - Complex.I * (f (Complex.I • (c • y)) : ℂ)
              = (f (c.re • y + c.im • (Complex.I • y)) : ℂ) -
                  Complex.I * (f ((-c.im) • y + c.re • (Complex.I • y)) : ℂ) := by
                rw [hIsm, hsm]
            _ = ((c.re * f y + c.im * f (Complex.I • y) : ℝ) : ℂ) -
                  Complex.I * (((-c.im) * f y + c.re * f (Complex.I • y) : ℝ) : ℂ) := by
                simp only [map_add, map_smul, smul_eq_mul]
            _ = (RingHom.id ℂ) c • ((f y : ℂ) - Complex.I * (f (Complex.I • y) : ℂ)) := by
                simp only [RingHom.id_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
                  Complex.ofReal_neg]
                conv_rhs => rw [hc]
                ring_nf
                simp [Complex.I_sq]
        cont := by
          have h1 : Continuous fun y : F ↦ (f y : ℂ) := Complex.continuous_ofReal.comp f.continuous
          have h2 : Continuous fun y : F ↦ (f (Complex.I • y) : ℂ) :=
            Complex.continuous_ofReal.comp (f.continuous.comp (continuous_const_smul Complex.I))
          exact h1.sub (continuous_const.mul h2) }
    have hφS : ∀ y ∈ S, φ y = 0 := fun y hy ↦ by
      have hy1 : f y = 0 := hfS y (subset_closure hy)
      have hy2 : f (Complex.I • y) = 0 := hfS (Complex.I • y) (subset_closure (S.smul_mem _ hy))
      simp [φ, hy1, hy2]
    have hφ0 := hdual φ hφS
    have h0 := congrArg Complex.re (DFunLike.congr_fun hφ0 x₀)
    simp [φ] at h0
    linarith

/-- **Hahn–Banach density criterion for continuous linear maps**: a continuous $\mathbb{C}$-linear
map $T : E \toL[\mathbb{C}] F$ into a locally convex space has dense range if and only if its
transpose $T^* : F' \to E'$, $\varphi \mapsto \varphi \circ T$, is injective. -/
theorem denseRange_iff_dual_comp_injective (T : E →L[ℂ] F) :
    DenseRange T ↔ Function.Injective (fun φ : StrongDual ℂ F ↦ φ.comp T) := by
  have hrange : (LinearMap.range T.toLinearMap : Set F) = Set.range T := rfl
  rw [DenseRange, ← hrange, dense_submodule_iff_forall_strongDual_eq_zero]
  constructor
  · intro h φ₁ φ₂ hcomp
    have hsub : φ₁ - φ₂ = 0 := h (φ₁ - φ₂) fun y ⟨x, hx⟩ ↦ by
      have hx' := DFunLike.congr_fun hcomp x
      simp only [ContinuousLinearMap.comp_apply] at hx'
      change φ₁ y - φ₂ y = 0
      have hy : T x = y := hx
      rw [← hy, hx', sub_self]
    exact sub_eq_zero.mp hsub
  · intro hinj φ hφ
    apply hinj
    ext x
    simp [hφ (T x) ⟨x, rfl⟩]

/-- **Insensitivity of the continuous dual to completion**: restriction along the canonical
uniform completion embedding `coe : E → Completion E` is injective on `StrongDual ℂ (Completion E)`.
-/
theorem strongDual_completion_restrict_injective {X : Type*}
    [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [UniformContinuousConstSMul ℂ X] :
    Function.Injective (fun φ : StrongDual ℂ (UniformSpace.Completion X) ↦
      fun x : X ↦ φ (x : UniformSpace.Completion X)) := by
  intro φ₁ φ₂ h
  ext u
  have hclosed : IsClosed {z : UniformSpace.Completion X | φ₁ z = φ₂ z} :=
    isClosed_eq φ₁.continuous φ₂.continuous
  have hsub : closure (Set.range ((↑) : X → UniformSpace.Completion X)) ⊆
      {z : UniformSpace.Completion X | φ₁ z = φ₂ z} :=
    closure_minimal (by rintro _ ⟨x, rfl⟩; exact congr_fun h x) hclosed
  rw [(UniformSpace.Completion.denseRange_coe (α := X)).closure_eq] at hsub
  exact hsub (mem_univ u)

end HahnBanachDensity

/-! ### Separately continuous bilinear maps and inductive tensor product $E \otimes_\iota F$ -/

section InductiveTensorDef

variable {E F G : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]

/-- A $\mathbb{C}$-bilinear map $B : E \toₗ[\mathbb{C}] F \toₗ[\mathbb{C}] G$ is
*separately continuous* if $y \mapsto B(x, y)$ is continuous for every $x \in E$ and
$x \mapsto B(x, y)$ is continuous for every $y \in F$. -/
def IsSeparatelyContinuousBilin (B : E →ₗ[ℂ] F →ₗ[ℂ] G) : Prop :=
  (∀ x : E, Continuous fun y : F ↦ B x y) ∧ (∀ y : F, Continuous fun x : E ↦ B x y)

lemma isSeparatelyContinuousBilin_def (B : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    IsSeparatelyContinuousBilin B =
      ((∀ x : E, Continuous fun y : F ↦ B x y) ∧ (∀ y : F, Continuous fun x : E ↦ B x y)) :=
  rfl

@[simp, grind =]
theorem isSeparatelyContinuousBilin_iff {B : E →ₗ[ℂ] F →ₗ[ℂ] G} :
    IsSeparatelyContinuousBilin B ↔
      (∀ x : E, Continuous fun y : F ↦ B x y) ∧ (∀ y : F, Continuous fun x : E ↦ B x y) :=
  Iff.rfl

/-- If $B : E \times F \to G$ is a separately continuous bilinear map into a Hausdorff space $G$,
and $j : F_1 \to F$ has dense range such that $B(x, j(y)) = 0$ for all $x \in E, y \in F_1$,
then $B = 0$. -/
theorem IsSeparatelyContinuousBilin.eq_zero_of_comp_denseRange [T2Space G] {F₁ : Type*}
    {B : E →ₗ[ℂ] F →ₗ[ℂ] G} (hB : IsSeparatelyContinuousBilin B) {j : F₁ → F}
    (hj : DenseRange j) (hzero : ∀ x : E, ∀ y : F₁, B x (j y) = 0) :
    B = 0 := by
  ext x y
  have hclosed : IsClosed {z : F | B x z = 0} := isClosed_eq (hB.1 x) continuous_const
  have hsub : closure (Set.range j) ⊆ {z : F | B x z = 0} :=
    closure_minimal (by rintro _ ⟨w, rfl⟩; exact hzero x w) hclosed
  rw [hj.closure_eq] at hsub
  exact hsub (mem_univ y)

end InductiveTensorDef

section InductiveTensorSpace

variable (E F : Type*)
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- The algebraic tensor product $E \otimes_{\mathbb{C}} F$ equipped with the complex locally
convex inductive tensor topology $E \otimes_\iota F$ (Grothendieck), namely the finest locally
convex topology making all partial maps $y \mapsto x \otimes y$ ($x \in E$) and
$x \mapsto x \otimes y$ ($y \in F$) continuous. -/
structure ComplexInductiveTensor where
  /-- Underlying element of $E \otimes_{\mathbb{C}} F$. -/
  toTensorProduct : E ⊗[ℂ] F

namespace ComplexInductiveTensor

/-- Underlying equivalence with the algebraic tensor product `E ⊗[ℂ] F`. -/
def toEquiv : ComplexInductiveTensor E F ≃ E ⊗[ℂ] F :=
  ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure transported from `E ⊗[ℂ] F`. -/
instance instAddCommGroup : AddCommGroup (ComplexInductiveTensor E F) :=
  (toEquiv E F).addCommGroup

/-- Underlying additive equivalence with `E ⊗[ℂ] F`. -/
def toAddEquiv : ComplexInductiveTensor E F ≃+ E ⊗[ℂ] F :=
  { toEquiv E F with map_add' := fun _ _ ↦ rfl }

/-- Complex vector space structure transported from `E ⊗[ℂ] F`. -/
instance instModuleComplex : Module ℂ (ComplexInductiveTensor E F) :=
  (toAddEquiv E F).module ℂ

/-- Underlying $\mathbb{C}$-linear equivalence with `E ⊗[ℂ] F`. -/
def equiv : ComplexInductiveTensor E F ≃ₗ[ℂ] E ⊗[ℂ] F :=
  { toAddEquiv E F with map_smul' := fun _ _ ↦ rfl }

/-- Real scalar action restricted from the complex module structure. -/
instance instModuleReal : Module ℝ (ComplexInductiveTensor E F) :=
  Module.compHom (ComplexInductiveTensor E F) (algebraMap ℝ ℂ)

/-- Real/complex scalar tower compatibility on `ComplexInductiveTensor E F`. -/
instance instIsScalarTowerReal : IsScalarTower ℝ ℂ (ComplexInductiveTensor E F) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {E F}

@[ext]
theorem ext {u v : ComplexInductiveTensor E F}
    (h : u.toTensorProduct = v.toTensorProduct) : u = v :=
  (toEquiv E F).injective h

@[simp] theorem equiv_apply (u : ComplexInductiveTensor E F) :
    equiv E F u = u.toTensorProduct := rfl

@[simp] theorem equiv_symm_apply (z : E ⊗[ℂ] F) : (equiv E F).symm z = ⟨z⟩ := rfl

@[simp] theorem mk_add (u v : E ⊗[ℂ] F) :
    (mk (u + v) : ComplexInductiveTensor E F) = mk u + mk v := rfl

@[simp] theorem mk_smul (c : ℂ) (u : E ⊗[ℂ] F) :
    (mk (c • u) : ComplexInductiveTensor E F) = c • mk u := rfl

variable (E F) in
/-- Canonical bilinear pure-tensor map $E \toₗ[\mathbb{C}] F \toₗ[\mathbb{C}] E \otimes_\iota F$. -/
def tmul : E →ₗ[ℂ] F →ₗ[ℂ] ComplexInductiveTensor E F :=
  (TensorProduct.mk ℂ E F).compr₂ (equiv E F).symm.toLinearMap

@[simp]
theorem tmul_apply (x : E) (y : F) : tmul E F x y = ⟨x ⊗ₜ[ℂ] y⟩ := rfl

/-- Two linear maps out of `ComplexInductiveTensor E F` agree iff they agree on pure tensors. -/
@[ext]
theorem linearMap_ext {G : Type*} [AddCommGroup G] [Module ℂ G]
    {f g : ComplexInductiveTensor E F →ₗ[ℂ] G}
    (h : ∀ x y, f (tmul E F x y) = g (tmul E F x y)) : f = g := by
  ext ⟨u⟩
  induction u with
  | tmul x y => exact h x y
  | add u v hu hv => simp only [mk_add, map_add, hu, hv]

section Topology

variable (E F) [TopologicalSpace E] [TopologicalSpace F]

/-- The inductive tensor topology on $E \otimes_\iota F$: the finest locally convex real vector
space topology making all partial maps $y \mapsto x \otimes y$ ($x \in E$) and
$x \mapsto x \otimes y$ ($y \in F$) continuous. -/
instance instTopologicalSpace : TopologicalSpace (ComplexInductiveTensor E F) :=
  sInf {t : TopologicalSpace (ComplexInductiveTensor E F) |
    (∀ x : E, @Continuous F (ComplexInductiveTensor E F) inferInstance t (tmul E F x)) ∧
    (∀ y : F,
      @Continuous E (ComplexInductiveTensor E F) inferInstance t (fun x ↦ tmul E F x y)) ∧
    @IsTopologicalAddGroup (ComplexInductiveTensor E F) t _ ∧
    @ContinuousSMul ℝ (ComplexInductiveTensor E F) _ _ t ∧
    @LocallyConvexSpace ℝ (ComplexInductiveTensor E F) _ _ _ _ t}

/-- Addition on `ComplexInductiveTensor E F` is jointly continuous. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ComplexInductiveTensor E F) :=
  isTopologicalAddGroup_sInf fun _ ⟨_, _, ht, _, _⟩ ↦ ht

/-- Real scalar multiplication on `ComplexInductiveTensor E F` is jointly continuous. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ComplexInductiveTensor E F) :=
  continuousSMul_sInf fun _ ⟨_, _, _, ht, _⟩ ↦ ht

/-- `ComplexInductiveTensor E F` is a locally convex real vector space. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ComplexInductiveTensor E F) :=
  .sInf fun _ ⟨_, _, _, _, ht⟩ ↦ ht

/-- Separate continuity of `tmul E F` into `ComplexInductiveTensor E F`. -/
theorem isSeparatelyContinuousBilin_tmul :
    IsSeparatelyContinuousBilin (tmul E F) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [continuous_iff_coinduced_le]
    exact le_sInf fun t ⟨ht1, _, _, _, _⟩ ↦ continuous_iff_coinduced_le.mp (ht1 x)
  · rw [continuous_iff_coinduced_le]
    exact le_sInf fun t ⟨_, ht2, _, _, _⟩ ↦ continuous_iff_coinduced_le.mp (ht2 y)

variable {E F}

/-- **Universal property of `ComplexInductiveTensor`**: a $\mathbb{C}$-linear map out of
$E \otimes_\iota F$ into a locally convex space $G$ is continuous if and only if its associated
bilinear map $(x, y) \mapsto L(x \otimes y)$ is separately continuous. -/
theorem continuous_iff_isSeparatelyContinuousBilin {G : Type*} [AddCommGroup G] [Module ℂ G]
    [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] (L : ComplexInductiveTensor E F →ₗ[ℂ] G) :
    Continuous L ↔ IsSeparatelyContinuousBilin ((tmul E F).compr₂ L) := by
  constructor
  · intro hL
    exact ⟨fun x ↦ hL.comp ((isSeparatelyContinuousBilin_tmul E F).1 x),
           fun y ↦ hL.comp ((isSeparatelyContinuousBilin_tmul E F).2 y)⟩
  · rintro ⟨h1, h2⟩
    rw [continuous_iff_le_induced]
    let tInd := TopologicalSpace.induced L inferInstance
    have : @IsTopologicalAddGroup _ tInd _ := isTopologicalAddGroup_induced (L.restrictScalars ℝ)
    have : @ContinuousSMul ℝ _ _ _ tInd := continuousSMul_induced (L.restrictScalars ℝ)
    have : @LocallyConvexSpace ℝ _ _ _ _ _ tInd := .induced (L.restrictScalars ℝ)
    exact sInf_le ⟨fun x ↦ continuous_induced_rng.mpr (h1 x),
      fun y ↦ continuous_induced_rng.mpr (h2 y), inferInstance, inferInstance, inferInstance⟩

/-- Joint continuity of $\mathbb{C}$-scalar multiplication on `ComplexInductiveTensor E F`. -/
instance instContinuousSMulComplex [ContinuousSMul ℂ E] [ContinuousSMul ℂ F] :
    ContinuousSMul ℂ (ComplexInductiveTensor E F) := by
  let mulI : ComplexInductiveTensor E F →ₗ[ℂ] ComplexInductiveTensor E F :=
    { toFun := fun u ↦ Complex.I • u
      map_add' := fun u v ↦ smul_add _ u v
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_smul, mul_comm] }
  have hmulI : Continuous mulI := by
    rw [continuous_iff_isSeparatelyContinuousBilin mulI]
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hc : Continuous fun z : F ↦ Complex.I • z := continuous_const_smul Complex.I
      have heq : (fun z : F ↦ ((tmul E F).compr₂ mulI) x z) =
          fun z : F ↦ tmul E F x (Complex.I • z) := by
        ext z
        simp only [LinearMap.compr₂_apply, mulI, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
      rw [heq]
      exact ((isSeparatelyContinuousBilin_tmul E F).1 x).comp hc
    · have hc : Continuous fun z : E ↦ Complex.I • z := continuous_const_smul Complex.I
      have heq : (fun z : E ↦ ((tmul E F).compr₂ mulI) z y) =
          fun z : E ↦ tmul E F (Complex.I • z) y := by
        ext z
        simp only [LinearMap.compr₂_apply, mulI, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          LinearMap.smul_apply]
      rw [heq]
      exact ((isSeparatelyContinuousBilin_tmul E F).2 y).comp hc
  refine ⟨?_⟩
  have hreal (r : ℝ) (u : ComplexInductiveTensor E F) : (r : ℂ) • u = r • u := by
    rw [← algebraMap_smul ℂ r u]; rfl
  have hdecomp : (fun p : ℂ × ComplexInductiveTensor E F ↦ p.1 • p.2) =
      fun p ↦ p.1.re • p.2 + p.1.im • mulI p.2 := by
    funext ⟨c, u⟩
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    calc c • u = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • u := by rw [← hc]
      _ = (c.re : ℂ) • u + ((c.im : ℂ) * Complex.I) • u := add_smul _ _ _
      _ = c.re • u + c.im • mulI u := by rw [hreal, mul_smul, hreal]; rfl
  rw [hdecomp]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hmulI.comp continuous_snd))

/-- Lift a separately continuous $\mathbb{C}$-bilinear map $B : E \times F \to G$ to a continuous
$\mathbb{C}$-linear map $E \otimes_\iota F \toL[\mathbb{C}] G$. -/
def liftCLM {G : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G) (hB : IsSeparatelyContinuousBilin B) :
    ComplexInductiveTensor E F →L[ℂ] G :=
  let L : ComplexInductiveTensor E F →ₗ[ℂ] G :=
    (TensorProduct.lift B).comp (equiv E F).toLinearMap
  { toLinearMap := L
    cont := (continuous_iff_isSeparatelyContinuousBilin L).mpr hB }

/-- Evaluation of `liftCLM` on a pure tensor equals $B(x, y)$. -/
theorem liftCLM_tmul {G : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G) (hB : IsSeparatelyContinuousBilin B) (x : E) (y : F) :
    liftCLM B hB (tmul E F x y) = B x y := by
  simp [liftCLM]

/-- **Continuous dual of $E \otimes_\iota F$**: every continuous $\mathbb{C}$-linear functional
$\varphi \in (E \otimes_\iota F)'$ defines a separately continuous bilinear form
$(x, y) \mapsto \varphi(x \otimes y)$ on $E \times F$. -/
theorem isSeparatelyContinuousBilin_of_strongDual
    (φ : StrongDual ℂ (ComplexInductiveTensor E F)) :
    IsSeparatelyContinuousBilin ((tmul E F).compr₂ φ.toLinearMap) :=
  (continuous_iff_isSeparatelyContinuousBilin φ.toLinearMap).mp φ.continuous

end Topology

end ComplexInductiveTensor

end InductiveTensorSpace

namespace ComplexInductiveTensor

/-- Functorial continuous linear map $f \otimes_\iota g : E_1 \otimes_\iota F_1 \toL[\mathbb{C}]
E_2 \otimes_\iota F_2$. -/
def map {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂]
    (f : E₁ →L[ℂ] E₂) (g : F₁ →L[ℂ] F₂) :
    ComplexInductiveTensor E₁ F₁ →L[ℂ] ComplexInductiveTensor E₂ F₂ :=
  let B : E₁ →ₗ[ℂ] F₁ →ₗ[ℂ] ComplexInductiveTensor E₂ F₂ :=
    (LinearMap.lcomp ℂ (ComplexInductiveTensor E₂ F₂) g.toLinearMap).comp
      ((tmul E₂ F₂).comp f.toLinearMap)
  have hB : IsSeparatelyContinuousBilin B :=
    ⟨fun x ↦ ((isSeparatelyContinuousBilin_tmul E₂ F₂).1 (f x)).comp g.continuous,
     fun y ↦ ((isSeparatelyContinuousBilin_tmul E₂ F₂).2 (g y)).comp f.continuous⟩
  liftCLM B hB

/-- Action of `ComplexInductiveTensor.map f g` on a pure tensor. -/
theorem map_tmul {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂]
    (f : E₁ →L[ℂ] E₂) (g : F₁ →L[ℂ] F₂) (x : E₁) (y : F₁) :
    map f g (tmul E₁ F₁ x y) = tmul E₂ F₂ (f x) (g y) := rfl

/-- **Tensor-factor density for inductive tensor products (Hahn–Banach dual argument)**:
if $j : F_1 \toL[\mathbb{C}] F_2$ has dense range, then
$\mathrm{id}_E \otimes_\iota j : E \otimes_\iota F_1 \toL[\mathbb{C}] E \otimes_\iota F_2$
has dense range (and induces an injection on continuous duals). -/
theorem denseRange_map_id_right {E F₁ F₂ : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousSMul ℂ E]
    [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂] [ContinuousSMul ℂ F₂]
    {j : F₁ →L[ℂ] F₂} (hj : DenseRange j) :
    DenseRange (map (ContinuousLinearMap.id ℂ E) j) := by
  rw [denseRange_iff_dual_comp_injective]
  intro φ₁ φ₂ hcomp
  have hdiff : φ₁ - φ₂ = 0 := by
    let B : E →ₗ[ℂ] F₂ →ₗ[ℂ] ℂ := (tmul E F₂).compr₂ (φ₁ - φ₂).toLinearMap
    have hB : IsSeparatelyContinuousBilin B := isSeparatelyContinuousBilin_of_strongDual (φ₁ - φ₂)
    have hB0 : B = 0 := hB.eq_zero_of_comp_denseRange hj fun x y ↦ by
      have hxy := DFunLike.congr_fun hcomp (tmul E F₁ x y)
      simp only [ContinuousLinearMap.comp_apply, map_tmul, ContinuousLinearMap.id_apply] at hxy
      change φ₁ (tmul E F₂ x (j y)) - φ₂ (tmul E F₂ x (j y)) = 0
      rw [hxy, sub_self]
    apply ContinuousLinearMap.coe_inj.mp
    apply linearMap_ext
    intro x y
    simpa [B] using LinearMap.congr_fun (LinearMap.congr_fun hB0 x) y
  exact sub_eq_zero.mp hdiff

end ComplexInductiveTensor

/-! ### Comparison between $E \otimes_\iota F$ and $E \otimes_\pi F$ and projective density -/

section ProjectiveDensity

variable {E F₁ F₂ : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousSub E]
  [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂] [ContinuousSub F₂]

/-- Canonical continuous linear map $E \otimes_\iota F \toL[\mathbb{C}] E \otimes_\pi F$
(the identity on underlying algebraic tensors), reflecting that the inductive tensor topology
is finer than the projective tensor topology. -/
def ComplexInductiveTensor.toProjectiveTensorCLM :
    ComplexInductiveTensor E F₂ →L[ℂ] ProjectiveTensor ℂ E F₂ :=
  let _ : ContinuousSMul ℝ (ProjectiveTensor ℂ E F₂) := IsScalarTower.continuousSMul ℂ
  ComplexInductiveTensor.liftCLM (ProjectiveTensor.tmul ℂ E F₂)
    ⟨fun x ↦ ProjectiveTensor.continuous_tmul_right x,
     fun y ↦ ProjectiveTensor.continuous_tmul_left y⟩

/-- Evaluation of `ComplexInductiveTensor.toProjectiveTensorCLM` on a pure tensor. -/
theorem ComplexInductiveTensor.toProjectiveTensorCLM_tmul (x : E) (y : F₂) :
    ComplexInductiveTensor.toProjectiveTensorCLM (ComplexInductiveTensor.tmul E F₂ x y) =
      ProjectiveTensor.tmul ℂ E F₂ x y := rfl

/-- `ComplexInductiveTensor.toProjectiveTensorCLM` acts as the identity on underlying algebraic
tensors. -/
theorem ComplexInductiveTensor.toProjectiveTensorCLM_toTensorProduct
    (u : ComplexInductiveTensor E F₂) :
    (ComplexInductiveTensor.toProjectiveTensorCLM u).toTensorProduct = u.toTensorProduct := by
  rcases u with ⟨u⟩
  induction u with
  | tmul x y => rfl
  | add u v hu hv =>
    change (ComplexInductiveTensor.toProjectiveTensorCLM
      (ComplexInductiveTensor.mk u + ComplexInductiveTensor.mk v)).toTensorProduct = u + v
    rw [map_add]
    exact congrArg₂ (· + ·) hu hv

/-- The continuous comparison map $E \otimes_\iota F_2 \toL[\mathbb{C}] E \otimes_\pi F_2$ is
surjective. -/
theorem ComplexInductiveTensor.toProjectiveTensorCLM_surjective :
    Function.Surjective
      (ComplexInductiveTensor.toProjectiveTensorCLM (E := E) (F₂ := F₂)) := by
  rintro ⟨u⟩
  exact ⟨⟨u⟩, ProjectiveTensor.ext
    (ComplexInductiveTensor.toProjectiveTensorCLM_toTensorProduct ⟨u⟩)⟩

/-- **Tensor-factor density for projective tensor products**: if $j : F_1 \toL[\mathbb{C}] F_2$
has dense range, then
$\mathrm{id}_E \otimes_\pi j : E \otimes_\pi F_1 \toL[\mathbb{C}] E \otimes_\pi F_2$
has dense range. -/
theorem ProjectiveTensor.denseRange_map_id_right [ContinuousSMul ℂ E] [ContinuousSMul ℂ F₂]
    {j : F₁ →L[ℂ] F₂} (hj : DenseRange j) :
    DenseRange (ProjectiveTensor.map (ContinuousLinearMap.id ℂ E) j) := by
  have hsurj : Function.Surjective
      (ComplexInductiveTensor.toProjectiveTensorCLM (E := E) (F₂ := F₂)) :=
    ComplexInductiveTensor.toProjectiveTensorCLM_surjective
  have hcomp : DenseRange
      ((ComplexInductiveTensor.toProjectiveTensorCLM (E := E) (F₂ := F₂)).comp
        (ComplexInductiveTensor.map (ContinuousLinearMap.id ℂ E) j)) :=
    (hsurj.denseRange).comp (ComplexInductiveTensor.denseRange_map_id_right hj)
      ComplexInductiveTensor.toProjectiveTensorCLM.continuous
  refine hcomp.mono ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨⟨u.toTensorProduct⟩, ?_⟩
  rcases u with ⟨u⟩
  induction u with
  | tmul x y =>
    have h1 : ProjectiveTensor.map (ContinuousLinearMap.id ℂ E) j
        (ProjectiveTensor.tmul ℂ E F₁ x y) = ProjectiveTensor.tmul ℂ E F₂ x (j y) := by
      simp
    have h2 : (ComplexInductiveTensor.toProjectiveTensorCLM (E := E) (F₂ := F₂))
        (ComplexInductiveTensor.map (ContinuousLinearMap.id ℂ E) j
          (ComplexInductiveTensor.tmul E F₁ x y)) =
        ProjectiveTensor.tmul ℂ E F₂ x (j y) := by
      rw [ComplexInductiveTensor.map_tmul, ContinuousLinearMap.id_apply,
        ComplexInductiveTensor.toProjectiveTensorCLM_tmul]
    exact h1.trans h2.symm
  | add u v hu hv =>
    change ProjectiveTensor.map (ContinuousLinearMap.id ℂ E) j
        (ProjectiveTensor.mk u + ProjectiveTensor.mk v) =
      (ComplexInductiveTensor.toProjectiveTensorCLM (E := E) (F₂ := F₂))
        (ComplexInductiveTensor.map (ContinuousLinearMap.id ℂ E) j
          (ComplexInductiveTensor.mk u + ComplexInductiveTensor.mk v))
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hu hv

/-- **Tensor-factor density for completed projective tensor products**: if
$j : F_1 \toL[\mathbb{C}] F_2$ has dense range, then
$\mathrm{id}_E \widehat{\otimes}_\pi j : E \widehat{\otimes}_\pi F_1 \toL[\mathbb{C}]
E \widehat{\otimes}_\pi F_2$ has dense range. -/
theorem CompletedProjectiveTensor.denseRange_map_id_right [ContinuousSMul ℂ E]
    [ContinuousSMul ℂ F₂] {j : F₁ →L[ℂ] F₂} (hj : DenseRange j) :
    DenseRange (CompletedProjectiveTensor.map (ContinuousLinearMap.id ℂ E) j) := by
  have h1 : DenseRange (fun u : ProjectiveTensor ℂ E F₁ ↦
      ((ProjectiveTensor.map (ContinuousLinearMap.id ℂ E) j u : ProjectiveTensor ℂ E F₂) :
        CompletedProjectiveTensor ℂ E F₂)) :=
    (UniformSpace.Completion.denseRange_coe (α := ProjectiveTensor ℂ E F₂)).comp
      (ProjectiveTensor.denseRange_map_id_right hj)
      (UniformSpace.Completion.continuous_coe _)
  refine h1.mono ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨(u : CompletedProjectiveTensor ℂ E F₁), CompletedProjectiveTensor.map_coe _ _ u⟩

end ProjectiveDensity

end LocallyConvex
