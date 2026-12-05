module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.Normed.Crossnorm
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion

/-!
# Uniform and Injective Crossnorms and Completed Tensor Products

Given a `𝕜`-seminorm `α` on `E ⊗[𝕜] F`, this module constructs `TensorProduct.WithCrossnorm α` and
its Hausdorff completion `TensorProduct.CompletedCrossnorm α`, defines Schatten's *uniform
crossnorms* (`TensorProduct.IsUniformCrossnorm`) and *injective uniform crossnorms*
(`TensorProduct.IsInjectiveUniformCrossnorm`), and establishes their completed operator calculus,
exact operator norm, dual slice contractions, sandwich contractions, canonical `≃ₗᵢ` bridges with
`TauCeti.CompletedInjectiveTensor`, `TauCeti.CompletedProjectiveTensor`, and `HilbertTensor`,
quantitative embedding lower bounds, and separating witnesses.

## Main declarations

- `TensorProduct.WithCrossnorm`, `TensorProduct.CompletedCrossnorm`,
  `TensorProduct.CompletedCrossnorm.tmul`, `TensorProduct.IsUniformCrossnorm`,
  `TensorProduct.WithCrossnorm.mapL`, `TensorProduct.CompletedCrossnorm.mapL`,
  `TensorProduct.CompletedCrossnorm.norm_mapL`.
- `TensorProduct.CompletedCrossnorm.tmulRightL`, `TensorProduct.CompletedCrossnorm.tmulLeftL`,
  `TensorProduct.CompletedCrossnorm.tmulRightLi`, `TensorProduct.CompletedCrossnorm.tmulLeftLi`,
  `TensorProduct.CompletedCrossnorm.sliceLeft`, `TensorProduct.CompletedCrossnorm.sliceRight`.
- `TensorProduct.CompletedCrossnorm.fromCompletedProjectiveTensor`,
  `TensorProduct.CompletedCrossnorm.toCompletedInjectiveTensor`,
  `TensorProduct.CompletedCrossnorm.equivCompletedInjectiveTensor`,
  `TensorProduct.CompletedCrossnorm.equivCompletedProjectiveTensor`,
  `TensorProduct.instIsUniformCrossnormNormSeminorm`,
  `TensorProduct.CompletedCrossnorm.equivHilbertTensor`.
- `TensorProduct.IsInjectiveUniformCrossnorm`, `TensorProduct.mul_injectiveSeminorm_le_map`,
  `TensorProduct.IsUniformCrossnorm.mul_le_map_of_hilbert`,
  `TensorProduct.IsInjectiveUniformCrossnorm.of_finiteDimensional`,
  `TensorProduct.CompletedCrossnorm.exists_pos_norm_le_mapL`,
  `TensorProduct.nonUniformReasonableCrossnormFinTwo`,
  `TensorProduct.not_isUniformCrossnorm_nonUniformReasonableCrossnormFinTwo`,
  `TensorProduct.RademacherL1`, `TensorProduct.rademacherL1Map`,
  `TensorProduct.norm_le_sqrt_three_mul_norm_rademacherL1Map`,
  `TensorProduct.rademacherDiagTensor`, `TensorProduct.projectiveSeminorm_rademacherDiagTensor`,
  `TensorProduct.projectiveSeminorm_map_rademacherL1Map_le`.
-/

public section

open UniformSpace TauCeti
open scoped NNReal TensorProduct

namespace TensorProduct

/-! ### Algebraic and Completed Crossnorm Spaces -/

section WithCrossnorm
variable {𝕜 E F : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The algebraic tensor product `E ⊗[𝕜] F` endowed with a `𝕜`-seminorm `α`. -/
structure WithCrossnorm (α : Seminorm 𝕜 (E ⊗[𝕜] F)) where
  /-- The underlying element of the algebraic tensor product `E ⊗[𝕜] F`. -/
  toTensorProduct : E ⊗[𝕜] F

namespace WithCrossnorm
variable (α : Seminorm 𝕜 (E ⊗[𝕜] F))
/-- Equivalence forgetting the `WithCrossnorm` wrapper. -/
def equiv : WithCrossnorm α ≃ E ⊗[𝕜] F := ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `WithCrossnorm α` pulled back from `E ⊗[𝕜] F`. -/
instance instAddCommGroup : AddCommGroup (WithCrossnorm α) := (equiv α).addCommGroup

/-- Additive equivalence between `WithCrossnorm α` and `E ⊗[𝕜] F`. -/
def addEquiv : WithCrossnorm α ≃+ E ⊗[𝕜] F := { equiv α with map_add' := fun _ _ ↦ rfl }

/-- `𝕜`-module structure on `WithCrossnorm α` pulled back from `E ⊗[𝕜] F`. -/
instance instModule : Module 𝕜 (WithCrossnorm α) := (addEquiv α).module 𝕜

/-- `𝕜`-linear equivalence between `WithCrossnorm α` and `E ⊗[𝕜] F`. -/
def linearEquiv : WithCrossnorm α ≃ₗ[𝕜] E ⊗[𝕜] F := { addEquiv α with map_smul' := fun _ _ ↦ rfl }
variable {α}
@[simp, grind =] lemma equiv_apply (u : WithCrossnorm α) : equiv α u = u.toTensorProduct := (rfl)

@[simp, grind =] lemma equiv_symm_apply (u : E ⊗[𝕜] F) : (equiv α).symm u = mk u := (rfl)

@[simp, grind =] lemma addEquiv_apply (u) : addEquiv α u = u.toTensorProduct := (rfl)

@[simp, grind =] lemma addEquiv_symm_apply (u : E ⊗[𝕜] F) : (addEquiv α).symm u = mk u := (rfl)

@[simp, grind =] lemma linearEquiv_apply (u) : linearEquiv α u = u.toTensorProduct := (rfl)

@[simp, grind =] lemma linearEquiv_symm_apply (u : E ⊗[𝕜] F) : (linearEquiv α).symm u = ⟨u⟩ := (rfl)

@[simp] lemma toTensorProduct_smul (c : 𝕜) (u : WithCrossnorm α) :
    (c • u).toTensorProduct = c • u.toTensorProduct := (rfl)

@[simp] lemma mk_zero : (mk 0 : WithCrossnorm α) = 0 := (rfl)

@[simp] lemma mk_add (u v : E ⊗[𝕜] F) : (mk (u + v) : WithCrossnorm α) = mk u + mk v := (rfl)

@[simp] lemma mk_smul (c : 𝕜) (u : E ⊗[𝕜] F) : (mk (c • u) : WithCrossnorm α) = c • mk u := (rfl)

/-- Two elements of `WithCrossnorm α` are equal when their underlying tensors coincide. -/
@[ext] theorem ext {u v : WithCrossnorm α} (h : u.toTensorProduct = v.toTensorProduct) : u = v :=
  (equiv α).injective h

/-- Seminormed additive group structure on `WithCrossnorm α` with `‖u‖ = α u.toTensorProduct`. -/
noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup (WithCrossnorm α) :=
  AddGroupSeminorm.toSeminormedAddCommGroup (α.comp (linearEquiv α).toLinearMap).toAddGroupSeminorm

/-- The norm on `WithCrossnorm α` evaluates `α` on the underlying algebraic tensor. -/
theorem norm_def (u : WithCrossnorm α) : ‖u‖ = α u.toTensorProduct := (rfl)

/-- Normed `𝕜`-space structure on `WithCrossnorm α`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (WithCrossnorm α) where
  norm_smul_le c u := by
    simp only [norm_def, toTensorProduct_smul]; exact (map_smul_eq_mul α c u.toTensorProduct).le

/-- Continuous linear maps out of `WithCrossnorm α` are determined on wrapped pure tensors. -/
@[ext] theorem continuousLinearMap_ext {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    [TopologicalSpace M] {f g : WithCrossnorm α →L[𝕜] M}
    (h : ∀ (x : E) (y : F), f ⟨x ⊗ₜ y⟩ = g ⟨x ⊗ₜ y⟩) : f = g := by
  ext ⟨u⟩; exact _root_.TensorProduct.inductionOn u h fun _ _ hu hv ↦ by simp [mk_add, hu, hv]

private lemma subsingleton_of_tmul_zero
    (h : ∀ (x : E) (y : F), (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = 0) : Subsingleton (WithCrossnorm α) :=
  ⟨fun u v ↦ by
    have hz (w : E ⊗[𝕜] F) : w = 0 := _root_.TensorProduct.inductionOn w h
      fun _ _ ha hb ↦ by rw [ha, hb, add_zero]
    exact ext ((hz u.toTensorProduct).trans (hz v.toTensorProduct).symm)⟩

/-- `WithCrossnorm α` is a subsingleton whenever the left factor `E` is a subsingleton. -/
instance instSubsingletonLeft [Subsingleton E] : Subsingleton (WithCrossnorm α) :=
  subsingleton_of_tmul_zero fun x _ ↦ by rw [Subsingleton.elim x 0, zero_tmul]

/-- `WithCrossnorm α` is a subsingleton whenever the right factor `F` is a subsingleton. -/
instance instSubsingletonRight [Subsingleton F] : Subsingleton (WithCrossnorm α) :=
  subsingleton_of_tmul_zero fun _ y ↦ by rw [Subsingleton.elim y 0, tmul_zero]
end WithCrossnorm

/-- The Hausdorff uniform completion `E ⊗̂_α F` of `WithCrossnorm α`. -/
abbrev CompletedCrossnorm (α : Seminorm 𝕜 (E ⊗[𝕜] F)) : Type _ := Completion (WithCrossnorm α)

namespace CompletedCrossnorm
private lemma subsingleton_of_withCrossnorm {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    [Subsingleton (WithCrossnorm α)] : Subsingleton (CompletedCrossnorm α) :=
  ⟨fun w₁ w₂ ↦ Completion.induction_on₂ w₁ w₂
    (isClosed_eq continuous_fst continuous_snd) fun u v ↦ by rw [Subsingleton.elim u v]⟩

/-- `CompletedCrossnorm α` is a subsingleton whenever the left factor `E` is a subsingleton. -/
instance instSubsingletonLeft {α : Seminorm 𝕜 (E ⊗[𝕜] F)} [Subsingleton E] :
    Subsingleton (CompletedCrossnorm α) := subsingleton_of_withCrossnorm

/-- `CompletedCrossnorm α` is a subsingleton whenever the right factor `F` is a subsingleton. -/
instance instSubsingletonRight {α : Seminorm 𝕜 (E ⊗[𝕜] F)} [Subsingleton F] :
    Subsingleton (CompletedCrossnorm α) := subsingleton_of_withCrossnorm
variable (α : Seminorm 𝕜 (E ⊗[𝕜] F))
/-- Completed pure tensor `x ⊗̂_α y` in `CompletedCrossnorm α`. -/
noncomputable def tmul (x : E) (y : F) : CompletedCrossnorm α := ((⟨x ⊗ₜ y⟩ : WithCrossnorm α))

lemma tmul_def (x : E) (y : F) : tmul α x y = ((⟨x ⊗ₜ y⟩ : WithCrossnorm α)) := (rfl)

/-- The norm of `tmul α x y` equals `α (x ⊗ₜ y)`. -/
theorem norm_tmul_eq_apply (x : E) (y : F) : ‖tmul α x y‖ = α (x ⊗ₜ y) := by
  rw [tmul_def, Completion.norm_coe, WithCrossnorm.norm_def]

@[simp, grind =] lemma tmul_zero (x : E) : tmul α x (0 : F) = 0 := by simp [tmul_def]

@[simp, grind =] lemma zero_tmul (y : F) : tmul α (0 : E) y = 0 := by simp [tmul_def]

@[simp, grind =] lemma tmul_add (x) (y₁ y₂) : tmul α x (y₁ + y₂) = tmul α x y₁ + tmul α x y₂ := by
  simp only [tmul_def, _root_.TensorProduct.tmul_add, WithCrossnorm.mk_add, Completion.coe_add]

@[simp, grind =] lemma add_tmul (x₁ x₂) (y) : tmul α (x₁ + x₂) y = tmul α x₁ y + tmul α x₂ y := by
  simp only [tmul_def, _root_.TensorProduct.add_tmul, WithCrossnorm.mk_add, Completion.coe_add]

/-- Scalar multiplication balances across the two factors of `CompletedCrossnorm.tmul`. -/
theorem smul_tmul (c : 𝕜) (x : E) (y : F) : tmul α (c • x) y = tmul α x (c • y) := by
  simp only [tmul_def, _root_.TensorProduct.smul_tmul]

@[simp, grind =] lemma tmul_smul (c : 𝕜) (x : E) (y : F) : tmul α x (c • y) = c • tmul α x y := by
  simp only [tmul_def, _root_.TensorProduct.tmul_smul, WithCrossnorm.mk_smul, Completion.coe_smul]

@[simp, grind =] lemma smul_tmul' (c : 𝕜) (x : E) (y : F) : tmul α (c • x) y = c • tmul α x y := by
  rw [smul_tmul, tmul_smul]

@[simp, grind =] lemma tmul_neg (x : E) (y : F) : tmul α x (-y) = -tmul α x y := by
  simpa using tmul_smul α (-1 : 𝕜) x y

@[simp, grind =] lemma neg_tmul (x : E) (y : F) : tmul α (-x) y = -tmul α x y := by
  simpa using smul_tmul' α (-1 : 𝕜) x y

@[simp, grind =] lemma tmul_sub (x) (y₁ y₂) : tmul α x (y₁ - y₂) = tmul α x y₁ - tmul α x y₂ := by
  rw [sub_eq_add_neg, tmul_add, tmul_neg, ← sub_eq_add_neg]

@[simp, grind =] lemma sub_tmul (x₁ x₂) (y) : tmul α (x₁ - x₂) y = tmul α x₁ y - tmul α x₂ y := by
  rw [sub_eq_add_neg, add_tmul, neg_tmul, ← sub_eq_add_neg]

/-- The topological closure of the `𝕜`-span of completed pure tensors is the whole space. -/
theorem topologicalClosure_span_tmul : (Submodule.span 𝕜
    {z : CompletedCrossnorm α | ∃ (x : E) (y : F), tmul α x y = z}).topologicalClosure = ⊤ := by
  let S := (Submodule.span 𝕜
    {z : CompletedCrossnorm α | ∃ (x : E) (y : F), tmul α x y = z}).topologicalClosure
  rw [eq_top_iff]; intro w _; refine Completion.induction_on w
    (Submodule.isClosed_topologicalClosure _) fun ⟨u⟩ ↦ _root_.TensorProduct.inductionOn u
      (fun x y ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, y, rfl⟩))
      fun _ _ ha hb ↦ by rw [WithCrossnorm.mk_add, Completion.coe_add]; exact S.add_mem ha hb

/-- The `𝕜`-linear span of completed pure tensors is dense in `CompletedCrossnorm α`. -/
theorem dense_span_tmul : Dense (Submodule.span 𝕜
    {z : CompletedCrossnorm α | ∃ (x : E) (y : F), tmul α x y = z} : Set (CompletedCrossnorm α)) :=
  by rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, topologicalClosure_span_tmul,
    Submodule.top_coe]
variable {α}
/-- Continuous linear maps from `CompletedCrossnorm α` into a T2 space are determined on `tmul`. -/
@[ext] theorem continuousLinearMap_ext {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    [TopologicalSpace M] [T2Space M] {f g : CompletedCrossnorm α →L[𝕜] M}
    (h : ∀ (x : E) (y : F), f (tmul α x y) = g (tmul α x y)) : f = g := by
  have h0 : f ∘L Completion.toComplL = g ∘L Completion.toComplL :=
    WithCrossnorm.continuousLinearMap_ext fun x y ↦ by simpa [tmul_def] using h x y
  exact DFunLike.coe_injective <| Completion.ext f.continuous g.continuous fun u ↦ by
    simpa using congr($h0 u)
end CompletedCrossnorm
end WithCrossnorm

/-! ### Uniform Crossnorms and Completed Tensor Operators -/

section UniformCrossnorm
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Uniform crossnorm mixin: reasonable crossnorm with `α (map A B u) ≤ ‖A‖ * ‖B‖ * α u`. -/
class IsUniformCrossnorm (α : Seminorm 𝕜 (E ⊗[𝕜] F)) : Prop where
  /-- A uniform crossnorm is a reasonable crossnorm. -/
  isReasonableCrossnorm : IsReasonableCrossnorm α
  /-- Uniform operator bound `α ((A ⊗ B) u) ≤ ‖A‖ * ‖B‖ * α u` for endomorphisms `A` and `B`. -/
  map_le : ∀ (A : E →L[𝕜] E) (B : F →L[𝕜] F) (u : E ⊗[𝕜] F),
    α (_root_.TensorProduct.map A.toLinearMap B.toLinearMap u) ≤ ‖A‖ * ‖B‖ * α u

@[grind =] lemma isUniformCrossnorm_iff {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    IsUniformCrossnorm α ↔ IsReasonableCrossnorm α ∧ ∀ (A : E →L[𝕜] E) (B : F →L[𝕜] F)
      (u : E ⊗[𝕜] F), α (_root_.TensorProduct.map A.toLinearMap B.toLinearMap u) ≤
        ‖A‖ * ‖B‖ * α u := ⟨fun h ↦ ⟨h.isReasonableCrossnorm, h.map_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace WithCrossnorm
variable (α : Seminorm 𝕜 (E ⊗[𝕜] F)) [IsUniformCrossnorm α]
/-- The bounded linear endomorphism `(A ⊗ B)_α` on `WithCrossnorm α` induced by `A` and `B`. -/
noncomputable def mapL (A : E →L[𝕜] E) (B : F →L[𝕜] F) : WithCrossnorm α →L[𝕜] WithCrossnorm α :=
  LinearMap.mkContinuous ((linearEquiv α).symm.toLinearMap ∘ₗ
    _root_.TensorProduct.map A.toLinearMap B.toLinearMap ∘ₗ (linearEquiv α).toLinearMap)
    (‖A‖ * ‖B‖) fun u ↦ by
      simpa [norm_def] using IsUniformCrossnorm.map_le (α := α) A B u.toTensorProduct

@[simp, grind =] lemma mapL_apply (A : E →L[𝕜] E) (B : F →L[𝕜] F) (u : WithCrossnorm α) :
    mapL α A B u = ⟨_root_.TensorProduct.map A.toLinearMap B.toLinearMap u.toTensorProduct⟩ := (rfl)

/-- On wrapped pure tensors, `WithCrossnorm.mapL α A B` sends `⟨x ⊗ₜ y⟩` to `⟨A x ⊗ₜ B y⟩`. -/
theorem mapL_tmul (A : E →L[𝕜] E) (B : F →L[𝕜] F) (x : E) (y : F) :
    mapL α A B ⟨x ⊗ₜ y⟩ = ⟨A x ⊗ₜ B y⟩ := by simp

/-- Submultiplicative operator-norm bound `‖WithCrossnorm.mapL α A B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_mapL_le (A : E →L[𝕜] E) (B : F →L[𝕜] F) : ‖mapL α A B‖ ≤ ‖A‖ * ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _
end WithCrossnorm

namespace CompletedCrossnorm
variable (α : Seminorm 𝕜 (E ⊗[𝕜] F)) [IsUniformCrossnorm α]
/-- The completed tensor product operator `A ⊗̂_α B` on `CompletedCrossnorm α`. -/
noncomputable def mapL (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    CompletedCrossnorm α →L[𝕜] CompletedCrossnorm α := (WithCrossnorm.mapL α A B).completion

lemma mapL_def (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    mapL α A B = (WithCrossnorm.mapL α A B).completion := (rfl)

@[simp] lemma mapL_coe (A : E →L[𝕜] E) (B : F →L[𝕜] F) (u : WithCrossnorm α) :
    mapL α A B u = WithCrossnorm.mapL α A B u := ContinuousLinearMap.completion_apply_coe _ u

@[simp, grind =] lemma mapL_tmul (A : E →L[𝕜] E) (B : F →L[𝕜] F) (x : E) (y : F) :
    mapL α A B (tmul α x y) = tmul α (A x) (B y) := by
  rw [tmul_def, mapL_coe, WithCrossnorm.mapL_tmul, ← tmul_def]

/-- Submultiplicative operator-norm bound `‖CompletedCrossnorm.mapL α A B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_mapL_le (A : E →L[𝕜] E) (B : F →L[𝕜] F) : ‖mapL α A B‖ ≤ ‖A‖ * ‖B‖ :=
  (ContinuousLinearMap.norm_completion _).trans_le (WithCrossnorm.norm_mapL_le α A B)

/-- Completed tensor product of identity operators is the identity operator. -/
@[simp, grind =] theorem mapL_id : mapL α (.id 𝕜 E) (.id 𝕜 F) = .id 𝕜 (CompletedCrossnorm α) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Multiplicative-unit form of `CompletedCrossnorm.mapL_id`: `mapL α 1 1 = 1`. -/
@[simp] theorem mapL_one : mapL α (1 : E →L[𝕜] E) (1 : F →L[𝕜] F) = 1 := mapL_id α

/-- Functoriality of `CompletedCrossnorm.mapL` under operator composition. -/
theorem mapL_comp (A₁ A₂ : E →L[𝕜] E) (B₁ B₂ : F →L[𝕜] F) :
    mapL α (A₁ ∘L A₂) (B₁ ∘L B₂) = mapL α A₁ B₁ ∘L mapL α A₂ B₂ :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Multiplicative form of `CompletedCrossnorm.mapL_comp` for endomorphisms. -/
theorem mapL_mul (A₁ A₂ : E →L[𝕜] E) (B₁ B₂ : F →L[𝕜] F) :
    mapL α (A₁ * A₂) (B₁ * B₂) = mapL α A₁ B₁ * mapL α A₂ B₂ := mapL_comp α A₁ A₂ B₁ B₂

/-- Compatibility of `CompletedCrossnorm.mapL` with natural-number operator powers. -/
theorem mapL_pow (A : E →L[𝕜] E) (B : F →L[𝕜] F) (n : ℕ) :
    mapL α (A ^ n) (B ^ n) = mapL α A B ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, pow_succ, mapL_mul, ih]

@[simp, grind =] lemma mapL_zero_left (B : F →L[𝕜] F) : mapL α (0 : E →L[𝕜] E) B = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp, grind =] lemma mapL_zero_right (A : E →L[𝕜] E) : mapL α A (0 : F →L[𝕜] F) = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Left additivity of `CompletedCrossnorm.mapL`. -/
theorem mapL_add_left (A₁ A₂ : E →L[𝕜] E) (B : F →L[𝕜] F) :
    mapL α (A₁ + A₂) B = mapL α A₁ B + mapL α A₂ B := continuousLinearMap_ext fun _ _ ↦ by simp

/-- Right additivity of `CompletedCrossnorm.mapL`. -/
theorem mapL_add_right (A : E →L[𝕜] E) (B₁ B₂ : F →L[𝕜] F) :
    mapL α A (B₁ + B₂) = mapL α A B₁ + mapL α A B₂ := continuousLinearMap_ext fun _ _ ↦ by simp

@[simp, grind =] lemma mapL_neg_left (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    mapL α (-A) B = -mapL α A B := continuousLinearMap_ext fun _ _ ↦ by simp

@[simp, grind =] lemma mapL_neg_right (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    mapL α A (-B) = -mapL α A B := continuousLinearMap_ext fun _ _ ↦ by simp

/-- Left subtraction compatibility of `CompletedCrossnorm.mapL`. -/
theorem mapL_sub_left (A₁ A₂ : E →L[𝕜] E) (B : F →L[𝕜] F) :
    mapL α (A₁ - A₂) B = mapL α A₁ B - mapL α A₂ B := continuousLinearMap_ext fun _ _ ↦ by simp

/-- Right subtraction compatibility of `CompletedCrossnorm.mapL`. -/
theorem mapL_sub_right (A : E →L[𝕜] E) (B₁ B₂ : F →L[𝕜] F) :
    mapL α A (B₁ - B₂) = mapL α A B₁ - mapL α A B₂ := continuousLinearMap_ext fun _ _ ↦ by simp

/-- Left scalar homogeneity of `CompletedCrossnorm.mapL`. -/
theorem mapL_smul_left (c : 𝕜) (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    mapL α (c • A) B = c • mapL α A B := continuousLinearMap_ext fun _ _ ↦ by simp

/-- Right scalar homogeneity of `CompletedCrossnorm.mapL`. -/
theorem mapL_smul_right (c : 𝕜) (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    mapL α A (c • B) = c • mapL α A B := continuousLinearMap_ext fun _ _ ↦ by simp
end CompletedCrossnorm

/-- Commuting factor endomorphisms induce commuting completed tensor product operators. -/
theorem _root_.Commute.completedCrossnormMapL {α : Seminorm 𝕜 (E ⊗[𝕜] F)} [IsUniformCrossnorm α]
    {A₁ A₂ : E →L[𝕜] E} {B₁ B₂ : F →L[𝕜] F} (hA : Commute A₁ A₂) (hB : Commute B₁ B₂) :
    Commute (CompletedCrossnorm.mapL α A₁ B₁) (CompletedCrossnorm.mapL α A₂ B₂) := by
  rw [Commute, SemiconjBy, ← CompletedCrossnorm.mapL_mul, ← CompletedCrossnorm.mapL_mul,
    hA.eq, hB.eq]
end UniformCrossnorm

/-! ### Pure-Tensor Insertion Maps, Exact Operator Norm, and Slice Contractions -/

section UniformCrossnormRCLikeSeminormed
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  (α : Seminorm 𝕜 (E ⊗[𝕜] F)) [IsUniformCrossnorm α]
@[simp, grind =] lemma WithCrossnorm.norm_mk_tmul (x : E) (y : F) :
    ‖(⟨x ⊗ₜ y⟩ : WithCrossnorm α)‖ = ‖x‖ * ‖y‖ :=
  (WithCrossnorm.norm_def _).trans <| (IsUniformCrossnorm.isReasonableCrossnorm (α := α)).tmul x y

/-- Over `ℝ` or `ℂ`, the norm of `tmul α x y` under a uniform crossnorm equals `‖x‖ * ‖y‖`. -/
@[simp, grind =] theorem CompletedCrossnorm.norm_tmul (x : E) (y : F) :
    ‖CompletedCrossnorm.tmul α x y‖ = ‖x‖ * ‖y‖ := by
  rw [CompletedCrossnorm.norm_tmul_eq_apply,
    (IsUniformCrossnorm.isReasonableCrossnorm (α := α)).tmul]

namespace CompletedCrossnorm
/-- Bounded right pure-tensor insertion map `y ↦ tmul α x y`. -/
noncomputable def tmulRightL (x : E) : F →L[𝕜] CompletedCrossnorm α :=
  LinearMap.mkContinuous ⟨⟨fun y ↦ tmul α x y, tmul_add α x⟩, fun c y ↦ tmul_smul α c x y⟩
    ‖x‖ fun _ ↦ by simp

@[simp, grind =] lemma tmulRightL_apply (x : E) (y : F) : tmulRightL α x y = tmul α x y := (rfl)

/-- Operator-norm bound `‖tmulRightL α x‖ ≤ ‖x‖`. -/
theorem norm_tmulRightL_le (x : E) : ‖tmulRightL α x‖ ≤ ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _

/-- Bounded left pure-tensor insertion map `x ↦ tmul α x y`. -/
noncomputable def tmulLeftL (y : F) : E →L[𝕜] CompletedCrossnorm α :=
  LinearMap.mkContinuous
    ⟨⟨fun x ↦ tmul α x y, fun x₁ x₂ ↦ add_tmul α x₁ x₂ y⟩, fun c x ↦ smul_tmul' α c x y⟩
    ‖y‖ fun _ ↦ by simp [mul_comm]

@[simp, grind =] lemma tmulLeftL_apply (y : F) (x : E) : tmulLeftL α y x = tmul α x y := (rfl)

/-- Operator-norm bound `‖tmulLeftL α y‖ ≤ ‖y‖`. -/
theorem norm_tmulLeftL_le (y : F) : ‖tmulLeftL α y‖ ≤ ‖y‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _

/-- Unit-vector right pure-tensor isometric embedding `y ↦ tmul α x y` when `‖x‖ = 1`. -/
noncomputable def tmulRightLi {x : E} (hx : ‖x‖ = 1) : F →ₗᵢ[𝕜] CompletedCrossnorm α :=
  { (tmulRightL α x).toLinearMap with norm_map' := fun _ ↦ by simp [hx] }

@[simp, grind =] lemma tmulRightLi_apply {x : E} (hx : ‖x‖ = 1) (y : F) :
    tmulRightLi α hx y = tmul α x y := (rfl)

/-- Unit-vector left pure-tensor isometric embedding `x ↦ tmul α x y` when `‖y‖ = 1`. -/
noncomputable def tmulLeftLi {y : F} (hy : ‖y‖ = 1) : E →ₗᵢ[𝕜] CompletedCrossnorm α :=
  { (tmulLeftL α y).toLinearMap with norm_map' := fun _ ↦ by simp [hy] }

@[simp, grind =] lemma tmulLeftLi_apply {y : F} (hy : ‖y‖ = 1) (x : E) :
    tmulLeftLi α hy x = tmul α x y := (rfl)
end CompletedCrossnorm
end UniformCrossnormRCLikeSeminormed

section UniformCrossnormRCLikeNormed
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (α : Seminorm 𝕜 (E ⊗[𝕜] F)) [IsUniformCrossnorm α]

/-- Over `ℝ` or `ℂ`, uniform crossnorms on normed spaces induce `NormedAddCommGroup`. -/
noncomputable instance WithCrossnorm.instNormedAddCommGroup :
    NormedAddCommGroup (WithCrossnorm α) :=
  NormedAddCommGroup.ofSeparation fun _ hu ↦ (WithCrossnorm.linearEquiv α).map_eq_zero_iff.1 <|
    (IsUniformCrossnorm.isReasonableCrossnorm (α := α)).eq_zero_iff.1 hu

namespace WithCrossnorm
/-- Algebraic left slice contraction `R_g⁰ : WithCrossnorm α →L[𝕜] E` (`⟨x ⊗ₜ y⟩ ↦ g y • x`). -/
noncomputable def sliceLeft (g : StrongDual 𝕜 F) : WithCrossnorm α →L[𝕜] E :=
  LinearMap.mkContinuous ((ContinuousLinearMap.apply 𝕜 E g).toLinearMap ∘ₗ contractStrongDual 𝕜 F E
    ∘ₗ (_root_.TensorProduct.comm 𝕜 E F).toLinearMap ∘ₗ (linearEquiv α).toLinearMap) ‖g‖ fun u ↦ by
      have h := norm_contractStrongDual_apply_le (_root_.TensorProduct.comm 𝕜 E F u.toTensorProduct)
        g
      rw [injectiveSeminorm_comm] at h
      exact (h.trans <| mul_le_mul_of_nonneg_right
        ((IsUniformCrossnorm.isReasonableCrossnorm (α := α)).injectiveSeminorm_le _)
        (norm_nonneg g)).trans_eq (by rw [mul_comm, norm_def])

@[grind =] lemma sliceLeft_apply (g : StrongDual 𝕜 F) (u : WithCrossnorm α) :
    sliceLeft α g u =
      contractStrongDual 𝕜 F E (_root_.TensorProduct.comm 𝕜 E F u.toTensorProduct) g := (rfl)

@[simp, grind =] lemma sliceLeft_tmul (g : StrongDual 𝕜 F) (x : E) (y : F) :
    sliceLeft α g ⟨x ⊗ₜ y⟩ = g y • x := by simp [sliceLeft_apply]

/-- Operator-norm bound `‖WithCrossnorm.sliceLeft α g‖ ≤ ‖g‖`. -/
theorem norm_sliceLeft_le (g : StrongDual 𝕜 F) : ‖sliceLeft α g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Algebraic right slice contraction `L_f⁰ : WithCrossnorm α →L[𝕜] F` (`⟨x ⊗ₜ y⟩ ↦ f x • y`). -/
noncomputable def sliceRight (f : StrongDual 𝕜 E) : WithCrossnorm α →L[𝕜] F :=
  LinearMap.mkContinuous ((ContinuousLinearMap.apply 𝕜 F f).toLinearMap ∘ₗ
    contractStrongDual 𝕜 E F ∘ₗ (linearEquiv α).toLinearMap) ‖f‖ fun u ↦
      ((norm_contractStrongDual_apply_le u.toTensorProduct f).trans <| mul_le_mul_of_nonneg_right
        ((IsUniformCrossnorm.isReasonableCrossnorm (α := α)).injectiveSeminorm_le _)
        (norm_nonneg f)).trans_eq (by rw [mul_comm, norm_def])

@[grind =] lemma sliceRight_apply (f : StrongDual 𝕜 E) (u : WithCrossnorm α) :
    sliceRight α f u = contractStrongDual 𝕜 E F u.toTensorProduct f := (rfl)

@[simp, grind =] lemma sliceRight_tmul (f : StrongDual 𝕜 E) (x : E) (y : F) :
    sliceRight α f ⟨x ⊗ₜ y⟩ = f x • y := by simp [sliceRight_apply]

/-- Operator-norm bound `‖WithCrossnorm.sliceRight α f‖ ≤ ‖f‖`. -/
theorem norm_sliceRight_le (f : StrongDual 𝕜 E) : ‖sliceRight α f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _
end WithCrossnorm

namespace CompletedCrossnorm
/-- `CompletedCrossnorm α` is nontrivial whenever `E` and `F` are nontrivial normed spaces. -/
instance instNontrivial [Nontrivial E] [Nontrivial F] : Nontrivial (CompletedCrossnorm α) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E); obtain ⟨y, hy⟩ := exists_ne (0 : F)
  refine ⟨⟨tmul α x y, 0, fun h ↦ ?_⟩⟩; have hnorm : ‖tmul α x y‖ = 0 := by simp [h]
  rw [norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hnorm; exact hnorm.elim hx hy

/-- Exact operator norm `‖tmulRightL α x‖ = ‖x‖` when `F` is nontrivial. -/
@[simp] theorem norm_tmulRightL [Nontrivial F] (x : E) : ‖tmulRightL α x‖ = ‖x‖ := by
  refine le_antisymm (norm_tmulRightL_le α x) ?_; obtain ⟨y, hy⟩ := exists_ne (0 : F)
  exact le_of_mul_le_mul_right (by simpa [norm_tmul] using (tmulRightL α x).le_opNorm y)
    (norm_pos_iff.2 hy)

/-- Exact operator norm `‖tmulLeftL α y‖ = ‖y‖` when `E` is nontrivial. -/
@[simp] theorem norm_tmulLeftL [Nontrivial E] (y : F) : ‖tmulLeftL α y‖ = ‖y‖ := by
  refine le_antisymm (norm_tmulLeftL_le α y) ?_; obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact le_of_mul_le_mul_left (by simpa [norm_tmul, mul_comm] using (tmulLeftL α y).le_opNorm x)
    (norm_pos_iff.2 hx)

/-- Exact operator norm `‖mapL α A B‖ = ‖A‖ * ‖B‖` on `CompletedCrossnorm α` over `ℝ` or `ℂ`. -/
@[simp, grind =] theorem norm_mapL (A : E →L[𝕜] E) (B : F →L[𝕜] F) : ‖mapL α A B‖ = ‖A‖ * ‖B‖ := by
  refine le_antisymm (norm_mapL_le α A B) ?_
  have hpt (x : E) (y : F) : ‖A x‖ * ‖B y‖ ≤ ‖mapL α A B‖ * ‖x‖ * ‖y‖ := by
    simpa only [mapL_tmul, norm_tmul, mul_assoc] using (mapL α A B).le_opNorm (tmul α x y)
  have hy (y : F) : ‖A‖ * ‖B y‖ ≤ ‖mapL α A B‖ * ‖y‖ := by
    rcases (norm_nonneg (B y)).eq_or_lt with hBy | hBy
    · rw [← hBy, mul_zero]; positivity
    · rw [← le_div_iff₀ hBy]; refine A.opNorm_le_bound (by positivity) fun x ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hBy]; linarith [hpt x y]
  rcases (norm_nonneg A).eq_or_lt with hA | hA
  · rw [← hA, zero_mul]; exact norm_nonneg _
  · rw [mul_comm, ← le_div_iff₀ hA]; refine B.opNorm_le_bound (by positivity) fun y ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]; linarith [hy y]

/-- Completed left slice contraction `R_g : CompletedCrossnorm α →L[𝕜] E` when `E` is complete. -/
noncomputable def sliceLeft [CompleteSpace E] (g : StrongDual 𝕜 F) :
    CompletedCrossnorm α →L[𝕜] E := (WithCrossnorm.sliceLeft α g).fromCompletion

@[simp, grind =] lemma sliceLeft_tmul [CompleteSpace E] (g : StrongDual 𝕜 F) (x : E) (y : F) :
    sliceLeft α g (tmul α x y) = g y • x := by simp [sliceLeft, tmul_def]

/-- Operator-norm bound `‖CompletedCrossnorm.sliceLeft α g‖ ≤ ‖g‖`. -/
theorem norm_sliceLeft_le [CompleteSpace E] (g : StrongDual 𝕜 F) : ‖sliceLeft α g‖ ≤ ‖g‖ :=
  (ContinuousLinearMap.norm_fromCompletion _).trans_le (WithCrossnorm.norm_sliceLeft_le α g)

/-- Equivariance of `CompletedCrossnorm.sliceLeft` with respect to `CompletedCrossnorm.mapL`. -/
theorem sliceLeft_mapL [CompleteSpace E] (g : StrongDual 𝕜 F) (A : E →L[𝕜] E) (B : F →L[𝕜] F)
    (w : CompletedCrossnorm α) : sliceLeft α g (mapL α A B w) = A (sliceLeft α (g.comp B) w) :=
  DFunLike.congr_fun (continuousLinearMap_ext fun _ _ ↦ by simp :
    (sliceLeft α g).comp (mapL α A B) = A.comp (sliceLeft α (g.comp B))) w

/-- Completed right slice contraction `L_f : CompletedCrossnorm α →L[𝕜] F` when `F` is complete. -/
noncomputable def sliceRight [CompleteSpace F] (f : StrongDual 𝕜 E) :
    CompletedCrossnorm α →L[𝕜] F := (WithCrossnorm.sliceRight α f).fromCompletion

@[simp, grind =] lemma sliceRight_tmul [CompleteSpace F] (f : StrongDual 𝕜 E) (x : E) (y : F) :
    sliceRight α f (tmul α x y) = f x • y := by simp [sliceRight, tmul_def]

/-- Operator-norm bound `‖CompletedCrossnorm.sliceRight α f‖ ≤ ‖f‖`. -/
theorem norm_sliceRight_le [CompleteSpace F] (f : StrongDual 𝕜 E) : ‖sliceRight α f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.norm_fromCompletion _).trans_le (WithCrossnorm.norm_sliceRight_le α f)

/-- Equivariance of `CompletedCrossnorm.sliceRight` with respect to `CompletedCrossnorm.mapL`. -/
theorem sliceRight_mapL [CompleteSpace F] (f : StrongDual 𝕜 E) (A : E →L[𝕜] E) (B : F →L[𝕜] F)
    (w : CompletedCrossnorm α) : sliceRight α f (mapL α A B w) = B (sliceRight α (f.comp A) w) :=
  DFunLike.congr_fun (continuousLinearMap_ext fun _ _ ↦ by simp :
    (sliceRight α f).comp (mapL α A B) = B.comp (sliceRight α (f.comp A))) w

/-- Transpose compatibility `f (sliceLeft α g w) = g (sliceRight α f w)` on complete factors. -/
theorem apply_sliceLeft_eq_apply_sliceRight [CompleteSpace E] [CompleteSpace F]
    (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) (w : CompletedCrossnorm α) :
    f (sliceLeft α g w) = g (sliceRight α f w) :=
  DFunLike.congr_fun (continuousLinearMap_ext fun _ _ ↦ by simp [mul_comm] :
    f.comp (sliceLeft α g) = g.comp (sliceRight α f)) w
end CompletedCrossnorm
end UniformCrossnormRCLikeNormed

/-! ### Sandwich Contractions and Canonical Isometric Identifications -/

section SandwichProjectiveAndEquivs
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The injective tensor seminorm is a uniform crossnorm over any nontrivially normed field. -/
instance instIsUniformCrossnormInjectiveSeminorm : IsUniformCrossnorm (injectiveSeminorm 𝕜 E F) :=
  ⟨isReasonableCrossnorm_injectiveSeminorm, injectiveSeminorm_map_le⟩

/-- The projective tensor seminorm is a uniform crossnorm over any nontrivially normed field. -/
instance instIsUniformCrossnormProjectiveSeminorm :
    IsUniformCrossnorm (projectiveSeminorm 𝕜 E F) :=
  ⟨isReasonableCrossnorm_projectiveSeminorm, projectiveSeminorm_map_le⟩

private noncomputable def fromProjectiveTensorAux {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : ProjectiveTensor 𝕜 E F →L[𝕜] WithCrossnorm α :=
  LinearMap.mkContinuous ((WithCrossnorm.linearEquiv α).symm.toLinearMap ∘ₗ
    (ProjectiveTensor.linearEquiv 𝕜 E F).toLinearMap) 1 fun u ↦ by
      simpa [WithCrossnorm.norm_def, ProjectiveTensor.norm_def] using
        isSubcrossSeminorm_iff_le_projectiveSeminorm.1 hα.isSubcrossSeminorm u.toTensorProduct

private noncomputable def equivInjectiveTensorAux :
    WithCrossnorm (injectiveSeminorm 𝕜 E F) ≃ₗᵢ[𝕜] InjectiveTensor 𝕜 E F :=
  { (WithCrossnorm.linearEquiv _).trans (InjectiveTensor.linearEquiv 𝕜 E F).symm with
    norm_map' := fun _ ↦ by simp [InjectiveTensor.norm_def, WithCrossnorm.norm_def] }

private noncomputable def equivProjectiveTensorAux :
    WithCrossnorm (projectiveSeminorm 𝕜 E F) ≃ₗᵢ[𝕜] ProjectiveTensor 𝕜 E F :=
  { (WithCrossnorm.linearEquiv _).trans (ProjectiveTensor.linearEquiv 𝕜 E F).symm with
    norm_map' := fun _ ↦ by simp [ProjectiveTensor.norm_def, WithCrossnorm.norm_def] }

namespace CompletedCrossnorm
/-- Canonical contraction `E ⊗̂_π F →L[𝕜] E ⊗̂_α F` for any reasonable crossnorm `α`. -/
noncomputable def fromCompletedProjectiveTensor {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : CompletedProjectiveTensor 𝕜 E F →L[𝕜] CompletedCrossnorm α :=
  (fromProjectiveTensorAux hα).completion

@[simp, grind =] lemma fromCompletedProjectiveTensor_tmul {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) (x : E) (y : F) :
    fromCompletedProjectiveTensor hα ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F)) = tmul α x y := by
  simp [fromCompletedProjectiveTensor, fromProjectiveTensorAux, tmul_def]

/-- Operator-norm bound `‖CompletedCrossnorm.fromCompletedProjectiveTensor hα‖ ≤ 1`. -/
theorem norm_fromCompletedProjectiveTensor_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : ‖fromCompletedProjectiveTensor hα‖ ≤ 1 :=
  (ContinuousLinearMap.norm_completion _).trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _)

/-- Convenience contraction `E ⊗̂_π F →L[𝕜] E ⊗̂_α F` under `[IsUniformCrossnorm α]`. -/
noncomputable abbrev fromCompletedProjectiveTensorOfUniform (α : Seminorm 𝕜 (E ⊗[𝕜] F))
    [IsUniformCrossnorm α] : CompletedProjectiveTensor 𝕜 E F →L[𝕜] CompletedCrossnorm α :=
  fromCompletedProjectiveTensor IsUniformCrossnorm.isReasonableCrossnorm

/-- `fromCompletedProjectiveTensor` intertwines `CompletedProjectiveTensor.mapL` and `mapL`. -/
theorem fromCompletedProjectiveTensor_comp_mapL {α : Seminorm 𝕜 (E ⊗[𝕜] F)} [IsUniformCrossnorm α]
    (hα : IsReasonableCrossnorm α) (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    fromCompletedProjectiveTensor hα ∘L CompletedProjectiveTensor.mapL A B =
      mapL α A B ∘L fromCompletedProjectiveTensor hα :=
  CompletedProjectiveTensor.continuousLinearMap_ext fun _ _ ↦ by simp

/-- Canonical `≃ₗᵢ[𝕜]` with `CompletedInjectiveTensor 𝕜 E F`. -/
noncomputable def equivCompletedInjectiveTensor :
    CompletedCrossnorm (injectiveSeminorm 𝕜 E F) ≃ₗᵢ[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  (equivInjectiveTensorAux (𝕜 := 𝕜) (E := E) (F := F)).completion

@[simp, grind =] lemma equivCompletedInjectiveTensor_tmul (x : E) (y : F) :
    equivCompletedInjectiveTensor (tmul (injectiveSeminorm 𝕜 E F) x y) =
      ((⟨x ⊗ₜ y⟩ : InjectiveTensor 𝕜 E F)) := by
  simp [equivCompletedInjectiveTensor, equivInjectiveTensorAux, tmul_def]

@[simp, grind =] lemma equivCompletedInjectiveTensor_symm_tmul (x : E) (y : F) :
    equivCompletedInjectiveTensor.symm ((⟨x ⊗ₜ y⟩ : InjectiveTensor 𝕜 E F)) =
      tmul (injectiveSeminorm 𝕜 E F) x y := by
  rw [← equivCompletedInjectiveTensor_tmul, LinearIsometryEquiv.symm_apply_apply]

/-- `equivCompletedInjectiveTensor` intertwines `mapL` and `CompletedInjectiveTensor.mapL`. -/
theorem equivCompletedInjectiveTensor_mapL (A : E →L[𝕜] E) (B : F →L[𝕜] F) (w) :
    equivCompletedInjectiveTensor (mapL (injectiveSeminorm 𝕜 E F) A B w) =
      CompletedInjectiveTensor.mapL A B (equivCompletedInjectiveTensor w) := by
  let e := equivCompletedInjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)
  exact DFunLike.congr_fun (continuousLinearMap_ext fun _ _ ↦ by simp [e] :
    e.toLinearIsometry.toContinuousLinearMap ∘L mapL _ A B =
      CompletedInjectiveTensor.mapL A B ∘L e.toLinearIsometry.toContinuousLinearMap) w

/-- Canonical `≃ₗᵢ[𝕜]` with `CompletedProjectiveTensor 𝕜 E F`. -/
noncomputable def equivCompletedProjectiveTensor :
    CompletedCrossnorm (projectiveSeminorm 𝕜 E F) ≃ₗᵢ[𝕜] CompletedProjectiveTensor 𝕜 E F :=
  (equivProjectiveTensorAux (𝕜 := 𝕜) (E := E) (F := F)).completion

@[simp, grind =] lemma equivCompletedProjectiveTensor_tmul (x : E) (y : F) :
    equivCompletedProjectiveTensor (tmul (projectiveSeminorm 𝕜 E F) x y) =
      ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F)) := by
  simp [equivCompletedProjectiveTensor, equivProjectiveTensorAux, tmul_def]

@[simp, grind =] lemma equivCompletedProjectiveTensor_symm_tmul (x : E) (y : F) :
    equivCompletedProjectiveTensor.symm ((⟨x ⊗ₜ y⟩ : ProjectiveTensor 𝕜 E F)) =
      tmul (projectiveSeminorm 𝕜 E F) x y := by
  rw [← equivCompletedProjectiveTensor_tmul, LinearIsometryEquiv.symm_apply_apply]

/-- `equivCompletedProjectiveTensor` intertwines `mapL` and `CompletedProjectiveTensor.mapL`. -/
theorem equivCompletedProjectiveTensor_mapL (A : E →L[𝕜] E) (B : F →L[𝕜] F) (w) :
    equivCompletedProjectiveTensor (mapL (projectiveSeminorm 𝕜 E F) A B w) =
      CompletedProjectiveTensor.mapL A B (equivCompletedProjectiveTensor w) := by
  let e := equivCompletedProjectiveTensor (𝕜 := 𝕜) (E := E) (F := F)
  exact DFunLike.congr_fun (continuousLinearMap_ext fun _ _ ↦ by simp [e] :
    e.toLinearIsometry.toContinuousLinearMap ∘L mapL _ A B =
      CompletedProjectiveTensor.mapL A B ∘L e.toLinearIsometry.toContinuousLinearMap) w
end CompletedCrossnorm
end SandwichProjectiveAndEquivs

section SandwichInjectiveRCLike
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
private noncomputable def toInjectiveTensorAux {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : WithCrossnorm α →L[𝕜] InjectiveTensor 𝕜 E F :=
  LinearMap.mkContinuous ((InjectiveTensor.linearEquiv 𝕜 E F).symm.toLinearMap ∘ₗ
    (WithCrossnorm.linearEquiv α).toLinearMap) 1 fun u ↦ by
      simpa [WithCrossnorm.norm_def, InjectiveTensor.norm_def] using
        hα.injectiveSeminorm_le u.toTensorProduct

namespace CompletedCrossnorm
/-- Canonical contraction `E ⊗̂_α F →L[𝕜] E ⊗̂_ε F` for reasonable `α` over `ℝ` or `ℂ`. -/
noncomputable def toCompletedInjectiveTensor {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : CompletedCrossnorm α →L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  (toInjectiveTensorAux hα).completion

@[simp, grind =] lemma toCompletedInjectiveTensor_tmul {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) (x : E) (y : F) :
    toCompletedInjectiveTensor hα (tmul α x y) = ((⟨x ⊗ₜ y⟩ : InjectiveTensor 𝕜 E F)) := by
  simp [toCompletedInjectiveTensor, toInjectiveTensorAux, tmul_def]

/-- Operator-norm bound `‖CompletedCrossnorm.toCompletedInjectiveTensor hα‖ ≤ 1`. -/
theorem norm_toCompletedInjectiveTensor_le {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) : ‖toCompletedInjectiveTensor hα‖ ≤ 1 :=
  (ContinuousLinearMap.norm_completion _).trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _)

/-- Convenience contraction `E ⊗̂_α F →L[𝕜] E ⊗̂_ε F` under `[IsUniformCrossnorm α]`. -/
noncomputable abbrev toCompletedInjectiveTensorOfUniform (α : Seminorm 𝕜 (E ⊗[𝕜] F))
    [IsUniformCrossnorm α] : CompletedCrossnorm α →L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
  toCompletedInjectiveTensor IsUniformCrossnorm.isReasonableCrossnorm

/-- `toCompletedInjectiveTensor` intertwines `mapL` and `CompletedInjectiveTensor.mapL`. -/
theorem toCompletedInjectiveTensor_comp_mapL {α : Seminorm 𝕜 (E ⊗[𝕜] F)} [IsUniformCrossnorm α]
    (hα : IsReasonableCrossnorm α) (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    toCompletedInjectiveTensor hα ∘L mapL α A B =
      CompletedInjectiveTensor.mapL A B ∘L toCompletedInjectiveTensor hα :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Composing both sandwich contractions gives `toCompletedInjectiveTensor 𝕜 E F`. -/
theorem toCompletedInjectiveTensor_comp_fromCompletedProjectiveTensor {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (hα : IsReasonableCrossnorm α) :
    toCompletedInjectiveTensor hα ∘L fromCompletedProjectiveTensor hα =
      CompletedProjectiveTensor.toCompletedInjectiveTensor 𝕜 E F :=
  CompletedProjectiveTensor.continuousLinearMap_ext fun _ _ ↦ by simp
end CompletedCrossnorm
end SandwichInjectiveRCLike

section HilbertBridge
variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- On inner product spaces `H, K` over `ℝ` or `ℂ`, `normSeminorm 𝕜 (H ⊗[𝕜] K)` is uniform. -/
instance instIsUniformCrossnormNormSeminorm : IsUniformCrossnorm (normSeminorm 𝕜 (H ⊗[𝕜] K)) where
  isReasonableCrossnorm := isReasonableCrossnorm_iff_def.2
    ⟨fun x y ↦ (TensorProduct.norm_tmul x y).le, fun f g u ↦ by
      obtain ⟨H₀, K₀, _, _, hu⟩ := exists_finite_submodule_of_setFinite {u} (Set.finite_singleton u)
      obtain ⟨u₀, rfl⟩ := Set.singleton_subset_iff.mp hu
      have _ := FiniteDimensional.completeSpace 𝕜 H₀; have _ := FiniteDimensional.completeSpace 𝕜 K₀
      let v₀ : H₀ := (InnerProductSpace.toDual 𝕜 H₀).symm (f.comp H₀.subtypeL)
      let w₀ : K₀ := (InnerProductSpace.toDual 𝕜 K₀).symm (g.comp K₀.subtypeL)
      have hv₀ : ‖v₀‖ ≤ ‖f‖ := ((InnerProductSpace.toDual 𝕜 H₀).symm.norm_map _).trans_le <|
        (f.comp H₀.subtypeL).opNorm_le_bound (norm_nonneg f) fun x ↦ f.le_opNorm x
      have hw₀ : ‖w₀‖ ≤ ‖g‖ := ((InnerProductSpace.toDual 𝕜 K₀).symm.norm_map _).trans_le <|
        (g.comp K₀.subtypeL).opNorm_le_bound (norm_nonneg g) fun y ↦ g.le_opNorm y
      have hpair : dualPairing 𝕜 H K (f ⊗ₜ g) (mapIncl H₀ K₀ u₀) = inner 𝕜 (v₀ ⊗ₜ[𝕜] w₀) u₀ :=
        u₀.inductionOn (fun _ _ ↦ by simp [v₀, w₀, InnerProductSpace.toDual_symm_apply])
          fun _ _ ha hb ↦ by rw [map_add, map_add, inner_add_right, ha, hb]
      have hnorm_u₀ : ‖mapIncl H₀ K₀ u₀‖ = ‖u₀‖ := (mapInclIsometry H₀ K₀).norm_map u₀
      rw [hpair, coe_normSeminorm, hnorm_u₀]
      exact (norm_inner_le_norm _ _).trans <| by rw [TensorProduct.norm_tmul]; gcongr⟩
  map_le A B u := by
    change ‖_root_.TensorProduct.map A.toLinearMap B.toLinearMap u‖ ≤ ‖A‖ * ‖B‖ * ‖u‖
    rw [← TensorProduct.mapL_apply]
    exact ((TensorProduct.mapL A B).le_opNorm u).trans <|
      mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le A B) (norm_nonneg u)

private noncomputable def equivTensorProductAux :
    WithCrossnorm (normSeminorm 𝕜 (H ⊗[𝕜] K)) ≃ₗᵢ[𝕜] (H ⊗[𝕜] K) :=
  { WithCrossnorm.linearEquiv (normSeminorm 𝕜 (H ⊗[𝕜] K)) with norm_map' := fun _ ↦ rfl }

namespace CompletedCrossnorm
/-- Canonical `≃ₗᵢ[𝕜]` with `HilbertTensor 𝕜 H K`. -/
noncomputable def equivHilbertTensor :
    CompletedCrossnorm (normSeminorm 𝕜 (H ⊗[𝕜] K)) ≃ₗᵢ[𝕜] HilbertTensor 𝕜 H K :=
  (equivTensorProductAux (𝕜 := 𝕜) (H := H) (K := K)).completion

@[simp, grind =] lemma equivHilbertTensor_tmul (x : H) (y : K) :
    equivHilbertTensor (tmul (normSeminorm 𝕜 (H ⊗[𝕜] K)) x y) = HilbertTensor.tmul 𝕜 x y := by
  rw [tmul_def, equivHilbertTensor, LinearIsometryEquiv.completion_apply_coe,
    HilbertTensor.tmul_def]; rfl

@[simp, grind =] lemma equivHilbertTensor_symm_tmul (x : H) (y : K) :
    equivHilbertTensor.symm (HilbertTensor.tmul 𝕜 x y) = tmul (normSeminorm 𝕜 (H ⊗[𝕜] K)) x y := by
  rw [← equivHilbertTensor_tmul, LinearIsometryEquiv.symm_apply_apply]

/-- `equivHilbertTensor` intertwines `CompletedCrossnorm.mapL` and `HilbertTensor.mapL`. -/
theorem equivHilbertTensor_mapL (A : H →L[𝕜] H) (B : K →L[𝕜] K) (w) :
    equivHilbertTensor (mapL (normSeminorm 𝕜 (H ⊗[𝕜] K)) A B w) =
      HilbertTensor.mapL A B (equivHilbertTensor w) := by
  let e := equivHilbertTensor (𝕜 := 𝕜) (H := H) (K := K)
  exact DFunLike.congr_fun (continuousLinearMap_ext fun _ _ ↦ by simp [e] :
    e.toLinearIsometry.toContinuousLinearMap ∘L mapL _ A B =
      HilbertTensor.mapL A B ∘L e.toLinearIsometry.toContinuousLinearMap) w
end CompletedCrossnorm
end HilbertBridge

/-! ### Injective Uniform Crossnorms, Canonical Instances, and Completion Lifting -/

section InjectiveUniformCrossnormDef
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Injective uniform crossnorm: `map S T` is bounded below whenever `S, T` are bounded below. -/
class IsInjectiveUniformCrossnorm (α : Seminorm 𝕜 (E ⊗[𝕜] F)) : Prop extends
    IsUniformCrossnorm α where
  /-- Quantitative lower bound for `map S T` under `α` when `S` and `T` are bounded below. -/
  exists_pos_le_map : ∀ {S : E →L[𝕜] E} {T : F →L[𝕜] F},
    (∃ c > 0, ∀ x : E, c * ‖x‖ ≤ ‖S x‖) → (∃ d > 0, ∀ y : F, d * ‖y‖ ≤ ‖T y‖) →
    ∃ γ > 0, ∀ u : E ⊗[𝕜] F, γ * α u ≤ α (_root_.TensorProduct.map S.toLinearMap T.toLinearMap u)

@[grind =] lemma isInjectiveUniformCrossnorm_iff {α : Seminorm 𝕜 (E ⊗[𝕜] F)} :
    IsInjectiveUniformCrossnorm α ↔ IsUniformCrossnorm α ∧ ∀ {S : E →L[𝕜] E} {T : F →L[𝕜] F},
      (∃ c > 0, ∀ x : E, c * ‖x‖ ≤ ‖S x‖) → (∃ d > 0, ∀ y : F, d * ‖y‖ ≤ ‖T y‖) →
      ∃ γ > 0, ∀ u : E ⊗[𝕜] F,
        γ * α u ≤ α (_root_.TensorProduct.map S.toLinearMap T.toLinearMap u) :=
  ⟨fun h ↦ ⟨h.toIsUniformCrossnorm, h.exists_pos_le_map⟩,
    fun h ↦ { toIsUniformCrossnorm := h.1, exists_pos_le_map := h.2 }⟩
end InjectiveUniformCrossnormDef

section InjectiveUniformInstances
private lemma injective_of_pos_mul_norm_le {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {S : X →L[𝕜] X} {c : ℝ}
    (hc : 0 < c) (hS : ∀ x : X, c * ‖x‖ ≤ ‖S x‖) : Function.Injective S.toLinearMap :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ norm_eq_zero.1 <| le_antisymm
    (nonpos_of_mul_nonpos_right ((hS x).trans_eq (by have hx' : S x = 0 := hx; simp [hx'])) hc)
    (norm_nonneg x)

private noncomputable def rangeInverseL {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {S : X →L[𝕜] X} {c : ℝ}
    (hc : 0 < c) (hS : ∀ x : X, c * ‖x‖ ≤ ‖S x‖) : LinearMap.range S.toLinearMap →L[𝕜] X :=
  let e := LinearEquiv.ofInjective S.toLinearMap (injective_of_pos_mul_norm_le hc hS)
  LinearMap.mkContinuous e.symm.toLinearMap c⁻¹ fun y ↦ by
    have hy : S (e.symm y) = (y : X) := congrArg Subtype.val (e.apply_symm_apply y)
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact (hS (e.symm y)).trans_eq (by rw [hy]; rfl)

private lemma rangeInverseL_apply_mem {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {S : X →L[𝕜] X} {c : ℝ}
    (hc : 0 < c) (hS : ∀ x : X, c * ‖x‖ ≤ ‖S x‖) (x : X) :
    rangeInverseL hc hS ⟨S x, LinearMap.mem_range_self S.toLinearMap x⟩ = x :=
  (LinearEquiv.ofInjective S.toLinearMap (injective_of_pos_mul_norm_le hc hS)).symm_apply_apply x

private lemma norm_rangeInverseL_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {S : X →L[𝕜] X} {c : ℝ}
    (hc : 0 < c) (hS : ∀ x : X, c * ‖x‖ ≤ ‖S x‖) : ‖rangeInverseL hc hS‖ ≤ c⁻¹ := by
  unfold rangeInverseL; exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 hc.le) _

private lemma mul_le_map_of_leftInverse {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} [IsUniformCrossnorm α] {S L_S : E →L[𝕜] E} {T L_T : F →L[𝕜] F}
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hLS : L_S.comp S = .id 𝕜 E) (hLS_norm : ‖L_S‖ ≤ c⁻¹)
    (hLT : L_T.comp T = .id 𝕜 F) (hLT_norm : ‖L_T‖ ≤ d⁻¹) (u : E ⊗[𝕜] F) :
    c * d * α u ≤ α (_root_.TensorProduct.map S.toLinearMap T.toLinearMap u) := by
  have hinv : _root_.TensorProduct.map L_S.toLinearMap L_T.toLinearMap
      (_root_.TensorProduct.map S.toLinearMap T.toLinearMap u) = u := by
    induction u with
    | tmul _ _ => simp [← ContinuousLinearMap.comp_apply, hLS, hLT]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  set v := _root_.TensorProduct.map S.toLinearMap T.toLinearMap u
  have hub := (IsUniformCrossnorm.map_le (α := α) L_S L_T v).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul hLS_norm hLT_norm (norm_nonneg _) (inv_nonneg.2 hc.le)) (apply_nonneg α v)
  rw [hinv] at hub
  exact (mul_le_mul_of_nonneg_left hub (mul_pos hc hd).le).trans_eq <| by
    rw [show c * d * (c⁻¹ * d⁻¹ * α v) = (c * c⁻¹) * (d * d⁻¹) * α v by ring,
      mul_inv_cancel₀ hc.ne', mul_inv_cancel₀ hd.ne', one_mul, one_mul]

section InjectiveSeminormAndLifting
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
private lemma exists_dual_comp_eq_of_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {S : X →L[𝕜] X} {c : ℝ} (hc : 0 < c) (hS : ∀ x : X, c * ‖x‖ ≤ ‖S x‖) (f : StrongDual 𝕜 X) :
    ∃ f' : StrongDual 𝕜 X, f'.comp S = f ∧ ‖f'‖ ≤ c⁻¹ * ‖f‖ := by
  obtain ⟨f', hf'_ext, hf'_norm⟩ :=
    exists_extension_norm_eq (LinearMap.range S.toLinearMap) (f.comp (rangeInverseL hc hS))
  refine ⟨f', ?_, hf'_norm.le.trans <| (f.opNorm_comp_le _).trans <| by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (norm_rangeInverseL_le hc hS) (norm_nonneg f)⟩
  ext x; simpa [rangeInverseL_apply_mem hc hS x] using
    hf'_ext ⟨S x, LinearMap.mem_range_self S.toLinearMap x⟩

/-- Quantitative lower bound `c * d * ε(u) ≤ ε((S ⊗ T) u)` on normed spaces over `ℝ` or `ℂ`. -/
theorem mul_injectiveSeminorm_le_map {S : E →L[𝕜] E} {T : F →L[𝕜] F} {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hS : ∀ x : E, c * ‖x‖ ≤ ‖S x‖) (hT : ∀ y : F, d * ‖y‖ ≤ ‖T y‖)
    (u : E ⊗[𝕜] F) : c * d * injectiveSeminorm 𝕜 E F u ≤
      injectiveSeminorm 𝕜 E F (_root_.TensorProduct.map S.toLinearMap T.toLinearMap u) := by
  set M := injectiveSeminorm 𝕜 E F (_root_.TensorProduct.map S.toLinearMap T.toLinearMap u)
  have hub : injectiveSeminorm 𝕜 E F u ≤ c⁻¹ * d⁻¹ * M := by
    rw [injectiveSeminorm_le_iff_forall_norm_le_one (by positivity)]; intro f g hf hg
    obtain ⟨f', hf'S, hf'n⟩ := exists_dual_comp_eq_of_norm_le hc hS f
    obtain ⟨g', hg'T, hg'n⟩ := exists_dual_comp_eq_of_norm_le hd hT g
    have hpair : dualPairing 𝕜 E F (f' ⊗ₜ g')
        (_root_.TensorProduct.map S.toLinearMap T.toLinearMap u) =
        dualPairing 𝕜 E F (f ⊗ₜ g) u := by
      induction u with
      | tmul _ _ => simp [← ContinuousLinearMap.comp_apply, hf'S, hg'T]
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    rw [← dualPairing_tmul_left, ← hpair]
    have hf1 := hf'n.trans
      ((mul_le_mul_of_nonneg_left hf (inv_nonneg.2 hc.le)).trans_eq (mul_one _))
    have hg1 := hg'n.trans
      ((mul_le_mul_of_nonneg_left hg (inv_nonneg.2 hd.le)).trans_eq (mul_one _))
    exact (norm_dualPairing_tmul_left_le f' g' _).trans (by gcongr)
  exact (mul_le_mul_of_nonneg_left hub (mul_pos hc hd).le).trans_eq <| by
    rw [show c * d * (c⁻¹ * d⁻¹ * M) = (c * c⁻¹) * (d * d⁻¹) * M by ring,
      mul_inv_cancel₀ hc.ne', mul_inv_cancel₀ hd.ne', one_mul, one_mul]

/-- Over `ℝ` or `ℂ`, `injectiveSeminorm 𝕜 E F` on normed spaces is injective uniform. -/
instance instIsInjectiveUniformCrossnormInjectiveSeminorm :
    IsInjectiveUniformCrossnorm (injectiveSeminorm 𝕜 E F) where
  exists_pos_le_map := fun ⟨c, hc, hS⟩ ⟨d, hd, hT⟩ ↦
    ⟨c * d, mul_pos hc hd, mul_injectiveSeminorm_le_map hc hd hS hT⟩

/-- Completion lifting of topological linear embeddings for injective uniform crossnorms. -/
theorem CompletedCrossnorm.exists_pos_norm_le_mapL (α : Seminorm 𝕜 (E ⊗[𝕜] F))
    [IsInjectiveUniformCrossnorm α] {S : E →L[𝕜] E} {T : F →L[𝕜] F}
    (hS : ∃ c > 0, ∀ x : E, c * ‖x‖ ≤ ‖S x‖) (hT : ∃ d > 0, ∀ y : F, d * ‖y‖ ≤ ‖T y‖) :
    ∃ γ > 0, ∀ w : CompletedCrossnorm α, γ * ‖w‖ ≤ ‖CompletedCrossnorm.mapL α S T w‖ := by
  obtain ⟨γ, hγ, hbound⟩ := IsInjectiveUniformCrossnorm.exists_pos_le_map (α := α) hS hT
  exact ⟨γ, hγ, fun w ↦ Completion.induction_on w (isClosed_le (by fun_prop) (by fun_prop))
    fun u ↦ by simpa [CompletedCrossnorm.mapL_coe, Completion.norm_coe, WithCrossnorm.norm_def]
      using hbound u.toTensorProduct⟩
end InjectiveSeminormAndLifting

section HilbertInjectiveUniform
variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
private lemma exists_leftInverse_of_hilbert {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {S : X →L[𝕜] X} {c : ℝ}
    (hc : 0 < c) (hS : ∀ x : X, c * ‖x‖ ≤ ‖S x‖) :
    ∃ L_S : X →L[𝕜] X, L_S.comp S = .id 𝕜 X ∧ ‖L_S‖ ≤ c⁻¹ := by
  let M : Submodule 𝕜 X := LinearMap.range S.toLinearMap
  have hanti : AntilipschitzWith ⟨c⁻¹, inv_nonneg.2 hc.le⟩ S := S.antilipschitz_of_bound fun x ↦ by
    change ‖x‖ ≤ c⁻¹ * ‖S x‖; rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact hS x
  have _ : CompleteSpace M := (hanti.isClosed_range S.uniformContinuous :
    IsClosed (M : Set X)).completeSpace_coe
  refine ⟨(rangeInverseL hc hS).comp M.orthogonalProjectionOnto, ?_,
    ((rangeInverseL hc hS).opNorm_comp_le _).trans <|
      (mul_le_mul (norm_rangeInverseL_le hc hS) M.orthogonalProjectionOnto_norm_le
        (norm_nonneg _) (inv_nonneg.2 hc.le)).trans_eq (mul_one _)⟩
  ext x; simp [M, M.orthogonalProjectionOnto_mem_subspace_eq_self ⟨S x,
    LinearMap.mem_range_self _ x⟩, rangeInverseL_apply_mem hc hS x]

/-- On Hilbert spaces `H, K` over `ℝ` or `ℂ`, every uniform crossnorm satisfies
`c * d * α u ≤ α ((S ⊗ T) u)` whenever `c * ‖x‖ ≤ ‖S x‖` and `d * ‖y‖ ≤ ‖T y‖` with `c, d > 0`. -/
theorem IsUniformCrossnorm.mul_le_map_of_hilbert {α : Seminorm 𝕜 (H ⊗[𝕜] K)} [IsUniformCrossnorm α]
    {S : H →L[𝕜] H} {T : K →L[𝕜] K} {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hS : ∀ x : H, c * ‖x‖ ≤ ‖S x‖) (hT : ∀ y : K, d * ‖y‖ ≤ ‖T y‖)
    (u : H ⊗[𝕜] K) : c * d * α u ≤ α (_root_.TensorProduct.map S.toLinearMap T.toLinearMap u) := by
  obtain ⟨L_S, hLS, hLS_norm⟩ := exists_leftInverse_of_hilbert hc hS
  obtain ⟨L_T, hLT, hLT_norm⟩ := exists_leftInverse_of_hilbert hd hT
  exact mul_le_map_of_leftInverse hc hd hLS hLS_norm hLT hLT_norm u

/-- On Hilbert spaces over `ℝ` or `ℂ`, every uniform crossnorm is an injective uniform crossnorm. -/
instance instIsInjectiveUniformCrossnormOfHilbert {α : Seminorm 𝕜 (H ⊗[𝕜] K)}
    [IsUniformCrossnorm α] : IsInjectiveUniformCrossnorm α where
  exists_pos_le_map := fun ⟨c, hc, hS⟩ ⟨d, hd, hT⟩ ↦
    ⟨c * d, mul_pos hc hd, IsUniformCrossnorm.mul_le_map_of_hilbert hc hd hS hT⟩
end HilbertInjectiveUniform

section FiniteDimensionalInjectiveUniform
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
private lemma exists_leftInverse_of_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] {S : X →L[𝕜] X} {c : ℝ}
    (hc : 0 < c) (hS : ∀ x : X, c * ‖x‖ ≤ ‖S x‖) :
    ∃ L_S : X →L[𝕜] X, L_S.comp S = .id 𝕜 X ∧ ‖L_S‖ ≤ c⁻¹ := by
  have hinj := injective_of_pos_mul_norm_le hc hS
  let e := LinearEquiv.ofBijective S.toLinearMap ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine ⟨LinearMap.mkContinuous e.symm.toLinearMap c⁻¹ fun y ↦ ?_, ?_,
    LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 hc.le) _⟩
  · have hy : S (e.symm y) = y := e.apply_symm_apply y
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact (hS (e.symm y)).trans_eq (by rw [hy])
  · ext x; exact e.symm_apply_apply x

/-- On finite-dimensional normed spaces over `ℝ` or `ℂ`, every uniform crossnorm is injective. -/
theorem IsInjectiveUniformCrossnorm.of_finiteDimensional {α : Seminorm 𝕜 (E ⊗[𝕜] F)}
    [IsUniformCrossnorm α] : IsInjectiveUniformCrossnorm α where
  exists_pos_le_map := fun ⟨c, hc, hS⟩ ⟨d, hd, hT⟩ ↦ by
    obtain ⟨L_S, hLS, hLS_norm⟩ := exists_leftInverse_of_finiteDimensional hc hS
    obtain ⟨L_T, hLT, hLT_norm⟩ := exists_leftInverse_of_finiteDimensional hd hT
    exact ⟨c * d, mul_pos hc hd, mul_le_map_of_leftInverse hc hd hLS hLS_norm hLT hLT_norm⟩
end FiniteDimensionalInjectiveUniform
end InjectiveUniformInstances

/-! ### Separating Witness: Reasonable Crossnorm That Is Not Uniform -/

section NonUniformReasonableWitness
/-- On `H = EuclideanSpace ℝ (Fin 2)`, the seminorm `α₀(u) = max(ε(u), |⟨·, ·⟩~(u)|)`. -/
noncomputable def nonUniformReasonableCrossnormFinTwo :
    Seminorm ℝ (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  injectiveSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ⊔
    (normSeminorm ℝ ℝ).comp (_root_.TensorProduct.lift
      (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap₁₂)

lemma nonUniformReasonableCrossnormFinTwo_def : nonUniformReasonableCrossnormFinTwo =
    injectiveSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ⊔
      (normSeminorm ℝ ℝ).comp (_root_.TensorProduct.lift (innerSL ℝ :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap₁₂) := (rfl)

/-- `nonUniformReasonableCrossnormFinTwo` is a reasonable crossnorm on `ℝ² ⊗ ℝ²`. -/
theorem isReasonableCrossnorm_nonUniformReasonableCrossnormFinTwo :
    IsReasonableCrossnorm nonUniformReasonableCrossnormFinTwo :=
  isReasonableCrossnorm_iff.2 ⟨le_sup_left, sup_le injectiveSeminorm_le_projectiveSeminorm <|
    le_projectiveSeminorm fun x y ↦ by simpa using norm_inner_le_norm (𝕜 := ℝ) x y⟩

/-- `nonUniformReasonableCrossnormFinTwo` is *not* a uniform crossnorm on `ℝ² ⊗ ℝ²`. -/
theorem not_isUniformCrossnorm_nonUniformReasonableCrossnormFinTwo :
    ¬ IsUniformCrossnorm nonUniformReasonableCrossnormFinTwo := by
  intro hU; let H := EuclideanSpace ℝ (Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : b 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by simp [b]
  have hb1 : b 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by simp [b]
  have hn0 : ‖b 0‖ = 1 := b.orthonormal.1 0; have hn1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have h01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
  have h00 : inner ℝ (b 0) (b 0) = 1 := (real_inner_self_eq_norm_sq _).trans (by rw [hn0]; norm_num)
  have h11 : inner ℝ (b 1) (b 1) = 1 := (real_inner_self_eq_norm_sq _).trans (by rw [hn1]; norm_num)
  let J : H →L[ℝ] H := -(EuclideanSpace.proj (1 : Fin 2)).smulRight (b 0) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (b 1)
  have hJx (x : H) : J x = -(x 1 • b 0) + x 0 • b 1 := by
    simp only [J, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply]; rfl
  have hJb0 : J (b 0) = b 1 := by rw [hJx, hb0]; simp
  have hJb1 : J (b 1) = -b 0 := by rw [hJx, hb1]; simp
  have hJ_norm : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have horth : inner ℝ (-(x 1 • b 0)) (x 0 • b 1) = 0 := by
      simp [inner_neg_left, inner_smul_left, inner_smul_right, h01]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hJx, sq, hsq, norm_neg, norm_smul, norm_smul, hn0, hn1, mul_one, mul_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [sq, add_comm]
  let v₀ : H ⊗[ℝ] H := b 0 ⊗ₜ[ℝ] b 1 - b 1 ⊗ₜ[ℝ] b 0
  have hmax : maxEntangledFinTwo = b 0 ⊗ₜ[ℝ] b 0 + b 1 ⊗ₜ[ℝ] b 1 := by
    rw [maxEntangledFinTwo_def, hb0, hb1]
  have hv₀_eq : v₀ = _root_.TensorProduct.map (ContinuousLinearMap.id ℝ H).toLinearMap
      J.toLinearMap maxEntangledFinTwo := by
    rw [hmax, map_add, map_tmul, map_tmul, ContinuousLinearMap.coe_id, LinearMap.id_apply,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe, hJb0, hJb1, tmul_neg, ← sub_eq_add_neg]
  have hmap_v₀ : _root_.TensorProduct.map (ContinuousLinearMap.id ℝ H).toLinearMap
      J.toLinearMap v₀ = -maxEntangledFinTwo := by
    rw [hmax]; change _root_.TensorProduct.map _ _ (b 0 ⊗ₜ b 1 - b 1 ⊗ₜ b 0) = _
    rw [map_sub, map_tmul, map_tmul, ContinuousLinearMap.coe_id, LinearMap.id_apply,
      LinearMap.id_apply, ContinuousLinearMap.coe_coe, hJb1, hJb0, tmul_neg]; abel
  have hε_v₀ : injectiveSeminorm ℝ H H v₀ ≤ 1 := by
    rw [hv₀_eq]; refine (injectiveSeminorm_map_le _ _ _).trans ?_
    rw [injectiveSeminorm_maxEntangledFinTwo, mul_one]
    exact (mul_le_mul ContinuousLinearMap.norm_id_le hJ_norm (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  let B : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have hB_v₀ : _root_.TensorProduct.lift B.toLinearMap₁₂ v₀ = 0 := by
    change _root_.TensorProduct.lift B.toLinearMap₁₂ (b 0 ⊗ₜ b 1 - b 1 ⊗ₜ b 0) = 0
    rw [map_sub, lift.tmul, lift.tmul]; change inner ℝ (b 0) (b 1) - inner ℝ (b 1) (b 0) = 0
    rw [real_inner_comm (b 0) (b 1), h01, sub_zero]
  have hB_max : _root_.TensorProduct.lift B.toLinearMap₁₂ maxEntangledFinTwo = 2 := by
    rw [hmax, map_add, lift.tmul, lift.tmul]
    change inner ℝ (b 0) (b 0) + inner ℝ (b 1) (b 1) = 2; rw [h00, h11]; norm_num
  have hα_v₀ : nonUniformReasonableCrossnormFinTwo v₀ ≤ 1 := by
    rw [nonUniformReasonableCrossnormFinTwo_def, Seminorm.sup_apply]
    exact max_le hε_v₀ (by simp [B, hB_v₀])
  have hα_map : 2 ≤ nonUniformReasonableCrossnormFinTwo
      (_root_.TensorProduct.map (ContinuousLinearMap.id ℝ H).toLinearMap J.toLinearMap v₀) := by
    rw [hmap_v₀, nonUniformReasonableCrossnormFinTwo_def, Seminorm.sup_apply]
    exact le_trans (by simp [B, hB_max]) (le_max_right _ _)
  have hub : nonUniformReasonableCrossnormFinTwo
      (_root_.TensorProduct.map (ContinuousLinearMap.id ℝ H).toLinearMap J.toLinearMap v₀) ≤ 1 :=
    (hU.map_le (ContinuousLinearMap.id ℝ H) J v₀).trans <|
      (mul_le_mul (mul_le_mul ContinuousLinearMap.norm_id_le hJ_norm (norm_nonneg _) zero_le_one)
        hα_v₀ (apply_nonneg _ _) (by norm_num)).trans_eq (by norm_num)
  linarith
end NonUniformReasonableWitness

/-! ### Finite-Dimensional Rademacher–Khintchine Projective Gap -/

section RademacherKhintchine
/-- Normalized Rademacher space `W_n = L^1({±1}^n, 2^{-n}; 𝕜)` via `PiLp 1`. -/
abbrev RademacherL1 (𝕜 : Type*) (n : ℕ) := PiLp 1 (fun _ : Fin n → Bool ↦ 𝕜)

private def radSign {n : ℕ} (η : Fin n → Bool) (k : Fin n) : ℝ := if η k then 1 else -1

private lemma radSign_sum_cons {n : ℕ} (b : Bool) (η : Fin n → Bool) (a : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), radSign (Fin.cons b η) k * a k =
      (if b then a 0 else -a 0) + ∑ i : Fin n, radSign η i * a i.succ := by
  rw [Fin.sum_univ_succ]; cases b <;> simp [radSign]

private lemma sum_radSign_succ {n : ℕ} (P : ℝ → ℝ) (a : Fin (n + 1) → ℝ) :
    (∑ η : Fin (n + 1) → Bool, P (∑ k, radSign η k * a k)) =
      ∑ η : Fin n → Bool, (P (a 0 + ∑ i, radSign η i * a i.succ) +
        P (-a 0 + ∑ i, radSign η i * a i.succ)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, radSign_sum_cons, ↓reduceIte, Bool.false_eq_true,
    ← Finset.sum_add_distrib]

private lemma sum_radSign_sq_real {n : ℕ} (a : Fin n → ℝ) :
    ∑ η : Fin n → Bool, (∑ k : Fin n, radSign η k * a k) ^ 2 = (2 : ℝ) ^ n * ∑ k, a k ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_radSign_succ (fun t ↦ t ^ 2)]
    simp_rw [show ∀ η : Fin n → Bool, (a 0 + ∑ i, radSign η i * a i.succ) ^ 2 +
        (-a 0 + ∑ i, radSign η i * a i.succ) ^ 2 =
        2 * a 0 ^ 2 + 2 * (∑ i, radSign η i * a i.succ) ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Fin.sum_univ_succ]; ring

private lemma sum_radSign_four_real_le {n : ℕ} (a : Fin n → ℝ) :
    ∑ η : Fin n → Bool, (∑ k : Fin n, radSign η k * a k) ^ 4 ≤
      3 * (2 : ℝ) ^ n * (∑ k, a k ^ 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_radSign_succ (fun t ↦ t ^ 4)]
    simp_rw [show ∀ η : Fin n → Bool, (a 0 + ∑ i, radSign η i * a i.succ) ^ 4 +
        (-a 0 + ∑ i, radSign η i * a i.succ) ^ 4 =
        2 * a 0 ^ 4 + 12 * a 0 ^ 2 * (∑ i, radSign η i * a i.succ) ^ 2 +
          2 * (∑ i, radSign η i * a i.succ) ^ 4 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_radSign_sq_real]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Fin.sum_univ_succ]
    set B := ∑ i : Fin n, a i.succ ^ 2
    calc 2 * ((2 : ℝ) ^ n * a 0 ^ 4) + 12 * a 0 ^ 2 * ((2 : ℝ) ^ n * B) +
          2 * ∑ η : Fin n → Bool, (∑ i : Fin n, radSign η i * a i.succ) ^ 4
        ≤ 2 * ((2 : ℝ) ^ n * a 0 ^ 4) + 12 * a 0 ^ 2 * ((2 : ℝ) ^ n * B) +
            2 * (3 * (2 : ℝ) ^ n * B ^ 2) := by gcongr; exact ih _
      _ ≤ 2 * ((2 : ℝ) ^ n * a 0 ^ 4) + 12 * a 0 ^ 2 * ((2 : ℝ) ^ n * B) +
            2 * (3 * (2 : ℝ) ^ n * B ^ 2) + 4 * ((2 : ℝ) ^ n * a 0 ^ 4) :=
          le_add_of_nonneg_right (by positivity)
      _ = 3 * (2 : ℝ) ^ (n + 1) * (a 0 ^ 2 + B) ^ 2 := by rw [pow_succ]; ring

section RCLikeRademacher
variable (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
private lemma piLp_sum_apply {ι α : Type*} {p : ENNReal} (s : Finset α)
    (g : α → PiLp p (fun _ : ι ↦ 𝕜)) (i : ι) : (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := by simp

private def rademacherRawSum (z : EuclideanSpace 𝕜 (Fin n)) (η : Fin n → Bool) : 𝕜 :=
  ∑ k : Fin n, (if η k then (1 : 𝕜) else -1) * z k

private lemma re_rademacherRawSum (z : EuclideanSpace 𝕜 (Fin n)) (η : Fin n → Bool) :
    RCLike.re (rademacherRawSum 𝕜 n z η) = ∑ k : Fin n, radSign η k * RCLike.re (z k) := by
  simp only [rademacherRawSum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by unfold radSign; split_ifs <;> simp

private lemma im_rademacherRawSum (z : EuclideanSpace 𝕜 (Fin n)) (η : Fin n → Bool) :
    RCLike.im (rademacherRawSum 𝕜 n z η) = ∑ k : Fin n, radSign η k * RCLike.im (z k) := by
  simp only [rademacherRawSum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by unfold radSign; split_ifs <;> simp

private lemma sum_norm_rademacherRawSum_sq (z : EuclideanSpace 𝕜 (Fin n)) :
    ∑ η : Fin n → Bool, ‖rademacherRawSum 𝕜 n z η‖ ^ 2 = (2 : ℝ) ^ n * ‖z‖ ^ 2 := by
  have hnorm (w : 𝕜) : ‖w‖ ^ 2 = RCLike.re w ^ 2 + RCLike.im w ^ 2 := by
    simpa [sq] using RCLike.norm_sq_eq_def (z := w)
  simp_rw [hnorm, Finset.sum_add_distrib, re_rademacherRawSum, im_rademacherRawSum,
    sum_radSign_sq_real, ← mul_add, ← Finset.sum_add_distrib, ← hnorm, ← EuclideanSpace.norm_sq_eq]

private lemma sum_norm_rademacherRawSum_four_le (z : EuclideanSpace 𝕜 (Fin n)) :
    ∑ η : Fin n → Bool, ‖rademacherRawSum 𝕜 n z η‖ ^ 4 ≤ 3 * (2 : ℝ) ^ n * ‖z‖ ^ 4 := by
  have hnorm (w : 𝕜) : ‖w‖ ^ 2 = RCLike.re w ^ 2 + RCLike.im w ^ 2 := by
    simpa [sq] using RCLike.norm_sq_eq_def (z := w)
  let u : (Fin n → Bool) → ℝ := fun η ↦ ∑ k : Fin n, radSign η k * RCLike.re (z k)
  let v : (Fin n → Bool) → ℝ := fun η ↦ ∑ k : Fin n, radSign η k * RCLike.im (z k)
  let A : ℝ := ∑ k : Fin n, RCLike.re (z k) ^ 2; let B : ℝ := ∑ k : Fin n, RCLike.im (z k) ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAB : A + B = ‖z‖ ^ 2 := by
    dsimp [A, B]; rw [← Finset.sum_add_distrib]; simp_rw [← hnorm, ← EuclideanSpace.norm_sq_eq]
  have hu4 : ∑ η, u η ^ 4 ≤ 3 * (2 : ℝ) ^ n * A ^ 2 := sum_radSign_four_real_le _
  have hv4 : ∑ η, v η ^ 4 ≤ 3 * (2 : ℝ) ^ n * B ^ 2 := sum_radSign_four_real_le _
  have huv : ∑ η, u η ^ 2 * v η ^ 2 ≤ 3 * (2 : ℝ) ^ n * A * B :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).1 <|
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun η ↦ u η ^ 2) (fun η ↦ v η ^ 2)).trans <| by
        simpa only [← pow_mul] using
          (mul_le_mul hu4 hv4 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq
            (by ring)
  have h4 (η : Fin n → Bool) :
      ‖rademacherRawSum 𝕜 n z η‖ ^ 4 = u η ^ 4 + 2 * (u η ^ 2 * v η ^ 2) + v η ^ 4 := by
    rw [show ‖rademacherRawSum 𝕜 n z η‖ ^ 4 = (‖rademacherRawSum 𝕜 n z η‖ ^ 2) ^ 2 by ring,
      hnorm, re_rademacherRawSum, im_rademacherRawSum]; ring
  have htot : 3 * (2 : ℝ) ^ n * A ^ 2 + 2 * (3 * (2 : ℝ) ^ n * A * B) + 3 * (2 : ℝ) ^ n * B ^ 2 =
      3 * (2 : ℝ) ^ n * ‖z‖ ^ 4 := by
    rw [show 3 * (2 : ℝ) ^ n * A ^ 2 + 2 * (3 * (2 : ℝ) ^ n * A * B) + 3 * (2 : ℝ) ^ n * B ^ 2 =
      3 * (2 : ℝ) ^ n * (A + B) ^ 2 by ring, hAB]; ring
  simp_rw [h4, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith

private noncomputable def rademacherL1LinearMap :
    EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] RademacherL1 𝕜 n where
  toFun z := WithLp.toLp 1 fun η ↦ ((2 : 𝕜)⁻¹ ^ n) * rademacherRawSum 𝕜 n z η
  map_add' _ _ := PiLp.ext fun _ ↦ by simp [rademacherRawSum, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := PiLp.ext fun _ ↦ by
    simp only [rademacherRawSum, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_rademacherL1LinearMap_eq (z : EuclideanSpace 𝕜 (Fin n)) :
    ‖rademacherL1LinearMap 𝕜 n z‖ =
      (2 : ℝ)⁻¹ ^ n * ∑ η : Fin n → Bool, ‖rademacherRawSum 𝕜 n z η‖ := by
  rw [PiLp.norm_eq_of_L1, Finset.mul_sum]; exact Finset.sum_congr rfl fun η _ ↦ by
    change ‖((2 : 𝕜)⁻¹ ^ n) * rademacherRawSum 𝕜 n z η‖ = _
    rw [norm_mul, norm_pow, norm_inv, RCLike.norm_ofNat]

private lemma norm_rademacherL1LinearMap_le (z : EuclideanSpace 𝕜 (Fin n)) :
    ‖rademacherL1LinearMap 𝕜 n z‖ ≤ ‖z‖ := by
  rw [norm_rademacherL1LinearMap_eq]
  have hsum : ∑ η : Fin n → Bool, ‖rademacherRawSum 𝕜 n z η‖ ≤ (2 : ℝ) ^ n * ‖z‖ :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).1 <|
      calc (∑ η, ‖rademacherRawSum 𝕜 n z η‖) ^ 2
          = (∑ η, (1 : ℝ) * ‖rademacherRawSum 𝕜 n z η‖) ^ 2 := by simp
        _ ≤ (∑ _ : Fin n → Bool, (1 : ℝ) ^ 2) * (∑ η, ‖rademacherRawSum 𝕜 n z η‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = ((2 : ℝ) ^ n * ‖z‖) ^ 2 := by rw [sum_norm_rademacherRawSum_sq]; simp; ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq <| by
    rw [← mul_assoc, ← mul_pow]; norm_num

/-- Continuous linear Rademacher embedding `EuclideanSpace 𝕜 (Fin n) →L[𝕜] RademacherL1 𝕜 n`. -/
noncomputable def rademacherL1Map : EuclideanSpace 𝕜 (Fin n) →L[𝕜] RademacherL1 𝕜 n :=
  (rademacherL1LinearMap 𝕜 n).mkContinuous 1 fun z ↦ by
    simpa using norm_rademacherL1LinearMap_le 𝕜 n z

@[simp, grind =] lemma rademacherL1Map_apply (z : EuclideanSpace 𝕜 (Fin n)) (η : Fin n → Bool) :
    rademacherL1Map 𝕜 n z η =
      ((2 : 𝕜)⁻¹ ^ n) * ∑ k : Fin n, (if η k then (1 : 𝕜) else -1) * z k := (rfl)

/-- Upper Rademacher norm bound `‖rademacherL1Map 𝕜 n z‖ ≤ ‖z‖`. -/
theorem norm_rademacherL1Map_le (z : EuclideanSpace 𝕜 (Fin n)) :
    ‖rademacherL1Map 𝕜 n z‖ ≤ ‖z‖ := norm_rademacherL1LinearMap_le 𝕜 n z

/-- Khintchine lower bound `‖z‖ ≤ √3 * ‖rademacherL1Map 𝕜 n z‖` on `EuclideanSpace 𝕜 (Fin n)`. -/
theorem norm_le_sqrt_three_mul_norm_rademacherL1Map (z : EuclideanSpace 𝕜 (Fin n)) :
    ‖z‖ ≤ Real.sqrt 3 * ‖rademacherL1Map 𝕜 n z‖ := by
  rcases (norm_nonneg z).eq_or_lt with hz0 | hz_pos
  · rw [← hz0]; positivity
  · let f : (Fin n → Bool) → ℝ := fun η ↦ ‖rademacherRawSum 𝕜 n z η‖
    let s : ℝ := Real.sqrt 3 * ‖z‖
    have hs2 : s ^ 2 = 3 * ‖z‖ ^ 2 := by dsimp [s]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hpt (η : Fin n → Bool) : 3 * s ^ 2 * f η ^ 2 ≤ f η ^ 4 + 2 * s ^ 3 * f η := by
      have hf0 : 0 ≤ f η := norm_nonneg _; have hs0 : 0 ≤ s := by positivity
      have hnn : 0 ≤ f η * (f η - s) ^ 2 * (f η + 2 * s) := by positivity
      linarith [show f η * (f η - s) ^ 2 * (f η + 2 * s) =
        f η ^ 4 - 3 * s ^ 2 * f η ^ 2 + 2 * s ^ 3 * f η by ring]
    have hsum := Finset.sum_le_sum fun η (_ : η ∈ Finset.univ) ↦ hpt η
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_norm_rademacherRawSum_sq] at hsum
    have hsum1 : ∑ η, f η = (2 : ℝ) ^ n * ‖rademacherL1Map 𝕜 n z‖ := by
      have hn : ‖rademacherL1Map 𝕜 n z‖ = (2 : ℝ)⁻¹ ^ n * ∑ η, f η :=
        norm_rademacherL1LinearMap_eq 𝕜 n z
      rw [hn, ← mul_assoc, ← mul_pow]; norm_num
    have hsum4 := sum_norm_rademacherRawSum_four_le 𝕜 n z
    have hle : 6 * ((2 : ℝ) ^ n * ‖z‖ ^ 3) * ‖z‖ ≤
        6 * ((2 : ℝ) ^ n * ‖z‖ ^ 3) * (Real.sqrt 3 * ‖rademacherL1Map 𝕜 n z‖) := by
      rw [hsum1, show s ^ 3 = s * s ^ 2 by ring, hs2] at hsum
      have h1 : 3 * (3 * ‖z‖ ^ 2) * ((2 : ℝ) ^ n * ‖z‖ ^ 2) = 9 * (2 : ℝ) ^ n * ‖z‖ ^ 4 := by ring
      have h2 : 2 * (s * (3 * ‖z‖ ^ 2)) * ((2 : ℝ) ^ n * ‖rademacherL1Map 𝕜 n z‖) =
          6 * ((2 : ℝ) ^ n * ‖z‖ ^ 3) * (Real.sqrt 3 * ‖rademacherL1Map 𝕜 n z‖) := by
        dsimp [s]; ring
      have h3 : 9 * (2 : ℝ) ^ n * ‖z‖ ^ 4 - 3 * (2 : ℝ) ^ n * ‖z‖ ^ 4 =
          6 * ((2 : ℝ) ^ n * ‖z‖ ^ 3) * ‖z‖ := by ring
      linarith
    exact le_of_mul_le_mul_left hle (by positivity)

/-- Canonical diagonal tensor `∑ k : Fin n, e_k ⊗ₜ e_k` on `EuclideanSpace 𝕜 (Fin n)`. -/
noncomputable def rademacherDiagTensor :
    EuclideanSpace 𝕜 (Fin n) ⊗[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  ∑ k : Fin n, EuclideanSpace.single k (1 : 𝕜) ⊗ₜ[𝕜] EuclideanSpace.single k (1 : 𝕜)

lemma rademacherDiagTensor_def : rademacherDiagTensor 𝕜 n =
    ∑ k : Fin n, EuclideanSpace.single k (1 : 𝕜) ⊗ₜ[𝕜] EuclideanSpace.single k (1 : 𝕜) := (rfl)

/-- The projective seminorm of `rademacherDiagTensor 𝕜 n` equals `n`. -/
@[simp, grind =] theorem projectiveSeminorm_rademacherDiagTensor :
    projectiveSeminorm 𝕜 (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n))
      (rademacherDiagTensor 𝕜 n) = n := by
  let E := EuclideanSpace 𝕜 (Fin n); let e : Fin n → E := fun k ↦ EuclideanSpace.single k (1 : 𝕜)
  have he_norm (k : Fin n) : ‖e k‖ = 1 := EuclideanSpace.orthonormal_single.1 k
  refine le_antisymm
    ((rademacherDiagTensor_def 𝕜 n ▸ projectiveSeminorm_sum_tmul_le Finset.univ e e).trans_eq
      (by simp [he_norm])) ?_
  let B : E →L[𝕜] E →L[𝕜] 𝕜 :=
    ∑ k : Fin n, (EuclideanSpace.proj k).smulRight (EuclideanSpace.proj k)
  have hB_app (x y : E) : B x y = ∑ k : Fin n, x k * y k := by
    simp only [B, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; rfl
  have hB_norm : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul]; refine (B x).opNorm_le_bound (norm_nonneg x) fun y ↦ ?_
    rw [hB_app]; refine (norm_sum_le _ _).trans <| (by simp [norm_mul] :
      ∑ k : Fin n, ‖x k * y k‖ = ∑ k : Fin n, ‖x k‖ * ‖y k‖).trans_le ?_
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).1 <|
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq <| by
        rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, mul_pow]
  have hB_diag : _root_.TensorProduct.lift B.toLinearMap₁₂ (rademacherDiagTensor 𝕜 n) = (n : 𝕜) :=
    by
      rw [rademacherDiagTensor_def, map_sum]
      have hterm (k : Fin n) :
          _root_.TensorProduct.lift B.toLinearMap₁₂ (e k ⊗ₜ[𝕜] e k) = (1 : 𝕜) := by
        rw [lift.tmul]; change B (e k) (e k) = 1; rw [hB_app]; simp [e, PiLp.single_apply]
      exact (Finset.sum_congr rfl fun k _ ↦ hterm k).trans (by simp)
  have hle := norm_lift_le_projectiveSeminorm B (rademacherDiagTensor 𝕜 n)
  rw [hB_diag, RCLike.norm_natCast] at hle
  nlinarith [apply_nonneg (projectiveSeminorm 𝕜 E E) (rademacherDiagTensor 𝕜 n)]

/-- Mapping the left factor of `rademacherDiagTensor 𝕜 n` by `rademacherL1Map 𝕜 n` collapses its
projective seminorm from `n` to at most `√n`. -/
theorem projectiveSeminorm_map_rademacherL1Map_le :
    projectiveSeminorm 𝕜 (RademacherL1 𝕜 n) (EuclideanSpace 𝕜 (Fin n))
      (_root_.TensorProduct.map (rademacherL1Map 𝕜 n).toLinearMap LinearMap.id
        (rademacherDiagTensor 𝕜 n)) ≤ Real.sqrt n := by
  let E := EuclideanSpace 𝕜 (Fin n); let e : Fin n → E := fun k ↦ EuclideanSpace.single k (1 : 𝕜)
  let δ : (Fin n → Bool) → RademacherL1 𝕜 n := fun η ↦ PiLp.single 1 η (((2 : 𝕜)⁻¹) ^ n)
  let v : (Fin n → Bool) → E := fun η ↦ ∑ k : Fin n, (if η k then (1 : 𝕜) else -1) • e k
  have hj_ek (k : Fin n) :
      rademacherL1Map 𝕜 n (e k) = ∑ η : Fin n → Bool, (if η k then (1 : 𝕜) else -1) • δ η :=
    PiLp.ext fun η' ↦ by
      rw [rademacherL1Map_apply, piLp_sum_apply]
      simp_rw [PiLp.smul_apply, smul_eq_mul]; dsimp [e, δ]
      simp_rw [Pi.single_apply, mul_ite, mul_one, mul_zero]; simp [mul_comm]
  have hdecomp : _root_.TensorProduct.map (rademacherL1Map 𝕜 n).toLinearMap LinearMap.id
      (rademacherDiagTensor 𝕜 n) = ∑ η : Fin n → Bool, δ η ⊗ₜ[𝕜] v η := by
    rw [rademacherDiagTensor_def, map_sum, show (∑ k : Fin n, _root_.TensorProduct.map
          (rademacherL1Map 𝕜 n).toLinearMap LinearMap.id (e k ⊗ₜ[𝕜] e k)) =
        ∑ k : Fin n, ∑ η : Fin n → Bool, δ η ⊗ₜ[𝕜] ((if η k then (1 : 𝕜) else -1) • e k) from
      Finset.sum_congr rfl fun k _ ↦ by
        change rademacherL1Map 𝕜 n (e k) ⊗ₜ[𝕜] e k = _
        rw [hj_ek k, sum_tmul]; exact Finset.sum_congr rfl fun _ _ ↦ smul_tmul _ _ _,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun η _ ↦ (tmul_sum (δ η) Finset.univ _).symm
  have hδ_norm (η : Fin n → Bool) : ‖δ η‖ = (2 : ℝ)⁻¹ ^ n := by
    dsimp [δ]; rw [PiLp.norm_single, norm_pow, norm_inv, RCLike.norm_ofNat]
  have hv_norm (η : Fin n → Bool) : ‖v η‖ = Real.sqrt n := by
    rw [← Real.sqrt_sq (norm_nonneg (v η)), EuclideanSpace.norm_sq_eq]
    have hcoord (j : Fin n) : ‖v η j‖ ^ 2 = 1 := by
      have hvj : v η j = if η j then (1 : 𝕜) else -1 := by
        dsimp [v]; rw [piLp_sum_apply]
        have ht (k : Fin n) : ((if η k then (1 : 𝕜) else -1) • e k) j =
            if k = j then (if η j then 1 else -1) else 0 := by
          rw [PiLp.smul_apply, smul_eq_mul]; dsimp [e]; rw [Pi.single_apply]
          split_ifs with h1 h2 <;> subst_vars <;> simp_all
        simp_rw [ht]; simp
      rw [hvj]; split_ifs <;> simp
    simp [hcoord]
  rw [hdecomp]; refine (projectiveSeminorm_sum_tmul_le Finset.univ δ v).trans_eq ?_
  simp_rw [hδ_norm, hv_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_pow]; norm_num
end RCLikeRademacher
end RademacherKhintchine

end TensorProduct
