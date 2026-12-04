module

public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import PaperLib.Analysis.InnerProductSpace.PhaseRetrieval.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Finite-Dimensional Frame Retrieval: Phase, Sign, Conjugate Phase, and Matrix Recovery

Core theory of frame retrieval in real and complex inner product spaces: phase equivalence
(`InnerProductSpace.phaseSetoid`), entrywise conjugation (`InnerProductSpace.entrywiseConj`),
real-to-complex embedding (`InnerProductSpace.ofRealVec`), outer products
(`InnerProductSpace.outerProduct`), quotient modulus map (`InnerProductSpace.modulusQuotientMap`),
retrieval predicates (`PaperLib.InnerProductSpace.DoesPhaseRetrieval`,
`InnerProductSpace.DoesSignRetrieval`, `InnerProductSpace.DoesConjugatePhaseRetrieval`,
`InnerProductSpace.DoesMatrixRecovery`, `InnerProductSpace.HasComplementProperty`), the retrieval
hierarchy and Balan–Casazza–Edidin complement-property characterization, full-spark sufficiency,
submatrix determinant characterizations, and concrete finite-dimensional separation witnesses.

## Main declarations

- Operators & predicates: `InnerProductSpace.phaseSetoid`, `InnerProductSpace.entrywiseConj`,
  `InnerProductSpace.ofRealVec`, `InnerProductSpace.outerProduct`,
  `InnerProductSpace.modulusQuotientMap`, `PaperLib.InnerProductSpace.DoesPhaseRetrieval`,
  `InnerProductSpace.DoesSignRetrieval`, `InnerProductSpace.DoesConjugatePhaseRetrieval`,
  `InnerProductSpace.DoesMatrixRecovery`, `InnerProductSpace.HasComplementProperty`.
- Hierarchy & spark: `InnerProductSpace.DoesMatrixRecovery.doesPhaseRetrieval`,
  `InnerProductSpace.DoesPhaseRetrieval.hasComplementProperty`,
  `InnerProductSpace.doesSignRetrieval_iff_hasComplementProperty`,
  `InnerProductSpace.DoesConjugatePhaseRetrieval.doesSignRetrieval_ofRealVec`,
  `InnerProductSpace.not_doesPhaseRetrieval_ofRealVec`,
  `InnerProductSpace.doesSignRetrieval_of_isFullSpark`,
  `Matrix.IsFullSpark.doesSignRetrieval_frameCol`.
- Submatrix determinants & witnesses: `InnerProductSpace.outerProdMatrix`,
  `InnerProductSpace.doesMatrixRecovery_iff_exists_det_ne_zero`,
  `InnerProductSpace.spanFinsetSubmatrix`, `InnerProductSpace.span_finset_eq_top_iff`,
  `InnerProductSpace.finTwoSignRetrievalWitness`,
  `InnerProductSpace.finTwoMatrixRecoveryWitness`,
  `InnerProductSpace.not_doesPhaseRetrieval_orthonormalBasis`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix
open PaperLib.InnerProductSpace

namespace InnerProductSpace

/-! ### Phase equivalence, entrywise conjugation, real embedding, and outer products -/

section PhaseSetoid

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [Module 𝕜 H]

/-- Two vectors in a normed `𝕜`-module are *phase-equivalent* if `∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g`. -/
def phaseSetoid : Setoid H where
  r f g := ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g
  iseqv :=
    { refl := fun f ↦ ⟨1, norm_one, (one_smul 𝕜 f).symm⟩
      symm := fun ⟨α, hα, h⟩ ↦ ⟨α⁻¹, by rw [norm_inv, hα, inv_one], by
        rw [h, inv_smul_smul₀ (norm_ne_zero_iff.mp (hα ▸ one_ne_zero))]⟩
      trans := fun ⟨α, hα, h1⟩ ⟨β, hβ, h2⟩ ↦ ⟨α * β, by rw [norm_mul, hα, hβ, mul_one], by
        rw [h1, h2, mul_smul]⟩ }

variable {𝕜 H}

@[simp, grind =] theorem phaseSetoid_iff {f g : H} :
    (phaseSetoid 𝕜 H).r f g ↔ ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g := Iff.rfl

/-- Characterization of equality in `Quotient (phaseSetoid 𝕜 H)`. -/
theorem quotient_mk_phaseSetoid_eq_iff {f g : H} :
    Quotient.mk (phaseSetoid 𝕜 H) f = Quotient.mk (phaseSetoid 𝕜 H) g ↔
      ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g := Quotient.eq

/-- Over `ℝ`, phase equivalence reduces to sign equivalence `f = g ∨ f = -g`. -/
theorem phaseSetoid_real_iff {H' : Type*} [NormedAddCommGroup H'] [Module ℝ H'] {f g : H'} :
    (phaseSetoid ℝ H').r f g ↔ f = g ∨ f = -g := by
  rw [phaseSetoid_iff]; refine ⟨fun ⟨α, hα, hfg⟩ ↦ ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_eq zero_le_one] at hα; rcases hα with rfl | rfl <;> simp [hfg]
  · rintro (rfl | rfl) <;>
      [exact ⟨1, norm_one, (one_smul ℝ f).symm⟩; exact ⟨-1, by simp, by simp⟩]

end PhaseSetoid

section EntrywiseConj

variable {X : Type*}

/-- Entrywise complex conjugation on `EuclideanSpace ℂ X`. -/
def entrywiseConj (f : EuclideanSpace ℂ X) : EuclideanSpace ℂ X := WithLp.toLp 2 fun x ↦ star (f x)

theorem entrywiseConj_def (f : EuclideanSpace ℂ X) :
    entrywiseConj f = WithLp.toLp 2 fun x ↦ star (f x) := rfl

@[simp, grind =] theorem entrywiseConj_apply (f : EuclideanSpace ℂ X) (x : X) :
    entrywiseConj f x = star (f x) := rfl

@[simp] theorem entrywiseConj_entrywiseConj (f : EuclideanSpace ℂ X) :
    entrywiseConj (entrywiseConj f) = f := by ext x; simp

@[simp] theorem entrywiseConj_zero : entrywiseConj (0 : EuclideanSpace ℂ X) = 0 := by ext x; simp

@[simp] theorem entrywiseConj_add (f g : EuclideanSpace ℂ X) :
    entrywiseConj (f + g) = entrywiseConj f + entrywiseConj g := by ext x; simp

@[simp] theorem entrywiseConj_neg (f : EuclideanSpace ℂ X) :
    entrywiseConj (-f) = -entrywiseConj f := by ext x; simp

@[simp] theorem entrywiseConj_sub (f g : EuclideanSpace ℂ X) :
    entrywiseConj (f - g) = entrywiseConj f - entrywiseConj g := by ext x; simp

@[simp] theorem entrywiseConj_smul (c : ℂ) (f : EuclideanSpace ℂ X) :
    entrywiseConj (c • f) = star c • entrywiseConj f := by ext x; simp

theorem entrywiseConj_injective : Function.Injective (entrywiseConj (X := X)) :=
  fun _ _ h ↦ by simpa using congrArg entrywiseConj h

@[simp] theorem entrywiseConj_inj {f g : EuclideanSpace ℂ X} :
    entrywiseConj f = entrywiseConj g ↔ f = g := entrywiseConj_injective.eq_iff

/-- Entrywise conjugation is continuous on `EuclideanSpace ℂ X`. -/
@[fun_prop] theorem continuous_entrywiseConj : Continuous (entrywiseConj (X := X)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦
    continuous_star.comp (PiLp.continuous_apply 2 _ x))

@[simp] theorem inner_entrywiseConj [Fintype X] (f g : EuclideanSpace ℂ X) :
    ⟪entrywiseConj f, entrywiseConj g⟫_ℂ = star ⟪f, g⟫_ℂ := by simp [PiLp.inner_apply, mul_comm]

@[simp] theorem norm_entrywiseConj [Fintype X] (f : EuclideanSpace ℂ X) :
    ‖entrywiseConj f‖ = ‖f‖ := by simp [EuclideanSpace.norm_eq]

/-- Entrywise conjugation is an isometry of `EuclideanSpace ℂ X`. -/
theorem isometry_entrywiseConj [Fintype X] : Isometry (entrywiseConj (X := X)) :=
  AddMonoidHomClass.isometry_of_norm
    (AddMonoidHom.mk ⟨entrywiseConj, entrywiseConj_zero⟩ entrywiseConj_add) norm_entrywiseConj

/-- Canonical real-to-complex embedding `EuclideanSpace ℝ X → EuclideanSpace ℂ X`. -/
def ofRealVec (f : EuclideanSpace ℝ X) : EuclideanSpace ℂ X := WithLp.toLp 2 fun x ↦ (f x : ℂ)

theorem ofRealVec_def (f : EuclideanSpace ℝ X) :
    ofRealVec f = WithLp.toLp 2 fun x ↦ (f x : ℂ) := rfl

@[simp, grind =] theorem ofRealVec_apply (f : EuclideanSpace ℝ X) (x : X) :
    ofRealVec f x = (f x : ℂ) := rfl

@[simp] theorem entrywiseConj_ofRealVec (f : EuclideanSpace ℝ X) :
    entrywiseConj (ofRealVec f) = ofRealVec f := by ext x; simp

@[simp] theorem ofRealVec_zero : ofRealVec (0 : EuclideanSpace ℝ X) = 0 := by ext x; simp

@[simp] theorem ofRealVec_add (f g : EuclideanSpace ℝ X) :
    ofRealVec (f + g) = ofRealVec f + ofRealVec g := by ext x; simp

@[simp] theorem ofRealVec_neg (f : EuclideanSpace ℝ X) : ofRealVec (-f) = -ofRealVec f :=
  by ext x; simp

@[simp] theorem ofRealVec_sub (f g : EuclideanSpace ℝ X) :
    ofRealVec (f - g) = ofRealVec f - ofRealVec g := by ext x; simp

@[simp] theorem ofRealVec_smul (r : ℝ) (f : EuclideanSpace ℝ X) :
    ofRealVec (r • f) = (r : ℂ) • ofRealVec f := by ext x; simp

theorem ofRealVec_injective : Function.Injective (ofRealVec (X := X)) := fun _ _ h ↦
  PiLp.ext fun x ↦ Complex.ofReal_injective (congrArg (fun v : EuclideanSpace ℂ X ↦ v x) h)

@[simp] theorem ofRealVec_inj {f g : EuclideanSpace ℝ X} :
    ofRealVec f = ofRealVec g ↔ f = g := ofRealVec_injective.eq_iff

/-- The real-to-complex embedding `ofRealVec` is continuous. -/
@[fun_prop] theorem continuous_ofRealVec : Continuous (ofRealVec (X := X)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ x))

@[simp] theorem inner_ofRealVec_ofRealVec [Fintype X] (f g : EuclideanSpace ℝ X) :
    ⟪ofRealVec f, ofRealVec g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by simp [PiLp.inner_apply, mul_comm]

/-- Complex conjugation in the second slot against a real vector conjugates the inner product. -/
theorem inner_ofRealVec_left [Fintype X] (f : EuclideanSpace ℝ X) (g : EuclideanSpace ℂ X) :
    ⟪ofRealVec f, entrywiseConj g⟫_ℂ = star ⟪ofRealVec f, g⟫_ℂ := by
  rw [← entrywiseConj_ofRealVec f, inner_entrywiseConj, entrywiseConj_ofRealVec]

/-- Complex conjugation in the first slot against a real vector conjugates the inner product. -/
theorem inner_ofRealVec_right [Fintype X] (f : EuclideanSpace ℂ X) (g : EuclideanSpace ℝ X) :
    ⟪entrywiseConj f, ofRealVec g⟫_ℂ = star ⟪f, ofRealVec g⟫_ℂ := by
  rw [← entrywiseConj_ofRealVec g, inner_entrywiseConj, entrywiseConj_ofRealVec]

@[simp] theorem norm_ofRealVec [Fintype X] (f : EuclideanSpace ℝ X) : ‖ofRealVec f‖ = ‖f‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun x _ ↦ by simp)

/-- The real-to-complex embedding `ofRealVec` is an isometry. -/
theorem isometry_ofRealVec [Fintype X] : Isometry (ofRealVec (X := X)) :=
  AddMonoidHomClass.isometry_of_norm
    (AddMonoidHom.mk ⟨ofRealVec, ofRealVec_zero⟩ ofRealVec_add) norm_ofRealVec

end EntrywiseConj

section OuterProduct

variable {𝕜 X : Type*} [RCLike 𝕜]

/-- Outer product matrix `(f ⊗ g)(i, j) = f i * star (g j)` of two Euclidean vectors. -/
def outerProduct (f g : EuclideanSpace 𝕜 X) : Matrix X X 𝕜 := Matrix.of fun i j ↦ f i * star (g j)

theorem outerProduct_def (f g : EuclideanSpace 𝕜 X) :
    outerProduct f g = Matrix.of fun i j ↦ f i * star (g j) := rfl

@[simp, grind =] theorem outerProduct_apply (f g : EuclideanSpace 𝕜 X) (i j : X) :
    outerProduct f g i j = f i * star (g j) := rfl

@[simp] theorem conjTranspose_outerProduct (f g : EuclideanSpace 𝕜 X) : (outerProduct f g)ᴴ =
    outerProduct g f := by ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

@[simp] theorem outerProduct_smul_left (c : 𝕜) (f g : EuclideanSpace 𝕜 X) :
    outerProduct (c • f) g = c • outerProduct f g := by ext i j; simp [mul_assoc]

@[simp] theorem outerProduct_smul_right (c : 𝕜) (f g : EuclideanSpace 𝕜 X) :
    outerProduct f (c • g) = star c • outerProduct f g := by ext i j; simp [mul_left_comm]

theorem outerProduct_add_left (f₁ f₂ g : EuclideanSpace 𝕜 X) :
    outerProduct (f₁ + f₂) g = outerProduct f₁ g + outerProduct f₂ g := by ext i j; simp [add_mul]

theorem outerProduct_add_right (f g₁ g₂ : EuclideanSpace 𝕜 X) :
    outerProduct f (g₁ + g₂) = outerProduct f g₁ + outerProduct f g₂ := by ext i j; simp [mul_add]

@[simp] theorem outerProduct_zero_left (g : EuclideanSpace 𝕜 X) :
    outerProduct (0 : EuclideanSpace 𝕜 X) g = 0 := by ext i j; simp

@[simp] theorem outerProduct_zero_right (f : EuclideanSpace 𝕜 X) :
    outerProduct f (0 : EuclideanSpace 𝕜 X) = 0 := by ext i j; simp

theorem outerProduct_eq_vecMulVec (f g : EuclideanSpace 𝕜 X) :
    outerProduct f g = Matrix.vecMulVec f (star g) := rfl

/-- Outer product depends continuously on both Euclidean vectors. -/
@[fun_prop] theorem continuous_outerProduct :
    Continuous fun p : EuclideanSpace 𝕜 X × EuclideanSpace 𝕜 X ↦ outerProduct p.1 p.2 := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun p : EuclideanSpace 𝕜 X × EuclideanSpace 𝕜 X ↦ p.1 i * star (p.2 j); fun_prop

@[simp] theorem trace_outerProduct [Fintype X] (f g : EuclideanSpace 𝕜 X) :
    (outerProduct f g).trace = ⟪g, f⟫_𝕜 := by
  simp only [Matrix.trace, Matrix.diag_apply, outerProduct_apply, PiLp.inner_apply,
    RCLike.inner_apply', RCLike.star_def]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Action of `Matrix.toEuclideanLin (outerProduct u v)` on `w`: it equals `⟪v, w⟫_𝕜 • u`. -/
theorem toEuclideanLin_outerProduct_apply [Fintype X] [DecidableEq X]
    (u v w : EuclideanSpace 𝕜 X) : Matrix.toEuclideanLin (outerProduct u v) w = ⟪v, w⟫_𝕜 • u := by
  refine PiLp.ext fun i ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, outerProduct_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

open scoped Matrix.Norms.Frobenius in
/-- Frobenius inner product pairing with an outer product `outerProduct u v`. -/
theorem frobenius_inner_outerProduct [Fintype X] [DecidableEq X] (u v : EuclideanSpace 𝕜 X)
    (A : Matrix X X 𝕜) : ⟪outerProduct u v, A⟫_𝕜 = ⟪u, Matrix.toEuclideanLin A v⟫_𝕜 := by
  simp only [Matrix.frobenius_inner_eq_sum_conj_mul, outerProduct_apply, PiLp.inner_apply,
    RCLike.inner_apply', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    ← RCLike.star_def, star_star, map_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

open scoped Matrix.Norms.Frobenius in
/-- Frobenius inner product with `outerProduct v v` evaluates the quadratic form of `A` at `v`. -/
theorem frobenius_inner_outerProduct_right [Fintype X] [DecidableEq X] (v : EuclideanSpace 𝕜 X)
    (A : Matrix X X 𝕜) : ⟪outerProduct v v, A⟫_𝕜 = ⟪v, Matrix.toEuclideanLin A v⟫_𝕜 :=
  frobenius_inner_outerProduct v v A

/-- Trace pairing `(A * (outerProduct v v)ᴴ).trace` evaluates the quadratic form of `A` at `v`. -/
theorem trace_mul_conjTranspose_outerProduct [Fintype X] [DecidableEq X] (A : Matrix X X 𝕜)
    (v : EuclideanSpace 𝕜 X) :
    (A * (outerProduct v v)ᴴ).trace = ⟪v, Matrix.toEuclideanLin A v⟫_𝕜 := by
  rw [Matrix.trace_mul_comm]; open scoped Matrix.Norms.Frobenius in
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_outerProduct_right]

end OuterProduct

/-! ### Retrieval predicates and equivalences -/

section Phase

variable (𝕜 : Type*) {H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Quotient-lifted modulus coefficient map `Quotient (phaseSetoid 𝕜 H) → (I → ℝ)`. -/
def modulusQuotientMap (Ψ : I → H) : Quotient (phaseSetoid 𝕜 H) → I → ℝ :=
  Quotient.lift (fun f i ↦ ‖⟪Ψ i, f⟫_𝕜‖) <| by
    rintro f g ⟨α, hα, rfl⟩; exact funext fun i ↦ by simp [inner_smul_right, norm_mul, hα]

variable {𝕜}

theorem modulusQuotientMap_def (Ψ : I → H) : modulusQuotientMap 𝕜 Ψ = Quotient.lift
    (fun f i ↦ ‖⟪Ψ i, f⟫_𝕜‖) (by
      rintro f g ⟨α, hα, rfl⟩; exact funext fun i ↦ by simp [inner_smul_right, norm_mul, hα]) := rfl

@[simp, grind =] theorem modulusQuotientMap_mk (Ψ : I → H) (f : H) (i : I) :
    modulusQuotientMap 𝕜 Ψ (Quotient.mk (phaseSetoid 𝕜 H) f) i = ‖⟪Ψ i, f⟫_𝕜‖ := rfl


/-- Phase retrieval holds iff `modulusQuotientMap 𝕜 Ψ` is injective. -/
theorem doesPhaseRetrieval_iff_injective_quotient (Ψ : I → H) :
    DoesPhaseRetrieval 𝕜 Ψ ↔ Function.Injective (modulusQuotientMap 𝕜 Ψ) :=
  ⟨fun h q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ hfg ↦
    Quotient.sound (doesPhaseRetrieval_iff.mp h _ _ fun i ↦ congrFun hfg i)) hq,
   fun hinj ↦ doesPhaseRetrieval_iff.mpr fun _ _ hfg ↦
     (quotient_mk_phaseSetoid_eq_iff (𝕜 := 𝕜)).mp (hinj (funext hfg))⟩

/-- Equivalence form of `DoesPhaseRetrieval`. -/
theorem DoesPhaseRetrieval.forall_norm_inner_eq_iff {Ψ : I → H} (h : DoesPhaseRetrieval 𝕜 Ψ)
    (f g : H) : (∀ i, ‖⟪Ψ i, f⟫_𝕜‖ = ‖⟪Ψ i, g⟫_𝕜‖) ↔ ∃ α : 𝕜, ‖α‖ = 1 ∧ f = α • g :=
  ⟨doesPhaseRetrieval_iff.mp h f g,
   fun ⟨α, hα, hf⟩ i ↦ by rw [hf, inner_smul_right, norm_mul, hα, one_mul]⟩

end Phase

section Sign

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `Ψ : I → H` *does sign retrieval* if equal measurement magnitudes imply `f = g ∨ f = -g`. -/
def DoesSignRetrieval (Ψ : I → H) : Prop :=
  ∀ f g : H, (∀ i, |⟪Ψ i, f⟫_ℝ| = |⟪Ψ i, g⟫_ℝ|) → f = g ∨ f = -g

theorem doesSignRetrieval_def (Ψ : I → H) : DoesSignRetrieval Ψ =
    (∀ f g : H, (∀ i, |⟪Ψ i, f⟫_ℝ| = |⟪Ψ i, g⟫_ℝ|) → f = g ∨ f = -g) := rfl

@[simp, grind =] theorem doesSignRetrieval_iff {Ψ : I → H} : DoesSignRetrieval Ψ ↔
    ∀ f g : H, (∀ i, |⟪Ψ i, f⟫_ℝ| = |⟪Ψ i, g⟫_ℝ|) → f = g ∨ f = -g := Iff.rfl

/-- Sign retrieval in a real inner product space equals phase retrieval over `ℝ`. -/
theorem doesSignRetrieval_iff_doesPhaseRetrieval (Ψ : I → H) :
    DoesSignRetrieval Ψ ↔ DoesPhaseRetrieval ℝ Ψ := by
  rw [doesSignRetrieval_iff, doesPhaseRetrieval_iff]
  refine forall₂_congr fun f g ↦ imp_congr (forall_congr' fun i ↦ by simp [Real.norm_eq_abs]) ?_
  rw [← phaseSetoid_real_iff, phaseSetoid_iff]

/-- Sign retrieval holds iff `modulusQuotientMap ℝ Ψ` is injective. -/
theorem doesSignRetrieval_iff_injective_quotient (Ψ : I → H) :
    DoesSignRetrieval Ψ ↔ Function.Injective (modulusQuotientMap ℝ Ψ) :=
  (doesSignRetrieval_iff_doesPhaseRetrieval Ψ).trans (doesPhaseRetrieval_iff_injective_quotient Ψ)

/-- Equivalence form of `DoesSignRetrieval`. -/
theorem DoesSignRetrieval.forall_abs_inner_eq_iff {Ψ : I → H} (h : DoesSignRetrieval Ψ)
    (f g : H) : (∀ i, |⟪Ψ i, f⟫_ℝ| = |⟪Ψ i, g⟫_ℝ|) ↔ f = g ∨ f = -g :=
  ⟨h f g, fun hfg i ↦ by rcases hfg with rfl | rfl <;> simp⟩

end Sign

section ConjugatePhase

variable {X I : Type*} [Fintype X]

/-- `Ψ : I → EuclideanSpace ℂ X` *does conjugate phase retrieval* if equal measurement moduli
are equivalent to `f = α • g ∨ f = α • entrywiseConj g` for some unimodular `α : ℂ`. -/
def DoesConjugatePhaseRetrieval (Ψ : I → EuclideanSpace ℂ X) : Prop :=
  ∀ f g : EuclideanSpace ℂ X, (∀ i, ‖⟪Ψ i, f⟫_ℂ‖ = ‖⟪Ψ i, g⟫_ℂ‖) ↔
    ∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • entrywiseConj g)

theorem doesConjugatePhaseRetrieval_def (Ψ : I → EuclideanSpace ℂ X) :
    DoesConjugatePhaseRetrieval Ψ = (∀ f g : EuclideanSpace ℂ X,
      (∀ i, ‖⟪Ψ i, f⟫_ℂ‖ = ‖⟪Ψ i, g⟫_ℂ‖) ↔
        ∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • entrywiseConj g)) := rfl

@[simp, grind =] theorem doesConjugatePhaseRetrieval_iff {Ψ : I → EuclideanSpace ℂ X} :
    DoesConjugatePhaseRetrieval Ψ ↔ ∀ f g : EuclideanSpace ℂ X,
      (∀ i, ‖⟪Ψ i, f⟫_ℂ‖ = ‖⟪Ψ i, g⟫_ℂ‖) ↔
        ∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • entrywiseConj g) := Iff.rfl

/-- For a real family `fun i ↦ ofRealVec (φ i)`, conjugate phase retrieval reduces to its forward
implication. -/
theorem doesConjugatePhaseRetrieval_ofRealVec_iff (φ : I → EuclideanSpace ℝ X) :
    DoesConjugatePhaseRetrieval (fun i ↦ ofRealVec (φ i)) ↔
      ∀ f g : EuclideanSpace ℂ X, (∀ i, ‖⟪ofRealVec (φ i), f⟫_ℂ‖ = ‖⟪ofRealVec (φ i), g⟫_ℂ‖) →
        ∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • entrywiseConj g) := by
  refine ⟨fun h f g hfg ↦ (h f g).mp hfg, fun h f g ↦ ⟨h f g, fun ⟨α, hα, hfg⟩ i ↦ ?_⟩⟩
  rcases hfg with rfl | rfl; · simp [inner_smul_right, hα]
  · rw [inner_smul_right, norm_mul, hα, one_mul, inner_ofRealVec_left, norm_star]

end ConjugatePhase

section MatrixRecovery

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `Ψ : I → E` *does matrix recovery* if `∀ i, ⟪Ψ i, T (Ψ i)⟫_ℂ = 0` implies `T = 0`. -/
def DoesMatrixRecovery (Ψ : I → E) : Prop := ∀ T : E →L[ℂ] E, (∀ i, ⟪Ψ i, T (Ψ i)⟫_ℂ = 0) → T = 0

theorem doesMatrixRecovery_def (Ψ : I → E) :
    DoesMatrixRecovery Ψ = (∀ T : E →L[ℂ] E, (∀ i, ⟪Ψ i, T (Ψ i)⟫_ℂ = 0) → T = 0) := rfl

@[simp, grind =] theorem doesMatrixRecovery_iff {Ψ : I → E} :
    DoesMatrixRecovery Ψ ↔ ∀ T : E →L[ℂ] E, (∀ i, ⟪Ψ i, T (Ψ i)⟫_ℂ = 0) → T = 0 := Iff.rfl

/-- Matrix form of `DoesMatrixRecovery` on `EuclideanSpace ℂ X`. -/
theorem doesMatrixRecovery_iff_matrix {X : Type*} [Fintype X] [DecidableEq X]
    (Ψ : I → EuclideanSpace ℂ X) : DoesMatrixRecovery Ψ ↔
      ∀ A : Matrix X X ℂ, (∀ i, ⟪Ψ i, Matrix.toEuclideanLin A (Ψ i)⟫_ℂ = 0) → A = 0 :=
  ⟨fun h A hA ↦ (Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ)).injective <| by
    simpa using h (Matrix.toEuclideanCLM (𝕜 := ℂ) A) (fun i ↦ by simpa using hA i),
   fun h T hT ↦ by
    let A := (Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ)).symm T
    have hA : A = 0 := h A fun i ↦ by rw [← Matrix.toEuclideanCLM_apply]; simpa [A] using hT i
    rw [← (Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ)).apply_symm_apply T]
    change Matrix.toEuclideanCLM (n := X) (𝕜 := ℂ) A = 0; rw [hA, map_zero]⟩

private def matrixToEuclidean (X : Type*) : Matrix X X ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (X × X) :=
  { toFun := fun A ↦ WithLp.toLp 2 fun p ↦ A p.1 p.2
    invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Span characterization of `DoesMatrixRecovery` on `EuclideanSpace ℂ X`. -/
theorem doesMatrixRecovery_iff_span_outerProduct {X : Type*} [Fintype X]
    (Ψ : I → EuclideanSpace ℂ X) : DoesMatrixRecovery Ψ ↔
      Submodule.span ℂ (Set.range fun i ↦ outerProduct (Ψ i) (Ψ i)) = ⊤ := by
  classical
  let e := matrixToEuclidean X
  let S := Submodule.span ℂ (Set.range fun i ↦ e (outerProduct (Ψ i) (Ψ i)))
  have hinner (i : I) (A : Matrix X X ℂ) :
      ⟪e (outerProduct (Ψ i) (Ψ i)), e A⟫_ℂ = ⟪Ψ i, Matrix.toEuclideanLin A (Ψ i)⟫_ℂ := by
    have he (M : Matrix X X ℂ) (p : X × X) : e M p = M p.1 p.2 := rfl
    simp only [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_prod_type, he,
      outerProduct_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      simp only [RCLike.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [doesMatrixRecovery_iff_matrix, show Submodule.span ℂ (Set.range fun i ↦
      outerProduct (Ψ i) (Ψ i)) = ⊤ ↔ S = ⊤ by
    rw [← show Submodule.map e.toLinearMap (Submodule.span ℂ (Set.range fun i ↦
        outerProduct (Ψ i) (Ψ i))) = S by rw [Submodule.map_span, ← Set.range_comp]; rfl]
    exact ⟨fun h ↦ by rw [h, Submodule.map_top, LinearEquiv.range], fun h ↦
      eq_top_iff.mpr fun A _ ↦ by rcases Submodule.mem_map.mp (h ▸ Submodule.mem_top :
        e A ∈ Submodule.map e.toLinearMap _) with ⟨B, hB, hBA⟩; exact e.injective hBA ▸ hB⟩,
    ← S.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun h v hv ↦ ?_, fun h A hA ↦ e.injective (by
    rw [map_zero]; exact h (e A) ((Submodule.mem_orthogonal S (e A)).mpr fun w hw ↦
      Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ by rw [← hi, hinner i A, hA i]) (by simp)
        (fun _ _ _ _ hx hy ↦ by simp [inner_add_left, hx, hy])
        (fun c _ _ hx ↦ by simp [inner_smul_left, hx]) hw))⟩
  simpa [← e.symm_apply_eq] using h (e.symm v) fun i ↦ by
    rw [← hinner i (e.symm v), e.apply_symm_apply]
    exact (Submodule.mem_orthogonal S v).mp hv _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Dimension bound for matrix recovery: `Fintype.card X ^ 2 ≤ Fintype.card I`. -/
theorem DoesMatrixRecovery.sq_card_le {X : Type*} [Fintype X] [Fintype I]
    {Ψ : I → EuclideanSpace ℂ X} (h : DoesMatrixRecovery Ψ) :
    Fintype.card X ^ 2 ≤ Fintype.card I := by
  have hs := (doesMatrixRecovery_iff_span_outerProduct Ψ).mp h
  have hf := finrank_range_le_card (R := ℂ) fun i ↦ outerProduct (Ψ i) (Ψ i)
  dsimp only [Set.finrank] at hf
  rw [hs, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at hf; exact hf

end MatrixRecovery

section ComplementProperty

variable (𝕜 : Type*) {H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `Ψ : I → H` has the *complement property* over `𝕜` if for every `S : Set I`,
either `Ψ '' S` or `Ψ '' Sᶜ` spans `H`. -/
def HasComplementProperty (Ψ : I → H) : Prop :=
  ∀ S : Set I, Submodule.span 𝕜 (Ψ '' S) = ⊤ ∨ Submodule.span 𝕜 (Ψ '' Sᶜ) = ⊤

theorem hasComplementProperty_def (Ψ : I → H) : HasComplementProperty 𝕜 Ψ =
    (∀ S : Set I, Submodule.span 𝕜 (Ψ '' S) = ⊤ ∨ Submodule.span 𝕜 (Ψ '' Sᶜ) = ⊤) := rfl

@[simp, grind =] theorem hasComplementProperty_iff {Ψ : I → H} : HasComplementProperty 𝕜 Ψ ↔
    ∀ S : Set I, Submodule.span 𝕜 (Ψ '' S) = ⊤ ∨ Submodule.span 𝕜 (Ψ '' Sᶜ) = ⊤ := Iff.rfl

/-- Finset form of `HasComplementProperty` for finite index types. -/
theorem hasComplementProperty_iff_finset [Fintype I] [DecidableEq I] (Ψ : I → H) :
    HasComplementProperty 𝕜 Ψ ↔ ∀ S : Finset I, Submodule.span 𝕜 (Ψ '' (S : Set I)) = ⊤ ∨
      Submodule.span 𝕜 (Ψ '' ((Sᶜ : Finset I) : Set I)) = ⊤ := by
  classical
  exact ⟨fun h S ↦ by simpa [Finset.coe_compl] using h (S : Set I),
    fun h S ↦ by simpa [Set.coe_toFinset, Finset.coe_compl] using h S.toFinset⟩

end ComplementProperty

/-! ### Retrieval hierarchy, complement property, and full spark -/

/-- Matrix recovery implies phase retrieval (valid in arbitrary complex inner product spaces). -/
theorem DoesMatrixRecovery.doesPhaseRetrieval {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Ψ : I → E} (h : DoesMatrixRecovery Ψ) : DoesPhaseRetrieval ℂ Ψ := by
  rw [doesPhaseRetrieval_iff]; intro f g hfg
  have hr : rankOne ℂ f f = rankOne ℂ g g := sub_eq_zero.mp (h (rankOne ℂ f f - rankOne ℂ g g)
    fun i ↦ by
      simp only [sub_apply, rankOne_apply, inner_sub_right, inner_smul_right]
      have hm (x : E) : ⟪x, Ψ i⟫_ℂ * ⟪Ψ i, x⟫_ℂ = ((‖⟪Ψ i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm (Ψ i) x, RCLike.mul_conj, norm_inner_symm]; simp
      rw [hm f, hm g, hfg i, sub_self])
  by_cases hg : g = 0
  · subst hg; exact ⟨1, norm_one, by
      simpa using (rankOne_eq_zero (𝕜 := ℂ) (x := f) (y := f)).mp (by simpa using hr)⟩
  · by_cases hf : f = 0
    · subst hf; exact (hg (by
        simpa using (rankOne_eq_zero (𝕜 := ℂ) (x := g) (y := g)).mp (by simpa using hr.symm))).elim
    · have happ : ⟪f, f⟫_ℂ • f = ⟪g, f⟫_ℂ • g := by
        simpa [rankOne_apply] using DFunLike.congr_fun hr f
      let α : ℂ := ⟪g, f⟫_ℂ / ⟪f, f⟫_ℂ
      have hf_eq : f = α • g := by
        rw [← inv_smul_smul₀ ((inner_self_ne_zero (𝕜 := ℂ)).mpr hf) f, happ, smul_smul,
          inv_mul_eq_div]
      have hn : ‖f‖ = ‖g‖ := by
        have hnr : ‖f‖ * ‖f‖ = ‖g‖ * ‖g‖ := by simpa [norm_rankOne] using congrArg norm hr
        nlinarith [norm_nonneg f, norm_nonneg g]
      exact ⟨α, mul_right_cancel₀ (norm_ne_zero_iff.mpr hg) (by
        have h1 := congrArg norm hf_eq; rw [norm_smul, hn] at h1; linarith), hf_eq⟩

section ComplexHierarchy

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Phase retrieval implies injectivity of `TauCeti.analysisMap 𝕜 Ψ`. -/
theorem DoesPhaseRetrieval.injective_analysisMap {Ψ : I → H} (h : DoesPhaseRetrieval 𝕜 Ψ) :
    Function.Injective (TauCeti.analysisMap 𝕜 Ψ) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  exact h.eq_zero_of_forall_inner_eq_zero fun i ↦ by
    simpa [TauCeti.analysisMap_apply] using congrArg (fun v : EuclideanSpace 𝕜 I ↦ v i) hf

/-- In finite dimensions, any phase-retrieving family spans `H`. -/
theorem DoesPhaseRetrieval.span_range_eq_top [FiniteDimensional 𝕜 H] {Ψ : I → H}
    (h : DoesPhaseRetrieval 𝕜 Ψ) : Submodule.span 𝕜 (Set.range Ψ) = ⊤ := by
  rw [← (Submodule.span 𝕜 (Set.range Ψ)).orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro f hf; exact h.eq_zero_of_forall_inner_eq_zero fun i ↦
    (Submodule.mem_orthogonal _ f).mp hf (Ψ i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Necessary condition for phase retrieval in finite dimensions: complement property. -/
theorem DoesPhaseRetrieval.hasComplementProperty [FiniteDimensional 𝕜 H] {Ψ : I → H}
    (hPR : DoesPhaseRetrieval 𝕜 Ψ) : HasComplementProperty 𝕜 Ψ := by
  intro S; by_contra hnot; push Not at hnot; rcases hnot with ⟨hS₁, hS₂⟩
  obtain ⟨u, huK₁, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hS₁ ((Submodule.span 𝕜 (Ψ '' S)).orthogonal_eq_bot_iff.mp hbot))
  obtain ⟨v, hvK₂, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hS₂ ((Submodule.span 𝕜 (Ψ '' Sᶜ)).orthogonal_eq_bot_iff.mp hbot))
  have hu : ∀ i ∈ S, ⟪Ψ i, u⟫_𝕜 = 0 := fun i hi ↦
    (Submodule.mem_orthogonal _ u).mp huK₁ (Ψ i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hv : ∀ i ∉ S, ⟪Ψ i, v⟫_𝕜 = 0 := fun i hi ↦
    (Submodule.mem_orthogonal _ v).mp hvK₂ (Ψ i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  obtain ⟨α, _, hα⟩ := doesPhaseRetrieval_iff.mp hPR (u + v) (u - v) fun i ↦ by
    by_cases hi : i ∈ S <;> simp [inner_add_right, inner_sub_right, hu, hv, hi]
  by_cases hα1 : α = 1
  · subst hα1; rw [one_smul] at hα
    exact hv0 ((smul_eq_zero.mp ((show (u + v) - (u - v) = (2 : 𝕜) • v by rw [two_smul]; abel
      ).symm.trans (by rw [hα, sub_self]))).resolve_left two_ne_zero)
  · have hu_eq : u = (-((1 + α) / (1 - α))) • v := by
      rw [← inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hα1)) u, show (1 - α) • u = -(1 + α) • v by
        calc (1 - α) • u = (u + v) - α • u - v := by rw [sub_smul, one_smul]; abel
          _ = α • (u - v) - α • u - v := by rw [hα]
          _ = -(1 + α) • v := by rw [smul_sub, neg_smul, add_smul, one_smul]; abel, smul_smul]
      congr 1; ring
    exact hu0 (hPR.eq_zero_of_forall_inner_eq_zero fun i ↦ by
      by_cases hi : i ∈ S <;> [exact hu i hi; rw [hu_eq, inner_smul_right, hv i hi, mul_zero]])

end ComplexHierarchy

section RealHierarchy

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any sign-retrieving family is total: a vector orthogonal to all `Ψ i` must vanish. -/
theorem DoesSignRetrieval.eq_zero_of_forall_inner_eq_zero {Ψ : I → H}
    (h : DoesSignRetrieval Ψ) {f : H} (hf : ∀ i, ⟪Ψ i, f⟫_ℝ = 0) : f = 0 :=
  ((doesSignRetrieval_iff_doesPhaseRetrieval Ψ).mp h).eq_zero_of_forall_inner_eq_zero hf

/-- Sign retrieval implies injectivity of `TauCeti.analysisMap ℝ Ψ`. -/
theorem DoesSignRetrieval.injective_analysisMap {Ψ : I → H} (h : DoesSignRetrieval Ψ) :
    Function.Injective (TauCeti.analysisMap ℝ Ψ) :=
  DoesPhaseRetrieval.injective_analysisMap ((doesSignRetrieval_iff_doesPhaseRetrieval Ψ).mp h)

/-- In finite dimensions, any sign-retrieving family spans `H`. -/
theorem DoesSignRetrieval.span_range_eq_top [FiniteDimensional ℝ H] {Ψ : I → H}
    (h : DoesSignRetrieval Ψ) : Submodule.span ℝ (Set.range Ψ) = ⊤ :=
  DoesPhaseRetrieval.span_range_eq_top ((doesSignRetrieval_iff_doesPhaseRetrieval Ψ).mp h)

/-- Every finite-dimensional real sign-retrieving family has the complement property. -/
theorem DoesSignRetrieval.hasComplementProperty [FiniteDimensional ℝ H] {Ψ : I → H}
    (hSR : DoesSignRetrieval Ψ) : HasComplementProperty ℝ Ψ :=
  DoesPhaseRetrieval.hasComplementProperty ((doesSignRetrieval_iff_doesPhaseRetrieval Ψ).mp hSR)

/-- Any family in a real inner product space satisfying the complement property does sign
retrieval (without finite-dimensionality). -/
theorem HasComplementProperty.doesSignRetrieval {Ψ : I → H}
    (hcp : HasComplementProperty ℝ Ψ) : DoesSignRetrieval Ψ := by
  have horth (U : Set I) (hU : Submodule.span ℝ (Ψ '' U) = ⊤) (x : H)
      (hx : ∀ i ∈ U, ⟪Ψ i, x⟫_ℝ = 0) : x = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by
    have hm : x ∈ (Submodule.span ℝ (Ψ '' U))ᗮ := (Submodule.mem_orthogonal _ _).mpr fun y hy ↦
      Submodule.span_induction (fun _ ⟨i, hi, hiy⟩ ↦ by rw [← hiy, hx i hi]) (by simp)
        (fun _ _ _ _ ha hb ↦ by simp [inner_add_left, ha, hb])
        (fun c _ _ ha ↦ by simp [inner_smul_left, ha]) hy
    rw [hU] at hm; exact hm x Submodule.mem_top)
  intro f g hfg; let S : Set I := {i : I | ⟪Ψ i, f⟫_ℝ = ⟪Ψ i, g⟫_ℝ}
  rcases hcp S with hS | hSc
  · exact Or.inl (sub_eq_zero.mp (horth S hS (f - g) fun i hi ↦ by
      rw [inner_sub_right, sub_eq_zero.mpr hi]))
  · exact Or.inr (eq_neg_of_add_eq_zero_left (horth Sᶜ hSc (f + g) fun i hi ↦ by
      rw [inner_add_right, (abs_eq_abs.mp (hfg i)).resolve_left hi, neg_add_cancel]))

/-- **Balan–Casazza–Edidin characterization**: a family in a finite-dimensional real inner product
space does sign retrieval if and only if it has the complement property. -/
theorem doesSignRetrieval_iff_hasComplementProperty [FiniteDimensional ℝ H] (Ψ : I → H) :
    DoesSignRetrieval Ψ ↔ HasComplementProperty ℝ Ψ :=
  ⟨DoesSignRetrieval.hasComplementProperty, HasComplementProperty.doesSignRetrieval⟩

end RealHierarchy

/-- If `fun i ↦ ofRealVec (φ i)` does conjugate phase retrieval, then `φ` does sign retrieval. -/
theorem DoesConjugatePhaseRetrieval.doesSignRetrieval_ofRealVec {X I : Type*} [Fintype X]
    {φ : I → EuclideanSpace ℝ X} (h : DoesConjugatePhaseRetrieval (fun i ↦ ofRealVec (φ i))) :
    DoesSignRetrieval φ := by
  intro f g hfg
  obtain ⟨α, hα, hbr⟩ := (h (ofRealVec f) (ofRealVec g)).mp fun i ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hfg i
  have hof : ofRealVec f = α • ofRealVec g :=
    hbr.elim id fun heq ↦ by simpa [entrywiseConj_ofRealVec] using heq
  by_cases hg : g = 0
  · subst hg; exact Or.inl (ofRealVec_injective (by simpa using hof))
  · obtain ⟨x, hx⟩ : ∃ x : X, g x ≠ 0 := by by_contra h0; push Not at h0; exact hg (PiLp.ext h0)
    have hα_real : α = (α.re : ℂ) := Complex.ext rfl ((mul_eq_zero.mp (by
      simpa [Complex.mul_im] using (congrArg Complex.im
        (congrArg (fun v : EuclideanSpace ℂ X ↦ v x) hof)).symm)).resolve_right hx)
    rcases abs_eq zero_le_one |>.mp (by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hα_real]; exact hα : |α.re| = 1) with
      h1 | h1
    · rw [hα_real, h1, Complex.ofReal_one, one_smul] at hof; exact Or.inl (ofRealVec_injective hof)
    · rw [hα_real, h1, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
        ← ofRealVec_neg] at hof; exact Or.inr (ofRealVec_injective hof)

/-- No real-valued family in `EuclideanSpace ℂ X` with `2 ≤ Fintype.card X` can do complex phase
retrieval. -/
theorem not_doesPhaseRetrieval_ofRealVec {X I : Type*} [Fintype X] (hX : 2 ≤ Fintype.card X)
    (φ : I → EuclideanSpace ℝ X) : ¬ DoesPhaseRetrieval ℂ (fun i ↦ ofRealVec (φ i)) := by
  classical
  intro hPR; obtain ⟨x₀, x₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
  let f : EuclideanSpace ℂ X :=
    EuclideanSpace.single x₀ (1 : ℂ) + Complex.I • EuclideanSpace.single x₁ (1 : ℂ)
  obtain ⟨α, _, hα⟩ := doesPhaseRetrieval_iff.mp hPR f (entrywiseConj f) fun i ↦ by
    rw [inner_ofRealVec_left, norm_star]
  have h0 : (1 : ℂ) = α * 1 := by simpa [f, hne] using congrArg (· x₀) hα
  have h1 : Complex.I = α * (-Complex.I) := by simpa [f, hne.symm] using congrArg (· x₁) hα
  rw [mul_one] at h0; rw [← h0, one_mul] at h1
  exact Complex.I_ne_zero ((mul_eq_zero.mp
    (by linear_combination h1 : (2 : ℂ) * Complex.I = 0)).resolve_left two_ne_zero)

/-- Sharpness of `2 ≤ Fintype.card X` in `not_doesPhaseRetrieval_ofRealVec`. -/
theorem doesPhaseRetrieval_fin_one_unit :
    DoesPhaseRetrieval ℂ (fun _ : Fin 1 ↦ ofRealVec (WithLp.toLp 2 ![1])) := by
  rw [doesPhaseRetrieval_iff]; intro f g hfg
  have h0 : ‖f 0‖ = ‖g 0‖ := by simpa [PiLp.inner_apply] using hfg 0
  by_cases hg0 : g 0 = 0
  · exact ⟨1, norm_one, PiLp.ext fun i ↦ by
      fin_cases i; simp [norm_eq_zero.mp (h0.trans (by simp [hg0])), hg0]⟩
  · exact ⟨f 0 / g 0, by simp [h0, hg0], PiLp.ext fun i ↦ by
      fin_cases i; simp [div_mul_cancel₀ _ hg0]⟩

/-- If the column matrix of `Ψ : I → EuclideanSpace ℝ X` has full spark and
`2 * Fintype.card X ≤ Fintype.card I + 1`, then `Ψ` has the complement property. -/
theorem hasComplementProperty_of_isFullSpark {X I : Type*} [Fintype X] [Fintype I]
    {Ψ : I → EuclideanSpace ℝ X} (hfull : Matrix.IsFullSpark (Matrix.of fun x i ↦ Ψ i x))
    (hcard : 2 * Fintype.card X ≤ Fintype.card I + 1) : HasComplementProperty ℝ Ψ := by
  classical
  let Φ : Matrix X I ℝ := Matrix.of fun x i ↦ Ψ i x
  have hs (T : Finset I) (hT : Fintype.card X ≤ T.card) :
      Submodule.span ℝ (Ψ '' (T : Set I)) = ⊤ := by
    obtain ⟨T₀, hT₀T, hT₀c⟩ := Finset.exists_subset_card_eq hT
    have hli : LinearIndependent ℝ fun j : T₀ ↦ Ψ j.1 := by
      have := Matrix.linearIndependent_of_card_lt_sparkNat
        (by rw [hT₀c, hfull.sparkNat_eq]; omega : T₀.card < Matrix.sparkNat Φ)
      simpa [show ∀ i, Matrix.frameCol Φ i = Ψ i from fun _ ↦ PiLp.ext fun _ ↦ rfl] using this
    exact top_unique ((hli.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_coe, hT₀c, finrank_euclideanSpace])).symm.le.trans
      (Submodule.span_mono <| by rintro _ ⟨j, rfl⟩; exact ⟨j.1, hT₀T j.2, rfl⟩))
  rw [hasComplementProperty_iff_finset]; intro S; have := Finset.card_add_card_compl S
  rcases le_or_gt (Fintype.card X) S.card with h1 | h1 <;>
    [exact Or.inl (hs S h1); exact Or.inr (hs Sᶜ (by omega))]

/-- If the column matrix of `Ψ : I → EuclideanSpace ℝ X` has full spark and
`2 * Fintype.card X ≤ Fintype.card I + 1`, then `Ψ` does sign retrieval. -/
theorem doesSignRetrieval_of_isFullSpark {X I : Type*} [Fintype X] [Fintype I]
    {Ψ : I → EuclideanSpace ℝ X} (hfull : Matrix.IsFullSpark (Matrix.of fun x i ↦ Ψ i x))
    (hcard : 2 * Fintype.card X ≤ Fintype.card I + 1) : DoesSignRetrieval Ψ :=
  (hasComplementProperty_of_isFullSpark hfull hcard).doesSignRetrieval

end InnerProductSpace

namespace Matrix

open InnerProductSpace

/-- A real full-spark matrix `Φ : Matrix X I ℝ` with `2 * Fintype.card X ≤ Fintype.card I + 1`
has the complement property on its column family `Matrix.frameCol Φ`. -/
theorem IsFullSpark.hasComplementProperty_frameCol {X I : Type*} [Fintype X] [Fintype I]
    {Φ : Matrix X I ℝ} (hfull : IsFullSpark Φ) (hcard : 2 * Fintype.card X ≤ Fintype.card I + 1) :
    HasComplementProperty ℝ (frameCol Φ) :=
  hasComplementProperty_of_isFullSpark ((show (Matrix.of fun x i ↦ frameCol Φ i x) = Φ from
    Matrix.ext fun _ _ ↦ rfl) ▸ hfull) hcard

/-- A real full-spark matrix `Φ : Matrix X I ℝ` with `2 * Fintype.card X ≤ Fintype.card I + 1`
does sign retrieval on its column family `Matrix.frameCol Φ`. -/
theorem IsFullSpark.doesSignRetrieval_frameCol {X I : Type*} [Fintype X] [Fintype I]
    {Φ : Matrix X I ℝ} (hfull : IsFullSpark Φ) (hcard : 2 * Fintype.card X ≤ Fintype.card I + 1) :
    DoesSignRetrieval (frameCol Φ) := (hfull.hasComplementProperty_frameCol hcard).doesSignRetrieval

end Matrix

/-! ### Submatrix determinant characterizations -/

namespace InnerProductSpace

private lemma matrix_det_ne_zero_of_linearIndependent_cols {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {A : Matrix n n K} (hli : LinearIndependent K A.col) : A.det ≠ 0 := fun hdet ↦ by
  obtain ⟨v, hv, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv (funext (Fintype.linearIndependent_iff.mp hli v (funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hm i)))

private lemma span_range_eq_top_iff_exists_linearIndependent {K W J D : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype D]
    (hd : Module.finrank K W = Fintype.card D) (v : J → W) :
    Submodule.span K (Set.range v) = ⊤ ↔ ∃ f : D ↪ J, LinearIndependent K (v ∘ f) := by
  refine ⟨fun hspan ↦ ?_, fun ⟨f, hli⟩ ↦ top_unique ((hli.span_eq_top_of_card_eq_finrank'
    hd.symm).symm.le.trans (Submodule.span_mono <| by rintro _ ⟨q, rfl⟩; exact ⟨f q, rfl⟩))⟩
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' K v
  have hfin_κ : Finite κ := ha_li.finite; let _ := Fintype.ofFinite κ
  have hcard : Fintype.card D = Fintype.card κ := by
    have := linearIndependent_iff_card_eq_finrank_span.mp ha_li
    dsimp only [Set.finrank] at this; rw [ha_span, hspan, finrank_top, hd] at this; exact this.symm
  let e := Fintype.equivOfCardEq hcard
  exact ⟨⟨a ∘ e, ha_inj.comp e.injective⟩, ha_li.comp e e.injective⟩

/-- Matrix whose columns are the vectorized outer products `Ψ i ⊗ Ψ i`. -/
def outerProdMatrix {X I : Type*} (Ψ : I → EuclideanSpace ℂ X) : Matrix (X × X) I ℂ :=
  Matrix.of fun p i ↦ Ψ i p.1 * star (Ψ i p.2)

theorem outerProdMatrix_def {X I : Type*} (Ψ : I → EuclideanSpace ℂ X) :
    outerProdMatrix Ψ = Matrix.of fun p i ↦ Ψ i p.1 * star (Ψ i p.2) := rfl

@[simp, grind =] theorem outerProdMatrix_apply {X I : Type*} (Ψ : I → EuclideanSpace ℂ X)
    (p : X × X) (i : I) : outerProdMatrix Ψ p i = Ψ i p.1 * star (Ψ i p.2) := rfl

/-- `Ψ` does matrix recovery iff some `(X × X) × (X × X)` submatrix of `outerProdMatrix Ψ` has
nonzero determinant. -/
theorem doesMatrixRecovery_iff_exists_det_ne_zero {X I : Type*} [Fintype X] [DecidableEq X]
    [Finite I] (Ψ : I → EuclideanSpace ℂ X) :
    DoesMatrixRecovery Ψ ↔ ∃ f : (X × X) ↪ I, ((outerProdMatrix Ψ).submatrix id f).det ≠ 0 := by
  let _ := Fintype.ofFinite I
  rw [doesMatrixRecovery_iff_span_outerProduct, span_range_eq_top_iff_exists_linearIndependent
    (D := X × X) (by rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]) _]
  refine exists_congr fun f ↦ ⟨fun hli ↦ matrix_det_ne_zero_of_linearIndependent_cols (by
    rw [Fintype.linearIndependent_iff] at hli ⊢; intro c hc
    refine hli c (Matrix.ext fun p₁ p₂ ↦ ?_)
    simpa [outerProdMatrix, outerProduct_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.col] using congrFun hc (p₁, p₂)), fun hdet ↦ by
    have hc := Matrix.linearIndependent_cols_of_det_ne_zero hdet
    rw [Fintype.linearIndependent_iff] at hc ⊢; intro c h0; refine hc c (funext fun p ↦ ?_)
    simpa [outerProdMatrix, outerProduct_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.col] using congrArg (fun M : Matrix X X ℂ ↦ M p.1 p.2) h0⟩

/-- Square submatrix formed by an embedding `f : X ↪ T` into a subset `T : Finset I`. -/
def spanFinsetSubmatrix {X I : Type*} (T : Finset I) (f : X ↪ T)
    (φ : I → EuclideanSpace ℝ X) : Matrix X X ℝ := Matrix.of fun x y ↦ φ (f y).1 x

theorem spanFinsetSubmatrix_def {X I : Type*} (T : Finset I) (f : X ↪ T)
    (φ : I → EuclideanSpace ℝ X) :
    spanFinsetSubmatrix T f φ = Matrix.of fun x y ↦ φ (f y).1 x := rfl

@[simp, grind =] theorem spanFinsetSubmatrix_apply {X I : Type*} (T : Finset I) (f : X ↪ T)
    (φ : I → EuclideanSpace ℝ X) (x y : X) :
    spanFinsetSubmatrix T f φ x y = φ (f y).1 x := rfl

/-- The subfamily indexed by `T : Finset I` spans `EuclideanSpace ℝ X` iff some square submatrix
has nonzero determinant. -/
theorem span_finset_eq_top_iff {X I : Type*} [Fintype X] [DecidableEq X] (T : Finset I)
    (φ : I → EuclideanSpace ℝ X) : Submodule.span ℝ (φ '' (T : Set I)) = ⊤ ↔
      ∃ f : X ↪ T, (spanFinsetSubmatrix T f φ).det ≠ 0 := by
  rw [show φ '' (T : Set I) = Set.range fun t : T ↦ φ t.1 by ext v; simp,
    span_range_eq_top_iff_exists_linearIndependent (D := X) finrank_euclideanSpace]
  refine exists_congr fun f ↦ ⟨fun hli ↦ matrix_det_ne_zero_of_linearIndependent_cols (by
    rw [Fintype.linearIndependent_iff] at hli ⊢; intro c hc; refine hli c (PiLp.ext fun x ↦ ?_)
    simpa [spanFinsetSubmatrix, Finset.sum_apply, smul_eq_mul, Matrix.col] using congrFun hc x),
    fun hdet ↦ by
    have hc := Matrix.linearIndependent_cols_of_det_ne_zero hdet
    rw [Fintype.linearIndependent_iff] at hc ⊢; intro c h0; refine hc c (funext fun x ↦ ?_)
    simpa [spanFinsetSubmatrix, Finset.sum_apply, smul_eq_mul, Matrix.col]
      using congrArg (fun v : EuclideanSpace ℝ X ↦ v x) h0⟩

/-! ### O(2) outer-product characterization of conjugate phase retrieval -/

section OuterProductO2

variable {X : Type*}

private lemma linearIndependent_pair_surjective_inner [Fintype X] {a b : EuclideanSpace ℝ X}
    (hli : LinearIndependent ℝ ![a, b]) :
    Function.Surjective fun v : EuclideanSpace ℝ X ↦ (⟪a, v⟫_ℝ, ⟪b, v⟫_ℝ) := by
  let L : EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![⟪a, v⟫_ℝ, ⟪b, v⟫_ℝ]
      map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [inner_smul_right] }
  have htop : LinearMap.range L = ⊤ := by
    rw [← (LinearMap.range L).orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro y hy
    have hy0 := (Submodule.mem_orthogonal _ y).mp hy _ ⟨y 0 • a + y 1 • b, rfl⟩
    have hdot : ⟪L (y 0 • a + y 1 • b), y⟫_ℝ = ⟪y 0 • a + y 1 • b, y 0 • a + y 1 • b⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, real_inner_comm a b]
    exact PiLp.ext fun i ↦ Fintype.linearIndependent_iff.mp hli y
      (by rw [Fin.sum_univ_two]; simpa using inner_self_eq_zero.mp (hdot ▸ hy0)) i
  intro ⟨x, y⟩
  obtain ⟨v, hv⟩ := (htop ▸ Submodule.mem_top : WithLp.toLp 2 ![x, y] ∈ LinearMap.range L)
  exact ⟨v, Prod.ext (by simpa [L] using congrArg (· 0) hv) (by simpa [L] using congrArg (· 1) hv)⟩

private lemma linDep_pair_exists {a b : EuclideanSpace ℝ X} (h : ¬ LinearIndependent ℝ ![a, b]) :
    ∃ u : EuclideanSpace ℝ X, ∃ s₁ s₂ : ℝ, a = s₁ • u ∧ b = s₂ • u := by
  rw [Fintype.linearIndependent_iff] at h; push Not at h; obtain ⟨r, hr, i₀, hi₀⟩ := h
  have hr01 : r 0 • a + r 1 • b = 0 := by simpa [Fin.sum_univ_two] using hr
  fin_cases i₀ <;> dsimp at hi₀
  · exact ⟨b, -(r 1 / r 0), 1, by rw [← inv_smul_smul₀ hi₀ a, eq_neg_of_add_eq_zero_left hr01,
      smul_neg, smul_smul, div_eq_inv_mul, mul_comm, neg_smul], (one_smul ℝ b).symm⟩
  · exact ⟨a, 1, -(r 0 / r 1), (one_smul ℝ a).symm, by rw [← inv_smul_smul₀ hi₀ b,
      eq_neg_of_add_eq_zero_right hr01, smul_neg, smul_smul, div_eq_inv_mul, mul_comm, neg_smul]⟩

private lemma o2_to_unit_complex (a b c d : EuclideanSpace ℝ X) {q₁₁ q₂₁ q₁₂ q₂₂ : ℝ}
    (hc : q₁₁ • a + q₂₁ • b = c) (hd : q₁₂ • a + q₂₂ • b = d) (h10 : q₁₁ ^ 2 + q₁₂ ^ 2 = 1)
    (h01 : q₂₁ ^ 2 + q₂₂ ^ 2 = 1) (h11 : q₁₁ * q₂₁ + q₁₂ * q₂₂ = 0) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ (ofRealVec a + Complex.I • ofRealVec b =
      α • (ofRealVec c + Complex.I • ofRealVec d) ∨ ofRealVec a + Complex.I • ofRealVec b =
      α • entrywiseConj (ofRealVec c + Complex.I • ofRealVec d)) := by
  have hnorm (s : ℝ) (hs : s ^ 2 = 1) : ‖(q₁₁ : ℂ) + (s : ℂ) * Complex.I * (q₁₂ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; nlinarith [h10, hs]
  have hdet : (q₁₁ * q₂₂ - q₁₂ * q₂₁) ^ 2 = 1 := by
    rw [show (q₁₁ * q₂₂ - q₁₂ * q₂₁) ^ 2 = (q₁₁ ^ 2 + q₁₂ ^ 2) * (q₂₁ ^ 2 + q₂₂ ^ 2) -
      (q₁₁ * q₂₁ + q₁₂ * q₂₂) ^ 2 by ring, h10, h01, h11]; norm_num
  rcases sq_eq_one_iff.mp hdet with hd1 | hd1
  · have h1 : q₁₁ = q₂₂ := by nlinarith [sq_nonneg (q₁₁ - q₂₂), sq_nonneg (q₁₂ + q₂₁)]
    have h2 : q₂₁ = -q₁₂ := by nlinarith [sq_nonneg (q₁₁ - q₂₂), sq_nonneg (q₁₂ + q₂₁)]
    refine ⟨(q₁₁ : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I * (q₁₂ : ℂ), hnorm (-1) (by norm_num),
      Or.inl (PiLp.ext fun x ↦ ?_)⟩
    have hcx := congrArg (· x) hc.symm; have hdx := congrArg (· x) hd.symm
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2, ← h1] at hcx hdx
    apply Complex.ext <;> simp [hcx, hdx] <;>
      [linear_combination -(a x) * h10; linear_combination -(b x) * h10]
  · have h1 : q₂₂ = -q₁₁ := by nlinarith [sq_nonneg (q₁₁ + q₂₂), sq_nonneg (q₁₂ - q₂₁)]
    have h2 : q₂₁ = q₁₂ := by nlinarith [sq_nonneg (q₁₁ + q₂₂), sq_nonneg (q₁₂ - q₂₁)]
    refine ⟨(q₁₁ : ℂ) + (1 : ℝ) * Complex.I * (q₁₂ : ℂ), hnorm 1 (by norm_num),
      Or.inr (PiLp.ext fun x ↦ ?_)⟩
    have hcx := congrArg (· x) hc.symm; have hdx := congrArg (· x) hd.symm
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, h2] at hcx hdx
    apply Complex.ext <;> simp [hcx, hdx] <;>
      [linear_combination -(a x) * h10; linear_combination -(b x) * h10]

/-- Equality of rank-2 real outer product sums `a ⊗ a + b ⊗ b = c ⊗ c + d ⊗ d` holds iff
`a + i b` equals `α (c + i d)` or `α (c - i d)` for some unimodular `α : ℂ`. -/
theorem outerProduct_real_add_eq_iff [Finite X] (a b c d : EuclideanSpace ℝ X) :
    outerProduct a a + outerProduct b b = outerProduct c c + outerProduct d d ↔
      ∃ α : ℂ, ‖α‖ = 1 ∧ (ofRealVec a + Complex.I • ofRealVec b =
        α • (ofRealVec c + Complex.I • ofRealVec d) ∨ ofRealVec a + Complex.I • ofRealVec b =
        α • entrywiseConj (ofRealVec c + Complex.I • ofRealVec d)) := by
  let _ := Fintype.ofFinite X
  let f := ofRealVec a + Complex.I • ofRealVec b; let g := ofRealVec c + Complex.I • ofRealVec d
  refine ⟨fun hmat ↦ ?_, fun ⟨α, hα, hbr⟩ ↦ ?_⟩
  · have hquad (v : EuclideanSpace ℝ X) :
        ⟪a, v⟫_ℝ ^ 2 + ⟪b, v⟫_ℝ ^ 2 = ⟪c, v⟫_ℝ ^ 2 + ⟪d, v⟫_ℝ ^ 2 := by
      classical
      have hid (u₁ u₂ : EuclideanSpace ℝ X) : ⟪u₁, v⟫_ℝ ^ 2 + ⟪u₂, v⟫_ℝ ^ 2 =
          ⟪v, Matrix.toEuclideanLin (outerProduct u₁ u₁ + outerProduct u₂ u₂) v⟫_ℝ := by
        simp [map_add, inner_add_right, toEuclideanLin_outerProduct_apply, inner_smul_right,
          real_inner_comm v, sq]
      rw [hid a b, hid c d, hmat]
    have hcd (S : Set (EuclideanSpace ℝ X)) (haS : a ∈ Submodule.span ℝ S)
        (hbS : b ∈ Submodule.span ℝ S) :
        ∀ u ∈ ({c, d} : Set (EuclideanSpace ℝ X)), u ∈ Submodule.span ℝ S := fun u hu ↦ by
      rw [← (Submodule.span ℝ S).orthogonal_orthogonal, Submodule.mem_orthogonal]; intro v hv
      have hqv := hquad v
      rw [(Submodule.mem_orthogonal _ v).mp hv a haS, (Submodule.mem_orthogonal _ v).mp hv b hbS,
        zero_pow two_ne_zero, add_zero] at hqv
      have hc0 : ⟪c, v⟫_ℝ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ⟪d, v⟫_ℝ])
      have hd0 : ⟪d, v⟫_ℝ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ⟪c, v⟫_ℝ])
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl <;> [rw [real_inner_comm, hc0]; rw [real_inner_comm, hd0]]
    by_cases hli : LinearIndependent ℝ ![a, b]
    · obtain ⟨q₁₁, q₂₁, hc⟩ := Submodule.mem_span_pair.mp (hcd {a, b}
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) c (by simp))
      obtain ⟨q₁₂, q₂₂, hd⟩ := Submodule.mem_span_pair.mp (hcd {a, b}
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) d (by simp))
      have hid_xy (x y : ℝ) :
          x ^ 2 + y ^ 2 = (q₁₁ * x + q₂₁ * y) ^ 2 + (q₁₂ * x + q₂₂ * y) ^ 2 := by
        obtain ⟨v, hv⟩ := linearIndependent_pair_surjective_inner hli (x, y)
        have hv1 : ⟪a, v⟫_ℝ = x := congrArg Prod.fst hv
        have hv2 : ⟪b, v⟫_ℝ = y := congrArg Prod.snd hv
        have hqv := hquad v
        rw [← hc, ← hd, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, conj_trivial, conj_trivial,
          hv1, hv2] at hqv
        exact hqv
      have h10 : q₁₁ ^ 2 + q₁₂ ^ 2 = 1 := by simpa using (hid_xy 1 0).symm
      have h01 : q₂₁ ^ 2 + q₂₂ ^ 2 = 1 := by simpa using (hid_xy 0 1).symm
      exact o2_to_unit_complex a b c d hc hd h10 h01 (by have := hid_xy 1 1; nlinarith)
    · obtain ⟨u, s₁, s₂, rfl, rfl⟩ := linDep_pair_exists hli
      by_cases hu : u = 0
      · subst hu
        have hc0 : c = 0 := by
          have h := (hquad c).symm; simp at h
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ⟪d, c⟫_ℝ]))
        have hd0 : d = 0 := by
          have h := (hquad d).symm; simp at h
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ⟪c, d⟫_ℝ]))
        exact ⟨1, norm_one, Or.inl (by simp [hc0, hd0])⟩
      · obtain ⟨t₁, hc⟩ := Submodule.mem_span_singleton.mp (hcd {u} (Submodule.smul_mem _ s₁
          (Submodule.subset_span rfl)) (Submodule.smul_mem _ s₂ (Submodule.subset_span rfl)) c
          (by simp))
        obtain ⟨t₂, hd⟩ := Submodule.mem_span_singleton.mp (hcd {u} (Submodule.smul_mem _ s₁
          (Submodule.subset_span rfl)) (Submodule.smul_mem _ s₂ (Submodule.subset_span rfl)) d
          (by simp))
        have hqu := hquad u; simp only [← hc, ← hd, inner_smul_left, conj_trivial,
          real_inner_self_eq_norm_sq, mul_pow] at hqu
        have hst : s₁ ^ 2 + s₂ ^ 2 = t₁ ^ 2 + t₂ ^ 2 := mul_right_cancel₀
          (pow_pos (pow_pos (norm_pos_iff.mpr hu) 2) 2).ne' (by linarith)
        let z₁ : ℂ := (s₁ : ℂ) + Complex.I * (s₂ : ℂ); let z₂ : ℂ := (t₁ : ℂ) + Complex.I * (t₂ : ℂ)
        have hnz : ‖z₁‖ = ‖z₂‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq]; simp [z₁, z₂, Complex.normSq_apply]; linarith [hst]
        by_cases hz₂ : z₂ = 0
        · have hz₁ : z₁ = 0 := norm_eq_zero.mp (hnz.trans (by simp [hz₂]))
          simp only [z₁, z₂, Complex.ext_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
            Complex.zero_re, Complex.add_im, Complex.mul_im, one_mul, zero_add,
            Complex.zero_im] at hz₁ hz₂
          exact ⟨1, norm_one, Or.inl (by simp [hz₁.1, hz₁.2, ← hc, ← hd, hz₂.1, hz₂.2])⟩
        · refine ⟨z₁ / z₂, by simp [hnz, hz₂], Or.inl (PiLp.ext fun x ↦ ?_)⟩
          rw [show (ofRealVec (s₁ • u) + Complex.I • ofRealVec (s₂ • u)) x = z₁ * (u x : ℂ) by
            simp [z₁]; ring, PiLp.smul_apply, smul_eq_mul,
            show (ofRealVec c + Complex.I • ofRealVec d) x = z₂ * (u x : ℂ) by
              simp [← hc, ← hd, z₂]; ring, ← mul_assoc, div_mul_cancel₀ _ hz₂]
  · have hm (w : EuclideanSpace ℂ X) (hw : f = α • w) : outerProduct f f = outerProduct w w := by
      rw [hw, outerProduct_smul_left, outerProduct_smul_right, smul_smul,
        show α * star α = 1 by rw [RCLike.star_def, RCLike.mul_conj, hα]; simp, one_smul]
    ext x y; rcases hbr with hfg | hfg
    · simpa [f, g, outerProduct_apply, Complex.mul_re] using
        congrArg (Complex.re <| · x y) (hm g hfg)
    · simpa [f, g, outerProduct_apply, Complex.mul_re] using
        congrArg (Complex.re <| · x y) (hm (entrywiseConj g) hfg)

/-- Outer-product characterization of conjugate phase retrieval for a real family. -/
theorem doesConjugatePhaseRetrieval_ofRealVec_iff_outerProduct {I : Type*} [Fintype X]
    (φ : I → EuclideanSpace ℝ X) : DoesConjugatePhaseRetrieval (fun i ↦ ofRealVec (φ i)) ↔
      ∀ a b c d : EuclideanSpace ℝ X,
        (∀ i, ⟪φ i, a⟫_ℝ ^ 2 + ⟪φ i, b⟫_ℝ ^ 2 = ⟪φ i, c⟫_ℝ ^ 2 + ⟪φ i, d⟫_ℝ ^ 2) →
        outerProduct a a + outerProduct b b = outerProduct c c + outerProduct d d := by
  rw [doesConjugatePhaseRetrieval_ofRealVec_iff]
  have hid (w u v : EuclideanSpace ℝ X) :
      ‖⟪ofRealVec w, ofRealVec u + Complex.I • ofRealVec v⟫_ℂ‖ ^ 2 =
        ⟪w, u⟫_ℝ ^ 2 + ⟪w, v⟫_ℝ ^ 2 := by
    rw [inner_add_right, inner_smul_right, inner_ofRealVec_ofRealVec,
      inner_ofRealVec_ofRealVec, ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, sq]
  refine ⟨fun h a b c d hquad ↦ (outerProduct_real_add_eq_iff a b c d).mpr (h _ _ fun i ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hid, hid, hquad i])), fun h f g hm ↦ ?_⟩
  let a : EuclideanSpace ℝ X := WithLp.toLp 2 fun x ↦ (f x).re
  let b : EuclideanSpace ℝ X := WithLp.toLp 2 fun x ↦ (f x).im
  let c : EuclideanSpace ℝ X := WithLp.toLp 2 fun x ↦ (g x).re
  let d : EuclideanSpace ℝ X := WithLp.toLp 2 fun x ↦ (g x).im
  have hfe : f = ofRealVec a + Complex.I • ofRealVec b := PiLp.ext fun x ↦ by
    simp [a, b, mul_comm Complex.I, Complex.re_add_im]
  have hge : g = ofRealVec c + Complex.I • ofRealVec d := PiLp.ext fun x ↦ by
    simp [c, d, mul_comm Complex.I, Complex.re_add_im]
  rw [hfe, hge]; refine (outerProduct_real_add_eq_iff a b c d).mp (h a b c d fun i ↦ ?_)
  have hi := congrArg (· ^ 2) (hm i); rwa [hfe, hge, hid, hid] at hi

end OuterProductO2

/-! ### Concrete finite-dimensional separation and non-vacuity witnesses -/

/-- Concrete 3-vector real frame `(e₀, e₁, e₀ + e₁)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def finTwoSignRetrievalWitness : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

/-- The column matrix of `finTwoSignRetrievalWitness` has full spark. -/
theorem isFullSpark_finTwoSignRetrievalWitness : Matrix.IsFullSpark
    (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ finTwoSignRetrievalWitness j i) := by
  refine Matrix.isFullSpark_of_forall_det_submatrix_ne_zero (by decide) fun cols ↦ ?_
  have hne : cols 0 ≠ cols 1 := cols.injective.ne (by decide)
  rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  generalize cols 0 = c0 at hne ⊢; generalize cols 1 = c1 at hne ⊢
  fin_cases c0 <;> fin_cases c1 <;> simp_all [finTwoSignRetrievalWitness]

/-- `finTwoSignRetrievalWitness` does sign retrieval in `EuclideanSpace ℝ (Fin 2)`. -/
theorem doesSignRetrieval_finTwoSignRetrievalWitness :
    DoesSignRetrieval finTwoSignRetrievalWitness :=
  doesSignRetrieval_of_isFullSpark isFullSpark_finTwoSignRetrievalWitness (by decide)

/-- `fun j ↦ ofRealVec (finTwoSignRetrievalWitness j)` does conjugate phase retrieval. -/
theorem doesConjugatePhaseRetrieval_finTwoSignRetrievalWitness :
    DoesConjugatePhaseRetrieval (fun j ↦ ofRealVec (finTwoSignRetrievalWitness j)) := by
  rw [doesConjugatePhaseRetrieval_ofRealVec_iff_outerProduct]; intro a b c d hq
  have h0 := hq 0; have h1 := hq 1; have h2 := hq 2
  simp only [finTwoSignRetrievalWitness, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, PiLp.add_apply, PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
    zero_ne_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- `fun j ↦ ofRealVec (finTwoSignRetrievalWitness j)` fails complex phase retrieval. -/
theorem not_doesPhaseRetrieval_finTwoSignRetrievalWitness :
    ¬ DoesPhaseRetrieval ℂ (fun j ↦ ofRealVec (finTwoSignRetrievalWitness j)) :=
  not_doesPhaseRetrieval_ofRealVec (by decide) finTwoSignRetrievalWitness

/-- `fun j ↦ ofRealVec (finTwoSignRetrievalWitness j)` fails matrix recovery. -/
theorem not_doesMatrixRecovery_finTwoSignRetrievalWitness :
    ¬ DoesMatrixRecovery (fun j ↦ ofRealVec (finTwoSignRetrievalWitness j)) :=
  fun h ↦ by have := h.sq_card_le; simp at this

/-- An orthonormal basis in dimension `≥ 2` never does phase retrieval. -/
theorem not_doesPhaseRetrieval_orthonormalBasis {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (b : OrthonormalBasis ι 𝕜 E) : ¬ DoesPhaseRetrieval 𝕜 b := by
  intro hPR; obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  obtain ⟨α, _, hα⟩ := doesPhaseRetrieval_iff.mp hPR (b i₀ + b i₁) (b i₀ - b i₁) fun i ↦ by
    by_cases h0 : i = i₀ <;>
    by_cases h1 : i = i₁ <;> simp_all [inner_add_right, inner_sub_right, b.inner_eq_zero, Ne.symm]
  have c0 := congrArg (⟪b i₀, ·⟫_𝕜) hα; have c1 := congrArg (⟪b i₁, ·⟫_𝕜) hα
  simp only [inner_smul_right, inner_add_right, inner_sub_right, b.inner_eq_one,
    b.inner_eq_zero hne, b.inner_eq_zero hne.symm, add_zero, zero_add, sub_zero, zero_sub] at c0 c1
  rw [(by simpa using c0.symm : α = 1), mul_neg_one] at c1
  exact two_ne_zero (by linear_combination c1 : (2 : 𝕜) = 0)

/-- The standard orthonormal basis of `EuclideanSpace ℂ (Fin 2)` fails phase retrieval. -/
theorem not_doesPhaseRetrieval_basisFun_fin_two :
    ¬ DoesPhaseRetrieval ℂ (EuclideanSpace.basisFun (Fin 2) ℂ) :=
  not_doesPhaseRetrieval_orthonormalBasis (by decide) (EuclideanSpace.basisFun (Fin 2) ℂ)

/-- The standard orthonormal basis of `EuclideanSpace ℂ (Fin 2)` fails matrix recovery. -/
theorem not_doesMatrixRecovery_basisFun_fin_two :
    ¬ DoesMatrixRecovery (EuclideanSpace.basisFun (Fin 2) ℂ) :=
  fun h ↦ not_doesPhaseRetrieval_basisFun_fin_two h.doesPhaseRetrieval

/-- Concrete 4-vector family `(e₀, e₁, e₀ + e₁, e₀ + i • e₁)` in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def finTwoMatrixRecoveryWitness : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => EuclideanSpace.single 0 1 | 1 => EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  | 3 => EuclideanSpace.single 0 1 + Complex.I • EuclideanSpace.single 1 1

/-- `finTwoMatrixRecoveryWitness` does matrix recovery in `EuclideanSpace ℂ (Fin 2)`. -/
theorem doesMatrixRecovery_finTwoMatrixRecoveryWitness :
    DoesMatrixRecovery finTwoMatrixRecoveryWitness := by
  rw [doesMatrixRecovery_iff_matrix]; intro A hA
  have h0 := hA 0; have h1 := hA 1; have h2 := hA 2; have h3 := hA 3
  simp only [finTwoMatrixRecoveryWitness, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.inner_apply, RCLike.inner_apply', Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_ne_one, mul_one,
    mul_zero, map_zero, zero_mul, add_zero, zero_add, Complex.conj_I,
    map_one, one_mul] at h0 h1 h2 h3
  rw [h0, h1] at h2 h3
  have hd : A 0 1 - A 1 0 = 0 := (mul_eq_zero.mp (by linear_combination h3 :
    Complex.I * (A 0 1 - A 1 0) = 0)).resolve_left Complex.I_ne_zero
  have hs : A 0 1 + A 1 0 = 0 := by linear_combination h2
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, (by linear_combination (hs + hd) / 2 :
    A 0 1 = 0), (by linear_combination (hs - hd) / 2 : A 1 0 = 0)]

/-- `finTwoMatrixRecoveryWitness` does complex phase retrieval in `EuclideanSpace ℂ (Fin 2)`. -/
theorem doesPhaseRetrieval_finTwoMatrixRecoveryWitness :
    DoesPhaseRetrieval ℂ finTwoMatrixRecoveryWitness :=
  doesMatrixRecovery_finTwoMatrixRecoveryWitness.doesPhaseRetrieval

end InnerProductSpace
