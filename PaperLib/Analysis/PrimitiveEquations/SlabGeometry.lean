module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cylindrical Slab Geometry, Periodic Parity Spaces, and Weak Temporal Derivatives

Euclidean coordinate splitting between $\mathbb{R}^2 \times \mathbb{R}$ and $\mathbb{R}^3$,
cylindrical slabs $\Gamma \times (a, b)$ and periodic boxes
$(0, L_1) \times (0, L_2) \times (-h, h)$, vertical reflection parity symmetries, and weak
$L^2(\Omega)$ temporal derivatives for the three-dimensional viscous primitive equations.

## Main declarations

* `TauCeti.PDE.slabJoin`, `TauCeti.PDE.slabHoriz`, `TauCeti.PDE.slabVert`,
  `TauCeti.PDE.slabLinearEquiv`, `TauCeti.PDE.slabHomeomorph`, `TauCeti.PDE.slabMeasurableEquiv`,
  `TauCeti.PDE.measurePreserving_slabMeasurableEquiv`: coordinate splitting and equivalences.
* `TauCeti.PDE.slabCyl`, `TauCeti.PDE.cylSlabOpens`, `TauCeti.PDE.cylTopBoundary`,
  `TauCeti.PDE.cylBottomBoundary`, `TauCeti.PDE.slabLateralBoundary`,
  `TauCeti.PDE.volume_cylSlab`, `TauCeti.PDE.setIntegral_cylSlab`: cylindrical slabs, boundaries,
  product volume, and Fubini decomposition.
* `TauCeti.PDE.periodicRect`, `TauCeti.PDE.extPeriodicRect`, `TauCeti.PDE.periodicBox`,
  `TauCeti.PDE.extPeriodicBox`, `TauCeti.PDE.periodicBoxOpens`, `TauCeti.PDE.extPeriodicBoxOpens`,
  `TauCeti.PDE.setIntegral_periodicBox`: fundamental and extended periodic boxes.
* `TauCeti.PDE.IsBoxPeriodic`, `TauCeti.PDE.vertReflect`, `TauCeti.PDE.IsEvenInZ`,
  `TauCeti.PDE.IsOddInZ`, `TauCeti.PDE.measurePreserving_vertReflect`,
  `TauCeti.PDE.IsOddInZ.setIntegral_periodicBox_eq_zero`: periodicity, parity, and witnesses.
* `TauCeti.PDE.HasScalarWeakTimeDerivOn`, `TauCeti.PDE.HasScalarWeakTimeDerivGlobal`,
  `TauCeti.PDE.HasHorizWeakTimeDerivOn`, `TauCeti.PDE.HasHorizWeakTimeDerivGlobal`,
  `TauCeti.PDE.HasScalarWeakTimeDerivOn.ae_eq_of_eq_init`,
  `TauCeti.PDE.HasHorizWeakTimeDerivOn.ae_eq_of_eq_init`: weak $L^2(\Omega)$ temporal derivatives.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Euclidean coordinate splitting -/

section CoordinateSplitting

/-- Joins horizontal $x_h \in \mathbb{R}^2$ and vertical $z \in \mathbb{R}$ into $\mathbb{R}^3$. -/
def slabJoin (xh : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![xh 0, xh 1, z]

/-- Horizontal projection $x \mapsto (x_0, x_1) \in \mathbb{R}^2$ on $\mathbb{R}^3$. -/
def slabHoriz (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1]

/-- Vertical projection $x \mapsto x_2 \in \mathbb{R}$ on $\mathbb{R}^3$. -/
def slabVert (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 2

section
variable (c : ℝ) (xh xh₁ xh₂ : EuclideanSpace ℝ (Fin 2)) (z z₁ z₂ : ℝ)
  (x y : EuclideanSpace ℝ (Fin 3))
/-- Definitional unfolding of `slabJoin`. -/
theorem slabJoin_def : slabJoin xh z = WithLp.toLp 2 ![xh 0, xh 1, z] := rfl

/-- Definitional unfolding of `slabHoriz`. -/
theorem slabHoriz_def : slabHoriz x = WithLp.toLp 2 ![x 0, x 1] := rfl

/-- Definitional unfolding of `slabVert`. -/
theorem slabVert_def : slabVert x = x 2 := rfl

/-- First horizontal coordinate of `slabJoin xh z`. -/
@[simp, grind =] theorem slabJoin_apply_zero : slabJoin xh z 0 = xh 0 := rfl

/-- Second horizontal coordinate of `slabJoin xh z`. -/
@[simp, grind =] theorem slabJoin_apply_one : slabJoin xh z 1 = xh 1 := rfl

/-- Vertical coordinate of `slabJoin xh z`. -/
@[simp, grind =] theorem slabJoin_apply_two : slabJoin xh z 2 = z := rfl

/-- First coordinate of `slabHoriz x`. -/
@[simp, grind =] theorem slabHoriz_apply_zero : slabHoriz x 0 = x 0 := rfl

/-- Second coordinate of `slabHoriz x`. -/
@[simp, grind =] theorem slabHoriz_apply_one : slabHoriz x 1 = x 1 := rfl

/-- Evaluation formula for `slabVert x`. -/
theorem slabVert_apply : slabVert x = x 2 := rfl

/-- Horizontal projection cancels `slabJoin`. -/
@[simp, grind =] theorem slabHoriz_slabJoin : slabHoriz (slabJoin xh z) = xh := by
  ext i; fin_cases i <;> rfl

/-- Vertical projection cancels `slabJoin`. -/
@[simp, grind =] theorem slabVert_slabJoin : slabVert (slabJoin xh z) = z := rfl

/-- Reconstructing $x \in \mathbb{R}^3$ from its horizontal and vertical projections. -/
@[simp, grind =] theorem slabJoin_slabHoriz_slabVert :
    slabJoin (slabHoriz x) (slabVert x) = x := by ext i; fin_cases i <;> rfl

/-- `slabJoin` sends $(0, 0)$ to $0 \in \mathbb{R}^3$. -/
@[simp, grind =] theorem slabJoin_zero : slabJoin 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Additivity of `slabJoin` in both arguments. -/
@[simp, grind =] theorem slabJoin_add :
    slabJoin (xh₁ + xh₂) (z₁ + z₂) = slabJoin xh₁ z₁ + slabJoin xh₂ z₂ := by
  ext i; fin_cases i <;> rfl

/-- Scalar homogeneity of `slabJoin`. -/
@[simp, grind =] theorem slabJoin_smul : slabJoin (c • xh) (c * z) = c • slabJoin xh z := by
  ext i; fin_cases i <;> rfl

/-- Horizontal projection of $0 \in \mathbb{R}^3$ is $0 \in \mathbb{R}^2$. -/
@[simp, grind =] theorem slabHoriz_zero : slabHoriz 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Vertical projection of $0 \in \mathbb{R}^3$ is $0 \in \mathbb{R}$. -/
@[simp, grind =] theorem slabVert_zero : slabVert 0 = 0 := rfl

/-- Additivity of `slabHoriz`. -/
@[simp, grind =] theorem slabHoriz_add : slabHoriz (x + y) = slabHoriz x + slabHoriz y := by
  ext i; fin_cases i <;> rfl

/-- Scalar homogeneity of `slabHoriz`. -/
@[simp, grind =] theorem slabHoriz_smul : slabHoriz (c • x) = c • slabHoriz x := by
  ext i; fin_cases i <;> rfl

/-- Additivity of `slabVert`. -/
@[simp, grind =] theorem slabVert_add : slabVert (x + y) = slabVert x + slabVert y := rfl

/-- Scalar homogeneity of `slabVert`. -/
@[simp, grind =] theorem slabVert_smul : slabVert (c • x) = c * slabVert x := rfl

/-- Pythagorean norm identity $\|\mathrm{slabJoin}(x_h, z)\|^2 = \|x_h\|^2 + z^2$. -/
theorem norm_sq_slabJoin : ‖slabJoin xh z‖ ^ 2 = ‖xh‖ ^ 2 + z ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [slabJoin_apply_zero, slabJoin_apply_one, slabJoin_apply_two, Real.norm_eq_abs, sq_abs]
end

/-- Equality characterization for `slabJoin` in terms of its horizontal and vertical components. -/
@[simp, grind =] theorem slabJoin_eq_iff {xh₁ xh₂ : EuclideanSpace ℝ (Fin 2)} {z₁ z₂ : ℝ} :
    slabJoin xh₁ z₁ = slabJoin xh₂ z₂ ↔ xh₁ = xh₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨by simpa only [slabHoriz_slabJoin] using congrArg slabHoriz h,
    by simpa only [slabVert_slabJoin] using congrArg slabVert h⟩,
   fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

/-- The coordinate pairing $(x_h, z) \mapsto \mathrm{slabJoin}(x_h, z)$ is injective. -/
theorem slabJoin_injective : Function.Injective (Function.uncurry slabJoin) := by
  rintro ⟨xh₁, z₁⟩ ⟨xh₂, z₂⟩ h; obtain ⟨rfl, rfl⟩ := slabJoin_eq_iff.mp h; rfl

/-- Linear equivalence $\mathbb{R}^2 \times \mathbb{R} \simeq_{\mathbb{R}} \mathbb{R}^3$. -/
def slabLinearEquiv : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := slabJoin p.1 p.2
  invFun x := (slabHoriz x, slabVert x)
  map_add' p q := slabJoin_add p.1 q.1 p.2 q.2
  map_smul' c p := slabJoin_smul c p.1 p.2
  left_inv p := Prod.ext (slabHoriz_slabJoin p.1 p.2) (slabVert_slabJoin p.1 p.2)
  right_inv x := slabJoin_slabHoriz_slabVert x

/-- Homeomorphism $\mathbb{R}^2 \times \mathbb{R} \simeq_t \mathbb{R}^3$. -/
def slabHomeomorph : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := slabJoin p.1 p.2
  invFun x := (slabHoriz x, slabVert x)
  left_inv p := Prod.ext (slabHoriz_slabJoin p.1 p.2) (slabVert_slabJoin p.1 p.2)
  right_inv x := slabJoin_slabHoriz_slabVert x
  continuous_toFun := (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
    · exact continuous_snd
  continuous_invFun := Continuous.prodMk
    ((PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
      · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)

/-- Measurable equivalence $\mathbb{R}^2 \times \mathbb{R} \simeq_m \mathbb{R}^3$. -/
def slabMeasurableEquiv : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  slabHomeomorph.toMeasurableEquiv

/-- Forward evaluation formula for `slabLinearEquiv`. -/
@[simp, grind =] theorem slabLinearEquiv_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    slabLinearEquiv p = slabJoin p.1 p.2 := rfl

/-- Inverse evaluation formula for `slabLinearEquiv`. -/
@[simp, grind =] theorem slabLinearEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    slabLinearEquiv.symm x = (slabHoriz x, slabVert x) := rfl

/-- Forward evaluation formula for `slabHomeomorph`. -/
@[simp, grind =] theorem slabHomeomorph_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    slabHomeomorph p = slabJoin p.1 p.2 := rfl

/-- Inverse evaluation formula for `slabHomeomorph`. -/
@[simp, grind =] theorem slabHomeomorph_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    slabHomeomorph.symm x = (slabHoriz x, slabVert x) := rfl

/-- Forward evaluation formula for `slabMeasurableEquiv`. -/
@[simp, grind =] theorem slabMeasurableEquiv_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    slabMeasurableEquiv p = slabJoin p.1 p.2 := rfl

/-- Inverse evaluation formula for `slabMeasurableEquiv`. -/
@[simp, grind =] theorem slabMeasurableEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    slabMeasurableEquiv.symm x = (slabHoriz x, slabVert x) := rfl

private def slabLpLinearIsometryEquiv :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := slabJoin p.ofLp.1 p.ofLp.2
  invFun x := WithLp.toLp 2 (slabHoriz x, slabVert x)
  map_add' p q := slabJoin_add p.ofLp.1 q.ofLp.1 p.ofLp.2 q.ofLp.2
  map_smul' c p := slabJoin_smul c p.ofLp.1 p.ofLp.2
  left_inv p := (WithLp.equiv 2 _).injective
    (Prod.ext (slabHoriz_slabJoin p.ofLp.1 p.ofLp.2) (slabVert_slabJoin p.ofLp.1 p.ofLp.2))
  right_inv x := slabJoin_slabHoriz_slabVert x
  norm_map' p := by
    have hsq : ‖slabJoin p.ofLp.1 p.ofLp.2‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_slabJoin, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `slabMeasurableEquiv` preserves Lebesgue measure from $\mathbb{R}^2 \times \mathbb{R}$ to
$\mathbb{R}^3$. -/
theorem measurePreserving_slabMeasurableEquiv :
    MeasurePreserving slabMeasurableEquiv (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  have heq : (slabMeasurableEquiv : (EuclideanSpace ℝ (Fin 2) × ℝ) → EuclideanSpace ℝ (Fin 3)) =
      slabLpLinearIsometryEquiv ∘ WithLp.toLp 2 := rfl
  rw [heq]
  exact slabLpLinearIsometryEquiv.measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 2)) ℝ)

end CoordinateSplitting

/-! ### 2. Cylindrical slabs $\Gamma \times (a, b)$ -/

section CylindricalSlabs

/-- Cylindrical slab $\Gamma \times (a, b) \subseteq \mathbb{R}^3$. -/
def slabCyl (Γ : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | slabHoriz x ∈ Γ ∧ slabVert x ∈ Ioo a b}

/-- Upper horizontal boundary $\Gamma \times \{b\} \subseteq \mathbb{R}^3$. -/
def cylTopBoundary (Γ : Set (EuclideanSpace ℝ (Fin 2))) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) := {x | slabHoriz x ∈ Γ ∧ slabVert x = b}

/-- Lower horizontal boundary $\Gamma \times \{a\} \subseteq \mathbb{R}^3$. -/
def cylBottomBoundary (Γ : Set (EuclideanSpace ℝ (Fin 2))) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) := {x | slabHoriz x ∈ Γ ∧ slabVert x = a}

/-- Lateral vertical wall $\partial\Gamma \times [a, b] \subseteq \mathbb{R}^3$. -/
def slabLateralBoundary (Γ : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) := {x | slabHoriz x ∈ frontier Γ ∧ slabVert x ∈ Icc a b}

section
variable (Γ : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ)
/-- Definitional unfolding of `slabCyl`. -/
theorem slabCyl_def : slabCyl Γ a b = {x | slabHoriz x ∈ Γ ∧ slabVert x ∈ Ioo a b} := rfl

/-- Definitional unfolding of `cylTopBoundary`. -/
theorem cylTopBoundary_def : cylTopBoundary Γ b = {x | slabHoriz x ∈ Γ ∧ slabVert x = b} := rfl

/-- Definitional unfolding of `cylBottomBoundary`. -/
theorem cylBottomBoundary_def :
    cylBottomBoundary Γ a = {x | slabHoriz x ∈ Γ ∧ slabVert x = a} := rfl

/-- Definitional unfolding of `slabLateralBoundary`. -/
theorem slabLateralBoundary_def :
    slabLateralBoundary Γ a b = {x | slabHoriz x ∈ frontier Γ ∧ slabVert x ∈ Icc a b} := rfl

/-- The preimage of `slabCyl Γ a b` under `slabMeasurableEquiv` is the product `Γ ×ˢ Ioo a b`. -/
theorem preimage_slabMeasurableEquiv_cylSlab :
    slabMeasurableEquiv ⁻¹' slabCyl Γ a b = Γ ×ˢ Ioo a b := by
  ext ⟨xh, z⟩
  simp only [mem_preimage, slabMeasurableEquiv_apply, slabCyl, mem_ofPred_eq, slabHoriz_slabJoin,
    slabVert_slabJoin, mem_prod]

/-- Product volume formula $|\Gamma \times (a, b)| = |\Gamma| \cdot |(a, b)|$. -/
theorem volume_cylSlab : volume (slabCyl Γ a b) = volume Γ * volume (Ioo a b) := by
  rw [← measurePreserving_slabMeasurableEquiv.measure_preimage_emb
    slabMeasurableEquiv.measurableEmbedding, preimage_slabMeasurableEquiv_cylSlab,
    Measure.prod_prod]

/-- Disjointness of $\Gamma \times (a, b)$ from $\Gamma \times \{b\}$. -/
theorem disjoint_cylSlab_cylTopBoundary : Disjoint (slabCyl Γ a b) (cylTopBoundary Γ b) :=
  disjoint_left.mpr fun _ hx htop ↦ by linarith [hx.2.2, htop.2]

/-- Disjointness of $\Gamma \times (a, b)$ from $\Gamma \times \{a\}$. -/
theorem disjoint_cylSlab_cylBottomBoundary : Disjoint (slabCyl Γ a b) (cylBottomBoundary Γ a) :=
  disjoint_left.mpr fun _ hx hbot ↦ by linarith [hx.2.1, hbot.2]
end

section
variable {Γ : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
/-- Membership characterization for `slabCyl`. -/
@[simp, grind =] theorem mem_cylSlab :
    x ∈ slabCyl Γ a b ↔ slabHoriz x ∈ Γ ∧ a < slabVert x ∧ slabVert x < b := Iff.rfl

/-- Membership characterization for `cylTopBoundary`. -/
@[simp, grind =] theorem mem_cylTopBoundary :
    x ∈ cylTopBoundary Γ b ↔ slabHoriz x ∈ Γ ∧ slabVert x = b := Iff.rfl

/-- Membership characterization for `cylBottomBoundary`. -/
@[simp, grind =] theorem mem_cylBottomBoundary :
    x ∈ cylBottomBoundary Γ a ↔ slabHoriz x ∈ Γ ∧ slabVert x = a := Iff.rfl

/-- Membership characterization for `slabLateralBoundary`. -/
@[simp, grind =] theorem mem_cylLateralBoundary :
    x ∈ slabLateralBoundary Γ a b ↔
      slabHoriz x ∈ frontier Γ ∧ a ≤ slabVert x ∧ slabVert x ≤ b := Iff.rfl

/-- Membership of `slabJoin xh z` in `slabCyl Γ a b`. -/
theorem slabJoin_mem_cylSlab {xh : EuclideanSpace ℝ (Fin 2)} {z : ℝ} :
    slabJoin xh z ∈ slabCyl Γ a b ↔ xh ∈ Γ ∧ a < z ∧ z < b := by
  simp only [mem_cylSlab, slabHoriz_slabJoin, slabVert_slabJoin]

/-- If $\Gamma \subseteq \mathbb{R}^2$ is open, then $\Gamma \times (a, b)$ is open. -/
theorem isOpen_cylSlab (hΓ : IsOpen Γ) (a b : ℝ) : IsOpen (slabCyl Γ a b) := by
  have heq : slabCyl Γ a b = slabHomeomorph.symm ⁻¹' (Γ ×ˢ Ioo a b) := by
    ext x; simp only [mem_cylSlab, mem_preimage, slabHomeomorph_symm_apply, mem_prod, mem_Ioo]
  rw [heq]; exact (hΓ.prod isOpen_Ioo).preimage slabHomeomorph.symm.continuous

/-- If $\Gamma \subseteq \mathbb{R}^2$ is bounded, then $\Gamma \times (a, b)$ is bounded. -/
theorem isBounded_cylSlab (hΓ : Bornology.IsBounded Γ) (a b : ℝ) :
    Bornology.IsBounded (slabCyl Γ a b) := by
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearMap := slabLinearEquiv.toLinearMap, cont := slabHomeomorph.continuous }
  have himg : slabCyl Γ a b = L '' (Γ ×ˢ Ioo a b) := by
    ext x; refine ⟨fun hx ↦ ⟨(slabHoriz x, slabVert x), hx, slabJoin_slabHoriz_slabVert x⟩, ?_⟩
    rintro ⟨⟨xh, z⟩, h, rfl⟩; exact slabJoin_mem_cylSlab.mpr h
  rw [himg]; exact L.lipschitzWith.isBounded_image (hΓ.prod (isBounded_Ioo a b))

/-- Nonemptiness of $\Gamma \times (a, b)$ when $\Gamma$ is nonempty and $a < b$. -/
theorem nonempty_cylSlab (hΓ : Γ.Nonempty) (hab : a < b) : (slabCyl Γ a b).Nonempty :=
  let ⟨xh, hxh⟩ := hΓ
  ⟨slabJoin xh ((a + b) / 2), slabJoin_mem_cylSlab.mpr ⟨hxh, by linarith, by linarith⟩⟩

/-- When $b \le a$, the open cylindrical slab $\Gamma \times (a, b)$ is empty. -/
theorem cylSlab_empty_of_ge (Γ : Set (EuclideanSpace ℝ (Fin 2))) (hba : b ≤ a) :
    slabCyl Γ a b = ∅ := by
  ext x; simp only [mem_cylSlab, mem_empty_iff_false, iff_false, not_and]; intro _ ha hb; linarith

/-- Every cylindrical slab over a bounded base has finite three-dimensional Lebesgue measure. -/
theorem volume_cylSlab_lt_top (hΓ : Bornology.IsBounded Γ) (a b : ℝ) :
    volume (slabCyl Γ a b) < ⊤ := (isBounded_cylSlab hΓ a b).measure_lt_top

/-- Disjointness of $\Gamma \times (a, b)$ from $\partial\Gamma \times [a, b]$ for open $\Gamma$. -/
theorem disjoint_cylSlab_cylLateralBoundary (hΓ : IsOpen Γ) (a b : ℝ) :
    Disjoint (slabCyl Γ a b) (slabLateralBoundary Γ a b) :=
  disjoint_left.mpr fun _ hx hlat ↦ hlat.1.2 (hΓ.interior_eq.symm ▸ hx.1)

/-- Pullback of integrability on $\Gamma \times (a, b)$ to the restricted product measure. -/
theorem integrable_prod_restrict_of_integrableOn_cylSlab {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : IntegrableOn f (slabCyl Γ a b) volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f (slabJoin p.1 p.2))
      ((volume.restrict Γ).prod (volume.restrict (Ioo a b))) := by
  have hf_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f (slabMeasurableEquiv p))
      (Γ ×ˢ Ioo a b) (volume.prod volume) := by
    rw [← preimage_slabMeasurableEquiv_cylSlab]
    exact (measurePreserving_slabMeasurableEquiv.integrableOn_comp_preimage
      slabMeasurableEquiv.measurableEmbedding).mpr hf
  rw [Measure.prod_restrict]; exact hf_prod

/-- Fubini decomposition of a set integral on $\Gamma \times (a, b)$. -/
theorem setIntegral_cylSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : IntegrableOn f (slabCyl Γ a b) volume) :
    ∫ x in slabCyl Γ a b, f x = ∫ xh in Γ, ∫ z in Ioo a b, f (slabJoin xh z) := by
  have hf_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f (slabJoin p.1 p.2))
      (Γ ×ˢ Ioo a b) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact integrable_prod_restrict_of_integrableOn_cylSlab hf
  rw [← measurePreserving_slabMeasurableEquiv.setIntegral_preimage_emb
    slabMeasurableEquiv.measurableEmbedding f (slabCyl Γ a b),
    preimage_slabMeasurableEquiv_cylSlab]
  exact setIntegral_prod (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f (slabJoin p.1 p.2)) hf_prod
end

/-- Open-set bundle for $\Gamma \times (a, b)$ over an open base $\Gamma$. -/
def cylSlabOpens (Γ : Set (EuclideanSpace ℝ (Fin 2))) (hΓ : IsOpen Γ) (a b : ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨slabCyl Γ a b, isOpen_cylSlab hΓ a b⟩

/-- Coercion of `cylSlabOpens` to `Set` equals `slabCyl`. -/
@[simp, grind =] theorem coe_cylSlabOpens (Γ : Set (EuclideanSpace ℝ (Fin 2))) (hΓ : IsOpen Γ)
    (a b : ℝ) : (cylSlabOpens Γ hΓ a b : Set (EuclideanSpace ℝ (Fin 3))) = slabCyl Γ a b := rfl

/-- Membership characterization for `cylSlabOpens`. -/
@[simp, grind =] theorem mem_cylSlabOpens {Γ : Set (EuclideanSpace ℝ (Fin 2))} {hΓ : IsOpen Γ}
    {a b : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ cylSlabOpens Γ hΓ a b ↔ slabHoriz x ∈ Γ ∧ a < slabVert x ∧ slabVert x < b := Iff.rfl

end CylindricalSlabs

/-! ### 3. Fundamental and extended periodic boxes -/

section PeriodicBoxes

/-- Open horizontal rectangle $(0, L_1) \times (0, L_2) \subseteq \mathbb{R}^2$. -/
def periodicRect (L₁ L₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {xh | xh 0 ∈ Ioo 0 L₁ ∧ xh 1 ∈ Ioo 0 L₂}

/-- Extended open horizontal rectangle $(-L_1, 2L_1) \times (-L_2, 2L_2) \subseteq \mathbb{R}^2$. -/
def extPeriodicRect (L₁ L₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {xh | xh 0 ∈ Ioo (-L₁) (2 * L₁) ∧ xh 1 ∈ Ioo (-L₂) (2 * L₂)}

/-- Open symmetric periodic box $(0, L_1) \times (0, L_2) \times (-h, h) \subseteq \mathbb{R}^3$. -/
def periodicBox (L₁ L₂ h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  slabCyl (periodicRect L₁ L₂) (-h) h

/-- Extended open periodic box
$(-L_1, 2L_1) \times (-L_2, 2L_2) \times (-2h, 2h) \subseteq \mathbb{R}^3$. -/
def extPeriodicBox (L₁ L₂ h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  slabCyl (extPeriodicRect L₁ L₂) (-2 * h) (2 * h)

/-- Definitional unfolding of `periodicRect`. -/
theorem periodicRect_def (L₁ L₂ : ℝ) :
    periodicRect L₁ L₂ = {xh | xh 0 ∈ Ioo 0 L₁ ∧ xh 1 ∈ Ioo 0 L₂} := rfl

/-- Definitional unfolding of `extPeriodicRect`. -/
theorem extPeriodicRect_def (L₁ L₂ : ℝ) :
    extPeriodicRect L₁ L₂ = {xh | xh 0 ∈ Ioo (-L₁) (2 * L₁) ∧ xh 1 ∈ Ioo (-L₂) (2 * L₂)} := rfl

/-- Definitional unfolding of `periodicBox`. -/
theorem periodicBox_def (L₁ L₂ h : ℝ) :
    periodicBox L₁ L₂ h = slabCyl (periodicRect L₁ L₂) (-h) h := rfl

/-- Definitional unfolding of `extPeriodicBox`. -/
theorem extPeriodicBox_def (L₁ L₂ h : ℝ) :
    extPeriodicBox L₁ L₂ h = slabCyl (extPeriodicRect L₁ L₂) (-2 * h) (2 * h) := rfl

/-- Membership characterization for `periodicRect`. -/
@[simp, grind =] theorem mem_periodicRect {L₁ L₂ : ℝ} {xh : EuclideanSpace ℝ (Fin 2)} :
    xh ∈ periodicRect L₁ L₂ ↔ (0 < xh 0 ∧ xh 0 < L₁) ∧ (0 < xh 1 ∧ xh 1 < L₂) := Iff.rfl

/-- Membership characterization for `extPeriodicRect`. -/
@[simp, grind =] theorem mem_extPeriodicRect {L₁ L₂ : ℝ} {xh : EuclideanSpace ℝ (Fin 2)} :
    xh ∈ extPeriodicRect L₁ L₂ ↔
      (-L₁ < xh 0 ∧ xh 0 < 2 * L₁) ∧ (-L₂ < xh 1 ∧ xh 1 < 2 * L₂) := Iff.rfl

/-- Membership characterization for `periodicBox`. -/
@[simp, grind =] theorem mem_periodicBox {L₁ L₂ h : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ periodicBox L₁ L₂ h ↔
      ((0 < x 0 ∧ x 0 < L₁) ∧ (0 < x 1 ∧ x 1 < L₂)) ∧ (-h < x 2 ∧ x 2 < h) := Iff.rfl

/-- Membership characterization for `extPeriodicBox`. -/
@[simp, grind =] theorem mem_extPeriodicBox {L₁ L₂ h : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ extPeriodicBox L₁ L₂ h ↔
      ((-L₁ < x 0 ∧ x 0 < 2 * L₁) ∧ (-L₂ < x 1 ∧ x 1 < 2 * L₂)) ∧
      (-2 * h < x 2 ∧ x 2 < 2 * h) := Iff.rfl

private lemma isOpen_rect2D (a₁ b₁ a₂ b₂ : ℝ) :
    IsOpen {xh : EuclideanSpace ℝ (Fin 2) | xh 0 ∈ Ioo a₁ b₁ ∧ xh 1 ∈ Ioo a₂ b₂} :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma isBounded_rect2D (a₁ b₁ a₂ b₂ : ℝ) :
    Bornology.IsBounded {xh : EuclideanSpace ℝ (Fin 2) | xh 0 ∈ Ioo a₁ b₁ ∧ xh 1 ∈ Ioo a₂ b₂} := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      cont := (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp <| continuous_pi fun i ↦ by
        fin_cases i; exacts [continuous_fst, continuous_snd] }
  have himg : {xh : EuclideanSpace ℝ (Fin 2) | xh 0 ∈ Ioo a₁ b₁ ∧ xh 1 ∈ Ioo a₂ b₂} =
      L '' (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := by
    ext xh; refine ⟨fun h ↦ ⟨(xh 0, xh 1), h, by ext i; fin_cases i <;> rfl⟩, ?_⟩
    rintro ⟨⟨x0, x1⟩, h, rfl⟩; exact h
  rw [himg]
  exact L.lipschitzWith.isBounded_image ((isBounded_Ioo a₁ b₁).prod (isBounded_Ioo a₂ b₂))

section
variable (L₁ L₂ h : ℝ)
/-- The fundamental horizontal rectangle `periodicRect L₁ L₂` is open in $\mathbb{R}^2$. -/
theorem isOpen_periodicRect : IsOpen (periodicRect L₁ L₂) := isOpen_rect2D 0 L₁ 0 L₂

/-- The fundamental horizontal rectangle `periodicRect L₁ L₂` is bounded in $\mathbb{R}^2$. -/
theorem isBounded_periodicRect : Bornology.IsBounded (periodicRect L₁ L₂) :=
  isBounded_rect2D 0 L₁ 0 L₂

/-- The extended horizontal rectangle `extPeriodicRect L₁ L₂` is open in $\mathbb{R}^2$. -/
theorem isOpen_extPeriodicRect : IsOpen (extPeriodicRect L₁ L₂) :=
  isOpen_rect2D (-L₁) (2 * L₁) (-L₂) (2 * L₂)

/-- The extended horizontal rectangle `extPeriodicRect L₁ L₂` is bounded in $\mathbb{R}^2$. -/
theorem isBounded_extPeriodicRect : Bornology.IsBounded (extPeriodicRect L₁ L₂) :=
  isBounded_rect2D (-L₁) (2 * L₁) (-L₂) (2 * L₂)

/-- The fundamental periodic box `periodicBox L₁ L₂ h` is open in $\mathbb{R}^3$. -/
theorem isOpen_periodicBox : IsOpen (periodicBox L₁ L₂ h) :=
  isOpen_cylSlab (isOpen_periodicRect L₁ L₂) (-h) h

/-- The fundamental periodic box `periodicBox L₁ L₂ h` is bounded in $\mathbb{R}^3$. -/
theorem isBounded_periodicBox : Bornology.IsBounded (periodicBox L₁ L₂ h) :=
  isBounded_cylSlab (isBounded_periodicRect L₁ L₂) (-h) h

/-- The fundamental periodic box `periodicBox L₁ L₂ h` has finite Lebesgue measure. -/
theorem volume_periodicBox_lt_top : volume (periodicBox L₁ L₂ h) < ⊤ :=
  volume_cylSlab_lt_top (isBounded_periodicRect L₁ L₂) (-h) h

/-- The extended periodic box `extPeriodicBox L₁ L₂ h` is open in $\mathbb{R}^3$. -/
theorem isOpen_extPeriodicBox : IsOpen (extPeriodicBox L₁ L₂ h) :=
  isOpen_cylSlab (isOpen_extPeriodicRect L₁ L₂) (-2 * h) (2 * h)

/-- The extended periodic box `extPeriodicBox L₁ L₂ h` is bounded in $\mathbb{R}^3$. -/
theorem isBounded_extPeriodicBox : Bornology.IsBounded (extPeriodicBox L₁ L₂ h) :=
  isBounded_cylSlab (isBounded_extPeriodicRect L₁ L₂) (-2 * h) (2 * h)

/-- The extended periodic box `extPeriodicBox L₁ L₂ h` has finite Lebesgue measure. -/
theorem volume_extPeriodicBox_lt_top : volume (extPeriodicBox L₁ L₂ h) < ⊤ :=
  volume_cylSlab_lt_top (isBounded_extPeriodicRect L₁ L₂) (-2 * h) (2 * h)

/-- Inclusion $(0, L_1) \times (0, L_2) \subseteq (-L_1, 2L_1) \times (-L_2, 2L_2)$. -/
theorem periodicRect_subset_extPeriodicRect : periodicRect L₁ L₂ ⊆ extPeriodicRect L₁ L₂ :=
  fun _ hxh ↦ ⟨⟨by linarith [hxh.1.1, hxh.1.2], by linarith [hxh.1.1, hxh.1.2]⟩,
    ⟨by linarith [hxh.2.1, hxh.2.2], by linarith [hxh.2.1, hxh.2.2]⟩⟩

/-- Inclusion of `periodicBox` inside `extPeriodicBox`. -/
theorem periodicBox_subset_extPeriodicBox : periodicBox L₁ L₂ h ⊆ extPeriodicBox L₁ L₂ h :=
  fun _ hx ↦ ⟨⟨⟨by linarith [hx.1.1.1, hx.1.1.2], by linarith [hx.1.1.1, hx.1.1.2]⟩,
    ⟨by linarith [hx.1.2.1, hx.1.2.2], by linarith [hx.1.2.1, hx.1.2.2]⟩⟩,
    ⟨by linarith [hx.2.1, hx.2.2], by linarith [hx.2.1, hx.2.2]⟩⟩

/-- Open-set bundle for `periodicBox`. -/
def periodicBoxOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  cylSlabOpens (periodicRect L₁ L₂) (isOpen_periodicRect L₁ L₂) (-h) h

/-- Open-set bundle for `extPeriodicBox`. -/
def extPeriodicBoxOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  cylSlabOpens (extPeriodicRect L₁ L₂) (isOpen_extPeriodicRect L₁ L₂) (-2 * h) (2 * h)

/-- Coercion of `periodicBoxOpens` to `Set` equals `periodicBox`. -/
@[simp, grind =] theorem coe_periodicBoxOpens :
    (periodicBoxOpens L₁ L₂ h : Set (EuclideanSpace ℝ (Fin 3))) = periodicBox L₁ L₂ h := rfl

/-- Coercion of `extPeriodicBoxOpens` to `Set` equals `extPeriodicBox`. -/
@[simp, grind =] theorem coe_extPeriodicBoxOpens :
    (extPeriodicBoxOpens L₁ L₂ h : Set (EuclideanSpace ℝ (Fin 3))) = extPeriodicBox L₁ L₂ h := rfl
end

/-- Nonemptiness of `periodicRect L₁ L₂` for $L_1, L_2 > 0$. -/
theorem nonempty_periodicRect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (periodicRect L₁ L₂).Nonempty :=
  ⟨WithLp.toLp 2 ![L₁ / 2, L₂ / 2], by
    simp only [mem_periodicRect, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Nonemptiness of `extPeriodicRect L₁ L₂` for $L_1, L_2 > 0$. -/
theorem nonempty_extPeriodicRect {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (extPeriodicRect L₁ L₂).Nonempty :=
  ⟨0, by simp only [mem_extPeriodicRect, PiLp.zero_apply]
         exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Nonemptiness of `periodicBox L₁ L₂ h` for $L_1, L_2, h > 0$. -/
theorem nonempty_periodicBox {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    (periodicBox L₁ L₂ h).Nonempty := nonempty_cylSlab (nonempty_periodicRect hL₁ hL₂) (by linarith)

/-- Nonemptiness of `extPeriodicBox L₁ L₂ h` for $L_1, L_2, h > 0$. -/
theorem nonempty_extPeriodicBox {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    (extPeriodicBox L₁ L₂ h).Nonempty :=
  nonempty_cylSlab (nonempty_extPeriodicRect hL₁ hL₂) (by linarith)

/-- Fubini decomposition of a set integral on `periodicBox`. -/
theorem setIntegral_periodicBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : IntegrableOn f (periodicBox L₁ L₂ h) volume) :
    ∫ x in periodicBox L₁ L₂ h, f x =
      ∫ xh in periodicRect L₁ L₂, ∫ z in Ioo (-h) h, f (slabJoin xh z) :=
  setIntegral_cylSlab hf

end PeriodicBoxes

/-! ### 4. Box periodicity and vertical parity ($z \mapsto -z$) -/

section PeriodicityAndParity

/-- Spatial periodicity of $f : \mathbb{R}^3 \to E$ with fundamental periods $(L_1, L_2, 2h)$. -/
def IsBoxPeriodic (L₁ L₂ h : ℝ) {E : Type*} (f : EuclideanSpace ℝ (Fin 3) → E) : Prop :=
  (∀ x, f (x + EuclideanSpace.single 0 L₁) = f x) ∧
  (∀ x, f (x + EuclideanSpace.single 1 L₂) = f x) ∧
  ∀ x, f (x + EuclideanSpace.single 2 (2 * h)) = f x

/-- Definitional unfolding of `IsBoxPeriodic`. -/
theorem isBoxPeriodic_def (L₁ L₂ h : ℝ) {E : Type*} (f : EuclideanSpace ℝ (Fin 3) → E) :
    IsBoxPeriodic L₁ L₂ h f =
      ((∀ x, f (x + EuclideanSpace.single 0 L₁) = f x) ∧
       (∀ x, f (x + EuclideanSpace.single 1 L₂) = f x) ∧
       ∀ x, f (x + EuclideanSpace.single 2 (2 * h)) = f x) := rfl

/-- Characterization of `IsBoxPeriodic` by translation invariance along each coordinate axis. -/
@[simp, grind =] theorem isBoxPeriodic_iff {L₁ L₂ h : ℝ} {E : Type*}
    {f : EuclideanSpace ℝ (Fin 3) → E} :
    IsBoxPeriodic L₁ L₂ h f ↔
      (∀ x, f (x + EuclideanSpace.single 0 L₁) = f x) ∧
      (∀ x, f (x + EuclideanSpace.single 1 L₂) = f x) ∧
      ∀ x, f (x + EuclideanSpace.single 2 (2 * h)) = f x := Iff.rfl

/-- Every constant function on $\mathbb{R}^3$ is $(L_1, L_2, 2h)$-periodic. -/
theorem isBoxPeriodic_const (L₁ L₂ h : ℝ) {E : Type*} (c : E) :
    IsBoxPeriodic L₁ L₂ h (fun _ ↦ c) := ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

section
variable {L₁ L₂ h : ℝ} {R E : Type*} {f g : EuclideanSpace ℝ (Fin 3) → E}
/-- Sum of two $(L_1, L_2, 2h)$-periodic functions is $(L_1, L_2, 2h)$-periodic. -/
theorem IsBoxPeriodic.add [Add E] (hf : IsBoxPeriodic L₁ L₂ h f) (hg : IsBoxPeriodic L₁ L₂ h g) :
    IsBoxPeriodic L₁ L₂ h (f + g) :=
  ⟨fun x ↦ congrArg₂ (· + ·) (hf.1 x) (hg.1 x), fun x ↦ congrArg₂ (· + ·) (hf.2.1 x) (hg.2.1 x),
   fun x ↦ congrArg₂ (· + ·) (hf.2.2 x) (hg.2.2 x)⟩

/-- Difference of two $(L_1, L_2, 2h)$-periodic functions is $(L_1, L_2, 2h)$-periodic. -/
theorem IsBoxPeriodic.sub [Sub E] (hf : IsBoxPeriodic L₁ L₂ h f) (hg : IsBoxPeriodic L₁ L₂ h g) :
    IsBoxPeriodic L₁ L₂ h (f - g) :=
  ⟨fun x ↦ congrArg₂ (· - ·) (hf.1 x) (hg.1 x), fun x ↦ congrArg₂ (· - ·) (hf.2.1 x) (hg.2.1 x),
   fun x ↦ congrArg₂ (· - ·) (hf.2.2 x) (hg.2.2 x)⟩

/-- Negation of an $(L_1, L_2, 2h)$-periodic function is $(L_1, L_2, 2h)$-periodic. -/
theorem IsBoxPeriodic.neg [Neg E] (hf : IsBoxPeriodic L₁ L₂ h f) : IsBoxPeriodic L₁ L₂ h (-f) :=
  ⟨fun x ↦ congrArg Neg.neg (hf.1 x), fun x ↦ congrArg Neg.neg (hf.2.1 x),
   fun x ↦ congrArg Neg.neg (hf.2.2 x)⟩

/-- Scalar multiple of an $(L_1, L_2, 2h)$-periodic function is $(L_1, L_2, 2h)$-periodic. -/
theorem IsBoxPeriodic.smul [SMul R E] (c : R) (hf : IsBoxPeriodic L₁ L₂ h f) :
    IsBoxPeriodic L₁ L₂ h (c • f) :=
  ⟨fun x ↦ congrArg (c • ·) (hf.1 x), fun x ↦ congrArg (c • ·) (hf.2.1 x),
   fun x ↦ congrArg (c • ·) (hf.2.2 x)⟩
end

private lemma pi_mul_vert_shift {h : ℝ} (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    Real.pi * slabVert (x + EuclideanSpace.single 2 (2 * h)) / h =
      Real.pi * slabVert x / h + 2 * Real.pi := by
  have hv : slabVert (x + EuclideanSpace.single 2 (2 * h)) = slabVert x + 2 * h := by
    simp [slabVert_apply]
  rw [hv]; field_simp [hh]

/-- The vertical sine mode $x \mapsto \sin(\pi x_2 / h)$ is $(L_1, L_2, 2h)$-periodic when
$h \ne 0$. -/
theorem isBoxPeriodic_sin_vert {L₁ L₂ h : ℝ} (hh : h ≠ 0) :
    IsBoxPeriodic L₁ L₂ h (fun x ↦ Real.sin (Real.pi * slabVert x / h)) :=
  ⟨fun x ↦ by simp [slabVert_apply], fun x ↦ by simp [slabVert_apply],
   fun x ↦ by dsimp only; rw [pi_mul_vert_shift hh, Real.sin_add_two_pi]⟩

/-- The vertical cosine mode $x \mapsto \cos(\pi x_2 / h)$ is $(L_1, L_2, 2h)$-periodic when
$h \ne 0$. -/
theorem isBoxPeriodic_cos_vert {L₁ L₂ h : ℝ} (hh : h ≠ 0) :
    IsBoxPeriodic L₁ L₂ h (fun x ↦ Real.cos (Real.pi * slabVert x / h)) :=
  ⟨fun x ↦ by simp [slabVert_apply], fun x ↦ by simp [slabVert_apply],
   fun x ↦ by dsimp only; rw [pi_mul_vert_shift hh, Real.cos_add_two_pi]⟩

/-- Non-tautology witness: $x \mapsto x_2$ is not $(L_1, L_2, 2h)$-periodic when $h \ne 0$. -/
theorem not_isBoxPeriodic_slabVert {L₁ L₂ h : ℝ} (hh : h ≠ 0) :
    ¬ IsBoxPeriodic L₁ L₂ h slabVert :=
  fun hper ↦ hh (by simpa [slabVert_apply] using hper.2.2 0)

/-- Vertical reflection $(x_0, x_1, x_2) \mapsto (x_0, x_1, -x_2)$ on $\mathbb{R}^3$. -/
def vertReflect (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  slabJoin (slabHoriz x) (-slabVert x)

section
variable (x : EuclideanSpace ℝ (Fin 3))
/-- Definitional unfolding of `vertReflect`. -/
theorem vertReflect_def : vertReflect x = slabJoin (slabHoriz x) (-slabVert x) := rfl

/-- Vertical reflection preserves the first horizontal coordinate. -/
@[simp, grind =] theorem vertReflect_apply_zero : vertReflect x 0 = x 0 := rfl

/-- Vertical reflection preserves the second horizontal coordinate. -/
@[simp, grind =] theorem vertReflect_apply_one : vertReflect x 1 = x 1 := rfl

/-- Vertical reflection negates the vertical coordinate. -/
@[simp, grind =] theorem vertReflect_apply_two : vertReflect x 2 = -x 2 := rfl

/-- Vertical reflection preserves `slabHoriz`. -/
@[simp, grind =] theorem slabHoriz_vertReflect : slabHoriz (vertReflect x) = slabHoriz x :=
  slabHoriz_slabJoin (slabHoriz x) (-slabVert x)

/-- Vertical reflection negates `slabVert`. -/
@[simp, grind =] theorem slabVert_vertReflect : slabVert (vertReflect x) = -slabVert x :=
  slabVert_slabJoin (slabHoriz x) (-slabVert x)

/-- Vertical reflection is an involution. -/
@[simp, grind =] theorem vertReflect_vertReflect : vertReflect (vertReflect x) = x := by
  ext i; fin_cases i <;> simp
end

/-- Action of `vertReflect` on `slabJoin xh z`. -/
@[simp, grind =] theorem vertReflect_slabJoin (xh : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    vertReflect (slabJoin xh z) = slabJoin xh (-z) := by
  simp only [vertReflect_def, slabHoriz_slabJoin, slabVert_slabJoin]

/-- `vertReflect` is involutive as a function on $\mathbb{R}^3$. -/
theorem vertReflect_involutive : Function.Involutive vertReflect := vertReflect_vertReflect

/-- Vertical reflection fixes the origin $0 \in \mathbb{R}^3$. -/
@[simp, grind =] theorem vertReflect_zero : vertReflect 0 = 0 := by ext i; fin_cases i <;> simp

/-- Preimage of the symmetric `periodicBox` under `vertReflect` is itself. -/
@[simp, grind =] theorem preimage_vertReflect_periodicBox (L₁ L₂ h : ℝ) :
    vertReflect ⁻¹' periodicBox L₁ L₂ h = periodicBox L₁ L₂ h := by
  ext x
  simp only [mem_preimage, mem_periodicBox, vertReflect_apply_zero, vertReflect_apply_one,
    vertReflect_apply_two]
  exact ⟨fun ⟨h01, h2⟩ ↦ ⟨h01, ⟨by linarith, by linarith⟩⟩,
    fun ⟨h01, h2⟩ ↦ ⟨h01, ⟨by linarith, by linarith⟩⟩⟩

/-- Membership invariance of `periodicBox` under `vertReflect`. -/
theorem vertReflect_mem_periodicBox {L₁ L₂ h : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    vertReflect x ∈ periodicBox L₁ L₂ h ↔ x ∈ periodicBox L₁ L₂ h := by
  rw [← mem_preimage, preimage_vertReflect_periodicBox]

private def vertReflectLinearIsometryEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := vertReflect
  invFun := vertReflect
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv := vertReflect_vertReflect
  right_inv := vertReflect_vertReflect
  norm_map' x := by
    have hsq : ‖vertReflect x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [vertReflect_def, norm_sq_slabJoin, neg_sq]
      conv_rhs => rw [← slabJoin_slabHoriz_slabVert x]
      exact (norm_sq_slabJoin _ _).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Vertical reflection preserves three-dimensional Lebesgue measure. -/
theorem measurePreserving_vertReflect : MeasurePreserving vertReflect volume volume :=
  vertReflectLinearIsometryEquiv.measurePreserving

/-- Vertical evenness $f(x_0, x_1, -x_2) = f(x_0, x_1, x_2)$ on $\mathbb{R}^3$. -/
def IsEvenInZ {E : Type*} (f : EuclideanSpace ℝ (Fin 3) → E) : Prop :=
  ∀ x, f (vertReflect x) = f x

/-- Vertical oddness $f(x_0, x_1, -x_2) = -f(x_0, x_1, x_2)$ on $\mathbb{R}^3$. -/
def IsOddInZ {E : Type*} [Neg E] (f : EuclideanSpace ℝ (Fin 3) → E) : Prop :=
  ∀ x, f (vertReflect x) = -f x

section
variable {R E : Type*} {f g : EuclideanSpace ℝ (Fin 3) → E}
/-- Definitional unfolding of `IsEvenInZ`. -/
theorem isEvenInZ_def (f : EuclideanSpace ℝ (Fin 3) → E) :
    IsEvenInZ f = ∀ x, f (vertReflect x) = f x := rfl

/-- Characterization of `IsEvenInZ` by invariance under `vertReflect`. -/
@[simp, grind =] theorem isEvenInZ_iff : IsEvenInZ f ↔ ∀ x, f (vertReflect x) = f x := Iff.rfl

/-- Definitional unfolding of `IsOddInZ`. -/
theorem isOddInZ_def [Neg E] (f : EuclideanSpace ℝ (Fin 3) → E) :
    IsOddInZ f = ∀ x, f (vertReflect x) = -f x := rfl

/-- Characterization of `IsOddInZ` by anti-invariance under `vertReflect`. -/
@[simp, grind =] theorem isOddInZ_iff [Neg E] :
    IsOddInZ f ↔ ∀ x, f (vertReflect x) = -f x := Iff.rfl

/-- Every constant function on $\mathbb{R}^3$ is vertically even. -/
theorem isEvenInZ_const (c : E) : IsEvenInZ (fun _ ↦ c) := fun _ ↦ rfl

/-- The zero function on $\mathbb{R}^3$ is vertically even. -/
theorem isEvenInZ_zero [Zero E] : IsEvenInZ (0 : EuclideanSpace ℝ (Fin 3) → E) := fun _ ↦ rfl

/-- Sum of two vertically even functions is vertically even. -/
theorem IsEvenInZ.add [Add E] (hf : IsEvenInZ f) (hg : IsEvenInZ g) : IsEvenInZ (f + g) :=
  fun x ↦ congrArg₂ (· + ·) (hf x) (hg x)

/-- Difference of two vertically even functions is vertically even. -/
theorem IsEvenInZ.sub [Sub E] (hf : IsEvenInZ f) (hg : IsEvenInZ g) : IsEvenInZ (f - g) :=
  fun x ↦ congrArg₂ (· - ·) (hf x) (hg x)

/-- Negation of a vertically even function is vertically even. -/
theorem IsEvenInZ.neg [Neg E] (hf : IsEvenInZ f) : IsEvenInZ (-f) :=
  fun x ↦ congrArg Neg.neg (hf x)

/-- Scalar multiple of a vertically even function is vertically even. -/
theorem IsEvenInZ.smul [SMul R E] (c : R) (hf : IsEvenInZ f) : IsEvenInZ (c • f) :=
  fun x ↦ congrArg (c • ·) (hf x)

/-- The zero function on $\mathbb{R}^3$ is vertically odd. -/
theorem isOddInZ_zero [AddGroup E] : IsOddInZ (0 : EuclideanSpace ℝ (Fin 3) → E) :=
  fun _ ↦ by simp

/-- Sum of two vertically odd functions is vertically odd. -/
theorem IsOddInZ.add [AddCommGroup E] (hf : IsOddInZ f) (hg : IsOddInZ g) : IsOddInZ (f + g) :=
  fun x ↦ by simp [hf x, hg x, add_comm]

/-- Difference of two vertically odd functions is vertically odd. -/
theorem IsOddInZ.sub [AddCommGroup E] (hf : IsOddInZ f) (hg : IsOddInZ g) : IsOddInZ (f - g) :=
  fun x ↦ by simp [hf x, hg x, sub_eq_add_neg, add_comm]

/-- Negation of a vertically odd function is vertically odd. -/
theorem IsOddInZ.neg [AddGroup E] (hf : IsOddInZ f) : IsOddInZ (-f) := fun x ↦ by simp [hf x]

/-- Scalar multiple of a vertically odd function is vertically odd. -/
theorem IsOddInZ.smul [AddGroup E] [DistribSMul R E] (c : R) (hf : IsOddInZ f) :
    IsOddInZ (c • f) := fun x ↦ by simp [hf x]
end

section
variable {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
/-- Product of two vertically even real-valued functions is vertically even. -/
theorem IsEvenInZ.mul_even (hf : IsEvenInZ f) (hg : IsEvenInZ g) :
    IsEvenInZ (fun x ↦ f x * g x) := fun x ↦ by simp only [hf x, hg x]

/-- Product of two vertically odd real-valued functions is vertically even. -/
theorem IsOddInZ.mul_odd (hf : IsOddInZ f) (hg : IsOddInZ g) :
    IsEvenInZ (fun x ↦ f x * g x) := fun x ↦ by simp only [hf x, hg x, neg_mul_neg]

/-- Product of a vertically even and a vertically odd real-valued function is vertically odd. -/
theorem IsEvenInZ.mul_odd (hf : IsEvenInZ f) (hg : IsOddInZ g) :
    IsOddInZ (fun x ↦ f x * g x) := fun x ↦ by simp only [hf x, hg x, mul_neg]

/-- Product of a vertically odd and a vertically even real-valued function is vertically odd. -/
theorem IsOddInZ.mul_even (hf : IsOddInZ f) (hg : IsEvenInZ g) :
    IsOddInZ (fun x ↦ f x * g x) := fun x ↦ by simp only [hf x, hg x, neg_mul]
end

private lemma eq_zero_of_eq_neg_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : E} (hv : v = -v) : v = 0 := by
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hv
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Every vertically odd function into a real vector space vanishes on the midplane $z = 0$. -/
theorem IsOddInZ.apply_zero_vert {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : IsOddInZ f) (xh : EuclideanSpace ℝ (Fin 2)) :
    f (slabJoin xh 0) = 0 := by
  have h := hf (slabJoin xh 0); rw [vertReflect_slabJoin, neg_zero] at h
  exact eq_zero_of_eq_neg_self h

/-- A function into a real vector space that is both vertically odd and even vanishes. -/
theorem IsOddInZ.eq_zero_of_isEvenInZ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → E} (hodd : IsOddInZ f) (heven : IsEvenInZ f) : f = 0 := by
  ext x; exact eq_zero_of_eq_neg_self ((heven x).symm.trans (hodd x))

/-- Every vertically odd function has zero Bochner integral over `periodicBox`. -/
theorem IsOddInZ.setIntegral_periodicBox_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → E} (hodd : IsOddInZ f) :
    ∫ x in periodicBox L₁ L₂ h, f x = 0 := by
  have hsub := measurePreserving_vertReflect.setIntegral_preimage_emb
    vertReflectLinearIsometryEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding f
    (periodicBox L₁ L₂ h)
  change (∫ x in vertReflect ⁻¹' periodicBox L₁ L₂ h, f (vertReflect x)) = _ at hsub
  rw [preimage_vertReflect_periodicBox] at hsub
  have hneg : (∫ x in periodicBox L₁ L₂ h, f (vertReflect x)) =
      -∫ x in periodicBox L₁ L₂ h, f x := by
    rw [setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ hodd x,
      integral_neg]
  exact eq_zero_of_eq_neg_self (hsub.symm.trans hneg)

/-- The vertical cosine mode $x \mapsto \cos(\pi x_2 / h)$ is vertically even. -/
theorem isEvenInZ_cos_vert (h : ℝ) :
    IsEvenInZ (fun x ↦ Real.cos (Real.pi * slabVert x / h)) := fun x ↦ by
  simp only [slabVert_vertReflect, mul_neg, neg_div, Real.cos_neg]

/-- The vertical sine mode $x \mapsto \sin(\pi x_2 / h)$ is vertically odd. -/
theorem isOddInZ_sin_vert (h : ℝ) :
    IsOddInZ (fun x ↦ Real.sin (Real.pi * slabVert x / h)) := fun x ↦ by
  simp only [slabVert_vertReflect, mul_neg, neg_div, Real.sin_neg]

/-- Non-tautology witness: no nonzero constant function is vertically odd. -/
theorem not_isOddInZ_const_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {c : E}
    (hc : c ≠ 0) : ¬ IsOddInZ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) :=
  fun hodd ↦ hc (eq_zero_of_eq_neg_self (hodd 0))

/-- Non-tautology witness: $x \mapsto \sin(\pi x_2 / h)$ is not vertically even when $h \ne 0$. -/
theorem not_isEvenInZ_sin_vert {h : ℝ} (hh : h ≠ 0) :
    ¬ IsEvenInZ (fun x ↦ Real.sin (Real.pi * slabVert x / h)) := by
  intro heven; have hval := heven (slabJoin 0 (h / 2))
  simp only [vertReflect_slabJoin, slabVert_slabJoin] at hval
  rw [show Real.pi * -(h / 2) / h = -(Real.pi / 2) by field_simp [hh],
    show Real.pi * (h / 2) / h = Real.pi / 2 by field_simp [hh],
    Real.sin_neg, Real.sin_pi_div_two] at hval
  norm_num at hval

end PeriodicityAndParity

/-! ### 5. Weak $L^2(\Omega)$ temporal derivatives on $[0, T]$ and $[0, \infty)$ -/

section WeakTimeDerivatives

/-- Finite-horizon weak $L^2(\Omega)$ temporal derivative on $[0, T]$ for a scalar field $u$. -/
def HasScalarWeakTimeDerivOn (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (u dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, MemLp φ 2 (volume.restrict Ω) →
    IntegrableOn (fun s : ℝ ↦ ∫ x in Ω, dtU s x * φ x) (Icc 0 t) volume ∧
    (∫ x in Ω, (u t x - u 0 x) * φ x) = ∫ s in Icc 0 t, ∫ x in Ω, dtU s x * φ x

/-- Global weak $L^2(\Omega)$ temporal derivative on $[0, \infty)$ for a scalar field $u$. -/
def HasScalarWeakTimeDerivGlobal (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, MemLp φ 2 (volume.restrict Ω) →
    IntegrableOn (fun s : ℝ ↦ ∫ x in Ω, dtU s x * φ x) (Icc 0 t) volume ∧
    (∫ x in Ω, (u t x - u 0 x) * φ x) = ∫ s in Icc 0 t, ∫ x in Ω, dtU s x * φ x

/-- Finite-horizon weak $L^2(\Omega)^2$ temporal derivative on $[0, T]$ for a horizontal field
$\mathbf{u}_h$. -/
def HasHorizWeakTimeDerivOn (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
    (∀ i : Fin 2, MemLp (fun x ↦ φ x i) 2 (volume.restrict Ω)) →
      IntegrableOn (fun s : ℝ ↦ ∫ x in Ω, ⟪dtUh s x, φ x⟫) (Icc 0 t) volume ∧
      (∫ x in Ω, ⟪uh t x - uh 0 x, φ x⟫) = ∫ s in Icc 0 t, ∫ x in Ω, ⟪dtUh s x, φ x⟫

/-- Global weak $L^2(\Omega)^2$ temporal derivative on $[0, \infty)$ for a horizontal field
$\mathbf{u}_h$. -/
def HasHorizWeakTimeDerivGlobal (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
    (∀ i : Fin 2, MemLp (fun x ↦ φ x i) 2 (volume.restrict Ω)) →
      IntegrableOn (fun s : ℝ ↦ ∫ x in Ω, ⟪dtUh s x, φ x⟫) (Icc 0 t) volume ∧
      (∫ x in Ω, ⟪uh t x - uh 0 x, φ x⟫) = ∫ s in Icc 0 t, ∫ x in Ω, ⟪dtUh s x, φ x⟫

section
variable {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
  {u dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
  {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}

/-- Characterization of `HasScalarWeakTimeDerivOn` by the integrated $L^2(\Omega)$ pairing
identity on $[0, T]$. -/
@[simp, grind =] theorem hasScalarWeakTimeDerivOn_iff :
    HasScalarWeakTimeDerivOn Ω T u dtU ↔
      ∀ t ∈ Icc 0 T, ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, MemLp φ 2 (volume.restrict Ω) →
        IntegrableOn (fun s : ℝ ↦ ∫ x in Ω, dtU s x * φ x) (Icc 0 t) volume ∧
        (∫ x in Ω, (u t x - u 0 x) * φ x) = ∫ s in Icc 0 t, ∫ x in Ω, dtU s x * φ x := Iff.rfl

/-- Characterization of `HasScalarWeakTimeDerivGlobal` by the integrated $L^2(\Omega)$ pairing
identity on $[0, \infty)$. -/
@[simp, grind =] theorem hasScalarWeakTimeDerivGlobal_iff :
    HasScalarWeakTimeDerivGlobal Ω u dtU ↔
      ∀ t : ℝ, 0 ≤ t → ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, MemLp φ 2 (volume.restrict Ω) →
        IntegrableOn (fun s : ℝ ↦ ∫ x in Ω, dtU s x * φ x) (Icc 0 t) volume ∧
        (∫ x in Ω, (u t x - u 0 x) * φ x) = ∫ s in Icc 0 t, ∫ x in Ω, dtU s x * φ x := Iff.rfl

/-- Restriction of a global scalar weak $L^2(\Omega)$ temporal derivative to any finite horizon
$[0, T]$. -/
theorem HasScalarWeakTimeDerivGlobal.on (h : HasScalarWeakTimeDerivGlobal Ω u dtU) (T : ℝ) :
    HasScalarWeakTimeDerivOn Ω T u dtU := fun t ht φ hφ ↦ h t ht.1 φ hφ

/-- Equivalence between a global scalar weak time derivative and holding on every finite horizon
$[0, T]$ with $T \ge 0$. -/
theorem hasScalarWeakTimeDerivGlobal_iff_forall_on :
    HasScalarWeakTimeDerivGlobal Ω u dtU ↔
      ∀ T : ℝ, 0 ≤ T → HasScalarWeakTimeDerivOn Ω T u dtU :=
  ⟨fun h T _ ↦ h.on T, fun h t ht φ hφ ↦ h t ht t ⟨ht, le_rfl⟩ φ hφ⟩

/-- Characterization of `HasHorizWeakTimeDerivOn` by the integrated $L^2(\Omega)^2$ pairing
identity on $[0, T]$. -/
@[simp, grind =] theorem hasHorizWeakTimeDerivOn_iff :
    HasHorizWeakTimeDerivOn Ω T uh dtUh ↔
      ∀ t ∈ Icc 0 T, ∀ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin 2, MemLp (fun x ↦ φ x i) 2 (volume.restrict Ω)) →
          IntegrableOn (fun s : ℝ ↦ ∫ x in Ω, ⟪dtUh s x, φ x⟫) (Icc 0 t) volume ∧
          (∫ x in Ω, ⟪uh t x - uh 0 x, φ x⟫) =
            ∫ s in Icc 0 t, ∫ x in Ω, ⟪dtUh s x, φ x⟫ := Iff.rfl

/-- Characterization of `HasHorizWeakTimeDerivGlobal` by the integrated $L^2(\Omega)^2$ pairing
identity on $[0, \infty)$. -/
@[simp, grind =] theorem hasHorizWeakTimeDerivGlobal_iff :
    HasHorizWeakTimeDerivGlobal Ω uh dtUh ↔
      ∀ t : ℝ, 0 ≤ t → ∀ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin 2, MemLp (fun x ↦ φ x i) 2 (volume.restrict Ω)) →
          IntegrableOn (fun s : ℝ ↦ ∫ x in Ω, ⟪dtUh s x, φ x⟫) (Icc 0 t) volume ∧
          (∫ x in Ω, ⟪uh t x - uh 0 x, φ x⟫) =
            ∫ s in Icc 0 t, ∫ x in Ω, ⟪dtUh s x, φ x⟫ := Iff.rfl

/-- Restriction of a global horizontal weak $L^2(\Omega)^2$ temporal derivative to any finite
horizon $[0, T]$. -/
theorem HasHorizWeakTimeDerivGlobal.on (h : HasHorizWeakTimeDerivGlobal Ω uh dtUh) (T : ℝ) :
    HasHorizWeakTimeDerivOn Ω T uh dtUh := fun t ht φ hφ ↦ h t ht.1 φ hφ

/-- Equivalence between a global horizontal weak time derivative and holding on every finite
horizon $[0, T]$ with $T \ge 0$. -/
theorem hasHorizWeakTimeDerivGlobal_iff_forall_on :
    HasHorizWeakTimeDerivGlobal Ω uh dtUh ↔
      ∀ T : ℝ, 0 ≤ T → HasHorizWeakTimeDerivOn Ω T uh dtUh :=
  ⟨fun h T _ ↦ h.on T, fun h t ht φ hφ ↦ h t ht t ⟨ht, le_rfl⟩ φ hφ⟩

/-- Componentwise projection of a finite-horizon horizontal weak $L^2(\Omega)^2$ time derivative. -/
theorem HasHorizWeakTimeDerivOn.component (h : HasHorizWeakTimeDerivOn Ω T uh dtUh) (i : Fin 2) :
    HasScalarWeakTimeDerivOn Ω T (fun t x ↦ uh t x i) (fun t x ↦ dtUh t x i) := by
  intro t ht ψ hψ
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ EuclideanSpace.single i (ψ x)
  have hφ : ∀ j : Fin 2, MemLp (fun x ↦ φ x j) 2 (volume.restrict Ω) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [φ] using hψ
    · have h0 : (fun x ↦ φ x j) = 0 := by ext x; simp [φ, hji]
      rw [h0]; exact MemLp.zero
  have hinner : ∀ w : EuclideanSpace ℝ (Fin 2), ∀ x : EuclideanSpace ℝ (Fin 3),
      ⟪w, φ x⟫ = w i * ψ x := fun w x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp [φ, mul_comm]
  simpa only [hinner, PiLp.sub_apply] using h t ht φ hφ

/-- Componentwise projection of a global horizontal weak $L^2(\Omega)^2$ time derivative. -/
theorem HasHorizWeakTimeDerivGlobal.component (h : HasHorizWeakTimeDerivGlobal Ω uh dtUh)
    (i : Fin 2) :
    HasScalarWeakTimeDerivGlobal Ω (fun t x ↦ uh t x i) (fun t x ↦ dtUh t x i) :=
  hasScalarWeakTimeDerivGlobal_iff_forall_on.mpr fun T _ ↦ (h.on T).component i
end

private lemma integrableOn_and_ftc_mul {f f' : ℝ → ℝ} (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hf'_cont : Continuous f') {t : ℝ} (ht : 0 ≤ t) (I : ℝ) :
    IntegrableOn (fun s ↦ f' s * I) (Icc 0 t) volume ∧
      (f t - f 0) * I = ∫ s in Icc 0 t, f' s * I := by
  refine ⟨(hf'_cont.mul continuous_const).continuousOn.integrableOn_Icc, ?_⟩
  rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf s)
      (hf'_cont.intervalIntegrable 0 t)]

private lemma hasDerivAt_exp_neg_mul (μ s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-μ * τ)) (-μ * Real.exp (-μ * s)) s := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ -μ * τ) (-μ) s := by
    simpa using (hasDerivAt_id s).const_mul (-μ)
  rw [mul_comm (-μ)]; exact (Real.hasDerivAt_exp (-μ * s)).comp s hlin

/-- Every time-independent scalar profile has global weak $L^2(\Omega)$ temporal derivative $0$. -/
theorem hasScalarWeakTimeDerivGlobal_const (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : HasScalarWeakTimeDerivGlobal Ω (fun _ ↦ u₀) 0 := by
  intro t _ φ _; simp only [Pi.zero_apply, zero_mul, sub_self, integral_zero]
  exact ⟨integrableOn_const (hs := by simp [Real.volume_Icc]), trivial⟩

/-- Every time-independent scalar profile has finite-horizon weak $L^2(\Omega)$ temporal
derivative $0$ on $[0, T]$. -/
theorem hasScalarWeakTimeDerivOn_const (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : HasScalarWeakTimeDerivOn Ω T (fun _ ↦ u₀) 0 :=
  (hasScalarWeakTimeDerivGlobal_const Ω u₀).on T

/-- Every time-independent horizontal profile has global weak $L^2(\Omega)^2$
temporal derivative $0$. -/
theorem hasHorizWeakTimeDerivGlobal_const (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :
    HasHorizWeakTimeDerivGlobal Ω (fun _ ↦ uh₀) 0 := by
  intro t _ φ _; simp only [Pi.zero_apply, inner_zero_left, sub_self, integral_zero]
  exact ⟨integrableOn_const (hs := by simp [Real.volume_Icc]), trivial⟩

/-- Every time-independent horizontal profile has finite-horizon weak $L^2(\Omega)^2$ temporal
derivative $0$ on $[0, T]$. -/
theorem hasHorizWeakTimeDerivOn_const (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :
    HasHorizWeakTimeDerivOn Ω T (fun _ ↦ uh₀) 0 :=
  (hasHorizWeakTimeDerivGlobal_const Ω uh₀).on T

/-- Separable scalar mode $f(t)\psi(x)$ with $f \in C^1(\mathbb{R})$. -/
theorem hasScalarWeakTimeDerivGlobal_mul_mode {Ω : Set (EuclideanSpace ℝ (Fin 3))} {f f' : ℝ → ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (hf'_cont : Continuous f')
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasScalarWeakTimeDerivGlobal Ω (fun t x ↦ f t * ψ x) (fun t x ↦ f' t * ψ x) := by
  intro t ht φ _
  have hpull : (fun s : ℝ ↦ ∫ x in Ω, (f' s * ψ x) * φ x) =
      fun s ↦ f' s * ∫ x in Ω, ψ x * φ x := by
    ext s; simp_rw [mul_assoc]; exact integral_const_mul (f' s) _
  have hlhs : (∫ x in Ω, (f t * ψ x - f 0 * ψ x) * φ x) =
      (f t - f 0) * ∫ x in Ω, ψ x * φ x := by
    have : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f t * ψ x - f 0 * ψ x) * φ x) =
        fun x ↦ (f t - f 0) * (ψ x * φ x) := funext fun _ ↦ by ring
    rw [this, integral_const_mul]
  rw [hpull, hlhs]; exact integrableOn_and_ftc_mul hf hf'_cont ht _

/-- Separable horizontal mode $f(t)\boldsymbol{\psi}_h(x)$ with $f \in C^1(\mathbb{R})$. -/
theorem hasHorizWeakTimeDerivGlobal_smul_mode {Ω : Set (EuclideanSpace ℝ (Fin 3))} {f f' : ℝ → ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (hf'_cont : Continuous f')
    (ψh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :
    HasHorizWeakTimeDerivGlobal Ω (fun t x ↦ f t • ψh x) (fun t x ↦ f' t • ψh x) := by
  intro t ht φ _
  have hpull : (fun s : ℝ ↦ ∫ x in Ω, ⟪f' s • ψh x, φ x⟫) =
      fun s ↦ f' s * ∫ x in Ω, ⟪ψh x, φ x⟫ := by
    ext s; simp_rw [real_inner_smul_left]; exact integral_const_mul (f' s) _
  have hlhs : (∫ x in Ω, ⟪f t • ψh x - f 0 • ψh x, φ x⟫) =
      (f t - f 0) * ∫ x in Ω, ⟪ψh x, φ x⟫ := by
    simp_rw [← sub_smul, real_inner_smul_left]; exact integral_const_mul (f t - f 0) _
  rw [hpull, hlhs]; exact integrableOn_and_ftc_mul hf hf'_cont ht _

/-- Exponential scalar mode $u(t, x) = e^{-\mu t}\psi(x)$. -/
theorem hasScalarWeakTimeDerivGlobal_exp_mode (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasScalarWeakTimeDerivGlobal Ω (fun t x ↦ Real.exp (-μ * t) * ψ x)
      (fun t x ↦ (-μ * Real.exp (-μ * t)) * ψ x) :=
  hasScalarWeakTimeDerivGlobal_mul_mode (hasDerivAt_exp_neg_mul μ)
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))) ψ

/-- Exponential horizontal mode $\mathbf{u}_h(t, x) = e^{-\mu t}\boldsymbol{\psi}_h(x)$. -/
theorem hasHorizWeakTimeDerivGlobal_exp_mode (Ω : Set (EuclideanSpace ℝ (Fin 3))) (μ : ℝ)
    (ψh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) :
    HasHorizWeakTimeDerivGlobal Ω (fun t x ↦ Real.exp (-μ * t) • ψh x)
      (fun t x ↦ (-μ * Real.exp (-μ * t)) • ψh x) :=
  hasHorizWeakTimeDerivGlobal_smul_mode (hasDerivAt_exp_neg_mul μ)
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))) ψh

private lemma integrableOn_mul_of_memLp_two {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) : IntegrableOn (fun x ↦ f x * g x) Ω volume := by
  refine (hf.integrable_sq.add hg.integrable_sq).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x),
    abs_nonneg (f x), abs_nonneg (g x)]

/-- Uniqueness of weak $L^2(\Omega)$ scalar evolution on $[0, T]$. -/
theorem HasScalarWeakTimeDerivOn.ae_eq_of_eq_init {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {u₁ u₂ dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : HasScalarWeakTimeDerivOn Ω T u₁ dtU) (h₂ : HasScalarWeakTimeDerivOn Ω T u₂ dtU)
    (h0 : u₁ 0 = u₂ 0) (hu₀ : MemLp (u₁ 0) 2 (volume.restrict Ω)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu₁ : MemLp (u₁ t) 2 (volume.restrict Ω)) (hu₂ : MemLp (u₂ t) 2 (volume.restrict Ω)) :
    u₁ t =ᵐ[volume.restrict Ω] u₂ t := by
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := u₁ t - u₂ t
  have hw_lp : MemLp w 2 (volume.restrict Ω) := hu₁.sub hu₂
  have hint₁ : IntegrableOn (fun x ↦ (u₁ t x - u₁ 0 x) * w x) Ω volume :=
    integrableOn_mul_of_memLp_two (hu₁.sub hu₀) hw_lp
  have hint₂ : IntegrableOn (fun x ↦ (u₂ t x - u₂ 0 x) * w x) Ω volume :=
    integrableOn_mul_of_memLp_two (hu₂.sub (h0 ▸ hu₀)) hw_lp
  have hpt : (fun x ↦ w x ^ 2) =
      fun x ↦ (u₁ t x - u₁ 0 x) * w x - (u₂ t x - u₂ 0 x) * w x := by
    ext x; dsimp [w]; rw [h0]; ring
  have hzero : (∫ x in Ω, w x ^ 2) = 0 := by
    rw [hpt, integral_sub hint₁ hint₂, (h₁ t ht w hw_lp).2, (h₂ t ht w hw_lp).2, sub_self]
  have hw_ae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hw_lp.integrable_sq).mp hzero
  filter_upwards [hw_ae] with x hx; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Uniqueness of weak $L^2(\Omega)^2$ horizontal evolution on $[0, T]$. -/
theorem HasHorizWeakTimeDerivOn.ae_eq_of_eq_init {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    {uh₁ uh₂ dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (h₁ : HasHorizWeakTimeDerivOn Ω T uh₁ dtUh) (h₂ : HasHorizWeakTimeDerivOn Ω T uh₂ dtUh)
    (h0 : uh₁ 0 = uh₂ 0)
    (huh₀ : ∀ i : Fin 2, MemLp (fun x ↦ uh₁ 0 x i) 2 (volume.restrict Ω))
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (huh₁ : ∀ i : Fin 2, MemLp (fun x ↦ uh₁ t x i) 2 (volume.restrict Ω))
    (huh₂ : ∀ i : Fin 2, MemLp (fun x ↦ uh₂ t x i) 2 (volume.restrict Ω)) :
    uh₁ t =ᵐ[volume.restrict Ω] uh₂ t := by
  have hae0 := (h₁.component 0).ae_eq_of_eq_init (h₂.component 0)
    (congrArg (fun f x ↦ f x 0) h0) (huh₀ 0) ht (huh₁ 0) (huh₂ 0)
  have hae1 := (h₁.component 1).ae_eq_of_eq_init (h₂.component 1)
    (congrArg (fun f x ↦ f x 1) h0) (huh₀ 1) ht (huh₁ 1) (huh₂ 1)
  filter_upwards [hae0, hae1] with x hx0 hx1; ext i; fin_cases i <;> assumption

/-- Non-vacuity witness: $u(t, x) = e^{-t}\sin(\pi x_2)$ on `periodicBox 1 1 1`. -/
theorem exists_hasScalarWeakTimeDerivGlobal_nonzero :
    ∃ u dtU : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      dtU 0 (slabJoin 0 (1 / 2)) ≠ 0 ∧ HasScalarWeakTimeDerivGlobal (periodicBox 1 1 1) u dtU := by
  refine ⟨fun t x ↦ Real.exp (-1 * t) * Real.sin (Real.pi * slabVert x),
    fun t x ↦ (-1 * Real.exp (-1 * t)) * Real.sin (Real.pi * slabVert x), ?_,
    hasScalarWeakTimeDerivGlobal_exp_mode (periodicBox 1 1 1) 1
      (fun x ↦ Real.sin (Real.pi * slabVert x))⟩
  dsimp only
  rw [slabVert_slabJoin, mul_zero, Real.exp_zero,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- Non-tautology witness: $u(t, x) = t$ does not have weak $L^2$ temporal derivative $0$. -/
theorem not_hasScalarWeakTimeDerivOn_linear_zero_deriv :
    ¬ HasScalarWeakTimeDerivOn (periodicBox 1 1 1) 1 (fun t _ ↦ t) 0 := by
  intro h
  have : IsFiniteMeasure (volume.restrict (periodicBox 1 1 1)) :=
    ⟨by simp [volume_periodicBox_lt_top]⟩
  have heq := (h 1 ⟨zero_le_one, le_rfl⟩ (fun _ ↦ 1) (memLp_const 1)).2
  simp only [sub_zero, one_mul, Pi.zero_apply, zero_mul, integral_zero] at heq
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at heq
  have hpos : 0 < volume (periodicBox 1 1 1) :=
    (isOpen_periodicBox 1 1 1).measure_pos volume
      (nonempty_periodicBox zero_lt_one zero_lt_one zero_lt_one)
  exact (ENNReal.toReal_pos hpos.ne' (volume_periodicBox_lt_top 1 1 1).ne).ne' heq

/-- Non-tautology witness: $u(t, x) = t$ does not have global weak $L^2$ temporal derivative $0$ on
`periodicBox 1 1 1`. -/
theorem not_hasScalarWeakTimeDerivGlobal_linear_zero_deriv :
    ¬ HasScalarWeakTimeDerivGlobal (periodicBox 1 1 1) (fun t _ ↦ t) 0 :=
  fun h ↦ not_hasScalarWeakTimeDerivOn_linear_zero_deriv (h.on 1)

/-- Non-vacuity witness: $\mathbf{u}_h(t, x) = (e^{-t}\cos(\pi x_2), 0)$ on `periodicBox 1 1 1`. -/
theorem exists_hasHorizWeakTimeDerivGlobal_nonzero :
    ∃ uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
      dtUh 0 0 ≠ 0 ∧ HasHorizWeakTimeDerivGlobal (periodicBox 1 1 1) uh dtUh := by
  let ψh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![Real.cos (Real.pi * slabVert x), 0]
  refine ⟨fun t x ↦ Real.exp (-1 * t) • ψh x,
    fun t x ↦ (-1 * Real.exp (-1 * t)) • ψh x, ?_,
    hasHorizWeakTimeDerivGlobal_exp_mode (periodicBox 1 1 1) 1 ψh⟩
  intro h0; have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [ψh] at hval

/-- Non-tautology witness: $\mathbf{u}_h(t, x) = (t, 0)$ does not have weak time derivative $0$. -/
theorem not_hasHorizWeakTimeDerivOn_linear_zero_deriv :
    ¬ HasHorizWeakTimeDerivOn (periodicBox 1 1 1) 1 (fun t _ ↦ WithLp.toLp 2 ![t, 0]) 0 :=
  fun h ↦ not_hasScalarWeakTimeDerivOn_linear_zero_deriv (h.component 0)

/-- Non-tautology witness: $\mathbf{u}_h(t, x) = (t, 0)$ does not have global weak $L^2$ temporal
derivative $0$ on `periodicBox 1 1 1`. -/
theorem not_hasHorizWeakTimeDerivGlobal_linear_zero_deriv :
    ¬ HasHorizWeakTimeDerivGlobal (periodicBox 1 1 1) (fun t _ ↦ WithLp.toLp 2 ![t, 0]) 0 :=
  fun h ↦ not_hasHorizWeakTimeDerivOn_linear_zero_deriv (h.on 1)

end WeakTimeDerivatives

end TauCeti.PDE
