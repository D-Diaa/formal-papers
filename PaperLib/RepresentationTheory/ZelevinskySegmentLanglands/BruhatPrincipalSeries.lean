module

public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.PadicGLPrimitives
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.LocalSchwartzSubspaces
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.SupercuspidalSegments

import Mathlib.Tactic

/-!
# Bruhat Open-Cell Model for $\mathrm{GL}_2(F)$ Principal Series

Under standard Lean axioms, this module establishes the foundational Bruhat open-cell theory for
normalized smooth principal series $\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\chi_1 \boxtimes \chi_2)$
over any non-Archimedean local field $F$:

1. Smooth $\mathrm{GL}_1(F)$-characters `gl1CharRep`, half-integer shifts `nuHalfShift`, principal
   series `principalSeriesGL2`, and the smooth, irreducible, non-generic determinant character
   representation `detCharRepGL2`.
2. Explicit Bruhat decomposition (`gl2Weyl`, `gl2Unipotent`, `gl2Diag`, `gl2_bruhat_decomp`) and
   the open-cell Schwartz identification `evOne`, `bruhatRestrict`, `bruhatExtend`.
-/

public section

open Matrix ValuativeRel TauCeti MeasureTheory Filter
open scoped NNReal ENNReal TensorProduct Topology Pointwise

namespace ZelevinskyLanglands

open PaperLib.ZelevinskyLanglands

universe u

/-! ### Section 1: Characters, Principal Series, and Explicit Bruhat Decomposition -/

section BasicDefs

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The one-dimensional representation of $\mathrm{GL}_1(F)$ attached to a smooth character
$\chi : \mathrm{GL}_1(F) \to \mathbb{C}^\times$. -/
@[expose]
def gl1CharRep (χ : SmoothGL1Char F) : Representation ℂ (GL (Fin 1) F) ℂ :=
  charRep ((Units.coeHom ℂ).comp χ.1)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
lemma gl1CharRep_def (χ : SmoothGL1Char F) :
    gl1CharRep F χ = charRep ((Units.coeHom ℂ).comp χ.1) := rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
@[simp, grind =]
lemma gl1CharRep_apply (χ : SmoothGL1Char F) (g : GL (Fin 1) F) (z : ℂ) :
    gl1CharRep F χ g z = (χ.1 g : ℂ) * z := rfl

variable {F} in
/-- Shift a smooth $\mathrm{GL}_1(F)$-character $\chi$ by $\nu^s$ ($s \in \mathbb{C}$). -/
@[expose]
noncomputable def nuHalfShift (s : ℂ) (χ : SmoothGL1Char F) : SmoothGL1Char F :=
  ⟨nuComplexChar F 1 s * χ.1, by
    let U : OpenSubgroup (GL (Fin 1) F) :=
      ⟨(nuComplexChar F 1 s).ker, isOpen_ker_nuComplexChar F 1 s⟩ ⊓
      ⟨χ.1.ker, χ.2⟩
    refine (nuComplexChar F 1 s * χ.1).ker.isOpen_of_openSubgroup (U := U) fun g hg ↦ ?_
    change nuComplexChar F 1 s g * χ.1 g = 1
    rw [show nuComplexChar F 1 s g = 1 from hg.1, show χ.1 g = 1 from hg.2, mul_one]⟩

variable {F} in
@[simp, grind =]
lemma nuHalfShift_val (s : ℂ) (χ : SmoothGL1Char F) :
    (nuHalfShift s χ).1 = nuComplexChar F 1 s * χ.1 := rfl

variable {F} in
@[simp, grind =]
lemma nuHalfShift_zero (χ : SmoothGL1Char F) : nuHalfShift 0 χ = χ :=
  Subtype.ext <| by simp

variable {F} in
@[simp, grind =]
lemma nuHalfShift_add (s t : ℂ) (χ : SmoothGL1Char F) :
    nuHalfShift s (nuHalfShift t χ) = nuHalfShift (s + t) χ :=
  Subtype.ext <| by simp [nuComplexChar_add, mul_assoc]

/-- Normalized smooth principal series representation
$\mathrm{Ind}_{B_2}^{\mathrm{GL}_2}(\chi_1 \boxtimes \chi_2)$ of $\mathrm{GL}_2(F)$. -/
@[expose]
noncomputable def principalSeriesGL2 (χ₁ χ₂ : SmoothGL1Char F) :
    Representation ℂ (GL (Fin 2) F)
      (Representation.smoothParabolicIndSubmodule (twoBlockParabolic F 1 1)
        (twoBlockLeviProj F 1 1) (twoBlockModularSqrtUnit F 1 1)
        (extTensor (gl1CharRep F χ₁) (gl1CharRep F χ₂))) :=
  parabolicInd (gl1CharRep F χ₁) (gl1CharRep F χ₂)

lemma principalSeriesGL2_def (χ₁ χ₂ : SmoothGL1Char F) :
    principalSeriesGL2 F χ₁ χ₂ = parabolicInd (gl1CharRep F χ₁) (gl1CharRep F χ₂) := rfl

@[simp, grind =]
lemma coe_principalSeriesGL2_apply (χ₁ χ₂ : SmoothGL1Char F) (g₀ : GL (Fin 2) F)
    (f : Representation.smoothParabolicIndSubmodule (twoBlockParabolic F 1 1)
      (twoBlockLeviProj F 1 1) (twoBlockModularSqrtUnit F 1 1)
      (extTensor (gl1CharRep F χ₁) (gl1CharRep F χ₂))) (g : GL (Fin 2) F) :
    (principalSeriesGL2 F χ₁ χ₂ g₀ f : GL (Fin 2) F → ℂ ⊗[ℂ] ℂ) g =
      (f : GL (Fin 2) F → ℂ ⊗[ℂ] ℂ) (g * g₀) := rfl

/-- The principal series representation `principalSeriesGL2 F χ₁ χ₂` is smooth. -/
theorem isSmooth_principalSeriesGL2 (χ₁ χ₂ : SmoothGL1Char F) :
    (principalSeriesGL2 F χ₁ χ₂).IsSmooth :=
  isSmooth_parabolicInd (gl1CharRep F χ₁) (gl1CharRep F χ₂)

/-- The determinant character $g \mapsto \chi(\det g)$ on $\mathrm{GL}_2(F)$. -/
@[expose]
def detCharGL2 (χ : SmoothGL1Char F) : GL (Fin 2) F →* ℂˣ :=
  χ.1.comp ((gl1MulEquivUnits F).symm.toMonoidHom.comp Matrix.GeneralLinearGroup.det)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
@[simp, grind =]
lemma detCharGL2_apply (χ : SmoothGL1Char F) (g : GL (Fin 2) F) :
    detCharGL2 F χ g = χ.1 ((gl1MulEquivUnits F).symm g.det) := rfl

/-- One-dimensional determinant character representation $\chi \circ \det$ of $\mathrm{GL}_2(F)$. -/
@[expose]
def detCharRepGL2 (χ : SmoothGL1Char F) : Representation ℂ (GL (Fin 2) F) ℂ :=
  charRep ((Units.coeHom ℂ).comp (detCharGL2 F χ))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
lemma detCharRepGL2_def (χ : SmoothGL1Char F) :
    detCharRepGL2 F χ = charRep ((Units.coeHom ℂ).comp (detCharGL2 F χ)) := rfl

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
@[simp, grind =]
lemma detCharRepGL2_apply (χ : SmoothGL1Char F) (g : GL (Fin 2) F) (z : ℂ) :
    detCharRepGL2 F χ g z = (χ.1 ((gl1MulEquivUnits F).symm g.det) : ℂ) * z := rfl

private theorem continuous_gl2Det : Continuous (fun g : GL (Fin 2) F ↦ (g.det : F)) := by
  have hent : ∀ i j : Fin 2, Continuous (fun g : GL (Fin 2) F ↦ g.val i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val (M :=
      Matrix (Fin 2) (Fin 2) F)))
  have heq : (fun g : GL (Fin 2) F ↦ (g.det : F)) =
      fun g ↦ g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := funext fun g ↦
    Matrix.det_fin_two g.val
  rw [heq]; exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))

private theorem continuous_gl1MulEquivUnits_symm_det :
    Continuous (fun g : GL (Fin 2) F ↦ (gl1MulEquivUnits F).symm g.det) := by
  have hinv : Continuous (fun g : GL (Fin 2) F ↦ ((g.det⁻¹ : Fˣ) : F)) := by
    convert (continuous_gl2Det F).comp continuous_inv using 1; ext g; simp
  refine Units.continuous_iff.mpr ⟨continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_,
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_⟩
  · exact continuous_gl2Det F
  · exact hinv

/-- The determinant character `detCharGL2 F χ` has open kernel in $\mathrm{GL}_2(F)$. -/
theorem isOpen_ker_detCharGL2 (χ : SmoothGL1Char F) :
    IsOpen ((detCharGL2 F χ).ker : Set (GL (Fin 2) F)) := by
  have hpre : ((detCharGL2 F χ).ker : Set (GL (Fin 2) F)) =
      (fun g : GL (Fin 2) F ↦ (gl1MulEquivUnits F).symm g.det) ⁻¹'
        (χ.1.ker : Set (GL (Fin 1) F)) := by ext g; simp [MonoidHom.mem_ker]
  rw [hpre]; exact χ.2.preimage (continuous_gl1MulEquivUnits_symm_det F)

/-- The determinant character representation `detCharRepGL2 F χ` is smooth. -/
theorem isSmooth_detCharRepGL2 (χ : SmoothGL1Char F) : (detCharRepGL2 F χ).IsSmooth := by
  rw [Representation.isSmooth_iff]; intro z
  refine ⟨⟨(detCharGL2 F χ).ker, isOpen_ker_detCharGL2 F χ⟩, fun g hg ↦ ?_⟩
  change (detCharGL2 F χ g : ℂ) * z = z
  rw [show detCharGL2 F χ g = 1 from hg, Units.val_one, one_mul]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- The determinant character representation `detCharRepGL2 F χ` is irreducible. -/
theorem isIrreducible_detCharRepGL2 (χ : SmoothGL1Char F) : (detCharRepGL2 F χ).IsIrreducible :=
  isIrreducible_charRep _

end BasicDefs

section Bruhat

variable {R : Type*} [CommRing R]

/-- The Weyl element $w = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}_2(R)$. -/
@[expose]
def gl2Weyl : GL (Fin 2) R where
  val := Matrix.of ![![0, 1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![1, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Upper unipotent matrix $u(x) = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_2(R)$. -/
@[expose]
def gl2Unipotent (x : R) : GL (Fin 2) R where
  val := Matrix.of ![![1, x], ![0, 1]]
  inv := Matrix.of ![![1, -x], ![0, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Diagonal matrix $\mathrm{diag}(a, d) \in \mathrm{GL}_2(R)$ for $a, d \in R^\times$. -/
@[expose]
def gl2Diag (a d : Rˣ) : GL (Fin 2) R where
  val := Matrix.of ![![(a : R), 0], ![0, (d : R)]]
  inv := Matrix.of ![![((a⁻¹ : Rˣ) : R), 0], ![0, ((d⁻¹ : Rˣ) : R)]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

private def gl2Lower (y : R) : GL (Fin 2) R where
  val := Matrix.of ![![1, 0], ![y, 1]]
  inv := Matrix.of ![![1, 0], ![-y, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] lemma gl2Weyl_val : (gl2Weyl : GL (Fin 2) R).val = Matrix.of ![![0, 1], ![1, 0]] :=
  rfl

@[simp, grind =] lemma gl2Unipotent_val (x : R) : (gl2Unipotent x).val =
  Matrix.of ![![1, x], ![0, 1]] := rfl

@[simp, grind =] lemma gl2Diag_val (a d : Rˣ) :
    (gl2Diag a d).val = Matrix.of ![![(a : R), 0], ![0, (d : R)]] := rfl

@[simp] lemma gl2Weyl_mul_self : (gl2Weyl : GL (Fin 2) R) * gl2Weyl = 1 :=
  Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] lemma gl2Weyl_inv : (gl2Weyl : GL (Fin 2) R)⁻¹ = gl2Weyl :=
  inv_eq_of_mul_eq_one_right gl2Weyl_mul_self

@[simp] lemma gl2Unipotent_zero : gl2Unipotent (0 : R) = 1 :=
  Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] lemma gl2Unipotent_add (x y : R) :
    gl2Unipotent (x + y) = gl2Unipotent x * gl2Unipotent y :=
  Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

@[simp] lemma gl2Unipotent_neg (x : R) : (gl2Unipotent x)⁻¹ = gl2Unipotent (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [← gl2Unipotent_add, add_neg_cancel, gl2Unipotent_zero])

@[simp] lemma det_gl2Weyl : (gl2Weyl : GL (Fin 2) R).det = -1 :=
  Units.ext <| by change (gl2Weyl (R := R)).val.det = -1; simp

@[simp] lemma det_gl2Unipotent (x : R) : (gl2Unipotent x).det = 1 :=
  Units.ext <| by change (gl2Unipotent x).val.det = 1; simp

@[simp] lemma det_gl2Diag (a d : Rˣ) : (gl2Diag a d).det = a * d :=
  Units.ext <| by change (gl2Diag a d).val.det = (a : R) * (d : R); simp

lemma gl2Unipotent_mem_maxUnipotent (x : R) :
    gl2Unipotent x ∈ AutomorphicForm.maxUnipotentSubgroup R 2 := by
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  refine ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j h ↦ by
      rw [gl2Unipotent_neg]; fin_cases i <;> fin_cases j <;> simp_all,
    fun i j h ↦ by
      rw [gl2Unipotent_neg]; fin_cases i <;> fin_cases j <;> simp_all⟩

lemma superdiagSum_gl2Unipotent (x : R) :
    AutomorphicForm.superdiagSum (gl2Unipotent x).val = x := by
  simp [AutomorphicForm.superdiagSum_def, Finset.sum_filter, Fin.sum_univ_two]

lemma gl2Unipotent_mem_twoBlockParabolic (x : R) :
    gl2Unipotent x ∈ twoBlockParabolic R 1 1 := by
  rw [mem_twoBlockParabolic_iff]
  refine ⟨fun i j h1 h2 ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j h1 h2 ↦ by
      have hi : i = 1 := by fin_cases i <;> simp_all
      have hj : j = 0 := by fin_cases j <;> simp_all
      subst hi; subst hj; rfl⟩

lemma gl2Diag_mem_twoBlockParabolic (a d : Rˣ) :
    gl2Diag a d ∈ twoBlockParabolic R 1 1 := by
  rw [mem_twoBlockParabolic_iff]
  refine ⟨fun i j h1 h2 ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j h1 h2 ↦ by
      have hi : i = 1 := by fin_cases i <;> simp_all
      have hj : j = 0 := by fin_cases j <;> simp_all
      subst hi; subst hj; rfl⟩

lemma twoBlockLeviProj_gl2Unipotent (x : R) :
    twoBlockLeviProj R 1 1 ⟨gl2Unipotent x, gl2Unipotent_mem_twoBlockParabolic x⟩ =
      (1, 1) := by
  apply Prod.ext <;> apply Units.ext <;> ext i j <;> fin_cases i <;> fin_cases j
  · exact (twoBlockLeviProj_fst_apply (a := 1) (b := 1) R
      ⟨gl2Unipotent x, gl2Unipotent_mem_twoBlockParabolic x⟩ 0 0).trans (by simp)
  · exact (twoBlockLeviProj_snd_apply (a := 1) (b := 1) R
      ⟨gl2Unipotent x, gl2Unipotent_mem_twoBlockParabolic x⟩ 0 0).trans (by simp)

lemma twoBlockLeviProj_gl2Diag (a d : Rˣ) :
    twoBlockLeviProj R 1 1 ⟨gl2Diag a d, gl2Diag_mem_twoBlockParabolic a d⟩ =
      ((gl1MulEquivUnits R).symm a, (gl1MulEquivUnits R).symm d) := by
  apply Prod.ext <;> apply Units.ext <;> ext i j <;> fin_cases i <;> fin_cases j
  · exact (twoBlockLeviProj_fst_apply (a := 1) (b := 1) R
      ⟨gl2Diag a d, gl2Diag_mem_twoBlockParabolic a d⟩ 0 0).trans rfl
  · exact (twoBlockLeviProj_snd_apply (a := 1) (b := 1) R
      ⟨gl2Diag a d, gl2Diag_mem_twoBlockParabolic a d⟩ 0 0).trans rfl

lemma gl2Weyl_mul_gl2Diag_mul_gl2Weyl (a d : Rˣ) :
    gl2Weyl * gl2Diag a d * gl2Weyl = gl2Diag d a :=
  Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp

lemma gl2Weyl_mul_unipotent_mul_diag (x : R) (a d : Rˣ) :
    gl2Weyl * gl2Unipotent x * gl2Diag a d =
      gl2Diag d a * gl2Weyl * gl2Unipotent (((a⁻¹ : Rˣ) : R) * (d : R) * x) :=
  Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · change (gl2Weyl * gl2Unipotent x * gl2Diag a d).val 1 1 =
        (gl2Diag d a * gl2Weyl * gl2Unipotent (((a⁻¹ : Rˣ) : R) * (d : R) * x)).val 1 1
      simp only [gl2Weyl_val, gl2Unipotent_val, gl2Diag_val, Units.val_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero, zero_add, mul_one]
      rw [one_mul, ← mul_assoc (a : R), ← mul_assoc (a : R), Units.mul_inv, one_mul, mul_comm]

private lemma gl2Weyl_mul_unipotent_eq_parabolic_mul_lower (x : Rˣ) :
    gl2Weyl * gl2Unipotent (x : R) =
      (gl2Diag (-x⁻¹) x * gl2Unipotent (-(x : R))) * gl2Lower ((x⁻¹ : Rˣ) : R) :=
  Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Lower]

lemma gl2Weyl_mul_unipotent_mul_weyl (x : Rˣ) :
    gl2Weyl * gl2Unipotent (x : R) * gl2Weyl =
      (gl2Diag (-x⁻¹) x * gl2Unipotent (-(x : R))) * gl2Weyl * gl2Unipotent ((x⁻¹ : Rˣ) : R) :=
  Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The determinant character representation `detCharRepGL2 F χ` is not $\psi$-generic for any
nontrivial additive character $\psi \neq 1$. -/
theorem not_isGeneric_detCharRepGL2 {F : Type u} [Field F] [TopologicalSpace F]
    (χ : SmoothGL1Char F) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ¬ IsGeneric ψ (detCharRepGL2 F χ) := by
  obtain ⟨x, hx⟩ : ∃ x : F, ψ x ≠ 1 := by
    by_contra h; push Not at h; exact hψ (by ext x; exact h x)
  rw [isGeneric_iff, not_nontrivial_iff_subsingleton]
  refine ⟨fun ℓ₁ ℓ₂ ↦ ?_⟩
  have hzero : ∀ ℓ : WhittakerSpace ψ (detCharRepGL2 F χ), ℓ = 0 := fun ℓ ↦ by
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun z ↦ ?_)
    have hint := Representation.IntertwiningMap.isIntertwining _ _ ℓ
      ⟨gl2Unipotent x, gl2Unipotent_mem_maxUnipotent x⟩ z
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, charRep_apply,
      genericUnipotentChar_apply, superdiagSum_gl2Unipotent,
      detCharRepGL2_apply, det_gl2Unipotent, map_one, Units.val_one, one_mul] at hint
    exact (mul_eq_zero.mp (show (ψ x - 1) * ℓ z = 0 by linear_combination hint.symm)).resolve_left
      (sub_ne_zero.mpr hx)
  rw [hzero ℓ₁, hzero ℓ₂]

/-- **Bruhat decomposition of $\mathrm{GL}_2(F)$:** every element of $\mathrm{GL}_2(F)$ lies either
in the upper-triangular Borel subgroup $B_2(F)$ or in the open Bruhat cell $B_2(F) w N_2(F)$. -/
theorem gl2_bruhat_decomp {F : Type*} [Field F] (g : GL (Fin 2) F) :
    g ∈ twoBlockParabolic F 1 1 ∨
      ∃ p ∈ twoBlockParabolic F 1 1, ∃ x : F, g = p * gl2Weyl * gl2Unipotent x := by
  by_cases hc : g.val 1 0 = 0
  · left; rw [mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp_all
  · right; let x : F := g.val 1 1 / g.val 1 0
    refine ⟨g * (gl2Unipotent x)⁻¹ * gl2Weyl⁻¹, ?_, x, by group⟩
    rw [mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
    have hi1 : i = 1 := by fin_cases i <;> simp_all
    have hj0 : j = 0 := by fin_cases j <;> simp_all
    subst hi1; subst hj0
    change (g.val * (gl2Unipotent (-x)).val * (gl2Weyl (R := F)).val) 1 0 = 0
    simp only [gl2Unipotent_val, gl2Weyl_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, x]
    field_simp [hc]; ring

/-- Every element of `twoBlockParabolic F 1 1` factors as `gl2Diag a d * gl2Unipotent x`. -/
lemma twoBlockParabolic_eq_diag_mul_unipotent {F : Type*} [Field F] {p : GL (Fin 2) F}
    (hp : p ∈ twoBlockParabolic F 1 1) :
    ∃ (a d : Fˣ) (x : F), p = gl2Diag a d * gl2Unipotent x := by
  have hp10 : p.val 1 0 = 0 :=
    (mem_twoBlockParabolic_iff_of_field.mp hp) 1 0 le_rfl (by decide)
  have hdet : p.val 0 0 * p.val 1 1 ≠ 0 := by
    simpa [Matrix.det_fin_two, hp10] using p.det.ne_zero
  let a : Fˣ := Units.mk0 (p.val 0 0) (left_ne_zero_of_mul hdet)
  let d : Fˣ := Units.mk0 (p.val 1 1) (right_ne_zero_of_mul hdet)
  refine ⟨a, d, (a⁻¹ : F) * p.val 0 1, Units.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j
  · simp [a]
  · change p.val 0 1 = (gl2Diag a d * gl2Unipotent ((a⁻¹ : F) * p.val 0 1)).val 0 1
    simp only [gl2Diag_val, gl2Unipotent_val, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, a,
      Units.val_mk0]
    exact (mul_inv_cancel_left₀ (left_ne_zero_of_mul hdet) (p.val 0 1)).symm
  · simp [hp10]
  · simp [d]

end Bruhat

/-! ### Section 2: Open-Cell Identification `ker(evOne) ≃ C_c^\infty(F)` and Asymptotics -/

section OpenCell

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Carrier submodule of `principalSeriesGL2 F χ₁ χ₂`. -/
noncomputable abbrev principalSeriesGL2Carrier (χ₁ χ₂ : SmoothGL1Char F) :=
  Representation.smoothParabolicIndSubmodule (twoBlockParabolic F 1 1)
    (twoBlockLeviProj F 1 1) (twoBlockModularSqrtUnit F 1 1)
    (extTensor (gl1CharRep F χ₁) (gl1CharRep F χ₂))

private noncomputable abbrev ccLid : ℂ ⊗[ℂ] ℂ ≃ₗ[ℂ] ℂ := TensorProduct.lid ℂ ℂ

private lemma ccLid_tmul (a b : ℂ) : ccLid (a ⊗ₜ[ℂ] b) = a * b := by simp [ccLid]

private lemma ccLid_symm_apply (z : ℂ) : ccLid.symm z = z • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) :=
  ccLid.injective (by simp)

/-- Normalized Borel induction character on `twoBlockParabolic F 1 1`. -/
noncomputable def borelIndChar (χ₁ χ₂ : SmoothGL1Char F) :
    twoBlockParabolic F 1 1 →* ℂˣ where
  toFun p :=
    let m := twoBlockLeviProj F 1 1 p
    twoBlockModularSqrtUnit F 1 1 m * χ₁.1 m.1 * χ₂.1 m.2
  map_one' := by simp
  map_mul' p q := by simp only [map_mul, Prod.fst_mul, Prod.snd_mul]; ac_rfl

private noncomputable def borelDiagChar (χ₁ χ₂ : SmoothGL1Char F) : Fˣ × Fˣ →* ℂˣ where
  toFun p := borelIndChar χ₁ χ₂ ⟨gl2Diag p.1 p.2, gl2Diag_mem_twoBlockParabolic p.1 p.2⟩
  map_one' := by
    change borelIndChar χ₁ χ₂ ⟨gl2Diag (1 : Fˣ) 1, gl2Diag_mem_twoBlockParabolic 1 1⟩ = 1
    have h1 : gl2Diag (1 : Fˣ) 1 = 1 :=
      Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
    have : (⟨gl2Diag (1 : Fˣ) 1, gl2Diag_mem_twoBlockParabolic 1 1⟩ :
        twoBlockParabolic F 1 1) = 1 := Subtype.ext h1
    rw [this, map_one]
  map_mul' p q := by
    change borelIndChar χ₁ χ₂ ⟨gl2Diag (p.1 * q.1) (p.2 * q.2), _⟩ = _
    have hm : gl2Diag (p.1 * q.1) (p.2 * q.2) = gl2Diag p.1 p.2 * gl2Diag q.1 q.2 :=
      Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
    have : (⟨gl2Diag (p.1 * q.1) (p.2 * q.2),
        gl2Diag_mem_twoBlockParabolic (p.1 * q.1) (p.2 * q.2)⟩ :
        twoBlockParabolic F 1 1) =
        ⟨gl2Diag p.1 p.2, gl2Diag_mem_twoBlockParabolic p.1 p.2⟩ *
          ⟨gl2Diag q.1 q.2, gl2Diag_mem_twoBlockParabolic q.1 q.2⟩ := Subtype.ext hm
    rw [this, map_mul]

private lemma extTensor_apply_tmul (χ₁ χ₂ : SmoothGL1Char F)
    (p : twoBlockParabolic F 1 1) (z : ℂ) :
    (twoBlockModularSqrtUnit F 1 1 (twoBlockLeviProj F 1 1 p) : ℂˣ) •
      extTensor (gl1CharRep F χ₁) (gl1CharRep F χ₂)
        (twoBlockLeviProj F 1 1 p) (z • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) =
      ((borelIndChar χ₁ χ₂ p : ℂ) * z) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
  rw [map_smul, extTensor_tmul]
  simp only [gl1CharRep_apply, mul_one, Units.smul_def, borelIndChar, MonoidHom.coe_mk,
    OneHom.coe_mk, Units.val_mul]
  have htmul : ((χ₁.1 (twoBlockLeviProj F 1 1 p).1 : ℂ) ⊗ₜ[ℂ]
      (χ₂.1 (twoBlockLeviProj F 1 1 p).2 : ℂ)) =
      ((χ₁.1 (twoBlockLeviProj F 1 1 p).1 : ℂ) *
        (χ₂.1 (twoBlockLeviProj F 1 1 p).2 : ℂ)) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) :=
    ccLid.injective (by simp [ccLid])
  rw [htmul, smul_smul, smul_smul]
  congr 1; ring

/-- Left parabolic transformation law for sections of `principalSeriesGL2`. -/
lemma principalSeriesGL2_parabolic_left (χ₁ χ₂ : SmoothGL1Char F)
    (f : principalSeriesGL2Carrier (F := F) χ₁ χ₂)
    (p : twoBlockParabolic F 1 1) (g : GL (Fin 2) F) :
    TensorProduct.lid ℂ ℂ (f.1 ((p : GL (Fin 2) F) * g)) =
      (borelIndChar χ₁ χ₂ p : ℂ) * TensorProduct.lid ℂ ℂ (f.1 g) := by
  have hv : f.1 g = ccLid (f.1 g) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) :=
    (ccLid_symm_apply (ccLid (f.1 g))).symm.trans (ccLid.symm_apply_apply (f.1 g)) |>.symm
  change ccLid _ = _
  rw [f.2.1 p g]; nth_rw 1 [hv]
  rw [extTensor_apply_tmul, map_smul, ccLid_tmul, mul_one, smul_eq_mul, mul_one]

/-- Value of `borelIndChar` on a diagonal matrix. -/
lemma borelIndChar_diag (χ₁ χ₂ : SmoothGL1Char F) (a d : Fˣ) :
    (borelIndChar χ₁ χ₂ ⟨gl2Diag a d, gl2Diag_mem_twoBlockParabolic a d⟩ : ℂ) =
      (nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm a) : ℂ) *
      (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm d) : ℂ) *
      (χ₁.1 ((gl1MulEquivUnits F).symm a) : ℂ) *
      (χ₂.1 ((gl1MulEquivUnits F).symm d) : ℂ) := by
  simp only [borelIndChar, MonoidHom.coe_mk, OneHom.coe_mk, twoBlockLeviProj_gl2Diag,
    twoBlockModularSqrtUnit_apply, Units.val_mul, Nat.cast_one, neg_div]

/-- `borelIndChar` is trivial on upper-triangular unipotent matrices. -/
@[simp] lemma borelIndChar_unipotent (χ₁ χ₂ : SmoothGL1Char F) (x : F) :
    borelIndChar χ₁ χ₂ ⟨gl2Unipotent x, gl2Unipotent_mem_twoBlockParabolic x⟩ = 1 := by
  simp [borelIndChar, twoBlockLeviProj_gl2Unipotent]

private lemma borelIndChar_eq_diag (χ₁ χ₂ : SmoothGL1Char F) (p : twoBlockParabolic F 1 1) :
    borelIndChar χ₁ χ₂ p = borelDiagChar χ₁ χ₂
      (Units.mk0 (p.1.val 0 0) (by
        have hp10 := (mem_twoBlockParabolic_iff_of_field.mp p.2) 1 0 le_rfl (by decide)
        exact left_ne_zero_of_mul (by simpa [Matrix.det_fin_two, hp10] using p.1.det.ne_zero)),
       Units.mk0 (p.1.val 1 1) (by
        have hp10 := (mem_twoBlockParabolic_iff_of_field.mp p.2) 1 0 le_rfl (by decide)
        exact right_ne_zero_of_mul (by simpa [Matrix.det_fin_two,
          hp10] using p.1.det.ne_zero))) := by
  obtain ⟨a, d, x, hpad⟩ := twoBlockParabolic_eq_diag_mul_unipotent p.2
  have hp_eq : p = ⟨gl2Diag a d, gl2Diag_mem_twoBlockParabolic a d⟩ *
      ⟨gl2Unipotent x, gl2Unipotent_mem_twoBlockParabolic x⟩ := Subtype.ext hpad
  have ha : (a : F) = p.1.val 0 0 := by
    have := congrArg (fun M : GL (Fin 2) F ↦ M.val 0 0) hpad; simpa using this.symm
  have hd : (d : F) = p.1.val 1 1 := by
    have := congrArg (fun M : GL (Fin 2) F ↦ M.val 1 1) hpad; simpa using this.symm
  nth_rw 1 [hp_eq]; rw [map_mul, borelIndChar_unipotent, mul_one]
  change borelIndChar χ₁ χ₂ ⟨gl2Diag a d, _⟩ = borelIndChar χ₁ χ₂ ⟨gl2Diag _ _, _⟩
  congr 1; apply Subtype.ext; exact congrArg₂ gl2Diag (Units.ext ha) (Units.ext hd)

/-- Value of `nuChar` on a $\mathrm{GL}_1(F)$ unit. -/
lemma nuChar_gl1_symm (a : Fˣ) :
    (nuChar F 1 ((gl1MulEquivUnits F).symm a) : ℝ) =
      (TauCeti.normalizedAbsoluteValue F (a : F) : ℝ) := by
  rw [nuChar_apply]
  have hdet : (((gl1MulEquivUnits F).symm a).det : F) = (a : F) := by
    change Matrix.det (((gl1MulEquivUnits F).symm a).val) = (a : F)
    rw [Matrix.det_fin_one]; rfl
  rw [hdet]; rfl

/-- Value of `nuComplexChar F 1 (-1)` on a unit. -/
lemma nuComplexChar_gl1_neg_one (a : Fˣ) :
    (nuComplexChar F 1 (-1 : ℂ) ((gl1MulEquivUnits F).symm a) : ℂ) =
      (((TauCeti.normalizedAbsoluteValue F (a : F) : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) from by norm_num, coe_nuComplexChar_ofReal,
    Real.rpow_neg_one, nuChar_gl1_symm]

/-- `nuComplexChar` is trivial at $-1$. -/
@[simp] lemma nuComplexChar_gl1_neg_unit (s : ℂ) :
    nuComplexChar F 1 s ((gl1MulEquivUnits F).symm (-1 : Fˣ)) = 1 :=
  Units.ext <| by
    rw [coe_nuComplexChar, nuChar_gl1_symm, Units.val_neg, Units.val_one]
    have hsq : (TauCeti.normalizedAbsoluteValue F (-1 : F) : ℝ) ^ 2 = 1 := by
      exact_mod_cast (show TauCeti.normalizedAbsoluteValue F (-1 : F) ^ 2 = 1 by
        rw [← map_pow]; simp)
    have h1 : (TauCeti.normalizedAbsoluteValue F (-1 : F) : ℝ) = 1 := by
      nlinarith [NNRat.cast_nonneg (α := ℝ) (TauCeti.normalizedAbsoluteValue F (-1 : F))]
    rw [h1]; simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma coe_one_matrix (i j : Fin 2) :
    (((1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j : 𝒪[F]) : F) = (1 : Matrix (Fin 2) (Fin 2) F) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private noncomputable def gl2ToInt : glIntCompactSubgroup F 2 →* GL (Fin 2) 𝒪[F] where
  toFun k :=
    { val := Matrix.of fun i j ↦ ⟨k.1.val i j, (mem_glIntCompactSubgroup_iff.mp k.2).1 i j⟩
      inv := Matrix.of fun i j ↦ ⟨k.1.inv i j, (mem_glIntCompactSubgroup_iff.mp k.2).2 i j⟩
      val_inv := by
        ext i j; have h := congrArg (fun M : Matrix _ _ F ↦ M i j) k.1.val_inv
        rw [coe_one_matrix]; simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
      inv_val := by
        ext i j; have h := congrArg (fun M : Matrix _ _ F ↦ M i j) k.1.inv_val
        rw [coe_one_matrix]; simpa [Matrix.mul_apply, Fin.sum_univ_two] using h }
  map_one' := Units.ext <| by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' a b := Units.ext <| by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def gl2CongruenceSubgroup (n : ℕ) :
    OpenSubgroup (GL (Fin 2) F) := by
  let red : glIntCompactSubgroup F 2 →* GL (Fin 2) (𝒪[F] ⧸ (𝓂[F] ^ n)) :=
    (Units.map (RingHom.mapMatrix (Ideal.Quotient.mk (𝓂[F] ^ n))).toMonoidHom).comp gl2ToInt
  refine ⟨red.ker.map (glIntCompactSubgroup F 2).subtype, ?_⟩
  have hset : (red.ker.map (glIntCompactSubgroup F 2).subtype : Set (GL (Fin 2) F)) =
      (glIntCompactSubgroup F 2 : Set (GL (Fin 2) F)) ∩
        ⋂ (i : Fin 2) (j : Fin 2),
          {g : GL (Fin 2) F | g.val i j -
            (1 : Matrix (Fin 2) (Fin 2) F) i j ∈ valBall F n} := by
    ext g
    simp only [SetLike.mem_coe, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hk, hball⟩ ↦ ⟨⟨g, hk⟩, ?_, rfl⟩⟩
    · rintro ⟨⟨k, hk⟩, hker, rfl⟩
      refine ⟨hk, fun i j ↦ ?_⟩
      have hij : Ideal.Quotient.mk (𝓂[F] ^ n)
          ⟨k.val i j, (mem_glIntCompactSubgroup_iff.mp hk).1 i j⟩ =
          Ideal.Quotient.mk (𝓂[F] ^ n) ((1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j) := by
        have := congrArg (fun u : GL (Fin 2) (𝒪[F] ⧸ (𝓂[F] ^ n)) ↦ u.val i j) hker
        by_cases h : i = j <;> simpa [red, gl2ToInt, Matrix.one_apply, h] using this
      have hmem : (⟨k.val i j, (mem_glIntCompactSubgroup_iff.mp hk).1 i j⟩ : 𝒪[F]) -
          (1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j ∈ 𝓂[F] ^ n := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]; exact sub_eq_zero.mpr hij
      rw [← image_maximalIdeal_pow_eq_valBall n]
      refine ⟨_, hmem, ?_⟩
      change k.val i j - (((1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j : 𝒪[F]) : F) = _
      rw [coe_one_matrix]
    · apply Units.ext; ext i j
      have hmk : Ideal.Quotient.mk (𝓂[F] ^ n)
          ⟨g.val i j, (mem_glIntCompactSubgroup_iff.mp hk).1 i j⟩ =
          Ideal.Quotient.mk (𝓂[F] ^ n) ((1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j) := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨y, hy, hyval⟩ := (image_maximalIdeal_pow_eq_valBall (F :=
          F) n).symm ▸ hball i j
        have hyeq : (⟨g.val i j, (mem_glIntCompactSubgroup_iff.mp hk).1 i j⟩ : 𝒪[F]) -
            (1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j = y := Subtype.ext (by
          rw [hyval]; change g.val i j - (((1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j : 𝒪[F]) : F) = _
          rw [coe_one_matrix])
        exact hyeq ▸ hy
      by_cases h : i = j <;> simpa [red, gl2ToInt, Matrix.one_apply, h] using hmk
  change IsOpen ((red.ker.map (glIntCompactSubgroup F 2).subtype : Set (GL (Fin 2) F)))
  rw [hset]
  exact (isOpen_glIntCompactSubgroup F 2).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      (isOpen_valBall n).preimage
        (((continuous_apply j).comp ((continuous_apply i).comp
          (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) F)))).sub continuous_const))

private lemma mem_gl2CongruenceSubgroup_entry {n : ℕ} {g : GL (Fin 2) F}
    (hg : g ∈ gl2CongruenceSubgroup (F := F) n) (i j : Fin 2) :
    g.val i j - (1 : Matrix (Fin 2) (Fin 2) F) i j ∈ valBall F n := by
  obtain ⟨⟨u, hu⟩, hker, rfl⟩ := hg
  have hij : Ideal.Quotient.mk (𝓂[F] ^ n)
      ⟨u.val i j, (mem_glIntCompactSubgroup_iff.mp hu).1 i j⟩ =
      Ideal.Quotient.mk (𝓂[F] ^ n) ((1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j) := by
    have := congrArg (fun M : GL (Fin 2) (𝒪[F] ⧸ (𝓂[F] ^ n)) ↦ M.val i j) hker
    by_cases h : i = j <;> simpa [gl2ToInt, Matrix.one_apply, h] using this
  have h1 : (⟨u.val i j, (mem_glIntCompactSubgroup_iff.mp hu).1 i j⟩ : 𝒪[F]) -
      (1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j ∈ 𝓂[F] ^ n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]; exact sub_eq_zero.mpr hij
  rw [← image_maximalIdeal_pow_eq_valBall n]
  refine ⟨_, h1, ?_⟩
  change u.val i j - (((1 : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j : 𝒪[F]) : F) = _
  rw [coe_one_matrix]; rfl

private lemma exists_gl2CongruenceSubgroup_subset {U : Set (GL (Fin 2) F)}
    (hU : U ∈ 𝓝 (1 : GL (Fin 2) F)) :
    ∃ n : ℕ, (gl2CongruenceSubgroup (F := F) n : Set (GL (Fin 2) F)) ⊆ U := by
  rw [Units.isEmbedding_embedProduct.nhds_eq_comap, show Units.embedProduct _ (1 : GL (Fin 2) F) =
    (1, 1) from rfl, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWsub⟩ := hU
  let φ : (Fin 8 → F) → Matrix (Fin 2) (Fin 2) F × (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ := fun v ↦
    ((1 : Matrix (Fin 2) (Fin 2) F) + Matrix.of ![![v 0, v 1], ![v 2, v 3]],
      MulOpposite.op ((1 : Matrix (Fin 2) (Fin 2) F) + Matrix.of ![![v 4, v 5], ![v 6, v 7]]))
  have hφ_cont : Continuous φ := by
    refine Continuous.prodMk (continuous_const.add ?_)
      (MulOpposite.continuous_op.comp (continuous_const.add ?_)) <;>
      (refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_; fin_cases i <;> fin_cases j <;>
        exact continuous_apply _)
  have hφ0 : φ 0 = (1, 1) := by
    apply Prod.ext
    · ext i j; fin_cases i <;> fin_cases j <;> simp [φ]
    · apply MulOpposite.unop_injective; ext i j; fin_cases i <;> fin_cases j <;> simp [φ]
  have hpre : φ ⁻¹' W ∈ 𝓝 (0 : Fin 8 → F) :=
    hφ_cont.continuousAt.preimage_mem_nhds (by rwa [hφ0])
  rw [nhds_pi, Filter.mem_pi'] at hpre
  obtain ⟨_, t, ht, htsub⟩ := hpre
  have hball : ∀ i : Fin 8, ∃ k : ℤ, valBall F k ⊆ t i := fun i ↦
    exists_valBall_subset_of_mem_nhds_zero (ht i)
  choose k hk using hball
  let n : ℕ := Finset.univ.sup fun i : Fin 8 ↦ (k i).toNat
  refine ⟨n, fun g hg ↦ hWsub ?_⟩
  let v : Fin 8 → F := ![g.val 0 0 - 1, g.val 0 1, g.val 1 0, g.val 1 1 - 1,
    g.inv 0 0 - 1, g.inv 0 1, g.inv 1 0, g.inv 1 1 - 1]
  have hv_eq : φ v = Units.embedProduct _ g := by
    apply Prod.ext
    · ext i j; fin_cases i <;> fin_cases j <;> simp [φ, v]
    · apply MulOpposite.unop_injective; ext i j; fin_cases i <;> fin_cases j <;> simp [φ, v]
  change Units.embedProduct _ g ∈ W; rw [← hv_eq]
  refine htsub fun idx _ ↦ hk idx (valBall_antitone (n := (n : ℤ)) ?_ ?_)
  · have hle : (k idx).toNat ≤ n :=
      Finset.le_sup (f := fun i : Fin 8 ↦ (k i).toNat) (Finset.mem_univ idx)
    omega
  · have hgi := (gl2CongruenceSubgroup (F := F) n).inv_mem hg
    fin_cases idx
    · simpa [v] using mem_gl2CongruenceSubgroup_entry hg 0 0
    · simpa [v] using mem_gl2CongruenceSubgroup_entry hg 0 1
    · simpa [v] using mem_gl2CongruenceSubgroup_entry hg 1 0
    · simpa [v] using mem_gl2CongruenceSubgroup_entry hg 1 1
    · simpa [v] using mem_gl2CongruenceSubgroup_entry hgi 0 0
    · simpa [v] using mem_gl2CongruenceSubgroup_entry hgi 0 1
    · simpa [v] using mem_gl2CongruenceSubgroup_entry hgi 1 0
    · simpa [v] using mem_gl2CongruenceSubgroup_entry hgi 1 1

private lemma gl2_iwasawa_decomp (g : GL (Fin 2) F) :
    ∃ (p : twoBlockParabolic F 1 1) (k : glIntCompactSubgroup F 2),
      g = (p : GL (Fin 2) F) * (k : GL (Fin 2) F) := by
  by_cases hle :
      TauCeti.normalizedAbsoluteValue F (g.val 1 0) ≤
        TauCeti.normalizedAbsoluteValue F (g.val 1 1)
  · have hd : g.val 1 1 ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hle
      have hc : g.val 1 0 = 0 := (TauCeti.normalizedAbsoluteValue F).eq_zero.mp
        (le_antisymm hle zero_le)
      exact g.det.ne_zero (by simp [Matrix.det_fin_two, hc, h0])
    let y : F := g.val 1 0 / g.val 1 1
    have hy : y ∈ 𝒪[F] := by
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one, map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    have hk : gl2Lower y ∈ glIntCompactSubgroup F 2 := by
      rw [mem_glIntCompactSubgroup_iff]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · change (Matrix.of ![![1, 0], ![y, 1]] : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]
        fin_cases i <;> fin_cases j <;> simp [hy]
      · change (Matrix.of ![![1, 0], ![-y, 1]] : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]
        fin_cases i <;> fin_cases j <;> simp [neg_mem hy]
    have hp : g * (gl2Lower y)⁻¹ ∈ twoBlockParabolic F 1 1 := by
      rw [mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
      have hi1 : i = 1 := by fin_cases i <;> simp_all
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hi1; subst hj0
      change (g.val * (gl2Lower y).inv) 1 0 = 0
      simp only [gl2Lower, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, y]
      field_simp [hd]; ring
    exact ⟨⟨g * (gl2Lower y)⁻¹, hp⟩, ⟨gl2Lower y, hk⟩, by group⟩
  · push Not at hle
    have hc : g.val 1 0 ≠ 0 :=
      fun h0 ↦ by rw [h0, map_zero] at hle; exact not_lt_of_ge zero_le hle
    let x : F := g.val 1 1 / g.val 1 0
    have hx : x ∈ 𝒪[F] := by
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one, map_div₀]
      exact div_le_one_of_le₀ hle.le zero_le
    have hw : (gl2Weyl : GL (Fin 2) F) ∈ glIntCompactSubgroup F 2 := by
      rw [mem_glIntCompactSubgroup_iff]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
        (change (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]
         fin_cases i <;> fin_cases j <;> simp)
    have hu : gl2Unipotent x ∈ glIntCompactSubgroup F 2 := by
      rw [mem_glIntCompactSubgroup_iff]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · change (Matrix.of ![![1, x], ![0, 1]] : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]
        fin_cases i <;> fin_cases j <;> simp [hx]
      · change (Matrix.of ![![1, -x], ![0, 1]] : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]
        fin_cases i <;> fin_cases j <;> simp [neg_mem hx]
    have hp : g * (gl2Weyl * gl2Unipotent x)⁻¹ ∈ twoBlockParabolic F 1 1 := by
      rw [mem_twoBlockParabolic_iff_of_field]; intro i j hi hj
      have hi1 : i = 1 := by fin_cases i <;> simp_all
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hi1; subst hj0
      change (g.val * ((gl2Weyl * gl2Unipotent x)⁻¹ : GL (Fin 2) F).val) 1 0 = 0
      rw [_root_.mul_inv_rev, gl2Unipotent_neg, gl2Weyl_inv]
      change (g.val * ((gl2Unipotent (-x)).val * (gl2Weyl (R := F)).val)) 1 0 = 0
      simp only [gl2Unipotent_val, gl2Weyl_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, x]
      field_simp [hc]; ring
    exact ⟨⟨g * (gl2Weyl * gl2Unipotent x)⁻¹, hp⟩,
      ⟨gl2Weyl * gl2Unipotent x, (glIntCompactSubgroup F 2).mul_mem hw hu⟩, by group⟩

private lemma mem_psCarrier_of_isLocallyConstant {χ₁ χ₂ : SmoothGL1Char F}
    {f : GL (Fin 2) F → ℂ ⊗[ℂ] ℂ}
    (hL : ∀ (p : twoBlockParabolic F 1 1) (g : GL (Fin 2) F),
      f ((p : GL (Fin 2) F) * g) =
        (twoBlockModularSqrtUnit F 1 1 (twoBlockLeviProj F 1 1 p) : ℂˣ) •
          extTensor (gl1CharRep F χ₁) (gl1CharRep F χ₂)
            (twoBlockLeviProj F 1 1 p) (f g))
    (hlc : IsLocallyConstant f) : f ∈ principalSeriesGL2Carrier (F := F) χ₁ χ₂ := by
  refine ⟨hL, ?_⟩
  have hloc : ∀ k₀ : GL (Fin 2) F,
      ∃ (U W : Set (GL (Fin 2) F)), IsOpen U ∧ k₀ ∈ U ∧ W ∈ 𝓝 (1 : GL (Fin 2) F) ∧
        ∀ u ∈ U, ∀ w ∈ W, f (u * w) = f u := fun k₀ ↦ by
    have hV : {g : GL (Fin 2) F | f g = f k₀} ∈ 𝓝 k₀ := hlc.eventually_eq k₀
    have hmul := continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hV :
      {g | f g = f k₀} ∈ 𝓝 ((k₀, (1 : GL (Fin 2) F)).1 * (k₀, 1).2))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul
    obtain ⟨U₀, hU₀, W, hW, hUW⟩ := hmul
    obtain ⟨U, hUsub, hUopen, hk₀U⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₀ hV)
    exact ⟨U, W, hUopen, hk₀U, hW, fun u hu w hw ↦
      (hUW (Set.mk_mem_prod (hUsub hu).1 hw)).trans (hUsub hu).2.symm⟩
  choose U W hUopen hkU hW hUW using hloc
  obtain ⟨s, hs⟩ := (isCompact_glIntCompactSubgroup F 2).elim_finite_subcover U hUopen
    fun k _ ↦ Set.mem_iUnion.mpr ⟨k, hkU k⟩
  obtain ⟨n, hn⟩ := exists_gl2CongruenceSubgroup_subset
    ((Filter.biInter_finset_mem s).mpr fun k _ ↦ hW k)
  refine ⟨gl2CongruenceSubgroup (F := F) n, fun h hh g ↦ ?_⟩
  obtain ⟨p, k₀, rfl⟩ := gl2_iwasawa_decomp g
  obtain ⟨k, hk, hk₀U⟩ := Set.mem_iUnion₂.mp (hs k₀.2)
  rw [mul_assoc, hL p (k₀.1 * h), hL p k₀.1,
    hUW k k₀.1 hk₀U h ((Set.mem_iInter₂.mp (hn hh)) k hk)]

/-- Evaluation at the identity element $1 \in \mathrm{GL}_2(F)$ on `principalSeriesGL2`. -/
@[expose]
noncomputable def evOne (χ₁ χ₂ : SmoothGL1Char F) :
    principalSeriesGL2Carrier (F := F) χ₁ χ₂ →ₗ[ℂ] ℂ where
  toFun f := TensorProduct.lid ℂ ℂ (f.1 1)
  map_add' f₁ f₂ := by change TensorProduct.lid ℂ ℂ (f₁.1 1 + f₂.1 1) = _; exact map_add _ _ _
  map_smul' c f := by change TensorProduct.lid ℂ ℂ (c • f.1 1) = _; exact map_smul _ _ _

lemma evOne_apply (χ₁ χ₂ : SmoothGL1Char F)
    (f : principalSeriesGL2Carrier (F := F) χ₁ χ₂) :
    evOne χ₁ χ₂ f = TensorProduct.lid ℂ ℂ (f.1 1) := rfl

lemma principalSeriesGL2_apply_eq_smul_tmul {χ₁ χ₂ : SmoothGL1Char F}
    (f : principalSeriesGL2Carrier (F := F) χ₁ χ₂) (g : GL (Fin 2) F) :
    f.1 g = TensorProduct.lid ℂ ℂ (f.1 g) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) :=
  (ccLid_symm_apply (ccLid (f.1 g))).symm.trans (ccLid.symm_apply_apply (f.1 g)) |>.symm

/-- Restriction of a principal series section to the open Bruhat cell $w u(x)$. -/
@[expose]
noncomputable def bruhatRestrict {χ₁ χ₂ : SmoothGL1Char F}
    (f : principalSeriesGL2Carrier (F := F) χ₁ χ₂) :
    F → ℂ := fun x ↦ TensorProduct.lid ℂ ℂ (f.1 (gl2Weyl * gl2Unipotent x))

lemma bruhatRestrict_apply {χ₁ χ₂ : SmoothGL1Char F}
    (f : principalSeriesGL2Carrier (F := F) χ₁ χ₂) (x : F) :
    bruhatRestrict f x = TensorProduct.lid ℂ ℂ (f.1 (gl2Weyl * gl2Unipotent x)) := rfl

@[simp] lemma bruhatRestrict_add {χ₁ χ₂ : SmoothGL1Char F} (f₁ f₂ : principalSeriesGL2Carrier (F :=
  F) χ₁ χ₂) :
    bruhatRestrict (f₁ + f₂) = bruhatRestrict f₁ + bruhatRestrict f₂ := funext fun _ ↦ by
  simp [bruhatRestrict]

@[simp] lemma bruhatRestrict_smul {χ₁ χ₂ : SmoothGL1Char F} (c : ℂ)
  (f : principalSeriesGL2Carrier (F := F) χ₁ χ₂) :
    bruhatRestrict (c • f) = c • bruhatRestrict f := funext fun _ ↦ by simp [bruhatRestrict]

/-- Action of upper unipotent matrices on the open Bruhat cell. -/
lemma bruhatRestrict_unipotent {χ₁ χ₂ : SmoothGL1Char F} (b : F)
    (f : principalSeriesGL2Carrier (F := F) χ₁ χ₂)
    (x : F) :
    bruhatRestrict (principalSeriesGL2 F χ₁ χ₂ (gl2Unipotent b) f) x =
      bruhatRestrict f (x + b) := by
  simp only [bruhatRestrict, coe_principalSeriesGL2_apply, mul_assoc, ← gl2Unipotent_add]

/-- Action of diagonal matrices on the open Bruhat cell. -/
lemma bruhatRestrict_diag {χ₁ χ₂ : SmoothGL1Char F} (a d : Fˣ) (f : principalSeriesGL2Carrier (F :=
    F) χ₁ χ₂)
    (x : F) :
    bruhatRestrict (principalSeriesGL2 F χ₁ χ₂ (gl2Diag a d) f) x =
      (borelIndChar χ₁ χ₂ ⟨gl2Diag d a, gl2Diag_mem_twoBlockParabolic d a⟩ : ℂ) *
        bruhatRestrict f ((a⁻¹ : F) * (d : F) * x) := by
  change TensorProduct.lid ℂ ℂ (f.1 (gl2Weyl * gl2Unipotent x * gl2Diag a d)) = _
  rw [gl2Weyl_mul_unipotent_mul_diag, mul_assoc,
    principalSeriesGL2_parabolic_left χ₁ χ₂ f ⟨gl2Diag d a, gl2Diag_mem_twoBlockParabolic d a⟩ _]
  simp only [bruhatRestrict, Units.val_inv_eq_inv_val]

private lemma borelIndChar_neg_inv_diag (χ₁ χ₂ : SmoothGL1Char F) (x : Fˣ) :
    (borelIndChar χ₁ χ₂
      (⟨gl2Diag (-x⁻¹) x, gl2Diag_mem_twoBlockParabolic (-x⁻¹) x⟩ *
        ⟨gl2Unipotent (-(x : F)), gl2Unipotent_mem_twoBlockParabolic (-(x : F))⟩) : ℂ) =
      (((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ)⁻¹ : ℝ) : ℂ) *
        (χ₁.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) *
        ((χ₁.1 ((gl1MulEquivUnits F).symm x))⁻¹ : ℂ) *
        (χ₂.1 ((gl1MulEquivUnits F).symm x) : ℂ) := by
  simp only [map_mul, borelIndChar_unipotent, mul_one, borelIndChar_diag]
  have hneg : (-x⁻¹ : Fˣ) = (-1 : Fˣ) * x⁻¹ := Units.ext (by simp)
  rw [hneg, map_mul, map_mul, map_inv, map_mul, map_inv, map_inv, Units.val_mul, Units.val_mul,
    nuComplexChar_gl1_neg_unit, Units.val_one, one_mul, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val]
  have hnu :
      ((nuComplexChar F 1 (1 / 2 : ℂ) ((gl1MulEquivUnits F).symm x) : ℂ)⁻¹ *
        (nuComplexChar F 1 (-(1 / 2 : ℂ)) ((gl1MulEquivUnits F).symm x) : ℂ)) =
      (((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← MonoidHom.inv_apply,
      ← nuComplexChar_neg]
    have hadd := congrArg (fun φ : GL (Fin 1) F →* ℂˣ ↦
      (φ ((gl1MulEquivUnits F).symm x) : ℂ))
      (nuComplexChar_add (F := F) (n := 1) (-(1 / 2 : ℂ)) (-(1 / 2 : ℂ)))
    rw [show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = (-1 : ℂ) by ring] at hadd
    rw [← MonoidHom.mul_apply, ← hadd, nuComplexChar_gl1_neg_one]
  rw [← hnu]; ring

/-- Action of the Weyl element $w$ on the punctured open Bruhat cell. -/
lemma bruhatRestrict_weyl_of_ne_zero {χ₁ χ₂ : SmoothGL1Char F} (f : principalSeriesGL2Carrier (F :=
    F) χ₁ χ₂)
    (x : Fˣ) :
    bruhatRestrict (principalSeriesGL2 F χ₁ χ₂ gl2Weyl f) (x : F) =
      (((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ)⁻¹ : ℝ) : ℂ) *
        (χ₁.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) *
        ((χ₁.1 ((gl1MulEquivUnits F).symm x))⁻¹ : ℂ) *
        (χ₂.1 ((gl1MulEquivUnits F).symm x) : ℂ) *
        bruhatRestrict f (x⁻¹ : F) := by
  change TensorProduct.lid ℂ ℂ (f.1 (gl2Weyl * gl2Unipotent (x : F) * gl2Weyl)) = _
  rw [gl2Weyl_mul_unipotent_mul_weyl x, mul_assoc]
  have hL := principalSeriesGL2_parabolic_left χ₁ χ₂ f
    (⟨gl2Diag (-x⁻¹) x, gl2Diag_mem_twoBlockParabolic (-x⁻¹) x⟩ *
      ⟨gl2Unipotent (-(x : F)), gl2Unipotent_mem_twoBlockParabolic (-(x : F))⟩)
    (gl2Weyl * gl2Unipotent ((x⁻¹ : Fˣ) : F))
  rw [Subgroup.coe_mul] at hL
  rw [hL, borelIndChar_neg_inv_diag, Units.val_inv_eq_inv_val]; rfl

/-- Asymptotic formula for `bruhatRestrict f x` for large $|x|$. -/
lemma bruhatRestrict_asymptotic {χ₁ χ₂ : SmoothGL1Char F} (f : principalSeriesGL2Carrier (F :=
    F) χ₁ χ₂) :
    ∃ N : ℤ, ∀ x : Fˣ, (x : F) ∉ valBall F (-N) →
      bruhatRestrict f (x : F) =
        (((TauCeti.normalizedAbsoluteValue F (x : F) : ℝ)⁻¹ : ℝ) : ℂ) *
          (χ₁.1 ((gl1MulEquivUnits F).symm (-1 : Fˣ)) : ℂ) *
          ((χ₁.1 ((gl1MulEquivUnits F).symm x))⁻¹ : ℂ) *
          (χ₂.1 ((gl1MulEquivUnits F).symm x) : ℂ) *
          evOne χ₁ χ₂ f := by
  obtain ⟨_, K, hR⟩ := f.2
  have hcont : Continuous (fun y : F ↦ gl2Lower y) := by
    refine Units.continuous_iff.mpr ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ ?_,
      continuous_pi fun i ↦ continuous_pi fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
    · fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_neg
  have h0 : gl2Lower (0 : F) ∈ K := by
    have : gl2Lower (0 : F) = 1 :=
      Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [gl2Lower]
    rw [this]; exact K.one_mem
  obtain ⟨N₀, hN₀⟩ := exists_valBall_subset_of_mem_nhds_zero
    ((K.isOpen.preimage hcont).mem_nhds h0)
  refine ⟨max 1 N₀, fun x hx ↦ ?_⟩
  have hinv_mem : (x⁻¹ : F) ∈ valBall F N₀ := by
    have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
      exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
    have hgt : (Nat.card 𝓀[F] : ℚ≥0) ^ (max 1 N₀) < TauCeti.normalizedAbsoluteValue F (x : F) := by
      simpa using lt_of_not_ge (mt mem_valBall_iff_normalizedAbsoluteValue_le.mpr hx)
    rw [mem_valBall_iff_normalizedAbsoluteValue_le, map_inv₀]
    exact (inv_strictAnti₀ (zpow_pos (zero_lt_one.trans hq) _) hgt).le.trans
      (by rw [← _root_.zpow_neg]; exact zpow_le_zpow_right₀ hq.le (by omega))
  have hK : gl2Lower (x⁻¹ : F) ∈ K := hN₀ hinv_mem
  change TensorProduct.lid ℂ ℂ (f.1 (gl2Weyl * gl2Unipotent (x : F))) = _
  rw [gl2Weyl_mul_unipotent_eq_parabolic_mul_lower x]
  have hL := principalSeriesGL2_parabolic_left χ₁ χ₂ f
    (⟨gl2Diag (-x⁻¹) x, gl2Diag_mem_twoBlockParabolic (-x⁻¹) x⟩ *
      ⟨gl2Unipotent (-(x : F)), gl2Unipotent_mem_twoBlockParabolic (-(x : F))⟩)
    (gl2Lower ((x⁻¹ : Fˣ) : F))
  rw [Subgroup.coe_mul] at hL
  rw [hL, Units.val_inv_eq_inv_val,
    show f.1 (gl2Lower (x⁻¹ : F)) = f.1 1 from by simpa using hR _ hK 1,
    borelIndChar_neg_inv_diag]; rfl

/-- `bruhatRestrict f` is locally constant on $F$. -/
lemma bruhatRestrict_isLocallyConstant {χ₁ χ₂ : SmoothGL1Char F}
    (f : principalSeriesGL2Carrier (F := F) χ₁ χ₂) :
    IsLocallyConstant (bruhatRestrict f) := by
  obtain ⟨_, K, hR⟩ := f.2
  have hcont : Continuous (fun y : F ↦ gl2Unipotent y) := by
    refine Units.continuous_iff.mpr ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ ?_,
      continuous_pi fun i ↦ continuous_pi fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
    · fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_neg
  obtain ⟨m, hm⟩ := exists_valBall_subset_of_mem_nhds_zero
    ((K.isOpen.preimage hcont).mem_nhds (by simp))
  rw [IsLocallyConstant.iff_eventually_eq]; intro x
  have hmem : (fun y : F ↦ y - x) ⁻¹' valBall F m ∈ 𝓝 x :=
    ((isOpen_valBall m).preimage (continuous_id.sub continuous_const)).mem_nhds (by simp)
  filter_upwards [hmem] with y hy
  have hK : gl2Unipotent (y - x) ∈ K := hm hy
  change ccLid (f.1 (gl2Weyl * gl2Unipotent y)) = ccLid (f.1 (gl2Weyl * gl2Unipotent x))
  rw [show gl2Weyl * gl2Unipotent y = (gl2Weyl * gl2Unipotent x) * gl2Unipotent (y - x) by
    rw [mul_assoc, ← gl2Unipotent_add, add_sub_cancel], hR _ hK]

/-- A section vanishing at $1$ restricts to a Schwartz function on the open Bruhat cell. -/
lemma bruhatRestrict_mem_localSchwartz_of_evOne_eq_zero {χ₁ χ₂ : SmoothGL1Char F}
    {f : principalSeriesGL2Carrier (F :=
      F) χ₁ χ₂} (hf : evOne χ₁ χ₂ f = 0) : bruhatRestrict f ∈ schwartzSpace F := by
  rw [mem_schwartzSpace_iff]; refine ⟨bruhatRestrict_isLocallyConstant f, ?_⟩
  obtain ⟨N, hN⟩ := bruhatRestrict_asymptotic f
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_valBall (-N)) fun x hx ↦ ?_
  by_contra hnot
  have hval := hN (Units.mk0 x fun h0 ↦ hnot (h0 ▸ zero_mem_valBall (-N))) hnot
  rw [hf, mul_zero] at hval; exact hx hval

/-- A section vanishing at $1$ is uniquely determined by its restriction to the open Bruhat cell. -/
lemma bruhatRestrict_eq_zero_iff_of_evOne_eq_zero {χ₁ χ₂ : SmoothGL1Char F}
    {f : principalSeriesGL2Carrier (F :=
      F) χ₁ χ₂} (hf : evOne χ₁ χ₂ f = 0) : bruhatRestrict f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ Subtype.ext <| funext fun g ↦ ?_, fun h0 ↦ by rw [h0]; rfl⟩
  change f.1 g = 0; apply ccLid.injective; rw [map_zero]
  rcases gl2_bruhat_decomp g with hp | ⟨p, hp, x, rfl⟩
  · have hL := principalSeriesGL2_parabolic_left χ₁ χ₂ f ⟨g,
    hp⟩ (1 : GL (Fin 2) F); rw [mul_one] at hL
    rw [hL, show ccLid (f.1 1) = 0 from hf, mul_zero]
  · rw [mul_assoc, principalSeriesGL2_parabolic_left χ₁ χ₂ f ⟨p, hp⟩ _,
      show ccLid (f.1 (gl2Weyl * gl2Unipotent x)) = 0 from congrFun h0 x, mul_zero]

private noncomputable def bruhatExtendFun (χ₁ χ₂ : SmoothGL1Char F) (φ : F → ℂ)
    (g : GL (Fin 2) F) : ℂ ⊗[ℂ] ℂ := by
  classical
  exact if hc : g.val 1 0 = 0 then 0
  else
    let a : Fˣ := Units.mk0 (-g.val.det / g.val 1 0)
      (div_ne_zero (neg_ne_zero.mpr g.det.ne_zero) hc)
    let d : Fˣ := Units.mk0 (g.val 1 0) hc
    ((borelDiagChar χ₁ χ₂ (a, d) : ℂ) * φ (g.val 1 1 / g.val 1 0)) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))

private lemma bruhatExtendFun_of_eq_zero (χ₁ χ₂ : SmoothGL1Char F) (φ : F → ℂ)
    {g : GL (Fin 2) F} (hc : g.val 1 0 = 0) : bruhatExtendFun χ₁ χ₂ φ g = 0 := by
  classical simp [bruhatExtendFun, hc]

private lemma bruhatExtendFun_of_ne_zero (χ₁ χ₂ : SmoothGL1Char F) (φ : F → ℂ)
    {g : GL (Fin 2) F} (hc : g.val 1 0 ≠ 0) :
    bruhatExtendFun χ₁ χ₂ φ g =
      ((borelDiagChar χ₁ χ₂
          (Units.mk0 (-g.val.det / g.val 1 0) (div_ne_zero (neg_ne_zero.mpr g.det.ne_zero) hc),
           Units.mk0 (g.val 1 0) hc) : ℂ) * φ (g.val 1 1 / g.val 1 0)) •
        ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
  classical simp [bruhatExtendFun, hc]

private theorem bruhatExtendFun_mem_carrier (χ₁ χ₂ : SmoothGL1Char F) (φ : schwartzSpace F) :
    bruhatExtendFun χ₁ χ₂ φ.1 ∈ principalSeriesGL2Carrier (F := F) χ₁ χ₂ := by
  refine mem_psCarrier_of_isLocallyConstant (fun p g ↦ ?_) ?_
  · have hp10 : p.1.val 1 0 = 0 :=
      (mem_twoBlockParabolic_iff_of_field.mp p.2) 1 0 le_rfl (by decide)
    have hpdet : p.1.val 0 0 * p.1.val 1 1 ≠ 0 := by
      simpa [Matrix.det_fin_two, hp10] using p.1.det.ne_zero
    have hp11 : p.1.val 1 1 ≠ 0 := right_ne_zero_of_mul hpdet
    have hpg10 : (p.1 * g).val 1 0 = p.1.val 1 1 * g.val 1 0 := by
      change (p.1.val * g.val) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, hp10]
    have hpg11 : (p.1 * g).val 1 1 = p.1.val 1 1 * g.val 1 1 := by
      change (p.1.val * g.val) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, hp10]
    by_cases hc : g.val 1 0 = 0
    · rw [bruhatExtendFun_of_eq_zero _ _ _ hc,
        bruhatExtendFun_of_eq_zero _ _ _ (by rw [hpg10, hc, mul_zero]), map_zero, smul_zero]
    · have hpg_ne : (p.1 * g).val 1 0 ≠ 0 := by rw [hpg10]; exact mul_ne_zero hp11 hc
      rw [bruhatExtendFun_of_ne_zero _ _ _ hc, bruhatExtendFun_of_ne_zero _ _ _ hpg_ne,
        extTensor_apply_tmul, borelIndChar_eq_diag χ₁ χ₂ p,
        show (p.1 * g).val 1 1 / (p.1 * g).val 1 0 = g.val 1 1 / g.val 1 0 by
          rw [hpg10, hpg11]; exact mul_div_mul_left _ _ hp11]
      congr 1; rw [← mul_assoc, ← Units.val_mul,
        ← map_mul]; congr 2; congr 1; apply Prod.ext <;> apply Units.ext
      · change -((p.1.val * g.val).det) / (p.1 * g).val 1 0 = p.1.val 0 0 * (-g.val.det / g.val 1 0)
        rw [Matrix.det_mul, hpg10, show p.1.val.det = p.1.val 0 0 * p.1.val 1 1 by
          simp [Matrix.det_fin_two, hp10]]
        field_simp [hp11, hc]
      · exact hpg10
  · rw [IsLocallyConstant.iff_eventually_eq]; intro g
    have hent : ∀ i j : Fin 2, Continuous (fun h : GL (Fin 2) F ↦ h.val i j) := fun i j ↦
      (continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val (M :=
        Matrix (Fin 2) (Fin 2) F)))
    by_cases hc : g.val 1 0 = 0
    · have hd : g.val 1 1 ≠ 0 := fun h0 ↦ g.det.ne_zero (by simp [Matrix.det_fin_two, hc, h0])
      obtain ⟨M, hsupp⟩ := schwartz_exists_support_bound φ.2
      let k : ℤ := (normalizedValuation F (Units.mk0 (g.val 1 1) hd)).toAdd
      have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
        exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
      have hgd : TauCeti.normalizedAbsoluteValue F (g.val 1 1) = (Nat.card 𝓀[F] : ℚ≥0) ^ (-k) :=
        normalizedAbsoluteValue_coe (Units.mk0 (g.val 1 1) hd)
      have hV : IsOpen {h : GL (Fin 2) F | h.val 1 1 - g.val 1 1 ∈ valBall F (k + 1) ∧
          h.val 1 0 ∈ valBall F (k + M + 1)} :=
        ((isOpen_valBall (k + 1)).preimage ((hent 1 1).sub continuous_const)).inter
          ((isOpen_valBall (k + M + 1)).preimage (hent 1 0))
      filter_upwards [hV.mem_nhds ⟨by simp, by simp [hc]⟩] with h hh
      rw [bruhatExtendFun_of_eq_zero _ _ _ hc]
      by_cases hhc : h.val 1 0 = 0
      · exact bruhatExtendFun_of_eq_zero _ _ _ hhc
      · rw [bruhatExtendFun_of_ne_zero _ _ _ hhc]
        have hx_out : h.val 1 1 / h.val 1 0 ∉ valBall F (-M) := fun hxM ↦ by
          have h11 : h.val 1 1 ∈ valBall F (k + 1) := by
            have := mul_mem_valBall hh.2 hxM
            rw [mul_div_cancel₀ _ hhc] at this; exact valBall_antitone (by omega) this
          have hg11 : g.val 1 1 ∈ valBall F (k + 1) :=
            (show g.val 1 1 = h.val 1 1 - (h.val 1 1 - g.val 1 1) by ring) ▸
              sub_mem_valBall h11 hh.1
          have hle := mem_valBall_iff_normalizedAbsoluteValue_le.mp hg11
          rw [hgd] at hle; exact not_lt_of_ge hle (zpow_lt_zpow_right₀ hq (by omega))
        rw [hsupp _ hx_out, mul_zero, zero_smul]
    · have hopenO : IsOpen {h : GL (Fin 2) F | h.val 1 0 ≠ 0} := isOpen_ne.preimage (hent 1 0)
      have hcont_x : ContinuousAt (fun h : GL (Fin 2) F ↦ h.val 1 1 / h.val 1 0) g :=
        (hent 1 1).continuousAt.div (hent 1 0).continuousAt hc
      have hφ_ev : ∀ᶠ h in 𝓝 g, φ.1 (h.val 1 1 / h.val 1 0) = φ.1 (g.val 1 1 / g.val 1 0) :=
        hcont_x.eventually ((mem_schwartzSpace_iff.mp φ.2).1.eventually_eq _)
      have hopen_diag : IsOpen ((borelDiagChar (F := F) χ₁ χ₂).ker : Set (Fˣ × Fˣ)) := by
        have hgl1 : Continuous (fun x : Fˣ ↦ (gl1MulEquivUnits F).symm x) :=
          Units.continuous_iff.mpr
            ⟨continuous_pi fun _ ↦ continuous_pi fun _ ↦ Units.continuous_val,
            continuous_pi fun _ ↦ continuous_pi fun _ ↦ Units.continuous_val.comp continuous_inv⟩
        let U : OpenSubgroup (GL (Fin 1) F × GL (Fin 1) F) :=
          ⟨(twoBlockModularSqrtUnit F 1 1).ker,
            isOpen_ker_twoBlockModularSqrtUnit F 1 1⟩ ⊓
          ((⟨χ₁.1.ker, χ₁.2⟩ : OpenSubgroup (GL (Fin 1) F)).prod ⟨χ₂.1.ker, χ₂.2⟩)
        refine (borelDiagChar χ₁ χ₂).ker.isOpen_of_openSubgroup
          (U := U.comap ((gl1MulEquivUnits F).symm.toMonoidHom.prodMap
            (gl1MulEquivUnits F).symm.toMonoidHom) (hgl1.prodMap hgl1)) fun p hp ↦ ?_
        simp only [borelDiagChar, borelIndChar, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk,
          twoBlockLeviProj_gl2Diag]
        have h1 : twoBlockModularSqrtUnit F 1 1
            ((gl1MulEquivUnits F).symm p.1, (gl1MulEquivUnits F).symm p.2) = 1 :=
          hp.1
        have h2 : χ₁.1 ((gl1MulEquivUnits F).symm p.1) = 1 := hp.2.1
        have h3 : χ₂.1 ((gl1MulEquivUnits F).symm p.2) = 1 := hp.2.2
        rw [h1, h2, h3, mul_one, mul_one]
      have hpair_cont : ContinuousAt (fun h : GL (Fin 2) F ↦
          ((-h.val.det / h.val 1 0) / (-g.val.det / g.val 1 0), h.val 1 0 / g.val 1 0)) g :=
        (((continuous_gl2Det F).neg.continuousAt.div (hent 1 0).continuousAt hc).div
          continuousAt_const (div_ne_zero (neg_ne_zero.mpr g.det.ne_zero) hc)).prodMk
          ((hent 1 0).continuousAt.div continuousAt_const hc)
      have hnhds_ker : (borelDiagChar χ₁ χ₂).ker.carrier ∈ 𝓝 ((1 : Fˣ), (1 : Fˣ)) :=
        hopen_diag.mem_nhds (Subgroup.one_mem _)
      rw [(Units.isEmbedding_val₀.prodMap Units.isEmbedding_val₀).nhds_eq_comap,
        Filter.mem_comap] at hnhds_ker
      obtain ⟨W, hW, hWsub⟩ := hnhds_ker
      have hpair_ev : ∀ᶠ h in 𝓝 g,
          ((-h.val.det / h.val 1 0) / (-g.val.det / g.val 1 0), h.val 1 0 / g.val 1 0) ∈ W :=
        hpair_cont.preimage_mem_nhds (by
          have h1 : (-g.val.det / g.val 1 0) / (-g.val.det / g.val 1 0) = 1 :=
            div_self (div_ne_zero (neg_ne_zero.mpr g.det.ne_zero) hc)
          have h2 : g.val 1 0 / g.val 1 0 = 1 := div_self hc
          rwa [h1, h2])
      filter_upwards [hopenO.mem_nhds hc, hφ_ev, hpair_ev] with h hh hφh hpair
      rw [bruhatExtendFun_of_ne_zero _ _ _ hh, bruhatExtendFun_of_ne_zero _ _ _ hc]
      let ah : Fˣ := Units.mk0 (-h.val.det / h.val 1 0)
        (div_ne_zero (neg_ne_zero.mpr h.det.ne_zero) hh)
      let ag : Fˣ := Units.mk0 (-g.val.det / g.val 1 0)
        (div_ne_zero (neg_ne_zero.mpr g.det.ne_zero) hc)
      let dh : Fˣ := Units.mk0 (h.val 1 0) hh
      let dg : Fˣ := Units.mk0 (g.val 1 0) hc
      have hker_rel : (ah * ag⁻¹, dh * dg⁻¹) ∈ (borelDiagChar χ₁ χ₂).ker :=
        hWsub (by simpa [ah, ag, dh, dg, div_eq_mul_inv] using hpair)
      have hch : borelDiagChar χ₁ χ₂ (ah, dh) = borelDiagChar χ₁ χ₂ (ag, dg) := by
        have h1 : borelDiagChar χ₁ χ₂ ((ah, dh) * (ag, dg)⁻¹) = 1 := hker_rel
        rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1
      rw [hch, hφh]

/-- Extension by zero of a Schwartz function on the open Bruhat cell to `principalSeriesGL2`. -/
noncomputable def bruhatExtend (χ₁ χ₂ : SmoothGL1Char F)
    (φ : schwartzSpace F) : principalSeriesGL2Carrier (F := F) χ₁ χ₂ :=
  ⟨bruhatExtendFun χ₁ χ₂ φ.1, bruhatExtendFun_mem_carrier χ₁ χ₂ φ⟩

@[simp] lemma evOne_bruhatExtend (χ₁ χ₂ : SmoothGL1Char F) (φ : schwartzSpace F) :
    evOne χ₁ χ₂ (bruhatExtend χ₁ χ₂ φ) = 0 := by
  change TensorProduct.lid ℂ ℂ (bruhatExtendFun χ₁ χ₂ φ.1 1) = 0
  rw [bruhatExtendFun_of_eq_zero _ _ _ (by simp), map_zero]

@[simp] lemma bruhatRestrict_bruhatExtend (χ₁ χ₂ : SmoothGL1Char F) (φ : schwartzSpace F) :
    bruhatRestrict (bruhatExtend χ₁ χ₂ φ) = φ.1 := by
  funext x
  change TensorProduct.lid ℂ ℂ (bruhatExtendFun χ₁ χ₂ φ.1 (gl2Weyl * gl2Unipotent x)) = φ.1 x
  have h10 : (gl2Weyl * gl2Unipotent x).val 1 0 = 1 := by
    change ((gl2Weyl (R := F)).val * (gl2Unipotent x).val) 1 0 = 1
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (gl2Weyl * gl2Unipotent x).val 1 1 = x := by
    change ((gl2Weyl (R := F)).val * (gl2Unipotent x).val) 1 1 = x
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : (gl2Weyl * gl2Unipotent x).val.det = -1 :=
    congrArg Units.val (show (gl2Weyl * gl2Unipotent x).det = -1 by simp)
  have hne : (gl2Weyl * gl2Unipotent x).val 1 0 ≠ 0 := by rw [h10]; exact one_ne_zero
  rw [bruhatExtendFun_of_ne_zero _ _ _ hne]
  have ha : Units.mk0 (-(gl2Weyl * gl2Unipotent x).val.det / (gl2Weyl * gl2Unipotent x).val 1 0)
      (div_ne_zero (neg_ne_zero.mpr (gl2Weyl * gl2Unipotent x).det.ne_zero) hne) = 1 :=
    Units.ext (by change -(gl2Weyl * gl2Unipotent x).val.det /
      (gl2Weyl * gl2Unipotent x).val 1 0 = 1; rw [hdet, h10]; simp)
  have hd : Units.mk0 ((gl2Weyl * gl2Unipotent x).val 1 0) hne = 1 := Units.ext h10
  rw [ha, hd, h11, h10, div_one]
  change ccLid (((borelDiagChar χ₁ χ₂ 1 : ℂ) * φ.1 x) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) = φ.1 x
  rw [map_one, Units.val_one, one_mul, map_smul, ccLid_tmul, mul_one, smul_eq_mul, mul_one]

/-- `bruhatExtend` inverts `bruhatRestrict` on $\ker(\mathrm{ev}_1)$. -/
lemma bruhatExtend_bruhatRestrict {χ₁ χ₂ : SmoothGL1Char F} {f : principalSeriesGL2Carrier (F :=
    F) χ₁ χ₂}
    (hf : evOne χ₁ χ₂ f = 0) :
    bruhatExtend χ₁ χ₂ ⟨bruhatRestrict f, bruhatRestrict_mem_localSchwartz_of_evOne_eq_zero hf⟩ =
      f := by
  have hdiff : evOne χ₁ χ₂ (bruhatExtend χ₁ χ₂
      ⟨bruhatRestrict f, bruhatRestrict_mem_localSchwartz_of_evOne_eq_zero hf⟩ - f) = 0 := by
    rw [map_sub, evOne_bruhatExtend, hf, sub_self]
  have hres : bruhatRestrict (bruhatExtend χ₁ χ₂
      ⟨bruhatRestrict f, bruhatRestrict_mem_localSchwartz_of_evOne_eq_zero hf⟩ - f) = 0 := by
    rw [sub_eq_add_neg, bruhatRestrict_add, show -f = (-1 : ℂ) • f by simp,
      bruhatRestrict_smul, bruhatRestrict_bruhatExtend]
    funext x; simp
  exact sub_eq_zero.mp ((bruhatRestrict_eq_zero_iff_of_evOne_eq_zero hdiff).mp hres)

/-- Evaluation at $1$ is surjective on `principalSeriesGL2`. -/
lemma evOne_surjective (χ₁ χ₂ : SmoothGL1Char F) :
    Function.Surjective (evOne (F := F) χ₁ χ₂) := by
  let φ : schwartzSpace F := ⟨(valBall F 0).indicator (fun _ ↦ (1 : ℂ)),
    schwartz_indicator_isCompact_isOpen (isCompact_valBall 0) (isOpen_valBall 0) 1⟩
  let f₀ : principalSeriesGL2Carrier (F := F) χ₁ χ₂ :=
    principalSeriesGL2 F χ₁ χ₂ gl2Weyl (bruhatExtend χ₁ χ₂ φ)
  have hf₀ : evOne χ₁ χ₂ f₀ = 1 := by
    have h1 : evOne χ₁ χ₂ f₀ = bruhatRestrict (bruhatExtend χ₁ χ₂ φ) 0 := by
      simp [evOne, bruhatRestrict, f₀]
    rw [h1, bruhatRestrict_bruhatExtend]; simp [φ]
  exact fun z ↦ ⟨z • f₀, by simp [hf₀]⟩

end OpenCell


end ZelevinskyLanglands
