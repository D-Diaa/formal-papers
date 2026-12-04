module

public import PaperLib.Analysis.Spectral.CanonicalSystem.MoebiusSphere
public import PaperLib.Analysis.Spectral.CanonicalSystem.SymplecticProjection
public import PaperLib.Analysis.Spectral.CanonicalSystem.TransferMatrix

import PaperLib.Probability.FreeConvolution.NevanlinnaMeasure
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Pick.Nevanlinna
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Generalized Herglotz Functions, Dichotomy, and Singular-Interval Peeling

This module develops generalized (Riemann-sphere-valued) Herglotz functions
$F : \mathbb{H} \to \widehat{\mathbb{C}}$ and their boundary/asymptotic theory for
two-dimensional canonical systems:

1. **Generalized and strict Herglotz classes**:
   `CanonicalSystem.IsHerglotz` (holomorphic maps $\mathbb{H} \to \widehat{\mathbb{C}}$ taking
   values in the closed upper half-sphere $\overline{\mathbb{C}^+}$) and
   `CanonicalSystem.IsStrictHerglotz` (non-constant-extended-real Herglotz maps), together with
   the open-mapping / maximum-modulus dichotomy
   `CanonicalSystem.IsHerglotz.forall_mem_openUpperHalfSphere_or_eq_const`.
2. **Group and transfer-matrix actions**:
   Invariance of `CanonicalSystem.IsHerglotz` and `CanonicalSystem.IsStrictHerglotz` under
   $\mathrm{SL}(2, \mathbb{R})$ Möbius transformations and backward Weyl-disk actions
   $F \mapsto T(\tau)^{-1} \cdot F(\tau)$ of normalized transfer matrices.
3. **Imaginary-axis Nevanlinna asymptotics and singular-interval peeling**:
   Slope extraction along `CanonicalSystem.imagAxis`, the reciprocal imaginary-axis dichotomy
   `CanonicalSystem.IsHerglotz.tendsto_mul_norm_atTop_or_exists_tendsto_neg_I_mul_imagAxis`,
   singular linear-term peeling
   `CanonicalSystem.IsHerglotz.isHerglotz_linearSingularFactor_act_of_tendsto` and
   `CanonicalSystem.existsUnique_herglotz_peel_e1` (following C. Remling, *Spectral Theory of
   Canonical Systems*, de Gruyter, 2018), and uniform imaginary-axis contraction under inverse
   linear singular factors
   `CanonicalSystem.IsHerglotz.tendsto_linearSingularFactor_neg_act_imagAxis` under standard Lean
   axioms.

## Main declarations

* `CanonicalSystem.IsHerglotz`, `CanonicalSystem.IsStrictHerglotz`
* `CanonicalSystem.IsHerglotz.forall_mem_openUpperHalfSphere_or_eq_const`,
  `CanonicalSystem.isStrictHerglotz_iff_forall_mem_openUpperHalfSphere`
* `CanonicalSystem.IsHerglotz.moebiusAct_transferMatrix_inv`,
  `CanonicalSystem.IsHerglotz.moebiusAct_liftRealMatrix`,
  `CanonicalSystem.isHerglotz_moebiusAct_liftRealMatrix_iff`,
  `CanonicalSystem.isStrictHerglotz_moebiusAct_liftRealMatrix_iff`
* `CanonicalSystem.imagAxis`, `CanonicalSystem.IsHerglotz.exists_tendsto_slope_imagAxis`,
  `CanonicalSystem.IsHerglotz.tendsto_mul_norm_atTop_or_exists_tendsto_neg_I_mul_imagAxis`
* `CanonicalSystem.IsHerglotz.isHerglotz_linearSingularFactor_act_of_tendsto`,
  `CanonicalSystem.existsUnique_herglotz_peel_e1`,
  `CanonicalSystem.IsHerglotz.tendsto_linearSingularFactor_neg_act_imagAxis`
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped Manifold OnePoint

namespace CanonicalSystem

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  rw [← Matrix.ext_iff]; simp only [Fin.forall_fin_two]; exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

/-! ### Generalized and strict Herglotz functions -/

/-- A generalized Herglotz function is a holomorphic map $F : \mathbb{H} \to \widehat{\mathbb{C}}$
whose values lie in the closed upper half-sphere $\overline{\mathbb{C}^+}$. -/
def IsHerglotz (F : UpperHalfPlane → OnePoint ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ τ : UpperHalfPlane, F τ ∈ closedUpperHalfSphere

theorem isHerglotz_def (F : UpperHalfPlane → OnePoint ℂ) :
    IsHerglotz F =
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ τ : UpperHalfPlane, F τ ∈ closedUpperHalfSphere) := by rfl

@[simp, grind =] theorem isHerglotz_iff {F : UpperHalfPlane → OnePoint ℂ} :
    IsHerglotz F ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ τ : UpperHalfPlane, F τ ∈ closedUpperHalfSphere := by rfl

/-- A strict Herglotz function is a generalized Herglotz function that is not identically equal
to an extended-real constant in $\mathbb{R} \cup \{\infty\}$. -/
def IsStrictHerglotz (F : UpperHalfPlane → OnePoint ℂ) : Prop :=
  IsHerglotz F ∧ ¬ ∃ x ∈ extendedReals, ∀ τ : UpperHalfPlane, F τ = x

theorem isStrictHerglotz_def (F : UpperHalfPlane → OnePoint ℂ) :
    IsStrictHerglotz F =
      (IsHerglotz F ∧ ¬ ∃ x ∈ extendedReals, ∀ τ : UpperHalfPlane, F τ = x) := by rfl

@[simp, grind =] theorem isStrictHerglotz_iff {F : UpperHalfPlane → OnePoint ℂ} :
    IsStrictHerglotz F ↔
      IsHerglotz F ∧ ¬ ∃ x ∈ extendedReals, ∀ τ : UpperHalfPlane, F τ = x := by rfl

/-- Every constant map into `closedUpperHalfSphere` is a generalized Herglotz function. -/
theorem isHerglotz_const {w : OnePoint ℂ} (hw : w ∈ closedUpperHalfSphere) :
    IsHerglotz (fun _ ↦ w) :=
  ⟨mdifferentiable_const, fun _ ↦ hw⟩

/-- Every constant map into `openUpperHalfSphere` is a strict Herglotz function. -/
theorem isStrictHerglotz_const {w : OnePoint ℂ} (hw : w ∈ openUpperHalfSphere) :
    IsStrictHerglotz (fun _ ↦ w) := by
  refine ⟨isHerglotz_const (openUpperHalfSphere_subset_closedUpperHalfSphere hw), ?_⟩
  rintro ⟨x, hx, hconst⟩
  exact disjoint_openUpperHalfSphere_extendedReals.ne_of_mem hw hx (hconst UpperHalfPlane.I)

/-- A constant map taking an extended-real value is not a strict Herglotz function. -/
theorem not_isStrictHerglotz_const_of_mem_extendedReals {x : OnePoint ℂ}
    (hx : x ∈ extendedReals) : ¬ IsStrictHerglotz (fun _ ↦ x) :=
  fun h ↦ h.2 ⟨x, hx, fun _ ↦ rfl⟩

/-- Any holomorphic function $f : \mathbb{C} \to \mathbb{C}$ on the open upper half-plane with
nonnegative imaginary part defines a generalized Herglotz function via coercion to
`OnePoint ℂ`. -/
theorem isHerglotz_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (f z).im) :
    IsHerglotz (fun τ : UpperHalfPlane ↦ ((f τ : ℂ) : OnePoint ℂ)) := by
  refine ⟨fun τ ↦ OnePoint.mdifferentiableAt_coe_comp_iff.mpr ?_,
    fun τ ↦ (coe_mem_closedUpperHalfSphere_iff (f τ)).mpr (him τ τ.2)⟩
  have hdiff : DifferentiableAt ℂ f (τ : ℂ) :=
    hf.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact hdiff.mdifferentiableAt.comp τ (UpperHalfPlane.mdifferentiable_coe τ)

/-! ### Open-mapping / maximum-modulus dichotomy -/

private def cayleyMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, -Complex.I], ![1, Complex.I]]

private lemma det_cayleyMat : cayleyMat.det = 2 * Complex.I := by
  rw [cayleyMat, Matrix.det_fin_two]; simp; ring

private lemma det_cayleyMat_ne_zero : cayleyMat.det ≠ 0 := by
  rw [det_cayleyMat]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero

private lemma moebiusAct_cayleyMat_ne_infty {w : OnePoint ℂ} (hw : w ∈ closedUpperHalfSphere) :
    moebiusAct cayleyMat w ≠ ∞ := by
  induction w using OnePoint.rec with
  | infty => simp [cayleyMat, projSphere_def]
  | coe z =>
    have hzI := TauCeti.add_I_ne_zero_of_im_nonneg ((coe_mem_closedUpperHalfSphere_iff z).mp hw)
    simp [cayleyMat, projSphere_def, hzI]

private lemma norm_affineChart_moebiusAct_cayleyMat_le_one {w : OnePoint ℂ}
    (hw : w ∈ closedUpperHalfSphere) :
    ‖OnePoint.affineChart (moebiusAct cayleyMat w)‖ ≤ 1 := by
  induction w using OnePoint.rec with
  | infty => simp [cayleyMat, projSphere_def]
  | coe z =>
    have hz : 0 ≤ z.im := (coe_mem_closedUpperHalfSphere_iff z).mp hw
    have hzI : z + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz
    have heq : OnePoint.affineChart (moebiusAct cayleyMat (z : OnePoint ℂ)) =
        (z - Complex.I) / (z + Complex.I) := by
      simp [cayleyMat, projSphere_def, hzI, sub_eq_add_neg]
    rw [heq]
    exact (TauCeti.norm_sub_I_div_add_I_le_one_iff hzI).mpr hz

private lemma affineChart_moebiusAct_cayleyMat_zero :
    OnePoint.affineChart (moebiusAct cayleyMat ((0 : ℂ) : OnePoint ℂ)) = -1 := by
  simp [cayleyMat, projSphere_def, Complex.I_ne_zero]

private lemma exists_sl2_real_moebiusAct_eq_zero {x : OnePoint ℂ} (hx : x ∈ extendedReals) :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.det = 1 ∧
      moebiusAct (liftRealMatrix S) x = ((0 : ℂ) : OnePoint ℂ) := by
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨symplecticJReal, symplecticJReal_det, ?_⟩
    rw [liftRealMatrix_symplecticJReal]; simp [projSphere_def]
  | coe z =>
    have hz : z = (z.re : ℂ) :=
      Complex.ext (by simp) (by simp [(coe_mem_extendedReals_iff z).mp hx])
    refine ⟨Matrix.of ![![1, -z.re], ![0, 1]], by simp [Matrix.det_fin_two], ?_⟩
    rw [hz]; simp [projSphere_def]

/-- **Herglotz dichotomy**: every generalized Herglotz function either maps all of $\mathbb{H}$
into the open upper half-sphere $\mathbb{C}^+$ or is identically equal to a constant in the
extended real line $\mathbb{R} \cup \{\infty\}$. -/
theorem IsHerglotz.forall_mem_openUpperHalfSphere_or_eq_const
    {F : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F) :
    (∀ τ : UpperHalfPlane, F τ ∈ openUpperHalfSphere) ∨
      ∃ x ∈ extendedReals, ∀ τ : UpperHalfPlane, F τ = x := by
  rw [or_iff_not_imp_left]
  intro hnot; push Not at hnot; obtain ⟨τ₀, hτ₀⟩ := hnot
  have hx₀ : F τ₀ ∈ extendedReals := by
    have hmem := hF.2 τ₀; rw [closedUpperHalfSphere_eq_union] at hmem; exact hmem.resolve_left hτ₀
  obtain ⟨S, hS, hS0⟩ := exists_sl2_real_moebiusAct_eq_zero hx₀
  have hSdet : (liftRealMatrix S).det ≠ 0 := by simp [hS]
  let G : UpperHalfPlane → OnePoint ℂ := fun τ ↦ moebiusAct (liftRealMatrix S) (F τ)
  have hG_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G :=
    mdifferentiable_moebiusAct (fun _ _ ↦ mdifferentiable_const) (fun _ ↦ hSdet) hF.1
  have hG_mem : ∀ τ : UpperHalfPlane, G τ ∈ closedUpperHalfSphere := fun τ ↦
    (moebiusAct_liftRealMatrix_mem_closedUpperHalfSphere_iff hS (F τ)).mpr (hF.2 τ)
  let H : UpperHalfPlane → OnePoint ℂ := fun τ ↦ moebiusAct cayleyMat (G τ)
  have hH_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H :=
    mdifferentiable_moebiusAct (fun _ _ ↦ mdifferentiable_const)
      (fun _ ↦ det_cayleyMat_ne_zero) hG_mdiff
  have hH_ne : ∀ τ : UpperHalfPlane, H τ ≠ ∞ := fun τ ↦ moebiusAct_cayleyMat_ne_infty (hG_mem τ)
  let φ : UpperHalfPlane → ℂ := OnePoint.affineChart ∘ H
  have hφ_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := fun τ ↦
    ((OnePoint.mdifferentiableAt_iff_of_ne_infty (hH_ne τ)).mp (hH_mdiff τ)).2
  have hφ_diffOn : DifferentiableOn ℂ (φ ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hφ_mdiff
  have hφ_τ₀ : φ τ₀ = -1 := by
    dsimp only [φ, Function.comp_apply, H, G]
    rw [hS0, affineChart_moebiusAct_cayleyMat_zero]
  have hmax : IsMaxOn (norm ∘ (φ ∘ UpperHalfPlane.ofComplex)) {z : ℂ | 0 < z.im} (τ₀ : ℂ) := by
    intro z hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
    rw [hφ_τ₀, norm_neg, norm_one]
    exact norm_affineChart_moebiusAct_cayleyMat_le_one (hG_mem (UpperHalfPlane.ofComplex z))
  have heqOn := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected UpperHalfPlane.isOpen_upperHalfPlaneSet
    hφ_diffOn τ₀.2 hmax
  refine ⟨F τ₀, hx₀, fun τ ↦ ?_⟩
  have hφ_eq : φ τ = φ τ₀ := by
    simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using heqOn τ.2
  have hH_eq : H τ = H τ₀ := by
    obtain ⟨w₁, hw₁⟩ := OnePoint.ne_infty_iff_exists.mp (hH_ne τ)
    obtain ⟨w₂, hw₂⟩ := OnePoint.ne_infty_iff_exists.mp (hH_ne τ₀)
    have hw : w₁ = w₂ := by simpa [φ, ← hw₁, ← hw₂] using hφ_eq
    rw [← hw₁, ← hw₂, hw]
  have hG_eq : G τ = G τ₀ := (moebiusAct_bijective det_cayleyMat_ne_zero).1 hH_eq
  exact (moebiusAct_bijective hSdet).1 hG_eq

/-- A map $F : \mathbb{H} \to \widehat{\mathbb{C}}$ is a strict Herglotz function if and only if
it is a generalized Herglotz function and maps every point of $\mathbb{H}$ into
`openUpperHalfSphere`. -/
theorem isStrictHerglotz_iff_forall_mem_openUpperHalfSphere
    {F : UpperHalfPlane → OnePoint ℂ} :
    IsStrictHerglotz F ↔ IsHerglotz F ∧ ∀ τ : UpperHalfPlane, F τ ∈ openUpperHalfSphere := by
  refine ⟨fun h ↦ ⟨h.1, h.1.forall_mem_openUpperHalfSphere_or_eq_const.resolve_right h.2⟩, ?_⟩
  rintro ⟨hF, hall⟩
  refine ⟨hF, ?_⟩
  rintro ⟨x, hx, hconst⟩
  exact disjoint_openUpperHalfSphere_extendedReals.ne_of_mem
    (hall UpperHalfPlane.I) hx (hconst UpperHalfPlane.I)

/-- A strict Herglotz function never takes the value $\infty$ on $\mathbb{H}$. -/
theorem IsStrictHerglotz.ne_infty {F : UpperHalfPlane → OnePoint ℂ}
    (hF : IsStrictHerglotz F) (τ : UpperHalfPlane) : F τ ≠ ∞ := by
  intro h
  exact infty_not_mem_openUpperHalfSphere
    (h ▸ (isStrictHerglotz_iff_forall_mem_openUpperHalfSphere.mp hF).2 τ)

/-- Any generalized Herglotz function not identically equal to $\infty$ avoids $\infty$ at every
point of $\mathbb{H}$. -/
theorem IsHerglotz.ne_infty_of_not_const_infty {F : UpperHalfPlane → OnePoint ℂ}
    (hF : IsHerglotz F) (hnot : ¬ ∀ τ : UpperHalfPlane, F τ = ∞) (τ : UpperHalfPlane) :
    F τ ≠ ∞ := by
  rcases hF.forall_mem_openUpperHalfSphere_or_eq_const with hall | ⟨x, _, hconst⟩
  · intro h; exact infty_not_mem_openUpperHalfSphere (h ▸ hall τ)
  · intro h
    apply hnot
    intro τ'
    rw [hconst τ', ← hconst τ, h]

/-- If a generalized Herglotz function avoids $\infty$ everywhere, its affine-chart coordinate is
holomorphic on the open upper half-plane. -/
theorem IsHerglotz.differentiableOn_affineChart {F : UpperHalfPlane → OnePoint ℂ}
    (hF : IsHerglotz F) (hfin : ∀ τ : UpperHalfPlane, F τ ≠ ∞) :
    DifferentiableOn ℂ (fun z : ℂ ↦ OnePoint.affineChart (F (UpperHalfPlane.ofComplex z)))
      UpperHalfPlane.upperHalfPlaneSet := by
  have hmdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart ∘ F) := fun τ ↦
    ((OnePoint.mdifferentiableAt_iff_of_ne_infty (hfin τ)).mp (hF.1 τ)).2
  exact UpperHalfPlane.mdifferentiable_iff.mp hmdiff

/-- If a generalized Herglotz function avoids $\infty$ everywhere, its affine-chart coordinate has
nonnegative imaginary part on $\mathbb{H}$. -/
theorem IsHerglotz.im_affineChart_nonneg {F : UpperHalfPlane → OnePoint ℂ}
    (hF : IsHerglotz F) (hfin : ∀ τ : UpperHalfPlane, F τ ≠ ∞) (τ : UpperHalfPlane) :
    0 ≤ (OnePoint.affineChart (F τ)).im := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (hfin τ)
  have hmem : (z : OnePoint ℂ) ∈ closedUpperHalfSphere := hz ▸ hF.2 τ
  simpa [← hz] using (coe_mem_closedUpperHalfSphere_iff z).mp hmem

/-- The affine-chart coordinate of a strict Herglotz function has strictly positive imaginary part
at every point of $\mathbb{H}$. -/
theorem IsStrictHerglotz.im_affineChart_pos {F : UpperHalfPlane → OnePoint ℂ}
    (hF : IsStrictHerglotz F) (τ : UpperHalfPlane) :
    0 < (OnePoint.affineChart (F τ)).im := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (hF.ne_infty τ)
  have hmem : (z : OnePoint ℂ) ∈ openUpperHalfSphere :=
    hz ▸ (isStrictHerglotz_iff_forall_mem_openUpperHalfSphere.mp hF).2 τ
  simpa [← hz] using (coe_mem_openUpperHalfSphere_iff z).mp hmem

/-! ### Group and transfer-matrix actions on Herglotz functions -/

/-- Backward Möbius action $\tau \mapsto T(\tau)^{-1} \cdot F(\tau)$ of a normalized transfer
matrix preserves `IsHerglotz`. -/
theorem IsHerglotz.moebiusAct_transferMatrix_inv {T : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsTransferMatrixFun T) {F : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F) :
    IsHerglotz (fun τ : UpperHalfPlane ↦ moebiusAct (T τ)⁻¹ (F τ)) := by
  obtain ⟨hTent, _, hTpos⟩ := (isTransferMatrixFun_iff T).mp hT
  obtain ⟨_, hTdet, _⟩ := (isEntireRealSL2_iff T).mp hTent
  obtain ⟨hTinv_diff, hTinv_det, _⟩ := (isEntireRealSL2_iff _).mp hTent.inv
  refine ⟨mdifferentiable_moebiusAct ?_ (fun τ ↦ by simp [hTinv_det τ]) hF.1, fun τ ↦ ?_⟩
  · intro i j τ
    exact (hTinv_diff i j τ).mdifferentiableAt.comp τ (UpperHalfPlane.mdifferentiable_coe τ)
  · exact (posSemidef_jFormMatrix_iff_closedUpperHalfSphere (hTdet τ)).mp
      (hTpos τ τ.2) (F τ) (hF.2 τ)

/-- Post-composition with an $\mathrm{SL}(2, \mathbb{R})$ Möbius transformation preserves
`IsHerglotz`. -/
theorem IsHerglotz.moebiusAct_liftRealMatrix {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det = 1)
    {F : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F) :
    IsHerglotz (fun τ : UpperHalfPlane ↦ moebiusAct (liftRealMatrix S) (F τ)) :=
  ⟨mdifferentiable_moebiusAct (fun _ _ ↦ mdifferentiable_const) (fun _ ↦ by simp [hS]) hF.1,
    fun τ ↦ (moebiusAct_liftRealMatrix_mem_closedUpperHalfSphere_iff hS (F τ)).mpr (hF.2 τ)⟩

/-- Post-composition with an $\mathrm{SL}(2, \mathbb{R})$ Möbius transformation preserves
`IsHerglotz` in both directions. -/
theorem isHerglotz_moebiusAct_liftRealMatrix_iff {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.det = 1) {F : UpperHalfPlane → OnePoint ℂ} :
    IsHerglotz (fun τ : UpperHalfPlane ↦ moebiusAct (liftRealMatrix S) (F τ)) ↔ IsHerglotz F := by
  refine ⟨fun hSF ↦ ?_, fun hF ↦ hF.moebiusAct_liftRealMatrix hS⟩
  have hSinv : S⁻¹.det = 1 := by simp [hS]
  have hdet : (liftRealMatrix S).det ≠ 0 := by simp [hS]
  simpa [← liftRealMatrix_inv, moebiusAct_inv_moebiusAct hdet] using
    hSF.moebiusAct_liftRealMatrix hSinv

/-- Post-composition with an $\mathrm{SL}(2, \mathbb{R})$ Möbius transformation preserves
`IsStrictHerglotz` in both directions. -/
theorem isStrictHerglotz_moebiusAct_liftRealMatrix_iff {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.det = 1) {F : UpperHalfPlane → OnePoint ℂ} :
    IsStrictHerglotz (fun τ : UpperHalfPlane ↦ moebiusAct (liftRealMatrix S) (F τ)) ↔
      IsStrictHerglotz F := by
  simp only [isStrictHerglotz_iff_forall_mem_openUpperHalfSphere,
    isHerglotz_moebiusAct_liftRealMatrix_iff hS,
    moebiusAct_liftRealMatrix_mem_openUpperHalfSphere_iff hS]

/-! ### Imaginary-axis ray, Nevanlinna asymptotics, and singular peeling -/

/-- Embedding of the positive imaginary-axis ray $y \mapsto i y$ into `UpperHalfPlane` via
`UpperHalfPlane.ofComplex`. -/
noncomputable def imagAxis (y : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I)

theorem imagAxis_def (y : ℝ) :
    imagAxis y = UpperHalfPlane.ofComplex ((y : ℂ) * Complex.I) := by rfl

@[simp, grind =] theorem coe_imagAxis_of_pos {y : ℝ} (hy : 0 < y) :
    (imagAxis y : ℂ) = (y : ℂ) * Complex.I := by
  have him : 0 < ((y : ℂ) * Complex.I).im := by simp [hy]
  rw [imagAxis_def, UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_mk]

/-- **Nevanlinna imaginary-axis slope extraction**: every generalized Herglotz function $F$ not
identically equal to $\infty$ admits a nonnegative linear growth coefficient $b \ge 0$ such that
$-i F(i y) / y \to b$ as $y \to +\infty$ and $F(\tau) - b \tau$ remains a generalized Herglotz
function. -/
theorem IsHerglotz.exists_tendsto_slope_imagAxis {F : UpperHalfPlane → OnePoint ℂ}
    (hF : IsHerglotz F) (hnot : ¬ ∀ τ : UpperHalfPlane, F τ = ∞) :
    ∃ b : ℝ, 0 ≤ b ∧
      Tendsto (fun y : ℝ ↦ -Complex.I * OnePoint.affineChart (F (imagAxis y)) / (y : ℂ))
        atTop (𝓝 (b : ℂ)) ∧
      IsHerglotz (fun τ : UpperHalfPlane ↦
        ((OnePoint.affineChart (F τ) - (b : ℂ) * (τ : ℂ) : ℂ) : OnePoint ℂ)) := by
  have hfin : ∀ τ : UpperHalfPlane, F τ ≠ ∞ := hF.ne_infty_of_not_const_infty hnot
  let f : ℂ → ℂ := fun z ↦ OnePoint.affineChart (F (UpperHalfPlane.ofComplex z))
  have hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet :=
    hF.differentiableOn_affineChart hfin
  have him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (f z).im := fun z _ ↦
    hF.im_affineChart_nonneg hfin (UpperHalfPlane.ofComplex z)
  obtain ⟨a, b, ρ, hb, hρ, _, hslope, hrep⟩ := ProbabilityTheory.exists_nevanlinna_of_pick hf him
  have := hρ
  refine ⟨b, hb, ?_, ?_⟩
  · refine hslope.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
    have hIy : ((y : ℂ) * Complex.I)⁻¹ = -Complex.I / (y : ℂ) := by
      rw [mul_inv, Complex.inv_I, div_eq_mul_inv, mul_comm]
    dsimp only [f]; rw [← imagAxis_def, div_eq_mul_inv, hIy]; ring
  · have hg_diff : DifferentiableOn ℂ (fun z ↦ f z - (b : ℂ) * z)
        UpperHalfPlane.upperHalfPlaneSet :=
      hf.sub ((differentiable_const (b : ℂ)).mul differentiable_id).differentiableOn
    have hg_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (f z - (b : ℂ) * z).im := by
      intro z hz
      have hsub : f z - (b : ℂ) * z = (a : ℂ) + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ := by
        linear_combination hrep z hz
      rw [hsub, Complex.add_im, Complex.ofReal_im, zero_add]
      have hint_im : (∫ s, TauCeti.nevanlinnaKernel z s ∂ρ).im =
          ∫ s, (TauCeti.nevanlinnaKernel z s).im ∂ρ :=
        (ContinuousLinearMap.integral_comp_comm Complex.imCLM
          (TauCeti.integrable_nevanlinnaKernel hz ρ)).symm
      rw [hint_im]
      refine integral_nonneg fun s ↦ ?_
      rw [TauCeti.nevanlinnaKernel_im]
      have hzim : 0 < z.im := hz
      exact div_nonneg (mul_nonneg hzim.le (by positivity)) (Complex.normSq_nonneg _)
    simpa only [f, UpperHalfPlane.ofComplex_apply] using
      isHerglotz_of_differentiableOn hg_diff hg_im

private lemma ne_zero_of_isHerglotz_of_not_const_zero {F : UpperHalfPlane → OnePoint ℂ}
    (hF : IsHerglotz F) (hnot_zero : ¬ ∀ τ : UpperHalfPlane, F τ = ((0 : ℂ) : OnePoint ℂ))
    (τ : UpperHalfPlane) : F τ ≠ ((0 : ℂ) : OnePoint ℂ) := by
  rcases hF.forall_mem_openUpperHalfSphere_or_eq_const with hall | ⟨x, _, hconst⟩
  · intro h
    have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ openUpperHalfSphere := h ▸ hall τ
    have him := (coe_mem_openUpperHalfSphere_iff 0).mp h0
    simp at him
  · intro h
    apply hnot_zero
    intro τ'
    rw [hconst τ', ← hconst τ, h]

private lemma affineChart_moebiusAct_symplecticJ_of_ne {w : OnePoint ℂ} (hinf : w ≠ ∞)
    (h0 : w ≠ ((0 : ℂ) : OnePoint ℂ)) :
    moebiusAct symplecticJ w ≠ ∞ ∧
      OnePoint.affineChart (moebiusAct symplecticJ w) = -(OnePoint.affineChart w)⁻¹ := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hinf
  have hz : z ≠ 0 := fun h ↦ h0 (by simp [h])
  have hact : moebiusAct symplecticJ (z : OnePoint ℂ) = ((-(z⁻¹) : ℂ) : OnePoint ℂ) := by
    simp [projSphere_def, hz, neg_div, one_div]
  rw [hact]
  exact ⟨OnePoint.coe_ne_infty _, by simp⟩

/-- **Reciprocal imaginary-axis dichotomy**: for any generalized Herglotz function $F$ not
identically equal to $\infty$ or $0$, either $y |F(i y)| \to +\infty$ as $y \to +\infty$ or
there exists $\gamma > 0$ such that $-i y F(i y) \to \gamma$ as $y \to +\infty$. -/
theorem IsHerglotz.tendsto_mul_norm_atTop_or_exists_tendsto_neg_I_mul_imagAxis
    {F : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F)
    (hnot_infty : ¬ ∀ τ : UpperHalfPlane, F τ = ∞)
    (hnot_zero : ¬ ∀ τ : UpperHalfPlane, F τ = ((0 : ℂ) : OnePoint ℂ)) :
    Tendsto (fun y : ℝ ↦ y * ‖OnePoint.affineChart (F (imagAxis y))‖) atTop atTop ∨
      ∃ γ : ℝ, 0 < γ ∧
        Tendsto (fun y : ℝ ↦ -Complex.I * (y : ℂ) * OnePoint.affineChart (F (imagAxis y)))
          atTop (𝓝 (γ : ℂ)) := by
  have hfin : ∀ τ : UpperHalfPlane, F τ ≠ ∞ := hF.ne_infty_of_not_const_infty hnot_infty
  have hnez : ∀ τ : UpperHalfPlane, F τ ≠ ((0 : ℂ) : OnePoint ℂ) :=
    ne_zero_of_isHerglotz_of_not_const_zero hF hnot_zero
  let G : UpperHalfPlane → OnePoint ℂ := fun τ ↦ moebiusAct symplecticJ (F τ)
  have hG : IsHerglotz G := by
    simpa [G, liftRealMatrix_symplecticJReal] using
      hF.moebiusAct_liftRealMatrix symplecticJReal_det
  have hG_not_infty : ¬ ∀ τ : UpperHalfPlane, G τ = ∞ := fun hall ↦
    (affineChart_moebiusAct_symplecticJ_of_ne (hfin UpperHalfPlane.I) (hnez UpperHalfPlane.I)).1
      (hall UpperHalfPlane.I)
  obtain ⟨b, hb, hslope, _⟩ := hG.exists_tendsto_slope_imagAxis hG_not_infty
  have hinv_lim : Tendsto
      (fun y : ℝ ↦ (-Complex.I * (y : ℂ) * OnePoint.affineChart (F (imagAxis y)))⁻¹)
      atTop (𝓝 (b : ℂ)) := by
    refine hslope.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hf0 : OnePoint.affineChart (F (imagAxis y)) ≠ 0 := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (hfin (imagAxis y))
      have hz0 : z ≠ 0 := fun h ↦ hnez (imagAxis y) (by rw [← hz, h])
      simpa [← hz] using hz0
    have hGchart := (affineChart_moebiusAct_symplecticJ_of_ne
      (hfin (imagAxis y)) (hnez (imagAxis y))).2
    dsimp only [G]
    rw [hGchart]
    field_simp [Complex.I_ne_zero]
    simp [Complex.I_sq]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · left
    have hnorm0 : Tendsto
        (fun y : ℝ ↦ (y * ‖OnePoint.affineChart (F (imagAxis y))‖)⁻¹) atTop (𝓝 0) := by
      have hn := (continuous_norm.tendsto ((0 : ℝ) : ℂ)).comp hinv_lim
      have hn0 : ‖((0 : ℝ) : ℂ)‖ = 0 := by simp
      rw [hn0] at hn
      refine hn.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
      simp only [Function.comp_apply, norm_inv, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hy.le]
    have hpos : ∀ᶠ y : ℝ in atTop, 0 < (y * ‖OnePoint.affineChart (F (imagAxis y))‖)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (hfin (imagAxis y))
      have hz0 : z ≠ 0 := fun h ↦ hnez (imagAxis y) (by rw [← hz, h])
      have hfnorm : 0 < ‖OnePoint.affineChart (F (imagAxis y))‖ := by
        rw [← hz, OnePoint.affineChart_coe]; exact norm_pos_iff.mpr hz0
      positivity
    have hnhdsGT : Tendsto (fun y : ℝ ↦ (y * ‖OnePoint.affineChart (F (imagAxis y))‖)⁻¹)
        atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hnorm0, hpos⟩
    simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp hnhdsGT
  · right
    refine ⟨b⁻¹, inv_pos.mpr hb_pos, ?_⟩
    have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    have h := (continuousAt_inv₀ hb0).tendsto.comp hinv_lim
    simpa only [Function.comp_def, inv_inv, Complex.ofReal_inv] using h

private lemma linearSingularFactor_orthProjVec_e1 (L : ℝ) (z : ℂ) :
    linearSingularFactor L (orthProjVec ![1, 0]) z =
      Matrix.of ![![1, 0], ![(L : ℂ) * z, 1]] := by
  rw [linearSingularFactor_def]
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Singular linear-term peeling**: if a generalized Herglotz function $F \not\equiv \infty$
satisfies $-i y F(i y) \to \gamma > 0$ as $y \to +\infty$, then acting by the elementary linear
singular factor $I_2 + \gamma^{-1} \tau J P_{e_1}$ produces a generalized Herglotz function. -/
theorem IsHerglotz.isHerglotz_linearSingularFactor_act_of_tendsto
    {F : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F)
    (hnot_infty : ¬ ∀ τ : UpperHalfPlane, F τ = ∞) {γ : ℝ} (hγ : 0 < γ)
    (hlim : Tendsto (fun y : ℝ ↦ -Complex.I * (y : ℂ) * OnePoint.affineChart (F (imagAxis y)))
      atTop (𝓝 (γ : ℂ))) :
    IsHerglotz (fun τ : UpperHalfPlane ↦
      moebiusAct (linearSingularFactor γ⁻¹ (orthProjVec ![1, 0]) τ) (F τ)) := by
  have hnot_zero : ¬ ∀ τ : UpperHalfPlane, F τ = ((0 : ℂ) : OnePoint ℂ) := by
    intro h0
    have hlim0 : Tendsto
        (fun y : ℝ ↦ -Complex.I * (y : ℂ) * OnePoint.affineChart (F (imagAxis y)))
        atTop (𝓝 (0 : ℂ)) := by simp [h0]
    have hγ0 : (γ : ℂ) = 0 := tendsto_nhds_unique hlim hlim0
    exact hγ.ne' (Complex.ofReal_eq_zero.mp hγ0)
  have hfin : ∀ τ : UpperHalfPlane, F τ ≠ ∞ := hF.ne_infty_of_not_const_infty hnot_infty
  have hnez : ∀ τ : UpperHalfPlane, F τ ≠ ((0 : ℂ) : OnePoint ℂ) :=
    ne_zero_of_isHerglotz_of_not_const_zero hF hnot_zero
  let G : UpperHalfPlane → OnePoint ℂ := fun τ ↦ moebiusAct symplecticJ (F τ)
  have hG : IsHerglotz G := by
    simpa [G, liftRealMatrix_symplecticJReal] using
      hF.moebiusAct_liftRealMatrix symplecticJReal_det
  have hG_not_infty : ¬ ∀ τ : UpperHalfPlane, G τ = ∞ := fun hall ↦
    (affineChart_moebiusAct_symplecticJ_of_ne (hfin UpperHalfPlane.I) (hnez UpperHalfPlane.I)).1
      (hall UpperHalfPlane.I)
  obtain ⟨b, _, hslope, hH_herg⟩ := hG.exists_tendsto_slope_imagAxis hG_not_infty
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hslope_γ : Tendsto
      (fun y : ℝ ↦ -Complex.I * OnePoint.affineChart (G (imagAxis y)) / (y : ℂ))
      atTop (𝓝 ((γ⁻¹ : ℝ) : ℂ)) := by
    have hinv := (continuousAt_inv₀ hγc).tendsto.comp hlim
    rw [← Complex.ofReal_inv] at hinv
    refine hinv.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (hfin (imagAxis y))
    have hz0 : z ≠ 0 := fun h ↦ hnez (imagAxis y) (by rw [← hz, h])
    have hf0 : OnePoint.affineChart (F (imagAxis y)) ≠ 0 := by simpa [← hz] using hz0
    have hGchart := (affineChart_moebiusAct_symplecticJ_of_ne
      (hfin (imagAxis y)) (hnez (imagAxis y))).2
    simp only [Function.comp_apply, G, hGchart]
    field_simp [Complex.I_ne_zero]; simp [Complex.I_sq]
  have hb_eq : b = γ⁻¹ := Complex.ofReal_injective (tendsto_nhds_unique hslope hslope_γ)
  subst hb_eq
  have hnegJ_det : (-symplecticJReal).det = 1 := by simp [Matrix.det_neg, symplecticJReal_det]
  have hact_herg := hH_herg.moebiusAct_liftRealMatrix hnegJ_det
  suffices heq :
      (fun τ : UpperHalfPlane ↦
        moebiusAct (linearSingularFactor γ⁻¹ (orthProjVec ![1, 0]) τ) (F τ)) =
      (fun τ : UpperHalfPlane ↦
        moebiusAct (liftRealMatrix (-symplecticJReal))
          (((OnePoint.affineChart (G τ) - ((γ⁻¹ : ℝ) : ℂ) * (τ : ℂ) : ℂ) : OnePoint ℂ))) by
    exact heq ▸ hact_herg
  funext τ
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (hfin τ)
  have hz0 : z ≠ 0 := fun h ↦ hnez τ (by rw [← hz, h])
  have hGchart := (affineChart_moebiusAct_symplecticJ_of_ne (hfin τ) (hnez τ)).2
  dsimp only [G]
  rw [hGchart, liftRealMatrix_neg, liftRealMatrix_symplecticJReal, ← hz,
    OnePoint.affineChart_coe, linearSingularFactor_orthProjVec_e1]
  have hvec : ![1 * z + 0, ((γ⁻¹ : ℝ) : ℂ) * (τ : ℂ) * z + 1] =
      z • ![0 * (-z⁻¹ - ((γ⁻¹ : ℝ) : ℂ) * (τ : ℂ)) + 1,
        -1 * (-z⁻¹ - ((γ⁻¹ : ℝ) : ℂ) * (τ : ℂ)) + 0] := by
    ext i; fin_cases i
    · simp
    · simp [mul_add, mul_inv_cancel₀ hz0]; ring
  have hnegJ : -symplecticJ = Matrix.of ![![0, 1], ![-1, 0]] := by apply mat2_ext <;> simp
  rw [hnegJ, moebiusAct_coe, moebiusAct_coe]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hvec, projSphere_smul hz0]

/-- Unique singular-interval factorization of $F$ along $P_{e_1}$ when
$-i y F(i y) \to \gamma > 0$: there exists a unique generalized Herglotz function $M$ such that
$F(\tau) = (I_2 - \gamma^{-1} \tau J P_{e_1}) \cdot M(\tau)$ for all $\tau \in \mathbb{H}$. -/
theorem existsUnique_herglotz_peel_e1 {F : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F)
    (hnot_infty : ¬ ∀ τ : UpperHalfPlane, F τ = ∞) {γ : ℝ} (hγ : 0 < γ)
    (hlim : Tendsto (fun y : ℝ ↦ -Complex.I * (y : ℂ) * OnePoint.affineChart (F (imagAxis y)))
      atTop (𝓝 (γ : ℂ))) :
    ∃! M : UpperHalfPlane → OnePoint ℂ, IsHerglotz M ∧
      ∀ τ : UpperHalfPlane,
        F τ = moebiusAct (linearSingularFactor (-γ⁻¹) (orthProjVec ![1, 0]) τ) (M τ) := by
  have hP₁ : IsRankOneProj (orthProjVec ![1, 0]) :=
    isRankOneProj_orthProjVec (fun h ↦ one_ne_zero (congrFun h 0))
  let M₀ : UpperHalfPlane → OnePoint ℂ := fun τ ↦
    moebiusAct (linearSingularFactor γ⁻¹ (orthProjVec ![1, 0]) τ) (F τ)
  have hM₀ : IsHerglotz M₀ :=
    hF.isHerglotz_linearSingularFactor_act_of_tendsto hnot_infty hγ hlim
  have hdet_pos : ∀ τ : UpperHalfPlane,
      (linearSingularFactor γ⁻¹ (orthProjVec ![1, 0]) τ).det ≠ 0 := fun τ ↦ by
    rw [((isEntireRealSL2_iff _).mp (isEntireRealSL2_linearSingularFactor γ⁻¹ hP₁)).2.1 τ]
    exact one_ne_zero
  refine ⟨M₀, ⟨hM₀, fun τ ↦ ?_⟩, ?_⟩
  · rw [← linearSingularFactor_inv γ⁻¹ hP₁ τ, moebiusAct_inv_moebiusAct (hdet_pos τ)]
  · rintro M' ⟨_, hM'⟩
    funext τ
    have h := congrArg (moebiusAct (linearSingularFactor γ⁻¹ (orthProjVec ![1, 0]) τ)) (hM' τ)
    rwa [← linearSingularFactor_inv γ⁻¹ hP₁ τ, moebiusAct_moebiusAct_inv (hdet_pos τ),
      eq_comm] at h

private lemma exists_coe_norm_le_linearSingularFactor_neg_e1 {L y : ℝ} (hL : 0 < L) (hy : 0 < y)
    {w : OnePoint ℂ} (hw : w ∈ closedUpperHalfSphere) :
    ∃ c : ℂ,
      moebiusAct (linearSingularFactor (-L) (orthProjVec ![1, 0]) ((y : ℂ) * Complex.I)) w =
        (c : OnePoint ℂ) ∧
      ‖c‖ ≤ (L * y)⁻¹ := by
  have hLy : 0 < L * y := mul_pos hL hy
  rw [linearSingularFactor_orthProjVec_e1]
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨(1 : ℂ) / (((-L : ℝ) : ℂ) * ((y : ℂ) * Complex.I)), ?_, ?_⟩
    · simp [projSphere_def, hL.ne', hy.ne', Complex.I_ne_zero]
    · simp [abs_of_pos hL, abs_of_pos hy, mul_comm]
  | coe u =>
    by_cases hu0 : u = 0
    · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
      subst hu0; simp [projSphere_def]
    · have hu_im : 0 ≤ u.im := (coe_mem_closedUpperHalfSphere_iff u).mp hw
      let d : ℂ := u⁻¹ - (L : ℂ) * ((y : ℂ) * Complex.I)
      have hd_im : d.im ≤ -(L * y) := by
        have hinv_im : (u⁻¹).im ≤ 0 := by
          rw [Complex.inv_im]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu_im) (Complex.normSq_nonneg u)
        have hmul_im : ((L : ℂ) * ((y : ℂ) * Complex.I)).im = L * y := by simp
        simp only [d, Complex.sub_im, hmul_im]; linarith
      have hd_norm : L * y ≤ ‖d‖ := by
        calc L * y ≤ -d.im := by linarith
          _ ≤ |d.im| := neg_le_abs d.im
          _ ≤ ‖d‖ := Complex.abs_im_le_norm d
      have hd0 : d ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hLy hd_norm)
      refine ⟨d⁻¹, ?_, ?_⟩
      · have hvec : ![1 * u + 0, ((-L : ℝ) : ℂ) * ((y : ℂ) * Complex.I) * u + 1] =
            u • ![1, d] := by
          ext i; fin_cases i
          · simp
          · simp [d, mul_sub, mul_inv_cancel₀ hu0]; ring
        rw [moebiusAct_coe]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hvec, projSphere_smul hu0, projSphere_of_snd_ne_zero hd0]; simp
      · rw [norm_inv]; exact inv_anti₀ hLy hd_norm

/-- **Imaginary-axis limit under an inverse linear singular factor**: for any generalized Herglotz
function $F$, any length $L > 0$, and any nonzero $v \in \mathbb{R}^2$,
$(I_2 - L (i y) J P_v) \cdot F(i y) \to \pi(J v)$ as $y \to +\infty$. -/
theorem IsHerglotz.tendsto_linearSingularFactor_neg_act_imagAxis
    {F : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F) {L : ℝ} (hL : 0 < L)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    Tendsto (fun y : ℝ ↦
        moebiusAct (linearSingularFactor (-L) (orthProjVec v) (imagAxis y)) (F (imagAxis y)))
      atTop (𝓝 (projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v)))) := by
  have hvpos : 0 < v 0 ^ 2 + v 1 ^ 2 := sum_sq_pos_of_ne_zero hv
  let r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr hvpos
  have hr0 : r ≠ 0 := hrpos.ne'
  have hrsq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt hvpos.le
  let S : Matrix (Fin 2) (Fin 2) ℝ := r⁻¹ • Matrix.of ![![v 0, -v 1], ![v 1, v 0]]
  have hS : S.det = 1 := by
    simp only [S, Matrix.det_fin_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    field_simp; linear_combination -hrsq
  have hSTv : Sᵀ *ᵥ v = r • ![1, 0] := by
    ext i; fin_cases i
    · simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp; linear_combination -hrsq
    · simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hscale : ((Sᵀ *ᵥ v) 0 ^ 2 + (Sᵀ *ᵥ v) 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) = 1 := by
    rw [hSTv]; simp [hrsq, hvpos.ne']
  have hPconj : ∀ z : ℂ,
      linearSingularFactor (-L) (orthProjVec v) z =
        liftRealMatrix S * linearSingularFactor (-L) (orthProjVec ![1, 0]) z *
          (liftRealMatrix S)⁻¹ := by
    intro z
    have hconj := inv_mul_symplecticJ_mul_liftRealMatrix_orthProjVec_mul hS hv
    rw [hscale, Complex.ofReal_one, one_smul, hSTv, orthProjVec_smul hr0] at hconj
    have hSunit : IsUnit (liftRealMatrix S).det := by simp [hS]
    rw [linearSingularFactor_def, linearSingularFactor_def, ← hconj]
    simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ hSunit]
    congr 1; congr 1
    calc symplecticJ * liftRealMatrix (orthProjVec v)
        = (liftRealMatrix S * (liftRealMatrix S)⁻¹) *
            (symplecticJ * liftRealMatrix (orthProjVec v)) *
            (liftRealMatrix S * (liftRealMatrix S)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hSunit, one_mul, mul_one]
      _ = liftRealMatrix S * ((liftRealMatrix S)⁻¹ * symplecticJ *
            liftRealMatrix (orthProjVec v) * liftRealMatrix S) * (liftRealMatrix S)⁻¹ := by
          simp only [mul_assoc]
  have he1_lim : Tendsto (fun y : ℝ ↦
      moebiusAct (linearSingularFactor (-L) (orthProjVec ![1, 0]) (imagAxis y))
        (moebiusAct (liftRealMatrix S)⁻¹ (F (imagAxis y))))
      atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    have hSinv_det : S⁻¹.det = 1 := by simp [hS]
    have hw_mem : ∀ y : ℝ,
        moebiusAct (liftRealMatrix S)⁻¹ (F (imagAxis y)) ∈ closedUpperHalfSphere := fun y ↦ by
      rw [liftRealMatrix_inv]
      exact (moebiusAct_liftRealMatrix_mem_closedUpperHalfSphere_iff hSinv_det _).mpr
        (hF.2 (imagAxis y))
    choose c hc_eq hc_norm using fun y : {y : ℝ // 0 < y} ↦
      exists_coe_norm_le_linearSingularFactor_neg_e1 hL y.2 (hw_mem y.1)
    let g : ℝ → ℂ := fun y ↦ if hy : 0 < y then c ⟨y, hy⟩ else 0
    have hg0 : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun y : ℝ ↦ (L * y)⁻¹) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := L⁻¹)).mul tendsto_inv_atTop_zero
        rw [mul_zero] at h
        exact h.congr fun y ↦ (mul_inv L y).symm
      refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun y _ ↦ norm_nonneg _)
        (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_) hbound
      simp only [g, hy, ↓reduceDIte]; exact hc_norm ⟨y, hy⟩
    refine ((OnePoint.continuous_coe.tendsto 0).comp hg0).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
    simp only [Function.comp_apply, g, hy, ↓reduceDIte, coe_imagAxis_of_pos hy]
    exact (hc_eq ⟨y, hy⟩).symm
  have hSdet : (liftRealMatrix S).det ≠ 0 := by simp [hS]
  have hcomp := ((continuous_moebiusAct hSdet).tendsto ((0 : ℂ) : OnePoint ℂ)).comp he1_lim
  have htarget : moebiusAct (liftRealMatrix S) ((0 : ℂ) : OnePoint ℂ) =
      projSphere (Complex.ofReal ∘ (symplecticJReal *ᵥ v)) := by
    have h0 : ((0 : ℂ) : OnePoint ℂ) = projSphere ![0, 1] := by simp [projSphere_def]
    have hne01 : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    rw [h0, moebiusAct_projSphere _ hne01]
    have hcol : liftRealMatrix S *ᵥ ![(0 : ℂ), 1] =
        ((r⁻¹ : ℝ) : ℂ) • (Complex.ofReal ∘ (symplecticJReal *ᵥ v)) := by
      ext i; fin_cases i <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hrc : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr0)
    rw [hcol, projSphere_smul hrc]
  rw [htarget] at hcomp
  refine hcomp.congr' (Eventually.of_forall fun y ↦ ?_)
  have hdet_e1 : (linearSingularFactor (-L) (orthProjVec ![1, 0]) (imagAxis y)).det ≠ 0 := by
    have hP₁ : IsRankOneProj (orthProjVec ![1, 0]) :=
      isRankOneProj_orthProjVec (fun h ↦ one_ne_zero (congrFun h 0))
    rw [((isEntireRealSL2_iff _).mp (isEntireRealSL2_linearSingularFactor (-L) hP₁)).2.1]
    exact one_ne_zero
  have hSinv_det_c : (liftRealMatrix S)⁻¹.det ≠ 0 := by simp [Matrix.det_nonsing_inv, hS]
  have hmul_det :
      (liftRealMatrix S *
        linearSingularFactor (-L) (orthProjVec ![1, 0]) (imagAxis y)).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero hSdet hdet_e1
  simp only [Function.comp_apply, hPconj (imagAxis y)]
  rw [moebiusAct_mul hmul_det hSinv_det_c, moebiusAct_mul hSdet hdet_e1]

end CanonicalSystem
