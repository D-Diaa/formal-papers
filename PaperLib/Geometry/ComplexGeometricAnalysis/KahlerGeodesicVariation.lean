module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Geometry.ComplexGeometricAnalysis.WirtingerCoord

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Harmonic Kodaira--Spencer Tensors in Kähler--Einstein Families

Siu's canonical horizontal lift and harmonicity of the Kodaira--Spencer tensor for holomorphic
families of negatively curved Kähler--Einstein metrics.

## Main declarations

* `ComplexGeometry.IsKahlerEinsteinCoordFamily`, `ComplexGeometry.invMetric`,
  `ComplexGeometry.mixedMetricComp`, `ComplexGeometry.siuHorizontalLiftCoeff`,
  `ComplexGeometry.ksTensor`, `ComplexGeometry.ksTensorLowered`,
  `ComplexGeometry.kahlerChristoffel`
* `ComplexGeometry.siuHorizontalLift_orthog`,
  `ComplexGeometry.ksTensor_delBar_symm`,
  `ComplexGeometry.ksTensor_lowered_symm`,
  `ComplexGeometry.ksTensor_div_free`
-/

noncomputable section

open Complex Filter Finset Matrix Set
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Elementwise Topology

namespace ComplexGeometry

/-! ### Kähler–Einstein coordinate families and Siu canonical horizontal lifts -/

section KahlerEinsteinFamily

/-- Coordinate family of negatively curved Kähler–Einstein metrics (`Ric = -g`) `g(z, s)` on
`U × V ⊆ ℂⁿ × ℂᴺ` satisfying fiberwise Hermitian positive definiteness, Kähler symmetry
`∂_γ g_{α\bar β} = ∂_α g_{γ\bar β}`, and the negative Kähler–Einstein equation
`∂_α ∂_{\bar β} log det g = g_{α\bar β}`. -/
@[expose] public def IsKahlerEinsteinCoordFamily {n N : ℕ}
    (U : Set (Fin n → ℂ)) (V : Set (Fin N → ℂ))
    (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsOpen U ∧ IsOpen V ∧
  ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ g p.1 p.2) (U ×ˢ V) ∧
  (∀ z ∈ U, ∀ s ∈ V, (g z s).IsHermitian) ∧
  (∀ z ∈ U, ∀ s ∈ V, (g z s).PosDef) ∧
  (∀ z ∈ U, ∀ s ∈ V, ∀ α β γ : Fin n,
    wirtingerCoordDeriv (fun w ↦ g w s α β) γ z =
      wirtingerCoordDeriv (fun w ↦ g w s γ β) α z) ∧
  (∀ z ∈ U, ∀ s ∈ V, ∀ α β : Fin n,
    wirtingerCoordDeriv
      (fun w ↦ conjWirtingerCoordDeriv (fun w' ↦ (Real.log (g w' s).det.re : ℂ)) β w) α z =
      g z s α β)

/-- Inverse metric components `g^{\bar β α} = (g⁻¹)_{β α}`. -/
def invMetric {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (β α : Fin n) : ℂ :=
  g⁻¹ β α

theorem invMetric_def {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (β α : Fin n) :
    invMetric g β α = g⁻¹ β α := rfl

/-- Mixed base-fiber metric components `g_{i \bar β} = ∂_{s^i} ∂_{\bar z^β} log det g`. -/
def mixedMetricComp {n N : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (β : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) : ℂ :=
  wirtingerCoordDeriv
    (fun s' ↦ conjWirtingerCoordDeriv (fun w ↦ (Real.log (g w s').det.re : ℂ)) β z) i s

theorem mixedMetricComp_def {n N : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (β : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    mixedMetricComp g i β z s =
      wirtingerCoordDeriv
        (fun s' ↦ conjWirtingerCoordDeriv (fun w ↦ (Real.log (g w s').det.re : ℂ)) β z) i s :=
  rfl

/-- Siu's canonical horizontal lift coefficients `a_i^α = -∑_β g^{\bar β α} g_{i \bar β}`. -/
def siuHorizontalLiftCoeff {n N : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (α : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) : ℂ :=
  -∑ β : Fin n, invMetric (g z s) β α * mixedMetricComp g i β z s

theorem siuHorizontalLiftCoeff_def {n N : ℕ}
    (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (α : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    siuHorizontalLiftCoeff g i α z s =
      -∑ β : Fin n, invMetric (g z s) β α * mixedMetricComp g i β z s := rfl

/-- Kodaira–Spencer tensor components `A_{i \bar β}^α = ∂_{\bar z^β} a_i^α`. -/
def ksTensor {n N : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (α β : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) : ℂ :=
  conjWirtingerCoordDeriv (fun w ↦ siuHorizontalLiftCoeff g i α w s) β z

theorem ksTensor_def {n N : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (α β : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    ksTensor g i α β z s =
      conjWirtingerCoordDeriv (fun w ↦ siuHorizontalLiftCoeff g i α w s) β z := rfl

/-- Lowered Kodaira–Spencer tensor components
`A_{i \bar β \bar δ} = ∑_α g_{α \bar δ} A_{i \bar β}^α`. -/
def ksTensorLowered {n N : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (β δ : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) : ℂ :=
  ∑ α : Fin n, g z s α δ * ksTensor g i α β z s

theorem ksTensorLowered_def {n N : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (β δ : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    ksTensorLowered g i β δ z s =
      ∑ α : Fin n, g z s α δ * ksTensor g i α β z s := rfl

/-- Kähler Christoffel symbols `Γ^α_{γ σ} = ∑_β g^{\bar β α} ∂_σ g_{γ \bar β}`. -/
def kahlerChristoffel {n N : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (α γ σ : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) : ℂ :=
  ∑ β : Fin n, invMetric (g z s) β α * wirtingerCoordDeriv (fun w ↦ g w s γ β) σ z

theorem kahlerChristoffel_def {n N : ℕ} (g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (α γ σ : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    kahlerChristoffel g α γ σ z s =
      ∑ β : Fin n, invMetric (g z s) β α * wirtingerCoordDeriv (fun w ↦ g w s γ β) σ z := rfl

@[simp]
theorem invMetric_one {n : ℕ} (β α : Fin n) :
    invMetric (1 : Matrix (Fin n) (Fin n) ℂ) β α = if β = α then 1 else 0 := by
  simp [invMetric, Matrix.one_apply]

@[simp]
theorem mixedMetricComp_const {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (β : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    mixedMetricComp (fun _ _ ↦ A) i β z s = 0 := by
  simp [mixedMetricComp]

@[simp]
theorem siuHorizontalLiftCoeff_const {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (α : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    siuHorizontalLiftCoeff (fun _ _ ↦ A) i α z s = 0 := by
  simp [siuHorizontalLiftCoeff]

@[simp]
theorem ksTensor_const {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (α β : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    ksTensor (fun _ _ ↦ A) i α β z s = 0 := by
  simp [ksTensor]

@[simp]
theorem ksTensorLowered_const {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin N) (β δ : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    ksTensorLowered (fun _ _ ↦ A) i β δ z s = 0 := by
  simp [ksTensorLowered]

@[simp]
theorem kahlerChristoffel_const {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (α γ σ : Fin n) (z : Fin n → ℂ) (s : Fin N → ℂ) :
    kahlerChristoffel (fun _ _ ↦ A) α γ σ z s = 0 := by
  simp [kahlerChristoffel]

private lemma sum3_rot {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, f a b c = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  calc ∑ a : α, ∑ b : β, ∑ c : γ, f a b c
      = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := Finset.sum_comm

private lemma sum4_swap13 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d =
      ∑ c : γ, ∑ b : β, ∑ a : α, ∑ d : δ, f a b c d := by
  calc ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d
      = ∑ a : α, ∑ c : γ, ∑ b : β, ∑ d : δ, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, ∑ d : δ, f a b c d := Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ a : α, ∑ d : δ, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma posDef_det_re_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    0 < A.det.re :=
  (Complex.pos_iff.mp hA.det_pos).1

private lemma posDef_det_re_ofReal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    (A.det.re : ℂ) = A.det := by
  have hstar : star A.det = A.det := by
    rw [← Matrix.det_conjTranspose, hA.isHermitian.eq]
  exact Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hstar)

private lemma posDef_isUnit_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    IsUnit A.det := by
  refine isUnit_iff_ne_zero.mpr fun h ↦ ?_
  have hpos := posDef_det_re_pos hA
  simp [h] at hpos

private lemma sum_invMetric_mul_metric {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef)
    (β δ : Fin n) :
    ∑ α : Fin n, invMetric A β α * A α δ = if β = δ then 1 else 0 := by
  have hmul : (A⁻¹ * A) β δ = (1 : Matrix (Fin n) (Fin n) ℂ) β δ := by
    rw [Matrix.nonsing_inv_mul A (posDef_isUnit_det hA)]
  simpa [invMetric, Matrix.mul_apply, Matrix.one_apply] using hmul

private lemma sum_metric_mul_invMetric {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef)
    (α γ : Fin n) :
    ∑ β : Fin n, A α β * invMetric A β γ = if α = γ then 1 else 0 := by
  have hmul : (A * A⁻¹) α γ = (1 : Matrix (Fin n) (Fin n) ℂ) α γ := by
    rw [Matrix.mul_nonsing_inv A (posDef_isUnit_det hA)]
  simpa [invMetric, Matrix.mul_apply, Matrix.one_apply] using hmul

private def matEntryCLMC {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j |>.comp
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ Fin n → ℂ) i)).toContinuousLinearMap

private def matEntryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  (matEntryCLMC i j).restrictScalars ℝ

private lemma contDiff_det {n : ℕ} :
    ContDiff ℝ ∞ (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det) := by
  have hdet : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, matEntryCLM (σ i) i M := by
    ext M
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rfl
  rw [hdet]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (matEntryCLM (σ i) i).contDiff.mul ih

private lemma contDiff_adjugate_entry {n : ℕ} (β α : Fin n) :
    ContDiff ℝ ∞ (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.adjugate β α) := by
  have hadj : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.adjugate β α) =
      fun M ↦ (M.updateRow α (Pi.single β (1 : ℂ))).det := by
    ext M; rw [Matrix.adjugate_apply]
  rw [hadj]
  refine contDiff_det.comp (contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun c ↦ ?_)
  by_cases hr : r = α
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hr]; exact (matEntryCLM r c).contDiff

private lemma contDiffOn_log_det_re_prod {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg_smooth : ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ g p.1 p.2) (U ×ˢ V))
    (hg_pos : ∀ z ∈ U, ∀ s ∈ V, (g z s).PosDef) :
    ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦
      (Real.log (g p.1 p.2).det.re : ℂ)) (U ×ˢ V) := by
  have hdet_re : ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦
      (g p.1 p.2).det.re) (U ×ˢ V) :=
    Complex.reCLM.contDiff.comp_contDiffOn (contDiff_det.comp_contDiffOn hg_smooth)
  have hlog : ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦
      Real.log (g p.1 p.2).det.re) (U ×ˢ V) := fun p hp ↦
    (hdet_re p hp).log (posDef_det_re_pos (hg_pos p.1 hp.1 p.2 hp.2)).ne'
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hlog

private lemma contDiffOn_fiber_of_prod {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {F : (Fin n → ℂ) → (Fin N → ℂ) → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ F p.1 p.2) (U ×ˢ V))
    {s : Fin N → ℂ} (hs : s ∈ V) :
    ContDiffOn ℝ ∞ (fun w ↦ F w s) U := by
  have hmap : MapsTo (fun w : Fin n → ℂ ↦ (w, s)) U (U ×ˢ V) := fun w hw ↦ ⟨hw, hs⟩
  exact hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmap

private lemma contDiffOn_fiber_mat {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg_smooth : ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ g p.1 p.2) (U ×ˢ V))
    {s : Fin N → ℂ} (hs : s ∈ V) :
    ContDiffOn ℝ ∞ (fun w ↦ g w s) U := by
  have hmap : MapsTo (fun w : Fin n → ℂ ↦ (w, s)) U (U ×ˢ V) := fun w hw ↦ ⟨hw, hs⟩
  exact hg_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmap

private lemma contDiffOn_fiber_entry {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg_smooth : ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ g p.1 p.2) (U ×ˢ V))
    {s : Fin N → ℂ} (hs : s ∈ V) (α β : Fin n) :
    ContDiffOn ℝ ∞ (fun w ↦ g w s α β) U :=
  (matEntryCLM α β).contDiff.comp_contDiffOn (contDiffOn_fiber_mat hg_smooth hs)

private lemma contDiffOn_invMetric_fiber {n : ℕ} {U : Set (Fin n → ℂ)}
    {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hM : ContDiffOn ℝ ∞ M U) (hpos : ∀ w ∈ U, (M w).PosDef) (β α : Fin n) :
    ContDiffOn ℝ ∞ (fun w ↦ invMetric (M w) β α) U := by
  have heq : (fun w ↦ invMetric (M w) β α) =
      fun w ↦ ((M w).det)⁻¹ * (M w).adjugate β α := by
    ext w; simp [invMetric, Matrix.inv_def, smul_eq_mul]
  rw [heq]
  have hdet : ContDiffOn ℝ ∞ (fun w ↦ (M w).det) U := contDiff_det.comp_contDiffOn hM
  have hadj : ContDiffOn ℝ ∞ (fun w ↦ (M w).adjugate β α) U :=
    (contDiff_adjugate_entry β α).comp_contDiffOn hM
  refine ContDiffOn.mul (fun w hw ↦ ?_) hadj
  exact (hdet w hw).inv (posDef_isUnit_det (hpos w hw)).ne_zero

private lemma contDiffOn_mixedMetricComp_fiber {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hV : IsOpen V)
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg_smooth : ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ g p.1 p.2) (U ×ˢ V))
    (hg_pos : ∀ z ∈ U, ∀ s ∈ V, (g z s).PosDef)
    (i : Fin N) (β : Fin n) {s : Fin N → ℂ} (hs : s ∈ V) :
    ContDiffOn ℝ ∞ (fun w ↦ mixedMetricComp g i β w s) U := by
  have hlog := contDiffOn_log_det_re_prod hg_smooth hg_pos
  have heq : EqOn (fun w ↦ mixedMetricComp g i β w s)
      (fun w ↦ conjWirtingerCoordDeriv
        (fun w' ↦ wirtingerCoordDeriv
          (fun s' ↦ (Real.log (g w' s').det.re : ℂ)) i s) β w) U := fun w hw ↦
    (conjWirtinger_prod_comm hU hV (hlog.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) hw hs β i).symm
  refine ContDiffOn.congr ?_ heq
  have hprod := contDiffOn_wirtingerCoordDeriv_snd
    (F := fun w s' ↦ (Real.log (g w s').det.re : ℂ)) (k := ∞) hU hV
    (hlog.of_le (by norm_num : (∞ : ℕ∞ω) + 1 ≤ ∞)) i
  exact contDiffOn_conjWirtingerCoordDeriv (k := ∞) (contDiffOn_fiber_of_prod hprod hs) hU β

private lemma contDiffOn_siuHorizontalLiftCoeff_fiber {n N : ℕ}
    {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hV : IsOpen V)
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg_smooth : ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin N → ℂ) ↦ g p.1 p.2) (U ×ˢ V))
    (hg_pos : ∀ z ∈ U, ∀ s ∈ V, (g z s).PosDef)
    (i : Fin N) (α : Fin n) {s : Fin N → ℂ} (hs : s ∈ V) :
    ContDiffOn ℝ ∞ (fun w ↦ siuHorizontalLiftCoeff g i α w s) U := by
  have hfib : ContDiffOn ℝ ∞ (fun w ↦ g w s) U := contDiffOn_fiber_mat hg_smooth hs
  refine (ContDiffOn.sum fun β _ ↦ ?_).neg
  exact (contDiffOn_invMetric_fiber hfib (fun w hw ↦ hg_pos w hw s hs) β α).mul
    (contDiffOn_mixedMetricComp_fiber hU hV hg_smooth hg_pos i β hs)

/-- Siu's canonical horizontal lift satisfies `g_{i \bar δ} + ∑_α a_i^α g_{α \bar δ} = 0`. -/
theorem siuHorizontalLift_orthog {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (i : Fin N) (δ : Fin n) :
    mixedMetricComp g i δ z s +
      ∑ α : Fin n, siuHorizontalLiftCoeff g i α z s * g z s α δ = 0 := by
  have ⟨_, _, _, _, hg_pos, _, _⟩ := hg
  simp only [siuHorizontalLiftCoeff, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (β : Fin n) :
      ∑ α : Fin n, invMetric (g z s) β α * mixedMetricComp g i β z s * g z s α δ =
        mixedMetricComp g i β z s * (if β = δ then 1 else 0) := by
    calc ∑ α : Fin n, invMetric (g z s) β α * mixedMetricComp g i β z s * g z s α δ
        = mixedMetricComp g i β z s * ∑ α : Fin n, invMetric (g z s) β α * g z s α δ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by ring
      _ = mixedMetricComp g i β z s * (if β = δ then 1 else 0) := by
            rw [sum_invMetric_mul_metric (hg_pos z hz s hs) β δ]
  simp only [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    add_neg_cancel]

/-- Antiholomorphic symmetry of Siu's Kodaira–Spencer tensor:
`∂_{\bar z^δ} A_{i \bar β}^α = ∂_{\bar z^β} A_{i \bar δ}^α`. -/
theorem ksTensor_delBar_symm {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (i : Fin N) (α β δ : Fin n) :
    conjWirtingerCoordDeriv (fun w ↦ ksTensor g i α β w s) δ z =
      conjWirtingerCoordDeriv (fun w ↦ ksTensor g i α δ w s) β z := by
  have ⟨hU, hV, hg_smooth, _, hg_pos, _, _⟩ := hg
  have ha : ContDiffOn ℝ 2 (fun w ↦ siuHorizontalLiftCoeff g i α w s) U :=
    (contDiffOn_siuHorizontalLiftCoeff_fiber hU hV hg_smooth hg_pos i α hs).of_le
      (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  exact conjWirtinger_conjWirtinger_comm hU ha hz δ β

private lemma conjWirtinger_metric_symm {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (α β δ : Fin n) :
    conjWirtingerCoordDeriv (fun w ↦ g w s α β) δ z =
      conjWirtingerCoordDeriv (fun w ↦ g w s α δ) β z := by
  have ⟨hU, _, hg_smooth, hg_herm, _, hg_kahler, _⟩ := hg
  have hdiff (a b : Fin n) : DifferentiableAt ℝ (fun w ↦ g w s a b) z :=
    ((contDiffOn_fiber_entry hg_smooth hs a b).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hev (a b : Fin n) : (fun w ↦ g w s a b) =ᶠ[nhds z] fun w ↦ star (g w s b a) := by
    refine Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ?_
    have hij := congrFun (congrFun (hg_herm w hw s hs).eq a) b
    simpa [Matrix.conjTranspose_apply] using hij.symm
  rw [conjWirtingerCoordDeriv_congr_of_eventuallyEq (hev α β) δ,
    conjWirtingerCoordDeriv_congr_of_eventuallyEq (hev α δ) β]
  rw [← star_wirtingerCoordDeriv (hdiff β α) δ,
    ← star_wirtingerCoordDeriv (hdiff δ α) β, hg_kahler z hz s hs β α δ]

/-- Lowered Kodaira–Spencer tensor is symmetric in `(β, δ)`:
`A_{i \bar β \bar δ} = A_{i \bar δ \bar β}`. -/
theorem ksTensor_lowered_symm {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (i : Fin N) (β δ : Fin n) :
    ksTensorLowered g i β δ z s = ksTensorLowered g i δ β z s := by
  have ⟨hU, hV, hg_smooth, _, hg_pos, _, _⟩ := hg
  have hlog := contDiffOn_log_det_re_prod hg_smooth hg_pos
  have ha_diff (α : Fin n) : DifferentiableAt ℝ (fun w ↦ siuHorizontalLiftCoeff g i α w s) z :=
    ((contDiffOn_siuHorizontalLiftCoeff_fiber hU hV hg_smooth hg_pos i α hs).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hg_diff (α γ : Fin n) : DifferentiableAt ℝ (fun w ↦ g w s α γ) z :=
    ((contDiffOn_fiber_entry hg_smooth hs α γ).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hm_diff (γ : Fin n) : DifferentiableAt ℝ (fun w ↦ mixedMetricComp g i γ w s) z :=
    ((contDiffOn_mixedMetricComp_fiber hU hV hg_smooth hg_pos i γ hs).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hlower_formula (b d : Fin n) :
      ksTensorLowered g i b d z s =
        -conjWirtingerCoordDeriv (fun w ↦ mixedMetricComp g i d w s) b z -
          ∑ α : Fin n, siuHorizontalLiftCoeff g i α z s *
            conjWirtingerCoordDeriv (fun w ↦ g w s α d) b z := by
    have horth_bd : (fun w ↦ mixedMetricComp g i d w s +
        ∑ α : Fin n, siuHorizontalLiftCoeff g i α w s * g w s α d) =ᶠ[nhds z]
        fun _ ↦ (0 : ℂ) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ siuHorizontalLift_orthog hg hw hs i d
    have h0 : conjWirtingerCoordDeriv (fun w ↦ mixedMetricComp g i d w s +
        ∑ α : Fin n, siuHorizontalLiftCoeff g i α w s * g w s α d) b z = 0 := by
      rw [conjWirtingerCoordDeriv_congr_of_eventuallyEq horth_bd b, conjWirtingerCoordDeriv_const]
    rw [conjWirtingerCoordDeriv_add (hm_diff d)
        (DifferentiableAt.fun_sum fun α _ ↦ (ha_diff α).fun_mul (hg_diff α d)) b,
      conjWirtingerCoordDeriv_sum Finset.univ
        (fun α _ ↦ (ha_diff α).fun_mul (hg_diff α d)) b] at h0
    simp only [conjWirtingerCoordDeriv_mul (ha_diff _) (hg_diff _ d) b, Finset.sum_add_distrib]
      at h0
    have hks : ksTensorLowered g i b d z s =
        ∑ α : Fin n, conjWirtingerCoordDeriv (fun w ↦ siuHorizontalLiftCoeff g i α w s) b z *
          g z s α d := by
      simp only [ksTensorLowered, ksTensor]; refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hks]; linear_combination h0
  rw [hlower_formula β δ, hlower_formula δ β]
  have hm_symm : conjWirtingerCoordDeriv (fun w ↦ mixedMetricComp g i δ w s) β z =
      conjWirtingerCoordDeriv (fun w ↦ mixedMetricComp g i β w s) δ z := by
    simp only [mixedMetricComp]
    have hev1 :
        (fun w ↦ conjWirtingerCoordDeriv
          (fun w' ↦ wirtingerCoordDeriv
            (fun s' ↦ (Real.log (g w' s').det.re : ℂ)) i s) δ w) =ᶠ[nhds z]
        fun w ↦ wirtingerCoordDeriv
          (fun s' ↦ conjWirtingerCoordDeriv
            (fun w' ↦ (Real.log (g w' s').det.re : ℂ)) δ w) i s :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
        conjWirtinger_prod_comm (F := fun w' s' ↦ (Real.log (g w' s').det.re : ℂ))
          hU hV (hlog.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) hw hs δ i
    have hev2 :
        (fun w ↦ conjWirtingerCoordDeriv
          (fun w' ↦ wirtingerCoordDeriv
            (fun s' ↦ (Real.log (g w' s').det.re : ℂ)) i s) β w) =ᶠ[nhds z]
        fun w ↦ wirtingerCoordDeriv
          (fun s' ↦ conjWirtingerCoordDeriv
            (fun w' ↦ (Real.log (g w' s').det.re : ℂ)) β w) i s :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
        conjWirtinger_prod_comm (F := fun w' s' ↦ (Real.log (g w' s').det.re : ℂ))
          hU hV (hlog.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) hw hs β i
    rw [← conjWirtingerCoordDeriv_congr_of_eventuallyEq hev1 β,
      ← conjWirtingerCoordDeriv_congr_of_eventuallyEq hev2 δ]
    exact conjWirtinger_conjWirtinger_comm hU
      ((contDiffOn_fiber_of_prod
        (contDiffOn_wirtingerCoordDeriv_snd
          (F := fun w' s' ↦ (Real.log (g w' s').det.re : ℂ)) (k := ∞) hU hV
          (hlog.of_le (by norm_num : (∞ : ℕ∞ω) + 1 ≤ ∞)) i) hs).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ ∞)) hz β δ
  rw [hm_symm]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [conjWirtinger_metric_symm hg hz hs α δ β]

private lemma hasFDerivAt_det_one_add {n : ℕ} :
    HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (1 + X).det)
      (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap 0 := by
  have hleib : (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (1 + X).det) =
      fun X ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + X (σ i) i) := by
    ext X; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hleib]
  have hterm (σ : Equiv.Perm (Fin n)) :
      HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + X (σ i) i))
        (if σ = 1 then (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap else 0) 0 := by
    have hproj (i : Fin n) :
        HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦
            (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + X (σ i) i)
          (matEntryCLMC (σ i) i) 0 := by
      have h := (hasFDerivAt_const ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) 0).fun_add
        (matEntryCLMC (σ i) i).hasFDerivAt
      exact h.congr_fderiv (zero_add _)
    refine (HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
      (fun i _ ↦ hproj i)).congr_fderiv ?_
    ext H
    rw [FunLike.coe_sum, Finset.sum_apply]
    split_ifs with hσ
    · subst hσ
      change (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, ((1 : Matrix (Fin n) (Fin n) ℂ) j j + 0)) * H i i) =
        ∑ i : Fin n, H i i
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.one_apply_eq, add_zero, Finset.prod_const_one, one_mul]
    · change (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ j) j + 0)) * H (σ i) i) = 0
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ∃ j : Fin n, σ j ≠ j := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨j, hj⟩ := hne
      have h2 : ∃ k ∈ Finset.univ.erase i, σ k ≠ k := by
        by_cases hji : j = i
        · refine ⟨σ j, Finset.mem_erase.mpr ⟨hji ▸ hj, Finset.mem_univ _⟩, ?_⟩
          intro heq; exact hj (σ.injective heq)
        · exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hj⟩
      obtain ⟨k, hk, hσk⟩ := h2
      have hzero : ∏ l ∈ Finset.univ.erase i,
          ((1 : Matrix (Fin n) (Fin n) ℂ) (σ l) l + 0) = 0 :=
        Finset.prod_eq_zero hk (by rw [Matrix.one_apply_ne hσk, add_zero])
      rw [hzero, zero_mul]
  refine (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun σ _ ↦ (hterm σ).const_mul (Equiv.Perm.sign σ : ℂ)).congr_fderiv ?_
  ext H
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [↓reduceIte, map_one, Units.val_one, Int.cast_one]
    change (1 : ℂ) * H.trace = H.trace; exact one_mul _
  · intro σ _ hσ
    simp only [hσ, ↓reduceIte]
    change (Equiv.Perm.sign σ : ℂ) * (0 : ℂ) = 0; exact mul_zero _
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma fderiv_det_apply {m n : ℕ} {A : (Fin m → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin m → ℂ} (hA : DifferentiableAt ℝ A z) (hunit : IsUnit (A z).det)
    (v : Fin m → ℂ) :
    fderiv ℝ (fun w ↦ (A w).det) z v =
      (A z).det * ((A z)⁻¹ * fderiv ℝ A z v).trace := by
  have hmul : (fun w ↦ (A w).det) =
      fun w ↦ (A z).det * (1 + (A z)⁻¹ * (A w - A z)).det := by
    ext w
    rw [← Matrix.det_mul, mul_add, mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit,
      one_mul, add_sub_cancel]
  let Linv : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.mulLeft ℂ (A z)⁻¹).toContinuousLinearMap.restrictScalars ℝ
  have hinner : HasFDerivAt (fun w ↦ (A z)⁻¹ * (A w - A z))
      (Linv.comp (fderiv ℝ A z)) z :=
    Linv.hasFDerivAt.comp z (hA.hasFDerivAt.sub_const (A z))
  have h0 : (A z)⁻¹ * (A z - A z) = 0 := by simp
  have h1 : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (1 + X).det)
      ((Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)
      ((A z)⁻¹ * (A z - A z)) := by
    rw [h0]; exact (hasFDerivAt_det_one_add (n := n)).restrictScalars ℝ
  have hcomp := h1.comp z hinner
  have hfderiv : fderiv ℝ (fun w ↦ (A w).det) z =
      ((ContinuousLinearMap.lsmul ℂ ℂ (A z).det).restrictScalars ℝ).comp
        (((Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ).comp
          (Linv.comp (fderiv ℝ A z))) := by
    rw [hmul]
    exact (((ContinuousLinearMap.lsmul ℂ ℂ (A z).det).restrictScalars ℝ).hasFDerivAt.comp z
      hcomp).fderiv
  rw [hfderiv]; simp [Linv]

private lemma wirtinger_det_eq_sum {m n : ℕ} {A : (Fin m → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin m → ℂ} (hA : DifferentiableAt ℝ A z) (hunit : IsUnit (A z).det) (α : Fin m) :
    wirtingerCoordDeriv (fun w ↦ (A w).det) α z =
      (A z).det * ∑ γ : Fin n, ∑ β : Fin n,
        invMetric (A z) β γ * wirtingerCoordDeriv (fun w ↦ A w γ β) α z := by
  have hdet_diff : DifferentiableAt ℝ (fun w ↦ (A w).det) z :=
    (contDiff_det.differentiable (by simp)).differentiableAt.comp (𝕜 := ℝ) z hA
  have hentry (i j : Fin n) (v : Fin m → ℂ) :
      fderiv ℝ (fun w ↦ A w i j) z v = (fderiv ℝ A z v) i j :=
    congrArg (fun L : (Fin m → ℂ) →L[ℝ] ℂ ↦ L v)
      ((matEntryCLM i j).hasFDerivAt.comp z hA.hasFDerivAt).fderiv
  have hAij (i j : Fin n) : DifferentiableAt ℝ (fun w ↦ A w i j) z :=
    (matEntryCLM i j).differentiableAt.comp (𝕜 := ℝ) z hA
  rw [wirtingerCoordDeriv_eq_fderiv hdet_diff,
    fderiv_det_apply hA hunit (Pi.single α (1 : ℂ)),
    fderiv_det_apply hA hunit (Pi.single α Complex.I)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, wirtingerCoordDeriv_eq_fderiv (hAij _ _),
    hentry, invMetric]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring

private lemma wirtinger_log_det_re_fiber {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V) (α : Fin n) :
    wirtingerCoordDeriv (fun w ↦ (Real.log (g w s).det.re : ℂ)) α z =
      ∑ γ : Fin n, ∑ β : Fin n,
        invMetric (g z s) β γ * wirtingerCoordDeriv (fun w ↦ g w s γ β) α z := by
  have ⟨hU, _, hg_smooth, _, hg_pos, _, _⟩ := hg
  have hfib : DifferentiableAt ℝ (fun w ↦ g w s) z :=
    ((contDiffOn_fiber_mat hg_smooth hs).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdet_re : DifferentiableAt ℝ (fun w ↦ (g w s).det.re) z :=
    Complex.reCLM.differentiableAt.comp (𝕜 := ℝ) z
      ((contDiff_det.differentiable (by simp)).differentiableAt.comp (𝕜 := ℝ) z hfib)
  have hpos := posDef_det_re_pos (hg_pos z hz s hs)
  have hunit := posDef_isUnit_det (hg_pos z hz s hs)
  rw [wirtingerCoordDeriv_ofReal_log hdet_re hpos α]
  have hev : (fun w ↦ ((g w s).det.re : ℂ)) =ᶠ[nhds z] fun w ↦ (g w s).det :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ posDef_det_re_ofReal (hg_pos w hw s hs)
  rw [wirtingerCoordDeriv_congr_of_eventuallyEq hev α, wirtinger_det_eq_sum hfib hunit α,
    posDef_det_re_ofReal (hg_pos z hz s hs), ← mul_assoc, inv_mul_cancel₀ hunit.ne_zero, one_mul]

private lemma wirtinger_log_det_re_base {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V) (i : Fin N) :
    wirtingerCoordDeriv (fun s' ↦ (Real.log (g z s').det.re : ℂ)) i s =
      ∑ γ : Fin n, ∑ β : Fin n,
        invMetric (g z s) β γ * wirtingerCoordDeriv (fun s' ↦ g z s' γ β) i s := by
  have ⟨_, hV, hg_smooth, _, hg_pos, _, _⟩ := hg
  have hbase : DifferentiableAt ℝ (fun s' ↦ g z s') s := by
    have hmap : MapsTo (fun s' : Fin N → ℂ ↦ (z, s')) V (U ×ˢ V) := fun s' hs' ↦ ⟨hz, hs'⟩
    exact ((hg_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap).contDiffAt
      (hV.mem_nhds hs)).differentiableAt (by simp)
  have hdet_re : DifferentiableAt ℝ (fun s' ↦ (g z s').det.re) s :=
    Complex.reCLM.differentiableAt.comp (𝕜 := ℝ) s
      ((contDiff_det.differentiable (by simp)).differentiableAt.comp (𝕜 := ℝ) s hbase)
  have hpos := posDef_det_re_pos (hg_pos z hz s hs)
  have hunit := posDef_isUnit_det (hg_pos z hz s hs)
  rw [wirtingerCoordDeriv_ofReal_log hdet_re hpos i]
  have hev : (fun s' ↦ ((g z s').det.re : ℂ)) =ᶠ[nhds s] fun s' ↦ (g z s').det :=
    Filter.eventually_of_mem (hV.mem_nhds hs) fun s' hs' ↦ posDef_det_re_ofReal (hg_pos z hz s' hs')
  rw [wirtingerCoordDeriv_congr_of_eventuallyEq hev i, wirtinger_det_eq_sum hbase hunit i,
    posDef_det_re_ofReal (hg_pos z hz s hs), ← mul_assoc, inv_mul_cancel₀ hunit.ne_zero, one_mul]

private lemma wirtinger_invMetric_fiber {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (β α γ : Fin n) :
    wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β α) γ z =
      -∑ μ : Fin n, ∑ ν : Fin n,
        invMetric (g z s) β μ * wirtingerCoordDeriv (fun w ↦ g w s μ ν) γ z *
          invMetric (g z s) ν α := by
  have ⟨hU, _, hg_smooth, _, hg_pos, _, _⟩ := hg
  have hfib : ContDiffOn ℝ ∞ (fun w ↦ g w s) U := contDiffOn_fiber_mat hg_smooth hs
  have hinv_diff (a b : Fin n) : DifferentiableAt ℝ (fun w ↦ invMetric (g w s) a b) z :=
    ((contDiffOn_invMetric_fiber hfib (fun w hw ↦ hg_pos w hw s hs) a b).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hg_diff (a b : Fin n) : DifferentiableAt ℝ (fun w ↦ g w s a b) z :=
    ((contDiffOn_fiber_entry hg_smooth hs a b).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hprod_eq (σ : Fin n) :
      (fun w ↦ ∑ ν : Fin n, invMetric (g w s) β ν * g w s ν σ) =ᶠ[nhds z]
        fun _ ↦ (if β = σ then (1 : ℂ) else 0) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
      sum_invMetric_mul_metric (hg_pos w hw s hs) β σ
  have hd (σ : Fin n) :
      wirtingerCoordDeriv (fun w ↦ ∑ ν : Fin n, invMetric (g w s) β ν * g w s ν σ) γ z = 0 := by
    rw [wirtingerCoordDeriv_congr_of_eventuallyEq (hprod_eq σ) γ, wirtingerCoordDeriv_const]
  have hd_expand (σ : Fin n) :
      ∑ ν : Fin n, (wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β ν) γ z * g z s ν σ +
        invMetric (g z s) β ν * wirtingerCoordDeriv (fun w ↦ g w s ν σ) γ z) = 0 := by
    have h := hd σ
    rw [wirtingerCoordDeriv_sum Finset.univ
      (fun ν _ ↦ (hinv_diff β ν).fun_mul (hg_diff ν σ)) γ] at h
    simpa only [wirtingerCoordDeriv_mul (hinv_diff β _) (hg_diff _ σ) γ] using h
  have htot : ∑ σ : Fin n, (∑ ν : Fin n,
      (wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β ν) γ z * g z s ν σ +
        invMetric (g z s) β ν * wirtingerCoordDeriv (fun w ↦ g w s ν σ) γ z)) *
      invMetric (g z s) σ α = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ by rw [hd_expand σ, zero_mul]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib] at htot
  have h1 : ∑ σ : Fin n, ∑ ν : Fin n,
      wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β ν) γ z * g z s ν σ *
        invMetric (g z s) σ α =
      wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β α) γ z := by
    rw [Finset.sum_comm]
    have hinner (ν : Fin n) :
        ∑ σ : Fin n, wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β ν) γ z * g z s ν σ *
          invMetric (g z s) σ α =
          wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β ν) γ z *
            (if ν = α then 1 else 0) := by
      calc ∑ σ : Fin n, wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β ν) γ z * g z s ν σ *
            invMetric (g z s) σ α
          = wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β ν) γ z *
              ∑ σ : Fin n, g z s ν σ * invMetric (g z s) σ α := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ by ring
        _ = wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β ν) γ z *
              (if ν = α then 1 else 0) := by
                rw [sum_metric_mul_invMetric (hg_pos z hz s hs) ν α]
    simp only [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∑ σ : Fin n, ∑ ν : Fin n,
      invMetric (g z s) β ν * wirtingerCoordDeriv (fun w ↦ g w s ν σ) γ z *
        invMetric (g z s) σ α =
      ∑ μ : Fin n, ∑ ν : Fin n,
        invMetric (g z s) β μ * wirtingerCoordDeriv (fun w ↦ g w s μ ν) γ z *
          invMetric (g z s) ν α := by
    rw [Finset.sum_comm]
  rw [h1, h2] at htot; linear_combination htot

private lemma wirtinger_mixedMetricComp_eq_wirtinger_metric {n N : ℕ}
    {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (i : Fin N) (α β : Fin n) :
    wirtingerCoordDeriv (fun w ↦ mixedMetricComp g i β w s) α z =
      wirtingerCoordDeriv (fun s' ↦ g z s' α β) i s := by
  have ⟨hU, hV, hg_smooth, _, hg_pos, _, hg_ke⟩ := hg
  have hlog := contDiffOn_log_det_re_prod hg_smooth hg_pos
  simp only [mixedMetricComp]
  rw [wirtinger_prod_comm
    (F := fun w s' ↦ conjWirtingerCoordDeriv (fun w' ↦ (Real.log (g w' s').det.re : ℂ)) β w)
    hU hV (contDiffOn_conjWirtingerCoordDeriv_fst
      (F := fun w' s' ↦ (Real.log (g w' s').det.re : ℂ)) (k := 2) hU hV
      (hlog.of_le (by norm_num : (2 : ℕ∞ω) + 1 ≤ ∞)) β) hz hs α i]
  refine wirtingerCoordDeriv_congr_of_eventuallyEq ?_ i
  refine Filter.eventually_of_mem (hV.mem_nhds hs) fun s' hs' ↦ hg_ke z hz s' hs' α β

private lemma div_siuHorizontalLiftCoeff {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V) (i : Fin N) :
    ∑ α : Fin n, wirtingerCoordDeriv (fun w ↦ siuHorizontalLiftCoeff g i α w s) α z +
      ∑ α : Fin n, siuHorizontalLiftCoeff g i α z s *
        wirtingerCoordDeriv (fun w ↦ (Real.log (g w s).det.re : ℂ)) α z +
      wirtingerCoordDeriv (fun s' ↦ (Real.log (g z s').det.re : ℂ)) i s = 0 := by
  have ⟨hU, hV, hg_smooth, _, hg_pos, hg_kahler, _⟩ := hg
  have hfib : ContDiffOn ℝ ∞ (fun w ↦ g w s) U := contDiffOn_fiber_mat hg_smooth hs
  have hinv_diff (β α : Fin n) : DifferentiableAt ℝ (fun w ↦ invMetric (g w s) β α) z :=
    ((contDiffOn_invMetric_fiber hfib (fun w hw ↦ hg_pos w hw s hs) β α).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hm_diff (β : Fin n) : DifferentiableAt ℝ (fun w ↦ mixedMetricComp g i β w s) z :=
    ((contDiffOn_mixedMetricComp_fiber hU hV hg_smooth hg_pos i β hs).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have ha_deriv (α : Fin n) :
      wirtingerCoordDeriv (fun w ↦ siuHorizontalLiftCoeff g i α w s) α z =
        -∑ β : Fin n,
          (wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β α) α z *
              mixedMetricComp g i β z s +
            invMetric (g z s) β α *
              wirtingerCoordDeriv (fun w ↦ mixedMetricComp g i β w s) α z) := by
    simp only [siuHorizontalLiftCoeff]
    rw [wirtingerCoordDeriv_neg
        (DifferentiableAt.fun_sum fun β _ ↦ (hinv_diff β α).fun_mul (hm_diff β)) α,
      wirtingerCoordDeriv_sum Finset.univ (fun β _ ↦ (hinv_diff β α).fun_mul (hm_diff β)) α]
    simp only [wirtingerCoordDeriv_mul (hinv_diff _ α) (hm_diff _) α]
  have hterm1 :
      -∑ α : Fin n, ∑ β : Fin n,
        wirtingerCoordDeriv (fun w ↦ invMetric (g w s) β α) α z * mixedMetricComp g i β z s =
        -∑ α : Fin n, siuHorizontalLiftCoeff g i α z s *
          wirtingerCoordDeriv (fun w ↦ (Real.log (g w s).det.re : ℂ)) α z := by
    simp only [wirtinger_invMetric_fiber hg hz hs, wirtinger_log_det_re_fiber hg hz hs,
      siuHorizontalLiftCoeff, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul,
      Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun α _ ↦ (sum3_rot _).trans (sum3_rot _)) ?_
    rw [sum4_swap13]
    refine Eq.trans ((sum3_rot _).trans (sum3_rot _)) ?_
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hg_kahler z hz s hs μ α β]; ring
  have hterm2 :
      -∑ α : Fin n, ∑ β : Fin n,
        invMetric (g z s) β α * wirtingerCoordDeriv (fun w ↦ mixedMetricComp g i β w s) α z =
        -wirtingerCoordDeriv (fun s' ↦ (Real.log (g z s').det.re : ℂ)) i s := by
    simp only [wirtinger_mixedMetricComp_eq_wirtinger_metric hg hz hs,
      wirtinger_log_det_re_base hg hz hs]
  simp only [ha_deriv, Finset.sum_add_distrib, neg_add_rev, Finset.sum_neg_distrib]
  rw [show (-∑ x : Fin n, ∑ x_1 : Fin n,
      invMetric (g z s) x_1 x * wirtingerCoordDeriv (fun w ↦ mixedMetricComp g i x_1 w s) x z +
      -∑ x : Fin n, ∑ x_1 : Fin n,
      wirtingerCoordDeriv (fun w ↦ invMetric (g w s) x_1 x) x z * mixedMetricComp g i x_1 z s) =
      (-∑ x : Fin n, ∑ x_1 : Fin n,
        wirtingerCoordDeriv (fun w ↦ invMetric (g w s) x_1 x) x z * mixedMetricComp g i x_1 z s) +
      (-∑ x : Fin n, ∑ x_1 : Fin n,
        invMetric (g z s) x_1 x * wirtingerCoordDeriv (fun w ↦ mixedMetricComp g i x_1 w s) x z)
      from add_comm _ _, hterm1, hterm2]
  ring

private lemma wirtinger_ksTensorLowered {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (i : Fin N) (β η γ : Fin n) :
    wirtingerCoordDeriv (fun w ↦ ksTensorLowered g i β η w s) γ z =
      ∑ α : Fin n, g z s α η *
        (wirtingerCoordDeriv (fun w ↦ ksTensor g i α β w s) γ z +
          ∑ σ : Fin n, kahlerChristoffel g α γ σ z s * ksTensor g i σ β z s) := by
  have ⟨hU, hV, hg_smooth, _, hg_pos, hg_kahler, _⟩ := hg
  have hg_diff (a b : Fin n) : DifferentiableAt ℝ (fun w ↦ g w s a b) z :=
    ((contDiffOn_fiber_entry hg_smooth hs a b).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)
  have hks_diff (a b : Fin n) : DifferentiableAt ℝ (fun w ↦ ksTensor g i a b w s) z := by
    have ha := contDiffOn_siuHorizontalLiftCoeff_fiber hU hV hg_smooth hg_pos i a hs
    exact ((contDiffOn_conjWirtingerCoordDeriv (k := ∞) ha hU b).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  simp only [ksTensorLowered]
  rw [wirtingerCoordDeriv_sum Finset.univ
    (fun α _ ↦ (hg_diff α η).fun_mul (hks_diff α β)) γ]
  simp only [wirtingerCoordDeriv_mul (hg_diff _ η) (hks_diff _ β) γ,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  simp only [kahlerChristoffel, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_comm]
  have hx :
      (∑ x : Fin n, ∑ α : Fin n,
        g z s α η * ((invMetric (g z s) x α * wirtingerCoordDeriv (fun w ↦ g w s γ x) σ z) *
          ksTensor g i σ β z s)) =
      wirtingerCoordDeriv (fun w ↦ g w s γ η) σ z * ksTensor g i σ β z s := by
    have hinner (x : Fin n) :
        ∑ α : Fin n,
          g z s α η * ((invMetric (g z s) x α * wirtingerCoordDeriv (fun w ↦ g w s γ x) σ z) *
            ksTensor g i σ β z s) =
          (if x = η then 1 else 0) *
            wirtingerCoordDeriv (fun w ↦ g w s γ x) σ z * ksTensor g i σ β z s := by
      calc ∑ α : Fin n,
            g z s α η * ((invMetric (g z s) x α * wirtingerCoordDeriv (fun w ↦ g w s γ x) σ z) *
              ksTensor g i σ β z s)
          = (∑ α : Fin n, invMetric (g z s) x α * g z s α η) *
              wirtingerCoordDeriv (fun w ↦ g w s γ x) σ z * ksTensor g i σ β z s := by
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun α _ ↦ by ring
        _ = (if x = η then 1 else 0) *
              wirtingerCoordDeriv (fun w ↦ g w s γ x) σ z * ksTensor g i σ β z s := by
                rw [sum_invMetric_mul_metric (hg_pos z hz s hs) x η]
    simp only [hinner]
    simp [ite_mul, one_mul, zero_mul]
  rw [hx, hg_kahler z hz s hs γ η σ]

/-- Harmonicity (divergence-freeness) of Siu's Kodaira–Spencer tensor on Kähler–Einstein fibers:
`∑_{γ, β} g^{\bar β γ} ∇_γ A_{i \bar β}^α = 0`. -/
theorem ksTensor_div_free {n N : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin N → ℂ)}
    {g : (Fin n → ℂ) → (Fin N → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : IsKahlerEinsteinCoordFamily U V g)
    {z : Fin n → ℂ} (hz : z ∈ U) {s : Fin N → ℂ} (hs : s ∈ V)
    (i : Fin N) (α : Fin n) :
    ∑ γ : Fin n, ∑ β : Fin n, invMetric (g z s) β γ *
      (wirtingerCoordDeriv (fun w ↦ ksTensor g i α β w s) γ z +
        ∑ σ : Fin n, kahlerChristoffel g α γ σ z s * ksTensor g i σ β z s) = 0 := by
  have ⟨hU, hV, hg_smooth, _, hg_pos, hg_kahler, hg_ke⟩ := hg
  have hlog := contDiffOn_log_det_re_prod hg_smooth hg_pos
  have ha_smooth (μ : Fin n) : ContDiffOn ℝ ∞ (fun w ↦ siuHorizontalLiftCoeff g i μ w s) U :=
    contDiffOn_siuHorizontalLiftCoeff_fiber hU hV hg_smooth hg_pos i μ hs
  have h_lower_div (η : Fin n) :
      ∑ γ : Fin n, ∑ β : Fin n, invMetric (g z s) β γ *
        wirtingerCoordDeriv (fun w ↦ ksTensorLowered g i β η w s) γ z = 0 := by
    have h1 (γ β : Fin n) :
        wirtingerCoordDeriv (fun w ↦ ksTensorLowered g i β η w s) γ z =
          wirtingerCoordDeriv (fun w ↦ ksTensorLowered g i η β w s) γ z :=
      wirtingerCoordDeriv_congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦
          ksTensor_lowered_symm hg hw hs i β η) γ
    simp only [h1]
    have h2 (γ β : Fin n) :
        wirtingerCoordDeriv (fun w ↦ ksTensorLowered g i η β w s) γ z =
          ∑ μ : Fin n,
            (wirtingerCoordDeriv (fun w ↦ g w s μ β) γ z * ksTensor g i μ η z s +
              g z s μ β * wirtingerCoordDeriv (fun w ↦ ksTensor g i μ η w s) γ z) := by
      have hg_d (μ : Fin n) : DifferentiableAt ℝ (fun w ↦ g w s μ β) z :=
        ((contDiffOn_fiber_entry hg_smooth hs μ β).contDiffAt (hU.mem_nhds hz)).differentiableAt
          (by simp)
      have hks_d (μ : Fin n) : DifferentiableAt ℝ (fun w ↦ ksTensor g i μ η w s) z :=
        ((contDiffOn_conjWirtingerCoordDeriv (k := ∞) (ha_smooth μ) hU η).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by simp)
      simp only [ksTensorLowered]
      rw [wirtingerCoordDeriv_sum Finset.univ (fun μ _ ↦ (hg_d μ).fun_mul (hks_d μ)) γ]
      simp only [wirtingerCoordDeriv_mul (hg_d _) (hks_d _) γ]
    simp only [h2, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hpartA :
        ∑ γ : Fin n, ∑ β : Fin n, ∑ μ : Fin n,
          invMetric (g z s) β γ *
            (wirtingerCoordDeriv (fun w ↦ g w s μ β) γ z * ksTensor g i μ η z s) =
          ∑ μ : Fin n, ksTensor g i μ η z s *
            wirtingerCoordDeriv (fun w ↦ (Real.log (g w s).det.re : ℂ)) μ z := by
      simp only [wirtinger_log_det_re_fiber hg hz hs, Finset.mul_sum]
      rw [sum3_rot]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun γ _ ↦
        Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hg_kahler z hz s hs μ β γ]; ring
    have hpartB :
        ∑ γ : Fin n, ∑ β : Fin n, ∑ μ : Fin n,
          invMetric (g z s) β γ *
            (g z s μ β * wirtingerCoordDeriv (fun w ↦ ksTensor g i μ η w s) γ z) =
          ∑ μ : Fin n, conjWirtingerCoordDeriv
            (fun w ↦ wirtingerCoordDeriv (fun w' ↦ siuHorizontalLiftCoeff g i μ w' s) μ w) η z := by
      rw [sum3_rot]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hinner :
          ∑ γ : Fin n, ∑ β : Fin n,
            invMetric (g z s) β γ *
              (g z s μ β * wirtingerCoordDeriv (fun w ↦ ksTensor g i μ η w s) γ z) =
            wirtingerCoordDeriv (fun w ↦ ksTensor g i μ η w s) μ z := by
        have hswap :
            ∑ γ : Fin n, ∑ β : Fin n,
              invMetric (g z s) β γ *
                (g z s μ β * wirtingerCoordDeriv (fun w ↦ ksTensor g i μ η w s) γ z) =
            ∑ γ : Fin n, (∑ β : Fin n, g z s μ β * invMetric (g z s) β γ) *
              wirtingerCoordDeriv (fun w ↦ ksTensor g i μ η w s) γ z := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ ↦ by ring
        rw [hswap]
        simp [sum_metric_mul_invMetric (hg_pos z hz s hs) μ]
      rw [hinner]
      exact wirtinger_conjWirtinger_comm hU
        ((ha_smooth μ).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) hz μ η
    rw [hpartA, hpartB]
    have hlog_fib_smooth : ContDiffOn ℝ ∞ (fun w ↦ (Real.log (g w s).det.re : ℂ)) U :=
      contDiffOn_fiber_of_prod (F := fun w s' ↦ (Real.log (g w s').det.re : ℂ)) hlog hs
    have hlog_base_fib := contDiffOn_fiber_of_prod
      (F := fun w' ↦ wirtingerCoordDeriv
        (fun s' ↦ (Real.log (g w' s').det.re : ℂ)) i)
      (contDiffOn_wirtingerCoordDeriv_snd
        (F := fun w' s' ↦ (Real.log (g w' s').det.re : ℂ)) (k := ∞) hU hV
        (hlog.of_le (by norm_num : (∞ : ℕ∞ω) + 1 ≤ ∞)) i) hs
    have ha_d (μ : Fin n) : DifferentiableAt ℝ (fun w ↦ siuHorizontalLiftCoeff g i μ w s) z :=
      ((ha_smooth μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hlog_d (μ : Fin n) :
        DifferentiableAt ℝ
          (fun w ↦ wirtingerCoordDeriv (fun w' ↦ (Real.log (g w' s).det.re : ℂ)) μ w) z :=
      ((contDiffOn_wirtingerCoordDeriv (k := ∞) hlog_fib_smooth hU μ).contDiffAt
        (hU.mem_nhds hz)).differentiableAt (by simp)
    have hdiv_w :
        (fun w ↦ ∑ μ : Fin n, wirtingerCoordDeriv (fun w' ↦ siuHorizontalLiftCoeff g i μ w' s) μ w +
          ∑ μ : Fin n, siuHorizontalLiftCoeff g i μ w s *
            wirtingerCoordDeriv (fun w' ↦ (Real.log (g w' s).det.re : ℂ)) μ w) =ᶠ[nhds z]
        fun w ↦ -wirtingerCoordDeriv (fun s' ↦ (Real.log (g w s').det.re : ℂ)) i s := by
      refine Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ?_
      have hd := div_siuHorizontalLiftCoeff hg hw hs i; linear_combination hd
    have hdiff_lhs :
        conjWirtingerCoordDeriv
          (fun w ↦
            ∑ μ : Fin n, wirtingerCoordDeriv (fun w' ↦ siuHorizontalLiftCoeff g i μ w' s) μ w +
            ∑ μ : Fin n, siuHorizontalLiftCoeff g i μ w s *
              wirtingerCoordDeriv (fun w' ↦ (Real.log (g w' s).det.re : ℂ)) μ w) η z =
        conjWirtingerCoordDeriv
          (fun w ↦ -wirtingerCoordDeriv (fun s' ↦ (Real.log (g w s').det.re : ℂ)) i s) η z :=
      conjWirtingerCoordDeriv_congr_of_eventuallyEq hdiv_w η
    have hda_sum : DifferentiableAt ℝ
        (fun w ↦ ∑ μ : Fin n,
          wirtingerCoordDeriv (fun w' ↦ siuHorizontalLiftCoeff g i μ w' s) μ w) z :=
      DifferentiableAt.fun_sum fun μ _ ↦
        ((contDiffOn_wirtingerCoordDeriv (k := ∞) (ha_smooth μ) hU μ).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by simp)
    have hdalog_sum : DifferentiableAt ℝ
        (fun w ↦ ∑ μ : Fin n, siuHorizontalLiftCoeff g i μ w s *
          wirtingerCoordDeriv (fun w' ↦ (Real.log (g w' s).det.re : ℂ)) μ w) z :=
      DifferentiableAt.fun_sum fun μ _ ↦ (ha_d μ).fun_mul (hlog_d μ)
    have hke_comm (x : Fin n) :
        conjWirtingerCoordDeriv
          (fun w ↦ wirtingerCoordDeriv
            (fun w' ↦ (Real.log (g w' s).det.re : ℂ)) x w) η z = g z s x η :=
      (wirtinger_conjWirtinger_comm hU
        (hlog_fib_smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) hz x η).symm.trans
        (hg_ke z hz s hs x η)
    rw [conjWirtingerCoordDeriv_add hda_sum hdalog_sum η,
      conjWirtingerCoordDeriv_sum Finset.univ
        (fun μ _ ↦ ((contDiffOn_wirtingerCoordDeriv (k := ∞) (ha_smooth μ) hU μ).contDiffAt
          (hU.mem_nhds hz)).differentiableAt (by simp)) η,
      conjWirtingerCoordDeriv_sum Finset.univ (fun μ _ ↦ (ha_d μ).fun_mul (hlog_d μ)) η,
      conjWirtingerCoordDeriv_neg
        ((hlog_base_fib.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) η] at hdiff_lhs
    simp only [conjWirtingerCoordDeriv_mul (ha_d _) (hlog_d _) η,
      hke_comm, Finset.sum_add_distrib] at hdiff_lhs
    have horth := siuHorizontalLift_orthog hg hz hs i η
    have hrhs : conjWirtingerCoordDeriv
        (fun w ↦ wirtingerCoordDeriv (fun s' ↦ (Real.log (g w s').det.re : ℂ)) i s) η z =
        mixedMetricComp g i η z s :=
      conjWirtinger_prod_comm hU hV (hlog.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)) hz hs η i
    rw [hrhs] at hdiff_lhs
    simp only [ksTensor]
    linear_combination hdiff_lhs - horth
  have hcomb :
      ∑ η : Fin n,
        (∑ γ : Fin n, ∑ β : Fin n, invMetric (g z s) β γ *
          wirtingerCoordDeriv (fun w ↦ ksTensorLowered g i β η w s) γ z) *
        invMetric (g z s) η α = 0 :=
    Finset.sum_eq_zero fun η _ ↦ by rw [h_lower_div η, zero_mul]
  simp only [wirtinger_ksTensorLowered hg hz hs, Finset.sum_mul, Finset.mul_sum] at hcomb
  rw [Finset.sum_comm] at hcomb
  refine Eq.trans ?_ hcomb
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  calc ∑ β : Fin n, invMetric (g z s) β γ *
        (wirtingerCoordDeriv (fun w ↦ ksTensor g i α β w s) γ z +
          ∑ σ : Fin n, kahlerChristoffel g α γ σ z s * ksTensor g i σ β z s)
      = ∑ β : Fin n, ∑ μ : Fin n,
          (∑ η : Fin n, g z s μ η * invMetric (g z s) η α) *
            (invMetric (g z s) β γ *
              (wirtingerCoordDeriv (fun w ↦ ksTensor g i μ β w s) γ z +
                ∑ σ : Fin n, kahlerChristoffel g μ γ σ z s * ksTensor g i σ β z s)) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [sum_metric_mul_invMetric (hg_pos z hz s hs) _ α, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = ∑ η : Fin n, ∑ β : Fin n, ∑ μ : Fin n,
          invMetric (g z s) β γ * (g z s μ η *
            (wirtingerCoordDeriv (fun w ↦ ksTensor g i μ β w s) γ z +
              ∑ σ : Fin n, kahlerChristoffel g μ γ σ z s * ksTensor g i σ β z s)) *
            invMetric (g z s) η α := by
          simp only [Finset.sum_mul]
          rw [sum3_rot]
          refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun β _ ↦
            Finset.sum_congr rfl fun μ _ ↦ by ring

end KahlerEinsteinFamily

end ComplexGeometry
