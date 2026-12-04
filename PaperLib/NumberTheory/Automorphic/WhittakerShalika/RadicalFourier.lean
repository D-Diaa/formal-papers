/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Mirabolic Radical Fourier Operators and Right-Coset Tower Fibrations

Following Shalika (1974, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. 100,
171--193) and Piatetski-Shapiro (1979, *Multiplicity one theorems*, Proc. Sympos. Pure Math. 33.1,
209--212), this module develops the measure-theoretic inductive mirabolic radical Fourier unfolding
step (`Automorphic.CuspidalUnfolding.MirabolicFourierStep`), left-radical character equivariance,
Levi covariance, mirabolic invariance of the generic step coefficient, unconditional transitivity of
$\mathrm{GL}_{m+1}(F)$ on nonzero dual vectors $F^{m+1} \setminus \{0\}$, single-step mirabolic
Fourier unfolding (`HasSum` and `tsum`), and the exact group-theoretic right-coset tower bijection
(`Automorphic.CuspidalUnfolding.cosetTowerEquiv`) specialized to upper-triangular unipotent
subgroups $U_{m+1}(R) \le P_{m+1}(R) \le \mathrm{GL}_{m+1}(R)$.

## Main declarations

- `Automorphic.CuspidalUnfolding.MirabolicFourierStep`,
  `Automorphic.CuspidalUnfolding.radicalFourierCoeff`,
  `Automorphic.CuspidalUnfolding.stepGenericCoeff`,
  `Automorphic.CuspidalUnfolding.IsLeviInvariant`,
  `Automorphic.CuspidalUnfolding.IsRadicalCuspidal`,
  `Automorphic.CuspidalUnfolding.mirabolicSubgroup`
- `Automorphic.CuspidalUnfolding.radicalFourierCoeff_radTranslate`,
  `Automorphic.CuspidalUnfolding.radicalFourierCoeff_vecMul_eq_levi`,
  `Automorphic.CuspidalUnfolding.stepGenericCoeff_levi_mirabolic`,
  `Automorphic.CuspidalUnfolding.stepGenericCoeff_levi_eq_of_rightRel`,
  `Automorphic.CuspidalUnfolding.radicalFourierCoeff_zero_eq_zero_of_isCuspidal`
- `Automorphic.CuspidalUnfolding.exists_gl_vecMul_last_eq`,
  `Automorphic.CuspidalUnfolding.mirabolicRightCosetEquiv`,
  `Automorphic.CuspidalUnfolding.mirabolic_single_step_hasSum`,
  `Automorphic.CuspidalUnfolding.mirabolic_single_step_tsum`
- `Automorphic.CuspidalUnfolding.cosetTowerEquiv`,
  `Automorphic.CuspidalUnfolding.hasSum_unipotentCoset_of_tower`,
  `Automorphic.CuspidalUnfolding.upperUnipotentSubgroup`,
  `Automorphic.CuspidalUnfolding.glUnipotentCosetTowerEquiv`
-/

public section

open MeasureTheory Measure

namespace PaperLib.Automorphic.CuspidalUnfolding

/-! ### 1. Measure-Theoretic Mirabolic Radical Fourier Unfolding -/

private theorem star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]

private theorem vecMul_single_one {n : ℕ} {R : Type*} [CommRing R] (i : Fin n)
    (M : Matrix (Fin n) (Fin n) R) : Matrix.vecMul (Pi.single i 1) M = M i := by
  ext j
  simp [Matrix.vecMul]

/-- Structure capturing a single inductive rank-$(m + 1)$ mirabolic radical Fourier unfolding step
on an automorphic group carrier `G` over a commutative ring `R` (in particular any field `F`) with
compact abelian radical coordinate quotient `Q`. -/
structure MirabolicFourierStep (m : ℕ) (R G Q : Type*) [CommRing R] [Group G]
    [AddCommGroup Q] [MeasurableSpace Q] where
  /-- Embedding `γ ↦ diag(γ, 1)` of the rank-$(m + 1)$ Levi factor into `G`. -/
  levi : Matrix.GeneralLinearGroup (Fin (m + 1)) R →* G
  /-- Left translation action of the compact abelian radical quotient `Q^{m+1}` on `G`. -/
  radTranslate : (Fin (m + 1) → Q) → G → G
  /-- Linear action of `GL_{m+1}(R)` on the radical quotient `Q^{m+1}` by additive equivalences. -/
  radEquiv :
    Matrix.GeneralLinearGroup (Fin (m + 1)) R → (Fin (m + 1) → Q) ≃+ (Fin (m + 1) → Q)
  /-- Normalized Haar probability measure on `Q^{m+1}`. -/
  μ : Measure (Fin (m + 1) → Q)
  /-- The radical measure `μ` has total mass `1`. -/
  isProbabilityMeasure_μ : IsProbabilityMeasure μ
  /-- Right translation on `Q^{m+1}` is measurable. -/
  measurable_add_right : ∀ u : Fin (m + 1) → Q, Measurable (fun v ↦ v + u)
  /-- Right translation on `Q^{m+1}` preserves `μ`. -/
  measurePreserving_add_right :
    ∀ u : Fin (m + 1) → Q, MeasurePreserving (fun v ↦ v + u) μ μ
  /-- Every Levi automorphism `radEquiv γ` is measurable on `Q^{m+1}`. -/
  measurable_radEquiv :
    ∀ γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R, Measurable (radEquiv γ)
  /-- Every Levi automorphism `radEquiv γ` preserves the probability measure `μ`. -/
  measurePreserving_radEquiv :
    ∀ γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R, MeasurePreserving (radEquiv γ) μ μ
  /-- Trivial radical translation fixes every `g : G`. -/
  radTranslate_zero : ∀ g : G, radTranslate 0 g = g
  /-- Radical translation converts vector addition in `Q^{m+1}` into composition on `G`. -/
  radTranslate_add :
    ∀ (u v : Fin (m + 1) → Q) (g : G),
      radTranslate (u + v) g = radTranslate u (radTranslate v g)
  /-- Identity Levi matrix acts as the identity additive equivalence on `Q^{m+1}`. -/
  radEquiv_one : radEquiv 1 = AddEquiv.refl (Fin (m + 1) → Q)
  /-- Left-action functoriality `radEquiv (γ₁ * γ₂) v = radEquiv γ₁ (radEquiv γ₂ v)`. -/
  radEquiv_mul :
    ∀ γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) R,
      radEquiv (γ₁ * γ₂) = (radEquiv γ₂).trans (radEquiv γ₁)
  /-- Exact mirabolic commutation between `levi` and `radTranslate`. -/
  radTranslate_levi_comm :
    ∀ (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) (u : Fin (m + 1) → Q) (g : G),
      radTranslate (radEquiv γ u) (levi γ * g) = levi γ * radTranslate u g
  /-- Dual additive character pairing `ξ ↦ (v ↦ ψ(⟨ξ, v⟩))` into `ℂ`. -/
  charPair : (Fin (m + 1) → R) → (Fin (m + 1) → Q) → ℂ
  /-- Pairing at `ξ = 0` is identically `1`. -/
  charPair_zero_left : ∀ v : Fin (m + 1) → Q, charPair 0 v = 1
  /-- Each `v ↦ charPair ξ v` converts addition in `Q^{m+1}` into multiplication in `ℂ`. -/
  charPair_add_right :
    ∀ (ξ : Fin (m + 1) → R) (u v : Fin (m + 1) → Q),
      charPair ξ (u + v) = charPair ξ u * charPair ξ v
  /-- Every character value `charPair ξ v` lies on the complex unit circle. -/
  norm_charPair : ∀ (ξ : Fin (m + 1) → R) (v : Fin (m + 1) → Q), ‖charPair ξ v‖ = 1
  /-- Contragredient equivariance `charPair ξ (radEquiv γ v) = charPair (ξ ᵥ* γ) v`. -/
  charPair_radEquiv :
    ∀ (ξ : Fin (m + 1) → R) (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R)
      (v : Fin (m + 1) → Q),
      charPair ξ (radEquiv γ v) = charPair (Matrix.vecMul ξ γ.val) v

/-- The mirabolic subgroup $P_{m+1}(R) \le \mathrm{GL}_{m+1}(R)$ of invertible matrices whose bottom
row equals the standard covector $e_m = (0, \dots, 0, 1)$. -/
@[expose] def mirabolicSubgroup (m : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (m + 1)) R) where
  carrier := {p | Matrix.vecMul (Pi.single (Fin.last m) 1) p.val = Pi.single (Fin.last m) 1}
  one_mem' := by
    change Matrix.vecMul (Pi.single (Fin.last m) 1) 1 = Pi.single (Fin.last m) 1
    exact Matrix.vecMul_one _
  mul_mem' {p q} hp hq := by
    change Matrix.vecMul (Pi.single (Fin.last m) 1) (p.val * q.val) = _
    rw [← Matrix.vecMul_vecMul, hp, hq]
  inv_mem' {p} hp := by
    change Matrix.vecMul (Pi.single (Fin.last m) 1) (p⁻¹).val = Pi.single (Fin.last m) 1
    have h1 : Matrix.vecMul (Pi.single (Fin.last m) 1) (p.val * (p⁻¹).val) =
        Pi.single (Fin.last m) 1 := by
      rw [Units.mul_inv, Matrix.vecMul_one]
    rw [← Matrix.vecMul_vecMul, hp] at h1
    exact h1

/-- Definitional unfolding of `mirabolicSubgroup`. -/
theorem mirabolicSubgroup_def (m : ℕ) (R : Type*) [CommRing R] :
    (mirabolicSubgroup m R : Set (Matrix.GeneralLinearGroup (Fin (m + 1)) R)) =
      {p | Matrix.vecMul (Pi.single (Fin.last m) 1) p.val = Pi.single (Fin.last m) 1} := rfl

/-- Membership in `mirabolicSubgroup` is `e_m ᵥ* p.val = e_m`. -/
@[simp, grind =]
theorem mem_mirabolicSubgroup_iff {m : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (m + 1)) R} :
    p ∈ mirabolicSubgroup m R ↔
      Matrix.vecMul (Pi.single (Fin.last m) 1) p.val = Pi.single (Fin.last m) 1 := Iff.rfl

/-- Membership in `mirabolicSubgroup` equivalently states that row `Fin.last m` of `p` is `e_m`. -/
theorem mem_mirabolicSubgroup_iff_row_last {m : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (m + 1)) R} :
    p ∈ mirabolicSubgroup m R ↔ p.val (Fin.last m) = Pi.single (Fin.last m) 1 := by
  rw [mem_mirabolicSubgroup_iff, vecMul_single_one]

section MirabolicBasic

variable {m : ℕ} {R G Q : Type*} [CommRing R] [Group G] [AddCommGroup Q] [MeasurableSpace Q]

/-- Radical Fourier coefficient of `φ : G → ℂ` at dual vector `ξ : Fin (m + 1) → R`. -/
@[expose] noncomputable def radicalFourierCoeff (D : MirabolicFourierStep m R G Q) (φ : G → ℂ)
    (ξ : Fin (m + 1) → R) (g : G) : ℂ :=
  ∫ v, φ (D.radTranslate v g) * star (D.charPair ξ v) ∂D.μ

/-- Definitional unfolding of `radicalFourierCoeff`. -/
theorem radicalFourierCoeff_def (D : MirabolicFourierStep m R G Q) (φ : G → ℂ)
    (ξ : Fin (m + 1) → R) (g : G) :
    radicalFourierCoeff D φ ξ g = ∫ v, φ (D.radTranslate v g) * star (D.charPair ξ v) ∂D.μ := rfl

/-- Evaluation formula for `radicalFourierCoeff` at `ξ = 0`. -/
@[simp, grind =]
theorem radicalFourierCoeff_apply (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) (g : G) :
    radicalFourierCoeff D φ 0 g = ∫ v, φ (D.radTranslate v g) ∂D.μ := by
  simp [radicalFourierCoeff_def, D.charPair_zero_left]

/-- First-step generic Fourier coefficient at `e_m = Pi.single (Fin.last m) 1`. -/
@[expose]
noncomputable def stepGenericCoeff (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) (g : G) : ℂ :=
  radicalFourierCoeff D φ (Pi.single (Fin.last m) 1) g

/-- Definitional unfolding of `stepGenericCoeff`. -/
theorem stepGenericCoeff_def (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) (g : G) :
    stepGenericCoeff D φ g = radicalFourierCoeff D φ (Pi.single (Fin.last m) 1) g := rfl

/-- Integral evaluation formula for `stepGenericCoeff`. -/
@[simp, grind =]
theorem stepGenericCoeff_apply (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) (g : G) :
    stepGenericCoeff D φ g =
      ∫ v, φ (D.radTranslate v g) * star (D.charPair (Pi.single (Fin.last m) 1) v) ∂D.μ := rfl

/-- Left invariance of `φ : G → ℂ` under the embedded Levi subgroup `D.levi`. -/
@[expose] def IsLeviInvariant (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) : Prop :=
  ∀ (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) (g : G), φ (D.levi γ * g) = φ g

/-- Definitional unfolding of `IsLeviInvariant`. -/
theorem isLeviInvariant_def (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) :
    IsLeviInvariant D φ =
      ∀ (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) (g : G), φ (D.levi γ * g) = φ g := rfl

/-- Pointwise characterization of `IsLeviInvariant`. -/
@[grind =]
theorem isLeviInvariant_iff (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) :
    IsLeviInvariant D φ ↔
      ∀ (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) (g : G), φ (D.levi γ * g) = φ g :=
  Iff.rfl

/-- Every constant function on `G` is left-`levi`-invariant. -/
theorem isLeviInvariant_const (D : MirabolicFourierStep m R G Q) (c : ℂ) :
    IsLeviInvariant D (fun _ ↦ c) := fun _ _ ↦ rfl

/-- The zero function on `G` is left-`levi`-invariant. -/
theorem isLeviInvariant_zero (D : MirabolicFourierStep m R G Q) : IsLeviInvariant D 0 :=
  fun _ _ ↦ rfl

/-- Cuspidal constant-term vanishing along the unipotent radical quotient `Q^{m+1}`. -/
@[expose] def IsRadicalCuspidal (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) : Prop :=
  ∀ g : G, ∫ v, φ (D.radTranslate v g) ∂D.μ = 0

/-- Definitional unfolding of `IsRadicalCuspidal`. -/
theorem isRadicalCuspidal_def (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) :
    IsRadicalCuspidal D φ = ∀ g : G, ∫ v, φ (D.radTranslate v g) ∂D.μ = 0 := rfl

/-- Pointwise integral characterization of `IsRadicalCuspidal`. -/
@[grind =]
theorem isRadicalCuspidal_iff (D : MirabolicFourierStep m R G Q) (φ : G → ℂ) :
    IsRadicalCuspidal D φ ↔ ∀ g : G, ∫ v, φ (D.radTranslate v g) ∂D.μ = 0 := Iff.rfl

/-- The zero function satisfies radical cuspidal constant-term vanishing. -/
theorem isRadicalCuspidal_zero (D : MirabolicFourierStep m R G Q) : IsRadicalCuspidal D 0 := by
  intro g
  simp

/-- Inverse of `D.radEquiv γ` equals `D.radEquiv γ⁻¹`. -/
theorem radEquiv_symm_eq_inv (D : MirabolicFourierStep m R G Q)
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    (D.radEquiv γ).symm = D.radEquiv γ⁻¹ := by
  ext v i
  have hcomp : ((D.radEquiv γ⁻¹).trans (D.radEquiv γ)) v = v := by
    rw [← D.radEquiv_mul, mul_inv_cancel, D.radEquiv_one]
    rfl
  have heq : (D.radEquiv γ).symm ((D.radEquiv γ) ((D.radEquiv γ⁻¹) v)) = (D.radEquiv γ).symm v :=
    congrArg (D.radEquiv γ).symm hcomp
  rw [AddEquiv.symm_apply_apply] at heq
  exact congrFun heq.symm i

/-- Measurable equivalence on `Q^{m+1}` induced by `D.radEquiv γ`. -/
@[expose] def radMeasurableEquiv (D : MirabolicFourierStep m R G Q)
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    (Fin (m + 1) → Q) ≃ᵐ (Fin (m + 1) → Q) where
  toEquiv := (D.radEquiv γ).toEquiv
  measurable_toFun := D.measurable_radEquiv γ
  measurable_invFun := by
    change Measurable (D.radEquiv γ).symm
    rw [radEquiv_symm_eq_inv]
    exact D.measurable_radEquiv γ⁻¹

/-- Definitional unfolding of `radMeasurableEquiv`. -/
theorem radMeasurableEquiv_def (D : MirabolicFourierStep m R G Q)
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) (v : Fin (m + 1) → Q) :
    radMeasurableEquiv D γ v = D.radEquiv γ v := rfl

/-- Measurable equivalence on `Q^{m+1}` induced by right addition `v ↦ v + u`. -/
@[expose] def addRightMeasurableEquiv (D : MirabolicFourierStep m R G Q) (u : Fin (m + 1) → Q) :
    (Fin (m + 1) → Q) ≃ᵐ (Fin (m + 1) → Q) where
  toEquiv := Equiv.addRight u
  measurable_toFun := D.measurable_add_right u
  measurable_invFun := D.measurable_add_right (-u)

/-- Definitional unfolding of `addRightMeasurableEquiv`. -/
theorem addRightMeasurableEquiv_def (D : MirabolicFourierStep m R G Q)
    (u v : Fin (m + 1) → Q) : addRightMeasurableEquiv D u v = v + u := rfl

/-- Left-radical `(V, ψ)`-equivariance of `radicalFourierCoeff` from Haar translation invariance. -/
theorem radicalFourierCoeff_radTranslate (D : MirabolicFourierStep m R G Q)
    (φ : G → ℂ) (ξ : Fin (m + 1) → R) (u : Fin (m + 1) → Q) (g : G) :
    radicalFourierCoeff D φ ξ (D.radTranslate u g) =
      D.charPair ξ u * radicalFourierCoeff D φ ξ g := by
  rw [radicalFourierCoeff_def, radicalFourierCoeff_def]
  have hunit : star (D.charPair ξ u) * D.charPair ξ u = 1 :=
    star_mul_self_of_norm_eq_one (D.norm_charPair ξ u)
  have hpoint : ∀ v : Fin (m + 1) → Q,
      φ (D.radTranslate v (D.radTranslate u g)) * star (D.charPair ξ v) =
        D.charPair ξ u * (φ (D.radTranslate (addRightMeasurableEquiv D u v) g) *
          star (D.charPair ξ (addRightMeasurableEquiv D u v))) := by
    intro v
    rw [← D.radTranslate_add, addRightMeasurableEquiv_def, D.charPair_add_right, star_mul]
    calc
      φ (D.radTranslate (v + u) g) * star (D.charPair ξ v)
        = φ (D.radTranslate (v + u) g) *
            (star (D.charPair ξ v) * (star (D.charPair ξ u) * D.charPair ξ u)) := by
              rw [hunit, mul_one]
      _ = D.charPair ξ u *
            (φ (D.radTranslate (v + u) g) *
              (star (D.charPair ξ u) * star (D.charPair ξ v))) := by ring
  simp_rw [hpoint, integral_const_mul]
  congr 1
  have hmp : MeasurePreserving (addRightMeasurableEquiv D u) D.μ D.μ :=
    D.measurePreserving_add_right u
  exact hmp.integral_comp' fun w ↦ φ (D.radTranslate w g) * star (D.charPair ξ w)

/-- Left-radical character transformation law for `stepGenericCoeff`. -/
theorem stepGenericCoeff_radTranslate (D : MirabolicFourierStep m R G Q)
    (φ : G → ℂ) (u : Fin (m + 1) → Q) (g : G) :
    stepGenericCoeff D φ (D.radTranslate u g) =
      D.charPair (Pi.single (Fin.last m) 1) u * stepGenericCoeff D φ g :=
  radicalFourierCoeff_radTranslate D φ (Pi.single (Fin.last m) 1) u g

/-- Levi covariance of `radicalFourierCoeff`: for left-`levi`-invariant `φ`, twisting `ξ` by `γ`
equals left-translating the argument `g` by `D.levi γ`. -/
theorem radicalFourierCoeff_vecMul_eq_levi (D : MirabolicFourierStep m R G Q)
    {φ : G → ℂ} (hφ : IsLeviInvariant D φ)
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) (ξ : Fin (m + 1) → R) (g : G) :
    radicalFourierCoeff D φ (Matrix.vecMul ξ γ.val) g =
      radicalFourierCoeff D φ ξ (D.levi γ * g) := by
  rw [radicalFourierCoeff_def, radicalFourierCoeff_def]
  have hmp : MeasurePreserving (radMeasurableEquiv D γ) D.μ D.μ := D.measurePreserving_radEquiv γ
  rw [← hmp.integral_comp' fun w ↦ φ (D.radTranslate w (D.levi γ * g)) * star (D.charPair ξ w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [radMeasurableEquiv_def]
  rw [D.radTranslate_levi_comm, hφ γ (D.radTranslate v g), D.charPair_radEquiv]

/-- Mirabolic left-invariance of `stepGenericCoeff` for any `p` fixing `e_m`. -/
theorem stepGenericCoeff_levi_of_vecMul_last_eq (D : MirabolicFourierStep m R G Q)
    {φ : G → ℂ} (hφ : IsLeviInvariant D φ) {p : Matrix.GeneralLinearGroup (Fin (m + 1)) R}
    (hp : Matrix.vecMul (Pi.single (Fin.last m) 1) p.val = Pi.single (Fin.last m) 1) (g : G) :
    stepGenericCoeff D φ (D.levi p * g) = stepGenericCoeff D φ g := by
  rw [stepGenericCoeff_def, stepGenericCoeff_def, ← radicalFourierCoeff_vecMul_eq_levi D hφ, hp]

/-- Mirabolic left-invariance of `stepGenericCoeff` across `mirabolicSubgroup m R`. -/
theorem stepGenericCoeff_levi_mirabolic (D : MirabolicFourierStep m R G Q)
    {φ : G → ℂ} (hφ : IsLeviInvariant D φ) {p : Matrix.GeneralLinearGroup (Fin (m + 1)) R}
    (hp : p ∈ mirabolicSubgroup m R) (g : G) :
    stepGenericCoeff D φ (D.levi p * g) = stepGenericCoeff D φ g :=
  stepGenericCoeff_levi_of_vecMul_last_eq D hφ (mem_mirabolicSubgroup_iff.mp hp) g

/-- Well-definedness of `γ ↦ stepGenericCoeff D φ (D.levi γ * g)` on right cosets of
`mirabolicSubgroup m R`. -/
theorem stepGenericCoeff_levi_eq_of_rightRel (D : MirabolicFourierStep m R G Q)
    {φ : G → ℂ} (hφ : IsLeviInvariant D φ)
    {γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) R}
    (hrel : QuotientGroup.rightRel (mirabolicSubgroup m R) γ₁ γ₂) (g : G) :
    stepGenericCoeff D φ (D.levi γ₁ * g) = stepGenericCoeff D φ (D.levi γ₂ * g) := by
  rw [QuotientGroup.rightRel_apply] at hrel
  have hfac : γ₂ = (γ₂ * γ₁⁻¹) * γ₁ := by group
  symm
  rw [hfac, map_mul, mul_assoc]
  exact stepGenericCoeff_levi_mirabolic D hφ hrel (D.levi γ₁ * g)

/-- Cuspidal constant-term vanishing forces `radicalFourierCoeff D φ 0 g = 0`. -/
theorem radicalFourierCoeff_zero_eq_zero_of_isCuspidal (D : MirabolicFourierStep m R G Q)
    {φ : G → ℂ} (hCusp : IsRadicalCuspidal D φ) (g : G) :
    radicalFourierCoeff D φ 0 g = 0 := by
  rw [radicalFourierCoeff_apply]
  exact hCusp g

/-- `IsRadicalCuspidal D φ` holds iff the `0`-th radical Fourier coefficient vanishes everywhere. -/
theorem isRadicalCuspidal_iff_radicalFourierCoeff_zero (D : MirabolicFourierStep m R G Q)
    (φ : G → ℂ) : IsRadicalCuspidal D φ ↔ ∀ g : G, radicalFourierCoeff D φ 0 g = 0 := by
  simp [IsRadicalCuspidal]

end MirabolicBasic

/-! ### 2. Transitivity on Nonzero Dual Vectors and Single-Step Unfolding -/

/-- Permutation swap matrix in `GL_n(R)` interchanging indices `k` and `l`. -/
@[expose] def permSwapGL {n : ℕ} (R : Type*) [CommRing R] (k l : Fin n) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := Matrix.of fun i j ↦ if Equiv.swap k l i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if Equiv.swap k l i = j then 1 else 0
  val_inv := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Equiv.swap k l i)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  inv_val := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Equiv.swap k l i)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Definitional matrix entries of `permSwapGL`. -/
theorem permSwapGL_def {n : ℕ} (R : Type*) [CommRing R] (k l i j : Fin n) :
    (permSwapGL R k l).val i j = if Equiv.swap k l i = j then 1 else 0 := rfl

/-- Invertible matrix in `GL_{m+1}(F)` whose bottom row is `ξ` when `ξ (Fin.last m) ≠ 0`. -/
@[expose] noncomputable def lastRowUnitGL {m : ℕ} {F : Type*} [Field F] (ξ : Fin (m + 1) → F)
    (hlast : ξ (Fin.last m) ≠ 0) : Matrix.GeneralLinearGroup (Fin (m + 1)) F where
  val := Matrix.of fun i j ↦ if i = Fin.last m then ξ j else if i = j then 1 else 0
  inv := Matrix.of fun i j ↦
    if i = Fin.last m then
      if j = Fin.last m then (ξ (Fin.last m))⁻¹ else -(ξ (Fin.last m))⁻¹ * ξ j
    else if i = j then 1 else 0
  val_inv := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = Fin.last m
    · subst hi
      simp only [Matrix.of_apply, ↓reduceIte]
      by_cases hj : j = Fin.last m
      · subst hj
        rw [Finset.sum_eq_single (Fin.last m)]
        · simp [mul_inv_cancel₀ hlast]
        · exact fun b _ hb ↦ by simp [hb]
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))]
        have herase : ∑ x ∈ Finset.univ.erase (Fin.last m),
            ξ x * (if x = Fin.last m then
              if j = Fin.last m then (ξ (Fin.last m))⁻¹ else -(ξ (Fin.last m))⁻¹ * ξ j
            else if x = j then 1 else 0) = ξ j := by
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro b hb hbj
            simp [Finset.ne_of_mem_erase hb, hbj]
          · exact fun hjmem ↦ absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hjmem
        rw [herase]
        simp only [↓reduceIte, hj, Ne.symm hj]
        have hc : ξ (Fin.last m) * (-(ξ (Fin.last m))⁻¹ * ξ j) = -ξ j := by
          calc
            ξ (Fin.last m) * (-(ξ (Fin.last m))⁻¹ * ξ j)
              = -(ξ (Fin.last m) * (ξ (Fin.last m))⁻¹) * ξ j := by ring
            _ = -1 * ξ j := by rw [mul_inv_cancel₀ hlast]
            _ = -ξ j := by ring
        rw [hc, neg_add_cancel]
    · simp only [Matrix.of_apply, hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · exact fun b _ hbi ↦ by simp [Ne.symm hbi]
      · exact fun himem ↦ absurd (Finset.mem_univ i) himem
  inv_val := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = Fin.last m
    · subst hi
      simp only [Matrix.of_apply, ↓reduceIte]
      by_cases hj : j = Fin.last m
      · subst hj
        rw [Finset.sum_eq_single (Fin.last m)]
        · simp [inv_mul_cancel₀ hlast]
        · exact fun b _ hb ↦ by simp [hb]
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))]
        have herase : ∑ x ∈ Finset.univ.erase (Fin.last m),
            (if x = Fin.last m then (ξ (Fin.last m))⁻¹ else -(ξ (Fin.last m))⁻¹ * ξ x) *
              (if x = Fin.last m then ξ j else if x = j then 1 else 0) =
              -(ξ (Fin.last m))⁻¹ * ξ j := by
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro b hb hbj
            simp [Finset.ne_of_mem_erase hb, hbj]
          · exact fun hjmem ↦ absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hjmem
        rw [herase]
        simp only [↓reduceIte, Ne.symm hj]
        ring
    · simp only [Matrix.of_apply, hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · exact fun b _ hbi ↦ by simp [Ne.symm hbi]
      · exact fun himem ↦ absurd (Finset.mem_univ i) himem

/-- Definitional matrix entries of `lastRowUnitGL`. -/
theorem lastRowUnitGL_def {m : ℕ} {F : Type*} [Field F] (ξ : Fin (m + 1) → F)
    (hlast : ξ (Fin.last m) ≠ 0) (i j : Fin (m + 1)) :
    (lastRowUnitGL ξ hlast).val i j =
      if i = Fin.last m then ξ j else if i = j then 1 else 0 := rfl

/-- Over any nontrivial commutative ring `R`, the bottom row `e_m ᵥ* γ.val` of `γ ∈ GL_{m+1}(R)`
is nonzero. -/
theorem vecMul_last_ne_zero {m : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
    Matrix.vecMul (Pi.single (Fin.last m) 1) γ.val ≠ 0 := by
  intro hzero
  have h1 : Matrix.vecMul (Matrix.vecMul (Pi.single (Fin.last m) 1) γ.val) (γ⁻¹).val =
      Pi.single (Fin.last m) (1 : R) := by
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  rw [hzero, Matrix.zero_vecMul] at h1
  have h01 : (0 : R) = 1 := by simpa using congrFun h1 (Fin.last m)
  exact zero_ne_one h01

/-- Every nonzero vector `ξ : Fin (m + 1) → F` over an arbitrary field `F` lies in the right
`GL_{m+1}(F)`-orbit of `e_m = Pi.single (Fin.last m) 1`. -/
theorem exists_gl_vecMul_last_eq {m : ℕ} {F : Type*} [Field F] {ξ : Fin (m + 1) → F}
    (hξ : ξ ≠ 0) :
    ∃ γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F,
      Matrix.vecMul (Pi.single (Fin.last m) 1) γ.val = ξ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hξ
  let ξ' : Fin (m + 1) → F := fun j ↦ ξ (Equiv.swap k (Fin.last m) j)
  have hlast : ξ' (Fin.last m) ≠ 0 := by simpa [ξ'] using hk
  refine ⟨lastRowUnitGL ξ' hlast * permSwapGL F k (Fin.last m), ?_⟩
  rw [vecMul_single_one]
  ext j
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [lastRowUnitGL_def, permSwapGL_def, ↓reduceIte]
  rw [Finset.sum_eq_single (Equiv.swap k (Fin.last m) j)]
  · simp [ξ']
  · intro b _ hb
    have hne : Equiv.swap k (Fin.last m) b ≠ j := fun heq ↦
      hb (by rw [← heq, Equiv.swap_apply_self])
    simp [hne]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Orbit map descending `γ ↦ e_m ᵥ* γ.val` from `P_{m+1}(F) \ GL_{m+1}(F)` to
`{ξ : Fin (m + 1) → F // ξ ≠ 0}`. -/
@[expose] def mirabolicRightCosetToVec (m : ℕ) (F : Type*) [Field F] :
    Quotient (QuotientGroup.rightRel (mirabolicSubgroup m F)) →
      {ξ : Fin (m + 1) → F // ξ ≠ 0} :=
  Quotient.lift (fun γ ↦ ⟨Matrix.vecMul (Pi.single (Fin.last m) 1) γ.val, vecMul_last_ne_zero γ⟩)
    fun γ₁ γ₂ hrel ↦ by
      apply Subtype.ext
      change QuotientGroup.rightRel (mirabolicSubgroup m F) γ₁ γ₂ at hrel
      rw [QuotientGroup.rightRel_apply, mem_mirabolicSubgroup_iff] at hrel
      symm
      calc
        Matrix.vecMul (Pi.single (Fin.last m) 1) γ₂.val
          = Matrix.vecMul (Pi.single (Fin.last m) 1) ((γ₂ * γ₁⁻¹).val * γ₁.val) := by
              rw [← Units.val_mul]
              congr 1
              group
        _ = Matrix.vecMul (Matrix.vecMul (Pi.single (Fin.last m) 1) (γ₂ * γ₁⁻¹).val) γ₁.val :=
              (Matrix.vecMul_vecMul _ _ _).symm
        _ = Matrix.vecMul (Pi.single (Fin.last m) 1) γ₁.val := by rw [hrel]

/-- Definitional evaluation of `mirabolicRightCosetToVec` on `Quotient.mk'' γ`. -/
theorem mirabolicRightCosetToVec_def (m : ℕ) (F : Type*) [Field F]
    (γ : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    (mirabolicRightCosetToVec m F (Quotient.mk'' γ)).val =
      Matrix.vecMul (Pi.single (Fin.last m) 1) γ.val := rfl

/-- Canonical bijection $P_{m+1}(F) \backslash \mathrm{GL}_{m+1}(F) \simeq F^{m+1} \setminus \{0\}$
for any field `F`. -/
@[expose] noncomputable def mirabolicRightCosetEquiv (m : ℕ) (F : Type*) [Field F] :
    Quotient (QuotientGroup.rightRel (mirabolicSubgroup m F)) ≃
      {ξ : Fin (m + 1) → F // ξ ≠ 0} :=
  Equiv.ofBijective (mirabolicRightCosetToVec m F)
    ⟨fun c₁ c₂ hEq ↦ by
      induction c₁ using Quotient.inductionOn' with
      | h γ₁ =>
        induction c₂ using Quotient.inductionOn' with
        | h γ₂ =>
          apply Quotient.sound'
          rw [QuotientGroup.rightRel_apply, mem_mirabolicSubgroup_iff]
          have hv : Matrix.vecMul (Pi.single (Fin.last m) 1) γ₁.val =
              Matrix.vecMul (Pi.single (Fin.last m) 1) γ₂.val := congrArg Subtype.val hEq
          rw [Units.val_mul, ← Matrix.vecMul_vecMul, ← hv, Matrix.vecMul_vecMul, Units.mul_inv,
            Matrix.vecMul_one],
     fun ⟨ξ, hξ⟩ ↦ by
      obtain ⟨γ, hγ⟩ := exists_gl_vecMul_last_eq hξ
      exact ⟨Quotient.mk'' γ, Subtype.ext hγ⟩⟩

/-- Definitional forward map of `mirabolicRightCosetEquiv`. -/
theorem mirabolicRightCosetEquiv_def (m : ℕ) (F : Type*) [Field F]
    (c : Quotient (QuotientGroup.rightRel (mirabolicSubgroup m F))) :
    mirabolicRightCosetEquiv m F c = mirabolicRightCosetToVec m F c := rfl

/-- Canonical coset representatives `Quotient.out c` satisfy
`e_m ᵥ* (Quotient.out c).val = (mirabolicRightCosetEquiv m F c).val`. -/
theorem vecMul_last_out_eq_mirabolicRightCosetEquiv (m : ℕ) (F : Type*) [Field F]
    (c : Quotient (QuotientGroup.rightRel (mirabolicSubgroup m F))) :
    Matrix.vecMul (Pi.single (Fin.last m) 1) (Quotient.out c).val =
      (mirabolicRightCosetEquiv m F c).val := by
  have hc : mirabolicRightCosetEquiv m F (Quotient.mk'' (Quotient.out c)) =
      mirabolicRightCosetEquiv m F c :=
    congrArg (mirabolicRightCosetEquiv m F) (Quotient.out_eq' c)
  rw [← congrArg Subtype.val hc, mirabolicRightCosetEquiv_def, mirabolicRightCosetToVec_def]

section SingleStepUnfolding

variable {m : ℕ} {G Q C : Type*} [Group G] [AddCommGroup Q] [MeasurableSpace Q]

/-- General ring-level mirabolic unfolding whenever `radicalFourierCoeff` vanishes outside an
injectively indexed `GL_{m+1}(R)`-orbit of `e_m`. -/
theorem mirabolic_orbit_support_hasSum {R : Type*} [CommRing R]
    (D : MirabolicFourierStep m R G Q) {φ : G → ℂ} (hφ : IsLeviInvariant D φ)
    (rep : C → Matrix.GeneralLinearGroup (Fin (m + 1)) R)
    (hinj : Function.Injective fun c ↦ Matrix.vecMul (Pi.single (Fin.last m) 1) (rep c).val)
    (g : G)
    (hsupp : ∀ ξ : Fin (m + 1) → R,
      ξ ∉ Set.range (fun c ↦ Matrix.vecMul (Pi.single (Fin.last m) 1) (rep c).val) →
        radicalFourierCoeff D φ ξ g = 0)
    (hInv : HasSum (fun ξ : Fin (m + 1) → R ↦ radicalFourierCoeff D φ ξ g) (φ g)) :
    HasSum (fun c : C ↦ stepGenericCoeff D φ (D.levi (rep c) * g)) (φ g) := by
  have hsub : HasSum
      (fun c : C ↦ radicalFourierCoeff D φ
        (Matrix.vecMul (Pi.single (Fin.last m) 1) (rep c).val) g) (φ g) :=
    (hinj.hasSum_iff hsupp).mpr hInv
  refine hsub.congr_fun fun c ↦ ?_
  rw [radicalFourierCoeff_vecMul_eq_levi D hφ (rep c), stepGenericCoeff_def]

/-- `tsum` form of `mirabolic_orbit_support_hasSum`. -/
theorem mirabolic_orbit_support_tsum {R : Type*} [CommRing R]
    (D : MirabolicFourierStep m R G Q) {φ : G → ℂ} (hφ : IsLeviInvariant D φ)
    (rep : C → Matrix.GeneralLinearGroup (Fin (m + 1)) R)
    (hinj : Function.Injective fun c ↦ Matrix.vecMul (Pi.single (Fin.last m) 1) (rep c).val)
    (g : G)
    (hsupp : ∀ ξ : Fin (m + 1) → R,
      ξ ∉ Set.range (fun c ↦ Matrix.vecMul (Pi.single (Fin.last m) 1) (rep c).val) →
        radicalFourierCoeff D φ ξ g = 0)
    (hInv : HasSum (fun ξ : Fin (m + 1) → R ↦ radicalFourierCoeff D φ ξ g) (φ g)) :
    φ g = ∑' c : C, stepGenericCoeff D φ (D.levi (rep c) * g) :=
  (mirabolic_orbit_support_hasSum D hφ rep hinj g hsupp hInv).tsum_eq.symm

variable {F : Type*} [Field F]

/-- Single-step mirabolic unfolding (`HasSum` form): for left-`levi`-invariant cuspidal `φ`
satisfying radical Fourier inversion, summing `stepGenericCoeff` over any orbit section
`orbitEquiv : C ≃ {ξ : Fin (m + 1) → F // ξ ≠ 0}` recovers `φ g`. -/
theorem mirabolic_single_step_hasSum (D : MirabolicFourierStep m F G Q)
    {φ : G → ℂ} (hφ : IsLeviInvariant D φ) (hCusp : IsRadicalCuspidal D φ)
    (orbitEquiv : C ≃ {ξ : Fin (m + 1) → F // ξ ≠ 0})
    (rep : C → Matrix.GeneralLinearGroup (Fin (m + 1)) F)
    (hrep : ∀ c : C, Matrix.vecMul (Pi.single (Fin.last m) 1) (rep c).val = (orbitEquiv c).val)
    (g : G)
    (hInv : HasSum (fun ξ : Fin (m + 1) → F ↦ radicalFourierCoeff D φ ξ g) (φ g)) :
    HasSum (fun c : C ↦ stepGenericCoeff D φ (D.levi (rep c) * g)) (φ g) := by
  refine mirabolic_orbit_support_hasSum D hφ rep ?_ g ?_ hInv
  · intro c₁ c₂ hEq
    dsimp only at hEq
    rw [hrep c₁, hrep c₂] at hEq
    exact orbitEquiv.injective (Subtype.ext hEq)
  · intro ξ hnotmem
    by_cases hξ : ξ = 0
    · rw [hξ]
      exact radicalFourierCoeff_zero_eq_zero_of_isCuspidal D hCusp g
    · exfalso
      apply hnotmem
      refine ⟨orbitEquiv.symm ⟨ξ, hξ⟩, ?_⟩
      dsimp only
      rw [hrep, Equiv.apply_symm_apply]

/-- Single-step mirabolic unfolding (`tsum` form). -/
theorem mirabolic_single_step_tsum (D : MirabolicFourierStep m F G Q)
    {φ : G → ℂ} (hφ : IsLeviInvariant D φ) (hCusp : IsRadicalCuspidal D φ)
    (orbitEquiv : C ≃ {ξ : Fin (m + 1) → F // ξ ≠ 0})
    (rep : C → Matrix.GeneralLinearGroup (Fin (m + 1)) F)
    (hrep : ∀ c : C, Matrix.vecMul (Pi.single (Fin.last m) 1) (rep c).val = (orbitEquiv c).val)
    (g : G)
    (hInv : HasSum (fun ξ : Fin (m + 1) → F ↦ radicalFourierCoeff D φ ξ g) (φ g)) :
    φ g = ∑' c : C, stepGenericCoeff D φ (D.levi (rep c) * g) :=
  (mirabolic_single_step_hasSum D hφ hCusp orbitEquiv rep hrep g hInv).tsum_eq.symm

/-- Independence of the unfolded mirabolic `tsum` from the choice of coset representatives `rep`. -/
theorem mirabolic_single_step_tsum_congr_rep (D : MirabolicFourierStep m F G Q)
    {φ : G → ℂ} (hφ : IsLeviInvariant D φ)
    (orbitEquiv : C ≃ {ξ : Fin (m + 1) → F // ξ ≠ 0})
    (rep₁ rep₂ : C → Matrix.GeneralLinearGroup (Fin (m + 1)) F)
    (hrep₁ : ∀ c : C, Matrix.vecMul (Pi.single (Fin.last m) 1) (rep₁ c).val = (orbitEquiv c).val)
    (hrep₂ : ∀ c : C, Matrix.vecMul (Pi.single (Fin.last m) 1) (rep₂ c).val = (orbitEquiv c).val)
    (g : G) :
    (∑' c : C, stepGenericCoeff D φ (D.levi (rep₁ c) * g)) =
      ∑' c : C, stepGenericCoeff D φ (D.levi (rep₂ c) * g) := by
  refine tsum_congr fun c ↦ ?_
  apply stepGenericCoeff_levi_eq_of_rightRel D hφ
  rw [QuotientGroup.rightRel_apply, mem_mirabolicSubgroup_iff, Units.val_mul,
    ← Matrix.vecMul_vecMul, hrep₂ c, ← hrep₁ c, Matrix.vecMul_vecMul, Units.mul_inv,
    Matrix.vecMul_one]

/-- Intrinsic single-step mirabolic `HasSum` over `P_{m+1}(F) \ GL_{m+1}(F)` for any field `F`. -/
theorem mirabolic_single_step_coset_hasSum (D : MirabolicFourierStep m F G Q)
    {φ : G → ℂ} (hφ : IsLeviInvariant D φ) (hCusp : IsRadicalCuspidal D φ) (g : G)
    (hInv : HasSum (fun ξ : Fin (m + 1) → F ↦ radicalFourierCoeff D φ ξ g) (φ g)) :
    HasSum
      (fun c : Quotient (QuotientGroup.rightRel (mirabolicSubgroup m F)) ↦
        stepGenericCoeff D φ (D.levi (Quotient.out c) * g))
      (φ g) :=
  mirabolic_single_step_hasSum D hφ hCusp (mirabolicRightCosetEquiv m F) Quotient.out
    (vecMul_last_out_eq_mirabolicRightCosetEquiv m F) g hInv

/-- Intrinsic single-step mirabolic `tsum` over `P_{m+1}(F) \ GL_{m+1}(F)` for any field `F`. -/
theorem mirabolic_single_step_coset_tsum (D : MirabolicFourierStep m F G Q)
    {φ : G → ℂ} (hφ : IsLeviInvariant D φ) (hCusp : IsRadicalCuspidal D φ) (g : G)
    (hInv : HasSum (fun ξ : Fin (m + 1) → F ↦ radicalFourierCoeff D φ ξ g) (φ g)) :
    φ g =
      ∑' c : Quotient (QuotientGroup.rightRel (mirabolicSubgroup m F)),
        stepGenericCoeff D φ (D.levi (Quotient.out c) * g) :=
  (mirabolic_single_step_coset_hasSum D hφ hCusp g hInv).tsum_eq.symm

end SingleStepUnfolding

/-! ### 3. Right-Coset Tower Fibration and Multi-Step Unipotent Collapse -/

section CosetTower

variable {H L : Type*} [Group H] [Group L]

/-- Underlying map `(P \ H) × (U_L \ L) → (U \ H)` sending `(c, [l])` to `[levi l * Quotient.out c]`
when `levi⁻¹(U) = U_L`. -/
@[expose] noncomputable def cosetTowerMap (U P : Subgroup H) (U_L : Subgroup L) (levi : L →* H)
    (hUL : ∀ l : L, levi l ∈ U ↔ l ∈ U_L) :
    Quotient (QuotientGroup.rightRel P) × Quotient (QuotientGroup.rightRel U_L) →
      Quotient (QuotientGroup.rightRel U) :=
  fun p ↦
    Quotient.liftOn' p.2 (fun l ↦ Quotient.mk'' (levi l * Quotient.out p.1)) fun l₁ l₂ hrel ↦ by
      apply Quotient.sound'
      change QuotientGroup.rightRel U_L l₁ l₂ at hrel
      rw [QuotientGroup.rightRel_apply] at hrel ⊢
      have hcalc : (levi l₂ * Quotient.out p.1) * (levi l₁ * Quotient.out p.1)⁻¹ =
          levi (l₂ * l₁⁻¹) := by
        rw [mul_inv_rev, ← mul_assoc, mul_assoc (levi l₂), mul_inv_cancel, mul_one, ← map_inv,
          ← map_mul]
      rw [hcalc]
      exact (hUL (l₂ * l₁⁻¹)).mpr hrel

/-- Definitional evaluation of `cosetTowerMap` on `(c, Quotient.mk'' l)`. -/
theorem cosetTowerMap_def (U P : Subgroup H) (U_L : Subgroup L) (levi : L →* H)
    (hUL : ∀ l : L, levi l ∈ U ↔ l ∈ U_L) (c : Quotient (QuotientGroup.rightRel P)) (l : L) :
    cosetTowerMap U P U_L levi hUL (c, Quotient.mk'' l) =
      Quotient.mk'' (levi l * Quotient.out c) := rfl

/-- Exact group-theoretic right-coset tower bijection `(P \ H) × (U_L \ L) ≃ (U \ H)` for subgroups
`U ≤ P ≤ H` and Levi homomorphism `levi : L →* H` satisfying `P = U · levi(L)` and
`levi⁻¹(U) = U_L`. -/
@[expose] noncomputable def cosetTowerEquiv (U P : Subgroup H) (U_L : Subgroup L) (levi : L →* H)
    (hUP : U ≤ P) (hLP : ∀ l : L, levi l ∈ P)
    (hfac : ∀ p ∈ P, ∃ l : L, p * (levi l)⁻¹ ∈ U)
    (hUL : ∀ l : L, levi l ∈ U ↔ l ∈ U_L) :
    (Quotient (QuotientGroup.rightRel P) × Quotient (QuotientGroup.rightRel U_L)) ≃
      Quotient (QuotientGroup.rightRel U) :=
  Equiv.ofBijective (cosetTowerMap U P U_L levi hUL)
    ⟨fun ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ hEq ↦ by
      induction d₁ using Quotient.inductionOn' with
      | h l₁ =>
        induction d₂ using Quotient.inductionOn' with
        | h l₂ =>
          rw [cosetTowerMap_def, cosetTowerMap_def] at hEq
          have hrelU : QuotientGroup.rightRel U
              (levi l₁ * Quotient.out c₁) (levi l₂ * Quotient.out c₂) := Quotient.exact' hEq
          rw [QuotientGroup.rightRel_apply] at hrelU
          have hP_rel : Quotient.out c₂ * (Quotient.out c₁)⁻¹ ∈ P := by
            have hmemP : (levi l₂ * Quotient.out c₂) * (levi l₁ * Quotient.out c₁)⁻¹ ∈ P :=
              hUP hrelU
            have hrew : Quotient.out c₂ * (Quotient.out c₁)⁻¹ =
                (levi l₂)⁻¹ * ((levi l₂ * Quotient.out c₂) *
                  (levi l₁ * Quotient.out c₁)⁻¹) * levi l₁ := by group
            rw [hrew]
            exact P.mul_mem (P.mul_mem (P.inv_mem (hLP l₂)) hmemP) (hLP l₁)
          have hc_eq : c₁ = c₂ := by
            rw [← Quotient.out_eq' c₁, ← Quotient.out_eq' c₂]
            apply Quotient.sound'
            rwa [QuotientGroup.rightRel_apply]
          subst hc_eq
          refine Prod.ext rfl (Quotient.sound' ?_)
          rw [QuotientGroup.rightRel_apply]
          have hsimp : (levi l₂ * Quotient.out c₁) * (levi l₁ * Quotient.out c₁)⁻¹ =
              levi (l₂ * l₁⁻¹) := by
            rw [mul_inv_rev, ← mul_assoc, mul_assoc (levi l₂), mul_inv_cancel, mul_one,
              ← map_inv, ← map_mul]
          rw [hsimp] at hrelU
          exact (hUL (l₂ * l₁⁻¹)).mp hrelU,
     fun q ↦ by
      induction q using Quotient.inductionOn' with
      | h h =>
        let c : Quotient (QuotientGroup.rightRel P) := Quotient.mk'' h
        have hc_out : Quotient.mk'' (Quotient.out c) = c := Quotient.out_eq' c
        have hp_rel : QuotientGroup.rightRel P (Quotient.out c) h := Quotient.exact' hc_out
        rw [QuotientGroup.rightRel_apply] at hp_rel
        obtain ⟨l, hl⟩ := hfac (h * (Quotient.out c)⁻¹) hp_rel
        refine ⟨(c, Quotient.mk'' l), ?_⟩
        rw [cosetTowerMap_def]
        apply Quotient.sound'
        rw [QuotientGroup.rightRel_apply]
        have hrew : h * (levi l * Quotient.out c)⁻¹ = (h * (Quotient.out c)⁻¹) * (levi l)⁻¹ := by
          group
        rwa [hrew]⟩

/-- Definitional forward map of `cosetTowerEquiv`. -/
theorem cosetTowerEquiv_def (U P : Subgroup H) (U_L : Subgroup L) (levi : L →* H)
    (hUP : U ≤ P) (hLP : ∀ l : L, levi l ∈ P)
    (hfac : ∀ p ∈ P, ∃ l : L, p * (levi l)⁻¹ ∈ U) (hUL : ∀ l : L, levi l ∈ U ↔ l ∈ U_L)
    (x : Quotient (QuotientGroup.rightRel P) × Quotient (QuotientGroup.rightRel U_L)) :
    cosetTowerEquiv U P U_L levi hUP hLP hfac hUL x = cosetTowerMap U P U_L levi hUL x := rfl

/-- Evaluation of `cosetTowerEquiv` on `(c, Quotient.mk'' l)`. -/
@[simp, grind =]
theorem cosetTowerEquiv_mk (U P : Subgroup H) (U_L : Subgroup L) (levi : L →* H)
    (hUP : U ≤ P) (hLP : ∀ l : L, levi l ∈ P)
    (hfac : ∀ p ∈ P, ∃ l : L, p * (levi l)⁻¹ ∈ U) (hUL : ∀ l : L, levi l ∈ U ↔ l ∈ U_L)
    (c : Quotient (QuotientGroup.rightRel P)) (l : L) :
    cosetTowerEquiv U P U_L levi hUP hLP hfac hUL (c, Quotient.mk'' l) =
      Quotient.mk'' (levi l * Quotient.out c) := rfl

/-- Summation equivalence collapsing `(P \ H) × (U_L \ L)` onto `U \ H` along `cosetTowerEquiv`. -/
theorem hasSum_unipotentCoset_of_tower (U P : Subgroup H) (U_L : Subgroup L) (levi : L →* H)
    (hUP : U ≤ P) (hLP : ∀ l : L, levi l ∈ P)
    (hfac : ∀ p ∈ P, ∃ l : L, p * (levi l)⁻¹ ∈ U) (hUL : ∀ l : L, levi l ∈ U ↔ l ∈ U_L)
    (f : Quotient (QuotientGroup.rightRel U) → ℂ) (S : ℂ) :
    HasSum
      (fun x : Quotient (QuotientGroup.rightRel P) × Quotient (QuotientGroup.rightRel U_L) ↦
        f (cosetTowerEquiv U P U_L levi hUP hLP hfac hUL x))
      S ↔ HasSum f S :=
  (cosetTowerEquiv U P U_L levi hUP hLP hfac hUL).hasSum_iff

/-- Iterated fiberwise `tsum` collapse along `cosetTowerEquiv` for summable `f : (U \ H) → ℂ`. -/
theorem tsum_unipotentCoset_of_tower (U P : Subgroup H) (U_L : Subgroup L) (levi : L →* H)
    (hUP : U ≤ P) (hLP : ∀ l : L, levi l ∈ P)
    (hfac : ∀ p ∈ P, ∃ l : L, p * (levi l)⁻¹ ∈ U) (hUL : ∀ l : L, levi l ∈ U ↔ l ∈ U_L)
    {f : Quotient (QuotientGroup.rightRel U) → ℂ} (hf : Summable f) :
    (∑' u : Quotient (QuotientGroup.rightRel U), f u) =
      ∑' c : Quotient (QuotientGroup.rightRel P),
        ∑' d : Quotient (QuotientGroup.rightRel U_L),
          f (cosetTowerEquiv U P U_L levi hUP hLP hfac hUL (c, d)) := by
  let e := cosetTowerEquiv U P U_L levi hUP hLP hfac hUL
  rw [← e.tsum_eq f]
  exact Summable.tsum_prod (e.summable_iff.mpr hf)

end CosetTower

/-- Maximal upper-triangular unipotent subgroup $U_n(R) \le \mathrm{GL}_n(R)$. -/
@[expose] def upperUnipotentSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {u | (∀ i : Fin n, u.val i i = 1) ∧ ∀ i j : Fin n, j < i → u.val i j = 0}
  one_mem' := ⟨fun _ ↦ by simp, fun _ _ hij ↦ by simp [hij.ne']⟩
  mul_mem' {u v} hu hv := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hu.1 i, hv.1 i, mul_one]
      · intro k _ hki
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · rw [hu.2 i k hlt, zero_mul]
        · exact absurd rfl hki
        · rw [hv.2 k i hgt, mul_zero]
      · exact fun himem ↦ absurd (Finset.mem_univ i) himem
    · rw [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge k i with hki | hik
      · rw [hu.2 i k hki, zero_mul]
      · rw [hv.2 k j (lt_of_lt_of_le hij hik), mul_zero]
  inv_mem' {u} hu := by
    have hlow : ∀ (d : ℕ) (i j : Fin n), j.val = d → j ≤ i →
        (u⁻¹).val i j = if i = j then 1 else 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i j hjd hji
        have hmul : ((u⁻¹).val * u.val) i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
          rw [Units.inv_mul]
        rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single j] at hmul
        · rwa [hu.1 j, mul_one] at hmul
        · intro k _ hkj
          rcases lt_trichotomy k j with hlt | rfl | hgt
          · have hkd : k.val < d := by omega
            have hik_ne : i ≠ k := ne_of_gt (lt_of_lt_of_le hlt hji)
            have hk0 := ih k.val hkd i k rfl (le_trans (le_of_lt hlt) hji)
            simp only [hik_ne, ↓reduceIte] at hk0
            rw [hk0, zero_mul]
          · exact absurd rfl hkj
          · rw [hu.2 k j hgt, mul_zero]
        · exact fun hjmem ↦ absurd (Finset.mem_univ j) hjmem
    exact ⟨fun i ↦ by simpa using hlow i.val i i rfl (le_refl i),
      fun i j hij ↦ by simpa [hij.ne'] using hlow j.val i j rfl (le_of_lt hij)⟩

/-- Definitional carrier of `upperUnipotentSubgroup`. -/
theorem upperUnipotentSubgroup_def (n : ℕ) (R : Type*) [CommRing R] :
    (upperUnipotentSubgroup n R : Set (Matrix.GeneralLinearGroup (Fin n) R)) =
      {u | (∀ i : Fin n, u.val i i = 1) ∧ ∀ i j : Fin n, j < i → u.val i j = 0} := rfl

/-- Membership characterization for `upperUnipotentSubgroup`. -/
@[grind =]
theorem mem_upperUnipotentSubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    {u : Matrix.GeneralLinearGroup (Fin n) R} :
    u ∈ upperUnipotentSubgroup n R ↔
      (∀ i : Fin n, u.val i i = 1) ∧ ∀ i j : Fin n, j < i → u.val i j = 0 := Iff.rfl

/-- Block-diagonal matrix $\mathrm{diag}(A, 1)$ in `Matrix (Fin (m + 1)) (Fin (m + 1)) R`. -/
@[expose] def leviBlockMatrix {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases (1 : R) (fun _ ↦ 0) j)
      (fun i₀ ↦ Fin.lastCases (0 : R) (fun j₀ ↦ A i₀ j₀) j) i

/-- Definitional entry formula for `leviBlockMatrix` on `castSucc` indices. -/
theorem leviBlockMatrix_def {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (i₀ j₀ : Fin m) :
    leviBlockMatrix A i₀.castSucc j₀.castSucc = A i₀ j₀ := by
  simp [leviBlockMatrix]

/-- Identity preservation `diag(1, 1) = 1` of `leviBlockMatrix`. -/
theorem leviBlockMatrix_one (m : ℕ) (R : Type*) [CommRing R] :
    leviBlockMatrix (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  refine Matrix.ext fun i j ↦ Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp [leviBlockMatrix]
    · simp [leviBlockMatrix, (Fin.castSucc_lt_last j₀).ne']
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp [leviBlockMatrix, (Fin.castSucc_lt_last i₀).ne]
    · simp [leviBlockMatrix, Matrix.one_apply]

/-- Multiplicativity `diag(A * B, 1) = diag(A, 1) * diag(B, 1)` of `leviBlockMatrix`. -/
theorem leviBlockMatrix_mul {m : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin m) (Fin m) R) :
    leviBlockMatrix (A * B) = leviBlockMatrix A * leviBlockMatrix B := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · exact Fin.lastCases (by simp [leviBlockMatrix]) (fun _ ↦ by simp [leviBlockMatrix]) j
  · refine Fin.lastCases (by simp [leviBlockMatrix]) (fun j₀ ↦ ?_) j
    simp [leviBlockMatrix, Matrix.mul_apply]

/-- Block-diagonal Levi embedding $\gamma \mapsto \mathrm{diag}(\gamma, 1)$ from $\mathrm{GL}_m(R)$
into $\mathrm{GL}_{m+1}(R)$. -/
@[expose] def leviBlockHom (m : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin m) R →* Matrix.GeneralLinearGroup (Fin (m + 1)) R where
  toFun γ :=
    { val := leviBlockMatrix γ.val
      inv := leviBlockMatrix (γ⁻¹).val
      val_inv := by rw [← leviBlockMatrix_mul, Units.mul_inv, leviBlockMatrix_one]
      inv_val := by rw [← leviBlockMatrix_mul, Units.inv_mul, leviBlockMatrix_one] }
  map_one' := Units.ext (leviBlockMatrix_one m R)
  map_mul' γ₁ γ₂ := Units.ext (leviBlockMatrix_mul γ₁.val γ₂.val)

/-- Definitional action of `leviBlockHom` on upper-left `castSucc` entries. -/
theorem leviBlockHom_def (m : ℕ) (R : Type*) [CommRing R]
    (γ : Matrix.GeneralLinearGroup (Fin m) R) (i₀ j₀ : Fin m) :
    (leviBlockHom m R γ).val i₀.castSucc j₀.castSucc = γ.val i₀ j₀ := by
  simp [leviBlockHom, leviBlockMatrix]

/-- Inclusion $U_{m+1}(R) \le P_{m+1}(R)$ of the upper unipotent subgroup in the mirabolic
subgroup. -/
theorem upperUnipotent_le_mirabolic (m : ℕ) (R : Type*) [CommRing R] :
    upperUnipotentSubgroup (m + 1) R ≤ mirabolicSubgroup m R := by
  intro u hu
  rw [mem_mirabolicSubgroup_iff_row_last]
  ext j
  by_cases hj : j = Fin.last m
  · subst hj
    simpa using hu.1 (Fin.last m)
  · rw [Pi.single_eq_of_ne hj]
    exact hu.2 (Fin.last m) j (lt_of_le_of_ne (Fin.le_last j) hj)

/-- Every mirabolic matrix $p \in P_{m+1}(R)$ factors as $u \cdot \mathrm{diag}(l, 1)$ with
$u \in U_{m+1}(R)$ and $l \in \mathrm{GL}_m(R)$. -/
theorem mirabolic_factorization_upperUnipotent (m : ℕ) (R : Type*) [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (m + 1)) R} (hp : p ∈ mirabolicSubgroup m R) :
    ∃ l : Matrix.GeneralLinearGroup (Fin m) R,
      p * (leviBlockHom m R l)⁻¹ ∈ upperUnipotentSubgroup (m + 1) R := by
  have hpinv : p⁻¹ ∈ mirabolicSubgroup m R := (mirabolicSubgroup m R).inv_mem hp
  rw [mem_mirabolicSubgroup_iff_row_last] at hp hpinv
  let l : Matrix.GeneralLinearGroup (Fin m) R :=
    { val := Matrix.of fun i₀ j₀ ↦ p.val i₀.castSucc j₀.castSucc
      inv := Matrix.of fun i₀ j₀ ↦ (p⁻¹).val i₀.castSucc j₀.castSucc
      val_inv := Matrix.ext fun i₀ j₀ ↦ by
        have hmul : (p.val * (p⁻¹).val) i₀.castSucc j₀.castSucc =
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i₀.castSucc j₀.castSucc := by
          rw [Units.mul_inv]
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hpinv,
          Pi.single_eq_of_ne (Fin.castSucc_lt_last j₀).ne, mul_zero, add_zero] at hmul
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
      inv_val := Matrix.ext fun i₀ j₀ ↦ by
        have hmul : ((p⁻¹).val * p.val) i₀.castSucc j₀.castSucc =
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i₀.castSucc j₀.castSucc := by
          rw [Units.inv_mul]
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hp,
          Pi.single_eq_of_ne (Fin.castSucc_lt_last j₀).ne, mul_zero, add_zero] at hmul
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul }
  refine ⟨l, ?_⟩
  have htop : ∀ i₀ j₀ : Fin m,
      (p * (leviBlockHom m R l)⁻¹).val i₀.castSucc j₀.castSucc = if i₀ = j₀ then 1 else 0 := by
    intro i₀ j₀
    have hmul : (l.val * (l⁻¹).val) i₀ j₀ = (1 : Matrix (Fin m) (Fin m) R) i₀ j₀ := by
      rw [Units.mul_inv]
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast0 : ((leviBlockHom m R l)⁻¹).val (Fin.last m) j₀.castSucc = 0 := by
      rw [← map_inv]
      simp [leviBlockHom, leviBlockMatrix]
    rw [hlast0, mul_zero, add_zero]
    have hsum : (∑ k₀ : Fin m, p.val i₀.castSucc k₀.castSucc *
        ((leviBlockHom m R l)⁻¹).val k₀.castSucc j₀.castSucc) = (l.val * (l⁻¹).val) i₀ j₀ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      rw [← map_inv, leviBlockHom_def]
      rfl
    rw [hsum, hmul, Matrix.one_apply]
  have hbot : ∀ j : Fin (m + 1),
      (p * (leviBlockHom m R l)⁻¹).val (Fin.last m) j =
        (Pi.single (Fin.last m) (1 : R) : Fin (m + 1) → R) j := by
    intro j
    rw [Units.val_mul, Matrix.mul_apply, hp, Finset.sum_eq_single (Fin.last m)]
    · rw [Pi.single_eq_same, one_mul, ← map_inv]
      refine Fin.lastCases (by simp [leviBlockHom, leviBlockMatrix]) (fun j₀ ↦ ?_) j
      simp [leviBlockHom, leviBlockMatrix, (Fin.castSucc_lt_last j₀).ne]
    · exact fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [mem_upperUnipotentSubgroup_iff]
  refine ⟨fun i ↦ Fin.lastCases (by simpa using hbot (Fin.last m))
      (fun i₀ ↦ by simpa using htop i₀ i₀) i, fun i j ↦ ?_⟩
  refine Fin.lastCases (fun hij ↦ by simpa [hij.ne] using hbot j) (fun i₀ ↦ ?_) i
  refine Fin.lastCases
    (fun hij ↦ absurd hij (not_lt_of_ge (Fin.le_last i₀.castSucc))) (fun j₀ hij ↦ ?_) j
  have hij₀ : j₀ < i₀ := Fin.castSucc_lt_castSucc_iff.mp hij
  simpa [hij₀.ne'] using htop i₀ j₀

/-- Intersection identity $\mathrm{diag}(l, 1) \in U_{m+1}(R) \iff l \in U_m(R)$. -/
theorem leviBlockHom_mem_upperUnipotent_iff (m : ℕ) (R : Type*) [CommRing R]
    (l : Matrix.GeneralLinearGroup (Fin m) R) :
    leviBlockHom m R l ∈ upperUnipotentSubgroup (m + 1) R ↔ l ∈ upperUnipotentSubgroup m R := by
  constructor
  · intro hl
    exact ⟨fun i₀ ↦ by simpa [leviBlockHom_def] using hl.1 i₀.castSucc,
      fun i₀ j₀ hij₀ ↦ by
        simpa [leviBlockHom_def] using
          hl.2 i₀.castSucc j₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij₀)⟩
  · intro hl
    refine ⟨fun i ↦ Fin.lastCases (by simp [leviBlockHom, leviBlockMatrix])
        (fun i₀ ↦ by simpa [leviBlockHom_def] using hl.1 i₀) i, fun i j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · exact Fin.lastCases (fun hij ↦ absurd rfl hij.ne)
        (fun _ _ ↦ by simp [leviBlockHom, leviBlockMatrix]) j
    · refine Fin.lastCases
        (fun hij ↦ absurd hij (not_lt_of_ge (Fin.le_last i₀.castSucc))) (fun j₀ hij ↦ ?_) j
      simpa [leviBlockHom_def] using hl.2 i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Concrete right-coset tower bijection
$(P_{m+1}(R) \backslash \mathrm{GL}_{m+1}(R)) \times (U_m(R) \backslash \mathrm{GL}_m(R))
\simeq (U_{m+1}(R) \backslash \mathrm{GL}_{m+1}(R))$. -/
@[expose] noncomputable def glUnipotentCosetTowerEquiv (m : ℕ) (R : Type*) [CommRing R] :
    (Quotient (QuotientGroup.rightRel (mirabolicSubgroup m R)) ×
        Quotient (QuotientGroup.rightRel (upperUnipotentSubgroup m R))) ≃
      Quotient (QuotientGroup.rightRel (upperUnipotentSubgroup (m + 1) R)) :=
  cosetTowerEquiv (upperUnipotentSubgroup (m + 1) R) (mirabolicSubgroup m R)
    (upperUnipotentSubgroup m R) (leviBlockHom m R) (upperUnipotent_le_mirabolic m R)
    (fun _ ↦ by
      rw [mem_mirabolicSubgroup_iff_row_last]
      ext j
      exact Fin.lastCases (by simp [leviBlockHom, leviBlockMatrix])
        (fun j₀ ↦ by simp [leviBlockHom, leviBlockMatrix, (Fin.castSucc_lt_last j₀).ne]) j)
    (fun _ hp ↦ mirabolic_factorization_upperUnipotent m R hp)
    (leviBlockHom_mem_upperUnipotent_iff m R)

/-- Definitional evaluation of `glUnipotentCosetTowerEquiv` on `(c, Quotient.mk'' l)`. -/
theorem glUnipotentCosetTowerEquiv_def (m : ℕ) (R : Type*) [CommRing R]
    (c : Quotient (QuotientGroup.rightRel (mirabolicSubgroup m R)))
    (l : Matrix.GeneralLinearGroup (Fin m) R) :
    glUnipotentCosetTowerEquiv m R (c, Quotient.mk'' l) =
      Quotient.mk'' (leviBlockHom m R l * Quotient.out c) := rfl

end PaperLib.Automorphic.CuspidalUnfolding
