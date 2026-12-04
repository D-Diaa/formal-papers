module

public import PaperLib.RepresentationTheory.Rep.Antiunitary.Corepresentation
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Submodule
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Schur
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Corepresentation Commutants, Torsion Trace Formula, and Hermitian Schur's Lemma

This module constructs the complex unitary commutant, the real corepresentation commutant, and
its Hermitian and skew-Hermitian subspaces for finite-dimensional unitary projective
corepresentations, equates the Wigner torsion number with both commutant dimensions, and proves
the Hermitian version of Schur's lemma (`PaperLib.Antiunitary.IsIrreducibleCorep` iff the
Hermitian commutant consists solely of real scalars). All results are proved under standard Lean
axioms.

## Main declarations

* `PaperLib.Antiunitary.torsionNumber`, `PaperLib.Antiunitary.unitaryCommutant`,
  `PaperLib.Antiunitary.corepCommutant`, `PaperLib.Antiunitary.hermitianCorepCommutant`,
  `PaperLib.Antiunitary.skewHermitianCorepCommutant`,
  `PaperLib.Antiunitary.isCorepInvariant_eigenspace`,
  `PaperLib.Antiunitary.isCorepInvariant_ker_toEuclideanLin`.
* `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.torsionNumber_eq_finrank_unitaryCommutant`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.`
  `finrank_corepCommutant_eq_finrank_unitaryCommutant`.
* `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.`
  `isIrreducibleCorep_iff_forall_hermitianCorepCommutant_eq_smul_one`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.`
  `isIrreducibleCorep_iff_finrank_hermitianCorepCommutant_eq_one`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.isIrreducibleCorep_of_unitarySubrep`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.finrank_corepCommutant_eq_one_of_unitarySubrep`.
-/

public section

open scoped Matrix Kronecker InnerProductSpace

namespace PaperLib.Antiunitary

/-! ### Section 3: Commutant Division Algebra, Hermitian Schur's Lemma, and Wigner Torsion -/

section CommutantAndSchur

private lemma circle_star_mul_self (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private lemma circle_mul_star_self (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [mul_comm, circle_star_mul_self]

variable {G ι : Type*} [Group G] [Fintype ι]

/-- The **Wigner torsion number** `(|H|)⁻¹ * ∑ h : H, |tr(M h)|²` of a corepresentation on a
finite unitary subgroup `H`. -/
noncomputable def torsionNumber (H : Subgroup G) [Fintype H] (M : G → Matrix ι ι ℂ) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (M h).trace * star (M h).trace

/-- Definitional expansion of `PaperLib.Antiunitary.torsionNumber`. -/
theorem torsionNumber_def (H : Subgroup G) [Fintype H] (M : G → Matrix ι ι ℂ) :
    torsionNumber H M =
      (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (M h).trace * star (M h).trace := (rfl)

variable [DecidableEq ι]

/-- The **unitary commutant** `ℂ`-subalgebra `{X : Matrix ι ι ℂ | ∀ h ∈ H, M h * X = X * M h}`. -/
def unitaryCommutant (H : Subgroup G) (M : G → Matrix ι ι ℂ) : Subalgebra ℂ (Matrix ι ι ℂ) where
  carrier := {X : Matrix ι ι ℂ | ∀ h ∈ H, M h * X = X * M h}
  mul_mem' {X Y} hX hY h hh := by
    rw [← Matrix.mul_assoc, hX h hh, Matrix.mul_assoc, hY h hh, ← Matrix.mul_assoc]
  one_mem' _ _ := by rw [Matrix.mul_one, Matrix.one_mul]
  add_mem' {X Y} hX hY h hh := by rw [Matrix.mul_add, Matrix.add_mul, hX h hh, hY h hh]
  zero_mem' _ _ := by rw [Matrix.mul_zero, Matrix.zero_mul]
  algebraMap_mem' c _ _ := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]

/-- Definitional expansion of `PaperLib.Antiunitary.unitaryCommutant`. -/
theorem unitaryCommutant_def (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    (unitaryCommutant H M : Set (Matrix ι ι ℂ)) =
      {X : Matrix ι ι ℂ | ∀ h ∈ H, M h * X = X * M h} := (rfl)

/-- Membership characterization for `PaperLib.Antiunitary.unitaryCommutant`. -/
@[grind =]
theorem mem_unitaryCommutant_iff (H : Subgroup G) (M : G → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    X ∈ unitaryCommutant H M ↔ ∀ h ∈ H, M h * X = X * M h := Iff.rfl

/-- The **corepresentation commutant** `ℝ`-subalgebra
`{X : Matrix ι ι ℂ | ∀ g : G, M g * X.map (scalarAction H g) = X * M g}`. -/
noncomputable def corepCommutant (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    Subalgebra ℝ (Matrix ι ι ℂ) where
  carrier := {X : Matrix ι ι ℂ | ∀ g : G, M g * X.map (scalarAction H g) = X * M g}
  mul_mem' {X Y} hX hY g := by
    rw [map_scalarAction_mul, ← Matrix.mul_assoc, hX g, Matrix.mul_assoc, hY g,
      ← Matrix.mul_assoc]
  one_mem' g := by rw [map_scalarAction_one_matrix, Matrix.mul_one, Matrix.one_mul]
  add_mem' {X Y} hX hY g := by
    rw [map_scalarAction_add, Matrix.mul_add, Matrix.add_mul, hX g, hY g]
  zero_mem' g := by
    have h0 : (0 : Matrix ι ι ℂ).map (scalarAction H g) = 0 := by ext i j; simp
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  algebraMap_mem' r g := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_scalarAction_smul,
      scalarAction_ofReal, map_scalarAction_one_matrix, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]

/-- Definitional expansion of `PaperLib.Antiunitary.corepCommutant`. -/
theorem corepCommutant_def (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    (corepCommutant H M : Set (Matrix ι ι ℂ)) =
      {X : Matrix ι ι ℂ | ∀ g : G, M g * X.map (scalarAction H g) = X * M g} := (rfl)

/-- Membership characterization for `PaperLib.Antiunitary.corepCommutant`. -/
@[grind =]
theorem mem_corepCommutant_iff (H : Subgroup G) (M : G → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    X ∈ corepCommutant H M ↔ ∀ g : G, M g * X.map (scalarAction H g) = X * M g := Iff.rfl

/-- The `ℝ`-submodule of Hermitian matrices in `corepCommutant H M`. -/
noncomputable def hermitianCorepCommutant (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {X : Matrix ι ι ℂ | X.IsHermitian ∧ X ∈ corepCommutant H M}
  zero_mem' := ⟨Matrix.isHermitian_zero, (corepCommutant H M).zero_mem⟩
  add_mem' hX hY := ⟨hX.1.add hY.1, (corepCommutant H M).add_mem hX.2 hY.2⟩
  smul_mem' r {X} hX := ⟨by
    rw [← Complex.coe_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.1.eq]; simp,
    (corepCommutant H M).smul_mem hX.2 r⟩

/-- Definitional expansion of `PaperLib.Antiunitary.hermitianCorepCommutant`. -/
theorem hermitianCorepCommutant_def (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    (hermitianCorepCommutant H M : Set (Matrix ι ι ℂ)) =
      {X : Matrix ι ι ℂ | X.IsHermitian ∧ X ∈ corepCommutant H M} := (rfl)

/-- Membership characterization for `PaperLib.Antiunitary.hermitianCorepCommutant`. -/
@[grind =]
theorem mem_hermitianCorepCommutant_iff (H : Subgroup G) (M : G → Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) :
    X ∈ hermitianCorepCommutant H M ↔ X.IsHermitian ∧ X ∈ corepCommutant H M := Iff.rfl

/-- The `ℝ`-submodule of skew-Hermitian matrices (`Yᴴ = -Y`) in `corepCommutant H M`. -/
noncomputable def skewHermitianCorepCommutant (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {Y : Matrix ι ι ℂ | Yᴴ = -Y ∧ Y ∈ corepCommutant H M}
  zero_mem' := ⟨by simp, (corepCommutant H M).zero_mem⟩
  add_mem' hX hY := ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
    (corepCommutant H M).add_mem hX.2 hY.2⟩
  smul_mem' r {Y} hY := ⟨by
    rw [← Complex.coe_smul, Matrix.conjTranspose_smul, hY.1]; simp,
    (corepCommutant H M).smul_mem hY.2 r⟩

/-- Definitional expansion of `PaperLib.Antiunitary.skewHermitianCorepCommutant`. -/
theorem skewHermitianCorepCommutant_def (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    (skewHermitianCorepCommutant H M : Set (Matrix ι ι ℂ)) =
      {Y : Matrix ι ι ℂ | Yᴴ = -Y ∧ Y ∈ corepCommutant H M} := (rfl)

/-- Membership characterization for `PaperLib.Antiunitary.skewHermitianCorepCommutant`. -/
@[grind =]
theorem mem_skewHermitianCorepCommutant_iff (H : Subgroup G) (M : G → Matrix ι ι ℂ)
    (Y : Matrix ι ι ℂ) :
    Y ∈ skewHermitianCorepCommutant H M ↔ Yᴴ = -Y ∧ Y ∈ corepCommutant H M := Iff.rfl

/-- **Real-eigenvalue eigenspace invariance**: for any `Γ ∈ corepCommutant H M` and any real
eigenvalue `μ : ℝ`, `Module.End.eigenspace Γ.toEuclideanLin (μ : ℂ)` is `IsCorepInvariant H M`. -/
theorem isCorepInvariant_eigenspace {H : Subgroup G} {M : G → Matrix ι ι ℂ} {Γ : Matrix ι ι ℂ}
    (hΓ : Γ ∈ corepCommutant H M) (μ : ℝ) :
    IsCorepInvariant H M (Module.End.eigenspace Γ.toEuclideanLin (μ : ℂ)) := by
  rw [isCorepInvariant_iff]; intro g v hv; rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hmul : Γ *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := by
    ext i; simpa [Matrix.toLpLin_apply] using congrArg (fun u : EuclideanSpace ℂ ι ↦ u.ofLp i) hv
  apply PiLp.ext; intro i
  rw [Matrix.toLpLin_apply, ofLp_corepAction]
  have hsemi : Γ.map (scalarAction H g) *ᵥ (scalarAction H g ∘ v.ofLp) =
      scalarAction H g ∘ (Γ *ᵥ v.ofLp) := by
    ext j; simp [Matrix.mulVec, dotProduct, ← scalarRingEquiv_apply, map_sum]
  have hμ : scalarAction H g ∘ ((μ : ℂ) • v.ofLp) = (μ : ℂ) • (scalarAction H g ∘ v.ofLp) := by
    ext j; simp [scalarAction_ofReal]
  simp only [WithLp.ofLp_smul, ofLp_corepAction]
  change (Γ *ᵥ (M g *ᵥ (scalarAction H g ∘ v.ofLp))) i =
    ((μ : ℂ) • (M g *ᵥ (scalarAction H g ∘ v.ofLp))) i
  rw [Matrix.mulVec_mulVec, (hΓ g).symm, ← Matrix.mulVec_mulVec, hsemi, hmul, hμ,
    Matrix.mulVec_smul]

/-- The kernel `LinearMap.ker X.toEuclideanLin` of any `X ∈ corepCommutant H M` is
`IsCorepInvariant H M`. -/
theorem isCorepInvariant_ker_toEuclideanLin {H : Subgroup G} {M : G → Matrix ι ι ℂ}
    {X : Matrix ι ι ℂ} (hX : X ∈ corepCommutant H M) :
    IsCorepInvariant H M (LinearMap.ker X.toEuclideanLin) := by
  rw [show LinearMap.ker X.toEuclideanLin =
      Module.End.eigenspace X.toEuclideanLin ((0 : ℝ) : ℂ) from by ext v; simp]
  exact isCorepInvariant_eigenspace hX 0

namespace IsUnitaryProjectiveCorep

variable {H : Subgroup G} {M : G → Matrix ι ι ℂ} {ω : G → G → Circle}

/-- Adjoint-conjugation characterization of `unitaryCommutant H M` under `hM`. -/
theorem mem_unitaryCommutant_iff_conj (hM : IsUnitaryProjectiveCorep H M ω) (X : Matrix ι ι ℂ) :
    X ∈ unitaryCommutant H M ↔ ∀ h ∈ H, M h * X * (M h)ᴴ = X := by
  rw [mem_unitaryCommutant_iff]
  refine ⟨fun hX h hh ↦ by rw [hX h hh, Matrix.mul_assoc, hM.mul_conjTranspose_self,
    Matrix.mul_one], fun hX h hh ↦ ?_⟩
  calc M h * X = (M h * X * (M h)ᴴ) * M h := by
        rw [Matrix.mul_assoc (M h * X), hM.conjTranspose_mul_self, Matrix.mul_one]
    _ = X * M h := by rw [hX h hh]

/-- **Trace-to-commutant-dimension formula**: for finite `H`, `torsionNumber H M` equals
`(Module.finrank ℂ (unitaryCommutant H M) : ℂ)`. -/
theorem torsionNumber_eq_finrank_unitaryCommutant [Fintype H]
    (hM : IsUnitaryProjectiveCorep H M ω) :
    torsionNumber H M = (Module.finrank ℂ (unitaryCommutant H M) : ℂ) := by
  let W : H → Matrix (ι × ι) (ι × ι) ℂ := fun h ↦ M h ⊗ₖ (M h).map star
  have hW_mul : ∀ h₁ h₂ : H, W (h₁ * h₂) = W h₁ * W h₂ := fun h₁ h₂ ↦ by
    have hm := hM.mul_of_mem h₁.2 h₂
    have hm_star : (M h₁).map star * (M h₂).map star =
        star (ω h₁ h₂ : ℂ) • (M (h₁ * h₂)).map star := by
      have h1 : (M h₁ * M h₂).map star = (M h₁).map star * (M h₂).map star := by
        ext i j; simp [Matrix.mul_apply, map_sum]
      rw [← h1, hm]; ext i j; simp
    dsimp only [W]
    rw [← Matrix.mul_kronecker_mul, hm, hm_star, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, circle_mul_star_self, one_smul]
    rfl
  have htr : (reynoldsProjector W).trace = torsionNumber H M := by
    rw [reynoldsProjector_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      torsionNumber_def]
    simp_rw [W, trace_kronecker_self_map_star]
  have hidem := isIdempotentElem_reynoldsProjector hW_mul
  let e : unitaryCommutant H M ≃ₗ[ℂ]
      LinearMap.range (Matrix.toEuclideanLin (reynoldsProjector W)) :=
    { toFun X := ⟨WithLp.toLp 2 (reshapeEquiv ι ℂ X.1), by
        rw [mem_range_toEuclideanLin_iff_of_isIdempotentElem hidem,
          reynoldsProjector_mulVec_eq_iff hW_mul]
        intro h; dsimp only [W]
        rw [kronecker_self_map_star_mulVec_reshape,
          (hM.mem_unitaryCommutant_iff_conj X.1).mp X.2 h h.2]⟩
      invFun v := ⟨(reshapeEquiv ι ℂ).symm v.1.ofLp, by
        have hv := (reynoldsProjector_mulVec_eq_iff hW_mul v.1.ofLp).mp
          ((mem_range_toEuclideanLin_iff_of_isIdempotentElem hidem v.1).mp v.2)
        rw [hM.mem_unitaryCommutant_iff_conj]
        intro h hh; apply (reshapeEquiv ι ℂ).injective
        rw [← kronecker_self_map_star_mulVec_reshape, LinearEquiv.apply_symm_apply]
        exact hv ⟨h, hh⟩⟩
      left_inv X := Subtype.ext ((reshapeEquiv ι ℂ).symm_apply_apply X.1)
      right_inv v := Subtype.ext (PiLp.ext fun p ↦
        congrFun ((reshapeEquiv ι ℂ).apply_symm_apply v.1.ofLp) p)
      map_add' X Y := Subtype.ext (PiLp.ext fun p ↦ by simp)
      map_smul' c X := Subtype.ext (PiLp.ext fun p ↦ by simp) }
  rw [← htr, trace_reynoldsProjector hW_mul, e.finrank_eq]

/-- Adjoint-conjugation characterization of `corepCommutant H M` under `hM`. -/
theorem mem_corepCommutant_iff_conj (hM : IsUnitaryProjectiveCorep H M ω) (X : Matrix ι ι ℂ) :
    X ∈ corepCommutant H M ↔ ∀ g : G, M g * X.map (scalarAction H g) * (M g)ᴴ = X := by
  rw [mem_corepCommutant_iff]
  refine ⟨fun hX g ↦ by rw [hX g, Matrix.mul_assoc, hM.mul_conjTranspose_self, Matrix.mul_one],
    fun hX g ↦ ?_⟩
  calc M g * X.map (scalarAction H g)
      = (M g * X.map (scalarAction H g) * (M g)ᴴ) * M g := by
        rw [Matrix.mul_assoc (M g * _), hM.conjTranspose_mul_self, Matrix.mul_one]
    _ = X * M g := by rw [hX g]

/-- **Single outside coset characterization of `corepCommutant H M`** via `H` and any `T₀ ∉ H`. -/
theorem mem_corepCommutant_iff_of_notMem (hM : IsUnitaryProjectiveCorep H M ω) {T₀ : G}
    (hT₀ : T₀ ∉ H) (X : Matrix ι ι ℂ) :
    X ∈ corepCommutant H M ↔
      X ∈ unitaryCommutant H M ∧ M T₀ * X.map star * (M T₀)ᴴ = X := by
  refine ⟨fun hX ↦ ⟨fun h hh ↦ by simpa [hh] using hX h,
    by simpa [hT₀] using (hM.mem_corepCommutant_iff_conj X).mp hX T₀⟩, fun ⟨hU, hT⟩ g ↦ ?_⟩
  have hT' : M T₀ * X.map star = X * M T₀ := by
    calc M T₀ * X.map star = (M T₀ * X.map star * (M T₀)ᴴ) * M T₀ := by
          rw [Matrix.mul_assoc (M T₀ * _), hM.conjTranspose_mul_self, Matrix.mul_one]
      _ = X * M T₀ := by rw [hT]
  classical
  by_cases hg : g ∈ H
  · rw [map_scalarAction_of_mem hg]; exact hU g hg
  · rw [map_scalarAction_of_notMem hg]
    have hT₀_inv : T₀⁻¹ ∉ H := mt H.inv_mem_iff.mp hT₀
    have hh : g * T₀⁻¹ ∈ H :=
      (Subgroup.mul_mem_iff_of_index_two hM.index_eq_two).mpr (iff_of_false hg hT₀_inv)
    have hMg : M g = star (ω (g * T₀⁻¹) T₀ : ℂ) • (M (g * T₀⁻¹) * M T₀) := by
      have hm := hM.mul_of_mem hh T₀
      rw [inv_mul_cancel_right] at hm
      rw [hm, smul_smul, circle_star_mul_self, one_smul]
    rw [hMg, Matrix.smul_mul, Matrix.mul_assoc, hT', ← Matrix.mul_assoc, hU _ hh,
      Matrix.mul_assoc, ← Matrix.mul_smul]

/-- `corepCommutant H M` is closed under conjugate transposition `ᴴ`. -/
theorem conjTranspose_mem_corepCommutant (hM : IsUnitaryProjectiveCorep H M ω) {X : Matrix ι ι ℂ}
    (hX : X ∈ corepCommutant H M) : Xᴴ ∈ corepCommutant H M := by
  rw [hM.mem_corepCommutant_iff_conj] at hX ⊢; intro g
  have hg := congrArg Matrix.conjTranspose (hX g)
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, conjTranspose_map_scalarAction] using hg

/-- **Real-to-complex commutant dimension equality**:
`Module.finrank ℝ (corepCommutant H M) = Module.finrank ℂ (unitaryCommutant H M)`. -/
theorem finrank_corepCommutant_eq_finrank_unitaryCommutant
    (hM : IsUnitaryProjectiveCorep H M ω) :
    Module.finrank ℝ (corepCommutant H M) = Module.finrank ℂ (unitaryCommutant H M) := by
  obtain ⟨T₀, hT₀, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hM.index_eq_two
  let τ : Matrix ι ι ℂ → Matrix ι ι ℂ := fun X ↦ M T₀ * X.map star * (M T₀)ᴴ
  have hτ_add : ∀ X Y, τ (X + Y) = τ X + τ Y := fun X Y ↦ by
    dsimp only [τ]; rw [show (X + Y).map star = X.map star + Y.map star by ext; simp,
      Matrix.mul_add, Matrix.add_mul]
  have hτ_smul : ∀ (c : ℂ) X, τ (c • X) = star c • τ X := fun c X ↦ by
    simp only [τ, show (c • X).map star = star c • X.map star by ext; simp,
      Matrix.mul_smul, Matrix.smul_mul]
  have hτ_real : ∀ (r : ℝ) X, τ (r • X) = r • τ X := fun r X ↦ by
    rw [← Complex.coe_smul, hτ_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]
  have hτ_mem : ∀ {X}, X ∈ unitaryCommutant H M → τ X ∈ unitaryCommutant H M := by
    intro X hX; rw [hM.mem_unitaryCommutant_iff_conj]; intro h hh
    let h' := conjElement T₀ h
    have hh' : h' ∈ H := (conjElement_mem_iff hM.index_eq_two T₀ h).mpr hh
    let ζ : ℂ := (ω h T₀ : ℂ) * star (ω T₀ h' : ℂ)
    have hζ : ζ * star ζ = 1 := by
      have h1 : ζ * star ζ =
          ((ω h T₀ : ℂ) * star (ω h T₀ : ℂ)) * (star (ω T₀ h' : ℂ) * (ω T₀ h' : ℂ)) := by
        dsimp only [ζ]; rw [star_mul', star_star]; ring
      rw [h1, circle_mul_star_self, circle_star_mul_self, mul_one]
    have hinter : M h * M T₀ = ζ • (M T₀ * (M h').map star) := by
      rw [hM.mul_of_notMem hT₀ h', mul_conjElement_eq, smul_smul, mul_assoc,
        circle_star_mul_self, mul_one, ← hM.mul_of_mem hh T₀]
    have hinterH : (M T₀)ᴴ * (M h)ᴴ = star ζ • (((M h').map star)ᴴ * (M T₀)ᴴ) := by
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hinter
    have hX' : (M h').map star * X.map star * ((M h').map star)ᴴ = X.map star := by
      have hconj := (hM.mem_unitaryCommutant_iff_conj X).mp hX h' hh'
      rw [← (by ext; simp [Matrix.mul_apply, map_sum] :
        (M h' * X * (M h')ᴴ).map star = (M h').map star * X.map star * ((M h').map star)ᴴ), hconj]
    calc M h * τ X * (M h)ᴴ = (M h * M T₀) * X.map star * ((M T₀)ᴴ * (M h)ᴴ) := by
          simp only [τ, Matrix.mul_assoc]
      _ = (ζ * star ζ) •
            (M T₀ * ((M h').map star * X.map star * ((M h').map star)ᴴ) * (M T₀)ᴴ) := by
          rw [hinter, hinterH]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
            mul_comm (star ζ) ζ]
      _ = τ X := by rw [hζ, one_smul, hX']
  have hτ_sq : ∀ {X}, X ∈ unitaryCommutant H M → τ (τ X) = X := fun {X} hX ↦ by
    have hmap : (τ X).map star = (M T₀).map star * X * ((M T₀).map star)ᴴ := by
      ext; simp [τ, Matrix.mul_apply]
    have hsq := hM.mul_map_star_self_of_notMem hT₀
    have hsqH : ((M T₀).map star)ᴴ * (M T₀)ᴴ = star (ω T₀ T₀ : ℂ) • (M (T₀ ^ 2))ᴴ := by
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] using
        congrArg Matrix.conjTranspose hsq
    calc τ (τ X) = (M T₀ * (M T₀).map star) * X * (((M T₀).map star)ᴴ * (M T₀)ᴴ) := by
          dsimp only [τ]; rw [hmap]; simp only [Matrix.mul_assoc]
      _ = ((ω T₀ T₀ : ℂ) * star (ω T₀ T₀ : ℂ)) • (M (T₀ ^ 2) * X * (M (T₀ ^ 2))ᴴ) := by
          rw [hsq, hsqH]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc, mul_comm (star (ω T₀ T₀ : ℂ)) (ω T₀ T₀ : ℂ)]
      _ = X := by
          rw [circle_mul_star_self, one_smul,
            (hM.mem_unitaryCommutant_iff_conj X).mp hX _ (sq_mem_of_notMem hM.index_eq_two hT₀)]
  have hmem_C : ∀ X, X ∈ corepCommutant H M ↔ X ∈ unitaryCommutant H M ∧ τ X = X :=
    fun X ↦ hM.mem_corepCommutant_iff_of_notMem hT₀ X
  let U_R : Submodule ℝ (Matrix ι ι ℂ) := (unitaryCommutant H M).toSubmodule.restrictScalars ℝ
  let decomp : (corepCommutant H M × corepCommutant H M) ≃ₗ[ℝ] U_R :=
    { toFun p := ⟨p.1.1 + Complex.I • p.2.1,
        (unitaryCommutant H M).add_mem ((hmem_C p.1.1).mp p.1.2).1
          ((unitaryCommutant H M).smul_mem ((hmem_C p.2.1).mp p.2.2).1 Complex.I)⟩
      invFun x :=
        (⟨(2 : ℝ)⁻¹ • (x.1 + τ x.1), (hmem_C _).mpr
            ⟨by rw [← Complex.coe_smul]
                exact (unitaryCommutant H M).smul_mem
                  ((unitaryCommutant H M).add_mem x.2 (hτ_mem x.2)) _,
             by rw [hτ_real, hτ_add, hτ_sq x.2, add_comm]⟩⟩,
         ⟨(2 : ℝ)⁻¹ • (-(Complex.I • (x.1 - τ x.1))), (hmem_C _).mpr
            ⟨by rw [← Complex.coe_smul]
                exact (unitaryCommutant H M).smul_mem ((unitaryCommutant H M).neg_mem
                  ((unitaryCommutant H M).smul_mem
                    ((unitaryCommutant H M).sub_mem x.2 (hτ_mem x.2)) Complex.I)) _,
             by have hsub : τ (x.1 - τ x.1) = τ x.1 - x.1 := by
                  rw [sub_eq_add_neg, hτ_add, ← neg_one_smul ℂ (τ x.1), hτ_smul, star_neg,
                    star_one, neg_one_smul, hτ_sq x.2, sub_eq_add_neg]
                have hneg : ∀ Y, τ (-Y) = -τ Y := fun Y ↦ by
                  rw [← neg_one_smul ℂ Y, hτ_smul, star_neg, star_one, neg_one_smul]
                rw [hτ_real, hneg, hτ_smul, hsub, Complex.star_def, Complex.conj_I, neg_smul,
                  neg_neg, ← neg_sub x.1 (τ x.1), smul_neg]⟩⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        have hτab : τ (a.1 + Complex.I • b.1) = a.1 - Complex.I • b.1 := by
          rw [hτ_add, hτ_smul, ((hmem_C a.1).mp a.2).2, ((hmem_C b.1).mp b.2).2,
            Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
        apply Prod.ext <;> apply Subtype.ext <;> change (2 : ℝ)⁻¹ • _ = _
        · rw [hτab, show a.1 + Complex.I • b.1 + (a.1 - Complex.I • b.1) = (2 : ℝ) • a.1 by
            rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        · rw [hτab, show a.1 + Complex.I • b.1 - (a.1 - Complex.I • b.1) =
              (2 : ℝ) • (Complex.I • b.1) by rw [two_smul]; abel,
            ← Complex.coe_smul (2 : ℝ), smul_comm Complex.I, Complex.coe_smul, smul_smul,
            Complex.I_mul_I, neg_one_smul, smul_neg (2 : ℝ), neg_neg, smul_smul,
            inv_mul_cancel₀ two_ne_zero, one_smul]
      right_inv x := Subtype.ext <| by
        change (2 : ℝ)⁻¹ • (x.1 + τ x.1) +
          Complex.I • ((2 : ℝ)⁻¹ • (-(Complex.I • (x.1 - τ x.1)))) = x.1
        rw [← Complex.coe_smul (2 : ℝ)⁻¹, ← Complex.coe_smul (2 : ℝ)⁻¹, smul_comm Complex.I,
          smul_neg, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul, neg_neg, ← smul_add,
          show (x.1 + τ x.1) + (x.1 - τ x.1) = (2 : ℂ) • x.1 by rw [two_smul]; abel, smul_smul]
        push_cast; rw [inv_mul_cancel₀ two_ne_zero, one_smul]
      map_add' p q := Subtype.ext <| by
        change (p.1.1 + q.1.1) + Complex.I • (p.2.1 + q.2.1) =
          (p.1.1 + Complex.I • p.2.1) + (q.1.1 + Complex.I • q.2.1)
        rw [smul_add]; abel
      map_smul' r p := Subtype.ext <| by
        change r • p.1.1 + Complex.I • (r • p.2.1) = r • (p.1.1 + Complex.I • p.2.1)
        rw [smul_add, ← Complex.coe_smul r p.2.1, smul_comm Complex.I, Complex.coe_smul] }
  have h1 := decomp.finrank_eq
  rw [Module.finrank_prod] at h1
  have h2 := Module.finrank_mul_finrank ℝ ℂ (unitaryCommutant H M).toSubmodule
  rw [Complex.finrank_real_complex] at h2
  change 2 * Module.finrank ℂ (unitaryCommutant H M) = Module.finrank ℝ U_R at h2
  omega

/-- **Hermitian Schur's lemma (scalar criterion)**: for `[Nonempty ι]`, `IsIrreducibleCorep H M`
holds iff every `Γ ∈ hermitianCorepCommutant H M` is `(r : ℂ) • 1` for some `r : ℝ`. -/
theorem isIrreducibleCorep_iff_forall_hermitianCorepCommutant_eq_smul_one [Nonempty ι]
    (hM : IsUnitaryProjectiveCorep H M ω) :
    IsIrreducibleCorep H M ↔
      ∀ Γ ∈ hermitianCorepCommutant H M, ∃ r : ℝ, Γ = (r : ℂ) • 1 := by
  have hone_lin : (1 : Matrix ι ι ℂ).toEuclideanLin = LinearMap.id := by ext v i; simp
  rw [isIrreducibleCorep_iff]
  refine ⟨fun hirr Γ ⟨hΓ_herm, hΓ_comm⟩ ↦ ?_, fun hscal ↦ ⟨‹Nonempty ι›, fun W hW ↦ ?_⟩⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    let μ : ℝ := hΓ_herm.eigenvalues i₀
    let E := Module.End.eigenspace Γ.toEuclideanLin (μ : ℂ)
    have hE_ne_bot : E ≠ ⊥ := fun h0 ↦ hΓ_herm.eigenvectorBasis.orthonormal.ne_zero i₀
      ((Submodule.mem_bot ℂ).mp (h0 ▸ Module.End.mem_eigenspace_iff.mpr
        (hΓ_herm.toEuclideanLin_eigenvectorBasis i₀)))
    have hE_top : E = ⊤ :=
      (hirr.2 E (isCorepInvariant_eigenspace hΓ_comm μ)).resolve_left hE_ne_bot
    refine ⟨μ, Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)⟩
    rw [Module.End.mem_eigenspace_iff.mp (hE_top ▸ Submodule.mem_top : v ∈ E), map_smul, hone_lin]
    rfl
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨hW_ne_bot, hW_ne_top⟩
    let P : Matrix ι ι ℂ := Matrix.toEuclideanLin.symm W.starProjection.toLinearMap
    have hP_app : ∀ v : EuclideanSpace ℂ ι, P.toEuclideanLin v = W.starProjection v := fun v ↦ by
      simp [P]
    have hP_herm : P.IsHermitian := Matrix.toEuclideanLin.injective <| LinearMap.ext fun y ↦
      ext_inner_left ℂ fun x ↦ by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          hP_app, hP_app]
        exact Submodule.inner_starProjection_left_eq_right (K := W) x y
    have hP_inter : ∀ g v,
        W.starProjection (corepAction H M g v) = corepAction H M g (W.starProjection v) := by
      intro g v
      have h0 : W.starProjection (corepAction H M g (v - W.starProjection v)) = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff]
        exact ((isCorepInvariant_iff _ _ _).mp (hW.orthogonal hM)) g _
          (Submodule.sub_starProjection_mem_orthogonal v)
      calc W.starProjection (corepAction H M g v)
          = W.starProjection (corepAction H M g (W.starProjection v) +
              corepAction H M g (v - W.starProjection v)) := by
            rw [← corepAction_add, add_sub_cancel]
        _ = corepAction H M g (W.starProjection v) := by
            rw [map_add, h0, add_zero, Submodule.starProjection_eq_self_iff.mpr
              (((isCorepInvariant_iff _ _ _).mp hW) g _ (Submodule.starProjection_apply_mem W v))]
    have hP_comm : P ∈ corepCommutant H M := fun g ↦
      Matrix.toEuclideanLin.injective <| LinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
        let v' : EuclideanSpace ℂ ι := WithLp.toLp 2 (scalarAction H g ∘ v.ofLp)
        have hv'_comp : scalarAction H g ∘ v'.ofLp = v.ofLp := by ext j; simp [v']
        have hsemi : scalarAction H g ∘ (P *ᵥ v'.ofLp) = P.map (scalarAction H g) *ᵥ v.ofLp := by
          ext j; simp only [Function.comp_apply, Matrix.mulVec, dotProduct,
            ← scalarRingEquiv_apply, map_sum, map_mul]
          simp_rw [scalarRingEquiv_apply, v', Function.comp_apply, scalarAction_self]; rfl
        have hi := congrArg (fun u : EuclideanSpace ℂ ι ↦ u.ofLp i) (hP_inter g v').symm
        rw [← hP_app, ← hP_app] at hi
        change ((M g * P.map (scalarAction H g)) *ᵥ v.ofLp) i = ((P * M g) *ᵥ v.ofLp) i
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        simpa [Matrix.toLpLin_apply, ofLp_corepAction, hv'_comp, hsemi] using hi
    obtain ⟨r, hr⟩ := hscal P ⟨hP_herm, hP_comm⟩
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
    have hr1 : (r : ℂ) = 1 := by
      have hw_eq : (r : ℂ) • w = w := by
        have h := Submodule.starProjection_eq_self_iff.mpr hw_mem
        rwa [← hP_app, hr, map_smul, hone_lin, LinearMap.smul_apply, LinearMap.id_apply] at h
      by_contra hr_ne
      exact hw_ne ((smul_eq_zero.mp (by rw [sub_smul, one_smul, hw_eq, sub_self] :
        ((r : ℂ) - 1) • w = 0)).resolve_left (sub_ne_zero.mpr hr_ne))
    have hW_orth_ne_bot : Wᗮ ≠ ⊥ := fun h0 ↦ hW_ne_top <| by
      calc W = W ⊔ Wᗮ := by rw [h0, sup_bot_eq]
        _ = ⊤ := W.isCompl_orthogonal.sup_eq_top
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne_bot
    have hu_eq : P.toEuclideanLin u = 0 := by
      rw [hP_app, Submodule.starProjection_apply_eq_zero_iff]; exact hu_mem
    rw [hr, hr1, one_smul, hone_lin] at hu_eq; exact hu_ne hu_eq

/-- **Hermitian Schur's lemma (dimension criterion)**: for `[Nonempty ι]`,
`IsIrreducibleCorep H M ↔ Module.finrank ℝ (hermitianCorepCommutant H M) = 1`. -/
theorem isIrreducibleCorep_iff_finrank_hermitianCorepCommutant_eq_one [Nonempty ι]
    (hM : IsUnitaryProjectiveCorep H M ω) :
    IsIrreducibleCorep H M ↔ Module.finrank ℝ (hermitianCorepCommutant H M) = 1 := by
  rw [hM.isIrreducibleCorep_iff_forall_hermitianCorepCommutant_eq_smul_one]
  let oneH : hermitianCorepCommutant H M :=
    ⟨1, Matrix.isHermitian_one, (corepCommutant H M).one_mem⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hone_ne : oneH ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun (congrArg Subtype.val h0) i₀) i₀; simp [oneH] at hval
  let S : Submodule ℝ (hermitianCorepCommutant H M) := Submodule.span ℝ {oneH}
  have hfin_S : Module.finrank ℝ S = 1 := finrank_span_singleton hone_ne
  refine ⟨fun hscal ↦ ?_, fun hfin Γ hΓ ↦ ?_⟩
  · have htop : S = ⊤ := eq_top_iff.mpr fun ⟨Γ, hΓ⟩ _ ↦ by
      obtain ⟨r, hr⟩ := hscal Γ hΓ
      exact Submodule.mem_span_singleton.mpr
        ⟨r, Subtype.ext (by simpa [oneH, Complex.coe_smul] using hr.symm)⟩
    rw [← finrank_top ℝ (hermitianCorepCommutant H M), ← htop, hfin_S]
  · have htop : S = ⊤ :=
      Submodule.eq_of_le_of_finrank_eq le_top (by rw [hfin_S, finrank_top, hfin])
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      ((htop.symm ▸ Submodule.mem_top : (⟨Γ, hΓ⟩ : hermitianCorepCommutant H M) ∈ S))
    exact ⟨r, by simpa [oneH, Complex.coe_smul] using (congrArg Subtype.val hr).symm⟩

/-- **Irreducibility from unitary subrepresentation**: if `hM.unitarySubrep` is irreducible as a
projective representation (`TauCeti.IsIrreducibleProjectiveRep`), then `IsIrreducibleCorep H M`. -/
theorem isIrreducibleCorep_of_unitarySubrep (hM : IsUnitaryProjectiveCorep H M ω)
    (hirr : TauCeti.IsIrreducibleProjectiveRep hM.unitarySubrep) :
    IsIrreducibleCorep H M := by
  have hnt := hirr.nontrivial
  have hne : Nonempty ι := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    exact not_subsingleton (EuclideanSpace ℂ ι) inferInstance
  rw [isIrreducibleCorep_iff]
  refine ⟨hne, fun W hW ↦ hirr.eq_bot_or_eq_top ?_⟩
  rw [TauCeti.isProjectiveSubmodule_iff]
  rw [isCorepInvariant_iff] at hW
  intro h w hw; rw [hM.unitarySubrep_apply, ← corepAction_of_mem H M h.2]; exact hW h w hw

/-- **Wigner real-type criterion (`R = 1`)**: when `hM.unitarySubrep` is irreducible as a
projective representation on `H`, `Module.finrank ℝ (corepCommutant H M) = 1`. -/
theorem finrank_corepCommutant_eq_one_of_unitarySubrep (hM : IsUnitaryProjectiveCorep H M ω)
    (hirr : TauCeti.IsIrreducibleProjectiveRep hM.unitarySubrep) :
    Module.finrank ℝ (corepCommutant H M) = 1 := by
  rw [hM.finrank_corepCommutant_eq_finrank_unitaryCommutant]
  obtain ⟨i₀⟩ := (hM.isIrreducibleCorep_of_unitarySubrep hirr).nonempty
  let oneU : unitaryCommutant H M := ⟨1, (unitaryCommutant H M).one_mem⟩
  have hone_ne : oneU ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun (congrArg Subtype.val h0) i₀) i₀; simp [oneU] at hval
  have htop : Submodule.span ℂ {oneU} = ⊤ := eq_top_iff.mpr fun ⟨X, hX⟩ _ ↦ by
    have hinter : TauCeti.IsProjectiveIntertwining hM.unitarySubrep hM.unitarySubrep
        X.toEuclideanLin := by
      rw [TauCeti.isProjectiveIntertwining_iff]; intro h v
      rw [hM.unitarySubrep_apply, hM.unitarySubrep_apply]
      change Matrix.toLpLin 2 2 X (Matrix.toLpLin 2 2 (M h) v) =
        Matrix.toLpLin 2 2 (M h) (Matrix.toLpLin 2 2 X v)
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hX h h.2]
    obtain ⟨c, hc⟩ := hirr.exists_eq_smul_id hinter
    have hX_eq : X = c • 1 := Matrix.toEuclideanLin.injective <| by
      rw [hc, map_smul]; congr 1; ext v i; simp
    exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hX_eq.symm⟩
  rw [← finrank_top ℂ (unitaryCommutant H M), ← htop, finrank_span_singleton hone_ne]

end IsUnitaryProjectiveCorep

end CommutantAndSchur

end PaperLib.Antiunitary
