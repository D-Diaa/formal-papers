module

public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.HermitianModularForms
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.SimilitudeTubeDomain
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.SiegelPicardDomain
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.HermitianFourierExpansion
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.CanonicalAutomorphyFactor
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.UnitaryDoublingCayley
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.UnitaryDoublingPullback
public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.TubeFourierJacobi

import Mathlib.Tactic.Ring

/-!
# Unitary and Hermitian Tube Modular Forms: Boundary Restriction and Garrett Doubling Pullbacks

This module is the primary entry point for unitary and Hermitian tube modular forms, algebraic
`q`-expansions, and Fourier–Jacobi formalism, developing boundary restriction `w = 0` from
general-signature unitary tube modular forms `UnitaryTubeModularForm` to `HermitianModularForm`
and Garrett doubling pullbacks along both equal-signature (`GU(n₁, n₁) × GU(n₂, n₂) → GU(n₁+n₂)`)
and mixed-signature (`GU(r, s) × GU(s, r) → GU(r+s, r+s)`) embeddings, together with preservation of
subring `R`-integrality of Fourier and Fourier–Jacobi `q`-expansions.

All results are proved strictly from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.HermitianModular.tubeSplitUOfUJ`,
  `PaperLib.HermitianModular.uToGUPosHom`,
  `PaperLib.HermitianModular.UnitaryTubeModularForm.restrictBoundary`:
  boundary embedding `U(J_s) →* U(S_{γ₀})` and restriction of tube modular forms to `w = 0`.
* `PaperLib.HermitianModular.splitBlockHermitianLattice`,
  `PaperLib.HermitianModular.splitDoublingJointCoeff`:
  block-diagonal lattices and joint double Fourier coefficients under Garrett doubling pullback.

## Main results

* `PaperLib.HermitianModular.uToGUPos_tubeSplitUOfUJ_smul_tubeSubdomainEmbedSpace`,
  `PaperLib.HermitianModular.val_tubeWeightFactor_tubeSplitUOfUJ`,
  `PaperLib.HermitianModular.tubeWeightSlash_tubeSubdomainEmbedSpace`:
  boundary equivariance and intertwining of weight factors and slash operators along `w = 0`.
* `PaperLib.HermitianModular.isArithmeticHermitianModularForm_restrictBoundary`:
  preservation of `R`-integrality under boundary restriction `w = 0`.
* `PaperLib.HermitianModular.splitDoublingJointCoeff_mem_subring`,
  `PaperLib.HermitianModular.hasSum_splitDoublingPullback`,
  `PaperLib.HermitianModular.hasHermitianFourierExpansion_splitDoublingPullback_left`,
  `PaperLib.HermitianModular.hermitianWeightSlash_splitDoublingEmbed`,
  `PaperLib.HermitianModular.hermitianWeightSlash_mixedSignatureDoublingEmbed`:
  Garrett doubling pullback of modular forms and preservation of `R`-integral `q`-expansions.

## References

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. 93,
  Amer. Math. Soc., 1997, ISBN 978-0-8218-0574-9.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Math. Surveys Monogr. 82,
  Amer. Math. Soc., 2000, ISBN 978-0-8218-2671-3.
* P. B. Garrett, *Pullbacks of Eisenstein series; applications*, Automorphic forms of several
  variables (Katata, 1983), Progr. Math. 46, Birkhäuser, 1984, pp. 114–137,
  ISBN 978-0-8176-3172-7.
-/

public section

noncomputable section

open Matrix
open UnitarySimilitude
open PaperLib.UnitarySimilitude
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace PaperLib.HermitianModular

private lemma det_ne_zero_of_isUnit_mat {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) : M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero

private lemma trace_fromBlocks {m n α : Type*} [Fintype m] [Fintype n] [AddCommMonoid α]
    (A : Matrix m m α) (B : Matrix m n α) (C : Matrix n m α) (D : Matrix n n α) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-! ### 1. Boundary Restriction `w = 0` via `tubeSplitEmbedMat` -/

section BoundaryRestriction

/-- Conversion `U(J_s) →* U(S_{γ₀})` embedding `U(s, s)` into `U(r, s)` along `w = 0`. -/
def tubeSplitUOfUJ (s : Type*) {t : Type*} [Fintype s] [DecidableEq s] [Fintype t]
    [DecidableEq t] (γ₀ : GL t ℂ) :
    U (Matrix.J s ℂ) →* U (skewTubeForm s (γ₀ : Matrix t t ℂ)) :=
  (tubeSplitEmbedU (γ₀ : Matrix t t ℂ)).comp
    { toFun := fun g ↦ ⟨g.1, by
        have hg : (g.1 : Matrix (s ⊕ s) (s ⊕ s) ℂ) * Matrix.J s ℂ *
            (g.1 : Matrix (s ⊕ s) (s ⊕ s) ℂ)ᴴ = Matrix.J s ℂ := mem_U_iff.mp g.2
        have hJ : -(skewSplitForm s ℂ) = Matrix.J s ℂ := by
          rw [skewSplitForm_def, Matrix.J, fromBlocks_neg, neg_zero, neg_neg]
        refine mem_U_iff.mpr ?_
        rw [hJ]
        exact hg⟩
      map_one' := by ext1; rfl
      map_mul' _ _ := by ext1; rfl }

@[simp] theorem coe_tubeSplitUOfUJ (s : Type*) {t : Type*} [Fintype s] [DecidableEq s] [Fintype t]
    [DecidableEq t] (γ₀ : GL t ℂ) (g : U (Matrix.J s ℂ)) :
    ((tubeSplitUOfUJ s γ₀ g).1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) =
      tubeSplitEmbedMat t (g.1 : Matrix (s ⊕ s) (s ⊕ s) ℂ) := by
  unfold tubeSplitUOfUJ
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  exact coe_tubeSplitEmbedU_val (γ₀ : Matrix t t ℂ) _

theorem det_tubeSplitEmbedMat (s t : Type*) [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (M : Matrix (s ⊕ s) (s ⊕ s) ℂ) :
    (tubeSplitEmbedMat t M).det = M.det := by
  let e : (s ⊕ s) ⊕ t ≃ (s ⊕ t) ⊕ s :=
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr i) => Sum.inr i
        | Sum.inr j => Sum.inl (Sum.inr j)
      invFun := fun y ↦ match y with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr j) => Sum.inr j
        | Sum.inr i => Sum.inl (Sum.inr i)
      left_inv := fun x ↦ by rcases x with (i | i) | j <;> rfl
      right_inv := fun y ↦ by rcases y with (i | j) | i <;> rfl }
  have hsub : (tubeSplitEmbedMat t M).submatrix e e =
      fromBlocks M 0 0 (1 : Matrix t t ℂ) := by
    ext x y
    rcases x with (i | i) | j <;> rcases y with (i' | i') | j' <;>
      simp [e, tubeSplitEmbedMat_def, tubeCol_inl, tubeCol_inr, tubeRow_inl, tubeRow_inr,
        Matrix.one_apply] <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e (tubeSplitEmbedMat t M), hsub,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Canonical monoid homomorphism `U S →* GUPos S`. -/
def uToGUPosHom {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ)
    [HasFaithfulSMulForm S] : U S →* GUPos S where
  toFun := uToGUPos S
  map_one' := by ext1; ext1; ext1; simp
  map_mul' _ _ := by ext1; ext1; ext1; simp

@[simp] theorem coe_uToGUPosHom {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ)
    [HasFaithfulSMulForm S] (g : U S) : uToGUPosHom S g = uToGUPos S g := by
  unfold uToGUPosHom; rfl

/-- Equivariance of `tubeSubdomainEmbedSpace` under `tubeSplitUOfUJ`. -/
theorem uToGUPos_tubeSplitUOfUJ_smul_tubeSubdomainEmbedSpace {s t : Type*} [Fintype s]
    [DecidableEq s] [Nonempty s] [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (g : U (Matrix.J s ℂ))
    (τ : HermitianUpperHalfSpace s) :
    let _ := Fact.mk hγ_pos
    uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ g) •
        tubeSubdomainEmbedSpace γ₀ τ =
      tubeSubdomainEmbedSpace γ₀ (uToGUPos (Matrix.J s ℂ) g • τ) := by
  let _ : Fact (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef := Fact.mk hγ_pos
  apply UnitaryTubeSpace.coe_inj.mp
  rw [val_smul_GUPos_tube, val_tubeSubdomainEmbedSpace, val_tubeSubdomainEmbedSpace,
    coe_uToGUPos, coe_tubeSplitUOfUJ, val_smul_GUPos, splitUnitaryAct_def, coe_uToGUPos]
  simp [tubeAct_def, tubeMu_def, tubeSplitEmbedMat_def, tubePoint_def, tubeCol_mul]

theorem det_tubeMu_tubeSplitUOfUJ {s t : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ) (g : U (Matrix.J s ℂ))
    (τ : HermitianUpperHalfSpace s) :
    (tubeMu ((uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))
        (tubeSplitUOfUJ s γ₀ g)).1.1 : Matrix _ _ ℂ)
        (tubeSubdomainEmbedSpace γ₀ τ).val).det =
      (hermitianMu ((uToGUPos (Matrix.J s ℂ) g).1.1 : Matrix _ _ ℂ) τ.val).det := by
  rw [coe_uToGUPos, coe_uToGUPos, coe_tubeSplitUOfUJ, val_tubeSubdomainEmbedSpace,
    tubeMu_def, hermitianMu_def, tubeSplitEmbedMat_def, tubePoint_def]
  simp

theorem det_tubeLambda_tubeSplitUOfUJ {s t : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (g : U (Matrix.J s ℂ))
    (τ : HermitianUpperHalfSpace s) :
    (tubeLambda γ₀ ((uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ))
        (tubeSplitUOfUJ s γ₀ g)).1.1 : Matrix _ _ ℂ)
        (tubeSubdomainEmbedSpace γ₀ τ).val).det =
      (hermitianLambda ((uToGUPos (Matrix.J s ℂ) g).1.1 : Matrix _ _ ℂ) τ.val).det := by
  have h1 := det_mul_det_tubeLambda_eq_det_tubeMu hγ_pos
    (tubeSubdomainEmbedSpace γ₀ τ).isIn_domain (tubeSplitUOfUJ s γ₀ g)
  have h2 := det_mul_det_hermitianLambda_eq_pow_mul_det_hermitianMu
    (uToGUPos (Matrix.J s ℂ) g) τ
  rw [similitudeReal_uToGUPos, Complex.ofReal_one, one_pow, one_mul, coe_uToGUPos] at h2
  have hdet_g : (g.1 : Matrix (s ⊕ s) (s ⊕ s) ℂ).det ≠ 0 :=
    det_ne_zero_of_isUnit_mat (Units.isUnit g.1)
  have hdet_eq : ((tubeSplitUOfUJ s γ₀ g).1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ).det =
      (g.1 : Matrix (s ⊕ s) (s ⊕ s) ℂ).det := by
    rw [coe_tubeSplitUOfUJ, det_tubeSplitEmbedMat]
  have hmu := det_tubeMu_tubeSplitUOfUJ γ₀ g τ
  simp only [coe_uToGUPos] at hmu ⊢
  rw [hdet_eq] at h1
  exact mul_left_cancel₀ hdet_g (h1.trans (hmu.trans h2.symm))

theorem val_tubeWeightFactor_tubeSplitUOfUJ {s t : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (k₁ k₂ : ℤ) (g : U (Matrix.J s ℂ))
    (τ : HermitianUpperHalfSpace s) :
    (tubeWeightFactor hγ_pos k₁ k₂
        (uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ g))
        (tubeSubdomainEmbedSpace γ₀ τ) : ℂ) =
      (hermitianWeightFactor s k₁ k₂ (uToGUPos (Matrix.J s ℂ) g) τ : ℂ) := by
  rw [val_tubeWeightFactor_apply, val_hermitianWeightFactor_apply,
    det_tubeMu_tubeSplitUOfUJ, det_tubeLambda_tubeSplitUOfUJ hγ_pos]

/-- Boundary restriction `w = 0` intertwines `tubeWeightSlash` under `tubeSplitUOfUJ` with
`hermitianWeightSlash`. -/
theorem tubeWeightSlash_tubeSubdomainEmbedSpace {s t : Type*} [Fintype s] [DecidableEq s]
    [Nonempty s] [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (k₁ k₂ : ℤ) (g : U (Matrix.J s ℂ))
    (f : UnitaryTubeSpace (s := s) γ₀ → ℂ) (τ : HermitianUpperHalfSpace s) :
    tubeWeightSlash hγ_pos k₁ k₂
        (uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ g)) f
        (tubeSubdomainEmbedSpace γ₀ τ) =
      hermitianWeightSlash s k₁ k₂ (uToGUPos (Matrix.J s ℂ) g)
        (fun τ' ↦ f (tubeSubdomainEmbedSpace γ₀ τ')) τ := by
  let _ := Fact.mk hγ_pos
  rw [tubeWeightSlash_apply, hermitianWeightSlash_apply, smul_eq_mul, smul_eq_mul,
    det_tubeMu_tubeSplitUOfUJ, det_tubeLambda_tubeSplitUOfUJ hγ_pos,
    ← smul_GUPos_tube_eq, uToGUPos_tubeSplitUOfUJ_smul_tubeSubdomainEmbedSpace hγ_pos]

/-- Restriction of a `UnitaryTubeModularForm` along `w = 0` yields a `HermitianModularForm`
preserving `R`-integrality of Fourier coefficients. -/
def UnitaryTubeModularForm.restrictBoundary {s t : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    {hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef}
    {Γ : Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix s s ℂ)} {k₁ k₂ : ℤ}
    (f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂)
    (Γ₀ : Subgroup (U (Matrix.J s ℂ))) (χ₀ : (Γ₀.map (uToGUPosHom (Matrix.J s ℂ))) →* ℂˣ)
    (hΓ : ∀ g ∈ Γ₀,
      ∃ h : uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ g) ∈ Γ,
      ∀ hg : uToGUPosHom (Matrix.J s ℂ) g ∈ Γ₀.map (uToGUPosHom (Matrix.J s ℂ)),
        χ₀ ⟨uToGUPosHom (Matrix.J s ℂ) g, hg⟩ =
          χ ⟨uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ g), h⟩) :
    HermitianModularForm s (Γ₀.map (uToGUPosHom (Matrix.J s ℂ))) χ₀ L k₁ k₂ where
  toFun τ := f (tubeSubdomainEmbedSpace γ₀ τ)
  automorphic' := by
    let _ : Fact (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef := Fact.mk hγ_pos
    rw [AutomorphyFactor.mem_classicalAutomorphicSubmodule_iff_apply]
    rintro ⟨gG, gU, hgU, hgg⟩ τ
    obtain ⟨hmem, hχ⟩ := hΓ gU hgU
    have hχ' : χ₀ ⟨gG, ⟨gU, hgU, hgg⟩⟩ =
        χ ⟨uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ gU), hmem⟩ := by
      subst hgg; exact hχ _
    have hf := (AutomorphyFactor.mem_classicalAutomorphicSubmodule_iff_apply).mp f.automorphic'
      ⟨uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ gU), hmem⟩
      (tubeSubdomainEmbedSpace γ₀ τ)
    have hsm : gG • τ = uToGUPos (Matrix.J s ℂ) gU • τ := by rw [← hgg, coe_uToGUPosHom]
    have hact : (⟨uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ gU), hmem⟩ :
        Γ).1 • tubeSubdomainEmbedSpace γ₀ τ =
        tubeSubdomainEmbedSpace γ₀ (uToGUPos (Matrix.J s ℂ) gU • τ) :=
      uToGUPos_tubeSplitUOfUJ_smul_tubeSubdomainEmbedSpace hγ_pos gU τ
    have hj := val_tubeWeightFactor_tubeSplitUOfUJ hγ_pos k₁ k₂ gU τ
    have hjg : (hermitianWeightFactor s k₁ k₂ gG τ : ℂ) =
        (hermitianWeightFactor s k₁ k₂ (uToGUPos (Matrix.J s ℂ) gU) τ : ℂ) := by
      rw [← hgg, coe_uToGUPosHom]
    simp only [Units.smul_def, _root_.zpow_neg_one, Units.val_inv_eq_inv_val, smul_eq_mul,
      UnitaryTubeModularForm.toFun_eq_coe] at hf ⊢
    rw [hχ', hjg, ← hj, hsm]
    simpa only [hact] using hf
  holomorphic' := f.holomorphic'.comp_tubeSubdomainEmbedSpace
  bounded_strip' := (isBoundedOnHermitianStrip_iff _).mpr fun Y₀ hY₀ ↦ by
    obtain ⟨C, hC⟩ := (isBoundedOnTubeStrip_iff _).mp f.bounded_strip' ((2 : ℂ) • Y₀) (by
      rw [show (2 : ℂ) • Y₀ = (2 : ℝ) • Y₀ by ext i j; simp [Complex.real_smul]]
      exact hY₀.smul (by norm_num : (0 : ℝ) < 2))
    refine ⟨C, fun τ hτ ↦ hC (tubeSubdomainEmbedSpace γ₀ τ) ?_⟩
    rw [val_tubeSubdomainEmbedSpace, tubeKernel_tubePoint]
    simp only [conjTranspose_zero, Matrix.zero_mul, sub_zero]
    have him : Complex.I • (τ.valᴴ - τ.val) = (2 : ℂ) • τ.val.hermitianIm := by
      ext i j; simp only [hermitianIm_def, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.conjTranspose_apply, smul_eq_mul]
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [him, ← smul_sub, show (2 : ℂ) • (τ.val.hermitianIm - Y₀) =
      (2 : ℝ) • (τ.val.hermitianIm - Y₀) by ext i j; simp [Complex.real_smul]]
    exact hτ.smul (by norm_num : (0 : ℝ) ≤ 2)
  hasFourier' := by
    obtain ⟨FJ, hFJ, hsFJ⟩ := f.hasFJ'
    exact ⟨fun β ↦ FJ β 0, hasHermitianFourierExpansion_tubeSubdomainEmbed hFJ, fun τ ↦ by
      simpa [tau_tubeSubdomainEmbedSpace, w_tubeSubdomainEmbedSpace] using
        hsFJ (tubeSubdomainEmbedSpace γ₀ τ)⟩

theorem isArithmeticHermitianModularForm_restrictBoundary {s t : Type*} [Fintype s] [DecidableEq s]
    [Nonempty s] [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    {hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef}
    {Γ : Subgroup (GUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)))} {χ : Γ →* ℂˣ}
    {L : AddSubgroup (Matrix s s ℂ)} {k₁ k₂ : ℤ} {R : Subring ℂ}
    {f : UnitaryTubeModularForm s γ₀ hγ_pos Γ χ L k₁ k₂}
    (hfR : IsArithmeticTubeModularForm {0} R f)
    (Γ₀ : Subgroup (U (Matrix.J s ℂ))) (χ₀ : (Γ₀.map (uToGUPosHom (Matrix.J s ℂ))) →* ℂˣ)
    (hΓ : ∀ g ∈ Γ₀,
      ∃ h : uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ g) ∈ Γ,
      ∀ hg : uToGUPosHom (Matrix.J s ℂ) g ∈ Γ₀.map (uToGUPosHom (Matrix.J s ℂ)),
        χ₀ ⟨uToGUPosHom (Matrix.J s ℂ) g, hg⟩ =
          χ ⟨uToGUPos (skewTubeForm s (γ₀ : Matrix t t ℂ)) (tubeSplitUOfUJ s γ₀ g), h⟩) :
    IsArithmeticHermitianModularForm R (f.restrictBoundary Γ₀ χ₀ hΓ) := by
  rw [isArithmeticTubeModularForm_iff, hasTubeSubringFourierJacobiExpansion_iff] at hfR
  rw [isArithmeticHermitianModularForm_iff, hasHermitianSubringFourierExpansion_iff]
  obtain ⟨FJ, hFJ, hsFJ, hR⟩ := hfR
  refine ⟨fun β ↦ FJ β 0, hasHermitianFourierExpansion_tubeSubdomainEmbed hFJ, fun τ ↦ ?_,
    fun β ↦ hR β 0 rfl⟩
  simpa [tau_tubeSubdomainEmbedSpace, w_tubeSubdomainEmbedSpace] using
    hsFJ (tubeSubdomainEmbedSpace γ₀ τ)

end BoundaryRestriction

/-! ### 2. Garrett Doubling Pullbacks and Algebraic `q`-Expansion Preservation -/

section GarrettDoublingPullback

/-- Block-diagonal lattice `L₁ ⊕ L₂` inside `M_{n₁ ⊕ n₂}(ℂ)`. -/
def splitBlockHermitianLattice {n₁ n₂ : Type*} (L₁ : AddSubgroup (Matrix n₁ n₁ ℂ))
    (L₂ : AddSubgroup (Matrix n₂ n₂ ℂ)) : AddSubgroup (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ) where
  carrier := {X | X.toBlocks₁₁ ∈ L₁ ∧ X.toBlocks₂₂ ∈ L₂ ∧ X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0}
  zero_mem' := ⟨L₁.zero_mem, L₂.zero_mem, rfl, rfl⟩
  add_mem' {X Y} hX hY := ⟨L₁.add_mem hX.1 hY.1, L₂.add_mem hX.2.1 hY.2.1,
    by ext i j; change X.toBlocks₁₂ i j + Y.toBlocks₁₂ i j = 0
       rw [congrFun (congrFun hX.2.2.1 i) j, congrFun (congrFun hY.2.2.1 i) j]; simp,
    by ext i j; change X.toBlocks₂₁ i j + Y.toBlocks₂₁ i j = 0
       rw [congrFun (congrFun hX.2.2.2 i) j, congrFun (congrFun hY.2.2.2 i) j]; simp⟩
  neg_mem' {X} hX := ⟨L₁.neg_mem hX.1, L₂.neg_mem hX.2.1,
    by ext i j; change -(X.toBlocks₁₂ i j) = 0
       rw [congrFun (congrFun hX.2.2.1 i) j]; simp,
    by ext i j; change -(X.toBlocks₂₁ i j) = 0
       rw [congrFun (congrFun hX.2.2.2 i) j]; simp⟩

theorem fromBlocks_diag_mem_splitBlockHermitianLattice {n₁ n₂ : Type*}
    {L₁ : AddSubgroup (Matrix n₁ n₁ ℂ)} {L₂ : AddSubgroup (Matrix n₂ n₂ ℂ)}
    {X₁ : Matrix n₁ n₁ ℂ} {X₂ : Matrix n₂ n₂ ℂ} (hX₁ : X₁ ∈ L₁) (hX₂ : X₂ ∈ L₂) :
    fromBlocks X₁ 0 0 X₂ ∈ splitBlockHermitianLattice L₁ L₂ :=
  ⟨hX₁, hX₂, rfl, rfl⟩

theorem toBlocks_mem_hermitianDualLattice_of_splitBlock {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {L₁ : AddSubgroup (Matrix n₁ n₁ ℂ)} {L₂ : AddSubgroup (Matrix n₂ n₂ ℂ)}
    {L : AddSubgroup (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ)}
    (hL : splitBlockHermitianLattice L₁ L₂ ≤ L) {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ}
    (hβ : β ∈ hermitianDualLattice L) :
    β.toBlocks₁₁ ∈ hermitianDualLattice L₁ ∧ β.toBlocks₂₂ ∈ hermitianDualLattice L₂ := by
  obtain ⟨hH, htr⟩ := mem_hermitianDualLattice_iff.mp hβ
  have h11 : β.toBlocks₁₁.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.toBlocks₁₁] using
      congrFun (congrFun hH.eq (Sum.inl i)) (Sum.inl j)
  have h22 : β.toBlocks₂₂.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.toBlocks₂₂] using
      congrFun (congrFun hH.eq (Sum.inr i)) (Sum.inr j)
  refine ⟨mem_hermitianDualLattice_iff.mpr ⟨h11, fun X₁ hX₁ ↦ ?_⟩,
      mem_hermitianDualLattice_iff.mpr ⟨h22, fun X₂ hX₂ ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := htr (fromBlocks X₁ 0 0 0)
      (hL (fromBlocks_diag_mem_splitBlockHermitianLattice hX₁ L₂.zero_mem))
    refine ⟨k, ?_⟩
    rw [← hk]
    conv_rhs => rw [← fromBlocks_toBlocks β]
    simp [fromBlocks_multiply, trace_fromBlocks]
  · obtain ⟨k, hk⟩ := htr (fromBlocks 0 0 0 X₂)
      (hL (fromBlocks_diag_mem_splitBlockHermitianLattice L₁.zero_mem hX₂))
    refine ⟨k, ?_⟩
    rw [← hk]
    conv_rhs => rw [← fromBlocks_toBlocks β]
    simp [fromBlocks_multiply, trace_fromBlocks]

/-- Joint `(β₁, β₂)`-Fourier coefficient obtained by restricting `a` along the diagonal
embedding `splitDoublingDomainEmbed`. -/
def splitDoublingJointCoeff {n₁ n₂ : Type*} (a : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ → ℂ)
    (β₁ : Matrix n₁ n₁ ℂ) (β₂ : Matrix n₂ n₂ ℂ) : ℂ :=
  ∑' β : {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ // β.toBlocks₁₁ = β₁ ∧ β.toBlocks₂₂ = β₂}, a β.1

/-- Preservation of `R`-integrality of the joint double `q`-expansion coefficients under Garrett
doubling restriction `(β₁, β₂)`. -/
theorem splitDoublingJointCoeff_mem_subring {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] {d : ℕ}
    {L : AddSubgroup (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ)}
    (bDual : Fin d → Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ) (hb_ind : LinearIndependent ℝ bDual)
    (hsub : hermitianDualLattice L ≤ AddSubgroup.closure (Set.range bDual)) (R : Subring ℂ)
    {a : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ → ℂ}
    (hsupp : ∀ β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ,
      a β ≠ 0 → β ∈ hermitianDualLattice L ∧ β.PosSemidef)
    (hR : ∀ β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ, a β ∈ R)
    (β₁ : Matrix n₁ n₁ ℂ) (β₂ : Matrix n₂ n₂ ℂ) :
    splitDoublingJointCoeff a β₁ β₂ ∈ R := by
  classical
  let P : Type _ := {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ // β.toBlocks₁₁ = β₁ ∧ β.toBlocks₂₂ = β₂}
  have hfin := finite_hermitianDualLattice_posSemidef_trace_le bDual hb_ind hsub
    (Matrix.PosDef.one : (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ).PosDef)
    (β₁.trace.re + β₂.trace.re)
  have hS_fin : {p : P | a p.1 ≠ 0}.Finite := by
    refine (hfin.preimage (Subtype.val_injective.injOn)).subset fun ⟨β, hβ₁, hβ₂⟩ hne ↦ ?_
    obtain ⟨hβL, hβpsd⟩ := hsupp β hne
    have htr : (β * (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ)).trace.re ≤
        β₁.trace.re + β₂.trace.re := by
      rw [Matrix.mul_one]
      conv_lhs => rw [← fromBlocks_toBlocks β]
      rw [trace_fromBlocks, Complex.add_re, hβ₁, hβ₂]
    exact ⟨hβL, hβpsd, htr⟩
  unfold splitDoublingJointCoeff
  rw [tsum_eq_sum (s := hS_fin.toFinset)]
  · exact R.sum_mem fun p _ ↦ hR p.1
  · intro p hp; by_contra hne; exact hp (hS_fin.mem_toFinset.mpr hne)

/-- Double `q`-expansion of a Hermitian Fourier series pulled back along
`splitDoublingDomainEmbed`. -/
theorem hasSum_splitDoublingPullback {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {L : AddSubgroup (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ)}
    {F : HermitianUpperHalfSpace (n₁ ⊕ n₂) → ℂ} {a : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ → ℂ}
    (hF : HasHermitianFourierExpansion L F a)
    (hs : ∀ τ : HermitianUpperHalfSpace (n₁ ⊕ n₂),
      Summable fun β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ ↦
        ‖Complex.expTwoPiI ((β * τ.val).trace) • a β‖)
    (τ₁ : HermitianUpperHalfSpace n₁) (τ₂ : HermitianUpperHalfSpace n₂) :
    HasSum
      (fun p : Matrix n₁ n₁ ℂ × Matrix n₂ n₂ ℂ ↦
        Complex.expTwoPiI ((p.1 * τ₁.val).trace + (p.2 * τ₂.val).trace) *
          splitDoublingJointCoeff a p.1 p.2)
      (F (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂)) := by
  let τ := splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂
  let u : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ → ℂ :=
    fun β ↦ Complex.expTwoPiI ((β * τ.val).trace) * a β
  have hu_sum : HasSum u (F τ) := by
    simpa [u, smul_eq_mul] using ((hasHermitianFourierExpansion_iff _ _ _).mp hF).2 τ
  have hu_norm : Summable fun β ↦ ‖u β‖ := by simpa [u, smul_eq_mul] using hs τ
  let φ : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ → Matrix n₁ n₁ ℂ × Matrix n₂ n₂ ℂ :=
    fun β ↦ (β.toBlocks₁₁, β.toBlocks₂₂)
  let eqv := Equiv.sigmaFiberEquiv φ
  have hsig_norm : Summable fun q : Σ p : Matrix n₁ n₁ ℂ × Matrix n₂ n₂ ℂ,
      {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ // φ β = p} ↦ ‖u q.2.1‖ := by
    rw [show (fun q : Σ p : Matrix n₁ n₁ ℂ × Matrix n₂ n₂ ℂ,
      {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ // φ β = p} ↦ ‖u q.2.1‖) =
      (fun β ↦ ‖u β‖) ∘ eqv from rfl, eqv.summable_iff]
    exact hu_norm
  have houter := hsig_norm.of_norm.hasSum.sigma fun p ↦ (hu_norm.of_norm.subtype _).hasSum
  rw [show (∑' q : Σ p : Matrix n₁ n₁ ℂ × Matrix n₂ n₂ ℂ,
      {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ // φ β = p}, u q.2.1) =
      ∑' β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ, u β from eqv.tsum_eq u, hu_sum.tsum_eq] at houter
  refine houter.congr_fun fun p ↦ ?_
  unfold splitDoublingJointCoeff
  rw [← tsum_mul_left, ← (Equiv.subtypeEquivRight (fun _ ↦ Prod.ext_iff.symm)).tsum_eq]
  refine tsum_congr fun ⟨β, hβ⟩ ↦ ?_
  have htr : (β * τ.val).trace = (p.1 * τ₁.val).trace + (p.2 * τ₂.val).trace := by
    dsimp only [τ]
    rw [val_splitDoublingDomainEmbed]
    conv_lhs => rw [← fromBlocks_toBlocks β]
    rw [fromBlocks_multiply, trace_fromBlocks]
    simp [hβ.1, hβ.2]
  simp [u, htr]

/-- Single-variable Hermitian Fourier expansion of `τ₁ ↦ F (diag(τ₁, τ₂))` on `H_{n₁}`. -/
theorem hasHermitianFourierExpansion_splitDoublingPullback_left {n₁ n₂ : Type*} [Fintype n₁]
    [Fintype n₂] {L₁ : AddSubgroup (Matrix n₁ n₁ ℂ)} {L₂ : AddSubgroup (Matrix n₂ n₂ ℂ)}
    {L : AddSubgroup (Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ)} (hL : splitBlockHermitianLattice L₁ L₂ ≤ L)
    {F : HermitianUpperHalfSpace (n₁ ⊕ n₂) → ℂ} {a : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ → ℂ}
    (hF : HasHermitianFourierExpansion L F a)
    (hs : ∀ τ : HermitianUpperHalfSpace (n₁ ⊕ n₂),
      Summable fun β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ ↦
        ‖Complex.expTwoPiI ((β * τ.val).trace) • a β‖)
    (τ₂ : HermitianUpperHalfSpace n₂) :
    HasHermitianFourierExpansion L₁ (fun τ₁ ↦ F (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂))
      (fun β₁ ↦ ∑' β₂ : Matrix n₂ n₂ ℂ,
        Complex.expTwoPiI ((β₂ * τ₂.val).trace) * splitDoublingJointCoeff a β₁ β₂) := by
  refine (hasHermitianFourierExpansion_iff _ _ _).mpr ⟨fun β₁ hβ₁ ↦ ?_, fun τ₁ ↦ ?_⟩
  · by_contra hnot
    apply hβ₁
    have hz : ∀ β₂ : Matrix n₂ n₂ ℂ, splitDoublingJointCoeff a β₁ β₂ = 0 := fun β₂ ↦ by
      have hz_elem : ∀ p : {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ //
          β.toBlocks₁₁ = β₁ ∧ β.toBlocks₂₂ = β₂}, a p.1 = 0 := fun ⟨β, h1, _⟩ ↦ by
        by_contra hne
        obtain ⟨hβL, hβpsd⟩ := ((hasHermitianFourierExpansion_iff _ _ _).mp hF).1 β hne
        have h11 := (toBlocks_mem_hermitianDualLattice_of_splitBlock hL hβL).1
        have hpsd11 : β.toBlocks₁₁.PosSemidef := by
          refine posSemidef_iff_dotProduct_mulVec.mpr
            ⟨hermitianDualLattice.isHermitian h11, fun v ↦ ?_⟩
          have hvec := hβpsd.dotProduct_mulVec_nonneg (Sum.elim v 0)
          simpa [Matrix.toBlocks₁₁, _root_.dotProduct, Matrix.mulVec,
            Fintype.sum_sum_type] using hvec
        exact hnot ⟨h1 ▸ h11, h1 ▸ hpsd11⟩
      simp [splitDoublingJointCoeff, hz_elem]
    simp [hz]
  · have hdbl := hasSum_splitDoublingPullback hF hs τ₁ τ₂
    have hnorm : Summable fun p : Matrix n₁ n₁ ℂ × Matrix n₂ n₂ ℂ ↦
        ‖Complex.expTwoPiI ((p.1 * τ₁.val).trace + (p.2 * τ₂.val).trace) *
          splitDoublingJointCoeff a p.1 p.2‖ := by
      let τ := splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂
      let eqv := Equiv.sigmaFiberEquiv (fun β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ ↦
        (β.toBlocks₁₁, β.toBlocks₂₂))
      have hsig : Summable fun q : Σ p : Matrix n₁ n₁ ℂ × Matrix n₂ n₂ ℂ,
          {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ // (β.toBlocks₁₁, β.toBlocks₂₂) = p} ↦
          ‖Complex.expTwoPiI ((q.2.1 * τ.val).trace) • a q.2.1‖ := by
        rw [show (fun q : Σ p : Matrix n₁ n₁ ℂ × Matrix n₂ n₂ ℂ,
          {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ // (β.toBlocks₁₁, β.toBlocks₂₂) = p} ↦
          ‖Complex.expTwoPiI ((q.2.1 * τ.val).trace) • a q.2.1‖) =
          (fun β ↦ ‖Complex.expTwoPiI ((β * τ.val).trace) • a β‖) ∘ eqv from rfl,
          eqv.summable_iff]
        exact hs τ
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hsig.sigma
      have hterm : Complex.expTwoPiI ((p.1 * τ₁.val).trace + (p.2 * τ₂.val).trace) *
          splitDoublingJointCoeff a p.1 p.2 =
          ∑' β : {β : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ // (β.toBlocks₁₁, β.toBlocks₂₂) = p},
            Complex.expTwoPiI ((β.1 * τ.val).trace) • a β.1 := by
        unfold splitDoublingJointCoeff
        rw [← tsum_mul_left, ← (Equiv.subtypeEquivRight (fun _ ↦ Prod.ext_iff.symm)).tsum_eq]
        refine tsum_congr fun ⟨β, hβ⟩ ↦ ?_
        have htr : (β * τ.val).trace = (p.1 * τ₁.val).trace + (p.2 * τ₂.val).trace := by
          dsimp only [τ]; rw [val_splitDoublingDomainEmbed]
          conv_lhs => rw [← fromBlocks_toBlocks β]
          rw [fromBlocks_multiply, trace_fromBlocks]; simp [hβ.1, hβ.2]
        simp [htr, smul_eq_mul]
      rw [hterm]
      exact norm_tsum_le_tsum_norm ((hs τ).subtype _)
    have hfst : HasSum (fun β₁ : Matrix n₁ n₁ ℂ ↦
        ∑' β₂ : Matrix n₂ n₂ ℂ,
          Complex.expTwoPiI ((β₁ * τ₁.val).trace + (β₂ * τ₂.val).trace) *
            splitDoublingJointCoeff a β₁ β₂)
        (F (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂)) := by
      rw [← hdbl.tsum_eq]
      exact hnorm.of_norm.hasSum.prod_fiberwise fun p₁ ↦
        (hnorm.of_norm.comp_injective (Prod.mk_right_injective p₁)).hasSum
    refine hfst.congr_fun fun β₁ ↦ ?_
    rw [smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun β₂ ↦ ?_
    rw [Complex.expTwoPiI_add]; ring

/-- Slash pullback identity for `splitDoublingEmbed` on `HermitianUpperHalfSpace`. -/
theorem hermitianWeightSlash_splitDoublingEmbed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] (k₁ k₂ : ℤ)
    (p : splitGUPosFiber n₁ n₂) (F : HermitianUpperHalfSpace (n₁ ⊕ n₂) → ℂ)
    (τ₁ : HermitianUpperHalfSpace n₁) (τ₂ : HermitianUpperHalfSpace n₂) :
    hermitianWeightSlash (n₁ ⊕ n₂) k₁ k₂ (splitDoublingEmbed n₁ n₂ p) F
        (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂) =
      ((hermitianWeightFactor n₁ k₁ k₂ p.1.1 τ₁ : ℂ)⁻¹ *
        (hermitianWeightFactor n₂ k₁ k₂ p.1.2 τ₂ : ℂ)⁻¹) *
        F (splitDoublingDomainEmbed n₁ n₂ (p.1.1 • τ₁) (p.1.2 • τ₂)) := by
  let _ : Fact (True) := ⟨trivial⟩
  rw [hermitianWeightSlash_eq_slashLinearMap, AutomorphyFactor.slashLinearMap_apply,
    Units.smul_def, Units.val_zpow_eq_zpow_val, _root_.zpow_neg_one, smul_eq_mul,
    hermitianWeightFactor_splitDoublingEmbed, mul_inv, splitDoublingEmbed_smul]

/-- Garrett–Shimura slash pullback identity for opposite-signature doubling
`mixedSignatureDoublingEmbed` on `UnitaryTubeSpace γ₀ × UnitaryTubeSpace γ₀`. -/
theorem hermitianWeightSlash_mixedSignatureDoublingEmbed {s t : Type*} [Fintype s] [DecidableEq s]
    [Nonempty s] [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (k₁ k₂ : ℤ)
    (p : mixedSignatureGUPosFiber (s := s) γ₀)
    (F : HermitianUpperHalfSpace ((s ⊕ t) ⊕ s) → ℂ)
    (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    let hγ := conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos
    let α₁ := (guPosNegFormEquiv (skewTubeForm s (γ₀ : Matrix t t ℂ))).symm p.1.2
    let Z₁' := tubeGUPosAct hγ_pos α₁ Z₁
    let Z₂' := tubeGUPosAct hγ_pos p.1.1 Z₂
    hermitianWeightSlash ((s ⊕ t) ⊕ s) k₁ k₂ (mixedSignatureDoublingEmbed γ₀ hγ p) F
        (tubeDoublingDomainEmbed hγ_pos Z₁ Z₂) =
      (((doublingFrame (γ₀ : Matrix t t ℂ) Z₁'.val Z₂'.val).det *
          (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val).det⁻¹) ^ (k₁ - k₂) *
        star (tubeWeightFactor hγ_pos (-k₂) (-k₁) α₁ Z₁ : ℂ) *
        (tubeWeightFactor hγ_pos k₁ k₂ p.1.1 Z₂ : ℂ))⁻¹ *
        F (tubeDoublingDomainEmbed hγ_pos Z₁' Z₂') := by
  intro hγ α₁ Z₁' Z₂'
  rw [hermitianWeightSlash_eq_slashLinearMap, AutomorphyFactor.slashLinearMap_apply,
    Units.smul_def, Units.val_zpow_eq_zpow_val, _root_.zpow_neg_one, smul_eq_mul]
  have hwt := hermitianWeightFactor_mixedSignatureDoublingEmbed hγ_pos k₁ k₂ p Z₁ Z₂
  dsimp only at hwt
  rw [hwt, show mixedSignatureDoublingEmbed γ₀ hγ p • tubeDoublingDomainEmbed hγ_pos Z₁ Z₂ =
    tubeDoublingDomainEmbed hγ_pos Z₁' Z₂' from
    mixedSignatureDoublingEmbed_smul hγ_pos p Z₁ Z₂]

-- Non-degenerate concrete witness combining Hermitian modular forms, arithmetic `R`-integrality,
-- Siegel Levi substitution, doubling joint coefficients, and `GU(2, 1)` tube holomorphicity.
example :
    let L₁ := stdHermitianLattice (Fin 1)
    let f : HermitianModularForm (Fin 1) ⊤ 1 L₁ 0 0 :=
      HermitianModularForm.const (Fin 1) ⊤ L₁ 2
    let A : GL (Fin 1) ℂ := GeneralLinearGroup.mk'' ((2 : ℂ) • 1) (by simp)
    let γ₀ := picard21SkewParam
    let gZ : UnitaryTubeSpace (s := Fin 1) γ₀ → ℂ :=
      fun Z ↦ Complex.expTwoPiI (Z.tau 0 0) * picard21Theta 1 0 (Z.w 0 0)
    IsArithmeticHermitianModularForm (ringHomImageSubring (algebraMap ℤ ℂ)) f ∧
      hermitianWeightSlash (Fin 1) 0 0 (hermitianLeviGUPos A) f
        HermitianUpperHalfSpace.imagOne = 2 ∧
      splitDoublingJointCoeff (fun β : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ ↦
        if β = 0 then (2 : ℂ) else 0) 0 0 = 2 ∧
      IsTubeHolomorphic γ₀ gZ := by
  classical
  refine ⟨(isArithmeticHermitianModularForm_iff _ _).mpr
      ((hasHermitianSubringFourierExpansion_iff _ _ _).mpr
        ⟨fun β ↦ if β = 0 then 2 else 0, by
          rw [show (HermitianModularForm.const (Fin 1) ⊤ (stdHermitianLattice (Fin 1)) 2 :
              HermitianUpperHalfSpace (Fin 1) → ℂ) = fun _ ↦ 2 from
            funext (HermitianModularForm.const_apply _ _ _)]
          exact hasHermitianFourierExpansion_const _ 2,
          fun τ ↦ ((hasSum_ite_eq (0 : Matrix (Fin 1) (Fin 1) ℂ) ‖(2 : ℂ)‖).congr_fun fun β ↦ by
            by_cases h0 : β = 0 <;> simp [h0]).summable, fun β ↦ ?_⟩), ?_, ?_, ?_⟩
  · by_cases h0 : β = 0
    · simp only [h0, ↓reduceIte]; simp
    · simp only [h0, ↓reduceIte]; exact Subring.zero_mem _
  · rw [hermitianWeightSlash_hermitianLeviGUPos_apply]; simp
  · unfold splitDoublingJointCoeff
    have h0 : (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).toBlocks₁₁ = 0 ∧
        (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).toBlocks₂₂ = 0 := ⟨rfl, rfl⟩
    let p₀ : {β : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ //
        β.toBlocks₁₁ = 0 ∧ β.toBlocks₂₂ = 0} := ⟨0, h0⟩
    rw [tsum_eq_single p₀]
    · simp [p₀]
    · rintro ⟨β, hβ⟩ hne
      have hβ0 : β ≠ 0 := fun h ↦ hne (Subtype.ext h)
      simp [hβ0]
  · rw [isTubeHolomorphic_iff]
    let τ_proj : ((Fin 1 ⊕ Fin 1) → Fin 1 → ℂ) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun W ↦ W (Sum.inl 0) 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let w_proj : ((Fin 1 ⊕ Fin 1) → Fin 1 → ℂ) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun W ↦ W (Sum.inr 0) 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hdiff : DifferentiableOn ℂ
        (fun W : (Fin 1 ⊕ Fin 1) → Fin 1 → ℂ ↦
          Complex.expTwoPiI (τ_proj W) * picard21Theta 1 0 (w_proj W))
        (tubeOpenDomain (Fin 1) picard21SkewParam) := by
      have hexp : Differentiable ℂ (fun W ↦ Complex.expTwoPiI (τ_proj W)) := by
        simp_rw [Complex.expTwoPiI_def]
        exact Complex.differentiable_exp.comp ((differentiable_const _).mul τ_proj.differentiable)
      have hth : Differentiable ℂ (fun W ↦ picard21Theta 1 0 (w_proj W)) :=
        (differentiable_picard21Theta one_pos 0).comp w_proj.differentiable
      exact (hexp.mul hth).differentiableOn
    refine hdiff.congr fun W hW ↦ ?_
    rw [tubeExtend_apply_mem _ hW]
    let Z₀ := UnitaryTubeSpace.ofIsInUnitaryTubeDomain (mem_tubeOpenDomain_iff.mp hW)
    have htau : Z₀.tau 0 0 = W (Sum.inl 0) 0 := by
      have hpt := congrFun (congrFun Z₀.tubePoint_tau_w (Sum.inl 0)) 0
      rw [tubePoint_def, tubeCol_inl, UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain] at hpt
      exact hpt
    have hw : Z₀.w 0 0 = W (Sum.inr 0) 0 := by
      have hpt := congrFun (congrFun Z₀.tubePoint_tau_w (Sum.inr 0)) 0
      rw [tubePoint_def, tubeCol_inr, UnitaryTubeSpace.val_ofIsInUnitaryTubeDomain] at hpt
      exact hpt
    simp [τ_proj, w_proj, Z₀, htau, hw]

end GarrettDoublingPullback

end PaperLib.HermitianModular
