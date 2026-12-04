module

public import PaperLib.InformationTheory.QuantumChannel.GaussianChannel
public import PaperLib.InformationTheory.QuantumChannel.SymplecticPhaseSpace

/-!
# Heterogeneous Bosonic Gaussian Channels and Symplectic Symmetry Covariance

This module generalizes bosonic Gaussian quantum channels to heterogeneous input/output mode sets
`μ → ν` (`QuantumInformation.HetGaussianChannel`), develops their compositional and bipartite
calculus (identity, composition, affine symplectic unitaries, subsystem partial trace, ancilla
preparation, tensor products, and displacement-centering channels), and formalizes symplectic
phase-space group representations (`QuantumInformation.SymplecticPhaseRep`), passive and squeezed
passive representations, Table I phase-space tensor invariance, exact covariance characterizations,
transpose invariance under commutant normalizers, and Type-1 / Type-2 phase-space asymmetry.

## Main declarations

* `QuantumInformation.HetGaussianChannel`, `QuantumInformation.HetGaussianChannel.apply`,
  `QuantumInformation.HetGaussianChannel.charFun_apply`,
  `QuantumInformation.HetGaussianChannel.ext_apply`,
  `QuantumInformation.HetGaussianChannel.equivHomogeneous`: heterogeneous bosonic Gaussian channels
  $\mathcal{E}(X, Y, \boldsymbol{\xi})$ from `μ` to `ν`, action on `GaussianState`, characteristic
  function transformation, action extensionality, and equivalence with `GaussianChannel μ` when
  `μ = ν`.
* `QuantumInformation.HetGaussianChannel.id`, `QuantumInformation.HetGaussianChannel.comp`,
  `QuantumInformation.HetGaussianChannel.const`,
  `QuantumInformation.HetGaussianChannel.ofSymplectic`,
  `QuantumInformation.HetGaussianChannel.zeroDisp`,
  `QuantumInformation.HetGaussianChannel.discardRight`,
  `QuantumInformation.HetGaussianChannel.appendRight`,
  `QuantumInformation.HetGaussianChannel.prod`,
  `QuantumInformation.GaussianState.center`,
  `QuantumInformation.HetGaussianChannel.center_apply`: algebraic channel operations, subsystem
  discarding/appending, and the displacement-removing identity
  $\mathcal{D}^{(1)}(\mathcal{E}(\rho)) = \mathcal{E}_0(\mathcal{D}^{(1)}(\rho))$.
* `QuantumInformation.SymplecticPhaseRep`, `QuantumInformation.SymplecticPhaseRep.timeRevConj`,
  `QuantumInformation.SymplecticPhaseRep.directSum`,
  `QuantumInformation.SymplecticPhaseRep.IsPassive`,
  `QuantumInformation.SymplecticPhaseRep.IsSqueezedPassive`: phase-space symplectic representations
  of a group `G`, time-reversed and bipartite representations, passive and squeezed passive
  representations, and existence of invariant pure Gaussian states.
* `QuantumInformation.SymplecticPhaseRep.isInvGaussianState_iff`,
  `QuantumInformation.SymplecticPhaseRep.isInvHamMat_iff_omega_conj`,
  `QuantumInformation.SymplecticPhaseRep.isInvHamMat_iff_commute_sympForm_mul`,
  `QuantumInformation.HetGaussianChannel.isCovariant_iff`,
  `QuantumInformation.commute_transpose_of_squeezedPassive_normalizer`: exact phase-space
  invariance and covariance characterizations and transpose invariance under commutant normalizers.
* `QuantumInformation.SymplecticPhaseRep.HasType1Asymmetry`,
  `QuantumInformation.SymplecticPhaseRep.HasType2Asymmetry`,
  `QuantumInformation.HetGaussianChannel.not_hasType1Asymmetry_apply`,
  `QuantumInformation.HetGaussianChannel.not_hasType2Asymmetry_apply`: Type-1 and Type-2
  phase-space asymmetry and non-generation under covariant Gaussian channels.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix

namespace QuantumInformation

/-! ### 1. Private Helpers for Rectangular Phase-Space Matrices -/

section PrivateHelpers

lemma isSymm_conj_rect {ι κ : Type*} [Fintype κ]
    (X : Matrix ι κ ℝ) {M : Matrix κ κ ℝ} (hM : M.IsSymm) :
    (X * M * Xᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, hM.eq, Matrix.mul_assoc]

private lemma skew_sympForm_sub_conj_rect {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (X : Matrix (ν × Fin 2) (μ × Fin 2) ℝ) :
    (sympForm ν - X * sympForm μ * Xᵀ)ᵀ = -(sympForm ν - X * sympForm μ * Xᵀ) := by
  rw [Matrix.transpose_sub, sympForm_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul, sympForm_transpose,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

private lemma quadForm_add_ofReal_rect {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (w : ι → ℂ) :
    star w ⬝ᵥ (A + B).map Complex.ofReal *ᵥ w =
      star w ⬝ᵥ A.map Complex.ofReal *ᵥ w + star w ⬝ᵥ B.map Complex.ofReal *ᵥ w := by
  have h : (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
    ext i j; simp
  rw [h, Matrix.add_mulVec, dotProduct_add]

private lemma mulVec_dotProduct_rect {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end PrivateHelpers

/-! ### 2. Heterogeneous Bosonic Gaussian Channels `μ → ν` -/

section HetGaussianChannels

/-- Heterogeneous continuous-variable bosonic Gaussian quantum channel $\mathcal{E}(X, Y,
\boldsymbol{\xi})$ from input mode set `μ` to output mode set `ν`, transforming covariance
matrices by $\Gamma \mapsto X \Gamma X^{\mathrm{T}} + Y$ and mean displacement vectors by
$\mathbf{d} \mapsto X \mathbf{d} + \boldsymbol{\xi}$, subject to $Y = Y^{\mathrm{T}}$ and complete
positivity $Y + i(\Omega_\nu - X \Omega_\mu X^{\mathrm{T}}) \ge 0$. -/
@[ext]
structure HetGaussianChannel (μ ν : Type*) [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] where
  /-- Phase-space linear transformation matrix $X$. -/
  lin : Matrix (ν × Fin 2) (μ × Fin 2) ℝ
  /-- Additive Gaussian noise matrix $Y$. -/
  noise : Matrix (ν × Fin 2) (ν × Fin 2) ℝ
  /-- Output phase-space displacement vector $\boldsymbol{\xi}$. -/
  disp : ν × Fin 2 → ℝ
  /-- Symmetry $Y = Y^{\mathrm{T}}$. -/
  isSymm : noise.IsSymm
  /-- Complete positivity condition $Y + i(\Omega_\nu - X \Omega_\mu X^{\mathrm{T}}) \ge 0$. -/
  completePos :
    (noise.map Complex.ofReal +
      Complex.I • (sympForm ν - lin * sympForm μ * linᵀ).map Complex.ofReal).PosSemidef

namespace HetGaussianChannel

variable {μ ν κ : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
  [Fintype κ] [DecidableEq κ]

/-- The additive noise matrix $Y$ of any heterogeneous Gaussian channel is positive semidefinite. -/
theorem noise_posSemidef (φ : HetGaussianChannel μ ν) : φ.noise.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨φ.isSymm, fun x ↦ ?_⟩
  simp only [star_trivial]
  let w : ν × Fin 2 → ℂ := fun i ↦ Complex.ofReal (x i)
  have hcp := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
    (skew_sympForm_sub_conj_rect φ.lin)).mp φ.completePos w
  have hre : (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re = x ⬝ᵥ φ.noise *ᵥ x := by
    rw [re_dotProduct_mulVec_ofReal]
    have hre_w : (fun i ↦ (w i).re) = x := by ext i; simp [w]
    have him_w : (fun i ↦ (w i).im) = 0 := by ext i; simp [w]
    rw [hre_w, him_w, Matrix.mulVec_zero, dotProduct_zero, add_zero]
  exact (norm_nonneg _).trans (hre ▸ hcp)

/-- Action of a heterogeneous bosonic Gaussian channel on a `GaussianState μ`. -/
def apply (φ : HetGaussianChannel μ ν) (ρ : GaussianState μ) : GaussianState ν where
  cov := φ.lin * ρ.cov * φ.linᵀ + φ.noise
  mean := φ.lin *ᵥ ρ.mean + φ.disp
  isSymm := (isSymm_conj_rect φ.lin ρ.isSymm).add φ.isSymm
  uncertainty := by
    rw [posSemidef_ofReal_add_I_smul_iff ((isSymm_conj_rect φ.lin ρ.isSymm).add φ.isSymm)
      (sympForm_transpose ν)]
    have hρ := (posSemidef_ofReal_add_I_smul_iff ρ.isSymm (sympForm_transpose μ)).mp ρ.uncertainty
    have hφ := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
      (skew_sympForm_sub_conj_rect φ.lin)).mp φ.completePos
    intro w
    have hsplit : sympForm ν =
        φ.lin * sympForm μ * φ.linᵀ + (sympForm ν - φ.lin * sympForm μ * φ.linᵀ) :=
      (add_sub_cancel _ _).symm
    have hquad_symp : star w ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ w =
        star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ
          (φ.linᵀ.map Complex.ofReal *ᵥ w) +
        star w ⬝ᵥ (sympForm ν - φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ w := by
      conv_lhs => rw [hsplit]
      rw [quadForm_add_ofReal_rect, quadForm_mul_transpose]
    have hquad_cov : (star w ⬝ᵥ (φ.lin * ρ.cov * φ.linᵀ + φ.noise).map Complex.ofReal *ᵥ w).re =
        (star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ
          (φ.linᵀ.map Complex.ofReal *ᵥ w)).re +
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re := by
      rw [quadForm_add_ofReal_rect, Complex.add_re, quadForm_mul_transpose]
    rw [hquad_symp, hquad_cov]
    exact (norm_add_le _ _).trans (add_le_add (hρ _) (hφ w))

@[simp]
theorem apply_cov (φ : HetGaussianChannel μ ν) (ρ : GaussianState μ) :
    (φ.apply ρ).cov = φ.lin * ρ.cov * φ.linᵀ + φ.noise :=
  rfl

@[simp]
theorem apply_mean (φ : HetGaussianChannel μ ν) (ρ : GaussianState μ) :
    (φ.apply ρ).mean = φ.lin *ᵥ ρ.mean + φ.disp :=
  rfl

/-- Characteristic-function transformation law for heterogeneous Gaussian channels:
$\chi_{\varphi(\rho)}(\mathbf{z}) = \chi_\rho(X^{\mathrm{T}}\mathbf{z}) \chi_{(Y, \boldsymbol{\xi})}
(\mathbf{z})$. -/
@[simp]
theorem charFun_apply (φ : HetGaussianChannel μ ν) (ρ : GaussianState μ) (z : ν × Fin 2 → ℝ) :
    (φ.apply ρ).charFun z =
      ρ.charFun (φ.linᵀ *ᵥ z) * gaussianCharFun φ.noise φ.disp z := by
  simp only [GaussianState.charFun_def, gaussianCharFun_def, apply_cov, apply_mean,
    ← Complex.exp_add]
  congr 1
  have hcov : z ⬝ᵥ (φ.lin * ρ.cov * φ.linᵀ + φ.noise) *ᵥ z =
      (φ.linᵀ *ᵥ z) ⬝ᵥ ρ.cov *ᵥ (φ.linᵀ *ᵥ z) + z ⬝ᵥ φ.noise *ᵥ z := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_comm z, mulVec_dotProduct_rect, dotProduct_comm]
  have hmean : (φ.lin *ᵥ ρ.mean + φ.disp) ⬝ᵥ z =
      ρ.mean ⬝ᵥ (φ.linᵀ *ᵥ z) + φ.disp ⬝ᵥ z := by
    rw [add_dotProduct, mulVec_dotProduct_rect]
  rw [hcov, hmean]
  push_cast
  ring

/-- Two heterogeneous Gaussian channels agree if and only if they have the same action on all
input `GaussianState`s. -/
theorem ext_apply {φ₁ φ₂ : HetGaussianChannel μ ν} :
    (∀ ρ : GaussianState μ, φ₁.apply ρ = φ₂.apply ρ) ↔ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  have hvac := h (GaussianState.vacuum μ)
  have hdisp : φ₁.disp = φ₂.disp := by
    simpa only [apply_mean, GaussianState.vacuum_mean, Matrix.mulVec_zero, zero_add] using
      congrArg GaussianState.mean hvac
  have hlin : φ₁.lin = φ₂.lin := by
    ext p q
    have hm := congrArg (fun σ ↦ σ.mean p) (h (GaussianState.displacedVacuum μ (Pi.single q 1)))
    simpa only [apply_mean, GaussianState.displacedVacuum_mean, hdisp, Pi.add_apply, add_left_inj,
      Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hm
  have hnoise : φ₁.noise = φ₂.noise := by
    have hc := congrArg GaussianState.cov hvac
    simp only [apply_cov, GaussianState.vacuum_cov, hlin, Matrix.mul_one] at hc
    exact add_left_cancel hc
  exact HetGaussianChannel.ext hlin hnoise hdisp

/-- Canonical equivalence between `HetGaussianChannel μ μ` and `GaussianChannel μ`. -/
def equivHomogeneous : HetGaussianChannel μ μ ≃ GaussianChannel μ where
  toFun φ := ⟨φ.lin, φ.noise, φ.disp, φ.isSymm, φ.completePos⟩
  invFun φ := ⟨φ.lin, φ.noise, φ.disp, φ.isSymm, φ.completePos⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivHomogeneous_apply (φ : HetGaussianChannel μ μ) (ρ : GaussianState μ) :
    (equivHomogeneous φ).apply ρ = φ.apply ρ :=
  GaussianState.ext (by simp [equivHomogeneous]) (by simp [equivHomogeneous])

/-- Identity Gaussian channel on mode set `α`. -/
def id (α : Type*) [Fintype α] [DecidableEq α] : HetGaussianChannel α α where
  lin := 1
  noise := 0
  disp := 0
  isSymm := Matrix.isSymm_zero
  completePos := by simp [Matrix.PosSemidef.zero]

@[simp]
theorem id_apply (ρ : GaussianState μ) : (HetGaussianChannel.id μ).apply ρ = ρ := by
  ext p q <;> simp [HetGaussianChannel.id]

/-- Composition $\psi \circ \varphi$ of heterogeneous Gaussian channels $\mu \to \nu \to \kappa$. -/
def comp (ψ : HetGaussianChannel ν κ) (φ : HetGaussianChannel μ ν) : HetGaussianChannel μ κ where
  lin := ψ.lin * φ.lin
  noise := ψ.lin * φ.noise * ψ.linᵀ + ψ.noise
  disp := ψ.lin *ᵥ φ.disp + ψ.disp
  isSymm := (isSymm_conj_rect ψ.lin φ.isSymm).add ψ.isSymm
  completePos := by
    have hSymm := (isSymm_conj_rect ψ.lin φ.isSymm).add ψ.isSymm
    rw [posSemidef_ofReal_add_I_smul_iff hSymm (skew_sympForm_sub_conj_rect (ψ.lin * φ.lin))]
    have hφ := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
      (skew_sympForm_sub_conj_rect φ.lin)).mp φ.completePos
    have hψ := (posSemidef_ofReal_add_I_smul_iff ψ.isSymm
      (skew_sympForm_sub_conj_rect ψ.lin)).mp ψ.completePos
    intro w
    have hsplit : sympForm κ - (ψ.lin * φ.lin) * sympForm μ * (ψ.lin * φ.lin)ᵀ =
        ψ.lin * (sympForm ν - φ.lin * sympForm μ * φ.linᵀ) * ψ.linᵀ +
          (sympForm κ - ψ.lin * sympForm ν * ψ.linᵀ) := by
      rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    have h1 : star w ⬝ᵥ (sympForm κ - (ψ.lin * φ.lin) * sympForm μ * (ψ.lin * φ.lin)ᵀ).map
        Complex.ofReal *ᵥ w =
        star (ψ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ
          (sympForm ν - φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ
            (ψ.linᵀ.map Complex.ofReal *ᵥ w) +
        star w ⬝ᵥ (sympForm κ - ψ.lin * sympForm ν * ψ.linᵀ).map Complex.ofReal *ᵥ w := by
      rw [hsplit, quadForm_add_ofReal_rect, quadForm_mul_transpose]
    have h2 : (star w ⬝ᵥ (ψ.lin * φ.noise * ψ.linᵀ + ψ.noise).map Complex.ofReal *ᵥ w).re =
        (star (ψ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ
          (ψ.linᵀ.map Complex.ofReal *ᵥ w)).re +
        (star w ⬝ᵥ ψ.noise.map Complex.ofReal *ᵥ w).re := by
      rw [quadForm_add_ofReal_rect, Complex.add_re, quadForm_mul_transpose]
    rw [h1, h2]
    exact (norm_add_le _ _).trans (add_le_add (hφ _) (hψ w))

@[simp]
theorem comp_apply (ψ : HetGaussianChannel ν κ) (φ : HetGaussianChannel μ ν)
    (ρ : GaussianState μ) :
    (ψ.comp φ).apply ρ = ψ.apply (φ.apply ρ) :=
  GaussianState.ext
    (by simp [comp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc])
    (by simp [comp, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc])

/-- Constant (replacer) Gaussian channel outputting a fixed Gaussian state $\tau \in
\mathcal{GS}(\nu)$ for all inputs. -/
def const (α : Type*) [Fintype α] [DecidableEq α] (τ : GaussianState ν) :
    HetGaussianChannel α ν where
  lin := 0
  noise := τ.cov
  disp := τ.mean
  isSymm := τ.isSymm
  completePos := by simpa using τ.uncertainty

@[simp]
theorem const_apply (τ : GaussianState ν) (ρ : GaussianState μ) :
    (HetGaussianChannel.const μ τ).apply ρ = τ := by
  ext p q <;> simp [HetGaussianChannel.const]

/-- Unitary (noiseless) Gaussian channel induced by a symplectic matrix $V$ and displacement
$\boldsymbol{\xi}$. -/
def ofSymplectic {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V)
    (ξ : μ × Fin 2 → ℝ) : HetGaussianChannel μ μ where
  lin := V
  noise := 0
  disp := ξ
  isSymm := Matrix.isSymm_zero
  completePos := by
    rw [hV, sub_self]
    simp [Matrix.PosSemidef.zero]

@[simp]
theorem ofSymplectic_lin {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V)
    (ξ : μ × Fin 2 → ℝ) : (HetGaussianChannel.ofSymplectic hV ξ).lin = V := rfl

@[simp]
theorem ofSymplectic_noise {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V)
    (ξ : μ × Fin 2 → ℝ) : (HetGaussianChannel.ofSymplectic hV ξ).noise = 0 := rfl

@[simp]
theorem ofSymplectic_disp {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V)
    (ξ : μ × Fin 2 → ℝ) : (HetGaussianChannel.ofSymplectic hV ξ).disp = ξ := rfl

@[simp]
theorem ofSymplectic_apply {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V)
    (ξ : μ × Fin 2 → ℝ) (ρ : GaussianState μ) :
    (HetGaussianChannel.ofSymplectic hV ξ).apply ρ = ρ.symplecticMap hV ξ := by
  ext p q <;> simp [ofSymplectic]

/-- Associated zero-displacement Gaussian channel $\mathcal{E}_0(X, Y, \mathbf{0})$. -/
def zeroDisp (φ : HetGaussianChannel μ ν) : HetGaussianChannel μ ν where
  lin := φ.lin
  noise := φ.noise
  disp := 0
  isSymm := φ.isSymm
  completePos := φ.completePos

@[simp]
theorem zeroDisp_lin (φ : HetGaussianChannel μ ν) : φ.zeroDisp.lin = φ.lin := rfl

@[simp]
theorem zeroDisp_noise (φ : HetGaussianChannel μ ν) : φ.zeroDisp.noise = φ.noise := rfl

@[simp]
theorem zeroDisp_disp (φ : HetGaussianChannel μ ν) : φ.zeroDisp.disp = 0 := rfl

/-- Partial-trace Gaussian channel `(α ⊕ β) → α` discarding the right subsystem `β`. -/
def discardRight (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    HetGaussianChannel (α ⊕ β) α where
  lin := Matrix.of fun p q ↦ if q = (Sum.inl p.1, p.2) then 1 else 0
  noise := 0
  disp := 0
  isSymm := Matrix.isSymm_zero
  completePos := by
    have hP : (Matrix.of fun (p : α × Fin 2) (q : (α ⊕ β) × Fin 2) ↦
          if q = (Sum.inl p.1, p.2) then (1 : ℝ) else 0) * sympForm (α ⊕ β) *
        (Matrix.of fun (p : α × Fin 2) (q : (α ⊕ β) × Fin 2) ↦
          if q = (Sum.inl p.1, p.2) then (1 : ℝ) else 0)ᵀ = sympForm α := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [sympForm_eq_phaseDirectSum, phaseDirectSum_def, Matrix.mul_apply]
    rw [hP, sub_self]
    simp [Matrix.PosSemidef.zero]

@[simp]
theorem discardRight_apply_prod (ρA : GaussianState μ) (ρB : GaussianState ν) :
    (discardRight μ ν).apply (ρA.prod ρB) = ρA := by
  refine GaussianState.ext ?_ ?_
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp [apply_cov, discardRight, GaussianState.prod_cov, Matrix.mul_apply]
  · ext ⟨i, a⟩
    simp [apply_mean, discardRight, GaussianState.prod_mean, Matrix.mulVec, dotProduct]

/-- Ancilla-appending Gaussian channel `α → (α ⊕ ν)` sending $\rho_A \mapsto \rho_A \otimes \tau_B$
for a fixed ancilla Gaussian state $\tau_B$. -/
def appendRight (α : Type*) [Fintype α] [DecidableEq α] (τB : GaussianState ν) :
    HetGaussianChannel α (α ⊕ ν) where
  lin := Matrix.of fun p q ↦ if p = (Sum.inl q.1, q.2) then 1 else 0
  noise := phaseDirectSum 0 τB.cov
  disp := Sum.elim 0 τB.mean ∘ bipartitePhaseEquiv α ν
  isSymm := by
    ext ⟨i | i, a⟩ ⟨j | j, b⟩
    · simp [phaseDirectSum_def]
    · simp [phaseDirectSum_def]
    · simp [phaseDirectSum_def]
    · simpa [phaseDirectSum_def] using τB.isSymm.apply (i, a) (j, b)
  completePos := by
    have hJ : sympForm (α ⊕ ν) -
        (Matrix.of fun (p : (α ⊕ ν) × Fin 2) (q : α × Fin 2) ↦
          if p = (Sum.inl q.1, q.2) then (1 : ℝ) else 0) * sympForm α *
        (Matrix.of fun (p : (α ⊕ ν) × Fin 2) (q : α × Fin 2) ↦
          if p = (Sum.inl q.1, q.2) then (1 : ℝ) else 0)ᵀ = phaseDirectSum 0 (sympForm ν) := by
      (ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases a <;> fin_cases b <;>
        simp [sympForm_eq_phaseDirectSum, phaseDirectSum_def, Matrix.mul_apply,
          Fintype.sum_prod_type]);
      split_ifs <;> ring
    rw [hJ]
    have hSymm : (phaseDirectSum (0 : Matrix (α × Fin 2) (α × Fin 2) ℝ) τB.cov).IsSymm := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩
      · simp [phaseDirectSum_def]
      · simp [phaseDirectSum_def]
      · simp [phaseDirectSum_def]
      · simpa [phaseDirectSum_def] using τB.isSymm.apply (i, a) (j, b)
    have hSkew : (phaseDirectSum (0 : Matrix (α × Fin 2) (α × Fin 2) ℝ) (sympForm ν))ᵀ =
        -phaseDirectSum 0 (sympForm ν) := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩
      · simp [phaseDirectSum_def]
      · simp [phaseDirectSum_def]
      · simp [phaseDirectSum_def]
      · simpa [phaseDirectSum_def] using congr_fun₂ (sympForm_transpose ν) (i, a) (j, b)
    rw [posSemidef_ofReal_add_I_smul_iff hSymm hSkew]
    have hτ := (posSemidef_ofReal_add_I_smul_iff τB.isSymm (sympForm_transpose ν)).mp
      τB.uncertainty
    intro w
    let wB : ν × Fin 2 → ℂ := fun p ↦ w (Sum.inr p.1, p.2)
    have hre : (star w ⬝ᵥ (phaseDirectSum (0 : Matrix (α × Fin 2) (α × Fin 2) ℝ) τB.cov).map
        Complex.ofReal *ᵥ w).re =
        (star wB ⬝ᵥ τB.cov.map Complex.ofReal *ᵥ wB).re := by
      rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
      simp [wB, phaseDirectSum_def, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Fintype.sum_sum_type]
    have him : star w ⬝ᵥ (phaseDirectSum (0 : Matrix (α × Fin 2) (α × Fin 2) ℝ) (sympForm ν)).map
        Complex.ofReal *ᵥ w =
        star wB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ wB := by
      rw [dotProduct_mulVec_skew_complex hSkew,
        dotProduct_mulVec_skew_complex (sympForm_transpose ν)]
      congr 2
      simp [wB, phaseDirectSum_def, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Fintype.sum_sum_type]
    rw [hre, him]
    exact hτ wB

@[simp]
theorem appendRight_apply (τB : GaussianState ν) (ρA : GaussianState μ) :
    (appendRight μ τB).apply ρA = ρA.prod τB := by
  refine GaussianState.ext ?_ ?_
  · ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases a <;> fin_cases b <;>
      simp [apply_cov, appendRight, phaseDirectSum_def, GaussianState.prod_cov, Matrix.mul_apply,
        Fintype.sum_prod_type]
  · ext ⟨i | i, a⟩ <;> fin_cases a <;>
      simp [apply_mean, appendRight, GaussianState.prod_mean, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]

/-- Tensor product $\varphi_1 \otimes \varphi_2$ of two heterogeneous Gaussian channels
$(\mu_1 \to \nu_1)$ and $(\mu_2 \to \nu_2)$. -/
def prod {μ₁ ν₁ μ₂ ν₂ : Type*} [Fintype μ₁] [DecidableEq μ₁] [Fintype ν₁] [DecidableEq ν₁]
    [Fintype μ₂] [DecidableEq μ₂] [Fintype ν₂] [DecidableEq ν₂]
    (φ₁ : HetGaussianChannel μ₁ ν₁) (φ₂ : HetGaussianChannel μ₂ ν₂) :
    HetGaussianChannel (μ₁ ⊕ μ₂) (ν₁ ⊕ ν₂) where
  lin := (Matrix.fromBlocks φ₁.lin 0 0 φ₂.lin).submatrix
    (bipartitePhaseEquiv ν₁ ν₂) (bipartitePhaseEquiv μ₁ μ₂)
  noise := phaseDirectSum φ₁.noise φ₂.noise
  disp := Sum.elim φ₁.disp φ₂.disp ∘ bipartitePhaseEquiv ν₁ ν₂
  isSymm := by
    ext ⟨i | i, a⟩ ⟨j | j, b⟩
    · simpa [phaseDirectSum_def] using φ₁.isSymm.apply (i, a) (j, b)
    · simp [phaseDirectSum_def]
    · simp [phaseDirectSum_def]
    · simpa [phaseDirectSum_def] using φ₂.isSymm.apply (i, a) (j, b)
  completePos := by
    let L : Matrix ((ν₁ ⊕ ν₂) × Fin 2) ((μ₁ ⊕ μ₂) × Fin 2) ℝ :=
      (Matrix.fromBlocks φ₁.lin 0 0 φ₂.lin).submatrix
        (bipartitePhaseEquiv ν₁ ν₂) (bipartitePhaseEquiv μ₁ μ₂)
    have hdiff : sympForm (ν₁ ⊕ ν₂) - L * sympForm (μ₁ ⊕ μ₂) * Lᵀ =
        phaseDirectSum (sympForm ν₁ - φ₁.lin * sympForm μ₁ * φ₁.linᵀ)
          (sympForm ν₂ - φ₂.lin * sympForm μ₂ * φ₂.linᵀ) := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;>
        simp [L, phaseDirectSum_def, sympForm_eq_phaseDirectSum, Matrix.mul_apply,
          Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hSymm : (phaseDirectSum φ₁.noise φ₂.noise).IsSymm := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩
      · simpa [phaseDirectSum_def] using φ₁.isSymm.apply (i, a) (j, b)
      · simp [phaseDirectSum_def]
      · simp [phaseDirectSum_def]
      · simpa [phaseDirectSum_def] using φ₂.isSymm.apply (i, a) (j, b)
    change ((phaseDirectSum φ₁.noise φ₂.noise).map Complex.ofReal +
      Complex.I • (sympForm (ν₁ ⊕ ν₂) - L * sympForm (μ₁ ⊕ μ₂) * Lᵀ).map Complex.ofReal).PosSemidef
    rw [posSemidef_ofReal_add_I_smul_iff hSymm (skew_sympForm_sub_conj_rect L)]
    have h1 := (posSemidef_ofReal_add_I_smul_iff φ₁.isSymm
      (skew_sympForm_sub_conj_rect φ₁.lin)).mp φ₁.completePos
    have h2 := (posSemidef_ofReal_add_I_smul_iff φ₂.isSymm
      (skew_sympForm_sub_conj_rect φ₂.lin)).mp φ₂.completePos
    intro w
    let w₁ : ν₁ × Fin 2 → ℂ := fun p ↦ w (Sum.inl p.1, p.2)
    let w₂ : ν₂ × Fin 2 → ℂ := fun p ↦ w (Sum.inr p.1, p.2)
    have hre : (star w ⬝ᵥ (phaseDirectSum φ₁.noise φ₂.noise).map Complex.ofReal *ᵥ w).re =
        (star w₁ ⬝ᵥ φ₁.noise.map Complex.ofReal *ᵥ w₁).re +
          (star w₂ ⬝ᵥ φ₂.noise.map Complex.ofReal *ᵥ w₂).re := by
      rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
      simp [w₁, w₂, phaseDirectSum_def, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Fintype.sum_sum_type]
      ring
    have him : star w ⬝ᵥ (sympForm (ν₁ ⊕ ν₂) - L * sympForm (μ₁ ⊕ μ₂) * Lᵀ).map
        Complex.ofReal *ᵥ w =
        star w₁ ⬝ᵥ (sympForm ν₁ - φ₁.lin * sympForm μ₁ * φ₁.linᵀ).map Complex.ofReal *ᵥ w₁ +
          star w₂ ⬝ᵥ (sympForm ν₂ - φ₂.lin * sympForm μ₂ * φ₂.linᵀ).map Complex.ofReal *ᵥ w₂ := by
      rw [dotProduct_mulVec_skew_complex (skew_sympForm_sub_conj_rect L),
        dotProduct_mulVec_skew_complex (skew_sympForm_sub_conj_rect φ₁.lin),
        dotProduct_mulVec_skew_complex (skew_sympForm_sub_conj_rect φ₂.lin), hdiff]
      have hdot : (fun p ↦ (w p).re) ⬝ᵥ
          phaseDirectSum (sympForm ν₁ - φ₁.lin * sympForm μ₁ * φ₁.linᵀ)
            (sympForm ν₂ - φ₂.lin * sympForm μ₂ * φ₂.linᵀ) *ᵥ (fun p ↦ (w p).im) =
          (fun p ↦ (w₁ p).re) ⬝ᵥ (sympForm ν₁ - φ₁.lin * sympForm μ₁ * φ₁.linᵀ) *ᵥ
            (fun p ↦ (w₁ p).im) +
          (fun p ↦ (w₂ p).re) ⬝ᵥ (sympForm ν₂ - φ₂.lin * sympForm μ₂ * φ₂.linᵀ) *ᵥ
            (fun p ↦ (w₂ p).im) := by
        simp [w₁, w₂, phaseDirectSum_def, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
          Fintype.sum_sum_type]
      rw [hdot]
      push_cast
      ring
    rw [hre, him]
    exact (norm_add_le _ _).trans (add_le_add (h1 w₁) (h2 w₂))

@[simp]
theorem prod_apply_prod {μ₁ ν₁ μ₂ ν₂ : Type*} [Fintype μ₁] [DecidableEq μ₁]
    [Fintype ν₁] [DecidableEq ν₁] [Fintype μ₂] [DecidableEq μ₂] [Fintype ν₂] [DecidableEq ν₂]
    (φ₁ : HetGaussianChannel μ₁ ν₁) (φ₂ : HetGaussianChannel μ₂ ν₂)
    (ρ₁ : GaussianState μ₁) (ρ₂ : GaussianState μ₂) :
    (φ₁.prod φ₂).apply (ρ₁.prod ρ₂) = (φ₁.apply ρ₁).prod (φ₂.apply ρ₂) := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩
  · simp [apply_cov, prod, phaseDirectSum_def, GaussianState.prod_cov, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type]
  · simp [apply_cov, prod, phaseDirectSum_def, GaussianState.prod_cov, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type]
  · simp [apply_cov, prod, phaseDirectSum_def, GaussianState.prod_cov, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type]
  · simp [apply_cov, prod, phaseDirectSum_def, GaussianState.prod_cov, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type]
  · simp [apply_mean, prod, GaussianState.prod_mean, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fintype.sum_sum_type]
  · simp [apply_mean, prod, GaussianState.prod_mean, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fintype.sum_sum_type]

end HetGaussianChannel

/-- Type-1 asymmetry-destroying (centering) operation $\mathcal{D}^{(1)}_{\mathbf{d}}(\rho) =
\rho(\Gamma, \mathbf{0})$ removing the first moment of a `GaussianState`. -/
def GaussianState.center {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) : GaussianState μ :=
  ρ.symplecticMap (isSymplecticMat_one μ) (-ρ.mean)

@[simp]
theorem GaussianState.center_cov {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) : ρ.center.cov = ρ.cov := by
  simp [GaussianState.center]

@[simp]
theorem GaussianState.center_mean {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) : ρ.center.mean = 0 := by
  simp [GaussianState.center]

/-- Commutation between centering $\mathcal{D}^{(1)}$ and `zeroDisp`:
$\mathcal{D}^{(1)}(\varphi(\rho)) = \varphi_0(\mathcal{D}^{(1)}(\rho))$. -/
@[simp]
theorem HetGaussianChannel.center_apply {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν]
    (φ : HetGaussianChannel μ ν) (ρ : GaussianState μ) :
    (φ.apply ρ).center = φ.zeroDisp.apply ρ.center := by
  ext p q <;> simp [HetGaussianChannel.zeroDisp]

end HetGaussianChannels

/-! ### 3. Symplectic Phase-Space Symmetry Representations and Covariance -/

section SymplecticRepresentations

/-- A phase-space symplectic representation $S : G \to \mathrm{Sp}(\mu, \mathbb{R})$ of a symmetry
group `G` on mode set `μ`. -/
@[ext]
structure SymplecticPhaseRep (G : Type*) [Group G] (μ : Type*) [Fintype μ] [DecidableEq μ] where
  /-- Phase-space matrix $S(g)$ for each group element $g \in G$. -/
  toFun : G → Matrix (μ × Fin 2) (μ × Fin 2) ℝ
  /-- Identity preservation $S(1) = I$. -/
  map_one' : toFun 1 = 1
  /-- Multiplicativity $S(g_2 g_1) = S(g_2) S(g_1)$. -/
  map_mul' : ∀ g₂ g₁ : G, toFun (g₂ * g₁) = toFun g₂ * toFun g₁
  /-- Symplecticity $S(g)\Omega_\mu S(g)^{\mathrm{T}} = \Omega_\mu$ for all $g \in G$. -/
  isSymplectic : ∀ g : G, IsSymplecticMat μ (toFun g)

namespace SymplecticPhaseRep

variable {G : Type*} [Group G] {μ ν : Type*} [Fintype μ] [DecidableEq μ]
  [Fintype ν] [DecidableEq ν]

instance instCoeFun :
    CoeFun (SymplecticPhaseRep G μ) (fun _ ↦ G → Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :=
  ⟨SymplecticPhaseRep.toFun⟩

@[simp]
theorem map_one (S : SymplecticPhaseRep G μ) : S 1 = 1 := S.map_one'

@[simp]
theorem map_mul (S : SymplecticPhaseRep G μ) (g₂ g₁ : G) : S (g₂ * g₁) = S g₂ * S g₁ :=
  S.map_mul' g₂ g₁

@[simp]
theorem map_inv (S : SymplecticPhaseRep G μ) (g : G) : S g⁻¹ = (S g)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← S.map_mul, mul_inv_cancel, S.map_one]

/-- Induced action of `S` on `GaussianState μ`: $\rho \mapsto \rho(S(g)\Gamma S(g)^{\mathrm{T}},
S(g)\mathbf{d})$. -/
def actState (S : SymplecticPhaseRep G μ) (g : G) (ρ : GaussianState μ) : GaussianState μ :=
  ρ.symplecticMap (S.isSymplectic g) 0

@[simp]
theorem actState_cov (S : SymplecticPhaseRep G μ) (g : G) (ρ : GaussianState μ) :
    (S.actState g ρ).cov = S g * ρ.cov * (S g)ᵀ :=
  rfl

@[simp]
theorem actState_mean (S : SymplecticPhaseRep G μ) (g : G) (ρ : GaussianState μ) :
    (S.actState g ρ).mean = S g *ᵥ ρ.mean := by
  simp [actState]

@[simp]
theorem actState_one (S : SymplecticPhaseRep G μ) (ρ : GaussianState μ) :
    S.actState 1 ρ = ρ := by
  ext p q <;> simp

theorem actState_mul (S : SymplecticPhaseRep G μ) (g₂ g₁ : G) (ρ : GaussianState μ) :
    S.actState (g₂ * g₁) ρ = S.actState g₂ (S.actState g₁ ρ) := by
  ext p q
  · simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · simp [Matrix.mulVec_mulVec]

/-- Trivial symplectic representation $g \mapsto I$. -/
def trivial (Γ α : Type*) [Group Γ] [Fintype α] [DecidableEq α] : SymplecticPhaseRep Γ α where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (Matrix.one_mul 1).symm
  isSymplectic _ := isSymplecticMat_one α

/-- Time-reversed (complex-conjugate) symplectic phase-space representation
$g \mapsto \Sigma_\mu S(g) \Sigma_\mu$. -/
def timeRevConj (S : SymplecticPhaseRep G μ) : SymplecticPhaseRep G μ where
  toFun g := timeRev μ * S g * timeRev μ
  map_one' := by simp [timeRev_mul_self]
  map_mul' g₂ g₁ := by
    calc timeRev μ * S (g₂ * g₁) * timeRev μ
        = timeRev μ * (S g₂ * (timeRev μ * timeRev μ) * S g₁) * timeRev μ := by
            rw [S.map_mul, timeRev_mul_self, Matrix.mul_one]
      _ = (timeRev μ * S g₂ * timeRev μ) * (timeRev μ * S g₁ * timeRev μ) := by
            simp only [Matrix.mul_assoc]
  isSymplectic g := (S.isSymplectic g).timeRev_conj

@[simp]
theorem timeRevConj_apply (S : SymplecticPhaseRep G μ) (g : G) :
    S.timeRevConj g = timeRev μ * S g * timeRev μ :=
  rfl

/-- Bipartite direct-sum representation $g \mapsto S_A(g) \oplus S_B(g)$ on `(μ ⊕ ν) × Fin 2`. -/
def directSum (SA : SymplecticPhaseRep G μ) (SB : SymplecticPhaseRep G ν) :
    SymplecticPhaseRep G (μ ⊕ ν) where
  toFun g := phaseDirectSum (SA g) (SB g)
  map_one' := by simp
  map_mul' g₂ g₁ := by rw [SA.map_mul, SB.map_mul, phaseDirectSum_mul]
  isSymplectic g := (SA.isSymplectic g).directSum (SB.isSymplectic g)

@[simp]
theorem directSum_apply (SA : SymplecticPhaseRep G μ) (SB : SymplecticPhaseRep G ν) (g : G) :
    SA.directSum SB g = phaseDirectSum (SA g) (SB g) :=
  rfl

/-- A phase-space representation `S` is **passive** if every $S(g)$ is orthogonal symplectic. -/
def IsPassive (S : SymplecticPhaseRep G μ) : Prop :=
  ∀ g : G, IsPassiveSymplecticMat μ (S g)

/-- A phase-space representation `S` is **squeezed passive** if $S(g) = R O(g) R^{-1}$ for a
symplectic matrix $R$ and a passive representation $O$. -/
def IsSqueezedPassive (S : SymplecticPhaseRep G μ) : Prop :=
  ∃ (R : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (O : SymplecticPhaseRep G μ),
    IsSymplecticMat μ R ∧ O.IsPassive ∧ ∀ g : G, S g = R * O g * R⁻¹

theorem IsPassive.isSqueezedPassive {S : SymplecticPhaseRep G μ} (hS : S.IsPassive) :
    S.IsSqueezedPassive :=
  ⟨1, S, isSymplecticMat_one μ, hS, fun g ↦ by simp⟩

/-- Every squeezed passive representation admits a pure $G$-invariant `GaussianState` with zero
mean and covariance $R R^{\mathrm{T}}$. -/
theorem IsSqueezedPassive.exists_invariant_pure_gaussianState
    {S : SymplecticPhaseRep G μ} (hS : S.IsSqueezedPassive) :
    ∃ ρ : GaussianState μ, ρ.IsPure ∧ ρ.mean = 0 ∧ ∀ g : G, S.actState g ρ = ρ := by
  obtain ⟨R, O, hR, hO, hconj⟩ := hS
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  refine ⟨GaussianState.ofSymplectic R hR, GaussianState.isPure_ofSymplectic R hR,
    GaussianState.ofSymplectic_mean R hR, fun g ↦ GaussianState.ext ?_ ?_⟩
  · simp only [actState_cov, GaussianState.ofSymplectic_cov, hconj g, Matrix.transpose_mul]
    have hRinvT : (R⁻¹)ᵀ * Rᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv R hRdet, Matrix.transpose_one]
    calc R * O g * R⁻¹ * (R * Rᵀ) * (R⁻¹ᵀ * ((O g)ᵀ * Rᵀ))
        = R * O g * (R⁻¹ * R) * (Rᵀ * (R⁻¹)ᵀ) * (O g)ᵀ * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = R * (O g * (O g)ᵀ) * Rᵀ := by
            rw [Matrix.nonsing_inv_mul R hRdet, mul_eq_one_comm.mp hRinvT]
            simp [Matrix.mul_assoc]
      _ = R * Rᵀ := by rw [(hO g).2, Matrix.mul_one]
  · simp

/-- Phase-space $G$-invariance of a `GaussianState`: $S(g)\mathbf{d} = \mathbf{d}$ and
$S(g)\Gamma S(g)^{\mathrm{T}} = \Gamma$ for all $g \in G$. -/
def IsInvGaussianState (S : SymplecticPhaseRep G μ) (ρ : GaussianState μ) : Prop :=
  (∀ g : G, S g *ᵥ ρ.mean = ρ.mean) ∧ (∀ g : G, S g * ρ.cov * (S g)ᵀ = ρ.cov)

theorem isInvGaussianState_iff (S : SymplecticPhaseRep G μ) (ρ : GaussianState μ) :
    S.IsInvGaussianState ρ ↔ ∀ g : G, S.actState g ρ = ρ := by
  refine ⟨fun ⟨hd, hcov⟩ g ↦ GaussianState.ext (hcov g) (by simp [hd g]), fun h ↦ ⟨fun g ↦ ?_,
    fun g ↦ ?_⟩⟩
  · simpa using congrArg GaussianState.mean (h g)
  · exact congrArg GaussianState.cov (h g)

/-- Phase-space $(0,2)$-tensor invariance of a quadratic Hamiltonian matrix $H$:
$(S(g)^{-1})^{\mathrm{T}} H S(g)^{-1} = H$ for all $g \in G$. -/
def IsInvHamMat (S : SymplecticPhaseRep G μ) (H : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) : Prop :=
  ∀ g : G, (S g)⁻¹ᵀ * H * (S g)⁻¹ = H

/-- Equivalence between $(0,2)$-tensor invariance $(S(g)^{-1})^{\mathrm{T}} H S(g)^{-1} = H$ and
$(2,0)$-contraction invariance $S(g) \Omega H \Omega S(g)^{\mathrm{T}} = \Omega H \Omega$. -/
theorem isInvHamMat_iff_omega_conj (S : SymplecticPhaseRep G μ)
    (H : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    S.IsInvHamMat H ↔
      ∀ g : G, S g * sympForm μ * H * sympForm μ * (S g)ᵀ = sympForm μ * H * sympForm μ := by
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · have hSg := S.isSymplectic g
    have h1 : S g * sympForm μ = sympForm μ * (S g)⁻¹ᵀ := by
      have ht := congrArg Matrix.transpose hSg.sympForm_mul_transpose
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        sympForm_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at ht
      exact ht
    have h2 : sympForm μ * (S g)ᵀ = (S g)⁻¹ * sympForm μ := hSg.sympForm_mul_transpose
    calc S g * sympForm μ * H * sympForm μ * (S g)ᵀ
        = (S g * sympForm μ) * H * (sympForm μ * (S g)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = sympForm μ * ((S g)⁻¹ᵀ * H * (S g)⁻¹) * sympForm μ := by
            rw [h1, h2]; simp only [Matrix.mul_assoc]
      _ = sympForm μ * H * sympForm μ := by rw [h g]
  · have hSg := S.isSymplectic g
    have h1 : S g * sympForm μ = sympForm μ * (S g)⁻¹ᵀ := by
      have ht := congrArg Matrix.transpose hSg.sympForm_mul_transpose
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        sympForm_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at ht
      exact ht
    have h2 : sympForm μ * (S g)ᵀ = (S g)⁻¹ * sympForm μ := hSg.sympForm_mul_transpose
    have hg := h g
    have eq_mid : sympForm μ * ((S g)⁻¹ᵀ * H * (S g)⁻¹) * sympForm μ =
        sympForm μ * H * sympForm μ := by
      calc sympForm μ * ((S g)⁻¹ᵀ * H * (S g)⁻¹) * sympForm μ
          = (S g * sympForm μ) * H * (sympForm μ * (S g)ᵀ) := by
              rw [h1, h2]; simp only [Matrix.mul_assoc]
        _ = sympForm μ * H * sympForm μ := by simpa only [Matrix.mul_assoc] using hg
    calc (S g)⁻¹ᵀ * H * (S g)⁻¹
        = (-sympForm μ * sympForm μ) * ((S g)⁻¹ᵀ * H * (S g)⁻¹) * (-sympForm μ * sympForm μ) := by
            simp [sympForm_mul_self]
      _ = -sympForm μ * (sympForm μ * ((S g)⁻¹ᵀ * H * (S g)⁻¹) * sympForm μ) * (-sympForm μ) := by
            simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
      _ = -sympForm μ * (sympForm μ * H * sympForm μ) * (-sympForm μ) := by rw [eq_mid]
      _ = H := by
            calc -sympForm μ * (sympForm μ * H * sympForm μ) * (-sympForm μ)
                = (-sympForm μ * sympForm μ) * H * (sympForm μ * -sympForm μ) := by
                    simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
              _ = H := by simp [sympForm_mul_self]

/-- Equivalence between $(0,2)$-tensor invariance of $H$ and commutation of $S(g)$ with the
Hamiltonian phase-space generator $\Omega_\mu H$. -/
theorem isInvHamMat_iff_commute_sympForm_mul (S : SymplecticPhaseRep G μ)
    (H : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    S.IsInvHamMat H ↔ ∀ g : G, Commute (S g) (sympForm μ * H) := by
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · rw [Commute, SemiconjBy]
    have hSg := S.isSymplectic g
    have hdet : IsUnit (S g).det := (Matrix.isUnit_iff_isUnit_det (S g)).mp hSg.isUnit
    have h1 : S g * sympForm μ = sympForm μ * (S g)⁻¹ᵀ := by
      have ht := congrArg Matrix.transpose hSg.sympForm_mul_transpose
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        sympForm_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at ht
      exact ht
    calc S g * (sympForm μ * H)
        = (S g * sympForm μ) * H * ((S g)⁻¹ * S g) := by
            rw [Matrix.nonsing_inv_mul (S g) hdet, Matrix.mul_one, Matrix.mul_assoc]
      _ = sympForm μ * ((S g)⁻¹ᵀ * H * (S g)⁻¹) * S g := by
            rw [h1]; simp only [Matrix.mul_assoc]
      _ = (sympForm μ * H) * S g := by rw [h g]
  · have hSg := S.isSymplectic g
    have hdet : IsUnit (S g).det := (Matrix.isUnit_iff_isUnit_det (S g)).mp hSg.isUnit
    have h1 : S g * sympForm μ = sympForm μ * (S g)⁻¹ᵀ := by
      have ht := congrArg Matrix.transpose hSg.sympForm_mul_transpose
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        sympForm_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at ht
      exact ht
    have hg : (S g * sympForm μ) * H * (S g)⁻¹ = sympForm μ * H := by
      calc (S g * sympForm μ) * H * (S g)⁻¹
          = (S g * (sympForm μ * H)) * (S g)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = ((sympForm μ * H) * S g) * (S g)⁻¹ := by rw [(h g).eq]
        _ = sympForm μ * H := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (S g) hdet, Matrix.mul_one]
    rw [h1] at hg
    calc (S g)⁻¹ᵀ * H * (S g)⁻¹
        = (-sympForm μ * sympForm μ) * ((S g)⁻¹ᵀ * H * (S g)⁻¹) := by simp [sympForm_mul_self]
      _ = -sympForm μ * (sympForm μ * (S g)⁻¹ᵀ * H * (S g)⁻¹) := by
            simp only [Matrix.mul_assoc, Matrix.neg_mul]
      _ = -sympForm μ * (sympForm μ * H) := by rw [hg]
      _ = H := by
            rw [← Matrix.mul_assoc, Matrix.neg_mul, sympForm_mul_self, neg_neg, Matrix.one_mul]

/-- Type-1 phase-space asymmetry: the displacement vector breaks $G$-invariance. -/
def HasType1Asymmetry (S : SymplecticPhaseRep G μ) (ρ : GaussianState μ) : Prop :=
  ∃ g : G, S g *ᵥ ρ.mean ≠ ρ.mean

/-- Type-2 phase-space asymmetry: the covariance matrix breaks $G$-invariance. -/
def HasType2Asymmetry (S : SymplecticPhaseRep G μ) (ρ : GaussianState μ) : Prop :=
  ∃ g : G, S g * ρ.cov * (S g)ᵀ ≠ ρ.cov

theorem isInvGaussianState_iff_no_asymmetry (S : SymplecticPhaseRep G μ) (ρ : GaussianState μ) :
    S.IsInvGaussianState ρ ↔ ¬ S.HasType1Asymmetry ρ ∧ ¬ S.HasType2Asymmetry ρ := by
  simp [IsInvGaussianState, HasType1Asymmetry, HasType2Asymmetry]

end SymplecticPhaseRep

/-- Phase-space $G$-covariance of a heterogeneous Gaussian channel between representations `SA` and
`SB`: $\varphi(S_A(g)\rho) = S_B(g)\varphi(\rho)$ for all $g \in G$ and $\rho \in
\mathcal{GS}(\mu)$. -/
def HetGaussianChannel.IsCovariant {G : Type*} [Group G] {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (SA : SymplecticPhaseRep G μ) (SB : SymplecticPhaseRep G ν)
    (φ : HetGaussianChannel μ ν) : Prop :=
  ∀ (g : G) (ρ : GaussianState μ), φ.apply (SA.actState g ρ) = SB.actState g (φ.apply ρ)

/-- Exact phase-space characterization of covariant heterogeneous Gaussian channels:
$\varphi$ is $(S_A, S_B)$-covariant if and only if $S_B(g)\boldsymbol{\xi} = \boldsymbol{\xi}$,
$X S_A(g) = S_B(g) X$, and $S_B(g) Y S_B(g)^{\mathrm{T}} = Y$ for all $g \in G$. -/
theorem HetGaussianChannel.isCovariant_iff {G : Type*} [Group G] {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (SA : SymplecticPhaseRep G μ) (SB : SymplecticPhaseRep G ν)
    (φ : HetGaussianChannel μ ν) :
    φ.IsCovariant SA SB ↔
      (∀ g : G, SB g *ᵥ φ.disp = φ.disp) ∧
      (∀ g : G, φ.lin * SA g = SB g * φ.lin) ∧
      (∀ g : G, SB g * φ.noise * (SB g)ᵀ = φ.noise) := by
  constructor
  · intro hcov
    have hvac : ∀ g : G,
        φ.lin * SA g * (SA g)ᵀ * φ.linᵀ + φ.noise =
          SB g * (φ.lin * φ.linᵀ + φ.noise) * (SB g)ᵀ ∧
        φ.disp = SB g *ᵥ φ.disp := by
      intro g
      have hg := hcov g (GaussianState.vacuum μ)
      refine ⟨?_, ?_⟩
      · simpa [Matrix.mul_assoc] using congrArg GaussianState.cov hg
      · simpa using congrArg GaussianState.mean hg
    have hdisp : ∀ g : G, SB g *ᵥ φ.disp = φ.disp := fun g ↦ (hvac g).2.symm
    have hlin : ∀ g : G, φ.lin * SA g = SB g * φ.lin := by
      intro g
      ext p q
      have hm := congrArg (fun σ ↦ σ.mean p)
        (hcov g (GaussianState.displacedVacuum μ (Pi.single q 1)))
      simp only [HetGaussianChannel.apply_mean, SymplecticPhaseRep.actState_mean,
        GaussianState.displacedVacuum_mean, Matrix.mulVec_add, hdisp g, Pi.add_apply,
        add_left_inj] at hm
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hm
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hm
    refine ⟨hdisp, hlin, fun g ↦ ?_⟩
    have hc := congrArg GaussianState.cov
      (hcov g (GaussianState.ofSymplectic (SA g⁻¹) (SA.isSymplectic g⁻¹)))
    have hSA_cancel : SA g * (SA g⁻¹ * (SA g⁻¹)ᵀ) * (SA g)ᵀ = 1 := by
      have h1 : SA g * SA g⁻¹ = 1 := by rw [← SA.map_mul, mul_inv_cancel, SA.map_one]
      calc SA g * (SA g⁻¹ * (SA g⁻¹)ᵀ) * (SA g)ᵀ
          = (SA g * SA g⁻¹) * (SA g * SA g⁻¹)ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1]; simp
    have hc1 : (φ.apply (SA.actState g
        (GaussianState.ofSymplectic (SA g⁻¹) (SA.isSymplectic g⁻¹)))).cov =
        φ.lin * φ.linᵀ + φ.noise := by
      simp only [HetGaussianChannel.apply_cov, SymplecticPhaseRep.actState_cov,
        GaussianState.ofSymplectic_cov]
      rw [hSA_cancel, Matrix.mul_one]
    have hc2 : (SB.actState g (φ.apply
        (GaussianState.ofSymplectic (SA g⁻¹) (SA.isSymplectic g⁻¹)))).cov =
        φ.lin * φ.linᵀ + SB g * φ.noise * (SB g)ᵀ := by
      simp only [SymplecticPhaseRep.actState_cov, HetGaussianChannel.apply_cov,
        GaussianState.ofSymplectic_cov, Matrix.mul_add, Matrix.add_mul]
      congr 1
      have hl : SB g * φ.lin * SA g⁻¹ = φ.lin := by
        rw [← hlin g, Matrix.mul_assoc, ← SA.map_mul, mul_inv_cancel, SA.map_one, Matrix.mul_one]
      calc SB g * (φ.lin * (SA g⁻¹ * (SA g⁻¹)ᵀ) * φ.linᵀ) * (SB g)ᵀ
          = (SB g * φ.lin * SA g⁻¹) * (SB g * φ.lin * SA g⁻¹)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = φ.lin * φ.linᵀ := by rw [hl]
    rw [hc1, hc2] at hc
    exact (add_left_cancel hc).symm
  · rintro ⟨hdisp, hlin, hnoise⟩ g ρ
    refine GaussianState.ext ?_ ?_
    · simp only [HetGaussianChannel.apply_cov, SymplecticPhaseRep.actState_cov,
        Matrix.mul_add, Matrix.add_mul, hnoise g]
      congr 1
      have hlT : (SA g)ᵀ * φ.linᵀ = φ.linᵀ * (SB g)ᵀ := by
        simpa [Matrix.transpose_mul] using congrArg Matrix.transpose (hlin g)
      calc φ.lin * (SA g * ρ.cov * (SA g)ᵀ) * φ.linᵀ
          = (φ.lin * SA g) * ρ.cov * ((SA g)ᵀ * φ.linᵀ) := by simp only [Matrix.mul_assoc]
        _ = SB g * (φ.lin * ρ.cov * φ.linᵀ) * (SB g)ᵀ := by
              rw [hlin g, hlT]; simp only [Matrix.mul_assoc]
    · simp only [HetGaussianChannel.apply_mean, SymplecticPhaseRep.actState_mean,
        Matrix.mulVec_add, hdisp g]
      rw [Matrix.mulVec_mulVec, hlin g, ← Matrix.mulVec_mulVec]

/-- If $\varphi$ is $(S_A, S_B)$-covariant, so is its zero-displacement counterpart
$\varphi_0 = \varphi.\mathrm{zeroDisp}$. -/
theorem HetGaussianChannel.IsCovariant.zeroDisp {G : Type*} [Group G] {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {SA : SymplecticPhaseRep G μ} {SB : SymplecticPhaseRep G ν}
    {φ : HetGaussianChannel μ ν} (hφ : φ.IsCovariant SA SB) :
    φ.zeroDisp.IsCovariant SA SB := by
  obtain ⟨_, hlin, hnoise⟩ := (φ.isCovariant_iff SA SB).mp hφ
  exact (φ.zeroDisp.isCovariant_iff SA SB).mpr ⟨fun _ ↦ by simp, hlin, hnoise⟩

/-- Covariant Gaussian channels cannot create Type-1 asymmetry from a state without Type-1
asymmetry. -/
theorem HetGaussianChannel.not_hasType1Asymmetry_apply {G : Type*} [Group G] {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {SA : SymplecticPhaseRep G μ} {SB : SymplecticPhaseRep G ν}
    {φ : HetGaussianChannel μ ν} (hφ : φ.IsCovariant SA SB)
    {ρ : GaussianState μ} (hρ : ¬ SA.HasType1Asymmetry ρ) :
    ¬ SB.HasType1Asymmetry (φ.apply ρ) := by
  obtain ⟨hdisp, hlin, _⟩ := (φ.isCovariant_iff SA SB).mp hφ
  rw [SymplecticPhaseRep.HasType1Asymmetry] at hρ ⊢
  push Not at hρ ⊢
  intro g
  simp only [HetGaussianChannel.apply_mean, Matrix.mulVec_add, hdisp g]
  rw [Matrix.mulVec_mulVec, ← hlin g, ← Matrix.mulVec_mulVec, hρ g]

/-- Covariant Gaussian channels cannot create Type-2 asymmetry from a state without Type-2
asymmetry. -/
theorem HetGaussianChannel.not_hasType2Asymmetry_apply {G : Type*} [Group G] {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {SA : SymplecticPhaseRep G μ} {SB : SymplecticPhaseRep G ν}
    {φ : HetGaussianChannel μ ν} (hφ : φ.IsCovariant SA SB)
    {ρ : GaussianState μ} (hρ : ¬ SA.HasType2Asymmetry ρ) :
    ¬ SB.HasType2Asymmetry (φ.apply ρ) := by
  obtain ⟨_, hlin, hnoise⟩ := (φ.isCovariant_iff SA SB).mp hφ
  rw [SymplecticPhaseRep.HasType2Asymmetry] at hρ ⊢
  push Not at hρ ⊢
  intro g
  have hlT : (SB g * φ.lin)ᵀ = (SA g)ᵀ * φ.linᵀ := by
    rw [← hlin g, Matrix.transpose_mul]
  simp only [HetGaussianChannel.apply_cov, Matrix.mul_add, Matrix.add_mul, hnoise g]
  congr 1
  calc SB g * (φ.lin * ρ.cov * φ.linᵀ) * (SB g)ᵀ
      = (SB g * φ.lin) * ρ.cov * (SB g * φ.lin)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = φ.lin * (SA g * ρ.cov * (SA g)ᵀ) * φ.linᵀ := by
          rw [hlT, ← hlin g]; simp only [Matrix.mul_assoc]
    _ = φ.lin * ρ.cov * φ.linᵀ := by rw [hρ g]

/-- Transpose invariance of $(1,1)$-tensors under squeezed passive representations
$S(g) = R O(g) R^{-1}$ whenever $R^{\mathrm{T}} R$ normalizes the commutant of the passive
representation $O$. -/
theorem commute_transpose_of_squeezedPassive_normalizer {G : Type*} [Group G] {μ : Type*}
    [Fintype μ] [DecidableEq μ]
    {R : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hR : IsSymplecticMat μ R)
    {O : SymplecticPhaseRep G μ} (hO : O.IsPassive)
    (hnorm : ∀ M : Matrix (μ × Fin 2) (μ × Fin 2) ℝ,
      (∀ g : G, Commute M (O g)) →
        ∀ g : G, Commute ((Rᵀ * R) * M * (Rᵀ * R)⁻¹) (O g))
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (hV : ∀ g : G, Commute V (R * O g * R⁻¹)) :
    ∀ g : G, Commute Vᵀ (R * O g * R⁻¹) := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRTdet : IsUnit Rᵀ.det := by rwa [Matrix.det_transpose]
  have hM_comm : ∀ g : G, Commute (R⁻¹ * V * R) (O g) := by
    intro g
    rw [Commute, SemiconjBy]
    have hg := (hV g).eq
    calc (R⁻¹ * V * R) * O g
        = R⁻¹ * (V * (R * O g * R⁻¹)) * R := by
            simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRdet, Matrix.mul_one]
      _ = R⁻¹ * ((R * O g * R⁻¹) * V) * R := by rw [hg]
      _ = O g * (R⁻¹ * V * R) := by
            simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRdet, Matrix.one_mul]
  have hnorm_V := hnorm (R⁻¹ * V * R) hM_comm
  have hconj_eq : (Rᵀ * R) * (R⁻¹ * V * R) * (Rᵀ * R)⁻¹ = Rᵀ * V * (Rᵀ)⁻¹ := by
    have hinv : (Rᵀ * R)⁻¹ = R⁻¹ * (Rᵀ)⁻¹ := Matrix.mul_inv_rev Rᵀ R
    rw [hinv]
    calc Rᵀ * R * (R⁻¹ * V * R) * (R⁻¹ * (Rᵀ)⁻¹)
        = Rᵀ * (R * R⁻¹) * V * (R * R⁻¹) * (Rᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * V * (Rᵀ)⁻¹ := by
            rw [Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one, Matrix.mul_one]
  rw [hconj_eq] at hnorm_V
  have hinvT : ((Rᵀ)⁻¹)ᵀ = R⁻¹ := by
    have h1 : R * ((Rᵀ)⁻¹)ᵀ = 1 := by
      have h0 := congrArg Matrix.transpose (Matrix.nonsing_inv_mul Rᵀ hRTdet)
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h0
      exact h0
    exact (Matrix.inv_eq_right_inv h1).symm
  intro g
  have hg_inv := (hnorm_V g⁻¹).eq
  have hOg_inv_T : (O g⁻¹)ᵀ = O g := by
    rw [O.map_inv, (hO g).inv_eq_transpose, Matrix.transpose_transpose]
  have hT := congrArg Matrix.transpose hg_inv
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hinvT, hOg_inv_T] at hT
  have hT' : (R⁻¹ * Vᵀ * R) * O g = O g * (R⁻¹ * Vᵀ * R) := by
    simpa only [Matrix.mul_assoc] using hT.symm
  rw [Commute, SemiconjBy]
  calc Vᵀ * (R * O g * R⁻¹)
      = (R * R⁻¹) * Vᵀ * (R * O g * R⁻¹) := by
          rw [Matrix.mul_nonsing_inv R hRdet, Matrix.one_mul]
    _ = R * ((R⁻¹ * Vᵀ * R) * O g) * R⁻¹ := by simp only [Matrix.mul_assoc]
    _ = R * (O g * (R⁻¹ * Vᵀ * R)) * R⁻¹ := by rw [hT']
    _ = R * O g * R⁻¹ * Vᵀ * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
    _ = R * O g * R⁻¹ * Vᵀ := by rw [Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one]

end SymplecticRepresentations

end QuantumInformation
