module

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Prod.Lex.Basic

/-!
# Joint Spectral Functional Calculus and the Bell–Kochen–Specker Theorem

Simultaneous spectral functional calculus for commuting symmetric operators on finite-dimensional
complex inner product spaces, non-contextual value maps (`IsNonContextualValueMap`), the
Bell–Kochen–Specker theorem for `3 ≤ Module.finrank ℂ H` via Conway–Kochen $31$-vector
uncolorability, and a Bloch-lexicographic sharpness witness on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- Joint functional calculus: `QuantumInformation.jointEigenspace`,
  `QuantumInformation.commutingSymmetricFunc`, `QuantumInformation.iSup_jointEigenspace_eq_top`,
  `QuantumInformation.commutingSymmetricFunc_apply_of_mem`, `..._of_eigenvector`,
  `QuantumInformation.isSymmetric_commutingSymmetricFunc`,
  `QuantumInformation.commutingSymmetricFunc_add`, `..._mul`, `..._fst`,
  `QuantumInformation.nJointEigenspace`, `QuantumInformation.nCommutingSymmetricFunc`,
  `QuantumInformation.nCommutingSymmetricFunc_apply_of_eigenvector`.
- Non-contextual value maps: `QuantumInformation.IsNonContextualValueMap`,
  `QuantumInformation.isNonContextualValueMap_of_nCommuting`,
  `QuantumInformation.IsNonContextualValueMap.map_id`, `map_zero`, `map_add_of_commute`,
  `map_mul_of_commute`, `map_smul`, `QuantumInformation.rankOneProj`,
  `QuantumInformation.isSymmetric_rankOneProj`, `QuantumInformation.rankOneProj_apply_self`,
  `rankOneProj_apply_of_inner_eq_zero`, `commute_rankOneProj_of_inner_eq_zero`,
  `sum_rankOneProj_orthonormalBasis`, `rankOneProj_eq_zero_or_one`, `sum_rankOneProj_eq_one`,
  `rankOneProj_add_le_one`.
- Bell–Kochen–Specker & $d = 2$ sharpness: `QuantumInformation.conwayKochenVectors`,
  `QuantumInformation.conwayKochen_uncolorable`,
  `QuantumInformation.not_exists_isNonContextualValueMap`,
  `QuantumInformation.bellSpinHalfValueMap`,
  `QuantumInformation.isNonContextualValueMap_bellSpinHalfValueMap`,
  `QuantumInformation.exists_isNonContextualValueMap_fin_two`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace QuantumInformation

section JointFunctionalCalculus

private lemma iSup_eigenspace_eq_top_of_isSymmetric {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    ⨆ μ : ℝ, Module.End.eigenspace A (μ : ℂ) = ⊤ := by
  have huniv : Module.End.pointSpectralSubspace A Set.univ = ⊤ := by
    simpa using hA.pointSpectralSubspace_sup_compl_eq_top Set.univ
  simpa [Module.End.pointSpectralSubspace_eq_iSup] using huniv

/-- Joint eigenspace $\ker(O_1 - \mu_1 \mathrm{id}_H) \cap \ker(O_2 - \mu_2 \mathrm{id}_H)$. -/
def jointEigenspace {H : Type*} [AddCommGroup H] [Module ℂ H]
    (O₁ O₂ : H →ₗ[ℂ] H) (μ₁ μ₂ : ℝ) : Submodule ℂ H :=
  Module.End.eigenspace O₁ (μ₁ : ℂ) ⊓ Module.End.eigenspace O₂ (μ₂ : ℂ)

/-- Definitional expansion of `jointEigenspace O₁ O₂ μ₁ μ₂`. -/
lemma jointEigenspace_def {H : Type*} [AddCommGroup H] [Module ℂ H] (O₁ O₂ : H →ₗ[ℂ] H)
    (μ₁ μ₂ : ℝ) : jointEigenspace O₁ O₂ μ₁ μ₂ =
      Module.End.eigenspace O₁ (μ₁ : ℂ) ⊓ Module.End.eigenspace O₂ (μ₂ : ℂ) := by rfl

/-- $x \in \mathrm{jointEigenspace}\,O_1\,O_2\,\mu_1\,\mu_2 \iff
O_1 x = \mu_1 x \land O_2 x = \mu_2 x$. -/
@[simp, grind =]
lemma mem_jointEigenspace_iff {H : Type*} [AddCommGroup H] [Module ℂ H] (O₁ O₂ : H →ₗ[ℂ] H)
    (μ₁ μ₂ : ℝ) (x : H) :
    x ∈ jointEigenspace O₁ O₂ μ₁ μ₂ ↔ O₁ x = (μ₁ : ℂ) • x ∧ O₂ x = (μ₂ : ℂ) • x := by
  rw [jointEigenspace_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff]

private lemma isOrtho_jointEigenspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {O₁ O₂ : H →ₗ[ℂ] H} (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) {p q : ℝ × ℝ}
    (hpq : p ≠ q) : jointEigenspace O₁ O₂ p.1 p.2 ⟂ jointEigenspace O₁ O₂ q.1 q.2 := by
  rw [jointEigenspace_def, jointEigenspace_def]; rw [Ne, Prod.ext_iff, not_and_or] at hpq
  rcases hpq with h | h
  · exact (h₁.orthogonalFamily_eigenspaces.isOrtho (Complex.ofReal_inj.ne.mpr h)).mono
      inf_le_left inf_le_left
  · exact (h₂.orthogonalFamily_eigenspaces.isOrtho (Complex.ofReal_inj.ne.mpr h)).mono
      inf_le_right inf_le_right

/-- Joint spectral functional calculus $f(O_1, O_2)$ of commuting symmetric operators. -/
def commutingSymmetricFunc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (O₁ O₂ : H →ₗ[ℂ] H) (_h₁ : O₁.IsSymmetric) (_h₂ : O₂.IsSymmetric)
    (_hcomm : Commute O₁ O₂) (f : ℝ → ℝ → ℝ) : H →ₗ[ℂ] H :=
  ∑ p ∈ (Module.End.finite_restrictedPointSpectrum O₁ ⊤).toFinset ×ˢ
      (Module.End.finite_restrictedPointSpectrum O₂ ⊤).toFinset,
    (f p.1 p.2 : ℂ) • (jointEigenspace O₁ O₂ p.1 p.2).starProjection.toLinearMap

/-- Definitional expansion of `commutingSymmetricFunc`. -/
lemma commutingSymmetricFunc_def {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (O₁ O₂ : H →ₗ[ℂ] H) (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂)
    (f : ℝ → ℝ → ℝ) : commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f =
      ∑ p ∈ (Module.End.finite_restrictedPointSpectrum O₁ ⊤).toFinset ×ˢ
          (Module.End.finite_restrictedPointSpectrum O₂ ⊤).toFinset,
        (f p.1 p.2 : ℂ) • (jointEigenspace O₁ O₂ p.1 p.2).starProjection.toLinearMap := by rfl

/-- Joint eigenspaces of commuting symmetric operators indexed by their finite real point spectra
span $H$. -/
theorem iSup_jointEigenspace_eq_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {O₁ O₂ : H →ₗ[ℂ] H} (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂) :
    ⨆ p ∈ (Module.End.finite_restrictedPointSpectrum O₁ ⊤).toFinset ×ˢ
        (Module.End.finite_restrictedPointSpectrum O₂ ⊤).toFinset,
      jointEigenspace O₁ O₂ p.1 p.2 = ⊤ := by
  set S₁ := (Module.End.finite_restrictedPointSpectrum O₁ ⊤).toFinset
  set S₂ := (Module.End.finite_restrictedPointSpectrum O₂ ⊤).toFinset
  refine eq_top_iff.mpr ?_; rw [← iSup_eigenspace_eq_top_of_isSymmetric h₁]
  refine iSup_le fun μ₁ ↦ ?_
  set E₁ := Module.End.eigenspace O₁ (μ₁ : ℂ)
  have hE₁ : ∀ x ∈ E₁, O₂ x ∈ E₁ := fun x hx ↦ Module.End.mem_eigenspace_iff.mpr (by
    rw [Module.End.mem_eigenspace_iff] at hx
    calc O₁ (O₂ x) = (O₁ * O₂) x := rfl
      _ = (O₂ * O₁) x := by rw [hcomm.eq]
      _ = O₂ (O₁ x) := rfl
      _ = (μ₁ : ℂ) • O₂ x := by rw [hx, map_smul])
  have hsup₂ : ⨆ μ₂ : ℝ, Module.End.eigenspace (O₂.restrict hE₁) (μ₂ : ℂ) = ⊤ :=
    iSup_eigenspace_eq_top_of_isSymmetric (h₂.restrict_invariant hE₁)
  intro x hx
  have hx' : x ∈ (⨆ μ₂ : ℝ, Module.End.eigenspace (O₂.restrict hE₁) (μ₂ : ℂ)).map E₁.subtype := by
    rw [hsup₂]; exact ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩
  rw [Submodule.map_iSup] at hx'
  have hle : ⨆ μ₂ : ℝ, (Module.End.eigenspace (O₂.restrict hE₁) (μ₂ : ℂ)).map E₁.subtype ≤
      ⨆ p ∈ S₁ ×ˢ S₂, jointEigenspace O₁ O₂ p.1 p.2 := by
    refine iSup_le fun μ₂ ↦ ?_; rintro _ ⟨y, hy, rfl⟩
    rcases eq_or_ne (y : H) 0 with hy0 | hy0
    · change (y : H) ∈ _; rw [hy0]; exact Submodule.zero_mem _
    · have hy₁ : O₁ (y : H) = (μ₁ : ℂ) • (y : H) := Module.End.mem_eigenspace_iff.mp y.2
      have hy₂ : O₂ (y : H) = (μ₂ : ℂ) • (y : H) :=
        congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)
      have hμ₁ : μ₁ ∈ S₁ := (Module.End.finite_restrictedPointSpectrum O₁ ⊤).mem_toFinset.mpr
        (Module.End.mem_restrictedPointSpectrum Submodule.mem_top hy0 hy₁)
      have hμ₂ : μ₂ ∈ S₂ := (Module.End.finite_restrictedPointSpectrum O₂ ⊤).mem_toFinset.mpr
        (Module.End.mem_restrictedPointSpectrum Submodule.mem_top hy0 hy₂)
      exact Submodule.mem_iSup_of_mem (μ₁, μ₂) (Submodule.mem_iSup_of_mem
        (Finset.mem_product.mpr ⟨hμ₁, hμ₂⟩)
        ((mem_jointEigenspace_iff O₁ O₂ μ₁ μ₂ _).mpr ⟨hy₁, hy₂⟩))
  exact hle hx'

/-- Evaluating `commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f` on $x \in
\mathrm{jointEigenspace}\,O_1\,O_2\,\mu_1\,\mu_2$ scales $x$ by $f(\mu_1, \mu_2)$. -/
theorem commutingSymmetricFunc_apply_of_mem {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {O₁ O₂ : H →ₗ[ℂ] H} (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂)
    (f : ℝ → ℝ → ℝ) {μ₁ μ₂ : ℝ} {x : H} (hx : x ∈ jointEigenspace O₁ O₂ μ₁ μ₂) :
    commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f x = (f μ₁ μ₂ : ℂ) • x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨hx₁, hx₂⟩ := (mem_jointEigenspace_iff O₁ O₂ μ₁ μ₂ x).mp hx
  have hmem₁ := (Module.End.finite_restrictedPointSpectrum O₁ ⊤).mem_toFinset.mpr
    (Module.End.mem_restrictedPointSpectrum Submodule.mem_top hx0 hx₁)
  have hmem₂ := (Module.End.finite_restrictedPointSpectrum O₂ ⊤).mem_toFinset.mpr
    (Module.End.mem_restrictedPointSpectrum Submodule.mem_top hx0 hx₂)
  rw [commutingSymmetricFunc_def, LinearMap.sum_apply]
  refine (Finset.sum_eq_single (μ₁, μ₂) (fun p _ hp ↦ ?_) (fun hnot ↦ ?_)).trans ?_
  · have hproj := (jointEigenspace O₁ O₂ p.1 p.2).starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_jointEigenspace h₁ h₂ hp).symm.le hx)
    rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, hproj, smul_zero]
  · exact (hnot (Finset.mem_product.mpr ⟨hmem₁, hmem₂⟩)).elim
  · rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff.mpr hx]

/-- Evaluating `commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f` on a simultaneous eigenvector $x$
yields $f(\mu_1, \mu_2) x$. -/
theorem commutingSymmetricFunc_apply_of_eigenvector {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {O₁ O₂ : H →ₗ[ℂ] H} (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂)
    (f : ℝ → ℝ → ℝ) {μ₁ μ₂ : ℝ} {x : H} (hx₁ : O₁ x = (μ₁ : ℂ) • x)
    (hx₂ : O₂ x = (μ₂ : ℂ) • x) :
    commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f x = (f μ₁ μ₂ : ℂ) • x :=
  commutingSymmetricFunc_apply_of_mem h₁ h₂ hcomm f
    ((mem_jointEigenspace_iff O₁ O₂ μ₁ μ₂ x).mpr ⟨hx₁, hx₂⟩)

private lemma eq_commutingSymmetricFunc_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {O₁ O₂ : H →ₗ[ℂ] H} (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂)
    (f : ℝ → ℝ → ℝ) {T : H →ₗ[ℂ] H} : T = commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f ↔
      ∀ (μ₁ μ₂ : ℝ) (x : H), x ∈ jointEigenspace O₁ O₂ μ₁ μ₂ → T x = (f μ₁ μ₂ : ℂ) • x := by
  refine ⟨fun h μ₁ μ₂ x hx ↦ h ▸ commutingSymmetricFunc_apply_of_mem h₁ h₂ hcomm f hx, fun h ↦ ?_⟩
  ext x
  have hle : ⨆ p ∈ (Module.End.finite_restrictedPointSpectrum O₁ ⊤).toFinset ×ˢ
      (Module.End.finite_restrictedPointSpectrum O₂ ⊤).toFinset, jointEigenspace O₁ O₂ p.1 p.2 ≤
      T.eqLocus (commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f) := iSup₂_le fun p _ y hy ↦ by
    rw [LinearMap.mem_eqLocus, h p.1 p.2 y hy, commutingSymmetricFunc_apply_of_mem h₁ h₂ hcomm f hy]
  rw [iSup_jointEigenspace_eq_top h₁ h₂ hcomm, top_le_iff] at hle
  exact LinearMap.mem_eqLocus.mp (hle ▸ Submodule.mem_top)

/-- `commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f` is symmetric. -/
theorem isSymmetric_commutingSymmetricFunc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {O₁ O₂ : H →ₗ[ℂ] H} (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂)
    (f : ℝ → ℝ → ℝ) : (commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f).IsSymmetric := by
  rw [commutingSymmetricFunc_def]
  exact LinearMap.isSymmetric_sum _ fun p _ ↦
    ((jointEigenspace O₁ O₂ p.1 p.2).starProjection_isSymmetric).smul
      (Complex.conj_ofReal (f p.1 p.2))

/-- Applying `commutingSymmetricFunc` to $(a, b) \mapsto a + b$ recovers $O_1 + O_2$. -/
theorem commutingSymmetricFunc_add {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {O₁ O₂ : H →ₗ[ℂ] H} (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂) :
    commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm (fun a b ↦ a + b) = O₁ + O₂ := by
  symm; refine (eq_commutingSymmetricFunc_iff h₁ h₂ hcomm _).mpr fun μ₁ μ₂ x hx ↦ ?_
  obtain ⟨hx₁, hx₂⟩ := (mem_jointEigenspace_iff O₁ O₂ μ₁ μ₂ x).mp hx
  simp only [LinearMap.add_apply, hx₁, hx₂, Complex.ofReal_add, add_smul]

/-- Applying `commutingSymmetricFunc` to $(a, b) \mapsto a b$ recovers $O_1 \circ O_2$. -/
theorem commutingSymmetricFunc_mul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {O₁ O₂ : H →ₗ[ℂ] H} (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂) :
    commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm (fun a b ↦ a * b) = O₁ ∘ₗ O₂ := by
  symm; refine (eq_commutingSymmetricFunc_iff h₁ h₂ hcomm _).mpr fun μ₁ μ₂ x hx ↦ ?_
  obtain ⟨hx₁, hx₂⟩ := (mem_jointEigenspace_iff O₁ O₂ μ₁ μ₂ x).mp hx
  rw [LinearMap.comp_apply, hx₂, map_smul, hx₁, smul_smul, mul_comm, Complex.ofReal_mul]

/-- Applying `commutingSymmetricFunc` on $(O_1, O_1)$ to $(a, \_) \mapsto g(a)$ agrees with
`h₁.cfc g`. -/
theorem commutingSymmetricFunc_fst {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {O₁ : H →ₗ[ℂ] H} (h₁ : O₁.IsSymmetric) (g : ℝ → ℝ) :
    commutingSymmetricFunc O₁ O₁ h₁ h₁ (Commute.refl O₁) (fun a _ ↦ g a) = h₁.cfc g := by
  symm; refine (eq_commutingSymmetricFunc_iff h₁ h₁ (Commute.refl O₁) _).mpr fun μ₁ _ x hx ↦ ?_
  obtain ⟨hx₁, _⟩ := (mem_jointEigenspace_iff O₁ O₁ μ₁ _ x).mp hx
  exact h₁.cfc_apply_of_apply_eq_smul g hx₁

/-- Simultaneous eigenspace $\bigcap_{i < n} \ker(O_i - \mu_i \mathrm{id}_H)$ of an $n$-tuple of
endomorphisms $O$ at $\mu : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def nJointEigenspace {H : Type*} [AddCommGroup H] [Module ℂ H] {n : ℕ}
    (O : Fin n → (H →ₗ[ℂ] H)) (μ : Fin n → ℝ) : Submodule ℂ H :=
  ⨅ i : Fin n, Module.End.eigenspace (O i) (μ i : ℂ)

/-- Definitional expansion of `nJointEigenspace O μ`. -/
lemma nJointEigenspace_def {H : Type*} [AddCommGroup H] [Module ℂ H] {n : ℕ}
    (O : Fin n → (H →ₗ[ℂ] H)) (μ : Fin n → ℝ) :
    nJointEigenspace O μ = ⨅ i : Fin n, Module.End.eigenspace (O i) (μ i : ℂ) := by rfl

/-- $x \in \mathrm{nJointEigenspace}\,O\,\mu \iff \forall i,\, O_i x = \mu_i x$. -/
@[simp, grind =]
lemma mem_nJointEigenspace_iff {H : Type*} [AddCommGroup H] [Module ℂ H] {n : ℕ}
    (O : Fin n → (H →ₗ[ℂ] H)) (μ : Fin n → ℝ) (x : H) :
    x ∈ nJointEigenspace O μ ↔ ∀ i : Fin n, O i x = (μ i : ℂ) • x := by
  rw [nJointEigenspace_def, Submodule.mem_iInf]
  exact forall_congr' fun i ↦ Module.End.mem_eigenspace_iff

/-- Multivariable joint spectral functional calculus $f(O_0, \dots, O_{n-1})$ for pairwise
commuting symmetric operators. -/
def nCommutingSymmetricFunc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {n : ℕ} (O : Fin n → (H →ₗ[ℂ] H)) (_hO : ∀ i, (O i).IsSymmetric)
    (_hcomm : ∀ i j, Commute (O i) (O j)) (f : (Fin n → ℝ) → ℝ) : H →ₗ[ℂ] H :=
  ∑ μ ∈ Fintype.piFinset
      (fun i : Fin n ↦ (Module.End.finite_restrictedPointSpectrum (O i) ⊤).toFinset),
    (f μ : ℂ) • (nJointEigenspace O μ).starProjection.toLinearMap

/-- Definitional expansion of `nCommutingSymmetricFunc`. -/
lemma nCommutingSymmetricFunc_def {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {n : ℕ} (O : Fin n → (H →ₗ[ℂ] H)) (hO : ∀ i, (O i).IsSymmetric)
    (hcomm : ∀ i j, Commute (O i) (O j)) (f : (Fin n → ℝ) → ℝ) :
    nCommutingSymmetricFunc O hO hcomm f =
      ∑ μ ∈ Fintype.piFinset
          (fun i : Fin n ↦ (Module.End.finite_restrictedPointSpectrum (O i) ⊤).toFinset),
        (f μ : ℂ) • (nJointEigenspace O μ).starProjection.toLinearMap := by rfl

/-- Evaluating `nCommutingSymmetricFunc O hO hcomm f` on a simultaneous eigenvector $x$ with
$O_i x = \mu_i x$ yields $f(\mu) x$. -/
theorem nCommutingSymmetricFunc_apply_of_eigenvector {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {n : ℕ} (O : Fin n → (H →ₗ[ℂ] H)) (hO : ∀ i, (O i).IsSymmetric)
    (hcomm : ∀ i j, Commute (O i) (O j)) (f : (Fin n → ℝ) → ℝ)
    {x : H} {μ : Fin n → ℝ} (hx : ∀ i, O i x = (μ i : ℂ) • x) :
    nCommutingSymmetricFunc O hO hcomm f x = (f μ : ℂ) • x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hx_mem : x ∈ nJointEigenspace O μ := (mem_nJointEigenspace_iff O μ x).mpr hx
  have hmem : μ ∈ Fintype.piFinset
      (fun i : Fin n ↦ (Module.End.finite_restrictedPointSpectrum (O i) ⊤).toFinset) :=
    Fintype.mem_piFinset.mpr fun i ↦
      (Module.End.finite_restrictedPointSpectrum (O i) ⊤).mem_toFinset.mpr
        (Module.End.mem_restrictedPointSpectrum Submodule.mem_top hx0 (hx i))
  rw [nCommutingSymmetricFunc_def, LinearMap.sum_apply]
  refine (Finset.sum_eq_single μ (fun ν _ hν ↦ ?_) (fun hnot ↦ ?_)).trans ?_
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hν
    have horth : nJointEigenspace O ν ⟂ nJointEigenspace O μ :=
      ((hO i).orthogonalFamily_eigenspaces.isOrtho (Complex.ofReal_inj.ne.mpr hi)).mono
        (iInf_le _ i) (iInf_le _ i)
    rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      (nJointEigenspace O ν).starProjection_apply_eq_zero_iff.mpr (horth.symm.le hx_mem), smul_zero]
  · exact (hnot hmem).elim
  · rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff.mpr hx_mem]

end JointFunctionalCalculus

section NonContextualValueMaps

/-- A functional $v : (H \to_{\mathbb{C}} H) \to \mathbb{R}$ is a *non-contextual value map* if
$v(O)$ is an eigenvalue of every symmetric $O$ and $v(f(O_1, O_2)) = f(v(O_1), v(O_2))$ for all
commuting symmetric $O_1, O_2$ and $f : \mathbb{R}^2 \to \mathbb{R}$. -/
def IsNonContextualValueMap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (v : (H →ₗ[ℂ] H) → ℝ) : Prop :=
  (∀ O : H →ₗ[ℂ] H, O.IsSymmetric → Module.End.HasEigenvalue O (v O : ℂ)) ∧
    (∀ (O₁ O₂ : H →ₗ[ℂ] H) (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂)
      (f : ℝ → ℝ → ℝ), v (commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f) = f (v O₁) (v O₂))

/-- Definitional expansion of `IsNonContextualValueMap`. -/
lemma isNonContextualValueMap_def {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (v : (H →ₗ[ℂ] H) → ℝ) : IsNonContextualValueMap v ↔
      (∀ O : H →ₗ[ℂ] H, O.IsSymmetric → Module.End.HasEigenvalue O (v O : ℂ)) ∧
        (∀ (O₁ O₂ : H →ₗ[ℂ] H) (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric)
          (hcomm : Commute O₁ O₂) (f : ℝ → ℝ → ℝ),
          v (commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f) = f (v O₁) (v O₂)) := by rfl

/-- Unfolding characterization of `IsNonContextualValueMap`. -/
@[simp, grind =]
lemma isNonContextualValueMap_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (v : (H →ₗ[ℂ] H) → ℝ) : IsNonContextualValueMap v ↔
      (∀ O : H →ₗ[ℂ] H, O.IsSymmetric → Module.End.HasEigenvalue O (v O : ℂ)) ∧
        (∀ (O₁ O₂ : H →ₗ[ℂ] H) (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric)
          (hcomm : Commute O₁ O₂) (f : ℝ → ℝ → ℝ),
          v (commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f) = f (v O₁) (v O₂)) := by rfl

/-- If $0 < \dim_{\mathbb{C}} H$ and $v$ satisfies the one- and two-variable functional rules for
`nCommutingSymmetricFunc`, then $v$ is a non-contextual value map. -/
theorem isNonContextualValueMap_of_nCommuting {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (hdim : 0 < Module.finrank ℂ H) (v : (H →ₗ[ℂ] H) → ℝ)
    (h1 : ∀ (O : Fin 1 → (H →ₗ[ℂ] H)) (hO : ∀ i, (O i).IsSymmetric)
      (hcomm : ∀ i j, Commute (O i) (O j)) (f : (Fin 1 → ℝ) → ℝ),
      v (nCommutingSymmetricFunc O hO hcomm f) = f (fun i ↦ v (O i)))
    (h2 : ∀ (O : Fin 2 → (H →ₗ[ℂ] H)) (hO : ∀ i, (O i).IsSymmetric)
      (hcomm : ∀ i j, Commute (O i) (O j)) (f : (Fin 2 → ℝ) → ℝ),
      v (nCommutingSymmetricFunc O hO hcomm f) = f (fun i ↦ v (O i))) :
    IsNonContextualValueMap v := by classical
  refine ⟨fun O hO ↦ ?_, fun O₁ O₂ h₁ h₂ hcomm f ↦ ?_⟩
  · have : Nontrivial H := Module.nontrivial_of_finrank_pos hdim
    let b := hO.eigenvectorBasis rfl; let lam := hO.eigenvalues rfl; let μ₀ : ℝ := lam ⟨0, hdim⟩
    have hμ₀ : μ₀ ∈ Module.End.restrictedPointSpectrum O ⊤ :=
      Module.End.mem_restrictedPointSpectrum Submodule.mem_top
        (b.orthonormal.ne_zero ⟨0, hdim⟩) (hO.apply_eigenvectorBasis rfl ⟨0, hdim⟩)
    let g : ℝ → ℝ := fun r ↦ if r ∈ Module.End.restrictedPointSpectrum O ⊤ then r else μ₀
    have hg_mem : ∀ r : ℝ, g r ∈ Module.End.restrictedPointSpectrum O ⊤ := fun r ↦ by
      dsimp [g]; split_ifs with hr <;> [exact hr; exact hμ₀]
    have hg_eq : ∀ r ∈ Module.End.restrictedPointSpectrum O ⊤, g r = r := fun r hr ↦ by
      dsimp [g]; split_ifs; rfl
    let O₁ : Fin 1 → (H →ₗ[ℂ] H) := fun _ ↦ O
    have hO₁ : ∀ i, (O₁ i).IsSymmetric := fun _ ↦ hO
    have hcomm₁ : ∀ i j, Commute (O₁ i) (O₁ j) := fun _ _ ↦ Commute.refl O
    let f₁ : (Fin 1 → ℝ) → ℝ := fun x ↦ g (x 0)
    have hGO : nCommutingSymmetricFunc O₁ hO₁ hcomm₁ f₁ = O := by
      ext x; rw [← b.sum_repr' x, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_spec : lam k ∈ Module.End.restrictedPointSpectrum O ⊤ :=
        Module.End.mem_restrictedPointSpectrum Submodule.mem_top
          (b.orthonormal.ne_zero k) (hO.apply_eigenvectorBasis rfl k)
      have hbk : O (b k) = (lam k : ℂ) • b k := hO.apply_eigenvectorBasis rfl k
      rw [map_smul, map_smul,
        nCommutingSymmetricFunc_apply_of_eigenvector O₁ hO₁ hcomm₁ f₁ (fun _ ↦ hbk)]
      change ⟪b k, x⟫_ℂ • (g (lam k) : ℂ) • b k = ⟪b k, x⟫_ℂ • O (b k)
      rw [hg_eq (lam k) hk_spec, hbk]
    have hv_mem : v O ∈ Module.End.restrictedPointSpectrum O ⊤ :=
      ((congrArg v hGO).symm.trans (h1 O₁ hO₁ hcomm₁ f₁)) ▸ hg_mem (v O)
    rwa [Module.End.restrictedPointSpectrum_top] at hv_mem
  · let O' : Fin 2 → (H →ₗ[ℂ] H) := ![O₁, O₂]
    have hO' : ∀ i : Fin 2, (O' i).IsSymmetric := fun i ↦ by fin_cases i <;> assumption
    have hcomm' : ∀ i j : Fin 2, Commute (O' i) (O' j) := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [O', Commute.refl, hcomm, hcomm.symm]
    let f' : (Fin 2 → ℝ) → ℝ := fun x ↦ f (x 0) (x 1)
    have heq : commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f =
        nCommutingSymmetricFunc O' hO' hcomm' f' := by
      symm; rw [eq_commutingSymmetricFunc_iff]; intro μ₁ μ₂ x hx
      obtain ⟨hx₁, hx₂⟩ := (mem_jointEigenspace_iff O₁ O₂ μ₁ μ₂ x).mp hx
      exact nCommutingSymmetricFunc_apply_of_eigenvector O' hO' hcomm' f' (μ := ![μ₁, μ₂])
        (fun i ↦ by fin_cases i <;> assumption)
    rw [heq, h2 O' hO' hcomm' f']; rfl

/-- For a non-contextual value map $v$, $v(\mathrm{id}_H) = 1$. -/
theorem IsNonContextualValueMap.map_id {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {v : (H →ₗ[ℂ] H) → ℝ} (hv : IsNonContextualValueMap v) :
    v (LinearMap.id : H →ₗ[ℂ] H) = 1 := by
  obtain ⟨x, hx, hx0⟩ := (hv.1 LinearMap.id LinearMap.IsSymmetric.id).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, LinearMap.id_apply] at hx
  exact Complex.ofReal_injective
    (smul_left_injective ℂ hx0 (by simpa using hx : (1 : ℂ) • x = (v LinearMap.id : ℂ) • x)).symm

/-- For a non-contextual value map $v$, $v(0) = 0$. -/
theorem IsNonContextualValueMap.map_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {v : (H →ₗ[ℂ] H) → ℝ} (hv : IsNonContextualValueMap v) : v (0 : H →ₗ[ℂ] H) = 0 := by
  obtain ⟨x, hx, hx0⟩ := (hv.1 0 LinearMap.IsSymmetric.zero).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, LinearMap.zero_apply] at hx
  exact Complex.ofReal_injective ((smul_eq_zero.mp hx.symm).resolve_right hx0)

/-- Additivity of a non-contextual value map on commuting symmetric operators. -/
theorem IsNonContextualValueMap.map_add_of_commute {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {v : (H →ₗ[ℂ] H) → ℝ} (hv : IsNonContextualValueMap v) {O₁ O₂ : H →ₗ[ℂ] H}
    (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂) :
    v (O₁ + O₂) = v O₁ + v O₂ := by
  rw [← commutingSymmetricFunc_add h₁ h₂ hcomm]; exact hv.2 O₁ O₂ h₁ h₂ hcomm (fun a b ↦ a + b)

/-- Multiplicativity of a non-contextual value map on commuting symmetric operators. -/
theorem IsNonContextualValueMap.map_mul_of_commute {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {v : (H →ₗ[ℂ] H) → ℝ} (hv : IsNonContextualValueMap v) {O₁ O₂ : H →ₗ[ℂ] H}
    (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂) :
    v (O₁ ∘ₗ O₂) = v O₁ * v O₂ := by
  rw [← commutingSymmetricFunc_mul h₁ h₂ hcomm]; exact hv.2 O₁ O₂ h₁ h₂ hcomm (fun a b ↦ a * b)

/-- Real homogeneity of a non-contextual value map on symmetric operators. -/
theorem IsNonContextualValueMap.map_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {v : (H →ₗ[ℂ] H) → ℝ} (hv : IsNonContextualValueMap v) (r : ℝ) {O : H →ₗ[ℂ] H}
    (hO : O.IsSymmetric) : v ((r : ℂ) • O) = r * v O := by
  have heq : (r : ℂ) • O = commutingSymmetricFunc O O hO hO (Commute.refl O) (fun a _ ↦ r * a) := by
    rw [eq_commutingSymmetricFunc_iff]; intro μ₁ _ x hx
    obtain ⟨hx₁, _⟩ := (mem_jointEigenspace_iff O O μ₁ _ x).mp hx
    rw [LinearMap.smul_apply, hx₁, smul_smul, Complex.ofReal_mul]
  rw [heq]; exact hv.2 O O hO hO (Commute.refl O) (fun a _ ↦ r * a)

/-- The orthogonal projection onto the span $\mathbb{C} u$ of a vector $u \in H$. -/
def rankOneProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) : H →ₗ[ℂ] H :=
  (Submodule.span ℂ {u}).starProjection.toLinearMap

/-- Definitional expansion of `rankOneProj u`. -/
lemma rankOneProj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) :
    rankOneProj u = (Submodule.span ℂ {u}).starProjection.toLinearMap := by rfl

/-- Every rank-one orthogonal projection `rankOneProj u` is symmetric. -/
theorem isSymmetric_rankOneProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) : (rankOneProj u).IsSymmetric := by
  rw [rankOneProj_def]; exact (Submodule.span ℂ {u}).starProjection_isSymmetric

/-- Applying `rankOneProj u` to $u$ fixes $u$. -/
@[simp, grind =]
theorem rankOneProj_apply_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) : rankOneProj u u = u := by
  rw [rankOneProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self u)

/-- Applying `rankOneProj u` to a vector $x$ orthogonal to $u$ yields $0$. -/
theorem rankOneProj_apply_of_inner_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u x : H} (h : ⟪u, x⟫_ℂ = 0) : rankOneProj u x = 0 := by
  rw [rankOneProj_def]; exact (Submodule.span ℂ {u}).starProjection_apply_eq_zero_iff.mpr
    ((Submodule.mem_orthogonal_singleton_iff_inner_right).mpr h)

private lemma rankOneProj_apply_of_norm_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : H} (hu : ‖u‖ = 1) (x : H) : rankOneProj u x = ⟪u, x⟫_ℂ • u := by
  rw [rankOneProj_def]; refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.smul_mem (Submodule.span ℂ {u}) _ (Submodule.mem_span_singleton_self u)) ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hu]; simp

/-- Orthogonal vectors $u, w \in H$ induce commuting rank-one projections. -/
theorem commute_rankOneProj_of_inner_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u w : H} (h : ⟪u, w⟫_ℂ = 0) : Commute (rankOneProj u) (rankOneProj w) := by
  have horth : Submodule.span ℂ {u} ⟂ Submodule.span ℂ {w} := by
    intro x hx y hy; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_left, inner_smul_right, inner_eq_zero_symm.mpr h, mul_zero, mul_zero]
  rw [commute_iff_eq]; ext x
  change ((Submodule.span ℂ {u}).starProjection ∘L (Submodule.span ℂ {w}).starProjection) x =
    ((Submodule.span ℂ {w}).starProjection ∘L (Submodule.span ℂ {u}).starProjection) x
  rw [horth.starProjection_comp_starProjection, horth.symm.starProjection_comp_starProjection]

/-- The rank-one orthogonal projections onto any finite orthonormal basis sum to `LinearMap.id`. -/
theorem sum_rankOneProj_orthonormalBasis {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) :
    ∑ i : ι, rankOneProj (b i) = (LinearMap.id : H →ₗ[ℂ] H) := by
  refine LinearMap.ext fun x ↦ ?_; rw [LinearMap.sum_apply, LinearMap.id_apply]
  have hterm : ∀ i : ι, rankOneProj (b i) x = ⟪b i, x⟫_ℂ • b i := fun i ↦
    rankOneProj_apply_of_norm_eq_one (b.orthonormal.1 i) x
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; exact b.sum_repr' (𝕜 := ℂ) x

/-- For $\|u\| = 1$ and a non-contextual value map $v$, $v(\mathrm{rankOneProj}\,u) \in \{0, 1\}$.
-/
theorem IsNonContextualValueMap.rankOneProj_eq_zero_or_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {v : (H →ₗ[ℂ] H) → ℝ} (hv : IsNonContextualValueMap v) {u : H} (hu : ‖u‖ = 1) :
    v (rankOneProj u) = 0 ∨ v (rankOneProj u) = 1 := by
  obtain ⟨x, hx, hx0⟩ := (hv.1 (rankOneProj u) (isSymmetric_rankOneProj u)).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, rankOneProj_apply_of_norm_eq_one hu x] at hx
  by_cases hux : ⟪u, x⟫_ℂ = 0
  · rw [hux, zero_smul] at hx
    exact Or.inl (Complex.ofReal_injective ((smul_eq_zero.mp hx.symm).resolve_right hx0))
  · have hinner := congrArg (inner ℂ u) hx
    rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at hinner
    exact Or.inr (Complex.ofReal_injective
      (mul_left_cancel₀ hux (by simpa [mul_comm] using hinner :
        ⟪u, x⟫_ℂ * 1 = ⟪u, x⟫_ℂ * (v (rankOneProj u) : ℂ))).symm)

private lemma isSymmetric_sum_rankOneProj {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (f : ι → H) : (∑ i ∈ s, rankOneProj (f i)).IsSymmetric :=
  LinearMap.isSymmetric_sum s fun i _ ↦ isSymmetric_rankOneProj (f i)

/-- For any finite orthonormal basis $\{b_i\}_{i \in \iota}$ and non-contextual value map $v$,
$\sum_{i \in \iota} v(\mathrm{rankOneProj}(b_i)) = 1$. -/
theorem IsNonContextualValueMap.sum_rankOneProj_eq_one {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [Fintype ι] {v : (H →ₗ[ℂ] H) → ℝ} (hv : IsNonContextualValueMap v)
    (b : OrthonormalBasis ι ℂ H) : ∑ i : ι, v (rankOneProj (b i)) = 1 := by classical
  have hsum : ∀ s : Finset ι,
      v (∑ i ∈ s, rankOneProj (b i)) = ∑ i ∈ s, v (rankOneProj (b i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [hv.map_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      exact hv.map_add_of_commute (isSymmetric_rankOneProj (b a))
        (isSymmetric_sum_rankOneProj s b) (Commute.sum_right _ _ _ fun i hi ↦
          commute_rankOneProj_of_inner_eq_zero (b.orthonormal.2 (fun hai ↦ ha (hai ▸ hi))))
  rw [← hsum Finset.univ, sum_rankOneProj_orthonormalBasis b, hv.map_id]

/-- For orthogonal unit vectors $u, w \in H$ and a non-contextual value map $v$,
$v(\mathrm{rankOneProj}\,u) + v(\mathrm{rankOneProj}\,w) \le 1$. -/
theorem IsNonContextualValueMap.rankOneProj_add_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {v : (H →ₗ[ℂ] H) → ℝ} (hv : IsNonContextualValueMap v) {u w : H}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℂ = 0) :
    v (rankOneProj u) + v (rankOneProj w) ≤ 1 := by classical
  have huw_ne : u ≠ w := by
    rintro rfl; rw [inner_self_eq_norm_sq_to_K, hu] at huw; norm_num at huw
  have hon : Orthonormal ℂ ((↑) : ({u, w} : Set H) → H) := by
    rw [orthonormal_iff_ite]; rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [hu, hw, huw, huw_ne, huw_ne.symm, inner_eq_zero_symm.mpr huw]
  obtain ⟨U, b, hSU, hb⟩ := hon.exists_orthonormalBasis_extension
  let u' : U := ⟨u, hSU (by simp)⟩; let w' : U := ⟨w, hSU (by simp)⟩
  have huw' : u' ≠ w' := fun h ↦ huw_ne (congrArg Subtype.val h)
  have hnonneg : ∀ x : U, 0 ≤ v (rankOneProj (b x)) := fun x ↦ by
    rcases hv.rankOneProj_eq_zero_or_one (b.orthonormal.1 x) with h0 | h1 <;> linarith
  have hle := Finset.add_le_sum (fun x _ ↦ hnonneg x) (Finset.mem_univ u') (Finset.mem_univ w') huw'
  rw [hv.sum_rankOneProj_eq_one b] at hle; simpa [hb, u', w'] using hle

end NonContextualValueMaps

section KochenSpeckerTheorem

/-- The Conway–Kochen $31$-vector configuration in $\mathbb{Z}^3$. -/
def conwayKochenVectors : Fin 31 → (Fin 3 → ℤ) :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1],
    ![0, 1, 1], ![0, 1, -1], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1],
    ![2, 1, 1], ![1, -2, 1], ![1, 1, 2], ![1, -1, -2], ![2, -1, -1], ![2, -1, 1],
    ![1, 2, -1], ![2, 1, -1], ![2, -1, 0], ![1, 0, -2], ![1, 2, 0], ![2, 1, 0],
    ![2, 0, -1], ![2, 0, 1], ![0, 1, 2], ![1, -2, 0], ![1, 0, 2], ![0, 2, -1]]

/-- **Conway–Kochen $31$-vector uncolorability**: no $\{0, 1\}$-valued coloring of
`conwayKochenVectors` has orthogonal pair sums $\le 1$ and orthogonal triad sums $1$. -/
theorem conwayKochen_uncolorable (c : Fin 31 → ℝ) (hc : ∀ i, c i = 0 ∨ c i = 1)
    (hpair : ∀ i j, (∑ k : Fin 3, conwayKochenVectors i k * conwayKochenVectors j k = 0) →
      i ≠ j → c i + c j ≤ 1)
    (htriad : ∀ i j k, (∑ m, conwayKochenVectors i m * conwayKochenVectors j m = 0) →
      (∑ m, conwayKochenVectors i m * conwayKochenVectors k m = 0) →
      (∑ m, conwayKochenVectors j m * conwayKochenVectors k m = 0) → c i + c j + c k = 1) :
    False := by
  have z (i j : Fin 31) (hi : c i = 1)
      (h1 : ∑ k : Fin 3, conwayKochenVectors i k * conwayKochenVectors j k = 0 := by decide)
      (h2 : i ≠ j := by decide) : c j = 0 := by
    rcases hc j with hj | hj <;> [exact hj; linarith [hpair i j h1 h2]]
  have o (i j k : Fin 31) (hi : c i = 0) (hj : c j = 0)
      (h12 : ∑ m, conwayKochenVectors i m * conwayKochenVectors j m = 0 := by decide)
      (h13 : ∑ m, conwayKochenVectors i m * conwayKochenVectors k m = 0 := by decide)
      (h23 : ∑ m, conwayKochenVectors j m * conwayKochenVectors k m = 0 := by decide) :
      c k = 1 := by linarith [htriad i j k h12 h13 h23]
  have bp (i j : Fin 31) (hi : c i = 1) (hj : c j = 1)
      (h1 : ∑ k : Fin 3, conwayKochenVectors i k * conwayKochenVectors j k = 0 := by decide)
      (h2 : i ≠ j := by decide) : False := by linarith [hpair i j h1 h2]
  have bt (i j k : Fin 31) (hi : c i = 0) (hj : c j = 0) (hk : c k = 0)
      (h12 : ∑ m, conwayKochenVectors i m * conwayKochenVectors j m = 0 := by decide)
      (h13 : ∑ m, conwayKochenVectors i m * conwayKochenVectors k m = 0 := by decide)
      (h23 : ∑ m, conwayKochenVectors j m * conwayKochenVectors k m = 0 := by decide) :
      False := by linarith [htriad i j k h12 h13 h23]
  by_cases h0 : c 0 = 1
  · have h1 := z 0 1 h0; have h2 := z 0 2 h0; have h7 := z 0 7 h0; have h8 := z 0 8 h0
    by_cases h3 : c 3 = 1
    · have h4 := z 3 4 h3; have h11 := z 3 11 h3; have h12 := z 3 12 h3
      have h5 := z 10 5 (o 4 15 10 h4 (z 25 15 (o 1 29 25 h1 (z 20 29 (o 7 11 20 h7 h11)))))
      exact bt 5 12 19 h5 h12
        (z 21 19 (o 2 23 21 h2 (z 17 23 (o 8 9 17 h8 (z 6 9 (o 1 5 6 h1 h5))))))
    · have h3' : c 3 = 0 := (hc 3).resolve_right h3
      have h4 := o 2 3 4 h2 h3'; have h9 := z 4 9 h4
      have h6 := z 11 6
        (o 3 16 11 h3' (z 26 16 (o 1 22 26 h1 (z 18 22 (o 7 10 18 h7 (z 4 10 h4))))))
      exact bt 6 9 14 h6 h9
        (z 24 14 (o 2 28 24 h2 (z 13 28 (o 8 12 13 h8 (z 5 12 (o 1 6 5 h1 h6))))))
  · have h0' : c 0 = 0 := (hc 0).resolve_right h0
    by_cases h1 : c 1 = 1
    · have h2 := z 1 2 h1; have h5 := z 1 5 h1; have h6 := z 1 6 h1
      by_cases h7 : c 7 = 1
      · have h8 := z 7 8 h7; have h10 := z 7 10 h7; have h11 := z 7 11 h7
        by_cases h9 : c 9 = 1
        · have h4 := z 9 4 h9
          exact bt 0 27 30 h0' (z 19 27 (o 5 12 19 h5 (z 3 12 (o 2 4 3 h2 h4))))
            (z 15 30 (o 4 10 15 h4 h10))
        · have h14 := o 6 9 14 h6 ((hc 9).resolve_right h9)
          have h13 := z 28 13 (o 2 24 28 h2 (z 14 24 h14))
          exact bp 16 30 (o 3 11 16 (z 12 3 (o 8 13 12 h8 h13)) h11)
            (o 0 27 30 h0' (z 14 27 h14))
      · have h7' : c 7 = 0 := (hc 7).resolve_right h7
        have h8 := o 0 7 8 h0' h7'; have h9 := z 8 9 h8; have h12 := z 8 12 h8
        have h3 := z 11 3 (o 7 20 11 h7' (z 28 20 (o 2 24 28 h2 (z 14 24 (o 6 9 14 h6 h9)))))
        exact bt 5 12 19 h5 h12
          (z 21 19 (o 2 23 21 h2 (z 18 23 (o 7 10 18 h7' (z 4 10 (o 2 3 4 h2 h3))))))
    · have h1' : c 1 = 0 := (hc 1).resolve_right h1
      have h2 := o 0 1 2 h0' h1'; have h3 := z 2 3 h2; have h4 := z 2 4 h2
      by_cases h7 : c 7 = 1
      · have h8 := z 7 8 h7; have h10 := z 7 10 h7; have h11 := z 7 11 h7
        have h13 := z 22 13 (o 1 26 22 h1' (z 16 26 (o 3 11 16 h3 h11)))
        exact bp 17 29
          (o 8 9 17 h8 (z 6 9 (o 1 5 6 h1' (z 12 5 (o 8 13 12 h8 h13)))))
          (o 1 25 29 h1' (z 15 25 (o 4 10 15 h4 h10)))
      · have h7' : c 7 = 0 := (hc 7).resolve_right h7
        have h8 := o 0 7 8 h0' h7'; have h9 := z 8 9 h8; have h12 := z 8 12 h8
        by_cases h5 : c 5 = 1
        · have h15 := o 4 10 15 h4 (z 5 10 h5)
          have h6 := z 11 6 (o 7 20 11 h7' (z 29 20 (o 1 25 29 h1' (z 15 25 h15))))
          exact bt 6 9 14 h6 h9 (z 27 14 (o 0 30 27 h0' (z 15 30 h15)))
        · have h5' : c 5 = 0 := (hc 5).resolve_right h5
          have h11 := z 6 11 (o 1 5 6 h1' h5')
          exact bp 16 30 (o 3 11 16 h3 h11)
            (o 0 27 30 h0' (z 19 27 (o 5 12 19 h5' h12)))

private lemma exists_index_eq_one_of_sum_eq_one {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hsum : ∑ i : ι, f i = 1) : ∃ i₀ : ι, f i₀ = 1 := by
  by_contra! h; have hzero : ∀ i, f i = 0 := fun i ↦ (hf i).resolve_right (h i)
  simp [hzero] at hsum

private def embedOrthonormalTriple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : Fin 3 → H) (he : Orthonormal ℂ e) : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] H where
  toLinearMap :=
    { toFun := fun x ↦ ∑ k : Fin 3, x k • e k
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply] }
  norm_map' := fun x ↦ by
    change ‖∑ k : Fin 3, x.ofLp k • e k‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    have hinner : ⟪∑ j : Fin 3, x.ofLp j • e j, ∑ k : Fin 3, x.ofLp k • e k⟫_ℂ =
        ((∑ k : Fin 3, ‖x.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
    exact Complex.ofReal_injective
      ((by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl :
        ⟪∑ j : Fin 3, x.ofLp j • e j, ∑ k : Fin 3, x.ofLp k • e k⟫_ℂ =
          ((‖∑ k : Fin 3, x.ofLp k • e k‖ ^ 2 : ℝ) : ℂ)).symm.trans hinner)

private lemma sum_three_rankOneProj_isometry_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] H) (w : Fin 3 → EuclideanSpace ℂ (Fin 3))
    (hw : Orthonormal ℂ w) :
    rankOneProj (ι (w 0)) + rankOneProj (ι (w 1)) + rankOneProj (ι (w 2)) =
      (LinearMap.range ι.toLinearMap).starProjection.toLinearMap := by
  have hw_span : ⊤ ≤ Submodule.span ℂ (Set.range w) := top_le_iff.mpr
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hw.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]))
  let bw : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) := OrthonormalBasis.mk hw hw_span
  let E := LinearMap.range ι.toLinearMap; have hmem : ∀ k : Fin 3, ι (w k) ∈ E := fun k ↦ ⟨w k, rfl⟩
  have hnorm : ∀ k : Fin 3, ‖ι (w k)‖ = 1 := fun k ↦ by rw [ι.norm_map, hw.1 k]
  ext y
  have hE : ∀ z ∈ E,
      (rankOneProj (ι (w 0)) + rankOneProj (ι (w 1)) + rankOneProj (ι (w 2))) z = z := by
    rintro _ ⟨x, rfl⟩
    have hx : x = ∑ k : Fin 3, ⟪w k, x⟫_ℂ • w k := by simpa [bw] using (bw.sum_repr' x).symm
    have hιx : ι x = ∑ k : Fin 3, ⟪ι (w k), ι x⟫_ℂ • ι (w k) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, ι.inner_map_map]
    change (rankOneProj (ι (w 0)) + rankOneProj (ι (w 1)) + rankOneProj (ι (w 2))) (ι x) = ι x
    simp only [LinearMap.add_apply, rankOneProj_apply_of_norm_eq_one (hnorm _)]
    rw [← Fin.sum_univ_three (fun k : Fin 3 ↦ ⟪ι (w k), ι x⟫_ℂ • ι (w k)), ← hιx]
  have hE_orth : ∀ z ∈ Eᗮ,
      (rankOneProj (ι (w 0)) + rankOneProj (ι (w 1)) + rankOneProj (ι (w 2))) z = 0 := fun z hz ↦ by
    have hz0 : ∀ k : Fin 3, rankOneProj (ι (w k)) z = 0 := fun k ↦
      rankOneProj_apply_of_inner_eq_zero
        (inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' E z).mp hz _ (hmem k)))
    simp only [LinearMap.add_apply, hz0 0, hz0 1, hz0 2, add_zero]
  conv_lhs => rw [← add_sub_cancel (E.starProjection y) y]
  rw [map_add, hE _ (E.starProjection_apply_mem y),
    hE_orth _ (E.sub_starProjection_mem_orthogonal y), add_zero]; rfl

private lemma sum_three_rankOneProj_isometry_value_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {v : (H →ₗ[ℂ] H) → ℝ} (hv : IsNonContextualValueMap v)
    (ι : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] H) (w : Fin 3 → EuclideanSpace ℂ (Fin 3))
    (hw : Orthonormal ℂ w)
    (hE_val : v (LinearMap.range ι.toLinearMap).starProjection.toLinearMap = 1) :
    v (rankOneProj (ι (w 0))) + v (rankOneProj (ι (w 1))) + v (rankOneProj (ι (w 2))) = 1 := by
  have h01 := commute_rankOneProj_of_inner_eq_zero
    (by rw [ι.inner_map_map, hw.2 (by decide : (0 : Fin 3) ≠ 1)])
  have h02 := commute_rankOneProj_of_inner_eq_zero
    (by rw [ι.inner_map_map, hw.2 (by decide : (0 : Fin 3) ≠ 2)])
  have h12 := commute_rankOneProj_of_inner_eq_zero
    (by rw [ι.inner_map_map, hw.2 (by decide : (1 : Fin 3) ≠ 2)])
  have hsym01 := (isSymmetric_rankOneProj (ι (w 0))).add (isSymmetric_rankOneProj (ι (w 1)))
  rw [← hv.map_add_of_commute (isSymmetric_rankOneProj (ι (w 0)))
      (isSymmetric_rankOneProj (ι (w 1))) h01,
    ← hv.map_add_of_commute hsym01 (isSymmetric_rankOneProj (ι (w 2))) (h02.add_left h12),
    sum_three_rankOneProj_isometry_eq ι w hw, hE_val]

private def ckUnitVec (i : Fin 31) : EuclideanSpace ℂ (Fin 3) :=
  let raw : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 (fun k : Fin 3 ↦ (conwayKochenVectors i k : ℂ))
  (‖raw‖⁻¹ : ℂ) • raw

private lemma ckRawVec_ne_zero (i : Fin 31) :
    (WithLp.toLp 2 (fun k : Fin 3 ↦ (conwayKochenVectors i k : ℂ)) :
      EuclideanSpace ℂ (Fin 3)) ≠ 0 := by
  intro h0
  have hsq : ∑ k : Fin 3, (conwayKochenVectors i k) ^ 2 = 0 := by
    have hcoord : ∀ k : Fin 3, conwayKochenVectors i k = 0 := fun k ↦ by
      have hk := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v.ofLp k) h0
      simp only [PiLp.zero_apply, Int.cast_eq_zero] at hk; exact hk
    simp [hcoord]
  linarith [(by decide : ∀ j : Fin 31, 0 < ∑ k : Fin 3, (conwayKochenVectors j k) ^ 2) i]

private lemma norm_ckUnitVec (i : Fin 31) : ‖ckUnitVec i‖ = 1 := by
  dsimp [ckUnitVec]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ckRawVec_ne_zero i))]

private lemma inner_ckUnitVec_eq_zero {i j : Fin 31}
    (h : ∑ k : Fin 3, conwayKochenVectors i k * conwayKochenVectors j k = 0) :
    ⟪ckUnitVec i, ckUnitVec j⟫_ℂ = 0 := by
  dsimp [ckUnitVec]; rw [inner_smul_left, inner_smul_right]
  have hraw : ⟪(WithLp.toLp 2 (fun k : Fin 3 ↦ (conwayKochenVectors i k : ℂ)) :
      EuclideanSpace ℂ (Fin 3)),
      WithLp.toLp 2 (fun k : Fin 3 ↦ (conwayKochenVectors j k : ℂ))⟫_ℂ = 0 := by
    simp only [PiLp.inner_apply]
    have hint : ((∑ k : Fin 3, conwayKochenVectors i k * conwayKochenVectors j k : ℤ) : ℂ) = 0 :=
      by exact_mod_cast h
    simpa [mul_comm] using hint
  rw [hraw, mul_zero, mul_zero]

/-- **Bell–Kochen–Specker theorem**: on any finite-dimensional complex inner product space $H$ with
$3 \le \dim_{\mathbb{C}} H$, there exists no non-contextual value map
$v : (H \to_{\mathbb{C}} H) \to \mathbb{R}$. -/
theorem not_exists_isNonContextualValueMap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H) :
    ¬ ∃ v : (H →ₗ[ℂ] H) → ℝ, IsNonContextualValueMap v := by
  rintro ⟨v, hv⟩
  set n := Module.finrank ℂ H; let b := stdOrthonormalBasis ℂ H
  obtain ⟨m₀, hm₀⟩ := exists_index_eq_one_of_sum_eq_one
    (fun m : Fin n ↦ v (rankOneProj (b m)))
    (fun m ↦ hv.rankOneProj_eq_zero_or_one (b.orthonormal.1 m)) (hv.sum_rankOneProj_eq_one b)
  have hm_zero : ∀ m : Fin n, m ≠ m₀ → v (rankOneProj (b m)) = 0 := fun m hm ↦ by
    have hnonneg : ∀ k : Fin n, 0 ≤ v (rankOneProj (b k)) := fun k ↦ by
      rcases hv.rankOneProj_eq_zero_or_one (b.orthonormal.1 k) with h0 | h1 <;> linarith
    have hle := Finset.add_le_sum (fun k _ ↦ hnonneg k)
      (Finset.mem_univ m₀) (Finset.mem_univ m) hm.symm
    rw [hv.sum_rankOneProj_eq_one b, hm₀] at hle; exact le_antisymm (by linarith) (hnonneg m)
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ m₀
  let idx : Fin 3 → Fin n := fun k ↦ σ ⟨k.val, by omega⟩
  have hidx_inj : Function.Injective idx := fun j k hjk ↦ Fin.ext (Fin.mk.inj (σ.injective hjk))
  let e : Fin 3 → H := fun k ↦ b (idx k)
  have he_on : Orthonormal ℂ e := b.orthonormal.comp idx hidx_inj
  let ι : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] H := embedOrthonormalTriple e he_on
  have hE₃_val : v (LinearMap.range ι.toLinearMap).starProjection.toLinearMap = 1 := by
    have hidx0 : idx 0 = m₀ := by simp [idx, σ]
    have hidx1 : idx 1 ≠ m₀ := fun h ↦ by
      have h' := Fin.mk.inj (σ.injective
        (h.trans (Equiv.swap_apply_left (⟨0, by omega⟩ : Fin n) m₀).symm)); omega
    have hidx2 : idx 2 ≠ m₀ := fun h ↦ by
      have h' := Fin.mk.inj (σ.injective
        (h.trans (Equiv.swap_apply_left (⟨0, by omega⟩ : Fin n) m₀).symm)); omega
    have h01 := commute_rankOneProj_of_inner_eq_zero (he_on.2 (by decide : (0 : Fin 3) ≠ 1))
    have h02 := commute_rankOneProj_of_inner_eq_zero (he_on.2 (by decide : (0 : Fin 3) ≠ 2))
    have h12 := commute_rankOneProj_of_inner_eq_zero (he_on.2 (by decide : (1 : Fin 3) ≠ 2))
    have hsym01 := (isSymmetric_rankOneProj (e 0)).add (isSymmetric_rankOneProj (e 1))
    have hstd := sum_three_rankOneProj_isometry_eq ι
      (EuclideanSpace.basisFun (Fin 3) ℂ) (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal
    have he_eq : ∀ k : Fin 3, ι (EuclideanSpace.basisFun (Fin 3) ℂ k) = e k :=
      fun k ↦ by simp [ι, embedOrthonormalTriple]
    rw [he_eq 0, he_eq 1, he_eq 2] at hstd
    rw [← hstd, hv.map_add_of_commute hsym01 (isSymmetric_rankOneProj (e 2)) (h02.add_left h12),
      hv.map_add_of_commute (isSymmetric_rankOneProj (e 0)) (isSymmetric_rankOneProj (e 1)) h01]
    simp [e, hidx0, hm₀, hm_zero _ hidx1, hm_zero _ hidx2]
  let c : Fin 31 → ℝ := fun i ↦ v (rankOneProj (ι (ckUnitVec i)))
  refine conwayKochen_uncolorable c
    (fun i ↦ hv.rankOneProj_eq_zero_or_one (by rw [ι.norm_map, norm_ckUnitVec]))
    (fun i j hij _ ↦ hv.rankOneProj_add_le_one (by rw [ι.norm_map, norm_ckUnitVec])
      (by rw [ι.norm_map, norm_ckUnitVec]) (by rw [ι.inner_map_map, inner_ckUnitVec_eq_zero hij]))
    (fun i j k hij hik hjk ↦ ?_)
  let w : Fin 3 → EuclideanSpace ℂ (Fin 3) := ![ckUnitVec i, ckUnitVec j, ckUnitVec k]
  have hw_on : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro a b'; fin_cases a <;> fin_cases b' <;>
      simp [w, norm_ckUnitVec, inner_ckUnitVec_eq_zero hij, inner_ckUnitVec_eq_zero hik,
        inner_ckUnitVec_eq_zero hjk, inner_eq_zero_symm.mpr (inner_ckUnitVec_eq_zero hij),
        inner_eq_zero_symm.mpr (inner_ckUnitVec_eq_zero hik),
        inner_eq_zero_symm.mpr (inner_ckUnitVec_eq_zero hjk)]
  simpa [c, w] using sum_three_rankOneProj_isometry_value_eq_one hv ι w hw_on hE₃_val

end KochenSpeckerTheorem

section DimensionTwoSharpness

private abbrev QubitH := EuclideanSpace ℂ (Fin 2)

private def blochKey (L : Submodule ℂ QubitH) : ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  let δ₀ : QubitH := EuclideanSpace.single 0 1; let δ₁ : QubitH := EuclideanSpace.single 1 1
  ((⟪δ₀, L.starProjection δ₀⟫_ℂ).re, (⟪δ₁, L.starProjection δ₁⟫_ℂ).re,
    (⟪δ₀, L.starProjection δ₁⟫_ℂ).re, (⟪δ₀, L.starProjection δ₁⟫_ℂ).im)

private lemma blochKey_injective : Function.Injective blochKey := by
  intro L₁ L₂ h
  let δ₀ : QubitH := EuclideanSpace.single 0 1; let δ₁ : QubitH := EuclideanSpace.single 1 1
  have him_self : ∀ (L : Submodule ℂ QubitH) (x : QubitH), (⟪x, L.starProjection x⟫_ℂ).im = 0 :=
    fun L x ↦ Complex.conj_eq_iff_im.mp (by
      rw [inner_conj_symm]; exact L.starProjection_isSymmetric x x)
  have h00 : ⟪δ₀, L₁.starProjection δ₀⟫_ℂ = ⟪δ₀, L₂.starProjection δ₀⟫_ℂ :=
    Complex.ext (congrArg Prod.fst h) ((him_self L₁ δ₀).trans (him_self L₂ δ₀).symm)
  have h11 : ⟪δ₁, L₁.starProjection δ₁⟫_ℂ = ⟪δ₁, L₂.starProjection δ₁⟫_ℂ :=
    Complex.ext (congrArg (fun t ↦ t.2.1) h) ((him_self L₁ δ₁).trans (him_self L₂ δ₁).symm)
  have h01 : ⟪δ₀, L₁.starProjection δ₁⟫_ℂ = ⟪δ₀, L₂.starProjection δ₁⟫_ℂ :=
    Complex.ext (congrArg (fun t ↦ t.2.2.1) h) (congrArg (fun t ↦ t.2.2.2) h)
  have h10 : ⟪δ₁, L₁.starProjection δ₀⟫_ℂ = ⟪δ₁, L₂.starProjection δ₀⟫_ℂ := by
    have hs₁ : ⟪L₁.starProjection δ₀, δ₁⟫_ℂ = ⟪δ₀, L₁.starProjection δ₁⟫_ℂ :=
      L₁.starProjection_isSymmetric δ₀ δ₁
    have hs₂ : ⟪L₂.starProjection δ₀, δ₁⟫_ℂ = ⟪δ₀, L₂.starProjection δ₁⟫_ℂ :=
      L₂.starProjection_isSymmetric δ₀ δ₁
    rw [← inner_conj_symm δ₁ (L₁.starProjection δ₀), hs₁,
      ← inner_conj_symm δ₁ (L₂.starProjection δ₀), hs₂, h01]
  have hij : ∀ i j : Fin 2,
      ⟪EuclideanSpace.single i (1 : ℂ), L₁.starProjection (EuclideanSpace.single j 1)⟫_ℂ =
      ⟪EuclideanSpace.single i (1 : ℂ), L₂.starProjection (EuclideanSpace.single j 1)⟫_ℂ :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> assumption
  have hproj : L₁.starProjection = L₂.starProjection := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    have hy : y = ∑ i : Fin 2, y.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr y).symm
    have hx : x = ∑ j : Fin 2, x.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr x).symm
    conv_lhs => rw [hy, hx]
    conv_rhs => rw [hy, hx]
    simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right, hij]
  ext x
  rw [← Submodule.starProjection_eq_self_iff (K := L₁),
    ← Submodule.starProjection_eq_self_iff (K := L₂), hproj]

/-- Explicit Bloch-lexicographic non-contextual value map on `EuclideanSpace ℂ (Fin 2)`. -/
def bellSpinHalfValueMap : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) → ℝ :=
  fun O ↦ by
    classical
    exact if hO : O.IsSymmetric then
      let μ₀ := hO.eigenvalues (by simp : Module.finrank ℂ QubitH = 2) 0
      let μ₁ := hO.eigenvalues (by simp : Module.finrank ℂ QubitH = 2) 1
      if blochKey (Module.End.eigenspace O (μ₀ : ℂ)) <
          blochKey (Module.End.eigenspace O (μ₁ : ℂ)) then μ₀ else μ₁
    else 0

private lemma inner_self_eq_one_of_norm {u : QubitH} (hu : ‖u‖ = 1) : ⟪u, u⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hu]; simp

private lemma eq_smul_of_orthonormalBasis {A : QubitH →ₗ[ℂ] QubitH}
    (e : OrthonormalBasis (Fin 2) ℂ QubitH) (c : ℝ)
    (h0 : A (e 0) = (c : ℂ) • e 0) (h1 : A (e 1) = (c : ℂ) • e 1) (x : QubitH) :
    A x = (c : ℂ) • x := by
  have hx : x = ⟪e 0, x⟫_ℂ • e 0 + ⟪e 1, x⟫_ℂ • e 1 :=
    by simpa [Fin.sum_univ_two] using (e.sum_repr' x).symm
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, h0, h1,
    smul_comm (⟪e 0, x⟫_ℂ), smul_comm (⟪e 1, x⟫_ℂ), ← smul_add, ← hx]

private lemma eigenspace_eq_span_of_ne {A : QubitH →ₗ[ℂ] QubitH}
    (e : OrthonormalBasis (Fin 2) ℂ QubitH) (i j : Fin 2) (hij : i ≠ j) {αᵢ αⱼ : ℝ}
    (hne : αᵢ ≠ αⱼ) (hei : A (e i) = (αᵢ : ℂ) • e i) (hej : A (e j) = (αⱼ : ℂ) • e j) :
    Module.End.eigenspace A (αᵢ : ℂ) = Submodule.span ℂ {e i} := by
  ext x; rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  have hx : x = ⟪e i, x⟫_ℂ • e i + ⟪e j, x⟫_ℂ • e j := by
    have hsum : ∑ k : Fin 2, ⟪e k, x⟫_ℂ • e k = ⟪e i, x⟫_ℂ • e i + ⟪e j, x⟫_ℂ • e j := by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, add_comm]
    exact (e.sum_repr' x).symm.trans hsum
  have hejj := inner_self_eq_one_of_norm (e.orthonormal.1 j)
  constructor
  · intro hAx; have hcoeff := congrArg (inner ℂ (e j)) hAx
    have hAx_eq : A x = (⟪e i, x⟫_ℂ * (αᵢ : ℂ)) • e i + (⟪e j, x⟫_ℂ * (αⱼ : ℂ)) • e j := by
      conv_lhs => rw [hx]
      rw [map_add, map_smul, map_smul, hei, hej, smul_smul, smul_smul]
    rw [hAx_eq, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, e.orthonormal.2 hij.symm, hejj] at hcoeff
    have hj0 : ⟪e j, x⟫_ℂ = 0 := by
      have hsub : ⟪e j, x⟫_ℂ * ((αⱼ : ℂ) - (αᵢ : ℂ)) = 0 := by linear_combination hcoeff
      exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
    refine ⟨⟪e i, x⟫_ℂ, ?_⟩; conv_rhs => rw [hx, hj0, zero_smul, add_zero]
  · rintro ⟨c, rfl⟩; rw [map_smul, hei, smul_comm]

private lemma bellSpinHalfValueMap_eq_of_orthonormalBasis {A : QubitH →ₗ[ℂ] QubitH}
    (hA : A.IsSymmetric) (e : OrthonormalBasis (Fin 2) ℂ QubitH) (α : Fin 2 → ℝ)
    (he₀ : A (e 0) = (α 0 : ℂ) • e 0) (he₁ : A (e 1) = (α 1 : ℂ) • e 1) :
    bellSpinHalfValueMap A =
      if blochKey (Submodule.span ℂ {e 0}) < blochKey (Submodule.span ℂ {e 1}) then
        α 0 else α 1 := by
  classical
  have hr : Module.finrank ℂ QubitH = 2 := by simp
  set b := hA.eigenvectorBasis hr; set μ := hA.eigenvalues hr
  have hdef : bellSpinHalfValueMap A = if blochKey (Module.End.eigenspace A (μ 0 : ℂ)) <
      blochKey (Module.End.eigenspace A (μ 1 : ℂ)) then μ 0 else μ 1 :=
    by simp only [bellSpinHalfValueMap, hA, ↓reduceDIte, μ]
  rw [hdef]
  by_cases hα : α 0 = α 1
  · have hA_scalar := eq_smul_of_orthonormalBasis e (α 0) he₀ (hα ▸ he₁)
    have hμ0 : μ 0 = α 0 := Complex.ofReal_injective (smul_left_injective ℂ
      (b.orthonormal.ne_zero 0) ((hA.apply_eigenvectorBasis _ 0).symm.trans (hA_scalar (b 0))))
    have hμ1 : μ 1 = α 0 := Complex.ofReal_injective (smul_left_injective ℂ
      (b.orthonormal.ne_zero 1) ((hA.apply_eigenvectorBasis _ 1).symm.trans (hA_scalar (b 1))))
    simp [hμ0, hμ1, ← hα]
  · have hE0 := eigenspace_eq_span_of_ne e 0 1 (by decide) hα he₀ he₁
    have hE1 := eigenspace_eq_span_of_ne e 1 0 (by decide) (Ne.symm hα) he₁ he₀
    have he00 := inner_self_eq_one_of_norm (e.orthonormal.1 0)
    have he11 := inner_self_eq_one_of_norm (e.orthonormal.1 1)
    have hmem : ∀ i : Fin 2, μ i = α 0 ∨ μ i = α 1 := fun i ↦ by
      have hbi : A (b i) = (μ i : ℂ) • b i := hA.apply_eigenvectorBasis _ i
      have hx : b i = ⟪e 0, b i⟫_ℂ • e 0 + ⟪e 1, b i⟫_ℂ • e 1 :=
        by simpa [Fin.sum_univ_two] using (e.sum_repr' (b i)).symm
      have hbi_exp : A (b i) =
          (⟪e 0, b i⟫_ℂ * (α 0 : ℂ)) • e 0 + (⟪e 1, b i⟫_ℂ * (α 1 : ℂ)) • e 1 := by
        conv_lhs => rw [hx]
        rw [map_add, map_smul, map_smul, he₀, he₁, smul_smul, smul_smul]
      have hne0 : ⟪e 0, b i⟫_ℂ ≠ 0 ∨ ⟪e 1, b i⟫_ℂ ≠ 0 := by
        by_contra! hzero; rw [hzero.1, hzero.2, zero_smul, zero_smul, add_zero] at hx
        exact b.orthonormal.ne_zero i hx
      rcases hne0 with hc0 | hc1
      · left; have h0 := congrArg (inner ℂ (e 0)) (hbi.symm.trans hbi_exp)
        rw [inner_smul_right, inner_add_right, inner_smul_right,
          inner_smul_right, e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1), he00] at h0
        exact Complex.ofReal_injective (mul_left_cancel₀ hc0 (by simpa [mul_comm] using h0))
      · right; have h1 := congrArg (inner ℂ (e 1)) (hbi.symm.trans hbi_exp)
        rw [inner_smul_right, inner_add_right, inner_smul_right,
          inner_smul_right, e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0), he11] at h1
        exact Complex.ofReal_injective (mul_left_cancel₀ hc1 (by simpa [mul_comm] using h1))
    have hμ_ne : μ 0 ≠ μ 1 := fun heq ↦ by
      have hA_scalar := eq_smul_of_orthonormalBasis b (μ 0)
        (hA.apply_eigenvectorBasis _ 0) (heq ▸ hA.apply_eigenvectorBasis _ 1)
      have ha0 : α 0 = μ 0 := Complex.ofReal_injective
        (smul_left_injective ℂ (e.orthonormal.ne_zero 0) (he₀.symm.trans (hA_scalar (e 0))))
      have ha1 : α 1 = μ 0 := Complex.ofReal_injective
        (smul_left_injective ℂ (e.orthonormal.ne_zero 1) (he₁.symm.trans (hA_scalar (e 1))))
      exact hα (ha0.trans ha1.symm)
    rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1
    · exact (hμ_ne (h0.trans h1.symm)).elim
    · rw [h0, h1, hE0, hE1]
    · rw [h0, h1, hE0, hE1]
      have hspan_ne : Submodule.span ℂ {e 0} ≠ Submodule.span ℂ {e 1} := fun heq ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (heq ▸ Submodule.mem_span_singleton_self (e 0))
        have hinner := congrArg (inner ℂ (e 1)) hc.symm
        rw [e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0), inner_smul_right, he11] at hinner
        rw [(by simpa using hinner.symm : c = 0), zero_smul] at hc
        exact e.orthonormal.ne_zero 0 hc.symm
      have hkey_ne := fun heq ↦ hspan_ne (blochKey_injective heq)
      split_ifs with hlt₁ hlt₂ hlt₂ <;> [exact (lt_asymm hlt₁ hlt₂).elim; rfl; rfl;
        exact (hkey_ne (le_antisymm (not_lt.mp hlt₁) (not_lt.mp hlt₂))).elim]
    · exact (hμ_ne (h0.trans h1.symm)).elim

private lemma bellSpinHalfValueMap_commute_of_basis {O₁ O₂ : QubitH →ₗ[ℂ] QubitH}
    (h₁ : O₁.IsSymmetric) (h₂ : O₂.IsSymmetric) (hcomm : Commute O₁ O₂) (f : ℝ → ℝ → ℝ)
    (e : OrthonormalBasis (Fin 2) ℂ QubitH) (α₁ α₂ : Fin 2 → ℝ)
    (he₁ : ∀ i, O₁ (e i) = (α₁ i : ℂ) • e i) (he₂ : ∀ i, O₂ (e i) = (α₂ i : ℂ) • e i) :
    bellSpinHalfValueMap (commutingSymmetricFunc O₁ O₂ h₁ h₂ hcomm f) =
      f (bellSpinHalfValueMap O₁) (bellSpinHalfValueMap O₂) := by
  rw [bellSpinHalfValueMap_eq_of_orthonormalBasis h₁ e α₁ (he₁ 0) (he₁ 1),
    bellSpinHalfValueMap_eq_of_orthonormalBasis h₂ e α₂ (he₂ 0) (he₂ 1),
    bellSpinHalfValueMap_eq_of_orthonormalBasis
      (isSymmetric_commutingSymmetricFunc h₁ h₂ hcomm f) e (fun i ↦ f (α₁ i) (α₂ i))
      (commutingSymmetricFunc_apply_of_eigenvector h₁ h₂ hcomm f (he₁ 0) (he₂ 0))
      (commutingSymmetricFunc_apply_of_eigenvector h₁ h₂ hcomm f (he₁ 1) (he₂ 1))]
  split_ifs <;> rfl

/-- `bellSpinHalfValueMap` is a non-contextual value map on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isNonContextualValueMap_bellSpinHalfValueMap :
    IsNonContextualValueMap bellSpinHalfValueMap := by
  have hr : Module.finrank ℂ QubitH = 2 := by simp
  refine ⟨fun O hO ↦ ?_, fun O₁ O₂ h₁ h₂ hcomm f ↦ ?_⟩
  · set b := hO.eigenvectorBasis hr; set μ := hO.eigenvalues hr
    rw [bellSpinHalfValueMap_eq_of_orthonormalBasis hO b μ
      (hO.apply_eigenvectorBasis _ 0) (hO.apply_eigenvectorBasis _ 1)]
    split_ifs <;> [exact hO.hasEigenvalue_eigenvalues _ 0; exact hO.hasEigenvalue_eigenvalues _ 1]
  · let e := h₁.eigenvectorBasis hr; let μ := h₁.eigenvalues hr
    by_cases hμ : μ 0 = μ 1
    · have hO₁_scalar := eq_smul_of_orthonormalBasis e (μ 0)
        (h₁.apply_eigenvectorBasis _ 0) (hμ ▸ h₁.apply_eigenvectorBasis _ 1)
      let b₂ := h₂.eigenvectorBasis hr; let ν := h₂.eigenvalues hr
      exact bellSpinHalfValueMap_commute_of_basis h₁ h₂ hcomm f b₂ (fun _ ↦ μ 0) ν
        (fun i ↦ hO₁_scalar (b₂ i)) (fun i ↦ h₂.apply_eigenvectorBasis _ i)
    · have hE0 := eigenspace_eq_span_of_ne e 0 1 (by decide) hμ
        (h₁.apply_eigenvectorBasis _ 0) (h₁.apply_eigenvectorBasis _ 1)
      have hE1 := eigenspace_eq_span_of_ne e 1 0 (by decide) (Ne.symm hμ)
        (h₁.apply_eigenvectorBasis _ 1) (h₁.apply_eigenvectorBasis _ 0)
      have heig₂ : ∀ i : Fin 2, ∃ νᵢ : ℝ, O₂ (e i) = (νᵢ : ℂ) • e i := fun i ↦ by
        have hei : O₁ (e i) = (μ i : ℂ) • e i := h₁.apply_eigenvectorBasis _ i
        have hmem_eig : O₂ (e i) ∈ Module.End.eigenspace O₁ (μ i : ℂ) :=
          Module.End.mem_eigenspace_iff.mpr (by
            calc O₁ (O₂ (e i)) = (O₁ * O₂) (e i) := rfl
              _ = (O₂ * O₁) (e i) := by rw [hcomm.eq]
              _ = O₂ (O₁ (e i)) := rfl
              _ = (μ i : ℂ) • O₂ (e i) := by rw [hei, map_smul])
        have hmem_span : O₂ (e i) ∈ Submodule.span ℂ {e i} := by
          rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
          · exact hE0 ▸ hmem_eig
          · exact hE1 ▸ hmem_eig
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
        have hc_eq : c = ⟪e i, O₂ (e i)⟫_ℂ :=
          by rw [← hc, inner_smul_right, inner_self_eq_one_of_norm (e.orthonormal.1 i), mul_one]
        have him : (⟪e i, O₂ (e i)⟫_ℂ).im = 0 :=
          Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact h₂ (e i) (e i))
        have hre : ⟪e i, O₂ (e i)⟫_ℂ = ((⟪e i, O₂ (e i)⟫_ℂ).re : ℂ) :=
          Complex.ext rfl (by simp [him])
        refine ⟨(⟪e i, O₂ (e i)⟫_ℂ).re, ?_⟩; conv_lhs => rw [← hc, hc_eq, hre]
      obtain ⟨ν₀, hν₀⟩ := heig₂ 0; obtain ⟨ν₁, hν₁⟩ := heig₂ 1
      exact bellSpinHalfValueMap_commute_of_basis h₁ h₂ hcomm f e μ ![ν₀, ν₁]
        (fun i ↦ h₁.apply_eigenvectorBasis _ i) (fun i ↦ by fin_cases i <;> assumption)

/-- On `EuclideanSpace ℂ (Fin 2)`, there exists a non-contextual value map. -/
theorem exists_isNonContextualValueMap_fin_two :
    ∃ v : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) → ℝ,
      IsNonContextualValueMap v :=
  ⟨bellSpinHalfValueMap, isNonContextualValueMap_bellSpinHalfValueMap⟩

end DimensionTwoSharpness

end QuantumInformation

end
end
