module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.HermitianSignature.Basic
public import TauCeti.LinearAlgebra.BilinearForm.LagrangianBasis
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.Matrix.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The Lion--Vergne Ternary Maslov Index and Metaplectic Cocycle

Symplectic pairings (`IsSymplecticForm`, `stdSymplecticForm`, `symplecticAutSubgroup`), Lagrangian
graphs (`IsLagrangian`, `symmGraph`), Sylvester signatures (`quadSignature`, `symmSignature`,
`isHermitian_of_isSymm`), the ternary Maslov index (`ternaryMaslov`, `ternaryMaslov_cocycle`), and
the metaplectic cocycle (`weilFactor`, `metaplecticCocycle`, `GraphTriple`, `rankTwoTriple`,
`rankFourTriple`) after G. Lion and M. Vergne (1980), Part I, Sec. 1.5--1.7.
-/
@[expose] public section

namespace RepresentationTheory.RealReductive.TernaryMaslovCocycle
open Matrix Finset QuadraticMap
open Module (finrank)
open LinearMap (BilinForm)

/-! ### Section 1: Finite-dimensional real symplectic pairings and standard block form -/
section SymplecticFoundations
variable {W W₁ W₂ : Type*} [AddCommGroup W] [Module ℝ W]
  [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
/-- A real bilinear form `ω` on `W` is symplectic when it is alternating and nondegenerate. -/
def IsSymplecticForm (ω : BilinForm ℝ W) : Prop := ω.IsAlt ∧ ω.Nondegenerate
private theorem IsSymplecticForm.eq_zero_of_forall {ω : BilinForm ℝ W} (hω : IsSymplecticForm ω) {u
    :
    W} (hu : ∀ v : W, ω u v = 0) : u = 0 :=
  ((LinearMap.IsRefl.nondegenerate_iff_separatingLeft hω.1.isRefl).mp hω.2) u hu
/-- Orthogonal direct sum of two real bilinear forms on `W₁ × W₂`. -/
def symplecticProd (ω₁ : BilinForm ℝ W₁) (ω₂ : BilinForm ℝ W₂) : BilinForm ℝ (W₁ × W₂) :=
  ω₁.compl₁₂ (LinearMap.fst ℝ W₁ W₂) (LinearMap.fst ℝ W₁ W₂) +
    ω₂.compl₁₂ (LinearMap.snd ℝ W₁ W₂) (LinearMap.snd ℝ W₁ W₂)
/-- Orthogonal direct sum of two symplectic forms is a symplectic form. -/
theorem IsSymplecticForm.symplecticProd {ω₁ : BilinForm ℝ W₁} {ω₂ : BilinForm ℝ W₂} (h₁ :
    IsSymplecticForm ω₁) (h₂ : IsSymplecticForm ω₂) : IsSymplecticForm (symplecticProd ω₁ ω₂) := by
  have hAlt : (TernaryMaslovCocycle.symplecticProd ω₁ ω₂).IsAlt := fun p ↦ by
    simp [TernaryMaslovCocycle.symplecticProd, h₁.1 p.1, h₂.1 p.2]
  exact ⟨hAlt, (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hAlt.isRefl).mpr fun p hp ↦
    Prod.ext (h₁.eq_zero_of_forall fun q₁ ↦ by
      simpa [TernaryMaslovCocycle.symplecticProd] using hp (q₁, 0)) (h₂.eq_zero_of_forall fun q₂ ↦
        by simpa [TernaryMaslovCocycle.symplecticProd] using hp (0, q₂))⟩
/-- Standard `2N × 2N` symplectic Gram matrix `J_N = [[0, I_N], [-I_N, 0]]` over `ℝ`. -/
def stdSymplecticMat (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fromBlocks 0 1 (-1) 0
/-- Skew-symmetry `J_Nᵀ = -J_N` of the standard symplectic matrix. -/
@[scoped simp] theorem transpose_stdSymplecticMat (N : ℕ) : (stdSymplecticMat N)ᵀ =
    -stdSymplecticMat N := by
  simp [stdSymplecticMat, fromBlocks_transpose, fromBlocks_neg]
/-- Complex-structure square identity `J_N * J_N = -1`. -/
@[scoped simp] theorem stdSymplecticMat_mul_self (N : ℕ) : stdSymplecticMat N * stdSymplecticMat N
    = -1 := by
  rw [stdSymplecticMat, fromBlocks_multiply]
  ext (i | i) (j | j)
  all_goals simp [Matrix.one_apply]
/-- Standard symplectic pairing `ω_N((x₁, y₁), (x₂, y₂)) = x₁ ⬝ᵥ y₂ - y₁ ⬝ᵥ x₂`. -/
def stdSymplecticForm (N : ℕ) : BilinForm ℝ ((Fin N → ℝ) × (Fin N → ℝ)) :=
  LinearMap.mk₂ ℝ (fun p q ↦ dotProduct p.1 q.2 - dotProduct p.2 q.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, add_sub_add_comm])
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, mul_sub])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm])
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, mul_sub])
/-- Evaluation of `stdSymplecticForm N` on coordinate pairs. -/
@[scoped simp] theorem stdSymplecticForm_apply (N : ℕ) (p q : (Fin N → ℝ) × (Fin N → ℝ)) :
    stdSymplecticForm N p q = dotProduct p.1 q.2 - dotProduct p.2 q.1 := rfl
/-- Compatibility between `stdSymplecticForm N` and `stdSymplecticMat N`. -/
theorem stdSymplecticForm_eq_gram (N : ℕ) (p q : (Fin N → ℝ) × (Fin N → ℝ)) : dotProduct (Sum.elim
    p.1 p.2) (stdSymplecticMat N *ᵥ Sum.elim q.1 q.2) = stdSymplecticForm N p q := by
  simp only [stdSymplecticMat, fromBlocks_mulVec, zero_mulVec, one_mulVec, neg_mulVec, zero_add,
    add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr, stdSymplecticForm_apply, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg, sum_neg_distrib]
  ring
/-- The standard pairing `stdSymplecticForm N` is a symplectic form for every `N`. -/
theorem isSymplecticForm_std (N : ℕ) : IsSymplecticForm (stdSymplecticForm N) := by
  have hAlt : (stdSymplecticForm N).IsAlt := fun p ↦ by simp [dotProduct_comm]
  exact ⟨hAlt, (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hAlt.isRefl).mpr fun p hp ↦
    Prod.ext (funext fun i ↦ by simpa using hp (0, Pi.single i 1))
      (funext fun i ↦ neg_eq_zero.mp (by simpa using hp (Pi.single i 1, 0)))⟩
/-- The real vector dimension of `(Fin N → ℝ) × (Fin N → ℝ)` equals `2 * N`. -/
@[scoped simp] theorem finrank_stdSymplectic (N : ℕ) :
    finrank ℝ ((Fin N → ℝ) × (Fin N → ℝ)) = 2 * N := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]
/-- Guarded half-dimension identity for `(Fin N → ℝ) × (Fin N → ℝ)` under even ambient rank. -/
theorem half_finrank_stdSymplectic (N : ℕ) (hEven : Even (finrank ℝ ((Fin N → ℝ) × (Fin N → ℝ)))) :
    finrank ℝ ((Fin N → ℝ) × (Fin N → ℝ)) / 2 = N := by
  obtain ⟨k, hk⟩ := hEven
  have hdim := finrank_stdSymplectic N
  omega
/-- Symplectic matrix condition `gᵀ * J_N * g = J_N` on `2N × 2N` real block matrices. -/
def IsSymplecticMat (N : ℕ) (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) : Prop :=
  gᵀ * stdSymplecticMat N * g = stdSymplecticMat N
/-- The identity matrix satisfies `IsSymplecticMat N`. -/
@[scoped simp] theorem isSymplecticMat_one (N : ℕ) :
    IsSymplecticMat N (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by simp [IsSymplecticMat]
/-- Closure of `IsSymplecticMat N` under matrix multiplication. -/
theorem IsSymplecticMat.mul {N : ℕ} {g₁ g₂ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hg₁ :
    IsSymplecticMat N g₁) (hg₂ : IsSymplecticMat N g₂) : IsSymplecticMat N (g₁ * g₂) := by
  rw [IsSymplecticMat, transpose_mul]
  calc g₂ᵀ * g₁ᵀ * stdSymplecticMat N * (g₁ * g₂)
      = g₂ᵀ * (g₁ᵀ * stdSymplecticMat N * g₁) * g₂ := by simp only [Matrix.mul_assoc]
    _ = stdSymplecticMat N := by rw [hg₁, hg₂]
/-- Explicit polynomial symplectic inverse `-J_N * gᵀ * J_N`. -/
def symplecticMatInv (N : ℕ) (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := -stdSymplecticMat N * gᵀ * stdSymplecticMat N
/-- Left inverse law `(-J_N * gᵀ * J_N) * g = 1` for symplectic matrices. -/
theorem symplecticMatInv_mul_self {N : ℕ} {g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hg :
    IsSymplecticMat N g) : symplecticMatInv N g * g = 1 := by
  calc symplecticMatInv N g * g = -stdSymplecticMat N * (gᵀ * stdSymplecticMat N * g) := by
        simp only [symplecticMatInv, Matrix.mul_assoc]
    _ = 1 := by rw [hg, neg_mul, stdSymplecticMat_mul_self, neg_neg]
/-- Closure of `IsSymplecticMat N` under `symplecticMatInv`. -/
theorem IsSymplecticMat.inv_mem {N : ℕ} {g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hg :
    IsSymplecticMat N g) : IsSymplecticMat N (symplecticMatInv N g) := by
  let h := symplecticMatInv N g
  have hgh : g * h = 1 := mul_eq_one_comm.mp (symplecticMatInv_mul_self hg)
  calc hᵀ * stdSymplecticMat N * h = hᵀ * (gᵀ * stdSymplecticMat N * g) * h := by rw [hg]
    _ = (g * h)ᵀ * stdSymplecticMat N * (g * h) := by simp only [transpose_mul, mul_assoc]
    _ = stdSymplecticMat N := by simp [hgh]
/-- A linear automorphism `g : W ≃ₗ[ℝ] W` is a symplectomorphism when it preserves `ω`. -/
def IsSymplectomorphism (ω : BilinForm ℝ W) (g : W ≃ₗ[ℝ] W) : Prop :=
  ∀ u v : W, ω (g u) (g v) = ω u v
/-- Subgroup of `W ≃ₗ[ℝ] W` consisting of all symplectomorphisms of `(W, ω)`. -/
def symplecticAutSubgroup (ω : BilinForm ℝ W) : Subgroup (W ≃ₗ[ℝ] W) where
  carrier := {g | IsSymplectomorphism ω g}
  one_mem' _ _ := by simp
  mul_mem' hg₁ hg₂ u v := (hg₁ _ _).trans (hg₂ u v)
  inv_mem' {g} hg u v := by simpa using (hg (g.symm u) (g.symm v)).symm
private theorem sum_elim_comp_inl_inr {N : ℕ} (v : Fin N ⊕ Fin N → ℝ) :
    Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := funext fun x ↦ Sum.recOn x (fun _ ↦ rfl) fun _ ↦ rfl
/-- Linear automorphism of `(Fin N → ℝ) × (Fin N → ℝ)` induced by a symplectic block matrix `g`. -/
def symplecticMatAut (N : ℕ) (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (hg : IsSymplecticMat N
    g) : ((Fin N → ℝ) × (Fin N → ℝ)) ≃ₗ[ℝ] ((Fin N → ℝ) × (Fin N → ℝ)) where
  toFun p := ((g *ᵥ Sum.elim p.1 p.2) ∘ Sum.inl, (g *ᵥ Sum.elim p.1 p.2) ∘ Sum.inr)
  invFun p := ((symplecticMatInv N g *ᵥ Sum.elim p.1 p.2) ∘ Sum.inl,
    (symplecticMatInv N g *ᵥ Sum.elim p.1 p.2) ∘ Sum.inr)
  map_add' p₁ p₂ := by
    rw [show Sum.elim (p₁ + p₂).1 (p₁ + p₂).2 = Sum.elim p₁.1 p₁.2 + Sum.elim p₂.1 p₂.2 from
      funext fun x ↦ Sum.recOn x (fun _ ↦ rfl) fun _ ↦ rfl, mulVec_add]
    rfl
  map_smul' c p := by
    rw [show Sum.elim (c • p).1 (c • p).2 = c • Sum.elim p.1 p.2 from
      funext fun x ↦ Sum.recOn x (fun _ ↦ rfl) fun _ ↦ rfl, mulVec_smul]
    rfl
  left_inv p := by
    simp only [sum_elim_comp_inl_inr, mulVec_mulVec, symplecticMatInv_mul_self hg, one_mulVec]
    exact Prod.ext rfl rfl
  right_inv p := by
    simp only [sum_elim_comp_inl_inr, mulVec_mulVec,
      mul_eq_one_comm.mp (symplecticMatInv_mul_self hg), one_mulVec]
    exact Prod.ext rfl rfl
/-- Every matrix satisfying `IsSymplecticMat N` induces a symplectomorphism. -/
theorem isSymplectomorphism_matAut (N : ℕ) (g : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hg : IsSymplecticMat N g) :
    IsSymplectomorphism (stdSymplecticForm N) (symplecticMatAut N g hg) := fun p q ↦ by
  rw [← stdSymplecticForm_eq_gram, ← stdSymplecticForm_eq_gram,
    show Sum.elim (symplecticMatAut N g hg p).1 (symplecticMatAut N g hg p).2 =
      g *ᵥ Sum.elim p.1 p.2 from sum_elim_comp_inl_inr (g *ᵥ Sum.elim p.1 p.2),
    show Sum.elim (symplecticMatAut N g hg q).1 (symplecticMatAut N g hg q).2 =
      g *ᵥ Sum.elim q.1 q.2 from sum_elim_comp_inl_inr (g *ᵥ Sum.elim q.1 q.2),
    ← vecMul_transpose, ← dotProduct_mulVec _ gᵀ, mulVec_mulVec, mulVec_mulVec, hg]
/-- Kronecker tensor product of an `m × m` matrix and an `r × r` matrix on `Fin (m * r)`. -/
def tensorSymmMat (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) : Matrix
    (Fin (m * r)) (Fin (m * r)) ℝ :=
  of fun i j ↦ A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
/-- Symmetry of `tensorSymmMat m r A B` when both tensor factors `A` and `B` are symmetric. -/
theorem isSymm_tensorSymmMat {m r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin r) (Fin r)
    ℝ} (hA : A.IsSymm) (hB : B.IsSymm) : (tensorSymmMat m r A B).IsSymm :=
  Matrix.ext fun i j ↦ by simp [tensorSymmMat, hA.apply, hB.apply]
/-- Right linearity of `tensorSymmMat` under matrix subtraction. -/
theorem tensorSymmMat_sub_right (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (B₁ B₂ : Matrix (Fin r)
    (Fin r) ℝ) : tensorSymmMat m r A B₁ - tensorSymmMat m r A B₂ = tensorSymmMat m r A (B₁ - B₂) :=
  Matrix.ext fun _ _ ↦ (mul_sub _ _ _).symm
end SymplecticFoundations

/-! ### Section 2: Isotropic and Lagrangian subspaces and symmetric graph parameterization -/
section LagrangianGrassmannian
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
/-- A submodule `L ≤ W` is isotropic for `ω` when `ω` vanishes identically on `L × L`. -/
def IsIsotropic (ω : BilinForm ℝ W) (L : Submodule ℝ W) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ω x y = 0
/-- A submodule `L ≤ W` is Lagrangian for `ω` when it coincides with `ω.orthogonal L`. -/
def IsLagrangian (ω : BilinForm ℝ W) (L : Submodule ℝ W) : Prop := L = ω.orthogonal L
/-- Every Lagrangian subspace is isotropic. -/
theorem IsLagrangian.isIsotropic {ω : BilinForm ℝ W} {L : Submodule ℝ W}
    (hL : IsLagrangian ω L) : IsIsotropic ω L := fun x hx _ hy ↦
  LinearMap.BilinForm.mem_orthogonal_iff.mp (hL ▸ hy) x hx
/-- Every Lagrangian subspace satisfies `2 * finrank ℝ L = finrank ℝ W`. -/
theorem IsLagrangian.two_mul_finrank [FiniteDimensional ℝ W] {ω : BilinForm ℝ W} (hω :
    IsSymplecticForm ω) {L : Submodule ℝ W} (hL : IsLagrangian ω L) : 2 * finrank ℝ L = finrank ℝ W
    := by
  have horth := ω.finrank_orthogonal hω.2 L
  have hle := Submodule.finrank_le L
  have heq : finrank ℝ L = finrank ℝ ↥(ω.orthogonal L) := by rw [← hL]
  omega
/-- Dimension formula `finrank ℝ L = finrank ℝ W / 2` under explicit even ambient dimension. -/
theorem IsLagrangian.finrank_eq_half [FiniteDimensional ℝ W] {ω : BilinForm ℝ W} (hω :
    IsSymplecticForm ω) {L : Submodule ℝ W} (hL : IsLagrangian ω L) (hEven : Even (finrank ℝ W)) :
    finrank ℝ L = finrank ℝ W / 2 := by
  obtain ⟨k, hk⟩ := hEven
  have hmul := hL.two_mul_finrank hω
  omega
/-- Characterization of Lagrangian subspaces as isotropic subspaces of half ambient dimension. -/
theorem isLagrangian_iff_finrank [FiniteDimensional ℝ W] {ω : BilinForm ℝ W} (hω : IsSymplecticForm
    ω) (L : Submodule ℝ W) : IsLagrangian ω L ↔ IsIsotropic ω L ∧ 2 * finrank ℝ L = finrank ℝ W :=
    by
  refine ⟨fun hL ↦ ⟨hL.isIsotropic, hL.two_mul_finrank hω⟩, fun ⟨hIso, hdim⟩ ↦ ?_⟩
  have horth := ω.finrank_orthogonal hω.2 L
  exact Submodule.eq_of_le_of_finrank_eq
    (fun _ hy ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ hIso x hx _ hy) (by omega)
/-- Two Lagrangian subspaces are complementary iff `L₁ ⊓ L₂ = ⊥`. -/
theorem isCompl_iff_inf_eq_bot [FiniteDimensional ℝ W] {ω : BilinForm ℝ W} (hω : IsSymplecticForm
    ω) {L₁ L₂ : Submodule ℝ W} (hL₁ : IsLagrangian ω L₁) (hL₂ : IsLagrangian ω L₂) : IsCompl L₁ L₂
    ↔ L₁ ⊓ L₂ = ⊥ := by
  refine ⟨fun h ↦ h.inf_eq_bot, fun hinf ↦ IsCompl.of_eq hinf ?_⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  rw [hinf, finrank_bot, add_zero] at hgrass
  have hd₁ := hL₁.two_mul_finrank hω
  have hd₂ := hL₂.two_mul_finrank hω
  exact Submodule.eq_top_of_finrank_eq (by omega)
/-- Action of a linear automorphism `g : W ≃ₗ[ℝ] W` on subspaces of `W`. -/
def symplecticAct (g : W ≃ₗ[ℝ] W) (L : Submodule ℝ W) : Submodule ℝ W := L.map (g : W →ₗ[ℝ] W)
/-- Identity action law `(1 : W ≃ₗ[ℝ] W) • L = L`. -/
@[scoped simp] theorem symplecticAct_one (L : Submodule ℝ W) :
    symplecticAct (1 : W ≃ₗ[ℝ] W) L = L := Submodule.map_id L
/-- Left group action law `(g₁ * g₂) • L = g₁ • (g₂ • L)`. -/
theorem symplecticAct_mul (g₁ g₂ : W ≃ₗ[ℝ] W) (L : Submodule ℝ W) : symplecticAct (g₁ * g₂) L =
    symplecticAct g₁ (symplecticAct g₂ L) :=
  Submodule.map_comp (g₂ : W →ₗ[ℝ] W) (g₁ : W →ₗ[ℝ] W) L
/-- Symplectomorphisms preserve the Lagrangian Grassmannian. -/
theorem isLagrangian_symplecticAct_iff {ω : BilinForm ℝ W} {g : W ≃ₗ[ℝ] W} (hg :
    IsSymplectomorphism ω g) (L : Submodule ℝ W) : IsLagrangian ω (symplecticAct g L) ↔
    IsLagrangian ω L := by
  have hmem : ∀ (M : Submodule ℝ W) (w : W), w ∈ symplecticAct g M ↔ g.symm w ∈ M := fun M w ↦
    ⟨fun ⟨x, hx, hgx⟩ ↦ by simpa [← hgx] using hx, fun hw ↦ ⟨g.symm w, hw, g.apply_symm_apply w⟩⟩
  have horth : ω.orthogonal (symplecticAct g L) = symplecticAct g (ω.orthogonal L) :=
    Submodule.ext fun w ↦ by
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, hmem]
      refine ⟨fun hw x hx ↦ by simpa [← hg x (g.symm w)] using hw (g x) (by simpa [hmem] using hx),
        fun hw y hy ↦ ?_⟩
      rw [← g.apply_symm_apply y, ← g.apply_symm_apply w, hg]
      exact hw _ hy
  simp only [IsLagrangian, horth]
  exact ⟨fun h ↦ Submodule.ext fun x ↦ by simpa [hmem] using SetLike.ext_iff.mp h (g x),
    fun h ↦ by rw [← h]⟩
/-- Vertical Lagrangian subspace `L_∞ = {0} × (Fin N → ℝ)` in `(Fin N → ℝ) × (Fin N → ℝ)`. -/
def verticalLagrangian (N : ℕ) : Submodule ℝ ((Fin N → ℝ) × (Fin N → ℝ)) :=
  LinearMap.ker (LinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))
/-- Exact vector-space dimension `N` of `verticalLagrangian N`. -/
@[scoped simp] theorem finrank_verticalLagrangian (N : ℕ) : finrank ℝ (verticalLagrangian N) = N :=
    by
  rw [verticalLagrangian, LinearMap.ker_fst, LinearMap.finrank_range_of_inj LinearMap.inr_injective,
    Module.finrank_fin_fun]
/-- The vertical subspace `verticalLagrangian N` is Lagrangian for `stdSymplecticForm N`. -/
theorem isLagrangian_vertical (N : ℕ) : IsLagrangian (stdSymplecticForm N) (verticalLagrangian N)
    := by
  refine (isLagrangian_iff_finrank (isSymplecticForm_std N) _).mpr
    ⟨fun p hp q hq ↦ ?_, by rw [finrank_verticalLagrangian, finrank_stdSymplectic]⟩
  simp [show p.1 = 0 from hp, show q.1 = 0 from hq]
/-- Graph subspace `L_S = {(x, S *ᵥ x) : x ∈ Fin N → ℝ}` of a matrix `S ∈ M_N(ℝ)`. -/
def symmGraph (N : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) : Submodule ℝ ((Fin N → ℝ) × (Fin N → ℝ)) :=
  LinearMap.range ((LinearMap.id : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)).prod S.mulVecLin)
/-- Membership characterization `p ∈ symmGraph N S ↔ S *ᵥ p.1 = p.2`. -/
@[scoped simp] theorem mem_symmGraph_iff (N : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) (p : (Fin N → ℝ) ×
    (Fin N → ℝ)) : p ∈ symmGraph N S ↔ S *ᵥ p.1 = p.2 := by
  simp only [symmGraph, LinearMap.mem_range, LinearMap.prod_apply, LinearMap.id_coe, Prod.ext_iff,
    coe_mulVecLin]
  exact ⟨fun ⟨y, hy⟩ ↦ hy.1 ▸ hy.2, fun h ↦ ⟨p.1, rfl, h⟩⟩
/-- Canonical coordinate equivalence `(Fin N → ℝ) ≃ₗ[ℝ] symmGraph N S`. -/
def symmGraphEquiv (N : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) : (Fin N → ℝ) ≃ₗ[ℝ] symmGraph N S where
  toFun x := ⟨(x, S *ᵥ x), (mem_symmGraph_iff N S (x, S *ᵥ x)).mpr rfl⟩
  invFun p := p.1.1
  map_add' x₁ x₂ := Subtype.ext (Prod.ext rfl (mulVec_add S x₁ x₂))
  map_smul' c x := Subtype.ext (Prod.ext rfl (mulVec_smul S c x))
  left_inv x := Eq.refl x
  right_inv p := Subtype.ext (Prod.ext rfl ((mem_symmGraph_iff N S p.1).mp p.2))
/-- For every `N × N` real matrix `S`, `symmGraph N S` has exact real dimension `N`. -/
@[scoped simp] theorem finrank_symmGraph (N : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) : finrank ℝ
    (symmGraph N S) = N := by
  rw [← (symmGraphEquiv N S).finrank_eq, Module.finrank_fin_fun]
/-- The graph subspace `symmGraph N S` is isotropic if and only if `S` is symmetric. -/
theorem isIsotropic_symmGraph_iff (N : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) : IsIsotropic
    (stdSymplecticForm N) (symmGraph N S) ↔ S.IsSymm := by
  refine ⟨fun hIso ↦ Matrix.ext fun i j ↦ ?_, fun hSymm p hp q hq ↦ ?_⟩
  · have hpair := hIso (Pi.single j 1, S *ᵥ Pi.single j 1) ((mem_symmGraph_iff N S _).mpr rfl)
      (Pi.single i 1, S *ᵥ Pi.single i 1) ((mem_symmGraph_iff N S _).mpr rfl)
    simp only [stdSymplecticForm_apply, single_dotProduct, one_mul, dotProduct_single, mul_one,
      mulVec_single_one, col_apply] at hpair
    rw [transpose_apply]
    linarith
  · rw [stdSymplecticForm_apply, ← (mem_symmGraph_iff N S p).mp hp,
      ← (mem_symmGraph_iff N S q).mp hq]
    linarith [show dotProduct (S *ᵥ p.1) q.1 = dotProduct p.1 (S *ᵥ q.1) by
      rw [← vecMul_transpose, dotProduct_mulVec, hSymm.eq]]
/-- The graph subspace `symmGraph N S` is Lagrangian if and only if `S` is symmetric. -/
theorem isLagrangian_symmGraph_iff (N : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) : IsLagrangian
    (stdSymplecticForm N) (symmGraph N S) ↔ S.IsSymm := by
  rw [isLagrangian_iff_finrank (isSymplecticForm_std N), isIsotropic_symmGraph_iff,
    finrank_symmGraph, finrank_stdSymplectic]
  simp
/-- Linear isomorphism `(symmGraph N S₁ ⊓ symmGraph N S₂) ≃ₗ[ℝ] ker (S₂ - S₁).mulVecLin`. -/
def graphInfEquiv (N : ℕ) (S₁ S₂ : Matrix (Fin N) (Fin N) ℝ) : ↥(symmGraph N S₁ ⊓ symmGraph N S₂)
    ≃ₗ[ℝ] ↥(LinearMap.ker (S₂ - S₁).mulVecLin) where
  toFun p := ⟨p.1.1, by
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, (mem_symmGraph_iff N S₂ p.1).mp p.2.2,
      (mem_symmGraph_iff N S₁ p.1).mp p.2.1, sub_self]⟩
  invFun x := ⟨(x.1, S₁ *ᵥ x.1), (mem_symmGraph_iff N S₁ _).mpr rfl, (mem_symmGraph_iff N S₂ _).mpr
    (by
      have hx : (S₂ - S₁) *ᵥ x.1 = 0 := LinearMap.mem_ker.mp x.2
      rwa [sub_mulVec, sub_eq_zero] at hx)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Subtype.ext (Prod.ext rfl ((mem_symmGraph_iff N S₁ p.1).mp p.2.1))
  right_inv x := Eq.refl x
/-- Two graph subspaces are transverse (`IsCompl`) iff `(S₂ - S₁).det` is a unit. -/
theorem isCompl_symmGraph_iff (N : ℕ) (S₁ S₂ : Matrix (Fin N) (Fin N) ℝ) : IsCompl (symmGraph N S₁)
    (symmGraph N S₂) ↔ IsUnit (S₂ - S₁).det := by
  have hinf : symmGraph N S₁ ⊓ symmGraph N S₂ = ⊥ ↔ IsUnit (S₂ - S₁).det := by
    rw [← Submodule.finrank_eq_zero, (graphInfEquiv N S₁ S₂).finrank_eq, Submodule.finrank_eq_zero,
      LinearMap.ker_eq_bot, coe_mulVecLin, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
  refine ⟨fun h ↦ hinf.mp h.inf_eq_bot, fun hdet ↦ IsCompl.of_eq (hinf.mpr hdet) ?_⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (symmGraph N S₁) (symmGraph N S₂)
  rw [hinf.mpr hdet, finrank_bot, add_zero, finrank_symmGraph, finrank_symmGraph] at hgrass
  have hamb := finrank_stdSymplectic N
  exact Submodule.eq_top_of_finrank_eq (by omega)
end LagrangianGrassmannian

/-! ### Section 3: Sylvester spectral signature and coisotropic signature reduction -/
section SylvesterSignature
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
/-- Sylvester signature `sigPos Q - sigNeg Q` of a real quadratic form `Q : QuadraticForm ℝ V`. -/
noncomputable def quadSignature (Q : QuadraticForm ℝ V) : ℤ := (sigPos Q : ℤ) - (sigNeg Q : ℤ)
/-- Isometric quadratic forms have identical Sylvester signatures. -/
theorem quadSignature_eq_of_equiv {Q₁ : QuadraticForm ℝ V₁} {Q₂ : QuadraticForm ℝ V₂} (h :
    Q₁.Equivalent Q₂) : quadSignature Q₁ = quadSignature Q₂ := by
  rw [quadSignature, quadSignature, h.sigPos_eq, h.sigNeg_eq]
/-- Negating a quadratic form negates its Sylvester signature. -/
@[scoped simp] theorem quadSignature_neg (Q : QuadraticForm ℝ V) :
    quadSignature (-Q) = -quadSignature Q := by
  rw [quadSignature, quadSignature, sigPos_neg, sigNeg_neg, neg_sub]
/-- Orthogonal direct-sum additivity of `quadSignature` on finite-dimensional spaces. -/
@[scoped simp] theorem quadSignature_prod [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (Q₁ :
    QuadraticForm ℝ V₁) (Q₂ : QuadraticForm ℝ V₂) : quadSignature (Q₁.prod Q₂) = quadSignature Q₁ +
    quadSignature Q₂ := by
  rw [quadSignature, quadSignature, quadSignature, QuadraticForm.sigPos_prod,
    QuadraticForm.sigNeg_prod]
  push_cast
  ring
private theorem sigPos_le_restrict_orthog_add [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (N₀ :
    Submodule ℝ V) (hN₀ : Q.IsTotallyIsotropic N₀) : sigPos Q + sigNeg (Q.restrict
    (LinearMap.BilinForm.orthogonal Q.polarBilin N₀)) + finrank ℝ N₀ ≤ finrank ℝ V := by
  let M := LinearMap.BilinForm.orthogonal Q.polarBilin N₀
  obtain ⟨P, hPrank, hPneg⟩ := QuadraticForm.exists_submodule_finrank_eq_sigNeg_and_negDef
    (Q.restrict M)
  let P_V : Submodule ℝ V := P.map M.subtype
  have hdisj : P_V ⊓ N₀ = ⊥ := eq_bot_iff.mpr (by
    rintro x ⟨⟨p, hp, rfl⟩, hxN⟩
    by_contra hne
    have hlt := hPneg ⟨p, hp⟩ fun hpz ↦ hne (congrArg (fun z : P ↦ (z : V)) hpz)
    change 0 < -Q (p : V) at hlt
    linarith [show Q (p : V) = 0 from hN₀.apply_eq_zero hxN])
  have hg := Submodule.finrank_sup_add_finrank_inf_eq P_V N₀
  rw [hdisj, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq, hPrank] at hg
  have hbound := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := P_V ⊔ N₀)
    fun x hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨p, hp, n, hn, rfl⟩
      rcases Submodule.mem_map.mp hp with ⟨⟨q, hq⟩, hqP, rfl⟩
      have hpol : polar Q q n = 0 := by
        rw [polar_comm]
        simpa [polarBilin_apply_apply] using LinearMap.BilinForm.mem_orthogonal_iff.mp hq n hn
      change Q (q + n) ≤ 0
      rw [QuadraticMap.map_add Q q n, hpol, hN₀.apply_eq_zero hn, add_zero, add_zero]
      by_cases hq0 : (⟨⟨q, hq⟩, hqP⟩ : P) = 0
      · simp [show q = 0 from congrArg (fun z : P ↦ (z : V)) hq0]
      · exact (neg_pos.mp (hPneg ⟨⟨q, hq⟩, hqP⟩ hq0)).le
  dsimp only [M] at hPrank hg ⊢
  omega
private theorem quadSignature_restrict_orthog_nondeg [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (hQ : Q.Nondegenerate) (N₀ : Submodule ℝ V) (hN₀ : Q.IsTotallyIsotropic N₀) : quadSignature
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin N₀)) = quadSignature Q := by
  let M := LinearMap.BilinForm.orthogonal Q.polarBilin N₀
  have hBsymm : LinearMap.BilinForm.IsSymm Q.polarBilin := isSymm_polarBilin Q
  have hB : LinearMap.BilinForm.Nondegenerate Q.polarBilin := nondegenerate_polar_iff.mpr hQ
  have hMdim := LinearMap.BilinForm.finrank_orthogonal hB N₀
  have hN₀_le := Submodule.finrank_le N₀
  have hrad_eq : (Q.restrict M).radical.map M.subtype = N₀ := by
    rw [radical_eq_ker_polarBilin]
    refine le_antisymm ?_ fun n hn ↦ ⟨⟨n, LinearMap.BilinForm.mem_orthogonal_iff.mpr fun _ hy ↦
      hN₀.polar_eq_zero hy hn⟩, LinearMap.mem_ker.mpr (LinearMap.ext fun ⟨y, hy⟩ ↦
        LinearMap.BilinForm.mem_orthogonal_iff.mp hy n hn), rfl⟩
    rintro v ⟨⟨m, hm⟩, hker, rfl⟩
    have hm_orth : m ∈ LinearMap.BilinForm.orthogonal Q.polarBilin M :=
      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ by
        have hpol := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) ⟨y, hy⟩
        simp only [polarBilin_restrict, LinearMap.domRestrict₁₂_apply, LinearMap.zero_apply] at hpol
        exact hBsymm.eq m y ▸ hpol
    rwa [LinearMap.BilinForm.orthogonal_orthogonal hB hBsymm.isRefl N₀] at hm_orth
  have hsumV := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ
  have hsumM := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.restrict M)
  rw [show finrank ℝ ↥(Q.restrict M).radical = finrank ℝ N₀ by
    rw [← Submodule.finrank_map_subtype_eq, hrad_eq]] at hsumM
  have hb₁ := sigPos_le_restrict_orthog_add Q N₀ hN₀
  have hb₂ := sigPos_le_restrict_orthog_add (-Q) N₀
    (isTotallyIsotropic_iff.mpr fun x hx ↦ by simp [hN₀.apply_eq_zero hx])
  rw [sigPos_neg, show LinearMap.BilinForm.orthogonal (-Q).polarBilin N₀ = M from
    Submodule.ext fun _ ↦ by simp [LinearMap.BilinForm.mem_orthogonal_iff, polar_neg, M],
    show (-Q).restrict M = -(Q.restrict M) from QuadraticMap.ext fun _ ↦ rfl, sigNeg_neg] at hb₂
  rw [quadSignature, quadSignature]
  dsimp only [M] at hsumM hb₂ ⊢
  omega
/-- Coisotropic reduction of the Sylvester signature (Lion--Vergne, Sec. 1.6). -/
theorem quadSignature_restrict_orthog [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (N₀ :
    Submodule ℝ V) (hN₀ : Q.IsTotallyIsotropic N₀) : quadSignature (Q.restrict
    (LinearMap.BilinForm.orthogonal Q.polarBilin N₀)) = quadSignature Q := by
  let R : Submodule ℝ V := Q.radical
  let Q' : QuadraticForm ℝ (V ⧸ R) := Q.lift R le_rfl
  let N₀' : Submodule ℝ (V ⧸ R) := N₀.map R.mkQ
  have hN₀' : Q'.IsTotallyIsotropic N₀' := by
    rw [isTotallyIsotropic_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact hN₀.apply_eq_zero hx
  let M : Submodule ℝ V := LinearMap.BilinForm.orthogonal Q.polarBilin N₀
  let M' : Submodule ℝ (V ⧸ R) := LinearMap.BilinForm.orthogonal Q'.polarBilin N₀'
  have hcomap : M'.comap R.mkQ = M := Submodule.ext fun _ ↦ by
    simp only [M, M', N₀', Submodule.mem_comap, LinearMap.BilinForm.mem_orthogonal_iff,
      Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl
  let g : M →ₗ[ℝ] V ⧸ R := R.mkQ.comp M.subtype
  have hR_rad : LinearMap.ker g ≤ (Q.restrict M).radical := fun ⟨_, _⟩ hmr ↦ by
    have hm := mem_radical_iff'.mp (Submodule.Quotient.mk_eq_zero R |>.mp hmr)
    exact mem_radical_iff'.mpr ⟨hm.1, fun ⟨y, _⟩ ↦ hm.2 y⟩
  have hrange : LinearMap.range g = M' := by
    rw [LinearMap.range_comp, Submodule.range_subtype, ← hcomap]
    exact Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective R) M'
  have hequiv : ((Q.restrict M).lift (LinearMap.ker g) hR_rad).Equivalent (Q'.restrict M') := by
    refine ⟨{ g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange) with map_app' := fun x ↦ ?_ }⟩
    induction x using Submodule.Quotient.induction_on with | _ _ => rfl
  rw [quadSignature, ← QuadraticForm.sigPos_lift (Q.restrict M) (LinearMap.ker g) hR_rad,
    ← QuadraticForm.sigNeg_lift (Q.restrict M) (LinearMap.ker g) hR_rad, ← quadSignature,
    quadSignature_eq_of_equiv hequiv,
    quadSignature_restrict_orthog_nondeg Q' (nondegenerate_lift_radical Q) N₀' hN₀', quadSignature,
    quadSignature, QuadraticForm.sigPos_lift_radical, QuadraticForm.sigNeg_lift_radical]
/-- Spectral Sylvester signature of a real symmetric (`IsHermitian`) `N × N` matrix. -/
noncomputable def symmSignature (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) : ℤ :=
  ((univ.filter fun i ↦ 0 < hA.eigenvalues i).card : ℤ) -
    ((univ.filter fun i ↦ hA.eigenvalues i < 0).card : ℤ)
/-- Agreement between `symmSignature N A hA` and `Matrix.signature A` over `ℝ`. -/
@[scoped simp] theorem symmSignature_eq_matSig (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (hA :
    A.IsHermitian) : symmSignature N A hA = A.signature := by
  have hsum : hA.signature = symmSignature N A hA := by
    rw [IsHermitian.signature_def, symmSignature, card_filter, card_filter, Nat.cast_sum,
      Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy 0 (hA.eigenvalues i) with hp | h0 | hn
    · simp [hp, lt_asymm hp]
    · simp [← h0]
    · simp [hn, lt_asymm hn]
  have hmap : (A.map (RCLike.ofReal : ℝ → ℝ)).IsHermitian := by simpa using hA
  linarith [show hA.signature = A.signature by simpa using IsHermitian.signature_map_ofReal hmap]
/-- Sylvester's law of inertia (`Pᵀ * A * P` congruence invariance) for `symmSignature`. -/
theorem symmSignature_congr {N : ℕ} {A P : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hP : IsUnit P.det) : symmSignature N (Pᵀ * A * P)
      (by simpa using isHermitian_mul_mul_conjTranspose Pᵀ hA) = symmSignature N A hA := by
  simpa using signature_congr (by rwa [det_transpose] : IsUnit Pᵀ.det) A
/-- Negation flips the sign of `symmSignature`. -/
@[scoped simp] theorem symmSignature_neg (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (hA :
    A.IsHermitian) : symmSignature N (-A) hA.neg = -symmSignature N A hA := by
  simp [signature_neg]
/-- Block-diagonal additivity of `symmSignature` transported along `finSumFinEquiv`. -/
theorem symmSignature_fromBlocks {M N : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} {B : Matrix (Fin N) (Fin
    N) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) : symmSignature (M + N) ((fromBlocks A 0 0
    B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) ((hA.fromBlocks conjTranspose_zero
    hB).submatrix finSumFinEquiv.symm) = symmSignature M A hA + symmSignature N B hB := by
  simp [signature_submatrix_equiv_self, signature_fromBlocks_zero]
/-- Metabolic vanishing of `symmSignature` for a `2N × 2N` off-diagonal symmetric block matrix. -/
theorem symmSignature_metabolic_zero (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) :
    symmSignature (N + N) ((fromBlocks 0 B Bᵀ 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      ((isHermitian_zero.fromBlocks (B := B) (by simp) isHermitian_zero).submatrix
        finSumFinEquiv.symm) = 0 := by
  rw [symmSignature_eq_matSig, signature_submatrix_equiv_self]
  let P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fromBlocks 1 0 0 (-1)
  have hsig := signature_congr (by simp [P, det_neg] : IsUnit P.det) (fromBlocks 0 B Bᵀ 0)
  rw [show P * fromBlocks 0 B Bᵀ 0 * Pᵀ = -fromBlocks 0 B Bᵀ 0 by
    simp [P, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg], signature_neg] at hsig
  omega
end SylvesterSignature

/-! ### Section 4: Lion--Vergne ternary Maslov index, Kashiwara--Wall form, and chain cocycle -/
section TernaryMaslovIndex
variable {W W₁ W₂ : Type*} [AddCommGroup W] [Module ℝ W]
  [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]

/-- Real symmetric matrices are Hermitian over `ℝ`. -/
theorem isHermitian_of_isSymm {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm) :
    S.IsHermitian := Matrix.ext fun i j ↦ by simpa using congrFun (congrFun hS i) j
/-- Lion--Vergne ternary quadratic form `Q(x₁, x₂, x₃) = ω(x₁, x₂) + ω(x₂, x₃) + ω(x₃, x₁)`. -/
def lionVergneForm (ω : BilinForm ℝ W) (L₁ L₂ L₃ : Submodule ℝ W) : QuadraticForm ℝ (L₁ × L₂ × L₃)
    :=
  let π₁ : (L₁ × L₂ × L₃) →ₗ[ℝ] W := L₁.subtype.comp (LinearMap.fst ℝ L₁ (L₂ × L₃))
  let π₂ : (L₁ × L₂ × L₃) →ₗ[ℝ] W :=
    L₂.subtype.comp ((LinearMap.fst ℝ L₂ L₃).comp (LinearMap.snd ℝ L₁ (L₂ × L₃)))
  let π₃ : (L₁ × L₂ × L₃) →ₗ[ℝ] W :=
    L₃.subtype.comp ((LinearMap.snd ℝ L₂ L₃).comp (LinearMap.snd ℝ L₁ (L₂ × L₃)))
  LinearMap.BilinMap.toQuadraticMap (ω.compl₁₂ π₁ π₂ + ω.compl₁₂ π₂ π₃ + ω.compl₁₂ π₃ π₁)
/-- Kashiwara--Wall zero-sum subspace `K(L₁, L₂, L₃) = {(x₁, x₂, x₃) : x₁ + x₂ + x₃ = 0}`. -/
def kashiwaraKernel (L₁ L₂ L₃ : Submodule ℝ W) : Submodule ℝ (L₁ × L₂ × L₃) :=
  LinearMap.ker (L₁.subtype.comp (LinearMap.fst ℝ L₁ (L₂ × L₃)) +
    L₂.subtype.comp ((LinearMap.fst ℝ L₂ L₃).comp (LinearMap.snd ℝ L₁ (L₂ × L₃))) +
    L₃.subtype.comp ((LinearMap.snd ℝ L₂ L₃).comp (LinearMap.snd ℝ L₁ (L₂ × L₃))))
/-- Kashiwara--Wall reduced quadratic form `(x₁, x₂, x₃) ↦ ω(x₂, x₁)` on `kashiwaraKernel`. -/
def kashiwaraForm (ω : BilinForm ℝ W) (L₁ L₂ L₃ : Submodule ℝ W) : QuadraticForm ℝ (kashiwaraKernel
    L₁ L₂ L₃) :=
  let ι := (kashiwaraKernel L₁ L₂ L₃).subtype
  LinearMap.BilinMap.toQuadraticMap (ω.compl₁₂
    (L₂.subtype.comp ((LinearMap.fst ℝ L₂ L₃).comp ((LinearMap.snd ℝ L₁ (L₂ × L₃)).comp ι)))
    (L₁.subtype.comp ((LinearMap.fst ℝ L₁ (L₂ × L₃)).comp ι)))
/-- The Lion--Vergne ternary Maslov index `τ_ω(L₁, L₂, L₃) ∈ ℤ`. -/
noncomputable def ternaryMaslov (ω : BilinForm ℝ W) (L₁ L₂ L₃ : Submodule ℝ W) : ℤ :=
  quadSignature (lionVergneForm ω L₁ L₂ L₃)
/-- Equivalence of Sylvester signatures between `lionVergneForm` and `kashiwaraForm`. -/
theorem ternaryMaslov_eq_kashiwara [FiniteDimensional ℝ W] {ω : BilinForm ℝ W} (hAlt : ω.IsAlt) (L₁
    L₂ : Submodule ℝ W) {L₃ : Submodule ℝ W} (hL₃ : IsLagrangian ω L₃) : ternaryMaslov ω L₁ L₂ L₃ =
    quadSignature (kashiwaraForm ω L₁ L₂ L₃) := by
  let V := L₁ × L₂ × L₃
  let eNeg : V ≃ₗ[ℝ] V := (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ (L₂ × L₃))
  let Q₁ : QuadraticForm ℝ V := (lionVergneForm ω L₁ L₂ L₃).comp eNeg.toLinearMap
  have hQ₁_sig : ternaryMaslov ω L₁ L₂ L₃ = quadSignature Q₁ :=
    (quadSignature_eq_of_equiv ⟨{ eNeg with map_app' := fun _ ↦ rfl }⟩).symm
  have hQ₁_app : ∀ p : V, Q₁ p = ω p.2.1 p.1 + ω ((p.1 : W) + p.2.1) p.2.2 := fun p ↦ by
    change ω (-(p.1 : W)) p.2.1 + ω p.2.1 p.2.2 + ω p.2.2 (-(p.1 : W)) = _
    simp only [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply]
    linarith [hAlt.neg_eq p.1 p.2.1, hAlt.neg_eq p.2.2 p.1]
  let N₀ := LinearMap.range ((LinearMap.inr ℝ L₁ (L₂ × L₃)).comp (LinearMap.inr ℝ L₂ L₃))
  have hN₀_iso : Q₁.IsTotallyIsotropic N₀ := by
    rw [isTotallyIsotropic_iff]
    rintro p ⟨z₃, rfl⟩
    simp [hQ₁_app]
  let M : Submodule ℝ V := LinearMap.BilinForm.orthogonal Q₁.polarBilin N₀
  have hpol₃ : ∀ (z₃ : L₃) (p : V),
      (Q₁.polarBilin ((0 : L₁), ((0 : L₂), z₃))) p = ω ((p.1 : W) + p.2.1) z₃ := fun z₃ p ↦ by
    rw [polarBilin_apply_apply, polar, show ((0 : L₁), ((0 : L₂), z₃)) + p =
      (p.1, (p.2.1, z₃ + p.2.2)) from Prod.ext (zero_add _) (Prod.ext (zero_add _) rfl)]
    simp only [hQ₁_app, Submodule.coe_add, Submodule.coe_zero, add_zero, map_zero,
      LinearMap.zero_apply, map_add, LinearMap.add_apply]
    ring
  have hM_mem : ∀ p : V, p ∈ M ↔ (p.1 : W) + p.2.1 ∈ L₃ := fun p ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun hp ↦ (SetLike.ext_iff.mp hL₃ _).mpr
      (LinearMap.BilinForm.mem_orthogonal_iff.mpr fun z hz ↦ ?_), fun hp₃ ↦ ?_⟩
    · have hpol := hp ((0 : L₁), ((0 : L₂), ⟨z, hz⟩)) ⟨⟨z, hz⟩, rfl⟩
      linarith [hpol₃ ⟨z, hz⟩ p ▸ hpol, hAlt.neg_eq ((p.1 : W) + p.2.1) z]
    · rintro _ ⟨z₃, rfl⟩
      exact (hpol₃ z₃ p).trans (hL₃.isIsotropic _ hp₃ _ z₃.2)
  let eSplit : M ≃ₗ[ℝ] (kashiwaraKernel L₁ L₂ L₃ × L₃) :=
    { toFun := fun p ↦ (⟨(p.1.1, (p.1.2.1,
        ⟨-((p.1.1 : W) + p.1.2.1), L₃.neg_mem ((hM_mem p.1).mp p.2)⟩)),
        by simp [kashiwaraKernel]⟩, p.1.2.2)
      invFun := fun q ↦ ⟨(q.1.1.1, (q.1.1.2.1, q.2)), (hM_mem _).mpr (by
        have hk : (q.1.1.1 : W) + q.1.1.2.1 + q.1.1.2.2 = 0 := q.1.2
        exact eq_neg_of_add_eq_zero_left hk ▸ L₃.neg_mem q.1.1.2.2.2)⟩
      map_add' := fun p₁ p₂ ↦ Prod.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext (by
        change -(((p₁.1.1 : W) + p₂.1.1) + (p₁.1.2.1 + p₂.1.2.1)) =
          -((p₁.1.1 : W) + p₁.1.2.1) + -((p₂.1.1 : W) + p₂.1.2.1)
        abel))))) rfl
      map_smul' := fun c p ↦ Prod.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext (by
        change -(c • (p.1.1 : W) + c • (p.1.2.1 : W)) = c • -((p.1.1 : W) + p.1.2.1)
        rw [← smul_add, smul_neg]))))) rfl
      left_inv := fun p ↦ Subtype.ext (Eq.refl p.1)
      right_inv := fun q ↦ Prod.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext
        (add_eq_zero_iff_neg_eq.mp q.1.2))))) rfl }
  have hequiv : (Q₁.restrict M).Equivalent
      ((kashiwaraForm ω L₁ L₂ L₃).prod (0 : QuadraticForm ℝ L₃)) := by
    refine ⟨{ eSplit with map_app' := fun p ↦ ?_ }⟩
    change ω p.1.2.1 p.1.1 + 0 = Q₁ p.1
    rw [hQ₁_app, hL₃.isIsotropic _ ((hM_mem p.1).mp p.2) _ p.1.2.2.2, add_zero]
  have hneg := quadSignature_neg (0 : QuadraticForm ℝ L₃)
  rw [neg_zero] at hneg
  rw [hQ₁_sig, ← quadSignature_restrict_orthog Q₁ N₀ hN₀_iso, quadSignature_eq_of_equiv hequiv,
    quadSignature_prod]
  omega
/-- Antisymmetry of `ternaryMaslov` under swapping the first two subspaces. -/
theorem ternaryMaslov_swap₁₂ {ω : BilinForm ℝ W} (hAlt : ω.IsAlt) (L₁ L₂ L₃ : Submodule ℝ W) :
    ternaryMaslov ω L₂ L₁ L₃ = -ternaryMaslov ω L₁ L₂ L₃ := by
  let e : (L₂ × L₁ × L₃) ≃ₗ[ℝ] (L₁ × L₂ × L₃) :=
    { toFun := fun p ↦ (p.2.1, (p.1, p.2.2)), invFun := fun p ↦ (p.2.1, (p.1, p.2.2))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Eq.refl p, right_inv := fun p ↦ Eq.refl p }
  have heq : (lionVergneForm ω L₂ L₁ L₃).Equivalent (-lionVergneForm ω L₁ L₂ L₃) := by
    refine ⟨{ e with map_app' := fun p ↦ ?_ }⟩
    change -(ω p.2.1 p.1 + ω p.1 p.2.2 + ω p.2.2 p.2.1) = ω p.1 p.2.1 + ω p.2.1 p.2.2 + ω p.2.2 p.1
    linarith [hAlt.neg_eq p.2.1 p.1, hAlt.neg_eq p.1 p.2.2, hAlt.neg_eq p.2.2 p.2.1]
  rw [ternaryMaslov, ternaryMaslov, quadSignature_eq_of_equiv heq, quadSignature_neg]
/-- Cyclic permutation invariance of `ternaryMaslov`. -/
theorem ternaryMaslov_cyclic (ω : BilinForm ℝ W) (L₁ L₂ L₃ : Submodule ℝ W) : ternaryMaslov ω L₂ L₃
    L₁ = ternaryMaslov ω L₁ L₂ L₃ := by
  let e : (L₂ × L₃ × L₁) ≃ₗ[ℝ] (L₁ × L₂ × L₃) :=
    { toFun := fun p ↦ (p.2.2, (p.1, p.2.1)), invFun := fun p ↦ (p.2.1, (p.2.2, p.1))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Eq.refl p, right_inv := fun p ↦ Eq.refl p }
  refine quadSignature_eq_of_equiv ⟨{ e with map_app' := fun p ↦ ?_ }⟩
  change ω p.2.2 p.1 + ω p.1 p.2.1 + ω p.2.1 p.2.2 = ω p.1 p.2.1 + ω p.2.1 p.2.2 + ω p.2.2 p.1
  ring
/-- Antisymmetry of `ternaryMaslov` under swapping the second and third or first and third slots. -/
theorem ternaryMaslov_swap_other {ω : BilinForm ℝ W} (hAlt : ω.IsAlt) (L₁ L₂ L₃ : Submodule ℝ W) :
    ternaryMaslov ω L₁ L₃ L₂ = -ternaryMaslov ω L₁ L₂ L₃ ∧ ternaryMaslov ω L₃ L₂ L₁ =
    -ternaryMaslov ω L₁ L₂ L₃ :=
  ⟨by rw [ternaryMaslov_cyclic ω L₂ L₁ L₃, ternaryMaslov_swap₁₂ hAlt L₁ L₂ L₃],
   by rw [← ternaryMaslov_cyclic ω L₃ L₂ L₁, ternaryMaslov_swap₁₂ hAlt L₁ L₂ L₃]⟩
/-- Vanishing of `ternaryMaslov` whenever any two argument subspaces coincide. -/
theorem ternaryMaslov_self {ω : BilinForm ℝ W} (hAlt : ω.IsAlt) (L L₁ L₂ L₃ : Submodule ℝ W) :
    ternaryMaslov ω L L L₃ = 0 ∧ ternaryMaslov ω L₁ L L = 0 ∧ ternaryMaslov ω L L₂ L = 0 :=
  ⟨by linarith [ternaryMaslov_swap₁₂ hAlt L L L₃],
   by linarith [(ternaryMaslov_swap_other hAlt L₁ L L).1],
   by linarith [(ternaryMaslov_swap_other hAlt L L₂ L).2]⟩
/-- Negating the bilinear pairing negates `ternaryMaslov`. -/
@[scoped simp] theorem ternaryMaslov_neg_form (ω : BilinForm ℝ W) (L₁ L₂ L₃ : Submodule ℝ W) :
    ternaryMaslov (-ω) L₁ L₂ L₃ = -ternaryMaslov ω L₁ L₂ L₃ := by
  rw [ternaryMaslov, ternaryMaslov, show lionVergneForm (-ω) L₁ L₂ L₃ = -lionVergneForm ω L₁ L₂ L₃
    from QuadraticMap.ext fun p ↦ by
      change -(ω p.1 p.2.1) + -(ω p.2.1 p.2.2) + -(ω p.2.2 p.1) =
        -(ω p.1 p.2.1 + ω p.2.1 p.2.2 + ω p.2.2 p.1)
      ring, quadSignature_neg]
/-- Exact symplectic invariance of `ternaryMaslov` under every symplectomorphism `g`. -/
theorem ternaryMaslov_symplecticAct {ω : BilinForm ℝ W} {g : W ≃ₗ[ℝ] W} (hg : IsSymplectomorphism ω
    g) (L₁ L₂ L₃ : Submodule ℝ W) : ternaryMaslov ω (symplecticAct g L₁) (symplecticAct g L₂)
    (symplecticAct g L₃) = ternaryMaslov ω L₁ L₂ L₃ := by
  let e := (g.submoduleMap L₁).prodCongr ((g.submoduleMap L₂).prodCongr (g.submoduleMap L₃))
  refine (quadSignature_eq_of_equiv ⟨{ e with map_app' := fun p ↦ ?_ }⟩).symm
  change ω (g p.1) (g p.2.1) + ω (g p.2.1) (g p.2.2) + ω (g p.2.2) (g p.1) =
    ω p.1 p.2.1 + ω p.2.1 p.2.2 + ω p.2.2 p.1
  rw [hg, hg, hg]
/-- Orthogonal symplectic direct-sum additivity of `ternaryMaslov`. -/
theorem ternaryMaslov_symplecticProd [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂] (ω₁ :
    BilinForm ℝ W₁) (ω₂ : BilinForm ℝ W₂) (L₁ L₂ L₃ : Submodule ℝ W₁) (L₁' L₂' L₃' : Submodule ℝ
    W₂) : ternaryMaslov (symplecticProd ω₁ ω₂) (L₁.prod L₁') (L₂.prod L₂') (L₃.prod L₃') =
    ternaryMaslov ω₁ L₁ L₂ L₃ + ternaryMaslov ω₂ L₁' L₂' L₃' := by
  let e : ((L₁.prod L₁') × (L₂.prod L₂') × (L₃.prod L₃')) ≃ₗ[ℝ]
      ((L₁ × L₂ × L₃) × (L₁' × L₂' × L₃')) :=
    { toFun := fun p ↦ (((⟨p.1.1.1, p.1.2.1⟩, (⟨p.2.1.1.1, p.2.1.2.1⟩, ⟨p.2.2.1.1, p.2.2.2.1⟩))),
        ((⟨p.1.1.2, p.1.2.2⟩, (⟨p.2.1.1.2, p.2.1.2.2⟩, ⟨p.2.2.1.2, p.2.2.2.2⟩))))
      invFun := fun q ↦ (⟨(q.1.1.1, q.2.1.1), ⟨q.1.1.2, q.2.1.2⟩⟩, (⟨(q.1.2.1.1, q.2.2.1.1),
        ⟨q.1.2.1.2, q.2.2.1.2⟩⟩, ⟨(q.1.2.2.1, q.2.2.2.1), ⟨q.1.2.2.2, q.2.2.2.2⟩⟩))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun p ↦ Eq.refl p, right_inv := fun q ↦ Eq.refl q }
  have heq : (lionVergneForm (symplecticProd ω₁ ω₂) (L₁.prod L₁') (L₂.prod L₂')
      (L₃.prod L₃')).Equivalent
      ((lionVergneForm ω₁ L₁ L₂ L₃).prod (lionVergneForm ω₂ L₁' L₂' L₃')) := by
    refine ⟨{ e with map_app' := fun p ↦ ?_ }⟩
    change (ω₁ p.1.1.1 p.2.1.1.1 + ω₁ p.2.1.1.1 p.2.2.1.1 + ω₁ p.2.2.1.1 p.1.1.1) +
        (ω₂ p.1.1.2 p.2.1.1.2 + ω₂ p.2.1.1.2 p.2.2.1.2 + ω₂ p.2.2.1.2 p.1.1.2) =
      (ω₁ p.1.1.1 p.2.1.1.1 + ω₂ p.1.1.2 p.2.1.1.2) + (ω₁ p.2.1.1.1 p.2.2.1.1 +
        ω₂ p.2.1.1.2 p.2.2.1.2) + (ω₁ p.2.2.1.1 p.1.1.1 + ω₂ p.2.2.1.2 p.1.1.2)
    ring
  rw [ternaryMaslov, ternaryMaslov, ternaryMaslov, quadSignature_eq_of_equiv heq,
    quadSignature_prod]
private theorem symm_dotProduct_mulVec {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) (x y :
    Fin N → ℝ) : dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
  rw [dotProduct_comm, ← vecMul_transpose, ← dotProduct_mulVec, hM.eq]
private theorem stdSymplectic_graph_pair {N : ℕ} {S₁ : Matrix (Fin N) (Fin N) ℝ} (hS₁ : S₁.IsSymm)
    (S₂ : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) : stdSymplecticForm N (x, S₁ *ᵥ x) (y, S₂ *ᵥ
    y) = dotProduct x ((S₂ - S₁) *ᵥ y) := by
  rw [stdSymplecticForm_apply, dotProduct_comm (S₁ *ᵥ x) y, symm_dotProduct_mulVec hS₁ y x,
    ← dotProduct_sub, ← sub_mulVec]
/-- Explicit graph-Lagrangian Maslov index `τ(L_∞, L_{S₁}, L_{S₂}) = sgn(S₂ - S₁)`. -/
theorem ternaryMaslov_vertical_graph (N : ℕ) {S₁ S₂ : Matrix (Fin N) (Fin N) ℝ} (hS₁ : S₁.IsSymm)
    (hS₂ : S₂.IsSymm) : ternaryMaslov (stdSymplecticForm N) (verticalLagrangian N) (symmGraph N S₁)
    (symmGraph N S₂) = symmSignature N (S₂ - S₁) (isHermitian_of_isSymm (hS₂.sub hS₁)) := by
  let H : QuadraticForm ℝ ((Fin N → ℝ) × (Fin N → ℝ)) := LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂ ℝ (fun p q : (Fin N → ℝ) × (Fin N → ℝ) ↦ dotProduct p.1 q.2)
      (fun p₁ p₂ q ↦ add_dotProduct p₁.1 p₂.1 q.2) (fun c p q ↦ smul_dotProduct c p.1 q.2)
      (fun p q₁ q₂ ↦ dotProduct_add p.1 q₁.2 q₂.2) (fun c p q ↦ dotProduct_smul c p.1 q.2))
  have hH_sig : quadSignature H = 0 := by
    have h₁ : H.IsTotallyIsotropic (LinearMap.range (LinearMap.inl ℝ _ _)) :=
      isTotallyIsotropic_iff.mpr fun _ ⟨x, hx⟩ ↦ hx ▸ dotProduct_zero x
    have h₂ : H.IsTotallyIsotropic (LinearMap.range (LinearMap.inr ℝ _ _)) :=
      isTotallyIsotropic_iff.mpr fun _ ⟨y, hy⟩ ↦ hy ▸ zero_dotProduct y
    rw [quadSignature,
      QuadraticForm.sigNeg_eq_sigPos_of_isCompl H LinearMap.isCompl_range_inl_inr h₁ h₂, sub_self]
  let eVert : (Fin N → ℝ) ≃ₗ[ℝ] verticalLagrangian N :=
    { toFun := fun y ↦ ⟨(0, y), rfl⟩, invFun := fun p ↦ p.1.2
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun c _ ↦ Subtype.ext (Prod.ext (smul_zero c).symm rfl)
      left_inv := fun y ↦ Eq.refl y, right_inv := fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl) }
  let eCoord : (((Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ)) ≃ₗ[ℝ]
      ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    { toFun := fun q ↦ (q.1.1 + (S₂ - S₁) *ᵥ q.2, (q.2 - q.1.2, q.2))
      invFun := fun r ↦ ((r.1 - (S₂ - S₁) *ᵥ r.2.2, r.2.2 - r.2.1), r.2.2)
      map_add' := fun _ _ ↦ Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, mulVec_add, add_add_add_comm])
        (Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, add_sub_add_comm]) rfl)
      map_smul' := fun _ _ ↦ Prod.ext
        (by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_add])
        (Prod.ext (by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_sub]) rfl)
      left_inv := fun _ ↦ Prod.ext (Prod.ext (by module) (by module)) rfl
      right_inv := fun _ ↦ Prod.ext (by module) (Prod.ext (by module) rfl) }
  let e := eCoord.trans (eVert.prodCongr ((symmGraphEquiv N S₁).prodCongr (symmGraphEquiv N S₂)))
  have heq : (H.prod (S₂ - S₁).toQuadraticForm').Equivalent
      (lionVergneForm (stdSymplecticForm N) (verticalLagrangian N) (symmGraph N S₁)
        (symmGraph N S₂)) := by
    refine ⟨{ e with map_app' := fun q ↦ ?_ }⟩
    simp only [QuadraticMap.prod_apply, Matrix.toQuadraticForm'_apply]
    change stdSymplecticForm N (0, q.1.1 + (S₂ - S₁) *ᵥ q.2) (q.2 - q.1.2, S₁ *ᵥ (q.2 - q.1.2)) +
        stdSymplecticForm N (q.2 - q.1.2, S₁ *ᵥ (q.2 - q.1.2)) (q.2, S₂ *ᵥ q.2) +
          stdSymplecticForm N (q.2, S₂ *ᵥ q.2) (0, q.1.1 + (S₂ - S₁) *ᵥ q.2) =
      dotProduct q.1.1 q.1.2 + dotProduct q.2 ((S₂ - S₁) *ᵥ q.2)
    have hS₁v : dotProduct (S₁ *ᵥ (q.2 - q.1.2)) q.2 = dotProduct (q.2 - q.1.2) (S₁ *ᵥ q.2) := by
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hS₁.eq]
    simp only [stdSymplecticForm_apply, zero_dotProduct, dotProduct_zero, zero_sub, sub_zero, hS₁v,
      sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, Matrix.sub_mulVec]
    rw [dotProduct_comm (S₂ *ᵥ q.2) q.2, dotProduct_comm (S₁ *ᵥ q.2) q.2,
      dotProduct_comm (S₂ *ᵥ q.2) q.1.2, dotProduct_comm (S₁ *ᵥ q.2) q.1.2,
      dotProduct_comm q.2 q.1.1]
    ring
  rw [ternaryMaslov, ← quadSignature_eq_of_equiv heq, quadSignature_prod, hH_sig, zero_add,
    symmSignature_eq_matSig, Matrix.signature_def, quadSignature]
/-- Three-term signature formula for `ternaryMaslov` on graph Lagrangians (Prop. 1.5.6). -/
theorem ternaryMaslov_symmGraph (N : ℕ) {S₁ S₂ S₃ : Matrix (Fin N) (Fin N) ℝ} (hS₁ : S₁.IsSymm)
    (hS₂ : S₂.IsSymm) (hS₃ : S₃.IsSymm) : ternaryMaslov (stdSymplecticForm N) (symmGraph N S₁)
    (symmGraph N S₂) (symmGraph N S₃) = symmSignature N (S₂ - S₁) (isHermitian_of_isSymm (hS₂.sub
    hS₁)) + symmSignature N (S₃ - S₂) (isHermitian_of_isSymm (hS₃.sub hS₂)) + symmSignature N (S₁ -
    S₃) (isHermitian_of_isSymm (hS₁.sub hS₃)) := by
  let eCoord : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) ≃ₗ[ℝ]
      ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
    { toFun := fun v ↦ (v.1 + v.2.2, (v.1 - v.2.1, v.2.2 - v.2.1))
      invFun := fun p ↦ ((1 / 2 : ℝ) • (p.1 + p.2.1 - p.2.2),
        ((1 / 2 : ℝ) • (p.1 - p.2.1 - p.2.2), (1 / 2 : ℝ) • (p.1 - p.2.1 + p.2.2)))
      map_add' := fun v w ↦ Prod.ext (add_add_add_comm v.1 w.1 v.2.2 w.2.2) (Prod.ext
        (add_sub_add_comm v.1 w.1 v.2.1 w.2.1) (add_sub_add_comm v.2.2 w.2.2 v.2.1 w.2.1))
      map_smul' := fun c v ↦ Prod.ext (smul_add c v.1 v.2.2).symm
        (Prod.ext (smul_sub c v.1 v.2.1).symm (smul_sub c v.2.2 v.2.1).symm)
      left_inv := fun _ ↦ Prod.ext (by module) (Prod.ext (by module) (by module))
      right_inv := fun _ ↦ Prod.ext (by module) (Prod.ext (by module) (by module)) }
  let e := eCoord.trans ((symmGraphEquiv N S₁).prodCongr
    ((symmGraphEquiv N S₂).prodCongr (symmGraphEquiv N S₃)))
  have heq : ((S₂ - S₁).toQuadraticForm'.prod
      ((S₃ - S₂).toQuadraticForm'.prod (S₁ - S₃).toQuadraticForm')).Equivalent
      (lionVergneForm (stdSymplecticForm N) (symmGraph N S₁) (symmGraph N S₂)
        (symmGraph N S₃)) := by
    refine ⟨{ e with map_app' := fun v ↦ ?_ }⟩
    have hS₁S₃ : S₁ - S₃ = -(S₂ - S₁) - (S₃ - S₂) := Matrix.ext fun i j ↦ by
      simp only [Matrix.sub_apply, Matrix.neg_apply]
      ring
    simp only [QuadraticMap.prod_apply, Matrix.toQuadraticForm'_apply]
    change stdSymplecticForm N (v.1 + v.2.2, S₁ *ᵥ (v.1 + v.2.2))
          (v.1 - v.2.1, S₂ *ᵥ (v.1 - v.2.1)) +
        stdSymplecticForm N (v.1 - v.2.1, S₂ *ᵥ (v.1 - v.2.1))
          (v.2.2 - v.2.1, S₃ *ᵥ (v.2.2 - v.2.1)) +
        stdSymplecticForm N (v.2.2 - v.2.1, S₃ *ᵥ (v.2.2 - v.2.1))
          (v.1 + v.2.2, S₁ *ᵥ (v.1 + v.2.2)) = dotProduct v.1 ((S₂ - S₁) *ᵥ v.1) +
      (dotProduct v.2.1 ((S₃ - S₂) *ᵥ v.2.1) + dotProduct v.2.2 ((S₁ - S₃) *ᵥ v.2.2))
    rw [stdSymplectic_graph_pair hS₁ S₂, stdSymplectic_graph_pair hS₂ S₃,
      stdSymplectic_graph_pair hS₃ S₁, hS₁S₃]
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub, dotProduct_neg, Matrix.mulVec_add, Matrix.mulVec_sub]
    rw [symm_dotProduct_mulVec hS₁ v.2.1 v.1, symm_dotProduct_mulVec hS₁ v.2.2 v.2.1,
      symm_dotProduct_mulVec hS₂ v.2.2 v.1, symm_dotProduct_mulVec hS₂ v.2.1 v.1,
      symm_dotProduct_mulVec hS₂ v.2.2 v.2.1, symm_dotProduct_mulVec hS₃ v.2.2 v.1,
      symm_dotProduct_mulVec hS₃ v.2.1 v.1]
    ring
  rw [ternaryMaslov, ← quadSignature_eq_of_equiv heq, quadSignature_prod, quadSignature_prod,
    symmSignature_eq_matSig, symmSignature_eq_matSig, symmSignature_eq_matSig,
    Matrix.signature_def, Matrix.signature_def, Matrix.signature_def,
    quadSignature, quadSignature, quadSignature, add_assoc]
/-- Schur-complement Gram matrix `(S₃ - S₁) * (S₂ - S₁)⁻¹ * (S₃ - S₂)`. -/
noncomputable def schurMaslovMat (N : ℕ) (S₁ S₂ S₃ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := (S₃ - S₁) * (S₂ - S₁)⁻¹ * (S₃ - S₂)
private theorem schurMaslovMat_eq {N : ℕ} {S₁ S₂ S₃ : Matrix (Fin N) (Fin N) ℝ} (h12 : IsUnit (S₂ -
    S₁).det) : schurMaslovMat N S₁ S₂ S₃ = (S₃ - S₂) * (S₂ - S₁)⁻¹ * (S₃ - S₂) + (S₃ - S₂) := by
  rw [schurMaslovMat, show S₃ - S₁ = (S₃ - S₂) + (S₂ - S₁) from Matrix.ext fun i j ↦ by
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring, add_mul, mul_nonsing_inv (S₂ - S₁) h12, add_mul, one_mul]
/-- Symmetry of `schurMaslovMat N S₁ S₂ S₃` under symmetric inputs and `IsUnit (S₂ - S₁).det`. -/
theorem isSymm_schurMaslovMat {N : ℕ} {S₁ S₂ S₃ : Matrix (Fin N) (Fin N) ℝ} (hS₁ : S₁.IsSymm) (hS₂
    : S₂.IsSymm) (hS₃ : S₃.IsSymm) (h12 : IsUnit (S₂ - S₁).det) : (schurMaslovMat N S₁ S₂
    S₃).IsSymm := by
  rw [IsSymm, schurMaslovMat_eq h12, transpose_add, transpose_mul, transpose_mul,
    transpose_nonsing_inv, (hS₃.sub hS₂).eq, (hS₂.sub hS₁).eq, Matrix.mul_assoc]
/-- Schur-complement signature formula for `ternaryMaslov` when `IsUnit (S₂ - S₁).det`. -/
theorem ternaryMaslov_eq_schurSig {N : ℕ} {S₁ S₂ S₃ : Matrix (Fin N) (Fin N) ℝ} (hS₁ : S₁.IsSymm)
    (hS₂ : S₂.IsSymm) (hS₃ : S₃.IsSymm) (h12 : IsUnit (S₂ - S₁).det) : ternaryMaslov
    (stdSymplecticForm N) (symmGraph N S₁) (symmGraph N S₂) (symmGraph N S₃) = symmSignature N
    (schurMaslovMat N S₁ S₂ S₃) (isHermitian_of_isSymm (isSymm_schurMaslovMat hS₁ hS₂ hS₃ h12)) :=
    by
  simp only [ternaryMaslov_symmGraph N hS₁ hS₂ hS₃, symmSignature_eq_matSig]
  let A := S₂ - S₁
  let B := S₃ - S₂
  let K : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fromBlocks (-A) B B B
  let Q₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fromBlocks 1 0 (B * A⁻¹) 1
  let Q₂ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fromBlocks 1 (-1) 0 1
  have hAinvT : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, (hS₂.sub hS₁).eq]
  have hBT : Bᵀ = B := (hS₃.sub hS₂).eq
  have hc₁ : Q₁ * K * Q₁ᵀ = fromBlocks (-A) 0 0 (schurMaslovMat N S₁ S₂ S₃) := by
    simp only [Q₁, K, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      transpose_mul, hAinvT, hBT, one_mul, mul_one, zero_mul, mul_zero, add_zero, mul_neg, neg_mul]
    rw [show B * A⁻¹ * A = B by rw [Matrix.mul_assoc, nonsing_inv_mul A h12, mul_one],
      show A * (A⁻¹ * B) = B by rw [← Matrix.mul_assoc, mul_nonsing_inv A h12, one_mul],
      neg_add_cancel, zero_mul, zero_add, ← schurMaslovMat_eq h12]
  have hc₂ : Q₂ * K * Q₂ᵀ = fromBlocks (S₁ - S₃) 0 0 B := by
    simp only [Q₂, K, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      transpose_neg, one_mul, mul_one, zero_mul, mul_zero, neg_mul, mul_neg, zero_add]
    rw [neg_zero, zero_add, add_neg_cancel, neg_zero, add_zero, show -A + -B = S₁ - S₃ from
      Matrix.ext fun i j ↦ by
        simp only [A, B, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]
        ring]
  have hs₁ := signature_congr (by simp [Q₁] : IsUnit Q₁.det) K
  have hs₂ := signature_congr (by simp [Q₂] : IsUnit Q₂.det) K
  rw [hc₁, signature_fromBlocks_zero, signature_neg] at hs₁
  rw [hc₂, signature_fromBlocks_zero] at hs₂
  dsimp only [A, B] at hs₁ hs₂
  omega
private theorem exists_darboux_symplectic [FiniteDimensional ℝ W] {ω : BilinForm ℝ W} (hω :
    IsSymplecticForm ω) {M : Submodule ℝ W} (hM : IsLagrangian ω M) : ∃ g : ((Fin (finrank ℝ M) →
    ℝ) × (Fin (finrank ℝ M) → ℝ)) ≃ₗ[ℝ] W, (∀ p q, ω (g p) (g q) = stdSymplecticForm (finrank ℝ M)
    p q) ∧ (verticalLagrangian (finrank ℝ M)).map g.toLinearMap = M := by
  let N := finrank ℝ M
  obtain ⟨b, hbJ, hbinl⟩ := hω.1.exists_basis_toMatrix_eq_J_inl_eq hω.2 (Module.finBasis ℝ M) hM
  let eSwap := (LinearEquiv.prodComm ℝ (Fin N → ℝ) (Fin N → ℝ)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin N) ℝ ℝ).symm
  refine ⟨eSwap.trans b.equivFun.symm, fun p q ↦ ?_, Submodule.eq_of_le_of_finrank_eq ?_
    (by rw [LinearEquiv.finrank_map_eq, finrank_verticalLagrangian])⟩
  · have hJ : ∀ i j, ω (b i) (b j) = J (Fin N) ℝ i j := fun i j ↦ by
      rw [← LinearMap.BilinForm.toMatrix_apply, hbJ]
    change ω (b.equivFun.symm (Sum.elim p.2 p.1)) (b.equivFun.symm (Sum.elim q.2 q.1)) = _
    rw [b.equivFun_symm_apply, b.equivFun_symm_apply]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, LinearMap.add_apply,
      map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hJ, J,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, mul_zero, sum_const_zero, zero_add,
      add_zero, mul_neg, mul_ite, mul_one, sum_neg_distrib, sum_ite_eq', mem_univ, ite_true,
      stdSymplecticForm_apply, dotProduct]
    rw [sum_congr rfl fun x _ ↦ mul_comm (q.2 x) (p.1 x),
      sum_congr rfl fun x _ ↦ mul_comm (q.1 x) (p.2 x)]
    ring
  · rintro _ ⟨p, hp, rfl⟩
    have hp1 : p.1 = 0 := hp
    change b.equivFun.symm (Sum.elim p.2 p.1) ∈ M
    rw [b.equivFun_symm_apply, Fintype.sum_sum_type, hp1]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, sum_const_zero, add_zero,
      hbinl]
    exact Submodule.sum_mem M fun i _ ↦ M.smul_mem _ (Module.finBasis ℝ M i).2
private theorem exists_symmGraph_of_compl (N : ℕ) {L : Submodule ℝ ((Fin N → ℝ) × (Fin N → ℝ))} (hL
    :
    IsLagrangian (stdSymplecticForm N) L) (hC : IsCompl (verticalLagrangian N) L) : ∃ S : Matrix
    (Fin N) (Fin N) ℝ, S.IsSymm ∧ L = symmGraph N S := by
  have hex : ∀ j : Fin N, ∃ y : Fin N → ℝ, (Pi.single j 1, y) ∈ L := fun j ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hC.sup_eq_top.symm ▸ Submodule.mem_top :
      ((Pi.single j (1 : ℝ), (0 : Fin N → ℝ))) ∈ verticalLagrangian N ⊔ L)
    have hu0 : u.1 = 0 := hu
    have hv₁ : v.1 = Pi.single j 1 := by simpa [hu0] using congrArg Prod.fst huv
    exact ⟨v.2, (Prod.ext hv₁ rfl : v = (Pi.single j 1, v.2)) ▸ hv⟩
  let S : Matrix (Fin N) (Fin N) ℝ := of fun i j ↦ (hex j).choose i
  have hle : symmGraph N S ≤ L := fun p hp ↦ by
    have hdecomp : p = ∑ j : Fin N, p.1 j • (Pi.single j 1, (hex j).choose) :=
      Prod.ext (funext fun i ↦ by simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
        (funext fun i ↦ by
          rw [← (mem_symmGraph_iff N S p).mp hp]
          simp only [S, mulVec, dotProduct, Prod.snd_sum, Finset.sum_apply, Matrix.of_apply]
          exact sum_congr rfl fun _ _ ↦ mul_comm _ _)
    exact hdecomp ▸ Submodule.sum_mem L fun j _ ↦ L.smul_mem (p.1 j) (hex j).choose_spec
  have hdL := (hL.two_mul_finrank (isSymplecticForm_std N)).trans (finrank_stdSymplectic N)
  have heq : symmGraph N S = L := Submodule.eq_of_le_of_finrank_eq hle
    (by linarith [finrank_symmGraph N S])
  exact ⟨S, (isLagrangian_symmGraph_iff N S).mp (heq.symm ▸ hL), heq.symm⟩
private def weightedDiag (N k : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  diagonal fun i : Fin N ↦ (k : ℝ) * ((i : ℕ) + 1)
private theorem card_bad_weightedDiag_le (N M : ℕ) {L : Submodule ℝ ((Fin N → ℝ) × (Fin N → ℝ))}
    (hIso : IsIsotropic (stdSymplecticForm N) L) {S : Finset (Fin M)} (hS : ∀ k ∈ S, symmGraph N
    (weightedDiag N k.1) ⊓ L ≠ ⊥) : S.card ≤ N := by
  have hex : ∀ k : S, ∃ x : Fin N → ℝ, x ≠ 0 ∧ (x, weightedDiag N k.1.1 *ᵥ x) ∈ L := fun k ↦ by
    obtain ⟨p, ⟨hpG, hpL⟩, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hS k.1 k.2)
    have hpG' := (mem_symmGraph_iff N _ p).mp hpG
    refine ⟨p.1, fun hz ↦ ?_,
      (Prod.ext rfl hpG' : (p.1, weightedDiag N k.1.1 *ᵥ p.1) = p).symm ▸ hpL⟩
    have hp2 : p.2 = 0 := by rw [← hpG', hz, mulVec_zero]
    exact hp0 (Prod.ext hz hp2)
  let v : S → (Fin N → ℝ) := fun k ↦ (hex k).choose
  have hvL : ∀ k : S, (v k, weightedDiag N k.1.1 *ᵥ v k) ∈ L := fun k ↦ (hex k).choose_spec.2
  have horth : ∀ j k : S, j ≠ k → (∑ i : Fin N, (((i : ℕ) : ℝ) + 1) * v j i * v k i) = 0 :=
    fun j k hjk ↦ by
      have hp := hIso _ (hvL j) _ (hvL k)
      simp only [stdSymplecticForm_apply, weightedDiag, mulVec_diagonal, dotProduct] at hp
      have hsum : ((k.1.1 : ℝ) - j.1.1) * ∑ i : Fin N, (((i : ℕ) : ℝ) + 1) * v j i * v k i = 0 := by
        rw [mul_sum, ← hp, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      refine (mul_eq_zero.mp hsum).resolve_left fun hsub ↦ hjk (Subtype.ext (Fin.ext ?_))
      exact_mod_cast (sub_eq_zero.mp hsub).symm
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have hpair : (∑ k : S, c k * ∑ i : Fin N, (((i : ℕ) : ℝ) + 1) * v k i * v j i) = 0 := by
      have hswap : (∑ k : S, c k * ∑ i : Fin N, (((i : ℕ) : ℝ) + 1) * v k i * v j i) =
          ∑ i : Fin N, (((i : ℕ) : ℝ) + 1) * (∑ k : S, c k • v k) i * v j i := by
        simp_rw [mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      rw [hswap, hc]
      simp
    rw [sum_eq_single j (fun k _ hkj ↦ by rw [horth k j hkj, mul_zero])
      (fun hnot ↦ absurd (mem_univ j) hnot), mul_eq_zero] at hpair
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hex j).choose_spec.1
    refine hpair.resolve_right (sum_pos' (fun i _ ↦ ?_) ⟨i₀, mem_univ i₀, ?_⟩).ne'
    · have hw : 0 ≤ ((i : ℕ) : ℝ) + 1 := by positivity
      nlinarith [sq_nonneg (v j i)]
    · have hw : 0 < ((i₀ : ℕ) : ℝ) + 1 := by positivity
      nlinarith [mul_self_pos.mpr hi₀]
  have hcard := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fin_fun] at hcard
private theorem exists_simultaneous_symmGraph {m : ℕ} [NeZero m] [FiniteDimensional ℝ W] {ω :
    BilinForm ℝ W} (hω : IsSymplecticForm ω) {L : Fin m → Submodule ℝ W} (hL : ∀ i, IsLagrangian ω
    (L i)) : ∃ (K : ℕ) (φ : ((Fin K → ℝ) × (Fin K → ℝ)) ≃ₗ[ℝ] W) (S : Fin m → Matrix (Fin K) (Fin
    K) ℝ), K = finrank ℝ (L 0) ∧ (∀ p q, ω (φ p) (φ q) = stdSymplecticForm K p q) ∧ ∀ i, (S
    i).IsSymm ∧ (L i).map φ.symm.toLinearMap = symmGraph K (S i) := by
  classical
  have hpull_lag : ∀ {K : ℕ} {ψ : ((Fin K → ℝ) × (Fin K → ℝ)) ≃ₗ[ℝ] W},
      (∀ p q, ω (ψ p) (ψ q) = stdSymplecticForm K p q) → ∀ {M : Submodule ℝ W},
      IsLagrangian ω M → IsLagrangian (stdSymplecticForm K) (M.map ψ.symm.toLinearMap) :=
    fun {K ψ} hψ {M} hM ↦ (isLagrangian_iff_finrank (isSymplecticForm_std K) _).mpr ⟨by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← hψ, LinearEquiv.coe_coe, ψ.apply_symm_apply, ψ.apply_symm_apply]
      exact hM.isIsotropic x hx y hy,
      by rw [LinearEquiv.finrank_map_eq, hM.two_mul_finrank hω, ← ψ.finrank_eq]⟩
  let N : ℕ := finrank ℝ (L 0)
  obtain ⟨g₁, hg₁_symp, -⟩ := exists_darboux_symplectic hω (hL 0)
  let B : Fin m → Finset (Fin (m * N + 1)) := fun i ↦ univ.filter
    fun k ↦ symmGraph N (weightedDiag N k.1) ⊓ (L i).map g₁.symm.toLinearMap ≠ ⊥
  have hcard : (univ.biUnion B).card < (univ : Finset (Fin (m * N + 1))).card := by
    have hle : (univ.biUnion B).card ≤ ∑ i : Fin m, (B i).card := card_biUnion_le
    have hbm : ∀ i : Fin m, (B i).card ≤ N := fun i ↦ card_bad_weightedDiag_le N (m * N + 1)
      (hpull_lag hg₁_symp (hL i)).isIsotropic fun k hk ↦ (mem_filter.mp hk).2
    have hsum : (∑ i : Fin m, (B i).card) ≤ m * N := by
      simpa using sum_le_card_nsmul univ (fun i ↦ (B i).card) N fun i _ ↦ hbm i
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨k₀, hk₀_univ, hk₀_not⟩ := exists_mem_notMem_of_card_lt_card hcard
  let M₀ := symmGraph N (weightedDiag N k₀.1)
  obtain ⟨g₂, hg₂_symp, hg₂_vert⟩ := exists_darboux_symplectic (isSymplecticForm_std N)
    ((isLagrangian_symmGraph_iff N _).mpr (isSymm_diagonal _))
  let K : ℕ := finrank ℝ M₀
  let φ : ((Fin K → ℝ) × (Fin K → ℝ)) ≃ₗ[ℝ] W := g₂.trans g₁
  have hφ_symp : ∀ p q, ω (φ p) (φ q) = stdSymplecticForm K p q := fun p q ↦
    (hg₁_symp (g₂ p) (g₂ q)).trans (hg₂_symp p q)
  have hto_graph : ∀ i : Fin m, ∃ S : Matrix (Fin K) (Fin K) ℝ,
      S.IsSymm ∧ (L i).map φ.symm.toLinearMap = symmGraph K S := fun i ↦ by
    by_cases h0 : M₀ ⊓ (L i).map g₁.symm.toLinearMap = ⊥
    · have hLag' := hpull_lag hφ_symp (hL i)
      refine exists_symmGraph_of_compl K hLag' ((isCompl_iff_inf_eq_bot (isSymplecticForm_std K)
        (isLagrangian_vertical K) hLag').mpr (eq_bot_iff.mpr fun p ⟨hpV, w, hwL, hφw⟩ ↦ ?_))
      have hg₂p : g₂ p = g₁.symm w := hφw ▸ g₂.apply_symm_apply (g₁.symm w)
      exact g₂.injective (((Submodule.mem_bot ℝ).mp (h0 ▸ Submodule.mem_inf.mpr
        ⟨(SetLike.ext_iff.mp hg₂_vert (g₂ p)).mp (Submodule.mem_map_of_mem hpV),
          hg₂p ▸ Submodule.mem_map_of_mem hwL⟩)).trans (map_zero g₂).symm)
    · exact absurd (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hk₀_univ, h0⟩⟩) hk₀_not
  exact ⟨K, φ, fun i ↦ (hto_graph i).choose, finrank_symmGraph N _, hφ_symp,
    fun i ↦ (hto_graph i).choose_spec⟩
private theorem ternaryMaslov_pullback {K : ℕ} {ω : BilinForm ℝ W} {φ : ((Fin K → ℝ) × (Fin K → ℝ))
    ≃ₗ[ℝ] W} (hφ : ∀ p q, ω (φ p) (φ q) = stdSymplecticForm K p q) (X₁ X₂ X₃ : Submodule ℝ W) :
    ternaryMaslov ω X₁ X₂ X₃ = ternaryMaslov (stdSymplecticForm K) (X₁.map φ.symm.toLinearMap)
    (X₂.map φ.symm.toLinearMap) (X₃.map φ.symm.toLinearMap) := by
  let eSub := (φ.symm.submoduleMap X₁).prodCongr
    ((φ.symm.submoduleMap X₂).prodCongr (φ.symm.submoduleMap X₃))
  refine quadSignature_eq_of_equiv ⟨{ eSub with map_app' := fun p ↦ ?_ }⟩
  change stdSymplecticForm K (φ.symm p.1) (φ.symm p.2.1) +
      stdSymplecticForm K (φ.symm p.2.1) (φ.symm p.2.2) +
        stdSymplecticForm K (φ.symm p.2.2) (φ.symm p.1) = ω p.1 p.2.1 + ω p.2.1 p.2.2 + ω p.2.2 p.1
  rw [← hφ, ← hφ, ← hφ, φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply]
/-- Lion--Vergne's 5-term (4-Lagrangian) chain cocycle identity (Lion--Vergne, Sec. 1.6--1.7). -/
theorem ternaryMaslov_cocycle [FiniteDimensional ℝ W] {ω : BilinForm ℝ W} (hω : IsSymplecticForm ω)
    {L₁ L₂ L₃ L₄ : Submodule ℝ W} (hL₁ : IsLagrangian ω L₁) (hL₂ : IsLagrangian ω L₂) (hL₃ :
    IsLagrangian ω L₃) (hL₄ : IsLagrangian ω L₄) : ternaryMaslov ω L₁ L₂ L₃ - ternaryMaslov ω L₁ L₂
    L₄ + ternaryMaslov ω L₁ L₃ L₄ - ternaryMaslov ω L₂ L₃ L₄ = 0 := by
  obtain ⟨K, φ, S, -, hφ, hS⟩ := exists_simultaneous_symmGraph hω (L := ![L₁, L₂, L₃, L₄])
    (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_succ.mpr
      ⟨hL₂, Fin.forall_fin_succ.mpr ⟨hL₃, Fin.forall_fin_one.mpr hL₄⟩⟩⟩)
  rw [ternaryMaslov_pullback hφ L₁ L₂ L₃, ternaryMaslov_pullback hφ L₁ L₂ L₄,
    ternaryMaslov_pullback hφ L₁ L₃ L₄, ternaryMaslov_pullback hφ L₂ L₃ L₄,
    show L₁.map _ = _ from (hS 0).2, show L₂.map _ = _ from (hS 1).2,
    show L₃.map _ = _ from (hS 2).2, show L₄.map _ = _ from (hS 3).2,
    ternaryMaslov_symmGraph K (hS 0).1 (hS 1).1 (hS 2).1,
    ternaryMaslov_symmGraph K (hS 0).1 (hS 1).1 (hS 3).1,
    ternaryMaslov_symmGraph K (hS 0).1 (hS 2).1 (hS 3).1,
    ternaryMaslov_symmGraph K (hS 1).1 (hS 2).1 (hS 3).1]
  have hneg : ∀ (A B : Matrix (Fin K) (Fin K) ℝ) (hA : A.IsSymm) (hB : B.IsSymm),
      symmSignature K (A - B) (isHermitian_of_isSymm (hA.sub hB)) =
        -symmSignature K (B - A) (isHermitian_of_isSymm (hB.sub hA)) := fun A B _ _ ↦ by
    rw [symmSignature_eq_matSig, symmSignature_eq_matSig, ← neg_sub B A, signature_neg]
  rw [hneg (S 0) (S 2) (hS 0).1 (hS 2).1, hneg (S 0) (S 3) (hS 0).1 (hS 3).1,
    hneg (S 1) (S 3) (hS 1).1 (hS 3).1]
  ring
private theorem radical_toQuadraticForm_eq_ker {K : ℕ} {D : Matrix (Fin K) (Fin K) ℝ} (hD :
    D.IsSymm)
    : D.toQuadraticForm'.radical = LinearMap.ker D.mulVecLin := by
  rw [radical_eq_ker_polarBilin]
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hpol : ∀ y : Fin K → ℝ, (D.toQuadraticForm'.polarBilin x) y = 2 * dotProduct y (D *ᵥ x) :=
    fun y ↦ by
      rw [polarBilin_apply_apply, polar, toQuadraticForm'_apply, toQuadraticForm'_apply,
        toQuadraticForm'_apply, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        symm_dotProduct_mulVec hD x y]
      ring
  refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ LinearMap.ext fun y ↦ ?_⟩
  · have hi := LinearMap.congr_fun hx (Pi.single i 1)
    rw [hpol, LinearMap.zero_apply, single_dotProduct, one_mul] at hi
    change (D *ᵥ x) i = 0
    linarith
  · rw [hpol, hx, dotProduct_zero, mul_zero, LinearMap.zero_apply]
/-- Parity congruence modulo `2` for `ternaryMaslov` (Lion--Vergne, Prop. 1.5.11). -/
theorem ternaryMaslov_parity [FiniteDimensional ℝ W] {ω : BilinForm ℝ W} (hω : IsSymplecticForm ω)
    {L₁ L₂ L₃ : Submodule ℝ W} (hL₁ : IsLagrangian ω L₁) (hL₂ : IsLagrangian ω L₂) (hL₃ :
    IsLagrangian ω L₃) : Int.ModEq 2 (ternaryMaslov ω L₁ L₂ L₃) ((finrank ℝ L₁ : ℤ) + (finrank ℝ
    ↥(L₁ ⊓ L₂) : ℤ) + (finrank ℝ ↥(L₂ ⊓ L₃) : ℤ) + (finrank ℝ ↥(L₃ ⊓ L₁) : ℤ)) := by
  obtain ⟨K, φ, S, hK, hφ, hS⟩ := exists_simultaneous_symmGraph hω (L := ![L₁, L₂, L₃])
    (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_succ.mpr ⟨hL₂, Fin.forall_fin_one.mpr hL₃⟩⟩)
  have hinf_dim : ∀ {X Y : Submodule ℝ W} {A B : Matrix (Fin K) (Fin K) ℝ},
      X.map φ.symm.toLinearMap = symmGraph K A → Y.map φ.symm.toLinearMap = symmGraph K B →
      finrank ℝ ↥(X ⊓ Y) = finrank ℝ ↥(LinearMap.ker (B - A).mulVecLin) :=
    fun {X Y A B} hX hY ↦ by
      rw [← LinearEquiv.finrank_map_eq φ.symm (X ⊓ Y),
        (Submodule.map_inf φ.symm.toLinearMap φ.symm.injective).trans (congrArg₂ (· ⊓ ·) hX hY),
        (graphInfEquiv K A B).finrank_eq]
  have hsig_mod : ∀ {D : Matrix (Fin K) (Fin K) ℝ} (hD : D.IsSymm),
      ∃ q : ℤ, symmSignature K D (isHermitian_of_isSymm hD) =
        (K : ℤ) - (finrank ℝ ↥(LinearMap.ker D.mulVecLin) : ℤ) - 2 * q := fun {D} hD ↦ by
    have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := D.toQuadraticForm')
    rw [radical_toQuadraticForm_eq_ker hD, Module.finrank_fin_fun] at hsum
    rw [symmSignature_eq_matSig, signature_def]
    exact ⟨sigNeg D.toQuadraticForm', by omega⟩
  obtain ⟨q₁₂, hq₁₂⟩ := hsig_mod ((hS 1).1.sub (hS 0).1)
  obtain ⟨q₂₃, hq₂₃⟩ := hsig_mod ((hS 2).1.sub (hS 1).1)
  obtain ⟨q₃₁, hq₃₁⟩ := hsig_mod ((hS 0).1.sub (hS 2).1)
  have h0 : L₁.map φ.symm.toLinearMap = symmGraph K (S 0) := (hS 0).2
  have h1 : L₂.map φ.symm.toLinearMap = symmGraph K (S 1) := (hS 1).2
  have h2 : L₃.map φ.symm.toLinearMap = symmGraph K (S 2) := (hS 2).2
  rw [ternaryMaslov_pullback hφ L₁ L₂ L₃, h0, h1, h2,
    ternaryMaslov_symmGraph K (hS 0).1 (hS 1).1 (hS 2).1, hq₁₂, hq₂₃, hq₃₁, hinf_dim h0 h1,
    hinf_dim h1 h2, hinf_dim h2 h0, show finrank ℝ L₁ = K from hK.symm, Int.modEq_iff_dvd]
  exact ⟨q₁₂ + q₂₃ + q₃₁ - (K : ℤ) + (finrank ℝ ↥(LinearMap.ker (S 1 - S 0).mulVecLin) : ℤ) +
    (finrank ℝ ↥(LinearMap.ker (S 2 - S 1).mulVecLin) : ℤ) +
    (finrank ℝ ↥(LinearMap.ker (S 0 - S 2).mulVecLin) : ℤ), by omega⟩
/-- Sharp rank bound `|τ(L₁, L₂, L₃)| ≤ dim L₁` on the ternary Maslov index. -/
theorem abs_ternaryMaslov_le [FiniteDimensional ℝ W] {ω : BilinForm ℝ W} (hAlt : ω.IsAlt) (L₁ L₂ :
    Submodule ℝ W) {L₃ : Submodule ℝ W} (hL₃ : IsLagrangian ω L₃) : |ternaryMaslov ω L₁ L₂ L₃| ≤
    (finrank ℝ L₁ : ℤ) := by
  rw [ternaryMaslov_eq_kashiwara hAlt L₁ L₂ hL₃, quadSignature]
  let π₁ : kashiwaraKernel L₁ L₂ L₃ →ₗ[ℝ] L₁ :=
    (LinearMap.fst ℝ L₁ (L₂ × L₃)).comp (kashiwaraKernel L₁ L₂ L₃).subtype
  have hzero : ∀ x ∈ LinearMap.ker π₁, kashiwaraForm ω L₁ L₂ L₃ x = 0 := fun x hx ↦ by
    change ω (x.1.2.1 : W) (x.1.1 : W) = 0
    rw [show (x.1.1 : W) = 0 from congrArg Subtype.val (LinearMap.mem_ker.mp hx), map_zero]
  have hpos := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := kashiwaraForm ω L₁ L₂ L₃)
    (V := LinearMap.ker π₁) fun x hx ↦ (hzero x hx).le
  have hneg := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -kashiwaraForm ω L₁ L₂ L₃)
    (V := LinearMap.ker π₁) fun x hx ↦ by simp [hzero x hx]
  rw [sigPos_neg] at hneg
  have hrk := LinearMap.finrank_range_add_finrank_ker π₁
  rw [← hrk] at hpos hneg
  have hle := Submodule.finrank_le (LinearMap.range π₁)
  exact abs_le.mpr ⟨by omega, by omega⟩
end TernaryMaslovIndex

/-! ### Section 5: Eighth-root Weil factor and Lion--Vergne metaplectic 2-cocycle -/
section MetaplecticCocycle
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Eighth-root of unity Weil phase factor `γ(ε, m) = exp((π / 4) * ε * m * I) ∈ ℂ`. -/
noncomputable def weilFactor (ε m : ℤ) : ℂ :=
  Complex.exp ((((Real.pi / 4) * (ε : ℝ) * (m : ℝ) : ℝ) : ℂ) * Complex.I)
private theorem weilFactor_eq (ε m : ℤ) :
    weilFactor ε m = Complex.exp ((ε : ℂ) * (m : ℂ) * (Real.pi / 4 : ℂ) * Complex.I) :=
  congrArg Complex.exp (by
    push_cast
    ring)
/-- Normalization, unit modulus, and eighth-power law for `weilFactor`. -/
theorem weilFactor_unit (ε m : ℤ) : weilFactor ε 0 = 1 ∧ ‖weilFactor ε m‖ = 1 ∧ weilFactor ε m ^ 8
    = 1 :=
  ⟨by simp [weilFactor], Complex.norm_exp_ofReal_mul_I _, by
    rw [weilFactor_eq, ← Complex.exp_nat_mul, show ((8 : ℕ) : ℂ) *
      ((ε : ℂ) * m * (Real.pi / 4) * Complex.I) = ((ε * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast
        ring, Complex.exp_int_mul_two_pi_mul_I]⟩
/-- Exponential homomorphism law `γ(ε, m₁ + m₂) = γ(ε, m₁) * γ(ε, m₂)`. -/
theorem weilFactor_add (ε m₁ m₂ : ℤ) : weilFactor ε (m₁ + m₂) = weilFactor ε m₁ * weilFactor ε m₂
    := by
  rw [weilFactor_eq, weilFactor_eq, weilFactor_eq, ← Complex.exp_add]
  exact congrArg Complex.exp (by
    push_cast
    ring)
/-- Complex conjugation reverses the signature index: `star (γ(ε, m)) = γ(ε, -m)`. -/
theorem star_weilFactor (ε m : ℤ) : star (weilFactor ε m) = weilFactor ε (-m) := by
  rw [RCLike.star_def, weilFactor, weilFactor, ← Complex.exp_conj]
  refine congrArg Complex.exp ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  push_cast
  ring
/-- Period-8 invariance `γ(ε, m + 8) = γ(ε, m)`. -/
theorem weilFactor_add_eight (ε m : ℤ) : weilFactor ε (m + 8) = weilFactor ε m := by
  rw [weilFactor_add, weilFactor_eq ε 8, show (ε : ℂ) * ((8 : ℤ) : ℂ) * (Real.pi / 4) * Complex.I =
    (ε : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast
      ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- Fourth-power parity formula: when `ε ^ 2 = 1`, `weilFactor ε m ^ 4 = (-1) ^ m`. -/
theorem weilFactor_pow_four {ε : ℤ} (hε : ε ^ 2 = 1) (m : ℤ) : weilFactor ε m ^ 4 = (-1 : ℂ) ^ m :=
    by
  rw [weilFactor_eq, ← Complex.exp_nat_mul]
  rcases sq_eq_one_iff.mp hε with rfl | rfl
  · rw [show ((4 : ℕ) : ℂ) * (((1 : ℤ) : ℂ) * m * (Real.pi / 4) * Complex.I) =
      (m : ℂ) * (Real.pi * Complex.I) by
        push_cast
        ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  · rw [show ((4 : ℕ) : ℂ) * (((-1 : ℤ) : ℂ) * m * (Real.pi / 4) * Complex.I) =
      -((m : ℂ) * (Real.pi * Complex.I)) by
        push_cast
        ring, Complex.exp_neg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_zpow]
    norm_num
/-- Maslov--Weil factor `Γ_ε(L₁, L₂, L₃) = exp((π i / 4) ε τ_ω(L₁, L₂, L₃))`. -/
noncomputable def maslovWeilFactor (ε : ℤ) (ω : BilinForm ℝ W)
    (L₁ L₂ L₃ : Submodule ℝ W) : ℂ := weilFactor ε (ternaryMaslov ω L₁ L₂ L₃)
/-- Unit-circle modulus and eighth-power law for `maslovWeilFactor`. -/
theorem maslovWeilFactor_unit (ε : ℤ) (ω : BilinForm ℝ W) (L₁ L₂ L₃ : Submodule ℝ W) :
    ‖maslovWeilFactor ε ω L₁ L₂ L₃‖ = 1 ∧ maslovWeilFactor ε ω L₁ L₂ L₃ ^ 8 = 1 :=
  ⟨(weilFactor_unit ε _).2.1, (weilFactor_unit ε _).2.2⟩
/-- Complex conjugation swaps the first two subspaces in `maslovWeilFactor`. -/
theorem star_maslovWeilFactor (ε : ℤ) {ω : BilinForm ℝ W} (hAlt : ω.IsAlt) (L₁ L₂ L₃ : Submodule ℝ
    W) : star (maslovWeilFactor ε ω L₁ L₂ L₃) = maslovWeilFactor ε ω L₂ L₁ L₃ := by
  rw [maslovWeilFactor, maslovWeilFactor, star_weilFactor, ternaryMaslov_swap₁₂ hAlt, neg_neg]
/-- Multiplicative 4-Lagrangian cocycle identity for `maslovWeilFactor`. -/
theorem maslovWeilFactor_cocycle [FiniteDimensional ℝ W] (ε : ℤ) {ω : BilinForm ℝ W} (hω :
    IsSymplecticForm ω) {L₁ L₂ L₃ L₄ : Submodule ℝ W} (hL₁ : IsLagrangian ω L₁) (hL₂ : IsLagrangian
    ω L₂) (hL₃ : IsLagrangian ω L₃) (hL₄ : IsLagrangian ω L₄) : maslovWeilFactor ε ω L₁ L₂ L₃ *
    maslovWeilFactor ε ω L₁ L₃ L₄ = maslovWeilFactor ε ω L₁ L₂ L₄ * maslovWeilFactor ε ω L₂ L₃ L₄
    := by
  simp only [maslovWeilFactor, ← weilFactor_add]
  have hc := ternaryMaslov_cocycle hω hL₁ hL₂ hL₃ hL₄
  exact congrArg (weilFactor ε) (by omega)
/-- Lion--Vergne metaplectic group 2-cocycle `c_{ε, L₀}(g₁, g₂)` (Thm. 1.7.4). -/
noncomputable def metaplecticCocycle (ε : ℤ) (ω : BilinForm ℝ W) (L₀ : Submodule ℝ W) (g₁ g₂ :
    symplecticAutSubgroup ω) : ℂ :=
  weilFactor ε (-ternaryMaslov ω L₀ (symplecticAct g₁.1 L₀) (symplecticAct (g₁ * g₂).1 L₀))
/-- Unit-circle modulus and eighth-power triviality of `metaplecticCocycle`. -/
theorem metaplecticCocycle_unit (ε : ℤ) (ω : BilinForm ℝ W) (L₀ : Submodule ℝ W) (g₁ g₂ :
    symplecticAutSubgroup ω) : ‖metaplecticCocycle ε ω L₀ g₁ g₂‖ = 1 ∧ metaplecticCocycle ε ω L₀ g₁
    g₂ ^ 8 = 1 :=
  ⟨(weilFactor_unit ε _).2.1, (weilFactor_unit ε _).2.2⟩
/-- Normalization `c_{ε, L₀}(1, g) = 1` and `c_{ε, L₀}(g, 1) = 1`. -/
theorem metaplecticCocycle_one (ε : ℤ) {ω : BilinForm ℝ W} (hAlt : ω.IsAlt) (L₀ : Submodule ℝ W) (g
    : symplecticAutSubgroup ω) : metaplecticCocycle ε ω L₀ 1 g = 1 ∧ metaplecticCocycle ε ω L₀ g 1
    = 1 :=
  ⟨by rw [metaplecticCocycle, OneMemClass.coe_one, symplecticAct_one, one_mul,
    (ternaryMaslov_self hAlt L₀ L₀ L₀ (symplecticAct g.1 L₀)).1, neg_zero, (weilFactor_unit ε 0).1],
   by rw [metaplecticCocycle, mul_one,
    (ternaryMaslov_self hAlt (symplecticAct g.1 L₀) L₀ L₀ L₀).2.1, neg_zero,
    (weilFactor_unit ε 0).1]⟩
/-- Metaplectic 2-cocycle equation `c(g₁, g₂) c(g₁ g₂, g₃) = c(g₁, g₂ g₃) c(g₂, g₃)`. -/
theorem metaplecticCocycle_mul [FiniteDimensional ℝ W] (ε : ℤ) {ω : BilinForm ℝ W} (hω :
    IsSymplecticForm ω) {L₀ : Submodule ℝ W} (hL₀ : IsLagrangian ω L₀) (g₁ g₂ g₃ :
    symplecticAutSubgroup ω) : metaplecticCocycle ε ω L₀ g₁ g₂ * metaplecticCocycle ε ω L₀ (g₁ *
    g₂) g₃ = metaplecticCocycle ε ω L₀ g₁ (g₂ * g₃) * metaplecticCocycle ε ω L₀ g₂ g₃ := by
  simp only [metaplecticCocycle, ← weilFactor_add]
  have hact : ∀ (g : symplecticAutSubgroup ω), IsLagrangian ω (symplecticAct g.1 L₀) := fun g ↦
    (isLagrangian_symplecticAct_iff g.2 L₀).mpr hL₀
  have hcoc := ternaryMaslov_cocycle hω hL₀ (hact g₁) (hact (g₁ * g₂)) (hact ((g₁ * g₂) * g₃))
  rw [show ternaryMaslov ω (symplecticAct g₁.1 L₀) (symplecticAct (g₁ * g₂).1 L₀)
      (symplecticAct ((g₁ * g₂) * g₃).1 L₀) = ternaryMaslov ω L₀ (symplecticAct g₂.1 L₀)
        (symplecticAct (g₂ * g₃).1 L₀) by
      rw [mul_assoc, MulMemClass.coe_mul, MulMemClass.coe_mul, symplecticAct_mul,
        symplecticAct_mul, ternaryMaslov_symplecticAct g₁.2], mul_assoc] at hcoc
  rw [mul_assoc]
  exact congrArg (weilFactor ε) (by omega)
/-- Coboundary 1-cochain relating metaplectic 2-cocycles at Lagrangian basepoints `L₀, L₀'`. -/
noncomputable def basepointCoboundary (ε : ℤ) (ω : BilinForm ℝ W) (L₀ L₀' : Submodule ℝ W) (g :
    symplecticAutSubgroup ω) : ℂ :=
  weilFactor ε (ternaryMaslov ω L₀ (symplecticAct g.1 L₀) (symplecticAct g.1 L₀') -
    ternaryMaslov ω L₀ L₀' (symplecticAct g.1 L₀'))
/-- Basepoint coboundary equivalence in `H²(Sp(W, ω), U(1))`. -/
theorem metaplecticCocycle_coboundary [FiniteDimensional ℝ W] (ε : ℤ) {ω : BilinForm ℝ W} (hω :
    IsSymplecticForm ω) {L₀ L₀' : Submodule ℝ W} (hL₀ : IsLagrangian ω L₀) (hL₀' : IsLagrangian ω
    L₀') (g₁ g₂ : symplecticAutSubgroup ω) : metaplecticCocycle ε ω L₀' g₁ g₂ * basepointCoboundary
    ε ω L₀ L₀' (g₁ * g₂) = metaplecticCocycle ε ω L₀ g₁ g₂ * basepointCoboundary ε ω L₀ L₀' g₁ *
    basepointCoboundary ε ω L₀ L₀' g₂ := by
  simp only [metaplecticCocycle, basepointCoboundary, ← weilFactor_add]
  have ha : ∀ (g : symplecticAutSubgroup ω) {M}, IsLagrangian ω M →
      IsLagrangian ω (symplecticAct g.1 M) := fun g {_} hM ↦
    (isLagrangian_symplecticAct_iff g.2 _).mpr hM
  have hc₁ := ternaryMaslov_cocycle hω hL₀ (ha g₁ hL₀) (ha (g₁ * g₂) hL₀) (ha (g₁ * g₂) hL₀')
  have hc₂ := ternaryMaslov_cocycle hω hL₀ (ha g₁ hL₀) (ha g₁ hL₀') (ha (g₁ * g₂) hL₀')
  have hc₃ := ternaryMaslov_cocycle hω hL₀ hL₀' (ha g₁ hL₀') (ha (g₁ * g₂) hL₀')
  rw [show ternaryMaslov ω L₀ (symplecticAct g₂.1 L₀) (symplecticAct g₂.1 L₀') =
      ternaryMaslov ω (symplecticAct g₁.1 L₀) (symplecticAct (g₁ * g₂).1 L₀)
        (symplecticAct (g₁ * g₂).1 L₀') by
        rw [MulMemClass.coe_mul, symplecticAct_mul, symplecticAct_mul,
          ternaryMaslov_symplecticAct g₁.2],
    show ternaryMaslov ω L₀ L₀' (symplecticAct g₂.1 L₀') = ternaryMaslov ω (symplecticAct g₁.1 L₀)
      (symplecticAct g₁.1 L₀') (symplecticAct (g₁ * g₂).1 L₀') by
        rw [MulMemClass.coe_mul, symplecticAct_mul, ternaryMaslov_symplecticAct g₁.2]]
  exact congrArg (weilFactor ε) (by omega)
end MetaplecticCocycle

/-! ### Section 6: Ground configurations and sharpness counterexamples -/
section GroundConfigurations
/-- Pure-data carrier bundling a half-rank `rank`, sign `charSign`, and three matrices. -/
structure GraphTriple where
  /-- Half-rank `N` of the ambient standard symplectic space `(Fin N → ℝ) × (Fin N → ℝ)`. -/
  rank : ℕ
  /-- Additive character sign parameter `ε ∈ ℤ` scaling the eighth-root Weil phase. -/
  charSign : ℤ
  /-- First `N × N` real matrix parameterizing the graph subspace `L_{S₁}`. -/
  firstMat : Matrix (Fin rank) (Fin rank) ℝ
  /-- Second `N × N` real matrix parameterizing the graph subspace `L_{S₂}`. -/
  secondMat : Matrix (Fin rank) (Fin rank) ℝ
  /-- Third `N × N` real matrix parameterizing the graph subspace `L_{S₃}`. -/
  thirdMat : Matrix (Fin rank) (Fin rank) ℝ
/-- Well-formedness predicate requiring rank `≥ 2` and three symmetric graph matrices. -/
def IsSymmTriple (T : GraphTriple) : Prop :=
  2 ≤ T.rank ∧ T.firstMat.IsSymm ∧ T.secondMat.IsSymm ∧ T.thirdMat.IsSymm
/-- Transversality predicate requiring `IsSymmTriple`, unit sign, and invertible differences. -/
def IsTransverseTriple (T : GraphTriple) : Prop :=
  IsSymmTriple T ∧ T.charSign ^ 2 = 1 ∧
    IsUnit (T.secondMat - T.firstMat).det ∧ IsUnit (T.thirdMat - T.secondMat).det
/-- Ternary Maslov index associated to the three graph subspaces of `T : GraphTriple`. -/
noncomputable def GraphTriple.maslov (T : GraphTriple) : ℤ :=
  ternaryMaslov (stdSymplecticForm T.rank) (symmGraph T.rank T.firstMat)
    (symmGraph T.rank T.secondMat) (symmGraph T.rank T.thirdMat)
/-- Eighth-root Maslov--Weil phase factor associated to `T : GraphTriple`. -/
noncomputable def GraphTriple.weilPhase (T : GraphTriple) : ℂ :=
  maslovWeilFactor T.charSign (stdSymplecticForm T.rank) (symmGraph T.rank T.firstMat)
    (symmGraph T.rank T.secondMat) (symmGraph T.rank T.thirdMat)
/-- Every `IsSymmTriple` satisfies `|T.maslov| ≤ T.rank` and `T.weilPhase ^ 8 = 1`. -/
theorem GraphTriple.abs_maslov_le_rank {T : GraphTriple} (hT : IsSymmTriple T) : |T.maslov| ≤
    (T.rank : ℤ) ∧ T.weilPhase ^ 8 = 1 := by
  refine ⟨?_, (maslovWeilFactor_unit _ _ _ _ _).2⟩
  have hb := abs_ternaryMaslov_le (isSymplecticForm_std T.rank).1 (symmGraph T.rank T.firstMat)
    (symmGraph T.rank T.secondMat) ((isLagrangian_symmGraph_iff T.rank T.thirdMat).mpr hT.2.2.2)
  rwa [finrank_symmGraph] at hb
/-- Schur-complement signature and fourth-power parity for `IsTransverseTriple`. -/
theorem GraphTriple.maslov_eq_schurSig {T : GraphTriple} (hT : IsTransverseTriple T) : T.maslov =
    symmSignature T.rank (schurMaslovMat T.rank T.firstMat T.secondMat T.thirdMat)
    (isHermitian_of_isSymm (isSymm_schurMaslovMat hT.1.2.1 hT.1.2.2.1 hT.1.2.2.2 hT.2.2.1)) ∧
    T.weilPhase ^ 4 = (-1 : ℂ) ^ T.maslov :=
  ⟨ternaryMaslov_eq_schurSig hT.1.2.1 hT.1.2.2.1 hT.1.2.2.2 hT.2.2.1,
    weilFactor_pow_four hT.2.1 T.maslov⟩
private theorem tensorSymmMat_diagonal {m r : ℕ} (d₁ : Fin m → ℝ) (d₂ : Fin r → ℝ) : tensorSymmMat m
    r (diagonal d₁) (diagonal d₂) = diagonal fun i ↦ d₁ (finProdFinEquiv.symm i).1 * d₂
    (finProdFinEquiv.symm i).2 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [tensorSymmMat]
  · obtain h₁ | h₂ : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 ∨
        (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
      by_contra! hc
      exact h (finProdFinEquiv.symm.injective (Prod.ext hc.1 hc.2))
    · simp only [tensorSymmMat, Matrix.of_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ h₁,
        zero_mul]
    · simp only [tensorSymmMat, Matrix.of_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ h₂,
        mul_zero]
private theorem sig_diag_tensor_two {d₁ d₂ : Fin 2 → ℝ} (h₁ : 0 < d₁ 0 ∧ 0 < d₁ 1) (h₂ : 0 < d₂ 0 ∧
    0
    < d₂ 1) : (tensorSymmMat 2 2 (diagonal d₁) (diagonal d₂)).signature = 4 ∧ IsUnit (tensorSymmMat
    2 2 (diagonal d₁) (diagonal d₂)).det := by
  have hd₁ : ∀ j : Fin 2, 0 < d₁ j := Fin.forall_fin_two.mpr h₁
  have hd₂ : ∀ j : Fin 2, 0 < d₂ j := Fin.forall_fin_two.mpr h₂
  have hpos : ∀ i : Fin (2 * 2), 0 < d₁ (finProdFinEquiv.symm i).1 *
      d₂ (finProdFinEquiv.symm i).2 := fun i ↦ mul_pos (hd₁ _) (hd₂ _)
  rw [tensorSymmMat_diagonal, signature_diagonal, det_diagonal, isUnit_iff_ne_zero]
  exact ⟨by simp [hpos], prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'⟩
private theorem weilFactor_one_two : weilFactor 1 2 = Complex.I := by
  rw [weilFactor_eq, show ((1 : ℤ) : ℂ) * ((2 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I =
    (Real.pi / 2 : ℂ) * Complex.I by
      push_cast
      ring, Complex.exp_pi_div_two_mul_I]
private theorem ternaryMaslov_diag (N : ℕ) (d₁ d₂ d₃ : Fin N → ℝ) : ternaryMaslov (stdSymplecticForm
    N) (symmGraph N (diagonal d₁)) (symmGraph N (diagonal d₂)) (symmGraph N (diagonal d₃)) =
    (diagonal fun i ↦ d₂ i - d₁ i).signature + (diagonal fun i ↦ d₃ i - d₂ i).signature + (diagonal
    fun i ↦ d₁ i - d₃ i).signature := by
  rw [ternaryMaslov_symmGraph N (isSymm_diagonal d₁) (isSymm_diagonal d₂) (isSymm_diagonal d₃),
    symmSignature_eq_matSig, symmSignature_eq_matSig, symmSignature_eq_matSig, diagonal_sub,
    diagonal_sub, diagonal_sub]
/-- First concrete ground `GraphTriple` producer at half-rank `N = 2` and character sign `ε = 1`. -/
def rankTwoTriple : GraphTriple :=
  { rank := 2, charSign := 1, firstMat := diagonal ![-3, -1]
    secondMat := diagonal ![1, 4], thirdMat := diagonal ![6, 9] }
/-- Second concrete ground `GraphTriple` producer at tensor half-rank `N = 4` and `ε = -1`. -/
def rankFourTriple : GraphTriple :=
  { rank := 4, charSign := -1
    firstMat := tensorSymmMat 2 2 (diagonal ![2, 5]) (diagonal ![-4, -1])
    secondMat := tensorSymmMat 2 2 (diagonal ![2, 5]) (diagonal ![1, 3])
    thirdMat := tensorSymmMat 2 2 (diagonal ![2, 5]) (diagonal ![6, 10]) }
/-- Closed ground verification of `rankTwoTriple`. -/
theorem rankTwoTriple_maslov_eq : IsTransverseTriple rankTwoTriple ∧ rankTwoTriple.maslov = 2 ∧
    rankTwoTriple.weilPhase = Complex.I := by
  have hmas : rankTwoTriple.maslov = 2 := by
    rw [GraphTriple.maslov, rankTwoTriple, ternaryMaslov_diag]
    simp only [signature_diagonal, Fin.sum_univ_two]
    norm_num
  refine ⟨⟨⟨le_rfl, isSymm_diagonal _, isSymm_diagonal _, isSymm_diagonal _⟩,
    by norm_num [rankTwoTriple], ?_, ?_⟩, hmas, by
      rw [GraphTriple.weilPhase, maslovWeilFactor,
        show ternaryMaslov (stdSymplecticForm _) _ _ _ = 2 from hmas,
        show rankTwoTriple.charSign = 1 from rfl, weilFactor_one_two]⟩
  all_goals
    rw [rankTwoTriple, diagonal_sub, det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]
    norm_num
/-- Standalone `IsTransverseTriple` producer for `rankTwoTriple`. -/
theorem isTransverse_rankTwo : IsTransverseTriple rankTwoTriple := rankTwoTriple_maslov_eq.1
/-- Standalone `IsSymmTriple` producer for `rankTwoTriple`. -/
theorem isSymm_rankTwo : IsSymmTriple rankTwoTriple := rankTwoTriple_maslov_eq.1.1
/-- Closed ground verification of `rankFourTriple`. -/
theorem rankFourTriple_maslov_eq : IsTransverseTriple rankFourTriple ∧ rankFourTriple.maslov = 4 ∧
    rankFourTriple.weilPhase = -1 := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]
  have hA₀ := isSymm_diagonal (![2, 5] : Fin 2 → ℝ)
  have hS₁ := isSymm_tensorSymmMat hA₀ (isSymm_diagonal ![-4, -1])
  have hS₂ := isSymm_tensorSymmMat hA₀ (isSymm_diagonal ![1, 3])
  have hS₃ := isSymm_tensorSymmMat hA₀ (isSymm_diagonal ![6, 10])
  have hs₁₂ := sig_diag_tensor_two (d₁ := ![2, 5])
    (d₂ := fun i ↦ (![1, 3] : Fin 2 → ℝ) i - ![-4, -1] i) (by norm_num) (by norm_num)
  have hs₂₃ := sig_diag_tensor_two (d₁ := ![2, 5])
    (d₂ := fun i ↦ (![6, 10] : Fin 2 → ℝ) i - ![1, 3] i) (by norm_num) (by norm_num)
  have hs₃₁ := sig_diag_tensor_two (d₁ := ![2, 5])
    (d₂ := fun i ↦ (![6, 10] : Fin 2 → ℝ) i - ![-4, -1] i) (by norm_num) (by norm_num)
  have hmas : ternaryMaslov (stdSymplecticForm (2 * 2))
      (symmGraph (2 * 2) (tensorSymmMat 2 2 A₀ (diagonal ![-4, -1])))
      (symmGraph (2 * 2) (tensorSymmMat 2 2 A₀ (diagonal ![1, 3])))
      (symmGraph (2 * 2) (tensorSymmMat 2 2 A₀ (diagonal ![6, 10]))) = 4 := by
    rw [ternaryMaslov_symmGraph (2 * 2) hS₁ hS₂ hS₃, symmSignature_eq_matSig,
      symmSignature_eq_matSig, symmSignature_eq_matSig, tensorSymmMat_sub_right, diagonal_sub,
      tensorSymmMat_sub_right, diagonal_sub, ← neg_sub (tensorSymmMat 2 2 A₀ (diagonal ![6, 10])),
      tensorSymmMat_sub_right, diagonal_sub, signature_neg, hs₁₂.1, hs₂₃.1, hs₃₁.1]
    omega
  refine ⟨⟨⟨by norm_num [rankFourTriple], hS₁, hS₂, hS₃⟩, by norm_num [rankFourTriple], ?_, ?_⟩,
    hmas, ?_⟩
  · change IsUnit (tensorSymmMat 2 2 A₀ (diagonal ![1, 3]) -
      tensorSymmMat 2 2 A₀ (diagonal ![-4, -1])).det
    rw [tensorSymmMat_sub_right, diagonal_sub]
    exact hs₁₂.2
  · change IsUnit (tensorSymmMat 2 2 A₀ (diagonal ![6, 10]) -
      tensorSymmMat 2 2 A₀ (diagonal ![1, 3])).det
    rw [tensorSymmMat_sub_right, diagonal_sub]
    exact hs₂₃.2
  · rw [GraphTriple.weilPhase, maslovWeilFactor, rankFourTriple, hmas, weilFactor_eq,
      show ((-1 : ℤ) : ℂ) * ((4 : ℤ) : ℂ) * (Real.pi / 4 : ℂ) * Complex.I =
        -((Real.pi : ℂ) * Complex.I) by
          push_cast
          ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
/-- Non-twin distinction between `rankTwoTriple` and `rankFourTriple`. -/
theorem rankTwo_ne_rankFour_maslov : rankTwoTriple.rank ≠ rankFourTriple.rank ∧
    rankTwoTriple.charSign ≠ rankFourTriple.charSign ∧ rankTwoTriple.maslov ≠ rankFourTriple.maslov
    ∧ rankTwoTriple.weilPhase ≠ rankFourTriple.weilPhase :=
  ⟨by decide, by decide, by linarith [rankTwoTriple_maslov_eq.2.1, rankFourTriple_maslov_eq.2.1],
    by norm_num [rankTwoTriple_maslov_eq.2.2, rankFourTriple_maslov_eq.2.2, Complex.ext_iff]⟩
/-- Sharpness 1 (`N = 2` non-trivial metaplectic cocycle in `Sp(4, ℝ)`). -/
theorem nontrivial_metaplectic_two : ∃ g : symplecticAutSubgroup (stdSymplecticForm 2),
    metaplecticCocycle 1 (stdSymplecticForm 2) (symmGraph 2 0) g g = -Complex.I ∧
    metaplecticCocycle 1 (stdSymplecticForm 2) (symmGraph 2 0) g g ≠ 1 ∧ metaplecticCocycle 1
    (stdSymplecticForm 2) (symmGraph 2 0) g g ≠ -1 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]
  have hS : S.IsSymm := isSymm_diagonal _
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks 1 0 S 1
  have hM : IsSymplecticMat 2 M := by
    simp [IsSymplecticMat, stdSymplecticMat, M, fromBlocks_transpose, fromBlocks_multiply, hS.eq]
  let g : symplecticAutSubgroup (stdSymplecticForm 2) :=
    ⟨symplecticMatAut 2 M hM, isSymplectomorphism_matAut 2 M hM⟩
  have hshear : ∀ T : Matrix (Fin 2) (Fin 2) ℝ,
      symplecticAct g.1 (symmGraph 2 T) = symmGraph 2 (S + T) := fun T ↦ by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (by rw [symplecticAct, LinearEquiv.finrank_map_eq, finrank_symmGraph, finrank_symmGraph])
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_symmGraph_iff]
    change (S + T) *ᵥ ((M *ᵥ Sum.elim p.1 p.2) ∘ Sum.inl) = ((M *ᵥ Sum.elim p.1 p.2) ∘ Sum.inr)
    rw [show (M *ᵥ Sum.elim p.1 p.2) ∘ Sum.inl = p.1 from funext fun _ ↦ by
        simp [M, fromBlocks_mulVec],
      show (M *ᵥ Sum.elim p.1 p.2) ∘ Sum.inr = S *ᵥ p.1 + p.2 from funext fun _ ↦ by
        simp [M, fromBlocks_mulVec], ← (mem_symmGraph_iff 2 T p).mp hp, add_mulVec]
  have hsS : S.signature = 2 := by norm_num [S, signature_diagonal, Fin.sum_univ_two]
  have htau : ternaryMaslov (stdSymplecticForm 2) (symmGraph 2 0)
      (symplecticAct g.1 (symmGraph 2 0)) (symplecticAct (g * g).1 (symmGraph 2 0)) = 2 := by
    have hg₁ : symplecticAct g.1 (symmGraph 2 0) = symmGraph 2 S := by simpa using hshear 0
    have hg₂ : symplecticAct (g * g).1 (symmGraph 2 0) = symmGraph 2 (S + S) := by
      rw [MulMemClass.coe_mul, symplecticAct_mul, hg₁, hshear S]
    rw [hg₁, hg₂, ternaryMaslov_symmGraph 2 isSymm_zero hS (hS.add hS), symmSignature_eq_matSig,
      symmSignature_eq_matSig, symmSignature_eq_matSig, sub_zero, add_sub_cancel_left, zero_sub,
      signature_neg, hsS, ← two_smul ℝ S, signature_smul_of_pos (by norm_num) S, hsS]
    omega
  have hval : metaplecticCocycle 1 (stdSymplecticForm 2) (symmGraph 2 0) g g = -Complex.I := by
    rw [metaplecticCocycle, htau, ← star_weilFactor, weilFactor_one_two, RCLike.star_def,
      Complex.conj_I]
  exact ⟨g, hval, by norm_num [hval, Complex.ext_iff], by norm_num [hval, Complex.ext_iff]⟩
/-- Sharpness 2 (`N = 3` odd-rank failure of fourth-root phase). -/
theorem odd_rank_fourth_pow_neg_one : ∃ L₁ L₂ L₃ : Submodule ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
    IsLagrangian (stdSymplecticForm 3) L₁ ∧ IsLagrangian (stdSymplecticForm 3) L₂ ∧ IsLagrangian
    (stdSymplecticForm 3) L₃ ∧ maslovWeilFactor 1 (stdSymplecticForm 3) L₁ L₂ L₃ ^ 4 = -1 := by
  refine ⟨symmGraph 3 (diagonal ![-3, -2, -4]), symmGraph 3 (diagonal ![1, 3, 2]),
    symmGraph 3 (diagonal ![5, 8, 9]),
    (isLagrangian_symmGraph_iff 3 _).mpr (isSymm_diagonal _),
    (isLagrangian_symmGraph_iff 3 _).mpr (isSymm_diagonal _),
    (isLagrangian_symmGraph_iff 3 _).mpr (isSymm_diagonal _), ?_⟩
  rw [maslovWeilFactor, ternaryMaslov_diag, weilFactor_pow_four (by norm_num)]
  norm_num [signature_diagonal, Fin.sum_univ_three]
/-- Sharpness 3 (`N = 2` non-symmetric graph failure of isotropy and Lagrangianity). -/
theorem not_isIsotropic_nonSymm_two : ∃ S : Matrix (Fin 2) (Fin 2) ℝ, finrank ℝ (symmGraph 2 S) = 2
    ∧ ¬ S.IsSymm ∧ ¬ IsIsotropic (stdSymplecticForm 2) (symmGraph 2 S) ∧ ¬ IsLagrangian
    (stdSymplecticForm 2) (symmGraph 2 S) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := of ![![1, 3], ![-2, 4]]
  have hnot : ¬ S.IsSymm := fun h ↦ absurd (congrFun (congrFun h 0) 1) (by norm_num [S])
  exact ⟨S, finrank_symmGraph 2 S, hnot,
    mt (isIsotropic_symmGraph_iff 2 S).mp hnot, mt (isLagrangian_symmGraph_iff 2 S).mp hnot⟩
end GroundConfigurations
end RepresentationTheory.RealReductive.TernaryMaslovCocycle
