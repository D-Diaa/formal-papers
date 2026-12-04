module

public import PaperLib.Algebra.KTheory.EvenWallGroup

/-!
# Projective $\varepsilon$-Hermitian Witt Bridge and the Ranicki–Rothenberg Exact Sequence

Following A. A. Ranicki (*The algebraic theory of surgery. I. Foundations*, *Proc. London Math.
Soc. (3)* 40 (1980), no. 1, 87–192, Propositions 1.3 and 9.1) and J. L. Shaneson (*Wall's surgery
obstruction groups for $G \times \mathbb{Z}$*, *Ann. of Math. (2)* 90 (1969), 296–334, §4), this
module establishes:

1. **Projective $\varepsilon$-Hermitian spaces and the $2 \in R^\times$ Witt isomorphism**:
   `ProjHermitianSpace`, half-invertible metabolic splitting
   `metabolic_iso_hyperbolic_of_isUnit_two`, `HermitianWittGroup`, and the symmetrization
   isomorphism `evenWallLGroupProjEquivWittOfIsUnitTwo : L_0^p(R, \sigma, \varepsilon) \simeq_+
   W^\varepsilon(R, \sigma)` (`evenWallLGroup_eq_witt_of_isUnit_two`).
2. **Ranicki–Rothenberg exact sequence**: involution-twisted dual endomorphism `dualReducedK0Endo`
   on `TauCeti.ReducedProjectiveK0 R`, $C_2$-Tate cohomology groups `TateEvenReducedK0` and
   `TateOddReducedK0`, connecting homomorphisms `rothenbergPartial1`, `l0HToP`, and
   `rothenbergDelta0`, exactness `rothenberg_tate_exact_h_p`, and the decoration isomorphism
   `evenWallHEquivPOfSubsingletonReducedK0 : L_0^h(R) \simeq_+ L_0^p(R)` when
   `Subsingleton (TauCeti.ReducedProjectiveK0 R)`.
Projection API: `l0HToP_freeWallOf`.
-/

@[expose] public section

noncomputable section

open Matrix CategoryTheory CategoryTheory.Limits

namespace SurgeryLGroup

universe u

/-! ### 1. Projective $\varepsilon$-Hermitian Spaces and the $2 \in R^\times$ Witt Bridge -/

/-- Nonsingular $\varepsilon$-Hermitian space `(Q, φ)` on a finitely generated projective left
`R`-module `Q : ProjModule R`. -/
structure ProjHermitianSpace {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u where
  /-- Underlying idempotent projective module presentation `Q`. -/
  mod : ProjModule R
  /-- Hermitian Gram matrix `gram : M_{mod.n}(R)`. -/
  gram : Matrix (Fin mod.n) (Fin mod.n) R
  /-- Left projector compatibility `π* * gram = gram`. -/
  proj_gram : invConj I mod.proj * gram = gram
  /-- Right projector compatibility `gram * π = gram`. -/
  gram_proj : gram * mod.proj = gram
  /-- $\varepsilon$-Hermitian symmetry `epsDual I gram = gram`. -/
  hermitian : epsDual I gram = gram
  /-- Unimodularity of `gram` as an isomorphism `Q ≅ Q*`. -/
  nonsingular : ∃ mu : Matrix (Fin mod.n) (Fin mod.n) R,
    mod.proj * mu = mu ∧ mu * invConj I mod.proj = mu ∧
      gram * mu = invConj I mod.proj ∧ mu * gram = mod.proj

namespace ProjHermitianSpace

variable {R : Type u} [Ring R] {I : RingWithInvolution R}

/-- Isometry `M₁ ≅ M₂` of projective $\varepsilon$-Hermitian spaces. -/
structure Isometry (M₁ M₂ : ProjHermitianSpace I) : Type u extends M₁.mod.Iso M₂.mod where
  preserve_gram : invConj I hom * M₁.gram * hom = M₂.gram

/-- Identity isometry on `M`. -/
def Isometry.refl (M : ProjHermitianSpace I) : ProjHermitianSpace.Isometry M M where
  toIso := ProjModule.Iso.refl M.mod
  preserve_gram := by dsimp [ProjModule.Iso.refl_hom]; rw [M.proj_gram, M.gram_proj]

/-- Inverse isometry `M₂ ≅ M₁` of `e : Isometry M₁ M₂`. -/
def Isometry.symm {M₁ M₂ : ProjHermitianSpace I} (e : ProjHermitianSpace.Isometry M₁ M₂) :
    ProjHermitianSpace.Isometry M₂ M₁ where
  toIso := e.toIso.symm
  preserve_gram := by
    dsimp [ProjModule.Iso.symm_hom]
    calc invConj I e.inv * M₂.gram * e.inv
      _ = invConj I (e.hom * e.inv) * M₁.gram * (e.hom * e.inv) := by
          rw [← e.preserve_gram, invConj_mul]; simp only [Matrix.mul_assoc]
      _ = M₁.gram := by rw [e.hom_mul_inv, M₁.proj_gram, M₁.gram_proj]

/-- Composite isometry `M₁ ≅ M₃`. -/
def Isometry.trans {M₁ M₂ M₃ : ProjHermitianSpace I}
    (e₁ : ProjHermitianSpace.Isometry M₁ M₂) (e₂ : ProjHermitianSpace.Isometry M₂ M₃) :
    ProjHermitianSpace.Isometry M₁ M₃ where
  toIso := e₁.toIso.trans e₂.toIso
  preserve_gram := by
    dsimp [ProjModule.Iso.trans_hom]
    calc invConj I (e₁.hom * e₂.hom) * M₁.gram * (e₁.hom * e₂.hom)
      _ = invConj I e₂.hom * (invConj I e₁.hom * M₁.gram * e₁.hom) * e₂.hom := by
          rw [invConj_mul]; simp only [Matrix.mul_assoc]
      _ = M₃.gram := by rw [e₁.preserve_gram, e₂.preserve_gram]

/-- Orthogonal direct sum `M₁ ⊥ M₂` of projective $\varepsilon$-Hermitian spaces. -/
abbrev orthSum (M₁ M₂ : ProjHermitianSpace I) : ProjHermitianSpace I where
  mod := M₁.mod.directSum M₂.mod
  gram := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁.gram 0 0 M₂.gram)
  proj_gram := by
    have hI : invConj I (M₁.mod.directSum M₂.mod).proj =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (invConj I M₁.mod.proj) 0 0 (invConj I M₂.mod.proj)) := by
      dsimp only [ProjModule.directSum_proj]
      rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero]
    rw [hI]; dsimp [Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [M₁.proj_gram, M₂.proj_gram]
  gram_proj := by
    dsimp [ProjModule.directSum_proj, Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [M₁.gram_proj, M₂.gram_proj]
  hermitian := by
    rw [epsDual_reindex, epsDual_def, invConj_fromBlocks]; simp only [invConj_zero]
    congr 1; ext (i | i) (j | j)
    · simpa [epsDual_def] using congrArg (fun X ↦ X i j) M₁.hermitian
    · simp
    · simp
    · simpa [epsDual_def] using congrArg (fun X ↦ X i j) M₂.hermitian
  nonsingular := by
    obtain ⟨mu₁, h11, h12, h13, h14⟩ := M₁.nonsingular
    obtain ⟨mu₂, h21, h22, h23, h24⟩ := M₂.nonsingular
    let e := @finSumFinEquiv M₁.mod.n M₂.mod.n
    have hI : invConj I (M₁.mod.directSum M₂.mod).proj =
        Matrix.reindex e e
          (Matrix.fromBlocks (invConj I M₁.mod.proj) 0 0 (invConj I M₂.mod.proj)) := by
      dsimp only [ProjModule.directSum_proj, e]
      rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero]
    refine ⟨Matrix.reindex e e (Matrix.fromBlocks mu₁ 0 0 mu₂), ?_, ?_, ?_, ?_⟩
    · dsimp [ProjModule.directSum_proj, Matrix.reindex, e]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [h11, h21]
    · rw [hI]; dsimp [Matrix.reindex, e]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [h12, h22]
    · rw [hI]; dsimp [Matrix.reindex, e]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [h13, h23]
    · dsimp [ProjModule.directSum_proj, Matrix.reindex, e]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [h14, h24]

/-- Split metabolic $\varepsilon$-Hermitian space `(Q ⊕ Q*, [0, π*; ε π, α])` on `Q`. -/
abbrev metabolic (I : RingWithInvolution R) (Q : ProjModule R)
    (α : Matrix (Fin Q.n) (Fin Q.n) R) (hπ_α : Q.proj * α = α) (hα_herm : epsDual I α = α) :
    ProjHermitianSpace I where
  mod := Q.directSum (Q.dual I)
  gram := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks 0 (invConj I Q.proj) ((I.eps : R) • Q.proj) α)
  proj_gram := by
    have hI : invConj I (Q.directSum (Q.dual I)).proj =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (invConj I Q.proj) 0 0 Q.proj) := by
      dsimp only [ProjModule.directSum_proj, ProjModule.dual_proj]
      rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero, invConj_invConj]
    have hId : invConj I Q.proj * invConj I Q.proj = invConj I Q.proj := by
      rw [← invConj_mul, Q.isIdem]
    rw [hI]; dsimp [Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [hId, mul_eps_smul, Q.isIdem, hπ_α]
  gram_proj := by
    have hId : invConj I Q.proj * invConj I Q.proj = invConj I Q.proj := by
      rw [← invConj_mul, Q.isIdem]
    have hα_πs : α * invConj I Q.proj = α := by
      rw [← hα_herm, epsDual_def, Matrix.smul_mul, ← invConj_mul, hπ_α]
    dsimp [ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [hId, Matrix.smul_mul, Q.isIdem, hα_πs]
  hermitian := by
    rw [epsDual_reindex, epsDual_def, invConj_fromBlocks]
    simp only [invConj_zero, invConj_invConj]
    congr 1; ext (i | i) (j | j)
    · simp
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, invConj_apply, smul_eq_mul,
        I.sigma_mul]
      rw [← mul_assoc, I.eps_central (I.sigma (Q.proj j i)), mul_assoc, I.eps_mul_sigma_eps,
        mul_one]
    · simp
    · simpa [epsDual_def] using congrArg (fun X ↦ X i j) hα_herm
  nonsingular := by
    let e := @finSumFinEquiv Q.n Q.n
    have hId : invConj I Q.proj * invConj I Q.proj = invConj I Q.proj := by
      rw [← invConj_mul, Q.isIdem]
    have hα_πs : α * invConj I Q.proj = α := by
      rw [← hα_herm, epsDual_def, Matrix.smul_mul, ← invConj_mul, hπ_α]
    have hI : invConj I (Q.directSum (Q.dual I)).proj =
        Matrix.reindex e e (Matrix.fromBlocks (invConj I Q.proj) 0 0 Q.proj) := by
      dsimp only [ProjModule.directSum_proj, ProjModule.dual_proj, e]
      rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero, invConj_invConj]
    obtain ⟨hes, hse⟩ := eps_smul_mul_sigma_smul I Q.proj Q.isIdem
    let B : Matrix (Fin Q.n) (Fin Q.n) R := -(I.sigma (I.eps : R) • α)
    refine ⟨Matrix.reindex e e
      (Matrix.fromBlocks B (I.sigma (I.eps : R) • Q.proj) (invConj I Q.proj) 0), ?_, ?_, ?_, ?_⟩
    · dsimp [ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e, B]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      simp [mul_central_smul I.sigma_eps_central, hπ_α, Q.isIdem, hId]
    · rw [hI]; dsimp [Matrix.reindex, B]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      simp [Matrix.smul_mul, hα_πs, hId, Q.isIdem]
    · rw [hI]; dsimp [Matrix.reindex, B, e]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      have h21 : ((I.eps : R) • Q.proj) * B + α * invConj I Q.proj = 0 := by
        dsimp [B]
        rw [Matrix.mul_neg, Matrix.smul_mul, mul_central_smul I.sigma_eps_central, hπ_α, hα_πs,
          smul_smul, I.eps_mul_sigma_eps, one_smul, neg_add_cancel]
      rw [hId, hes, h21]; simp
    · dsimp [ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e, B]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      have h12 : B * invConj I Q.proj + (I.sigma (I.eps : R) • Q.proj) * α = 0 := by
        dsimp [B]; rw [Matrix.neg_mul, Matrix.smul_mul, hα_πs, Matrix.smul_mul, hπ_α]; abel
      rw [hse, h12, hId]; simp

/-- Standard projective $\varepsilon$-Hermitian hyperbolic space $\mathbb{H}^\varepsilon(Q)$. -/
abbrev hyperbolic (I : RingWithInvolution R) (Q : ProjModule R) :
    ProjHermitianSpace I :=
  metabolic I Q 0 (Matrix.mul_zero _) (epsDual_zero I)

end ProjHermitianSpace

/-- **Half-Invertible Metabolic Splitting**: when $2 \in R^\times$, every split metabolic
$\varepsilon$-Hermitian space on `Q` is isometric to `ProjHermitianSpace.hyperbolic I Q`. -/
theorem metabolic_iso_hyperbolic_of_isUnit_two {R : Type u} [Ring R] (I : RingWithInvolution R)
    (h2 : IsUnit (2 : R)) (Q : ProjModule R) (α : Matrix (Fin Q.n) (Fin Q.n) R)
    (hπ_α : Q.proj * α = α) (hα_herm : epsDual I α = α) :
    Nonempty (ProjHermitianSpace.Isometry (ProjHermitianSpace.metabolic I Q α hπ_α hα_herm)
      (ProjHermitianSpace.hyperbolic I Q)) := by
  let half : R := ↑h2.unit⁻¹
  obtain ⟨hhalf_comm, hsigma_half⟩ := I.half_comm_and_sigma_eq h2
  change ∀ r : R, half * r = r * half at hhalf_comm
  change I.sigma half = half at hsigma_half
  have hα_πs : α * invConj I Q.proj = α := by
    rw [← hα_herm, epsDual_def, Matrix.smul_mul, ← invConj_mul, hπ_α]
  let c : Matrix (Fin Q.n) (Fin Q.n) R := -((half * I.sigma (I.eps : R)) • α)
  have hc_central (x : R) :
      (half * I.sigma (I.eps : R)) * x = x * (half * I.sigma (I.eps : R)) := by
    rw [mul_assoc, I.sigma_eps_central, ← mul_assoc, hhalf_comm, mul_assoc]
  have hπ_c : Q.proj * c = c := by dsimp [c]; rw [Matrix.mul_neg, mul_central_smul hc_central, hπ_α]
  have hc_πs : c * invConj I Q.proj = c := by
    dsimp [c]; rw [Matrix.neg_mul, Matrix.smul_mul, hα_πs]
  have hId : invConj I Q.proj * invConj I Q.proj = invConj I Q.proj := by
    rw [← invConj_mul, Q.isIdem]
  let e := @finSumFinEquiv Q.n Q.n
  let S0 := Matrix.fromBlocks Q.proj c 0 (invConj I Q.proj)
  let T0 := Matrix.fromBlocks Q.proj (-c) 0 (invConj I Q.proj)
  refine ⟨{
    hom := Matrix.reindex e e S0
    inv := Matrix.reindex e e T0
    proj_mul_hom := by
      dsimp [ProjHermitianSpace.metabolic, ProjModule.directSum_proj, ProjModule.dual_proj,
        Matrix.reindex, e, S0]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Q.isIdem, hπ_c, hId]
    hom_mul_proj := by
      dsimp [ProjHermitianSpace.hyperbolic, ProjHermitianSpace.metabolic, ProjModule.directSum_proj,
        ProjModule.dual_proj, Matrix.reindex, e, S0]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Q.isIdem, hc_πs, hId]
    proj_mul_inv := by
      dsimp [ProjHermitianSpace.hyperbolic, ProjHermitianSpace.metabolic, ProjModule.directSum_proj,
        ProjModule.dual_proj, Matrix.reindex, e, T0]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Q.isIdem, hπ_c, hId]
    inv_mul_proj := by
      dsimp [ProjHermitianSpace.metabolic, ProjModule.directSum_proj, ProjModule.dual_proj,
        Matrix.reindex, e, T0]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Q.isIdem, hc_πs, hId]
    hom_mul_inv := by
      dsimp [ProjHermitianSpace.metabolic, ProjModule.directSum_proj, ProjModule.dual_proj,
        Matrix.reindex, e, S0, T0]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Q.isIdem, hπ_c, hc_πs, hId]
    inv_mul_hom := by
      dsimp [ProjHermitianSpace.hyperbolic, ProjHermitianSpace.metabolic, ProjModule.directSum_proj,
        ProjModule.dual_proj, Matrix.reindex, e, S0, T0]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Q.isIdem, hπ_c, hc_πs, hId]
    preserve_gram := ?_ }⟩
  have h1 : ((I.eps : R) • Q.proj) * c = -(half • α) := by
    rw [Matrix.smul_mul, hπ_c]; dsimp [c]
    ext i j; simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, mul_neg]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← hhalf_comm (I.eps : R), mul_assoc half, I.eps_mul_sigma_eps,
      mul_one]
  have h2_c : invConj I c = -(half • α) := by
    ext i j
    have hαij := congrArg (fun M ↦ M i j) hα_herm
    simp only [epsDual_apply] at hαij
    change I.sigma (-(half * I.sigma (I.eps : R) * α j i)) = -(half * α i j)
    rw [I.sigma_neg, I.sigma_mul, I.sigma_mul, I.sigma_sigma, hsigma_half]
    congr 1
    calc I.sigma (α j i) * ((I.eps : R) * half)
      _ = ((I.sigma (α j i) * (I.eps : R)) * half) := (mul_assoc _ _ _).symm
      _ = (((I.eps : R) * I.sigma (α j i)) * half) := by rw [I.eps_central (I.sigma (α j i))]
      _ = α i j * half := by rw [hαij]
      _ = half * α i j := (hhalf_comm (α i j)).symm
  have hc_πs' : invConj I c * invConj I Q.proj = invConj I c := by
    rw [← invConj_mul, hπ_c]
  have h22 : ((I.eps : R) • Q.proj) * c + (invConj I c * invConj I Q.proj + Q.proj * α) *
      invConj I Q.proj = 0 := by
    rw [hc_πs', hπ_α, Matrix.add_mul, hc_πs', hα_πs, h1, h2_c]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply]
    have htwo : half * α i j + half * α i j = α i j := by
      rw [← two_mul, ← mul_assoc, h2.mul_val_inv, one_mul]
    calc -(half * α i j) + (-(half * α i j) + α i j)
      _ = -(half * α i j + half * α i j) + α i j := by abel
      _ = 0 := by rw [htwo, neg_add_cancel]
  rw [invConj_reindex]; dsimp [ProjHermitianSpace.hyperbolic, ProjHermitianSpace.metabolic,
    Matrix.reindex, e, S0]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, invConj_fromBlocks]
  simp only [invConj_zero, invConj_invConj]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [hId, hId, mul_eps_smul, Q.isIdem, h22, Matrix.smul_mul, Q.isIdem]

/-- Defining relations for `HermitianWittGroup I`. -/
inductive HermitianWittRel {R : Type u} [Ring R] (I : RingWithInvolution R) :
    FreeAbelianGroup (ProjHermitianSpace I) → Prop
  /-- Orthogonal-sum additivity. -/
  | orthSum (M₁ M₂ : ProjHermitianSpace I) :
      HermitianWittRel I (FreeAbelianGroup.of (M₁.orthSum M₂) - FreeAbelianGroup.of M₁ -
        FreeAbelianGroup.of M₂)
  /-- Hermitian isometry invariance. -/
  | isometry {M₁ M₂ : ProjHermitianSpace I} (e : ProjHermitianSpace.Isometry M₁ M₂) :
      HermitianWittRel I (FreeAbelianGroup.of M₁ - FreeAbelianGroup.of M₂)
  /-- Vanishing of split metabolic spaces. -/
  | metabolic (Q : ProjModule R) (α : Matrix (Fin Q.n) (Fin Q.n) R)
      (hπ_α : Q.proj * α = α) (hα_herm : epsDual I α = α) :
      HermitianWittRel I (FreeAbelianGroup.of (ProjHermitianSpace.metabolic I Q α hπ_α hα_herm))

/-- Projective $\varepsilon$-Hermitian Witt group $W^\varepsilon(R, \sigma)$. -/
abbrev HermitianWittGroup {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u :=
  FreeAbelianGroup (ProjHermitianSpace I) ⧸ AddSubgroup.closure {x | HermitianWittRel I x}

/-- Symmetrization `(Q, [ψ]) ↦ (Q, λ_ψ)` from `ProjQuadraticSpace` to `ProjHermitianSpace`. -/
abbrev ProjQuadraticSpace.toHermitian {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : ProjQuadraticSpace I) : ProjHermitianSpace I where
  mod := P.mod
  gram := epsSymm I P.psi
  proj_gram := P.proj_epsSymm
  gram_proj := P.epsSymm_proj
  hermitian := epsDual_epsSymm I P.psi
  nonsingular := P.nonsingular

/-- Inverse quadratic space `(Q, [½ φ])` on `M : ProjHermitianSpace I` when $2 \in R^\times$. -/
abbrev ProjHermitianSpace.toQuadraticOfIsUnitTwo {R : Type u} [Ring R] {I : RingWithInvolution R}
    (h2 : IsUnit (2 : R)) (M : ProjHermitianSpace I) : ProjQuadraticSpace I :=
  let half : R := ↑h2.unit⁻¹
  { mod := M.mod
    psi := half • M.gram
    proj_psi := by
      obtain ⟨hhalf_comm, _⟩ := I.half_comm_and_sigma_eq h2
      rw [mul_central_smul hhalf_comm, M.proj_gram]
    psi_proj := by rw [Matrix.smul_mul, M.gram_proj]
    nonsingular := by
      obtain ⟨hhalf_comm, hsigma_half⟩ := I.half_comm_and_sigma_eq h2
      have hsym : epsSymm I (half • M.gram) = M.gram := by
        rw [epsSymm_def]
        have hd : epsDual I (half • M.gram) = half • M.gram := by
          have h1 : epsDual I (half • M.gram) = half • epsDual I M.gram := by
            ext i j; simp only [epsDual_apply, Matrix.smul_apply, smul_eq_mul]
            rw [I.sigma_mul, hsigma_half, ← mul_assoc, ← hhalf_comm _, ← mul_assoc,
              hhalf_comm (I.eps : R), mul_assoc]
          rw [h1, M.hermitian]
        rw [hd, ← add_smul, ← two_mul, h2.mul_val_inv, one_smul]
      rw [hsym]; exact M.nonsingular }

/-- **Quadratic–Hermitian Witt Group Isomorphism when $2 \in R^\times$**: symmetrization induces
$L_0^p(R, \sigma, \varepsilon) \xrightarrow{\sim} W^\varepsilon(R, \sigma)$
(Ranicki, *Proc. LMS* 40 (1980), Prop. 1.3). -/
def evenWallLGroupProjEquivWittOfIsUnitTwo {R : Type u} [Ring R] (I : RingWithInvolution R)
    (h2 : IsUnit (2 : R)) :
    evenWallLGroup .p I ≃+ HermitianWittGroup I := by
  let half : R := ↑h2.unit⁻¹
  obtain ⟨hhalf_comm, hsigma_half⟩ := I.half_comm_and_sigma_eq h2
  change ∀ r : R, half * r = r * half at hhalf_comm
  change I.sigma half = half at hsigma_half
  have hepsDual_half {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
      epsDual I (half • A) = half • epsDual I A := by
    ext i j; simp only [epsDual_apply, Matrix.smul_apply, smul_eq_mul]
    rw [I.sigma_mul, hsigma_half, ← mul_assoc, ← hhalf_comm _, ← mul_assoc, hhalf_comm (I.eps : R),
      mul_assoc]
  let wittOf (M : ProjHermitianSpace I) : HermitianWittGroup I :=
    QuotientAddGroup.mk' (AddSubgroup.closure {x | HermitianWittRel I x}) (FreeAbelianGroup.of M)
  have hwitt_orth (M₁ M₂ : ProjHermitianSpace I) :
      wittOf (M₁.orthSum M₂) = wittOf M₁ + wittOf M₂ := by
    change QuotientAddGroup.mk' _ _ = QuotientAddGroup.mk' _ _ + QuotientAddGroup.mk' _ _
    rw [← map_add, ← sub_eq_zero, ← map_sub, sub_add_eq_sub_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (HermitianWittRel.orthSum M₁ M₂))
  have hwitt_congr {M₁ M₂ : ProjHermitianSpace I} (e : ProjHermitianSpace.Isometry M₁ M₂) :
      wittOf M₁ = wittOf M₂ := by
    change QuotientAddGroup.mk' _ _ = QuotientAddGroup.mk' _ _
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (HermitianWittRel.isometry e))
  have hwitt_met (Q : ProjModule R) (α : Matrix (Fin Q.n) (Fin Q.n) R) (h1 : Q.proj * α = α)
      (h3 : epsDual I α = α) : wittOf (ProjHermitianSpace.metabolic I Q α h1 h3) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (HermitianWittRel.metabolic Q α h1 h3))
  have hhalf_mul {m n p : ℕ} (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
      (C : Matrix (Fin n) (Fin p) R) :
      invConj I A * ((↑h2.unit⁻¹ : R) • B) * C = (↑h2.unit⁻¹ : R) • (invConj I A * B * C) := by
    rw [mul_central_smul (I.half_comm_and_sigma_eq h2).1, Matrix.smul_mul]
  let toW : evenWallLGroup .p I →+ HermitianWittGroup I :=
    QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun P ↦ wittOf P.toHermitian)
      fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
        rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
        rcases hy with ⟨P, Q⟩ | ⟨e⟩ | ⟨Q⟩
        · rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
            FreeAbelianGroup.lift_apply_of]
          have h1 : ProjHermitianSpace.Isometry (P.orthSum Q).toHermitian
              (P.toHermitian.orthSum Q.toHermitian) :=
            { toIso := ProjModule.Iso.refl _
              preserve_gram := by
                dsimp only [ProjModule.Iso.refl_hom]
                rw [(P.orthSum Q).toHermitian.proj_gram, (P.orthSum Q).toHermitian.gram_proj]
                dsimp only [ProjQuadraticSpace.toHermitian, ProjQuadraticSpace.orthSum_psi,
                  ProjHermitianSpace.orthSum]
                rw [epsSymm_reindex, epsSymm_def, epsDual_def, invConj_fromBlocks]
                simp only [invConj_zero]
                congr 1; ext (i | i) (j | j) <;> simp [epsSymm_def] }
          rw [hwitt_congr h1, hwitt_orth]; abel
        · rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
          refine hwitt_congr { toIso := e.toIso, preserve_gram := ?_ }
          dsimp [ProjQuadraticSpace.toHermitian]
          rw [← epsSymm_conj, e.preserve_psi, epsSymm_def, epsSymm_def, epsDual_add,
            epsDual_sub, epsDual_epsDual]; abel
        · rw [FreeAbelianGroup.lift_apply_of]
          have h1 : ProjHermitianSpace.Isometry (projHyperbolic I Q).toHermitian
              (ProjHermitianSpace.hyperbolic I Q) :=
            { toIso := ProjModule.Iso.refl _
              preserve_gram := by
                dsimp only [ProjModule.Iso.refl_hom]
                rw [(projHyperbolic I Q).toHermitian.proj_gram,
                  (projHyperbolic I Q).toHermitian.gram_proj]
                dsimp only [ProjQuadraticSpace.toHermitian, projHyperbolic_psi,
                  ProjHermitianSpace.hyperbolic, ProjHermitianSpace.metabolic]
                rw [epsSymm_reindex, epsSymm_def, epsDual_def, invConj_fromBlocks]
                simp only [invConj_zero, invConj_invConj]
                congr 1; ext (i | i) (j | j) <;> simp }
          rw [hwitt_congr h1]; exact hwitt_met Q 0 _ _) hx
  let toL : HermitianWittGroup I →+ evenWallLGroup .p I :=
    QuotientAddGroup.lift _
      (FreeAbelianGroup.lift fun M : ProjHermitianSpace I ↦
        projWallOf (M.toQuadraticOfIsUnitTwo h2))
      fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
        rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
        rcases hy with ⟨M₁, M₂⟩ | ⟨e⟩ | ⟨Q, α, hπ_α, hα_herm⟩
        · rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
            FreeAbelianGroup.lift_apply_of]
          have h1 : ProjQuadraticSpace.Isometry ((M₁.orthSum M₂).toQuadraticOfIsUnitTwo h2)
              ((M₁.toQuadraticOfIsUnitTwo h2).orthSum (M₂.toQuadraticOfIsUnitTwo h2)) :=
            { toIso := ProjModule.Iso.refl _
              skew := 0
              preserve_psi := by
                dsimp only [ProjModule.Iso.refl_hom]
                rw [((M₁.orthSum M₂).toQuadraticOfIsUnitTwo h2).proj_psi,
                  ((M₁.orthSum M₂).toQuadraticOfIsUnitTwo h2).psi_proj]
                dsimp [ProjHermitianSpace.toQuadraticOfIsUnitTwo, ProjHermitianSpace.orthSum,
                  ProjQuadraticSpace.orthSum_psi, Matrix.reindex]
                ext i j; dsimp [Matrix.submatrix_apply]
                rcases finSumFinEquiv.symm i with a | a <;>
                  rcases finSumFinEquiv.symm j with b | b <;> simp }
          rw [projWallOf_congr h1, projWallOf_orthSum]; abel
        · rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
          refine projWallOf_congr { toIso := e.toIso, skew := 0, preserve_psi := ?_ }
          dsimp [ProjHermitianSpace.toQuadraticOfIsUnitTwo]
          rw [epsDual_zero, sub_self, add_zero, hhalf_mul, e.preserve_gram]
        · rw [FreeAbelianGroup.lift_apply_of]
          obtain ⟨eMet⟩ := metabolic_iso_hyperbolic_of_isUnit_two I h2 Q α hπ_α hα_herm
          have hIso1 : ProjQuadraticSpace.Isometry
              ((ProjHermitianSpace.metabolic I Q α hπ_α hα_herm).toQuadraticOfIsUnitTwo h2)
              ((ProjHermitianSpace.hyperbolic I Q).toQuadraticOfIsUnitTwo h2) :=
            { toIso := eMet.toIso
              skew := 0
              preserve_psi := by
                dsimp only [ProjHermitianSpace.toQuadraticOfIsUnitTwo]
                rw [epsDual_zero, sub_self, add_zero, hhalf_mul, eMet.preserve_gram] }
          let B0 : Matrix (Fin Q.n ⊕ Fin Q.n) (Fin Q.n ⊕ Fin Q.n) R :=
            Matrix.fromBlocks 0 (-(half • invConj I Q.proj)) 0 0
          have hIso2 : ProjQuadraticSpace.Isometry
              ((ProjHermitianSpace.hyperbolic I Q).toQuadraticOfIsUnitTwo h2)
              (projHyperbolic I Q) :=
            { toIso := ProjModule.Iso.refl _
              skew := Matrix.reindex finSumFinEquiv finSumFinEquiv B0
              preserve_psi := by
                dsimp only [ProjModule.Iso.refl_hom]
                rw [((ProjHermitianSpace.hyperbolic I Q).toQuadraticOfIsUnitTwo h2).proj_psi,
                  ((ProjHermitianSpace.hyperbolic I Q).toQuadraticOfIsUnitTwo h2).psi_proj]
                rw [epsDual_reindex]
                dsimp [ProjHermitianSpace.toQuadraticOfIsUnitTwo, ProjHermitianSpace.hyperbolic,
                  ProjHermitianSpace.metabolic, projHyperbolic_psi, B0]
                ext i j; dsimp [Matrix.reindex, Matrix.submatrix_apply]
                rcases finSumFinEquiv.symm i with a | a <;>
                  rcases finSumFinEquiv.symm j with b | b
                · simp
                · simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.neg_apply,
                    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, I.sigma_zero, mul_zero, sub_zero,
                    smul_eq_mul]
                  have htwo : half * invConj I Q.proj a b + half * invConj I Q.proj a b =
                      invConj I Q.proj a b := by
                    rw [← two_mul, ← mul_assoc, h2.mul_val_inv, one_mul]
                  exact (add_neg_cancel_right _ _).symm.trans
                    (congrArg (fun x ↦ x + -(half * invConj I Q.proj a b)) htwo)
                · simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.zero_apply,
                    Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, invConj_apply, smul_eq_mul,
                    zero_add, zero_sub, I.sigma_neg, I.sigma_mul, I.sigma_sigma, hsigma_half,
                    mul_neg, neg_neg]
                  rw [← mul_assoc, hhalf_comm (I.eps : R), mul_assoc, hhalf_comm (Q.proj a b)]
                · simp }
          rw [projWallOf_congr (hIso1.trans hIso2), projWallOf_hyperbolic]) hx
  refine AddMonoidHom.toAddEquiv toW toL ?_ ?_
  · refine DFunLike.ext _ _ fun z ↦ ?_
    obtain ⟨P, rfl⟩ := exists_projWallOf_eq z
    change toL (toW (projWallOf P)) = projWallOf P
    dsimp [toW, toL, projWallOf_def, wittOf]
    symm
    refine projWallOf_congr
      { toIso := ProjModule.Iso.refl P.mod
        skew := half • P.psi
        preserve_psi := ?_ }
    dsimp only [ProjModule.Iso.refl_hom]
    rw [P.proj_psi, P.psi_proj]
    change P.psi = half • epsSymm I P.psi + (half • P.psi - epsDual I (half • P.psi))
    rw [epsSymm_def, hepsDual_half]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have htwo : half * P.psi i j + half * P.psi i j = P.psi i j := by
      rw [← two_mul, ← mul_assoc, h2.mul_val_inv, one_mul]
    calc P.psi i j
      _ = half * P.psi i j + half * P.psi i j := htwo.symm
      _ = half * (P.psi i j + epsDual I P.psi i j) +
            (half * P.psi i j - half * epsDual I P.psi i j) := by
          rw [mul_add]; abel
  · refine DFunLike.ext _ _ fun q ↦ QuotientAddGroup.induction_on q fun w ↦ ?_
    have hM (M : ProjHermitianSpace I) :
        wittOf ((M.toQuadraticOfIsUnitTwo h2).toHermitian) = wittOf M := by
      refine hwitt_congr { toIso := ProjModule.Iso.refl M.mod, preserve_gram := ?_ }
      dsimp only [ProjModule.Iso.refl_hom]
      rw [((M.toQuadraticOfIsUnitTwo h2).toHermitian).proj_gram,
        ((M.toQuadraticOfIsUnitTwo h2).toHermitian).gram_proj]
      change epsSymm I (half • M.gram) = M.gram
      rw [epsSymm_def, hepsDual_half, M.hermitian, ← add_smul, ← two_mul, h2.mul_val_inv, one_smul]
    change (toW.comp toL) (QuotientAddGroup.mk' _ w) = QuotientAddGroup.mk' _ w
    refine FreeAbelianGroup.induction_on w (by simp)
      (fun M ↦ by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.lift_mk', FreeAbelianGroup.lift_apply_of, toW, toL, projWallOf_def]
        exact hM M)
      (fun M _ ↦ by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, map_neg, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.lift_mk', FreeAbelianGroup.lift_apply_of, toW, toL, projWallOf_def]
        exact congrArg Neg.neg (hM M))
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])

theorem evenWallLGroup_eq_witt_of_isUnit_two {R : Type u} [Ring R] (I : RingWithInvolution R)
    (h2 : IsUnit (2 : R)) :
    Nonempty (evenWallLGroup .p I ≃+ HermitianWittGroup I) :=
  ⟨evenWallLGroupProjEquivWittOfIsUnitTwo I h2⟩

/-! ### 2. Involution-Twisted Dual on $\widetilde{K}_0(R)$ and the Ranicki–Rothenberg Sequence -/

namespace ProjModule

variable {R : Type u} [Ring R]

/-- Commutativity `Q₁ ⊕ Q₂ ≅ Q₂ ⊕ Q₁` of `ProjModule.directSum`. -/
def directSumCommIso (Q₁ Q₂ : ProjModule R) : (Q₁.directSum Q₂).Iso (Q₂.directSum Q₁) :=
  Iso.ofLinearEquiv <|
    (directSumCarrierEquiv Q₁ Q₂).trans <|
    (LinearEquiv.prodComm R Q₁.carrier Q₂.carrier).trans <|
    (directSumCarrierEquiv Q₂ Q₁).symm

/-- Associativity `(Q₁ ⊕ Q₂) ⊕ Q₃ ≅ Q₁ ⊕ (Q₂ ⊕ Q₃)` of `ProjModule.directSum`. -/
def directSumAssocIso (Q₁ Q₂ Q₃ : ProjModule R) :
    ((Q₁.directSum Q₂).directSum Q₃).Iso (Q₁.directSum (Q₂.directSum Q₃)) :=
  Iso.ofLinearEquiv <|
    (directSumCarrierEquiv (Q₁.directSum Q₂) Q₃).trans <|
    ((directSumCarrierEquiv Q₁ Q₂).prodCongr (LinearEquiv.refl R Q₃.carrier)).trans <|
    (LinearEquiv.prodAssoc R Q₁.carrier Q₂.carrier Q₃.carrier).trans <|
    ((LinearEquiv.refl R Q₁.carrier).prodCongr (directSumCarrierEquiv Q₂ Q₃).symm).trans <|
    (directSumCarrierEquiv Q₁ (Q₂.directSum Q₃)).symm

/-- Direct-sum functoriality of `ProjModule.Iso`. -/
def Iso.directSum {Q₁ Q₂ S₁ S₂ : ProjModule R} (e₁ : Q₁.Iso Q₂) (e₂ : S₁.Iso S₂) :
    (Q₁.directSum S₁).Iso (Q₂.directSum S₂) :=
  Iso.ofLinearEquiv <|
    (directSumCarrierEquiv Q₁ S₁).trans <|
    (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv).trans <|
    (directSumCarrierEquiv Q₂ S₂).symm

/-- Additivity `free R (a + b) ≅ free R a ⊕ free R b` of free presentations. -/
def freeAddIso (S : Type u) [Ring S] (a b : ℕ) :
    (ProjModule.free S (a + b)).Iso ((ProjModule.free S a).directSum (ProjModule.free S b)) := by
  let splitEquiv : (Fin (a + b) → S) ≃ₗ[S] (Fin a → S) × (Fin b → S) :=
    { toFun := fun f ↦ (f ∘ finSumFinEquiv ∘ Sum.inl, f ∘ finSumFinEquiv ∘ Sum.inr)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
      left_inv := fun f ↦ by
        ext k; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
        rcases x with i | j <;> simp
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext; simp) (by ext; simp) }
  exact Iso.ofLinearEquiv <|
    (freeCarrierEquiv S (a + b)).trans <|
    splitEquiv.trans <|
    ((freeCarrierEquiv S a).symm.prodCongr (freeCarrierEquiv S b).symm).trans <|
    (directSumCarrierEquiv (ProjModule.free S a) (ProjModule.free S b)).symm

/-- Existence of a complementary `ProjModule R` presentation with `free R m ≅ Q ⊕ N`. -/
theorem exists_complement (Q : ProjModule R) :
    ∃ (N : ProjModule R) (m : ℕ), Nonempty ((ProjModule.free R m).Iso (Q.directSum N)) := by
  obtain ⟨M, _, _, _, _, m, ⟨eQM⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin R Q.carrier
  let Mobj : (TauCeti.finiteProjectiveModules R).FullSubcategory :=
    ⟨ModuleCat.of R M, TauCeti.finiteProjectiveModules_iff.mpr ⟨‹_›, ‹_›⟩⟩
  obtain ⟨N, eN⟩ := ofFinProjObj Mobj
  refine ⟨N, m, ⟨Iso.ofLinearEquiv ?_⟩⟩
  exact (freeCarrierEquiv R m).trans <|
    eQM.symm.trans <|
    ((LinearEquiv.refl R Q.carrier).prodCongr eN.symm).trans <|
    (directSumCarrierEquiv Q N).symm

/-- Equality in `TauCeti.ReducedProjectiveK0 R` iff `Q₁ ⊕ R^{a₁} ≅ Q₂ ⊕ R^{a₂}` for free ranks
`a₁, a₂`. -/
theorem reducedK0Class_eq_iff {Q₁ Q₂ : ProjModule R} :
    Q₁.reducedK0Class = Q₂.reducedK0Class ↔
      ∃ a₁ a₂ : ℕ,
        Nonempty ((Q₁.directSum (ProjModule.free R a₁)).Iso
          (Q₂.directSum (ProjModule.free R a₂))) := by
  constructor
  · intro heq
    obtain ⟨N, b, ⟨e₂⟩⟩ := exists_complement Q₂
    have h0 : (Q₁.directSum N).reducedK0Class = 0 := by
      rw [reducedK0Class_directSum, heq, ← reducedK0Class_directSum,
        ← reducedK0Class_congr e₂, reducedK0Class_free]
    obtain ⟨k, m, ⟨e₁⟩⟩ := (reducedK0Class_eq_zero_iff (Q₁.directSum N)).mp h0
    refine ⟨b + k, m, ⟨?_⟩⟩
    have hL : (Q₁.directSum (ProjModule.free R (b + k))).Iso
        (((Q₁.directSum N).directSum (ProjModule.free R k)).directSum Q₂) :=
      (Iso.directSum (.refl Q₁) (freeAddIso R b k)).trans <|
      (Iso.directSum (.refl Q₁) (Iso.directSum e₂ (.refl _))).trans <|
      (Iso.directSum (.refl Q₁)
        ((Iso.directSum (directSumCommIso Q₂ N) (.refl _)).trans <|
          (directSumAssocIso N Q₂ _).trans <|
          Iso.directSum (.refl N) (directSumCommIso Q₂ _))).trans <|
      (directSumAssocIso Q₁ N _).symm.trans <|
      (directSumAssocIso (Q₁.directSum N) _ Q₂).symm
    exact hL.trans ((Iso.directSum e₁.symm (.refl Q₂)).trans (directSumCommIso _ Q₂))
  · rintro ⟨a₁, a₂, ⟨e⟩⟩
    have h := reducedK0Class_congr e
    simpa using h

end ProjModule

/-- Involution-twisted dual endomorphism `[Q] ↦ [Q*]` on `TauCeti.ReducedProjectiveK0 R`. -/
def dualReducedK0Endo {R : Type u} [Ring R] (I : RingWithInvolution R) :
    TauCeti.ReducedProjectiveK0 R →+ TauCeti.ReducedProjectiveK0 R := by
  let invar : TauCeti.SplitK0.AdditiveInvariant
      (TauCeti.finiteProjectiveModules R).FullSubcategory (TauCeti.ReducedProjectiveK0 R) :=
    { obj := fun X ↦ ((ProjModule.ofFinProjObj X).1.dual I).reducedK0Class
      map_iso := fun {X Y} e ↦ by
        let pX := ProjModule.ofFinProjObj X
        let pY := ProjModule.ofFinProjObj Y
        let lin : pX.1.carrier ≃ₗ[R] pY.1.carrier :=
          pX.2.trans ((((TauCeti.finiteProjectiveModules R).ι.mapIso e).toLinearEquiv).trans
            pY.2.symm)
        exact ProjModule.reducedK0Class_congr ((ProjModule.Iso.ofLinearEquiv lin).dual I).symm
      map_biprod := fun X Y ↦ by
        let pX := ProjModule.ofFinProjObj X
        let pY := ProjModule.ofFinProjObj Y
        let pXY := ProjModule.ofFinProjObj (X ⊞ Y)
        let lin : pXY.1.carrier ≃ₗ[R] (pX.1.directSum pY.1).carrier :=
          pXY.2.trans <|
            (TauCeti.FiniteProjectiveModules.biprodLinearEquiv X Y).trans <|
            (pX.2.symm.prodCongr pY.2.symm).trans <|
            (ProjModule.directSumCarrierEquiv pX.1 pY.1).symm
        have hiso := ((ProjModule.Iso.ofLinearEquiv lin).dual I).symm
        have hd := ProjModule.dual_directSum I pX.1 pY.1
        rw [ProjModule.reducedK0Class_congr hiso, hd, ProjModule.reducedK0Class_directSum] }
  let φ : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) →+
      TauCeti.ReducedProjectiveK0 R :=
    (TauCeti.SplitK0.lift invar).comp
      (TauCeti.finiteProjectiveModulesFromSplitEquiv R).symm.toAddMonoidHom
  refine TauCeti.ReducedProjectiveK0.lift φ ?_
  dsimp [φ]
  rw [TauCeti.finiteProjectiveModulesFromSplitEquiv_symm_of, TauCeti.SplitK0.lift_of]
  dsimp only [invar]
  let pU := ProjModule.ofFinProjObj (TauCeti.freeUnitObj R)
  let e1 : (Fin 1 → R) ≃ₗ[R] R :=
    { toFun := fun f ↦ f 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun r _ ↦ r
      left_inv := fun f ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  let lin : pU.1.carrier ≃ₗ[R] (ProjModule.free R 1).carrier :=
    pU.2.trans ((ProjModule.freeUnitLinearEquiv R).trans
      (e1.symm.trans (ProjModule.freeCarrierEquiv R 1).symm))
  have hiso := ((ProjModule.Iso.ofLinearEquiv lin).dual I).symm
  have hfree := ProjModule.dual_free I 1
  rw [ProjModule.reducedK0Class_congr hiso, hfree, ProjModule.reducedK0Class_free]

@[simp] theorem dualReducedK0Endo_reducedK0Class {R : Type u} [Ring R] (I : RingWithInvolution R)
    (Q : ProjModule R) :
    dualReducedK0Endo I Q.reducedK0Class = (Q.dual I).reducedK0Class := by
  unfold dualReducedK0Endo
  rw [ProjModule.reducedK0Class_def, TauCeti.ReducedProjectiveK0.lift_mk, AddMonoidHom.coe_comp,
    Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    TauCeti.finiteProjectiveModulesFromSplitEquiv_symm_of, TauCeti.SplitK0.lift_of]
  let pQ := ProjModule.ofFinProjObj Q.projObj
  exact ProjModule.reducedK0Class_congr ((ProjModule.Iso.ofLinearEquiv pQ.2).dual I).symm

@[simp] theorem dualReducedK0Endo_involutive {R : Type u} [Ring R] (I : RingWithInvolution R)
    (x : TauCeti.ReducedProjectiveK0 R) :
    dualReducedK0Endo I (dualReducedK0Endo I x) = x := by
  obtain ⟨Q, rfl⟩ := ProjModule.exists_reducedK0Class_eq x
  rw [dualReducedK0Endo_reducedK0Class, dualReducedK0Endo_reducedK0Class, ProjModule.dual_dual]

/-- Norm endomorphism `id + dualReducedK0Endo I` on `TauCeti.ReducedProjectiveK0 R`. -/
def reducedK0NormEndo {R : Type u} [Ring R] (I : RingWithInvolution R) :
    TauCeti.ReducedProjectiveK0 R →+ TauCeti.ReducedProjectiveK0 R :=
  AddMonoidHom.id _ + dualReducedK0Endo I

/-- Difference endomorphism `id - dualReducedK0Endo I` on `TauCeti.ReducedProjectiveK0 R`. -/
def reducedK0DiffEndo {R : Type u} [Ring R] (I : RingWithInvolution R) :
    TauCeti.ReducedProjectiveK0 R →+ TauCeti.ReducedProjectiveK0 R :=
  AddMonoidHom.id _ - dualReducedK0Endo I

/-- Even $C_2$-Tate group $\{x \in \widetilde{K}_0(R) \mid x = x^*\} / \{y + y^*\}$ receiving
$\delta_0 : L_0^p(R) \to \widehat{H}^0(C_2; \widetilde{K}_0(R))$. -/
abbrev TateEvenReducedK0 {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u :=
  (reducedK0DiffEndo I).ker ⧸
    (reducedK0NormEndo I).range.comap (reducedK0DiffEndo I).ker.subtype

/-- Odd $C_2$-Tate group $\{x \in \widetilde{K}_0(R) \mid x + x^* = 0\} / \{y - y^*\}$ mapping via
$\partial_1 : \widehat{H}^1(C_2; \widetilde{K}_0(R)) \to L_0^h(R)$. -/
abbrev TateOddReducedK0 {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u :=
  (reducedK0NormEndo I).ker ⧸
    (reducedK0DiffEndo I).range.comap (reducedK0NormEndo I).ker.subtype

/-- Forgetful homomorphism $L_0^h(R, \sigma, \varepsilon) \to L_0^p(R, \sigma, \varepsilon)$. -/
def l0HToP {R : Type u} [Ring R] (I : RingWithInvolution R) :
    evenWallLGroup .h I →+ evenWallLGroup .p I :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun F : QuadraticFormSpace I ↦ projWallOf (ProjQuadraticSpace.ofFree F))
    fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
      rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      rcases hy with ⟨F₁, F₂⟩ | ⟨e⟩ | ⟨k⟩
      · rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of,
          projWallOf_congr (ProjQuadraticSpace.ofFreeOrthSumIso F₁ F₂),
          projWallOf_orthSum]; abel
      · rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          projWallOf_congr (ProjQuadraticSpace.ofFreeIso e), sub_self]
      · rw [FreeAbelianGroup.lift_apply_of, projWallOf_congr (ofFreeHyperbolicIso I k),
          projWallOf_hyperbolic]) hx

theorem l0HToP_freeWallOf {R : Type u} [Ring R] (I : RingWithInvolution R)
    (F : QuadraticFormSpace I) :
    l0HToP I (freeWallOf F) = projWallOf (ProjQuadraticSpace.ofFree F) := rfl

/-- Rothenberg obstruction map $\delta_0 : L_0^p(R, \sigma, \varepsilon) \to
\mathrm{TateEvenReducedK0}\;I$ sending `[P]` to `[P.mod]`. -/
def rothenbergDelta0 {R : Type u} [Ring R] (I : RingWithInvolution R) :
    evenWallLGroup .p I →+ TateEvenReducedK0 I := by
  let N := (reducedK0NormEndo I).range.comap (reducedK0DiffEndo I).ker.subtype
  let kElem (P : ProjQuadraticSpace I) : (reducedK0DiffEndo I).ker :=
    ⟨P.mod.reducedK0Class, by
      obtain ⟨e⟩ := P.nonempty_mod_iso_dual
      change P.mod.reducedK0Class - dualReducedK0Endo I P.mod.reducedK0Class = 0
      rw [dualReducedK0Endo_reducedK0Class, ← ProjModule.reducedK0Class_congr e, sub_self]⟩
  let mkT (P : ProjQuadraticSpace I) : TateEvenReducedK0 I := QuotientAddGroup.mk' N (kElem P)
  refine QuotientAddGroup.lift _ (FreeAbelianGroup.lift mkT)
    fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
      rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      rcases hy with ⟨P, Q⟩ | @⟨P, Q, e⟩ | ⟨Q⟩
      · rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of]
        dsimp only [mkT]; rw [← map_sub, ← map_sub]
        have h0 : kElem (P.orthSum Q) - kElem P - kElem Q = 0 := Subtype.ext (by simp [kElem])
        rw [h0, map_zero]
      · rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
        dsimp only [mkT]; rw [← map_sub]
        have h0 : kElem P - kElem Q = 0 :=
          Subtype.ext (by simp [kElem, ProjModule.reducedK0Class_congr e.toIso])
        rw [h0, map_zero]
      · rw [FreeAbelianGroup.lift_apply_of]; dsimp only [mkT]
        refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨Q.reducedK0Class, ?_⟩
        change Q.reducedK0Class + dualReducedK0Endo I Q.reducedK0Class =
          (projHyperbolic I Q).mod.reducedK0Class
        simp) hx

theorem free_iso_hyperbolic_of_norm_eq_zero {R : Type u} [Ring R] (I : RingWithInvolution R)
    (Q : ProjModule R) (hQ : reducedK0NormEndo I Q.reducedK0Class = 0) :
    ∃ (k m : ℕ), Nonempty
      ((ProjModule.free R m).Iso
        (projHyperbolic I (Q.directSum (ProjModule.free R k))).mod) := by
  have hmod0 : (projHyperbolic I Q).mod.reducedK0Class = 0 := by
    simpa [projHyperbolic_mod, reducedK0NormEndo] using hQ
  obtain ⟨k, m, ⟨e⟩⟩ := (ProjModule.reducedK0Class_eq_zero_iff (projHyperbolic I Q).mod).mp hmod0
  refine ⟨k, m + k, ⟨?_⟩⟩
  have hfree_dual := ProjModule.dual_free I k
  let eR : (ProjModule.free R (m + k)).Iso
      (((Q.directSum (Q.dual I)).directSum (ProjModule.free R k)).directSum
        ((ProjModule.free R k).dual I)) :=
    (ProjModule.freeAddIso R m k).trans
      (ProjModule.Iso.directSum e (by rw [hfree_dual]; exact ProjModule.Iso.refl _))
  have eReord : (((Q.directSum (Q.dual I)).directSum (ProjModule.free R k)).directSum
      ((ProjModule.free R k).dual I)).Iso
      ((Q.directSum (ProjModule.free R k)).directSum
        ((Q.directSum (ProjModule.free R k)).dual I)) :=
    by
      have hd := ProjModule.dual_directSum I Q (ProjModule.free R k)
      rw [hd]
      exact (ProjModule.Iso.directSum
          ((ProjModule.directSumAssocIso Q (Q.dual I) _).trans <|
            (ProjModule.Iso.directSum (.refl Q) (ProjModule.directSumCommIso _ _)).trans <|
            (ProjModule.directSumAssocIso Q _ (Q.dual I)).symm)
          (.refl _)).trans <|
        ProjModule.directSumAssocIso (Q.directSum (ProjModule.free R k)) (Q.dual I) _
  exact eR.trans eReord

/-- Connecting homomorphism $\partial_1 : \mathrm{TateOddReducedK0}\;I \to
L_0^h(R, \sigma, \varepsilon)$ sending `[Q]` with `[Q] + [Q*] = 0` to `[H_ε(Q ⊕ R^k)]`. -/
def rothenbergPartial1 {R : Type u} [Ring R] (I : RingWithInvolution R) :
    TateOddReducedK0 I →+ evenWallLGroup .h I := by
  let hypClass (Q : ProjModule R) (hQ : reducedK0NormEndo I Q.reducedK0Class = 0) :
      evenWallLGroup .h I :=
    let hEx := free_iso_hyperbolic_of_norm_eq_zero I Q hQ
    let k := hEx.choose
    let m := hEx.choose_spec.choose
    let u := hEx.choose_spec.choose_spec.some
    freeWallOf ((projHyperbolic I (Q.directSum (ProjModule.free R k))).pullbackFree u)
  have hhyp_spec (Q : ProjModule R) (hQ : reducedK0NormEndo I Q.reducedK0Class = 0)
      (k m : ℕ) (u : (ProjModule.free R m).Iso
        (projHyperbolic I (Q.directSum (ProjModule.free R k))).mod) :
      hypClass Q hQ =
        freeWallOf ((projHyperbolic I (Q.directSum (ProjModule.free R k))).pullbackFree u) := by
    let hEx := free_iso_hyperbolic_of_norm_eq_zero I Q hQ
    let k₀ := hEx.choose
    let m₀ := hEx.choose_spec.choose
    let u₀ := hEx.choose_spec.choose_spec.some
    change freeWallOf ((projHyperbolic I (Q.directSum (ProjModule.free R k₀))).pullbackFree u₀) = _
    let F₀ := (projHyperbolic I (Q.directSum (ProjModule.free R k₀))).pullbackFree u₀
    let F₁ := (projHyperbolic I (Q.directSum (ProjModule.free R k))).pullbackFree u
    have eMod : ((Q.directSum (ProjModule.free R k₀)).directSum (ProjModule.free R k)).Iso
        ((Q.directSum (ProjModule.free R k)).directSum (ProjModule.free R k₀)) :=
      (ProjModule.directSumAssocIso Q _ _).trans <|
        (ProjModule.Iso.directSum (.refl Q) (ProjModule.directSumCommIso _ _)).trans <|
        (ProjModule.directSumAssocIso Q _ _).symm
    have eHyp : ProjQuadraticSpace.Isometry
        (ProjQuadraticSpace.ofFree (F₀.orthSum (quadraticHyperbolic I k)))
        (ProjQuadraticSpace.ofFree (F₁.orthSum (quadraticHyperbolic I k₀))) :=
      (ProjQuadraticSpace.ofFreeOrthSumIso F₀ (quadraticHyperbolic I k)).trans <|
      (ProjQuadraticSpace.Isometry.orthSum
        ((projHyperbolic I _).pullbackFreeIso u₀).symm (ofFreeHyperbolicIso I k)).trans <|
      (projHyperbolicDirectSumIso I _ _).symm.trans <|
      (projHyperbolicIso I eMod).trans <|
      (projHyperbolicDirectSumIso I _ _).trans <|
      (ProjQuadraticSpace.Isometry.orthSum
        ((projHyperbolic I _).pullbackFreeIso u) (ofFreeHyperbolicIso I k₀).symm).trans <|
      (ProjQuadraticSpace.ofFreeOrthSumIso F₁ (quadraticHyperbolic I k₀)).symm
    have hcongr := freeWallOf_congr (ProjQuadraticSpace.isoOfOfFree eHyp)
    simpa [freeWallOf_orthSum] using hcongr
  have hhyp_eq_of_class {Q₁ Q₂ : ProjModule R}
      (h₁ : reducedK0NormEndo I Q₁.reducedK0Class = 0)
      (h₂ : reducedK0NormEndo I Q₂.reducedK0Class = 0)
      (heq : Q₁.reducedK0Class = Q₂.reducedK0Class) :
      hypClass Q₁ h₁ = hypClass Q₂ h₂ := by
    obtain ⟨a₁, a₂, ⟨eQ⟩⟩ := ProjModule.reducedK0Class_eq_iff.mp heq
    obtain ⟨k₁, m₁, ⟨u₁⟩⟩ := free_iso_hyperbolic_of_norm_eq_zero I Q₁ h₁
    obtain ⟨k₂, m₂, ⟨u₂⟩⟩ := free_iso_hyperbolic_of_norm_eq_zero I Q₂ h₂
    rw [hhyp_spec Q₁ h₁ k₁ m₁ u₁, hhyp_spec Q₂ h₂ k₂ m₂ u₂]
    let F₁ := (projHyperbolic I (Q₁.directSum (ProjModule.free R k₁))).pullbackFree u₁
    let F₂ := (projHyperbolic I (Q₂.directSum (ProjModule.free R k₂))).pullbackFree u₂
    have eMod : ((Q₁.directSum (ProjModule.free R k₁)).directSum (ProjModule.free R (a₁ + k₂))).Iso
        ((Q₂.directSum (ProjModule.free R k₂)).directSum (ProjModule.free R (a₂ + k₁))) :=
      (ProjModule.Iso.directSum (.refl _) (ProjModule.freeAddIso R a₁ k₂)).trans <|
      (ProjModule.directSumAssocIso Q₁ _ _).trans <|
      (ProjModule.Iso.directSum (.refl Q₁)
        ((ProjModule.directSumAssocIso _ _ _).symm.trans <|
          (ProjModule.Iso.directSum (ProjModule.directSumCommIso _ _) (.refl _)).trans <|
          ProjModule.directSumAssocIso _ _ _)).trans <|
      (ProjModule.directSumAssocIso Q₁ _ _).symm.trans <|
      (ProjModule.Iso.directSum eQ (.refl _)).trans <|
      (ProjModule.directSumAssocIso Q₂ _ _).trans <|
      (ProjModule.Iso.directSum (.refl Q₂)
        ((ProjModule.Iso.directSum (.refl _) (ProjModule.directSumCommIso _ _)).trans <|
          (ProjModule.directSumAssocIso _ _ _).symm.trans <|
          (ProjModule.Iso.directSum (ProjModule.directSumCommIso _ _) (.refl _)).trans <|
          (ProjModule.directSumAssocIso _ _ _).trans <|
          ProjModule.Iso.directSum (.refl _) (ProjModule.freeAddIso R a₂ k₁).symm)).trans <|
      (ProjModule.directSumAssocIso Q₂ _ _).symm
    have eHyp : ProjQuadraticSpace.Isometry
        (ProjQuadraticSpace.ofFree (F₁.orthSum (quadraticHyperbolic I (a₁ + k₂))))
        (ProjQuadraticSpace.ofFree (F₂.orthSum (quadraticHyperbolic I (a₂ + k₁)))) :=
      (ProjQuadraticSpace.ofFreeOrthSumIso F₁ _).trans <|
      (ProjQuadraticSpace.Isometry.orthSum
        ((projHyperbolic I _).pullbackFreeIso u₁).symm (ofFreeHyperbolicIso I _)).trans <|
      (projHyperbolicDirectSumIso I _ _).symm.trans <|
      (projHyperbolicIso I eMod).trans <|
      (projHyperbolicDirectSumIso I _ _).trans <|
      (ProjQuadraticSpace.Isometry.orthSum
        ((projHyperbolic I _).pullbackFreeIso u₂) (ofFreeHyperbolicIso I _).symm).trans <|
      (ProjQuadraticSpace.ofFreeOrthSumIso F₂ _).symm
    simpa [freeWallOf_orthSum] using freeWallOf_congr (ProjQuadraticSpace.isoOfOfFree eHyp)
  let rawFn (x : (reducedK0NormEndo I).ker) : evenWallLGroup .h I :=
    let Q := (ProjModule.exists_reducedK0Class_eq x.1).choose
    have hQx : Q.reducedK0Class = x.1 := (ProjModule.exists_reducedK0Class_eq x.1).choose_spec
    hypClass Q (by rw [hQx]; exact x.2)
  have hraw_eq (x : (reducedK0NormEndo I).ker) (Q : ProjModule R) (hQx : Q.reducedK0Class = x.1) :
      rawFn x = hypClass Q (by rw [hQx]; exact x.2) :=
    hhyp_eq_of_class
      (by rw [(ProjModule.exists_reducedK0Class_eq x.1).choose_spec]; exact x.2)
      (by rw [hQx]; exact x.2)
      ((ProjModule.exists_reducedK0Class_eq x.1).choose_spec.trans hQx.symm)
  let rawHom : (reducedK0NormEndo I).ker →+ evenWallLGroup .h I :=
    { toFun := rawFn
      map_zero' := by
        rw [hraw_eq 0 (ProjModule.free R 0) (ProjModule.reducedK0Class_free R 0)]
        have h00 : (projHyperbolic I ((ProjModule.free R 0).directSum (ProjModule.free R 0))).mod =
            ProjModule.free R 0 := by
          rw [projHyperbolic_mod, ProjModule.free_zero_directSum_free_zero,
            ProjModule.dual_free, ProjModule.free_zero_directSum_free_zero]
        let u0 : (ProjModule.free R 0).Iso
            (projHyperbolic I ((ProjModule.free R 0).directSum (ProjModule.free R 0))).mod :=
          by rw [h00]; exact ProjModule.Iso.refl _
        rw [hhyp_spec _ (by simp [reducedK0NormEndo]) 0 0 u0]
        have hF0 : ((projHyperbolic I ((ProjModule.free R 0).directSum
            (ProjModule.free R 0))).pullbackFree u0) = QuadraticFormSpace.zero I :=
          QuadraticFormSpace.ext_zero _ rfl
        rw [hF0, freeWallOf_zero]
      map_add' := fun x₁ x₂ ↦ by
        obtain ⟨Q₁, hQ₁⟩ := ProjModule.exists_reducedK0Class_eq x₁.1
        obtain ⟨Q₂, hQ₂⟩ := ProjModule.exists_reducedK0Class_eq x₂.1
        have h1 : reducedK0NormEndo I Q₁.reducedK0Class = 0 := by rw [hQ₁]; exact x₁.2
        have h2 : reducedK0NormEndo I Q₂.reducedK0Class = 0 := by rw [hQ₂]; exact x₂.2
        have h12 : reducedK0NormEndo I (Q₁.directSum Q₂).reducedK0Class = 0 := by
          rw [ProjModule.reducedK0Class_directSum, map_add, h1, h2, add_zero]
        rw [hraw_eq x₁ Q₁ hQ₁, hraw_eq x₂ Q₂ hQ₂,
          hraw_eq (x₁ + x₂) (Q₁.directSum Q₂) (by simp [hQ₁, hQ₂])]
        obtain ⟨k₁, m₁, ⟨u₁⟩⟩ := free_iso_hyperbolic_of_norm_eq_zero I Q₁ h1
        obtain ⟨k₂, m₂, ⟨u₂⟩⟩ := free_iso_hyperbolic_of_norm_eq_zero I Q₂ h2
        let F₁ := (projHyperbolic I (Q₁.directSum (ProjModule.free R k₁))).pullbackFree u₁
        let F₂ := (projHyperbolic I (Q₂.directSum (ProjModule.free R k₂))).pullbackFree u₂
        have eMod : ((Q₁.directSum Q₂).directSum (ProjModule.free R (k₁ + k₂))).Iso
            ((Q₁.directSum (ProjModule.free R k₁)).directSum
              (Q₂.directSum (ProjModule.free R k₂))) :=
          (ProjModule.Iso.directSum (.refl _) (ProjModule.freeAddIso R k₁ k₂)).trans <|
          (ProjModule.directSumAssocIso Q₁ Q₂ _).trans <|
          (ProjModule.Iso.directSum (.refl Q₁)
            ((ProjModule.directSumAssocIso Q₂ _ _).symm.trans <|
              (ProjModule.Iso.directSum (ProjModule.directSumCommIso Q₂ _) (.refl _)).trans <|
              ProjModule.directSumAssocIso _ Q₂ _)).trans <|
          (ProjModule.directSumAssocIso Q₁ _ _).symm
        let eSum := projHyperbolicDirectSumIso I (Q₁.directSum (ProjModule.free R k₁))
          (Q₂.directSum (ProjModule.free R k₂))
        let u12 : (ProjModule.free R (m₁ + m₂)).Iso
            (projHyperbolic I ((Q₁.directSum Q₂).directSum (ProjModule.free R (k₁ + k₂)))).mod :=
          (ProjModule.freeAddIso R m₁ m₂).trans <|
          (ProjModule.Iso.directSum u₁ u₂).trans <|
          eSum.toIso.symm.trans (projHyperbolicIso I eMod).toIso.symm
        rw [hhyp_spec Q₁ h1 k₁ m₁ u₁, hhyp_spec Q₂ h2 k₂ m₂ u₂,
          hhyp_spec (Q₁.directSum Q₂) h12 (k₁ + k₂) (m₁ + m₂) u12, ← freeWallOf_orthSum]
        refine freeWallOf_congr (ProjQuadraticSpace.isoOfOfFree ?_)
        exact ((projHyperbolic I _).pullbackFreeIso u12).symm.trans <|
          (projHyperbolicIso I eMod).trans <|
          eSum.trans <|
          (ProjQuadraticSpace.Isometry.orthSum
            ((projHyperbolic I _).pullbackFreeIso u₁)
            ((projHyperbolic I _).pullbackFreeIso u₂)).trans <|
          (ProjQuadraticSpace.ofFreeOrthSumIso F₁ F₂).symm }
  refine QuotientAddGroup.lift _ rawHom ?_
  rintro ⟨x, hx⟩ ⟨y, hy : y - dualReducedK0Endo I y = x⟩
  obtain ⟨M, rfl⟩ := ProjModule.exists_reducedK0Class_eq y
  obtain ⟨N, b, ⟨eMN⟩⟩ := ProjModule.exists_complement (M.dual I)
  have hMN_class : (M.directSum N).reducedK0Class = x := by
    have hN : N.reducedK0Class = -dualReducedK0Endo I M.reducedK0Class := by
      have h0 := ProjModule.reducedK0Class_congr eMN
      rw [ProjModule.reducedK0Class_free, ProjModule.reducedK0Class_directSum,
        ← dualReducedK0Endo_reducedK0Class] at h0
      exact eq_neg_of_add_eq_zero_right h0.symm
    rw [ProjModule.reducedK0Class_directSum, hN, ← sub_eq_add_neg, hy]
  change rawFn ⟨x, hx⟩ = 0
  rw [hraw_eq ⟨x, hx⟩ (M.directSum N) hMN_class]
  have eHyp : ProjQuadraticSpace.Isometry
      (projHyperbolic I ((M.directSum N).directSum (ProjModule.free R 0)))
      (ProjQuadraticSpace.ofFree (quadraticHyperbolic I b)) :=
    (projHyperbolicDirectSumIso I (M.directSum N) (ProjModule.free R 0)).trans <|
    (ProjQuadraticSpace.Isometry.orthSum (.refl _) (projHyperbolicZeroIsoZero I)).trans <|
    (ProjQuadraticSpace.orthSumZeroIso _).trans <|
    (projHyperbolicDirectSumIso I M N).trans <|
    (ProjQuadraticSpace.Isometry.orthSum
      (projDualHyperbolicIso I M).symm
      (.refl _)).trans <|
    (projHyperbolicDirectSumIso I (M.dual I) N).symm.trans <|
    (projHyperbolicIso I eMN.symm).trans <|
    (ofFreeHyperbolicIso I b).symm
  let u : (ProjModule.free R (b + b)).Iso
      (projHyperbolic I ((M.directSum N).directSum (ProjModule.free R 0))).mod :=
    eHyp.toIso.symm
  rw [hhyp_spec (M.directSum N) (by rw [hMN_class]; exact hx) 0 (b + b) u]
  have hIsoFree : ((projHyperbolic I ((M.directSum N).directSum
      (ProjModule.free R 0))).pullbackFree u).Isometry (quadraticHyperbolic I b) :=
    ProjQuadraticSpace.isoOfOfFree
      (((projHyperbolic I _).pullbackFreeIso u).symm.trans eHyp)
  rw [freeWallOf_congr hIsoFree, freeWallOf_hyperbolic]

/-- **Ranicki–Rothenberg Exact Sequence** at $L_0^h(R)$ and $L_0^p(R)$:
$\widehat{H}^1(C_2; \widetilde{K}_0(R)) \xrightarrow{\partial_1} L_0^h(R, \sigma, \varepsilon)
\to L_0^p(R, \sigma, \varepsilon) \xrightarrow{\delta_0} \widehat{H}^0(C_2; \widetilde{K}_0(R))$
is exact at both $L_0^h(R)$ and $L_0^p(R)$ (Ranicki, *Proc. LMS* 40 (1980), Prop. 9.1). -/
theorem rothenberg_tate_exact_h_p {R : Type u} [Ring R] (I : RingWithInvolution R) :
    (rothenbergPartial1 I).range = (l0HToP I).ker ∧
      (l0HToP I).range = (rothenbergDelta0 I).ker := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    obtain ⟨Q, hQx⟩ := ProjModule.exists_reducedK0Class_eq x
    have hQ : reducedK0NormEndo I Q.reducedK0Class = 0 := by rw [hQx]; exact hx
    change l0HToP I (rothenbergPartial1 I (QuotientAddGroup.mk' _ ⟨x, hx⟩)) = 0
    dsimp [rothenbergPartial1]
    let Q₀ := (ProjModule.exists_reducedK0Class_eq x).choose
    have hQ₀ : reducedK0NormEndo I Q₀.reducedK0Class = 0 := by
      rw [(ProjModule.exists_reducedK0Class_eq x).choose_spec]; exact hx
    let hEx := free_iso_hyperbolic_of_norm_eq_zero I Q₀ hQ₀
    let k := hEx.choose
    let u := hEx.choose_spec.choose_spec.some
    change l0HToP I (freeWallOf ((projHyperbolic I
      (Q₀.directSum (ProjModule.free R k))).pullbackFree u)) = 0
    rw [l0HToP_freeWallOf,
      ← projWallOf_congr ((projHyperbolic I _).pullbackFreeIso u), projWallOf_hyperbolic]
  · intro z hz
    obtain ⟨F, rfl⟩ := exists_freeWallOf_eq z
    rw [AddMonoidHom.mem_ker, l0HToP_freeWallOf, projWallOf_eq_zero_iff] at hz
    obtain ⟨Q₁, Q₂, ⟨e⟩⟩ := hz
    obtain ⟨N, b, ⟨eN⟩⟩ := ProjModule.exists_complement Q₁
    let Q := Q₂.directSum N
    have eTot : ProjQuadraticSpace.Isometry
        (ProjQuadraticSpace.ofFree (F.orthSum (quadraticHyperbolic I b)))
        (projHyperbolic I Q) :=
      (ProjQuadraticSpace.ofFreeOrthSumIso F (quadraticHyperbolic I b)).trans <|
      (ProjQuadraticSpace.Isometry.orthSum (.refl _)
        ((ofFreeHyperbolicIso I b).trans (projHyperbolicIso I eN))).trans <|
      (ProjQuadraticSpace.Isometry.orthSum (.refl _)
        (projHyperbolicDirectSumIso I Q₁ N)).trans <|
      (ProjQuadraticSpace.orthSumAssocIso _ _ _).symm.trans <|
      (ProjQuadraticSpace.Isometry.orthSum e (.refl _)).trans <|
      (projHyperbolicDirectSumIso I Q₂ N).symm
    have hQ_norm : reducedK0NormEndo I Q.reducedK0Class = 0 := by
      have h0 := ProjModule.reducedK0Class_congr eTot.toIso
      simpa [ProjQuadraticSpace.ofFree_mod, projHyperbolic_mod, reducedK0NormEndo] using h0.symm
    let t : TateOddReducedK0 I := QuotientAddGroup.mk' _ ⟨Q.reducedK0Class, hQ_norm⟩
    refine ⟨t, ?_⟩
    dsimp [t, rothenbergPartial1]
    let Q₀ := (ProjModule.exists_reducedK0Class_eq Q.reducedK0Class).choose
    have hQ₀_eq : Q₀.reducedK0Class = Q.reducedK0Class :=
      (ProjModule.exists_reducedK0Class_eq Q.reducedK0Class).choose_spec
    have hQ₀ : reducedK0NormEndo I Q₀.reducedK0Class = 0 := by rw [hQ₀_eq]; exact hQ_norm
    let hEx := free_iso_hyperbolic_of_norm_eq_zero I Q₀ hQ₀
    let k₀ := hEx.choose
    let u₀ := hEx.choose_spec.choose_spec.some
    let F₀ := (projHyperbolic I (Q₀.directSum (ProjModule.free R k₀))).pullbackFree u₀
    change freeWallOf F₀ = freeWallOf F
    obtain ⟨a₁, a₂, ⟨eQ⟩⟩ := ProjModule.reducedK0Class_eq_iff.mp hQ₀_eq
    have eMod : ((Q₀.directSum (ProjModule.free R k₀)).directSum (ProjModule.free R a₁)).Iso
        (Q.directSum (ProjModule.free R (a₂ + k₀))) :=
      (ProjModule.directSumAssocIso Q₀ _ _).trans <|
      (ProjModule.Iso.directSum (.refl Q₀) (ProjModule.directSumCommIso _ _)).trans <|
      (ProjModule.directSumAssocIso Q₀ _ _).symm.trans <|
      (ProjModule.Iso.directSum eQ (.refl _)).trans <|
      (ProjModule.directSumAssocIso Q _ _).trans <|
      ProjModule.Iso.directSum (.refl Q) (ProjModule.freeAddIso R a₂ k₀).symm
    have eHyp : ProjQuadraticSpace.Isometry
        (ProjQuadraticSpace.ofFree (F₀.orthSum (quadraticHyperbolic I a₁)))
        (ProjQuadraticSpace.ofFree
          ((F.orthSum (quadraticHyperbolic I b)).orthSum (quadraticHyperbolic I (a₂ + k₀)))) :=
      (ProjQuadraticSpace.ofFreeOrthSumIso F₀ _).trans <|
      (ProjQuadraticSpace.Isometry.orthSum
        ((projHyperbolic I _).pullbackFreeIso u₀).symm (ofFreeHyperbolicIso I a₁)).trans <|
      (projHyperbolicDirectSumIso I _ _).symm.trans <|
      (projHyperbolicIso I eMod).trans <|
      (projHyperbolicDirectSumIso I Q _).trans <|
      (ProjQuadraticSpace.Isometry.orthSum eTot.symm (ofFreeHyperbolicIso I _).symm).trans <|
      (ProjQuadraticSpace.ofFreeOrthSumIso _ _).symm
    have hcongr := freeWallOf_congr (ProjQuadraticSpace.isoOfOfFree eHyp)
    simpa [freeWallOf_orthSum] using hcongr
  · rintro _ ⟨w, rfl⟩
    obtain ⟨F, rfl⟩ := exists_freeWallOf_eq w
    rw [AddMonoidHom.mem_ker, l0HToP_freeWallOf]
    dsimp [rothenbergDelta0, projWallOf_def]
    refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨0, ?_⟩
    simp
  · intro z hz
    obtain ⟨P, rfl⟩ := exists_projWallOf_eq z
    rw [AddMonoidHom.mem_ker] at hz
    simp only [rothenbergDelta0, projWallOf_def, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.lift_mk', FreeAbelianGroup.lift_apply_of] at hz
    obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    have hy' : y + dualReducedK0Endo I y = P.mod.reducedK0Class := by
      simpa [reducedK0NormEndo] using hy
    obtain ⟨Q, hQ⟩ := ProjModule.exists_reducedK0Class_eq (-y)
    let P₁ := P.orthSum (projHyperbolic I Q)
    have hP₁_zero : P₁.mod.reducedK0Class = 0 := by
      dsimp [P₁, ProjQuadraticSpace.orthSum_mod, projHyperbolic_mod]
      rw [ProjModule.reducedK0Class_directSum, ProjModule.reducedK0Class_directSum,
        ← hy', ← dualReducedK0Endo_reducedK0Class, hQ, map_neg]
      abel
    obtain ⟨k, m, ⟨e⟩⟩ := (ProjModule.reducedK0Class_eq_zero_iff P₁.mod).mp hP₁_zero
    let P₂ := P₁.orthSum (projHyperbolic I (ProjModule.free R k))
    have hfree_dual := ProjModule.dual_free I k
    let u : (ProjModule.free R (m + k)).Iso P₂.mod :=
      (ProjModule.freeAddIso R m k).trans <|
      (ProjModule.Iso.directSum e (by rw [hfree_dual]; exact ProjModule.Iso.refl _)).trans <|
      ProjModule.directSumAssocIso P₁.mod (ProjModule.free R k) _
    let F := P₂.pullbackFree u
    refine ⟨freeWallOf F, ?_⟩
    rw [l0HToP_freeWallOf, ← projWallOf_congr (P₂.pullbackFreeIso u)]
    dsimp [P₂, P₁]
    rw [projWallOf_orthSum, projWallOf_orthSum, projWallOf_hyperbolic, projWallOf_hyperbolic,
      add_zero, add_zero]

/-- When `Subsingleton (TauCeti.ReducedProjectiveK0 R)` (e.g. `R = ℤ` or any PID/field),
`l0HToP I` is an isomorphism $L_0^h(R, \sigma, \varepsilon) \simeq_+
L_0^p(R, \sigma, \varepsilon)$. -/
def evenWallHEquivPOfSubsingletonReducedK0 {R : Type u} [Ring R] (I : RingWithInvolution R)
    [Subsingleton (TauCeti.ReducedProjectiveK0 R)] :
    evenWallLGroup .h I ≃+ evenWallLGroup .p I := by
  obtain ⟨hex1, hex0⟩ := rothenberg_tate_exact_h_p I
  refine AddEquiv.ofBijective (l0HToP I) ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, ← hex1, eq_bot_iff]
    rintro _ ⟨q, rfl⟩
    have hsub : Subsingleton (TateOddReducedK0 I) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦
        congrArg QuotientAddGroup.mk (Subsingleton.elim x y)⟩
    rw [Subsingleton.elim q 0, map_zero]; rfl
  · rw [← AddMonoidHom.range_eq_top, hex0, eq_top_iff]
    intro z _
    rw [AddMonoidHom.mem_ker]
    have hsub : Subsingleton (TateEvenReducedK0 I) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦
        congrArg QuotientAddGroup.mk (Subsingleton.elim x y)⟩
    exact Subsingleton.elim _ _

end SurgeryLGroup
