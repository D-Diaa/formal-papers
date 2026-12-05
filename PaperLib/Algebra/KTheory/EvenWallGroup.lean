module

public import PaperLib.Algebra.KTheory.QuadraticInvolutionForm

/-!
# Projective $\varepsilon$-Quadratic Spaces and Even Wall Surgery $L_0^X$-Groups

Following C. T. C. Wall (*Surgery on Compact Manifolds*, Academic Press, 1970; 2nd ed., AMS, 1999,
Chapters 5–6) and A. A. Ranicki (*The algebraic theory of surgery. I. Foundations*, *Proc. London
Math. Soc. (3)* 40 (1980), no. 1, 87–192, §§1–3), this module constructs:

1. **Projective $\varepsilon$-quadratic spaces**: `ProjQuadraticSpace`, `Isometry`, `ofFree`,
   `pullbackFree`, `orthSum`, `projHyperbolic`, swap isometry `projDualHyperbolicIso`, and
   diagonal hyperbolic cancellation `projOrthSumNegIso`.
2. **Even Wall surgery $L_0^X$-groups ($X \in \{s, h, p\}$)**: `SimpleWallRel`, `FreeWallRel`,
   `ProjWallRel`, `evenWallLGroup`, `evenWallLGroup_neg_eq`, single-space representability,
   Witt-stabilization criterion `projWallOf_eq_zero_iff`, and the integer decoration coincidence
   `evenWallSEquivHInt : L_0^s(\mathbb{Z}) \simeq_+ L_0^h(\mathbb{Z})`.
Projection API: `ofFree_mod`, `ofFree_psi`, `pullbackFree_psi`, `orthSum_mod`, `orthSum_psi`,
`projHyperbolic_mod`, `projHyperbolic_psi`, `projWallOf_def`.
-/

@[expose] public section

noncomputable section

open Matrix CategoryTheory CategoryTheory.Limits

namespace SurgeryLGroup

universe u

/-! ### 1. Projective $\varepsilon$-Quadratic Spaces and Even Wall $L_0^X$-Groups -/

theorem mul_central_smul {R : Type u} [Ring R] {l m n : Type*} [Fintype m]
    {c : R} (hc : ∀ x : R, c * x = x * c) (A : Matrix l m R) (B : Matrix m n R) :
    A * (c • B) = c • (A * B) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← hc (A i k), mul_assoc]

theorem eps_smul_mul_sigma_smul {R : Type u} [Ring R] (I : RingWithInvolution R) {n : Type*}
    [Fintype n] (M : Matrix n n R) (hM : M * M = M) :
    ((I.eps : R) • M) * (I.sigma (I.eps : R) • M) = M ∧
      (I.sigma (I.eps : R) • M) * ((I.eps : R) • M) = M := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.smul_mul, mul_central_smul I.sigma_eps_central, smul_smul, I.eps_mul_sigma_eps,
      one_smul, hM]
  · rw [Matrix.smul_mul, mul_central_smul I.eps_central, smul_smul, I.sigma_eps_mul_eps,
      one_smul, hM]

/-- Nonsingular split $\varepsilon$-quadratic space `(Q, [ψ])` on a finitely generated projective
left `R`-module `Q : ProjModule R`. -/
structure ProjQuadraticSpace {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u where
  /-- Underlying idempotent projective module presentation `Q`. -/
  mod : ProjModule R
  /-- Representative matrix `ψ : M_{mod.n}(R)` of `[ψ] ∈ Q_ε(Q)`. -/
  psi : Matrix (Fin mod.n) (Fin mod.n) R
  /-- Left projector compatibility `π* * ψ = ψ`. -/
  proj_psi : invConj I mod.proj * psi = psi
  /-- Right projector compatibility `ψ * π = ψ`. -/
  psi_proj : psi * mod.proj = psi
  /-- Nonsingularity of `λ_ψ = epsSymm I psi` as an isomorphism `Q ≅ Q*`. -/
  nonsingular : ∃ mu : Matrix (Fin mod.n) (Fin mod.n) R,
    mod.proj * mu = mu ∧ mu * invConj I mod.proj = mu ∧
      epsSymm I psi * mu = invConj I mod.proj ∧ mu * epsSymm I psi = mod.proj

namespace ProjQuadraticSpace

variable {R : Type u} [Ring R] {I : RingWithInvolution R}

theorem proj_epsSymm (P : ProjQuadraticSpace I) :
    invConj I P.mod.proj * epsSymm I P.psi = epsSymm I P.psi := by
  rw [epsSymm_def, epsDual_def, Matrix.mul_add, P.proj_psi, mul_eps_smul, ← invConj_mul,
    P.psi_proj]

theorem epsSymm_proj (P : ProjQuadraticSpace I) :
    epsSymm I P.psi * P.mod.proj = epsSymm I P.psi := by
  have h : invConj I P.psi * P.mod.proj = invConj I P.psi := by
    calc invConj I P.psi * P.mod.proj
      _ = invConj I (invConj I P.mod.proj * P.psi) := by rw [invConj_mul, invConj_invConj]
      _ = invConj I P.psi := by rw [P.proj_psi]
  rw [epsSymm_def, epsDual_def, Matrix.add_mul, P.psi_proj, eps_smul_mul, h]

/-- Nonsingularity exhibits a module isomorphism `P.mod ≅ P.mod.dual I`. -/
theorem nonempty_mod_iso_dual (P : ProjQuadraticSpace I) :
    Nonempty (P.mod.Iso (P.mod.dual I)) := by
  obtain ⟨mu, h1, h2, h3, h4⟩ := P.nonsingular
  exact ⟨⟨mu, epsSymm I P.psi, h1, h2, P.proj_epsSymm, P.epsSymm_proj, h4, h3⟩⟩

/-- Isometry `P ≅ Q` of projective $\varepsilon$-quadratic spaces. -/
structure Isometry (P Q : ProjQuadraticSpace I) : Type u extends P.mod.Iso Q.mod where
  /-- Skew-shift matrix `skew` witnessing equality in `Q_ε(Q)`. -/
  skew : Matrix (Fin Q.mod.n) (Fin Q.mod.n) R
  preserve_psi : invConj I hom * P.psi * hom = Q.psi + (skew - epsDual I skew)

/-- Identity isometry on `P`. -/
def Isometry.refl (P : ProjQuadraticSpace I) : ProjQuadraticSpace.Isometry P P where
  toIso := ProjModule.Iso.refl P.mod
  skew := 0
  preserve_psi := by dsimp [ProjModule.Iso.refl_hom]; rw [P.proj_psi, P.psi_proj]; simp

/-- Inverse isometry `Q ≅ P` of `e : Isometry P Q`. -/
def Isometry.symm {P Q : ProjQuadraticSpace I} (e : ProjQuadraticSpace.Isometry P Q) :
    ProjQuadraticSpace.Isometry Q P where
  toIso := e.toIso.symm
  skew := -(invConj I e.inv * e.skew * e.inv)
  preserve_psi := by
    have h1 := congrArg (fun M ↦ invConj I e.inv * M * e.inv) e.preserve_psi
    have hL : invConj I e.inv * (invConj I e.hom * P.psi * e.hom) * e.inv = P.psi := by
      calc invConj I e.inv * (invConj I e.hom * P.psi * e.hom) * e.inv
        _ = invConj I (e.hom * e.inv) * P.psi * (e.hom * e.inv) := by
            rw [invConj_mul]; simp only [Matrix.mul_assoc]
        _ = P.psi := by rw [e.hom_mul_inv, P.proj_psi, P.psi_proj]
    rw [hL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← epsDual_conj I e.inv e.skew] at h1
    rw [h1, epsDual_neg]; abel

/-- Composite isometry `P ≅ S` of `e₁ : Isometry P Q` and `e₂ : Isometry Q S`. -/
def Isometry.trans {P Q S : ProjQuadraticSpace I}
    (e₁ : ProjQuadraticSpace.Isometry P Q) (e₂ : ProjQuadraticSpace.Isometry Q S) :
    ProjQuadraticSpace.Isometry P S where
  toIso := e₁.toIso.trans e₂.toIso
  skew := invConj I e₂.hom * e₁.skew * e₂.hom + e₂.skew
  preserve_psi := by
    dsimp [ProjModule.Iso.trans_hom]
    calc invConj I (e₁.hom * e₂.hom) * P.psi * (e₁.hom * e₂.hom)
      _ = invConj I e₂.hom * (invConj I e₁.hom * P.psi * e₁.hom) * e₂.hom := by
          rw [invConj_mul]; simp only [Matrix.mul_assoc]
      _ = S.psi + ((invConj I e₂.hom * e₁.skew * e₂.hom + e₂.skew) -
            epsDual I (invConj I e₂.hom * e₁.skew * e₂.hom + e₂.skew)) := by
          rw [e₁.preserve_psi, Matrix.mul_add, Matrix.add_mul, e₂.preserve_psi,
            Matrix.mul_sub, Matrix.sub_mul, epsDual_add, epsDual_conj]; abel

/-- Embedding of a free quadratic space `F : QuadraticFormSpace I` into `ProjQuadraticSpace I`. -/
abbrev ofFree (F : QuadraticFormSpace I) : ProjQuadraticSpace I where
  mod := ProjModule.free R F.rank
  psi := F.psi
  proj_psi := by simp
  psi_proj := by simp
  nonsingular := by
    let u := F.nonsingular.unit
    refine ⟨↑u⁻¹, Matrix.one_mul _, ?_, ?_, ?_⟩
    · dsimp [ProjModule.free_proj]; rw [invConj_one, Matrix.mul_one]
    · dsimp [ProjModule.free_proj]; rw [invConj_one, ← F.nonsingular.unit_spec]; exact u.mul_inv
    · rw [← F.nonsingular.unit_spec]; exact u.inv_mul

theorem ofFree_mod (F : QuadraticFormSpace I) :
    (ofFree F).mod = ProjModule.free R F.rank := rfl

theorem ofFree_psi (F : QuadraticFormSpace I) : (ofFree F).psi = F.psi := rfl

/-- Full and faithful lifting of free isometries along `ofFree`. -/
def ofFreeIso {F₁ F₂ : QuadraticFormSpace I} (e : F₁.Isometry F₂) :
    ProjQuadraticSpace.Isometry (ofFree F₁) (ofFree F₂) where
  hom := e.hom
  inv := e.inv
  skew := e.skew
  proj_mul_hom := Matrix.one_mul _
  hom_mul_proj := Matrix.mul_one _
  proj_mul_inv := Matrix.one_mul _
  inv_mul_proj := Matrix.mul_one _
  hom_mul_inv := e.hom_mul_inv
  inv_mul_hom := e.inv_mul_hom
  preserve_psi := e.preserve_psi

/-- Inverse of `ofFreeIso` recovering a `QuadraticFormSpace.Isometry`. -/
def isoOfOfFree {F₁ F₂ : QuadraticFormSpace I}
    (e : ProjQuadraticSpace.Isometry (ofFree F₁) (ofFree F₂)) : F₁.Isometry F₂ where
  hom := e.hom
  inv := e.inv
  skew := e.skew
  hom_mul_inv := e.hom_mul_inv
  inv_mul_hom := e.inv_mul_hom
  preserve_psi := e.preserve_psi

/-- Pullback of `P : ProjQuadraticSpace I` along a free-module isomorphism `R^m ≅ P.mod`. -/
abbrev pullbackFree (P : ProjQuadraticSpace I) {m : ℕ} (e : (ProjModule.free R m).Iso P.mod) :
    QuadraticFormSpace I where
  rank := m
  psi := invConj I e.inv * P.psi * e.inv
  nonsingular := by
    obtain ⟨mu, _, _, hlam_mu, hmu_lam⟩ := P.nonsingular
    rw [epsSymm_conj]
    let invM : Matrix (Fin m) (Fin m) R := e.hom * mu * invConj I e.hom
    have h1 : (invConj I e.inv * epsSymm I P.psi * e.inv) * invM = 1 := by
      dsimp [invM]
      calc (invConj I e.inv * epsSymm I P.psi * e.inv) * (e.hom * mu * invConj I e.hom)
        _ = invConj I e.inv * (epsSymm I P.psi * (e.inv * e.hom)) * mu * invConj I e.hom := by
            simp only [Matrix.mul_assoc]
        _ = invConj I e.inv * (epsSymm I P.psi * mu) * invConj I e.hom := by
            rw [e.inv_mul_hom, P.epsSymm_proj]; simp only [Matrix.mul_assoc]
        _ = invConj I (e.hom * e.inv) := by
            rw [hlam_mu, ← invConj_mul, e.proj_mul_inv, ← invConj_mul]
        _ = 1 := by rw [e.hom_mul_inv]; simp
    have h2 : invM * (invConj I e.inv * epsSymm I P.psi * e.inv) = 1 := by
      dsimp [invM]
      calc (e.hom * mu * invConj I e.hom) * (invConj I e.inv * epsSymm I P.psi * e.inv)
        _ = e.hom * mu * invConj I (e.inv * e.hom) * epsSymm I P.psi * e.inv := by
            rw [invConj_mul]; simp only [Matrix.mul_assoc]
        _ = e.hom * (mu * epsSymm I P.psi) * e.inv := by
            rw [e.inv_mul_hom, Matrix.mul_assoc (e.hom * mu), P.proj_epsSymm]
            simp only [Matrix.mul_assoc]
        _ = e.hom * e.inv := by rw [hmu_lam, e.hom_mul_proj]
        _ = 1 := e.hom_mul_inv
    exact ⟨⟨_, invM, h1, h2⟩, rfl⟩

theorem pullbackFree_psi (P : ProjQuadraticSpace I) {m : ℕ}
    (e : (ProjModule.free R m).Iso P.mod) :
    (P.pullbackFree e).psi = invConj I e.inv * P.psi * e.inv := rfl

/-- Canonical isometry `P ≅ ofFree (P.pullbackFree e)` induced by `e : R^m ≅ P.mod`. -/
def pullbackFreeIso (P : ProjQuadraticSpace I) {m : ℕ} (e : (ProjModule.free R m).Iso P.mod) :
    ProjQuadraticSpace.Isometry P (ofFree (P.pullbackFree e)) where
  toIso := e.symm
  skew := 0
  preserve_psi := by ext i j; simp [pullbackFree]

/-- Any isometry `P₁ ≅ P₂` of projective quadratic spaces transports `pullbackFree` spaces. -/
def pullbackFreeCongr {P₁ P₂ : ProjQuadraticSpace I} {m₁ m₂ : ℕ}
    (u₁ : (ProjModule.free R m₁).Iso P₁.mod) (u₂ : (ProjModule.free R m₂).Iso P₂.mod)
    (g : ProjQuadraticSpace.Isometry P₁ P₂) :
    (P₁.pullbackFree u₁).Isometry (P₂.pullbackFree u₂) :=
  isoOfOfFree (((P₁.pullbackFreeIso u₁).symm.trans g).trans (P₂.pullbackFreeIso u₂))

/-- Zero projective quadratic space `(0, 0)`. -/
abbrev zero (I : RingWithInvolution R) : ProjQuadraticSpace I :=
  ofFree (QuadraticFormSpace.zero I)

/-- Negated projective quadratic space `(Q, [-ψ])`. -/
abbrev neg (P : ProjQuadraticSpace I) : ProjQuadraticSpace I where
  mod := P.mod
  psi := -P.psi
  proj_psi := by rw [Matrix.mul_neg, P.proj_psi]
  psi_proj := by rw [Matrix.neg_mul, P.psi_proj]
  nonsingular := by
    obtain ⟨mu, h1, h2, h3, h4⟩ := P.nonsingular
    have hs : epsSymm I (-P.psi) = -epsSymm I P.psi := by
      rw [epsSymm_def, epsSymm_def, epsDual_neg]; abel
    exact ⟨-mu, by rw [Matrix.mul_neg, h1], by rw [Matrix.neg_mul, h2],
      by rw [hs, neg_mul_neg, h3], by rw [hs, neg_mul_neg, h4]⟩

/-- Orthogonal direct sum `P ⊥ Q` of projective quadratic spaces. -/
abbrev orthSum (P Q : ProjQuadraticSpace I) : ProjQuadraticSpace I where
  mod := P.mod.directSum Q.mod
  psi := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.psi 0 0 Q.psi)
  proj_psi := by
    have hI : invConj I (P.mod.directSum Q.mod).proj =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (invConj I P.mod.proj) 0 0 (invConj I Q.mod.proj)) := by
      dsimp only [ProjModule.directSum_proj]
      rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero]
    rw [hI]; dsimp [Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [P.proj_psi, Q.proj_psi]
  psi_proj := by
    dsimp [ProjModule.directSum_proj, Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [P.psi_proj, Q.psi_proj]
  nonsingular := by
    obtain ⟨muP, hP1, hP2, hP3, hP4⟩ := P.nonsingular
    obtain ⟨muQ, hQ1, hQ2, hQ3, hQ4⟩ := Q.nonsingular
    let e := @finSumFinEquiv P.mod.n Q.mod.n
    have hI : invConj I (P.mod.directSum Q.mod).proj =
        Matrix.reindex e e
          (Matrix.fromBlocks (invConj I P.mod.proj) 0 0 (invConj I Q.mod.proj)) := by
      dsimp only [ProjModule.directSum_proj, e]
      rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero]
    have hsym : epsSymm I (Matrix.reindex e e (Matrix.fromBlocks P.psi 0 0 Q.psi)) =
        Matrix.reindex e e (Matrix.fromBlocks (epsSymm I P.psi) 0 0 (epsSymm I Q.psi)) := by
      rw [epsSymm_reindex, epsSymm_def, epsDual_def, invConj_fromBlocks]; simp only [invConj_zero]
      congr 1; ext (i | i) (j | j) <;> simp [epsSymm_def]
    refine ⟨Matrix.reindex e e (Matrix.fromBlocks muP 0 0 muQ), ?_, ?_, ?_, ?_⟩
    · dsimp [ProjModule.directSum_proj, Matrix.reindex, e]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [hP1, hQ1]
    · rw [hI]; dsimp [Matrix.reindex]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [hP2, hQ2]
    · rw [hsym, hI]; dsimp [Matrix.reindex]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [hP3, hQ3]
    · rw [hsym]; dsimp [ProjModule.directSum_proj, Matrix.reindex, e]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [hP4, hQ4]

theorem orthSum_mod (P Q : ProjQuadraticSpace I) :
    (P.orthSum Q).mod = P.mod.directSum Q.mod := rfl

theorem orthSum_psi (P Q : ProjQuadraticSpace I) :
    (P.orthSum Q).psi =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.psi 0 0 Q.psi) := rfl

/-- Direct-sum functoriality of `Isometry`. -/
def Isometry.orthSum {P₁ P₂ Q₁ Q₂ : ProjQuadraticSpace I}
    (eP : ProjQuadraticSpace.Isometry P₁ P₂) (eQ : ProjQuadraticSpace.Isometry Q₁ Q₂) :
    ProjQuadraticSpace.Isometry (P₁.orthSum Q₁) (P₂.orthSum Q₂) := by
  let e₁ := @finSumFinEquiv P₁.mod.n Q₁.mod.n
  let e₂ := @finSumFinEquiv P₂.mod.n Q₂.mod.n
  refine
    { hom := Matrix.reindex e₁ e₂ (Matrix.fromBlocks eP.hom 0 0 eQ.hom)
      inv := Matrix.reindex e₂ e₁ (Matrix.fromBlocks eP.inv 0 0 eQ.inv)
      skew := Matrix.reindex e₂ e₂ (Matrix.fromBlocks eP.skew 0 0 eQ.skew)
      proj_mul_hom := by
        dsimp [ProjQuadraticSpace.orthSum, ProjModule.directSum_proj, Matrix.reindex, e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [eP.proj_mul_hom, eQ.proj_mul_hom]
      hom_mul_proj := by
        dsimp [ProjQuadraticSpace.orthSum, ProjModule.directSum_proj, Matrix.reindex, e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [eP.hom_mul_proj, eQ.hom_mul_proj]
      proj_mul_inv := by
        dsimp [ProjQuadraticSpace.orthSum, ProjModule.directSum_proj, Matrix.reindex, e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [eP.proj_mul_inv, eQ.proj_mul_inv]
      inv_mul_proj := by
        dsimp [ProjQuadraticSpace.orthSum, ProjModule.directSum_proj, Matrix.reindex, e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [eP.inv_mul_proj, eQ.inv_mul_proj]
      hom_mul_inv := by
        dsimp [ProjQuadraticSpace.orthSum, ProjModule.directSum_proj, Matrix.reindex, e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [eP.hom_mul_inv, eQ.hom_mul_inv]
      inv_mul_hom := by
        dsimp [ProjQuadraticSpace.orthSum, ProjModule.directSum_proj, Matrix.reindex, e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [eP.inv_mul_hom, eQ.inv_mul_hom]
      preserve_psi := ?_ }
  have hI : invConj I (Matrix.reindex e₁ e₂ (Matrix.fromBlocks eP.hom 0 0 eQ.hom)) =
      Matrix.reindex e₂ e₁ (Matrix.fromBlocks (invConj I eP.hom) 0 0 (invConj I eQ.hom)) := by
    rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero]
  have hS : epsDual I (Matrix.reindex e₂ e₂ (Matrix.fromBlocks eP.skew 0 0 eQ.skew)) =
      Matrix.reindex e₂ e₂ (Matrix.fromBlocks (epsDual I eP.skew) 0 0 (epsDual I eQ.skew)) := by
    rw [epsDual_reindex, epsDual_def, invConj_fromBlocks]; simp only [invConj_zero]
    congr 1; ext (i | i) (j | j) <;> simp [epsDual_def]
  rw [hI, hS]; dsimp [ProjQuadraticSpace.orthSum, Matrix.reindex, e₁, e₂]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [eP.preserve_psi, eQ.preserve_psi]
  ext i j; dsimp [Matrix.submatrix_apply]
  rcases e₂.symm i with a | a <;> rcases e₂.symm j with b | b <;> simp

/-- Reindexing isometry along `σ : Fin P.mod.n ≃ Fin Q.mod.n` matching `proj` and `psi`. -/
def reindexIso {P Q : ProjQuadraticSpace I} (σ : Fin P.mod.n ≃ Fin Q.mod.n)
    (hproj : Matrix.reindex σ σ P.mod.proj = Q.mod.proj)
    (hpsi : Matrix.reindex σ σ P.psi = Q.psi) : ProjQuadraticSpace.Isometry P Q where
  hom := P.mod.proj.submatrix id σ.symm
  inv := P.mod.proj.submatrix σ.symm id
  skew := 0
  proj_mul_hom := by
    change P.mod.proj.submatrix id (Equiv.refl _) * P.mod.proj.submatrix (Equiv.refl _) σ.symm = _
    rw [Matrix.submatrix_mul_equiv, P.mod.isIdem]
  hom_mul_proj := by
    rw [← hproj]; dsimp [Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, P.mod.isIdem]
  proj_mul_inv := by
    rw [← hproj]; dsimp [Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, P.mod.isIdem]
  inv_mul_proj := by
    change P.mod.proj.submatrix σ.symm (Equiv.refl _) * P.mod.proj.submatrix (Equiv.refl _) id = _
    rw [Matrix.submatrix_mul_equiv, P.mod.isIdem]
  hom_mul_inv := by
    rw [Matrix.submatrix_mul_equiv, P.mod.isIdem]; rfl
  inv_mul_hom := by
    rw [← hproj]; dsimp [Matrix.reindex]
    change P.mod.proj.submatrix σ.symm (Equiv.refl _) *
      P.mod.proj.submatrix (Equiv.refl _) σ.symm = _
    rw [Matrix.submatrix_mul_equiv, P.mod.isIdem]
  preserve_psi := by
    rw [← hpsi]; dsimp [Matrix.reindex]
    have hI : invConj I (P.mod.proj.submatrix id σ.symm) =
        (invConj I P.mod.proj).submatrix σ.symm (Equiv.refl _) := by ext; rfl
    change invConj I (P.mod.proj.submatrix id σ.symm) *
      P.psi.submatrix (Equiv.refl _) (Equiv.refl _) * P.mod.proj.submatrix (Equiv.refl _) σ.symm = _
    rw [hI, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, P.proj_psi, P.psi_proj]; simp

/-- Compatibility `ofFree (F₁ ⊥ F₂) ≅ ofFree F₁ ⊥ ofFree F₂`. -/
def ofFreeOrthSumIso (F₁ F₂ : QuadraticFormSpace I) :
    ProjQuadraticSpace.Isometry (ofFree (F₁.orthSum F₂)) ((ofFree F₁).orthSum (ofFree F₂)) :=
  reindexIso (Equiv.refl _)
    (by
      ext i j; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
      simp only [ofFree, orthSum, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply,
        Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
      rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.one_apply])
    (by ext; rfl)

/-- Symmetry `P ⊥ Q ≅ Q ⊥ P` of `orthSum`. -/
def orthSumCommIso (P Q : ProjQuadraticSpace I) :
    ProjQuadraticSpace.Isometry (P.orthSum Q) (Q.orthSum P) :=
  reindexIso (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))
    (by
      ext i j; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
      dsimp only [orthSum, ProjModule.directSum_proj, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.trans_apply, Equiv.symm_trans_apply]
      simp only [Equiv.symm_apply_apply]
      rcases a with a | a <;> rcases b with b | b <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, Equiv.sumComm])
    (by
      ext i j; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
      dsimp only [orthSum, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.trans_apply, Equiv.symm_trans_apply]
      simp only [Equiv.symm_apply_apply]
      rcases a with a | a <;> rcases b with b | b <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, Equiv.sumComm])

/-- Associativity `(P ⊥ Q) ⊥ S ≅ P ⊥ (Q ⊥ S)` of `orthSum`. -/
def orthSumAssocIso (P Q S : ProjQuadraticSpace I) :
    ProjQuadraticSpace.Isometry ((P.orthSum Q).orthSum S) (P.orthSum (Q.orthSum S)) :=
  reindexIso
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv))))
    (by
      let eDst := (Equiv.sumCongr (Equiv.refl (Fin P.mod.n))
        (finSumFinEquiv (m := Q.mod.n) (n := S.mod.n))).trans finSumFinEquiv
      ext i j; obtain ⟨a, rfl⟩ := eDst.surjective i; obtain ⟨b, rfl⟩ := eDst.surjective j
      dsimp only [eDst, orthSum, ProjModule.directSum_proj, Matrix.reindex_apply,
        Matrix.submatrix_apply,
        Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm]
      simp only [Equiv.symm_apply_apply]
      rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, Equiv.sumAssoc])
    (by
      let eDst := (Equiv.sumCongr (Equiv.refl (Fin P.mod.n))
        (finSumFinEquiv (m := Q.mod.n) (n := S.mod.n))).trans finSumFinEquiv
      ext i j; obtain ⟨a, rfl⟩ := eDst.surjective i; obtain ⟨b, rfl⟩ := eDst.surjective j
      dsimp only [eDst, orthSum, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm]
      simp only [Equiv.symm_apply_apply]
      rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, Equiv.sumAssoc])

/-- Right zero identity `P ⊥ zero ≅ P` of `orthSum`. -/
def orthSumZeroIso (P : ProjQuadraticSpace I) :
    ProjQuadraticSpace.Isometry (P.orthSum (zero I)) P :=
  reindexIso (finSumFinEquiv.symm.trans (Equiv.sumEmpty (Fin P.mod.n) (Fin 0)))
    (by
      ext i j
      dsimp [orthSum, zero, ProjModule.directSum_proj, Matrix.reindex, Equiv.sumEmpty]
      simp)
    (by
      ext i j
      dsimp [orthSum, zero, Matrix.reindex, Equiv.sumEmpty]
      simp)

end ProjQuadraticSpace

/-- Standard projective $\varepsilon$-quadratic hyperbolic space $H_\varepsilon(Q)$ on
`Q : ProjModule R`. -/
abbrev projHyperbolic {R : Type u} [Ring R] (I : RingWithInvolution R)
    (Q : ProjModule R) : ProjQuadraticSpace I where
  mod := Q.directSum (Q.dual I)
  psi := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 (invConj I Q.proj) 0 0)
  proj_psi := by
    have hI : invConj I (Q.directSum (Q.dual I)).proj =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (invConj I Q.proj) 0 0 Q.proj) := by
      dsimp only [ProjModule.directSum_proj, ProjModule.dual_proj]
      rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero, invConj_invConj]
    have hId : invConj I Q.proj * invConj I Q.proj = invConj I Q.proj := by
      rw [← invConj_mul, Q.isIdem]
    rw [hI]; dsimp [Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [hId]
  psi_proj := by
    have hId : invConj I Q.proj * invConj I Q.proj = invConj I Q.proj := by
      rw [← invConj_mul, Q.isIdem]
    dsimp [ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [hId]
  nonsingular := by
    let e := @finSumFinEquiv Q.n Q.n
    have hId : invConj I Q.proj * invConj I Q.proj = invConj I Q.proj := by
      rw [← invConj_mul, Q.isIdem]
    have hI : invConj I (Q.directSum (Q.dual I)).proj =
        Matrix.reindex e e (Matrix.fromBlocks (invConj I Q.proj) 0 0 Q.proj) := by
      dsimp only [ProjModule.directSum_proj, ProjModule.dual_proj, e]
      rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero, invConj_invConj]
    have hsym : epsSymm I (Matrix.reindex e e (Matrix.fromBlocks 0 (invConj I Q.proj) 0 0)) =
        Matrix.reindex e e
          (Matrix.fromBlocks 0 (invConj I Q.proj) ((I.eps : R) • Q.proj) 0) := by
      rw [epsSymm_reindex, epsSymm_def, epsDual_def, invConj_fromBlocks]
      simp only [invConj_zero, invConj_invConj]
      congr 1; ext (i | i) (j | j) <;> simp
    obtain ⟨hes, hse⟩ := eps_smul_mul_sigma_smul I Q.proj Q.isIdem
    refine ⟨Matrix.reindex e e
      (Matrix.fromBlocks 0 (I.sigma (I.eps : R) • Q.proj) (invConj I Q.proj) 0), ?_, ?_, ?_, ?_⟩
    · dsimp [ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      simp [mul_central_smul I.sigma_eps_central, Q.isIdem, hId]
    · rw [hI]; dsimp [Matrix.reindex]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      simp [Matrix.smul_mul, Q.isIdem, hId]
    · rw [hsym, hI]; dsimp [Matrix.reindex]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [hId, hes]
    · rw [hsym]; dsimp [ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [hse, hId]

theorem projHyperbolic_mod {R : Type u} [Ring R] (I : RingWithInvolution R)
    (Q : ProjModule R) : (projHyperbolic I Q).mod = Q.directSum (Q.dual I) := rfl

theorem projHyperbolic_psi {R : Type u} [Ring R] (I : RingWithInvolution R)
    (Q : ProjModule R) :
    (projHyperbolic I Q).psi = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks 0 (invConj I Q.proj) 0 0) := rfl

/-- Compatibility `ofFree (quadraticHyperbolic I k) ≅ projHyperbolic I (ProjModule.free R k)`. -/
def ofFreeHyperbolicIso {R : Type u} [Ring R] (I : RingWithInvolution R) (k : ℕ) :
    ProjQuadraticSpace.Isometry (ProjQuadraticSpace.ofFree (quadraticHyperbolic I k))
      (projHyperbolic I (ProjModule.free R k)) :=
  ProjQuadraticSpace.reindexIso (Equiv.refl _)
    (by
      ext i j; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
      dsimp only [ProjQuadraticSpace.ofFree, projHyperbolic]
      simp only [invConj_one, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.symm_apply_apply, Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
      rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.one_apply])
    (by dsimp [ProjQuadraticSpace.ofFree, projHyperbolic, quadraticHyperbolic_psi]; simp)

/-- Functoriality $H_\varepsilon(Q_1) \cong H_\varepsilon(Q_2)$ along `e : Q₁.Iso Q₂`. -/
def projHyperbolicIso {R : Type u} [Ring R] (I : RingWithInvolution R) {Q₁ Q₂ : ProjModule R}
    (e : Q₁.Iso Q₂) : ProjQuadraticSpace.Isometry (projHyperbolic I Q₁) (projHyperbolic I Q₂) := by
  let e₁ := @finSumFinEquiv Q₁.n Q₁.n
  let e₂ := @finSumFinEquiv Q₂.n Q₂.n
  refine
    { hom := Matrix.reindex e₁ e₂ (Matrix.fromBlocks e.hom 0 0 (invConj I e.inv))
      inv := Matrix.reindex e₂ e₁ (Matrix.fromBlocks e.inv 0 0 (invConj I e.hom))
      skew := 0
      proj_mul_hom := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex,
          e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [e.proj_mul_hom, ← invConj_mul, e.inv_mul_proj]
      hom_mul_proj := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex,
          e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [e.hom_mul_proj, ← invConj_mul, e.proj_mul_inv]
      proj_mul_inv := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex,
          e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [e.proj_mul_inv, ← invConj_mul, e.hom_mul_proj]
      inv_mul_proj := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex,
          e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [e.inv_mul_proj, ← invConj_mul, e.proj_mul_hom]
      hom_mul_inv := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex,
          e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [e.hom_mul_inv, ← invConj_mul]
      inv_mul_hom := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex,
          e₁, e₂]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [e.inv_mul_hom, ← invConj_mul]
      preserve_psi := ?_ }
  have hI : invConj I (Matrix.reindex e₁ e₂ (Matrix.fromBlocks e.hom 0 0 (invConj I e.inv))) =
      Matrix.reindex e₂ e₁ (Matrix.fromBlocks (invConj I e.hom) 0 0 e.inv) := by
    rw [invConj_reindex, invConj_fromBlocks]; simp only [invConj_zero, invConj_invConj]
  rw [hI]; dsimp [projHyperbolic, Matrix.reindex, e₁, e₂]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  have h12 : invConj I e.hom * invConj I Q₁.proj * invConj I e.inv = invConj I Q₂.proj := by
    rw [← invConj_mul, ← invConj_mul, e.proj_mul_hom, e.inv_mul_hom]
  simp [h12]

/-- Direct-sum additivity $H_\varepsilon(Q_1 \oplus Q_2) \cong H_\varepsilon(Q_1) \perp
H_\varepsilon(Q_2)$. -/
def projHyperbolicDirectSumIso {R : Type u} [Ring R] (I : RingWithInvolution R)
    (Q₁ Q₂ : ProjModule R) :
    ProjQuadraticSpace.Isometry (projHyperbolic I (Q₁.directSum Q₂))
      ((projHyperbolic I Q₁).orthSum (projHyperbolic I Q₂)) :=
  ProjQuadraticSpace.reindexIso
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      ((Equiv.sumSumSumComm _ _ _ _).trans
        ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv))))
    (by
      let eDst := (Equiv.sumCongr (finSumFinEquiv (m := Q₁.n) (n := Q₁.n))
        (finSumFinEquiv (m := Q₂.n) (n := Q₂.n))).trans finSumFinEquiv
      ext i j; obtain ⟨p, rfl⟩ := eDst.surjective i; obtain ⟨q, rfl⟩ := eDst.surjective j
      dsimp only [eDst, projHyperbolic, ProjQuadraticSpace.orthSum, ProjModule.directSum_proj,
        ProjModule.dual_proj, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
        Equiv.symm_trans_apply, Equiv.sumCongr_symm]
      simp only [Equiv.symm_apply_apply]
      rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, Equiv.sumSumSumComm])
    (by
      let eDst := (Equiv.sumCongr (finSumFinEquiv (m := Q₁.n) (n := Q₁.n))
        (finSumFinEquiv (m := Q₂.n) (n := Q₂.n))).trans finSumFinEquiv
      ext i j; obtain ⟨p, rfl⟩ := eDst.surjective i; obtain ⟨q, rfl⟩ := eDst.surjective j
      dsimp only [eDst, projHyperbolic, ProjQuadraticSpace.orthSum, ProjModule.directSum_proj,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
        Equiv.symm_trans_apply, Equiv.sumCongr_symm]
      simp only [Equiv.symm_apply_apply]
      rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, Equiv.sumSumSumComm])

/-- Swap isometry $H_\varepsilon(Q^*) \cong H_\varepsilon(Q)$ for `Q : ProjModule R`. -/
def projDualHyperbolicIso {R : Type u} [Ring R] (I : RingWithInvolution R) (Q : ProjModule R) :
    ProjQuadraticSpace.Isometry (projHyperbolic I (Q.dual I)) (projHyperbolic I Q) := by
  let e := @finSumFinEquiv Q.n Q.n
  have hId : invConj I Q.proj * invConj I Q.proj = invConj I Q.proj := by
    rw [← invConj_mul, Q.isIdem]
  obtain ⟨hes, hse⟩ := eps_smul_mul_sigma_smul I (invConj I Q.proj) hId
  let U0 : Matrix (Fin Q.n ⊕ Fin Q.n) (Fin Q.n ⊕ Fin Q.n) R :=
    Matrix.fromBlocks 0 (I.sigma (I.eps : R) • invConj I Q.proj) Q.proj 0
  let V0 : Matrix (Fin Q.n ⊕ Fin Q.n) (Fin Q.n ⊕ Fin Q.n) R :=
    Matrix.fromBlocks 0 Q.proj ((I.eps : R) • invConj I Q.proj) 0
  let A0 : Matrix (Fin Q.n ⊕ Fin Q.n) (Fin Q.n ⊕ Fin Q.n) R :=
    Matrix.fromBlocks 0 (-invConj I Q.proj) 0 0
  refine
    { hom := Matrix.reindex e e U0
      inv := Matrix.reindex e e V0
      skew := Matrix.reindex e e A0
      proj_mul_hom := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e,
          U0]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [mul_central_smul I.sigma_eps_central, Q.isIdem, hId]
      hom_mul_proj := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e,
          U0]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [Matrix.smul_mul, Q.isIdem, hId]
      proj_mul_inv := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e,
          V0]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [mul_eps_smul, Q.isIdem, hId]
      inv_mul_proj := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e,
          V0]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [Matrix.smul_mul, Q.isIdem, hId]
      hom_mul_inv := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e,
          U0, V0]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Q.isIdem, hse]
      inv_mul_hom := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e,
          U0, V0]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Q.isIdem, hes]
      preserve_psi := ?_ }
  have hUconj : invConj I U0 = Matrix.fromBlocks 0 (invConj I Q.proj) ((I.eps : R) • Q.proj) 0 := by
    ext (i | i) (j | j) <;> simp [U0, (I.eps_central _).symm]
  have hAdual : epsDual I A0 = Matrix.fromBlocks 0 0 (-((I.eps : R) • Q.proj)) 0 := by
    ext (i | i) (j | j) <;> simp [A0, mul_neg]
  have hpres0 : invConj I U0 * Matrix.fromBlocks 0 Q.proj 0 0 * U0 =
      Matrix.fromBlocks 0 (invConj I Q.proj) 0 0 + (A0 - epsDual I A0) := by
    rw [hUconj, hAdual, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    dsimp [U0, A0]; ext (i | i) (j | j) <;> simp [Matrix.smul_mul, Q.isIdem]
  have hconj : invConj I (Matrix.reindex e e U0) * (projHyperbolic I (Q.dual I)).psi *
      Matrix.reindex e e U0 =
      Matrix.reindex e e (invConj I U0 * Matrix.fromBlocks 0 Q.proj 0 0 * U0) := by
    rw [invConj_reindex]; dsimp [projHyperbolic, ProjModule.dual_proj, Matrix.reindex, e]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; simp [invConj_invConj]
  rw [hconj, hpres0, epsDual_reindex]; dsimp [projHyperbolic, e]; ext; simp

/-- Diagonal hyperbolic cancellation `P ⊥ (-P) ≅ H_ε(P.mod)` in `ProjQuadraticSpace I`. -/
def projOrthSumNegIso {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : ProjQuadraticSpace I) :
    ProjQuadraticSpace.Isometry (P.orthSum P.neg) (projHyperbolic I P.mod) := by
  let π := P.mod.proj
  let mu := P.nonsingular.choose
  obtain ⟨hπ_mu, hmu_πs, hlam_mu, hmu_lam⟩ := P.nonsingular.choose_spec
  let lam := epsSymm I P.psi
  change π * mu = mu at hπ_mu
  change mu * invConj I π = mu at hmu_πs
  change lam * mu = invConj I π at hlam_mu
  change mu * lam = π at hmu_lam
  have hπ_imu : π * invConj I mu = invConj I mu := by
    calc π * invConj I mu
      _ = invConj I (mu * invConj I π) := by rw [invConj_mul, invConj_invConj]
      _ = invConj I mu := by rw [hmu_πs]
  let Y : Matrix (Fin P.mod.n) (Fin P.mod.n) R := -(invConj I mu * invConj I P.psi * mu)
  have hπ_Y : π * Y = Y := by
    dsimp [Y]; rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hπ_imu]
  have hY_πs : Y * invConj I π = Y := by dsimp [Y]; rw [Matrix.neg_mul, Matrix.mul_assoc, hmu_πs]
  have hYstar : invConj I Y = -(invConj I mu * P.psi * mu) := by
    dsimp [Y]; rw [invConj_neg, invConj_mul, invConj_mul, invConj_invConj, invConj_invConj,
      Matrix.mul_assoc]
  let U0 := Matrix.fromBlocks π (Y + mu) π Y
  let V0 := Matrix.fromBlocks (-(Y * lam)) (π + Y * lam) lam (-lam)
  let A0 : Matrix (Fin P.mod.n ⊕ Fin P.mod.n) (Fin P.mod.n ⊕ Fin P.mod.n) R :=
    Matrix.fromBlocks 0 0 (invConj I mu * P.psi) (invConj I mu * P.psi * Y)
  have hUV0 : U0 * V0 = Matrix.fromBlocks π 0 0 π := by
    dsimp [U0, V0]; rw [Matrix.fromBlocks_multiply]
    have h11 : π * -(Y * lam) + (Y + mu) * lam = π := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc π Y, hπ_Y, Matrix.add_mul, hmu_lam]; abel
    have h12 : π * (π + Y * lam) + (Y + mu) * -lam = 0 := by
      rw [Matrix.mul_add, P.mod.isIdem, ← Matrix.mul_assoc π Y, hπ_Y, Matrix.mul_neg,
        Matrix.add_mul, hmu_lam]; abel
    have h21 : π * -(Y * lam) + Y * lam = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc π Y, hπ_Y]; abel
    have h22 : π * (π + Y * lam) + Y * -lam = π := by
      rw [Matrix.mul_add, P.mod.isIdem, ← Matrix.mul_assoc π Y, hπ_Y, Matrix.mul_neg]; abel
    rw [h11, h12, h21, h22]
  have hVU0 : V0 * U0 = Matrix.fromBlocks π 0 0 (invConj I π) := by
    dsimp [U0, V0]; rw [Matrix.fromBlocks_multiply]
    have hYl_π : Y * lam * π = Y * lam := by rw [Matrix.mul_assoc, P.epsSymm_proj]
    have h11 : -(Y * lam) * π + (π + Y * lam) * π = π := by
      rw [Matrix.neg_mul, hYl_π, Matrix.add_mul, P.mod.isIdem, hYl_π]; abel
    have h12 : -(Y * lam) * (Y + mu) + (π + Y * lam) * Y = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, hπ_Y,
        Matrix.mul_assoc Y lam mu, hlam_mu, hY_πs]; abel
    have h21 : lam * π + -lam * π = 0 := by rw [Matrix.neg_mul]; abel
    have h22 : lam * (Y + mu) + -lam * Y = invConj I π := by
      rw [Matrix.mul_add, hlam_mu, Matrix.neg_mul]; abel
    rw [h11, h12, h21, h22]
  have hpres0 : invConj I U0 * Matrix.fromBlocks P.psi 0 0 (-P.psi) * U0 =
      Matrix.fromBlocks 0 (invConj I π) 0 0 + (A0 - epsDual I A0) := by
    dsimp [U0, A0]; rw [invConj_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hepsA : epsDual I (Matrix.fromBlocks 0 0 (invConj I mu * P.psi)
        (invConj I mu * P.psi * Y)) =
        Matrix.fromBlocks 0 (epsDual I P.psi * mu) 0 (invConj I Y * epsDual I P.psi * mu) := by
      rw [epsDual_def, invConj_fromBlocks, invConj_zero, invConj_mul, invConj_mul, invConj_mul,
        invConj_invConj]
      ext (i | i) (j | j)
      · simp
      · change ((I.eps : R) • (invConj I P.psi * mu)) i j = (epsDual I P.psi * mu) i j
        rw [← eps_smul_mul, ← epsDual_def]
      · simp
      · change ((I.eps : R) • (invConj I Y * (invConj I P.psi * mu))) i j =
          (invConj I Y * epsDual I P.psi * mu) i j
        rw [← mul_eps_smul, ← eps_smul_mul, ← epsDual_def, Matrix.mul_assoc]
    rw [hepsA]
    have hpm : P.psi * mu = invConj I π - epsDual I P.psi * mu := by
      have hlm := hlam_mu
      dsimp only [lam] at hlm
      rw [epsSymm_def, Matrix.add_mul] at hlm
      exact eq_sub_of_add_eq hlm
    have hb12 : invConj I π * P.psi * (Y + mu) + invConj I π * -P.psi * Y =
        invConj I π + -(epsDual I P.psi * mu) := by
      rw [Matrix.mul_neg (invConj I π) P.psi, Matrix.neg_mul, P.proj_psi, Matrix.mul_add, hpm]; abel
    have hb21 : (invConj I Y + invConj I mu) * P.psi * π + invConj I Y * -P.psi * π =
        invConj I mu * P.psi := by
      rw [Matrix.mul_neg (invConj I Y) P.psi, Matrix.neg_mul,
        Matrix.mul_assoc (invConj I Y + invConj I mu) P.psi, P.psi_proj,
        Matrix.mul_assoc (invConj I Y) P.psi, P.psi_proj, Matrix.add_mul]; abel
    have hb22 : (invConj I Y + invConj I mu) * P.psi * (Y + mu) + invConj I Y * -P.psi * Y =
        invConj I mu * P.psi * Y + -(invConj I Y * epsDual I P.psi * mu) := by
      have hY0 : invConj I Y + invConj I mu * P.psi * mu = 0 := by rw [hYstar]; abel
      calc (invConj I Y + invConj I mu) * P.psi * (Y + mu) + invConj I Y * -P.psi * Y
        _ = invConj I mu * P.psi * Y + invConj I Y * (P.psi * mu) + invConj I mu * P.psi * mu := by
            rw [Matrix.mul_neg (invConj I Y) P.psi, Matrix.neg_mul, Matrix.add_mul, Matrix.add_mul,
              Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc (invConj I Y) P.psi mu]; abel
        _ = invConj I mu * P.psi * Y + -(invConj I Y * epsDual I P.psi * mu) +
              (invConj I Y + invConj I mu * P.psi * mu) := by
            rw [hpm, Matrix.mul_sub, ← Matrix.mul_assoc (invConj I Y)]
            have hYi : invConj I Y * invConj I π = invConj I Y := by
              rw [← invConj_mul, hπ_Y]
            rw [hYi]; abel
        _ = _ := by rw [hY0, add_zero]
    ext (i | i) (j | j)
    · simp
    · simpa using congrArg (fun M ↦ M i j) hb12
    · simpa [invConj_add] using congrArg (fun M ↦ M i j) hb21
    · simpa [invConj_add, sub_eq_add_neg] using congrArg (fun M ↦ M i j) hb22
  dsimp only [π, lam] at hπ_Y hπ_mu hY_πs hmu_πs hUV0 hVU0 hpres0
  let e := @finSumFinEquiv P.mod.n P.mod.n
  refine
    { hom := Matrix.reindex e e U0
      inv := Matrix.reindex e e V0
      skew := Matrix.reindex e e A0
      proj_mul_hom := by
        dsimp [ProjQuadraticSpace.orthSum, ProjModule.directSum_proj, Matrix.reindex, e, U0, π, lam]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [P.mod.isIdem, Matrix.mul_add, hπ_Y, hπ_mu]
      hom_mul_proj := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e,
          U0, π, lam]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        simp [P.mod.isIdem, Matrix.add_mul, hY_πs, hmu_πs]
      proj_mul_inv := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e,
          V0, π, lam]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        have h1 : P.mod.proj * (Y * epsSymm I P.psi) = Y * epsSymm I P.psi := by
          rw [← Matrix.mul_assoc, hπ_Y]
        simp [P.mod.isIdem, Matrix.mul_add, h1, P.proj_epsSymm]
      inv_mul_proj := by
        dsimp [ProjQuadraticSpace.orthSum, ProjModule.directSum_proj, Matrix.reindex, e, V0, π, lam]
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
        have h1 : Y * epsSymm I P.psi * P.mod.proj = Y * epsSymm I P.psi := by
          rw [Matrix.mul_assoc, P.epsSymm_proj]
        simp [P.mod.isIdem, Matrix.add_mul, h1, P.epsSymm_proj]
      hom_mul_inv := by
        dsimp [ProjQuadraticSpace.orthSum, ProjModule.directSum_proj, Matrix.reindex, e]
        rw [Matrix.submatrix_mul_equiv, hUV0]
      inv_mul_hom := by
        dsimp [projHyperbolic, ProjModule.directSum_proj, ProjModule.dual_proj, Matrix.reindex, e]
        rw [Matrix.submatrix_mul_equiv, hVU0]
      preserve_psi := ?_ }
  have hconj : invConj I (Matrix.reindex e e U0) * (P.orthSum P.neg).psi * Matrix.reindex e e U0 =
      Matrix.reindex e e (invConj I U0 * Matrix.fromBlocks P.psi 0 0 (-P.psi) * U0) := by
    rw [invConj_reindex]; dsimp [ProjQuadraticSpace.orthSum, ProjQuadraticSpace.neg,
      Matrix.reindex, e]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hconj, hpres0, epsDual_reindex]; dsimp [projHyperbolic, e]; ext; simp

/-- Defining relations for `evenWallLGroup .s I`. -/
inductive SimpleWallRel {R : Type u} [Ring R] (I : RingWithInvolution R) :
    FreeAbelianGroup (SimpleQuadraticSpace I) → Prop
  /-- Orthogonal-sum additivity. -/
  | orthSum (P Q : SimpleQuadraticSpace I) :
      SimpleWallRel I (FreeAbelianGroup.of (SimpleQuadraticSpace.orthSum P Q) -
        FreeAbelianGroup.of P - FreeAbelianGroup.of Q)
  /-- Simple isometry invariance. -/
  | isometry {P Q : SimpleQuadraticSpace I} (e : SimpleQuadraticSpace.Isometry P Q) :
      SimpleWallRel I (FreeAbelianGroup.of P - FreeAbelianGroup.of Q)
  /-- Vanishing of simple hyperbolic spaces. -/
  | hyperbolic (k : ℕ) :
      SimpleWallRel I (FreeAbelianGroup.of (SimpleQuadraticSpace.simpleHyperbolic I k))

/-- Defining relations for `evenWallLGroup .h I`. -/
inductive FreeWallRel {R : Type u} [Ring R] (I : RingWithInvolution R) :
    FreeAbelianGroup (QuadraticFormSpace I) → Prop
  /-- Orthogonal-sum additivity. -/
  | orthSum (P Q : QuadraticFormSpace I) :
      FreeWallRel I (FreeAbelianGroup.of (P.orthSum Q) - FreeAbelianGroup.of P -
        FreeAbelianGroup.of Q)
  /-- Free quadratic isometry invariance. -/
  | isometry {P Q : QuadraticFormSpace I} (e : P.Isometry Q) :
      FreeWallRel I (FreeAbelianGroup.of P - FreeAbelianGroup.of Q)
  /-- Vanishing of free hyperbolic spaces. -/
  | hyperbolic (k : ℕ) :
      FreeWallRel I (FreeAbelianGroup.of (quadraticHyperbolic I k))

/-- Defining relations for `evenWallLGroup .p I`. -/
inductive ProjWallRel {R : Type u} [Ring R] (I : RingWithInvolution R) :
    FreeAbelianGroup (ProjQuadraticSpace I) → Prop
  /-- Orthogonal-sum additivity. -/
  | orthSum (P Q : ProjQuadraticSpace I) :
      ProjWallRel I (FreeAbelianGroup.of (P.orthSum Q) - FreeAbelianGroup.of P -
        FreeAbelianGroup.of Q)
  /-- Projective quadratic isometry invariance. -/
  | isometry {P Q : ProjQuadraticSpace I} (e : ProjQuadraticSpace.Isometry P Q) :
      ProjWallRel I (FreeAbelianGroup.of P - FreeAbelianGroup.of Q)
  /-- Vanishing of projective hyperbolic spaces. -/
  | hyperbolic (Q : ProjModule R) :
      ProjWallRel I (FreeAbelianGroup.of (projHyperbolic I Q))

/-- **Even Wall Surgery Obstruction Group** $L_0^X(R, \sigma, \varepsilon)$ for $X \in \{s, h, p\}$
(Wall, *Surgery on Compact Manifolds*, Chapter 5; Ranicki, *Proc. LMS* 40 (1980), §3). -/
abbrev evenWallLGroup (d : Decoration) {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u :=
  match d with
  | .s => FreeAbelianGroup (SimpleQuadraticSpace I) ⧸ AddSubgroup.closure {x | SimpleWallRel I x}
  | .h => FreeAbelianGroup (QuadraticFormSpace I) ⧸ AddSubgroup.closure {x | FreeWallRel I x}
  | .p => FreeAbelianGroup (ProjQuadraticSpace I) ⧸ AddSubgroup.closure {x | ProjWallRel I x}

instance instAddCommGroupEvenWallLGroup (d : Decoration) {R : Type u} [Ring R]
    (I : RingWithInvolution R) : AddCommGroup (evenWallLGroup d I) := by
  cases d <;> exact QuotientAddGroup.Quotient.addCommGroup _

/-- Class of a free quadratic space in `evenWallLGroup .h I`. -/
def freeWallOf {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : QuadraticFormSpace I) : evenWallLGroup .h I :=
  QuotientAddGroup.mk' (AddSubgroup.closure {x | FreeWallRel I x}) (FreeAbelianGroup.of P)

/-- Class of a projective quadratic space in `evenWallLGroup .p I`. -/
def projWallOf {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : ProjQuadraticSpace I) : evenWallLGroup .p I :=
  QuotientAddGroup.mk' (AddSubgroup.closure {x | ProjWallRel I x}) (FreeAbelianGroup.of P)

theorem projWallOf_def {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : ProjQuadraticSpace I) :
    projWallOf P =
      QuotientAddGroup.mk' (AddSubgroup.closure {x | ProjWallRel I x}) (FreeAbelianGroup.of P) :=
  rfl

/-- Class of a simple quadratic space in `evenWallLGroup .s I`. -/
def simpleWallOf {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : SimpleQuadraticSpace I) : evenWallLGroup .s I :=
  QuotientAddGroup.mk' (AddSubgroup.closure {x | SimpleWallRel I x}) (FreeAbelianGroup.of P)

theorem freeWallOf_orthSum {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P Q : QuadraticFormSpace I) :
    freeWallOf (P.orthSum Q) = freeWallOf P + freeWallOf Q := by
  unfold freeWallOf
  rw [← map_add, ← sub_eq_zero, ← map_sub, sub_add_eq_sub_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (FreeWallRel.orthSum P Q))

theorem freeWallOf_congr {R : Type u} [Ring R] {I : RingWithInvolution R}
    {P Q : QuadraticFormSpace I} (e : P.Isometry Q) :
    freeWallOf P = freeWallOf Q := by
  unfold freeWallOf
  rw [← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (FreeWallRel.isometry e))

@[simp] theorem freeWallOf_hyperbolic {R : Type u} [Ring R] (I : RingWithInvolution R) (k : ℕ) :
    freeWallOf (quadraticHyperbolic I k) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (FreeWallRel.hyperbolic k))

theorem zero_eq_quadraticHyperbolic_zero {R : Type u} [Ring R] (I : RingWithInvolution R) :
    QuadraticFormSpace.zero I = quadraticHyperbolic I 0 :=
  (QuadraticFormSpace.ext_zero (quadraticHyperbolic I 0) rfl).symm

@[simp] theorem freeWallOf_zero {R : Type u} [Ring R] (I : RingWithInvolution R) :
    freeWallOf (QuadraticFormSpace.zero I) = 0 := by
  rw [zero_eq_quadraticHyperbolic_zero, freeWallOf_hyperbolic]

theorem projWallOf_orthSum {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P Q : ProjQuadraticSpace I) :
    projWallOf (P.orthSum Q) = projWallOf P + projWallOf Q := by
  unfold projWallOf
  rw [← map_add, ← sub_eq_zero, ← map_sub, sub_add_eq_sub_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (ProjWallRel.orthSum P Q))

theorem projWallOf_congr {R : Type u} [Ring R] {I : RingWithInvolution R}
    {P Q : ProjQuadraticSpace I} (e : ProjQuadraticSpace.Isometry P Q) :
    projWallOf P = projWallOf Q := by
  unfold projWallOf
  rw [← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (ProjWallRel.isometry e))

@[simp] theorem projWallOf_hyperbolic {R : Type u} [Ring R] (I : RingWithInvolution R)
    (Q : ProjModule R) : projWallOf (projHyperbolic I Q) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (ProjWallRel.hyperbolic Q))

/-- Canonical isometry $H_\varepsilon(0) \cong 0$ in `ProjQuadraticSpace I`. -/
def projHyperbolicZeroIsoZero {R : Type u} [Ring R] (I : RingWithInvolution R) :
    ProjQuadraticSpace.Isometry (projHyperbolic I (ProjModule.zero R))
      (ProjQuadraticSpace.zero I) :=
  (ofFreeHyperbolicIso I 0).symm.trans (ProjQuadraticSpace.ofFreeIso (by
    rw [← zero_eq_quadraticHyperbolic_zero I]; exact QuadraticFormSpace.Isometry.refl _))

@[simp] theorem projWallOf_zero {R : Type u} [Ring R] (I : RingWithInvolution R) :
    projWallOf (ProjQuadraticSpace.zero I) = 0 := by
  rw [← projWallOf_congr (projHyperbolicZeroIsoZero I), projWallOf_hyperbolic]

/-- Strict additive inverse `[-P] = -[P]` in `evenWallLGroup .h I`. -/
theorem evenWallLGroup_neg_eq {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : QuadraticFormSpace I) :
    freeWallOf P.neg = -freeWallOf P := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← freeWallOf_orthSum,
    freeWallOf_congr (quadraticOrthSumNegIso P), freeWallOf_hyperbolic]

theorem projWallOf_neg {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : ProjQuadraticSpace I) :
    projWallOf P.neg = -projWallOf P := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← projWallOf_orthSum,
    projWallOf_congr (projOrthSumNegIso P), projWallOf_hyperbolic]

/-- Every element of `evenWallLGroup .p I` is represented by a single `ProjQuadraticSpace I`. -/
theorem exists_projWallOf_eq {R : Type u} [Ring R] {I : RingWithInvolution R}
    (z : evenWallLGroup .p I) : ∃ P : ProjQuadraticSpace I, projWallOf P = z := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  refine FreeAbelianGroup.induction_on w
    ⟨ProjQuadraticSpace.zero I, by rw [projWallOf_zero, map_zero]⟩
    (fun P ↦ ⟨P, rfl⟩)
    (fun P _ ↦ ⟨P.neg, by rw [projWallOf_neg, map_neg]; rfl⟩)
    fun x y ⟨P₁, h1⟩ ⟨P₂, h2⟩ ↦
      ⟨P₁.orthSum P₂, by rw [projWallOf_orthSum, h1, h2, map_add]⟩

/-- Every element of `evenWallLGroup .h I` is represented by a single `QuadraticFormSpace I`. -/
theorem exists_freeWallOf_eq {R : Type u} [Ring R] {I : RingWithInvolution R}
    (z : evenWallLGroup .h I) : ∃ F : QuadraticFormSpace I, freeWallOf F = z := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  refine FreeAbelianGroup.induction_on w
    ⟨QuadraticFormSpace.zero I, by rw [freeWallOf_zero, map_zero]⟩
    (fun F ↦ ⟨F, rfl⟩)
    (fun F _ ↦ ⟨F.neg, by rw [evenWallLGroup_neg_eq, map_neg]; rfl⟩)
    fun x y ⟨F₁, h1⟩ ⟨F₂, h2⟩ ↦
      ⟨F₁.orthSum F₂, by rw [freeWallOf_orthSum, h1, h2, map_add]⟩

/-- Over `ℤ`, simple and free even Wall $L_0$-groups coincide (`L_0^s(ℤ) ≃+ L_0^h(ℤ)`). -/
def evenWallSEquivHInt (I : RingWithInvolution ℤ) :
    evenWallLGroup .s I ≃+ evenWallLGroup .h I := by
  have hsub := subsingleton_wallWhiteheadGroup_int I
  let toH : evenWallLGroup .s I →+ evenWallLGroup .h I :=
    QuotientAddGroup.lift _
      (FreeAbelianGroup.lift fun P : SimpleQuadraticSpace I ↦ freeWallOf P.toQuadraticFormSpace)
      fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
        rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
        rcases hy with ⟨P, Q⟩ | ⟨e⟩ | ⟨k⟩
        · rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
            FreeAbelianGroup.lift_apply_of]
          change freeWallOf (P.toQuadraticFormSpace.orthSum Q.toQuadraticFormSpace) -
            freeWallOf P.toQuadraticFormSpace - freeWallOf Q.toQuadraticFormSpace = 0
          rw [freeWallOf_orthSum]; abel
        · rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
            freeWallOf_congr e.toIsometry, sub_self]
        · rw [FreeAbelianGroup.lift_apply_of]
          exact freeWallOf_hyperbolic I k) hx
  let mkSimple (F : QuadraticFormSpace I) : SimpleQuadraticSpace I :=
    ⟨F, Subsingleton.elim _ _⟩
  have hrank_eq {F₁ F₂ : QuadraticFormSpace I} (e : F₁.Isometry F₂) : F₁.rank = F₂.rank := by
    let fQ : (Fin F₂.rank → ℚ) ≃ₗ[ℚ] (Fin F₁.rank → ℚ) :=
      { toFun := Matrix.mulVecLin (e.hom.map (Int.castRingHom ℚ))
        map_add' := map_add _
        map_smul' := map_smul _
        invFun := Matrix.mulVecLin (e.inv.map (Int.castRingHom ℚ))
        left_inv := fun v ↦ by
          rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← Matrix.map_mul, e.inv_mul_hom,
            Matrix.map_one _ (map_zero _) (map_one _), Matrix.mulVecLin_one, LinearMap.id_apply]
        right_inv := fun w ↦ by
          rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← Matrix.map_mul, e.hom_mul_inv,
            Matrix.map_one _ (map_zero _) (map_one _), Matrix.mulVecLin_one, LinearMap.id_apply] }
    simpa [Module.finrank_fin_fun] using fQ.symm.finrank_eq
  let toS : evenWallLGroup .h I →+ evenWallLGroup .s I :=
    QuotientAddGroup.lift _
      (FreeAbelianGroup.lift fun F : QuadraticFormSpace I ↦ simpleWallOf (mkSimple F))
      fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
        rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
        rcases hy with ⟨P, Q⟩ | ⟨e⟩ | ⟨k⟩
        · have horth : mkSimple (P.orthSum Q) = (mkSimple P).orthSum (mkSimple Q) :=
          SimpleQuadraticSpace.ext rfl
          rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
            FreeAbelianGroup.lift_apply_of, horth]
          unfold simpleWallOf
          rw [← map_sub, ← map_sub]
          exact (QuotientAddGroup.eq_zero_iff _).mpr
            (AddSubgroup.subset_closure (SimpleWallRel.orthSum _ _))
        · let es : SimpleQuadraticSpace.Isometry (mkSimple _) (mkSimple _) :=
            ⟨e, hrank_eq e, Subsingleton.elim _ _⟩
          rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
          unfold simpleWallOf
          rw [← map_sub]
          exact (QuotientAddGroup.eq_zero_iff _).mpr
            (AddSubgroup.subset_closure (SimpleWallRel.isometry es))
        · have hk : mkSimple (quadraticHyperbolic I k) =
              SimpleQuadraticSpace.simpleHyperbolic I k := SimpleQuadraticSpace.ext rfl
          rw [FreeAbelianGroup.lift_apply_of, hk]
          exact (QuotientAddGroup.eq_zero_iff _).mpr
            (AddSubgroup.subset_closure (SimpleWallRel.hyperbolic k))) hx
  refine AddMonoidHom.toAddEquiv toH toS ?_ ?_
  · refine DFunLike.ext _ _ fun q ↦ QuotientAddGroup.induction_on q fun w ↦ ?_
    change (toS.comp toH) (QuotientAddGroup.mk' _ w) = QuotientAddGroup.mk' _ w
    refine FreeAbelianGroup.induction_on w (by simp) (fun P ↦ ?_) (fun P _ ↦ ?_)
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
    · have hP : mkSimple P.toQuadraticFormSpace = P := by cases P; rfl
      simp [toH, toS, simpleWallOf, freeWallOf, hP]
    · have hP : mkSimple P.toQuadraticFormSpace = P := by cases P; rfl
      simp [toH, toS, simpleWallOf, freeWallOf, hP]
  · refine DFunLike.ext _ _ fun q ↦ QuotientAddGroup.induction_on q fun w ↦ ?_
    change (toH.comp toS) (QuotientAddGroup.mk' _ w) = QuotientAddGroup.mk' _ w
    refine FreeAbelianGroup.induction_on w (by simp)
      (fun F ↦ by simp [toH, toS, simpleWallOf, freeWallOf, mkSimple])
      (fun F _ ↦ by simp [toH, toS, simpleWallOf, freeWallOf, mkSimple])
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])

/-- Stable hyperbolic Witt equivalence on `ProjQuadraticSpace I`. -/
def ProjWittEquiv {R : Type u} [Ring R] (I : RingWithInvolution R)
    (P₁ P₂ : ProjQuadraticSpace I) : Prop :=
  ∃ Q₁ Q₂ : ProjModule R, Nonempty
    (ProjQuadraticSpace.Isometry (P₁.orthSum (projHyperbolic I Q₁))
      (P₂.orthSum (projHyperbolic I Q₂)))

/-- Setoid of projective quadratic Witt equivalence. -/
def projWittSetoid {R : Type u} [Ring R] (I : RingWithInvolution R) :
    Setoid (ProjQuadraticSpace I) where
  r := ProjWittEquiv I
  iseqv :=
    { refl := fun P ↦ ⟨ProjModule.zero R, ProjModule.zero R, ⟨ProjQuadraticSpace.Isometry.refl _⟩⟩
      symm := fun ⟨Q₁, Q₂, ⟨e⟩⟩ ↦ ⟨Q₂, Q₁, ⟨e.symm⟩⟩
      trans := fun {P₁ P₂ P₃} ⟨Q₁, Q₂, ⟨e₁⟩⟩ ⟨S₁, S₂, ⟨e₂⟩⟩ ↦
        ⟨Q₁.directSum S₁, S₂.directSum Q₂, ⟨by
          exact (ProjQuadraticSpace.Isometry.orthSum (.refl P₁)
              (projHyperbolicDirectSumIso I Q₁ S₁)).trans <|
            (ProjQuadraticSpace.orthSumAssocIso P₁ _ _).symm.trans <|
            (ProjQuadraticSpace.Isometry.orthSum e₁ (.refl _)).trans <|
            (ProjQuadraticSpace.orthSumAssocIso P₂ _ _).trans <|
            (ProjQuadraticSpace.Isometry.orthSum (.refl P₂)
              (ProjQuadraticSpace.orthSumCommIso _ _)).trans <|
            (ProjQuadraticSpace.orthSumAssocIso P₂ _ _).symm.trans <|
            (ProjQuadraticSpace.Isometry.orthSum e₂ (.refl _)).trans <|
            (ProjQuadraticSpace.orthSumAssocIso P₃ _ _).trans <|
            ProjQuadraticSpace.Isometry.orthSum (.refl P₃)
              (projHyperbolicDirectSumIso I S₂ Q₂).symm⟩⟩ }

/-- Quotient of `ProjQuadraticSpace I` by stable hyperbolic Witt equivalence. -/
abbrev ProjWittQuotient {R : Type u} [Ring R] (I : RingWithInvolution R) : Type u :=
  Quotient (projWittSetoid I)

instance {R : Type u} [Ring R] (I : RingWithInvolution R) : Zero (ProjWittQuotient I) where
  zero := Quotient.mk (projWittSetoid I) (ProjQuadraticSpace.zero I)

instance {R : Type u} [Ring R] (I : RingWithInvolution R) : Add (ProjWittQuotient I) where
  add := Quotient.map₂ ProjQuadraticSpace.orthSum
    fun P₁ P₂ ⟨Q₁, Q₂, ⟨eP⟩⟩ S₁ S₂ ⟨T₁, T₂, ⟨eS⟩⟩ ↦ by
      have hShuffle (A B C D : ProjQuadraticSpace I) :
          ProjQuadraticSpace.Isometry ((A.orthSum B).orthSum (C.orthSum D))
            ((A.orthSum C).orthSum (B.orthSum D)) :=
        (ProjQuadraticSpace.orthSumAssocIso A B _).trans <|
          (ProjQuadraticSpace.Isometry.orthSum (.refl A)
            ((ProjQuadraticSpace.orthSumAssocIso B C D).symm.trans <|
              (ProjQuadraticSpace.Isometry.orthSum
                (ProjQuadraticSpace.orthSumCommIso B C) (.refl D)).trans <|
                ProjQuadraticSpace.orthSumAssocIso C B D)).trans <|
            (ProjQuadraticSpace.orthSumAssocIso A C _).symm
      exact ⟨Q₁.directSum T₁, Q₂.directSum T₂, ⟨
        (ProjQuadraticSpace.Isometry.orthSum (.refl _)
          (projHyperbolicDirectSumIso I Q₁ T₁)).trans <|
        (hShuffle P₁ S₁ _ _).trans <|
        (ProjQuadraticSpace.Isometry.orthSum eP eS).trans <|
        (hShuffle P₂ S₂ _ _).symm.trans <|
        ProjQuadraticSpace.Isometry.orthSum (.refl _)
          (projHyperbolicDirectSumIso I Q₂ T₂).symm⟩⟩

theorem projWittQuotient_exists_left_neg {R : Type u} [Ring R]
    {I : RingWithInvolution R} (a : ProjWittQuotient I) :
    ∃ b : ProjWittQuotient I, b + a = 0 := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep a
  refine ⟨Quotient.mk (projWittSetoid I) A.neg, Quotient.sound ⟨ProjModule.zero R, A.mod, ⟨?_⟩⟩⟩
  exact (ProjQuadraticSpace.Isometry.orthSum (.refl _) (projHyperbolicZeroIsoZero I)).trans <|
    (ProjQuadraticSpace.orthSumZeroIso _).trans <|
    (ProjQuadraticSpace.orthSumCommIso A.neg A).trans <|
    (projOrthSumNegIso A).trans <|
    ((ProjQuadraticSpace.orthSumCommIso (ProjQuadraticSpace.zero I) _).trans
      (ProjQuadraticSpace.orthSumZeroIso _)).symm

instance {R : Type u} [Ring R] (I : RingWithInvolution R) : Neg (ProjWittQuotient I) where
  neg a := (projWittQuotient_exists_left_neg a).choose

instance {R : Type u} [Ring R] (I : RingWithInvolution R) : AddCommGroup (ProjWittQuotient I) where
  add := (· + ·)
  add_assoc a b c := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep a
    obtain ⟨B, rfl⟩ := Quotient.exists_rep b
    obtain ⟨C, rfl⟩ := Quotient.exists_rep c
    exact Quotient.sound ⟨ProjModule.zero R, ProjModule.zero R,
      ⟨ProjQuadraticSpace.Isometry.orthSum (ProjQuadraticSpace.orthSumAssocIso A B C) (.refl _)⟩⟩
  zero := 0
  zero_add a := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep a
    exact Quotient.sound ⟨ProjModule.zero R, ProjModule.zero R,
      ⟨ProjQuadraticSpace.Isometry.orthSum
        ((ProjQuadraticSpace.orthSumCommIso _ A).trans (ProjQuadraticSpace.orthSumZeroIso A))
        (.refl _)⟩⟩
  add_zero a := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep a
    exact Quotient.sound ⟨ProjModule.zero R, ProjModule.zero R,
      ⟨ProjQuadraticSpace.Isometry.orthSum (ProjQuadraticSpace.orthSumZeroIso A) (.refl _)⟩⟩
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel a := (projWittQuotient_exists_left_neg a).choose_spec
  add_comm a b := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep a
    obtain ⟨B, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ⟨ProjModule.zero R, ProjModule.zero R,
      ⟨ProjQuadraticSpace.Isometry.orthSum (ProjQuadraticSpace.orthSumCommIso A B) (.refl _)⟩⟩

/-- Characterization of `[P] = 0` in `evenWallLGroup .p I` by hyperbolic stabilization. -/
theorem projWallOf_eq_zero_iff {R : Type u} [Ring R] {I : RingWithInvolution R}
    (P : ProjQuadraticSpace I) :
    projWallOf P = 0 ↔ ∃ Q₁ Q₂ : ProjModule R,
      Nonempty (ProjQuadraticSpace.Isometry (P.orthSum (projHyperbolic I Q₁))
        (projHyperbolic I Q₂)) := by
  constructor
  · intro h0
    let mkQ (X : ProjQuadraticSpace I) : ProjWittQuotient I := Quotient.mk (projWittSetoid I) X
    let φ : evenWallLGroup .p I →+ ProjWittQuotient I :=
      QuotientAddGroup.lift _ (FreeAbelianGroup.lift mkQ)
        fun _ hx ↦ (AddSubgroup.closure_le _).mpr (by
          rintro y hy; rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
          rcases hy with ⟨A, B⟩ | ⟨e⟩ | ⟨M⟩
          · rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
              FreeAbelianGroup.lift_apply_of]
            change mkQ A + mkQ B - mkQ A - mkQ B = 0
            abel
          · rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
              sub_eq_zero]
            exact Quotient.sound ⟨ProjModule.zero R, ProjModule.zero R,
              ⟨ProjQuadraticSpace.Isometry.orthSum e (.refl _)⟩⟩
          · rw [FreeAbelianGroup.lift_apply_of]
            exact Quotient.sound ⟨ProjModule.zero R, M,
              ⟨(ProjQuadraticSpace.Isometry.orthSum (.refl _)
                  (projHyperbolicZeroIsoZero I)).trans <|
                (ProjQuadraticSpace.orthSumZeroIso _).trans <|
                ((ProjQuadraticSpace.orthSumCommIso (ProjQuadraticSpace.zero I) _).trans
                  (ProjQuadraticSpace.orthSumZeroIso _)).symm⟩⟩) hx
    have hφP : φ (projWallOf P) = 0 := by rw [h0, map_zero]
    simp only [φ, projWallOf, QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk',
      FreeAbelianGroup.lift_apply_of, mkQ] at hφP
    obtain ⟨Q₁, Q₂, ⟨e⟩⟩ := Quotient.exact hφP
    exact ⟨Q₁, Q₂, ⟨e.trans ((ProjQuadraticSpace.orthSumCommIso _ _).trans
      (ProjQuadraticSpace.orthSumZeroIso _))⟩⟩
  · rintro ⟨Q₁, Q₂, ⟨e⟩⟩
    have h := projWallOf_congr e
    rw [projWallOf_orthSum, projWallOf_hyperbolic, add_zero, projWallOf_hyperbolic] at h
    exact h

end SurgeryLGroup
