module

public import PaperLib.Algebra.AlbertAlgebra.TitsConstruction
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Parameter Symmetries, Determinant Twisting, and Splitting of Tits Matrix Algebras

Grading symmetries, pure-grade Jordan invertibility, $\mathrm{GL}_3(R)$ determinant twisting,
universal splitting, and isotropic separation witnesses for Tits' first construction
`CubicJordan.TitsFirstConstruction R μ`:

1. **$\mathrm{GL}_3(R)$ determinant twisting and universal splitting**: for every invertible matrix
   `g : Matrix.GeneralLinearGroup (Fin 3) R`, `detTwistEquiv` / `detTwistRingEquiv` establishes
   $J(M_3(R), \det(g) \mu) \simeq J(M_3(R), \mu)$ via $(a_0, a_1, a_2) \mapsto
   (a_0, a_1 g, g^{-1} a_2)$, preserving `1`, `norm`, `adjoint`, `traceForm`, `freudenthalProd`,
   and `springerQuadOp`. Specializing to `splitDiagUnit μ = diag(μ, 1, 1)` yields `splitEquiv` /
   `splitRingEquiv` ($J(M_3(R), \mu) \simeq J(M_3(R), 1)$ for every unit `μ : Rˣ`).
2. **Cube-scaling and transpose-inversion symmetries**: `cubeScaleEquiv` / `cubeScaleRingEquiv`
   identifies $J(M_3(R), c^3 \mu) \simeq J(M_3(R), \mu)$ via $(a_0, a_1, a_2) \mapsto
   (a_0, c a_1, c^{-1} a_2)$, and `invParamEquiv` / `invParamRingEquiv` identifies
   $J(M_3(R), \mu^{-1}) \simeq J(M_3(R), \mu)$ via $(a_0, a_1, a_2) \mapsto
   (a_0^{\mathsf{T}}, a_2^{\mathsf{T}}, a_1^{\mathsf{T}})$.
3. **Pure-grade Jordan invertibility and isotropic splitting witnesses**: we prove sharp Jordan
   invertibility and explicit inverses for pure first-grade `⟨0, a₁, 0⟩` (`⟨0, 0, a₁⁻¹⟩`) and pure
   second-grade `⟨0, 0, a₂⟩` (`⟨0, a₂⁻¹, 0⟩`) triples, establish the rank-one idempotent
   `isRankOneIdempotent_single_zero`, and construct the nonzero isotropic vectors
   `splitIsotropicWitness` and `cubeSplitWitness`.

## Main declarations

- `CubicJordan.TitsFirstConstruction`: `detTwistEquiv`, `detTwistRingEquiv`, `cubeScaleEquiv`,
  `cubeScaleRingEquiv`, `invParamEquiv`, `invParamRingEquiv`, `splitDiagUnit`, `splitEquiv`,
  `splitRingEquiv`, `norm_pureFirst`, `adjoint_pureFirst`, `isJordanInvertible_pureFirst_iff`,
  `isJordanInverse_pureFirst`, `norm_pureSecond`, `adjoint_pureSecond`,
  `isJordanInvertible_pureSecond_iff`, `isJordanInverse_pureSecond`,
  `isRankOneIdempotent_single_zero`, `splitIsotropicWitness`, `cubeSplitWitness`
-/

public section

namespace CubicJordan

namespace TitsFirstConstruction

/-! ### 1. Determinant twisting, parameter symmetries, pure-grade inverses, and splitting -/

section SymmetriesAndSplitting

variable {R : Type*} [CommRing R]

/-- **$\mathrm{GL}_3(R)$ determinant-twisting symmetry**
$\Theta_g : J(M_3(R), \det(g) \mu) \simeq_R J(M_3(R), \mu)$, sending
`(a₀, a₁, a₂) ↦ (a₀, a₁ * g, g⁻¹ * a₂)`. -/
def detTwistEquiv (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ) :
    TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ) ≃ₗ[R]
      TitsFirstConstruction R μ where
  toFun u := ⟨u.fst, u.snd * (g : Matrix (Fin 3) (Fin 3) R),
    (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * u.trd⟩
  invFun v := ⟨v.fst, v.snd * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R),
    (g : Matrix (Fin 3) (Fin 3) R) * v.trd⟩
  left_inv u := by
    ext : 1 <;> [rfl; simp only [mul_assoc, Units.mul_inv, mul_one];
      simp only [← mul_assoc, Units.mul_inv, one_mul]]
  right_inv v := by
    ext : 1 <;> [rfl; simp only [mul_assoc, Units.inv_mul, mul_one];
      simp only [← mul_assoc, Units.inv_mul, one_mul]]
  map_add' u v := by ext : 1 <;> simp [add_mul, mul_add]
  map_smul' r u := by ext : 1 <;> simp

/-- Definitional evaluation formula for `detTwistEquiv`. -/
@[simp, grind =] theorem detTwistEquiv_apply (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ)
    (u : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    detTwistEquiv g μ u = ⟨u.fst, u.snd * (g : Matrix (Fin 3) (Fin 3) R),
      (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * u.trd⟩ := by rfl

/-- Definitional evaluation formula for `(detTwistEquiv g μ).symm`. -/
@[simp, grind =] theorem detTwistEquiv_symm_apply (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ)
    (v : TitsFirstConstruction R μ) :
    (detTwistEquiv g μ).symm v = ⟨v.fst, v.snd * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R),
      (g : Matrix (Fin 3) (Fin 3) R) * v.trd⟩ := by rfl

/-- `detTwistEquiv g μ` preserves the basepoint `1`. -/
@[grind =] theorem detTwistEquiv_one (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ) :
    detTwistEquiv g μ 1 = 1 := by ext : 1 <;> simp

private lemma mul_gl_cancel_mid (g : Matrix.GeneralLinearGroup (Fin 3) R)
    (A B : Matrix (Fin 3) (Fin 3) R) :
    (A * (g : Matrix (Fin 3) (Fin 3) R)) * ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * B) = A * B := by
  calc (A * (g : Matrix (Fin 3) (Fin 3) R)) * ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * B)
      = A * ((g : Matrix (Fin 3) (Fin 3) R) * (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R)) * B := by
          simp only [mul_assoc]
    _ = A * B := by rw [Units.mul_inv, mul_one]

private lemma titsNorm_detTwistEquiv_aux (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ)
    (u : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    (detTwistEquiv g μ u).titsNorm = u.titsNorm := by
  have hd : (g : Matrix (Fin 3) (Fin 3) R).det = (Matrix.GeneralLinearGroup.det g : R) := rfl
  have hd_inv : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R).det =
      (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : R) := rfl
  have hmul : u.fst * (u.snd * (g : Matrix (Fin 3) (Fin 3) R)) *
      ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * u.trd) = u.fst * u.snd * u.trd := by
    rw [mul_assoc u.fst, mul_gl_cancel_mid, mul_assoc]
  have hinv : (↑(Matrix.GeneralLinearGroup.det g * μ)⁻¹ : R) =
      (↑μ⁻¹ : R) * (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : R) := by rw [mul_inv_rev, Units.val_mul]
  simp only [titsNorm_def, detTwistEquiv_apply, Matrix.det_mul, hd, hd_inv, hmul, Units.val_mul,
    hinv]; ring

private lemma titsAdjoint_detTwistEquiv_aux (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ)
    (u : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    (detTwistEquiv g μ u).titsAdjoint = detTwistEquiv g μ u.titsAdjoint := by
  have hg_adj : (g : Matrix (Fin 3) (Fin 3) R).adjugate =
      (Matrix.GeneralLinearGroup.det g : R) • (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) := by
    have h := congrArg ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * ·)
      (Matrix.mul_adjugate (g : Matrix (Fin 3) (Fin 3) R))
    rwa [← mul_assoc, Units.inv_mul, one_mul, Matrix.mul_smul, mul_one] at h
  have hginv_adj : (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R).adjugate =
      (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : R) • (g : Matrix (Fin 3) (Fin 3) R) := by
    have h := congrArg ((g : Matrix (Fin 3) (Fin 3) R) * ·)
      (Matrix.mul_adjugate (↑g⁻¹ : Matrix (Fin 3) (Fin 3) R))
    rwa [← mul_assoc, Units.mul_inv, one_mul, Matrix.mul_smul, mul_one] at h
  have hinv : (↑(Matrix.GeneralLinearGroup.det g * μ)⁻¹ : R) =
      (↑μ⁻¹ : R) * (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : R) := by rw [mul_inv_rev, Units.val_mul]
  ext : 1 <;> [simp only [titsAdjoint_fst, detTwistEquiv_apply, mul_gl_cancel_mid];
    simp only [titsAdjoint_snd, detTwistEquiv_apply, Matrix.adjugate_mul_distrib, hginv_adj,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, sub_mul, mul_assoc, hinv];
    simp only [titsAdjoint_trd, detTwistEquiv_apply, Matrix.adjugate_mul_distrib, hg_adj,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub, ← mul_assoc, Units.val_mul,
      mul_comm (μ : R)]]

private lemma titsTraceForm_detTwistEquiv_aux (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ)
    (u v : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    titsTraceForm R μ (detTwistEquiv g μ u) (detTwistEquiv g μ v) =
      titsTraceForm R (Matrix.GeneralLinearGroup.det g * μ) u v := by
  have h2 : (((↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * u.trd) *
      (v.snd * (g : Matrix (Fin 3) (Fin 3) R))).trace = (u.trd * v.snd).trace := by
    rw [Matrix.trace_mul_comm ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) R) * u.trd)
      (v.snd * (g : Matrix (Fin 3) (Fin 3) R)), mul_gl_cancel_mid, Matrix.trace_mul_comm]
  simp only [titsTraceForm_apply, detTwistEquiv_apply, mul_gl_cancel_mid, Matrix.trace_add, h2]

/-- The invertible diagonal matrix $\mathrm{diag}(\mu, 1, 1) \in \mathrm{GL}_3(R)$ of determinant
`μ`. -/
def splitDiagUnit (μ : Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R where
  val := Matrix.diagonal ![μ.val, 1, 1]
  inv := Matrix.diagonal ![μ⁻¹.val, 1, 1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin 3 ↦ (![μ.val, 1, 1] i) * (![μ⁻¹.val, 1, 1] i)) = fun _ ↦ 1 := by
      funext i; fin_cases i <;> simp
    rw [h, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin 3 ↦ (![μ⁻¹.val, 1, 1] i) * (![μ.val, 1, 1] i)) = fun _ ↦ 1 := by
      funext i; fin_cases i <;> simp
    rw [h, Matrix.diagonal_one]

/-- Definitional unfolding of `splitDiagUnit` on its underlying matrix. -/
theorem splitDiagUnit_val (μ : Rˣ) :
    ((splitDiagUnit μ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      Matrix.diagonal ![μ.val, 1, 1] := by rfl

/-- Definitional unfolding of `(splitDiagUnit μ)⁻¹` on its underlying matrix. -/
@[grind =] theorem splitDiagUnit_inv_val (μ : Rˣ) :
    (↑(splitDiagUnit μ)⁻¹ : Matrix (Fin 3) (Fin 3) R) = Matrix.diagonal ![μ⁻¹.val, 1, 1] := by rfl

/-- The determinant of `splitDiagUnit μ` in `Rˣ` is `μ`. -/
@[simp, grind =] theorem det_splitDiagUnit (μ : Rˣ) :
    Matrix.GeneralLinearGroup.det (splitDiagUnit μ) = μ := by
  ext; simp [Matrix.GeneralLinearGroup.det, splitDiagUnit_val, Fin.prod_univ_three]

/-- **Universal splitting equivalence** $J(M_3(R), \mu) \simeq_R J(M_3(R), 1)$ via
$\mathrm{diag}(\mu, 1, 1) \in \mathrm{GL}_3(R)$. -/
def splitEquiv (μ : Rˣ) : TitsFirstConstruction R μ ≃ₗ[R] TitsFirstConstruction R 1 where
  toFun u := ⟨u.fst, u.snd * Matrix.diagonal ![μ.val, 1, 1],
    Matrix.diagonal ![μ⁻¹.val, 1, 1] * u.trd⟩
  invFun v := ⟨v.fst, v.snd * Matrix.diagonal ![μ⁻¹.val, 1, 1],
    Matrix.diagonal ![μ.val, 1, 1] * v.trd⟩
  left_inv u := by
    ext : 1 <;> [rfl; (dsimp only; rw [mul_assoc, ← splitDiagUnit_val μ, ← splitDiagUnit_inv_val μ,
      Units.mul_inv, mul_one]); (dsimp only; rw [← mul_assoc, ← splitDiagUnit_val μ,
      ← splitDiagUnit_inv_val μ, Units.mul_inv, one_mul])]
  right_inv v := by
    ext : 1 <;> [rfl; (dsimp only; rw [mul_assoc, ← splitDiagUnit_inv_val μ, ← splitDiagUnit_val μ,
      Units.inv_mul, mul_one]); (dsimp only; rw [← mul_assoc, ← splitDiagUnit_inv_val μ,
      ← splitDiagUnit_val μ, Units.inv_mul, one_mul])]
  map_add' u v := by ext : 1 <;> simp [add_mul, mul_add]
  map_smul' r u := by ext : 1 <;> simp

/-- Definitional evaluation formula for `splitEquiv`. -/
@[simp, grind =] theorem splitEquiv_apply (μ : Rˣ) (u : TitsFirstConstruction R μ) :
    splitEquiv μ u = ⟨u.fst, u.snd * Matrix.diagonal ![μ.val, 1, 1],
      Matrix.diagonal ![μ⁻¹.val, 1, 1] * u.trd⟩ := by rfl

/-- Definitional evaluation formula for `(splitEquiv μ).symm`. -/
@[simp, grind =] theorem splitEquiv_symm_apply (μ : Rˣ) (v : TitsFirstConstruction R 1) :
    (splitEquiv μ).symm v = ⟨v.fst, v.snd * Matrix.diagonal ![μ⁻¹.val, 1, 1],
      Matrix.diagonal ![μ.val, 1, 1] * v.trd⟩ := by rfl

/-- `splitEquiv μ` preserves the basepoint `1`. -/
@[grind =] theorem splitEquiv_one (μ : Rˣ) : splitEquiv μ 1 = 1 := by ext : 1 <;> simp

private lemma splitEquiv_eq_detTwist (μ : Rˣ) (u : TitsFirstConstruction R μ) :
    splitEquiv μ u =
      detTwistEquiv (splitDiagUnit μ) 1 ⟨u.fst, u.snd, u.trd⟩ := by
  ext : 1 <;> [rfl;
    (rw [splitEquiv_apply, detTwistEquiv_apply, splitDiagUnit_val]);
    (rw [splitEquiv_apply, detTwistEquiv_apply, splitDiagUnit_inv_val])]

private lemma titsNorm_splitEquiv_aux (μ : Rˣ) (u : TitsFirstConstruction R μ) :
    (splitEquiv μ u).titsNorm = u.titsNorm := by
  let u' : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det (splitDiagUnit μ) * 1) :=
    ⟨u.fst, u.snd, u.trd⟩
  rw [splitEquiv_eq_detTwist μ u]
  exact (titsNorm_detTwistEquiv_aux (splitDiagUnit μ) 1 u').trans (by simp [u', titsNorm_def])

private lemma titsAdjoint_splitEquiv_aux (μ : Rˣ) (u : TitsFirstConstruction R μ) :
    (splitEquiv μ u).titsAdjoint = splitEquiv μ u.titsAdjoint := by
  let u' : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det (splitDiagUnit μ) * 1) :=
    ⟨u.fst, u.snd, u.trd⟩
  rw [splitEquiv_eq_detTwist μ u, titsAdjoint_detTwistEquiv_aux (splitDiagUnit μ) 1 u',
    splitEquiv_eq_detTwist μ u.titsAdjoint]
  congr 1; ext : 1 <;> simp [u', titsAdjoint_def]

private lemma titsTraceForm_splitEquiv_aux (μ : Rˣ) (u v : TitsFirstConstruction R μ) :
    titsTraceForm R 1 (splitEquiv μ u) (splitEquiv μ v) = titsTraceForm R μ u v := by
  let u' : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det (splitDiagUnit μ) * 1) :=
    ⟨u.fst, u.snd, u.trd⟩
  let v' : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det (splitDiagUnit μ) * 1) :=
    ⟨v.fst, v.snd, v.trd⟩
  rw [splitEquiv_eq_detTwist μ u, splitEquiv_eq_detTwist μ v]
  exact (titsTraceForm_detTwistEquiv_aux (splitDiagUnit μ) 1 u' v').trans
    (by simp [u', v', titsTraceForm_apply])


private lemma cubicNorm_preserve_derived {J₁ J₂ : Type*} [AddCommGroup J₁] [One J₁] [Module R J₁]
    [CubicNorm R J₁] [AddCommGroup J₂] [One J₂] [Module R J₂] [CubicNorm R J₂]
    (e : J₁ →ₗ[R] J₂) (hadj : ∀ u, adjoint R (e u) = e (adjoint R u))
    (htf : ∀ u v, traceForm R (e u) (e v) = traceForm R u v) :
    (∀ u v, freudenthalProd R (e u) (e v) = e (freudenthalProd R u v)) ∧
      (∀ u v, springerQuadOp R (e u) (e v) = e (springerQuadOp R u v)) := by
  have hfp (u v : J₁) : freudenthalProd R (e u) (e v) = e (freudenthalProd R u v) := by
    rw [freudenthalProd_def, ← LinearMap.map_add, hadj, hadj, hadj, ← LinearMap.map_sub,
      ← LinearMap.map_sub, ← freudenthalProd_def]
  exact ⟨hfp, fun u v ↦ by
    rw [springerQuadOp_apply, htf, hadj, hfp, ← LinearMap.map_smul, ← LinearMap.map_sub,
      ← springerQuadOp_apply]⟩

private lemma linearEquiv_map_springer_mul [Invertible (2 : R)] {J₁ J₂ : Type*}
    [NonAssocCommRing J₁] [Module R J₁] [SMulCommClass R J₁ J₁] [IsScalarTower R J₁ J₁]
    [CubicNorm R J₁] [IsCubicJordan R J₁]
    [NonAssocCommRing J₂] [Module R J₂] [SMulCommClass R J₂ J₂] [IsScalarTower R J₂ J₂]
    [CubicNorm R J₂] [IsCubicJordan R J₂]
    (e : J₁ ≃ₗ[R] J₂) (hone : e 1 = 1) (hadj : ∀ u, adjoint R (e u) = e (adjoint R u))
    (htf : ∀ u v, traceForm R (e u) (e v) = traceForm R u v) (u v : J₁) :
    e (u * v) = e u * e v := by
  have hfp := (cubicNorm_preserve_derived e.toLinearMap hadj htf).1 u v
  have htr (z : J₁) : trace R (e z) = trace R z := by
    rw [trace_apply, ← hone, htf, ← trace_apply]
  rw [mul_eq_invOf_two_smul R (e u) (e v), mul_eq_invOf_two_smul R u v]
  simp only [← e.coe_toLinearMap, LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add] at *
  rw [hone, hfp, htr u, htr v, htf u v]

/-- `detTwistEquiv` preserves the cubic norm: $N_\mu(\Theta_g(u)) = N_{\det(g) \mu}(u)$. -/
@[grind =] theorem norm_detTwistEquiv (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ)
    (u : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    norm R (detTwistEquiv g μ u) = norm R u := by
  simpa only [norm_eq_titsNorm] using titsNorm_detTwistEquiv_aux g μ u

/-- `detTwistEquiv` intertwines the quadratic adjoint: $(\Theta_g(u))^\# = \Theta_g(u^\#)$. -/
@[grind =] theorem adjoint_detTwistEquiv (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ)
    (u : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    adjoint R (detTwistEquiv g μ u) = detTwistEquiv g μ (adjoint R u) := by
  simpa only [adjoint_eq_titsAdjoint] using titsAdjoint_detTwistEquiv_aux g μ u

/-- `detTwistEquiv` preserves `traceForm`. -/
@[grind =] theorem traceForm_detTwistEquiv (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ)
    (u v : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    traceForm R (detTwistEquiv g μ u) (detTwistEquiv g μ v) = traceForm R u v := by
  simpa only [traceForm_eq_titsTraceForm] using titsTraceForm_detTwistEquiv_aux g μ u v

/-- `detTwistEquiv` commutes with `freudenthalProd`. -/
@[grind =] theorem freudenthalProd_detTwistEquiv (g : Matrix.GeneralLinearGroup (Fin 3) R)
    (μ : Rˣ) (u v : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    freudenthalProd R (detTwistEquiv g μ u) (detTwistEquiv g μ v) =
      detTwistEquiv g μ (freudenthalProd R u v) :=
  (cubicNorm_preserve_derived (detTwistEquiv g μ).toLinearMap
    (adjoint_detTwistEquiv g μ) (traceForm_detTwistEquiv g μ)).1 u v

/-- `detTwistEquiv` commutes with `springerQuadOp`. -/
@[grind =] theorem springerQuadOp_detTwistEquiv (g : Matrix.GeneralLinearGroup (Fin 3) R)
    (μ : Rˣ) (u v : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    springerQuadOp R (detTwistEquiv g μ u) (detTwistEquiv g μ v) =
      detTwistEquiv g μ (springerQuadOp R u v) :=
  (cubicNorm_preserve_derived (detTwistEquiv g μ).toLinearMap
    (adjoint_detTwistEquiv g μ) (traceForm_detTwistEquiv g μ)).2 u v

/-- Unital Jordan ring isomorphism $J(M_3(R), \det(g) \mu) \simeq_R J(M_3(R), \mu)$ when `2` is
invertible. -/
def detTwistRingEquiv [Invertible (2 : R)] (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ) :
    TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ) ≃+*
      TitsFirstConstruction R μ :=
  { detTwistEquiv g μ with
    map_mul' := linearEquiv_map_springer_mul (detTwistEquiv g μ) (detTwistEquiv_one g μ)
      (adjoint_detTwistEquiv g μ) (traceForm_detTwistEquiv g μ) }

/-- Definitional evaluation formula for `detTwistRingEquiv` via `detTwistEquiv`. -/
@[simp, grind =] theorem detTwistRingEquiv_apply [Invertible (2 : R)]
    (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ)
    (u : TitsFirstConstruction R (Matrix.GeneralLinearGroup.det g * μ)) :
    detTwistRingEquiv g μ u = detTwistEquiv g μ u := by rfl

/-- Definitional evaluation formula for `(detTwistRingEquiv g μ).symm` via
`(detTwistEquiv g μ).symm`. -/
@[simp, grind =] theorem detTwistRingEquiv_symm_apply [Invertible (2 : R)]
    (g : Matrix.GeneralLinearGroup (Fin 3) R) (μ : Rˣ) (v : TitsFirstConstruction R μ) :
    (detTwistRingEquiv g μ).symm v = (detTwistEquiv g μ).symm v := by rfl

/-- **Cube-scaling symmetry** $\Phi_c : J(M_3(R), c^3 \mu) \simeq_R J(M_3(R), \mu)$, sending
`(a₀, a₁, a₂) ↦ (a₀, c • a₁, c⁻¹ • a₂)`. -/
def cubeScaleEquiv (c μ : Rˣ) :
    TitsFirstConstruction R (c ^ 3 * μ) ≃ₗ[R] TitsFirstConstruction R μ where
  toFun u := ⟨u.fst, (c : R) • u.snd, (↑c⁻¹ : R) • u.trd⟩
  invFun v := ⟨v.fst, (↑c⁻¹ : R) • v.snd, (c : R) • v.trd⟩
  left_inv u := by ext : 1 <;> simp [smul_smul]
  right_inv v := by ext : 1 <;> simp [smul_smul]
  map_add' u v := by ext : 1 <;> simp [smul_add]
  map_smul' r u := by ext : 1 <;> simp [smul_comm r]

/-- Definitional evaluation formula for `cubeScaleEquiv`. -/
@[simp, grind =] theorem cubeScaleEquiv_apply (c μ : Rˣ)
    (u : TitsFirstConstruction R (c ^ 3 * μ)) :
    cubeScaleEquiv c μ u = ⟨u.fst, (c : R) • u.snd, (↑c⁻¹ : R) • u.trd⟩ := by rfl

/-- Definitional evaluation formula for `(cubeScaleEquiv c μ).symm`. -/
@[simp, grind =] theorem cubeScaleEquiv_symm_apply (c μ : Rˣ) (v : TitsFirstConstruction R μ) :
    (cubeScaleEquiv c μ).symm v = ⟨v.fst, (↑c⁻¹ : R) • v.snd, (c : R) • v.trd⟩ := by rfl

/-- `cubeScaleEquiv c μ` preserves the basepoint `1`. -/
@[grind =] theorem cubeScaleEquiv_one (c μ : Rˣ) : cubeScaleEquiv c μ 1 = 1 := by
  ext : 1 <;> simp

private lemma cubeScale_eq_detTwist (c μ : Rˣ) (u : TitsFirstConstruction R (c ^ 3 * μ)) :
    cubeScaleEquiv c μ u =
      detTwistEquiv (Matrix.GeneralLinearGroup.scalar (Fin 3) c) μ ⟨u.fst, u.snd, u.trd⟩ := by
  have hinv : (↑(Matrix.GeneralLinearGroup.scalar (Fin 3) c)⁻¹ : Matrix (Fin 3) (Fin 3) R) =
      Matrix.scalar (Fin 3) (↑c⁻¹ : R) := by rw [← map_inv]; rfl
  ext : 1
  · rfl
  · rw [cubeScaleEquiv_apply, detTwistEquiv_apply]; dsimp only
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    ext i j; simp [Matrix.mul_diagonal, mul_comm]
  · rw [cubeScaleEquiv_apply, detTwistEquiv_apply]; dsimp only
    rw [hinv, Matrix.scalar_apply]
    ext i j; simp [Matrix.diagonal_mul]

/-- `cubeScaleEquiv` preserves the cubic norm: $N_\mu(\Phi_c(u)) = N_{c^3 \mu}(u)$. -/
@[grind =] theorem norm_cubeScaleEquiv (c μ : Rˣ) (u : TitsFirstConstruction R (c ^ 3 * μ)) :
    norm R (cubeScaleEquiv c μ u) = norm R u := by
  have hg : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 3) c) * μ =
      c ^ 3 * μ := by simp [Fintype.card_fin]
  rw [cubeScale_eq_detTwist c μ u, norm_detTwistEquiv]
  simp only [norm_eq_titsNorm, titsNorm_def, hg]

/-- `cubeScaleEquiv` intertwines the quadratic adjoint: $(\Phi_c(u))^\# = \Phi_c(u^\#)$. -/
@[grind =] theorem adjoint_cubeScaleEquiv (c μ : Rˣ)
    (u : TitsFirstConstruction R (c ^ 3 * μ)) :
    adjoint R (cubeScaleEquiv c μ u) = cubeScaleEquiv c μ (adjoint R u) := by
  rw [cubeScale_eq_detTwist c μ u, adjoint_detTwistEquiv, cubeScale_eq_detTwist c μ (adjoint R u)]
  congr 1; ext : 1 <;> simp [titsAdjoint_def]

/-- `cubeScaleEquiv` preserves `traceForm`. -/
@[grind =] theorem traceForm_cubeScaleEquiv (c μ : Rˣ)
    (u v : TitsFirstConstruction R (c ^ 3 * μ)) :
    traceForm R (cubeScaleEquiv c μ u) (cubeScaleEquiv c μ v) = traceForm R u v := by
  simp [smul_smul]

/-- `cubeScaleEquiv` commutes with `freudenthalProd`. -/
@[grind =] theorem freudenthalProd_cubeScaleEquiv (c μ : Rˣ)
    (u v : TitsFirstConstruction R (c ^ 3 * μ)) :
    freudenthalProd R (cubeScaleEquiv c μ u) (cubeScaleEquiv c μ v) =
      cubeScaleEquiv c μ (freudenthalProd R u v) :=
  (cubicNorm_preserve_derived (cubeScaleEquiv c μ).toLinearMap
    (adjoint_cubeScaleEquiv c μ) (traceForm_cubeScaleEquiv c μ)).1 u v

/-- `cubeScaleEquiv` commutes with `springerQuadOp`. -/
@[grind =] theorem springerQuadOp_cubeScaleEquiv (c μ : Rˣ)
    (u v : TitsFirstConstruction R (c ^ 3 * μ)) :
    springerQuadOp R (cubeScaleEquiv c μ u) (cubeScaleEquiv c μ v) =
      cubeScaleEquiv c μ (springerQuadOp R u v) :=
  (cubicNorm_preserve_derived (cubeScaleEquiv c μ).toLinearMap
    (adjoint_cubeScaleEquiv c μ) (traceForm_cubeScaleEquiv c μ)).2 u v

/-- Unital Jordan ring isomorphism $J(M_3(R), c^3 \mu) \simeq_R J(M_3(R), \mu)$ when `2` is
invertible. -/
def cubeScaleRingEquiv [Invertible (2 : R)] (c μ : Rˣ) :
    TitsFirstConstruction R (c ^ 3 * μ) ≃+* TitsFirstConstruction R μ :=
  { cubeScaleEquiv c μ with
    map_mul' := linearEquiv_map_springer_mul (cubeScaleEquiv c μ) (cubeScaleEquiv_one c μ)
      (adjoint_cubeScaleEquiv c μ) (traceForm_cubeScaleEquiv c μ) }

/-- Definitional evaluation formula for `cubeScaleRingEquiv` via `cubeScaleEquiv`. -/
@[simp, grind =] theorem cubeScaleRingEquiv_apply [Invertible (2 : R)] (c μ : Rˣ)
    (u : TitsFirstConstruction R (c ^ 3 * μ)) : cubeScaleRingEquiv c μ u = cubeScaleEquiv c μ u :=
  by rfl

/-- Definitional evaluation formula for `(cubeScaleRingEquiv c μ).symm` via
`(cubeScaleEquiv c μ).symm`. -/
@[simp, grind =] theorem cubeScaleRingEquiv_symm_apply [Invertible (2 : R)] (c μ : Rˣ)
    (v : TitsFirstConstruction R μ) :
    (cubeScaleRingEquiv c μ).symm v = (cubeScaleEquiv c μ).symm v := by rfl

/-- **Transpose-inversion symmetry** $\Psi : J(M_3(R), \mu^{-1}) \simeq_R J(M_3(R), \mu)$, sending
`(a₀, a₁, a₂) ↦ (a₀ᵀ, a₂ᵀ, a₁ᵀ)`. -/
def invParamEquiv (μ : Rˣ) :
    TitsFirstConstruction R μ⁻¹ ≃ₗ[R] TitsFirstConstruction R μ where
  toFun u := ⟨u.fst.transpose, u.trd.transpose, u.snd.transpose⟩
  invFun v := ⟨v.fst.transpose, v.trd.transpose, v.snd.transpose⟩
  left_inv u := by ext : 1 <;> simp
  right_inv v := by ext : 1 <;> simp
  map_add' u v := by ext : 1 <;> simp
  map_smul' r u := by ext : 1 <;> simp

/-- Definitional evaluation formula for `invParamEquiv`. -/
@[simp, grind =] theorem invParamEquiv_apply (μ : Rˣ) (u : TitsFirstConstruction R μ⁻¹) :
    invParamEquiv μ u = ⟨u.fst.transpose, u.trd.transpose, u.snd.transpose⟩ := by rfl

/-- Definitional evaluation formula for `(invParamEquiv μ).symm`. -/
@[simp, grind =] theorem invParamEquiv_symm_apply (μ : Rˣ) (v : TitsFirstConstruction R μ) :
    (invParamEquiv μ).symm v = ⟨v.fst.transpose, v.trd.transpose, v.snd.transpose⟩ := by rfl

/-- `invParamEquiv μ` preserves the basepoint `1`. -/
@[grind =] theorem invParamEquiv_one (μ : Rˣ) : invParamEquiv μ 1 = 1 := by ext : 1 <;> simp

/-- `invParamEquiv` preserves the cubic norm: $N_\mu(\Psi(u)) = N_{\mu^{-1}}(u)$. -/
@[grind =] theorem norm_invParamEquiv (μ : Rˣ) (u : TitsFirstConstruction R μ⁻¹) :
    norm R (invParamEquiv μ u) = norm R u := by
  have htr : (u.fst.transpose * u.trd.transpose * u.snd.transpose).trace =
      (u.fst * u.snd * u.trd).trace := by
    have ht : u.fst.transpose * u.trd.transpose * u.snd.transpose =
        (u.snd * u.trd * u.fst).transpose := by simp only [Matrix.transpose_mul, mul_assoc]
    rw [ht, Matrix.trace_transpose, Matrix.trace_mul_comm (u.snd * u.trd) u.fst, mul_assoc]
  simp only [norm_eq_titsNorm, titsNorm_def, invParamEquiv_apply, Matrix.det_transpose, htr,
    inv_inv]; ring

/-- `invParamEquiv` intertwines the quadratic adjoint: $(\Psi(u))^\# = \Psi(u^\#)$. -/
@[grind =] theorem adjoint_invParamEquiv (μ : Rˣ) (u : TitsFirstConstruction R μ⁻¹) :
    adjoint R (invParamEquiv μ u) = invParamEquiv μ (adjoint R u) := by
  ext : 1 <;> simp [titsAdjoint_def, Matrix.adjugate_transpose]

/-- `invParamEquiv` preserves `traceForm`. -/
@[grind =] theorem traceForm_invParamEquiv (μ : Rˣ) (u v : TitsFirstConstruction R μ⁻¹) :
    traceForm R (invParamEquiv μ u) (invParamEquiv μ v) = traceForm R u v := by
  have h0 : (u.fst.transpose * v.fst.transpose).trace = (u.fst * v.fst).trace := by
    rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
  have h1 : (u.trd.transpose * v.snd.transpose + u.snd.transpose * v.trd.transpose).trace =
      (u.snd * v.trd + u.trd * v.snd).trace := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add,
      Matrix.trace_transpose, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_mul_comm v.snd u.trd, Matrix.trace_mul_comm v.trd u.snd, add_comm]
  simp only [traceForm_eq_titsTraceForm, titsTraceForm_apply, invParamEquiv_apply, h0, h1]

/-- `invParamEquiv` commutes with `freudenthalProd`. -/
@[grind =] theorem freudenthalProd_invParamEquiv (μ : Rˣ)
    (u v : TitsFirstConstruction R μ⁻¹) :
    freudenthalProd R (invParamEquiv μ u) (invParamEquiv μ v) =
      invParamEquiv μ (freudenthalProd R u v) :=
  (cubicNorm_preserve_derived (invParamEquiv μ).toLinearMap
    (adjoint_invParamEquiv μ) (traceForm_invParamEquiv μ)).1 u v

/-- `invParamEquiv` commutes with `springerQuadOp`. -/
@[grind =] theorem springerQuadOp_invParamEquiv (μ : Rˣ)
    (u v : TitsFirstConstruction R μ⁻¹) :
    springerQuadOp R (invParamEquiv μ u) (invParamEquiv μ v) =
      invParamEquiv μ (springerQuadOp R u v) :=
  (cubicNorm_preserve_derived (invParamEquiv μ).toLinearMap
    (adjoint_invParamEquiv μ) (traceForm_invParamEquiv μ)).2 u v

/-- Unital Jordan ring isomorphism $J(M_3(R), \mu^{-1}) \simeq_R J(M_3(R), \mu)$ when `2` is
invertible. -/
def invParamRingEquiv [Invertible (2 : R)] (μ : Rˣ) :
    TitsFirstConstruction R μ⁻¹ ≃+* TitsFirstConstruction R μ :=
  { invParamEquiv μ with
    map_mul' := linearEquiv_map_springer_mul (invParamEquiv μ) (invParamEquiv_one μ)
      (adjoint_invParamEquiv μ) (traceForm_invParamEquiv μ) }

/-- Definitional evaluation formula for `invParamRingEquiv` via `invParamEquiv`. -/
@[simp, grind =] theorem invParamRingEquiv_apply [Invertible (2 : R)] (μ : Rˣ)
    (u : TitsFirstConstruction R μ⁻¹) : invParamRingEquiv μ u = invParamEquiv μ u := by rfl

/-- Definitional evaluation formula for `(invParamRingEquiv μ).symm` via
`(invParamEquiv μ).symm`. -/
@[simp, grind =] theorem invParamRingEquiv_symm_apply [Invertible (2 : R)] (μ : Rˣ)
    (v : TitsFirstConstruction R μ) :
    (invParamRingEquiv μ).symm v = (invParamEquiv μ).symm v := by rfl

/-- Cubic norm of a pure first-grade triple: $N_\mu(0, a_1, 0) = \mu \det(a_1)$. -/
@[grind =] theorem norm_pureFirst (μ : Rˣ) (a₁ : Matrix (Fin 3) (Fin 3) R) :
    norm R (⟨0, a₁, 0⟩ : TitsFirstConstruction R μ) = (μ : R) * a₁.det := by simp [titsNorm_def]

/-- Quadratic adjoint of a pure first-grade triple: $(0, a_1, 0)^\# = (0, 0, \mu a_1^\#)$. -/
@[grind =] theorem adjoint_pureFirst (μ : Rˣ) (a₁ : Matrix (Fin 3) (Fin 3) R) :
    adjoint R (⟨0, a₁, 0⟩ : TitsFirstConstruction R μ) = ⟨0, 0, (μ : R) • a₁.adjugate⟩ := by
  ext : 1 <;> simp [titsAdjoint_def]

/-- Cubic norm of a pure second-grade triple: $N_\mu(0, 0, a_2) = \mu^{-1} \det(a_2)$. -/
@[grind =] theorem norm_pureSecond (μ : Rˣ) (a₂ : Matrix (Fin 3) (Fin 3) R) :
    norm R (⟨0, 0, a₂⟩ : TitsFirstConstruction R μ) = (↑μ⁻¹ : R) * a₂.det := by simp [titsNorm_def]

/-- Quadratic adjoint of a pure second-grade triple: $(0, 0, a_2)^\# = (0, \mu^{-1} a_2^\#, 0)$. -/
@[grind =] theorem adjoint_pureSecond (μ : Rˣ) (a₂ : Matrix (Fin 3) (Fin 3) R) :
    adjoint R (⟨0, 0, a₂⟩ : TitsFirstConstruction R μ) = ⟨0, (↑μ⁻¹ : R) • a₂.adjugate, 0⟩ := by
  ext : 1 <;> simp [titsAdjoint_def]

/-- When `2` is invertible in `R`, `⟨0, a₁, 0⟩` is Jordan-invertible iff `IsUnit a₁.det`. -/
@[grind =] theorem isJordanInvertible_pureFirst_iff [Invertible (2 : R)] (μ : Rˣ)
    (a₁ : Matrix (Fin 3) (Fin 3) R) :
    CommJordan.IsJordanInvertible R (⟨0, a₁, 0⟩ : TitsFirstConstruction R μ) ↔ IsUnit a₁.det := by
  rw [isJordanInvertible_iff_isUnit_norm, norm_pureFirst]
  exact ⟨fun h ↦ by simpa [← mul_assoc] using μ⁻¹.isUnit.mul h, fun h ↦ μ.isUnit.mul h⟩

/-- When `2` is invertible in `R` and `IsUnit a₁.det`, the Jordan inverse of `⟨0, a₁, 0⟩` is
`⟨0, 0, a₁⁻¹⟩`. -/
theorem isJordanInverse_pureFirst [Invertible (2 : R)] (μ : Rˣ)
    {a₁ : Matrix (Fin 3) (Fin 3) R} (ha₁ : IsUnit a₁.det) :
    CommJordan.IsJordanInverse R (⟨0, a₁, 0⟩ : TitsFirstConstruction R μ) ⟨0, 0, a₁⁻¹⟩ := by
  rw [isJordanInverse_iff_eq_inv_smul_adjoint]
  have hnorm : IsUnit (norm R (⟨0, a₁, 0⟩ : TitsFirstConstruction R μ)) := by
    rw [norm_pureFirst]; exact μ.isUnit.mul ha₁
  have hunit : hnorm.unit = μ * ha₁.unit := Units.ext <| by
    rw [IsUnit.unit_spec, Units.val_mul, norm_pureFirst, IsUnit.unit_spec]
  have hinv_coef : (↑hnorm.unit⁻¹ : R) * (μ : R) = (↑ha₁.unit⁻¹ : R) := by
    rw [hunit, mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨hnorm, ?_⟩
  rw [adjoint_pureFirst, Matrix.nonsing_inv_apply _ ha₁]
  ext : 1 <;> [simp; simp; simp only [smul_trd, smul_smul, hinv_coef]]

/-- When `2` is invertible in `R`, `⟨0, 0, a₂⟩` is Jordan-invertible iff `IsUnit a₂.det`. -/
@[grind =] theorem isJordanInvertible_pureSecond_iff [Invertible (2 : R)] (μ : Rˣ)
    (a₂ : Matrix (Fin 3) (Fin 3) R) :
    CommJordan.IsJordanInvertible R (⟨0, 0, a₂⟩ : TitsFirstConstruction R μ) ↔ IsUnit a₂.det := by
  rw [isJordanInvertible_iff_isUnit_norm, norm_pureSecond]
  exact ⟨fun h ↦ by simpa [← mul_assoc] using μ.isUnit.mul h, fun h ↦ μ⁻¹.isUnit.mul h⟩

/-- When `2` is invertible in `R` and `IsUnit a₂.det`, the Jordan inverse of `⟨0, 0, a₂⟩` is
`⟨0, a₂⁻¹, 0⟩`. -/
theorem isJordanInverse_pureSecond [Invertible (2 : R)] (μ : Rˣ)
    {a₂ : Matrix (Fin 3) (Fin 3) R} (ha₂ : IsUnit a₂.det) :
    CommJordan.IsJordanInverse R (⟨0, 0, a₂⟩ : TitsFirstConstruction R μ) ⟨0, a₂⁻¹, 0⟩ := by
  rw [isJordanInverse_iff_eq_inv_smul_adjoint]
  have hnorm : IsUnit (norm R (⟨0, 0, a₂⟩ : TitsFirstConstruction R μ)) := by
    rw [norm_pureSecond]; exact μ⁻¹.isUnit.mul ha₂
  have hunit : hnorm.unit = μ⁻¹ * ha₂.unit := Units.ext <| by
    rw [IsUnit.unit_spec, Units.val_mul, norm_pureSecond, IsUnit.unit_spec]
  have hinv_coef : (↑hnorm.unit⁻¹ : R) * (↑μ⁻¹ : R) = (↑ha₂.unit⁻¹ : R) := by
    rw [hunit, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨hnorm, ?_⟩
  rw [adjoint_pureSecond, Matrix.nonsing_inv_apply _ ha₂]
  ext : 1 <;> [simp; simp only [smul_snd, smul_smul, hinv_coef]; simp]

/-- `splitEquiv` preserves the cubic norm: $N_1(\mathrm{splitEquiv}_\mu(u)) = N_\mu(u)$. -/
@[grind =] theorem norm_splitEquiv (μ : Rˣ) (u : TitsFirstConstruction R μ) :
    norm R (splitEquiv μ u) = norm R u := by
  simpa only [norm_eq_titsNorm] using titsNorm_splitEquiv_aux μ u

/-- `splitEquiv` intertwines the quadratic adjoint. -/
@[grind =] theorem adjoint_splitEquiv (μ : Rˣ) (u : TitsFirstConstruction R μ) :
    adjoint R (splitEquiv μ u) = splitEquiv μ (adjoint R u) := by
  simpa only [adjoint_eq_titsAdjoint] using titsAdjoint_splitEquiv_aux μ u

/-- `splitEquiv` preserves `traceForm`. -/
@[grind =] theorem traceForm_splitEquiv (μ : Rˣ) (u v : TitsFirstConstruction R μ) :
    traceForm R (splitEquiv μ u) (splitEquiv μ v) = traceForm R u v := by
  simpa only [traceForm_eq_titsTraceForm] using titsTraceForm_splitEquiv_aux μ u v

/-- `splitEquiv` commutes with `freudenthalProd`. -/
@[grind =] theorem freudenthalProd_splitEquiv (μ : Rˣ) (u v : TitsFirstConstruction R μ) :
    freudenthalProd R (splitEquiv μ u) (splitEquiv μ v) =
      splitEquiv μ (freudenthalProd R u v) :=
  (cubicNorm_preserve_derived (splitEquiv μ).toLinearMap
    (adjoint_splitEquiv μ) (traceForm_splitEquiv μ)).1 u v

/-- `splitEquiv` commutes with `springerQuadOp`. -/
@[grind =] theorem springerQuadOp_splitEquiv (μ : Rˣ) (u v : TitsFirstConstruction R μ) :
    springerQuadOp R (splitEquiv μ u) (splitEquiv μ v) =
      splitEquiv μ (springerQuadOp R u v) :=
  (cubicNorm_preserve_derived (splitEquiv μ).toLinearMap
    (adjoint_splitEquiv μ) (traceForm_splitEquiv μ)).2 u v

/-- Unital Jordan ring isomorphism $J(M_3(R), \mu) \simeq_R J(M_3(R), 1)$ when `2` is invertible. -/
def splitRingEquiv [Invertible (2 : R)] (μ : Rˣ) :
    TitsFirstConstruction R μ ≃+* TitsFirstConstruction R 1 :=
  { splitEquiv μ with
    map_mul' := linearEquiv_map_springer_mul (splitEquiv μ) (splitEquiv_one μ)
      (adjoint_splitEquiv μ) (traceForm_splitEquiv μ) }

/-- Definitional evaluation formula for `splitRingEquiv` via `splitEquiv`. -/
@[simp, grind =] theorem splitRingEquiv_apply [Invertible (2 : R)] (μ : Rˣ)
    (u : TitsFirstConstruction R μ) : splitRingEquiv μ u = splitEquiv μ u := by rfl

/-- Definitional evaluation formula for `(splitRingEquiv μ).symm` via `(splitEquiv μ).symm`. -/
@[simp, grind =] theorem splitRingEquiv_symm_apply [Invertible (2 : R)] (μ : Rˣ)
    (v : TitsFirstConstruction R 1) : (splitRingEquiv μ).symm v = (splitEquiv μ).symm v := by rfl

/-! ### 2. Isotropic, rank-one idempotent, and cube-splitting separation witnesses -/

/-- `⟨Matrix.single 0 0 1, 0, 0⟩` is a rank-one idempotent in `TitsFirstConstruction R μ`. -/
theorem isRankOneIdempotent_single_zero (μ : Rˣ) :
    IsRankOneIdempotent R (⟨Matrix.single 0 0 1, 0, 0⟩ : TitsFirstConstruction R μ) := by
  obtain ⟨hadj, htr⟩ := (isRankOneIdempotent_iff R _).mp (isRankOneIdempotent_matrix_single_zero R)
  rw [adjoint_matrix_eq_adjugate] at hadj; rw [trace_matrix_apply] at htr
  exact (isRankOneIdempotent_iff R _).mpr
    ⟨by ext : 1 <;> simp [titsAdjoint_def, hadj], by rw [trace_apply_eq]; exact htr⟩

/-- `TitsFirstConstruction R μ` admits a rank-one idempotent over any commutative ring `R`. -/
theorem exists_isRankOneIdempotent (μ : Rˣ) :
    ∃ e : TitsFirstConstruction R μ, IsRankOneIdempotent R e :=
  ⟨⟨Matrix.single 0 0 1, 0, 0⟩, isRankOneIdempotent_single_zero μ⟩

/-- Over any nontrivial commutative ring `R`, `1` is not a rank-one idempotent. -/
theorem exists_not_isRankOneIdempotent [Nontrivial R] (μ : Rˣ) :
    ∃ u : TitsFirstConstruction R μ, ¬ IsRankOneIdempotent R u :=
  ⟨1, not_isRankOneIdempotent_one R⟩

/-- Explicit mixed-grade isotropic element `⟨-1, diag(μ⁻¹, 1, 1), 0⟩`. -/
def splitIsotropicWitness (μ : Rˣ) : TitsFirstConstruction R μ :=
  ⟨-1, Matrix.diagonal ![μ⁻¹.val, 1, 1], 0⟩

/-- Definitional unfolding of `splitIsotropicWitness`. -/
theorem splitIsotropicWitness_def (μ : Rˣ) :
    splitIsotropicWitness μ = ⟨-1, Matrix.diagonal ![μ⁻¹.val, 1, 1], 0⟩ := by rfl

/-- `splitIsotropicWitness μ` has vanishing cubic norm $N_\mu = 0$. -/
@[grind =] theorem norm_splitIsotropicWitness (μ : Rˣ) :
    norm R (splitIsotropicWitness μ) = 0 := by
  have hd : (-1 : Matrix (Fin 3) (Fin 3) R).det = -1 := by
    rw [show (-1 : Matrix (Fin 3) (Fin 3) R) = (-1 : R) • 1 by module, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_one]; norm_num
  simp [splitIsotropicWitness_def, titsNorm_def, hd, Fin.prod_univ_three]

/-- Over any nontrivial commutative ring `R`, `splitIsotropicWitness μ` is nonzero. -/
theorem splitIsotropicWitness_ne_zero [Nontrivial R] (μ : Rˣ) : splitIsotropicWitness μ ≠ 0 := by
  intro h
  have h00 : (-1 : Matrix (Fin 3) (Fin 3) R) 0 0 = 0 :=
    by simpa [splitIsotropicWitness_def] using congrArg (fun u ↦ u.fst (0 : Fin 3) (0 : Fin 3)) h
  simp at h00

/-- Over any nontrivial `R` with `Invertible (2 : R)`, `splitIsotropicWitness μ` is not
Jordan-invertible. -/
theorem not_isJordanInvertible_splitIsotropicWitness [Nontrivial R] [Invertible (2 : R)]
    (μ : Rˣ) : ¬ CommJordan.IsJordanInvertible R (splitIsotropicWitness μ) := by
  rw [isJordanInvertible_iff_isUnit_norm, norm_splitIsotropicWitness]; exact not_isUnit_zero

/-- Explicit cube-splitting isotropic vector `⟨-(c : R) • 1, 1, 0⟩`. -/
def cubeSplitWitness (c μ : Rˣ) : TitsFirstConstruction R μ := ⟨-(c : R) • 1, 1, 0⟩

/-- Definitional unfolding of `cubeSplitWitness`. -/
theorem cubeSplitWitness_def (c μ : Rˣ) : cubeSplitWitness c μ = ⟨-(c : R) • 1, 1, 0⟩ := by rfl

/-- Over any nontrivial commutative ring `R`, `cubeSplitWitness c μ` is nonzero. -/
theorem cubeSplitWitness_ne_zero [Nontrivial R] (c μ : Rˣ) : cubeSplitWitness c μ ≠ 0 := by
  intro h
  have h00 : (1 : Matrix (Fin 3) (Fin 3) R) 0 0 = 0 :=
    by simpa [cubeSplitWitness_def] using congrArg (fun u ↦ u.snd (0 : Fin 3) (0 : Fin 3)) h
  exact one_ne_zero h00

/-- Whenever `μ = c ^ 3` in `Rˣ`, `cubeSplitWitness c μ` has vanishing cubic norm. -/
theorem norm_cubeSplitWitness_eq_zero {c μ : Rˣ} (hμ : μ = c ^ 3) :
    norm R (cubeSplitWitness c μ) = 0 := by
  subst hμ
  have hd : (-((c : R) • (1 : Matrix (Fin 3) (Fin 3) R))).det = -(c : R) ^ 3 := by
    rw [show -((c : R) • (1 : Matrix (Fin 3) (Fin 3) R)) = (-(c : R)) • 1 by module,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; ring
  simp [cubeSplitWitness_def, titsNorm_def, hd, Units.val_pow_eq_pow_val]

/-- Whenever `μ = c ^ 3` over a nontrivial `R` with `Invertible (2 : R)`, `cubeSplitWitness c μ`
is not Jordan-invertible. -/
theorem not_isJordanInvertible_cubeSplitWitness [Nontrivial R] [Invertible (2 : R)]
    {c μ : Rˣ} (hμ : μ = c ^ 3) : ¬ CommJordan.IsJordanInvertible R (cubeSplitWitness c μ) := by
  rw [isJordanInvertible_iff_isUnit_norm, norm_cubeSplitWitness_eq_zero hμ]; exact not_isUnit_zero

/-- Positive witness: `⟨0, 1, 0⟩` is Jordan-invertible in `TitsFirstConstruction R μ`. -/
theorem exists_isJordanInvertible [Invertible (2 : R)] (μ : Rˣ) :
    ∃ u : TitsFirstConstruction R μ, CommJordan.IsJordanInvertible R u :=
  ⟨⟨0, 1, 0⟩, (isJordanInvertible_pureFirst_iff μ 1).mpr (by rw [Matrix.det_one]; exact isUnit_one)⟩

/-- Negative witness: `TitsFirstConstruction R μ` contains nonzero non-Jordan-invertible elements
over any nontrivial `R` with `Invertible (2 : R)`. -/
theorem exists_ne_zero_not_isJordanInvertible [Nontrivial R] [Invertible (2 : R)] (μ : Rˣ) :
    ∃ u : TitsFirstConstruction R μ, u ≠ 0 ∧ ¬ CommJordan.IsJordanInvertible R u :=
  ⟨splitIsotropicWitness μ, splitIsotropicWitness_ne_zero μ,
    not_isJordanInvertible_splitIsotropicWitness μ⟩

end SymmetriesAndSplitting

end TitsFirstConstruction

end CubicJordan
