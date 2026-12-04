module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GlobalArnoldi

/-!
# Variational Global GMRES, Hessenberg QR Reduction, and Restarted Cycles

Domain-agnostic theory of Global GMRES (Jbilou--Messaoudi--Sadok 1999) for invertible
matrix linear operators `L : Module.End 𝕜 (Matrix I J 𝕜)` equipped with the Frobenius inner product
`⟪A, B⟫_𝕜 = (Aᴴ * B).trace` and Frobenius norm `‖A‖`:

1. **Variational Global GMRES iterates (`Matrix.globalGmresIterate`)**:
   orthogonal projection onto the mapped Krylov image `W = (L.krylovSubspace (B - L X₀) m).map L`,
   Krylov-affine membership, orthogonal-projection characterization, and `IsLeast` residual
   minimization over `X₀ + L.krylovSubspace (B - L X₀) m`.
2. **Vectorization equivalence and finite termination**:
   exact isometric equivalence under `Matrix.vecEuclideanEquiv 𝕜 I J` with vectorized Euclidean
   GMRES `Matrix.gmresIterate` for `Matrix.kroneckerRep L`, finite termination at
   `Module.finrank 𝕜 (L.krylovSubmodule (B - L X₀))` and `Fintype.card I * Fintype.card J`, and
   exact solution recovery `Ring.inverse L B`.
3. **Rectangular Global Arnoldi Hessenberg least-squares and QR reduction**:
   exact residual norm identity `‖B - L (X₀ + ∑ j, c j • V j.castSucc)‖ = ‖β e₀ - H c‖`,
   equivalence with `Matrix.IsLeastSquaresSol`, Householder QR reduction `H = Q * R`, bottom-row
   annihilation optimality attaining `‖(Qᴴ (β e₀)) (Fin.last k)‖`, residual monotonicity, and outer
   restarted Global GMRES(`m`) cycles (`Matrix.restartedGlobalGmresIterate`).

## Main declarations

- `Matrix.globalGmresIterate`, `Matrix.exists_globalGmresIterate_proj`,
  `Matrix.globalGmresIterate_zero`,
  `Matrix.globalGmresIterate_eq_of_sub_eq_zero`, `Matrix.globalGmresIterate_zero_op`,
  `Matrix.globalGmresIterate_sub_mem_krylovSubspace`,
  `Matrix.isLeast_norm_sub_globalGmresIterate`, `Matrix.norm_sub_globalGmresIterate_le`,
  `Matrix.antitone_norm_sub_globalGmresIterate`, `Matrix.norm_sub_globalGmresIterate_le_initial`.
- `Matrix.vecEuclideanEquiv_globalGmresIterate`,
  `Matrix.sub_globalGmresIterate_eq_zero_of_finrank_krylovSubmodule_le`,
  `Matrix.sub_globalGmresIterate_eq_zero_of_finrank_le`,
  `Matrix.sub_globalGmresIterate_eq_zero_of_card_le`,
  `Matrix.globalGmresIterate_eq_ringInverse_of_card_le`.
- `Matrix.IsGlobalRectArnoldi.sub_sum_smul_eq`, `Matrix.IsGlobalRectArnoldi.norm_sub_eq`,
  `Matrix.IsGlobalRectArnoldi.forall_norm_sub_le_iff_isLeastSquaresSol`,
  `Matrix.IsGlobalRectArnoldi.norm_sub_eq_qr`,
  `Matrix.IsGlobalRectArnoldi.forall_norm_sub_le_iff_qr`,
  `Matrix.IsGlobalRectArnoldi.isLeastSquaresSol_of_qr_topSquare`,
  `Matrix.IsGlobalRectArnoldi.exists_qr_solve`.
- `Matrix.restartedGlobalGmresIterate`, `Matrix.restartedGlobalGmresIterate_def`,
  `Matrix.restartedGlobalGmresIterate_zero`, `Matrix.restartedGlobalGmresIterate_succ`,
  `Matrix.restartedGlobalGmresIterate_one`, `Matrix.restartedGlobalGmresIterate_zero_restart`,
  `Matrix.restartedGlobalGmresIterate_add`,
  `Matrix.antitone_norm_sub_restartedGlobalGmresIterate`,
  `Matrix.norm_sub_restartedGlobalGmresIterate_le_initial`.
-/

public section

open scoped Matrix.Norms.Frobenius InnerProductSpace ComplexOrder

namespace Matrix

/-! ### 1. Variational Global GMRES Iterates and Optimality -/

section VariationalGlobalGMRES

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
private lemma ringInverse_apply_cancel {L : Module.End 𝕜 (Matrix I J 𝕜)} (hL : IsUnit L)
    (E : Matrix I J 𝕜) :
    Ring.inverse L (L E) = E ∧ L (Ring.inverse L E) = E := by
  have h1 : Ring.inverse L * L = 1 := Ring.inverse_mul_cancel L hL
  have h2 : L * Ring.inverse L = 1 := Ring.mul_inverse_cancel L hL
  exact ⟨by change (Ring.inverse L * L) E = E; rw [h1]; rfl,
    by change (L * Ring.inverse L) E = E; rw [h2]; rfl⟩

private noncomputable def frobeniusProj (W : Submodule 𝕜 (Matrix I J 𝕜))
    (R₀ : Matrix I J 𝕜) : Matrix I J 𝕜 :=
  (vecEuclideanEquiv 𝕜 I J).symm
    ((W.map (vecEuclideanEquiv 𝕜 I J).toLinearMap).starProjection
      (vecEuclideanEquiv 𝕜 I J R₀))

private lemma frobeniusProj_mem (W : Submodule 𝕜 (Matrix I J 𝕜)) (R₀ : Matrix I J 𝕜) :
    frobeniusProj W R₀ ∈ W := by
  let Φ := vecEuclideanEquiv 𝕜 I J
  have hmem : (W.map Φ.toLinearMap).starProjection (Φ R₀) ∈ W.map Φ.toLinearMap :=
    Submodule.starProjection_apply_mem _ _
  rcases Submodule.mem_map.mp hmem with ⟨U, hU, hU_eq⟩
  change Φ.symm ((W.map Φ.toLinearMap).starProjection (Φ R₀)) ∈ W
  rw [← hU_eq]
  change Φ.symm (Φ U) ∈ W
  rw [Φ.symm_apply_apply]
  exact hU

private lemma frobeniusProj_inner_eq_zero (W : Submodule 𝕜 (Matrix I J 𝕜))
    (R₀ : Matrix I J 𝕜) {Z : Matrix I J 𝕜} (hZ : Z ∈ W) :
    ⟪R₀ - frobeniusProj W R₀, Z⟫_𝕜 = 0 := by
  let Φ := vecEuclideanEquiv 𝕜 I J
  rw [← inner_vecEuclideanEquiv, Φ.map_sub]
  change ⟪Φ R₀ - Φ (Φ.symm ((W.map Φ.toLinearMap).starProjection (Φ R₀))), Φ Z⟫_𝕜 = 0
  rw [Φ.apply_symm_apply]
  exact Submodule.starProjection_inner_eq_zero (Φ R₀) (Φ Z) (Submodule.mem_map_of_mem hZ)

@[simp] private lemma frobeniusProj_zero_sub (W : Submodule 𝕜 (Matrix I J 𝕜)) :
    frobeniusProj W 0 = 0 := by
  simp [frobeniusProj]

@[simp] private lemma frobeniusProj_bot (R₀ : Matrix I J 𝕜) :
    frobeniusProj (⊥ : Submodule 𝕜 (Matrix I J 𝕜)) R₀ = 0 := by
  simp [frobeniusProj]

/-- The `m`-th variational **Global GMRES** iterate for the matrix equation `L(X) = B` starting
from `X₀`, defined by `X₀ + L⁻¹(Π_{L(K_m(L, R₀))}(R₀))` with `R₀ = B - L X₀` (and `L⁻¹ = 0` when
`L` is not invertible). -/
noncomputable def globalGmresIterate (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (m : ℕ) : Matrix I J 𝕜 :=
  let R₀ := B - L X₀
  X₀ + Ring.inverse L (frobeniusProj ((L.krylovSubspace R₀ m).map L) R₀)

private lemma globalGmresIterate_eq_frobeniusProj (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    globalGmresIterate L B X₀ m =
      X₀ + Ring.inverse L (frobeniusProj ((L.krylovSubspace (B - L X₀) m).map L) (B - L X₀)) := by
  rfl

/-- Orthogonal projection expansion of `Matrix.globalGmresIterate`: there exists
`P ∈ (L.krylovSubspace (B - L X₀) m).map L` orthogonal to `B - L X₀ - P` in the Frobenius inner
product such that `globalGmresIterate L B X₀ m = X₀ + Ring.inverse L P`. -/
theorem exists_globalGmresIterate_proj (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    let R₀ := B - L X₀
    let W := (L.krylovSubspace R₀ m).map L
    ∃ P ∈ W, (∀ Z ∈ W, ⟪R₀ - P, Z⟫_𝕜 = 0) ∧
      globalGmresIterate L B X₀ m = X₀ + Ring.inverse L P :=
  ⟨frobeniusProj _ _, frobeniusProj_mem _ _, fun _ hZ ↦ frobeniusProj_inner_eq_zero _ _ hZ, rfl⟩

/-- At `m = 0`, `Matrix.globalGmresIterate` leaves `X₀` unchanged. -/
@[simp, grind =] theorem globalGmresIterate_zero (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) :
    globalGmresIterate L B X₀ 0 = X₀ := by
  simp [globalGmresIterate_eq_frobeniusProj]

/-- If `X₀` already solves `L X₀ = B`, every `Matrix.globalGmresIterate` equals `X₀`. -/
theorem globalGmresIterate_eq_of_sub_eq_zero {L : Module.End 𝕜 (Matrix I J 𝕜)}
    {B X₀ : Matrix I J 𝕜} (hR₀ : B - L X₀ = 0) (m : ℕ) :
    globalGmresIterate L B X₀ m = X₀ := by
  simp [globalGmresIterate_eq_frobeniusProj, hR₀]

/-- Degenerate zero-operator case: `globalGmresIterate 0 B X₀ m = X₀`. -/
@[simp, grind =] theorem globalGmresIterate_zero_op (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    globalGmresIterate (0 : Module.End 𝕜 (Matrix I J 𝕜)) B X₀ m = X₀ := by
  simp [globalGmresIterate_eq_frobeniusProj]

/-- When `IsUnit L`, `globalGmresIterate L B X₀ m - X₀` lies in `L.krylovSubspace (B - L X₀) m`. -/
theorem globalGmresIterate_sub_mem_krylovSubspace {L : Module.End 𝕜 (Matrix I J 𝕜)}
    (hL : IsUnit L) (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    globalGmresIterate L B X₀ m - X₀ ∈ L.krylovSubspace (B - L X₀) m := by
  let R₀ := B - L X₀
  let W := (L.krylovSubspace R₀ m).map L
  rcases Submodule.mem_map.mp (frobeniusProj_mem W R₀) with ⟨U, hU, hU_eq⟩
  have heq : globalGmresIterate L B X₀ m - X₀ = U := by
    rw [globalGmresIterate_eq_frobeniusProj, add_sub_cancel_left]
    change Ring.inverse L (frobeniusProj W R₀) = U
    rw [← hU_eq, (ringInverse_apply_cancel hL U).1]
  exact heq ▸ hU

/-- **Variational Frobenius optimality of Global GMRES**: when `IsUnit L`,
`globalGmresIterate L B X₀ m` minimizes `‖B - L Y‖` over all `Y` with
`Y - X₀ ∈ L.krylovSubspace (B - L X₀) m`. -/
theorem isLeast_norm_sub_globalGmresIterate {L : Module.End 𝕜 (Matrix I J 𝕜)}
    (hL : IsUnit L) (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    let R₀ := B - L X₀
    IsLeast {t : ℝ | ∃ Y : Matrix I J 𝕜, Y - X₀ ∈ L.krylovSubspace R₀ m ∧ t = ‖B - L Y‖}
      ‖B - L (globalGmresIterate L B X₀ m)‖ := by
  intro R₀
  let W := (L.krylovSubspace R₀ m).map L
  let P := frobeniusProj W R₀
  have hres : B - L (globalGmresIterate L B X₀ m) = R₀ - P := by
    rw [globalGmresIterate_eq_frobeniusProj, map_add, (ringInverse_apply_cancel hL P).2]
    simp only [R₀]; abel
  refine ⟨⟨globalGmresIterate L B X₀ m, globalGmresIterate_sub_mem_krylovSubspace hL B X₀ m, rfl⟩,
    ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  have horth : ⟪R₀ - P, P - L (Y - X₀)⟫_𝕜 = 0 :=
    frobeniusProj_inner_eq_zero W R₀
      (Submodule.sub_mem W (frobeniusProj_mem W R₀) (Submodule.mem_map_of_mem hY))
  have hpyth : ‖R₀ - L (Y - X₀)‖ ^ 2 = ‖R₀ - P‖ ^ 2 + ‖P - L (Y - X₀)‖ ^ 2 := by
    rw [show R₀ - L (Y - X₀) = (R₀ - P) + (P - L (Y - X₀)) by abel,
      sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  rw [hres, show B - L Y = R₀ - L (Y - X₀) by rw [map_sub]; simp only [R₀]; abel,
    ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (R₀ - L (Y - X₀)))]
  exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Direct residual comparison bound for `Matrix.globalGmresIterate`. -/
theorem norm_sub_globalGmresIterate_le {L : Module.End 𝕜 (Matrix I J 𝕜)} (hL : IsUnit L)
    (B X₀ : Matrix I J 𝕜) {m : ℕ} {Y : Matrix I J 𝕜}
    (hY : Y - X₀ ∈ L.krylovSubspace (B - L X₀) m) :
    ‖B - L (globalGmresIterate L B X₀ m)‖ ≤ ‖B - L Y‖ :=
  (isLeast_norm_sub_globalGmresIterate hL B X₀ m).2 ⟨Y, hY, rfl⟩

/-- Monotonicity of Global GMRES residual norms in the Krylov step `m`. -/
theorem antitone_norm_sub_globalGmresIterate {L : Module.End 𝕜 (Matrix I J 𝕜)} (hL : IsUnit L)
    (B X₀ : Matrix I J 𝕜) :
    Antitone (fun m ↦ ‖B - L (globalGmresIterate L B X₀ m)‖) := fun _ _ hm ↦
  norm_sub_globalGmresIterate_le hL B X₀
    (L.krylovSubspace_mono _ hm (globalGmresIterate_sub_mem_krylovSubspace hL B X₀ _))

/-- Every Global GMRES iterate has Frobenius residual at most the initial residual `‖B - L X₀‖`. -/
theorem norm_sub_globalGmresIterate_le_initial {L : Module.End 𝕜 (Matrix I J 𝕜)} (hL : IsUnit L)
    (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    ‖B - L (globalGmresIterate L B X₀ m)‖ ≤ ‖B - L X₀‖ := by
  simpa only [globalGmresIterate_zero] using
    antitone_norm_sub_globalGmresIterate hL B X₀ (Nat.zero_le m)

end VariationalGlobalGMRES

/-! ### 2. Vectorization Equivalence and Finite Termination -/

section VectorizationAndTermination

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]

private lemma map_krylovSubspace_kroneckerRep [DecidableEq I] [DecidableEq J]
    (L : Module.End 𝕜 (Matrix I J 𝕜)) (R₀ : Matrix I J 𝕜) (m : ℕ) :
    let Φ := vecEuclideanEquiv 𝕜 I J
    let K_f : Module.End 𝕜 (EuclideanSpace 𝕜 (J × I)) := (kroneckerRep L).toEuclideanLin
    (L.krylovSubspace R₀ m).map Φ.toLinearMap = K_f.krylovSubspace (Φ R₀) m := by
  intro Φ K_f
  have hpow : ∀ r : ℕ, (K_f ^ r) (Φ R₀) = Φ ((L ^ r) R₀) := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      exact (vecEuclideanEquiv_apply L ((L ^ r) R₀)).symm
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Module.End.krylovSubspace_def]
  congr 1; ext v
  simp only [Set.mem_image, Set.mem_Iio, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, hpow r⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨(L ^ r) R₀, ⟨r, hr, rfl⟩, (hpow r).symm⟩

/-- **Vectorized GMRES equivalence**: when `IsUnit L`,
`vecEuclideanEquiv 𝕜 I J (globalGmresIterate L B X₀ m)` equals the standard Euclidean GMRES iterate
`(kroneckerRep L).gmresIterate (vec B) (vec X₀) m`. -/
theorem vecEuclideanEquiv_globalGmresIterate [DecidableEq I] [DecidableEq J]
    {L : Module.End 𝕜 (Matrix I J 𝕜)} (hL : IsUnit L) (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    vecEuclideanEquiv 𝕜 I J (globalGmresIterate L B X₀ m) =
      (kroneckerRep L).gmresIterate (vecEuclideanEquiv 𝕜 I J B) (vecEuclideanEquiv 𝕜 I J X₀) m := by
  let Φ := vecEuclideanEquiv 𝕜 I J
  let R₀ := B - L X₀
  let K_L := kroneckerRep L
  let K_f : Module.End 𝕜 (EuclideanSpace 𝕜 (J × I)) := K_L.toEuclideanLin
  let W := (L.krylovSubspace R₀ m).map L
  have hr0 : Φ R₀ = Φ B - K_f (Φ X₀) := by
    rw [Φ.map_sub, vecEuclideanEquiv_apply L X₀]
  have hW_map : W.map Φ.toLinearMap = (K_f.krylovSubspace (Φ B - K_f (Φ X₀)) m).map K_f := by
    dsimp only [W]
    rw [← hr0, ← Submodule.map_comp]
    have hcomp : Φ.toLinearMap ∘ₗ L = K_f ∘ₗ Φ.toLinearMap :=
      LinearMap.ext fun E ↦ vecEuclideanEquiv_apply L E
    rw [hcomp, Submodule.map_comp, map_krylovSubspace_kroneckerRep L R₀ m]
  have hproj : ((K_f.krylovSubspace (Φ B - K_f (Φ X₀)) m).map K_f).starProjection
      (Φ B - K_f (Φ X₀)) = Φ (frobeniusProj W R₀) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun z hz ↦ ?_
    · rw [← hW_map]
      exact Submodule.mem_map_of_mem (frobeniusProj_mem W R₀)
    · rw [← hW_map] at hz
      rcases Submodule.mem_map.mp hz with ⟨Z, hZ, rfl⟩
      rw [← hr0]
      change ⟪Φ R₀ - Φ (frobeniusProj W R₀), Φ Z⟫_𝕜 = 0
      rw [← Φ.map_sub, inner_vecEuclideanEquiv]
      exact frobeniusProj_inner_eq_zero W R₀ hZ
  rw [globalGmresIterate_eq_frobeniusProj, gmresIterate_def, Φ.map_add,
    vecEuclideanEquiv_ringInverse_apply hL]
  change Φ X₀ + K_L⁻¹.toEuclideanLin (Φ (frobeniusProj W R₀)) = _
  rw [← hproj]

/-- Finite termination of Global GMRES at `Module.finrank 𝕜 (L.krylovSubmodule (B - L X₀))`. -/
theorem sub_globalGmresIterate_eq_zero_of_finrank_krylovSubmodule_le
    {L : Module.End 𝕜 (Matrix I J 𝕜)} (hL : IsUnit L) (B X₀ : Matrix I J 𝕜) {m : ℕ}
    (hm : Module.finrank 𝕜 (L.krylovSubmodule (B - L X₀)) ≤ m) :
    B - L (globalGmresIterate L B X₀ m) = 0 := by
  let R₀ := B - L X₀
  obtain ⟨U, hU_mem, hU_eq⟩ := Module.End.exists_apply_eq_self_mem_krylovSubspace_finrank hL R₀
  have hU_m : U ∈ L.krylovSubspace R₀ m := L.krylovSubspace_mono R₀ hm hU_mem
  have hle := norm_sub_globalGmresIterate_le hL B X₀ (by simpa using hU_m : (X₀ + U) - X₀ ∈ _)
  rw [show ‖B - L (X₀ + U)‖ = 0 by
    rw [map_add, hU_eq]; simp only [R₀, sub_add_eq_sub_sub, sub_self, norm_zero]] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Finite termination of Global GMRES at `Module.finrank 𝕜 (Matrix I J 𝕜)`. -/
theorem sub_globalGmresIterate_eq_zero_of_finrank_le {L : Module.End 𝕜 (Matrix I J 𝕜)}
    (hL : IsUnit L) (B X₀ : Matrix I J 𝕜) {m : ℕ}
    (hm : Module.finrank 𝕜 (Matrix I J 𝕜) ≤ m) :
    B - L (globalGmresIterate L B X₀ m) = 0 :=
  sub_globalGmresIterate_eq_zero_of_finrank_krylovSubmodule_le hL B X₀
    ((Submodule.finrank_le _).trans hm)

/-- Finite termination of Global GMRES in at most `|I| * |J|` steps. -/
theorem sub_globalGmresIterate_eq_zero_of_card_le {L : Module.End 𝕜 (Matrix I J 𝕜)}
    (hL : IsUnit L) (B X₀ : Matrix I J 𝕜) {m : ℕ}
    (hm : Fintype.card I * Fintype.card J ≤ m) :
    B - L (globalGmresIterate L B X₀ m) = 0 :=
  sub_globalGmresIterate_eq_zero_of_finrank_le hL B X₀ (by
    simpa [Module.finrank_matrix, Module.finrank_self, mul_one] using hm)

/-- Exact solution recovery of Global GMRES after `|I| * |J|` steps:
`globalGmresIterate L B X₀ m = Ring.inverse L B`. -/
theorem globalGmresIterate_eq_ringInverse_of_card_le {L : Module.End 𝕜 (Matrix I J 𝕜)}
    (hL : IsUnit L) (B X₀ : Matrix I J 𝕜) {m : ℕ}
    (hm : Fintype.card I * Fintype.card J ≤ m) :
    globalGmresIterate L B X₀ m = Ring.inverse L B := by
  have hL_eq : L (globalGmresIterate L B X₀ m) = B :=
    (sub_eq_zero.mp (sub_globalGmresIterate_eq_zero_of_card_le hL B X₀ hm)).symm
  calc globalGmresIterate L B X₀ m
      = Ring.inverse L (L (globalGmresIterate L B X₀ m)) :=
        (ringInverse_apply_cancel hL _).1.symm
    _ = Ring.inverse L B := by rw [hL_eq]

end VectorizationAndTermination

/-! ### 3. Rectangular Global Arnoldi Hessenberg Least-Squares and QR Reduction -/

section GlobalHessenbergQR

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]

/-- **Exact rectangular Global Arnoldi residual factorization**: for
`h : IsGlobalRectArnoldi L V H` with `B - L X₀ = β • V 0`,
`B - L (X₀ + ∑ j, c j • V j.castSucc) = ∑ i, (β e₀ - H c) i • V i`. -/
theorem IsGlobalRectArnoldi.sub_sum_smul_eq {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi L V H) {B X₀ : Matrix I J 𝕜} {β : 𝕜}
    (hres₀ : B - L X₀ = β • V 0) (c : EuclideanSpace 𝕜 (Fin k)) :
    B - L (X₀ + ∑ j : Fin k, c.ofLp j • V j.castSucc) =
      ∑ i : Fin (k + 1), (β • EuclideanSpace.single 0 1 - H.toEuclideanLin c).ofLp i • V i := by
  have hL := (isGlobalRectArnoldi_iff.mp h).2.2
  have hsumL : L (∑ j : Fin k, c.ofLp j • V j.castSucc) =
      ∑ i : Fin (k + 1), (H.toEuclideanLin c).ofLp i • V i := by
    rw [map_sum]
    simp_rw [map_smul, hL, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    change ∑ j : Fin k, c.ofLp j * H i j = ∑ j : Fin k, H i j * c.ofLp j
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [map_add, sub_add_eq_sub_sub, hres₀, hsumL]
  have h0 : β • V 0 = ∑ i : Fin (k + 1),
      (β • EuclideanSpace.single (0 : Fin (k + 1)) (1 : 𝕜)).ofLp i • V i := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have hs : (EuclideanSpace.single (0 : Fin (k + 1)) (1 : 𝕜)).ofLp i = 0 := by
        simp [EuclideanSpace.single, hi]
      rw [PiLp.smul_apply, smul_eq_mul, hs, mul_zero, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  rw [h0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_smul]; rfl

/-- **Exact Global GMRES Hessenberg residual norm identity**:
`‖B - L (X₀ + ∑ j, c j • V j.castSucc)‖ = ‖β e₀ - H c‖`. -/
theorem IsGlobalRectArnoldi.norm_sub_eq {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi L V H) {B X₀ : Matrix I J 𝕜} {β : 𝕜}
    (hres₀ : B - L X₀ = β • V 0) (c : EuclideanSpace 𝕜 (Fin k)) :
    ‖B - L (X₀ + ∑ j : Fin k, c.ofLp j • V j.castSucc)‖ =
      ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin c‖ := by
  have hV := (isGlobalRectArnoldi_iff.mp h).1
  rw [h.sub_sum_smul_eq hres₀ c, hV.norm_sum_smul]

/-- **Global GMRES Hessenberg least-squares equivalence**: minimizing
`‖B - L (X₀ + ∑ j, c j • V j.castSucc)‖` over `c` holds iff
`H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) c`. -/
theorem IsGlobalRectArnoldi.forall_norm_sub_le_iff_isLeastSquaresSol
    {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi L V H) {B X₀ : Matrix I J 𝕜} {β : 𝕜}
    (hres₀ : B - L X₀ = β • V 0) (c : EuclideanSpace 𝕜 (Fin k)) :
    (∀ y : EuclideanSpace 𝕜 (Fin k),
      ‖B - L (X₀ + ∑ j : Fin k, c.ofLp j • V j.castSucc)‖ ≤
        ‖B - L (X₀ + ∑ j : Fin k, y.ofLp j • V j.castSucc)‖) ↔
      H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) c := by
  simp only [h.norm_sub_eq hres₀, isLeastSquaresSol_iff, norm_sub_rev]

private lemma unitaryGroup_conjTranspose_isUnitaryCols {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin m) 𝕜) :
    Qᴴ.IsUnitaryCols := by
  rw [isUnitaryCols_iff, conjTranspose_conjTranspose, ← star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hQ]

/-- **Unitary QR residual norm preservation**: if `H = Q * R` with `Q ∈ unitaryGroup`,
`‖B - L (X₀ + ∑ j, c j • V j.castSucc)‖ = ‖Qᴴ (β e₀) - R c‖`. -/
theorem IsGlobalRectArnoldi.norm_sub_eq_qr {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi L V H) {B X₀ : Matrix I J 𝕜} {β : 𝕜}
    (hres₀ : B - L X₀ = β • V 0) {Q : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin (k + 1)) 𝕜) {R : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (hQR : H = Q * R) (c : EuclideanSpace 𝕜 (Fin k)) :
    ‖B - L (X₀ + ∑ j : Fin k, c.ofLp j • V j.castSucc)‖ =
      ‖Qᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1) - R.toEuclideanLin c‖ := by
  have hQH := unitaryGroup_conjTranspose_isUnitaryCols hQ
  have hQ_inv : Qᴴ.toEuclideanLin (H.toEuclideanLin c) = R.toEuclideanLin c := by
    rw [hQR]
    change (toLpLin 2 2 Qᴴ ∘ₗ toLpLin 2 2 (Q * R)) c = R.toEuclideanLin c
    simp only [← toLpLin_mul_same, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hQ, Matrix.one_mul]
  rw [h.norm_sub_eq hres₀ c, ← hQH.norm_toEuclideanLin, map_sub, hQ_inv]

/-- **QR least-squares equivalence**: minimizing the Global GMRES residual is equivalent to
`R.IsLeastSquaresSol (Qᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1)) c`. -/
theorem IsGlobalRectArnoldi.forall_norm_sub_le_iff_qr {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi L V H) {B X₀ : Matrix I J 𝕜} {β : 𝕜}
    (hres₀ : B - L X₀ = β • V 0) {Q : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin (k + 1)) 𝕜) {R : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (hQR : H = Q * R) (c : EuclideanSpace 𝕜 (Fin k)) :
    (∀ y : EuclideanSpace 𝕜 (Fin k),
      ‖B - L (X₀ + ∑ j : Fin k, c.ofLp j • V j.castSucc)‖ ≤
        ‖B - L (X₀ + ∑ j : Fin k, y.ofLp j • V j.castSucc)‖) ↔
      R.IsLeastSquaresSol (Qᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1)) c := by
  simp only [h.norm_sub_eq_qr hres₀ hQ hQR, isLeastSquaresSol_iff, norm_sub_rev]

/-- **Upper-trapezoidal QR backward substitution**: whenever the bottom row of `R` vanishes
(e.g. `R.IsUpperTrapezoidal`), solving `R.topSquare *ᵥ c = (Qᴴ (β e₀))_{0:k-1}` minimizes the
Global GMRES residual and attains norm `‖(Qᴴ (β e₀)) (Fin.last k)‖`. -/
theorem IsGlobalRectArnoldi.isLeastSquaresSol_of_qr_topSquare
    {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi L V H) {B X₀ : Matrix I J 𝕜} {β : 𝕜}
    (hres₀ : B - L X₀ = β • V 0) {Q : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin (k + 1)) 𝕜) {R : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (hQR : H = Q * R) (hbot : ∀ j : Fin k, R (Fin.last k) j = 0)
    {c : EuclideanSpace 𝕜 (Fin k)}
    (hc : R.topSquare *ᵥ c.ofLp =
      fun i : Fin k ↦ (Qᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1)).ofLp i.castSucc) :
    (∀ y : EuclideanSpace 𝕜 (Fin k),
      ‖B - L (X₀ + ∑ j : Fin k, c.ofLp j • V j.castSucc)‖ ≤
        ‖B - L (X₀ + ∑ j : Fin k, y.ofLp j • V j.castSucc)‖) ∧
      ‖B - L (X₀ + ∑ j : Fin k, c.ofLp j • V j.castSucc)‖ =
        ‖(Qᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1)).ofLp (Fin.last k)‖ := by
  let g := Qᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1)
  have hRc_top : ∀ i : Fin k, (R.toEuclideanLin c).ofLp i.castSucc = g.ofLp i.castSucc :=
    fun i ↦ by
      have hlhs : (R.toEuclideanLin c).ofLp i.castSucc = (R.topSquare *ᵥ c.ofLp) i := by
        simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, topSquare_apply]
      exact hlhs.trans (congr_fun hc i)
  have hRc_bot : ∀ y : EuclideanSpace 𝕜 (Fin k),
      (R.toEuclideanLin y).ofLp (Fin.last k) = 0 := fun y ↦ by
    change ∑ j : Fin k, R (Fin.last k) j * y.ofLp j = 0
    simp [hbot]
  have hnorm_c : ‖g - R.toEuclideanLin c‖ = ‖g.ofLp (Fin.last k)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hsum0 : ∑ i : Fin k, ‖(g - R.toEuclideanLin c).ofLp i.castSucc‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hRc_top i]
    rw [hsum0, zero_add]
    simp [hRc_bot c]
  refine ⟨fun y ↦ ?_, (h.norm_sub_eq_qr hres₀ hQ hQR c).trans hnorm_c⟩
  rw [h.norm_sub_eq_qr hres₀ hQ hQR c, h.norm_sub_eq_qr hres₀ hQ hQR y, hnorm_c]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [PiLp.sub_apply, hRc_bot y, sub_zero]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Existence of upper-trapezoidal QR reduction for Global GMRES**: every rectangular
Global Arnoldi decomposition admits `H = Q * R` with `Q ∈ unitaryGroup`, `R.IsUpperTrapezoidal`,
nonnegative diagonal entries, zero bottom row, and exact equivalence of least-squares solutions. -/
theorem IsGlobalRectArnoldi.exists_qr_solve {L : Module.End 𝕜 (Matrix I J 𝕜)} {k : ℕ}
    {V : Fin (k + 1) → Matrix I J 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : IsGlobalRectArnoldi L V H) {B X₀ : Matrix I J 𝕜} {β : 𝕜}
    (hres₀ : B - L X₀ = β • V 0) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin (k + 1)) 𝕜, ∃ R : Matrix (Fin (k + 1)) (Fin k) 𝕜,
      R.IsUpperTrapezoidal ∧
      (∀ i : Fin (k + 1), ∀ j : Fin k, (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
      H = Q * R ∧ (∀ j : Fin k, R (Fin.last k) j = 0) ∧
      ∀ c : EuclideanSpace 𝕜 (Fin k),
        ((∀ y : EuclideanSpace 𝕜 (Fin k),
          ‖B - L (X₀ + ∑ j : Fin k, c.ofLp j • V j.castSucc)‖ ≤
            ‖B - L (X₀ + ∑ j : Fin k, y.ofLp j • V j.castSucc)‖) ↔
          R.IsLeastSquaresSol (Qᴴ.toEuclideanLin (β • EuclideanSpace.single 0 1)) c) := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hQR⟩ := exists_qr_factorization H
  exact ⟨Q, hQ, R, hR_trap, hR_diag, hQR,
    fun j ↦ (isUpperTrapezoidal_iff.mp hR_trap) (Fin.last k) j j.isLt,
    fun c ↦ h.forall_norm_sub_le_iff_qr hres₀ hQ hQR c⟩

end GlobalHessenbergQR

/-! ### 4. Outer Restarted Global GMRES(`m`) Loop -/

section RestartedGlobalGMRES

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [Fintype J]

/-- The `q`-th outer iterate of restarted Global GMRES(`m`), repeatedly applying `m`-step
`Matrix.globalGmresIterate L B · m` starting from `X₀`. -/
noncomputable def restartedGlobalGmresIterate (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (m q : ℕ) : Matrix I J 𝕜 :=
  (fun X ↦ globalGmresIterate L B X m)^[q] X₀

/-- Definitional expansion of `Matrix.restartedGlobalGmresIterate`. -/
theorem restartedGlobalGmresIterate_def (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (m q : ℕ) :
    restartedGlobalGmresIterate L B X₀ m q = (fun X ↦ globalGmresIterate L B X m)^[q] X₀ := by
  rfl

/-- Cycle `0` of restarted Global GMRES(`m`) equals `X₀`. -/
@[simp, grind =] theorem restartedGlobalGmresIterate_zero (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    restartedGlobalGmresIterate L B X₀ m 0 = X₀ := by rfl

/-- Advancing one restart cycle applies `m` steps of `Matrix.globalGmresIterate`. -/
@[simp, grind =] theorem restartedGlobalGmresIterate_succ (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (m q : ℕ) :
    restartedGlobalGmresIterate L B X₀ m (q + 1) =
      globalGmresIterate L B (restartedGlobalGmresIterate L B X₀ m q) m :=
  Function.iterate_succ_apply' (fun X ↦ globalGmresIterate L B X m) q X₀

/-- Cycle `1` of restarted Global GMRES(`m`) equals `globalGmresIterate L B X₀ m`. -/
theorem restartedGlobalGmresIterate_one (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    restartedGlobalGmresIterate L B X₀ m 1 = globalGmresIterate L B X₀ m := by rfl

/-- Degenerate restart parameter `m = 0` leaves every iterate at `X₀`. -/
@[simp, grind =] theorem restartedGlobalGmresIterate_zero_restart (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (q : ℕ) :
    restartedGlobalGmresIterate L B X₀ 0 q = X₀ := by
  induction q with
  | zero => rfl
  | succ q ih => rw [restartedGlobalGmresIterate_succ, ih, globalGmresIterate_zero]

/-- Cycle additivity for `Matrix.restartedGlobalGmresIterate`. -/
theorem restartedGlobalGmresIterate_add (L : Module.End 𝕜 (Matrix I J 𝕜))
    (B X₀ : Matrix I J 𝕜) (m q₁ q₂ : ℕ) :
    restartedGlobalGmresIterate L B X₀ m (q₁ + q₂) =
      restartedGlobalGmresIterate L B (restartedGlobalGmresIterate L B X₀ m q₁) m q₂ := by
  rw [restartedGlobalGmresIterate_def, restartedGlobalGmresIterate_def,
    restartedGlobalGmresIterate_def, Nat.add_comm, Function.iterate_add_apply]

/-- When `IsUnit L`, outer restarted Global GMRES(`m`) residual norms are nonincreasing in `q`. -/
theorem antitone_norm_sub_restartedGlobalGmresIterate {L : Module.End 𝕜 (Matrix I J 𝕜)}
    (hL : IsUnit L) (B X₀ : Matrix I J 𝕜) (m : ℕ) :
    Antitone (fun q ↦ ‖B - L (restartedGlobalGmresIterate L B X₀ m q)‖) :=
  antitone_nat_of_succ_le fun q ↦ by
    rw [restartedGlobalGmresIterate_succ]
    exact norm_sub_globalGmresIterate_le_initial hL B _ m

/-- Every restarted Global GMRES(`m`) iterate has residual at most the initial residual. -/
theorem norm_sub_restartedGlobalGmresIterate_le_initial {L : Module.End 𝕜 (Matrix I J 𝕜)}
    (hL : IsUnit L) (B X₀ : Matrix I J 𝕜) (m q : ℕ) :
    ‖B - L (restartedGlobalGmresIterate L B X₀ m q)‖ ≤ ‖B - L X₀‖ := by
  simpa only [restartedGlobalGmresIterate_zero] using
    antitone_norm_sub_restartedGlobalGmresIterate hL B X₀ m (Nat.zero_le q)

end RestartedGlobalGMRES

end Matrix
