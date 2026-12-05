module

public import PaperLib.Analysis.Complex.HardySpace.VectorBeurling.MatrixToeplitz

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Vector-Valued Beurling–Lax–Halmos Theorem and Wandering Dimension Bound

Establishes the wandering subspace dimension bound, the vector-valued Beurling–Lax–Halmos
theorem classifying closed $S_m$-invariant subspaces of $H^2(\mathbb{T}; \mathbb{C}^m)$ as
ranges of isometric matrix Toeplitz operators $T_\Theta$, and the dual classification of closed
$S_m^*$-invariant subspaces as matrix model spaces $K_\Theta$.

## Main declarations

- `HardySpace.matrixToeplitzOp_single_apply`, `HardySpace.matrixToeplitzOp_single_hardyBasis_eq`:
  coordinate evaluation on coordinate embeddings and shift-power recursion on Hardy basis vectors.
- `HardySpace.finrank_le_of_isWanderingSubspace_piLpShift`: every wandering subspace
  $K \subseteq H^2(\mathbb{T}; \mathbb{C}^m)$ for `HardySpace.piLpShift m` is finite-dimensional
  with $\dim_{\mathbb{C}} K \le m$.
- `HardySpace.exists_isInnerMatrixMultiplier_range_eq_of_piLpShift_invariant`: a closed subspace
  $M \subseteq H^2(\mathbb{T}; \mathbb{C}^m)$ is $S_m$-invariant if and only if
  $M = \mathrm{ran}(T_\Theta)$ for an inner matrix multiplier $\Theta$ of column rank $r \le m$.
- `HardySpace.exists_isInnerMatrixMultiplier_matrixModelSpace_eq_of_adjoint_piLpShift_invariant`:
  a closed subspace $N \subseteq H^2(\mathbb{T}; \mathbb{C}^m)$ is $S_m^*$-invariant if and only
  if $N = K_\Theta$ for an inner matrix multiplier $\Theta$ of column rank $r \le m$.
- Concrete non-vacuity and sharpness witnesses: rank-zero, full-rank, non-diagonal rank-one in
  dimension two, non-wandering total space, and dense non-closed shift-invariant span.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace HardySpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private lemma piLp_sum_apply {r : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → PiLp 2 (fun _ : Fin r ↦ HardySpace)) (k : Fin r) :
    (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Section 1: Matrix Toeplitz Action on Coordinate Basis Vectors -/

section BasisAction

/-- Evaluating a matrix Toeplitz operator on a single coordinate vector `PiLp.single 2 a f`. -/
theorem matrixToeplitzOp_single_apply {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (a : Fin r) (f : HardySpace) (i : Fin m) :
    matrixToeplitzOp A (PiLp.single 2 a f) i = toeplitz (A i a) f := by
  rw [matrixToeplitzOp_apply, Finset.sum_eq_single a]
  · rw [PiLp.single_eq_same 2]
  · intro j _ hja
    rw [PiLp.single_eq_of_ne 2 hja, map_zero]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

private lemma piLpShift_pow_single_hardyBasis_zero {r : ℕ} (a : Fin r) (n : ℕ) :
    (piLpShift r ^ n) (PiLp.single 2 a (hardyBasis 0)) = PiLp.single 2 a (hardyBasis n) := by
  refine PiLp.ext fun j ↦ ?_
  rw [piLpShift_pow_apply]
  by_cases hja : j = a
  · subst hja
    rw [PiLp.single_eq_same 2, PiLp.single_eq_same 2, hardyShift_pow_hardyBasis, add_zero]
  · rw [PiLp.single_eq_of_ne 2 hja, PiLp.single_eq_of_ne 2 hja, map_zero]

private lemma piLpShift_pow_comp_matrixToeplitzOp {m r : ℕ}
    {A : Matrix (Fin m) (Fin r) LinfT} (hA : IsAnalyticMatrix A) (n : ℕ) :
    (piLpShift m ^ n) ∘L matrixToeplitzOp A = matrixToeplitzOp A ∘L (piLpShift r ^ n) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    calc (piLpShift m ^ (n + 1)) ∘L matrixToeplitzOp A
        = piLpShift m ∘L ((piLpShift m ^ n) ∘L matrixToeplitzOp A) := by
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = (piLpShift m ∘L matrixToeplitzOp A) ∘L (piLpShift r ^ n) := by
          rw [ih, ContinuousLinearMap.comp_assoc]
      _ = matrixToeplitzOp A ∘L (piLpShift r ^ (n + 1)) := by
          rw [piLpShift_comp_matrixToeplitzOp hA, ContinuousLinearMap.comp_assoc,
            ← ContinuousLinearMap.mul_def, ← pow_succ']

/-- An analytic matrix Toeplitz operator maps `PiLp.single 2 a (hardyBasis n)` to the $n$-th
vector shift of `matrixToeplitzOp A (PiLp.single 2 a (hardyBasis 0))`. -/
theorem matrixToeplitzOp_single_hardyBasis_eq {m r : ℕ}
    {A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (a : Fin r) (n : ℕ) :
    matrixToeplitzOp A (PiLp.single 2 a (hardyBasis n)) =
      (piLpShift m ^ n) (matrixToeplitzOp A (PiLp.single 2 a (hardyBasis 0))) := by
  rw [← piLpShift_pow_single_hardyBasis_zero a n, ← ContinuousLinearMap.comp_apply,
    ← piLpShift_pow_comp_matrixToeplitzOp hA n, ContinuousLinearMap.comp_apply]

end BasisAction

/-! ### Section 2: Wandering Subspace Dimension Bound -/

section WanderingDimension

private def innerSumFn {m : ℕ} (x y : PiLp 2 (fun _ : Fin m ↦ HardySpace)) :
    UnitAddCircle → ℂ :=
  fun t ↦ ∑ i : Fin m, star ((x i : L2T) t) * (y i : L2T) t

private lemma integrable_innerSumFn {m : ℕ} (x y : PiLp 2 (fun _ : Fin m ↦ HardySpace)) :
    Integrable (innerSumFn x y) μT :=
  integrable_finsetSum Finset.univ fun i _ ↦
    ((Lp.memLp (x i : L2T)).star.integrable_mul (Lp.memLp (y i : L2T))).congr
      (Eventually.of_forall fun _ ↦ rfl)

private lemma inner_hardyShift_pow_eq (x y : HardySpace) (n : ℕ) :
    ⟪x, (hardyShift ^ n) y⟫_ℂ =
      ∫ t : UnitAddCircle,
        fourier (T := 1) (n : ℤ) t • (star ((x : L2T) t) * (y : L2T) t) ∂μT := by
  change ⟪(x : L2T), (((hardyShift ^ n) y : HardySpace) : L2T)⟫_ℂ = _
  rw [L2.inner_def, hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply]
  refine integral_congr_ae <| (coeFn_fourierLp_smul (n : ℤ) (y : L2T)).mono fun t ht ↦ ?_
  dsimp only
  rw [ht, RCLike.inner_apply, smul_eq_mul, RCLike.star_def]
  ring

private lemma fourierCoeff_innerSumFn_neg_natCast {m : ℕ}
    (x y : PiLp 2 (fun _ : Fin m ↦ HardySpace)) (n : ℕ) :
    fourierCoeff (innerSumFn x y) (-(n : ℤ)) = ⟪x, (piLpShift m ^ n) y⟫_ℂ := by
  rw [fourierCoeff, neg_neg]
  have hint : ∀ i : Fin m, Integrable (fun t : UnitAddCircle ↦
      fourier (T := 1) (n : ℤ) t • (star ((x i : L2T) t) * (y i : L2T) t)) μT := fun i ↦
    (((Lp.memLp (x i : L2T)).star.integrable_mul (Lp.memLp (y i : L2T))).congr
      (Eventually.of_forall fun _ ↦ rfl)).fourier_smul (n : ℤ)
  have hsum : (fun t : UnitAddCircle ↦ fourier (T := 1) (n : ℤ) t • innerSumFn x y t) =
      fun t : UnitAddCircle ↦
        ∑ i : Fin m, fourier (T := 1) (n : ℤ) t • (star ((x i : L2T) t) * (y i : L2T) t) := by
    ext t
    simp only [innerSumFn, Finset.smul_sum]
  rw [hsum, integral_finsetSum _ fun i _ ↦ hint i, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [piLpShift_pow_apply, inner_hardyShift_pow_eq]

private lemma conj_fourierCoeff_innerSumFn {m : ℕ}
    (x y : PiLp 2 (fun _ : Fin m ↦ HardySpace)) (k : ℤ) :
    starRingEnd ℂ (fourierCoeff (innerSumFn x y) k) = fourierCoeff (innerSumFn y x) (-k) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [innerSumFn, smul_eq_mul, map_mul, map_sum, fourier_neg, RCLike.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma fourierCoeff_const_eq (c : ℂ) (k : ℤ) :
    fourierCoeff (fun _ : UnitAddCircle ↦ c) k = if k = 0 then c else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [fourierCoeff, probReal_univ]
  · simp only [fourierCoeff, smul_eq_mul, integral_mul_const, ite_eq_right hk]
    have h0 : (∫ t : UnitAddCircle, (fourier (T := 1) (-k) t : ℂ) ∂μT) =
        fourierCoeff (⇑(fourier (T := 1) 0)) k := by
      simp [fourierCoeff]
    rw [h0, congrFun (fourierCoeff_fourier (T := 1) 0) k, Pi.single_apply, ite_eq_right hk,
      zero_mul]

private lemma ae_innerSumFn_eq_ite {m d : ℕ}
    {K : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace))}
    (hK : PaperLib.Submodule.IsWanderingSubspace (piLpShift m) K)
    {u : Fin d → PiLp 2 (fun _ : Fin m ↦ HardySpace)}
    (hu : Orthonormal ℂ u) (huK : ∀ a, u a ∈ K) :
    ∀ᵐ t ∂μT, ∀ a b : Fin d, innerSumFn (u a) (u b) t = if a = b then (1 : ℂ) else 0 := by
  have hae : ∀ a b : Fin d, innerSumFn (u a) (u b) =ᵐ[μT]
      fun _ ↦ if a = b then (1 : ℂ) else 0 := fun a b ↦ by
    refine (integrable_innerSumFn (u a) (u b)).ae_eq_of_forall_fourierCoeff_eq
      (integrable_const _) fun k ↦ ?_
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
      have hk_eq : k = -(n : ℤ) := by omega
      have hn_ne : (0 : ℕ) ≠ n := by omega
      rw [hk_eq, fourierCoeff_innerSumFn_neg_natCast, fourierCoeff_const_eq,
        ite_eq_right (by omega)]
      simpa only [pow_zero, one_apply_eq_self] using
        hK.inner_pow_eq_zero hn_ne (huK a) (huK b)
    · have h0 := fourierCoeff_innerSumFn_neg_natCast (u a) (u b) 0
      simp only [Nat.cast_zero, neg_zero, pow_zero, one_apply_eq_self] at h0
      rw [h0, fourierCoeff_const_eq, ite_eq_left rfl, orthonormal_iff_ite.mp hu a b]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
      have hn_ne : (0 : ℕ) ≠ n := by omega
      rw [fourierCoeff_const_eq, ite_eq_right (by omega), ← map_eq_zero (starRingEnd ℂ),
        conj_fourierCoeff_innerSumFn, fourierCoeff_innerSumFn_neg_natCast]
      simpa only [pow_zero, one_apply_eq_self] using
        hK.inner_pow_eq_zero hn_ne (huK b) (huK a)
  exact ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hae a b

private lemma card_le_of_orthonormal_wandering {m d : ℕ}
    {K : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace))}
    (hK : PaperLib.Submodule.IsWanderingSubspace (piLpShift m) K)
    {u : Fin d → PiLp 2 (fun _ : Fin m ↦ HardySpace)}
    (hu : Orthonormal ℂ u) (huK : ∀ a, u a ∈ K) :
    d ≤ m := by
  obtain ⟨t, ht⟩ := (ae_innerSumFn_eq_ite hK hu huK).exists
  let v : Fin d → EuclideanSpace ℂ (Fin m) :=
    fun a ↦ WithLp.toLp 2 (fun i : Fin m ↦ (u a i : L2T) t)
  have hv : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun a b ↦ by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply]
    simpa only [innerSumFn, RCLike.star_def, mul_comm] using ht a b
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using
    hv.linearIndependent.fintype_card_le_finrank

private lemma not_linearIndependent_fin_succ_of_isWanderingSubspace {m : ℕ}
    {K : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace))}
    (hK : PaperLib.Submodule.IsWanderingSubspace (piLpShift m) K)
    {f : Fin (m + 1) → K} (hf : LinearIndependent ℂ f) :
    False := by
  let w : Fin (m + 1) → K := InnerProductSpace.gramSchmidtNormed ℂ f
  have hw : Orthonormal ℂ (fun a : Fin (m + 1) ↦ K.subtypeₗᵢ (w a)) :=
    (InnerProductSpace.gramSchmidtNormed_orthonormal hf).comp_linearIsometry K.subtypeₗᵢ
  have hle := card_le_of_orthonormal_wandering hK hw fun a ↦ (w a).2
  omega

/-- Every wandering subspace of `PiLp 2 (fun _ : Fin m ↦ HardySpace)` for `piLpShift m` is
finite-dimensional with complex dimension at most `m`. -/
theorem finrank_le_of_isWanderingSubspace_piLpShift {m : ℕ}
    {K : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace))}
    (hK : PaperLib.Submodule.IsWanderingSubspace (piLpShift m) K) :
    FiniteDimensional ℂ K ∧ Module.finrank ℂ K ≤ m := by
  let ι := Module.Free.ChooseBasisIndex ℂ K
  let b : Module.Basis ι ℂ K := Module.Free.chooseBasis ℂ K
  have hfin : Finite ι := by
    by_contra hinf
    have : Infinite ι := not_finite_iff_infinite.mp hinf
    let g : Fin (m + 1) → ι := fun k ↦ Infinite.natEmbedding ι k
    have hg : Function.Injective g := (Infinite.natEmbedding ι).injective.comp Fin.val_injective
    exact not_linearIndependent_fin_succ_of_isWanderingSubspace hK
      (b.linearIndependent.comp g hg)
  have : Fintype ι := Fintype.ofFinite ι
  have hfd : FiniteDimensional ℂ K := Module.Finite.of_basis b
  refine ⟨hfd, ?_⟩
  by_contra hlt
  have hcard : m + 1 ≤ Fintype.card ι := by
    have hr := Module.finrank_eq_card_basis b
    omega
  let g : Fin (m + 1) → ι := (Fintype.equivFin ι).symm ∘ Fin.castLE hcard
  have hg : Function.Injective g :=
    (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective hcard)
  exact not_linearIndependent_fin_succ_of_isWanderingSubspace hK (b.linearIndependent.comp g hg)

end WanderingDimension

/-! ### Section 3: Vector-Valued Beurling–Lax–Halmos Theorem -/

section BeurlingLaxHalmos

private lemma restrict_pow_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H →L[ℂ] H} {M : Submodule ℂ H} (hM : ∀ x ∈ M, S x ∈ M) (n : ℕ) (x : M) :
    (((S.restrict hM ^ n) x : M) : H) = (S ^ n) (x : H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrict_apply, ih]

private lemma piLpShift_pow_mem_of_invariant {m : ℕ}
    {M : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace))}
    (hM_inv : ∀ f ∈ M, piLpShift m f ∈ M) (n : ℕ)
    {f : PiLp 2 (fun _ : Fin m ↦ HardySpace)} (hf : f ∈ M) :
    (piLpShift m ^ n) f ∈ M := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hM_inv _ ih

private lemma woldUnitarySubspace_restrict_piLpShift_eq_bot {m : ℕ}
    {M : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace))}
    (hM_inv : ∀ f ∈ M, piLpShift m f ∈ M) :
    PaperLib.ContinuousLinearMap.woldUnitarySubspace ((piLpShift m).restrict hM_inv) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx_mem : (x : PiLp 2 (fun _ : Fin m ↦ HardySpace)) ∈
      PaperLib.ContinuousLinearMap.woldUnitarySubspace (piLpShift m) := by
    rw [PaperLib.ContinuousLinearMap.mem_woldUnitarySubspace_iff] at hx ⊢
    intro n
    obtain ⟨y, hy⟩ := hx n
    refine ⟨(y : PiLp 2 (fun _ : Fin m ↦ HardySpace)), ?_⟩
    rw [← restrict_pow_coe hM_inv n y, hy]
  have hnorm := PaperLib.ContinuousLinearMap.norm_adjoint_pow_eq_of_mem_woldUnitarySubspace
    (isometry_piLpShift m) hx_mem
  have htend : Tendsto
      (fun n : ℕ ↦ ‖((ContinuousLinearMap.adjoint (piLpShift m) ^ n)
        (x : PiLp 2 (fun _ : Fin m ↦ HardySpace)))‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_adjoint_piLpShift_pow_zero m
      (x : PiLp 2 (fun _ : Fin m ↦ HardySpace))).norm
  have hzero : ‖(x : PiLp 2 (fun _ : Fin m ↦ HardySpace))‖ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hnorm n).symm) htend
  exact (Submodule.mem_bot ℂ).mpr (Subtype.ext (norm_eq_zero.mp hzero))

/-- **Vector-Valued Beurling–Lax–Halmos Theorem.** A closed subspace
$M \subseteq H^2(\mathbb{T}; \mathbb{C}^m)$ is invariant under the vector unilateral shift $S_m$
if and only if $M = \mathrm{ran}(T_\Theta)$ for some integer $r \le m$ and some inner matrix
multiplier $\Theta \in H^\infty_{m \times r}(\mathbb{T})$. -/
theorem exists_isInnerMatrixMultiplier_range_eq_of_piLpShift_invariant {m : ℕ}
    (M : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace)))
    (hM_closed : IsClosed (M : Set (PiLp 2 (fun _ : Fin m ↦ HardySpace)))) :
    (∀ f ∈ M, piLpShift m f ∈ M) ↔
      ∃ r : ℕ, r ≤ m ∧
        ∃ Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
          IsInnerMatrixMultiplier Θ ∧
            LinearMap.range (matrixToeplitzOp Θ).toLinearMap = M := by
  constructor
  · intro hM_inv
    let H := PiLp 2 (fun _ : Fin m ↦ HardySpace)
    have : CompleteSpace M := hM_closed.completeSpace_coe
    let T : ↥M →L[ℂ] ↥M := (piLpShift m).restrict hM_inv
    have hT_iso : Isometry T := AddMonoidHomClass.isometry_of_norm T fun x ↦ by
      rw [← Submodule.norm_coe, ContinuousLinearMap.coe_restrict_apply, ← Submodule.norm_coe,
        norm_piLpShift_apply]
    have hT_unit : PaperLib.ContinuousLinearMap.woldUnitarySubspace T = ⊥ :=
      woldUnitarySubspace_restrict_piLpShift_eq_bot hM_inv
    have hT_shift_top : PaperLib.ContinuousLinearMap.woldShiftSubspace T = ⊤ := by
      rw [← PaperLib.ContinuousLinearMap.orthogonal_woldUnitarySubspace_eq_woldShiftSubspace
          hT_iso,
        hT_unit, Submodule.bot_orthogonal_eq_top]
    let K : Submodule ℂ H :=
      (PaperLib.ContinuousLinearMap.woldWanderingSubspace T).map M.subtypeL.toLinearMap
    have hK_le : K ≤ M := by
      rintro _ ⟨x₀, _, rfl⟩
      exact x₀.2
    have hK_wand : PaperLib.Submodule.IsWanderingSubspace (piLpShift m) K := by
      refine ⟨?_, fun p q hpq ↦ ?_⟩
      · have himg : (K : Set H) =
            M.subtypeₗᵢ '' (PaperLib.ContinuousLinearMap.woldWanderingSubspace T : Set M) := by
          ext z
          simp [K]
        rw [himg]
        exact M.subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _
          (PaperLib.ContinuousLinearMap.isClosed_woldWanderingSubspace T)
      · dsimp only
        rw [Submodule.isOrtho_iff_inner_eq]
        rintro _ ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩ _ ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
        change ⟪(piLpShift m ^ p) (x₀ : H), (piLpShift m ^ q) (y₀ : H)⟫_ℂ = 0
        rw [← restrict_pow_coe hM_inv p x₀, ← restrict_pow_coe hM_inv q y₀]
        change ⟪(T ^ p) x₀, (T ^ q) y₀⟫_ℂ = 0
        exact (PaperLib.ContinuousLinearMap.isWanderingSubspace_woldWanderingSubspace
          hT_iso).inner_pow_eq_zero hpq hx₀ hy₀
    obtain ⟨hK_fin, hr_le⟩ := finrank_le_of_isWanderingSubspace_piLpShift hK_wand
    let r : ℕ := Module.finrank ℂ K
    let bK : OrthonormalBasis (Fin r) ℂ K := stdOrthonormalBasis ℂ K
    let u : Fin r → H := fun a ↦ (bK a : H)
    have hu_mem : ∀ a, u a ∈ K := fun a ↦ (bK a).2
    have hu_orth : Orthonormal ℂ u := bK.orthonormal.comp_linearIsometry K.subtypeₗᵢ
    have hae_inner := ae_innerSumFn_eq_ite hK_wand hu_orth hu_mem
    have hnorm_le : ∀ (i : Fin m) (a : Fin r), ∀ᵐ t ∂μT, ‖(u a i : L2T) t‖ ≤ 1 := fun i a ↦ by
      filter_upwards [hae_inner] with t ht
      have hsum := ht a a
      rw [ite_eq_left rfl] at hsum
      have hsq : ∑ j : Fin m, ‖(u a j : L2T) t‖ ^ 2 = 1 := by
        have hc : ((∑ j : Fin m, ‖(u a j : L2T) t‖ ^ 2 : ℝ) : ℂ) = 1 := by
          simpa only [innerSumFn, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum,
            Complex.ofReal_pow] using hsum
        exact_mod_cast hc
      have hle : ‖(u a i : L2T) t‖ ^ 2 ≤ 1 := calc
        ‖(u a i : L2T) t‖ ^ 2 ≤ ∑ j : Fin m, ‖(u a j : L2T) t‖ ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(u a j : L2T) t‖) (Finset.mem_univ i)
        _ = 1 := hsq
      nlinarith [norm_nonneg ((u a i : L2T) t)]
    have hmemLp : ∀ (i : Fin m) (a : Fin r), MemLp ((u a i : HardySpace) : L2T) ∞ μT :=
      fun i a ↦ memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hnorm_le i a)
    let Θ : Matrix (Fin m) (Fin r) LinfT :=
      Matrix.of fun i a ↦ (hmemLp i a).toLp ((u a i : HardySpace) : L2T)
    have hΘ_ae : ∀ (i : Fin m) (a : Fin r),
        (Θ i a : UnitAddCircle → ℂ) =ᵐ[μT] ((u a i : HardySpace) : L2T) :=
      fun i a ↦ (hmemLp i a).coeFn_toLp
    have hΘ_an : IsAnalyticMatrix Θ := fun i a ↦ by
      rw [mem_hardyMultiplierAlgebra_iff]
      intro n hn
      rw [fourierCoeff_congr_ae (hΘ_ae i a)]
      exact HardySpace.fourierCoeff_eq_zero (u a i) hn
    have hΘ_inner : IsInnerMatrixMultiplier Θ := by
      refine ⟨hΘ_an, (conjTranspose_mul_self_eq_one_iff_ae Θ).mpr ?_⟩
      have hpt : ∀ᵐ t ∂μT, ∀ i : Fin m, ∀ a : Fin r, Θ i a t = (u a i : L2T) t :=
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun a ↦ hΘ_ae i a
      filter_upwards [hae_inner, hpt] with t ht hpt_t
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, boundaryMatrix_apply, hpt_t,
        Matrix.one_apply]
      exact ht a b
    have hΘ_basis0 : ∀ a : Fin r, matrixToeplitzOp Θ (PiLp.single 2 a (hardyBasis 0)) = u a :=
      fun a ↦ PiLp.ext fun i ↦ by
        rw [matrixToeplitzOp_single_apply]
        refine Subtype.ext (Lp.ext ?_)
        rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (hΘ_an i a)]
        filter_upwards [Lp.multiplicationOperator_ae (Θ i a) ((hardyBasis 0 : HardySpace) : L2T),
          hΘ_ae i a, coeFn_fourierLp (T := 1) 2 0] with t hmul hΘt h0
        rw [hmul, hΘt, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
          smul_eq_mul, mul_one]
    have hΘ_basis : ∀ (a : Fin r) (n : ℕ),
        matrixToeplitzOp Θ (PiLp.single 2 a (hardyBasis n)) = (piLpShift m ^ n) (u a) :=
      fun a n ↦ by rw [matrixToeplitzOp_single_hardyBasis_eq hΘ_an a n, hΘ_basis0 a]
    have hrange_le : LinearMap.range (matrixToeplitzOp Θ).toLinearMap ≤ M := by
      rintro _ ⟨g, rfl⟩
      have hg_sum : g = ∑ a : Fin r, PiLp.single 2 a (g a) := by
        refine PiLp.ext fun b ↦ ?_
        rw [piLp_sum_apply, Finset.sum_eq_single b]
        · rw [PiLp.single_eq_same 2]
        · intro a _ hab
          rw [PiLp.single_eq_of_ne 2 hab.symm]
        · intro hb
          exact (hb (Finset.mem_univ b)).elim
      rw [hg_sum, map_sum]
      refine M.sum_mem fun a _ ↦ ?_
      let L : HardySpace →L[ℂ] H :=
        matrixToeplitzOp Θ ∘L
          (LinearMap.mkContinuous
            { toFun := fun f ↦ PiLp.single 2 a f
              map_add' := fun f₁ f₂ ↦ PiLp.single_add 2 a
              map_smul' := fun c f ↦ PiLp.ext fun k ↦ by
                by_cases hk : k = a <;> simp [hk] }
            1 fun f ↦ by simp [PiLp.norm_single])
      change L (g a) ∈ M
      refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span).induction
        (fun f hf ↦ ?_) (hM_closed.preimage L.continuous) (g a)
      induction hf using Submodule.span_induction with
      | mem _ hn =>
        obtain ⟨n, rfl⟩ := hn
        change matrixToeplitzOp Θ (PiLp.single 2 a (hardyBasis n)) ∈ M
        rw [hΘ_basis a n]
        exact piLpShift_pow_mem_of_invariant hM_inv n (hK_le (hu_mem a))
      | zero => simp
      | add _ _ _ _ hx hy =>
        rw [map_add]
        exact M.add_mem hx hy
      | smul c _ _ hx =>
        rw [map_smul]
        exact M.smul_mem c hx
    refine ⟨r, hr_le, Θ, hΘ_inner, le_antisymm hrange_le ?_⟩
    let R : Submodule ℂ H := LinearMap.range (matrixToeplitzOp Θ).toLinearMap
    let R₀ : Submodule ℂ M := R.comap M.subtype
    have hR_closed : IsClosed (R : Set H) :=
      isClosed_range_matrixToeplitzOp_of_isInnerMatrixMultiplier hΘ_inner
    have hR₀_closed : IsClosed (R₀ : Set M) := hR_closed.preimage continuous_subtype_val
    have hsup_le :
        ⨆ n : ℕ, (PaperLib.ContinuousLinearMap.woldWanderingSubspace T).map (T ^ n).toLinearMap ≤
          R₀ :=
      iSup_le fun n z hz ↦ by
        obtain ⟨x₀, hx₀, rfl⟩ := hz
        change (((T ^ n) x₀ : M) : H) ∈ R
        have hx₀K : (x₀ : H) ∈ K := ⟨x₀, hx₀, rfl⟩
        have hrepr := congrArg (fun v : K ↦ (v : H)) (bK.sum_repr ⟨(x₀ : H), hx₀K⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrepr
        rw [restrict_pow_coe hM_inv n x₀, ← hrepr, map_sum]
        refine R.sum_mem fun a _ ↦ ?_
        rw [map_smul]
        exact R.smul_mem _ ⟨PiLp.single 2 a (hardyBasis n), hΘ_basis a n⟩
    have htop_le : (⊤ : Submodule ℂ M) ≤ R₀ := by
      rw [← hT_shift_top, PaperLib.ContinuousLinearMap.woldShiftSubspace_def]
      exact Submodule.topologicalClosure_minimal _ hsup_le hR₀_closed
    intro y hy
    exact htop_le (Submodule.mem_top : (⟨y, hy⟩ : M) ∈ ⊤)
  · rintro ⟨r, _, Θ, hΘ, rfl⟩ f ⟨g, rfl⟩
    have hcomm := congrArg (fun S : PiLp 2 (fun _ : Fin r ↦ HardySpace) →L[ℂ]
        PiLp 2 (fun _ : Fin m ↦ HardySpace) ↦ S g)
      (piLpShift_comp_matrixToeplitzOp hΘ.isAnalyticMatrix)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    change piLpShift m (matrixToeplitzOp Θ g) ∈ LinearMap.range (matrixToeplitzOp Θ).toLinearMap
    rw [hcomm]
    exact ⟨piLpShift r g, rfl⟩

/-- **Dual Vector-Valued Beurling–Lax–Halmos Theorem.** A closed subspace
$N \subseteq H^2(\mathbb{T}; \mathbb{C}^m)$ is invariant under the adjoint shift $S_m^*$ if and
only if $N = K_\Theta = \mathrm{ran}(T_\Theta)^\perp$ for some integer $r \le m$ and some inner
matrix multiplier $\Theta \in H^\infty_{m \times r}(\mathbb{T})$. -/
theorem exists_isInnerMatrixMultiplier_matrixModelSpace_eq_of_adjoint_piLpShift_invariant
    {m : ℕ} (N : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace)))
    (hN_closed : IsClosed (N : Set (PiLp 2 (fun _ : Fin m ↦ HardySpace)))) :
    (∀ f ∈ N, ContinuousLinearMap.adjoint (piLpShift m) f ∈ N) ↔
      ∃ r : ℕ, r ≤ m ∧
        ∃ Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
          IsInnerMatrixMultiplier Θ ∧ matrixModelSpace Θ = N := by
  constructor
  · intro hN_inv
    have hM_closed : IsClosed ((Nᗮ : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace))) :
        Set (PiLp 2 (fun _ : Fin m ↦ HardySpace))) := Submodule.isClosed_orthogonal N
    have hM_inv : ∀ f ∈ Nᗮ, piLpShift m f ∈ Nᗮ := fun f hf ↦ by
      rw [Submodule.mem_orthogonal]
      intro g hg
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (Submodule.mem_orthogonal N f).mp hf _ (hN_inv g hg)
    obtain ⟨r, hr, Θ, hΘ, hrange⟩ :=
      (exists_isInnerMatrixMultiplier_range_eq_of_piLpShift_invariant Nᗮ hM_closed).mp hM_inv
    have : CompleteSpace N := hN_closed.completeSpace_coe
    have : N.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace N
    refine ⟨r, hr, Θ, hΘ, ?_⟩
    rw [matrixModelSpace_def, hrange, Submodule.orthogonal_orthogonal]
  · rintro ⟨r, _, Θ, hΘ, rfl⟩ f hf
    exact adjoint_piLpShift_mem_matrixModelSpace hΘ.isAnalyticMatrix hf

end BeurlingLaxHalmos

/-! ### Section 4: Concrete Witnesses and Sharpness Examples -/

section Witnesses

/-- Rank-zero witness: the trivial closed invariant subspace `⊥` is represented by the empty-column
inner matrix multiplier (`r = 0`). -/
theorem beurlingLaxHalmos_bot_witness (m : ℕ) :
    ∃ Θ : Matrix (Fin m) (Fin 0) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      IsInnerMatrixMultiplier Θ ∧
        LinearMap.range (matrixToeplitzOp Θ).toLinearMap =
          (⊥ : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace))) := by
  refine ⟨0, ⟨isAnalyticMatrix_zero, Subsingleton.elim _ _⟩, eq_bot_iff.mpr ?_⟩
  rintro _ ⟨g, rfl⟩
  have hg : g = 0 := Subsingleton.elim g 0
  rw [hg, map_zero, Submodule.mem_bot]

/-- Full-rank witness: the total space `⊤` is represented by the $m \times m$ identity inner
matrix multiplier (`r = m`). -/
theorem beurlingLaxHalmos_top_witness (m : ℕ) :
    IsInnerMatrixMultiplier
        (1 : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) ∧
      LinearMap.range (matrixToeplitzOp
        (1 : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))).toLinearMap =
          (⊤ : Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace))) := by
  refine ⟨isInnerMatrixMultiplier_one, eq_top_iff.mpr fun f _ ↦ ⟨f, ?_⟩⟩
  simp

/-- Non-diagonal rank-one witness in dimension $m = 2$: the $2 \times 1$ analytic matrix
$\Theta = 2^{-1/2} (1, e_1)^T$ is inner, spans a proper nontrivial closed $S_2$-invariant subspace
with wandering subspace $\mathbb{C} \cdot 2^{-1/2}(e_0, e_1)$ of dimension $1$, and yields a
nontrivial $S_2^*$-invariant model space $K_\Theta$. -/
theorem nonDiagTwoByOne_witness :
    let Θ : Matrix (Fin 2) (Fin 1) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
      Matrix.of fun i _ ↦
        ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • fourierLp (T := 1) ∞ 1] i
    let v : PiLp 2 (fun _ : Fin 2 ↦ HardySpace) := WithLp.toLp 2
      ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • hardyBasis 0,
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • hardyBasis 1]
    IsInnerMatrixMultiplier Θ ∧
      PaperLib.Submodule.IsWanderingSubspace (piLpShift 2) (ℂ ∙ v) ∧
      Module.finrank ℂ (ℂ ∙ v) = 1 ∧
      LinearMap.range (matrixToeplitzOp Θ).toLinearMap ≠ ⊥ ∧
      LinearMap.range (matrixToeplitzOp Θ).toLinearMap ≠ ⊤ ∧
      matrixModelSpace Θ ≠ ⊥ ∧
      matrixModelSpace Θ ≠ ⊤ := by
  intro Θ v
  have hΘ_an : IsAnalyticMatrix Θ := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simpa [Θ] using
        Subalgebra.smul_mem hardyMultiplierAlgebra (one_mem hardyMultiplierAlgebra) _
    · simpa [Θ] using Subalgebra.smul_mem hardyMultiplierAlgebra
        ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) _
  have h0_ae : ∀ᵐ t ∂μT, ‖(Θ 0 0) t‖ ^ 2 = (2⁻¹ : ℝ) := by
    filter_upwards [Lp.coeFn_smul (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) (1 : LinfT),
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t hs h1
    change ‖(((((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • (1 : LinfT)) t)‖ ^ 2 = 2⁻¹
    rw [hs, Pi.smul_apply, h1, Pi.one_apply, smul_eq_mul, mul_one, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
  have h1_ae : ∀ᵐ t ∂μT, ‖(Θ 1 0) t‖ ^ 2 = (2⁻¹ : ℝ) := by
    filter_upwards [Lp.coeFn_smul (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) (fourierLp (T := 1) ∞ 1),
      ae_norm_fourierLp_eq_one (T := 1) ∞ 1] with t hs hne
    change ‖(((((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • fourierLp (T := 1) ∞ 1) t)‖ ^ 2 = 2⁻¹
    rw [hs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      hne, mul_one, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
  have hΘ_in : IsInnerMatrixMultiplier Θ := by
    refine ⟨hΘ_an, (conjTranspose_mul_self_eq_one_iff_ae Θ).mpr ?_⟩
    filter_upwards [h0_ae, h1_ae] with t ht0 ht1
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, boundaryMatrix_apply,
      Matrix.one_apply_eq, RCLike.star_def]
    rw [Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, ht0, ht1]
    norm_num
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, hardyBasis.orthonormal.1, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hK_wand : PaperLib.Submodule.IsWanderingSubspace (piLpShift 2) (ℂ ∙ v) := by
    rw [PaperLib.Submodule.isWanderingSubspace_iff_forall_succ (isometry_piLpShift 2)]
    refine ⟨Submodule.isClosed_of_finiteDimensional _, fun n ↦ ?_⟩
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ hx _ ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change ⟪c • v, (piLpShift 2 ^ (n + 1)) (d • v)⟫_ℂ = 0
    have h0 : ⟪v, (piLpShift 2 ^ (n + 1)) v⟫_ℂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [v, piLpShift_pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul,
        hardyShift_pow_hardyBasis, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp hardyBasis.orthonormal 0 (n + 1 + 0),
        orthonormal_iff_ite.mp hardyBasis.orthonormal 1 (n + 1 + 1)]
      simp
    rw [map_smul, inner_smul_left, inner_smul_right, h0, mul_zero, mul_zero]
  have himg : matrixToeplitzOp Θ (PiLp.single 2 0 (hardyBasis 0)) = v := by
    refine PiLp.ext fun i ↦ ?_
    rw [matrixToeplitzOp_single_apply]
    fin_cases i
    · change toeplitz (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (1 : LinfT)) (hardyBasis 0) =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • hardyBasis 0
      rw [map_smul, smul_apply, ← map_one (algebraMap ℂ LinfT), toeplitz_algebraMap, one_smul,
        ContinuousLinearMap.id_apply]
    · change toeplitz (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • fourierLp (T := 1) ∞ 1) (hardyBasis 0) =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • hardyBasis 1
      rw [map_smul, smul_apply, toeplitz_fourierLp_one_hardyBasis]
  have hmem_range : v ∈ LinearMap.range (matrixToeplitzOp Θ).toLinearMap :=
    ⟨PiLp.single 2 0 (hardyBasis 0), himg⟩
  have hrange_ne_bot : LinearMap.range (matrixToeplitzOp Θ).toLinearMap ≠ ⊥ :=
    fun hbot ↦ hv_ne (by rwa [hbot, Submodule.mem_bot] at hmem_range)
  let probe : PiLp 2 (fun _ : Fin 2 ↦ HardySpace) := WithLp.toLp 2 ![0, hardyBasis 0]
  have hprobe_ne : probe ≠ 0 := fun h0 ↦
    hardyBasis.orthonormal.ne_zero 0
      (congrArg (fun x : PiLp 2 (fun _ : Fin 2 ↦ HardySpace) ↦ x 1) h0)
  have hprobe_orth : probe ∈ matrixModelSpace Θ := by
    rw [matrixModelSpace_def, Submodule.mem_orthogonal]
    rintro _ ⟨g, rfl⟩
    rw [ContinuousLinearMap.coe_coe, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [probe, Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_right, zero_add]
    have h1 : (matrixToeplitzOp Θ g) 1 =
        toeplitz (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • fourierLp (T := 1) ∞ 1) (g 0) := by
      simp [Θ]
    change ⟪(matrixToeplitzOp Θ g) 1, hardyBasis 0⟫_ℂ = 0
    rw [h1, map_smul, smul_apply, inner_smul_left, ← hardyShift_def,
      ← ContinuousLinearMap.adjoint_inner_right, ← hardyBackwardShift_def,
      hardyBackwardShift_hardyBasis_zero, inner_zero_right, mul_zero]
  have hmodel_ne_bot : matrixModelSpace Θ ≠ ⊥ :=
    fun hbot ↦ hprobe_ne (by rwa [hbot, Submodule.mem_bot] at hprobe_orth)
  have hrange_ne_top : LinearMap.range (matrixToeplitzOp Θ).toLinearMap ≠ ⊤ := fun htop ↦ by
    have hmem : probe ∈ LinearMap.range (matrixToeplitzOp Θ).toLinearMap := by
      rw [htop]
      exact Submodule.mem_top
    have h0 := (Submodule.mem_orthogonal _ _).mp hprobe_orth probe hmem
    exact hprobe_ne (inner_self_eq_zero.mp h0)
  have hmodel_ne_top : matrixModelSpace Θ ≠ ⊤ := fun htop ↦ by
    have hmem : v ∈ matrixModelSpace Θ := by
      rw [htop]
      exact Submodule.mem_top
    have h0 := (Submodule.mem_orthogonal _ _).mp hmem v hmem_range
    exact hv_ne (inner_self_eq_zero.mp h0)
  exact ⟨hΘ_in, hK_wand, finrank_span_singleton hv_ne, hrange_ne_bot, hrange_ne_top,
    hmodel_ne_bot, hmodel_ne_top⟩

/-- Sharpness witness: on `PiLp 2 (fun _ : Fin 1 ↦ HardySpace)`, the total space `⊤` is closed
and `piLpShift 1`-invariant, yet it is neither a wandering subspace nor finite-dimensional. -/
theorem not_isWanderingSubspace_top_piLpShift_one :
    ¬ PaperLib.Submodule.IsWanderingSubspace (piLpShift 1)
        (⊤ : Submodule ℂ (PiLp 2 (fun _ : Fin 1 ↦ HardySpace))) ∧
      ¬ FiniteDimensional ℂ (⊤ : Submodule ℂ (PiLp 2 (fun _ : Fin 1 ↦ HardySpace))) := by
  have hnot_wand :
      ¬ PaperLib.Submodule.IsWanderingSubspace (piLpShift 1)
          (⊤ : Submodule ℂ (PiLp 2 (fun _ : Fin 1 ↦ HardySpace))) := by
    intro h
    have hpow : (piLpShift 1 ^ 1) (PiLp.single 2 (0 : Fin 1) (hardyBasis 0)) =
        PiLp.single 2 (0 : Fin 1) (hardyBasis 1) := by
      simpa using piLpShift_pow_single_hardyBasis_zero (r := 1) 0 1
    have h1 := h.inner_pow_eq_zero (Nat.zero_ne_add_one 0)
      (Submodule.mem_top : PiLp.single 2 (0 : Fin 1) (hardyBasis 1) ∈ ⊤)
      (Submodule.mem_top : PiLp.single 2 (0 : Fin 1) (hardyBasis 0) ∈ ⊤)
    rw [pow_zero, one_apply_eq_self, hpow, PiLp.inner_apply, Fin.sum_univ_one] at h1
    simp [hardyBasis.orthonormal.1 1] at h1
  refine ⟨hnot_wand, fun hfin ↦ ?_⟩
  let d := Module.finrank ℂ (⊤ : Submodule ℂ (PiLp 2 (fun _ : Fin 1 ↦ HardySpace))) + 1
  let u : Fin d → (⊤ : Submodule ℂ (PiLp 2 (fun _ : Fin 1 ↦ HardySpace))) :=
    fun n ↦ ⟨PiLp.single 2 (0 : Fin 1) (hardyBasis n), Submodule.mem_top⟩
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(u i : PiLp 2 (fun _ : Fin 1 ↦ HardySpace)),
      (u j : PiLp 2 (fun _ : Fin 1 ↦ HardySpace))⟫_ℂ = if i = j then 1 else 0
    dsimp only [u]
    rw [PiLp.inner_apply, Fin.sum_univ_one, PiLp.single_eq_same 2, PiLp.single_eq_same 2,
      orthonormal_iff_ite.mp hardyBasis.orthonormal (i : ℕ) (j : ℕ)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (Fin.val_ne_of_ne hij), ite_eq_right hij]
  have hcard := hu.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Sharpness witness showing closedness is essential in
`exists_isInnerMatrixMultiplier_range_eq_of_piLpShift_invariant`: the polynomial span in
`PiLp 2 (fun _ : Fin 1 ↦ HardySpace)` is `piLpShift 1`-invariant and dense, yet not closed and not
equal to `LinearMap.range (matrixToeplitzOp Θ).toLinearMap` for any inner matrix multiplier `Θ`. -/
theorem not_exists_isInnerMatrixMultiplier_range_eq_polySpan :
    let M : Submodule ℂ (PiLp 2 (fun _ : Fin 1 ↦ HardySpace)) :=
      Submodule.span ℂ (Set.range fun n : ℕ ↦ PiLp.single 2 (0 : Fin 1) (hardyBasis n))
    (∀ f ∈ M, piLpShift 1 f ∈ M) ∧ ¬ IsClosed (M : Set (PiLp 2 (fun _ : Fin 1 ↦ HardySpace))) ∧
      ¬ ∃ r : ℕ, ∃ Θ : Matrix (Fin 1) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
        IsInnerMatrixMultiplier Θ ∧ LinearMap.range (matrixToeplitzOp Θ).toLinearMap = M := by
  intro M
  have hM_inv : ∀ f ∈ M, piLpShift 1 f ∈ M := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ hn =>
      obtain ⟨n, rfl⟩ := hn
      refine Submodule.subset_span ⟨n + 1, ?_⟩
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      simp
    | zero => simp
    | add _ _ _ _ hx hy =>
      rw [map_add]
      exact M.add_mem hx hy
    | smul c _ _ hx =>
      rw [map_smul]
      exact M.smul_mem c hx
  have hM_dense : M.topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hpre : (Submodule.span ℂ (Set.range hardyBasis)).topologicalClosure ≤
        M.topologicalClosure.comap piLpFinOneEquiv.symm.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (M.isClosed_topologicalClosure.preimage piLpFinOneEquiv.symm.continuous)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      refine Submodule.le_topologicalClosure M (Submodule.subset_span ⟨n, ?_⟩)
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      rfl
    have hmem : piLpFinOneEquiv f ∈
        M.topologicalClosure.comap piLpFinOneEquiv.symm.toLinearMap :=
      hpre (hardyBasis.dense_span.symm ▸ Submodule.mem_top)
    change piLpFinOneEquiv.symm (piLpFinOneEquiv f) ∈ M.topologicalClosure at hmem
    rwa [piLpFinOneEquiv.symm_apply_apply] at hmem
  have hnot_mem : piLpFinOneEquiv.symm
      (HardySpace.reproducingKernel ⟨(2⁻¹ : ℂ), by norm_num⟩) ∉ M := by
    intro hmem
    have hsupp : ∀ f ∈ M, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → hardyBasis.repr (f 0) n = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem _ hn =>
        obtain ⟨k, rfl⟩ := hn
        refine ⟨k + 1, fun n hn ↦ ?_⟩
        rw [PiLp.single_eq_same 2, HilbertBasis.repr_self, lp.single_apply,
          Pi.single_eq_of_ne (by omega)]
      | zero => exact ⟨0, fun _ _ ↦ by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨N₁, h₁⟩ := hx
        obtain ⟨N₂, h₂⟩ := hy
        exact ⟨max N₁ N₂, fun n hn ↦ by
          rw [PiLp.add_apply, map_add, lp.coeFn_add, Pi.add_apply,
            h₁ n (le_trans (le_max_left _ _) hn),
            h₂ n (le_trans (le_max_right _ _) hn), add_zero]⟩
      | smul c x _ hx =>
        obtain ⟨N, hN⟩ := hx
        exact ⟨N, fun n hn ↦ by
          rw [PiLp.smul_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, hN n hn, smul_zero]⟩
    obtain ⟨N, hN⟩ := hsupp _ hmem
    have hval := hN N le_rfl
    rw [piLpFinOneEquiv_symm_apply, HardySpace.hardyBasis_repr_reproducingKernel] at hval
    simp at hval
  have hnot_closed : ¬ IsClosed (M : Set (PiLp 2 (fun _ : Fin 1 ↦ HardySpace))) := fun hcl ↦ by
    have htop : M = ⊤ := by rw [← hM_dense, hcl.submodule_topologicalClosure_eq]
    exact hnot_mem (htop ▸ Submodule.mem_top)
  refine ⟨hM_inv, hnot_closed, ?_⟩
  rintro ⟨r, Θ, hΘ, hrange⟩
  exact hnot_closed (hrange ▸ isClosed_range_matrixToeplitzOp_of_isInnerMatrixMultiplier hΘ)

end Witnesses

end HardySpace
