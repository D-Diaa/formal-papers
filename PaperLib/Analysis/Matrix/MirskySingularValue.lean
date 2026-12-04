module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Lidskii Eigenvalue Inequality, Jordan–Wielandt Dilation, and Mirsky Perturbation

This module establishes three foundational results in finite-dimensional symmetric and singular
value perturbation theory over `𝕜` (`[RCLike 𝕜]`):

1. **Lidskii's eigenvalue inequality**
   (`LinearMap.IsSymmetric.sum_eigenvalues_sub_le_sum_top_eigenvalues`):
   for symmetric endomorphisms `T, S` on an `N`-dimensional inner product space `V` and any index
   subset `I : Finset (Fin N)`, the sum of the eigenvalue shifts `λᵢ(T + S) - λᵢ(T)` over `i ∈ I`
   is bounded above by the sum of the `|I|` largest eigenvalues of `S`.
2. **Jordan–Wielandt symmetric dilation** (`LinearMap.jordanWielandtDilation`): for any linear map
   `A : E →ₗ[𝕜] F`, the block anti-diagonal operator `(y, x) ↦ (A x, A† y)` on `WithLp 2 (F × E)`
   is symmetric (`LinearMap.isSymmetric_jordanWielandtDilation`), and when `dim F = m ≤ n = dim E`
   its `m + n` decreasingly ordered eigenvalues are
   `σ₀(A), …, σ_{m-1}(A), 0, …, 0, -σ_{m-1}(A), …, -σ₀(A)`
   (`LinearMap.eigenvalues_jordanWielandtDilation_of_le`).
3. **Mirsky's singular value perturbation inequality**: applying Lidskii's inequality to the
   Jordan–Wielandt dilations of `B` and `A - B` yields the nuclear-norm perturbation bound
   `∑ᵢ |σᵢ(A) - σᵢ(B)| ≤ ‖A - B‖_*` for linear maps
   (`LinearMap.sum_abs_singularValues_sub_le_nuclear`,
   `LinearMap.sum_abs_singularValues_sub_le_nuclear_min`) and real matrices
   (`Matrix.sum_abs_singularValues_sub_le_nuclearNorm`,
   `Matrix.sum_abs_singularValues_sub_le_nuclearNorm_add`), together with explicit `2 × 2` equality
   and strict-inequality sharpness witnesses.

## Main declarations

- **Lidskii's inequality**: `LinearMap.IsSymmetric.sum_eigenvalues_sub_le_sum_top_eigenvalues`,
  `LinearMap.IsSymmetric.sum_top_eigenvalues_add_le`.
- **Jordan–Wielandt dilation**: `LinearMap.jordanWielandtDilation` (`_def`, `_apply`, `_zero`,
  `_add`, `_sub`, `_neg`), `LinearMap.isSymmetric_jordanWielandtDilation`,
  `LinearMap.eigenvalues_jordanWielandtDilation_of_le`.
- **Mirsky's perturbation bound**: `LinearMap.sum_abs_singularValues_sub_le_nuclear`,
  `LinearMap.sum_abs_singularValues_sub_le_nuclear_min`,
  `Matrix.sum_abs_singularValues_sub_le_nuclearNorm`,
  `Matrix.sum_abs_singularValues_sub_le_nuclearNorm_add`.
- **Sharpness witnesses**: `Matrix.mirsky_diagonal_fin_two_equality_witness`,
  `Matrix.mirsky_noncommuting_fin_two_strict_witness`.
-/

public section

open Module Finset
open scoped InnerProductSpace

/-! ### 1. Lidskii's Eigenvalue Inequality -/

section Lidskii

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

omit [FiniteDimensional 𝕜 V] in
private lemma isSymmetric_sub_algebraMap_id {A : V →ₗ[𝕜] V} (hA : A.IsSymmetric) (c : ℝ) :
    (A - (c : 𝕜) • LinearMap.id).IsSymmetric := by
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  rw [hA x y]

private lemma eigenvalues_sub_ofReal_smul_id {N : ℕ} {A : V →ₗ[𝕜] V} (hA : A.IsSymmetric)
    (hN : finrank 𝕜 V = N) (c : ℝ) (i : Fin N) :
    (isSymmetric_sub_algebraMap_id hA c).eigenvalues hN i = hA.eigenvalues hN i - c := by
  have heq : (isSymmetric_sub_algebraMap_id hA c).eigenvalues hN =
      fun j ↦ hA.eigenvalues hN j - c := by
    refine (isSymmetric_sub_algebraMap_id hA c).eigenvalues_eq_of_eigenbasis hN
      (hA.eigenvectorBasis hN)
      (fun _ _ hab ↦ sub_le_sub_right (hA.eigenvalues_antitone hN hab) c) fun j ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hA.apply_eigenvectorBasis hN j, RCLike.ofReal_sub, sub_smul]
  exact congrFun heq i

private noncomputable def spectralTruncOp {N : ℕ} (b : OrthonormalBasis (Fin N) 𝕜 V)
    (μ : Fin N → ℝ) : V →ₗ[𝕜] V :=
  Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal fun j ↦ (μ j : 𝕜))

omit [FiniteDimensional 𝕜 V] in
private lemma spectralTruncOp_apply_basis {N : ℕ} (b : OrthonormalBasis (Fin N) 𝕜 V)
    (μ : Fin N → ℝ) (j : Fin N) :
    spectralTruncOp b μ (b j) = (μ j : 𝕜) • b j :=
  Matrix.toLin_diagonal_apply_self b (fun i ↦ (μ i : 𝕜)) j

omit [FiniteDimensional 𝕜 V] in
private lemma isSymmetric_spectralTruncOp {N : ℕ} (b : OrthonormalBasis (Fin N) 𝕜 V)
    (μ : Fin N → ℝ) : (spectralTruncOp b μ).IsSymmetric := by
  intro x y
  rw [← b.repr.inner_map_map (spectralTruncOp b μ x) y,
    ← b.repr.inner_map_map x (spectralTruncOp b μ y),
    PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [b.repr_apply_of_eigenbasis _ (spectralTruncOp_apply_basis b μ) x j,
    b.repr_apply_of_eigenbasis _ (spectralTruncOp_apply_basis b μ) y j]
  simp only [RCLike.inner_apply, map_mul, RCLike.conj_ofReal]
  ring

omit [FiniteDimensional 𝕜 V] in
private lemma re_trace_spectralTruncOp {N : ℕ} (b : OrthonormalBasis (Fin N) 𝕜 V)
    (μ : Fin N → ℝ) :
    RCLike.re ((spectralTruncOp b μ).trace 𝕜 V) = ∑ j : Fin N, μ j := by
  rw [LinearMap.trace_eq_sum_inner _ b, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spectralTruncOp_apply_basis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    OrthonormalBasis.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]

/-- **Lidskii's eigenvalue inequality** for symmetric operators on a finite-dimensional inner
product space: for any subset `I` of eigenvalue indices, the sum of the eigenvalue shifts
`λᵢ(T + S) - λᵢ(T)` over `i ∈ I` is bounded above by the sum of the `|I|` largest eigenvalues of
`S`. -/
theorem LinearMap.IsSymmetric.sum_eigenvalues_sub_le_sum_top_eigenvalues
    {N : ℕ} {T S : V →ₗ[𝕜] V} (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hN : finrank 𝕜 V = N) (I : Finset (Fin N)) :
    ∑ i ∈ I, ((hT.add hS).eigenvalues hN i - hT.eigenvalues hN i) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < I.card), hS.eigenvalues hN j := by
  rcases Nat.eq_zero_or_pos I.card with hI0 | hIpos
  · simp [Finset.card_eq_zero.mp hI0]
  by_cases hkN : I.card < N
  · set k := I.card
    set c := hS.eigenvalues hN ⟨k, hkN⟩
    set S' := S - (c : 𝕜) • LinearMap.id
    have hS' : S'.IsSymmetric := isSymmetric_sub_algebraMap_id hS c
    let b := hS.eigenvectorBasis hN
    let muPos : Fin N → ℝ := fun j ↦ if (j : ℕ) < k then hS.eigenvalues hN j - c else 0
    let SPos := spectralTruncOp b muPos
    have hSPos : SPos.IsSymmetric := isSymmetric_spectralTruncOp b muPos
    have hre_diag : ∀ (S₀ : V →ₗ[𝕜] V) (μ₀ : Fin N → ℝ),
        (∀ j : Fin N, S₀ (b j) = (μ₀ j : 𝕜) • b j) →
        ∀ x : V, RCLike.re ⟪S₀ x, x⟫_𝕜 = ∑ j : Fin N, μ₀ j * ‖b.repr x j‖ ^ 2 := by
      intro S₀ μ₀ hS₀ x
      have hkey : ⟪S₀ x, x⟫_𝕜 = ((∑ j : Fin N, μ₀ j * ‖b.repr x j‖ ^ 2 : ℝ) : 𝕜) := by
        rw [← b.repr.inner_map_map (S₀ x) x, PiLp.inner_apply]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.inner_apply, b.repr_apply_of_eigenbasis S₀ (μ := fun j ↦ (μ₀ j : 𝕜)) hS₀ x j,
          map_mul, RCLike.conj_ofReal, mul_left_comm, RCLike.mul_conj]
      rw [hkey, RCLike.ofReal_re]
    have hSPos_nonneg : ∀ x : V, 0 ≤ RCLike.re ⟪SPos x, x⟫_𝕜 := by
      intro x
      rw [hre_diag SPos muPos (spectralTruncOp_apply_basis b muPos) x]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _)
      dsimp [muPos]
      split_ifs with hj
      · exact sub_nonneg.mpr (hS.eigenvalues_antitone hN (Fin.le_def.mpr (Nat.le_of_lt hj)))
      · exact le_rfl
    have hSPos_sub_S'_nonneg : ∀ x : V, 0 ≤ RCLike.re ⟪(SPos - S') x, x⟫_𝕜 := by
      intro x
      let d : Fin N → ℝ := fun j ↦ muPos j - (hS.eigenvalues hN j - c)
      have hd_eig : ∀ j : Fin N, (SPos - S') (b j) = (d j : 𝕜) • b j := fun j ↦ by
        simp only [LinearMap.sub_apply, S', LinearMap.smul_apply, LinearMap.id_apply, d]
        rw [spectralTruncOp_apply_basis]
        have hb : S (b j) = (hS.eigenvalues hN j : 𝕜) • b j := hS.apply_eigenvectorBasis hN j
        rw [hb, RCLike.ofReal_sub, RCLike.ofReal_sub, sub_smul, sub_smul]
      rw [hre_diag (SPos - S') d hd_eig x]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _)
      dsimp [d, muPos]
      split_ifs with hj
      · simp
      · have hle : hS.eigenvalues hN j ≤ c :=
          hS.eigenvalues_antitone hN (Fin.le_def.mpr (Nat.not_lt.mp hj))
        linarith
    have hTS'_le_TSPos : ∀ i : Fin N,
        (hT.add hS').eigenvalues hN i ≤ (hT.add hSPos).eigenvalues hN i := by
      refine (hT.add hS').eigenvalue_mono (hT.add hSPos) hN fun x ↦ ?_
      have hdiff : RCLike.re ⟪(T + SPos) x, x⟫_𝕜 - RCLike.re ⟪(T + S') x, x⟫_𝕜 =
          RCLike.re ⟪(SPos - S') x, x⟫_𝕜 := by
        simp only [LinearMap.add_apply, LinearMap.sub_apply, inner_add_left, inner_sub_left,
          map_add, map_sub]
        ring
      linarith [hSPos_sub_S'_nonneg x]
    have hT_le_TSPos : ∀ i : Fin N,
        hT.eigenvalues hN i ≤ (hT.add hSPos).eigenvalues hN i := by
      refine hT.eigenvalue_mono (hT.add hSPos) hN fun x ↦ ?_
      simp only [LinearMap.add_apply, inner_add_left, map_add]
      linarith [hSPos_nonneg x]
    have hsum_shift : ∑ i ∈ I, ((hT.add hS').eigenvalues hN i - hT.eigenvalues hN i) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
          (hS.eigenvalues hN j - c) := by
      calc ∑ i ∈ I, ((hT.add hS').eigenvalues hN i - hT.eigenvalues hN i)
          ≤ ∑ i ∈ I, ((hT.add hSPos).eigenvalues hN i - hT.eigenvalues hN i) :=
            Finset.sum_le_sum fun i _ ↦ sub_le_sub_right (hTS'_le_TSPos i) _
        _ ≤ ∑ i : Fin N, ((hT.add hSPos).eigenvalues hN i - hT.eigenvalues hN i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ ↦
              sub_nonneg.mpr (hT_le_TSPos i)
        _ = RCLike.re ((T + SPos).trace 𝕜 V) - RCLike.re (T.trace 𝕜 V) := by
            rw [Finset.sum_sub_distrib, (hT.add hSPos).re_trace_eq_sum_eigenvalues hN,
              hT.re_trace_eq_sum_eigenvalues hN]
        _ = RCLike.re (SPos.trace 𝕜 V) := by
            rw [map_add, map_add]; ring
        _ = ∑ j : Fin N, muPos j := re_trace_spectralTruncOp b muPos
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
              (hS.eigenvalues hN j - c) := by
            rw [← Finset.sum_filter_of_ne (p := fun j : Fin N ↦ (j : ℕ) < k)]
            · exact Finset.sum_congr rfl fun j hj ↦ by
                simp [muPos, (Finset.mem_filter.mp hj).2]
            · intro j _ hne
              by_contra hlt
              exact hne (by simp [muPos, hlt])
    have hTS'_eq : T + S' = (T + S) - (c : 𝕜) • LinearMap.id := by
      ext x; simp [S', add_sub_assoc]
    have hTS_sub_symm : ((T + S) - (c : 𝕜) • LinearMap.id).IsSymmetric :=
      isSymmetric_sub_algebraMap_id (hT.add hS) c
    have hlhs : ∑ i ∈ I, ((hT.add hS').eigenvalues hN i - hT.eigenvalues hN i) =
        (∑ i ∈ I, ((hT.add hS).eigenvalues hN i - hT.eigenvalues hN i)) - (k : ℝ) * c := by
      have hcongr : ∀ i ∈ I, (hT.add hS').eigenvalues hN i = (hT.add hS).eigenvalues hN i - c := by
        intro i _
        rw [LinearMap.IsSymmetric.eigenvalues_congr hTS'_eq (hT.add hS') hTS_sub_symm hN,
          eigenvalues_sub_ofReal_smul_id (hT.add hS) hN c i]
      calc ∑ i ∈ I, ((hT.add hS').eigenvalues hN i - hT.eigenvalues hN i)
          = ∑ i ∈ I, (((hT.add hS).eigenvalues hN i - hT.eigenvalues hN i) - c) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hcongr i hi]; ring
        _ = (∑ i ∈ I, ((hT.add hS).eigenvalues hN i - hT.eigenvalues hN i)) - (k : ℝ) * c := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_top : (Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k)).card = k := by
      have himg : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k) =
          (Finset.univ : Finset (Fin k)).image (Fin.castLE hkN.le) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨l, rfl⟩
        exact l.2
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hkN.le),
        Finset.card_fin]
    have hrhs : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
        (hS.eigenvalues hN j - c) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), hS.eigenvalues hN j) -
          (k : ℝ) * c := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_top, nsmul_eq_mul]
    linarith
  · have hN_le : N ≤ I.card := Nat.not_lt.mp hkN
    have hI_le : I.card ≤ N := by
      simpa only [Fintype.card_fin] using I.card_le_univ
    have hI_univ : I = Finset.univ :=
      Finset.eq_univ_of_card I (by rw [Fintype.card_fin]; exact le_antisymm hI_le hN_le)
    have htop_univ : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < I.card) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_lt_of_le j.2 hN_le
    rw [htop_univ, hI_univ, Finset.sum_sub_distrib,
      ← (hT.add hS).re_trace_eq_sum_eigenvalues hN,
      ← hT.re_trace_eq_sum_eigenvalues hN,
      ← hS.re_trace_eq_sum_eigenvalues hN, map_add, map_add, add_sub_cancel_left]

/-- **Ky Fan's eigenvalue subadditivity** (prefix case of Lidskii's inequality): the sum of the
`k` largest eigenvalues of `T + S` is at most the sum of the `k` largest eigenvalues of `T` plus
the sum of the `k` largest eigenvalues of `S`. -/
theorem LinearMap.IsSymmetric.sum_top_eigenvalues_add_le
    {N : ℕ} {T S : V →ₗ[𝕜] V} (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hN : finrank 𝕜 V = N) (k : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), (hT.add hS).eigenvalues hN i ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), hT.eigenvalues hN i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), hS.eigenvalues hN j) := by
  set I := Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k)
  have hfilter : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < I.card) = I := by
    by_cases hkN : k ≤ N
    · have himg : I = (Finset.univ : Finset (Fin k)).image (Fin.castLE hkN) := by
        ext j
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨l, hl⟩ ↦ hl ▸ l.2⟩
      have hcard : I.card = k := by
        rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hkN), Finset.card_fin]
      simp [I, hcard]
    · have hNk : N < k := Nat.not_le.mp hkN
      have hI : I = Finset.univ := by
        ext j; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact j.2.trans hNk
      ext j
      simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_univ,
        Fintype.card_fin, j.2]
  have h := hT.sum_eigenvalues_sub_le_sum_top_eigenvalues hS hN I
  rw [hfilter, Finset.sum_sub_distrib] at h
  linarith

end Lidskii

/-! ### 2. Jordan–Wielandt Symmetric Dilation -/

section JordanWielandt

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The **Jordan–Wielandt symmetric dilation** of a linear map `A : E →ₗ[𝕜] F`, acting on
`WithLp 2 (F × E)` by `(y, x) ↦ (A x, LinearMap.adjoint A y)`. -/
noncomputable def LinearMap.jordanWielandtDilation (A : E →ₗ[𝕜] F) :
    WithLp 2 (F × E) →ₗ[𝕜] WithLp 2 (F × E) where
  toFun p := WithLp.toLp 2 (A (WithLp.ofLp p).2, LinearMap.adjoint A (WithLp.ofLp p).1)
  map_add' p q := by congr 1; ext <;> simp
  map_smul' c p := by congr 1; ext <;> simp

/-- Definitional expansion of `LinearMap.jordanWielandtDilation`. -/
theorem LinearMap.jordanWielandtDilation_def (A : E →ₗ[𝕜] F) (p : WithLp 2 (F × E)) :
    A.jordanWielandtDilation p =
      WithLp.toLp 2 (A (WithLp.ofLp p).2, LinearMap.adjoint A (WithLp.ofLp p).1) := by
  simp [LinearMap.jordanWielandtDilation]

/-- Evaluation of `LinearMap.jordanWielandtDilation` on a pair `WithLp.toLp 2 (y, x)`. -/
@[simp, grind =]
theorem LinearMap.jordanWielandtDilation_apply (A : E →ₗ[𝕜] F) (y : F) (x : E) :
    A.jordanWielandtDilation (WithLp.toLp 2 (y, x)) =
      WithLp.toLp 2 (A x, LinearMap.adjoint A y) := by
  simp [LinearMap.jordanWielandtDilation_def]

/-- The Jordan–Wielandt dilation of the zero operator is zero. -/
@[simp]
theorem LinearMap.jordanWielandtDilation_zero :
    (0 : E →ₗ[𝕜] F).jordanWielandtDilation = 0 := by
  ext p
  apply WithLp.ofLp_injective 2
  ext <;> simp [jordanWielandtDilation_def]

/-- The Jordan–Wielandt dilation is additive. -/
@[simp]
theorem LinearMap.jordanWielandtDilation_add (A B : E →ₗ[𝕜] F) :
    (A + B).jordanWielandtDilation = A.jordanWielandtDilation + B.jordanWielandtDilation := by
  ext p
  apply WithLp.ofLp_injective 2
  ext <;> simp [jordanWielandtDilation_def]

/-- The Jordan–Wielandt dilation commutes with subtraction. -/
@[simp]
theorem LinearMap.jordanWielandtDilation_sub (A B : E →ₗ[𝕜] F) :
    (A - B).jordanWielandtDilation = A.jordanWielandtDilation - B.jordanWielandtDilation := by
  ext p
  apply WithLp.ofLp_injective 2
  ext <;> simp [jordanWielandtDilation_def]

/-- The Jordan–Wielandt dilation commutes with negation. -/
@[simp]
theorem LinearMap.jordanWielandtDilation_neg (A : E →ₗ[𝕜] F) :
    (-A).jordanWielandtDilation = -A.jordanWielandtDilation := by
  ext p
  apply WithLp.ofLp_injective 2
  ext <;> simp [jordanWielandtDilation_def]

/-- The Jordan–Wielandt dilation of any linear map is symmetric on `WithLp 2 (F × E)`. -/
theorem LinearMap.isSymmetric_jordanWielandtDilation (A : E →ₗ[𝕜] F) :
    A.jordanWielandtDilation.IsSymmetric := by
  intro p q
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    jordanWielandtDilation_def, jordanWielandtDilation_def,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right, add_comm]

private def jwIndexEquiv {m n : ℕ} (hmn : m ≤ n) :
    (Fin m ⊕ Fin (n - m)) ⊕ Fin m ≃ Fin (m + n) where
  toFun
    | Sum.inl (Sum.inl i) => ⟨i, by omega⟩
    | Sum.inl (Sum.inr r) => ⟨m + r, by omega⟩
    | Sum.inr i => ⟨m + n - 1 - i, by omega⟩
  invFun k :=
    if h1 : (k : ℕ) < m then Sum.inl (Sum.inl ⟨k, h1⟩)
    else if h2 : (k : ℕ) < n then Sum.inl (Sum.inr ⟨k - m, by omega⟩)
    else Sum.inr ⟨m + n - 1 - k, by omega⟩
  left_inv
    | Sum.inl (Sum.inl i) => by simp [i.2]
    | Sum.inl (Sum.inr r) => by
        have h1 : ¬ m + (r : ℕ) < m := by omega
        have h2 : m + (r : ℕ) < n := by omega
        simp [h1, h2]
    | Sum.inr i => by
        have h1 : ¬ m + n - 1 - (i : ℕ) < m := by omega
        have h2 : ¬ m + n - 1 - (i : ℕ) < n := by omega
        simp only [h1, ↓reduceDIte, h2, Sum.inr.injEq]
        ext; dsimp; omega
  right_inv k := by
    by_cases h1 : (k : ℕ) < m
    · simp [h1]
    · by_cases h2 : (k : ℕ) < n
      · simp only [h1, ↓reduceDIte, h2]
        ext; dsimp; omega
      · simp only [h1, ↓reduceDIte, h2]
        ext; dsimp; omega

private noncomputable def jwRawVec {m n : ℕ} (u : Fin m → F) (v : Fin n → E) (hmn : m ≤ n) :
    (Fin m ⊕ Fin (n - m)) ⊕ Fin m → WithLp 2 (F × E)
  | Sum.inl (Sum.inl i) =>
      WithLp.toLp 2 ((((√2)⁻¹ : ℝ) : 𝕜) • u i, (((√2)⁻¹ : ℝ) : 𝕜) • v (Fin.castLE hmn i))
  | Sum.inl (Sum.inr r) =>
      WithLp.toLp 2 (0, v ⟨m + r, by omega⟩)
  | Sum.inr i =>
      WithLp.toLp 2 ((((√2)⁻¹ : ℝ) : 𝕜) • u i, -((((√2)⁻¹ : ℝ) : 𝕜) • v (Fin.castLE hmn i)))

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
private lemma orthonormal_jwRawVec {m n : ℕ} {u : Fin m → F} {v : Fin n → E}
    (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (hmn : m ≤ n) :
    Orthonormal 𝕜 (jwRawVec (𝕜 := 𝕜) u v hmn) := by
  classical
  have hsq : ((√2)⁻¹ : ℝ) * ((√2)⁻¹ : ℝ) = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  refine orthonormal_iff_ite.mpr fun s t ↦ ?_
  have hu' := orthonormal_iff_ite.mp hu
  have hv' := orthonormal_iff_ite.mp hv
  rcases s with (i | r) | i <;> rcases t with (j | r') | j <;>
    simp only [jwRawVec, WithLp.prod_inner_apply, inner_smul_left,
      inner_smul_right, inner_neg_left, inner_neg_right, inner_zero_left, inner_zero_right,
      RCLike.conj_ofReal, hu', hv', Fin.ext_iff, Fin.val_castLE]
  · by_cases hij : (i : ℕ) = j
    · have hij' : i = j := Fin.ext hij
      simp only [hij', ↓reduceIte, mul_one]
      have hreal : ((√2)⁻¹ : ℝ) * ((√2)⁻¹ : ℝ) + ((√2)⁻¹ : ℝ) * ((√2)⁻¹ : ℝ) = (1 : ℝ) := by
        rw [hsq]; norm_num
      exact_mod_cast hreal
    · have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
      simp [hij, hij']
  · have hne : (i : ℕ) ≠ m + (r' : ℕ) := by omega
    simp [hne]
  · by_cases hij : (i : ℕ) = j
    · simp only [hij, ↓reduceIte, mul_one, reduceCtorEq]; ring
    · simp [hij]
  · have hne : m + (r : ℕ) ≠ (j : ℕ) := by omega
    simp [hne]
  · simp [Fin.ext_iff]
  · have hne : m + (r : ℕ) ≠ (j : ℕ) := by omega
    simp [hne]
  · by_cases hij : (i : ℕ) = j
    · simp only [hij, ↓reduceIte, mul_one, reduceCtorEq]; ring
    · simp [hij]
  · have hne : (i : ℕ) ≠ m + (r' : ℕ) := by omega
    simp [hne]
  · by_cases hij : (i : ℕ) = j
    · have hij' : i = j := Fin.ext hij
      simp only [hij', ↓reduceIte, mul_one]
      rw [mul_neg, neg_neg]
      have hreal : ((√2)⁻¹ : ℝ) * ((√2)⁻¹ : ℝ) + ((√2)⁻¹ : ℝ) * ((√2)⁻¹ : ℝ) = (1 : ℝ) := by
        rw [hsq]; norm_num
      exact_mod_cast hreal
    · have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
      simp [hij, hij']

private lemma exists_svd_bases_of_le (A : E →ₗ[𝕜] F) {m n : ℕ}
    (hm : finrank 𝕜 F = m) (hn : finrank 𝕜 E = n) (hmn : m ≤ n) :
    ∃ (u : Fin m → F) (v : Fin n → E),
      Orthonormal 𝕜 u ∧ Orthonormal 𝕜 v ∧
      (∀ i : Fin m, A (v (Fin.castLE hmn i)) = ((A.singularValues i : ℝ) : 𝕜) • u i) ∧
      (∀ j : Fin n, m ≤ (j : ℕ) → A (v j) = 0) ∧
      (∀ i : Fin m, LinearMap.adjoint A (u i) =
        ((A.singularValues i : ℝ) : 𝕜) • v (Fin.castLE hmn i)) := by
  let e : OrthonormalBasis (Fin n) 𝕜 E := (stdOrthonormalBasis 𝕜 E).reindex (finCongr hn)
  let f : OrthonormalBasis (Fin m) 𝕜 F := (stdOrthonormalBasis 𝕜 F).reindex (finCongr hm)
  obtain ⟨U, V, hA⟩ := A.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let v : OrthonormalBasis (Fin n) 𝕜 E := e.map V.symm
  let u : OrthonormalBasis (Fin m) 𝕜 F := f.map U
  have hAv : ∀ j : Fin n, A (v j) =
      if h : (j : ℕ) < m then ((A.singularValues j : ℝ) : 𝕜) • u ⟨j, h⟩ else 0 := by
    intro j
    conv_lhs => rw [hA]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply, v,
      OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [Matrix.toLin_of_ite_val_eq_apply e f (fun l ↦ (A.singularValues l : 𝕜)) j]
    split_ifs with hj
    · simp [u]
    · simp
  refine ⟨u, v, u.orthonormal, v.orthonormal, ?_, ?_, ?_⟩
  · intro i
    simpa [i.2] using hAv (Fin.castLE hmn i)
  · intro j hj
    rw [hAv j]
    exact dite_eq_right_iff.mpr fun hlt ↦ False.elim ((Nat.not_lt.mpr hj) hlt)
  · intro i
    refine ext_inner_right 𝕜 fun x ↦ ?_
    rw [LinearMap.adjoint_inner_left]
    conv_lhs => rw [← v.sum_repr' x]
    rw [map_sum, inner_sum]
    simp_rw [map_smul, inner_smul_right, hAv]
    rw [Finset.sum_eq_single (Fin.castLE hmn i)]
    · simp only [Fin.val_castLE, i.2, ↓reduceDIte, inner_smul_right,
        orthonormal_iff_ite.mp u.orthonormal, ↓reduceIte, mul_one, inner_smul_left,
        RCLike.conj_ofReal]
      ring
    · intro j _ hne
      split_ifs with hj
      · have hne' : i ≠ ⟨j, hj⟩ := fun h ↦ hne (Fin.ext (congrArg Fin.val h).symm)
        rw [inner_smul_right, orthonormal_iff_ite.mp u.orthonormal,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h), mul_zero, mul_zero]
      · simp
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- **Eigenvalue spectrum of the Jordan–Wielandt dilation**: when
`finrank 𝕜 F = m ≤ n = finrank 𝕜 E`, the `m + n` decreasingly ordered eigenvalues of
`A.jordanWielandtDilation` are
`σ₀(A), …, σ_{m-1}(A), 0, …, 0 (n - m times), -σ_{m-1}(A), …, -σ₀(A)`. -/
theorem LinearMap.eigenvalues_jordanWielandtDilation_of_le
    (A : E →ₗ[𝕜] F) {m n : ℕ} (hm : finrank 𝕜 F = m) (hn : finrank 𝕜 E = n)
    (hmn : m ≤ n) (hdim : finrank 𝕜 (WithLp 2 (F × E)) = m + n) (k : Fin (m + n)) :
    A.isSymmetric_jordanWielandtDilation.eigenvalues hdim k =
      if (k : ℕ) < m then A.singularValues k
      else if (k : ℕ) < n then 0
      else -A.singularValues (m + n - 1 - k) := by
  obtain ⟨u, v, hu, hv, hAv_top, hAv_zero, hAu⟩ := exists_svd_bases_of_le A hm hn hmn
  let wVec : Fin (m + n) → WithLp 2 (F × E) :=
    jwRawVec (𝕜 := 𝕜) u v hmn ∘ (jwIndexEquiv hmn).symm
  have hw_orth : Orthonormal 𝕜 wVec :=
    (orthonormal_jwRawVec hu hv hmn).comp _ (jwIndexEquiv hmn).symm.injective
  let b_lin : Basis (Fin (m + n)) 𝕜 (WithLp 2 (F × E)) :=
    basisOfLinearIndependentOfCardEqFinrank' wVec hw_orth.linearIndependent
      (by simp [hdim])
  let w : OrthonormalBasis (Fin (m + n)) 𝕜 (WithLp 2 (F × E)) :=
    b_lin.toOrthonormalBasis (by
      simpa [b_lin, coe_basisOfLinearIndependentOfCardEqFinrank'] using hw_orth)
  have hw_coe : (w : Fin (m + n) → WithLp 2 (F × E)) = wVec := by
    simp [w, b_lin, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank']
  let μ : Fin (m + n) → ℝ := fun j ↦
    if (j : ℕ) < m then A.singularValues j
    else if (j : ℕ) < n then 0
    else -A.singularValues (m + n - 1 - j)
  have hμ_anti : Antitone μ := by
    intro a b hab
    have hab' : (a : ℕ) ≤ (b : ℕ) := hab
    dsimp [μ]
    by_cases ha1 : (a : ℕ) < m
    · by_cases hb1 : (b : ℕ) < m
      · simp only [ha1, ↓reduceIte, hb1]
        exact A.singularValues_antitone hab'
      · by_cases hb2 : (b : ℕ) < n
        · simp only [ha1, ↓reduceIte, hb1, hb2]
          exact A.singularValues_nonneg _
        · simp only [ha1, ↓reduceIte, hb1, hb2]
          linarith [A.singularValues_nonneg a, A.singularValues_nonneg (m + n - 1 - b)]
    · by_cases ha2 : (a : ℕ) < n
      · have hb1 : ¬ (b : ℕ) < m := by omega
        by_cases hb2 : (b : ℕ) < n
        · simp only [ha1, ↓reduceIte, ha2, hb1, hb2, le_rfl]
        · simp only [ha1, ↓reduceIte, ha2, hb1, hb2]
          linarith [A.singularValues_nonneg (m + n - 1 - b)]
      · have hb1 : ¬ (b : ℕ) < m := by omega
        have hb2 : ¬ (b : ℕ) < n := by omega
        simp only [ha1, ↓reduceIte, ha2, hb1, hb2]
        exact neg_le_neg (A.singularValues_antitone (by omega))
  have hw_eig : ∀ j : Fin (m + n), A.jordanWielandtDilation (w j) = (μ j : 𝕜) • w j := by
    intro j
    obtain ⟨s, rfl⟩ := (jwIndexEquiv hmn).surjective j
    have hw_apply : w (jwIndexEquiv hmn s) = jwRawVec (𝕜 := 𝕜) u v hmn s := by
      rw [hw_coe]
      simp [wVec]
    rw [hw_apply]
    rcases s with (i | r) | i
    · have hμ : μ (jwIndexEquiv hmn (Sum.inl (Sum.inl i))) = A.singularValues i := by
        simp [μ, jwIndexEquiv, i.2]
      rw [hμ]
      simp only [jwRawVec, LinearMap.jordanWielandtDilation_apply, map_smul, hAv_top i, hAu i]
      congr 1
      ext <;> simp [smul_smul, mul_comm]
    · have h1 : ¬ m + (r : ℕ) < m := by omega
      have h2 : m + (r : ℕ) < n := by omega
      have hμ : μ (jwIndexEquiv hmn (Sum.inl (Sum.inr r))) = 0 := by
        simp [μ, jwIndexEquiv, h1, h2]
      rw [hμ]
      simp only [jwRawVec, LinearMap.jordanWielandtDilation_apply,
        hAv_zero ⟨m + r, by omega⟩ (by simp), map_zero]
      apply WithLp.ofLp_injective 2
      ext <;> simp
    · have h1 : ¬ m + n - 1 - (i : ℕ) < m := by omega
      have h2 : ¬ m + n - 1 - (i : ℕ) < n := by omega
      have hidx : m + n - 1 - (m + n - 1 - (i : ℕ)) = (i : ℕ) := by omega
      have hμ : μ (jwIndexEquiv hmn (Sum.inr i)) = -A.singularValues i := by
        simp [μ, jwIndexEquiv, h1, h2, hidx]
      rw [hμ]
      simp only [jwRawVec, LinearMap.jordanWielandtDilation_apply, map_neg, map_smul,
        hAv_top i, hAu i]
      congr 1
      ext <;> simp [smul_smul, mul_comm]
  exact congrFun (A.isSymmetric_jordanWielandtDilation.eigenvalues_eq_of_eigenbasis hdim w
    hμ_anti hw_eig) k

end JordanWielandt

/-! ### 3. Mirsky's Singular Value Perturbation Inequality -/

section Mirsky

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private lemma finrank_withLp_prod :
    finrank 𝕜 (WithLp 2 (F × E)) = finrank 𝕜 F + finrank 𝕜 E := by
  rw [(WithLp.linearEquiv 2 𝕜 (F × E)).finrank_eq, Module.finrank_prod]

private lemma nuclear_adjoint (A : E →ₗ[𝕜] F) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 F E (LinearMap.adjoint A) =
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F A := by
  rw [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, LinearMap.singularValues_adjoint]

/-- **Mirsky's singular value perturbation inequality** (`m ≤ n` case): for linear maps
`A, B : E →ₗ[𝕜] F` with `finrank 𝕜 F = m ≤ n = finrank 𝕜 E`, the `ℓ¹` distance between the
singular value sequences of `A` and `B` is at most the nuclear norm of `A - B`. -/
theorem LinearMap.sum_abs_singularValues_sub_le_nuclear
    (A B : E →ₗ[𝕜] F) {m n : ℕ} (hm : finrank 𝕜 F = m) (hn : finrank 𝕜 E = n)
    (hmn : m ≤ n) :
    ∑ i : Fin m, |A.singularValues i - B.singularValues i| ≤
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F (A - B) := by
  classical
  have hdim : finrank 𝕜 (WithLp 2 (F × E)) = m + n := by
    rw [finrank_withLp_prod (𝕜 := 𝕜), hm, hn]
  let fPos : Fin m → Fin (m + n) := fun i ↦ ⟨i, by omega⟩
  let fNeg : Fin m → Fin (m + n) := fun i ↦ ⟨m + n - 1 - i, by omega⟩
  have hfPos_inj : Function.Injective fPos := fun i j h ↦ Fin.ext (Fin.mk.inj h)
  have hfNeg_inj : Function.Injective fNeg := fun i j h ↦ by
    have hv := Fin.mk.inj h
    ext; omega
  let P : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m ↦ B.singularValues i ≤ A.singularValues i)
  let M : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m ↦ A.singularValues i < B.singularValues i)
  let I : Finset (Fin (m + n)) := P.image fPos ∪ M.image fNeg
  have hdisj : Disjoint (P.image fPos) (M.image fNeg) := by
    rw [Finset.disjoint_left]
    intro x hxP hxM
    rcases Finset.mem_image.mp hxP with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxM with ⟨j, _, hj⟩
    have hv := Fin.mk.inj hj
    omega
  have hcard : I.card = m := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hfPos_inj,
      Finset.card_image_of_injective _ hfNeg_inj]
    have hunion : P ∪ M = Finset.univ := by
      ext i
      simp only [P, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt (B.singularValues i) (A.singularValues i)
    have hdisjPM : Disjoint P M := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; linarith
    rw [← Finset.card_union_of_disjoint hdisjPM, hunion, Finset.card_fin]
  have hT := B.isSymmetric_jordanWielandtDilation
  have hS := (A - B).isSymmetric_jordanWielandtDilation
  have hlid := hT.sum_eigenvalues_sub_le_sum_top_eigenvalues hS hdim I
  have hsum_eq : B.jordanWielandtDilation + (A - B).jordanWielandtDilation =
      A.jordanWielandtDilation := by
    rw [← LinearMap.jordanWielandtDilation_add, add_sub_cancel]
  have heig_A (k : Fin (m + n)) :
      (hT.add hS).eigenvalues hdim k =
        if (k : ℕ) < m then A.singularValues k
        else if (k : ℕ) < n then 0
        else -A.singularValues (m + n - 1 - k) := by
    rw [LinearMap.IsSymmetric.eigenvalues_congr hsum_eq (hT.add hS)
      A.isSymmetric_jordanWielandtDilation hdim]
    exact A.eigenvalues_jordanWielandtDilation_of_le hm hn hmn hdim k
  have heig_B (k : Fin (m + n)) :
      hT.eigenvalues hdim k =
        if (k : ℕ) < m then B.singularValues k
        else if (k : ℕ) < n then 0
        else -B.singularValues (m + n - 1 - k) :=
    B.eigenvalues_jordanWielandtDilation_of_le hm hn hmn hdim k
  have heig_AB (k : Fin (m + n)) :
      hS.eigenvalues hdim k =
        if (k : ℕ) < m then (A - B).singularValues k
        else if (k : ℕ) < n then 0
        else -(A - B).singularValues (m + n - 1 - k) :=
    (A - B).eigenvalues_jordanWielandtDilation_of_le hm hn hmn hdim k
  have hlhs : ∑ k ∈ I, ((hT.add hS).eigenvalues hdim k - hT.eigenvalues hdim k) =
      ∑ i : Fin m, |A.singularValues i - B.singularValues i| := by
    rw [Finset.sum_union hdisj, Finset.sum_image hfPos_inj.injOn, Finset.sum_image hfNeg_inj.injOn]
    have hP_sum : ∑ i ∈ P, ((hT.add hS).eigenvalues hdim (fPos i) - hT.eigenvalues hdim (fPos i)) =
        ∑ i ∈ P, |A.singularValues i - B.singularValues i| := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : B.singularValues i ≤ A.singularValues i := (Finset.mem_filter.mp hi).2
      rw [heig_A (fPos i), heig_B (fPos i)]
      simp only [fPos, i.2, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hM_sum : ∑ i ∈ M, ((hT.add hS).eigenvalues hdim (fNeg i) - hT.eigenvalues hdim (fNeg i)) =
        ∑ i ∈ M, |A.singularValues i - B.singularValues i| := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : A.singularValues i < B.singularValues i := (Finset.mem_filter.mp hi).2
      have h1 : ¬ m + n - 1 - (i : ℕ) < m := by omega
      have h2 : ¬ m + n - 1 - (i : ℕ) < n := by omega
      have hidx : m + n - 1 - (m + n - 1 - (i : ℕ)) = (i : ℕ) := by omega
      rw [heig_A (fNeg i), heig_B (fNeg i)]
      simp only [fNeg, h1, h2, ↓reduceIte, hidx, abs_of_neg (sub_neg.mpr hlt)]
      ring
    rw [hP_sum, hM_sum, ← Finset.sum_union]
    · congr 1
      ext i
      simp only [P, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt (B.singularValues i) (A.singularValues i)
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2; linarith
  have hrhs : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + n) ↦ (j : ℕ) < I.card),
      hS.eigenvalues hdim j = ∑ i : Fin m, (A - B).singularValues i := by
    have hfilt : Finset.univ.filter (fun j : Fin (m + n) ↦ (j : ℕ) < I.card) =
        (Finset.univ : Finset (Fin m)).image fPos := by
      rw [hcard]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fPos]
      refine ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, ?_⟩
      rintro ⟨i, rfl⟩
      exact i.2
    rw [hfilt, Finset.sum_image hfPos_inj.injOn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heig_AB (fPos i)]
    simp [fPos, i.2]
  have hle_nuc : ∑ i : Fin m, (A - B).singularValues i ≤
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F (A - B) := by
    rw [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
      ← (A - B).sum_fin_singularValues (fun s ↦ s) rfl]
    have hsum_cast : ∑ i : Fin n, (A - B).singularValues i =
        ∑ i : Fin (finrank 𝕜 E), (A - B).singularValues i :=
      Finset.sum_equiv (finCongr hn.symm) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [← hsum_cast]
    have himg : (Finset.univ : Finset (Fin m)).image (Fin.castLE hmn) ⊆ Finset.univ :=
      Finset.subset_univ _
    calc ∑ i : Fin m, (A - B).singularValues i
        = ∑ j ∈ (Finset.univ : Finset (Fin m)).image (Fin.castLE hmn),
            (A - B).singularValues j := by
          rw [Finset.sum_image (Fin.castLE_injective hmn).injOn]
          rfl
      _ ≤ ∑ j : Fin n, (A - B).singularValues j :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun j _ _ ↦ (A - B).singularValues_nonneg j
  linarith

/-- **Mirsky's singular value perturbation inequality** for arbitrary dimensions `m, n : ℕ`:
the sum over `i < min m n` of `|σᵢ(A) - σᵢ(B)|` is at most the nuclear norm of `A - B`. -/
theorem LinearMap.sum_abs_singularValues_sub_le_nuclear_min
    (A B : E →ₗ[𝕜] F) {m n : ℕ} (hm : finrank 𝕜 F = m) (hn : finrank 𝕜 E = n) :
    ∑ i : Fin (min m n), |A.singularValues i - B.singularValues i| ≤
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 E F (A - B) := by
  by_cases hmn : m ≤ n
  · have hsum : ∑ i : Fin (min m n), |A.singularValues i - B.singularValues i| =
        ∑ i : Fin m, |A.singularValues i - B.singularValues i| :=
      Finset.sum_equiv (finCongr (Nat.min_eq_left hmn)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [hsum]
    exact A.sum_abs_singularValues_sub_le_nuclear B hm hn hmn
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    have hsum : ∑ i : Fin (min m n), |A.singularValues i - B.singularValues i| =
        ∑ i : Fin n, |(LinearMap.adjoint A).singularValues i -
          (LinearMap.adjoint B).singularValues i| :=
      Finset.sum_equiv (finCongr (Nat.min_eq_right hnm)) (fun _ ↦ by simp) (fun _ _ ↦ by
        simp [LinearMap.singularValues_adjoint])
    rw [hsum, ← nuclear_adjoint (A - B), map_sub]
    exact (LinearMap.adjoint A).sum_abs_singularValues_sub_le_nuclear (LinearMap.adjoint B)
      hn hm hnm

/-- **Mirsky's singular value perturbation inequality for real matrices**: for any `m, n : ℕ` and
`A, B : Matrix (Fin m) (Fin n) ℝ`,
`∑ i : Fin (min m n), |σᵢ(A) - σᵢ(B)| ≤ Matrix.nuclearNorm (A - B)`. -/
theorem Matrix.sum_abs_singularValues_sub_le_nuclearNorm
    {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin (min m n),
      |(Matrix.toEuclideanLin A).singularValues i -
        (Matrix.toEuclideanLin B).singularValues i| ≤
      Matrix.nuclearNorm (A - B) := by
  have hm : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have h := (Matrix.toEuclideanLin A).sum_abs_singularValues_sub_le_nuclear_min
    (Matrix.toEuclideanLin B) hm hn
  rwa [← map_sub, ← Matrix.nuclearNorm_def] at h

/-- **Mirsky's additive perturbation bound for real matrices**:
`∑ i : Fin (min m n), |σᵢ(X) - σᵢ(-H)| ≤ Matrix.nuclearNorm (X + H)`. -/
theorem Matrix.sum_abs_singularValues_sub_le_nuclearNorm_add
    {m n : ℕ} (X H : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin (min m n),
      |(Matrix.toEuclideanLin X).singularValues i -
        (Matrix.toEuclideanLin (-H)).singularValues i| ≤
      Matrix.nuclearNorm (X + H) := by
  simpa only [sub_neg_eq_add] using Matrix.sum_abs_singularValues_sub_le_nuclearNorm X (-H)

end Mirsky

/-! ### 4. Two-by-Two Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma singularValues_diagonal_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    (Matrix.toEuclideanLin (Matrix.diagonal ![a, b])).singularValues 0 = a ∧
      (Matrix.toEuclideanLin (Matrix.diagonal ![a, b])).singularValues 1 = b := by
  have hanti : Antitone fun k : Fin 2 ↦ ‖(![a, b] : Fin 2 → ℝ) (Equiv.refl (Fin 2) k)‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Real.norm_eq_abs, abs_of_nonneg]
  have h0 := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
    ![a, b] (Equiv.refl (Fin 2)) hanti 0
  have h1 := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
    ![a, b] (Equiv.refl (Fin 2)) hanti 1
  rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at h0 h1
  simp only [Equiv.refl_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] at h0 h1
  exact ⟨h0, h1⟩

/-- **Exact equality witness for Mirsky's inequality** on `2 × 2` real diagonal matrices:
for `A = diag(3, 2)` and `B = diag(1, 1)`, the singular-value difference sum equals
`Matrix.nuclearNorm (A - B) = 3`. -/
theorem Matrix.mirsky_diagonal_fin_two_equality_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    ∑ i : Fin (min 2 2),
      |(Matrix.toEuclideanLin A).singularValues i -
        (Matrix.toEuclideanLin B).singularValues i| = Matrix.nuclearNorm (A - B) ∧
      Matrix.nuclearNorm (A - B) = 3 := by
  intro A B
  have hA := singularValues_diagonal_fin_two 3 2 (by norm_num) (by norm_num) (by norm_num)
  have hB := singularValues_diagonal_fin_two 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hdiff : A - B = Matrix.diagonal ![2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
  have hnn : Matrix.nuclearNorm (A - B) = 3 := by
    rw [hdiff, Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hsum :
      ∑ i : Fin (min 2 2),
        |(Matrix.toEuclideanLin A).singularValues i -
          (Matrix.toEuclideanLin B).singularValues i| = 3 := by
    change ∑ i : Fin 2, |(Matrix.toEuclideanLin A).singularValues i -
      (Matrix.toEuclideanLin B).singularValues i| = 3
    rw [Fin.sum_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
    rw [hA.1, hA.2, hB.1, hB.2]
    norm_num
  exact ⟨hsum.trans hnn.symm, hnn⟩

/-- **Strict inequality witness for Mirsky's inequality** on non-commuting `2 × 2` real matrices:
`A = diag(1, 0)` and `B = [[0, 1], [0, 0]]` have identical singular values `(1, 0)` (so the LHS
vanishes), while `Matrix.nuclearNorm (A - B) = √2 > 0`. -/
theorem Matrix.mirsky_noncommuting_fin_two_strict_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    ∑ i : Fin (min 2 2),
      |(Matrix.toEuclideanLin A).singularValues i -
        (Matrix.toEuclideanLin B).singularValues i| < Matrix.nuclearNorm (A - B) ∧
      Matrix.nuclearNorm (A - B) = √2 := by
  intro A B
  have hA := singularValues_diagonal_fin_two 1 0 (by norm_num) (by norm_num) (by norm_num)
  have hB_rank : B.rank ≤ 1 := by
    have heq : B = Matrix.vecMulVec ![1, 0] ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.vecMulVec_apply]
    rw [heq]
    exact Matrix.rank_vecMulVec_le _ _
  have hB_nn : Matrix.nuclearNorm B = 1 := by
    have heq : B = Matrix.vecMulVec ![1, 0] ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.vecMulVec_apply]
    rw [heq, Matrix.nuclearNorm_vecMulVec, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_two]
  have hB1 : (Matrix.toEuclideanLin B).singularValues 1 = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hB_rank
  have hB0 : (Matrix.toEuclideanLin B).singularValues 0 = 1 := by
    have hsum := Matrix.nuclearNorm_eq_sum_singularValues B
    rw [hB_nn, Fintype.card_fin, Fin.sum_univ_two] at hsum
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, hB1, add_zero] at hsum
    exact hsum.symm
  have hdiff : A - B = Matrix.vecMulVec ![1, 0] ![1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.vecMulVec_apply]
  have hnn : Matrix.nuclearNorm (A - B) = √2 := by
    rw [hdiff, Matrix.nuclearNorm_vecMulVec, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_two]
    norm_num
  have hsum :
      ∑ i : Fin (min 2 2),
        |(Matrix.toEuclideanLin A).singularValues i -
          (Matrix.toEuclideanLin B).singularValues i| = 0 := by
    change ∑ i : Fin 2, |(Matrix.toEuclideanLin A).singularValues i -
      (Matrix.toEuclideanLin B).singularValues i| = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ]
    rw [hA.1, hA.2, hB0, hB1]
    norm_num
  exact ⟨hsum ▸ hnn ▸ Real.sqrt_pos.mpr (by norm_num), hnn⟩

end Witnesses
