module

public import PaperLib.Combinatorics.Rigidity.FrameworkStiffness.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FinCases

/-!
# Complete-Framework Stiffness Spectra and Multiplicity Bounds

Spectral characterization of complete bar-and-joint frameworks $(K_n, p)$ in $\mathbb{R}^d$:
characteristic-polynomial root multiplicity versus eigenspace dimension for real symmetric
matrices, the Jordán–Tanigawa largest-eigenvalue theorem, positive definiteness of the centered
unit-sphere frame operator, the Lew–Nevo–Peled–Raz multiplicity lower bound for $n/2$, and
explicit unit-sphere configurations illustrating the hypotheses.

## Main definitions

- `PaperLib.EuclideanGeometry.frameMatrix`: configuration frame operator
  $M(p) = n I_d - \sum_{i=0}^{n-1} p(i) p(i)^T$.
- `PaperLib.EuclideanGeometry.regularTriangleConfig`: regular unit triangle on `Fin 3` in
  $\mathbb{R}^2$.
- `PaperLib.EuclideanGeometry.antipodalPairConfig`: antipodal unit-vector pair on `Fin 2` in
  $\mathbb{R}^2$.

## Main results

- `PaperLib.Matrix.IsSymm.count_roots_charpoly_eq_finrank_eigenspace`,
  `PaperLib.Matrix.IsSymm.exists_eigenvector_of_pos_count_roots`: equality between characteristic
  polynomial root multiplicity and eigenspace dimension for real symmetric matrices.
- `PaperLib.EuclideanGeometry.stiffnessMatrix_top_mulVec_sub_mean`,
  `PaperLib.EuclideanGeometry.stiffnessMatrix_top_mulVec_of_sum_eq_zero`,
  `PaperLib.EuclideanGeometry.dotProduct_stiffnessMatrix_top_mulVec_le`,
  `PaperLib.EuclideanGeometry.eigenvalue_le_card_of_stiffnessMatrix_top`,
  `PaperLib.EuclideanGeometry.eigenvalues₀_zero_stiffnessMatrix_top`: Jordán–Tanigawa
  largest-eigenvalue theorem for complete-graph stiffness matrices $L(K_n, p)$.
- `PaperLib.EuclideanGeometry.isSymm_frameMatrix`,
  `PaperLib.EuclideanGeometry.isHermitian_frameMatrix`,
  `PaperLib.EuclideanGeometry.dotProduct_frameMatrix_mulVec`,
  `PaperLib.EuclideanGeometry.posDef_frameMatrix`: positive definiteness of $M(p)$ for unit-sphere
  configurations with at least three distinct points.
- `PaperLib.EuclideanGeometry.three_le_of_three_le_ncard_range`,
  `PaperLib.EuclideanGeometry.two_le_dim_of_unit_sphere_three_le_ncard`,
  `PaperLib.EuclideanGeometry.finrank_eigenspace_half_card_stiffnessMatrix_top`,
  `PaperLib.EuclideanGeometry.count_roots_half_card_stiffnessMatrix_top`,
  `PaperLib.EuclideanGeometry.exists_eigenvector_half_card_stiffnessMatrix_top`:
  Lew–Nevo–Peled–Raz multiplicity lower bound of $n - 1$ for the eigenvalue $n/2$.
- `PaperLib.EuclideanGeometry.two_le_count_roots_stiffnessMatrix_top_regularTriangleConfig`,
  `PaperLib.EuclideanGeometry.count_roots_one_stiffnessMatrix_top_antipodalPairConfig`: explicit
  regular-triangle and antipodal-pair spectral examples.

## References

- T. Jordán and S. Tanigawa, *Rigidity of Random Subgraphs and Eigenvalues of Stiffness Matrices*,
  SIAM J. Discrete Math. **36** (2022), 2367–2392, `doi:10.1137/20m1349849`.
- A. Lew, E. Nevo, Y. Peled, and O. E. Raz, *Sharp threshold for rigidity of random graphs*,
  Bull. Lond. Math. Soc. **55** (2023), 490–501, `doi:10.1112/blms.12740`.
- L. Asimow and B. Roth, *The Rigidity of Graphs*, Trans. Amer. Math. Soc. **245** (1978),
  279–289, `doi:10.1090/s0002-9947-1978-0511410-9`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
- J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics, vol. 212,
  Springer, New York, 2002, `doi:10.1007/978-1-4613-0039-7`.
-/

public section

open scoped InnerProductSpace Matrix

/-! ### 1. Symmetric Characteristic Polynomial Multiplicity -/

namespace PaperLib.Matrix.IsSymm

/-- For a real symmetric matrix $A$, the multiplicity of $\mu \in \mathbb{R}$ as a root of
`A.charpoly` equals the dimension of the $\mu$-eigenspace of `Matrix.toEuclideanLin A`. -/
theorem count_roots_charpoly_eq_finrank_eigenspace {α : Type*} [Fintype α] [DecidableEq α]
    {A : _root_.Matrix α α ℝ} (hA : A.IsSymm) (μ : ℝ) :
    Multiset.count μ A.charpoly.roots =
      Module.finrank ℝ (Module.End.eigenspace (_root_.Matrix.toEuclideanLin A) μ) := by
  have hHerm : A.IsHermitian := _root_.Matrix.isHermitian_iff_isSymm.mpr hA
  have hT : (_root_.Matrix.toEuclideanLin A).IsSymmetric :=
    _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  rw [_root_.Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ hHerm, Multiset.count_map]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  have hcard_eq : (Finset.univ.val.filter fun x ↦ μ = hHerm.eigenvalues₀ x).card =
      Finset.card {i : Fin (Fintype.card α) |
        hT.eigenvalues finrank_euclideanSpace i = μ} := by
    rw [← Finset.filter_val]
    change (Finset.univ.filter fun x ↦ μ = hHerm.eigenvalues₀ x).card = _
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
    rfl
  exact hcard_eq.trans (hT.card_filter_eigenvalues_eq finrank_euclideanSpace μ)

/-- If $\mu \in \mathbb{R}$ appears with positive multiplicity as a root of the characteristic
polynomial of a real symmetric matrix $A$, then $A$ admits a nonzero $\mu$-eigenvector. -/
theorem exists_eigenvector_of_pos_count_roots {α : Type*} [Fintype α] [DecidableEq α]
    {A : _root_.Matrix α α ℝ} (hA : A.IsSymm) {μ : ℝ}
    (hpos : 0 < Multiset.count μ A.charpoly.roots) :
    ∃ w : α → ℝ, w ≠ 0 ∧ A *ᵥ w = μ • w := by
  rw [count_roots_charpoly_eq_finrank_eigenspace hA μ] at hpos
  obtain ⟨u, hu_ne⟩ :=
    (nontrivial_iff_exists_ne
      (0 : Module.End.eigenspace (_root_.Matrix.toEuclideanLin A) μ)).mp
      (Module.finrank_pos_iff.mp hpos)
  have hu_mem :
      (u : EuclideanSpace ℝ α) ∈ Module.End.eigenspace (_root_.Matrix.toEuclideanLin A) μ := u.2
  rw [Module.End.mem_eigenspace_iff] at hu_mem
  refine ⟨u.1.ofLp, fun hw ↦ hu_ne (Subtype.ext (by ext i; exact congrFun hw i)), ?_⟩
  ext i
  simpa [_root_.Matrix.toLpLin_apply] using congrFun (congrArg WithLp.ofLp hu_mem) i

end PaperLib.Matrix.IsSymm

namespace PaperLib.EuclideanGeometry

/-! ### 2. Jordán–Tanigawa Largest-Eigenvalue Theorem -/

section JordanTanigawa

private lemma dotProduct_self_pos_of_ne_zero {α : Type*} [Fintype α] {w : α → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma euclideanSpace_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- For any configuration $p \colon \mathrm{Fin}\,n \to \mathbb{R}^d$, the mean-centered
configuration $i \mapsto p(i) - \bar{p}$ is an eigenvector of $L(K_n, p)$ with eigenvalue $n$. -/
theorem stiffnessMatrix_top_mulVec_sub_mean {n d : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    let pBar : EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹) • ∑ j : Fin n, p j
    stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p *ᵥ blockFlatten (fun i ↦ p i - pBar) =
      (n : ℝ) • blockFlatten (fun i ↦ p i - pBar) := by
  intro pBar
  rcases eq_or_ne n 0 with rfl | hn
  · ext ⟨i, _⟩
    exact Fin.elim0 i
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    ext ⟨i, k⟩
    rw [stiffnessMatrix_top_mulVec_apply, blockUnflatten_blockFlatten]
    have hterm : ∀ j : Fin n,
        ⟪(p i - pBar) - (p j - pBar), normalizedEdgeDir p i j⟫_ℝ *
            normalizedEdgeDir p i j k =
          p i k - p j k := fun j ↦ by
      rw [sub_sub_sub_cancel_right]
      have hproj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)
        (inner_sub_normalizedEdgeDir_smul p i j)
      simpa [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using hproj
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [pBar, Pi.smul_apply, blockFlatten_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, euclideanSpace_sum_apply]
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]

/-- When a configuration $p \colon \mathrm{Fin}\,n \to \mathbb{R}^d$ has zero sum
$\sum_i p(i) = 0$, its flattened vector is an eigenvector of $L(K_n, p)$ with eigenvalue $n$. -/
theorem stiffnessMatrix_top_mulVec_of_sum_eq_zero {n d : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hsum : ∑ i : Fin n, p i = 0) :
    stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p *ᵥ blockFlatten p =
      (n : ℝ) • blockFlatten p := by
  have hpBar : (((n : ℝ)⁻¹) • ∑ j : Fin n, p j) = 0 := by simp [hsum]
  simpa [hpBar] using stiffnessMatrix_top_mulVec_sub_mean p

/-- Upper bound $x^T L(K_n, p) x \le n \|x\|^2$ for the complete-graph stiffness quadratic form. -/
theorem dotProduct_stiffnessMatrix_top_mulVec_le {n d : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n × Fin d → ℝ) :
    x ⬝ᵥ (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p *ᵥ x) ≤ (n : ℝ) * (x ⬝ᵥ x) := by
  let u : Fin n → EuclideanSpace ℝ (Fin d) := blockUnflatten x
  have hx_norm : x ⬝ᵥ x = ∑ i : Fin n, ‖u i‖ ^ 2 := by
    conv_lhs => rw [← blockFlatten_blockUnflatten x]
    rw [dotProduct_blockFlatten]
    refine Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (u i)
  rw [dotProduct_stiffnessMatrix_top_mulVec_lt, hx_norm]
  have hterm : ∀ i j : Fin n,
      ⟪u i - u j, normalizedEdgeDir p i j⟫_ℝ ^ 2 ≤ ‖u i - u j‖ ^ 2 := fun i j ↦ by
    have hcs : |⟪u i - u j, normalizedEdgeDir p i j⟫_ℝ| ≤ ‖u i - u j‖ := by
      calc |⟪u i - u j, normalizedEdgeDir p i j⟫_ℝ|
          ≤ ‖u i - u j‖ * ‖normalizedEdgeDir p i j‖ :=
            abs_real_inner_le_norm (u i - u j) (normalizedEdgeDir p i j)
        _ ≤ ‖u i - u j‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_normalizedEdgeDir_le p i j) (norm_nonneg _)
        _ = ‖u i - u j‖ := mul_one _
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ⟪u i - u j, normalizedEdgeDir p i j⟫_ℝ]) hcs
  calc ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ⟪u i - u j, normalizedEdgeDir p i j⟫_ℝ ^ 2
      ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ‖u i - u j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2 - ‖∑ i : Fin n, u i‖ ^ 2 :=
        inner_sum_Ioi_norm_sub_sq u
    _ ≤ (n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2 := sub_le_self _ (sq_nonneg _)

/-- Every real eigenvalue $\mu$ of $L(K_n, p)$ satisfies $\mu \le n$. -/
theorem eigenvalue_le_card_of_stiffnessMatrix_top {n d : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin d)) {μ : ℝ} {w : Fin n × Fin d → ℝ}
    (hw : w ≠ 0) (heig : stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p *ᵥ w = μ • w) :
    μ ≤ n := by
  have hq := dotProduct_stiffnessMatrix_top_mulVec_le p w
  rw [heig, dotProduct_smul, smul_eq_mul] at hq
  exact le_of_mul_le_mul_right hq (dotProduct_self_pos_of_ne_zero hw)

/-- For any non-constant configuration $p \colon \mathrm{Fin}\,n \to \mathbb{R}^d$, the largest
sorted eigenvalue of $L(K_n, p)$ equals $n$. -/
theorem eigenvalues₀_zero_stiffnessMatrix_top {n d : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hnc : ∃ i j : Fin n, p i ≠ p j)
    (hpos : 0 < Fintype.card (Fin n × Fin d)) :
    (isHermitian_stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p).eigenvalues₀ ⟨0, hpos⟩ = n := by
  let A := stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p
  have hHerm : A.IsHermitian := isHermitian_stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p
  have hT : (_root_.Matrix.toEuclideanLin A).IsSymmetric :=
    _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  let pBar : EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹) • ∑ j : Fin n, p j
  let v : Fin n × Fin d → ℝ := blockFlatten (fun i ↦ p i - pBar)
  have hv_ne : v ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hnc
    intro hv0
    have hsub : ∀ m : Fin n, p m - pBar = 0 := fun m ↦ by
      have hm := congrArg (fun x ↦ blockUnflatten x m) hv0
      simpa [v, blockUnflatten_blockFlatten, blockUnflatten_zero] using hm
    exact hij ((sub_eq_zero.mp (hsub i)).trans (sub_eq_zero.mp (hsub j)).symm)
  have hv_eig : A *ᵥ v = (n : ℝ) • v := stiffnessMatrix_top_mulVec_sub_mean p
  let v₀ : EuclideanSpace ℝ (Fin n × Fin d) := WithLp.toLp 2 v
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  have hv₀_mem : v₀ ∈ Module.End.eigenspace (_root_.Matrix.toEuclideanLin A) (n : ℝ) := by
    rw [Module.End.mem_eigenspace_iff]
    ext ik
    simpa [v₀, _root_.Matrix.toLpLin_apply] using congrFun hv_eig ik
  obtain ⟨i₀, hi₀⟩ := hT.exists_eigenvalues_eq finrank_euclideanSpace
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv₀_mem, hv₀_ne⟩)
  have hle_n : (n : ℝ) ≤ hHerm.eigenvalues₀ ⟨0, hpos⟩ := by
    change (n : ℝ) ≤ hT.eigenvalues finrank_euclideanSpace ⟨0, hpos⟩
    rw [← hi₀]
    exact hT.eigenvalues_antitone finrank_euclideanSpace (Fin.mk_le_mk.mpr (Nat.zero_le _))
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n × Fin d)))
  let w : Fin n × Fin d → ℝ :=
    ⇑(_root_.Matrix.IsHermitian.eigenvectorBasis hHerm (e ⟨0, hpos⟩))
  have hw_ne : w ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2
    ((_root_.Matrix.IsHermitian.eigenvectorBasis hHerm).orthonormal.ne_zero (e ⟨0, hpos⟩))
  have hw_eig : A *ᵥ w = hHerm.eigenvalues₀ ⟨0, hpos⟩ • w := by
    simpa [_root_.Matrix.IsHermitian.eigenvalues, e, w] using
      _root_.Matrix.IsHermitian.mulVec_eigenvectorBasis hHerm (e ⟨0, hpos⟩)
  exact le_antisymm (eigenvalue_le_card_of_stiffnessMatrix_top p hw_ne hw_eig) hle_n

end JordanTanigawa

/-! ### 3. Frame Operator Positive Definiteness -/

section FrameOperator

/-- The $d \times d$ frame operator $M(p) = n I_d - \sum_{i=1}^n p(i) p(i)^T$ of a configuration
$p \colon \mathrm{Fin}\,n \to \mathbb{R}^d$. -/
noncomputable def frameMatrix {n d : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    _root_.Matrix (Fin d) (Fin d) ℝ :=
  _root_.Matrix.of fun r s ↦ (if r = s then (n : ℝ) else 0) - ∑ i : Fin n, p i r * p i s

/-- Entrywise evaluation of `PaperLib.EuclideanGeometry.frameMatrix`. -/
theorem frameMatrix_apply {n d : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d)) (r s : Fin d) :
    frameMatrix p r s = (if r = s then (n : ℝ) else 0) - ∑ i : Fin n, p i r * p i s := by
  rfl

/-- The frame matrix $M(p)$ is real symmetric. -/
theorem isSymm_frameMatrix {n d : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    (frameMatrix p).IsSymm := by
  ext r s
  simp only [_root_.Matrix.transpose_apply, frameMatrix_apply, eq_comm (a := r) (b := s),
    mul_comm (p _ r) (p _ s)]

/-- The frame matrix $M(p)$ is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_frameMatrix {n d : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    (frameMatrix p).IsHermitian :=
  _root_.Matrix.isHermitian_iff_isSymm.mpr (isSymm_frameMatrix p)

/-- Quadratic form of the frame matrix $M(p)$:
$w^T M(p) w = \sum_{i=1}^n \bigl(\|w\|^2 - \langle w, p(i) \rangle^2\bigr)$. -/
theorem dotProduct_frameMatrix_mulVec {n d : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin d → ℝ) :
    w ⬝ᵥ (frameMatrix p *ᵥ w) =
      ∑ i : Fin n, (‖WithLp.toLp 2 w‖ ^ 2 - ⟪WithLp.toLp 2 w, p i⟫_ℝ ^ 2) := by
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  have hx_norm : ‖x‖ ^ 2 = ∑ r : Fin d, w r * w r := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [x, sq]
  have hx_inner : ∀ i : Fin n, ⟪x, p i⟫_ℝ = ∑ r : Fin d, w r * p i r := fun i ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [x, mul_comm]
  rw [dotProduct]
  simp_rw [_root_.Matrix.mulVec, dotProduct, frameMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    mul_sub, Finset.sum_sub_distrib]
  have hdiag : (∑ r : Fin d, w r * ∑ s : Fin d, (if r = s then (n : ℝ) else 0) * w s) =
      ∑ _i : Fin n, ‖x‖ ^ 2 := by
    have hinner : ∀ r : Fin d,
        (∑ s : Fin d, (if r = s then (n : ℝ) else 0) * w s) = (n : ℝ) * w r := fun r ↦ by
      have hite : ∀ s : Fin d,
          (if r = s then (n : ℝ) else 0) * w s = if s = r then (n : ℝ) * w r else 0 := fun s ↦ by
        split_ifs with h1 h2 h2
        · subst h1; rfl
        · exact (h2 h1.symm).elim
        · exact (h1 h2.symm).elim
        · ring
      simp_rw [hite, Finset.sum_ite_eq' Finset.univ r, Finset.mem_univ, ite_true]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hx_norm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hgram : (∑ r : Fin d, w r * ∑ s : Fin d, (∑ i : Fin n, p i r * p i s) * w s) =
      ∑ i : Fin n, ⟪x, p i⟫_ℝ ^ 2 := by
    calc (∑ r : Fin d, w r * ∑ s : Fin d, (∑ i : Fin n, p i r * p i s) * w s)
        = ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin n, (w r * p i r) * (w s * p i s) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, ∑ r : Fin d, ∑ s : Fin d, (w r * p i r) * (w s * p i s) := by
          have hswap :
              (∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin n, (w r * p i r) * (w s * p i s)) =
                ∑ r : Fin d, ∑ i : Fin n, ∑ s : Fin d, (w r * p i r) * (w s * p i s) :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
          rw [hswap, Finset.sum_comm]
      _ = ∑ i : Fin n, ⟪x, p i⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hx_inner i, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
  rw [hdiag, hgram, ← Finset.sum_sub_distrib]

/-- If $p \colon \mathrm{Fin}\,n \to \mathbb{R}^d$ lies on the unit sphere ($\|p(i)\| = 1$ for
all $i$) and its image contains at least $3$ distinct points, then `frameMatrix p` is positive
definite. -/
theorem posDef_frameMatrix {n d : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hnorm : ∀ i : Fin n, ‖p i‖ = 1) (hcard : 3 ≤ (Set.range p).ncard) :
    (frameMatrix p).PosDef := by
  refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_frameMatrix p) fun w hw ↦ ?_
  rw [star_trivial, dotProduct_frameMatrix_mulVec]
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  have hx_ne : x ≠ 0 := fun h ↦ hw (congrArg WithLp.ofLp h)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hterm_nonneg : ∀ i : Fin n, 0 ≤ ‖x‖ ^ 2 - ⟪x, p i⟫_ℝ ^ 2 := fun i ↦ by
    have hcs : |⟪x, p i⟫_ℝ| ≤ ‖x‖ := by
      simpa [hnorm i] using abs_real_inner_le_norm x (p i)
    have hsq : ⟪x, p i⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ⟪x, p i⟫_ℝ]) hcs
    linarith
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (‖x‖ ^ 2 - ⟪x, p i⟫_ℝ ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  refine lt_of_le_of_ne hsum_nonneg fun hzero ↦ ?_
  have hterm_zero : ∀ i : Fin n, ‖x‖ ^ 2 - ⟪x, p i⟫_ℝ ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nonneg j).mp hzero.symm i
      (Finset.mem_univ i)
  let u : EuclideanSpace ℝ (Fin d) := (‖x‖⁻¹) • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
  have hrange_sub : Set.range p ⊆ ({u, -u} : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨i, rfl⟩
    have hinner_sq : ⟪u, p i⟫_ℝ ^ 2 = 1 := by
      rw [real_inner_smul_left, mul_pow, inv_pow, ← sub_eq_zero.mp (hterm_zero i),
        inv_mul_cancel₀ (pow_ne_zero 2 hx_pos.ne')]
    rcases sq_eq_one_iff.mp hinner_sq with h1 | hm1
    · left
      have hdist : ‖p i - u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hnorm i, hu_norm, real_inner_comm, h1]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist))
    · right
      have hdist : ‖p i - -u‖ ^ 2 = 0 := by
        rw [sub_neg_eq_add, norm_add_sq_real, hnorm i, hu_norm, real_inner_comm, hm1]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist))
  have hncard_pair : ({u, -u} : Set (EuclideanSpace ℝ (Fin d))).ncard ≤ 2 := by
    refine (Set.ncard_insert_le u {-u}).trans ?_
    rw [Set.ncard_singleton]
  have hle2 : (Set.range p).ncard ≤ 2 :=
    (Set.ncard_le_ncard hrange_sub ((Set.finite_singleton (-u)).insert u)).trans hncard_pair
  omega

end FrameOperator

/-! ### 4. Lew–Nevo–Peled–Raz Multiplicity Lower Bound -/

section LNPEBound

/-- Any configuration $p \colon \mathrm{Fin}\,n \to \mathbb{R}^d$ whose range has cardinality at
least $3$ satisfies $3 \le n$. -/
theorem three_le_of_three_le_ncard_range {n d : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (hcard : 3 ≤ (Set.range p).ncard) :
    3 ≤ n := by
  classical
  have hrange_eq : Set.range p = ↑(Finset.univ.image p) := by
    ext x
    simp
  have hle : (Set.range p).ncard ≤ n := by
    rw [hrange_eq, Set.ncard_coe_finset]
    exact (Finset.card_image_le).trans_eq (Finset.card_fin n)
  omega

/-- Any unit-sphere configuration $p \colon \mathrm{Fin}\,n \to \mathbb{R}^d$ whose range has
cardinality at least $3$ satisfies $2 \le d$. -/
theorem two_le_dim_of_unit_sphere_three_le_ncard {n d : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hnorm : ∀ i : Fin n, ‖p i‖ = 1)
    (hcard : 3 ≤ (Set.range p).ncard) :
    2 ≤ d := by
  by_contra hd
  by_cases hd0 : d = 0
  · subst hd0
    have hsub : Set.range p ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 0))) := by
      rintro _ ⟨i, rfl⟩
      rw [Set.mem_singleton_iff]
      ext k
      exact Fin.elim0 k
    have hle1 : (Set.range p).ncard ≤ 1 := by
      refine (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans ?_
      rw [Set.ncard_singleton]
    omega
  · have hd1 : d = 1 := by omega
    subst hd1
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    have hsub : Set.range p ⊆ ({e₀, -e₀} : Set (EuclideanSpace ℝ (Fin 1))) := by
      rintro _ ⟨i, rfl⟩
      have hsq : p i 0 ^ 2 = 1 := by
        have hn1 : ‖p i‖ ^ 2 = 1 := by rw [hnorm i, one_pow]
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one] at hn1
        simpa [sq] using hn1
      rcases sq_eq_one_iff.mp hsq with hpos1 | hm1
      · left
        ext k
        fin_cases k
        simpa [e₀] using hpos1
      · right
        ext k
        fin_cases k
        simpa [e₀] using hm1
    have hncard_pair : ({e₀, -e₀} : Set (EuclideanSpace ℝ (Fin 1))).ncard ≤ 2 := by
      refine (Set.ncard_insert_le e₀ {-e₀}).trans ?_
      rw [Set.ncard_singleton]
    have hle2 : (Set.range p).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub ((Set.finite_singleton (-e₀)).insert e₀)).trans hncard_pair
    omega

private lemma inner_smul_sub_smul_normalizedEdgeDir_smul {n d : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hnorm : ∀ i : Fin n, ‖p i‖ = 1)
    (c₁ c₂ : ℝ) (i j : Fin n) :
    ⟪c₁ • p i - c₂ • p j, normalizedEdgeDir p i j⟫_ℝ • normalizedEdgeDir p i j =
      ((c₁ + c₂) / 2) • (p i - p j) := by
  by_cases hij : p i = p j
  · simp [normalizedEdgeDir_of_eq hij, hij]
  · rw [normalizedEdgeDir_of_ne hij, real_inner_smul_right, smul_smul]
    set r : ℝ := ‖p i - p j‖
    have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij)
    have hr_sq : r ^ 2 = 2 * (1 - ⟪p i, p j⟫_ℝ) := by
      dsimp only [r]
      rw [norm_sub_sq_real, hnorm i, hnorm j]
      ring
    have hcomm : ⟪p j, p i⟫_ℝ = ⟪p i, p j⟫_ℝ := real_inner_comm _ _
    have hinner : ⟪c₁ • p i - c₂ • p j, p i - p j⟫_ℝ = ((c₁ + c₂) / 2) * r ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm i, hnorm j, hcomm, hr_sq]
      ring
    rw [hinner]
    congr 1
    field_simp

private noncomputable def sumLinear (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ i : Fin n, a i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c a := by simp [Finset.mul_sum]

private noncomputable def zeroSumSubspace (n : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (sumLinear n)

private lemma finrank_zeroSumSubspace {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (zeroSumSubspace n) = n - 1 := by
  have hsurj : Function.Surjective (sumLinear n) := fun r ↦ by
    classical
    refine ⟨fun i ↦ if i = ⟨0, hn⟩ then r else 0, ?_⟩
    simp [sumLinear]
  have htop : LinearMap.range (sumLinear n) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (sumLinear n)
  rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  change 1 + Module.finrank ℝ (zeroSumSubspace n) = n at hrk
  omega

private noncomputable def lnpeLift {n d : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin d) where
  toFun a :=
    WithLp.toLp 2 (blockFlatten fun i ↦ a i • p i - ((n : ℝ)⁻¹) • ∑ j : Fin n, a j • p j)
  map_add' a b := by
    ext ⟨i, k⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add,
      blockFlatten_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanSpace_sum_apply]
    ring
  map_smul' c a := by
    ext ⟨i, k⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_comm ((n : ℝ)⁻¹) c,
      ← smul_sub, blockFlatten_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      euclideanSpace_sum_apply, RingHom.id_apply]

private lemma lnpeLift_mem_eigenspace {n d : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin d)}
    (hn : 0 < n) (hnorm : ∀ i : Fin n, ‖p i‖ = 1) (hsum : ∑ i : Fin n, p i = 0)
    {a : Fin n → ℝ} (ha : a ∈ zeroSumSubspace n) :
    lnpeLift p a ∈
      Module.End.eigenspace
        (_root_.Matrix.toEuclideanLin (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p))
        ((n : ℝ) / 2) := by
  have ha_sum : ∑ j : Fin n, a j = 0 := ha
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let y : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ a i • p i - ((n : ℝ)⁻¹) • ∑ j : Fin n, a j • p j
  have heig : stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p *ᵥ blockFlatten y =
      ((n : ℝ) / 2) • blockFlatten y := by
    ext ⟨i, k⟩
    rw [stiffnessMatrix_top_mulVec_apply, blockUnflatten_blockFlatten]
    have hterm : ∀ j : Fin n,
        ⟪y i - y j, normalizedEdgeDir p i j⟫_ℝ * normalizedEdgeDir p i j k =
          ((a i + a j) / 2) * (p i k - p j k) := fun j ↦ by
      have hdiff : y i - y j = a i • p i - a j • p j := sub_sub_sub_cancel_right _ _ _
      rw [hdiff]
      have hproj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)
        (inner_smul_sub_smul_normalizedEdgeDir_smul hnorm (a i) (a j) i j)
      simpa [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using hproj
    have hsplit : ∀ j : Fin n,
        ((a i + a j) / 2) * (p i k - p j k) =
          (a i / 2) * p i k - (a i / 2) * p j k + (p i k / 2) * a j -
            2⁻¹ * (a j * p j k) := fun j ↦ by ring
    simp only [hterm, hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hp_sum_k : ∑ j : Fin n, p j k = 0 := by
      rw [← euclideanSpace_sum_apply, hsum]
      rfl
    rw [hp_sum_k, ha_sum, mul_zero, mul_zero, sub_zero, add_zero]
    simp only [y, Pi.smul_apply, blockFlatten_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanSpace_sum_apply]
    field_simp
  rw [Module.End.mem_eigenspace_iff]
  ext ⟨i, k⟩
  rw [_root_.Matrix.toLpLin_apply]
  exact congrFun heig (i, k)

private lemma injective_lnpeLift_domRestrict {n d : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hnorm : ∀ i : Fin n, ‖p i‖ = 1)
    (hcard : 3 ≤ (Set.range p).ncard) :
    Function.Injective ((lnpeLift p).domRestrict (zeroSumSubspace n)) := by
  have hn3 : 3 ≤ n := three_le_of_three_le_ncard_range p hcard
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, ha⟩ hzero
  ext i
  have hvec : ∀ j : Fin n, a j • p j - ((n : ℝ)⁻¹) • ∑ m : Fin n, a m • p m = 0 := fun j ↦ by
    ext k
    have hjk := congrArg (fun v : EuclideanSpace ℝ (Fin n × Fin d) ↦ v (j, k)) hzero
    simpa [lnpeLift, blockFlatten_apply] using hjk
  let z : EuclideanSpace ℝ (Fin d) := ∑ j : Fin n, a j • p j
  have hnorm_sum : ∑ j : Fin n, ‖a j • p j - ((n : ℝ)⁻¹) • z‖ ^ 2 =
      (∑ j : Fin n, a j ^ 2) - ((n : ℝ)⁻¹) * ‖z‖ ^ 2 := by
    have hterm : ∀ j : Fin n,
        ‖a j • p j - ((n : ℝ)⁻¹) • z‖ ^ 2 =
          a j ^ 2 - 2 * ((n : ℝ)⁻¹) * (a j * ⟪p j, z⟫_ℝ) +
            ((n : ℝ)⁻¹) ^ 2 * ‖z‖ ^ 2 := fun j ↦ by
      rw [norm_sub_sq_real, norm_smul, norm_smul, hnorm j, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hinner_z : ∑ j : Fin n, a j * ⟪p j, z⟫_ℝ = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [z]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
    rw [hinner_z]
    field_simp
    ring
  have hsum_zero : ∑ j : Fin n, ‖a j • p j - ((n : ℝ)⁻¹) • z‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [z, hvec j]
  have ha_sq_eq : (n : ℝ) * ∑ j : Fin n, a j ^ 2 = ‖z‖ ^ 2 := by
    have hdiff : (∑ j : Fin n, a j ^ 2) = ((n : ℝ)⁻¹) * ‖z‖ ^ 2 :=
      sub_eq_zero.mp (hnorm_sum.symm.trans hsum_zero)
    rw [hdiff, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  have ha_sq_zero : ∑ j : Fin n, a j ^ 2 = 0 := by
    by_contra ha_ne
    have ha_pos : 0 < ∑ j : Fin n, a j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)) (Ne.symm ha_ne)
    have hz_pos : 0 < ‖z‖ ^ 2 := by
      rw [← ha_sq_eq]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) ha_pos
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp hz_pos)
    let w : Fin d → ℝ := z.ofLp
    have hw_ne : w ≠ 0 := fun h ↦ hz_ne (by ext k; exact congrFun h k)
    have hframe_pos : 0 < w ⬝ᵥ (frameMatrix p *ᵥ w) := by
      simpa using (posDef_frameMatrix hnorm hcard).dotProduct_mulVec_pos hw_ne
    rw [dotProduct_frameMatrix_mulVec] at hframe_pos
    change 0 < ∑ j : Fin n, (‖z‖ ^ 2 - ⟪z, p j⟫_ℝ ^ 2) at hframe_pos
    have hsum_inner_lt : ∑ j : Fin n, ⟪p j, z⟫_ℝ ^ 2 < (n : ℝ) * ‖z‖ ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, real_inner_comm] at hframe_pos
      linarith
    have hcs : (‖z‖ ^ 2) ^ 2 ≤ (∑ j : Fin n, a j ^ 2) * (∑ j : Fin n, ⟪p j, z⟫_ℝ ^ 2) := by
      have hinner_z : ‖z‖ ^ 2 = ∑ j : Fin n, a j * ⟪p j, z⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [z]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
      rw [hinner_z]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun j ↦ ⟪p j, z⟫_ℝ)
    have hstrict :
        (∑ j : Fin n, a j ^ 2) * (∑ j : Fin n, ⟪p j, z⟫_ℝ ^ 2) < (‖z‖ ^ 2) ^ 2 := by
      calc (∑ j : Fin n, a j ^ 2) * (∑ j : Fin n, ⟪p j, z⟫_ℝ ^ 2)
          < (∑ j : Fin n, a j ^ 2) * ((n : ℝ) * ‖z‖ ^ 2) :=
            mul_lt_mul_of_pos_left hsum_inner_lt ha_pos
        _ = ((n : ℝ) * ∑ j : Fin n, a j ^ 2) * ‖z‖ ^ 2 := by ring
        _ = (‖z‖ ^ 2) ^ 2 := by rw [ha_sq_eq]; ring
    linarith
  have hi_sq : a i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp ha_sq_zero i
      (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi_sq

/-- **Lew–Nevo–Peled–Raz multiplicity lower bound**: if $p \colon \mathrm{Fin}\,n \to \mathbb{R}^d$
lies on the unit sphere ($\|p(i)\| = 1$ for all $i$), has zero sum ($\sum_i p(i) = 0$), and has
range of cardinality at least $3$, then the $(n/2)$-eigenspace of
`Matrix.toEuclideanLin (L(K_n, p))` has dimension at least $n - 1$. -/
theorem finrank_eigenspace_half_card_stiffnessMatrix_top {n d : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hnorm : ∀ i : Fin n, ‖p i‖ = 1)
    (hsum : ∑ i : Fin n, p i = 0) (hcard : 3 ≤ (Set.range p).ncard) :
    n - 1 ≤ Module.finrank ℝ
      (Module.End.eigenspace
        (_root_.Matrix.toEuclideanLin (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p))
        ((n : ℝ) / 2)) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by omega) (three_le_of_three_le_ncard_range p hcard)
  let φ := (lnpeLift p).domRestrict (zeroSumSubspace n)
  have hrange : LinearMap.range φ ≤
      Module.End.eigenspace
        (_root_.Matrix.toEuclideanLin (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p))
        ((n : ℝ) / 2) := by
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact lnpeLift_mem_eigenspace hn0 hnorm hsum ha
  have hinj : Function.Injective φ := injective_lnpeLift_domRestrict hnorm hcard
  calc n - 1
      = Module.finrank ℝ (zeroSumSubspace n) := (finrank_zeroSumSubspace hn0).symm
    _ = Module.finrank ℝ (LinearMap.range φ) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank ℝ
          (Module.End.eigenspace
            (_root_.Matrix.toEuclideanLin (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p))
            ((n : ℝ) / 2)) :=
        Submodule.finrank_mono hrange

/-- Under the hypotheses of
`PaperLib.EuclideanGeometry.finrank_eigenspace_half_card_stiffnessMatrix_top`, $n/2$ is a root of
the characteristic polynomial of $L(K_n, p)$ with multiplicity at least $n - 1$. -/
theorem count_roots_half_card_stiffnessMatrix_top {n d : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hnorm : ∀ i : Fin n, ‖p i‖ = 1)
    (hsum : ∑ i : Fin n, p i = 0) (hcard : 3 ≤ (Set.range p).ncard) :
    n - 1 ≤ Multiset.count ((n : ℝ) / 2)
      (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p).charpoly.roots := by
  rw [PaperLib.Matrix.IsSymm.count_roots_charpoly_eq_finrank_eigenspace
    (isSymm_stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p)]
  exact finrank_eigenspace_half_card_stiffnessMatrix_top hnorm hsum hcard

/-- Under the hypotheses of
`PaperLib.EuclideanGeometry.finrank_eigenspace_half_card_stiffnessMatrix_top`, $L(K_n, p)$ admits
a nonzero eigenvector with eigenvalue $n/2$. -/
theorem exists_eigenvector_half_card_stiffnessMatrix_top {n d : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hnorm : ∀ i : Fin n, ‖p i‖ = 1)
    (hsum : ∑ i : Fin n, p i = 0) (hcard : 3 ≤ (Set.range p).ncard) :
    ∃ w : Fin n × Fin d → ℝ, w ≠ 0 ∧
      stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p *ᵥ w = ((n : ℝ) / 2) • w := by
  have hn3 : 3 ≤ n := three_le_of_three_le_ncard_range p hcard
  have hcount := count_roots_half_card_stiffnessMatrix_top hnorm hsum hcard
  have hpos : 0 < Multiset.count ((n : ℝ) / 2)
      (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p).charpoly.roots := by omega
  exact PaperLib.Matrix.IsSymm.exists_eigenvector_of_pos_count_roots
    (isSymm_stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p) hpos

end LNPEBound

/-! ### 5. Explicit Unit-Sphere Configurations -/

section ConcreteConfigurations

/-- Regular unit triangle configuration on `Fin 3` in $\mathbb{R}^2$ with vertices $(1, 0)$,
$(-1/2, \sqrt{3}/2)$, and $(-1/2, -\sqrt{3}/2)$. -/
noncomputable def regularTriangleConfig : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then 1 else 0
  | 1 => WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then -2⁻¹ else Real.sqrt 3 / 2
  | 2 => WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then -2⁻¹ else -(Real.sqrt 3 / 2)

/-- Evaluation of `PaperLib.EuclideanGeometry.regularTriangleConfig` at vertex $0$. -/
@[simp, grind =]
theorem regularTriangleConfig_zero :
    regularTriangleConfig 0 = WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then 1 else 0 := by
  rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.regularTriangleConfig` at vertex $1$. -/
@[simp, grind =]
theorem regularTriangleConfig_one :
    regularTriangleConfig 1 =
      WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then -2⁻¹ else Real.sqrt 3 / 2 := by
  rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.regularTriangleConfig` at vertex $2$. -/
@[simp, grind =]
theorem regularTriangleConfig_two :
    regularTriangleConfig 2 =
      WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then -2⁻¹ else -(Real.sqrt 3 / 2) := by
  rfl

/-- Every vertex of `PaperLib.EuclideanGeometry.regularTriangleConfig` has unit Euclidean norm. -/
theorem norm_regularTriangleConfig (i : Fin 3) : ‖regularTriangleConfig i‖ = 1 := by
  have hsq : ‖regularTriangleConfig i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> simp only [Fin.reduceFinMk, RCLike.inner_apply, conj_trivial]
    · simp
    · simp only [regularTriangleConfig_one, ↓reduceIte, Fin.reduceEq]
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    · simp only [regularTriangleConfig_two, ↓reduceIte, Fin.reduceEq]
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
  nlinarith [norm_nonneg (regularTriangleConfig i)]

/-- The vertices of `PaperLib.EuclideanGeometry.regularTriangleConfig` sum to zero. -/
theorem sum_regularTriangleConfig : ∑ i : Fin 3, regularTriangleConfig i = 0 := by
  ext k
  fin_cases k
  · simp [Fin.sum_univ_three]
    norm_num
  · simp [Fin.sum_univ_three]

/-- The image of `PaperLib.EuclideanGeometry.regularTriangleConfig` has cardinality $3$. -/
theorem ncard_range_regularTriangleConfig : (Set.range regularTriangleConfig).ncard = 3 := by
  have hinj : Function.Injective regularTriangleConfig := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] at hij ⊢
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num at h0
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
      simp only [regularTriangleConfig_one, regularTriangleConfig_two, Fin.reduceEq,
        ↓reduceIte] at h1
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      norm_num at h0
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
      simp only [regularTriangleConfig_two, regularTriangleConfig_one, Fin.reduceEq,
        ↓reduceIte] at h1
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
  have hrange_eq :
      Set.range regularTriangleConfig = ↑(Finset.univ.image regularTriangleConfig) := by
    ext x
    simp
  rw [hrange_eq, Set.ncard_coe_finset, Finset.card_image_of_injective Finset.univ hinj,
    Finset.card_fin]

/-- For the regular unit triangle on `Fin 3` in $\mathbb{R}^2$, the eigenvalue $3/2$ has
multiplicity at least $2$ in the characteristic polynomial of $L(K_3, p)$. -/
theorem two_le_count_roots_stiffnessMatrix_top_regularTriangleConfig :
    2 ≤ Multiset.count (3 / 2 : ℝ)
      (stiffnessMatrix (⊤ : SimpleGraph (Fin 3)) regularTriangleConfig).charpoly.roots := by
  have hcard : 3 ≤ (Set.range regularTriangleConfig).ncard := by
    rw [ncard_range_regularTriangleConfig]
  simpa using count_roots_half_card_stiffnessMatrix_top
    norm_regularTriangleConfig sum_regularTriangleConfig hcard

/-- Antipodal unit-vector pair on `Fin 2` in $\mathbb{R}^2$ with vertices $(1, 0)$ and $(-1, 0)$. -/
noncomputable def antipodalPairConfig : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then 1 else 0
  | 1 => WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then -1 else 0

/-- Evaluation of `PaperLib.EuclideanGeometry.antipodalPairConfig` at vertex $0$. -/
@[simp, grind =]
theorem antipodalPairConfig_zero :
    antipodalPairConfig 0 = WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then 1 else 0 := by
  rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.antipodalPairConfig` at vertex $1$. -/
@[simp, grind =]
theorem antipodalPairConfig_one :
    antipodalPairConfig 1 = WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then -1 else 0 := by
  rfl

/-- Every vertex of `PaperLib.EuclideanGeometry.antipodalPairConfig` has unit Euclidean norm. -/
theorem norm_antipodalPairConfig (i : Fin 2) : ‖antipodalPairConfig i‖ = 1 := by
  have hsq : ‖antipodalPairConfig i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> simp
  nlinarith [norm_nonneg (antipodalPairConfig i)]

/-- The vertices of `PaperLib.EuclideanGeometry.antipodalPairConfig` sum to zero. -/
theorem sum_antipodalPairConfig : ∑ i : Fin 2, antipodalPairConfig i = 0 := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_two]

/-- The image of `PaperLib.EuclideanGeometry.antipodalPairConfig` has cardinality strictly less
than $3$. -/
theorem ncard_range_antipodalPairConfig_lt : (Set.range antipodalPairConfig).ncard < 3 := by
  have hrange_eq : Set.range antipodalPairConfig = ↑(Finset.univ.image antipodalPairConfig) := by
    ext x
    simp
  have hle : (Set.range antipodalPairConfig).ncard ≤ 2 := by
    rw [hrange_eq, Set.ncard_coe_finset]
    exact (Finset.card_image_le).trans_eq (Finset.card_fin 2)
  omega

/-- Sharpness example for the $3$-point hypothesis in the multiplicity bound: for the antipodal
pair on `Fin 2` in $\mathbb{R}^2$, $n/2 = 1$ is not a root of the characteristic polynomial of
$L(K_2, p)$. -/
theorem count_roots_one_stiffnessMatrix_top_antipodalPairConfig :
    Multiset.count (1 : ℝ)
      (stiffnessMatrix (⊤ : SimpleGraph (Fin 2)) antipodalPairConfig).charpoly.roots = 0 := by
  by_contra hne
  have hpos : 0 < Multiset.count (1 : ℝ)
      (stiffnessMatrix (⊤ : SimpleGraph (Fin 2)) antipodalPairConfig).charpoly.roots :=
    Nat.pos_of_ne_zero hne
  obtain ⟨w, hw_ne, heig⟩ :=
    PaperLib.Matrix.IsSymm.exists_eigenvector_of_pos_count_roots
      (isSymm_stiffnessMatrix (⊤ : SimpleGraph (Fin 2)) antipodalPairConfig) hpos
  have hne01 : antipodalPairConfig 0 ≠ antipodalPairConfig 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  have hnorm01 : ‖antipodalPairConfig 0 - antipodalPairConfig 1‖ = 2 := by
    have hsq : ‖antipodalPairConfig 0 - antipodalPairConfig 1‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp
      norm_num
    nlinarith [norm_nonneg (antipodalPairConfig 0 - antipodalPairConfig 1)]
  have hdir01 : normalizedEdgeDir antipodalPairConfig 0 1 =
      WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then 1 else 0 := by
    rw [normalizedEdgeDir_of_ne hne01, hnorm01]
    ext k
    fin_cases k <;> simp
    norm_num
  have hdir10 : normalizedEdgeDir antipodalPairConfig 1 0 =
      WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then -1 else 0 := by
    rw [normalizedEdgeDir_symm antipodalPairConfig 0 1, hdir01]
    ext k
    fin_cases k <;> simp
  have h00 : w (0, 0) - w (1, 0) = w (0, 0) := by
    have h := congrFun heig (0, 0)
    rw [stiffnessMatrix_top_mulVec_apply] at h
    simpa [Fin.sum_univ_two, hdir01, PiLp.inner_apply, blockUnflatten_apply] using h
  have h01 : (0 : ℝ) = w (0, 1) := by
    have h := congrFun heig (0, 1)
    rw [stiffnessMatrix_top_mulVec_apply] at h
    simpa [Fin.sum_univ_two, hdir01, blockUnflatten_apply] using h
  have h10 : w (1, 0) - w (0, 0) = w (1, 0) := by
    have h := congrFun heig (1, 0)
    rw [stiffnessMatrix_top_mulVec_apply] at h
    simpa [Fin.sum_univ_two, hdir10, PiLp.inner_apply, blockUnflatten_apply] using h
  have h11 : (0 : ℝ) = w (1, 1) := by
    have h := congrFun heig (1, 1)
    rw [stiffnessMatrix_top_mulVec_apply] at h
    simpa [Fin.sum_univ_two, hdir10, blockUnflatten_apply] using h
  have hw00 : w (0, 0) = 0 := by linarith
  have hw10 : w (1, 0) = 0 := by linarith
  apply hw_ne
  ext ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> simp [hw00, h01.symm, hw10, h11.symm]

end ConcreteConfigurations

end PaperLib.EuclideanGeometry
