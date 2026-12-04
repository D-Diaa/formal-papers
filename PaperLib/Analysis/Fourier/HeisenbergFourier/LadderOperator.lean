module

public import PaperLib.Analysis.Fourier.HeisenbergFourier.BargmannRep

/-!
# Ladder Operators and Finite-Degree Subspaces on $\mathcal{H}_{|\lambda|}$

This module constructs the finite-degree holomorphic polynomial subspaces
$\mathcal{H}_{|\lambda|}^N \subset \mathcal{H}_{|\lambda|}$ and the Bargmann–Fock creation and
annihilation ladder operators $W_{k, \lambda}, W_{k, \lambda}^+$ together with the horizontal
generator $A_\lambda(z) = \sum_{k=1}^n (-z_k W_{k, \lambda} + \overline{z}_k W_{k, \lambda}^+)$,
establishing their degree-$N$ operator norm bound and inductive iterated norm estimate.

## Main declarations

- `PaperLib.CRHeisenberg.multiIdxLe`, `PaperLib.CRHeisenberg.bargmannPolySubmodule`,
  `PaperLib.CRHeisenberg.finiteDimensional_bargmannPolySubmodule`:
  finite-degree subspace $\mathcal{H}_{|\lambda|}^N$ spanned by
  $\{F_{\alpha, |\lambda|} : |\alpha| \le N\}$.
- `PaperLib.CRHeisenberg.bargmannRaiseBasis`, `PaperLib.CRHeisenberg.bargmannLowerBasis`,
  `PaperLib.CRHeisenberg.bargmannCreateVec`, `PaperLib.CRHeisenberg.bargmannAnnihilateVec`:
  raising, lowering, creation, and annihilation actions on basis vectors $F_{\alpha, |\lambda|}$.
- `PaperLib.CRHeisenberg.bargmannCreateOn`, `PaperLib.CRHeisenberg.bargmannAnnihilateOn`,
  `PaperLib.CRHeisenberg.bargmannGeneratorOn`, `PaperLib.CRHeisenberg.bargmannGeneratorIter`,
  `PaperLib.CRHeisenberg.norm_bargmannGeneratorOn_le`,
  `PaperLib.CRHeisenberg.norm_bargmannGeneratorIter_le`:
  bounded extension of the ladder operators and horizontal generator $A_\lambda(z)$ from
  $\mathcal{H}_{|\lambda|}^N$, the degree-$N$ operator norm bound
  $\|A_\lambda(z) F\| \le 2\sqrt{(2N + n)|\lambda|}\,\|z\|\,\|F\|$, and the iterated bound
  $\|A_\lambda(z)^\ell F_{\alpha, |\lambda|}\| \le
  (2\sqrt{2\ell + 1})^\ell\,((2|\alpha| + n)|\lambda|)^{\ell / 2}\,\|z\|^\ell$.
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace PaperLib.CRHeisenberg

/-! ### 1. Multi-Index Finsets and Finite-Degree Subspaces $\mathcal{H}_{|\lambda|}^N$ -/

section PolySubmodule

/-- Finite set of multi-indices $\alpha \in \mathbb{N}^n$ of total degree $|\alpha| \le N$. -/
def multiIdxLe (n N : ℕ) : Finset (Fin n → ℕ) :=
  Finset.univ.image (fun f : Fin n → Fin (N + 1) ↦ fun k ↦ (f k : ℕ)) |>.filter
    (fun α ↦ ∑ k : Fin n, α k ≤ N)

/-- Definitional unfolding of `PaperLib.CRHeisenberg.multiIdxLe`. -/
theorem multiIdxLe_def (n N : ℕ) :
    multiIdxLe n N =
      (Finset.univ.image (fun f : Fin n → Fin (N + 1) ↦ fun k ↦ (f k : ℕ))).filter
        (fun α ↦ ∑ k : Fin n, α k ≤ N) := by rfl

@[simp, grind =]
theorem mem_multiIdxLe {n N : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIdxLe n N ↔ ∑ k : Fin n, α k ≤ N := by
  rw [multiIdxLe_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun k ↦ ⟨α k, ?_⟩, Finset.mem_univ _, by ext k; rfl⟩, h⟩⟩
  have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α i)) (Finset.mem_univ k)
  omega

/-- Monotonicity of `PaperLib.CRHeisenberg.multiIdxLe` in the degree bound. -/
theorem multiIdxLe_mono {n N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    multiIdxLe n N₁ ⊆ multiIdxLe n N₂ := fun _ hα ↦
  mem_multiIdxLe.mpr ((mem_multiIdxLe.mp hα).trans h)

/-- The finite-dimensional subspace $\mathcal{H}_{|\lambda|}^N \subset \mathcal{H}_{|\lambda|}$
spanned by $\{F_{\alpha, |\lambda|} : |\alpha| \le N\}$ for $\lambda \neq 0$. -/
def bargmannPolySubmodule (lam : ℝ) (hlam : lam ≠ 0) (n N : ℕ) :
    Submodule ℂ (bargmannSpace lam n) :=
  Submodule.span ℂ ((bargmannBasis lam hlam n) '' (multiIdxLe n N : Set (Fin n → ℕ)))

/-- Definitional unfolding of `PaperLib.CRHeisenberg.bargmannPolySubmodule`. -/
theorem bargmannPolySubmodule_def (lam : ℝ) (hlam : lam ≠ 0) (n N : ℕ) :
    bargmannPolySubmodule lam hlam n N =
      Submodule.span ℂ ((bargmannBasis lam hlam n) '' (multiIdxLe n N : Set (Fin n → ℕ))) := by rfl

/-- Basis vectors $F_{\alpha, |\lambda|}$ with $|\alpha| \le N$ belong to
`bargmannPolySubmodule lam hlam n N`. -/
theorem bargmannBasis_mem_bargmannPolySubmodule {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ}
    {α : Fin n → ℕ} (hα : ∑ k : Fin n, α k ≤ N) :
    bargmannBasis lam hlam n α ∈ bargmannPolySubmodule lam hlam n N :=
  Submodule.subset_span ⟨α, mem_multiIdxLe.mpr hα, rfl⟩

/-- Monotonicity of `PaperLib.CRHeisenberg.bargmannPolySubmodule` in `N`. -/
theorem bargmannPolySubmodule_mono {lam : ℝ} (hlam : lam ≠ 0) {n N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    bargmannPolySubmodule lam hlam n N₁ ≤ bargmannPolySubmodule lam hlam n N₂ :=
  Submodule.span_mono (Set.image_mono (multiIdxLe_mono h))

/-- `PaperLib.CRHeisenberg.bargmannPolySubmodule` is finite-dimensional over $\mathbb{C}$. -/
instance finiteDimensional_bargmannPolySubmodule (lam : ℝ) (hlam : lam ≠ 0) (n N : ℕ) :
    FiniteDimensional ℂ (bargmannPolySubmodule lam hlam n N) :=
  FiniteDimensional.span_of_finite ℂ ((multiIdxLe n N).finite_toSet.image _)

/-- Orthonormal expansion of any vector $F \in \mathcal{H}_{|\lambda|}^N$ over `multiIdxLe n N`. -/
theorem eq_sum_multiIdxLe_of_mem_bargmannPolySubmodule {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ}
    {F : bargmannSpace lam n} (hF : F ∈ bargmannPolySubmodule lam hlam n N) :
    F = ∑ α ∈ multiIdxLe n N,
      ⟪bargmannBasis lam hlam n α, F⟫_ℂ • bargmannBasis lam hlam n α := by
  let b := bargmannBasis lam hlam n
  induction hF using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨β, hβ_mem, rfl⟩
      have hβ : β ∈ multiIdxLe n N := hβ_mem
      symm
      rw [Finset.sum_eq_single β]
      · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 β]; simp
      · intro α _ hαβ
        rw [b.orthonormal.2 hαβ, zero_smul]
      · intro hnot
        exact (hnot hβ).elim
  | zero => simp
  | add x y _ _ hx hy =>
      simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
      rw [← hx, ← hy]
  | smul c x _ hx =>
      simp_rw [inner_smul_right, mul_smul, ← Finset.smul_sum]
      rw [← hx]

private lemma norm_sum_sq_eq_of_orthogonal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (v : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hzero : ⟪v a, ∑ j ∈ s, v j⟫_ℂ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj ↦
          horth a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) ?_
        rintro rfl
        exact ha hj
      have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
        (v a) (∑ j ∈ s, v j) hzero
      simp only [← sq] at hadd
      rw [hadd, ih]
      intro i hi j hj hij
      exact horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

/-- Parseval identity for $F \in \mathcal{H}_{|\lambda|}^N$ over `multiIdxLe n N`. -/
theorem norm_sq_eq_sum_multiIdxLe_of_mem_bargmannPolySubmodule {lam : ℝ} (hlam : lam ≠ 0)
    {n N : ℕ} {F : bargmannSpace lam n} (hF : F ∈ bargmannPolySubmodule lam hlam n N) :
    ‖F‖ ^ 2 = ∑ α ∈ multiIdxLe n N, ‖⟪bargmannBasis lam hlam n α, F⟫_ℂ‖ ^ 2 := by
  let b := bargmannBasis lam hlam n
  conv_lhs => rw [eq_sum_multiIdxLe_of_mem_bargmannPolySubmodule hlam hF]
  rw [norm_sum_sq_eq_of_orthogonal]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [norm_smul, b.orthonormal.1 α, mul_one]
  · intro α _ β _ hαβ
    rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hαβ, mul_zero, mul_zero]

/-- Inner product of a vector $F \in \mathcal{H}_{|\lambda|}^N$ with $F_{\beta, |\lambda|}$
vanishes whenever $|\beta| > N$. -/
theorem inner_bargmannBasis_eq_zero_of_gt {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ}
    {F : bargmannSpace lam n} (hF : F ∈ bargmannPolySubmodule lam hlam n N)
    {β : Fin n → ℕ} (hβ : N < ∑ k : Fin n, β k) :
    ⟪bargmannBasis lam hlam n β, F⟫_ℂ = 0 := by
  let b := bargmannBasis lam hlam n
  rw [eq_sum_multiIdxLe_of_mem_bargmannPolySubmodule hlam hF, inner_sum]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hne : β ≠ α := by
    intro heq; subst heq
    have hle := mem_multiIdxLe.mp hα
    omega
  rw [inner_smul_right, b.orthonormal.2 hne, mul_zero]

end PolySubmodule

/-! ### 2. Creation and Annihilation Ladder Operators and Degree-$N$ Norm Bound -/

section LadderOperators

private def shiftUp {n : ℕ} (k : Fin n) (α : Fin n → ℕ) : Fin n → ℕ :=
  Function.update α k (α k + 1)

private def shiftDown {n : ℕ} (k : Fin n) (α : Fin n → ℕ) : Fin n → ℕ :=
  Function.update α k (α k - 1)

private lemma sum_shiftUp {n : ℕ} (k : Fin n) (α : Fin n → ℕ) :
    (∑ j : Fin n, shiftUp k α j) = (∑ j : Fin n, α j) + 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (shiftUp k α) (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)]
  have h1 : shiftUp k α k = α k + 1 := by simp [shiftUp]
  have h2 : (∑ j ∈ Finset.univ.erase k, shiftUp k α j) = ∑ j ∈ Finset.univ.erase k, α j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [shiftUp, Finset.ne_of_mem_erase hj]
  rw [h1, h2]
  omega

private lemma sum_shiftDown_le {n : ℕ} (k : Fin n) (α : Fin n → ℕ) :
    (∑ j : Fin n, shiftDown k α j) ≤ ∑ j : Fin n, α j := by
  classical
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = k
  · subst hj; simp [shiftDown]
  · simp [shiftDown, hj]

private lemma shiftDown_shiftUp {n : ℕ} (k : Fin n) (α : Fin n → ℕ) :
    shiftDown k (shiftUp k α) = α := by
  classical
  ext j
  by_cases hj : j = k
  · subst hj; simp [shiftDown, shiftUp]
  · simp [shiftDown, shiftUp, hj]

private lemma shiftUp_shiftDown {n : ℕ} (k : Fin n) {α : Fin n → ℕ} (h : 1 ≤ α k) :
    shiftUp k (shiftDown k α) = α := by
  classical
  ext j
  by_cases hj : j = k
  · subst hj; simp [shiftUp, shiftDown]; omega
  · simp [shiftUp, shiftDown, hj]

/-- Raising basis action $F_{\alpha, |\lambda|} \mapsto \sqrt{2(\alpha_k + 1)|\lambda|}\,
F_{\alpha + e_k, |\lambda|}$. -/
def bargmannRaiseBasis (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (k : Fin n) (α : Fin n → ℕ) :
    bargmannSpace lam n :=
  ((Real.sqrt (2 * ((α k : ℝ) + 1) * |lam|) : ℝ) : ℂ) • bargmannBasis lam hlam n (shiftUp k α)

/-- Lowering basis action $F_{\alpha, |\lambda|} \mapsto \sqrt{2\alpha_k |\lambda|}\,
F_{\alpha - e_k, |\lambda|}$ (zero when $\alpha_k = 0$). -/
def bargmannLowerBasis (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (k : Fin n) (α : Fin n → ℕ) :
    bargmannSpace lam n :=
  if α k = 0 then 0
  else ((Real.sqrt (2 * (α k : ℝ) * |lam|) : ℝ) : ℂ) • bargmannBasis lam hlam n (shiftDown k α)

/-- Creation operator $W_{k, \lambda}$ on basis elements $F_{\alpha, |\lambda|}$: raising for
$\lambda > 0$ and lowering ($W_{k, -\lambda}^+$) for $\lambda < 0$. -/
def bargmannCreateVec (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (k : Fin n) (α : Fin n → ℕ) :
    bargmannSpace lam n :=
  if 0 < lam then bargmannRaiseBasis lam hlam k α else bargmannLowerBasis lam hlam k α

/-- Annihilation operator $W_{k, \lambda}^+$ on basis elements $F_{\alpha, |\lambda|}$: lowering
for $\lambda > 0$ and raising ($W_{k, -\lambda}$) for $\lambda < 0$. -/
def bargmannAnnihilateVec (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (k : Fin n) (α : Fin n → ℕ) :
    bargmannSpace lam n :=
  if 0 < lam then bargmannLowerBasis lam hlam k α else bargmannRaiseBasis lam hlam k α

/-- Definitional unfolding of `PaperLib.CRHeisenberg.bargmannCreateVec`. -/
theorem bargmannCreateVec_def (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (k : Fin n) (α : Fin n → ℕ) :
    bargmannCreateVec lam hlam k α =
      if 0 < lam then bargmannRaiseBasis lam hlam k α else bargmannLowerBasis lam hlam k α := by rfl

/-- Definitional unfolding of `PaperLib.CRHeisenberg.bargmannAnnihilateVec`. -/
theorem bargmannAnnihilateVec_def (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (k : Fin n)
    (α : Fin n → ℕ) :
    bargmannAnnihilateVec lam hlam k α =
      if 0 < lam then bargmannLowerBasis lam hlam k α else bargmannRaiseBasis lam hlam k α := by rfl

/-- Pointwise evaluation of `bargmannRaiseBasis` on `ζ : Fin n → ℂ`. -/
theorem bargmannRaiseBasis_apply {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (k : Fin n)
    (α : Fin n → ℕ) (ζ : Fin n → ℂ) :
    bargmannRaiseBasis lam hlam k α ζ =
      ((Real.sqrt ((2 * |lam|) ^ (∑ j, α j) / (∏ j, (α j).factorial : ℝ)) : ℝ) : ℂ) *
        ((((2 * |lam| : ℝ) : ℂ) * ζ k ^ (α k + 1)) * ∏ j ∈ Finset.univ.erase k, ζ j ^ α j) := by
  set a : ℝ := 2 * |lam|
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have : Fact (0 < 2 * |lam|) := ⟨ha_pos⟩
  unfold bargmannRaiseBasis
  rw [MultiBargmannFockSpace.smul_apply, bargmannBasis_apply]
  have hprod_ζ : (∏ j : Fin n, ζ j ^ shiftUp k α j) =
      ζ k ^ (α k + 1) * ∏ j ∈ Finset.univ.erase k, ζ j ^ α j := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ζ j ^ shiftUp k α j) (Finset.mem_univ k)]
    congr 1
    · simp [shiftUp]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [shiftUp, Finset.ne_of_mem_erase hj]
  have hfac : (∏ j : Fin n, (shiftUp k α j).factorial : ℝ) =
      ((α k : ℝ) + 1) * (∏ j : Fin n, (α j).factorial : ℝ) := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((shiftUp k α j).factorial : ℝ))
        (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((α j).factorial : ℝ)) (Finset.mem_univ k)]
    have h1 : ((shiftUp k α k).factorial : ℝ) = ((α k : ℝ) + 1) * ((α k).factorial : ℝ) := by
      simp [shiftUp, Nat.factorial_succ]
    have h2 : (∏ j ∈ Finset.univ.erase k, ((shiftUp k α j).factorial : ℝ)) =
        ∏ j ∈ Finset.univ.erase k, ((α j).factorial : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [shiftUp, Finset.ne_of_mem_erase hj]
    rw [h1, h2]; ring
  have hsqrt_prod : Real.sqrt (2 * ((α k : ℝ) + 1) * |lam|) *
        Real.sqrt ((2 * |lam|) ^ (∑ j, shiftUp k α j) /
          (∏ j, (shiftUp k α j).factorial : ℝ)) =
      Real.sqrt (a ^ (∑ j, α j) / (∏ j, (α j).factorial : ℝ)) * a := by
    have hsq_eq : (2 * ((α k : ℝ) + 1) * |lam|) *
          ((2 * |lam|) ^ (∑ j, shiftUp k α j) / (∏ j, (shiftUp k α j).factorial : ℝ)) =
        (a ^ (∑ j, α j) / (∏ j, (α j).factorial : ℝ)) * a ^ 2 := by
      have hne1 : ((α k : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (∏ j : Fin n, (α j).factorial : ℝ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [sum_shiftUp, hfac, show 2 * |lam| = a from rfl,
        show 2 * ((α k : ℝ) + 1) * |lam| = ((α k : ℝ) + 1) * a by dsimp [a]; ring, pow_succ]
      field_simp [hne1, hne2]
    rw [← Real.sqrt_mul (by positivity), hsq_eq, Real.sqrt_mul (by positivity),
      Real.sqrt_sq ha_pos.le]
  rw [hprod_ζ, ← mul_assoc]
  have hsqrtC := congrArg (Complex.ofReal : ℝ → ℂ) hsqrt_prod
  push_cast at hsqrtC
  calc (((Real.sqrt (2 * ((α k : ℝ) + 1) * |lam|) : ℝ) : ℂ) *
          ((Real.sqrt ((2 * |lam|) ^ (∑ j, shiftUp k α j) /
            (∏ j, (shiftUp k α j).factorial : ℝ)) : ℝ) : ℂ)) *
          (ζ k ^ (α k + 1) * ∏ j ∈ Finset.univ.erase k, ζ j ^ α j)
      = (((Real.sqrt (a ^ (∑ j, α j) / (∏ j, (α j).factorial : ℝ)) : ℝ) : ℂ) * (a : ℂ)) *
          (ζ k ^ (α k + 1) * ∏ j ∈ Finset.univ.erase k, ζ j ^ α j) := by rw [hsqrtC]
    _ = _ := by dsimp [a]; push_cast; ring

/-- Pointwise evaluation of `bargmannLowerBasis` on `ζ : Fin n → ℂ`. -/
theorem bargmannLowerBasis_apply {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (k : Fin n)
    (α : Fin n → ℕ) (ζ : Fin n → ℂ) :
    bargmannLowerBasis lam hlam k α ζ =
      ((Real.sqrt ((2 * |lam|) ^ (∑ j, α j) / (∏ j, (α j).factorial : ℝ)) : ℝ) : ℂ) *
        ((if α k = 0 then 0 else (α k : ℂ) * ζ k ^ (α k - 1)) *
          ∏ j ∈ Finset.univ.erase k, ζ j ^ α j) := by
  set a : ℝ := 2 * |lam|
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have : Fact (0 < 2 * |lam|) := ⟨ha_pos⟩
  unfold bargmannLowerBasis
  split_ifs with h0
  · rw [MultiBargmannFockSpace.zero_apply]; ring
  · rw [MultiBargmannFockSpace.smul_apply, bargmannBasis_apply]
    have hαk1 : 1 ≤ α k := Nat.pos_of_ne_zero h0
    have hsum_down : ∑ j : Fin n, α j = (∑ j : Fin n, shiftDown k α j) + 1 := by
      have := sum_shiftUp k (shiftDown k α)
      rwa [shiftUp_shiftDown k hαk1] at this
    have hfac_down : (∏ j : Fin n, (α j).factorial : ℝ) =
        (α k : ℝ) * (∏ j : Fin n, (shiftDown k α j).factorial : ℝ) := by
      classical
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((α j).factorial : ℝ))
          (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((shiftDown k α j).factorial : ℝ))
          (Finset.mem_univ k)]
      have h1 : ((α k).factorial : ℝ) = (α k : ℝ) * ((shiftDown k α k).factorial : ℝ) := by
        simp only [shiftDown, Function.update_self]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hm, Nat.succ_sub_one, Nat.factorial_succ]
        push_cast; ring
      have h2 : (∏ j ∈ Finset.univ.erase k, ((α j).factorial : ℝ)) =
          ∏ j ∈ Finset.univ.erase k, ((shiftDown k α j).factorial : ℝ) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [shiftDown, Finset.ne_of_mem_erase hj]
      rw [h1, h2]; ring
    have hprod_ζ : (∏ j : Fin n, ζ j ^ shiftDown k α j) =
        ζ k ^ (α k - 1) * ∏ j ∈ Finset.univ.erase k, ζ j ^ α j := by
      classical
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ζ j ^ shiftDown k α j) (Finset.mem_univ k)]
      congr 1
      · simp [shiftDown]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [shiftDown, Finset.ne_of_mem_erase hj]
    have hsqrt_prod : Real.sqrt (2 * (α k : ℝ) * |lam|) *
          Real.sqrt ((2 * |lam|) ^ (∑ j, shiftDown k α j) /
            (∏ j, (shiftDown k α j).factorial : ℝ)) =
        Real.sqrt (a ^ (∑ j, α j) / (∏ j, (α j).factorial : ℝ)) * (α k : ℝ) := by
      have hαk_pos : (0 : ℝ) < (α k : ℝ) := Nat.cast_pos.mpr hαk1
      have hsq_eq : (2 * (α k : ℝ) * |lam|) *
            ((2 * |lam|) ^ (∑ j, shiftDown k α j) / (∏ j, (shiftDown k α j).factorial : ℝ)) =
          (a ^ (∑ j, α j) / (∏ j, (α j).factorial : ℝ)) * (α k : ℝ) ^ 2 := by
        have hne2 : (∏ j : Fin n, (shiftDown k α j).factorial : ℝ) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hsum_down, hfac_down, show 2 * |lam| = a from rfl,
          show 2 * (α k : ℝ) * |lam| = (α k : ℝ) * a by dsimp [a]; ring, pow_succ]
        field_simp [hαk_pos.ne', hne2]
      rw [← Real.sqrt_mul (by positivity), hsq_eq, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hαk_pos.le]
    rw [hprod_ζ, ← mul_assoc]
    have hsqrtC := congrArg (Complex.ofReal : ℝ → ℂ) hsqrt_prod
    push_cast at hsqrtC
    calc (((Real.sqrt (2 * (α k : ℝ) * |lam|) : ℝ) : ℂ) *
            ((Real.sqrt ((2 * |lam|) ^ (∑ j, shiftDown k α j) /
              (∏ j, (shiftDown k α j).factorial : ℝ)) : ℝ) : ℂ)) *
            (ζ k ^ (α k - 1) * ∏ j ∈ Finset.univ.erase k, ζ j ^ α j)
        = (((Real.sqrt (a ^ (∑ j, α j) / (∏ j, (α j).factorial : ℝ)) : ℝ) : ℂ) * (α k : ℂ)) *
            (ζ k ^ (α k - 1) * ∏ j ∈ Finset.univ.erase k, ζ j ^ α j) := by rw [hsqrtC]
      _ = _ := by dsimp [a]; ring

/-- Creation operator $W_{k, \lambda}$ extended from $\mathcal{H}_{|\lambda|}^N$ into
$\mathcal{H}_{|\lambda|}$. -/
def bargmannCreateOn (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (N : ℕ) (k : Fin n) :
    bargmannSpace lam n →L[ℂ] bargmannSpace lam n :=
  ∑ α ∈ multiIdxLe n N,
    (innerSL ℂ (bargmannBasis lam hlam n α)).smulRight (bargmannCreateVec lam hlam k α)

/-- Annihilation operator $W_{k, \lambda}^+$ extended from $\mathcal{H}_{|\lambda|}^N$ into
$\mathcal{H}_{|\lambda|}$. -/
def bargmannAnnihilateOn (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (N : ℕ) (k : Fin n) :
    bargmannSpace lam n →L[ℂ] bargmannSpace lam n :=
  ∑ α ∈ multiIdxLe n N,
    (innerSL ℂ (bargmannBasis lam hlam n α)).smulRight (bargmannAnnihilateVec lam hlam k α)

/-- Definitional unfolding of `PaperLib.CRHeisenberg.bargmannCreateOn`. -/
theorem bargmannCreateOn_def (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (N : ℕ) (k : Fin n) :
    bargmannCreateOn lam hlam N k =
      ∑ α ∈ multiIdxLe n N,
        (innerSL ℂ (bargmannBasis lam hlam n α)).smulRight (bargmannCreateVec lam hlam k α) := by
  rfl

/-- Definitional unfolding of `PaperLib.CRHeisenberg.bargmannAnnihilateOn`. -/
theorem bargmannAnnihilateOn_def (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (N : ℕ) (k : Fin n) :
    bargmannAnnihilateOn lam hlam N k =
      ∑ α ∈ multiIdxLe n N,
        (innerSL ℂ (bargmannBasis lam hlam n α)).smulRight
          (bargmannAnnihilateVec lam hlam k α) := by rfl

/-- Horizontal generator $A_\lambda(z) = \sum_{k=1}^n (-z_k W_{k, \lambda} +
\overline{z}_k W_{k, \lambda}^+)$ acting on $\mathcal{H}_{|\lambda|}^N$. -/
def bargmannGeneratorOn (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (N : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    bargmannSpace lam n →L[ℂ] bargmannSpace lam n :=
  ∑ k : Fin n, (-(z k) • bargmannCreateOn lam hlam N k +
    conj (z k) • bargmannAnnihilateOn lam hlam N k)

/-- Definitional unfolding of `PaperLib.CRHeisenberg.bargmannGeneratorOn`. -/
theorem bargmannGeneratorOn_def (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (N : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    bargmannGeneratorOn lam hlam N z =
      ∑ k : Fin n, (-(z k) • bargmannCreateOn lam hlam N k +
        conj (z k) • bargmannAnnihilateOn lam hlam N k) := by rfl

@[simp]
theorem bargmannCreateOn_basis_of_le {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ} (k : Fin n)
    {α : Fin n → ℕ} (hα : ∑ j : Fin n, α j ≤ N) :
    bargmannCreateOn lam hlam N k (bargmannBasis lam hlam n α) =
      bargmannCreateVec lam hlam k α := by
  let b := bargmannBasis lam hlam n
  unfold bargmannCreateOn
  rw [sum_apply, Finset.sum_eq_single α]
  · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 α]; simp
  · intro β _ hβα
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, b.orthonormal.2 hβα, zero_smul]
  · intro hnot
    exact (hnot (mem_multiIdxLe.mpr hα)).elim

@[simp]
theorem bargmannAnnihilateOn_basis_of_le {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ} (k : Fin n)
    {α : Fin n → ℕ} (hα : ∑ j : Fin n, α j ≤ N) :
    bargmannAnnihilateOn lam hlam N k (bargmannBasis lam hlam n α) =
      bargmannAnnihilateVec lam hlam k α := by
  let b := bargmannBasis lam hlam n
  unfold bargmannAnnihilateOn
  rw [sum_apply, Finset.sum_eq_single α]
  · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 α]; simp
  · intro β _ hβα
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, b.orthonormal.2 hβα, zero_smul]
  · intro hnot
    exact (hnot (mem_multiIdxLe.mpr hα)).elim

private lemma bargmannRaiseBasis_mem {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ} (k : Fin n)
    {α : Fin n → ℕ} (hα : ∑ j : Fin n, α j ≤ N) :
    bargmannRaiseBasis lam hlam k α ∈ bargmannPolySubmodule lam hlam n (N + 1) :=
  Submodule.smul_mem _ _ (bargmannBasis_mem_bargmannPolySubmodule hlam
    (by rw [sum_shiftUp]; omega))

private lemma bargmannLowerBasis_mem {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ} (k : Fin n)
    {α : Fin n → ℕ} (hα : ∑ j : Fin n, α j ≤ N) :
    bargmannLowerBasis lam hlam k α ∈ bargmannPolySubmodule lam hlam n (N + 1) := by
  unfold bargmannLowerBasis
  split_ifs
  · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (bargmannBasis_mem_bargmannPolySubmodule hlam
      ((sum_shiftDown_le k α).trans (hα.trans (Nat.le_succ N))))

/-- `bargmannGeneratorOn lam hlam N z` maps into $\mathcal{H}_{|\lambda|}^{N+1}$. -/
theorem bargmannGeneratorOn_mem {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (N : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) (F : bargmannSpace lam n) :
    bargmannGeneratorOn lam hlam N z F ∈ bargmannPolySubmodule lam hlam n (N + 1) := by
  rw [bargmannGeneratorOn_def, sum_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [add_apply, smul_apply, smul_apply]
  refine Submodule.add_mem _ ?_ ?_
  · rw [bargmannCreateOn, sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun α hα ↦ ?_)
    have hα_le := mem_multiIdxLe.mp hα
    rw [ContinuousLinearMap.smulRight_apply]
    refine Submodule.smul_mem _ _ ?_
    unfold bargmannCreateVec
    split_ifs
    · exact bargmannRaiseBasis_mem hlam k hα_le
    · exact bargmannLowerBasis_mem hlam k hα_le
  · rw [bargmannAnnihilateOn, sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun α hα ↦ ?_)
    have hα_le := mem_multiIdxLe.mp hα
    rw [ContinuousLinearMap.smulRight_apply]
    refine Submodule.smul_mem _ _ ?_
    unfold bargmannAnnihilateVec
    split_ifs
    · exact bargmannLowerBasis_mem hlam k hα_le
    · exact bargmannRaiseBasis_mem hlam k hα_le

/-- Consistency of `bargmannGeneratorOn` across degree cutoffs $N_1 \le N_2$ on
$\mathcal{H}_{|\lambda|}^{N_1}$. -/
theorem bargmannGeneratorOn_eq_of_le {lam : ℝ} (hlam : lam ≠ 0) {n N₁ N₂ : ℕ} (h : N₁ ≤ N₂)
    (z : EuclideanSpace ℂ (Fin n)) {F : bargmannSpace lam n}
    (hF : F ∈ bargmannPolySubmodule lam hlam n N₁) :
    bargmannGeneratorOn lam hlam N₂ z F = bargmannGeneratorOn lam hlam N₁ z F := by
  rw [bargmannGeneratorOn_def, bargmannGeneratorOn_def, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : bargmannCreateOn lam hlam N₂ k F = bargmannCreateOn lam hlam N₁ k F := by
    unfold bargmannCreateOn
    rw [sum_apply, sum_apply]
    symm
    refine Finset.sum_subset (multiIdxLe_mono h) fun α _ hnot ↦ ?_
    have hgt : N₁ < ∑ j : Fin n, α j := not_le.mp (mem_multiIdxLe.not.mp hnot)
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_bargmannBasis_eq_zero_of_gt hlam hF hgt, zero_smul]
  have ha : bargmannAnnihilateOn lam hlam N₂ k F = bargmannAnnihilateOn lam hlam N₁ k F := by
    unfold bargmannAnnihilateOn
    rw [sum_apply, sum_apply]
    symm
    refine Finset.sum_subset (multiIdxLe_mono h) fun α _ hnot ↦ ?_
    have hgt : N₁ < ∑ j : Fin n, α j := not_le.mp (mem_multiIdxLe.not.mp hnot)
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_bargmannBasis_eq_zero_of_gt hlam hF hgt, zero_smul]
  simp only [add_apply, smul_apply, hc, ha]

private lemma norm_raiseSum_sq_le {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ}
    (w : Fin n → ℂ) (F : bargmannSpace lam n) :
    ‖∑ k : Fin n, w k • ∑ α ∈ multiIdxLe n N,
      ⟪bargmannBasis lam hlam n α, F⟫_ℂ • bargmannRaiseBasis lam hlam k α‖ ^ 2 ≤
      2 * ((N + n : ℕ) : ℝ) * |lam| * (∑ k : Fin n, ‖w k‖ ^ 2) *
        ∑ α ∈ multiIdxLe n N, ‖⟪bargmannBasis lam hlam n α, F⟫_ℂ‖ ^ 2 := by
  let b := bargmannBasis lam hlam n
  let c : (Fin n → ℕ) → ℂ := fun α ↦ if α ∈ multiIdxLe n N then ⟪b α, F⟫_ℂ else 0
  let v : bargmannSpace lam n := ∑ k : Fin n, w k • ∑ α ∈ multiIdxLe n N,
    ⟪b α, F⟫_ℂ • bargmannRaiseBasis lam hlam k α
  have hv_mem : v ∈ bargmannPolySubmodule lam hlam n (N + 1) := by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _
        (bargmannRaiseBasis_mem hlam k (mem_multiIdxLe.mp hα)))
  rw [norm_sq_eq_sum_multiIdxLe_of_mem_bargmannPolySubmodule hlam hv_mem]
  have hinner_v : ∀ γ ∈ multiIdxLe n (N + 1),
      ⟪b γ, v⟫_ℂ = ∑ k : Fin n,
        if γ k = 0 then 0
        else w k * c (shiftDown k γ) *
          ((Real.sqrt (2 * (γ k : ℝ) * |lam|) : ℝ) : ℂ) := by
    intro γ _
    dsimp only [v]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, inner_sum]
    by_cases hγk : γ k = 0
    · simp only [hγk, ↓reduceIte]
      have h0 : (∑ α ∈ multiIdxLe n N,
          ⟪b γ, ⟪b α, F⟫_ℂ • bargmannRaiseBasis lam hlam k α⟫_ℂ) = 0 := by
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        unfold bargmannRaiseBasis
        rw [inner_smul_right, inner_smul_right]
        have hne : γ ≠ shiftUp k α := by
          intro heq
          have hk := congrFun heq k
          simp [shiftUp, hγk] at hk
        rw [b.orthonormal.2 hne, mul_zero, mul_zero]
      rw [h0, mul_zero]
    · simp only [hγk, ↓reduceIte]
      have hγk1 : 1 ≤ γ k := Nat.pos_of_ne_zero hγk
      let α₀ := shiftDown k γ
      by_cases hα₀ : α₀ ∈ multiIdxLe n N
      · rw [Finset.sum_eq_single α₀]
        · unfold bargmannRaiseBasis
          have hup : shiftUp k α₀ = γ := shiftUp_shiftDown k hγk1
          have hval_nat : α₀ k + 1 = γ k := by
            dsimp [α₀, shiftDown]; simp only [Function.update_self]; omega
          have hval : ((α₀ k : ℝ) + 1) = (γ k : ℝ) := by exact_mod_cast hval_nat
          have hc_eq : c (shiftDown k γ) = ⟪b α₀, F⟫_ℂ := by
            dsimp [c]; simp only [show shiftDown k γ = α₀ from rfl, hα₀, ↓reduceIte]
          have h1 : ⟪b γ, b γ⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 γ]; simp
          rw [hup, hval, inner_smul_right, inner_smul_right, h1, hc_eq]
          ring
        · intro α _ hα_ne
          unfold bargmannRaiseBasis
          rw [inner_smul_right, inner_smul_right]
          have hne : γ ≠ shiftUp k α := by
            intro heq
            apply hα_ne
            calc α = shiftDown k (shiftUp k α) := (shiftDown_shiftUp k α).symm
              _ = shiftDown k γ := by rw [heq]
          rw [b.orthonormal.2 hne, mul_zero, mul_zero]
        · intro hnot
          exact (hnot hα₀).elim
      · have h0 : (∑ α ∈ multiIdxLe n N,
            ⟪b γ, ⟪b α, F⟫_ℂ • bargmannRaiseBasis lam hlam k α⟫_ℂ) = 0 := by
          refine Finset.sum_eq_zero fun α _ ↦ ?_
          unfold bargmannRaiseBasis
          rw [inner_smul_right, inner_smul_right]
          have hne : γ ≠ shiftUp k α := by
            intro heq
            apply hα₀
            have h1 : α₀ = α := by
              dsimp [α₀]; rw [heq, shiftDown_shiftUp]
            rwa [h1]
          rw [b.orthonormal.2 hne, mul_zero, mul_zero]
        have hc0 : c (shiftDown k γ) = 0 := by
          dsimp [c]; simp only [show shiftDown k γ = α₀ from rfl, hα₀, ↓reduceIte]
        rw [h0, hc0]
        ring
  have hcs_gamma : ∀ γ ∈ multiIdxLe n (N + 1),
      ‖⟪b γ, v⟫_ℂ‖ ^ 2 ≤ (∑ k : Fin n, ‖w k‖ ^ 2) *
        ∑ k : Fin n, if γ k = 0 then 0 else 2 * (γ k : ℝ) * |lam| * ‖c (shiftDown k γ)‖ ^ 2 := by
    intro γ hγ
    rw [hinner_v γ hγ]
    calc ‖∑ k : Fin n, if γ k = 0 then (0 : ℂ)
            else w k * c (shiftDown k γ) * ((Real.sqrt (2 * (γ k : ℝ) * |lam|) : ℝ) : ℂ)‖ ^ 2
        ≤ (∑ k : Fin n, ‖if γ k = 0 then (0 : ℂ)
            else w k * c (shiftDown k γ) * ((Real.sqrt (2 * (γ k : ℝ) * |lam|) : ℝ) : ℂ)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ k : Fin n, ‖w k‖ *
            (if γ k = 0 then 0
              else ‖c (shiftDown k γ)‖ * Real.sqrt (2 * (γ k : ℝ) * |lam|))) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with h0
          · simp
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              mul_assoc]
      _ ≤ (∑ k : Fin n, ‖w k‖ ^ 2) *
            ∑ k : Fin n, (if γ k = 0 then 0
              else ‖c (shiftDown k γ)‖ * Real.sqrt (2 * (γ k : ℝ) * |lam|)) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ k : Fin n, ‖w k‖ ^ 2) *
            ∑ k : Fin n, if γ k = 0 then 0
              else 2 * (γ k : ℝ) * |lam| * ‖c (shiftDown k γ)‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with h0
          · simp
          · rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  calc (∑ γ ∈ multiIdxLe n (N + 1), ‖⟪b γ, v⟫_ℂ‖ ^ 2)
      ≤ ∑ γ ∈ multiIdxLe n (N + 1), (∑ k : Fin n, ‖w k‖ ^ 2) *
          ∑ k : Fin n, if γ k = 0 then 0
            else 2 * (γ k : ℝ) * |lam| * ‖c (shiftDown k γ)‖ ^ 2 :=
        Finset.sum_le_sum hcs_gamma
    _ = (∑ k : Fin n, ‖w k‖ ^ 2) *
          ∑ k : Fin n, ∑ γ ∈ multiIdxLe n (N + 1),
            if γ k = 0 then 0 else 2 * (γ k : ℝ) * |lam| * ‖c (shiftDown k γ)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (∑ k : Fin n, ‖w k‖ ^ 2) *
          (2 * ((N + n : ℕ) : ℝ) * |lam| * ∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hk_eq : ∀ k : Fin n,
            (∑ γ ∈ multiIdxLe n (N + 1),
              if γ k = 0 then 0 else 2 * (γ k : ℝ) * |lam| * ‖c (shiftDown k γ)‖ ^ 2) =
            ∑ α ∈ multiIdxLe n N, 2 * ((α k : ℝ) + 1) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 := fun k ↦ by
          have hinj : Set.InjOn (shiftUp k) (multiIdxLe n N) := fun α₁ _ α₂ _ h12 ↦ by
            calc α₁ = shiftDown k (shiftUp k α₁) := (shiftDown_shiftUp k α₁).symm
              _ = shiftDown k (shiftUp k α₂) := by rw [h12]
              _ = α₂ := shiftDown_shiftUp k α₂
          have hsub : (multiIdxLe n N).image (shiftUp k) ⊆ multiIdxLe n (N + 1) := by
            intro γ hγ
            rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
            rw [mem_multiIdxLe, sum_shiftUp]
            exact Nat.succ_le_succ (mem_multiIdxLe.mp hα)
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            have hne : shiftUp k α k ≠ 0 := by simp [shiftUp]
            have hval : (shiftUp k α k : ℝ) = (α k : ℝ) + 1 := by simp [shiftUp]
            simp only [hne, ↓reduceIte, shiftDown_shiftUp, hval, c, hα]
          · intro γ _ hnot
            by_cases hγk : γ k = 0
            · simp only [hγk, ↓reduceIte]
            · simp only [hγk, ↓reduceIte]
              have hc0 : c (shiftDown k γ) = 0 := by
                have hnot' : shiftDown k γ ∉ multiIdxLe n N := fun hmem ↦
                  hnot (Finset.mem_image.mpr ⟨shiftDown k γ, hmem,
                    shiftUp_shiftDown k (Nat.pos_of_ne_zero hγk)⟩)
                dsimp [c]
                simp only [hnot', ↓reduceIte]
              rw [hc0, norm_zero, sq, mul_zero, mul_zero]
        simp_rw [hk_eq]
        rw [Finset.sum_comm]
        calc (∑ α ∈ multiIdxLe n N, ∑ k : Fin n, 2 * ((α k : ℝ) + 1) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2)
            = ∑ α ∈ multiIdxLe n N,
                2 * (((∑ k : Fin n, α k : ℕ) + n : ℕ) : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              have hsum_k : (∑ k : Fin n, ((α k : ℝ) + 1)) =
                  (((∑ k : Fin n, α k : ℕ) + n : ℕ) : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                push_cast; ring
              calc (∑ k : Fin n, 2 * ((α k : ℝ) + 1) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2)
                  = (∑ k : Fin n, ((α k : ℝ) + 1)) * (2 * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
                _ = 2 * (((∑ k : Fin n, α k : ℕ) + n : ℕ) : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
                    rw [hsum_k]; ring
          _ ≤ ∑ α ∈ multiIdxLe n N, 2 * ((N + n : ℕ) : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
              refine Finset.sum_le_sum fun α hα ↦ ?_
              have hle : (∑ k : Fin n, α k) + n ≤ N + n :=
                Nat.add_le_add_right (mem_multiIdxLe.mp hα) n
              have hleR : (((∑ k : Fin n, α k) + n : ℕ) : ℝ) ≤ ((N + n : ℕ) : ℝ) :=
                Nat.cast_le.mpr hle
              gcongr
          _ = 2 * ((N + n : ℕ) : ℝ) * |lam| * ∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
              rw [← Finset.mul_sum]
    _ = 2 * ((N + n : ℕ) : ℝ) * |lam| * (∑ k : Fin n, ‖w k‖ ^ 2) *
          ∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2 := by ring

private lemma norm_lowerSum_sq_le {lam : ℝ} (hlam : lam ≠ 0) {n N : ℕ}
    (w : Fin n → ℂ) (F : bargmannSpace lam n) :
    ‖∑ k : Fin n, w k • ∑ α ∈ multiIdxLe n N,
      ⟪bargmannBasis lam hlam n α, F⟫_ℂ • bargmannLowerBasis lam hlam k α‖ ^ 2 ≤
      2 * (N : ℝ) * |lam| * (∑ k : Fin n, ‖w k‖ ^ 2) *
        ∑ α ∈ multiIdxLe n N, ‖⟪bargmannBasis lam hlam n α, F⟫_ℂ‖ ^ 2 := by
  let b := bargmannBasis lam hlam n
  let c : (Fin n → ℕ) → ℂ := fun α ↦ if α ∈ multiIdxLe n N then ⟪b α, F⟫_ℂ else 0
  let v : bargmannSpace lam n := ∑ k : Fin n, w k • ∑ α ∈ multiIdxLe n N,
    ⟪b α, F⟫_ℂ • bargmannLowerBasis lam hlam k α
  have hv_mem : v ∈ bargmannPolySubmodule lam hlam n N := by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ ?_)
    unfold bargmannLowerBasis
    split_ifs
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (bargmannBasis_mem_bargmannPolySubmodule hlam
        ((sum_shiftDown_le k α).trans (mem_multiIdxLe.mp hα)))
  rw [norm_sq_eq_sum_multiIdxLe_of_mem_bargmannPolySubmodule hlam hv_mem]
  have hinner_v : ∀ δ ∈ multiIdxLe n N,
      ⟪b δ, v⟫_ℂ = ∑ k : Fin n,
        w k * c (shiftUp k δ) * ((Real.sqrt (2 * ((δ k : ℝ) + 1) * |lam|) : ℝ) : ℂ) := by
    intro δ _
    dsimp only [v]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, inner_sum]
    let α₀ := shiftUp k δ
    by_cases hα₀ : α₀ ∈ multiIdxLe n N
    · rw [Finset.sum_eq_single α₀]
      · unfold bargmannLowerBasis
        have hne0 : α₀ k ≠ 0 := by simp [α₀, shiftUp]
        have hdown : shiftDown k α₀ = δ := shiftDown_shiftUp k δ
        have hval : (α₀ k : ℝ) = (δ k : ℝ) + 1 := by simp [α₀, shiftUp]
        have hc_eq : c (shiftUp k δ) = ⟪b α₀, F⟫_ℂ := by
          dsimp [c]; simp only [show shiftUp k δ = α₀ from rfl, hα₀, ↓reduceIte]
        have h1 : ⟪b δ, b δ⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 δ]; simp
        simp only [hne0, ↓reduceIte]
        rw [hdown, hval, inner_smul_right, inner_smul_right, h1, hc_eq]
        ring
      · intro α _ hα_ne
        unfold bargmannLowerBasis
        split_ifs with h0
        · simp
        · rw [inner_smul_right, inner_smul_right]
          have hne : δ ≠ shiftDown k α := by
            intro heq
            apply hα_ne
            calc α = shiftUp k (shiftDown k α) :=
                  (shiftUp_shiftDown k (Nat.pos_of_ne_zero h0)).symm
              _ = shiftUp k δ := by rw [heq]
          rw [b.orthonormal.2 hne, mul_zero, mul_zero]
      · intro hnot
        exact (hnot hα₀).elim
    · have h0 : (∑ α ∈ multiIdxLe n N,
          ⟪b δ, ⟪b α, F⟫_ℂ • bargmannLowerBasis lam hlam k α⟫_ℂ) = 0 := by
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        unfold bargmannLowerBasis
        split_ifs with hαk0
        · simp
        · rw [inner_smul_right, inner_smul_right]
          have hne : δ ≠ shiftDown k α := by
            intro heq
            apply hα₀
            have h1 : α₀ = α := by
              dsimp [α₀]; rw [heq, shiftUp_shiftDown k (Nat.pos_of_ne_zero hαk0)]
            rwa [h1]
          rw [b.orthonormal.2 hne, mul_zero, mul_zero]
      have hc0 : c (shiftUp k δ) = 0 := by
        dsimp [c]; simp only [show shiftUp k δ = α₀ from rfl, hα₀, ↓reduceIte]
      rw [h0, hc0]
      ring
  have hcs_delta : ∀ δ ∈ multiIdxLe n N,
      ‖⟪b δ, v⟫_ℂ‖ ^ 2 ≤ (∑ k : Fin n, ‖w k‖ ^ 2) *
        ∑ k : Fin n, 2 * ((δ k : ℝ) + 1) * |lam| * ‖c (shiftUp k δ)‖ ^ 2 := by
    intro δ hδ
    rw [hinner_v δ hδ]
    calc ‖∑ k : Fin n, w k * c (shiftUp k δ) *
            ((Real.sqrt (2 * ((δ k : ℝ) + 1) * |lam|) : ℝ) : ℂ)‖ ^ 2
        ≤ (∑ k : Fin n, ‖w k * c (shiftUp k δ) *
            ((Real.sqrt (2 * ((δ k : ℝ) + 1) * |lam|) : ℝ) : ℂ)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ k : Fin n, ‖w k‖ *
            (‖c (shiftUp k δ)‖ * Real.sqrt (2 * ((δ k : ℝ) + 1) * |lam|))) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_assoc]
      _ ≤ (∑ k : Fin n, ‖w k‖ ^ 2) *
            ∑ k : Fin n, (‖c (shiftUp k δ)‖ * Real.sqrt (2 * ((δ k : ℝ) + 1) * |lam|)) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ k : Fin n, ‖w k‖ ^ 2) *
            ∑ k : Fin n, 2 * ((δ k : ℝ) + 1) * |lam| * ‖c (shiftUp k δ)‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  calc (∑ δ ∈ multiIdxLe n N, ‖⟪b δ, v⟫_ℂ‖ ^ 2)
      ≤ ∑ δ ∈ multiIdxLe n N, (∑ k : Fin n, ‖w k‖ ^ 2) *
          ∑ k : Fin n, 2 * ((δ k : ℝ) + 1) * |lam| * ‖c (shiftUp k δ)‖ ^ 2 :=
        Finset.sum_le_sum hcs_delta
    _ = (∑ k : Fin n, ‖w k‖ ^ 2) * ∑ k : Fin n, ∑ δ ∈ multiIdxLe n N,
          2 * ((δ k : ℝ) + 1) * |lam| * ‖c (shiftUp k δ)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (∑ k : Fin n, ‖w k‖ ^ 2) *
          (2 * (N : ℝ) * |lam| * ∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hk_le : ∀ k : Fin n,
            (∑ δ ∈ multiIdxLe n N, 2 * ((δ k : ℝ) + 1) * |lam| * ‖c (shiftUp k δ)‖ ^ 2) ≤
            ∑ α ∈ multiIdxLe n N, 2 * (α k : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 := fun k ↦ by
          let S_pos := (multiIdxLe n N).filter (fun α ↦ 1 ≤ α k)
          have hinj : Set.InjOn (shiftDown k) S_pos := fun α₁ h₁ α₂ h₂ h12 ↦ by
            have h1k := (Finset.mem_filter.mp h₁).2
            have h2k := (Finset.mem_filter.mp h₂).2
            calc α₁ = shiftUp k (shiftDown k α₁) := (shiftUp_shiftDown k h1k).symm
              _ = shiftUp k (shiftDown k α₂) := by rw [h12]
              _ = α₂ := shiftUp_shiftDown k h2k
          have hsub : S_pos.image (shiftDown k) ⊆ multiIdxLe n N := by
            intro δ hδ
            rcases Finset.mem_image.mp hδ with ⟨α, hα, rfl⟩
            exact mem_multiIdxLe.mpr ((sum_shiftDown_le k α).trans
              (mem_multiIdxLe.mp (Finset.mem_filter.mp hα).1))
          have h_eq_im : (∑ δ ∈ multiIdxLe n N,
                2 * ((δ k : ℝ) + 1) * |lam| * ‖c (shiftUp k δ)‖ ^ 2) =
              ∑ δ ∈ S_pos.image (shiftDown k),
                2 * ((δ k : ℝ) + 1) * |lam| * ‖c (shiftUp k δ)‖ ^ 2 := by
            symm
            refine Finset.sum_subset hsub fun δ _ hnot ↦ ?_
            have hc0 : c (shiftUp k δ) = 0 := by
              have hnot' : shiftUp k δ ∉ multiIdxLe n N := fun hmem ↦
                hnot (Finset.mem_image.mpr ⟨shiftUp k δ,
                  Finset.mem_filter.mpr ⟨hmem, by simp [shiftUp]⟩, shiftDown_shiftUp k δ⟩)
              dsimp [c]
              simp only [hnot', ↓reduceIte]
            rw [hc0, norm_zero, sq, mul_zero, mul_zero]
          rw [h_eq_im, Finset.sum_image hinj]
          have hcongr : (∑ α ∈ S_pos,
                2 * (((shiftDown k α k : ℕ) : ℝ) + 1) * |lam| *
                  ‖c (shiftUp k (shiftDown k α))‖ ^ 2) =
              ∑ α ∈ S_pos, 2 * (α k : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            have hα1 := (Finset.mem_filter.mp hα).1
            have hα2 := (Finset.mem_filter.mp hα).2
            rw [shiftUp_shiftDown k hα2]
            have hval_nat : shiftDown k α k + 1 = α k := by
              simp only [shiftDown, Function.update_self]; omega
            have hval : ((shiftDown k α k : ℕ) : ℝ) + 1 = (α k : ℝ) := by exact_mod_cast hval_nat
            dsimp [c]
            simp only [hα1, ↓reduceIte, hval]
          rw [hcongr]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
        calc (∑ k : Fin n, ∑ δ ∈ multiIdxLe n N,
              2 * ((δ k : ℝ) + 1) * |lam| * ‖c (shiftUp k δ)‖ ^ 2)
            ≤ ∑ k : Fin n, ∑ α ∈ multiIdxLe n N, 2 * (α k : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hk_le k
          _ = ∑ α ∈ multiIdxLe n N, ∑ k : Fin n, 2 * (α k : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 :=
              Finset.sum_comm
          _ = ∑ α ∈ multiIdxLe n N,
                2 * ((∑ k : Fin n, α k : ℕ) : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              calc (∑ k : Fin n, 2 * (α k : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2)
                  = (∑ k : Fin n, (α k : ℝ)) * (2 * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
                _ = 2 * ((∑ k : Fin n, α k : ℕ) : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
                    push_cast; ring
          _ ≤ ∑ α ∈ multiIdxLe n N, 2 * (N : ℝ) * |lam| * ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
              refine Finset.sum_le_sum fun α hα ↦ ?_
              have hleR : ((∑ k : Fin n, α k : ℕ) : ℝ) ≤ (N : ℝ) :=
                Nat.cast_le.mpr (mem_multiIdxLe.mp hα)
              gcongr
          _ = 2 * (N : ℝ) * |lam| * ∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
              rw [← Finset.mul_sum]
    _ = 2 * (N : ℝ) * |lam| * (∑ k : Fin n, ‖w k‖ ^ 2) *
          ∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2 := by ring

/-- Degree-$N$ norm bound for the horizontal generator $A_\lambda(z)$:
$\|A_\lambda(z) F\| \le 2\sqrt{(2N + n)|\lambda|}\,\|z\|\,\|F\|$ for every
$F \in \mathcal{H}_{|\lambda|}$ (and in particular on $\mathcal{H}_{|\lambda|}^N$). -/
theorem norm_bargmannGeneratorOn_le {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (N : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) (F : bargmannSpace lam n) :
    ‖bargmannGeneratorOn lam hlam N z F‖ ≤
      2 * Real.sqrt (((2 * N + n : ℕ) : ℝ) * |lam|) * ‖z‖ * ‖F‖ := by
  let b := bargmannBasis lam hlam n
  have hsum_parseval : (∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2) ≤ ‖F‖ ^ 2 := by
    have hhas := b.hasSum_inner_mul_inner F F
    have hre := Complex.reCLM.hasSum hhas
    have hfn : (fun α : Fin n → ℕ ↦ Complex.reCLM (⟪F, b α⟫_ℂ * ⟪b α, F⟫_ℂ)) =
        fun α ↦ ‖⟪b α, F⟫_ℂ‖ ^ 2 := by
      ext α
      rw [Complex.reCLM_apply, ← inner_conj_symm F (b α), Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hval : Complex.reCLM ⟪F, F⟫_ℂ = ‖F‖ ^ 2 := by
      rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      change ((‖F‖ : ℂ) ^ 2).re = ‖F‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hfn, hval] at hre
    exact sum_le_hasSum (multiIdxLe n N) (fun _ _ ↦ sq_nonneg _) hre
  have hz_sq : (∑ k : Fin n, ‖z k‖ ^ 2) = ‖z‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq z).symm
  have hsplit : bargmannGeneratorOn lam hlam N z F =
      (∑ k : Fin n, (-(z k)) • ∑ α ∈ multiIdxLe n N,
        ⟪b α, F⟫_ℂ • bargmannCreateVec lam hlam k α) +
      (∑ k : Fin n, conj (z k) • ∑ α ∈ multiIdxLe n N,
        ⟪b α, F⟫_ℂ • bargmannAnnihilateVec lam hlam k α) := by
    rw [bargmannGeneratorOn_def, sum_apply]
    simp_rw [add_apply]
    rw [Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · rw [smul_apply, bargmannCreateOn, sum_apply]
      rfl
    · rw [smul_apply, bargmannAnnihilateOn, sum_apply]
      rfl
  have hw_neg : (∑ k : Fin n, ‖-(z k)‖ ^ 2) = ‖z‖ ^ 2 := by simp [hz_sq]
  have hw_conj : (∑ k : Fin n, ‖conj (z k)‖ ^ 2) = ‖z‖ ^ 2 := by simp [hz_sq]
  have hsqrt_sum : Real.sqrt (2 * ((N + n : ℕ) : ℝ)) + Real.sqrt (2 * (N : ℝ)) ≤
      2 * Real.sqrt ((2 * N + n : ℕ) : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hcs : (Real.sqrt (2 * ((N + n : ℕ) : ℝ)) + Real.sqrt (2 * (N : ℝ))) ^ 2 ≤
        2 * (Real.sqrt (2 * ((N + n : ℕ) : ℝ)) ^ 2 + Real.sqrt (2 * (N : ℝ)) ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt (2 * ((N + n : ℕ) : ℝ)) - Real.sqrt (2 * (N : ℝ)))]
    refine hcs.trans_eq ?_
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    push_cast; ring
  rw [hsplit]
  by_cases hpos : 0 < lam
  · have hc_eq : ∀ (k : Fin n) α,
        bargmannCreateVec lam hlam k α = bargmannRaiseBasis lam hlam k α :=
      fun k α ↦ by simp [bargmannCreateVec, hpos]
    have ha_eq : ∀ (k : Fin n) α,
        bargmannAnnihilateVec lam hlam k α = bargmannLowerBasis lam hlam k α :=
      fun k α ↦ by simp [bargmannAnnihilateVec, hpos]
    simp_rw [hc_eq, ha_eq]
    have h1 := Real.sqrt_le_sqrt (norm_raiseSum_sq_le (N := N) hlam (fun k ↦ -(z k)) F)
    have h2 := Real.sqrt_le_sqrt (norm_lowerSum_sq_le (N := N) hlam (fun k ↦ conj (z k)) F)
    rw [Real.sqrt_sq (norm_nonneg _), hw_neg] at h1
    rw [Real.sqrt_sq (norm_nonneg _), hw_conj] at h2
    have h1' : ‖∑ k : Fin n, (-(z k)) • ∑ α ∈ multiIdxLe n N,
          ⟪b α, F⟫_ℂ • bargmannRaiseBasis lam hlam k α‖ ≤
        Real.sqrt (2 * ((N + n : ℕ) : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ := by
      refine h1.trans ?_
      have hle : 2 * ((N + n : ℕ) : ℝ) * |lam| * ‖z‖ ^ 2 *
            (∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2) ≤
          (Real.sqrt (2 * ((N + n : ℕ) : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left hsum_parseval (by positivity)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    have h2' : ‖∑ k : Fin n, conj (z k) • ∑ α ∈ multiIdxLe n N,
          ⟪b α, F⟫_ℂ • bargmannLowerBasis lam hlam k α‖ ≤
        Real.sqrt (2 * (N : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ := by
      refine h2.trans ?_
      have hle : 2 * (N : ℝ) * |lam| * ‖z‖ ^ 2 *
            (∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2) ≤
          (Real.sqrt (2 * (N : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left hsum_parseval (by positivity)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * ((N + n : ℕ) : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ +
            Real.sqrt (2 * (N : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ := add_le_add h1' h2'
      _ = (Real.sqrt (2 * ((N + n : ℕ) : ℝ)) + Real.sqrt (2 * (N : ℝ))) *
            Real.sqrt |lam| * ‖z‖ * ‖F‖ := by ring
      _ ≤ (2 * Real.sqrt ((2 * N + n : ℕ) : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ := by gcongr
      _ = 2 * Real.sqrt (((2 * N + n : ℕ) : ℝ) * |lam|) * ‖z‖ * ‖F‖ := by
          rw [mul_assoc 2, ← Real.sqrt_mul (by positivity)]
  · have hc_eq : ∀ (k : Fin n) α,
        bargmannCreateVec lam hlam k α = bargmannLowerBasis lam hlam k α :=
      fun k α ↦ by simp [bargmannCreateVec, hpos]
    have ha_eq : ∀ (k : Fin n) α,
        bargmannAnnihilateVec lam hlam k α = bargmannRaiseBasis lam hlam k α :=
      fun k α ↦ by simp [bargmannAnnihilateVec, hpos]
    simp_rw [hc_eq, ha_eq]
    have h1 := Real.sqrt_le_sqrt (norm_lowerSum_sq_le (N := N) hlam (fun k ↦ -(z k)) F)
    have h2 := Real.sqrt_le_sqrt (norm_raiseSum_sq_le (N := N) hlam (fun k ↦ conj (z k)) F)
    rw [Real.sqrt_sq (norm_nonneg _), hw_neg] at h1
    rw [Real.sqrt_sq (norm_nonneg _), hw_conj] at h2
    have h1' : ‖∑ k : Fin n, (-(z k)) • ∑ α ∈ multiIdxLe n N,
          ⟪b α, F⟫_ℂ • bargmannLowerBasis lam hlam k α‖ ≤
        Real.sqrt (2 * (N : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ := by
      refine h1.trans ?_
      have hle : 2 * (N : ℝ) * |lam| * ‖z‖ ^ 2 *
            (∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2) ≤
          (Real.sqrt (2 * (N : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left hsum_parseval (by positivity)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    have h2' : ‖∑ k : Fin n, conj (z k) • ∑ α ∈ multiIdxLe n N,
          ⟪b α, F⟫_ℂ • bargmannRaiseBasis lam hlam k α‖ ≤
        Real.sqrt (2 * ((N + n : ℕ) : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ := by
      refine h2.trans ?_
      have hle : 2 * ((N + n : ℕ) : ℝ) * |lam| * ‖z‖ ^ 2 *
            (∑ α ∈ multiIdxLe n N, ‖⟪b α, F⟫_ℂ‖ ^ 2) ≤
          (Real.sqrt (2 * ((N + n : ℕ) : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left hsum_parseval (by positivity)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * (N : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ +
            Real.sqrt (2 * ((N + n : ℕ) : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ := add_le_add h1' h2'
      _ = (Real.sqrt (2 * ((N + n : ℕ) : ℝ)) + Real.sqrt (2 * (N : ℝ))) *
            Real.sqrt |lam| * ‖z‖ * ‖F‖ := by ring
      _ ≤ (2 * Real.sqrt ((2 * N + n : ℕ) : ℝ)) * Real.sqrt |lam| * ‖z‖ * ‖F‖ := by gcongr
      _ = 2 * Real.sqrt (((2 * N + n : ℕ) : ℝ) * |lam|) * ‖z‖ * ‖F‖ := by
          rw [mul_assoc 2, ← Real.sqrt_mul (by positivity)]

/-- Iterated action $A_\lambda(z)^\ell F_{\alpha, |\lambda|} \in
\mathcal{H}_{|\lambda|}^{|\alpha| + \ell}$ defined recursively by `bargmannGeneratorOn`. -/
def bargmannGeneratorIter (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (z : EuclideanSpace ℂ (Fin n))
    (α : Fin n → ℕ) : ℕ → bargmannSpace lam n
  | 0 => bargmannBasis lam hlam n α
  | ℓ + 1 => bargmannGeneratorOn lam hlam ((∑ k : Fin n, α k) + ℓ) z
      (bargmannGeneratorIter lam hlam z α ℓ)

@[simp]
theorem bargmannGeneratorIter_zero (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    bargmannGeneratorIter lam hlam z α 0 = bargmannBasis lam hlam n α := by rfl

@[simp]
theorem bargmannGeneratorIter_succ (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) (ℓ : ℕ) :
    bargmannGeneratorIter lam hlam z α (ℓ + 1) =
      bargmannGeneratorOn lam hlam ((∑ k : Fin n, α k) + ℓ) z
        (bargmannGeneratorIter lam hlam z α ℓ) := by rfl

/-- `bargmannGeneratorIter lam hlam z α ℓ` belongs to
$\mathcal{H}_{|\lambda|}^{|\alpha| + \ell}$. -/
theorem bargmannGeneratorIter_mem (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    ∀ ℓ : ℕ, bargmannGeneratorIter lam hlam z α ℓ ∈
      bargmannPolySubmodule lam hlam n ((∑ k : Fin n, α k) + ℓ)
  | 0 => by simpa using bargmannBasis_mem_bargmannPolySubmodule hlam le_rfl
  | ℓ + 1 => by
      rw [bargmannGeneratorIter_succ, ← Nat.add_assoc]
      exact bargmannGeneratorOn_mem hlam _ z _

/-- Explicit inductive norm bound on $A_\lambda(z)^\ell F_{\alpha, |\lambda|}$ when $n \ge 1$:
$\|A_\lambda(z)^\ell F_{\alpha, |\lambda|}\| \le
(2\sqrt{2\ell + 1})^\ell\,((2|\alpha| + n)|\lambda|)^{\ell / 2}\,\|z\|^\ell$. -/
theorem norm_bargmannGeneratorIter_le {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) (α : Fin n → ℕ) :
    ∀ ℓ : ℕ, ‖bargmannGeneratorIter lam hlam z α ℓ‖ ≤
      (2 * Real.sqrt (2 * (ℓ : ℝ) + 1)) ^ ℓ *
        (((2 * ∑ k : Fin n, α k + n : ℕ) : ℝ) * |lam|) ^ ((ℓ : ℝ) / 2) * ‖z‖ ^ ℓ
  | 0 => by simp [(bargmannBasis lam hlam n).orthonormal.1 α]
  | ℓ + 1 => by
      have ih := norm_bargmannGeneratorIter_le hlam hn z α ℓ
      rw [bargmannGeneratorIter_succ]
      have hstep := norm_bargmannGeneratorOn_le hlam ((∑ k : Fin n, α k) + ℓ) z
        (bargmannGeneratorIter lam hlam z α ℓ)
      have hdeg_nat : 2 * ((∑ k : Fin n, α k) + ℓ) + n ≤
          (2 * ℓ + 1) * (2 * ∑ k : Fin n, α k + n) := by
        set S := ∑ k : Fin n, α k
        nlinarith
      have hdeg_le : ((2 * ((∑ k : Fin n, α k) + ℓ) + n : ℕ) : ℝ) ≤
          (2 * (ℓ : ℝ) + 1) * ((2 * ∑ k : Fin n, α k + n : ℕ) : ℝ) := by
        exact_mod_cast hdeg_nat
      set B : ℝ := ((2 * ∑ k : Fin n, α k + n : ℕ) : ℝ) * |lam|
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      have hsqrt_le : Real.sqrt (((2 * ((∑ k : Fin n, α k) + ℓ) + n : ℕ) : ℝ) * |lam|) ≤
          Real.sqrt (2 * (ℓ : ℝ) + 1) * B ^ ((1 : ℝ) / 2) := by
        have hmul : ((2 * ((∑ k : Fin n, α k) + ℓ) + n : ℕ) : ℝ) * |lam| ≤
            (2 * (ℓ : ℝ) + 1) * B := by
          dsimp [B]
          exact (mul_le_mul_of_nonneg_right hdeg_le (abs_nonneg lam)).trans_eq (mul_assoc _ _ _)
        calc Real.sqrt (((2 * ((∑ k : Fin n, α k) + ℓ) + n : ℕ) : ℝ) * |lam|)
            ≤ Real.sqrt ((2 * (ℓ : ℝ) + 1) * B) := Real.sqrt_le_sqrt hmul
          _ = Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt B := Real.sqrt_mul (by positivity) B
          _ = Real.sqrt (2 * (ℓ : ℝ) + 1) * B ^ ((1 : ℝ) / 2) := by rw [← Real.sqrt_eq_rpow]
      have hbase_mono : (2 * Real.sqrt (2 * (ℓ : ℝ) + 1)) ^ ℓ ≤
          (2 * Real.sqrt (2 * ((ℓ + 1 : ℕ) : ℝ) + 1)) ^ ℓ := by
        refine pow_le_pow_left₀ (by positivity) ?_ ℓ
        gcongr
        linarith
      have hrpow_add : B ^ ((1 : ℝ) / 2) * B ^ ((ℓ : ℝ) / 2) = B ^ (((ℓ + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add_of_nonneg hB_nn (by positivity) (by positivity)]
        congr 1; push_cast; ring
      calc ‖bargmannGeneratorOn lam hlam ((∑ k : Fin n, α k) + ℓ) z
              (bargmannGeneratorIter lam hlam z α ℓ)‖
          ≤ 2 * Real.sqrt (((2 * ((∑ k : Fin n, α k) + ℓ) + n : ℕ) : ℝ) * |lam|) * ‖z‖ *
              ‖bargmannGeneratorIter lam hlam z α ℓ‖ := hstep
        _ ≤ 2 * (Real.sqrt (2 * (ℓ : ℝ) + 1) * B ^ ((1 : ℝ) / 2)) * ‖z‖ *
              ((2 * Real.sqrt (2 * ((ℓ + 1 : ℕ) : ℝ) + 1)) ^ ℓ * B ^ ((ℓ : ℝ) / 2) * ‖z‖ ^ ℓ) := by
            have ih' : ‖bargmannGeneratorIter lam hlam z α ℓ‖ ≤
                (2 * Real.sqrt (2 * ((ℓ + 1 : ℕ) : ℝ) + 1)) ^ ℓ * B ^ ((ℓ : ℝ) / 2) * ‖z‖ ^ ℓ :=
              ih.trans (by gcongr)
            gcongr
        _ ≤ 2 * (Real.sqrt (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * B ^ ((1 : ℝ) / 2)) * ‖z‖ *
              ((2 * Real.sqrt (2 * ((ℓ + 1 : ℕ) : ℝ) + 1)) ^ ℓ * B ^ ((ℓ : ℝ) / 2) * ‖z‖ ^ ℓ) := by
            gcongr
            linarith
        _ = (2 * Real.sqrt (2 * ((ℓ + 1 : ℕ) : ℝ) + 1)) ^ (ℓ + 1) *
              (B ^ ((1 : ℝ) / 2) * B ^ ((ℓ : ℝ) / 2)) * ‖z‖ ^ (ℓ + 1) := by
            rw [pow_succ, pow_succ]; ring
        _ = (2 * Real.sqrt (2 * ((ℓ + 1 : ℕ) : ℝ) + 1)) ^ (ℓ + 1) *
              B ^ (((ℓ + 1 : ℕ) : ℝ) / 2) * ‖z‖ ^ (ℓ + 1) := by
            rw [hrpow_add]

end LadderOperators

end PaperLib.CRHeisenberg
