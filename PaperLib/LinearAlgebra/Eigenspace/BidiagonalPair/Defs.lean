module

public import PaperLib.LinearAlgebra.LeonardPair.SimpleSpectrum

/-!
# Bidiagonal Pairs, Bidiagonal Triples, and Reduced Eigenvalue Orderings

Core definitions and foundational properties for bidiagonal pairs and bidiagonal triples over an
arbitrary field $K$, together with subspace boundary indexing (`subAt`), eigenspace orderings,
commutator raising/lowering lemmas, and affine-equivalence / $1$-recurrence infrastructure.

## Main declarations

- `PaperLib.Module.End.subAt`: boundary-safe $\mathbb{Z}$-indexed wrapper around
  `W : Fin (d + 1) → Submodule K V` returning `⊥` outside `0 ≤ k ≤ d`.
- `PaperLib.Module.End.IsDecomposition`: direct-sum decomposition of `V` into nonzero subspaces.
- `PaperLib.Module.End.IsEigenspaceOrdering`: injective eigenvalue ordering of the eigenspaces of an
  endomorphism spanning `V`.
- `PaperLib.Module.End.lie_mem_subAt_succ_of_mapsTo`, `PaperLib.Module.End.pow_lie_mem_subAt_add`,
  `PaperLib.Module.End.lie_mem_subAt_pred_of_mapsTo`, `PaperLib.Module.End.pow_lie_mem_subAt_sub`:
  commutator raising and lowering lemmas.
- `PaperLib.Module.End.IsBidiagonalPairOrdering`, `PaperLib.Module.End.FormsBidiagonalPair`:
  bidiagonal pair orderings and bidiagonal pairs.
- `PaperLib.Module.End.IsBidiagonalTripleOrdering`, `PaperLib.Module.End.FormsBidiagonalTriple`:
  bidiagonal triple orderings and bidiagonal triples, with cyclic shifts and induced BD pairs.
- `PaperLib.Module.End.IsAffineEquivSeq`, `PaperLib.Module.End.IsAffineEquiv`,
  `PaperLib.Module.End.IsOneRecurrentSeq`,
  `PaperLib.Module.End.reducedEigenval`, `PaperLib.Module.End.revReducedEigenval`,
  `PaperLib.Module.End.IsReducedBidiagonalPair`, `PaperLib.Module.End.IsReducedBidiagonalTriple`.
-/

public section

namespace PaperLib.Module.End

open _root_.Module (End)
open _root_.Module.End

section SubAt

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Boundary-safe $\mathbb{Z}$-indexed lookup into a finite family of submodules
`W : Fin (d + 1) → Submodule K V`, returning `⊥` when `k < 0` or `d < k`. -/
@[expose] def subAt {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) : Submodule K V :=
  if _h : 0 ≤ k ∧ k ≤ d then W ⟨k.toNat, by omega⟩ else ⊥

/-- Definitional expansion of `PaperLib.Module.End.subAt`. -/
theorem subAt_def {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) :
    subAt W k = if _h : 0 ≤ k ∧ k ≤ d then W ⟨k.toNat, by omega⟩ else ⊥ :=
  rfl

@[simp]
theorem subAt_natCast {d : ℕ} (W : Fin (d + 1) → Submodule K V) {n : ℕ} (hn : n ≤ d) :
    subAt W (n : ℤ) = W ⟨n, Nat.lt_succ_of_le hn⟩ := by
  rw [subAt_def]
  split_ifs with h
  · simp
  · exact absurd ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr hn⟩ h

@[simp]
theorem subAt_ofNat {d : ℕ} (W : Fin (d + 1) → Submodule K V) (n : ℕ) (hn : n ≤ d) :
    subAt W (ofNat(n) : ℤ) = W ⟨ofNat(n), Nat.lt_succ_of_le hn⟩ :=
  subAt_natCast W hn

/-- `subAt` at `-1` evaluates to `⊥` (subsumed by `subAt_lt_zero` for `simp`). -/
theorem subAt_neg_one {d : ℕ} (W : Fin (d + 1) → Submodule K V) :
    subAt W (-1) = ⊥ := by
  rw [subAt_def]
  split_ifs with h
  · omega
  · rfl

/-- `subAt` at `(d : ℤ) + 1` evaluates to `⊥` (subsumed by `subAt_gt` for `simp`). -/
theorem subAt_succ_last {d : ℕ} (W : Fin (d + 1) → Submodule K V) :
    subAt W ((d : ℤ) + 1) = ⊥ := by
  rw [subAt_def]
  split_ifs with h
  · omega
  · rfl

@[simp]
theorem subAt_lt_zero {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ} (hk : k < 0) :
    subAt W k = ⊥ := by
  rw [subAt_def]
  split_ifs with h
  · omega
  · rfl

@[simp]
theorem subAt_gt {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ} (hk : (d : ℤ) < k) :
    subAt W k = ⊥ := by
  rw [subAt_def]
  split_ifs with h
  · omega
  · rfl

/-- Evaluating `subAt` at a `Fin (d + 1)` index returns the corresponding submodule `W i`. -/
theorem subAt_fin {d : ℕ} (W : Fin (d + 1) → Submodule K V) (i : Fin (d + 1)) :
    subAt W (i : ℤ) = W i := by
  simpa using subAt_natCast W (Nat.le_of_lt_succ i.isLt)

/-- Reversing the indexing of `W` reflects `subAt` across `d`. -/
theorem subAt_comp_rev {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) :
    subAt (fun i ↦ W (Fin.rev i)) k = subAt W ((d : ℤ) - k) := by
  rw [subAt_def, subAt_def]
  split_ifs with h₁ h₂ h₂
  · congr 1
    ext
    simp [Fin.val_rev]
    omega
  · omega
  · omega
  · rfl

end SubAt

section DecompositionAndEigenspaceOrdering

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A finite sequence `W : Fin (d + 1) → Submodule K V` is a *decomposition* of `V` when every
summand `W i` is nonzero and `V` is the internal direct sum of the `W i`. -/
@[expose] def IsDecomposition {d : ℕ} (W : Fin (d + 1) → Submodule K V) : Prop :=
  (∀ i, W i ≠ ⊥) ∧ DirectSum.IsInternal W

/-- Definitional characterization of `PaperLib.Module.End.IsDecomposition`. -/
theorem isDecomposition_def {d : ℕ} (W : Fin (d + 1) → Submodule K V) :
    IsDecomposition W ↔ (∀ i, W i ≠ ⊥) ∧ DirectSum.IsInternal W :=
  Iff.rfl

/-- Pointwise characterization of `PaperLib.Module.End.IsDecomposition`. -/
@[grind =]
theorem isDecomposition_iff {d : ℕ} {W : Fin (d + 1) → Submodule K V} :
    IsDecomposition W ↔ (∀ i, W i ≠ ⊥) ∧ DirectSum.IsInternal W :=
  Iff.rfl

/-- Each piece of a decomposition is nonzero. -/
theorem IsDecomposition.ne_bot {d : ℕ} {W : Fin (d + 1) → Submodule K V}
    (hW : IsDecomposition W) (i : Fin (d + 1)) : W i ≠ ⊥ :=
  hW.1 i

/-- A decomposition is an internal direct sum. -/
theorem IsDecomposition.isInternal {d : ℕ} {W : Fin (d + 1) → Submodule K V}
    (hW : IsDecomposition W) : DirectSum.IsInternal W :=
  hW.2

/-- The supremum of the pieces of a decomposition is `⊤`. -/
theorem IsDecomposition.iSup_eq_top {d : ℕ} {W : Fin (d + 1) → Submodule K V}
    (hW : IsDecomposition W) : ⨆ i, W i = ⊤ :=
  hW.2.submodule_iSup_eq_top

/-- The pieces of a decomposition are supremum-independent. -/
theorem IsDecomposition.iSupIndep {d : ℕ} {W : Fin (d + 1) → Submodule K V}
    (hW : IsDecomposition W) : iSupIndep W :=
  hW.2.submodule_iSupIndep

/-- Any space admitting a decomposition is nontrivial. -/
theorem IsDecomposition.nontrivial {d : ℕ} {W : Fin (d + 1) → Submodule K V}
    (hW : IsDecomposition W) : Nontrivial V := by
  obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hW.ne_bot 0)
  exact ⟨⟨v, 0, hv0⟩⟩

/-- `(W, θ)` is an *eigenspace ordering* of an endomorphism `A : Module.End K V` when `θ` is
injective, each `W i` equals `A.eigenspace (θ i)` and is nonzero, and `⨆ i, W i = ⊤`. -/
@[expose] def IsEigenspaceOrdering (A : Module.End K V) {d : ℕ}
    (W : Fin (d + 1) → Submodule K V) (θ : Fin (d + 1) → K) : Prop :=
  Function.Injective θ ∧ (∀ i, W i = A.eigenspace (θ i)) ∧ (∀ i, W i ≠ ⊥) ∧ ⨆ i, W i = ⊤

/-- Definitional characterization of `PaperLib.Module.End.IsEigenspaceOrdering`. -/
theorem isEigenspaceOrdering_def (A : Module.End K V) {d : ℕ}
    (W : Fin (d + 1) → Submodule K V) (θ : Fin (d + 1) → K) :
    IsEigenspaceOrdering A W θ ↔
      Function.Injective θ ∧ (∀ i, W i = A.eigenspace (θ i)) ∧ (∀ i, W i ≠ ⊥) ∧ ⨆ i, W i = ⊤ :=
  Iff.rfl

/-- Pointwise characterization of `PaperLib.Module.End.IsEigenspaceOrdering`. -/
@[grind =]
theorem isEigenspaceOrdering_iff {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K} :
    IsEigenspaceOrdering A W θ ↔
      Function.Injective θ ∧ (∀ i, W i = A.eigenspace (θ i)) ∧ (∀ i, W i ≠ ⊥) ∧ ⨆ i, W i = ⊤ :=
  Iff.rfl

/-- Every eigenspace ordering yields a direct-sum decomposition of `V`. -/
theorem IsEigenspaceOrdering.isDecomposition {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) : IsDecomposition W := by
  refine ⟨h.2.2.1, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ h.2.2.2⟩
  have hW : W = fun i ↦ A.eigenspace (θ i) := funext h.2.1
  rw [hW]
  exact (A.eigenspaces_iSupIndep).comp h.1

/-- Any space admitting an eigenspace ordering is nontrivial. -/
theorem IsEigenspaceOrdering.nontrivial {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) : Nontrivial V :=
  h.isDecomposition.nontrivial

/-- Any vector `v ∈ W i` is an `θ i`-eigenvector (or zero) of `A`. -/
theorem IsEigenspaceOrdering.apply_mem {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) {i : Fin (d + 1)} {v : V} (hv : v ∈ W i) :
    A v = θ i • v := by
  rw [h.2.1 i, mem_eigenspace_iff] at hv
  exact hv

/-- The eigenvalue sequence `θ` of an eigenspace ordering is uniquely determined by `A` and `W`. -/
theorem IsEigenspaceOrdering.eigenval_unique {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) (h' : IsEigenspaceOrdering A W θ') :
    θ = θ' := by
  ext i
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.2.2.1 i)
  have h1 : A v = θ i • v := h.apply_mem hv
  have h2 : A v = θ' i • v := h'.apply_mem hv
  have hsub : (θ i - θ' i) • v = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)

/-- If `v ∈ W i` is nonzero and `A v = μ • v`, then `μ = θ i`. -/
theorem IsEigenspaceOrdering.eigenval_eq_of_mem_ne_zero {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) {i : Fin (d + 1)} {v : V} (hv : v ∈ W i)
    (hv0 : v ≠ 0) {μ : K} (hμ : A v = μ • v) : μ = θ i := by
  have hsub : (μ - θ i) • v = 0 := by rw [sub_smul, ← hμ, ← h.apply_mem hv, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)

/-- Every eigenvalue of `A` appears uniquely in `θ`. -/
theorem IsEigenspaceOrdering.existsUnique_eigenval {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) {μ : K} (hμ : A.HasEigenvalue μ) :
    ∃! i : Fin (d + 1), θ i = μ := by
  classical
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have hmem : v ∈ A.eigenspace μ := hv
  have happly : ∀ (p : Polynomial K) (w : V) (c : K), A w = c • w →
      (Polynomial.aeval A p) w = p.eval c • w := by
    intro p w c hwc
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, Polynomial.eval_add, add_smul, ihp, ihq]
    | monomial m a =>
      have hpow : (A ^ m) w = c ^ m • w := by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hwc, smul_smul, pow_succ]
      simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, _root_.Module.algebraMap_end_apply,
        hpow, smul_smul, mul_comm]
  let p : Polynomial K := ∏ i : Fin (d + 1), (Polynomial.X - Polynomial.C (θ i))
  have hker : ∀ j : Fin (d + 1), W j ≤ LinearMap.ker (Polynomial.aeval A p) := by
    intro j w hw
    rw [LinearMap.mem_ker]
    have hp : p = (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (θ i))) *
        (Polynomial.X - Polynomial.C (θ j)) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
    rw [hp, map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, _root_.Module.algebraMap_end_apply, h.apply_mem hw, sub_self, map_zero]
  have htop : LinearMap.ker (Polynomial.aeval A p) = ⊤ :=
    top_unique (h.2.2.2 ▸ iSup_le hker)
  have hvzero : (Polynomial.aeval A p) v = 0 := by
    rw [← LinearMap.mem_ker, htop]
    exact Submodule.mem_top
  rw [happly p v μ (mem_eigenspace_iff.mp hmem)] at hvzero
  have hprod0 : p.eval μ = 0 := (smul_eq_zero.mp hvzero).resolve_right hv0
  simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hprod0
  obtain ⟨i, hi⟩ := hprod0
  exact ⟨i, (sub_eq_zero.mp hi).symm, fun j hj ↦ h.1 (hj.trans (sub_eq_zero.mp hi))⟩

/-- `μ` is an eigenvalue of `A` if and only if `μ` lies in the range of `θ`. -/
theorem IsEigenspaceOrdering.hasEigenvalue_iff {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) {μ : K} :
    A.HasEigenvalue μ ↔ ∃ i : Fin (d + 1), θ i = μ := by
  constructor
  · intro hμ
    obtain ⟨i, hi, _⟩ := h.existsUnique_eigenval hμ
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    change A.eigenspace (θ i) ≠ ⊥
    rw [← h.2.1 i]
    exact h.2.2.1 i

/-- Reversing the index order preserves `IsEigenspaceOrdering`. -/
theorem IsEigenspaceOrdering.reverse {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) :
    IsEigenspaceOrdering A (fun i ↦ W (Fin.rev i)) (fun i ↦ θ (Fin.rev i)) := by
  refine ⟨h.1.comp Fin.rev_injective, fun i ↦ h.2.1 (Fin.rev i),
    fun i ↦ h.2.2.1 (Fin.rev i), ?_⟩
  rw [← h.2.2.2]
  exact Fin.rev_surjective.iSup_comp W

/-- An affine shift `r • A + s • 1` (`r ≠ 0`) shares the eigenspaces `W` with shifted
eigenvalues `fun i ↦ r * θ i + s`. -/
theorem IsEigenspaceOrdering.affineShift {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) {r s : K} (hr : r ≠ 0) :
    IsEigenspaceOrdering (r • A + s • 1) W (fun i ↦ r * θ i + s) := by
  refine ⟨fun i j hij ↦ h.1 ?_, fun i ↦ ?_, h.2.2.1, h.2.2.2⟩
  · exact mul_left_cancel₀ hr (add_right_cancel hij)
  · rw [h.2.1 i]
    ext v
    simp only [mem_eigenspace_iff, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, add_smul, mul_smul]
    constructor
    · intro hv
      rw [hv]
    · intro hv
      have h0 : r • (A v - θ i • v) = 0 := by
        rw [smul_sub]
        exact sub_eq_zero.mpr (add_right_cancel hv)
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hr)

/-- Negating `A` negates the eigenvalues while keeping the same eigenspace ordering `W`. -/
theorem IsEigenspaceOrdering.neg {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) :
    IsEigenspaceOrdering (-A) W (fun i ↦ -θ i) := by
  have hshift := h.affineShift (r := (-1 : K)) (s := 0) (neg_ne_zero.mpr one_ne_zero)
  simpa using hshift

end DecompositionAndEigenspaceOrdering

section CommutatorRaisingLowering

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Commutator raising lemma: if `(W, θ)` is an eigenspace ordering of `Y` and `X` maps each
`W j` into `W j ⊔ subAt W ((j : ℤ) + 1)`, then `[X, Y] = X * Y - Y * X` maps `W i` into
`subAt W ((i : ℤ) + 1)`. -/
theorem lie_mem_subAt_succ_of_mapsTo {d : ℕ} {X Y : Module.End K V}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (hY : IsEigenspaceOrdering Y W θ)
    (hXY : ∀ j : Fin (d + 1), (W j).map X ≤ W j ⊔ subAt W ((j : ℤ) + 1))
    (i : Fin (d + 1)) :
    (W i).map (X * Y - Y * X) ≤ subAt W ((i : ℤ) + 1) := by
  rintro _ ⟨v, hv, rfl⟩
  have hXv : X v ∈ W i ⊔ subAt W ((i : ℤ) + 1) := hXY i (Submodule.mem_map_of_mem hv)
  rcases Submodule.mem_sup.mp hXv with ⟨w₀, hw₀, w₁, hw₁, hsum⟩
  have hYv : Y v = θ i • v := hY.apply_mem hv
  have hYw₀ : Y w₀ = θ i • w₀ := hY.apply_mem hw₀
  have hYw₁ : Y w₁ ∈ subAt W ((i : ℤ) + 1) := by
    by_cases hi : (i : ℕ) < d
    · have hle : (i : ℕ) + 1 ≤ d := hi
      have hsub : subAt W ((i : ℤ) + 1) = W ⟨(i : ℕ) + 1, by omega⟩ := by
        simpa [Nat.cast_add, Nat.cast_one] using subAt_natCast W hle
      rw [hsub] at hw₁ ⊢
      rw [hY.apply_mem hw₁]
      exact Submodule.smul_mem _ _ hw₁
    · have hieq : (i : ℕ) = d := by omega
      have hsub : subAt W ((i : ℤ) + 1) = ⊥ := by simp [hieq]
      rw [hsub] at hw₁ ⊢
      rw [Submodule.mem_bot] at hw₁
      rw [hw₁, map_zero]
      exact Submodule.zero_mem _
  have hcalc : (X * Y - Y * X) v = θ i • w₁ - Y w₁ := by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hYv, map_smul, ← hsum, map_add, hYw₀,
      smul_add]
    abel
  rw [hcalc]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hw₁) hYw₁

/-- Iterated commutator raising lemma: under the hypotheses of `lie_mem_subAt_succ_of_mapsTo`,
`(X * Y - Y * X) ^ k` maps `W i` into `subAt W ((i : ℤ) + k)`. -/
theorem pow_lie_mem_subAt_add {d : ℕ} {X Y : Module.End K V}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (hY : IsEigenspaceOrdering Y W θ)
    (hXY : ∀ j : Fin (d + 1), (W j).map X ≤ W j ⊔ subAt W ((j : ℤ) + 1))
    (i : Fin (d + 1)) (k : ℕ) :
    (W i).map ((X * Y - Y * X) ^ k) ≤ subAt W ((i : ℤ) + k) := by
  induction k with
  | zero =>
    rw [pow_zero, one_eq_id, Submodule.map_id, Nat.cast_zero, add_zero, subAt_fin]
  | succ k ih =>
    rw [pow_succ', mul_eq_comp, Submodule.map_comp]
    refine (Submodule.map_mono ih).trans ?_
    by_cases hk : (i : ℕ) + k ≤ d
    · have hsub : subAt W ((i : ℤ) + (k : ℕ)) = W ⟨(i : ℕ) + k, Nat.lt_succ_of_le hk⟩ := by
        simpa [Nat.cast_add] using subAt_natCast W hk
      rw [hsub]
      have hstep := lie_mem_subAt_succ_of_mapsTo hY hXY ⟨(i : ℕ) + k, Nat.lt_succ_of_le hk⟩
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hstep
    · have hgt : (d : ℤ) < (i : ℤ) + (k : ℕ) := by omega
      rw [subAt_gt W hgt, Submodule.map_bot]
      exact bot_le

/-- Commutator lowering lemma: if `(W, θ)` is an eigenspace ordering of `Y` and `X` maps each
`W j` into `subAt W ((j : ℤ) - 1) ⊔ W j`, then `[X, Y] = X * Y - Y * X` maps `W i` into
`subAt W ((i : ℤ) - 1)`. -/
theorem lie_mem_subAt_pred_of_mapsTo {d : ℕ} {X Y : Module.End K V}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (hY : IsEigenspaceOrdering Y W θ)
    (hXY : ∀ j : Fin (d + 1), (W j).map X ≤ subAt W ((j : ℤ) - 1) ⊔ W j)
    (i : Fin (d + 1)) :
    (W i).map (X * Y - Y * X) ≤ subAt W ((i : ℤ) - 1) := by
  have hrev := lie_mem_subAt_succ_of_mapsTo hY.reverse (X := X) (fun j ↦ by
    have hj := hXY (Fin.rev j)
    rw [Fin.val_rev] at hj
    rw [subAt_comp_rev, sup_comm]
    simpa [show (d : ℤ) - ((j : ℤ) + 1) = ((d - (j : ℕ) : ℕ) : ℤ) - 1 by omega] using hj)
    (Fin.rev i)
  rw [Fin.rev_rev, subAt_comp_rev, Fin.val_rev] at hrev
  simpa [show (d : ℤ) - ((d - (i : ℕ) : ℕ) + 1) = (i : ℤ) - 1 by omega] using hrev

/-- Iterated commutator lowering lemma: under the hypotheses of `lie_mem_subAt_pred_of_mapsTo`,
`(X * Y - Y * X) ^ k` maps `W i` into `subAt W ((i : ℤ) - k)`. -/
theorem pow_lie_mem_subAt_sub {d : ℕ} {X Y : Module.End K V}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (hY : IsEigenspaceOrdering Y W θ)
    (hXY : ∀ j : Fin (d + 1), (W j).map X ≤ subAt W ((j : ℤ) - 1) ⊔ W j)
    (i : Fin (d + 1)) (k : ℕ) :
    (W i).map ((X * Y - Y * X) ^ k) ≤ subAt W ((i : ℤ) - k) := by
  have hrev := pow_lie_mem_subAt_add hY.reverse (X := X) (fun j ↦ by
    have hj := hXY (Fin.rev j)
    rw [Fin.val_rev] at hj
    rw [subAt_comp_rev, sup_comm]
    simpa [show (d : ℤ) - ((j : ℤ) + 1) = ((d - (j : ℕ) : ℕ) : ℤ) - 1 by omega] using hj)
    (Fin.rev i) k
  rw [Fin.rev_rev, subAt_comp_rev, Fin.val_rev] at hrev
  simpa [show (d : ℤ) - ((d - (i : ℕ) : ℕ) + (k : ℤ)) = (i : ℤ) - k by omega] using hrev

end CommutatorRaisingLowering

section AffineShiftHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma map_affineShift_le {W S : Submodule K V} {X : Module.End K V}
    (hW : W ≤ S) (hX : W.map X ≤ S) (t u : K) :
    W.map (t • X + u • 1) ≤ S := by
  rintro _ ⟨v, hv, rfl⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
  exact Submodule.add_mem S (Submodule.smul_mem S t (hX (Submodule.mem_map_of_mem hv)))
    (Submodule.smul_mem S u (hW hv))

private lemma lie_affineShift_eq (A B : Module.End K V) (r s t u : K) :
    (t • B + u • 1) * (r • A + s • 1) - (r • A + s • 1) * (t • B + u • 1) =
      (r * t) • (B * A - A * B) := by
  simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, mul_one,
    smul_add, smul_smul]
  rw [mul_comm t r]
  module

private lemma bijOn_smul_submodule {c : K} (hc : c ≠ 0) {f : Module.End K V}
    {S T : Submodule K V} (hf : Set.BijOn (⇑f) (S : Set V) (T : Set V)) :
    Set.BijOn (⇑(c • f)) (S : Set V) (T : Set V) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · exact SetLike.mem_coe.mpr (T.smul_mem c (hf.mapsTo hx))
  · simp only [LinearMap.smul_apply] at hxy
    exact hf.injOn hx hy (smul_right_injective V hc hxy)
  · obtain ⟨x, hx, hfx⟩ := hf.surjOn (T.smul_mem c⁻¹ hy)
    refine ⟨x, hx, ?_⟩
    simp only [LinearMap.smul_apply, hfx, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma bijOn_lie_affineShift {A B : Module.End K V} {S T : Submodule K V}
    {k : ℕ} (hf : Set.BijOn (⇑((B * A - A * B) ^ k)) (S : Set V) (T : Set V))
    {r t : K} (hr : r ≠ 0) (ht : t ≠ 0) (s u : K) :
    Set.BijOn (⇑(((t • B + u • 1) * (r • A + s • 1) -
      (r • A + s • 1) * (t • B + u • 1)) ^ k)) (S : Set V) (T : Set V) := by
  rw [lie_affineShift_eq, smul_pow]
  exact bijOn_smul_submodule (pow_ne_zero k (mul_ne_zero hr ht)) hf

end AffineShiftHelpers

section BidiagonalPair

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Predicate asserting that `((W, θ), (W', θ'))` is a *bidiagonal pair ordering* for `(A, A')`
on `V`, consisting of eigenspace orderings for `A` and `A'`, bidiagonal raising inclusions, and
commutator-power bijections between opposite eigenspaces. -/
@[expose] def IsBidiagonalPairOrdering (A A' : Module.End K V) {d D : ℕ}
    (W : Fin (d + 1) → Submodule K V) (W' : Fin (D + 1) → Submodule K V)
    (θ : Fin (d + 1) → K) (θ' : Fin (D + 1) → K) : Prop :=
  IsEigenspaceOrdering A W θ ∧
    IsEigenspaceOrdering A' W' θ' ∧
    (∀ i : Fin (d + 1), (W i).map A' ≤ W i ⊔ subAt W ((i : ℤ) + 1)) ∧
    (∀ i : Fin (D + 1), (W' i).map A ≤ W' i ⊔ subAt W' ((i : ℤ) + 1)) ∧
    (∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
      Set.BijOn (⇑((A' * A - A * A') ^ (d - 2 * (i : ℕ))))
        (W i : Set V) (W ⟨d - i, by omega⟩ : Set V)) ∧
    (∀ i : Fin (D + 1), 2 * (i : ℕ) ≤ D →
      Set.BijOn (⇑((A * A' - A' * A) ^ (D - 2 * (i : ℕ))))
        (W' i : Set V) (W' ⟨D - i, by omega⟩ : Set V))

/-- Definitional characterization of `PaperLib.Module.End.IsBidiagonalPairOrdering`. -/
theorem isBidiagonalPairOrdering_def (A A' : Module.End K V) {d D : ℕ}
    (W : Fin (d + 1) → Submodule K V) (W' : Fin (D + 1) → Submodule K V)
    (θ : Fin (d + 1) → K) (θ' : Fin (D + 1) → K) :
    IsBidiagonalPairOrdering A A' W W' θ θ' ↔
      IsEigenspaceOrdering A W θ ∧
        IsEigenspaceOrdering A' W' θ' ∧
        (∀ i : Fin (d + 1), (W i).map A' ≤ W i ⊔ subAt W ((i : ℤ) + 1)) ∧
        (∀ i : Fin (D + 1), (W' i).map A ≤ W' i ⊔ subAt W' ((i : ℤ) + 1)) ∧
        (∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
          Set.BijOn (⇑((A' * A - A * A') ^ (d - 2 * (i : ℕ))))
            (W i : Set V) (W ⟨d - i, by omega⟩ : Set V)) ∧
        (∀ i : Fin (D + 1), 2 * (i : ℕ) ≤ D →
          Set.BijOn (⇑((A * A' - A' * A) ^ (D - 2 * (i : ℕ))))
            (W' i : Set V) (W' ⟨D - i, by omega⟩ : Set V)) :=
  Iff.rfl

/-- Pointwise characterization of `PaperLib.Module.End.IsBidiagonalPairOrdering`. -/
@[grind =]
theorem isBidiagonalPairOrdering_iff {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K} :
    IsBidiagonalPairOrdering A A' W W' θ θ' ↔
      IsEigenspaceOrdering A W θ ∧
        IsEigenspaceOrdering A' W' θ' ∧
        (∀ i : Fin (d + 1), (W i).map A' ≤ W i ⊔ subAt W ((i : ℤ) + 1)) ∧
        (∀ i : Fin (D + 1), (W' i).map A ≤ W' i ⊔ subAt W' ((i : ℤ) + 1)) ∧
        (∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
          Set.BijOn (⇑((A' * A - A * A') ^ (d - 2 * (i : ℕ))))
            (W i : Set V) (W ⟨d - i, by omega⟩ : Set V)) ∧
        (∀ i : Fin (D + 1), 2 * (i : ℕ) ≤ D →
          Set.BijOn (⇑((A * A' - A' * A) ^ (D - 2 * (i : ℕ))))
            (W' i : Set V) (W' ⟨D - i, by omega⟩ : Set V)) :=
  Iff.rfl

/-- Symmetry of bidiagonal pair orderings. -/
theorem IsBidiagonalPairOrdering.symm {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    IsBidiagonalPairOrdering A' A W' W θ' θ :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

/-- Any space carrying a bidiagonal pair ordering is nontrivial. -/
theorem IsBidiagonalPairOrdering.nontrivial {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') : Nontrivial V :=
  h.1.nontrivial

/-- Affine shifts `(r • A + s • 1, t • A' + u • 1)` (`r, t ≠ 0`) preserve a bidiagonal pair
ordering with shifted eigenvalue sequences. -/
theorem IsBidiagonalPairOrdering.affineShift {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ')
    {r t : K} (hr : r ≠ 0) (ht : t ≠ 0) (s u : K) :
    IsBidiagonalPairOrdering (r • A + s • 1) (t • A' + u • 1) W W'
      (fun i ↦ r * θ i + s) (fun i ↦ t * θ' i + u) :=
  ⟨h.1.affineShift hr, h.2.1.affineShift ht,
    fun i ↦ map_affineShift_le le_sup_left (h.2.2.1 i) t u,
    fun i ↦ map_affineShift_le le_sup_left (h.2.2.2.1 i) r s,
    fun i hi ↦ bijOn_lie_affineShift (h.2.2.2.2.1 i hi) hr ht s u,
    fun i hi ↦ bijOn_lie_affineShift (h.2.2.2.2.2 i hi) ht hr u s⟩

/-- Negating `A'` preserves a bidiagonal pair ordering while negating `θ'`. -/
theorem IsBidiagonalPairOrdering.neg_right {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    IsBidiagonalPairOrdering A (-A') W W' θ (fun i ↦ -θ' i) := by
  have hs := h.affineShift one_ne_zero (neg_ne_zero.mpr one_ne_zero) 0 0
  simpa using hs

/-- An ordered pair `(A, A')` of endomorphisms of `V` *forms a bidiagonal pair* when it admits
a bidiagonal pair ordering. -/
@[expose] def FormsBidiagonalPair (A A' : Module.End K V) : Prop :=
  ∃ d D W W' θ θ', IsBidiagonalPairOrdering (d := d) (D := D) A A' W W' θ θ'

/-- Definitional characterization of `PaperLib.Module.End.FormsBidiagonalPair`. -/
theorem formsBidiagonalPair_def (A A' : Module.End K V) :
    FormsBidiagonalPair A A' ↔
      ∃ d D W W' θ θ', IsBidiagonalPairOrdering (d := d) (D := D) A A' W W' θ θ' :=
  Iff.rfl

/-- Characterization of `PaperLib.Module.End.FormsBidiagonalPair`. -/
@[grind =]
theorem formsBidiagonalPair_iff {A A' : Module.End K V} :
    FormsBidiagonalPair A A' ↔
      ∃ d D W W' θ θ', IsBidiagonalPairOrdering (d := d) (D := D) A A' W W' θ θ' :=
  Iff.rfl

/-- Symmetry of bidiagonal pairs. -/
theorem FormsBidiagonalPair.symm {A A' : Module.End K V} (h : FormsBidiagonalPair A A') :
    FormsBidiagonalPair A' A := by
  rcases h with ⟨d, D, W, W', θ, θ', hord⟩
  exact ⟨D, d, W', W, θ', θ, hord.symm⟩

/-- `(A, A')` is a bidiagonal pair if and only if `(A', A)` is a bidiagonal pair. -/
theorem formsBidiagonalPair_comm {A A' : Module.End K V} :
    FormsBidiagonalPair A' A ↔ FormsBidiagonalPair A A' :=
  ⟨FormsBidiagonalPair.symm, FormsBidiagonalPair.symm⟩

/-- Any space carrying a bidiagonal pair is nontrivial. -/
theorem FormsBidiagonalPair.nontrivial {A A' : Module.End K V} (h : FormsBidiagonalPair A A') :
    Nontrivial V := by
  rcases h with ⟨_, _, _, _, _, _, hord⟩
  exact hord.nontrivial

/-- Replacing `A, A'` by affine shifts `r • A + s • 1`, `t • A' + u • 1` (`r, t ≠ 0`) preserves
`FormsBidiagonalPair`. -/
theorem FormsBidiagonalPair.affineShift {A A' : Module.End K V} (h : FormsBidiagonalPair A A')
    {r t : K} (hr : r ≠ 0) (ht : t ≠ 0) (s u : K) :
    FormsBidiagonalPair (r • A + s • 1) (t • A' + u • 1) := by
  rcases h with ⟨d, D, W, W', θ, θ', hord⟩
  exact ⟨d, D, W, W', _, _, hord.affineShift hr ht s u⟩

/-- Negating `A'` preserves `FormsBidiagonalPair`. -/
theorem FormsBidiagonalPair.neg_right {A A' : Module.End K V} (h : FormsBidiagonalPair A A') :
    FormsBidiagonalPair A (-A') := by
  have hs := h.affineShift one_ne_zero (neg_ne_zero.mpr one_ne_zero) 0 0
  simpa using hs

end BidiagonalPair

section BidiagonalTriple

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Predicate asserting that `((W, θ), (W', θ'), (W'', θ''))` is a *bidiagonal triple ordering*
for `(A, A', A'')` on `V`. -/
@[expose] def IsBidiagonalTripleOrdering (A A' A'' : Module.End K V) {d D δ : ℕ}
    (W : Fin (d + 1) → Submodule K V) (W' : Fin (D + 1) → Submodule K V)
    (W'' : Fin (δ + 1) → Submodule K V) (θ : Fin (d + 1) → K) (θ' : Fin (D + 1) → K)
    (θ'' : Fin (δ + 1) → K) : Prop :=
  IsEigenspaceOrdering A W θ ∧
    IsEigenspaceOrdering A' W' θ' ∧
    IsEigenspaceOrdering A'' W'' θ'' ∧
    (∀ i : Fin (d + 1), (W i).map A' ≤ W i ⊔ subAt W ((i : ℤ) + 1)) ∧
    (∀ i : Fin (d + 1), (W i).map A'' ≤ subAt W ((i : ℤ) - 1) ⊔ W i) ∧
    (∀ i : Fin (D + 1), (W' i).map A'' ≤ W' i ⊔ subAt W' ((i : ℤ) + 1)) ∧
    (∀ i : Fin (D + 1), (W' i).map A ≤ subAt W' ((i : ℤ) - 1) ⊔ W' i) ∧
    (∀ i : Fin (δ + 1), (W'' i).map A ≤ W'' i ⊔ subAt W'' ((i : ℤ) + 1)) ∧
    (∀ i : Fin (δ + 1), (W'' i).map A' ≤ subAt W'' ((i : ℤ) - 1) ⊔ W'' i) ∧
    (∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
      Set.BijOn (⇑((A' * A - A * A') ^ (d - 2 * (i : ℕ))))
        (W i : Set V) (W ⟨d - i, by omega⟩ : Set V)) ∧
    (∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
      Set.BijOn (⇑((A'' * A - A * A'') ^ (d - 2 * (i : ℕ))))
        (W ⟨d - i, by omega⟩ : Set V) (W i : Set V)) ∧
    (∀ i : Fin (D + 1), 2 * (i : ℕ) ≤ D →
      Set.BijOn (⇑((A'' * A' - A' * A'') ^ (D - 2 * (i : ℕ))))
        (W' i : Set V) (W' ⟨D - i, by omega⟩ : Set V)) ∧
    (∀ i : Fin (D + 1), 2 * (i : ℕ) ≤ D →
      Set.BijOn (⇑((A * A' - A' * A) ^ (D - 2 * (i : ℕ))))
        (W' ⟨D - i, by omega⟩ : Set V) (W' i : Set V)) ∧
    (∀ i : Fin (δ + 1), 2 * (i : ℕ) ≤ δ →
      Set.BijOn (⇑((A * A'' - A'' * A) ^ (δ - 2 * (i : ℕ))))
        (W'' i : Set V) (W'' ⟨δ - i, by omega⟩ : Set V)) ∧
    (∀ i : Fin (δ + 1), 2 * (i : ℕ) ≤ δ →
      Set.BijOn (⇑((A' * A'' - A'' * A') ^ (δ - 2 * (i : ℕ))))
        (W'' ⟨δ - i, by omega⟩ : Set V) (W'' i : Set V))

/-- Definitional characterization of `PaperLib.Module.End.IsBidiagonalTripleOrdering`. -/
theorem isBidiagonalTripleOrdering_def (A A' A'' : Module.End K V) {d D δ : ℕ}
    (W : Fin (d + 1) → Submodule K V) (W' : Fin (D + 1) → Submodule K V)
    (W'' : Fin (δ + 1) → Submodule K V) (θ : Fin (d + 1) → K) (θ' : Fin (D + 1) → K)
    (θ'' : Fin (δ + 1) → K) :
    IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'' ↔
      IsEigenspaceOrdering A W θ ∧
        IsEigenspaceOrdering A' W' θ' ∧
        IsEigenspaceOrdering A'' W'' θ'' ∧
        (∀ i : Fin (d + 1), (W i).map A' ≤ W i ⊔ subAt W ((i : ℤ) + 1)) ∧
        (∀ i : Fin (d + 1), (W i).map A'' ≤ subAt W ((i : ℤ) - 1) ⊔ W i) ∧
        (∀ i : Fin (D + 1), (W' i).map A'' ≤ W' i ⊔ subAt W' ((i : ℤ) + 1)) ∧
        (∀ i : Fin (D + 1), (W' i).map A ≤ subAt W' ((i : ℤ) - 1) ⊔ W' i) ∧
        (∀ i : Fin (δ + 1), (W'' i).map A ≤ W'' i ⊔ subAt W'' ((i : ℤ) + 1)) ∧
        (∀ i : Fin (δ + 1), (W'' i).map A' ≤ subAt W'' ((i : ℤ) - 1) ⊔ W'' i) ∧
        (∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
          Set.BijOn (⇑((A' * A - A * A') ^ (d - 2 * (i : ℕ))))
            (W i : Set V) (W ⟨d - i, by omega⟩ : Set V)) ∧
        (∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
          Set.BijOn (⇑((A'' * A - A * A'') ^ (d - 2 * (i : ℕ))))
            (W ⟨d - i, by omega⟩ : Set V) (W i : Set V)) ∧
        (∀ i : Fin (D + 1), 2 * (i : ℕ) ≤ D →
          Set.BijOn (⇑((A'' * A' - A' * A'') ^ (D - 2 * (i : ℕ))))
            (W' i : Set V) (W' ⟨D - i, by omega⟩ : Set V)) ∧
        (∀ i : Fin (D + 1), 2 * (i : ℕ) ≤ D →
          Set.BijOn (⇑((A * A' - A' * A) ^ (D - 2 * (i : ℕ))))
            (W' ⟨D - i, by omega⟩ : Set V) (W' i : Set V)) ∧
        (∀ i : Fin (δ + 1), 2 * (i : ℕ) ≤ δ →
          Set.BijOn (⇑((A * A'' - A'' * A) ^ (δ - 2 * (i : ℕ))))
            (W'' i : Set V) (W'' ⟨δ - i, by omega⟩ : Set V)) ∧
        (∀ i : Fin (δ + 1), 2 * (i : ℕ) ≤ δ →
          Set.BijOn (⇑((A' * A'' - A'' * A') ^ (δ - 2 * (i : ℕ))))
            (W'' ⟨δ - i, by omega⟩ : Set V) (W'' i : Set V)) :=
  Iff.rfl

/-- Pointwise characterization of `PaperLib.Module.End.IsBidiagonalTripleOrdering`. -/
@[grind =]
theorem isBidiagonalTripleOrdering_iff {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    {θ'' : Fin (δ + 1) → K} :
    IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'' ↔
      IsEigenspaceOrdering A W θ ∧
        IsEigenspaceOrdering A' W' θ' ∧
        IsEigenspaceOrdering A'' W'' θ'' ∧
        (∀ i : Fin (d + 1), (W i).map A' ≤ W i ⊔ subAt W ((i : ℤ) + 1)) ∧
        (∀ i : Fin (d + 1), (W i).map A'' ≤ subAt W ((i : ℤ) - 1) ⊔ W i) ∧
        (∀ i : Fin (D + 1), (W' i).map A'' ≤ W' i ⊔ subAt W' ((i : ℤ) + 1)) ∧
        (∀ i : Fin (D + 1), (W' i).map A ≤ subAt W' ((i : ℤ) - 1) ⊔ W' i) ∧
        (∀ i : Fin (δ + 1), (W'' i).map A ≤ W'' i ⊔ subAt W'' ((i : ℤ) + 1)) ∧
        (∀ i : Fin (δ + 1), (W'' i).map A' ≤ subAt W'' ((i : ℤ) - 1) ⊔ W'' i) ∧
        (∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
          Set.BijOn (⇑((A' * A - A * A') ^ (d - 2 * (i : ℕ))))
            (W i : Set V) (W ⟨d - i, by omega⟩ : Set V)) ∧
        (∀ i : Fin (d + 1), 2 * (i : ℕ) ≤ d →
          Set.BijOn (⇑((A'' * A - A * A'') ^ (d - 2 * (i : ℕ))))
            (W ⟨d - i, by omega⟩ : Set V) (W i : Set V)) ∧
        (∀ i : Fin (D + 1), 2 * (i : ℕ) ≤ D →
          Set.BijOn (⇑((A'' * A' - A' * A'') ^ (D - 2 * (i : ℕ))))
            (W' i : Set V) (W' ⟨D - i, by omega⟩ : Set V)) ∧
        (∀ i : Fin (D + 1), 2 * (i : ℕ) ≤ D →
          Set.BijOn (⇑((A * A' - A' * A) ^ (D - 2 * (i : ℕ))))
            (W' ⟨D - i, by omega⟩ : Set V) (W' i : Set V)) ∧
        (∀ i : Fin (δ + 1), 2 * (i : ℕ) ≤ δ →
          Set.BijOn (⇑((A * A'' - A'' * A) ^ (δ - 2 * (i : ℕ))))
            (W'' i : Set V) (W'' ⟨δ - i, by omega⟩ : Set V)) ∧
        (∀ i : Fin (δ + 1), 2 * (i : ℕ) ≤ δ →
          Set.BijOn (⇑((A' * A'' - A'' * A') ^ (δ - 2 * (i : ℕ))))
            (W'' ⟨δ - i, by omega⟩ : Set V) (W'' i : Set V)) :=
  Iff.rfl

/-- Cyclic shift `(A, A', A'') ↦ (A', A'', A)` of a bidiagonal triple ordering. -/
theorem IsBidiagonalTripleOrdering.cycle {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    {θ'' : Fin (δ + 1) → K} (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'') :
    IsBidiagonalTripleOrdering A' A'' A W' W'' W θ' θ'' θ := by
  rcases h with ⟨hA, hA', hA'', h1, h2, h3, h4, h5, h6, b1, b2, b3, b4, b5, b6⟩
  exact ⟨hA', hA'', hA, h3, h4, h5, h6, h1, h2, b3, b4, b5, b6, b1, b2⟩

/-- Extracting a bidiagonal pair ordering for `(A, A')` from a bidiagonal triple ordering
`(A, A', A'')` by reversing the second eigenspace ordering `(W', θ')`. -/
theorem IsBidiagonalTripleOrdering.toPair₁₂ {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    {θ'' : Fin (δ + 1) → K} (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'') :
    IsBidiagonalPairOrdering A A' W (fun j ↦ W' (Fin.rev j)) θ (fun j ↦ θ' (Fin.rev j)) := by
  rcases h with ⟨hA, hA', _, h1, _, _, h4, _, _, b1, _, _, b4, _⟩
  refine ⟨hA, hA'.reverse, h1, fun j ↦ ?_, b1, fun j hj ↦ ?_⟩
  · have hj := h4 (Fin.rev j)
    rw [Fin.val_rev] at hj
    rw [subAt_comp_rev, sup_comm]
    simpa [show (D : ℤ) - ((j : ℤ) + 1) = ((D - (j : ℕ) : ℕ) : ℤ) - 1 by omega] using hj
  · have hb := b4 j hj
    have h1eq : W' ⟨D - (j : ℕ), by omega⟩ = W' (Fin.rev j) := by
      congr 1; ext; simp [Fin.val_rev]
    have h2eq : W' j = W' (Fin.rev ⟨D - (j : ℕ), by omega⟩) := by
      congr 1; ext; simp [Fin.val_rev]; omega
    rwa [h1eq, h2eq] at hb

/-- Extracting a bidiagonal pair ordering for `(A', A'')` from a bidiagonal triple ordering
`(A, A', A'')`. -/
theorem IsBidiagonalTripleOrdering.toPair₂₃ {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    {θ'' : Fin (δ + 1) → K} (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'') :
    IsBidiagonalPairOrdering A' A'' W' (fun j ↦ W'' (Fin.rev j)) θ' (fun j ↦ θ'' (Fin.rev j)) :=
  h.cycle.toPair₁₂

/-- Extracting a bidiagonal pair ordering for `(A'', A)` from a bidiagonal triple ordering
`(A, A', A'')`. -/
theorem IsBidiagonalTripleOrdering.toPair₃₁ {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    {θ'' : Fin (δ + 1) → K} (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'') :
    IsBidiagonalPairOrdering A'' A W'' (fun j ↦ W (Fin.rev j)) θ'' (fun j ↦ θ (Fin.rev j)) :=
  h.cycle.cycle.toPair₁₂

/-- Any space carrying a bidiagonal triple ordering is nontrivial. -/
theorem IsBidiagonalTripleOrdering.nontrivial {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    {θ'' : Fin (δ + 1) → K} (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'') :
    Nontrivial V :=
  h.1.nontrivial

/-- Affine shifts preserve a bidiagonal triple ordering. -/
theorem IsBidiagonalTripleOrdering.affineShift {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    {θ'' : Fin (δ + 1) → K} (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'')
    {r t v : K} (hr : r ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) (s u w : K) :
    IsBidiagonalTripleOrdering (r • A + s • 1) (t • A' + u • 1) (v • A'' + w • 1) W W' W''
      (fun i ↦ r * θ i + s) (fun i ↦ t * θ' i + u) (fun i ↦ v * θ'' i + w) := by
  rcases h with ⟨hA, hA', hA'', h1, h2, h3, h4, h5, h6, b1, b2, b3, b4, b5, b6⟩
  exact ⟨hA.affineShift hr, hA'.affineShift ht, hA''.affineShift hv,
    fun i ↦ map_affineShift_le le_sup_left (h1 i) t u,
    fun i ↦ map_affineShift_le le_sup_right (h2 i) v w,
    fun i ↦ map_affineShift_le le_sup_left (h3 i) v w,
    fun i ↦ map_affineShift_le le_sup_right (h4 i) r s,
    fun i ↦ map_affineShift_le le_sup_left (h5 i) r s,
    fun i ↦ map_affineShift_le le_sup_right (h6 i) t u,
    fun i hi ↦ bijOn_lie_affineShift (b1 i hi) hr ht s u,
    fun i hi ↦ bijOn_lie_affineShift (b2 i hi) hr hv s w,
    fun i hi ↦ bijOn_lie_affineShift (b3 i hi) ht hv u w,
    fun i hi ↦ bijOn_lie_affineShift (b4 i hi) ht hr u s,
    fun i hi ↦ bijOn_lie_affineShift (b5 i hi) hv hr w s,
    fun i hi ↦ bijOn_lie_affineShift (b6 i hi) hv ht w u⟩

/-- An ordered triple `(A, A', A'')` of endomorphisms of `V` *forms a bidiagonal triple* when
it admits a bidiagonal triple ordering. -/
@[expose] def FormsBidiagonalTriple (A A' A'' : Module.End K V) : Prop :=
  ∃ d D δ W W' W'' θ θ' θ'',
    IsBidiagonalTripleOrdering (d := d) (D := D) (δ := δ) A A' A'' W W' W'' θ θ' θ''

/-- Definitional characterization of `PaperLib.Module.End.FormsBidiagonalTriple`. -/
theorem formsBidiagonalTriple_def (A A' A'' : Module.End K V) :
    FormsBidiagonalTriple A A' A'' ↔
      ∃ d D δ W W' W'' θ θ' θ'',
        IsBidiagonalTripleOrdering (d := d) (D := D) (δ := δ) A A' A'' W W' W'' θ θ' θ'' :=
  Iff.rfl

/-- Characterization of `PaperLib.Module.End.FormsBidiagonalTriple`. -/
@[grind =]
theorem formsBidiagonalTriple_iff {A A' A'' : Module.End K V} :
    FormsBidiagonalTriple A A' A'' ↔
      ∃ d D δ W W' W'' θ θ' θ'',
        IsBidiagonalTripleOrdering (d := d) (D := D) (δ := δ) A A' A'' W W' W'' θ θ' θ'' :=
  Iff.rfl

/-- Cyclic shift preserves `FormsBidiagonalTriple`. -/
theorem FormsBidiagonalTriple.cycle {A A' A'' : Module.End K V}
    (h : FormsBidiagonalTriple A A' A'') :
    FormsBidiagonalTriple A' A'' A := by
  rcases h with ⟨d, D, δ, W, W', W'', θ, θ', θ'', hord⟩
  exact ⟨D, δ, d, W', W'', W, θ', θ'', θ, hord.cycle⟩

/-- Every bidiagonal triple `(A, A', A'')` induces a bidiagonal pair `(A, A')`. -/
theorem FormsBidiagonalTriple.toPair₁₂ {A A' A'' : Module.End K V}
    (h : FormsBidiagonalTriple A A' A'') : FormsBidiagonalPair A A' := by
  rcases h with ⟨d, D, δ, W, W', W'', θ, θ', θ'', hord⟩
  exact ⟨d, D, W, _, θ, _, hord.toPair₁₂⟩

/-- Every bidiagonal triple `(A, A', A'')` induces a bidiagonal pair `(A', A'')`. -/
theorem FormsBidiagonalTriple.toPair₂₃ {A A' A'' : Module.End K V}
    (h : FormsBidiagonalTriple A A' A'') : FormsBidiagonalPair A' A'' :=
  h.cycle.toPair₁₂

/-- Every bidiagonal triple `(A, A', A'')` induces a bidiagonal pair `(A'', A)`. -/
theorem FormsBidiagonalTriple.toPair₃₁ {A A' A'' : Module.End K V}
    (h : FormsBidiagonalTriple A A' A'') : FormsBidiagonalPair A'' A :=
  h.cycle.cycle.toPair₁₂

/-- Any space carrying a bidiagonal triple is nontrivial. -/
theorem FormsBidiagonalTriple.nontrivial {A A' A'' : Module.End K V}
    (h : FormsBidiagonalTriple A A' A'') : Nontrivial V :=
  h.toPair₁₂.nontrivial

/-- Affine shifts preserve `FormsBidiagonalTriple`. -/
theorem FormsBidiagonalTriple.affineShift {A A' A'' : Module.End K V}
    (h : FormsBidiagonalTriple A A' A'') {r t v : K} (hr : r ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0)
    (s u w : K) :
    FormsBidiagonalTriple (r • A + s • 1) (t • A' + u • 1) (v • A'' + w • 1) := by
  rcases h with ⟨d, D, δ, W, W', W'', θ, θ', θ'', hord⟩
  exact ⟨d, D, δ, W, W', W'', _, _, _, hord.affineShift hr ht hv s u w⟩

end BidiagonalTriple

section AffineEquivAndReduced

section Affine

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two scalar sequences `σ, τ : Fin (d + 1) → K` are *affine equivalent* when there exist
`r, s : K` with `r ≠ 0` such that `σ i = r * τ i + s` for all `i`. -/
@[expose] def IsAffineEquivSeq {d : ℕ} (σ τ : Fin (d + 1) → K) : Prop :=
  ∃ r s : K, r ≠ 0 ∧ ∀ i : Fin (d + 1), σ i = r * τ i + s

/-- Definitional characterization of `PaperLib.Module.End.IsAffineEquivSeq`. -/
theorem isAffineEquivSeq_def {d : ℕ} (σ τ : Fin (d + 1) → K) :
    IsAffineEquivSeq σ τ ↔ ∃ r s : K, r ≠ 0 ∧ ∀ i : Fin (d + 1), σ i = r * τ i + s :=
  Iff.rfl

/-- Reflexivity of `PaperLib.Module.End.IsAffineEquivSeq`. -/
theorem IsAffineEquivSeq.refl {d : ℕ} (σ : Fin (d + 1) → K) : IsAffineEquivSeq σ σ :=
  ⟨1, 0, one_ne_zero, fun i ↦ by simp⟩

/-- Symmetry of `PaperLib.Module.End.IsAffineEquivSeq`. -/
theorem IsAffineEquivSeq.symm {d : ℕ} {σ τ : Fin (d + 1) → K}
    (h : IsAffineEquivSeq σ τ) : IsAffineEquivSeq τ σ := by
  rcases h with ⟨r, s, hr, hseq⟩
  refine ⟨r⁻¹, -(r⁻¹ * s), inv_ne_zero hr, fun i ↦ ?_⟩
  rw [hseq i]
  field_simp [hr]
  ring

/-- Transitivity of `PaperLib.Module.End.IsAffineEquivSeq`. -/
theorem IsAffineEquivSeq.trans {d : ℕ} {σ τ υ : Fin (d + 1) → K}
    (h1 : IsAffineEquivSeq σ τ) (h2 : IsAffineEquivSeq τ υ) : IsAffineEquivSeq σ υ := by
  rcases h1 with ⟨r₁, s₁, hr₁, hseq₁⟩
  rcases h2 with ⟨r₂, s₂, hr₂, hseq₂⟩
  refine ⟨r₁ * r₂, r₁ * s₂ + s₁, mul_ne_zero hr₁ hr₂, fun i ↦ ?_⟩
  rw [hseq₁ i, hseq₂ i]
  ring

/-- Two endomorphisms `X, Y : Module.End K V` are *affine equivalent* when there exist `r, s : K`
with `r ≠ 0` such that `X = r • Y + s • 1`. -/
@[expose] def IsAffineEquiv (X Y : Module.End K V) : Prop :=
  ∃ r s : K, r ≠ 0 ∧ X = r • Y + s • 1

/-- Definitional characterization of `PaperLib.Module.End.IsAffineEquiv`. -/
theorem isAffineEquiv_def (X Y : Module.End K V) :
    IsAffineEquiv X Y ↔ ∃ r s : K, r ≠ 0 ∧ X = r • Y + s • 1 :=
  Iff.rfl

/-- Reflexivity of `PaperLib.Module.End.IsAffineEquiv`. -/
theorem IsAffineEquiv.refl (X : Module.End K V) : IsAffineEquiv X X :=
  ⟨1, 0, one_ne_zero, by simp⟩

/-- Symmetry of `PaperLib.Module.End.IsAffineEquiv`. -/
theorem IsAffineEquiv.symm {X Y : Module.End K V} (h : IsAffineEquiv X Y) :
    IsAffineEquiv Y X := by
  rcases h with ⟨r, s, hr, rfl⟩
  refine ⟨r⁻¹, -(r⁻¹ * s), inv_ne_zero hr, ?_⟩
  ext v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, smul_add, smul_smul,
    inv_mul_cancel₀ hr, one_smul]
  module

/-- Transitivity of `PaperLib.Module.End.IsAffineEquiv`. -/
theorem IsAffineEquiv.trans {X Y Z : Module.End K V}
    (h1 : IsAffineEquiv X Y) (h2 : IsAffineEquiv Y Z) : IsAffineEquiv X Z := by
  rcases h1 with ⟨r₁, s₁, hr₁, rfl⟩
  rcases h2 with ⟨r₂, s₂, hr₂, rfl⟩
  refine ⟨r₁ * r₂, r₁ * s₂ + s₁, mul_ne_zero hr₁ hr₂, ?_⟩
  simp only [smul_add, smul_smul, add_smul, add_assoc]

/-- A scalar sequence `θ : Fin (d + 1) → K` is *$1$-recurrent* when consecutive differences are
constant: `θ (i + 2) - θ (i + 1) = θ (i + 1) - θ i` for `i + 2 ≤ d`. -/
@[expose] def IsOneRecurrentSeq {d : ℕ} (θ : Fin (d + 1) → K) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 ≤ d),
    θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩ = θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩

/-- Definitional characterization of `PaperLib.Module.End.IsOneRecurrentSeq`. -/
theorem isOneRecurrentSeq_def {d : ℕ} (θ : Fin (d + 1) → K) :
    IsOneRecurrentSeq θ ↔
      ∀ (i : ℕ) (hi : i + 2 ≤ d),
        θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩ = θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩ :=
  Iff.rfl

/-- Pointwise characterization of `PaperLib.Module.End.IsOneRecurrentSeq`. -/
@[grind =]
theorem isOneRecurrentSeq_iff {d : ℕ} {θ : Fin (d + 1) → K} :
    IsOneRecurrentSeq θ ↔
      ∀ (i : ℕ) (hi : i + 2 ≤ d),
        θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩ = θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩ :=
  Iff.rfl

/-- Equivalence between `PaperLib.Module.End.IsOneRecurrentSeq` and
`Module.End.IsBetaGammaRecurrent 2 0`. -/
theorem isOneRecurrentSeq_iff_isBetaGammaRecurrent {d : ℕ} {θ : Fin (d + 1) → K} :
    IsOneRecurrentSeq θ ↔ IsBetaGammaRecurrent 2 0 θ := by
  rw [isOneRecurrentSeq_def, isBetaGammaRecurrent_def]
  constructor <;> intro h i hi <;> have hstep := h i hi <;> linear_combination hstep

/-- For an injective scalar sequence, `IsOneRecurrentSeq` is equivalent to consecutive difference
ratios equaling `1`. -/
theorem isOneRecurrentSeq_iff_div_eq_one {d : ℕ} {θ : Fin (d + 1) → K}
    (hθ : Function.Injective θ) :
    IsOneRecurrentSeq θ ↔
      ∀ (i : ℕ) (hi : i + 2 ≤ d),
        (θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩) /
          (θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩) = 1 := by
  rw [isOneRecurrentSeq_def]
  refine forall₂_congr fun i hi ↦ ?_
  have hne : θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩ ≠ 0 := by
    refine sub_ne_zero.mpr (hθ.ne ?_)
    simp [Fin.ext_iff]
  exact (div_eq_one_iff_eq hne).symm

/-- Affine shifts preserve `PaperLib.Module.End.IsOneRecurrentSeq`. -/
theorem IsOneRecurrentSeq.affineShift {d : ℕ} {θ : Fin (d + 1) → K}
    (hθ : IsOneRecurrentSeq θ) (r s : K) :
    IsOneRecurrentSeq (fun i ↦ r * θ i + s) := by
  intro i hi
  have hstep := hθ i hi
  linear_combination r * hstep

/-- Canonical reduced eigenvalue sequence `i ↦ 2 * i - d` on `Fin (d + 1)`. -/
@[expose] def reducedEigenval {R : Type*} [Ring R] (d : ℕ) (i : Fin (d + 1)) : R :=
  2 * (i : R) - d

/-- Definitional expansion of `PaperLib.Module.End.reducedEigenval`. -/
theorem reducedEigenval_def {R : Type*} [Ring R] (d : ℕ) (i : Fin (d + 1)) :
    reducedEigenval d i = (2 * (i : R) - d : R) :=
  rfl

/-- Reversed reduced eigenvalue sequence `i ↦ d - 2 * i` on `Fin (d + 1)`. -/
@[expose] def revReducedEigenval {R : Type*} [Ring R] (d : ℕ) (i : Fin (d + 1)) : R :=
  (d : R) - 2 * i

/-- Definitional expansion of `PaperLib.Module.End.revReducedEigenval`. -/
theorem revReducedEigenval_def {R : Type*} [Ring R] (d : ℕ) (i : Fin (d + 1)) :
    revReducedEigenval d i = ((d : R) - 2 * i : R) :=
  rfl

/-- Reversing `reducedEigenval d` produces `revReducedEigenval d`. -/
@[simp]
theorem reducedEigenval_rev {R : Type*} [Ring R] (d : ℕ) (i : Fin (d + 1)) :
    (reducedEigenval d (Fin.rev i) : R) = revReducedEigenval d i := by
  simp only [reducedEigenval_def, revReducedEigenval_def, Fin.val_rev]
  have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
  have hsub : d + 1 - ((i : ℕ) + 1) = d - (i : ℕ) := by omega
  rw [hsub, Nat.cast_sub hi, mul_sub, two_mul]
  abel

/-- Reversing `revReducedEigenval d` produces `reducedEigenval d`. -/
@[simp]
theorem revReducedEigenval_rev {R : Type*} [Ring R] (d : ℕ) (i : Fin (d + 1)) :
    (revReducedEigenval d (Fin.rev i) : R) = reducedEigenval d i := by
  have h := (reducedEigenval_rev (R := R) d (Fin.rev i)).symm
  rwa [Fin.rev_rev] at h

/-- `reducedEigenval d` is `1`-recurrent. -/
theorem isOneRecurrentSeq_reducedEigenval (d : ℕ) :
    IsOneRecurrentSeq (reducedEigenval (R := K) d) := by
  intro i hi
  simp only [reducedEigenval_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Over a characteristic zero field, `reducedEigenval d` is injective. -/
theorem reducedEigenval_injective [CharZero K] (d : ℕ) :
    Function.Injective (reducedEigenval (R := K) d) := by
  intro i j hij
  simp only [reducedEigenval_def, sub_left_inj] at hij
  have hmul : (i : K) = (j : K) := mul_left_cancel₀ two_ne_zero hij
  exact Fin.ext (Nat.cast_injective hmul)

/-- Over a characteristic zero field, `revReducedEigenval d` is injective. -/
theorem revReducedEigenval_injective [CharZero K] (d : ℕ) :
    Function.Injective (revReducedEigenval (R := K) d) := by
  intro i j hij
  apply Fin.rev_injective
  apply reducedEigenval_injective (K := K) d
  simpa using hij

/-- A bidiagonal pair `(A, A')` is *reduced* when it admits a bidiagonal pair ordering with
eigenvalue sequences `reducedEigenval d` and `revReducedEigenval d`. -/
@[expose] def IsReducedBidiagonalPair (A A' : Module.End K V) : Prop :=
  ∃ d W W', IsBidiagonalPairOrdering (d := d) (D := d) A A' W W'
    (reducedEigenval d) (revReducedEigenval d)

/-- Definitional characterization of `PaperLib.Module.End.IsReducedBidiagonalPair`. -/
theorem isReducedBidiagonalPair_def (A A' : Module.End K V) :
    IsReducedBidiagonalPair A A' ↔
      ∃ d W W', IsBidiagonalPairOrdering (d := d) (D := d) A A' W W'
        (reducedEigenval d) (revReducedEigenval d) :=
  Iff.rfl

/-- Every reduced bidiagonal pair is a bidiagonal pair. -/
theorem IsReducedBidiagonalPair.formsBidiagonalPair {A A' : Module.End K V}
    (h : IsReducedBidiagonalPair A A') : FormsBidiagonalPair A A' := by
  rcases h with ⟨d, W, W', hord⟩
  exact ⟨d, d, W, W', _, _, hord⟩

/-- Swapping and negating `(-A', -A)` preserves `IsReducedBidiagonalPair`. -/
theorem IsReducedBidiagonalPair.symm_neg {A A' : Module.End K V}
    (h : IsReducedBidiagonalPair A A') : IsReducedBidiagonalPair (-A') (-A) := by
  rcases h with ⟨d, W, W', hord⟩
  have hneg := (hord.affineShift (neg_ne_zero.mpr one_ne_zero)
    (neg_ne_zero.mpr one_ne_zero) 0 0).symm
  refine ⟨d, W', W, ?_⟩
  have h1 : (fun i : Fin (d + 1) ↦ (-1 : K) * revReducedEigenval d i + 0) =
      reducedEigenval d := by
    ext i; simp [reducedEigenval_def, revReducedEigenval_def]
  have h2 : (fun i : Fin (d + 1) ↦ (-1 : K) * reducedEigenval d i + 0) =
      revReducedEigenval d := by
    ext i; simp [reducedEigenval_def, revReducedEigenval_def]
  have ha1 : (-1 : K) • A' + (0 : K) • 1 = -A' := by simp
  have ha2 : (-1 : K) • A + (0 : K) • 1 = -A := by simp
  rw [h1, h2, ha1, ha2] at hneg
  exact hneg

/-- A bidiagonal triple `(A, A', A'')` is *reduced* when all three components share the canonical
reduced eigenvalue sequence `reducedEigenval d`. -/
@[expose] def IsReducedBidiagonalTriple (A A' A'' : Module.End K V) : Prop :=
  ∃ d W W' W'', IsBidiagonalTripleOrdering (d := d) (D := d) (δ := d) A A' A'' W W' W''
    (reducedEigenval d) (reducedEigenval d) (reducedEigenval d)

/-- Definitional characterization of `PaperLib.Module.End.IsReducedBidiagonalTriple`. -/
theorem isReducedBidiagonalTriple_def (A A' A'' : Module.End K V) :
    IsReducedBidiagonalTriple A A' A'' ↔
      ∃ d W W' W'', IsBidiagonalTripleOrdering (d := d) (D := d) (δ := d) A A' A'' W W' W''
        (reducedEigenval d) (reducedEigenval d) (reducedEigenval d) :=
  Iff.rfl

/-- Every reduced bidiagonal triple is a bidiagonal triple. -/
theorem IsReducedBidiagonalTriple.formsBidiagonalTriple {A A' A'' : Module.End K V}
    (h : IsReducedBidiagonalTriple A A' A'') : FormsBidiagonalTriple A A' A'' := by
  rcases h with ⟨d, W, W', W'', hord⟩
  exact ⟨d, d, d, W, W', W'', _, _, _, hord⟩

/-- Cyclic shift preserves `IsReducedBidiagonalTriple`. -/
theorem IsReducedBidiagonalTriple.cycle {A A' A'' : Module.End K V}
    (h : IsReducedBidiagonalTriple A A' A'') : IsReducedBidiagonalTriple A' A'' A := by
  rcases h with ⟨d, W, W', W'', hord⟩
  exact ⟨d, W', W'', W, hord.cycle⟩

/-- Every reduced bidiagonal triple `(A, A', A'')` induces a reduced bidiagonal pair `(A, A')`. -/
theorem IsReducedBidiagonalTriple.toReducedPair₁₂ {A A' A'' : Module.End K V}
    (h : IsReducedBidiagonalTriple A A' A'') : IsReducedBidiagonalPair A A' := by
  rcases h with ⟨d, W, W', W'', hord⟩
  refine ⟨d, W, fun j ↦ W' (Fin.rev j), ?_⟩
  simpa only [reducedEigenval_rev] using hord.toPair₁₂

/-- Every reduced bidiagonal triple `(A, A', A'')` induces a reduced bidiagonal pair
`(A', A'')`. -/
theorem IsReducedBidiagonalTriple.toReducedPair₂₃ {A A' A'' : Module.End K V}
    (h : IsReducedBidiagonalTriple A A' A'') : IsReducedBidiagonalPair A' A'' :=
  h.cycle.toReducedPair₁₂

/-- Every reduced bidiagonal triple `(A, A', A'')` induces a reduced bidiagonal pair
`(A'', A)`. -/
theorem IsReducedBidiagonalTriple.toReducedPair₃₁ {A A' A'' : Module.End K V}
    (h : IsReducedBidiagonalTriple A A' A'') : IsReducedBidiagonalPair A'' A :=
  h.cycle.cycle.toReducedPair₁₂

end Affine

end AffineEquivAndReduced

section Witnesses

private lemma eigenspaceOrdering_fin_two {A : Module.End ℚ (Fin 2 → ℚ)}
    (v₀ v₁ : Fin 2 → ℚ) (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0)
    (hAv₀ : A v₀ = (-1 : ℚ) • v₀) (hAv₁ : A v₁ = (1 : ℚ) • v₁)
    (hspan : Submodule.span ℚ {v₀} ⊔ Submodule.span ℚ {v₁} = ⊤) :
    IsEigenspaceOrdering A ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}]
      (reducedEigenval 1) := by
  have hθ : Function.Injective (reducedEigenval (R := ℚ) 1) :=
    reducedEigenval_injective 1
  have hdisj : Disjoint (A.eigenspace (-1)) (A.eigenspace 1) :=
    (A.eigenspaces_iSupIndep).pairwiseDisjoint (by norm_num)
  have h0_val : (reducedEigenval (R := ℚ) 1 0) = -1 := by
    simp [reducedEigenval_def]
  have h1_val : (reducedEigenval (R := ℚ) 1 1) = 1 := by
    simp [reducedEigenval_def]; norm_num
  have hne : ∀ i : Fin 2, (![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i :
      Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥ := by
    intro i hbot
    fin_cases i
    · have hm : v₀ ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) := hbot ▸ Submodule.subset_span rfl
      rw [Submodule.mem_bot] at hm
      exact hv₀ hm
    · have hm : v₁ ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) := hbot ▸ Submodule.subset_span rfl
      rw [Submodule.mem_bot] at hm
      exact hv₁ hm
  have hsup : (⨆ i : Fin 2, ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hspan]
    exact sup_le (le_iSup (fun i ↦ ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i) 0)
      (le_iSup (fun i ↦ ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i) 1)
  have hmem0 : v₀ ∈ A.eigenspace (-1) := mem_eigenspace_iff.mpr hAv₀
  have hmem1 : v₁ ∈ A.eigenspace 1 := mem_eigenspace_iff.mpr hAv₁
  refine ⟨hθ, fun i ↦ ?_, hne, hsup⟩
  fin_cases i
  · change Submodule.span ℚ {v₀} = A.eigenspace (reducedEigenval 1 0)
    rw [h0_val]
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem0)) fun w hw ↦ ?_
    have hw_top : w ∈ Submodule.span ℚ {v₀} ⊔ Submodule.span ℚ {v₁} := hspan ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hw_top with ⟨x, hx, y, hy, hxy⟩
    have hx_eig : x ∈ A.eigenspace (-1) :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem0)) hx
    have hy_eig : y ∈ A.eigenspace 1 :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem1)) hy
    have hy_mem : y ∈ A.eigenspace (-1) := by
      have : y = w - x := by rw [← hxy]; abel
      rw [this]
      exact Submodule.sub_mem _ hw hx_eig
    have hy0 : y = 0 := Submodule.disjoint_def.mp hdisj y hy_mem hy_eig
    rw [← hxy, hy0, add_zero]
    exact hx
  · change Submodule.span ℚ {v₁} = A.eigenspace (reducedEigenval 1 1)
    rw [h1_val]
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem1)) fun w hw ↦ ?_
    have hw_top : w ∈ Submodule.span ℚ {v₀} ⊔ Submodule.span ℚ {v₁} := hspan ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hw_top with ⟨x, hx, y, hy, hxy⟩
    have hx_eig : x ∈ A.eigenspace (-1) :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem0)) hx
    have hy_eig : y ∈ A.eigenspace 1 :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem1)) hy
    have hx_mem : x ∈ A.eigenspace 1 := by
      have : x = w - y := by rw [← hxy]; abel
      rw [this]
      exact Submodule.sub_mem _ hw hy_eig
    have hx0 : x = 0 := Submodule.disjoint_def.mp hdisj x hx_eig hx_mem
    rw [← hxy, hx0, zero_add]
    exact hy

private lemma bijOn_span_singleton {C : Module.End ℚ (Fin 2 → ℚ)}
    {v w : Fin 2 → ℚ} (hw : w ≠ 0) {c : ℚ} (hc : c ≠ 0) (hCv : C v = c • w) :
    Set.BijOn (⇑C) (Submodule.span ℚ {v} : Set (Fin 2 → ℚ))
      (Submodule.span ℚ {w} : Set (Fin 2 → ℚ)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hCv, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smul, hCv, smul_smul] at hxy
    have hsub : ((a * c - b * c) • w) = 0 := by rw [sub_smul, hxy, sub_self]
    have hcoeff : a * c - b * c = 0 := (smul_eq_zero.mp hsub).resolve_right hw
    have hab : a = b := mul_right_cancel₀ hc (sub_eq_zero.mp hcoeff)
    rw [hab]
  · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨(b * c⁻¹) • v, Submodule.mem_span_singleton.mpr ⟨b * c⁻¹, rfl⟩, ?_⟩
    rw [map_smul, hCv, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

private lemma map_pair_succ_fin_two {C : Module.End ℚ (Fin 2 → ℚ)} {v₀ v₁ : Fin 2 → ℚ}
    (hspan : Submodule.span ℚ {v₀} ⊔ Submodule.span ℚ {v₁} = ⊤)
    {c : ℚ} (hCv₁ : C v₁ = c • v₁) (i : Fin 2) :
    (![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i).map C ≤
      ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i ⊔
        subAt ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] ((i : ℤ) + 1) := by
  fin_cases i
  · change (Submodule.span ℚ {v₀}).map C ≤ Submodule.span ℚ {v₀} ⊔ subAt _ 1
    rw [show subAt ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] (1 : ℤ) =
        Submodule.span ℚ {v₁} from subAt_natCast _ (by decide : 1 ≤ 1), hspan]
    exact le_top
  · change (Submodule.span ℚ {v₁}).map C ≤ Submodule.span ℚ {v₁} ⊔ subAt _ (2 : ℤ)
    rw [subAt_gt _ (by decide : (1 : ℤ) < 2), sup_bot_eq, Submodule.map_span,
      Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hCv₁]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma map_pair_pred_fin_two {C : Module.End ℚ (Fin 2 → ℚ)} {v₀ v₁ : Fin 2 → ℚ}
    (hspan : Submodule.span ℚ {v₀} ⊔ Submodule.span ℚ {v₁} = ⊤)
    {c : ℚ} (hCv₀ : C v₀ = c • v₀) (i : Fin 2) :
    (![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i).map C ≤
      subAt ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] ((i : ℤ) - 1) ⊔
        ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i := by
  fin_cases i
  · change (Submodule.span ℚ {v₀}).map C ≤ subAt _ (-1) ⊔ Submodule.span ℚ {v₀}
    rw [subAt_neg_one, bot_sup_eq, Submodule.map_span, Set.image_singleton, Submodule.span_le,
      Set.singleton_subset_iff, SetLike.mem_coe, hCv₀]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · change (Submodule.span ℚ {v₁}).map C ≤ subAt _ (0 : ℤ) ⊔ Submodule.span ℚ {v₁}
    rw [show subAt ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] (0 : ℤ) =
        Submodule.span ℚ {v₀} from subAt_natCast _ (by decide : 0 ≤ 1), hspan]
    exact le_top

/-- Positive non-vacuity witness: there exists a `2 × 2` reduced bidiagonal triple (and hence
a reduced bidiagonal pair and a bidiagonal pair) on `Fin 2 → ℚ`. -/
theorem exists_isReducedBidiagonalTriple_fin_two :
    ∃ A A' A'' : Module.End ℚ (Fin 2 → ℚ),
      IsReducedBidiagonalTriple A A' A'' ∧
        IsReducedBidiagonalPair A A' ∧
        FormsBidiagonalPair A A' ∧
        FormsBidiagonalTriple A A' A'' := by
  let mX : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 : ℚ) else -1) else 0
  let mY : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (-1 : ℚ) else -2)
      else (if j = 0 then 0 else 1)
  let mZ : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (-1 : ℚ) else 0)
      else (if j = 0 then 2 else 1)
  let A : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' mX
  let A' : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' mY
  let A'' : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' mZ
  let e₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℚ := fun i ↦ if i = 1 then 1 else 0
  let u : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else -1
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congr_fun h 1
  have hu : u ≠ 0 := fun h ↦ by simpa [u] using congr_fun h 0
  have htop_e : Submodule.span ℚ {e₁} ⊔ Submodule.span ℚ {e₀} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 1 • e₁ + v 0 • e₀ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨v 1, rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩))
  have htop_eu : Submodule.span ℚ {e₀} ⊔ Submodule.span ℚ {u} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = (v 0 + v 1) • e₀ + (-v 1) • u := by
      ext i; fin_cases i <;> simp [e₀, u]
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨v 0 + v 1, rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨-v 1, rfl⟩))
  have htop_ue : Submodule.span ℚ {u} ⊔ Submodule.span ℚ {e₁} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • u + (v 0 + v 1) • e₁ := by
      ext i; fin_cases i <;> simp [u, e₁]
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨v 0 + v 1, rfl⟩))
  have hAe₁ : A e₁ = (-1 : ℚ) • e₁ := by
    ext i; fin_cases i <;> simp [A, mX, e₁, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hAe₀ : A e₀ = (1 : ℚ) • e₀ := by
    ext i; fin_cases i <;> simp [A, mX, e₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hA'e₀ : A' e₀ = (-1 : ℚ) • e₀ := by
    ext i; fin_cases i <;> simp [A', mY, e₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hA'u : A' u = (1 : ℚ) • u := by
    ext i; fin_cases i <;> simp [A', mY, u, Matrix.toLin'_apply, Matrix.mulVec, dotProduct];
      norm_num
  have hA''u : A'' u = (-1 : ℚ) • u := by
    ext i; fin_cases i <;> simp [A'', mZ, u, Matrix.toLin'_apply, Matrix.mulVec, dotProduct];
      norm_num
  have hA''e₁ : A'' e₁ = (1 : ℚ) • e₁ := by
    ext i; fin_cases i <;> simp [A'', mZ, e₁, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  let W : Fin 2 → Submodule ℚ (Fin 2 → ℚ) := ![Submodule.span ℚ {e₁}, Submodule.span ℚ {e₀}]
  let W' : Fin 2 → Submodule ℚ (Fin 2 → ℚ) := ![Submodule.span ℚ {e₀}, Submodule.span ℚ {u}]
  let W'' : Fin 2 → Submodule ℚ (Fin 2 → ℚ) := ![Submodule.span ℚ {u}, Submodule.span ℚ {e₁}]
  have hW : IsEigenspaceOrdering A W (reducedEigenval 1) :=
    eigenspaceOrdering_fin_two e₁ e₀ he₁ he₀ hAe₁ hAe₀ htop_e
  have hW' : IsEigenspaceOrdering A' W' (reducedEigenval 1) :=
    eigenspaceOrdering_fin_two e₀ u he₀ hu hA'e₀ hA'u htop_eu
  have hW'' : IsEigenspaceOrdering A'' W'' (reducedEigenval 1) :=
    eigenspaceOrdering_fin_two u e₁ hu he₁ hA''u hA''e₁ htop_ue
  have htrip : IsBidiagonalTripleOrdering A A' A'' W W' W''
      (reducedEigenval 1) (reducedEigenval 1) (reducedEigenval 1) := by
    refine ⟨hW, hW', hW'',
      map_pair_succ_fin_two htop_e hA'e₀,
      map_pair_pred_fin_two htop_e hA''e₁,
      map_pair_succ_fin_two htop_eu hA''u,
      map_pair_pred_fin_two htop_eu hAe₀,
      map_pair_succ_fin_two htop_ue hAe₁,
      map_pair_pred_fin_two htop_ue hA'u,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; fin_cases i
      · refine bijOn_span_singleton he₀ (by norm_num : (4 : ℚ) ≠ 0) ?_
        ext j; fin_cases j <;>
          simp [A, A', mX, mY, e₀, e₁, LinearMap.sub_apply, Matrix.toLin'_apply,
            Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, dotProduct]; norm_num
      · dsimp at hi; omega
    · intro i hi; fin_cases i
      · refine bijOn_span_singleton he₁ (by norm_num : (4 : ℚ) ≠ 0) ?_
        ext j; fin_cases j <;>
          simp [A, A'', mX, mZ, e₀, e₁, LinearMap.sub_apply, Matrix.toLin'_apply,
            Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, dotProduct]; norm_num
      · dsimp at hi; omega
    · intro i hi; fin_cases i
      · refine bijOn_span_singleton hu (by norm_num : (4 : ℚ) ≠ 0) ?_
        ext j; fin_cases j <;>
          simp [A', A'', mY, mZ, e₀, u, LinearMap.sub_apply, Matrix.toLin'_apply,
            Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, dotProduct] <;> norm_num
      · dsimp at hi; omega
    · intro i hi; fin_cases i
      · refine bijOn_span_singleton he₀ (by norm_num : (4 : ℚ) ≠ 0) ?_
        ext j; fin_cases j <;>
          simp [A, A', mX, mY, e₀, u, LinearMap.sub_apply, Matrix.toLin'_apply,
            Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, dotProduct]; norm_num
      · dsimp at hi; omega
    · intro i hi; fin_cases i
      · refine bijOn_span_singleton he₁ (by norm_num : (-4 : ℚ) ≠ 0) ?_
        ext j; fin_cases j <;>
          simp [A, A'', mX, mZ, e₁, u, LinearMap.sub_apply, Matrix.toLin'_apply,
            Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, dotProduct]; norm_num
      · dsimp at hi; omega
    · intro i hi; fin_cases i
      · refine bijOn_span_singleton hu (by norm_num : (-4 : ℚ) ≠ 0) ?_
        ext j; fin_cases j <;>
          simp [A', A'', mY, mZ, e₁, u, LinearMap.sub_apply, Matrix.toLin'_apply,
            Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, dotProduct] <;> norm_num
      · dsimp at hi; omega
  have hred : IsReducedBidiagonalTriple A A' A'' := ⟨1, W, W', W'', htrip⟩
  exact ⟨A, A', A'', hred, hred.toReducedPair₁₂, hred.toReducedPair₁₂.formsBidiagonalPair,
    hred.formsBidiagonalTriple⟩

/-- Negative non-tautology witness: on `Fin 2 → ℚ`, `(diag(0, 1), diag(0, 1))` does not form
a bidiagonal pair. -/
theorem exists_not_formsBidiagonalPair_fin_two :
    ∃ A : Module.End ℚ (Fin 2 → ℚ), ¬ FormsBidiagonalPair A A := by
  let A : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' (Matrix.diagonal ![0, 1])
  refine ⟨A, ?_⟩
  rintro ⟨d, D, W, W', θ, θ', hord⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have htop : W 0 = ⊤ := by
      rw [← hord.1.2.2.2]
      exact le_antisymm (le_iSup W 0) (iSup_le fun i ↦ by fin_cases i; exact le_rfl)
    let e₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℚ := fun i ↦ if i = 1 then 1 else 0
    have he₀ : A e₀ = θ 0 • e₀ := hord.1.apply_mem (htop ▸ Submodule.mem_top)
    have he₁ : A e₁ = θ 0 • e₁ := hord.1.apply_mem (htop ▸ Submodule.mem_top)
    have h0 := congr_fun he₀ 0
    have h1 := congr_fun he₁ 1
    simp [A, e₀, e₁, Matrix.toLin'_apply, Matrix.mulVec_diagonal] at h0 h1
    linarith
  · have hbij := hord.2.2.2.2.1 0 (by simp)
    simp only [Fin.val_zero, mul_zero, tsub_zero] at hbij
    have hzero : (A * A - A * A) ^ d = 0 := by
      rw [sub_self, zero_pow hd.ne']
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hord.1.2.2.1 ⟨d, by omega⟩)
    obtain ⟨x, _, hxw⟩ := hbij.surjOn hw
    rw [hzero, LinearMap.zero_apply] at hxw
    exact hw0 hxw.symm

end Witnesses

end PaperLib.Module.End
