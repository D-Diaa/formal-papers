module

public import PaperLib.Optimization.FirstOrder.Hobo.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Finset.Sort

/-!
# Binary Mode Tensor Contraction and Higher-Order Ising Spin Compilation

Native tensor-network and Ising spin compilation of Higher-Order Binary Optimization (HOBO)
objectives without auxiliary quadratization variables, built on
`Optimization.Hobo.evalPseudoBoolean`, `Optimization.Hobo.mobiusCoeffs`,
`Optimization.Hobo.pseudoBooleanDeg`, `Optimization.Hobo.IsHOBOMinSol`, and
`Optimization.Qubo.isingBinaryEquiv`:
(1) order-`n` binary mode tensor compilation and rank-`1` contraction (`modeTupleEquivFinset`,
`compileModeTensorLinearEquiv`, `contractModeTensor_compileModeTensor`),
(2) order-`d` homogeneous interaction tensor multilinearization and `{0, 1}^V` surjectivity
(`evalInteractionTensor`, `interactionTensorToPseudoBoolean`),
(3) higher-order Ising compilation, Fourier–Walsh spin orthogonality, degree invariance, and
ground-state bijection (`hoboIsingLinearEquiv`, `fourierWalshCoeffs`, `IsIsingGroundState`), and
(4) three-spin cubic benchmark `tensorIsingCubeCoeffs` and diagonal Pauli-`Z` eigenvalue action
`pauliZDiagHam_hoboToIsing_single`.

## Main definitions

- `PaperLib.Optimization.Hobo.modeTupleToFinset`, `PaperLib.Optimization.Hobo.finsetToModeTuple`,
  `PaperLib.Optimization.Hobo.modeTupleEquivFinset`,
  `PaperLib.Optimization.Hobo.compileModeTensor`,
  `PaperLib.Optimization.Hobo.compileModeTensorLinearEquiv`,
  `PaperLib.Optimization.Hobo.rankOneModeTensor`, `PaperLib.Optimization.Hobo.contractModeTensor`,
  `PaperLib.Optimization.Hobo.evalInteractionTensor`,
  `PaperLib.Optimization.Hobo.interactionTensorToPseudoBoolean`.
- `PaperLib.Optimization.Hobo.hoboToIsing`, `PaperLib.Optimization.Hobo.isingToHobo`,
  `PaperLib.Optimization.Hobo.hoboIsingLinearEquiv`, `PaperLib.Optimization.Hobo.spinChar`,
  `PaperLib.Optimization.Hobo.isingSpinFinset`, `PaperLib.Optimization.Hobo.fourierWalshCoeffs`,
  `PaperLib.Optimization.Hobo.IsIsingGroundState`,
  `PaperLib.Optimization.Hobo.hoboMinSolEquivIsingGroundState`.
- `PaperLib.Optimization.Hobo.tensorIsingCubeCoeffs`, `PaperLib.Optimization.Hobo.pauliZDiagHam`.

## Main results

- `PaperLib.Optimization.Hobo.contractModeTensor_compileModeTensor`,
  `PaperLib.Optimization.Hobo.evalInteractionTensor_eq_evalPseudoBoolean`,
  `PaperLib.Optimization.Hobo.exists_interactionTensorToPseudoBoolean_eq_iff`.
- `PaperLib.Optimization.Hobo.sum_isingSpinFinset_spinChar_mul`,
  `PaperLib.Optimization.Hobo.evalPseudoBoolean_fourierWalshCoeffs`,
  `PaperLib.Optimization.Hobo.evalPseudoBoolean_eq_on_isingSpin_iff`,
  `PaperLib.Optimization.Hobo.pseudoBooleanDeg_hoboToIsing`,
  `PaperLib.Optimization.Hobo.isIsingGroundState_hoboToIsing_iff`,
  `PaperLib.Optimization.Hobo.sInf_evalPseudoBoolean_binary_eq_sInf_isingSpin`.
- `PaperLib.Optimization.Hobo.hoboToIsing_tensorIsingCubeCoeffs_couplings`,
  `PaperLib.Optimization.Hobo.isIsingGroundState_tensorIsingCubeCoeffs_iff`,
  `PaperLib.Optimization.Hobo.pauliZDiagHam_hoboToIsing_single`.

## References

- E. Boros and P. L. Hammer, *Pseudo-Boolean optimization*, Discrete Appl. Math. **123** (2002),
  155–225, `doi:10.1016/s0166-218x(01)00341-9`.
- A. Lucas, *Ising formulations of many NP problems*, Front. Phys. **2** (2014),
  `doi:10.3389/fphy.2014.00005`.
- Y. Crama and P. L. Hammer, *Boolean Functions*, Cambridge Univ. Press (2011),
  `doi:10.1017/cbo9780511852008`.
-/

public section

open Optimization.Hobo

namespace PaperLib.Optimization.Hobo

/-! ### Order-`n` binary mode tensor compilation and rank-`1` contraction -/

section ModeTupleEquiv

/-- Maps an `n`-tuple of binary mode indices `b : Fin n → Fin 2` to `{i : Fin n | b i = 1}`. -/
@[expose] def modeTupleToFinset {n : ℕ} (b : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ b i = 1

@[simp, grind =] lemma mem_modeTupleToFinset {n : ℕ} (b : Fin n → Fin 2) (i : Fin n) :
    i ∈ modeTupleToFinset b ↔ b i = 1 := by simp [modeTupleToFinset]

/-- Maps `S : Finset (Fin n)` to its characteristic mode tuple `fun i ↦ if i ∈ S then 1 else 0`. -/
@[expose] def finsetToModeTuple {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin 2 :=
  fun i ↦ if i ∈ S then 1 else 0

@[grind =] lemma finsetToModeTuple_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    finsetToModeTuple S i = if i ∈ S then 1 else 0 := rfl

/-- `modeTupleToFinset` is a left inverse to `finsetToModeTuple`. -/
@[simp] theorem modeTupleToFinset_finsetToModeTuple {n : ℕ} (S : Finset (Fin n)) :
    modeTupleToFinset (finsetToModeTuple S) = S := by
  ext i; simp [finsetToModeTuple_apply]

/-- `finsetToModeTuple` is a left inverse to `modeTupleToFinset`. -/
@[simp] theorem finsetToModeTuple_modeTupleToFinset {n : ℕ} (b : Fin n → Fin 2) :
    finsetToModeTuple (modeTupleToFinset b) = b := by
  ext i; simp only [finsetToModeTuple_apply, mem_modeTupleToFinset]
  match b i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Canonical bijection between binary mode tuples `Fin n → Fin 2` and subsets `Finset (Fin n)`. -/
@[expose] def modeTupleEquivFinset (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun := modeTupleToFinset
  invFun := finsetToModeTuple
  left_inv := finsetToModeTuple_modeTupleToFinset
  right_inv := modeTupleToFinset_finsetToModeTuple

@[simp, grind =] lemma modeTupleEquivFinset_apply (n : ℕ) (b : Fin n → Fin 2) :
    modeTupleEquivFinset n b = modeTupleToFinset b := rfl

@[simp, grind =] lemma modeTupleEquivFinset_symm_apply (n : ℕ) (S : Finset (Fin n)) :
    (modeTupleEquivFinset n).symm S = finsetToModeTuple S := rfl

/-- Compiles `c : Finset (Fin n) → R` into an order-`n` binary mode tensor `(Fin n → Fin 2) → R`. -/
@[expose] def compileModeTensor {n : ℕ} {R : Type*} (c : Finset (Fin n) → R) :
    (Fin n → Fin 2) → R :=
  fun b ↦ c (modeTupleToFinset b)

@[grind =] lemma compileModeTensor_apply {n : ℕ} {R : Type*} (c : Finset (Fin n) → R)
    (b : Fin n → Fin 2) : compileModeTensor c b = c (modeTupleToFinset b) := rfl

/-- `R`-linear equivalence between subset-monomial coefficient families `Finset (Fin n) → R` and
order-`n` binary mode tensors `(Fin n → Fin 2) → R`. -/
@[expose] def compileModeTensorLinearEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (Finset (Fin n) → R) ≃ₗ[R] ((Fin n → Fin 2) → R) where
  toFun := compileModeTensor
  invFun T S := T (finsetToModeTuple S)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv c := by ext S; simp [compileModeTensor_apply]
  right_inv T := by ext b; simp [compileModeTensor_apply]

@[simp, grind =] lemma compileModeTensorLinearEquiv_apply (n : ℕ) (R : Type*) [CommRing R]
    (c : Finset (Fin n) → R) : compileModeTensorLinearEquiv n R c = compileModeTensor c := rfl

@[simp, grind =] lemma compileModeTensorLinearEquiv_symm_apply (n : ℕ) (R : Type*) [CommRing R]
    (T : (Fin n → Fin 2) → R) (S : Finset (Fin n)) :
    (compileModeTensorLinearEquiv n R).symm T S = T (finsetToModeTuple S) := rfl

end ModeTupleEquiv

section ModeTensorContraction

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Rank-`1` product mode tensor `⨂_{i=0}^{n-1} (1, x i)` evaluated at `b : Fin n → Fin 2`. -/
@[expose] def rankOneModeTensor (x : Fin n → R) (b : Fin n → Fin 2) : R :=
  ∏ i : Fin n, if b i = 0 then 1 else x i

@[grind =] lemma rankOneModeTensor_apply (x : Fin n → R) (b : Fin n → Fin 2) :
    rankOneModeTensor x b = ∏ i : Fin n, if b i = 0 then 1 else x i := rfl

private lemma rankOneModeTensor_eq_prod_modeTupleToFinset (x : Fin n → R) (b : Fin n → Fin 2) :
    rankOneModeTensor x b = ∏ i ∈ modeTupleToFinset b, x i := by
  rw [rankOneModeTensor_apply, modeTupleToFinset, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  match b i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Full inner-product contraction of `T : (Fin n → Fin 2) → R` against `rankOneModeTensor x`. -/
@[expose] def contractModeTensor (T : (Fin n → Fin 2) → R) (x : Fin n → R) : R :=
  ∑ b : Fin n → Fin 2, T b * rankOneModeTensor x b

@[grind =] lemma contractModeTensor_apply (T : (Fin n → Fin 2) → R) (x : Fin n → R) :
    contractModeTensor T x = ∑ b : Fin n → Fin 2, T b * rankOneModeTensor x b := rfl

/-- **Binary Mode Tensor Contraction Identity**: for every `x : Fin n → R` (not merely binary `x`),
contracting `compileModeTensor c` with `rankOneModeTensor x` equals `evalPseudoBoolean c x`. -/
theorem contractModeTensor_compileModeTensor (c : Finset (Fin n) → R) (x : Fin n → R) :
    contractModeTensor (compileModeTensor c) x = evalPseudoBoolean c x := by
  rw [contractModeTensor_apply, evalPseudoBoolean_def, ← Equiv.sum_comp (modeTupleEquivFinset n)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [modeTupleEquivFinset_apply, compileModeTensor_apply,
    rankOneModeTensor_eq_prod_modeTupleToFinset]

end ModeTensorContraction

/-- Global binary HOBO minimizers of `c : Finset (Fin n) → ℝ` coincide with binary vectors
minimizing `contractModeTensor (compileModeTensor c)`. -/
theorem isHOBOMinSol_iff_contractModeTensor_le {n : ℕ} (c : Finset (Fin n) → ℝ) (x : Fin n → ℝ) :
    IsHOBOMinSol c x ↔ PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' →
        contractModeTensor (compileModeTensor c) x ≤
          contractModeTensor (compileModeTensor c) x' := by
  simp_rw [isHOBOMinSol_iff, contractModeTensor_compileModeTensor]

/-! ### Order-`d` homogeneous interaction tensor contraction and multilinearization -/

section InteractionTensor

private lemma prod_tuple_eq_prod_image_of_isBinaryVec {V R : Type*} [DecidableEq V] [CommRing R]
    {d : ℕ} (idx : Fin d → V) {x : V → R} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    (∏ r : Fin d, x (idx r)) = ∏ v ∈ Finset.univ.image idx, x v := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := idx)
    (fun r _ ↦ Finset.mem_image_of_mem idx (Finset.mem_univ r))]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hv
  have hne : (Finset.univ.filter fun r : Fin d ↦ idx r = idx r₀).Nonempty :=
    ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, rfl⟩⟩
  have hconst : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ idx r = idx r₀), x (idx r)) =
      x (idx r₀) ^ (Finset.univ.filter (fun r : Fin d ↦ idx r = idx r₀)).card :=
    (Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]).trans
      (Finset.prod_const _)
  rw [hconst]
  rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx (idx r₀) with h0 | h1
  · rw [h0, zero_pow hne.card_pos.ne']
  · rw [h1, one_pow]

private noncomputable def padFinsetTuple {V : Type*} (d : ℕ) (S : Finset V)
    (hS : S.Nonempty) : Fin d → V :=
  let L := S.toList
  have _hL : 0 < L.length := by rw [Finset.length_toList]; exact hS.card_pos
  fun r ↦ L[min r.1 (L.length - 1)]'(by omega)

private lemma padFinsetTuple_congr {V : Type*} (d : ℕ) {S₁ S₂ : Finset V} (h : S₁ = S₂)
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    padFinsetTuple d S₁ h₁ = padFinsetTuple d S₂ h₂ := by subst h; rfl

private lemma image_padFinsetTuple {V : Type*} [DecidableEq V] {d : ℕ} {S : Finset V}
    (hS : S.Nonempty) (hcard : S.card ≤ d) :
    Finset.univ.image (padFinsetTuple d S hS) = S := by
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, padFinsetTuple]
  refine ⟨fun ⟨_, hr⟩ ↦ hr ▸ Finset.mem_toList.mp (List.getElem_mem _), fun hv ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hv)
  have hlen : S.toList.length = S.card := Finset.length_toList S
  exact ⟨⟨k, by omega⟩, by simp [hlen, Nat.min_eq_left (by omega : k ≤ S.card - 1)]⟩

variable {V R : Type*} [Fintype V] [CommRing R] {d : ℕ}

/-- Evaluates an order-`d` homogeneous interaction tensor `W : (Fin d → V) → R` at `x : V → R`. -/
@[expose] def evalInteractionTensor (W : (Fin d → V) → R) (x : V → R) : R :=
  ∑ idx : Fin d → V, W idx * ∏ r : Fin d, x (idx r)

@[grind =] lemma evalInteractionTensor_apply (W : (Fin d → V) → R) (x : V → R) :
    evalInteractionTensor W x = ∑ idx : Fin d → V, W idx * ∏ r : Fin d, x (idx r) := rfl

/-- Multilinearizes `W : (Fin d → V) → R` by summing `W idx` over all `d`-tuples with image `S`. -/
noncomputable def interactionTensorToPseudoBoolean (W : (Fin d → V) → R) (S : Finset V) : R := by
  classical exact
    ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → V ↦ Finset.univ.image idx = S), W idx

/-- Definitional expansion of `interactionTensorToPseudoBoolean` under decidable equality on `V`. -/
theorem interactionTensorToPseudoBoolean_def [DecidableEq V] (W : (Fin d → V) → R)
    (S : Finset V) :
    interactionTensorToPseudoBoolean W S =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → V ↦ Finset.univ.image idx = S), W idx := by
  unfold interactionTensorToPseudoBoolean
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have himg : @Finset.image _ _ (Classical.decEq V) idx Finset.univ = Finset.univ.image idx := by
    ext v; simp
  rw [himg]

/-- `interactionTensorToPseudoBoolean W` is order-bounded by `d`. -/
theorem isOrderBounded_interactionTensorToPseudoBoolean (W : (Fin d → V) → R) :
    IsOrderBounded d (interactionTensorToPseudoBoolean W) := by
  classical
  intro S hS; rw [interactionTensorToPseudoBoolean_def]
  refine Finset.sum_eq_zero fun idx hidx ↦ ?_
  have hle : S.card ≤ d :=
    (congrArg Finset.card (Finset.mem_filter.mp hidx).2).symm.trans_le
      (Finset.card_image_le.trans_eq (Finset.card_fin d))
  exact absurd hle (not_le_of_gt hS)

/-- The multilinear degree of `interactionTensorToPseudoBoolean W` is at most `d`. -/
theorem pseudoBooleanDeg_interactionTensorToPseudoBoolean_le (W : (Fin d → V) → R) :
    pseudoBooleanDeg (interactionTensorToPseudoBoolean W) ≤ d :=
  pseudoBooleanDeg_le_iff.mpr (isOrderBounded_interactionTensorToPseudoBoolean W)

/-- Whenever `1 ≤ d`, `interactionTensorToPseudoBoolean W ∅ = 0`. -/
theorem interactionTensorToPseudoBoolean_empty_of_pos (W : (Fin d → V) → R) (hd : 1 ≤ d) :
    interactionTensorToPseudoBoolean W ∅ = 0 := by
  classical
  rw [interactionTensorToPseudoBoolean_def]
  refine Finset.sum_eq_zero fun idx hidx ↦ ?_
  have hmem : idx ⟨0, by omega⟩ ∈ Finset.univ.image idx :=
    Finset.mem_image_of_mem idx (Finset.mem_univ _)
  rw [(Finset.mem_filter.mp hidx).2] at hmem
  exact absurd hmem (Finset.notMem_empty _)

/-- **Interaction-Tensor Multilinearization**: on every binary vector `x : V → R`,
`evalInteractionTensor W x` equals `evalPseudoBoolean (interactionTensorToPseudoBoolean W) x`. -/
theorem evalInteractionTensor_eq_evalPseudoBoolean (W : (Fin d → V) → R) {x : V → R}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    evalInteractionTensor W x = evalPseudoBoolean (interactionTensorToPseudoBoolean W) x := by
  classical
  rw [evalInteractionTensor_apply, evalPseudoBoolean_def]
  simp_rw [interactionTensorToPseudoBoolean_def, Finset.sum_mul]
  have hcongr : (∑ S : Finset V,
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → V ↦ Finset.univ.image idx = S),
          W idx * ∏ v ∈ S, x v) =
      ∑ S : Finset V,
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → V ↦ Finset.univ.image idx = S),
          W idx * ∏ v ∈ Finset.univ.image idx, x v :=
    Finset.sum_congr rfl fun S _ ↦
      Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]
  rw [hcongr, Finset.sum_fiberwise_of_maps_to (g := fun idx : Fin d → V ↦ Finset.univ.image idx)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun idx _ ↦
    congrArg (W idx * ·) (prod_tuple_eq_prod_image_of_isBinaryVec idx hx)

/-- `interactionTensorToPseudoBoolean W` is the unique family agreeing with
`evalInteractionTensor W` on `{0, 1}^V`. -/
theorem eq_interactionTensorToPseudoBoolean_iff (W : (Fin d → V) → R) (c : Finset V → R) :
    c = interactionTensorToPseudoBoolean W ↔
      ∀ x : V → R, PaperLib.UnitCommitment.IsBinaryVec x →
        evalPseudoBoolean c x = evalInteractionTensor W x := by
  rw [← evalPseudoBoolean_eq_on_binary_iff]
  exact forall_congr' fun x ↦ imp_congr_right fun hx ↦ by
    rw [evalInteractionTensor_eq_evalPseudoBoolean W hx]

/-- **Surjectivity of Order-`d` Interaction-Tensor Multilinearization**: for `1 ≤ d`, `c` equals
`interactionTensorToPseudoBoolean W` for some `W : (Fin d → V) → R` iff
`pseudoBooleanDeg c ≤ d ∧ c ∅ = 0`. -/
theorem exists_interactionTensorToPseudoBoolean_eq_iff {c : Finset V → R} (hd : 1 ≤ d) :
    (∃ W : (Fin d → V) → R, interactionTensorToPseudoBoolean W = c) ↔
      pseudoBooleanDeg c ≤ d ∧ c ∅ = 0 := by
  refine ⟨fun ⟨W, hW⟩ ↦ hW ▸ ⟨pseudoBooleanDeg_interactionTensorToPseudoBoolean_le W,
    interactionTensorToPseudoBoolean_empty_of_pos W hd⟩, fun ⟨hdeg, hc0⟩ ↦ ?_⟩
  classical
  have hb : IsOrderBounded d c := pseudoBooleanDeg_le_iff.mp hdeg
  have himg_ne : ∀ idx : Fin d → V, (Finset.univ.image idx).Nonempty :=
    fun idx ↦ ⟨idx ⟨0, by omega⟩, Finset.mem_image_of_mem idx (Finset.mem_univ _)⟩
  let W : (Fin d → V) → R := fun idx ↦
    if idx = padFinsetTuple d (Finset.univ.image idx) (himg_ne idx) then c (Finset.univ.image idx)
    else 0
  refine ⟨W, funext fun S ↦ ?_⟩
  by_cases hS0 : S = ∅
  · subst hS0; rw [interactionTensorToPseudoBoolean_empty_of_pos W hd, hc0]
  · by_cases hSd : S.card ≤ d
    · have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
      have himg₀ : Finset.univ.image (padFinsetTuple d S hS) = S := image_padFinsetTuple hS hSd
      rw [interactionTensorToPseudoBoolean_def, Finset.sum_eq_single (padFinsetTuple d S hS)]
      · have hpad : padFinsetTuple d (Finset.univ.image (padFinsetTuple d S hS))
            (himg_ne (padFinsetTuple d S hS)) = padFinsetTuple d S hS :=
          padFinsetTuple_congr d himg₀ _ hS
        simp only [W, hpad, himg₀, ↓reduceIte]
      · intro idx hidx hne
        have himg : Finset.univ.image idx = S := (Finset.mem_filter.mp hidx).2
        have hpad : padFinsetTuple d (Finset.univ.image idx) (himg_ne idx) =
            padFinsetTuple d S hS := padFinsetTuple_congr d himg _ hS
        simp only [W, hpad, hne, ↓reduceIte]
      · intro hnotMem; simp [himg₀] at hnotMem
    · have hgt : d < S.card := not_le.mp hSd
      rw [isOrderBounded_interactionTensorToPseudoBoolean W S hgt, hb S hgt]

end InteractionTensor

/-! ### Higher-order Ising spin compilation, Fourier–Walsh theory, and ground-state bijection -/

section SpinCharPrelims

variable {V : Type*}

private lemma prod_one_add_mul_eq_sum_powerset {R : Type*} [CommRing R] (T : Finset V)
    (r : R) (y : V → R) :
    (∏ v ∈ T, (1 + r * y v)) = ∑ S ∈ T.powerset, r ^ S.card * ∏ v ∈ S, y v := by
  rw [Finset.prod_one_add]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const]

private lemma binaryToIsing_binaryIndicator_injective :
    Function.Injective
      (fun A : Finset V ↦ Optimization.Qubo.binaryToIsing (binaryIndicator A)) := by
  have hsub : ∀ {A B : Finset V},
      binaryIndicator (R := ℝ) A = binaryIndicator (R := ℝ) B → A ⊆ B := fun h v hvA ↦ by
    by_contra hvB
    have hv := congrFun h v
    rw [binaryIndicator_apply_of_mem hvA, binaryIndicator_apply_of_notMem hvB] at hv
    norm_num at hv
  intro A B hAB
  have hbin : binaryIndicator (R := ℝ) A = binaryIndicator (R := ℝ) B := by
    simpa using congrArg Optimization.Qubo.isingToBinary hAB
  exact Finset.Subset.antisymm (hsub hbin) (hsub hbin.symm)

/-- Parity spin character `χ_S(z) = ∏ v ∈ S, z v` associated with `S : Finset V`. -/
@[expose] def spinChar (S : Finset V) (z : V → ℝ) : ℝ := ∏ v ∈ S, z v

/-- At the empty subset, `spinChar` evaluates identically to `1`. -/
@[simp] theorem spinChar_empty (z : V → ℝ) : spinChar (∅ : Finset V) z = 1 := by simp [spinChar]

private lemma spinChar_mul_spinChar_of_isIsingSpinVec [DecidableEq V] (S T : Finset V) {z : V → ℝ}
    (hz : Optimization.Qubo.IsIsingSpinVec z) :
    spinChar S z * spinChar T z = spinChar (symmDiff S T) z := by
  simp only [spinChar, symmDiff_def]
  have hpS : (∏ v ∈ S, z v) = (∏ v ∈ S \ T, z v) * ∏ v ∈ S ∩ T, z v := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hpT : (∏ v ∈ T, z v) = (∏ v ∈ T \ S, z v) * ∏ v ∈ S ∩ T, z v := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have hdST : Disjoint (S \ T) (T \ S) :=
    Disjoint.mono_right Finset.sdiff_subset Finset.sdiff_disjoint
  have hsq : (∏ v ∈ S ∩ T, z v) * (∏ v ∈ S ∩ T, z v) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ by simpa [sq] using hz.sq_eq_one v
  rw [hpS, hpT]
  calc
    ((∏ v ∈ S \ T, z v) * ∏ v ∈ S ∩ T, z v) * ((∏ v ∈ T \ S, z v) * ∏ v ∈ S ∩ T, z v) =
        ((∏ v ∈ S \ T, z v) * ∏ v ∈ T \ S, z v) * ((∏ v ∈ S ∩ T, z v) * ∏ v ∈ S ∩ T, z v) := by ring
    _ = ∏ v ∈ S \ T ∪ T \ S, z v := by rw [hsq, mul_one, Finset.prod_union hdST]

end SpinCharPrelims

section IsingOperators

variable {V : Type*} [Fintype V]

/-- Compiles `c : Finset V → ℝ` into higher-order Ising couplings `J` under `x = (1 - z) / 2`. -/
noncomputable def hoboToIsing (c : Finset V → ℝ) (S : Finset V) : ℝ := by
  classical exact
    ∑ T ∈ Finset.univ.filter (S ⊆ ·), (-1 : ℝ) ^ S.card * ((2 : ℝ) ^ T.card)⁻¹ * c T

/-- Definitional expansion of `hoboToIsing` under decidable equality on `V`. -/
theorem hoboToIsing_def [DecidableEq V] (c : Finset V → ℝ) (S : Finset V) :
    hoboToIsing c S =
      ∑ T ∈ Finset.univ.filter (S ⊆ ·), (-1 : ℝ) ^ S.card * ((2 : ℝ) ^ T.card)⁻¹ * c T := by
  unfold hoboToIsing; congr! 2

/-- Compiles higher-order Ising couplings `J : Finset V → ℝ` into HOBO coefficients under
`z = 1 - 2 x`. -/
noncomputable def isingToHobo (J : Finset V → ℝ) (S : Finset V) : ℝ := by
  classical exact ∑ T ∈ Finset.univ.filter (S ⊆ ·), (-2 : ℝ) ^ S.card * J T

/-- Definitional expansion of `isingToHobo` under decidable equality on `V`. -/
theorem isingToHobo_def [DecidableEq V] (J : Finset V → ℝ) (S : Finset V) :
    isingToHobo J S = ∑ T ∈ Finset.univ.filter (S ⊆ ·), (-2 : ℝ) ^ S.card * J T := by
  unfold isingToHobo; congr! 2

/-- `hoboToIsing` preserves addition of coefficient families. -/
@[simp] theorem hoboToIsing_add (c₁ c₂ : Finset V → ℝ) :
    hoboToIsing (c₁ + c₂) = hoboToIsing c₁ + hoboToIsing c₂ := by
  classical ext S; simp only [Pi.add_apply, hoboToIsing_def, mul_add, Finset.sum_add_distrib]

/-- `hoboToIsing` commutes with real scalar multiplication. -/
@[simp] theorem hoboToIsing_smul (r : ℝ) (c : Finset V → ℝ) :
    hoboToIsing (r • c) = r • hoboToIsing c := by
  classical
  ext S; simp only [Pi.smul_apply, smul_eq_mul, hoboToIsing_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **HOBO-to-Ising Polynomial Identity**: for every `c : Finset V → ℝ` and every `z : V → ℝ`,
`evalPseudoBoolean (hoboToIsing c) z = evalPseudoBoolean c (Optimization.Qubo.isingToBinary z)`. -/
theorem evalPseudoBoolean_hoboToIsing (c : Finset V → ℝ) (z : V → ℝ) :
    evalPseudoBoolean (hoboToIsing c) z =
      evalPseudoBoolean c (Optimization.Qubo.isingToBinary z) := by
  classical
  rw [evalPseudoBoolean_def, evalPseudoBoolean_def]
  have hprod : ∀ T : Finset V, c T * (∏ v ∈ T, Optimization.Qubo.isingToBinary z v) =
      ∑ S ∈ Finset.univ.filter (· ⊆ T),
        ((-1 : ℝ) ^ S.card * ((2 : ℝ) ^ T.card)⁻¹ * c T) * ∏ v ∈ S, z v := fun T ↦ by
    have hfactor : (∏ v ∈ T, Optimization.Qubo.isingToBinary z v) =
        ∏ v ∈ T, ((2 : ℝ)⁻¹ * (1 + (-1 : ℝ) * z v)) :=
      Finset.prod_congr rfl fun v _ ↦ by rw [Optimization.Qubo.isingToBinary_apply]; ring
    rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, inv_pow,
      prod_one_add_mul_eq_sum_powerset, ← Finset.filter_subset_univ, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hprod, hoboToIsing_def, Finset.sum_mul, Finset.sum_filter]
  exact Finset.sum_comm

/-- **Ising-to-HOBO Polynomial Identity**: for every `J : Finset V → ℝ` and every `x : V → ℝ`,
`evalPseudoBoolean (isingToHobo J) x = evalPseudoBoolean J (Optimization.Qubo.binaryToIsing x)`. -/
theorem evalPseudoBoolean_isingToHobo (J : Finset V → ℝ) (x : V → ℝ) :
    evalPseudoBoolean (isingToHobo J) x =
      evalPseudoBoolean J (Optimization.Qubo.binaryToIsing x) := by
  classical
  rw [evalPseudoBoolean_def, evalPseudoBoolean_def]
  have hprod : ∀ T : Finset V, J T * (∏ v ∈ T, Optimization.Qubo.binaryToIsing x v) =
      ∑ S ∈ Finset.univ.filter (· ⊆ T), ((-2 : ℝ) ^ S.card * J T) * ∏ v ∈ S, x v := fun T ↦ by
    have hbin : (∏ v ∈ T, Optimization.Qubo.binaryToIsing x v) = ∏ v ∈ T, (1 + (-2 : ℝ) * x v) :=
      Finset.prod_congr rfl fun v _ ↦ by rw [Optimization.Qubo.binaryToIsing_apply]; ring
    rw [hbin, prod_one_add_mul_eq_sum_powerset, ← Finset.filter_subset_univ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hprod, isingToHobo_def, Finset.sum_mul, Finset.sum_filter]
  exact Finset.sum_comm

/-- `isingToHobo` is a left inverse to `hoboToIsing`. -/
@[simp] theorem isingToHobo_hoboToIsing (c : Finset V → ℝ) : isingToHobo (hoboToIsing c) = c := by
  rw [← evalPseudoBoolean_eq_on_binary_iff]; intro x _
  rw [evalPseudoBoolean_isingToHobo, evalPseudoBoolean_hoboToIsing,
    Optimization.Qubo.isingToBinary_binaryToIsing]

/-- `hoboToIsing` is a left inverse to `isingToHobo`. -/
@[simp] theorem hoboToIsing_isingToHobo (J : Finset V → ℝ) : hoboToIsing (isingToHobo J) = J := by
  rw [← evalPseudoBoolean_eq_on_binary_iff]; intro z _
  rw [evalPseudoBoolean_hoboToIsing, evalPseudoBoolean_isingToHobo,
    Optimization.Qubo.binaryToIsing_isingToBinary]

end IsingOperators

/-- `ℝ`-linear automorphism of `Finset V → ℝ` compiling HOBO coefficients to higher-order Ising
couplings, with inverse `isingToHobo`. -/
@[expose] noncomputable def hoboIsingLinearEquiv (V : Type*) [Fintype V] :
    (Finset V → ℝ) ≃ₗ[ℝ] (Finset V → ℝ) where
  toFun := hoboToIsing
  invFun := isingToHobo
  map_add' := hoboToIsing_add
  map_smul' := hoboToIsing_smul
  left_inv := isingToHobo_hoboToIsing
  right_inv := hoboToIsing_isingToHobo

@[simp, grind =] lemma hoboIsingLinearEquiv_apply (V : Type*) [Fintype V] (c : Finset V → ℝ) :
    hoboIsingLinearEquiv V c = hoboToIsing c := rfl

@[simp, grind =] lemma hoboIsingLinearEquiv_symm_apply (V : Type*) [Fintype V] (J : Finset V → ℝ) :
    (hoboIsingLinearEquiv V).symm J = isingToHobo J := rfl

/-! ### Spin hypercube and Fourier–Walsh orthogonality and uniqueness -/

/-- Finite spin hypercube `{-1, 1}^V` realized as a `Finset (V → ℝ)` via
`Optimization.Qubo.binaryToIsing ∘ binaryIndicator`. -/
noncomputable def isingSpinFinset (V : Type*) [Fintype V] : Finset (V → ℝ) := by
  classical exact
    Finset.univ.image fun A : Finset V ↦ Optimization.Qubo.binaryToIsing (binaryIndicator A)

/-- The spin hypercube `isingSpinFinset V` has exact cardinality `2 ^ Fintype.card V`. -/
@[simp] theorem card_isingSpinFinset (V : Type*) [Fintype V] :
    (isingSpinFinset V).card = 2 ^ Fintype.card V := by
  classical
  unfold isingSpinFinset
  rw [Finset.card_image_of_injective _ binaryToIsing_binaryIndicator_injective,
    Finset.card_univ, Fintype.card_finset]

section IsingFourierAndGroundStates

variable {V : Type*} [Fintype V]

/-- Membership in `isingSpinFinset V` characterizes Ising spin vectors `z ∈ {-1, 1}^V`. -/
@[simp, grind =] theorem mem_isingSpinFinset_iff {z : V → ℝ} :
    z ∈ isingSpinFinset V ↔ Optimization.Qubo.IsIsingSpinVec z := by
  classical
  unfold isingSpinFinset; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨A, hA⟩ ↦ hA ▸ (Optimization.Qubo.isIsingSpinVec_binaryToIsing_iff _).mpr
    (isBinaryVec_binaryIndicator A), fun hz ↦ ?_⟩
  have hx := (Optimization.Qubo.isBinaryVec_isingToBinary_iff z).mpr hz
  exact ⟨Finset.univ.filter (fun v ↦ Optimization.Qubo.isingToBinary z v = 1), by
    rw [← eq_binaryIndicator_filter_of_isBinaryVec hx,
      Optimization.Qubo.binaryToIsing_isingToBinary]⟩

private lemma sum_isingSpinFinset_spinChar (U : Finset V) :
    ∑ z ∈ isingSpinFinset V, spinChar U z =
      if U.Nonempty then 0 else (2 : ℝ) ^ Fintype.card V := by
  classical
  by_cases hU : U.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hU
    let flip : (V → ℝ) → (V → ℝ) := fun z ↦ Function.update z v₀ (-z v₀)
    have hflip_invol : ∀ z : V → ℝ, flip (flip z) = z := fun z ↦ by
      ext v; by_cases hv : v = v₀ <;> simp [flip, hv]
    have hflip_mem : ∀ z ∈ isingSpinFinset V, flip z ∈ isingSpinFinset V := fun z hz ↦ by
      rw [mem_isingSpinFinset_iff, Optimization.Qubo.isIsingSpinVec_iff] at hz ⊢
      intro v; by_cases hv : v = v₀
      · subst hv; rcases hz v with h1 | hm1 <;> [right; left] <;> simp [flip, *]
      · simpa [flip, hv] using hz v
    have hflip_char : ∀ z : V → ℝ, spinChar U (flip z) = -spinChar U z := fun z ↦ by
      simp only [spinChar]
      rw [← Finset.mul_prod_erase U _ hv₀, ← Finset.mul_prod_erase U _ hv₀]
      have herase : (∏ v ∈ U.erase v₀, flip z v) = ∏ v ∈ U.erase v₀, z v :=
        Finset.prod_congr rfl fun v hv ↦ by simp [flip, (Finset.mem_erase.mp hv).1]
      simp [flip, herase]
    have hbij : ∑ z ∈ isingSpinFinset V, spinChar U (flip z) =
        ∑ w ∈ isingSpinFinset V, spinChar U w :=
      Finset.sum_nbij' flip flip hflip_mem hflip_mem
        (fun z _ ↦ hflip_invol z) (fun w _ ↦ hflip_invol w) (fun _ _ ↦ rfl)
    simp_rw [hflip_char, Finset.sum_neg_distrib] at hbij
    simp only [show U.Nonempty from ⟨v₀, hv₀⟩, ↓reduceIte]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]; simp

/-- **Fourier–Walsh Spin Orthogonality**: parity spin characters on `{-1, 1}^V` satisfy
`∑ z ∈ isingSpinFinset V, spinChar S z * spinChar T z = 2 ^ Fintype.card V` when `S = T` and `0`
when `S ≠ T`. -/
theorem sum_isingSpinFinset_spinChar_mul [DecidableEq V] (S T : Finset V) :
    ∑ z ∈ isingSpinFinset V, spinChar S z * spinChar T z =
      if S = T then (2 : ℝ) ^ Fintype.card V else 0 := by
  have hcongr : ∑ z ∈ isingSpinFinset V, spinChar S z * spinChar T z =
      ∑ z ∈ isingSpinFinset V, spinChar (symmDiff S T) z :=
    Finset.sum_congr rfl fun z hz ↦
      spinChar_mul_spinChar_of_isIsingSpinVec S T (mem_isingSpinFinset_iff.mp hz)
  rw [hcongr, sum_isingSpinFinset_spinChar]
  by_cases hST : S = T
  · subst hST; simp
  · simp [hST, Finset.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hST)]

/-- Fourier–Walsh transform of `H : (V → ℝ) → ℝ` over `{-1, 1}^V`. -/
@[expose] noncomputable def fourierWalshCoeffs (H : (V → ℝ) → ℝ) (S : Finset V) : ℝ :=
  ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ z ∈ isingSpinFinset V, H z * spinChar S z

/-- **Fourier–Walsh Coupling Recovery**: `fourierWalshCoeffs (evalPseudoBoolean J) = J`. -/
@[simp] theorem fourierWalshCoeffs_evalPseudoBoolean (J : Finset V → ℝ) :
    fourierWalshCoeffs (evalPseudoBoolean J) = J := by
  classical
  ext S; dsimp only [fourierWalshCoeffs]
  have hexpand : (∑ z ∈ isingSpinFinset V, evalPseudoBoolean J z * spinChar S z) =
      ∑ T : Finset V, J T * ∑ z ∈ isingSpinFinset V, spinChar T z * spinChar S z := by
    refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun T _ ↦ (Finset.mul_sum _ _ _).symm))
    rw [evalPseudoBoolean_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun T _ ↦ by simp only [spinChar, mul_assoc]
  rw [hexpand]; simp_rw [sum_isingSpinFinset_spinChar_mul]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS]) (by simp)]
  have hpow : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  simp only [↓reduceIte]; rw [mul_comm (J S), inv_mul_cancel_left₀ hpow]

/-- **Fourier–Walsh Spin Representation**: `evalPseudoBoolean (fourierWalshCoeffs H)` agrees with
`H` on every `z ∈ {-1, 1}^V`. -/
theorem evalPseudoBoolean_fourierWalshCoeffs (H : (V → ℝ) → ℝ) {z : V → ℝ}
    (hz : Optimization.Qubo.IsIsingSpinVec z) :
    evalPseudoBoolean (fourierWalshCoeffs H) z = H z := by
  let J := hoboToIsing (mobiusCoeffs (fun x ↦ H (Optimization.Qubo.binaryToIsing x)))
  have hJ : ∀ w : V → ℝ, Optimization.Qubo.IsIsingSpinVec w → evalPseudoBoolean J w = H w :=
    fun w hw ↦ by
      have hx := (Optimization.Qubo.isBinaryVec_isingToBinary_iff w).mpr hw
      rw [evalPseudoBoolean_hoboToIsing, evalPseudoBoolean_mobiusCoeffs _ hx,
        Optimization.Qubo.binaryToIsing_isingToBinary]
  have hfw : fourierWalshCoeffs H = J := by
    rw [← fourierWalshCoeffs_evalPseudoBoolean J]; ext S
    dsimp only [fourierWalshCoeffs]; congr 1
    exact Finset.sum_congr rfl fun w hw ↦ by rw [hJ w (mem_isingSpinFinset_iff.mp hw)]
  rw [hfw, hJ z hz]

/-- **Fourier–Walsh Uniqueness**: two Ising coupling families agree across `{-1, 1}^V` iff equal. -/
theorem evalPseudoBoolean_eq_on_isingSpin_iff (J₁ J₂ : Finset V → ℝ) :
    (∀ z : V → ℝ, Optimization.Qubo.IsIsingSpinVec z →
      evalPseudoBoolean J₁ z = evalPseudoBoolean J₂ z) ↔ J₁ = J₂ := by
  refine ⟨fun h ↦ ?_, by rintro rfl _ _; rfl⟩
  rw [← fourierWalshCoeffs_evalPseudoBoolean J₁, ← fourierWalshCoeffs_evalPseudoBoolean J₂]; ext S
  dsimp only [fourierWalshCoeffs]; congr 1
  exact Finset.sum_congr rfl fun z hz ↦ by rw [h z (mem_isingSpinFinset_iff.mp hz)]

/-- Every `H` on `{-1, 1}^V` admits a unique coupling family representing `H` on `{-1, 1}^V`. -/
theorem existsUnique_evalPseudoBoolean_eq_on_isingSpin (H : (V → ℝ) → ℝ) :
    ∃! J : Finset V → ℝ,
      ∀ z : V → ℝ, Optimization.Qubo.IsIsingSpinVec z → evalPseudoBoolean J z = H z :=
  ⟨fourierWalshCoeffs H, fun _ hz ↦ evalPseudoBoolean_fourierWalshCoeffs H hz, fun J hJ ↦
    (evalPseudoBoolean_eq_on_isingSpin_iff J (fourierWalshCoeffs H)).mp fun z hz ↦
      (hJ z hz).trans (evalPseudoBoolean_fourierWalshCoeffs H hz).symm⟩

/-! ### Interaction-order equivalence and top-degree coupling formula -/

/-- `hoboToIsing c` is order-bounded by `d` if and only if `c` is order-bounded by `d`. -/
theorem isOrderBounded_hoboToIsing_iff (d : ℕ) (c : Finset V → ℝ) :
    IsOrderBounded d (hoboToIsing c) ↔ IsOrderBounded d c := by
  classical
  refine ⟨fun hJ S hS ↦ ?_, fun hc S hS ↦ ?_⟩
  · rw [← isingToHobo_hoboToIsing c, isingToHobo_def]
    exact Finset.sum_eq_zero fun T hT ↦ by
      simp [hJ T (lt_of_lt_of_le hS (Finset.card_le_card (Finset.mem_filter.mp hT).2))]
  · rw [hoboToIsing_def]
    exact Finset.sum_eq_zero fun T hT ↦ by
      simp [hc T (lt_of_lt_of_le hS (Finset.card_le_card (Finset.mem_filter.mp hT).2))]

/-- Higher-order Ising spin compilation preserves the exact multilinear degree identically. -/
@[simp] theorem pseudoBooleanDeg_hoboToIsing (c : Finset V → ℝ) :
    pseudoBooleanDeg (hoboToIsing c) = pseudoBooleanDeg c :=
  le_antisymm (by rw [pseudoBooleanDeg_le_iff, isOrderBounded_hoboToIsing_iff,
    ← pseudoBooleanDeg_le_iff])
    (by rw [pseudoBooleanDeg_le_iff, ← isOrderBounded_hoboToIsing_iff, ← pseudoBooleanDeg_le_iff])

/-- At every subset `S` with `S.card = pseudoBooleanDeg c`, `hoboToIsing c S` equals
`(-1 : ℝ) ^ S.card * ((2 : ℝ) ^ S.card)⁻¹ * c S`. -/
theorem hoboToIsing_of_card_eq_pseudoBooleanDeg {c : Finset V → ℝ} {S : Finset V}
    (hS : S.card = pseudoBooleanDeg c) :
    hoboToIsing c S = (-1 : ℝ) ^ S.card * ((2 : ℝ) ^ S.card)⁻¹ * c S := by
  classical
  rw [hoboToIsing_def, Finset.sum_eq_single S]
  · intro T hT hne
    have hgt : pseudoBooleanDeg c < T.card :=
      hS ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨(Finset.mem_filter.mp hT).2, hne.symm⟩)
    simp [(pseudoBooleanDeg_le_iff.mp le_rfl) T hgt]
  · exact fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.Subset.rfl⟩) h

/-! ### Ising ground states and bijection with HOBO global minimizers -/

/-- Predicate asserting that `z : V → ℝ` is an Ising ground state (global minimizer over
`{-1, 1}^V`) of `evalPseudoBoolean J`. -/
@[expose] def IsIsingGroundState (J : Finset V → ℝ) (z : V → ℝ) : Prop :=
  Optimization.Qubo.IsIsingSpinVec z ∧
    ∀ z', Optimization.Qubo.IsIsingSpinVec z' → evalPseudoBoolean J z ≤ evalPseudoBoolean J z'

@[grind =] lemma isIsingGroundState_iff (J : Finset V → ℝ) (z : V → ℝ) :
    IsIsingGroundState J z ↔ Optimization.Qubo.IsIsingSpinVec z ∧
      ∀ z', Optimization.Qubo.IsIsingSpinVec z' →
        evalPseudoBoolean J z ≤ evalPseudoBoolean J z' := Iff.rfl

/-- Every Ising ground state is an Ising spin vector. -/
theorem IsIsingGroundState.isIsingSpinVec {J : Finset V → ℝ} {z : V → ℝ}
    (h : IsIsingGroundState J z) : Optimization.Qubo.IsIsingSpinVec z := h.1

/-- Every Ising ground state has energy at most that of any Ising spin configuration. -/
theorem IsIsingGroundState.le_of_isIsingSpinVec {J : Finset V → ℝ} {z z' : V → ℝ}
    (h : IsIsingGroundState J z) (hz' : Optimization.Qubo.IsIsingSpinVec z') :
    evalPseudoBoolean J z ≤ evalPseudoBoolean J z' := h.2 z' hz'

/-- Every finite-dimensional higher-order Ising Hamiltonian admits at least one ground state. -/
theorem exists_isIsingGroundState (J : Finset V → ℝ) : ∃ z, IsIsingGroundState J z := by
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (isingSpinFinset V) (evalPseudoBoolean J)
    ⟨1, mem_isingSpinFinset_iff.mpr Optimization.Qubo.isIsingSpinVec_one⟩
  exact ⟨z, mem_isingSpinFinset_iff.mp hz, fun z' hz' ↦ hmin z' (mem_isingSpinFinset_iff.mpr hz')⟩

/-- **HOBO–Ising Ground-State Bijection (Binary-to-Spin)**: `x` is a global binary minimizer of `c`
if and only if `Optimization.Qubo.binaryToIsing x` is an Ising ground state of `hoboToIsing c`. -/
theorem isHOBOMinSol_iff_isIsingGroundState_binaryToIsing (c : Finset V → ℝ) (x : V → ℝ) :
    IsHOBOMinSol c x ↔ IsIsingGroundState (hoboToIsing c) (Optimization.Qubo.binaryToIsing x) := by
  rw [isHOBOMinSol_iff, isIsingGroundState_iff,
    Optimization.Qubo.isIsingSpinVec_binaryToIsing_iff]
  refine and_congr_right' ⟨fun h z' hz' ↦ ?_, fun h x' hx' ↦ ?_⟩
  · rw [evalPseudoBoolean_hoboToIsing, evalPseudoBoolean_hoboToIsing,
      Optimization.Qubo.isingToBinary_binaryToIsing]
    exact h _ ((Optimization.Qubo.isBinaryVec_isingToBinary_iff z').mpr hz')
  · simpa [evalPseudoBoolean_hoboToIsing] using h _
      ((Optimization.Qubo.isIsingSpinVec_binaryToIsing_iff x').mpr hx')

/-- **HOBO–Ising Ground-State Bijection (Spin-to-Binary)**: `z` is an Ising ground state of
`hoboToIsing c` if and only if `Optimization.Qubo.isingToBinary z` is a global binary minimizer of
`c`. -/
theorem isIsingGroundState_hoboToIsing_iff (c : Finset V → ℝ) (z : V → ℝ) :
    IsIsingGroundState (hoboToIsing c) z ↔
      IsHOBOMinSol c (Optimization.Qubo.isingToBinary z) := by
  rw [isHOBOMinSol_iff_isIsingGroundState_binaryToIsing,
    Optimization.Qubo.binaryToIsing_isingToBinary]

/-- Explicit bijection between global HOBO minimizers of `c` and Ising ground states of
`hoboToIsing c`. -/
@[expose] noncomputable def hoboMinSolEquivIsingGroundState (c : Finset V → ℝ) :
    {x : V → ℝ // IsHOBOMinSol c x} ≃ {z : V → ℝ // IsIsingGroundState (hoboToIsing c) z} where
  toFun x := ⟨_, (isHOBOMinSol_iff_isIsingGroundState_binaryToIsing c x.1).mp x.2⟩
  invFun z := ⟨_, (isIsingGroundState_hoboToIsing_iff c z.1).mp z.2⟩
  left_inv x := Subtype.ext (Optimization.Qubo.isingToBinary_binaryToIsing x.1)
  right_inv z := Subtype.ext (Optimization.Qubo.binaryToIsing_isingToBinary z.1)

@[simp, grind =] lemma hoboMinSolEquivIsingGroundState_apply (c : Finset V → ℝ)
    (x : {x : V → ℝ // IsHOBOMinSol c x}) :
    (hoboMinSolEquivIsingGroundState c x).1 = Optimization.Qubo.binaryToIsing x.1 := rfl

@[simp, grind =] lemma hoboMinSolEquivIsingGroundState_symm_apply (c : Finset V → ℝ)
    (z : {z : V → ℝ // IsIsingGroundState (hoboToIsing c) z}) :
    ((hoboMinSolEquivIsingGroundState c).symm z).1 = Optimization.Qubo.isingToBinary z.1 := rfl

/-- The set of binary objective values of `c` on `{0, 1}^V` equals the set of Ising energies of
`hoboToIsing c` on `{-1, 1}^V`, so their global minima `sInf` coincide identically. -/
theorem sInf_evalPseudoBoolean_binary_eq_sInf_isingSpin (c : Finset V → ℝ) :
    sInf (evalPseudoBoolean c '' {x : V → ℝ | PaperLib.UnitCommitment.IsBinaryVec x}) =
      sInf (evalPseudoBoolean (hoboToIsing c) ''
        {z : V → ℝ | Optimization.Qubo.IsIsingSpinVec z}) := by
  congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨Optimization.Qubo.binaryToIsing x,
    (Optimization.Qubo.isIsingSpinVec_binaryToIsing_iff x).mpr hx, ?_⟩,
    fun ⟨z, hz, hy⟩ ↦ ⟨Optimization.Qubo.isingToBinary z,
      (Optimization.Qubo.isBinaryVec_isingToBinary_iff z).mpr hz, ?_⟩⟩
  · rw [← hy, evalPseudoBoolean_hoboToIsing, Optimization.Qubo.isingToBinary_binaryToIsing]
  · rw [← hy, evalPseudoBoolean_hoboToIsing]

/-- `sInf` over `{0, 1}^V` and `{-1, 1}^V` equal the attained values at any `IsHOBOMinSol` and
`IsIsingGroundState`. -/
theorem csInf_evalPseudoBoolean_eq_of_min {c J : Finset V → ℝ} {x z : V → ℝ}
    (hx : IsHOBOMinSol c x) (hz : IsIsingGroundState J z) :
    sInf (evalPseudoBoolean c '' {x' : V → ℝ | PaperLib.UnitCommitment.IsBinaryVec x'}) =
        evalPseudoBoolean c x ∧
      sInf (evalPseudoBoolean J '' {z' : V → ℝ | Optimization.Qubo.IsIsingSpinVec z'}) =
        evalPseudoBoolean J z :=
  ⟨IsLeast.csInf_eq ⟨⟨x, hx.isBinaryVec, rfl⟩, by rintro _ ⟨x', hx', rfl⟩; exact hx.2 x' hx'⟩,
    IsLeast.csInf_eq ⟨⟨z, hz.isIsingSpinVec, rfl⟩, by rintro _ ⟨z', hz', rfl⟩; exact hz.2 z' hz'⟩⟩

end IsingFourierAndGroundStates

/-! ### Three-spin cubic benchmark and diagonal Pauli-`Z` eigenvalue action -/

section TensorIsingBenchmarkAndPauliZ

/-- Three-variable cubic benchmark `f_c(x₀, x₁, x₂) = x₀ + x₀ x₁ - 3 x₀ x₁ x₂` on `Fin 3`. -/
@[expose] def tensorIsingCubeCoeffs : Finset (Fin 3) → ℝ :=
  fun S ↦ if S = {0} then 1 else if S = {0, 1} then 1 else if S = Finset.univ then -3 else 0

@[grind =] lemma tensorIsingCubeCoeffs_apply (S : Finset (Fin 3)) :
    tensorIsingCubeCoeffs S =
      if S = {0} then 1 else if S = {0, 1} then 1 else if S = Finset.univ then -3 else 0 := rfl

/-- Evaluating `tensorIsingCubeCoeffs` at `x : Fin 3 → ℝ` yields
`x 0 + x 0 * x 1 - 3 * (x 0 * x 1 * x 2)`. -/
theorem evalPseudoBoolean_tensorIsingCubeCoeffs (x : Fin 3 → ℝ) :
    evalPseudoBoolean tensorIsingCubeCoeffs x = x 0 + x 0 * x 1 - 3 * (x 0 * x 1 * x 2) := by
  have hsub : ({{0}, {0, 1}, Finset.univ} : Finset (Finset (Fin 3))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [evalPseudoBoolean_def, ← Finset.sum_subset hsub (fun S _ hS ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    simp [tensorIsingCubeCoeffs_apply, hS.1, hS.2.1, hS.2.2]),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rcases (by decide : ({0} : Finset (Fin 3)) ≠ {0, 1} ∧ ({0} : Finset (Fin 3)) ≠ Finset.univ ∧
      ({0, 1} : Finset (Fin 3)) ≠ Finset.univ ∧ (0 : Fin 3) ≠ 1) with ⟨h01, h0u, h1u, hne01⟩
  simp only [tensorIsingCubeCoeffs_apply, ↓reduceIte, h01.symm, h0u.symm, h1u.symm,
    Finset.prod_singleton, Finset.prod_pair hne01, Fin.prod_univ_three]
  ring

/-- Complete entrywise classification of the `2 × 2 × 2` mode tensor compiled from
`tensorIsingCubeCoeffs`: `![1, 0, 0] ↦ 1`, `![1, 1, 0] ↦ 1`, `![1, 1, 1] ↦ -3`, and `0`
elsewhere. -/
theorem compileModeTensor_tensorIsingCubeCoeffs (b : Fin 3 → Fin 2) :
    compileModeTensor tensorIsingCubeCoeffs b =
      if b = ![1, 0, 0] then 1 else if b = ![1, 1, 0] then 1 else if b = ![1, 1, 1] then -3
      else 0 := by
  have hb : finsetToModeTuple ({0} : Finset (Fin 3)) = ![1, 0, 0] ∧
      finsetToModeTuple ({0, 1} : Finset (Fin 3)) = ![1, 1, 0] ∧
      finsetToModeTuple (Finset.univ : Finset (Fin 3)) = ![1, 1, 1] := by
    refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> decide)
  have heq : ∀ S : Finset (Fin 3), modeTupleToFinset b = S ↔ b = finsetToModeTuple S :=
    fun S ↦ ⟨fun h ↦ by rw [← h, finsetToModeTuple_modeTupleToFinset],
      fun h ↦ by rw [h, modeTupleToFinset_finsetToModeTuple]⟩
  simp only [compileModeTensor_apply, tensorIsingCubeCoeffs_apply, heq, hb.1, hb.2.1, hb.2.2]

/-- Contracting `compileModeTensor tensorIsingCubeCoeffs` with `rankOneModeTensor x` evaluates to
`x 0 + x 0 * x 1 - 3 * (x 0 * x 1 * x 2)` across all `x : Fin 3 → ℝ`. -/
theorem contractModeTensor_tensorIsingCubeCoeffs (x : Fin 3 → ℝ) :
    contractModeTensor (compileModeTensor tensorIsingCubeCoeffs) x =
      x 0 + x 0 * x 1 - 3 * (x 0 * x 1 * x 2) := by
  rw [contractModeTensor_compileModeTensor, evalPseudoBoolean_tensorIsingCubeCoeffs]

/-- Exact values of all eight Ising couplings of `hoboToIsing tensorIsingCubeCoeffs` across
`Finset (Fin 3)`. -/
theorem hoboToIsing_tensorIsingCubeCoeffs_couplings :
    hoboToIsing tensorIsingCubeCoeffs ∅ = 3 / 8 ∧
      hoboToIsing tensorIsingCubeCoeffs {0} = -3 / 8 ∧
      hoboToIsing tensorIsingCubeCoeffs {1} = 1 / 8 ∧
      hoboToIsing tensorIsingCubeCoeffs {2} = 3 / 8 ∧
      hoboToIsing tensorIsingCubeCoeffs {0, 1} = -1 / 8 ∧
      hoboToIsing tensorIsingCubeCoeffs {0, 2} = -3 / 8 ∧
      hoboToIsing tensorIsingCubeCoeffs {1, 2} = -3 / 8 ∧
      hoboToIsing tensorIsingCubeCoeffs Finset.univ = 3 / 8 := by
  have hf : ∀ S : Finset (Fin 3), hoboToIsing tensorIsingCubeCoeffs S =
      (if S ⊆ {0} then (-1 : ℝ) ^ S.card * 2⁻¹ else 0) +
        (if S ⊆ {0, 1} then (-1 : ℝ) ^ S.card * 4⁻¹ else 0) +
        (-1 : ℝ) ^ S.card * 8⁻¹ * (-3) := fun S ↦ by
    have hsub : ({{0}, {0, 1}, Finset.univ} : Finset (Finset (Fin 3))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [hoboToIsing_def, Finset.sum_filter, ← Finset.sum_subset hsub (fun T _ hT ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT
      simp [tensorIsingCubeCoeffs_apply, hT.1, hT.2.1, hT.2.2]),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rcases (by decide : ({0} : Finset (Fin 3)) ≠ {0, 1} ∧ ({0} : Finset (Fin 3)) ≠ Finset.univ ∧
        ({0, 1} : Finset (Fin 3)) ≠ Finset.univ ∧ ({0} : Finset (Fin 3)).card = 1 ∧
        ({0, 1} : Finset (Fin 3)).card = 2 ∧ (Finset.univ : Finset (Fin 3)).card = 3) with
      ⟨h01, h0u, h1u, hc0, hc01, hcu⟩
    simp only [tensorIsingCubeCoeffs_apply, Finset.subset_univ, ↓reduceIte, h01.symm, h0u.symm,
      h1u.symm, hc0, hc01, hcu]; norm_num; ring
  rcases (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1} ∧ ¬ (({1} : Finset (Fin 3)) ⊆ {0}) ∧
      ({1} : Finset (Fin 3)) ⊆ {0, 1} ∧ ¬ (({2} : Finset (Fin 3)) ⊆ {0}) ∧
      ¬ (({2} : Finset (Fin 3)) ⊆ {0, 1}) ∧ ¬ (({0, 1} : Finset (Fin 3)) ⊆ {0}) ∧
      ¬ (({0, 2} : Finset (Fin 3)) ⊆ {0}) ∧ ¬ (({0, 2} : Finset (Fin 3)) ⊆ {0, 1}) ∧
      ¬ (({1, 2} : Finset (Fin 3)) ⊆ {0}) ∧ ¬ (({1, 2} : Finset (Fin 3)) ⊆ {0, 1}) ∧
      ¬ ((Finset.univ : Finset (Fin 3)) ⊆ {0}) ∧ ¬ ((Finset.univ : Finset (Fin 3)) ⊆ {0, 1}) ∧
      ({0, 1} : Finset (Fin 3)).card = 2 ∧ ({0, 2} : Finset (Fin 3)).card = 2 ∧
      ({1, 2} : Finset (Fin 3)).card = 2 ∧ (Finset.univ : Finset (Fin 3)).card = 3) with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  simp_rw [hf]
  simp only [Finset.empty_subset, Finset.Subset.rfl, Finset.card_empty, Finset.card_singleton,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ↓reduceIte]
  norm_num

/-- Explicit polynomial expansion of `evalPseudoBoolean (hoboToIsing tensorIsingCubeCoeffs)`. -/
theorem evalPseudoBoolean_hoboToIsing_tensorIsingCubeCoeffs (z : Fin 3 → ℝ) :
    evalPseudoBoolean (hoboToIsing tensorIsingCubeCoeffs) z =
      (3 - 3 * z 0 + z 1 + 3 * z 2 - z 0 * z 1 - 3 * z 0 * z 2 - 3 * z 1 * z 2 +
        3 * z 0 * z 1 * z 2) / 8 := by
  rw [evalPseudoBoolean_hoboToIsing, evalPseudoBoolean_tensorIsingCubeCoeffs]
  simp only [Optimization.Qubo.isingToBinary_apply]; ring

/-- Both `tensorIsingCubeCoeffs` and `hoboToIsing tensorIsingCubeCoeffs` have degree `3`. -/
theorem pseudoBooleanDeg_tensorIsingCubeCoeffs :
    pseudoBooleanDeg tensorIsingCubeCoeffs = 3 ∧
      pseudoBooleanDeg (hoboToIsing tensorIsingCubeCoeffs) = 3 := by
  have hb : IsOrderBounded (Finset.univ : Finset (Fin 3)).card tensorIsingCubeCoeffs := by
    simpa using isOrderBounded_card_univ tensorIsingCubeCoeffs
  have h : (Finset.univ : Finset (Fin 3)) ≠ {0} ∧ (Finset.univ : Finset (Fin 3)) ≠ {0, 1} := by
    decide
  have hdeg : pseudoBooleanDeg tensorIsingCubeCoeffs = 3 := by
    simpa using pseudoBooleanDeg_eq_of_ne_zero_of_isOrderBounded hb
      (by simp [tensorIsingCubeCoeffs_apply, h.1, h.2])
  exact ⟨hdeg, (pseudoBooleanDeg_hoboToIsing tensorIsingCubeCoeffs).trans hdeg⟩

/-- `1 : Fin 3 → ℝ` is the unique global binary minimizer of `tensorIsingCubeCoeffs`. -/
theorem isHOBOMinSol_tensorIsingCubeCoeffs_iff (x : Fin 3 → ℝ) :
    IsHOBOMinSol tensorIsingCubeCoeffs x ↔ x = 1 := by
  have hge : ∀ y : Fin 3 → ℝ, PaperLib.UnitCommitment.IsBinaryVec y →
      (-1 : ℝ) ≤ evalPseudoBoolean tensorIsingCubeCoeffs y ∧
        (evalPseudoBoolean tensorIsingCubeCoeffs y = -1 → y = 1) := by
    intro y hy; rw [evalPseudoBoolean_tensorIsingCubeCoeffs]
    rcases (PaperLib.UnitCommitment.isBinaryVec_iff y).mp hy 0 with h0 | h0 <;>
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff y).mp hy 1 with h1 | h1 <;>
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff y).mp hy 2 with h2 | h2 <;>
      rw [h0, h1, h2]
    all_goals norm_num
    ext i; fin_cases i <;> assumption
  have heval1 : evalPseudoBoolean tensorIsingCubeCoeffs 1 = -1 := by
    rw [evalPseudoBoolean_tensorIsingCubeCoeffs]; norm_num
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ ⟨PaperLib.UnitCommitment.isBinaryVec_one,
    fun y hy ↦ heval1.symm ▸ (hge y hy).1⟩⟩
  have hle : evalPseudoBoolean tensorIsingCubeCoeffs x ≤ -1 :=
    heval1 ▸ hx.le_of_isBinaryVec PaperLib.UnitCommitment.isBinaryVec_one
  exact (hge x hx.isBinaryVec).2 (le_antisymm hle (hge x hx.isBinaryVec).1)

/-- `-1 : Fin 3 → ℝ` is the unique Ising ground state of `hoboToIsing tensorIsingCubeCoeffs`. -/
theorem isIsingGroundState_tensorIsingCubeCoeffs_iff (z : Fin 3 → ℝ) :
    IsIsingGroundState (hoboToIsing tensorIsingCubeCoeffs) z ↔ z = -1 := by
  rw [isIsingGroundState_hoboToIsing_iff, isHOBOMinSol_tensorIsingCubeCoeffs_iff]
  refine ⟨fun h ↦ ?_, by
    rintro rfl; ext i; simp only [Optimization.Qubo.isingToBinary_apply, Pi.one_apply,
      Pi.neg_apply]; norm_num⟩
  have hz := congrArg Optimization.Qubo.binaryToIsing h
  rw [Optimization.Qubo.binaryToIsing_isingToBinary] at hz
  rw [hz]; ext i; simp only [Optimization.Qubo.binaryToIsing_apply, Pi.one_apply, Pi.neg_apply]
  norm_num

/-- At `-1 : Fin 3 → ℝ`, `hoboToIsing tensorIsingCubeCoeffs` has ground-state energy `-1`. -/
theorem evalPseudoBoolean_hoboToIsing_tensorIsingCubeCoeffs_neg_one :
    evalPseudoBoolean (hoboToIsing tensorIsingCubeCoeffs) (-1) = -1 := by
  rw [evalPseudoBoolean_hoboToIsing_tensorIsingCubeCoeffs]; norm_num

/-- Diagonal Pauli-`Z` spin Hamiltonian `∑ S, J S * ∏ i ∈ S, Z_i` acting on computational basis
wavefunctions `ψ : (Fin n → Fin 2) → 𝕜` via `Z_i |b⟩ = (1 - 2 b_i) |b⟩`. -/
@[expose] noncomputable def pauliZDiagHam {n : ℕ} {𝕜 : Type*} [SMul ℝ 𝕜]
    (J : Finset (Fin n) → ℝ) (ψ : (Fin n → Fin 2) → 𝕜) (b : Fin n → Fin 2) : 𝕜 :=
  (∑ S : Finset (Fin n), J S * ∏ i ∈ S, (1 - 2 * ((b i : ℕ) : ℝ))) • ψ b

@[grind =] lemma pauliZDiagHam_apply {n : ℕ} {𝕜 : Type*} [SMul ℝ 𝕜]
    (J : Finset (Fin n) → ℝ) (ψ : (Fin n → Fin 2) → 𝕜) (b : Fin n → Fin 2) :
    pauliZDiagHam J ψ b =
      (∑ S : Finset (Fin n), J S * ∏ i ∈ S, (1 - 2 * ((b i : ℕ) : ℝ))) • ψ b := rfl

/-- **Diagonal Pauli-`Z` Eigenvalue Theorem**: on `Pi.single b (1 : 𝕜) : (Fin n → Fin 2) → 𝕜`,
`pauliZDiagHam (hoboToIsing c)` acts with eigenvalue
`evalPseudoBoolean c (fun i ↦ ((b i : ℕ) : ℝ))`. -/
theorem pauliZDiagHam_hoboToIsing_single {n : ℕ} {𝕜 : Type*} [Semiring 𝕜] [Module ℝ 𝕜]
    (c : Finset (Fin n) → ℝ) (b : Fin n → Fin 2) :
    pauliZDiagHam (hoboToIsing c) (Pi.single b (1 : 𝕜)) =
      evalPseudoBoolean c (fun i ↦ ((b i : ℕ) : ℝ)) • Pi.single b (1 : 𝕜) := by
  ext b'
  have hmul : pauliZDiagHam (hoboToIsing c) (Pi.single b (1 : 𝕜)) b' =
      evalPseudoBoolean (hoboToIsing c)
        (Optimization.Qubo.binaryToIsing (fun i ↦ ((b' i : ℕ) : ℝ))) •
          (Pi.single b (1 : 𝕜) : (Fin n → Fin 2) → 𝕜) b' := by
    rw [pauliZDiagHam_apply, evalPseudoBoolean_def]; rfl
  rw [hmul, evalPseudoBoolean_hoboToIsing, Optimization.Qubo.isingToBinary_binaryToIsing,
    Pi.smul_apply]
  by_cases hb : b' = b <;> [subst hb; skip] <;> simp [*]

/-- On `Pi.single b (1 : 𝕜)`, `pauliZDiagHam (hoboToIsing tensorIsingCubeCoeffs)` acts with
eigenvalue `b₀ + b₀ b₁ - 3 b₀ b₁ b₂`. -/
theorem pauliZDiagHam_tensorIsingCubeCoeffs_single {𝕜 : Type*} [Semiring 𝕜] [Module ℝ 𝕜]
    (b : Fin 3 → Fin 2) :
    pauliZDiagHam (hoboToIsing tensorIsingCubeCoeffs) (Pi.single b (1 : 𝕜)) =
      (((b 0 : ℕ) : ℝ) + ((b 0 : ℕ) : ℝ) * ((b 1 : ℕ) : ℝ) -
        3 * (((b 0 : ℕ) : ℝ) * ((b 1 : ℕ) : ℝ) * ((b 2 : ℕ) : ℝ))) • Pi.single b (1 : 𝕜) := by
  rw [pauliZDiagHam_hoboToIsing_single, evalPseudoBoolean_tensorIsingCubeCoeffs]

end TensorIsingBenchmarkAndPauliZ

end PaperLib.Optimization.Hobo
