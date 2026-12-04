/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.AtomicExponent

/-!
# Kreuzer–Skarke Atomic Decomposition of Invertible Polynomials

Classification of quasi-homogeneous invertible polynomials
$W_M = \sum_{i=0}^{n-1} \prod_{j=0}^{n-1} X_j^{M_{i,j}}$ with an isolated critical point at the
origin over an algebraically closed field $K$, specializing Theorem 1 of M. Kreuzer and H. Skarke,
*On the classification of quasihomogeneous functions*, Commun. Math. Phys. **150** (1992), 137–147,
to $n$-monomial invertible polynomials. Under positive integer weights $k_j \ge 1$ of common degree
$d$ satisfying $k_j < d$ and the strict two-weight bound $k_{j_1} + k_{j_2} < d$ ($j_1 \neq j_2$),
independent row and column permutations bring $M$ to a block-diagonal Thom–Sebastiani sum of
canonical Fermat, chain, and loop blocks
(`PaperLib.Matrix.exists_reindex_atomicBlockListMatrix_of_isolated_crit`), yielding automatic
non-singularity and strictly positive primal and Berglund–Hübsch dual rational weights under
standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.nonAtomic22Matrix`: the $2 \times 2$ boundary non-atomic exponent matrix
  for $W = X_0 X_1 + X_1^2$ at $k_0 + k_1 = d = 2$.
- `PaperLib.Matrix.mixedCy5BlockList`, `PaperLib.Matrix.mixedCy5ExponentMatrix`: a five-variable
  mixed Fermat–chain–loop strict Calabi–Yau exponent matrix in $\mathbb{P}(2, 3, 3, 2, 2)[12]$.

## Main results

- `PaperLib.Matrix.det_intCast_reindex_row_col`,
  `PaperLib.Matrix.isNonsingularExponent_reindex_row_col_iff`,
  `PaperLib.Matrix.IsNonsingularExponent.rationalWeight_reindex_row_col`,
  `PaperLib.Matrix.hasPositiveRationalWeights_reindex_row_col_iff`: invariance of integer
  determinants, non-singularity, and positive rational weights under independent row and column
  equivalences.
- `PaperLib.Matrix.exists_reindex_atomicBlockListMatrix_of_isolated_crit`,
  `PaperLib.Matrix.exists_reindex_atomicBlockListMatrix_of_cy_weights`: Kreuzer–Skarke atomic
  decomposition into canonical Fermat, chain, and loop blocks for isolated-singularity invertible
  polynomials under weighted-degree or Calabi–Yau ($n \ge 3$) weights.
- `PaperLib.Matrix.hasPositiveRationalWeights_of_isolated_crit_weighted`,
  `PaperLib.Matrix.isNonsingularExponent_of_isolated_crit_weighted`,
  `PaperLib.Matrix.hasPositiveRationalWeights_transpose_of_isolated_crit_weighted`,
  `PaperLib.Matrix.hasPositiveRationalWeights_of_isolated_crit_cy_weights`,
  `PaperLib.Matrix.isNonsingularExponent_of_isolated_crit_cy_weights`,
  `PaperLib.Matrix.hasPositiveRationalWeights_transpose_of_isolated_crit_cy_weights`: automatic
  non-singularity and strictly positive primal and Berglund–Hübsch dual rational weights.
- `PaperLib.Matrix.sharpness_two_weight_bound_nonAtomic22Matrix`,
  `PaperLib.Matrix.strictCalabiYau_and_isolated_crit_mixedCy5ExponentMatrix`: sharpness of the
  strict two-weight bound at $n = 2$ and an explicit five-variable mixed Calabi–Yau witness.

## References

* M. Kreuzer and H. Skarke, *On the classification of quasihomogeneous functions*,
  Commun. Math. Phys. **150** (1992), 137–147, Theorem 1,
  doi:10.1007/bf02096569, arXiv:hep-th/9202039.
* P. Berglund and T. Hübsch, *A generalized construction of mirror manifolds*,
  Nuclear Phys. B **393** (1993), 377–391,
  doi:10.1016/0550-3213(93)90250-s, arXiv:hep-th/9201014.
* A. Dimca, *Singularities and Topology of Hypersurfaces*, Universitext, Springer, 1992,
  ISBN 0-387-97709-0, doi:10.1007/978-1-4612-4404-2.
* J. Milnor, *Singular Points of Complex Hypersurfaces*, Annals of Mathematics Studies 61,
  Princeton University Press, 1969, ISBN 0-691-08065-8, doi:10.1515/9781400881819.
* G.-M. Greuel, C. Lossen, and E. Shustin, *Introduction to Singularities and Deformations*,
  Springer Monographs in Mathematics, Springer, 2007, ISBN 978-3-540-28380-5,
  doi:10.1007/3-540-28419-2.

## Tags

algebraic geometry, singularity, invertible polynomial, Kreuzer-Skarke classification,
Berglund-Hübsch duality, Calabi-Yau
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section ReindexRowCol

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Independent row and column equivalences multiply the integer determinant of an exponent matrix
by the sign of $e_{\mathrm{col}} \circ e_{\mathrm{row}}^{-1}$. -/
theorem det_intCast_reindex_row_col (e_row e_col : ι ≃ ι') (A : Matrix ι ι ℕ) :
    ((reindex e_row e_col A).map (Nat.cast : ℕ → ℤ)).det =
      Equiv.Perm.sign (e_col.trans e_row.symm) * (A.map (Nat.cast : ℕ → ℤ)).det := by
  let B : Matrix ι ι ℤ := A.map (Nat.cast : ℕ → ℤ)
  let σ : Equiv.Perm ι := e_col.trans e_row.symm
  have hrew : (reindex e_row e_col A).map (Nat.cast : ℕ → ℤ) =
      reindex e_col e_col (B.submatrix σ id) := by
    ext i' j'; simp [B, σ]
  rw [hrew, det_reindex_self, det_permute]; rfl

/-- Non-singularity of an exponent matrix is invariant under independent row and column
equivalences. -/
@[grind =] theorem isNonsingularExponent_reindex_row_col_iff (e_row e_col : ι ≃ ι')
    (A : Matrix ι ι ℕ) :
    IsNonsingularExponent (reindex e_row e_col A) ↔ IsNonsingularExponent A := by
  rw [isNonsingularExponent_iff, isNonsingularExponent_iff, det_intCast_reindex_row_col]
  exact ⟨fun h hd ↦ h (by rw [hd, mul_zero]),
    fun hd ↦ mul_ne_zero (Units.ne_zero (Equiv.Perm.sign (e_col.trans e_row.symm))) hd⟩

/-- Permuting rows by `e_row` and columns by `e_col` permutes `Matrix.rationalWeight` along
`e_col`. -/
theorem IsNonsingularExponent.rationalWeight_reindex_row_col {A : Matrix ι ι ℕ}
    (hA : IsNonsingularExponent A) (e_row e_col : ι ≃ ι') (j : ι) :
    rationalWeight (reindex e_row e_col A) (e_col j) = rationalWeight A j := by
  have hA' : IsNonsingularExponent (reindex e_row e_col A) :=
    (isNonsingularExponent_reindex_row_col_iff e_row e_col A).mpr hA
  have hq : (fun j' ↦ rationalWeight A (e_col.symm j')) =
      rationalWeight (reindex e_row e_col A) :=
    hA'.eq_rationalWeight_of_sum_mul_eq_one fun i' ↦ by
      simp only [reindex_apply, submatrix_apply]
      rw [Equiv.sum_comp e_col.symm fun k ↦ (A (e_row.symm i') k : ℚ) * rationalWeight A k]
      exact hA.sum_mul_rationalWeight (e_row.symm i')
  simpa using (congrFun hq (e_col j)).symm

/-- Having positive rational variable weights is invariant under independent row and column
equivalences. -/
@[grind =] theorem hasPositiveRationalWeights_reindex_row_col_iff (e_row e_col : ι ≃ ι')
    (A : Matrix ι ι ℕ) :
    HasPositiveRationalWeights (reindex e_row e_col A) ↔ HasPositiveRationalWeights A := by
  rw [hasPositiveRationalWeights_iff, hasPositiveRationalWeights_iff,
    isNonsingularExponent_reindex_row_col_iff]
  refine and_congr_right fun hA ↦ ⟨fun h j ↦ ?_, fun h j' ↦ ?_⟩
  · exact IsNonsingularExponent.rationalWeight_reindex_row_col hA e_row e_col j ▸ h (e_col j)
  · obtain ⟨j, rfl⟩ := e_col.surjective j'
    exact (IsNonsingularExponent.rationalWeight_reindex_row_col hA e_row e_col j).symm ▸ h j

end ReindexRowCol

section AtomicDecomposition

private lemma sum_erase_pair {ι M : Type*} [Fintype ι] [AddCommMonoid M] {i j : ι}
    (hij : j ≠ i) (f : ι → M) (h0 : ∀ k : ι, k ≠ i → k ≠ j → f k = 0) :
    (∑ k : ι, f k) = f i + f j := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
    Finset.sum_eq_zero fun k hk ↦ h0 k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1, add_zero]

private def partialInjMatrix {α : Type*} [DecidableEq α] (a : α → ℕ) (f : α → Option α) :
    Matrix α α ℕ :=
  of fun x y ↦ (if x = y then a x else 0) + (if f x = some y then 1 else 0)

private def iterOpt {α : Type*} (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | k + 1, x => (iterOpt f k x).bind f

private lemma iterOpt_eq_none_ge {α : Type*} {f : α → Option α} {x : α} {k m : ℕ}
    (hk : iterOpt f k x = none) (hkm : k ≤ m) : iterOpt f m x = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact hk
  | succ d ih => simp [iterOpt, ih]

private lemma iterOpt_inj_of_source {α : Type*} {f : α → Option α} {s : α}
    (hs : ∀ z, f z ≠ some s) (hfinj : ∀ x₁ x₂ y, f x₁ = some y → f x₂ = some y → x₁ = x₂) :
    ∀ {k₁ k₂ : ℕ} {y : α}, iterOpt f k₁ s = some y → iterOpt f k₂ s = some y → k₁ = k₂ := by
  have haux : ∀ (k d : ℕ) (y : α),
      iterOpt f k s = some y → iterOpt f (k + d) s = some y → d = 0 := by
    intro k
    induction k with
    | zero =>
      intro d y h0 hd
      simp only [iterOpt, Option.some.injEq] at h0; subst h0
      cases d with
      | zero => rfl
      | succ d' =>
        simp only [iterOpt, Option.bind_eq_some_iff] at hd
        rcases hd with ⟨z, _, hfz⟩; exact False.elim (hs z hfz)
    | succ k ih =>
      intro d y h1 h2
      rw [Nat.succ_add] at h2
      simp only [iterOpt, Option.bind_eq_some_iff] at h1 h2
      rcases h1 with ⟨z₁, hk₁, hfz₁⟩
      rcases h2 with ⟨z₂, hk₂, hfz₂⟩
      obtain rfl := hfinj z₁ z₂ y hfz₁ hfz₂
      exact ih d z₁ hk₁ hk₂
  intro k₁ k₂ y h1 h2
  rcases le_total k₁ k₂ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [haux k₁ d y h1 h2, add_zero]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [haux k₂ d y h2 h1, add_zero]

private lemma glue_invariant_block {α : Type*} [DecidableEq α]
    {a : α → ℕ} {f : α → Option α} {S : Finset α}
    (hclosed : ∀ x y : α, f x = some y → (x ∈ S ↔ y ∈ S))
    {B : AtomicExponentBlock} (hB : B.IsCanonical)
    {p : Fin B.size → α} (hp_inj : Function.Injective p)
    (hp_S : Finset.univ.image p = S)
    (hB_mat : ∀ u v : Fin B.size, B.toMatrix u v = partialInjMatrix a f (p u) (p v))
    {Bs : List AtomicExponentBlock} (hBs : ∀ B' ∈ Bs, B'.IsCanonical)
    (f' : {x : α // x ∉ S} → Option {x : α // x ∉ S})
    (hf'_iff : ∀ x y : {x : α // x ∉ S}, f' x = some y ↔ f x.1 = some y.1)
    (e₂ : Fin (atomicBlockListSize Bs) ≃ {x : α // x ∉ S})
    (hBs_mat : atomicBlockListMatrix Bs =
      reindex e₂.symm e₂.symm (partialInjMatrix (fun x ↦ a x.1) f')) :
    ∃ e : Fin (atomicBlockListSize (B :: Bs)) ≃ α,
      (∀ B' ∈ B :: Bs, B'.IsCanonical) ∧
        atomicBlockListMatrix (B :: Bs) = reindex e.symm e.symm (partialInjMatrix a f) := by
  let p_sub : Fin B.size → {x : α // x ∈ S} := fun i ↦
    ⟨p i, hp_S ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
  have hp_bij : Function.Bijective p_sub := ⟨fun i j h ↦ hp_inj (congrArg Subtype.val h),
    fun ⟨x, hx⟩ ↦ by
      rw [← hp_S, Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let e₁ : Fin B.size ≃ {x : α // x ∈ S} := Equiv.ofBijective p_sub hp_bij
  let e_sum : Fin B.size ⊕ Fin (atomicBlockListSize Bs) ≃ α :=
    (e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ S))
  let e : Fin (atomicBlockListSize (B :: Bs)) ≃ α := finSumFinEquiv.symm.trans e_sum
  refine ⟨e, List.forall_mem_cons.mpr ⟨hB, hBs⟩, ?_⟩
  ext u v
  obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨sv, rfl⟩ := finSumFinEquiv.surjective v
  have he (s) : e (finSumFinEquiv s) = e_sum s := by simp [e]
  simp only [atomicBlockListMatrix_cons, reindex_apply, submatrix_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply, he]
  rcases su with u₁ | u₂ <;> rcases sv with v₁ | v₂
  · exact hB_mat u₁ v₁
  · have hne : (e₁ u₁).1 ≠ (e₂ v₂).1 := fun h ↦ (e₂ v₂).2 (h ▸ (e₁ u₁).2)
    have hnf : f (e₁ u₁).1 ≠ some (e₂ v₂).1 :=
      fun h ↦ (e₂ v₂).2 ((hclosed _ _ h).mp (e₁ u₁).2)
    simp [e_sum, partialInjMatrix, hne, hnf]
  · have hne : (e₂ u₂).1 ≠ (e₁ v₁).1 := fun h ↦ (e₂ u₂).2 (h.symm ▸ (e₁ v₁).2)
    have hnf : f (e₂ u₂).1 ≠ some (e₁ v₁).1 :=
      fun h ↦ (e₂ u₂).2 ((hclosed _ _ h).mpr (e₁ v₁).2)
    simp [e_sum, partialInjMatrix, hne, hnf]
  · have hsub := congrArg (fun N ↦ N u₂ v₂) hBs_mat
    simpa [e_sum, partialInjMatrix, Subtype.ext_iff, hf'_iff] using hsub

private lemma exists_source_block {α : Type*} [Finite α] [DecidableEq α]
    {a : α → ℕ} (ha : ∀ x, 2 ≤ a x) {f : α → Option α}
    (hf_inj : ∀ x₁ x₂ y, f x₁ = some y → f x₂ = some y → x₁ = x₂)
    {s : α} (hs : ∀ z, f z ≠ some s) :
    ∃ (B : AtomicExponentBlock) (S : Finset α) (p : Fin B.size → α),
      B.IsCanonical ∧ S.Nonempty ∧
      (∀ x y : α, f x = some y → (x ∈ S ↔ y ∈ S)) ∧
      Function.Injective p ∧ Finset.univ.image p = S ∧
      (∀ u v : Fin B.size, B.toMatrix u v = partialInjMatrix a f (p u) (p v)) := by
  classical
  cases nonempty_fintype α
  have hex_none : ∃ k : ℕ, iterOpt f k s = none := by
    refine ⟨Fintype.card α, ?_⟩
    by_contra hnot
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hnot
    have hall : ∀ k : Fin (Fintype.card α + 1), ∃ y, iterOpt f k.val s = some y := fun k ↦
      Option.ne_none_iff_exists'.mp fun h0 ↦ by
        rw [iterOpt_eq_none_ge h0 (Nat.le_of_lt_succ k.isLt)] at hz; nomatch hz
    let g : Fin (Fintype.card α + 1) → α := fun k ↦ (hall k).choose
    have hg_spec : ∀ k, iterOpt f k.val s = some (g k) := fun k ↦ (hall k).choose_spec
    have hg_inj : Function.Injective g := fun k₁ k₂ hgk ↦ Fin.ext <|
      iterOpt_inj_of_source hs hf_inj (hg_spec k₁) (by rw [hgk]; exact hg_spec k₂)
    have hcard := Fintype.card_le_of_injective g hg_inj
    rw [Fintype.card_fin] at hcard; omega
  let L : ℕ := Nat.find hex_none
  have hL_spec : iterOpt f L s = none := Nat.find_spec hex_none
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, iterOpt] at hL_spec; nomatch hL_spec
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, L = m₀ + 1 := ⟨L - 1, by omega⟩
  have hlt_some : ∀ i : Fin (m₀ + 1), ∃ y, iterOpt f i.val s = some y := fun i ↦
    Option.ne_none_iff_exists'.mp (Nat.find_min hex_none (by omega))
  let p : Fin (m₀ + 1) → α := fun i ↦ (hlt_some i).choose
  have hp_spec : ∀ i : Fin (m₀ + 1), iterOpt f i.val s = some (p i) :=
    fun i ↦ (hlt_some i).choose_spec
  have hp0 : p ⟨0, by omega⟩ = s :=
    Option.some.inj ((hp_spec ⟨0, by omega⟩).symm.trans rfl)
  have hp_inj : Function.Injective p := fun i₁ i₂ hpi ↦ Fin.ext <|
    iterOpt_inj_of_source hs hf_inj (hp_spec i₁) (by rw [hpi]; exact hp_spec i₂)
  have hp_step : ∀ (i : Fin (m₀ + 1)) (h : i.val + 1 < m₀ + 1),
      f (p i) = some (p ⟨i.val + 1, h⟩) := fun i h ↦ by
    simpa [iterOpt, hp_spec i] using hp_spec ⟨i.val + 1, h⟩
  have hp_last : f (p ⟨m₀, by omega⟩) = none := by
    have h1 : iterOpt f (m₀ + 1) s = none := by rwa [← hm₀]
    simpa [iterOpt, hp_spec ⟨m₀, by omega⟩] using h1
  let S : Finset α := Finset.univ.image p
  have hS_ne : S.Nonempty := ⟨p ⟨0, by omega⟩, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
  have hclosed : ∀ x y : α, f x = some y → (x ∈ S ↔ y ∈ S) := fun x y hfxy ↦ by
    refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have hlt : i.val + 1 < m₀ + 1 := by
        by_contra hge
        have hi : i = ⟨m₀, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        rw [hi, hp_last] at hfxy; nomatch hfxy
      obtain rfl := Option.some.inj (hfxy.symm.trans (hp_step i hlt))
      exact Finset.mem_image_of_mem p (Finset.mem_univ _)
    · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hs x (by
        have hj : j = ⟨0, by omega⟩ := Fin.ext h0; rwa [hj, hp0] at hfxy)
      let i : Fin (m₀ + 1) := ⟨j.val - 1, by omega⟩
      have hstep := hp_step i (by dsimp [i]; omega)
      have hij : (⟨i.val + 1, by dsimp [i]; omega⟩ : Fin (m₀ + 1)) = j :=
        Fin.ext (by dsimp [i]; omega)
      rw [hij] at hstep
      obtain rfl := hf_inj x (p i) (p j) hfxy hstep
      exact Finset.mem_image_of_mem p (Finset.mem_univ _)
  cases m₀ with
  | zero =>
    refine ⟨AtomicExponentBlock.fermat (a (p 0)), S, p,
      (AtomicExponentBlock.isCanonical_fermat _).mpr (ha (p 0)), hS_ne, hclosed, hp_inj, rfl,
      fun u v ↦ ?_⟩
    fin_cases u; fin_cases v
    simp [partialInjMatrix, show p 0 = p ⟨0, by omega⟩ from rfl, hp_last]
  | succ m =>
    refine ⟨AtomicExponentBlock.chain m (a ∘ p), S, p,
      (AtomicExponentBlock.isCanonical_chain m _).mpr
        ((isCanonicalExponentTuple_iff _).mpr fun i ↦ ha (p i)),
      hS_ne, hclosed, hp_inj, rfl, fun (u v : Fin (m + 2)) ↦ ?_⟩
    simp only [AtomicExponentBlock.toMatrix_chain, chainExponentMatrix_apply, partialInjMatrix,
      of_apply, Function.comp_apply, hp_inj.eq_iff]
    congr 1
    by_cases hlt : u.val + 1 < m + 2
    · simp [hp_step u hlt, hp_inj.eq_iff, Fin.ext_iff]
    · have hu : u = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hu]; simp [hp_last, show ¬ (m + 1 + 1 = v.val) by omega]

private lemma exists_cycle_block {α : Type*} [Finite α] [DecidableEq α] [Nonempty α]
    {a : α → ℕ} (ha : ∀ x, 2 ≤ a x) {f : α → Option α}
    (hf_irrefl : ∀ x, f x ≠ some x)
    (hsurj : ∀ y : α, ∃ x : α, f x = some y) :
    ∃ (B : AtomicExponentBlock) (S : Finset α) (p : Fin B.size → α),
      B.IsCanonical ∧ S.Nonempty ∧
      (∀ x y : α, f x = some y → (x ∈ S ↔ y ∈ S)) ∧
      Function.Injective p ∧ Finset.univ.image p = S ∧
      (∀ u v : Fin B.size, B.toMatrix u v = partialInjMatrix a f (p u) (p v)) := by
  classical
  cases nonempty_fintype α
  let pre : α → α := fun y ↦ (hsurj y).choose
  have hpre : ∀ y, f (pre y) = some y := fun y ↦ (hsurj y).choose_spec
  have hpre_inj : Function.Injective pre := fun y₁ y₂ h ↦
    Option.some.inj ((hpre y₁).symm.trans (h ▸ hpre y₂))
  let g : Equiv.Perm α := (Equiv.ofBijective pre (Finite.injective_iff_bijective.mp hpre_inj)).symm
  have hfg : ∀ x : α, f x = some (g x) := fun x ↦ by
    have h := hpre (g x)
    have hgx : pre (g x) = x := Equiv.ofBijective_apply_symm_apply _ _ x
    rwa [hgx] at h
  have hg_ne : ∀ x : α, g x ≠ x := fun x hx ↦ hf_irrefl x (by rw [hfg x, hx])
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hex_ret : ∃ L : ℕ, 1 ≤ L ∧ (g ^ L) x₀ = x₀ := by
    obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card α + 1) ↦ (g ^ k.val) x₀) (by simp)
    wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
    · exact this k₂ k₁ hne.symm heq.symm (Nat.lt_of_le_of_ne (le_of_not_gt hlt)
        (fun h ↦ hne (Fin.ext h).symm))
    refine ⟨k₂.val - k₁.val, by omega, ?_⟩
    have hadd : k₁.val + (k₂.val - k₁.val) = k₂.val := by omega
    apply (g ^ k₁.val).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, hadd, heq]
  let L : ℕ := Nat.find hex_ret
  have hL_spec : 1 ≤ L ∧ (g ^ L) x₀ = x₀ := Nat.find_spec hex_ret
  have hL_ge2 : 2 ≤ L := by
    have := hL_spec.1
    by_contra hlt
    have hL1 : L = 1 := by omega
    have hL_eq := hL_spec.2
    rw [hL1, pow_one] at hL_eq
    exact hg_ne x₀ hL_eq
  obtain ⟨m, hm⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  let p : Fin (m + 2) → α := fun i ↦ (g ^ i.val) x₀
  have hp_inj : Function.Injective p := fun i₁ i₂ hpi ↦ by
    by_contra hne
    wlog hlt : i₁.val < i₂.val generalizing i₁ i₂
    · exact this i₂ i₁ hpi.symm (Ne.symm hne)
        (Nat.lt_of_le_of_ne (le_of_not_gt hlt) (fun h ↦ hne (Fin.ext h).symm))
    have hret : (g ^ (i₂.val - i₁.val)) x₀ = x₀ := by
      apply (g ^ i₁.val).injective
      have hadd : i₁.val + (i₂.val - i₁.val) = i₂.val := by omega
      rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]; exact hpi.symm
    exact Nat.find_min hex_ret (show i₂.val - i₁.val < L by omega) ⟨by omega, hret⟩
  have hp_rot : ∀ i : Fin (m + 2),
      g (p i) = p ⟨(i.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := fun i ↦ by
    have hstep : g ((g ^ i.val) x₀) = (g ^ (i.val + 1)) x₀ := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    dsimp [p]; rw [hstep]
    by_cases hlt : i.val + 1 < m + 2
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = m + 2 := by omega
      rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq, ← hm]; exact hL_spec.2
  let S : Finset α := Finset.univ.image p
  have hS_ne : S.Nonempty := ⟨p 0, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
  have hclosed : ∀ x y : α, f x = some y → (x ∈ S ↔ y ∈ S) := fun x y hfxy ↦ by
    rw [hfg x, Option.some.injEq] at hfxy; subst hfxy
    refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [hp_rot i]; exact Finset.mem_image_of_mem p (Finset.mem_univ _)
    · rcases Finset.mem_image.mp hy with ⟨j, _, hpj⟩
      let i : Fin (m + 2) := ⟨(j.val + (m + 1)) % (m + 2), Nat.mod_lt _ (by omega)⟩
      have hmod : (i.val + 1) % (m + 2) = j.val := by
        dsimp [i]
        rw [Nat.mod_add_mod, show j.val + (m + 1) + 1 = j.val + (m + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have hgi : g (p i) = g x := by
        rw [hp_rot i, ← hpj]; congr 1; exact Fin.ext hmod
      obtain rfl := g.injective hgi.symm
      exact Finset.mem_image_of_mem p (Finset.mem_univ _)
  refine ⟨AtomicExponentBlock.loop m (a ∘ p), S, p,
    (AtomicExponentBlock.isCanonical_loop m _).mpr
      ((isCanonicalExponentTuple_iff _).mpr fun i ↦ ha (p i)),
    hS_ne, hclosed, hp_inj, rfl, fun u v ↦ ?_⟩
  simp only [AtomicExponentBlock.toMatrix_loop, loopExponentMatrix_apply, partialInjMatrix,
    of_apply, Function.comp_apply, hp_inj.eq_iff, hfg (p u), hp_rot u, Option.some.injEq,
    Fin.ext_iff]

private lemma exists_atomicBlockList_of_partialInj :
    ∀ (c : ℕ) {α : Type*} [Fintype α] [DecidableEq α], Fintype.card α = c →
      ∀ (a : α → ℕ) (_ha : ∀ x, 2 ≤ a x) (f : α → Option α)
        (_hf_irrefl : ∀ x, f x ≠ some x)
        (_hf_inj : ∀ x₁ x₂ y, f x₁ = some y → f x₂ = some y → x₁ = x₂),
      ∃ (Bs : List AtomicExponentBlock) (e : Fin (atomicBlockListSize Bs) ≃ α),
        (∀ B ∈ Bs, B.IsCanonical) ∧
          atomicBlockListMatrix Bs = reindex e.symm e.symm (partialInjMatrix a f) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro α _ _ hcard a ha f hf_irrefl hf_inj
    by_cases hemp : IsEmpty α
    · refine ⟨[], Equiv.equivOfIsEmpty (Fin 0) α, by simp, ?_⟩
      ext i; exact Fin.elim0 i
    · rw [not_isEmpty_iff] at hemp
      have hblk : ∃ (B : AtomicExponentBlock) (S : Finset α) (p : Fin B.size → α),
          B.IsCanonical ∧ S.Nonempty ∧
          (∀ x y : α, f x = some y → (x ∈ S ↔ y ∈ S)) ∧
          Function.Injective p ∧ Finset.univ.image p = S ∧
          (∀ u v : Fin B.size, B.toMatrix u v = partialInjMatrix a f (p u) (p v)) := by
        by_cases hsrc : ∃ s : α, ∀ z : α, f z ≠ some s
        · obtain ⟨s, hs⟩ := hsrc
          exact exists_source_block ha hf_inj hs
        · push Not at hsrc
          exact exists_cycle_block ha hf_irrefl hsrc
      obtain ⟨B, S, p, hB, ⟨s₀, hs₀⟩, hclosed, hp_inj, hp_S, hB_mat⟩ := hblk
      let f' : {x : α // x ∉ S} → Option {x : α // x ∉ S} := fun x ↦
        match hfx : f x.1 with
        | none => none
        | some y => some ⟨y, fun hyS ↦ x.2 ((hclosed x.1 y hfx).mpr hyS)⟩
      have hf'_iff : ∀ x y : {x : α // x ∉ S}, f' x = some y ↔ f x.1 = some y.1 := fun x y ↦ by
        dsimp only [f']; split
        · rename_i hfx; simp [hfx]
        · rename_i z hfx; simp [hfx, Subtype.ext_iff]
      have hcard_lt : Fintype.card {x : α // x ∉ S} < c := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (by simpa using hs₀)
      obtain ⟨Bs, e₂, hBs, hBs_mat⟩ := ih (Fintype.card {x : α // x ∉ S}) hcard_lt rfl
        (fun x ↦ a x.1) (fun x ↦ ha x.1) f'
        (fun x h ↦ hf_irrefl x.1 ((hf'_iff x x).mp h))
        (fun x₁ x₂ y h1 h2 ↦ Subtype.ext (hf_inj x₁.1 x₂.1 y.1
          ((hf'_iff x₁ y).mp h1) ((hf'_iff x₂ y).mp h2)))
      obtain ⟨e, hB_all, hmat⟩ := glue_invariant_block hclosed hB hp_inj hp_S hB_mat
        hBs f' hf'_iff e₂ hBs_mat
      exact ⟨B :: Bs, e, hB_all, hmat⟩

private def IsAxisRow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (i c : Fin n) :
    Option (Fin n) → Prop
  | none => 2 ≤ M i c ∧ ∀ m : Fin n, m ≠ c → M i m = 0
  | some j => j ≠ c ∧ 2 ≤ M i c ∧ M i j = 1 ∧ ∀ m : Fin n, m ≠ c → m ≠ j → M i m = 0

private lemma IsAxisRow.diag_ge_two {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} {i c : Fin n}
    {tgt : Option (Fin n)} (h : IsAxisRow M i c tgt) : 2 ≤ M i c := by
  cases tgt with
  | none => exact h.1
  | some _ => exact h.2.1

private lemma IsAxisRow.off_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} {i c m : Fin n}
    {tgt : Option (Fin n)} (h : IsAxisRow M i c tgt) (hm : m ≠ c) : M i m ≤ 1 := by
  cases tgt with
  | none => rw [h.2 m hm]; omega
  | some j =>
    by_cases hmj : m = j
    · subst hmj; rw [h.2.2.1]
    · rw [h.2.2.2 m hm hmj]; omega

private lemma IsAxisRow.irrefl {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} {i c : Fin n}
    {tgt : Option (Fin n)} (h : IsAxisRow M i c tgt) : tgt ≠ some c := by
  rintro rfl; exact h.1 rfl

private lemma IsAxisRow.eq_partialInjMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    {σ : Equiv.Perm (Fin n)} {nextCol : Fin n → Option (Fin n)}
    (hrow : ∀ c : Fin n, IsAxisRow M (σ c) c (nextCol c)) (c m : Fin n) :
    M (σ c) m = partialInjMatrix (fun c' ↦ M (σ c') c') nextCol c m := by
  have hc := hrow c
  simp only [partialInjMatrix, of_apply]
  by_cases hmc : m = c
  · subst hmc; simp [hc.irrefl]
  · simp only [Ne.symm hmc, ite_false, zero_add]
    rcases hnc : nextCol c with _ | j
    · rw [hnc] at hc; simp [hc.2 m hmc]
    · rw [hnc] at hc
      by_cases hmj : m = j
      · subst hmj; simp [hc.2.2.1]
      · simp [Ne.symm hmj, hc.2.2.2 m hmc hmj]

private lemma exists_axisRow {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} {k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ j : Fin n, 1 ≤ k j)
    (hdeg : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = d)
    (hk_lt : ∀ j : Fin n, k j < d)
    (hk2_lt : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → k j₁ + k j₂ < d)
    (hcrit : ∀ x : Fin n → K,
      (∀ j : Fin n, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval x = 0) →
        x = 0)
    (c : Fin n) :
    ∃ (i : Fin n) (tgt : Option (Fin n)), IsAxisRow M i c tgt := by
  classical
  let xc : Fin n → K := Pi.single c (1 : K)
  have hxc_ne : xc ≠ 0 := fun h ↦ one_ne_zero (α := K) (by simpa [xc] using congrFun h c)
  have hex_j : ∃ j : Fin n,
      (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval xc ≠ 0 := by
    by_contra hall; push Not at hall; exact hxc_ne (hcrit xc hall)
  obtain ⟨j, hj⟩ := hex_j
  rw [MvPolynomial.pderiv_invertiblePoly, map_sum] at hj
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, map_prod,
    mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_erase, Finset.mem_univ,
    and_true] at hi
  rcases hi with ⟨hmij_ne, hpow_ne, hprod_ne⟩
  have hmij_pos : 1 ≤ M i j := Nat.pos_of_ne_zero fun h0 ↦ hmij_ne (by simp [h0])
  have hoff0 : ∀ m : Fin n, m ≠ c → m ≠ j → M i m = 0 := fun m hmc hmj ↦ by
    have hm := hprod_ne m hmj
    dsimp only [xc] at hm
    rw [Pi.single_eq_of_ne hmc] at hm
    by_contra hm0; exact hm (zero_pow hm0)
  by_cases hjc : j = c
  · subst hjc
    have hall0 : ∀ m : Fin n, m ≠ j → M i m = 0 := fun m hm ↦ hoff0 m hm hm
    have hsum : M i j * k j = d := by
      rw [← hdeg i, Finset.sum_eq_single j (fun m _ hm ↦ by rw [hall0 m hm, zero_mul])
        (fun h ↦ False.elim (h (Finset.mem_univ j)))]
    have hge2 : 2 ≤ M i j :=
      (Nat.mul_lt_mul_right (hk_pos j)).mp (by rw [one_mul, hsum]; exact hk_lt j)
    exact ⟨i, none, hge2, hall0⟩
  · have hmij_eq1 : M i j = 1 := by
      dsimp only [xc] at hpow_ne
      rw [Pi.single_eq_of_ne hjc] at hpow_ne
      by_contra hne1
      exact hpow_ne (zero_pow (by omega))
    have hsum : M i c * k c + k j = d := by
      rw [← hdeg i, sum_erase_pair hjc (fun m ↦ M i m * k m)
        (fun m hmc hmj ↦ by rw [hoff0 m hmc hmj, zero_mul]), hmij_eq1, one_mul]
    have hge2 : 2 ≤ M i c :=
      (Nat.mul_lt_mul_right (hk_pos c)).mp
        (by have := hk2_lt c j (Ne.symm hjc); omega)
    exact ⟨i, some j, hjc, hge2, hmij_eq1, hoff0⟩

private lemma eval_axisRow_term_none {K : Type*} [CommSemiring K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} {i c r : Fin n}
    (h : IsAxisRow M i c none) (x : Fin n → K) :
    (M i r : K) * (x r ^ (M i r - 1) * ∏ m ∈ Finset.univ.erase r, x m ^ M i m) =
      if r = c then (M i c : K) * x c ^ (M i c - 1) else 0 := by
  classical
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    rw [Finset.prod_eq_one fun m hm ↦ by
      rw [h.2 m (Finset.mem_erase.mp hm).1, pow_zero], mul_one]
  · simp [hrc, h.2 r hrc]

private lemma eval_axisRow_term_some {K : Type*} [CommSemiring K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} {i c r j : Fin n}
    (h : IsAxisRow M i c (some j)) (x : Fin n → K) :
    (M i r : K) * (x r ^ (M i r - 1) * ∏ m ∈ Finset.univ.erase r, x m ^ M i m) =
      if r = c then (M i c : K) * (x c ^ (M i c - 1) * x j)
      else if r = j then x c ^ M i c else 0 := by
  classical
  rcases h with ⟨hjc, _, hmij, hoff⟩
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single j
      (fun m hm hmj ↦ by rw [hoff m (Finset.mem_erase.mp hm).1 hmj, pow_zero])
      (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hjc, Finset.mem_univ j⟩))),
      hmij, pow_one]
  · simp only [hrc, ↓reduceIte]
    by_cases hrj : r = j
    · subst hrj
      simp only [↓reduceIte]
      rw [hmij, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, one_mul,
        Finset.prod_eq_single c
          (fun m hm hmc ↦ by rw [hoff m hmc (Finset.mem_erase.mp hm).1, pow_zero])
          (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨Ne.symm hjc, Finset.mem_univ c⟩)))]
    · simp [hrj, hoff r hrc hrj]

/-- **Kreuzer--Skarke Atomic Decomposition for Invertible Polynomials** (Commun. Math. Phys. **150**
(1992), Theorem 1): over an algebraically closed field $K$, let $M \in M_n(\mathbb{N})$ be weighted
homogeneous of degree $d$ for positive integer weights $k_j \ge 1$ satisfying $k_j < d$ and
$k_{j_1} + k_{j_2} < d$ ($j_1 \neq j_2$). If $W_M$ has an isolated critical point at $0 \in K^n$,
then independent row and column permutations bring $M$ to a block-diagonal sum of canonical Fermat,
chain, and loop blocks. -/
theorem exists_reindex_atomicBlockListMatrix_of_isolated_crit
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    {k : Fin n → ℕ} {d : ℕ} (hk_pos : ∀ j : Fin n, 1 ≤ k j)
    (hdeg : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = d)
    (hk_lt : ∀ j : Fin n, k j < d)
    (hk2_lt : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → k j₁ + k j₂ < d)
    (hcrit : ∀ x : Fin n → K,
      (∀ j : Fin n, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval x = 0) →
        x = 0) :
    ∃ (π_row π_col : Equiv.Perm (Fin n)) (Bs : List AtomicExponentBlock)
      (hsz : atomicBlockListSize Bs = n),
      (∀ B ∈ Bs, B.IsCanonical) ∧
        M.reindex π_row π_col =
          (atomicBlockListMatrix Bs).reindex (finCongr hsz) (finCongr hsz) := by
  classical
  -- Step 1: Match each column `c` to a unique axis row `σ c` and optional pointer target.
  have hex := exists_axisRow hk_pos hdeg hk_lt hk2_lt hcrit
  let σ_fun : Fin n → Fin n := fun c ↦ (hex c).choose
  let nextCol : Fin n → Option (Fin n) := fun c ↦ (hex c).choose_spec.choose
  have hrow_fun : ∀ c : Fin n, IsAxisRow M (σ_fun c) c (nextCol c) :=
    fun c ↦ (hex c).choose_spec.choose_spec
  have hσ_inj : Function.Injective σ_fun := fun c₁ c₂ h ↦ by
    by_contra hne
    have h1 := (hrow_fun c₂).diag_ge_two
    have h2 := (hrow_fun c₁).off_le_one (Ne.symm hne)
    rw [h] at h2; omega
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hrow : ∀ c : Fin n, IsAxisRow M (σ c) c (nextCol c) := hrow_fun
  -- Step 2: Prove injectivity of pointer targets `nextCol` using isolatedness at the origin.
  have hnext_inj : ∀ c₁ c₂ j : Fin n,
      nextCol c₁ = some j → nextCol c₂ = some j → c₁ = c₂ := fun c₁ c₂ j h1 h2 ↦ by
    by_contra hc12
    have hrc1 := hrow c₁; rw [h1] at hrc1
    have hrc2 := hrow c₂; rw [h2] at hrc2
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K)
      (show 0 < M (σ c₂) c₂ by have := hrc2.2.1; omega)
    let x : Fin n → K := fun m ↦ if m = c₁ then (1 : K) else if m = c₂ then z else (0 : K)
    have hx_ne : x ≠ 0 := fun hx0 ↦ one_ne_zero (α := K) (by simpa [x] using congrFun hx0 c₁)
    have hxj : x j = 0 := by simp [x, hrc1.1, hrc2.1]
    refine hx_ne (hcrit x fun r ↦ ?_)
    rw [MvPolynomial.pderiv_invertiblePoly, map_sum]
    simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, map_prod]
    rw [← Equiv.sum_comp σ]
    rw [sum_erase_pair (Ne.symm hc12) _ fun c hcc1 hcc2 ↦ by
      have hc := hrow c
      have hxc : x c = 0 := by simp [x, hcc1, hcc2]
      have hge2 := hc.diag_ge_two
      rcases hnc : nextCol c with _ | j'
      · rw [hnc] at hc
        rw [eval_axisRow_term_none hc x]
        split_ifs <;> simp [hxc, zero_pow (show M (σ c) c - 1 ≠ 0 by omega)]
      · rw [hnc] at hc
        rw [eval_axisRow_term_some hc x]
        split_ifs
        · simp [hxc, zero_pow (show M (σ c) c - 1 ≠ 0 by omega)]
        · simp [hxc, zero_pow (show M (σ c) c ≠ 0 by omega)]
        · rfl]
    rw [eval_axisRow_term_some hrc1 x, eval_axisRow_term_some hrc2 x]
    by_cases hrj : r = j
    · subst hrj
      simp [hrc1.1, hrc2.1, x, Ne.symm hc12, hz]
    · simp [hrj, hxj]
  -- Step 3: Decompose the partial injection `(σ, nextCol)` into canonical atomic blocks.
  obtain ⟨Bs, e, hBs, hBs_mat⟩ := exists_atomicBlockList_of_partialInj n (Fintype.card_fin n)
    (fun c ↦ M (σ c) c) (fun c ↦ (hrow c).diag_ge_two) nextCol
    (fun c ↦ (hrow c).irrefl) hnext_inj
  have hsz : atomicBlockListSize Bs = n := by
    simpa using Fintype.card_eq.mpr ⟨e⟩
  let c_eq : Fin (atomicBlockListSize Bs) ≃ Fin n := finCongr hsz
  let π_col : Equiv.Perm (Fin n) := e.symm.trans c_eq
  let π_row : Equiv.Perm (Fin n) := σ.symm.trans π_col
  refine ⟨π_row, π_col, Bs, hsz, hBs, ?_⟩
  ext i j
  have hsub := congrArg (fun N ↦ N (c_eq.symm i) (c_eq.symm j)) hBs_mat
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm] at hsub ⊢
  rw [hsub, ← IsAxisRow.eq_partialInjMatrix hrow]
  rfl

private lemma cy_weights_bounds {n : ℕ} (hn : 3 ≤ n) {k : Fin n → ℕ}
    (hk_pos : ∀ j : Fin n, 1 ≤ k j) :
    (∀ j : Fin n, k j < ∑ m : Fin n, k m) ∧
      (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → k j₁ + k j₂ < ∑ m : Fin n, k m) := by
  have hk2_lt : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → k j₁ + k j₂ < ∑ j : Fin n, k j := fun j₁ j₂ hj12 ↦ by
    have hcard : ({j₁, j₂} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_pair hj12, Finset.card_fin]; omega
    obtain ⟨j₃, _, hj₃_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj₃_not
    have hsub := Finset.sum_le_sum_of_subset (f := k)
      (Finset.subset_univ ({j₃, j₁, j₂} : Finset (Fin n)))
    rw [Finset.sum_insert (by simp [hj₃_not.1, hj₃_not.2]), Finset.sum_pair hj12] at hsub
    have := hk_pos j₃; omega
  have hk_lt : ∀ j : Fin n, k j < ∑ m : Fin n, k m := fun j ↦ by
    let j' : Fin n := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : j ≠ j' := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [j'] at hv; split_ifs at hv <;> simp only at hv <;> omega
    have := hk2_lt j j' hne
    have := hk_pos j'; omega
  exact ⟨hk_lt, hk2_lt⟩

/-- **Calabi--Yau Weight Specialization of Kreuzer--Skarke Decomposition**: for $n \ge 3$ variables
and positive integer weights $k_j \ge 1$ satisfying $\sum_j M_{i,j} k_j = \sum_j k_j$, an isolated
critical point at $0 \in K^n$ implies row/column equivalence to a canonical block-diagonal sum of
Fermat, chain, and loop blocks. -/
theorem exists_reindex_atomicBlockListMatrix_of_cy_weights
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℕ} {k : Fin n → ℕ} (hk_pos : ∀ j : Fin n, 1 ≤ k j)
    (hcy : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = ∑ j : Fin n, k j)
    (hcrit : ∀ x : Fin n → K,
      (∀ j : Fin n, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval x = 0) →
        x = 0) :
    ∃ (π_row π_col : Equiv.Perm (Fin n)) (Bs : List AtomicExponentBlock)
      (hsz : atomicBlockListSize Bs = n),
      (∀ B ∈ Bs, B.IsCanonical) ∧
        M.reindex π_row π_col =
          (atomicBlockListMatrix Bs).reindex (finCongr hsz) (finCongr hsz) := by
  obtain ⟨hk_lt, hk2_lt⟩ := cy_weights_bounds hn hk_pos
  exact exists_reindex_atomicBlockListMatrix_of_isolated_crit hk_pos hcy hk_lt hk2_lt hcrit

/-- Under positive integer weights satisfying $k_j < d$ and $k_{j_1} + k_{j_2} < d$, an isolated
critical point at $0 \in K^n$ forces `Matrix.HasPositiveRationalWeights M`. -/
theorem hasPositiveRationalWeights_of_isolated_crit_weighted
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    {k : Fin n → ℕ} {d : ℕ} (hk_pos : ∀ j : Fin n, 1 ≤ k j)
    (hdeg : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = d)
    (hk_lt : ∀ j : Fin n, k j < d)
    (hk2_lt : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → k j₁ + k j₂ < d)
    (hcrit : ∀ x : Fin n → K,
      (∀ j : Fin n, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval x = 0) →
        x = 0) :
    HasPositiveRationalWeights M := by
  obtain ⟨π_row, π_col, Bs, hsz, hBs, hM⟩ :=
    exists_reindex_atomicBlockListMatrix_of_isolated_crit hk_pos hdeg hk_lt hk2_lt hcrit
  rw [← hasPositiveRationalWeights_reindex_row_col_iff π_row π_col, hM,
    hasPositiveRationalWeights_reindex_iff]
  exact hasPositiveRationalWeights_atomicBlockListMatrix hBs

/-- Under positive integer weights satisfying $k_j < d$ and $k_{j_1} + k_{j_2} < d$, an isolated
critical point at $0 \in K^n$ forces `Matrix.IsNonsingularExponent M` ($\det M_{\mathbb{Z}} \neq
0$). -/
theorem isNonsingularExponent_of_isolated_crit_weighted
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    {k : Fin n → ℕ} {d : ℕ} (hk_pos : ∀ j : Fin n, 1 ≤ k j)
    (hdeg : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = d)
    (hk_lt : ∀ j : Fin n, k j < d)
    (hk2_lt : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → k j₁ + k j₂ < d)
    (hcrit : ∀ x : Fin n → K,
      (∀ j : Fin n, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval x = 0) →
        x = 0) :
    IsNonsingularExponent M :=
  (hasPositiveRationalWeights_of_isolated_crit_weighted hk_pos hdeg hk_lt hk2_lt
    hcrit).isNonsingularExponent

/-- Under positive integer weights satisfying $k_j < d$ and $k_{j_1} + k_{j_2} < d$, an isolated
critical point at $0 \in K^n$ forces strictly positive Berglund--Hübsch dual rational weights
`Matrix.HasPositiveRationalWeights Mᵀ`. -/
theorem hasPositiveRationalWeights_transpose_of_isolated_crit_weighted
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    {k : Fin n → ℕ} {d : ℕ} (hk_pos : ∀ j : Fin n, 1 ≤ k j)
    (hdeg : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = d)
    (hk_lt : ∀ j : Fin n, k j < d)
    (hk2_lt : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → k j₁ + k j₂ < d)
    (hcrit : ∀ x : Fin n → K,
      (∀ j : Fin n, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval x = 0) →
        x = 0) :
    HasPositiveRationalWeights Mᵀ := by
  obtain ⟨π_row, π_col, Bs, hsz, hBs, hM⟩ :=
    exists_reindex_atomicBlockListMatrix_of_isolated_crit hk_pos hdeg hk_lt hk2_lt hcrit
  have htr : Mᵀ.reindex π_col π_row =
      (atomicBlockListMatrix Bs)ᵀ.reindex (finCongr hsz) (finCongr hsz) := by
    ext i j
    simpa only [reindex_apply, submatrix_apply, transpose_apply] using
      congrArg (fun N ↦ N j i) hM
  rw [← hasPositiveRationalWeights_reindex_row_col_iff π_col π_row, htr,
    hasPositiveRationalWeights_reindex_iff]
  exact hasPositiveRationalWeights_atomicBlockListMatrix_transpose hBs

/-- For $n \ge 3$ and Calabi--Yau weights $\sum_j M_{i,j} k_j = \sum_j k_j$ ($k_j \ge 1$), an
isolated critical point at $0 \in K^n$ forces `Matrix.HasPositiveRationalWeights M`. -/
theorem hasPositiveRationalWeights_of_isolated_crit_cy_weights
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℕ} {k : Fin n → ℕ} (hk_pos : ∀ j : Fin n, 1 ≤ k j)
    (hcy : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = ∑ j : Fin n, k j)
    (hcrit : ∀ x : Fin n → K,
      (∀ j : Fin n, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval x = 0) →
        x = 0) :
    HasPositiveRationalWeights M := by
  obtain ⟨hk_lt, hk2_lt⟩ := cy_weights_bounds hn hk_pos
  exact hasPositiveRationalWeights_of_isolated_crit_weighted hk_pos hcy hk_lt hk2_lt hcrit

/-- For $n \ge 3$ and Calabi--Yau weights $\sum_j M_{i,j} k_j = \sum_j k_j$ ($k_j \ge 1$), an
isolated critical point at $0 \in K^n$ forces `Matrix.IsNonsingularExponent M`. -/
theorem isNonsingularExponent_of_isolated_crit_cy_weights
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℕ} {k : Fin n → ℕ} (hk_pos : ∀ j : Fin n, 1 ≤ k j)
    (hcy : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = ∑ j : Fin n, k j)
    (hcrit : ∀ x : Fin n → K,
      (∀ j : Fin n, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval x = 0) →
        x = 0) :
    IsNonsingularExponent M :=
  (hasPositiveRationalWeights_of_isolated_crit_cy_weights hn hk_pos hcy hcrit).isNonsingularExponent

/-- For $n \ge 3$ and Calabi--Yau weights $\sum_j M_{i,j} k_j = \sum_j k_j$ ($k_j \ge 1$), an
isolated critical point at $0 \in K^n$ forces strictly positive Berglund--Hübsch dual rational
weights `Matrix.HasPositiveRationalWeights Mᵀ`. -/
theorem hasPositiveRationalWeights_transpose_of_isolated_crit_cy_weights
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℕ} {k : Fin n → ℕ} (hk_pos : ∀ j : Fin n, 1 ≤ k j)
    (hcy : ∀ i : Fin n, ∑ j : Fin n, M i j * k j = ∑ j : Fin n, k j)
    (hcrit : ∀ x : Fin n → K,
      (∀ j : Fin n, (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K M)).eval x = 0) →
        x = 0) :
    HasPositiveRationalWeights Mᵀ := by
  obtain ⟨hk_lt, hk2_lt⟩ := cy_weights_bounds hn hk_pos
  exact hasPositiveRationalWeights_transpose_of_isolated_crit_weighted hk_pos hcy hk_lt hk2_lt hcrit

end AtomicDecomposition

section ClassificationWitnesses

/-- The $2 \times 2$ non-atomic exponent matrix $\begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$
($W = X_0 X_1 + X_1^2$) at the boundary $k_0 + k_1 = 2 = d$. -/
def nonAtomic22Matrix : Matrix (Fin 2) (Fin 2) ℕ :=
  of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 2

/-- Definitional formula for `PaperLib.Matrix.nonAtomic22Matrix`. -/
theorem nonAtomic22Matrix_def :
    nonAtomic22Matrix = of fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 0 then 0 else 2 := by
  rfl

/-- Entry formula for `PaperLib.Matrix.nonAtomic22Matrix`. -/
@[simp, grind =] theorem nonAtomic22Matrix_apply (i j : Fin 2) :
    nonAtomic22Matrix i j = if i = 0 then 1 else if j = 0 then 0 else 2 := by
  rfl

private lemma row_exists_ge_two_atomicBlockListMatrix : {Bs : List AtomicExponentBlock} →
    (∀ B ∈ Bs, B.IsCanonical) →
    ∀ i : Fin (atomicBlockListSize Bs), 2 ≤ atomicBlockListMatrix Bs i i
  | [], _, i => Fin.elim0 i
  | B :: _, hBs, i => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    simp only [atomicBlockListMatrix_cons, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases s with i₁ | i₂
    · exact (hBs B List.mem_cons_self).diag_ge_two i₁
    · exact row_exists_ge_two_atomicBlockListMatrix
        (fun B' hB' ↦ hBs B' (List.mem_cons_of_mem _ hB')) i₂

/-- **Sharpness of $k_{j_1} + k_{j_2} < d$ at $n = 2$**: over every field $K$, the quadratic
polynomial $W = X_0 X_1 + X_1^2$ (`PaperLib.Matrix.nonAtomic22Matrix`) is weighted homogeneous of
degree $d = 2$ for $k = (1, 1)$ ($k_j < 2$, $k_0 + k_1 = 2$) with an isolated critical point at
$0 \in K^2$, yet is not row/column-permutation equivalent to any canonical atomic block sum and
fails `Matrix.HasPositiveRationalWeights nonAtomic22Matrixᵀ`. -/
theorem sharpness_two_weight_bound_nonAtomic22Matrix (K : Type*) [Field K] :
    (∀ i : Fin 2, ∑ j : Fin 2, nonAtomic22Matrix i j * 1 = 2) ∧
      (∀ x : Fin 2 → K,
        (∀ j : Fin 2,
          (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K nonAtomic22Matrix)).eval x = 0) →
          x = 0) ∧
      ¬ (∃ (π_row π_col : Equiv.Perm (Fin 2)) (Bs : List AtomicExponentBlock)
          (hsz : atomicBlockListSize Bs = 2),
          (∀ B ∈ Bs, B.IsCanonical) ∧
            nonAtomic22Matrix.reindex π_row π_col =
              (atomicBlockListMatrix Bs).reindex (finCongr hsz) (finCongr hsz)) ∧
      ¬ HasPositiveRationalWeights nonAtomic22Matrixᵀ := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun x hx ↦ ?_, ?_, ?_⟩
  · have h0 := hx 0
    have h1 := hx 1
    rw [MvPolynomial.pderiv_invertiblePoly, Fin.sum_univ_two] at h0 h1
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [he0] at h0; rw [he1] at h1
    simp only [map_add, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
      Finset.prod_singleton, nonAtomic22Matrix_apply] at h0 h1
    norm_num at h0 h1
    ext i; fin_cases i
    · simpa [h0] using h1
    · exact h0
  · rintro ⟨π_row, π_col, Bs, hsz, hBs, hM⟩
    let idx : Fin (atomicBlockListSize Bs) := (finCongr hsz).symm (π_row 0)
    have hge2 : 2 ≤ atomicBlockListMatrix Bs idx idx :=
      row_exists_ge_two_atomicBlockListMatrix hBs idx
    have hent := congrArg (fun N ↦ N (π_row 0) (finCongr hsz idx)) hM
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at hent
    rw [← hent] at hge2
    have hle1 : nonAtomic22Matrix 0 (π_col.symm (finCongr hsz idx)) = 1 := by simp
    omega
  · intro hpos
    have hns := hpos.isNonsingularExponent
    have hq : (fun j : Fin 2 ↦ if j = 0 then (1 : ℚ) else 0) =
        rationalWeight nonAtomic22Matrixᵀ :=
      hns.eq_rationalWeight_of_sum_mul_eq_one fun i ↦ by
        fin_cases i <;> norm_num [Fin.sum_univ_two, nonAtomic22Matrix]
    have hp1 := (hasPositiveRationalWeights_iff _).mp hpos |>.2 1
    rw [← hq] at hp1; norm_num at hp1

/-- Five-variable mixed canonical atomic block list combining a Fermat block ($X_0^6$), a chain
block ($X_1^3 X_2 + X_2^4$), and a loop block ($X_3^5 X_4 + X_4^5 X_3$). -/
def mixedCy5BlockList : List AtomicExponentBlock :=
  [AtomicExponentBlock.fermat 6,
   AtomicExponentBlock.chain 0 (fun i ↦ if i = 0 then 3 else 4),
   AtomicExponentBlock.loop 0 (fun _ ↦ 5)]

/-- Definitional formula for `PaperLib.Matrix.mixedCy5BlockList`. -/
theorem mixedCy5BlockList_def :
    mixedCy5BlockList =
      [AtomicExponentBlock.fermat 6,
       AtomicExponentBlock.chain 0 (fun i ↦ if i = 0 then 3 else 4),
       AtomicExponentBlock.loop 0 (fun _ ↦ 5)] := by
  rfl

/-- Total variable count of `PaperLib.Matrix.mixedCy5BlockList` is $5$. -/
@[simp, grind =] theorem size_mixedCy5BlockList :
    atomicBlockListSize mixedCy5BlockList = 5 := by
  rfl

/-- Five-variable mixed Fermat--chain--loop strict Calabi--Yau exponent matrix in
$\mathbb{P}(2, 3, 3, 2, 2)[12]$. -/
def mixedCy5ExponentMatrix : Matrix (Fin 5) (Fin 5) ℕ :=
  (atomicBlockListMatrix mixedCy5BlockList).reindex
    (finCongr size_mixedCy5BlockList) (finCongr size_mixedCy5BlockList)

/-- Definitional formula for `PaperLib.Matrix.mixedCy5ExponentMatrix`. -/
theorem mixedCy5ExponentMatrix_def :
    mixedCy5ExponentMatrix =
      (atomicBlockListMatrix mixedCy5BlockList).reindex
        (finCongr size_mixedCy5BlockList) (finCongr size_mixedCy5BlockList) := by
  rfl

private lemma det_intCast_atomicBlockListMatrix_cons (B : AtomicExponentBlock)
    (Bs : List AtomicExponentBlock) :
    ((atomicBlockListMatrix (B :: Bs)).map (Nat.cast : ℕ → ℤ)).det =
      (B.toMatrix.map (Nat.cast : ℕ → ℤ)).det *
        ((atomicBlockListMatrix Bs).map (Nat.cast : ℕ → ℤ)).det := by
  rw [atomicBlockListMatrix_cons]
  change (reindex finSumFinEquiv finSumFinEquiv
    ((fromBlocks B.toMatrix 0 0 (atomicBlockListMatrix Bs)).map (Nat.cast : ℕ → ℤ))).det = _
  rw [det_reindex_self, det_intCast_fromBlocks]

/-- **Intended-domain joint witness ($n = 5$)**: `PaperLib.Matrix.mixedCy5ExponentMatrix` combines
Fermat, chain, and loop blocks in $n = 5 \ge 3$ variables, satisfies the strict Calabi--Yau weight
identity $\sum_j M_{i,j} k_j = \sum_j k_j = 12$ for $k = (2, 3, 3, 2, 2)$, has an isolated critical
point at $0 \in K^5$ over every characteristic-zero algebraically closed field $K$, and satisfies
`Matrix.IsStrictCalabiYauExponent` together with positive primal and dual rational weights. -/
theorem strictCalabiYau_and_isolated_crit_mixedCy5ExponentMatrix
    (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    (∀ B ∈ mixedCy5BlockList, B.IsCanonical) ∧
      (let k : Fin 5 → ℕ := ![2, 3, 3, 2, 2]
       (∀ j : Fin 5, 1 ≤ k j) ∧
         (∀ i : Fin 5, ∑ j : Fin 5, mixedCy5ExponentMatrix i j * k j = ∑ j : Fin 5, k j)) ∧
      (∀ x : Fin 5 → K,
        (∀ j : Fin 5,
          (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K mixedCy5ExponentMatrix)).eval x =
            0) → x = 0) ∧
      IsStrictCalabiYauExponent mixedCy5ExponentMatrix ∧
      HasPositiveRationalWeights mixedCy5ExponentMatrix ∧
      HasPositiveRationalWeights mixedCy5ExponentMatrixᵀ := by
  -- Step 1: Verify block canonicity and transfer positive primal and dual rational weights.
  have hBs : ∀ B ∈ mixedCy5BlockList, B.IsCanonical := by
    intro B hB
    simp only [mixedCy5BlockList, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl
    · exact (AtomicExponentBlock.isCanonical_fermat 6).mpr (by omega)
    · refine (AtomicExponentBlock.isCanonical_chain 0 _).mpr
        ((isCanonicalExponentTuple_iff _).mpr fun i ↦ ?_)
      fin_cases i <;> decide
    · exact (AtomicExponentBlock.isCanonical_loop 0 _).mpr
        ((isCanonicalExponentTuple_iff _).mpr fun _ ↦ by omega)
  have hrefl : mixedCy5ExponentMatrix = atomicBlockListMatrix mixedCy5BlockList := by
    ext i j; rfl
  have hpos : HasPositiveRationalWeights mixedCy5ExponentMatrix := by
    rw [mixedCy5ExponentMatrix_def, hasPositiveRationalWeights_reindex_iff]
    exact hasPositiveRationalWeights_atomicBlockListMatrix hBs
  have hpos_tr : HasPositiveRationalWeights mixedCy5ExponentMatrixᵀ := by
    have htr : mixedCy5ExponentMatrixᵀ =
        (atomicBlockListMatrix mixedCy5BlockList)ᵀ.reindex
          (finCongr size_mixedCy5BlockList) (finCongr size_mixedCy5BlockList) := by
      ext i j; rfl
    rw [htr, hasPositiveRationalWeights_reindex_iff]
    exact hasPositiveRationalWeights_atomicBlockListMatrix_transpose hBs
  have hns : IsNonsingularExponent mixedCy5ExponentMatrix := hpos.isNonsingularExponent
  -- Step 2: Check the Calabi-Yau weight identity for `k = ![2, 3, 3, 2, 2]`.
  have hk_cy : (∀ j : Fin 5, 1 ≤ (![2, 3, 3, 2, 2] : Fin 5 → ℕ) j) ∧
      (∀ i : Fin 5, ∑ j : Fin 5, mixedCy5ExponentMatrix i j * (![2, 3, 3, 2, 2] : Fin 5 → ℕ) j =
        ∑ j : Fin 5, (![2, 3, 3, 2, 2] : Fin 5 → ℕ) j) := by
    refine ⟨fun j ↦ by fin_cases j <;> decide, ?_⟩
    have hmat : mixedCy5ExponentMatrix =
        atomicBlockListMatrix
          [AtomicExponentBlock.fermat 6,
           AtomicExponentBlock.chain 0 (fun i ↦ if i = 0 then 3 else 4),
           AtomicExponentBlock.loop 0 (fun _ ↦ 5)] := by
      ext i j; rfl
    have hf6 : (AtomicExponentBlock.fermat 6).toMatrix = of fun _ _ ↦ 6 := by
      ext u v; exact AtomicExponentBlock.toMatrix_fermat 6 u v
    rw [hmat]
    simp only [atomicBlockListMatrix_cons, atomicBlockListMatrix_nil, hf6,
      AtomicExponentBlock.toMatrix_chain, AtomicExponentBlock.toMatrix_loop,
      chainExponentMatrix_def, loopExponentMatrix_def]
    decide
  -- Step 3: Evaluate `det = 1728 ≠ 0` in `K` to deduce isolatedness of the origin.
  have hdet :
      (((atomicBlockListMatrix mixedCy5BlockList).map (Nat.cast : ℕ → ℤ)).det : K) ≠ 0 := by
    have hdetZ :
        ((atomicBlockListMatrix mixedCy5BlockList).map (Nat.cast : ℕ → ℤ)).det = 1728 := by
      rw [mixedCy5BlockList_def, det_intCast_atomicBlockListMatrix_cons,
        det_intCast_atomicBlockListMatrix_cons, det_intCast_atomicBlockListMatrix_cons]
      have hd1 : (((AtomicExponentBlock.fermat 6).toMatrix).map (Nat.cast : ℕ → ℤ)).det = 6 := by
        rw [det_unique]; simp [AtomicExponentBlock.toMatrix_fermat]
      have hd2 : (((AtomicExponentBlock.chain 0 fun i ↦ if i = 0 then 3 else 4).toMatrix).map
          (Nat.cast : ℕ → ℤ)).det = 12 := by
        rw [AtomicExponentBlock.toMatrix_chain, det_chainExponentMatrix, Fin.prod_univ_two]
        norm_num
      have hd3 : (((AtomicExponentBlock.loop 0 fun _ ↦ 5).toMatrix).map
          (Nat.cast : ℕ → ℤ)).det = 24 := by
        rw [AtomicExponentBlock.toMatrix_loop, det_loopExponentMatrix (by omega),
          Fin.prod_univ_two]
        norm_num
      have hd0 : ((atomicBlockListMatrix []).map (Nat.cast : ℕ → ℤ)).det = 1 := det_isEmpty
      rw [hd1, hd2, hd3, hd0]; norm_num
    rw [hdetZ]; norm_num
  have hcrit : ∀ x : Fin 5 → K,
      (∀ j : Fin 5,
        (MvPolynomial.pderiv j (MvPolynomial.invertiblePoly K mixedCy5ExponentMatrix)).eval x =
          0) → x = 0 := by
    rw [hrefl]
    exact (isolated_crit_atomicBlockListMatrix_iff hBs).mpr hdet
  -- Step 4: Identify the rational weight vector `k / 12` to confirm strict Calabi-Yau status.
  have hscy : IsStrictCalabiYauExponent mixedCy5ExponentMatrix := by
    rw [isStrictCalabiYauExponent_iff]
    refine ⟨hns, ?_⟩
    let q : Fin 5 → ℚ := fun j ↦ ((![2, 3, 3, 2, 2] : Fin 5 → ℕ) j : ℚ) / 12
    have hq : q = rationalWeight mixedCy5ExponentMatrix :=
      hns.eq_rationalWeight_of_sum_mul_eq_one fun i ↦ by
        have hi := hk_cy.2 i
        have h12 : (∑ j : Fin 5, (![2, 3, 3, 2, 2] : Fin 5 → ℕ) j) = 12 := by decide
        rw [h12] at hi
        have hq_sum : (∑ j : Fin 5, (mixedCy5ExponentMatrix i j : ℚ) *
            ((![2, 3, 3, 2, 2] : Fin 5 → ℕ) j : ℚ)) = 12 := by exact_mod_cast hi
        calc ∑ j : Fin 5, (mixedCy5ExponentMatrix i j : ℚ) * q j
            = (∑ j : Fin 5, (mixedCy5ExponentMatrix i j : ℚ) *
                ((![2, 3, 3, 2, 2] : Fin 5 → ℕ) j : ℚ)) * (12 : ℚ)⁻¹ := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by dsimp [q]; ring
          _ = 1 := by rw [hq_sum]; norm_num
    rw [← hq, Fin.sum_univ_five]; norm_num [q]
  exact ⟨hBs, hk_cy, hcrit, hscy, hpos, hpos_tr⟩

end ClassificationWitnesses

end PaperLib.Matrix
