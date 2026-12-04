module

public import PaperLib.Combinatorics.StructuralDecomposition.ThickTeInterlace

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Linarith

/-!
# Structural Decomposition of Totally Equimodular Matrices

Under standard Lean axioms, structural decomposition lemmas for totally equimodular integer
matrices:

* `Matrix.exists_square_factor_of_te` — equimodular rectangular-to-square factorization `B * U = A`
  with `B = A.submatrix id J`, `B.det ≠ 0`, and `U.submatrix id J = 1`.
* `Matrix.RowAdj`, `Matrix.RowEqv`, `Matrix.exists_block_decomp_or_connected` — bipartite connected
  component block splitting `fromBlocks A₁ 0 0 A₂` for nonsingular square integer matrices.
* `Matrix.exists_scale_pmZeroOne_of_connected` — positive integer scaling of connected nonsingular
  totally equimodular matrices to `{-1, 0, 1}` entries.
* `Matrix.det_complementary_minor_fin_of_mul_eq_smul` — Jacobi complementary-minor identity.
* `Matrix.camion_pmZeroOne` — Camion's determinant-2 and parity theorem for minimally non-TU
  `{-1, 0, 1}` matrices (`|det M| = 2`, all adjugate entries `±1`, even row and column sums).
* `Matrix.minimally_nonTU_isolation` — every connected nonsingular `{-1, 0, 1}` totally
  equimodular matrix with all `2 × 2` minors in `{-1, 0, 1}` has either `|det A| = 1` or
  `|det A| = 2` with all adjugate entries `±1` and even column sums.
* `Matrix.isPMOneMatrix_of_det_two_minor` — zero-free component theorem: a connected nonsingular
  `{-1, 0, 1}` totally equimodular matrix containing a `2 × 2` minor of `natAbs = 2` is zero-free
  (`IsPMOneMatrix`).
* `Matrix.exists_thin_pmOne_inv` — `A * M = 2 • 1` for thin `{-1, 1}` matrices.
* `Matrix.exists_fullThickTeInterlace_submatrix_of_not_thin` — minimal non-thin submatrix of a
  `{-1, 1}` matrix is a full thick te-interlace.
-/

@[expose] public section

namespace Matrix

/-! ### Basic matrix determinant and Cramer helpers -/

private lemma det_map_intCast_rat' {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) := ((Int.castRingHom ℚ).map_det A).symm

private lemma isTotallyEquimodular_transpose {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyEquimodular) : Aᵀ.IsTotallyEquimodular := by
  rw [isTotallyEquimodular_iff]
  intro r S T hvan f₁ f₂ g₁ g₂ hf₁ hg₁ hf₂ hg₂ h1 h2
  have hvan' : ∀ (f : Fin (r + 1) → m) (g : Fin (r + 1) → n),
      (∀ i, f i ∈ T) → (∀ j, g j ∈ S) → (A.submatrix f g).det = 0 := fun f g hf hg ↦ by
    rw [← det_transpose, transpose_submatrix]; exact hvan g f hg hf
  have h1' : (A.submatrix g₁ f₁).det ≠ 0 := by
    rwa [← det_transpose, transpose_submatrix]
  have h2' : (A.submatrix g₂ f₂).det ≠ 0 := by
    rwa [← det_transpose, transpose_submatrix]
  have heq := (isTotallyEquimodular_iff A).mp hA r T S hvan' g₁ g₂ f₁ f₂ hg₁ hf₁ hg₂ hf₂ h1' h2'
  rwa [← det_transpose (A.submatrix g₁ f₁), transpose_submatrix,
    ← det_transpose (A.submatrix g₂ f₂), transpose_submatrix] at heq

private lemma det_submatrix_eq_zero_of_not_inj_left {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℤ) {f g : m → n} (hf : ¬ Function.Injective f) : (A.submatrix f g).det = 0 := by
  rw [Function.Injective] at hf; push Not at hf
  obtain ⟨i, j, h1, h2⟩ := hf; exact det_zero_of_row_eq h2 (funext fun k ↦ by simp [h1])

private lemma det_submatrix_eq_zero_of_not_inj_right {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℤ) {f g : m → n} (hg : ¬ Function.Injective g) : (A.submatrix f g).det = 0 := by
  rw [← det_transpose, transpose_submatrix]; exact det_submatrix_eq_zero_of_not_inj_left Aᵀ hg

private lemma det_submatrix_natAbs_of_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (er ec : m ≃ n) :
    (A.submatrix er ec).det.natAbs = A.det.natAbs := by
  have hfactor : A.submatrix er ec = (A.submatrix er er).submatrix id (ec.trans er.symm) := by
    ext i j; simp
  have hcol : ((A.submatrix er er).submatrix id (ec.trans er.symm)).det =
      (Equiv.Perm.sign (ec.trans er.symm) : ℤ) * (A.submatrix er er).det := by
    rw [← det_transpose, transpose_submatrix, det_permute, det_transpose]; simp
  rw [hfactor, hcol, det_submatrix_equiv_self er A, Int.natAbs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ec.trans er.symm)) with h | h <;> simp [h]

private lemma det_updateCol_eq_adjugate_mulVec {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ)
    (hdet : B.det ≠ 0) (i : Fin k) (v : Fin k → ℤ) :
    (B.updateCol i v).det = (B.adjugate *ᵥ v) i := by
  have hdet_adj : B.adjugate.det = B.det ^ (k - 1) := by
    rcases k with _ | k'
    · exact (Fin.elim0 i)
    · have h1 := congrArg Matrix.det (adjugate_mul B)
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, pow_succ] at h1
      exact mul_right_cancel₀ hdet h1
  let D : Matrix (Fin k) (Fin k) ℤ := B.adjugate * B.updateCol i v
  have hD_col : ∀ r c, c ≠ i → D r c = if r = c then B.det else 0 := fun r c hci ↦ by
    have h1 := congrFun (congrFun (adjugate_mul B) r) c
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at h1
    simp only [D, Matrix.mul_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [hci]
  have hD_i : ∀ r, D r i = (B.adjugate *ᵥ v) r := fun r ↦ by
    simp only [D, Matrix.mul_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun t _ ↦ by simp
  have hD_det : D.det = (B.adjugate *ᵥ v) i * B.det ^ (k - 1) := by
    rw [det_apply']
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Equiv.Perm.coe_one, id_eq, Int.cast_one,
        one_mul]
      rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ D r r) (Finset.mem_univ i), hD_i i]
      congr 1
      calc ∏ r ∈ Finset.univ.erase i, D r r = ∏ _r ∈ Finset.univ.erase i, B.det :=
              Finset.prod_congr rfl fun r hr ↦ by
                rw [hD_col r r (Finset.ne_of_mem_erase hr)]; simp
        _ = B.det ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ = B.det ^ (k - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    · intro σ _ hσ1
      have hex : ∃ r : Fin k, r ≠ i ∧ σ r ≠ r := by
        by_contra! hall
        apply hσ1; refine Equiv.ext fun r ↦ ?_
        by_cases hri : r = i
        · subst hri
          by_contra hne
          have hne' : σ r ≠ r := hne
          have h1 := hall (σ r) hne'
          exact hne' (σ.injective h1)
        · exact hall r hri
      obtain ⟨r, hri, hσr⟩ := hex
      have h0 : D (σ r) r = 0 := by rw [hD_col (σ r) r hri]; simp [hσr]
      have hprod : ∏ j : Fin k, D (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ r) h0
      rw [hprod, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmul : D.det = B.det ^ (k - 1) * (B.updateCol i v).det := by
    rw [det_mul, hdet_adj]
  exact mul_left_cancel₀ (pow_ne_zero (k - 1) hdet) (by linarith)

private lemma det_updateCol_single_eq {r : ℕ} (P Q : Matrix (Fin r) (Fin r) ℤ)
    (a₀ t₀ : Fin r) (h : ∀ a, a ≠ a₀ → ∀ b, b ≠ t₀ → P a b = Q a b) :
    (P.updateCol t₀ (Pi.single a₀ 1)).det = (Q.updateCol t₀ (Pi.single a₀ 1)).det := by
  cases r with
  | zero => exact Fin.elim0 a₀
  | succ r' =>
    have expand : ∀ R : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℤ,
        (R.updateCol t₀ (Pi.single a₀ 1)).det =
          (-1 : ℤ) ^ ((a₀ : ℕ) + (t₀ : ℕ)) * (R.submatrix a₀.succAbove t₀.succAbove).det := by
      intro R
      rw [← det_transpose, det_succ_row ((R.updateCol t₀ (Pi.single a₀ 1))ᵀ) t₀]
      rw [Finset.sum_eq_single a₀]
      · simp only [transpose_apply, Matrix.updateCol_self, Pi.single_eq_same, mul_one]
        rw [← det_transpose, transpose_submatrix, transpose_transpose]
        have hsub : (R.updateCol t₀ (Pi.single a₀ 1)).submatrix a₀.succAbove t₀.succAbove =
            R.submatrix a₀.succAbove t₀.succAbove := by
          ext x y; simp [Fin.succAbove_ne]
        rw [hsub]; ring
      · intro x _ hxa
        simp [transpose_apply, Matrix.updateCol_self, Pi.single_eq_of_ne hxa]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [expand P, expand Q]
    congr 2; ext x y
    exact h _ (Fin.succAbove_ne a₀ x) _ (Fin.succAbove_ne t₀ y)

/-! ### Equimodular rectangular-to-square factorization -/

/-- Every full-row-rank rectangular totally equimodular matrix `A : Matrix (Fin k) n ℤ` factors
as `A = B * U` where `B = A.submatrix id J` is nonsingular square and `U.submatrix id J = 1`. -/
theorem exists_square_factor_of_te {k : ℕ} {n : Type*} [Finite n] {A : Matrix (Fin k) n ℤ}
    (hA : A.IsTotallyEquimodular) (hli : LinearIndependent ℝ (fun i j ↦ (A i j : ℝ))) :
    ∃ (J : Fin k → n) (U : Matrix (Fin k) n ℤ),
      (A.submatrix id J).det ≠ 0 ∧ (A.submatrix id J) * U = A ∧ U.submatrix id J = 1 := by
  classical
  have : Fintype n := Fintype.ofFinite n
  let AQ : Matrix (Fin k) n ℚ := A.map (Int.cast : ℤ → ℚ)
  have hliQ : LinearIndependent ℚ (fun i : Fin k ↦ fun j : n ↦ (A i j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcR : (∑ i : Fin k, (c i : ℝ) • (fun j : n ↦ (A i j : ℝ))) = 0 := by
      ext j; have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      exact_mod_cast hj
    intro i; exact_mod_cast Fintype.linearIndependent_iff.mp hli (fun i ↦ (c i : ℝ)) hcR i
  have hrank : AQ.rank = k := by
    rw [← rank_transpose, rank_eq_finrank_span_cols]
    have hrange : Set.range AQᵀ.col = Set.range (fun i : Fin k ↦ fun j : n ↦ (A i j : ℚ)) := by
      ext v; rfl
    rw [hrange, finrank_span_eq_card hliQ, Fintype.card_fin]
  have hspan_top : Submodule.span ℚ (Set.range AQ.col) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by
      rw [← rank_eq_finrank_span_cols AQ, hrank,
        Module.finrank_eq_card_basis (Pi.basisFun ℚ (Fin k)), Fintype.card_fin])
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℚ AQ.col
  have : Finite κ := Finite.of_injective a ha_inj; have : Fintype κ := Fintype.ofFinite κ
  let b_κ : Module.Basis κ ℚ (Fin k → ℚ) := Module.Basis.mk hli_a (hspan_top ▸ hspan_a).ge
  have hcard : k = Fintype.card κ := by
    rw [← Fintype.card_fin k, ← Module.finrank_eq_card_basis (Pi.basisFun ℚ (Fin k)),
      Module.finrank_eq_card_basis b_κ]
  let eκ : Fin k ≃ κ := Fintype.equivOfCardEq (by simpa using hcard)
  let b_k := b_κ.reindex eκ.symm
  let J : Fin k → n := fun r ↦ a (eκ r)
  let B : Matrix (Fin k) (Fin k) ℤ := A.submatrix id J
  have hBC : (B.map (Int.cast : ℤ → ℚ)) * (of fun r i ↦ b_k.repr (Pi.single i 1) r) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have hsum := congrFun (b_k.sum_repr (Pi.single j 1)) i
    have hb : ∀ r, b_k r i = (B i r : ℚ) := fun r ↦ by simp [b_k, b_κ, AQ, B, J, Matrix.col]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [map_apply, of_apply, mul_comm, eq_comm] using hsum
  have hBdet : B.det ≠ 0 := fun h0 ↦ zero_ne_one (by
    have h1 := congrArg Matrix.det hBC
    rwa [det_mul, det_one, det_map_intCast_rat' B, h0, Int.cast_zero, zero_mul] at h1)
  let P : Matrix (Fin k) n ℤ := B.adjugate * A
  have hP_entry : ∀ i j, P i j = (A.submatrix id (Function.update J i j)).det := fun i j ↦ by
    have hsub : A.submatrix id (Function.update J i j) = B.updateCol i (fun r ↦ A r j) := by
      ext r c; by_cases hci : c = i <;> simp [B, hci]
    rw [hsub, det_updateCol_eq_adjugate_mulVec B hBdet i (fun r ↦ A r j)]
    rfl
  have hP_dvd : ∀ i j, B.det ∣ P i j := fun i j ↦ by
    by_cases h0 : P i j = 0
    · exact h0 ▸ dvd_zero _
    · have hvan : ∀ (f : Fin (k + 1) → Fin k) (g : Fin (k + 1) → n),
          (∀ r, f r ∈ (Finset.univ : Finset (Fin k))) →
          (∀ c, g c ∈ (Finset.univ : Finset n)) → (A.submatrix f g).det = 0 := fun f g _ _ ↦ by
        have hni : ¬ Function.Injective f := fun hinj ↦ by
          have := Fintype.card_le_of_injective f hinj; simp at this
        rw [Function.Injective] at hni; push Not at hni
        obtain ⟨a₁, a₂, h1, h2⟩ := hni
        exact det_zero_of_row_eq h2 (funext fun c ↦ by simp [h1])
      have heq := (isTotallyEquimodular_iff A).mp hA k Finset.univ Finset.univ hvan
        id id J (Function.update J i j)
        (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _)
        (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _) hBdet (hP_entry i j ▸ h0)
      rw [← hP_entry i j] at heq
      change B.det.natAbs = (P i j).natAbs at heq
      rcases Int.natAbs_eq_natAbs_iff.mp heq.symm with h | h
      · exact ⟨1, by linarith⟩
      · exact ⟨-1, by linarith⟩
  let U : Matrix (Fin k) n ℤ := of fun i j ↦ P i j / B.det
  have hBU_aux : B.det • U = P := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, U, of_apply]
    exact Int.mul_ediv_cancel' (hP_dvd i j)
  have hBU : B * U = A := by
    have h1 : B.det • (B * U) = B.det • A := by
      rw [← Matrix.mul_smul, hBU_aux,
        show B * P = (B * B.adjugate) * A from (Matrix.mul_assoc ..).symm,
        mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    exact mul_left_cancel₀ hBdet
      (by simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h1 i) j)
  have hUJ : U.submatrix id J = 1 := by
    have h1 : B.det • U.submatrix id J = B.det • (1 : Matrix (Fin k) (Fin k) ℤ) := by
      have h2 : P.submatrix id J = B.adjugate * B := by
        ext i j; simp [P, B, Matrix.mul_apply]
      have h3 : B.det • U.submatrix id J = (B.det • U).submatrix id J := by ext i j; simp
      rw [h3, hBU_aux, h2, adjugate_mul]
    ext i j
    exact mul_left_cancel₀ hBdet
      (by simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h1 i) j)
  exact ⟨J, U, hBdet, hBU, hUJ⟩

/-! ### Connected components, block splitting, and scaling to `{-1, 0, 1}` -/

/-- Two rows of `A` are adjacent if they share a column with both entries nonzero. -/
def RowAdj {r c : Type*} (A : Matrix r c ℤ) (i₁ i₂ : r) : Prop :=
  ∃ j : c, A i₁ j ≠ 0 ∧ A i₂ j ≠ 0

/-- Equivalence relation generated by `Matrix.RowAdj`. -/
def RowEqv {r c : Type*} (A : Matrix r c ℤ) : r → r → Prop :=
  Relation.EqvGen (RowAdj A)

/-- Every nonsingular square integer matrix (`k ≥ 1`) is either row-connected or splits via row
and column permutations into a nontrivial block-diagonal matrix `fromBlocks A₁ 0 0 A₂`. -/
theorem exists_block_decomp_or_connected {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℤ}
    (hdet : A.det ≠ 0) :
    (∀ i₁ i₂ : Fin k, RowEqv A i₁ i₂) ∨
      ∃ (k₁ k₂ : ℕ), 0 < k₁ ∧ 0 < k₂ ∧ k₁ + k₂ = k ∧
        ∃ (er ec : Fin k₁ ⊕ Fin k₂ ≃ Fin k)
          (A₁ : Matrix (Fin k₁) (Fin k₁) ℤ) (A₂ : Matrix (Fin k₂) (Fin k₂) ℤ),
          A.submatrix er ec = fromBlocks A₁ 0 0 A₂ ∧ A₁.det ≠ 0 ∧ A₂.det ≠ 0 := by
  classical
  let i0 : Fin k := ⟨0, hk⟩
  let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ RowEqv A i0 i)
  have hi0_S : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩
  by_cases hSall : S = Finset.univ
  · left; intro i₁ i₂
    have h1 : RowEqv A i0 i₁ := (Finset.mem_filter.mp (hSall.symm ▸ Finset.mem_univ i₁)).2
    have h2 : RowEqv A i0 i₂ := (Finset.mem_filter.mp (hSall.symm ▸ Finset.mem_univ i₂)).2
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h2
  · right
    let T : Finset (Fin k) := Finset.univ.filter (fun j ↦ ∃ i ∈ S, A i j ≠ 0)
    have hzero_STc : ∀ i ∈ S, ∀ j, j ∉ T → A i j = 0 := fun i hi j hj ↦ by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, hne⟩)
    have hzero_ScT : ∀ i, i ∉ S → ∀ j ∈ T, A i j = 0 := fun i hi j hj ↦ by
      by_contra hne
      rcases (Finset.mem_filter.mp hj).2 with ⟨i', hi', hne'⟩
      have h1 : RowEqv A i0 i' := (Finset.mem_filter.mp hi').2
      have h2 : RowEqv A i' i := Relation.EqvGen.rel _ _ ⟨j, hne', hne⟩
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Relation.EqvGen.trans _ _ _ h1 h2⟩)
    have hliQ : LinearIndependent ℚ (fun i : Fin k ↦ fun j : Fin k ↦ (A i j : ℚ)) := by
      have hdetQ : (A.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
        rw [det_map_intCast_rat']; exact Int.cast_ne_zero.mpr hdet
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hv : c ᵥ* (A.map (Int.cast : ℤ → ℚ)) = 0 := by
        ext j; simpa [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hc j
      have h0 : (A.map (Int.cast : ℤ → ℚ)).det • c = 0 := by
        calc (A.map (Int.cast : ℤ → ℚ)).det • c = c ᵥ* ((A.map (Int.cast : ℤ → ℚ)).det • 1) := by
                rw [vecMul_smul, vecMul_one]
          _ = (c ᵥ* (A.map (Int.cast : ℤ → ℚ))) ᵥ* (A.map (Int.cast : ℤ → ℚ)).adjugate := by
                rw [← mul_adjugate, vecMul_vecMul]
          _ = 0 := by rw [hv, zero_vecMul]
      intro i; exact (smul_eq_zero.mp (congrFun h0 i)).resolve_left hdetQ
    have hcard_le : ∀ (P Q : Finset (Fin k)),
        (∀ i ∈ P, ∀ j, j ∉ Q → A i j = 0) → P.card ≤ Q.card := fun P Q hPQ ↦ by
      let f : P → (Q → ℚ) := fun i j ↦ (A i.1 j.1 : ℚ)
      have hf_li : LinearIndependent ℚ f := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        let c' : Fin k → ℚ := fun i ↦ if hi : i ∈ P then c ⟨i, hi⟩ else 0
        have hc' : (∑ i : Fin k, c' i • (fun j : Fin k ↦ (A i j : ℚ))) = 0 := by
          ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          by_cases hj : j ∈ Q
          · have hq := congrFun hc ⟨j, hj⟩
            simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
            rw [← hq, ← Finset.sum_subset (Finset.subset_univ P)
              (fun i _ hi ↦ by simp [c', hi]), ← Finset.sum_attach P]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [c', i.2]
          · refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hi : i ∈ P
            · simp [hPQ i hi j hj]
            · simp [c', hi]
        intro i; have := Fintype.linearIndependent_iff.mp hliQ c' hc' i.1
        simpa [c', i.2] using this
      have hle := hf_li.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using hle
    have hST_le : S.card ≤ T.card := hcard_le S T hzero_STc
    have hScTc_le : (Finset.univ \ S).card ≤ (Finset.univ \ T).card :=
      hcard_le (Finset.univ \ S) (Finset.univ \ T) fun i hi j hj ↦
        hzero_ScT i (Finset.mem_sdiff.mp hi).2 j (by
          by_contra hnt; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnt⟩))
    have hS_lt : S.card < k := by
      have hne : S.card ≠ k := fun heq ↦ hSall (Finset.eq_univ_of_card S (by simpa using heq))
      have hle : S.card ≤ k := by simpa using S.card_le_univ
      omega
    have hcard_eq : S.card = T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hScTc_le
      have hT_le : T.card ≤ k := by simpa using T.card_le_univ
      omega
    let k₁ := S.card
    let k₂ := k - S.card
    have hk₁ : 0 < k₁ := Finset.card_pos.mpr ⟨i0, hi0_S⟩
    have hk₂ : 0 < k₂ := by omega
    have hk_sum : k₁ + k₂ = k := by omega
    have hmk : ∀ (P : Finset (Fin k)), P.card = k₁ →
        ∃ e : Fin k₁ ⊕ Fin k₂ ≃ Fin k, (∀ a, e (Sum.inl a) ∈ P) ∧ (∀ b, e (Sum.inr b) ∉ P) := by
      intro P hP
      have hPc : (Finset.univ \ P).card = k₂ := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hP]
      let e1 : Fin k₁ ≃ P := (P.equivFinOfCardEq hP).symm
      let e2 : Fin k₂ ≃ (Finset.univ \ P : Finset (Fin k)) :=
        ((Finset.univ \ P).equivFinOfCardEq hPc).symm
      let fn : Fin k₁ ⊕ Fin k₂ → Fin k := Sum.elim (fun a ↦ (e1 a).1) (fun b ↦ (e2 b).1)
      have hinj : Function.Injective fn := by
        rintro (a₁ | b₁) (a₂ | b₂) h <;> simp only [fn, Sum.elim_inl, Sum.elim_inr] at h
        · exact congrArg Sum.inl (e1.injective (Subtype.ext h))
        · exact ((Finset.mem_sdiff.mp (e2 b₂).2).2 (h ▸ (e1 a₁).2)).elim
        · exact ((Finset.mem_sdiff.mp (e2 b₁).2).2 (h.symm ▸ (e1 a₂).2)).elim
        · exact congrArg Sum.inr (e2.injective (Subtype.ext h))
      exact ⟨Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr
        ⟨hinj, by simp [hk_sum]⟩), fun a ↦ (e1 a).2, fun b ↦ (Finset.mem_sdiff.mp (e2 b).2).2⟩
    obtain ⟨er, her1, her2⟩ := hmk S rfl
    obtain ⟨ec, hec1, hec2⟩ := hmk T hcard_eq.symm
    let A₁ : Matrix (Fin k₁) (Fin k₁) ℤ :=
      A.submatrix (fun a ↦ er (Sum.inl a)) (fun a ↦ ec (Sum.inl a))
    let A₂ : Matrix (Fin k₂) (Fin k₂) ℤ :=
      A.submatrix (fun b ↦ er (Sum.inr b)) (fun b ↦ ec (Sum.inr b))
    have hblk : A.submatrix er ec = fromBlocks A₁ 0 0 A₂ := by
      ext (a | b) (c | d)
      · rfl
      · exact hzero_STc _ (her1 a) _ (hec2 d)
      · exact hzero_ScT _ (her2 b) _ (hec1 c)
      · rfl
    have hdet_blk : (fromBlocks A₁ 0 0 A₂).det ≠ 0 := by
      rw [← hblk]
      intro h0
      have hna := det_submatrix_natAbs_of_equiv A er ec
      rw [h0, Int.natAbs_zero] at hna
      exact hdet (Int.natAbs_eq_zero.mp hna.symm)
    rw [det_fromBlocks_zero₂₁] at hdet_blk
    exact ⟨k₁, k₂, hk₁, hk₂, hk_sum, er, ec, A₁, A₂, hblk, left_ne_zero_of_mul hdet_blk,
      right_ne_zero_of_mul hdet_blk⟩

/-- Every connected nonsingular totally equimodular matrix scales by a positive integer `d` to a
connected nonsingular totally equimodular `{-1, 0, 1}` matrix. -/
theorem exists_scale_pmZeroOne_of_connected {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℤ}
    (hA : A.IsTotallyEquimodular) (hdet : A.det ≠ 0) (hconn : ∀ i₁ i₂ : Fin k, RowEqv A i₁ i₂) :
    ∃ (d : ℕ) (A' : Matrix (Fin k) (Fin k) ℤ),
      0 < d ∧ A = (d : ℤ) • A' ∧ A'.IsTotallyEquimodular ∧ A'.det ≠ 0 ∧
      (∀ i₁ i₂ : Fin k, RowEqv A' i₁ i₂) ∧ (∀ i j, (A' i j).natAbs ≤ 1) := by
  classical
  have hrow_ne : ∀ i : Fin k, ∃ j : Fin k, A i j ≠ 0 := fun i ↦ by
    by_contra! hall
    exact hdet (det_eq_zero_of_row_eq_zero i hall)
  have hsame_row : ∀ i j₁ j₂ : Fin k, A i j₁ ≠ 0 → A i j₂ ≠ 0 →
      (A i j₁).natAbs = (A i j₂).natAbs := fun i j₁ j₂ h1 h2 ↦ by
    have hvan : ∀ (f : Fin 2 → Fin k) (g : Fin 2 → Fin k),
        (∀ a, f a ∈ ({i} : Finset (Fin k))) → (∀ b, g b ∈ (Finset.univ : Finset (Fin k))) →
        (A.submatrix f g).det = 0 := fun f g hf _ ↦
      det_zero_of_row_eq (by decide : (0 : Fin 2) ≠ 1) (funext fun b ↦ by
        simp [Finset.mem_singleton.mp (hf 0), Finset.mem_singleton.mp (hf 1)])
    have heq := (isTotallyEquimodular_iff A).mp hA 1 {i} Finset.univ hvan
      (fun _ ↦ i) (fun _ ↦ i) (fun _ ↦ j₁) (fun _ ↦ j₂)
      (fun _ ↦ Finset.mem_singleton_self i) (fun _ ↦ Finset.mem_univ _)
      (fun _ ↦ Finset.mem_singleton_self i) (fun _ ↦ Finset.mem_univ _)
      (by simpa [det_fin_one] using h1) (by simpa [det_fin_one] using h2)
    simpa [det_fin_one] using heq
  have hsame_col : ∀ i₁ i₂ j : Fin k, A i₁ j ≠ 0 → A i₂ j ≠ 0 →
      (A i₁ j).natAbs = (A i₂ j).natAbs := fun i₁ i₂ j h1 h2 ↦ by
    have hvan : ∀ (f : Fin 2 → Fin k) (g : Fin 2 → Fin k),
        (∀ a, f a ∈ (Finset.univ : Finset (Fin k))) → (∀ b, g b ∈ ({j} : Finset (Fin k))) →
        (A.submatrix f g).det = 0 := fun f g _ hg ↦
      det_zero_of_column_eq (by decide : (0 : Fin 2) ≠ 1) (fun a ↦ by
        simp [Finset.mem_singleton.mp (hg 0), Finset.mem_singleton.mp (hg 1)])
    have heq := (isTotallyEquimodular_iff A).mp hA 1 Finset.univ {j} hvan
      (fun _ ↦ i₁) (fun _ ↦ i₂) (fun _ ↦ j) (fun _ ↦ j)
      (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_singleton_self j)
      (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_singleton_self j)
      (by simpa [det_fin_one] using h1) (by simpa [det_fin_one] using h2)
    simpa [det_fin_one] using heq
  have hsame_eqv : ∀ i₁ i₂ : Fin k, RowEqv A i₁ i₂ →
      ∀ j₁ j₂, A i₁ j₁ ≠ 0 → A i₂ j₂ ≠ 0 → (A i₁ j₁).natAbs = (A i₂ j₂).natAbs := by
    intro i₁ i₂ heqv
    induction heqv with
    | rel a b hab =>
      rcases hab with ⟨j, haj, hbj⟩
      intro j₁ j₂ h1 h2
      exact (hsame_row a j₁ j h1 haj).trans
        ((hsame_col a b j haj hbj).trans (hsame_row b j j₂ hbj h2))
    | refl a => intro j₁ j₂ h1 h2; exact hsame_row a j₁ j₂ h1 h2
    | symm a b _ ih => intro j₁ j₂ h1 h2; exact (ih j₂ j₁ h2 h1).symm
    | trans a b c _ _ ih1 ih2 =>
      intro j₁ j₂ h1 h2
      obtain ⟨jb, hjb⟩ := hrow_ne b
      exact (ih1 j₁ jb h1 hjb).trans (ih2 jb j₂ hjb h2)
  let i0 : Fin k := ⟨0, hk⟩
  obtain ⟨j0, hj0⟩ := hrow_ne i0
  let d : ℕ := (A i0 j0).natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hj0
  have hd_eq : ∀ i j, A i j ≠ 0 → (A i j).natAbs = d := fun i j hij ↦
    (hsame_eqv i0 i (hconn i0 i) j0 j hj0 hij).symm
  have hd_dvd : ∀ i j, (d : ℤ) ∣ A i j := fun i j ↦ by
    by_cases h0 : A i j = 0
    · exact h0 ▸ dvd_zero _
    · have hna := hd_eq i j h0
      rcases Int.natAbs_eq_iff.mp hna with h | h
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
  let A' : Matrix (Fin k) (Fin k) ℤ := of fun i j ↦ A i j / (d : ℤ)
  have hscale : A = (d : ℤ) • A' := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, A', of_apply]
    exact (Int.mul_ediv_cancel' (hd_dvd i j)).symm
  have hA'_01 : ∀ i j, (A' i j).natAbs ≤ 1 := fun i j ↦ by
    by_cases h0 : A i j = 0
    · simp [A', h0]
    · have hna := hd_eq i j h0
      have hmul : d * (A' i j).natAbs = d := by
        have h1 : A i j = (d : ℤ) * A' i j := by simpa using congrFun (congrFun hscale i) j
        have h2 : (A i j).natAbs = d * (A' i j).natAbs := by
          rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
        omega
      have h1 : (A' i j).natAbs = 1 := Nat.mul_left_cancel hd_pos (by simpa using hmul)
      omega
  have hsub_det : ∀ (r : ℕ) (f g : Fin r → Fin k),
      (A.submatrix f g).det = (d : ℤ) ^ r * (A'.submatrix f g).det := fun r f g ↦ by
    have hsm : A.submatrix f g = (d : ℤ) • A'.submatrix f g := by
      ext a b; simp only [submatrix_apply, hscale, Matrix.smul_apply]
    rw [hsm, det_smul, Fintype.card_fin]
  have hA'_det : A'.det ≠ 0 := fun h0 ↦ by
    have h := hsub_det k id id
    rw [submatrix_id_id, submatrix_id_id, h0, mul_zero] at h
    exact hdet h
  have hA'_te : A'.IsTotallyEquimodular := by
    rw [isTotallyEquimodular_iff]
    intro r S T hvan f₁ f₂ g₁ g₂ hf₁ hg₁ hf₂ hg₂ h1 h2
    have hvanA : ∀ (f g : Fin (r + 1) → Fin k), (∀ a, f a ∈ S) → (∀ b, g b ∈ T) →
        (A.submatrix f g).det = 0 := fun f g hf hg ↦ by
      rw [hsub_det (r + 1) f g, hvan f g hf hg, mul_zero]
    have h1A : (A.submatrix f₁ g₁).det ≠ 0 := by
      rw [hsub_det r f₁ g₁]; exact mul_ne_zero (pow_ne_zero r (Nat.cast_ne_zero.mpr hd_pos.ne')) h1
    have h2A : (A.submatrix f₂ g₂).det ≠ 0 := by
      rw [hsub_det r f₂ g₂]; exact mul_ne_zero (pow_ne_zero r (Nat.cast_ne_zero.mpr hd_pos.ne')) h2
    have heq := (isTotallyEquimodular_iff A).mp hA r S T hvanA f₁ f₂ g₁ g₂ hf₁ hg₁ hf₂ hg₂ h1A h2A
    rw [hsub_det r f₁ g₁, hsub_det r f₂ g₂, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_natCast] at heq
    exact Nat.mul_left_cancel (pow_pos hd_pos r) heq
  have hA'_conn : ∀ i₁ i₂ : Fin k, RowEqv A' i₁ i₂ := by
    have hadj : ∀ a b, RowAdj A a b → RowAdj A' a b := fun a b ⟨j, h1, h2⟩ ↦ ⟨j,
      fun h0 ↦ h1 (by simpa [h0] using congrFun (congrFun hscale a) j),
      fun h0 ↦ h2 (by simpa [h0] using congrFun (congrFun hscale b) j)⟩
    intro i₁ i₂
    induction hconn i₁ i₂ with
    | rel a b hab => exact Relation.EqvGen.rel _ _ (hadj a b hab)
    | refl a => exact Relation.EqvGen.refl a
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  exact ⟨d, A', hd_pos, hscale, hA'_te, hA'_det, hA'_conn, hA'_01⟩

/-! ### Jacobi complementary minors and Camion's theorem for `{-1, 0, 1}` matrices -/

/-- Jacobi complementary-minor identity for `H * W = s • 1`. -/
theorem det_complementary_minor_fin_of_mul_eq_smul {n k : ℕ} {H W : Matrix (Fin n) (Fin n) ℤ}
    {s : ℤ} (hHW : H * W = s • (1 : Matrix (Fin n) (Fin n) ℤ))
    {f g : Fin k → Fin n} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (f' g' : Fin (n - k) → Fin n),
      H.det.natAbs * (W.submatrix g' f').det.natAbs =
        (H.submatrix f g).det.natAbs * s.natAbs ^ (n - k) := by
  have hle : k ≤ n := by simpa using Fintype.card_le_of_injective f hf
  have hcompl : ∀ (p : Fin k → Fin n), Function.Injective p →
      ∃ (q : Fin (n - k) → Fin n) (e : Fin k ⊕ Fin (n - k) ≃ Fin n),
        (∀ i, e (Sum.inl i) = p i) ∧ (∀ j, e (Sum.inr j) = q j) := fun p hp ↦ by
    let S := Finset.univ.image p
    have hS : (Finset.univ \ S).card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hp, Finset.card_fin]
    let eq := ((Finset.univ \ S).equivFinOfCardEq hS).symm
    have hinj : Function.Injective (Sum.elim p fun j ↦ (eq j).1) := by
      rintro (i₁ | i₁) (i₂ | i₂) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (hp h)
      · exact ((Finset.mem_sdiff.mp (eq i₂).2).2
          (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ i₁))).elim
      · exact ((Finset.mem_sdiff.mp (eq i₁).2).2
          (h.symm ▸ Finset.mem_image_of_mem p (Finset.mem_univ i₂))).elim
      · exact congrArg Sum.inr (eq.injective (Subtype.ext h))
    exact ⟨fun j ↦ (eq j).1, Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩), fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨f', eF, hF1, hF2⟩ := hcompl f hf; obtain ⟨g', eG, hG1, hG2⟩ := hcompl g hg
  let H' := H.submatrix eF eG; let W' := W.submatrix eG eF
  have hHW' : H' * W' = s • (1 : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℤ) := by
    ext x y; rw [Matrix.mul_apply, Fintype.sum_equiv eG (fun z ↦ H' x z * W' z y)
      (fun u ↦ H (eF x) u * W u (eF y)) (fun _ ↦ rfl)]
    simpa [Matrix.mul_apply, Matrix.one_apply, eF.injective.eq_iff] using
      congrFun (congrFun hHW (eF x)) (eF y)
  have habs := congrArg (Int.natAbs ∘ Matrix.det) (show H' *
      fromBlocks (1 : Matrix (Fin k) (Fin k) ℤ) (W.submatrix g f') 0 (W.submatrix g' f') =
      fromBlocks (H.submatrix f g) 0 (H.submatrix f' g)
        (s • (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℤ)) by
    ext (i | i) (j | j)
    · simp [H', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hF1, hG1]
    · simpa [H', W', Matrix.mul_apply, Fintype.sum_sum_type, hF1, hF2, hG1, hG2] using
        congrFun (congrFun hHW' (Sum.inl i)) (Sum.inr j)
    · simp [H', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hF2, hG1]
    · have h22 := congrFun (congrFun hHW' (Sum.inr i)) (Sum.inr j)
      simp only [H', W', Matrix.mul_apply, Fintype.sum_sum_type, submatrix_apply, hF2, hG1, hG2,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Sum.inr.injEq, mul_ite, mul_one,
        mul_zero] at h22
      simpa only [H', Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₂,
        fromBlocks_apply₂₂, submatrix_apply, hF2, hG1, hG2, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, mul_ite, mul_one, mul_zero] using h22)
  simp only [Function.comp_apply, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul,
    det_fromBlocks_zero₁₂, det_smul, mul_one, Fintype.card_fin, Int.natAbs_mul,
    Int.natAbs_pow, H', det_submatrix_natAbs_of_equiv H eF eG] at habs
  exact ⟨f', g', habs⟩

/-- Camion's determinant-2 and parity theorem for minimally non-TU `{-1, 0, 1}` matrices. -/
theorem camion_pmZeroOne {r : ℕ} {M : Matrix (Fin r) (Fin r) ℤ}
    (h01 : ∀ i j, (M i j).natAbs ≤ 1) (hge2 : 2 ≤ M.det.natAbs)
    (hprop : ∀ k < r, ∀ f g : Fin k → Fin r, (M.submatrix f g).det.natAbs ≤ 1) :
    M.det.natAbs = 2 ∧ (∀ i j, (M.adjugate i j).natAbs = 1) ∧
      (∀ i, 2 ∣ ∑ j, M i j) ∧ (∀ j, 2 ∣ ∑ i, M i j) := by
  rcases r with _ | _ | m'
  · simp at hge2
  · rw [det_fin_one] at hge2; have := h01 0 0; omega
  have hpos : 0 < M.det.natAbs := by omega
  have hd_ne : M.det ≠ 0 := Int.natAbs_ne_zero.mp hpos.ne'
  have hA_le : ∀ i j : Fin (m' + 2), (M.adjugate i j).natAbs ≤ 1 := fun i j ↦ by
    rw [adjugate_fin_succ_eq_det_submatrix, Int.natAbs_mul, Int.natAbs_pow]
    simpa using hprop (m' + 1) (Nat.lt_succ_self _) j.succAbove i.succAbove
  have hAdet : M.adjugate.det.natAbs = M.det.natAbs ^ (m' + 1) := by
    have h1 := congrArg Matrix.det (adjugate_mul M)
    rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, pow_succ] at h1
    rw [mul_right_cancel₀ hd_ne h1, Int.natAbs_pow]
  have hdvd2 : ∀ r₁ r₂ c₁ c₂ : Fin (m' + 2), r₁ ≠ r₂ → c₁ ≠ c₂ →
      M.det.natAbs ∣ (M.adjugate r₁ c₁ * M.adjugate r₂ c₂ -
        M.adjugate r₁ c₂ * M.adjugate r₂ c₁).natAbs := fun r₁ r₂ c₁ c₂ hr hc ↦ by
    have hinj : ∀ {a b : Fin (m' + 2)}, a ≠ b → Function.Injective ![a, b] := fun hab x y h ↦ by
      fin_cases x <;> fin_cases y <;> simp [hab, hab.symm] at h ⊢
    obtain ⟨f', g', hjac⟩ := det_complementary_minor_fin_of_mul_eq_smul
      (adjugate_mul M) (hinj hr) (hinj hc)
    rw [hAdet, show M.det.natAbs ^ (m' + 1) = M.det.natAbs * M.det.natAbs ^ (m' + 1 + 1 - 2) by
      rw [← pow_succ']; congr 1, mul_assoc] at hjac
    have hdet2 : (M.adjugate.submatrix ![r₁, r₂] ![c₁, c₂]).det =
        M.adjugate r₁ c₁ * M.adjugate r₂ c₂ - M.adjugate r₁ c₂ * M.adjugate r₂ c₁ := by
      rw [det_fin_two]; rfl
    rw [← hdet2]
    exact ⟨(M.submatrix g' f').det.natAbs, (Nat.mul_right_cancel (pow_pos hpos (m' + 1 + 1 - 2))
      (by linarith)).symm⟩
  have hdet2 : M.det.natAbs = 2 := by
    by_contra hne2
    have hge3 : 3 ≤ M.det.natAbs := by omega
    have hminor2 : ∀ r₁ r₂ c₁ c₂ : Fin (m' + 2),
        M.adjugate r₁ c₁ * M.adjugate r₂ c₂ - M.adjugate r₁ c₂ * M.adjugate r₂ c₁ = 0 := by
      intro r₁ r₂ c₁ c₂
      by_cases hr : r₁ = r₂; · subst hr; ring
      by_cases hc : c₁ = c₂; · subst hc; ring
      have hdvd := hdvd2 r₁ r₂ c₁ c₂ hr hc
      have hle2 : (M.adjugate r₁ c₁ * M.adjugate r₂ c₂ -
          M.adjugate r₁ c₂ * M.adjugate r₂ c₁).natAbs ≤ 2 := by
        have hm : ∀ a b c d, (M.adjugate a b * M.adjugate c d).natAbs ≤ 1 := fun a b c d ↦ by
          rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul (hA_le a b) (hA_le c d)
        have := hm r₁ c₁ r₂ c₂; have := hm r₁ c₂ r₂ c₁; omega
      rcases hdvd with ⟨_ | q, hq⟩
      · exact Int.natAbs_eq_zero.mp (by simpa using hq)
      · nlinarith
    let r₀ : Fin (m' + 2) := ⟨0, by omega⟩; let r₁ : Fin (m' + 2) := ⟨1, by omega⟩
    have hr01 : r₀ ≠ r₁ := by simp [r₀, r₁]
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin (m' + 2), M.adjugate r₀ c₀ ≠ 0 := by
      by_contra! hall; have h00 := congrFun (congrFun (adjugate_mul M) r₀) r₀
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h00
      exact hd_ne (h00.symm.trans (Finset.sum_eq_zero fun k _ ↦ by rw [hall k, zero_mul]))
    have h11 := congrFun (congrFun (adjugate_mul M) r₁) r₁
    have h01' := congrFun (congrFun (adjugate_mul M) r₀) r₁
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one,
      ↓reduceIte, hr01, mul_zero] at h11 h01'
    refine mul_ne_zero hc₀ hd_ne ?_
    calc M.adjugate r₀ c₀ * M.det = ∑ j, (M.adjugate r₀ c₀ * M.adjugate r₁ j) * M j r₁ := by
            rw [← h11, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = M.adjugate r₁ c₀ * ∑ j, M.adjugate r₀ j * M j r₁ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
              linear_combination hminor2 r₀ r₁ c₀ j * M j r₁
      _ = 0 := by rw [h01', mul_zero]
  have hadj_one : ∀ i j : Fin (m' + 2), (M.adjugate i j).natAbs = 1 := fun r₁ c₁ ↦ by
    have hne : M.adjugate r₁ c₁ ≠ 0 := fun h0 ↦ by
      obtain ⟨c₂, hc₂⟩ : ∃ c₂ : Fin (m' + 2), M.adjugate r₁ c₂ ≠ 0 := by
        by_contra! hall; have hr := congrFun (congrFun (adjugate_mul M) r₁) r₁
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one] at hr
        exact hd_ne (hr.symm.trans (Finset.sum_eq_zero fun k _ ↦ by rw [hall k, zero_mul]))
      obtain ⟨r₂, hr₂⟩ : ∃ r₂ : Fin (m' + 2), M.adjugate r₂ c₁ ≠ 0 := by
        by_contra! hall; have hc := congrFun (congrFun (mul_adjugate M) c₁) c₁
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one] at hc
        exact hd_ne (hc.symm.trans (Finset.sum_eq_zero fun k _ ↦ by rw [hall k, mul_zero]))
      have hrc : r₁ ≠ r₂ := fun h ↦ hr₂ (h ▸ h0)
      have hcc : c₁ ≠ c₂ := fun h ↦ hc₂ (h ▸ h0)
      have hd := hdvd2 r₁ r₂ c₁ c₂ hrc hcc
      rw [hdet2, h0, zero_mul, zero_sub, Int.natAbs_neg, Int.natAbs_mul] at hd
      have ha1 : (M.adjugate r₁ c₂).natAbs = 1 := by
        have := hA_le r₁ c₂; have := Int.natAbs_pos.mpr hc₂; omega
      have ha2 : (M.adjugate r₂ c₁).natAbs = 1 := by
        have := hA_le r₂ c₁; have := Int.natAbs_pos.mpr hr₂; omega
      rw [ha1, ha2, mul_one] at hd; omega
    have := hA_le r₁ c₁; have := Int.natAbs_pos.mpr hne; omega
  have hdet_even : (2 : ℤ) ∣ M.det := by
    rcases Int.natAbs_eq_iff.mp hdet2 with h | h <;> omega
  have hrow_even : ∀ i, 2 ∣ ∑ j, M i j := fun i ↦ by
    have hii := congrFun (congrFun (mul_adjugate M) i) i
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hii
    have hdiff : (∑ j, M i j * M.adjugate j i) - ∑ j, M i j =
        ∑ j, M i j * (M.adjugate j i - 1) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hd_diff : (2 : ℤ) ∣ (∑ j, M i j * M.adjugate j i) - ∑ j, M i j := by
      rw [hdiff]; refine Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right ?_ _
      rcases Int.natAbs_eq_iff.mp (hadj_one j i) with h | h <;> omega
    have := dvd_sub (hii ▸ hdet_even) hd_diff
    simpa using this
  have hcol_even : ∀ j, 2 ∣ ∑ i, M i j := fun j ↦ by
    have hjj := congrFun (congrFun (adjugate_mul M) j) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hjj
    have hdiff : (∑ i, M.adjugate j i * M i j) - ∑ i, M i j =
        ∑ i, (M.adjugate j i - 1) * M i j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hd_diff : (2 : ℤ) ∣ (∑ i, M.adjugate j i * M i j) - ∑ i, M i j := by
      rw [hdiff]; refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left ?_ _
      rcases Int.natAbs_eq_iff.mp (hadj_one j i) with h | h <;> omega
    have := dvd_sub (hjj ▸ hdet_even) hd_diff
    simpa using this
  exact ⟨hdet2, hadj_one, hrow_even, hcol_even⟩

/-! ### Minimally non-TU isolation theorem -/

private lemma minimally_nonTU_no_extension {k r : ℕ} (hr3 : 3 ≤ r)
    {A : Matrix (Fin k) (Fin k) ℤ} (hA : A.IsTotallyEquimodular) (hdet : A.det ≠ 0)
    (h01 : ∀ i j, (A i j).natAbs ≤ 1)
    (hmin : ∀ t < r, ∀ f g : Fin t → Fin k, (A.submatrix f g).det.natAbs ≤ 1)
    {f g : Fin r → Fin k} (hM_ge2 : 2 ≤ (A.submatrix f g).det.natAbs)
    {a_wit : Fin r} {j : Fin k} (hj : j ∉ Finset.univ.image g) (hAj : A (f a_wit) j ≠ 0) :
    False := by
  classical
  set M : Matrix (Fin r) (Fin r) ℤ := A.submatrix f g
  have hM_prop : ∀ t < r, ∀ f' g' : Fin t → Fin r, (M.submatrix f' g').det.natAbs ≤ 1 :=
    fun t ht f' g' ↦ hmin t ht (f ∘ f') (g ∘ g')
  obtain ⟨hM_det2, hM_adj, _, _⟩ :=
    camion_pmZeroOne (M := M) (fun a b ↦ h01 (f a) (g b)) hM_ge2 hM_prop
  have hM_ne : M.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    by_contra hne; exact hM_ne (det_zero_of_row_eq hne (funext fun c ↦ by simp [M, hab]))
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    by_contra hne; exact hM_ne (det_zero_of_column_eq hne (fun c ↦ by simp [M, hab]))
  let S : Finset (Fin k) := Finset.univ.image f
  let T : Finset (Fin k) := Finset.univ.image g
  let v : Fin r → ℤ := fun a ↦ A (f a) j
  have hv_ne : v ≠ 0 := fun h0 ↦ hAj (congrFun h0 a_wit)
  have hS_van : ∀ (T' : Finset (Fin k)) (p : Fin (r + 1) → Fin k) (q : Fin (r + 1) → Fin k),
      (∀ a, p a ∈ S) → (∀ b, q b ∈ T') → (A.submatrix p q).det = 0 := fun T' p q hp _ ↦ by
    have hni : ¬ Function.Injective p := fun hinj ↦ by
      have hcard : (Finset.univ.image p).card ≤ S.card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun a _ ↦ hp a)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    exact det_submatrix_eq_zero_of_not_inj_left A hni
  have hcol_det : ∀ t : Fin r, ((M.adjugate *ᵥ v) t).natAbs = 0 ∨
      ((M.adjugate *ᵥ v) t).natAbs = 2 := fun t ↦ by
    rw [← det_updateCol_eq_adjugate_mulVec M hM_ne t v]
    have hsub : M.updateCol t v = A.submatrix f (Function.update g t j) := by
      ext a b; by_cases hbt : b = t <;> simp [M, v, hbt]
    rw [hsub]
    by_cases h0 : (A.submatrix f (Function.update g t j)).det = 0
    · left; simp [h0]
    · right
      have heq := (isTotallyEquimodular_iff A).mp hA r S (insert j T) (hS_van (insert j T))
        f f g (Function.update g t j)
        (fun a ↦ Finset.mem_image_of_mem f (Finset.mem_univ a))
        (fun b ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ b)))
        (fun a ↦ Finset.mem_image_of_mem f (Finset.mem_univ a))
        (fun b ↦ by
          by_cases hbt : b = t
          · subst hbt; simp
          · simp only [Function.update_of_ne hbt]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ b)))
        hM_ne h0
      rw [← heq]; exact hM_det2
  have hdvd_u : ∀ t : Fin r, M.det ∣ (M.adjugate *ᵥ v) t := fun t ↦ by
    rcases hcol_det t with h0 | h2
    · rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _
    · rcases Int.natAbs_eq_natAbs_iff.mp (h2.trans hM_det2.symm) with h | h
      · exact ⟨1, by linarith⟩
      · exact ⟨-1, by linarith⟩
  let u : Fin r → ℤ := fun t ↦ (M.adjugate *ᵥ v) t / M.det
  have hu_mul : M *ᵥ u = v := by
    have h1 : M.det • (M *ᵥ u) = M.det • v := by
      have hdu : M.det • u = M.adjugate *ᵥ v := by
        ext t; simp only [Pi.smul_apply, smul_eq_mul, u]
        exact Int.mul_ediv_cancel' (hdvd_u t)
      rw [← mulVec_smul, hdu, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    ext a; exact mul_left_cancel₀ hM_ne (by simpa using congrFun h1 a)
  have hu_01 : ∀ t : Fin r, (u t).natAbs ≤ 1 := fun t ↦ by
    have h1 : M.det * u t = (M.adjugate *ᵥ v) t := Int.mul_ediv_cancel' (hdvd_u t)
    have hna : 2 * (u t).natAbs = ((M.adjugate *ᵥ v) t).natAbs := by
      rw [← h1, Int.natAbs_mul, hM_det2]
    rcases hcol_det t with h | h <;> omega
  have hu_ne : ∃ t₀ : Fin r, u t₀ ≠ 0 := by
    by_contra! h0; exact hv_ne (by rw [← hu_mul, show u = 0 from funext h0, mulVec_zero])
  have hu_uniq : ∀ t₁ t₂ : Fin r, u t₁ ≠ 0 → u t₂ ≠ 0 → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂
    by_contra hne
    have hB_indep : ∃ a₁ a₂ : Fin r,
        M.adjugate t₁ a₁ * M.adjugate t₂ a₂ ≠ M.adjugate t₁ a₂ * M.adjugate t₂ a₁ := by
      by_contra! hall
      let a0 : Fin r := ⟨0, by omega⟩
      let c : ℤ := M.adjugate t₂ a0 * M.adjugate t₁ a0
      have hsq : M.adjugate t₁ a0 * M.adjugate t₁ a0 = 1 := by
        rcases Int.natAbs_eq_iff.mp (hM_adj t₁ a0) with h | h <;> simp [h]
      have hrow_eq : M.adjugate t₂ = c • M.adjugate t₁ := by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, c]
        have h := hall a0 a
        linear_combination M.adjugate t₁ a0 * h - M.adjugate t₂ a * hsq
      have hdet0 : M.adjugate.det = 0 := by
        have h1 : (M.adjugate.updateRow t₂ (c • M.adjugate t₁)).det = 0 := by
          rw [det_updateRow_smul]
          have hdup : (M.adjugate.updateRow t₂ (M.adjugate t₁)).det = 0 :=
            det_zero_of_row_eq hne (by ext a; simp [hne])
          rw [hdup, mul_zero]
        rwa [show M.adjugate.updateRow t₂ (c • M.adjugate t₁) = M.adjugate by
          ext a b; by_cases ha : a = t₂
          · subst ha; simp [hrow_eq]
          · simp [ha]] at h1
      have h2 := congrArg Matrix.det (adjugate_mul M)
      rw [det_mul, hdet0, zero_mul, det_smul, det_one, mul_one, Fintype.card_fin] at h2
      exact pow_ne_zero r hM_ne h2.symm
    obtain ⟨a₁, a₂, hdiff⟩ := hB_indep
    have hu1 : u t₁ = 1 ∨ u t₁ = -1 := by
      have h1 := hu_01 t₁; omega
    have hu2 : u t₂ = 1 ∨ u t₂ = -1 := by
      have h1 := hu_01 t₂; omega
    obtain ⟨a, ha2⟩ : ∃ a : Fin r,
        (u t₂ * M.adjugate t₁ a - u t₁ * M.adjugate t₂ a).natAbs = 2 := by
      have hpm_mul : ∀ {x y : ℤ}, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
          x * y = 1 ∨ x * y = -1 := fun hx hy ↦ by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      have hp1 : u t₂ * M.adjugate t₁ a₁ = 1 ∨ u t₂ * M.adjugate t₁ a₁ = -1 :=
        hpm_mul hu2 (by have := hM_adj t₁ a₁; omega)
      have hq1 : u t₁ * M.adjugate t₂ a₁ = 1 ∨ u t₁ * M.adjugate t₂ a₁ = -1 :=
        hpm_mul hu1 (by have := hM_adj t₂ a₁; omega)
      have hp2 : u t₂ * M.adjugate t₁ a₂ = 1 ∨ u t₂ * M.adjugate t₁ a₂ = -1 :=
        hpm_mul hu2 (by have := hM_adj t₁ a₂; omega)
      have hq2 : u t₁ * M.adjugate t₂ a₂ = 1 ∨ u t₁ * M.adjugate t₂ a₂ = -1 :=
        hpm_mul hu1 (by have := hM_adj t₂ a₂; omega)
      by_cases hc : (u t₂ * M.adjugate t₁ a₁ - u t₁ * M.adjugate t₂ a₁).natAbs = 2
      · exact ⟨a₁, hc⟩
      · refine ⟨a₂, ?_⟩
        have heq1 : u t₂ * M.adjugate t₁ a₁ = u t₁ * M.adjugate t₂ a₁ := by
          rcases hp1 with h1 | h1 <;> rcases hq1 with h2 | h2 <;> omega
        have hne2 : u t₂ * M.adjugate t₁ a₂ ≠ u t₁ * M.adjugate t₂ a₂ := fun heq2 ↦ by
          apply hdiff
          have hmul : (u t₁ * u t₂) * (M.adjugate t₁ a₁ * M.adjugate t₂ a₂ -
              M.adjugate t₁ a₂ * M.adjugate t₂ a₁) = 0 := by
            linear_combination M.adjugate t₂ a₂ * u t₁ * heq1 -
              M.adjugate t₂ a₁ * u t₁ * heq2
          have hu12 : u t₁ * u t₂ ≠ 0 := mul_ne_zero ht₁ ht₂
          have hz := (mul_eq_zero.mp hmul).resolve_left hu12
          linarith
        rcases hp2 with h1 | h1 <;> rcases hq2 with h2 | h2 <;> omega
    let P : Matrix (Fin r) (Fin r) ℤ := (M.updateCol t₁ (Pi.single a 1)).updateCol t₂ v
    have hP_val : P.det = u t₂ * M.adjugate t₁ a - u t₁ * M.adjugate t₂ a := by
      have hv_sum : v = ∑ t : Fin r, u t • fun x ↦ M x t := by
        ext x; rw [← hu_mul]; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      have hP1 : P.det = ∑ t : Fin r,
          u t * ((M.updateCol t₁ (Pi.single a 1)).updateCol t₂ (fun x ↦ M x t)).det := by
        let B := M.updateCol t₁ (Pi.single a 1)
        have hlin : ∀ s : Finset (Fin r),
            (B.updateCol t₂ (∑ t ∈ s, u t • fun x ↦ M x t)).det =
              ∑ t ∈ s, u t * (B.updateCol t₂ (fun x ↦ M x t)).det := by
          intro s
          induction s using Finset.induction with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            exact det_eq_zero_of_column_eq_zero t₂ fun x ↦ by simp
          | @insert t s hts ih =>
            rw [Finset.sum_insert hts, Finset.sum_insert hts, det_updateCol_add,
              det_updateCol_smul, ih]
        simpa only [P, B, hv_sum] using hlin Finset.univ
      rw [hP1]
      have hterm0 : ∀ t : Fin r, t ≠ t₁ → t ≠ t₂ →
          ((M.updateCol t₁ (Pi.single a 1)).updateCol t₂ (fun x ↦ M x t)).det = 0 :=
        fun t ht1 ht2 ↦ det_zero_of_column_eq ht2.symm (fun x ↦ by
          simp [Matrix.updateCol_ne ht2, Matrix.updateCol_ne ht1])
      have hne_sym : t₁ ≠ t₂ := hne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₂),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_sym, Finset.mem_univ t₁⟩),
        Finset.sum_eq_zero (fun t ht ↦ by
          have h1 : t ≠ t₁ := (Finset.mem_erase.mp ht).1
          have h2 : t ≠ t₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          rw [hterm0 t h1 h2, mul_zero]),
        add_zero]
      have hterm_t2 : ((M.updateCol t₁ (Pi.single a 1)).updateCol t₂ (fun x ↦ M x t₂)).det =
          M.adjugate t₁ a := by
        rw [show (M.updateCol t₁ (Pi.single a 1)).updateCol t₂ (fun x ↦ M x t₂) =
            M.updateCol t₁ (Pi.single a 1) by
          ext x y; by_cases h2 : y = t₂
          · subst h2; simp [hne_sym.symm]
          · simp [h2]]
        rw [det_updateCol_eq_adjugate_mulVec M hM_ne t₁ (Pi.single a 1)]
        simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Pi.single_apply,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hterm_t1 : ((M.updateCol t₁ (Pi.single a 1)).updateCol t₂ (fun x ↦ M x t₁)).det =
          -M.adjugate t₂ a := by
        let Q := (M.updateCol t₁ (Pi.single a 1)).updateCol t₂ (fun x ↦ M x t₁)
        have hswap : Q.submatrix id (Equiv.swap t₁ t₂) = M.updateCol t₂ (Pi.single a 1) := by
          ext x y
          by_cases h1 : y = t₁
          · subst h1; simp [Q, hne_sym]
          · by_cases h2 : y = t₂
            · subst h2; simp [Q, Matrix.updateCol_ne hne_sym]
            · simp [Q, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
        have hdet_swap : (Q.submatrix id (Equiv.swap t₁ t₂)).det = -Q.det := by
          rw [← det_transpose, transpose_submatrix, det_permute, Equiv.Perm.sign_swap hne_sym,
            det_transpose]; simp
        have hval := det_updateCol_eq_adjugate_mulVec M hM_ne t₂ (Pi.single a 1)
        simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Pi.single_apply,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
        linarith [hswap ▸ hdet_swap]
      rw [hterm_t2, hterm_t1]; ring
    -- Expand P along column t₁ = Pi.single a 1 to get an (r - 1) × (r - 1) minor of A of natAbs 2
    rcases r with _ | r'
    · omega
    have hP_minor : P.det.natAbs =
        (A.submatrix (f ∘ a.succAbove) ((Function.update g t₂ j) ∘ t₁.succAbove)).det.natAbs := by
      have hP_col : P.det = (-1 : ℤ) ^ ((a : ℕ) + (t₁ : ℕ)) *
          (P.submatrix a.succAbove t₁.succAbove).det := by
        rw [← det_transpose, det_succ_row (Pᵀ) t₁]
        rw [Finset.sum_eq_single a]
        · have hpa : Pᵀ t₁ a = 1 := by simp [P, hne]
          rw [hpa, mul_one, ← det_transpose, transpose_submatrix, transpose_transpose]
          congr 1; ring
        · intro x _ hxa
          have hpx : Pᵀ t₁ x = 0 := by simp [P, hne, hxa]
          rw [hpx, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hP_col, Int.natAbs_mul, Int.natAbs_pow]
      simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
      congr 2
      ext x y
      have hne1 : t₁.succAbove y ≠ t₁ := Fin.succAbove_ne t₁ y
      by_cases h2 : t₁.succAbove y = t₂
      · simp [P, M, v, h2]
      · simp [P, M, hne1, h2]
    have hle1 := hmin r' (Nat.lt_succ_self r') (f ∘ a.succAbove)
      ((Function.update g t₂ j) ∘ t₁.succAbove)
    rw [← hP_minor, hP_val, ha2] at hle1; omega
  obtain ⟨t₀, ht₀⟩ := hu_ne
  obtain ⟨s, hs_pm, hus⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ u t₀ = s := by
    have h1 := hu_01 t₀
    rcases (by omega : u t₀ = 1 ∨ u t₀ = -1) with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  have hv_col : ∀ a : Fin r, A (f a) j = s * A (f a) (g t₀) := fun a ↦ by
    have h1 := congrFun hu_mul a
    simp only [mulVec, dotProduct] at h1
    rw [Finset.sum_eq_single t₀ (fun t _ htt0 ↦ by
      have : u t = 0 := by by_contra hne; exact htt0 (hu_uniq t t₀ hne ht₀)
      rw [this, mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim)] at h1
    rw [hus] at h1; simpa [M, v, mul_comm] using h1.symm
  have hj_ne : j ≠ g t₀ := fun h ↦ hj (h ▸ Finset.mem_image_of_mem g (Finset.mem_univ t₀))
  obtain ⟨i₀, hi₀_diff⟩ : ∃ i₀ : Fin k, A i₀ j ≠ s * A i₀ (g t₀) := by
    by_contra! hall
    have hcol_eq : (A.updateCol j (s • fun i ↦ A i (g t₀))) = A := by
      ext i c; by_cases hcj : c = j
      · subst hcj; simp [hall i]
      · simp [hcj]
    have hdet0 : A.det = 0 := by
      rw [← hcol_eq, det_updateCol_smul]
      rw [det_zero_of_column_eq hj_ne (fun i ↦ by simp [Matrix.updateCol_ne hj_ne.symm]), mul_zero]
    exact hdet hdet0
  let a₀ : Fin r := ⟨0, by omega⟩
  let f' : Fin r → Fin k := Function.update f a₀ i₀
  let g' : Fin r → Fin k := Function.update g t₀ j
  let N₀ : Matrix (Fin r) (Fin r) ℤ := A.submatrix f' g
  let N₁ : Matrix (Fin r) (Fin r) ℤ := A.submatrix f' g'
  have hT_van : ∀ (S' : Finset (Fin k)) (T' : Finset (Fin k)), T'.card ≤ r →
      ∀ (p q : Fin (r + 1) → Fin k), (∀ a, p a ∈ S') → (∀ b, q b ∈ T') →
      (A.submatrix p q).det = 0 := fun S' T' hT' p q _ hq ↦ by
    have hni : ¬ Function.Injective q := fun hinj ↦ by
      have hcard : (Finset.univ.image q).card ≤ T'.card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun b _ ↦ hq b)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    exact det_submatrix_eq_zero_of_not_inj_right A hni
  have hN0_even : (2 : ℤ) ∣ N₀.det := by
    by_cases h0 : N₀.det = 0; · exact h0 ▸ dvd_zero _
    have hTcard : T.card ≤ r := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have heq := (isTotallyEquimodular_iff A).mp hA r (insert i₀ S) T
      (hT_van (insert i₀ S) T hTcard) f f' g g
      (fun a ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a)))
      (fun b ↦ Finset.mem_image_of_mem g (Finset.mem_univ b))
      (fun a ↦ by
        by_cases ha : a = a₀
        · subst ha; simp [f']
        · simp only [f', Function.update_of_ne ha]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a)))
      (fun b ↦ Finset.mem_image_of_mem g (Finset.mem_univ b)) hM_ne h0
    have hna : N₀.det.natAbs = 2 := by rw [← heq]; exact hM_det2
    rcases Int.natAbs_eq_iff.mp hna with h | h <;> omega
  have hN1_even : (2 : ℤ) ∣ N₁.det := by
    by_cases h0 : N₁.det = 0; · exact h0 ▸ dvd_zero _
    let T₁ : Finset (Fin k) := Finset.univ.image g'
    have hT1card : T₁.card ≤ r := by
      calc T₁.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by simp
    let M' : Matrix (Fin r) (Fin r) ℤ := A.submatrix f g'
    have hM'_det : M'.det = s * M.det := by
      have hM'eq : M' = M.updateCol t₀ (s • fun a ↦ M a t₀) := by
        ext a b; by_cases hb : b = t₀
        · subst hb; simp [M', M, g', hv_col a]
        · simp [M', M, g', hb]
      rw [hM'eq, det_updateCol_smul, show M.updateCol t₀ (fun a ↦ M a t₀) = M by
        ext a b; by_cases hb : b = t₀ <;> simp [hb]]
    have hM'_ne : M'.det ≠ 0 := by
      rw [hM'_det]; rcases hs_pm with rfl | rfl <;> simpa using hM_ne
    have hM'_na : M'.det.natAbs = 2 := by
      rw [hM'_det, Int.natAbs_mul]; rcases hs_pm with rfl | rfl <;> simpa using hM_det2
    have heq := (isTotallyEquimodular_iff A).mp hA r (insert i₀ S) T₁
      (hT_van (insert i₀ S) T₁ hT1card) f f' g' g'
      (fun a ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a)))
      (fun b ↦ Finset.mem_image_of_mem g' (Finset.mem_univ b))
      (fun a ↦ by
        by_cases ha : a = a₀
        · subst ha; simp [f']
        · simp only [f', Function.update_of_ne ha]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a)))
      (fun b ↦ Finset.mem_image_of_mem g' (Finset.mem_univ b)) hM'_ne h0
    have hna : N₁.det.natAbs = 2 := by rw [← heq]; exact hM'_na
    rcases Int.natAbs_eq_iff.mp hna with h | h <;> omega
  let N₀' : Matrix (Fin r) (Fin r) ℤ := N₀.updateCol t₀ (s • fun a ↦ N₀ a t₀)
  have hN0'_det : N₀'.det = s * N₀.det := by
    rw [det_updateCol_smul, show N₀.updateCol t₀ (fun a ↦ N₀ a t₀) = N₀ by
      ext a b; by_cases hb : b = t₀ <;> simp [hb]]
  have hN1_eq : N₁ = N₀'.updateCol t₀ ((fun a ↦ N₀' a t₀) +
      (A i₀ j - s * A i₀ (g t₀)) • Pi.single a₀ (1 : ℤ)) := by
    ext a b
    by_cases hb : b = t₀
    · subst hb
      by_cases ha : a = a₀
      · subst ha; simp [N₁, N₀', N₀, f', g']
      · simp [N₁, N₀', N₀, f', g', ha, hv_col a]
    · simp [N₁, N₀', N₀, g', hb]
  have hdiff_det : N₁.det - s * N₀.det = (A i₀ j - s * A i₀ (g t₀)) * M.adjugate t₀ a₀ := by
    have hbase : (N₀'.updateCol t₀ (Pi.single a₀ (1 : ℤ))).det = M.adjugate t₀ a₀ := by
      rw [det_updateCol_single_eq N₀' M a₀ t₀ (fun a ha b hb ↦ by
        simp [N₀', N₀, M, f', ha, hb])]
      rw [det_updateCol_eq_adjugate_mulVec M hM_ne t₀ (Pi.single a₀ 1)]
      simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Pi.single_apply,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hN1_det : N₁.det = s * N₀.det + (A i₀ j - s * A i₀ (g t₀)) * M.adjugate t₀ a₀ := by
      conv_lhs => rw [hN1_eq]
      rw [det_updateCol_add, det_updateCol_smul,
        show N₀'.updateCol t₀ (fun a ↦ N₀' a t₀) = N₀' by
          ext a b; by_cases hb : b = t₀ <;> simp [hb],
        hN0'_det, hbase]
    linarith
  have hdvd_diff : (2 : ℤ) ∣ A i₀ j - s * A i₀ (g t₀) := by
    have hd1 : (2 : ℤ) ∣ (A i₀ j - s * A i₀ (g t₀)) * M.adjugate t₀ a₀ := by
      rw [← hdiff_det]; exact dvd_sub hN1_even (dvd_mul_of_dvd_right hN0_even s)
    rcases (by have := hM_adj t₀ a₀; omega : M.adjugate t₀ a₀ = 1 ∨ M.adjugate t₀ a₀ = -1)
        with h | h
    · simpa [h] using hd1
    · rw [h, mul_neg_one, dvd_neg] at hd1; exact hd1
  have hi₀_opp : A i₀ j = -s * A i₀ (g t₀) ∧ (A i₀ (g t₀)).natAbs = 1 := by
    have h1 := h01 i₀ j; have h2 := h01 i₀ (g t₀)
    obtain ⟨q, hq⟩ := hdvd_diff
    rcases hs_pm with rfl | rfl <;> omega
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Fin r, A (f a₁) (g t₀) ≠ 0 := by
    by_contra! hall
    exact hM_ne (det_eq_zero_of_column_eq_zero t₀ fun a ↦ hall a)
  have ha₁_na : (A (f a₁) (g t₀)).natAbs = 1 := by
    have := h01 (f a₁) (g t₀); have := Int.natAbs_pos.mpr ha₁; omega
  have h2_det : (A.submatrix ![f a₁, i₀] ![g t₀, j]).det.natAbs = 2 := by
    rw [det_fin_two]
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hv_col a₁, hi₀_opp.1]
    have hfac : A (f a₁) (g t₀) * (-s * A i₀ (g t₀)) - s * A (f a₁) (g t₀) * A i₀ (g t₀) =
        (-2 : ℤ) * s * A (f a₁) (g t₀) * A i₀ (g t₀) := by ring
    rw [hfac, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, ha₁_na, hi₀_opp.2]
    rcases hs_pm with rfl | rfl <;> decide
  have hle1 := hmin 2 (by omega) ![f a₁, i₀] ![g t₀, j]
  omega

/-- Every connected nonsingular `{-1, 0, 1}` totally equimodular matrix whose `2 × 2` minors all
have `natAbs ≤ 1` either has `|det A| = 1`, or satisfies `|det A| = 2` with all adjugate entries
`±1` and even column sums. -/
theorem minimally_nonTU_isolation {k : ℕ} {A : Matrix (Fin k) (Fin k) ℤ}
    (hA : A.IsTotallyEquimodular) (hdet : A.det ≠ 0)
    (h01 : ∀ i j, (A i j).natAbs ≤ 1)
    (hconn : ∀ i j, RowEqv A i j)
    (hno2 : ∀ f g : Fin 2 → Fin k, (A.submatrix f g).det.natAbs ≤ 1) :
    A.det.natAbs = 1 ∨
      (A.det.natAbs = 2 ∧ (∀ i j, (A.adjugate i j).natAbs = 1) ∧ ∀ j, 2 ∣ ∑ i, A i j) := by
  classical
  by_cases hex : ∃ r, ∃ f g : Fin r → Fin k, 2 ≤ (A.submatrix f g).det.natAbs
  · right
    obtain ⟨r, hr_def⟩ : ∃ r, r = Nat.find hex := ⟨_, rfl⟩
    have hr_spec : ∃ f g : Fin r → Fin k, 2 ≤ (A.submatrix f g).det.natAbs :=
      hr_def ▸ Nat.find_spec hex
    have hmin : ∀ t < r, ∀ f g : Fin t → Fin k, (A.submatrix f g).det.natAbs ≤ 1 := by
      intro t ht f g
      have hnot := Nat.find_min hex (hr_def ▸ ht)
      push Not at hnot
      have := hnot f g; omega
    obtain ⟨f, g, hM_ge2⟩ := hr_spec
    have hr3 : 3 ≤ r := by
      by_contra hlt
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · simp at hM_ge2
      · simp only [det_fin_one, submatrix_apply] at hM_ge2; have := h01 (f 0) (g 0); omega
      · have := hno2 f g; omega
    have hM_ne : (A.submatrix f g).det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      by_contra hne; exact hM_ne (det_zero_of_row_eq hne (funext fun c ↦ by simp [hab]))
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      by_contra hne; exact hM_ne (det_zero_of_column_eq hne (fun c ↦ by simp [hab]))
    let S : Finset (Fin k) := Finset.univ.image f
    let T : Finset (Fin k) := Finset.univ.image g
    have hrow_zero : ∀ i ∈ S, ∀ j, j ∉ T → A i j = 0 := by
      intro i hi j hj
      rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
      by_contra hne
      exact minimally_nonTU_no_extension hr3 hA hdet h01 hmin hM_ge2 hj hne
    have hcol_zero : ∀ j ∈ T, ∀ i, i ∉ S → A i j = 0 := by
      intro j hj i hi
      rcases Finset.mem_image.mp hj with ⟨b, _, rfl⟩
      by_contra hne
      have hAt_min : ∀ t < r, ∀ p q : Fin t → Fin k, (Aᵀ.submatrix p q).det.natAbs ≤ 1 := by
        intro t ht p q
        rw [← transpose_submatrix, det_transpose]
        exact hmin t ht q p
      have hMt_ge2 : 2 ≤ (Aᵀ.submatrix g f).det.natAbs := by
        rwa [← transpose_submatrix, det_transpose]
      have hAt_det : Aᵀ.det ≠ 0 := by rwa [det_transpose]
      exact minimally_nonTU_no_extension hr3 (isTotallyEquimodular_transpose hA) hAt_det
        (fun a b ↦ h01 b a) hAt_min hMt_ge2 hi hne
    have hS_closed : ∀ i₁ i₂, RowEqv A i₁ i₂ → (i₁ ∈ S ↔ i₂ ∈ S) := by
      intro i₁ i₂ heqv
      induction heqv with
      | rel a b hab =>
        rcases hab with ⟨j, haj, hbj⟩
        refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
        · have hjT : j ∈ T := by by_contra hj; exact haj (hrow_zero a ha j hj)
          by_contra hb; exact hbj (hcol_zero j hjT b hb)
        · have hjT : j ∈ T := by by_contra hj; exact hbj (hrow_zero b hb j hj)
          by_contra ha; exact haj (hcol_zero j hjT a ha)
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hS_univ : ∀ i : Fin k, i ∈ S := fun i ↦
      (hS_closed (f ⟨0, by omega⟩) i (hconn _ _)).mp
        (Finset.mem_image_of_mem f (Finset.mem_univ _))
    have hS_eq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hS_univ
    have hrk : r = k := by
      have hc := congrArg Finset.card hS_eq
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin] at hc
      exact hc
    clear hr_def S T hrow_zero hcol_zero hS_closed hS_univ hS_eq
    subst hrk
    let ef : Fin r ≃ Fin r := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    let eg : Fin r ≃ Fin r := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
    have hA_ge2 : 2 ≤ A.det.natAbs := by
      have hna := det_submatrix_natAbs_of_equiv A ef eg
      change (A.submatrix f g).det.natAbs = A.det.natAbs at hna
      omega
    obtain ⟨h1, h2, _, h4⟩ := camion_pmZeroOne h01 hA_ge2 hmin
    exact ⟨h1, h2, h4⟩
  · left
    push Not at hex
    have hle1 : A.det.natAbs ≤ 1 := by
      have h := hex k id id
      have heq : A.submatrix id id = A := rfl
      rw [heq] at h; omega
    have hpos := Int.natAbs_pos.mpr hdet
    omega

/-! ### Zero-free component theorem -/

private lemma det2_entries_ne_zero {a b c d : ℤ} (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1)
    (hc : c.natAbs ≤ 1) (hd : d.natAbs ≤ 1) (h2 : (a * d - b * c).natAbs = 2) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by
  have h1 : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have h2' : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  have h3 : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  have h4 : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;>
    simp_all

private lemma same_row_supp_of_det2 {k : ℕ} {A : Matrix (Fin k) (Fin k) ℤ}
    (hA : A.IsTotallyEquimodular) (h01 : ∀ i j, (A i j).natAbs ≤ 1)
    {i₁ i₂ j₁ j₂ : Fin k} (h2 : (A.submatrix ![i₁, i₂] ![j₁, j₂]).det.natAbs = 2) :
    ∀ j, A i₁ j ≠ 0 ↔ A i₂ j ≠ 0 := by
  classical
  have himp : ∀ a b : Fin k, (A.submatrix ![a, b] ![j₁, j₂]).det.natAbs = 2 →
      ∀ j, A a j ≠ 0 → A b j ≠ 0 := by
    intro a b hab j haj hbj
    have hdet2 : (A a j₁ * A b j₂ - A a j₂ * A b j₁).natAbs = 2 := by
      rw [det_fin_two] at hab
      simpa only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hab
    obtain ⟨_, _, _, hbj1⟩ :=
      det2_entries_ne_zero (h01 a j₁) (h01 a j₂) (h01 b j₁) (h01 b j₂) hdet2
    have hvan : ∀ (p q : Fin 3 → Fin k), (∀ x, p x ∈ ({a, b} : Finset (Fin k))) →
        (∀ y, q y ∈ ({j₁, j₂, j} : Finset (Fin k))) → (A.submatrix p q).det = 0 := by
      intro p q hp _
      have hni : ¬ Function.Injective p := fun hinj ↦ by
        have hc : (Finset.univ.image p).card ≤ ({a, b} : Finset (Fin k)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun x _ ↦ hp x)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
        have hc2 : ({a, b} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
        omega
      exact det_submatrix_eq_zero_of_not_inj_left A hni
    have hM2_na : (A.submatrix ![a, b] ![j₁, j]).det.natAbs = 1 := by
      rw [det_fin_two]
      simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hbj, mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_mul]
      have h1 : (A a j).natAbs = 1 := by
        have h1a := h01 a j; have h1b := Int.natAbs_pos.mpr haj; omega
      have h2' : (A b j₁).natAbs = 1 := by
        have h2a := h01 b j₁; have h2b := Int.natAbs_pos.mpr hbj1; omega
      rw [h1, h2', mul_one]
    have hM1_ne : (A.submatrix ![a, b] ![j₁, j₂]).det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hM2_ne : (A.submatrix ![a, b] ![j₁, j]).det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have heq := (isTotallyEquimodular_iff A).mp hA 2 {a, b} {j₁, j₂, j} hvan
      ![a, b] ![a, b] ![j₁, j₂] ![j₁, j]
      (fun x ↦ by fin_cases x <;> simp) (fun y ↦ by fin_cases y <;> simp)
      (fun x ↦ by fin_cases x <;> simp) (fun y ↦ by fin_cases y <;> simp)
      hM1_ne hM2_ne
    omega
  have h2_swap : (A.submatrix ![i₂, i₁] ![j₁, j₂]).det.natAbs = 2 := by
    rw [det_fin_two] at h2 ⊢
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2 ⊢
    have : A i₂ j₁ * A i₁ j₂ - A i₂ j₂ * A i₁ j₁ =
        -(A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁) := by ring
    rw [this, Int.natAbs_neg]; exact h2
  exact fun j ↦ ⟨himp i₁ i₂ h2 j, himp i₂ i₁ h2_swap j⟩

private lemma det2_row_supp_of_col_mem {k : ℕ} {A : Matrix (Fin k) (Fin k) ℤ}
    (hA : A.IsTotallyEquimodular) (h01 : ∀ i j, (A i j).natAbs ≤ 1)
    {i₁ i₂ j₁ j₂ : Fin k} (h2 : (A.submatrix ![i₁, i₂] ![j₁, j₂]).det.natAbs = 2) :
    ∀ i, A i j₁ ≠ 0 → ∀ j, A i j ≠ 0 ↔ A i₁ j ≠ 0 := by
  have h2t : (Aᵀ.submatrix ![j₁, j₂] ![i₁, i₂]).det.natAbs = 2 := by
    rwa [← transpose_submatrix, det_transpose]
  have hcol := same_row_supp_of_det2 (isTotallyEquimodular_transpose hA) (fun a b ↦ h01 b a) h2t
  have hrow12 := same_row_supp_of_det2 hA h01 h2
  have hdet2 : (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁).natAbs = 2 := by
    rw [det_fin_two] at h2
    simpa only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using h2
  obtain ⟨ha1, hb1, ha2, hb2⟩ :=
    det2_entries_ne_zero (h01 i₁ j₁) (h01 i₁ j₂) (h01 i₂ j₁) (h01 i₂ j₂) hdet2
  intro i hij1
  have hij2 : A i j₂ ≠ 0 := (hcol i).mp hij1
  have hpm : ∀ {x : ℤ}, x.natAbs ≤ 1 → x ≠ 0 → x = 1 ∨ x = -1 := fun hx hne ↦ by omega
  have hpm_mul : ∀ {x y : ℤ}, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
      x * y = 1 ∨ x * y = -1 := fun hx hy ↦ by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have h1_or_2 : (A.submatrix ![i₁, i] ![j₁, j₂]).det.natAbs = 2 ∨
      (A.submatrix ![i₂, i] ![j₁, j₂]).det.natAbs = 2 := by
    rw [det_fin_two, det_fin_two]
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : ∀ {x : ℤ}, x = 1 ∨ x = -1 → x * x = 1 := fun hx ↦ by
      rcases hx with rfl | rfl <;> decide
    have h_a1 := hpm (h01 i₁ j₁) ha1; have h_b1 := hpm (h01 i₁ j₂) hb1
    have h_a2 := hpm (h01 i₂ j₁) ha2; have h_b2 := hpm (h01 i₂ j₂) hb2
    have h_x := hpm (h01 i j₁) hij1; have h_y := hpm (h01 i j₂) hij2
    have horth : A i₁ j₁ * A i₂ j₂ = -(A i₁ j₂ * A i₂ j₁) := by
      have hp := hpm_mul h_a1 h_b2; have hq := hpm_mul h_b1 h_a2
      rcases hp with h1 | h1 <;> rcases hq with h2' | h2' <;> omega
    by_cases heq : A i₁ j₁ * A i j₂ = -(A i₁ j₂ * A i j₁)
    · left
      rw [heq, show -(A i₁ j₂ * A i j₁) - A i₁ j₂ * A i j₁ = (-2 : ℤ) * A i₁ j₂ * A i j₁ by ring,
        Int.natAbs_mul, Int.natAbs_mul]
      rcases h_b1 with h | h <;> rcases h_x with h' | h' <;> simp [h, h']
    · right
      have hsame : A i₁ j₁ * A i j₂ = A i₁ j₂ * A i j₁ := by
        have hp := hpm_mul h_a1 h_y; have hq := hpm_mul h_b1 h_x
        rcases hp with h1 | h1 <;> rcases hq with h2' | h2' <;> omega
      have h2eq : A i₂ j₁ * A i j₂ = -(A i₂ j₂ * A i j₁) := by
        have hsq1 := hsq h_a1
        linear_combination A i₁ j₁ * A i₂ j₁ * hsame + A i₁ j₁ * A i j₁ * horth -
          (A i₂ j₁ * A i j₂ + A i₂ j₂ * A i j₁) * hsq1
      rw [h2eq, show -(A i₂ j₂ * A i j₁) - A i₂ j₂ * A i j₁ = (-2 : ℤ) * A i₂ j₂ * A i j₁ by ring,
        Int.natAbs_mul, Int.natAbs_mul]
      rcases h_b2 with h | h <;> rcases h_x with h' | h' <;> simp [h, h']
  rcases h1_or_2 with h1 | h2'
  · exact fun j ↦ (same_row_supp_of_det2 hA h01 h1 j).symm
  · exact fun j ↦ (same_row_supp_of_det2 hA h01 h2' j).symm.trans (hrow12 j).symm

/-- Zero-free component theorem: every connected nonsingular `{-1, 0, 1}` totally equimodular
matrix containing a `2 × 2` minor of `natAbs = 2` is zero-free (`IsPMOneMatrix`). -/
theorem isPMOneMatrix_of_det_two_minor {k : ℕ} {A : Matrix (Fin k) (Fin k) ℤ}
    (hA : A.IsTotallyEquimodular) (hdet : A.det ≠ 0)
    (h01 : ∀ i j, (A i j).natAbs ≤ 1)
    (hconn : ∀ i j, RowEqv A i j)
    {f g : Fin 2 → Fin k} (h2 : (A.submatrix f g).det.natAbs = 2) :
    A.IsPMOneMatrix := by
  let i₁ := f 0; let i₂ := f 1; let j₁ := g 0; let j₂ := g 1
  have h2' : (A.submatrix ![i₁, i₂] ![j₁, j₂]).det.natAbs = 2 := by
    have hsub : A.submatrix ![i₁, i₂] ![j₁, j₂] = A.submatrix f g := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    rwa [hsub]
  have h2t' : (Aᵀ.submatrix ![j₁, j₂] ![i₁, i₂]).det.natAbs = 2 := by
    rwa [← transpose_submatrix, det_transpose]
  have hrow_supp := det2_row_supp_of_col_mem hA h01 h2'
  have hcol_supp := det2_row_supp_of_col_mem (isTotallyEquimodular_transpose hA)
    (fun a b ↦ h01 b a) h2t'
  have hdet2 : (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁).natAbs = 2 := by
    rw [det_fin_two] at h2'
    simpa only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using h2'
  obtain ⟨ha1, _, _, _⟩ :=
    det2_entries_ne_zero (h01 i₁ j₁) (h01 i₁ j₂) (h01 i₂ j₁) (h01 i₂ j₂) hdet2
  have hS_closed : ∀ a b : Fin k, RowEqv A a b → (A a j₁ ≠ 0 ↔ A b j₁ ≠ 0) := by
    intro a b heqv
    induction heqv with
    | rel u v huv =>
      rcases huv with ⟨j, huj, hvj⟩
      refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
      · have hj : A i₁ j ≠ 0 := (hrow_supp u hu j).mp huj
        exact (hcol_supp j hj v).mp hvj
      · have hj : A i₁ j ≠ 0 := (hrow_supp v hv j).mp hvj
        exact (hcol_supp j hj u).mp huj
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hall_row : ∀ i : Fin k, A i j₁ ≠ 0 := fun i ↦
    (hS_closed i₁ i (hconn i₁ i)).mp ha1
  have hall_col : ∀ j : Fin k, A i₁ j ≠ 0 := fun j ↦ by
    by_contra hj0
    apply hdet
    exact det_eq_zero_of_column_eq_zero j fun i ↦ by
      by_contra hij; exact (hrow_supp i (hall_row i) j).mp hij hj0
  intro i j
  have hne : A i j ≠ 0 := (hrow_supp i (hall_row i) j).mpr (hall_col j)
  have h1 := h01 i j; omega

/-! ### Thin `{-1, 1}` matrices and minimal full thick te-interlace submatrices -/

/-- Every thin nonsingular matrix `A : Matrix (Fin k) (Fin k) ℤ` (`k ≥ 2`, every nonzero
`r × r` minor with `1 ≤ r` having `natAbs = 2 ^ (r - 1)`) admits an integer matrix `M` with
`A * M = (2 : ℤ) • 1` and `M * A = (2 : ℤ) • 1`. -/
theorem exists_thin_pmOne_inv {k : ℕ} (hk : 2 ≤ k) {A : Matrix (Fin k) (Fin k) ℤ}
    (hdet : A.det ≠ 0)
    (hthin : ∀ r, 1 ≤ r → ∀ f g : Fin r → Fin k,
      (A.submatrix f g).det ≠ 0 → (A.submatrix f g).det.natAbs = 2 ^ (r - 1)) :
    ∃ M : Matrix (Fin k) (Fin k) ℤ, A * M = (2 : ℤ) • 1 ∧ M * A = (2 : ℤ) • 1 := by
  rcases k with _ | k'
  · omega
  have hdet_na : A.det.natAbs = 2 ^ k' := by
    have h := hthin (k' + 1) (by omega) id id (by simpa using hdet)
    simpa using h
  obtain ⟨s, hs_pm, hdet_eq⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ A.det = s * (2 : ℤ) ^ k' := by
    have h2 : ((2 ^ k' : ℕ) : ℤ) = (2 : ℤ) ^ k' := by push_cast; rfl
    rcases Int.natAbs_eq_iff.mp hdet_na with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul, h2]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul, h2]⟩
  have hs_sq : s * s = 1 := by rcases hs_pm with rfl | rfl <;> decide
  have hadj_dvd : ∀ i j : Fin (k' + 1), (2 : ℤ) ^ (k' - 1) ∣ A.adjugate i j := fun i j ↦ by
    by_cases h0 : A.adjugate i j = 0
    · exact h0 ▸ dvd_zero _
    · have hna : (A.adjugate i j).natAbs = (A.submatrix j.succAbove i.succAbove).det.natAbs := by
        rw [adjugate_fin_succ_eq_det_submatrix, Int.natAbs_mul, Int.natAbs_pow]
        simp
      have hne' : (A.submatrix j.succAbove i.succAbove).det ≠ 0 := fun hz ↦
        h0 (Int.natAbs_eq_zero.mp (by rw [hna, hz, Int.natAbs_zero]))
      have hsub := hthin k' (by omega) j.succAbove i.succAbove hne'
      rw [← hna] at hsub
      have h2 : ((2 ^ (k' - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k' - 1) := by push_cast; rfl
      rcases Int.natAbs_eq_iff.mp hsub with h | h
      · exact ⟨1, by rw [h, mul_one, h2]⟩
      · exact ⟨-1, by rw [h, mul_neg_one, h2]⟩
  let d : ℤ := (2 : ℤ) ^ (k' - 1)
  have hd_ne : d ≠ 0 := pow_ne_zero _ (by decide)
  have hd2 : d * 2 = (2 : ℤ) ^ k' := by
    have hk' : k' = (k' - 1) + 1 := by omega
    conv_rhs => rw [hk', pow_succ]
  let M : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := of fun i j ↦ s * (A.adjugate i j / d)
  have hdM : d • M = s • A.adjugate := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, M, of_apply]
    rw [mul_left_comm, Int.mul_ediv_cancel' (hadj_dvd i j)]
  have hAM : A * M = (2 : ℤ) • 1 := by
    have h1 : d • (A * M) = d • ((2 : ℤ) • (1 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ)) := by
      rw [← Matrix.mul_smul, hdM, Matrix.mul_smul, mul_adjugate, hdet_eq, smul_smul, smul_smul]
      congr 1; linear_combination (2 : ℤ) ^ k' * hs_sq - hd2
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
    exact mul_left_cancel₀ hd_ne hij
  have hMA : M * A = (2 : ℤ) • 1 := by
    have h1 : d • (M * A) = d • ((2 : ℤ) • (1 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ)) := by
      rw [← Matrix.smul_mul, hdM, Matrix.smul_mul, adjugate_mul, hdet_eq, smul_smul, smul_smul]
      congr 1; linear_combination (2 : ℤ) ^ k' * hs_sq - hd2
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
    exact mul_left_cancel₀ hd_ne hij
  exact ⟨M, hAM, hMA⟩

private lemma det_submatrix_natAbs_of_signedPerm {r₁ c₁ r₂ c₂ : Type*}
    {A : Matrix r₁ c₁ ℤ} {B : Matrix r₂ c₂ ℤ}
    {er : r₁ ≃ r₂} {ec : c₁ ≃ c₂} {sr : r₁ → ℤ} {sc : c₁ → ℤ}
    (hsr : ∀ i, sr i = 1 ∨ sr i = -1) (hsc : ∀ j, sc j = 1 ∨ sc j = -1)
    (hab : ∀ i j, A i j = sr i * B (er i) (ec j) * sc j)
    {t : ℕ} (f : Fin t → r₁) (g : Fin t → c₁) :
    (A.submatrix f g).det.natAbs = (B.submatrix (er ∘ f) (ec ∘ g)).det.natAbs := by
  have hfac : A.submatrix f g =
      diagonal (sr ∘ f) * B.submatrix (er ∘ f) (ec ∘ g) * diagonal (sc ∘ g) := by
    ext i j; simp [hab, Matrix.mul_apply, Matrix.diagonal_apply]
  have hprod : ∀ (u : Fin t → ℤ), (∀ i, u i = 1 ∨ u i = -1) → (∏ i, u i).natAbs = 1 :=
    fun u hu ↦ (Int.natAbs_prod ..).trans
      (Finset.prod_eq_one fun i _ ↦ by rcases hu i with h | h <;> simp [h])
  rw [hfac, det_mul, det_mul, det_diagonal, det_diagonal, Int.natAbs_mul, Int.natAbs_mul,
    hprod (sr ∘ f) (fun i ↦ hsr _), hprod (sc ∘ g) (fun j ↦ hsc _), one_mul, mul_one]

/-- Every non-thin `{-1, 1}` matrix contains a square submatrix that is a full thick
te-interlace. -/
theorem exists_fullThickTeInterlace_submatrix_of_not_thin {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℤ} (hpm : A.IsPMOneMatrix)
    (hnot : ¬ ∀ r, 1 ≤ r → ∀ f g : Fin r → Fin k,
      (A.submatrix f g).det ≠ 0 → (A.submatrix f g).det.natAbs = 2 ^ (r - 1)) :
    ∃ (r : ℕ) (f g : Fin r → Fin k), 1 ≤ r ∧ (A.submatrix f g).IsFullThickTeInterlace := by
  classical
  have hex : ∃ r, 1 ≤ r ∧ ∃ f g : Fin r → Fin k,
      (A.submatrix f g).det ≠ 0 ∧ (A.submatrix f g).det.natAbs ≠ 2 ^ (r - 1) := by
    push Not at hnot; exact hnot
  obtain ⟨r, hr_def⟩ : ∃ r, r = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨hr1, f, g, hH_ne, hH_na_ne⟩ := hr_def ▸ Nat.find_spec hex
  have hmin : ∀ t, 1 ≤ t → t < r → ∀ p q : Fin t → Fin k,
      (A.submatrix p q).det ≠ 0 → (A.submatrix p q).det.natAbs = 2 ^ (t - 1) := by
    intro t ht1 htr p q hne
    have hn := Nat.find_min hex (hr_def ▸ htr)
    push Not at hn
    exact hn ht1 p q hne
  clear hr_def
  rcases r with _ | m
  · omega
  let H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := A.submatrix f g
  have hH_pm : H.IsPMOneMatrix := fun i j ↦ hpm (f i) (g j)
  obtain ⟨B, hB_bin, hsp⟩ := exists_isBinaryMatrix_isSignedPermEquiv_borderedCoreMatrix hH_pm
  rcases (isSignedPermEquiv_iff H (borderedCoreMatrix B)).mp hsp with
    ⟨er, ec, sr, sc, hsr, hsc, hab⟩
  have hH_det_eq : H.det.natAbs = 2 ^ m * B.det.natAbs := by
    have h1 := det_submatrix_natAbs_of_signedPerm hsr hsc hab id id
    change H.det.natAbs = ((borderedCoreMatrix B).submatrix er ec).det.natAbs at h1
    rw [h1, det_submatrix_natAbs_of_equiv (borderedCoreMatrix B) er ec,
      det_borderedCoreMatrix B, Int.natAbs_mul, Int.natAbs_pow]
    simp
  have hB_ge2 : 2 ≤ B.det.natAbs := by
    have hH_pos : 0 < H.det.natAbs := Int.natAbs_pos.mpr hH_ne
    have h2pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hB_ne0 : B.det.natAbs ≠ 0 := by intro h0; rw [h0, mul_zero] at hH_det_eq; omega
    have hB_ne1 : B.det.natAbs ≠ 1 := by
      intro h1; rw [h1, mul_one] at hH_det_eq; exact hH_na_ne (by simpa [H] using hH_det_eq)
    omega
  have hB_prop : ∀ t < m, ∀ p q : Fin t → Fin m, (B.submatrix p q).det.natAbs ≤ 1 := by
    intro t ht p q
    let p' : Fin (t + 1) → Fin (m + 1) := Fin.cases 0 (fun i ↦ (p i).succ)
    let q' : Fin (t + 1) → Fin (m + 1) := Fin.cases 0 (fun j ↦ (q j).succ)
    have hsub : borderedCoreMatrix (B.submatrix p q) = (borderedCoreMatrix B).submatrix p' q' := by
      ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [p', q']
    have hna1 : (borderedCoreMatrix (B.submatrix p q)).det.natAbs =
        2 ^ t * (B.submatrix p q).det.natAbs := by
      rw [det_borderedCoreMatrix, Int.natAbs_mul, Int.natAbs_pow]; simp
    have hna2 : ((borderedCoreMatrix B).submatrix p' q').det.natAbs =
        (H.submatrix (er.symm ∘ p') (ec.symm ∘ q')).det.natAbs := by
      have h := det_submatrix_natAbs_of_signedPerm hsr hsc hab (er.symm ∘ p') (ec.symm ∘ q')
      have he1 : er ∘ (er.symm ∘ p') = p' := by ext x; simp
      have he2 : ec ∘ (ec.symm ∘ q') = q' := by ext x; simp
      rw [he1, he2] at h; exact h.symm
    have heq_mul : 2 ^ t * (B.submatrix p q).det.natAbs =
        (A.submatrix (f ∘ er.symm ∘ p') (g ∘ ec.symm ∘ q')).det.natAbs := by
      rw [← hna1, hsub, hna2]; rfl
    by_cases h0 : (A.submatrix (f ∘ er.symm ∘ p') (g ∘ ec.symm ∘ q')).det = 0
    · rw [h0, Int.natAbs_zero] at heq_mul
      have h2pos : 0 < 2 ^ t := Nat.two_pow_pos t
      have : (B.submatrix p q).det.natAbs = 0 := (mul_eq_zero.mp heq_mul).resolve_left h2pos.ne'
      omega
    · have hm := hmin (t + 1) (by omega) (by omega) (f ∘ er.symm ∘ p') (g ∘ ec.symm ∘ q') h0
      rw [hm] at heq_mul
      have h2pos : 0 < 2 ^ t := Nat.two_pow_pos t
      have h1 : (B.submatrix p q).det.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left h2pos (by simpa [mul_one] using heq_mul)
      omega
  have hB_01 : ∀ i j, (B i j).natAbs ≤ 1 := fun i j ↦ by
    rcases hB_bin i j with h | h <;> simp [h]
  obtain ⟨hB_det2, _, _, _⟩ := camion_pmZeroOne hB_01 hB_ge2 hB_prop
  refine ⟨m + 1, f, g, by omega, (isFullThickTeInterlace_iff H).mpr ⟨hH_pm, ?_, ?_⟩⟩
  · rw [Fintype.card_fin, hH_det_eq, hB_det2, pow_succ]
  · intro t ht1 htm p q hne
    rw [Fintype.card_fin] at htm
    exact hmin t ht1 htm (f ∘ p) (g ∘ q) hne

end Matrix
