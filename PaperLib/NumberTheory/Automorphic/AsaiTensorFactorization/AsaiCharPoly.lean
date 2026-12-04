module

public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.TwistedTensorRep
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Diagonal Satake Eigenvalue Polynomials and Asai $L$-Factor Factorizations

Unramified Satake polynomial theory, determinant formulas, and equivalence-sharpness theorems for
the $n^2$-dimensional Asai representations $\mathrm{Asai}^+$ and $\mathrm{Asai}^-$ constructed in
`PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.TwistedTensorRep` (Goldberg 1994,
§§2–3, pp. 70–75, and Cartier 1979, §3):
* **Diagonal Satake torus and coordinate $2$-planes**: `diagGL`, `offDiagPairs`,
  `offDiagPlane`, `finProdDecomp`, `card_offDiagPairs`, action of
  `⟨diagGL β, diagGL γ, 1⟩` on diagonal basis matrices $E_{i,i}$ (`↦ ± (β i * γ i) • E_{i,i}`)
  and invariance of off-diagonal $2$-planes $\mathrm{span}\{E_{i,j}, E_{j,i}\}$.
* **Exact reverse characteristic polynomial and characteristic polynomial factorizations**:
  `reverseCharpoly`, split-coset Rankin–Selberg product
  `det_one_sub_X_smul_asaiPlusMat_diag_gal_zero`, Goldberg's inert-coset factorizations
  `det_one_sub_X_smul_asaiPlusMat_diag` and `det_one_sub_X_smul_asaiMinusMat_diag` into $n$
  linear factors times $\binom{n}{2}$ identical quadratic factors, `Matrix.charpoly` companions
  `charpoly_asaiPlusMat_diag_gal_one` and `charpoly_asaiMinusMat_diag_gal_one`, universal
  Asai–Rankin–Selberg product identity `reverseCharpoly_asaiPlus_mul_asaiMinus_gal_one`, and
  general determinant formulas `det_asaiPlusMat_gal_one` and `det_asaiMinusMat_gal_one`.
* **Equivalence obstruction, characteristic-$2$ sharpness, and concrete witnesses**:
  `IsEquivLGroupRep`, `trace_eq_of_isEquivLGroupRep`,
  `not_isEquivLGroupRep_asaiPlus_asaiMinus_of_charZero`,
  `not_isEquivLGroupRep_asaiPlus_asaiMinus_rat`, characteristic-$2$ coincidence
  `asaiPlusRep_eq_asaiMinusRep_zmod_two`, and explicit evaluations for $n = 1, 2, 3$ over
  $\mathbb{Z}$ and $\mathbb{Q}$.

## Main declarations

- `AsaiTensorFactorization.AsaiCharPoly.diagGL`,
  `AsaiTensorFactorization.AsaiCharPoly.offDiagPairs`,
  `AsaiTensorFactorization.AsaiCharPoly.card_offDiagPairs`,
  `AsaiTensorFactorization.AsaiCharPoly.offDiagPlane_invariant_asaiSignedRep`
- `AsaiTensorFactorization.AsaiCharPoly.reverseCharpoly`,
  `AsaiTensorFactorization.AsaiCharPoly.det_one_sub_X_smul_asaiPlusMat_diag_gal_zero`,
  `AsaiTensorFactorization.AsaiCharPoly.det_one_sub_X_smul_asaiPlusMat_diag`,
  `AsaiTensorFactorization.AsaiCharPoly.det_one_sub_X_smul_asaiMinusMat_diag`,
  `AsaiTensorFactorization.AsaiCharPoly.charpoly_asaiPlusMat_diag_gal_one`,
  `AsaiTensorFactorization.AsaiCharPoly.charpoly_asaiMinusMat_diag_gal_one`,
  `AsaiTensorFactorization.AsaiCharPoly.reverseCharpoly_asaiPlus_mul_asaiMinus_gal_one`,
  `AsaiTensorFactorization.AsaiCharPoly.det_asaiPlusMat_gal_one`,
  `AsaiTensorFactorization.AsaiCharPoly.det_asaiMinusMat_gal_one`
- `AsaiTensorFactorization.AsaiCharPoly.IsEquivLGroupRep`,
  `AsaiTensorFactorization.AsaiCharPoly.not_isEquivLGroupRep_asaiPlus_asaiMinus_rat`,
  `AsaiTensorFactorization.AsaiCharPoly.asaiPlusRep_eq_asaiMinusRep_zmod_two`,
  `AsaiTensorFactorization.AsaiCharPoly.eval_n1_diag_rat`,
  `AsaiTensorFactorization.AsaiCharPoly.eval_n2_int_shear_and_swap`,
  `AsaiTensorFactorization.AsaiCharPoly.eval_n2_diag_rat`,
  `AsaiTensorFactorization.AsaiCharPoly.eval_n3_int_and_rat`
-/

@[expose] public section

open Matrix Polynomial
open AsaiTensorFactorization.TwistedTensorRep

namespace AsaiTensorFactorization.AsaiCharPoly

/-! ### 1. Diagonal Satake Parameters, Basis Action & Off-Diagonal $2$-Planes -/

/-- Diagonal torus embedding `(Fin n → Cˣ) →* GL_n(C)` sending $\beta$ to
$\mathrm{diag}(\beta_0, \dots, \beta_{n-1})$. -/
def diagGL {n : ℕ} {C : Type*} [CommRing C] :
    (Fin n → Cˣ) →* Matrix.GeneralLinearGroup (Fin n) C where
  toFun β :=
    { val := Matrix.diagonal fun i ↦ (β i).val
      inv := Matrix.diagonal fun i ↦ ((β i)⁻¹).val
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        simp
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        simp }
  map_one' := by
    ext : 1
    exact Matrix.diagonal_one
  map_mul' β γ := by
    ext : 1
    change Matrix.diagonal (fun i ↦ ((β * γ) i).val) =
      Matrix.diagonal (fun i ↦ (β i).val) * Matrix.diagonal (fun i ↦ (γ i).val)
    rw [Matrix.diagonal_mul_diagonal]
    rfl

@[simp]
theorem val_diagGL {n : ℕ} {C : Type*} [CommRing C] (β : Fin n → Cˣ) :
    (diagGL β).val = Matrix.diagonal fun i ↦ (β i : C) := rfl

/-- Finset of strictly ordered off-diagonal index pairs $\{(i, j) \in \mathrm{Fin}\,n \times
\mathrm{Fin}\,n \mid i < j\}$. -/
def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

@[simp]
theorem mem_offDiagPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ offDiagPairs n ↔ p.1 < p.2 := by simp [offDiagPairs]

private theorem diag_single_mul_diag_transpose {n : ℕ} {C : Type*} [CommRing C]
    (d₁ d₂ : Fin n → C) (k l i j : Fin n) :
    (Matrix.diagonal d₁ * Matrix.single k l (1 : C) * (Matrix.diagonal d₂)ᵀ) i j =
      if k = i ∧ l = j then d₁ i * d₂ j else 0 := by
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.single_apply]
  by_cases h : k = i ∧ l = j
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [h]

/-- Action of `⟨diagGL β, diagGL γ, 1⟩` on any basis matrix $E_{i,j}$:
$\mathrm{Asai}^+$ maps $E_{i,j} \mapsto (\beta_j \gamma_i) E_{j,i}$. -/
theorem asaiPlusRep_diag_single {n : ℕ} {C : Type*} [CommRing C]
    (β γ : Fin n → Cˣ) (i j : Fin n) :
    asaiPlusRep n C ⟨diagGL β, diagGL γ, 1⟩ (Matrix.single i j (1 : C)) =
      ((β j : C) * (γ i : C)) • Matrix.single j i (1 : C) := by
  ext a b
  rw [asaiPlusRep_apply_gal_one, Matrix.transpose_single, val_diagGL, val_diagGL]
  rw [diag_single_mul_diag_transpose, Matrix.smul_apply, Matrix.single_apply]
  by_cases h : j = a ∧ i = b
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [h]

/-- Action of `⟨diagGL β, diagGL γ, 1⟩` on $E_{i,j}$ under $\mathrm{Asai}^-$:
maps $E_{i,j} \mapsto -(\beta_j \gamma_i) E_{j,i}$. -/
theorem asaiMinusRep_diag_single {n : ℕ} {C : Type*} [CommRing C]
    (β γ : Fin n → Cˣ) (i j : Fin n) :
    asaiMinusRep n C ⟨diagGL β, diagGL γ, 1⟩ (Matrix.single i j (1 : C)) =
      (-((β j : C) * (γ i : C))) • Matrix.single j i (1 : C) := by
  rw [asaiMinusRep_apply_gal_one, ← asaiPlusRep_apply_gal_one, asaiPlusRep_diag_single, neg_smul]

/-- Action of `⟨diagGL β, diagGL γ, 1⟩` on a diagonal basis matrix $E_{i,i}$:
$\mathrm{Asai}^+$ scales $E_{i,i}$ by $\beta_i \gamma_i$. -/
theorem asaiPlusRep_diag_single_diag {n : ℕ} {C : Type*} [CommRing C]
    (β γ : Fin n → Cˣ) (i : Fin n) :
    asaiPlusRep n C ⟨diagGL β, diagGL γ, 1⟩ (Matrix.single i i (1 : C)) =
      ((β i : C) * (γ i : C)) • Matrix.single i i (1 : C) :=
  asaiPlusRep_diag_single β γ i i

/-- Action of `⟨diagGL β, diagGL γ, 1⟩` on $E_{i,i}$ under $\mathrm{Asai}^-$:
scales $E_{i,i}$ by $-(\beta_i \gamma_i)$. -/
theorem asaiMinusRep_diag_single_diag {n : ℕ} {C : Type*} [CommRing C]
    (β γ : Fin n → Cˣ) (i : Fin n) :
    asaiMinusRep n C ⟨diagGL β, diagGL γ, 1⟩ (Matrix.single i i (1 : C)) =
      (-((β i : C) * (γ i : C))) • Matrix.single i i (1 : C) :=
  asaiMinusRep_diag_single β γ i i

/-- Two-dimensional off-diagonal coordinate plane $\mathrm{span}_C\{E_{i,j}, E_{j,i}\}$. -/
def offDiagPlane {n : ℕ} (C : Type*) [CommRing C] (i j : Fin n) :
    Submodule C (Matrix (Fin n) (Fin n) C) :=
  Submodule.span C {Matrix.single i j (1 : C), Matrix.single j i (1 : C)}

/-- Every off-diagonal $2$-plane $\mathrm{span}_C\{E_{i,j}, E_{j,i}\}$ is invariant under both
$\mathrm{Asai}^+$ and $\mathrm{Asai}^-$ at `⟨diagGL β, diagGL γ, 1⟩`. -/
theorem offDiagPlane_invariant_asaiSignedRep {n : ℕ} {C : Type*} [CommRing C]
    (s : Bool) (β γ : Fin n → Cˣ) (i j : Fin n)
    {X : Matrix (Fin n) (Fin n) C} (hX : X ∈ offDiagPlane C i j) :
    asaiSignedRep n C s ⟨diagGL β, diagGL γ, 1⟩ X ∈ offDiagPlane C i j := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · intro Y hY
    have hji : Matrix.single j i (1 : C) ∈ offDiagPlane C i j := Submodule.subset_span (by simp)
    have hij : Matrix.single i j (1 : C) ∈ offDiagPlane C i j := Submodule.subset_span (by simp)
    rcases Set.mem_insert_iff.mp hY with rfl | hY'
    · cases s
      · rw [asaiSignedRep_false, asaiPlusRep_diag_single]
        exact Submodule.smul_mem _ _ hji
      · rw [asaiSignedRep_true, asaiMinusRep_diag_single]
        exact Submodule.smul_mem _ _ hji
    · rw [Set.mem_singleton_iff.mp hY']
      cases s
      · rw [asaiSignedRep_false, asaiPlusRep_diag_single]
        exact Submodule.smul_mem _ _ hij
      · rw [asaiSignedRep_true, asaiMinusRep_diag_single]
        exact Submodule.smul_mem _ _ hij
  · simp
  · intro Y Z _ _ hY hZ
    rw [map_add]
    exact Submodule.add_mem _ hY hZ
  · intro c Y _ hY
    rw [map_smul]
    exact Submodule.smul_mem _ c hY

/-- Partition bijection decomposing `Fin n × Fin n` into the `n` diagonal indices `Sum.inl i`
(`(i, i)`) and the `n.choose 2` ordered $2$-element transposition orbits
`Sum.inr (0, ⟨(i, j), hij⟩) ↦ (i, j)` and `Sum.inr (1, ⟨(i, j), hij⟩) ↦ (j, i)` (`i < j`). -/
def finProdDecomp (n : ℕ) :
    Fin n ⊕ (Fin 2 × {p : Fin n × Fin n // p ∈ offDiagPairs n}) ≃ Fin n × Fin n where
  toFun
    | Sum.inl i => (i, i)
    | Sum.inr (b, p) => if b = 0 then p.val else (p.val.2, p.val.1)
  invFun q :=
    if hlt : q.1 < q.2 then
      Sum.inr (0, ⟨q, mem_offDiagPairs.mpr hlt⟩)
    else if hgt : q.2 < q.1 then
      Sum.inr (1, ⟨(q.2, q.1), mem_offDiagPairs.mpr hgt⟩)
    else
      Sum.inl q.1
  left_inv x := by
    rcases x with i | ⟨b, ⟨⟨i, j⟩, hp⟩⟩
    · simp
    · have hij : i < j := mem_offDiagPairs.mp hp
      have hnot_ji : ¬ j < i := asymm hij
      fin_cases b
      · simp [hij]
      · simp [hij, hnot_ji]
  right_inv q := by
    rcases q with ⟨a, b⟩
    by_cases hab : a < b
    · simp [hab]
    · by_cases hba : b < a
      · simp [hab, hba]
      · have heq : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
        subst heq
        simp

/-- Cardinality of `offDiagPairs n` equals $\binom{n}{2}$, reflecting $\dim = n + 2\binom{n}{2}
= n^2$. -/
theorem card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = n.choose 2 := by
  have hcard := Fintype.card_congr (finProdDecomp n)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  have hchoose : 2 * n.choose 2 + n = n * n := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.choose_two_right, Nat.succ_sub_one]
      have heven : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      rw [Nat.mul_div_cancel' heven]
      ring
  omega

/-! ### 2. Reverse Characteristic Polynomial & Asai–Rankin–Selberg Factorization -/

/-- Master normal-form matrix on `Fin n × Fin n` combining a scalar diagonal `d₀` with a
transpose-swapped rank-factorized product `(p, q) ↦ δ_{p.1, q.2} u(p.1) · δ_{p.2, q.1} v(p.2)`. -/
private def antiDiagProdMat {n : ℕ} {R : Type*} [CommRing R] (d₀ : R) (u v : Fin n → R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun p q ↦
    (if p = q then d₀ else 0) +
      (if p.1 = q.2 then u p.1 else 0) * (if p.2 = q.1 then v p.2 else 0)

private theorem antiDiagProdMat_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (d₀ : R) (u v : Fin n → R) {p q : Fin n × Fin n}
    (hpq : p ≠ q) (hswap : p ≠ (q.2, q.1)) :
    antiDiagProdMat d₀ u v p q = 0 := by
  change (if p = q then d₀ else 0) +
    (if p.1 = q.2 then u p.1 else 0) * (if p.2 = q.1 then v p.2 else 0) = 0
  rw [ite_eq_right hpq, zero_add]
  by_cases h1 : p.1 = q.2
  · have h2 : p.2 ≠ q.1 := fun h2 ↦ hswap (Prod.ext h1 h2)
    rw [ite_eq_right h2, mul_zero]
  · rw [ite_eq_right h1, zero_mul]

/-- Unified block-diagonal determinant theorem for `antiDiagProdMat` along `finProdDecomp n`. -/
private theorem det_antiDiagProdMat {n : ℕ} {R : Type*} [CommRing R] (d₀ : R) (u v : Fin n → R) :
    (antiDiagProdMat d₀ u v).det =
      (∏ i : Fin n, (d₀ + u i * v i)) *
      ∏ p ∈ offDiagPairs n, (d₀ ^ 2 - u p.1 * u p.2 * v p.1 * v p.2) := by
  let block2 : {p : Fin n × Fin n // p ∈ offDiagPairs n} → Matrix (Fin 2) (Fin 2) R :=
    fun p ↦ Matrix.of ![![d₀, u p.val.1 * v p.val.2], ![u p.val.2 * v p.val.1, d₀]]
  rw [← Matrix.det_reindex_self (finProdDecomp n).symm (antiDiagProdMat d₀ u v)]
  have hblocks :
      Matrix.reindex (finProdDecomp n).symm (finProdDecomp n).symm (antiDiagProdMat d₀ u v) =
        Matrix.fromBlocks
          (Matrix.diagonal fun i : Fin n ↦ d₀ + u i * v i)
          0
          0
          (Matrix.blockDiagonal block2) := by
    ext x y
    rcases x with i | ⟨b₁, ⟨⟨i₁, j₁⟩, hp₁⟩⟩
    · rcases y with j | ⟨b₂, ⟨⟨i₂, j₂⟩, hp₂⟩⟩
      · by_cases hij : i = j
        · subst hij
          simp [antiDiagProdMat, finProdDecomp]
        · have hne : (i, i) ≠ (j, j) := fun h ↦ hij (Prod.mk.inj h).1
          rw [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne _ hij]
          exact antiDiagProdMat_eq_zero d₀ u v hne hne
      · have hne₂ : i₂ ≠ j₂ := ne_of_lt (mem_offDiagPairs.mp hp₂)
        rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        fin_cases b₂
        · exact antiDiagProdMat_eq_zero d₀ u v
            (fun h ↦ hne₂ ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2))
            (fun h ↦ hne₂ ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1))
        · exact antiDiagProdMat_eq_zero d₀ u v
            (fun h ↦ hne₂ ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1))
            (fun h ↦ hne₂ ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2))
    · have hij₁ : i₁ < j₁ := mem_offDiagPairs.mp hp₁
      have hne₁ : i₁ ≠ j₁ := ne_of_lt hij₁
      rcases y with j | ⟨b₂, ⟨⟨i₂, j₂⟩, hp₂⟩⟩
      · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        fin_cases b₁
        · exact antiDiagProdMat_eq_zero d₀ u v
            (fun h ↦ hne₁ ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm))
            (fun h ↦ hne₁ ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm))
        · exact antiDiagProdMat_eq_zero d₀ u v
            (fun h ↦ hne₁ ((Prod.mk.inj h).2.trans (Prod.mk.inj h).1.symm))
            (fun h ↦ hne₁ ((Prod.mk.inj h).2.trans (Prod.mk.inj h).1.symm))
      · have hij₂ : i₂ < j₂ := mem_offDiagPairs.mp hp₂
        by_cases hp_eq : (⟨(i₁, j₁), hp₁⟩ : {p // p ∈ offDiagPairs n}) = ⟨(i₂, j₂), hp₂⟩
        · cases hp_eq
          rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply_eq]
          fin_cases b₁
          · fin_cases b₂
            · simp [antiDiagProdMat, block2, finProdDecomp, hne₁]
            · have hne : (i₁, j₁) ≠ (j₁, i₁) := fun h ↦ hne₁ (Prod.mk.inj h).1
              simp [antiDiagProdMat, block2, finProdDecomp, hne]
          · fin_cases b₂
            · have hne : (j₁, i₁) ≠ (i₁, j₁) := fun h ↦ hne₁ (Prod.mk.inj h).2
              simp [antiDiagProdMat, block2, finProdDecomp, hne]
            · simp [antiDiagProdMat, block2, finProdDecomp, hne₁.symm]
        · rw [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply_ne _ _ _ hp_eq]
          have hpair_ne : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hp_eq (Subtype.ext h)
          have hswap_ne : (i₁, j₁) ≠ (j₂, i₂) := fun h ↦
            asymm hij₁ ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ hij₂)
          fin_cases b₁
          · fin_cases b₂
            · exact antiDiagProdMat_eq_zero d₀ u v hpair_ne hswap_ne
            · exact antiDiagProdMat_eq_zero d₀ u v hswap_ne hpair_ne
          · fin_cases b₂
            · exact antiDiagProdMat_eq_zero d₀ u v
                (fun h ↦ hswap_ne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
                (fun h ↦ hpair_ne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
            · exact antiDiagProdMat_eq_zero d₀ u v
                (fun h ↦ hpair_ne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
                (fun h ↦ hswap_ne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Matrix.det_blockDiagonal]
  congr 1
  let f : Fin n × Fin n → R := fun q ↦ d₀ ^ 2 - u q.1 * u q.2 * v q.1 * v q.2
  have hdet2 : ∀ p : {p : Fin n × Fin n // p ∈ offDiagPairs n}, (block2 p).det = f p.val := by
    intro p
    rw [Matrix.det_fin_two]
    simp only [block2, f, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sq]
    ring
  simp_rw [hdet2]
  exact Finset.prod_coe_sort (offDiagPairs n) f

/-- Reverse characteristic polynomial $\det(I - X M) \in C[X]$ of a square matrix $M$,
representing the unramified local Langlands $L$-factor denominator at $T = X$. -/
noncomputable def reverseCharpoly {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Type*} [CommRing C]
    (M : Matrix ι ι C) : Polynomial C :=
  ((1 : Matrix ι ι (Polynomial C)) - (Polynomial.X : Polynomial C) • M.map Polynomial.C).det

theorem reverseCharpoly_def {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Type*} [CommRing C]
    (M : Matrix ι ι C) :
    reverseCharpoly M =
      ((1 : Matrix ι ι (Polynomial C)) -
        (Polynomial.X : Polynomial C) • M.map Polynomial.C).det := rfl

@[simp]
theorem reverseCharpoly_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Type*} [CommRing C] :
    reverseCharpoly (0 : Matrix ι ι C) = 1 := by
  simp [reverseCharpoly]

/-- Split-coset (`gal = 0`) reverse characteristic polynomial at diagonal Satake parameters:
full Rankin–Selberg product $\prod_{(i,j)} (1 - \beta_i \gamma_j X)$. -/
theorem det_one_sub_X_smul_asaiPlusMat_diag_gal_zero {n : ℕ} {C : Type*} [CommRing C]
    (β γ : Fin n → Cˣ) :
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
        (Polynomial.X : Polynomial C) •
          (asaiPlusMat (⟨diagGL β, diagGL γ, 0⟩ : ResGLLGroup n C)).map Polynomial.C).det =
      ∏ p : Fin n × Fin n, (1 - Polynomial.C ((β p.1 : C) * (γ p.2 : C)) * Polynomial.X) := by
  have hdiag : asaiPlusMat (⟨diagGL β, diagGL γ, 0⟩ : ResGLLGroup n C) =
      Matrix.diagonal (fun p : Fin n × Fin n ↦ (β p.1 : C) * (γ p.2 : C)) := by
    rw [asaiPlusMat_gal_zero, val_diagGL, val_diagGL]
    exact Matrix.diagonal_kronecker_diagonal (fun i ↦ (β i : C)) (fun j ↦ (γ j : C))
  have hmat : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
      (Polynomial.X : Polynomial C) •
        (asaiPlusMat (⟨diagGL β, diagGL γ, 0⟩ : ResGLLGroup n C)).map Polynomial.C) =
      Matrix.diagonal (fun p : Fin n × Fin n ↦
        1 - Polynomial.C ((β p.1 : C) * (γ p.2 : C)) * Polynomial.X) := by
    rw [hdiag]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp [mul_comm]
    · simp [hpq]
  rw [hmat, Matrix.det_diagonal]

/-- **Goldberg's inert local Asai polynomial factorization for $\mathrm{Asai}^+$**
(Goldberg 1994, §3, pp. 73–75): for diagonal parameters $\beta, \gamma : \mathrm{Fin}\,n \to
C^\times$, $\det(I - X\,\mathrm{Asai}^+(\mathrm{diag}(\beta), \mathrm{diag}(\gamma), 1))$ factors
into $n$ linear diagonal factors $(1 - \beta_i \gamma_i X)$ times $\binom{n}{2}$ quadratic
off-diagonal factors $(1 - \beta_i \beta_j \gamma_i \gamma_j X^2)$. -/
theorem det_one_sub_X_smul_asaiPlusMat_diag {n : ℕ} {C : Type*} [CommRing C]
    (β γ : Fin n → Cˣ) :
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
        (Polynomial.X : Polynomial C) •
          (asaiPlusMat (⟨diagGL β, diagGL γ, 1⟩ : ResGLLGroup n C)).map Polynomial.C).det =
      (∏ i : Fin n, (1 - Polynomial.C ((β i : C) * (γ i : C)) * Polynomial.X)) *
      ∏ p ∈ offDiagPairs n,
        (1 - Polynomial.C ((β p.1 : C) * (β p.2 : C) * (γ p.1 : C) * (γ p.2 : C)) *
          Polynomial.X ^ 2) := by
  have heq : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
      (Polynomial.X : Polynomial C) •
        (asaiPlusMat (⟨diagGL β, diagGL γ, 1⟩ : ResGLLGroup n C)).map Polynomial.C) =
      antiDiagProdMat (1 : Polynomial C)
        (fun i ↦ -Polynomial.C (β i : C) * Polynomial.X)
        (fun j ↦ Polynomial.C (γ j : C)) := by
    ext p q
    simp only [antiDiagProdMat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, asaiPlusMat_gal_one_apply, val_diagGL, Matrix.diagonal_apply,
      Matrix.of_apply, smul_eq_mul, sub_eq_add_neg]
    congr 1
    by_cases h1 : p.1 = q.2
    · by_cases h2 : p.2 = q.1
      · simp [h1, h2, Polynomial.C_mul]
        ring
      · simp [h1, h2]
    · simp [h1]
  rw [heq, det_antiDiagProdMat]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.C_mul]
    ring
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [Polynomial.C_mul]
    ring

/-- **Goldberg's inert local Asai polynomial factorization for $\mathrm{Asai}^-$**:
$\det(I - X\,\mathrm{Asai}^-(\mathrm{diag}(\beta), \mathrm{diag}(\gamma), 1))$ flips the sign of
the $n$ diagonal linear factors to $(1 + \beta_i \gamma_i X)$ while keeping the **identical**
$\binom{n}{2}$ quadratic off-diagonal product. -/
theorem det_one_sub_X_smul_asaiMinusMat_diag {n : ℕ} {C : Type*} [CommRing C]
    (β γ : Fin n → Cˣ) :
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
        (Polynomial.X : Polynomial C) •
          (asaiMinusMat (⟨diagGL β, diagGL γ, 1⟩ : ResGLLGroup n C)).map Polynomial.C).det =
      (∏ i : Fin n, (1 + Polynomial.C ((β i : C) * (γ i : C)) * Polynomial.X)) *
      ∏ p ∈ offDiagPairs n,
        (1 - Polynomial.C ((β p.1 : C) * (β p.2 : C) * (γ p.1 : C) * (γ p.2 : C)) *
          Polynomial.X ^ 2) := by
  have heq : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
      (Polynomial.X : Polynomial C) •
        (asaiMinusMat (⟨diagGL β, diagGL γ, 1⟩ : ResGLLGroup n C)).map Polynomial.C) =
      antiDiagProdMat (1 : Polynomial C)
        (fun i ↦ Polynomial.C (β i : C) * Polynomial.X)
        (fun j ↦ Polynomial.C (γ j : C)) := by
    ext p q
    simp only [antiDiagProdMat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, asaiMinusMat_gal_one_apply, val_diagGL, Matrix.diagonal_apply,
      Matrix.of_apply, smul_eq_mul, map_neg, mul_neg, sub_neg_eq_add]
    congr 1
    by_cases h1 : p.1 = q.2
    · by_cases h2 : p.2 = q.1
      · simp [h1, h2, Polynomial.C_mul]
        ring
      · simp [h1, h2]
    · simp [h1]
  rw [heq, det_antiDiagProdMat]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.C_mul]
    ring
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [Polynomial.C_mul]
    ring

/-- Explicit `Matrix.charpoly` formula for `asaiPlusMat ⟨diagGL β, diagGL γ, 1⟩`. -/
theorem charpoly_asaiPlusMat_diag_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (β γ : Fin n → Cˣ) :
    (asaiPlusMat (⟨diagGL β, diagGL γ, 1⟩ : ResGLLGroup n C)).charpoly =
      (∏ i : Fin n, (Polynomial.X - Polynomial.C ((β i : C) * (γ i : C)))) *
      ∏ p ∈ offDiagPairs n,
        (Polynomial.X ^ 2 -
          Polynomial.C ((β p.1 : C) * (β p.2 : C) * (γ p.1 : C) * (γ p.2 : C))) := by
  unfold Matrix.charpoly
  have heq : (asaiPlusMat (⟨diagGL β, diagGL γ, 1⟩ : ResGLLGroup n C)).charmatrix =
      antiDiagProdMat (Polynomial.X : Polynomial C)
        (fun i ↦ -Polynomial.C (β i : C))
        (fun j ↦ Polynomial.C (γ j : C)) := by
    ext p q
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, antiDiagProdMat,
      asaiPlusMat_gal_one_apply, val_diagGL, Matrix.of_apply, sub_eq_add_neg]
    congr 1
    by_cases h1 : p.1 = q.2
    · by_cases h2 : p.2 = q.1
      · simp [h1, h2, Polynomial.C_mul]
      · simp [h1, h2]
    · simp [h1]
  rw [heq, det_antiDiagProdMat]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.C_mul]
    ring
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [Polynomial.C_mul]
    ring

/-- Explicit `Matrix.charpoly` formula for `asaiMinusMat ⟨diagGL β, diagGL γ, 1⟩`. -/
theorem charpoly_asaiMinusMat_diag_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (β γ : Fin n → Cˣ) :
    (asaiMinusMat (⟨diagGL β, diagGL γ, 1⟩ : ResGLLGroup n C)).charpoly =
      (∏ i : Fin n, (Polynomial.X + Polynomial.C ((β i : C) * (γ i : C)))) *
      ∏ p ∈ offDiagPairs n,
        (Polynomial.X ^ 2 -
          Polynomial.C ((β p.1 : C) * (β p.2 : C) * (γ p.1 : C) * (γ p.2 : C))) := by
  unfold Matrix.charpoly
  have heq : (asaiMinusMat (⟨diagGL β, diagGL γ, 1⟩ : ResGLLGroup n C)).charmatrix =
      antiDiagProdMat (Polynomial.X : Polynomial C)
        (fun i ↦ Polynomial.C (β i : C))
        (fun j ↦ Polynomial.C (γ j : C)) := by
    ext p q
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, antiDiagProdMat,
      asaiMinusMat_gal_one_apply, val_diagGL, Matrix.of_apply, map_neg, sub_neg_eq_add]
    congr 1
    by_cases h1 : p.1 = q.2
    · by_cases h2 : p.2 = q.1
      · simp [h1, h2, Polynomial.C_mul]
      · simp [h1, h2]
    · simp [h1]
  rw [heq, det_antiDiagProdMat]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [Polynomial.C_mul]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [Polynomial.C_mul]

/-- **Universal Asai–Rankin–Selberg product identity** on the non-trivial Galois coset:
for ANY $g_1, g_2 \in \mathrm{GL}_n(C)$ (without diagonal assumptions),
$\det(I - X\,\mathrm{Asai}^+(g_1, g_2, 1)) \cdot \det(I - X\,\mathrm{Asai}^-(g_1, g_2, 1))
= \det(I - X^2\,\mathrm{Asai}^+(g_1 g_2, g_2 g_1, 0))$. -/
theorem reverseCharpoly_asaiPlus_mul_asaiMinus_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    reverseCharpoly (asaiPlusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C)) *
        reverseCharpoly (asaiMinusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C)) =
      (reverseCharpoly (asaiPlusMat (⟨g₁ * g₂, g₂ * g₁, 0⟩ : ResGLLGroup n C))).comp
        (Polynomial.X ^ 2) := by
  let M := asaiPlusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C)
  let N := asaiPlusMat (⟨g₁ * g₂, g₂ * g₁, 0⟩ : ResGLLGroup n C)
  have hM2 : M * M = N := by
    change asaiPlusMat ⟨g₁, g₂, 1⟩ * asaiPlusMat ⟨g₁, g₂, 1⟩ = _
    rw [← asaiPlusMat_mul, frobenius_mul_self]
  change reverseCharpoly M * reverseCharpoly (asaiMinusMat ⟨g₁, g₂, 1⟩) =
    (reverseCharpoly N).comp (Polynomial.X ^ 2)
  rw [reverseCharpoly, reverseCharpoly, asaiMinusMat_gal_one, ← Matrix.det_mul]
  let A := M.map Polynomial.C
  have hprod :
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
          (Polynomial.X : Polynomial C) • A) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
          (Polynomial.X : Polynomial C) • (-M).map Polynomial.C) =
      (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
        ((Polynomial.X : Polynomial C) ^ 2) • N.map Polynomial.C := by
    have hmap_neg : (-M).map Polynomial.C = -A := by
      ext p q
      simp [A]
    have hmap_mul : A * A = N.map Polynomial.C := by
      rw [← hM2]
      exact ((RingHom.mapMatrix Polynomial.C).map_mul M M).symm
    calc
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
          (Polynomial.X : Polynomial C) • A) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) (Polynomial C)) -
          (Polynomial.X : Polynomial C) • (-M).map Polynomial.C)
          = (1 - (Polynomial.X : Polynomial C) • A) *
              (1 + (Polynomial.X : Polynomial C) • A) := by
            rw [hmap_neg, smul_neg, sub_neg_eq_add]
      _ = 1 - (Polynomial.X : Polynomial C) • A + (Polynomial.X : Polynomial C) • A -
            ((Polynomial.X : Polynomial C) • A) * ((Polynomial.X : Polynomial C) • A) := by
            simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
            abel
      _ = 1 - ((Polynomial.X : Polynomial C) ^ 2) • N.map Polynomial.C := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hmap_mul]
            abel
  rw [hprod]
  let φ : Polynomial C →+* Polynomial C :=
    (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial C)).toRingHom
  have hcomp : ∀ P : Polynomial C, P.comp (Polynomial.X ^ 2) = φ P := fun P ↦ by
    rw [Polynomial.comp_eq_aeval]
    rfl
  rw [hcomp, reverseCharpoly, φ.map_det]
  congr 1
  refine Matrix.ext fun p q ↦ ?_
  by_cases hpq : p = q
  · subst hpq
    simp [φ, RingHom.mapMatrix_apply, Matrix.map_apply]
  · simp [φ, hpq, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Exact determinant of the pure transpose involution `asaiPlusMat ⟨1, 1, 1⟩`:
equals $(-1)^{\binom{n}{2}}$ from the $\binom{n}{2}$ transposition $2$-cycles. -/
theorem det_asaiPlusMat_one_one_one (n : ℕ) (C : Type*) [CommRing C] :
    (asaiPlusMat (⟨1, 1, 1⟩ : ResGLLGroup n C)).det = (-1 : C) ^ n.choose 2 := by
  have heq : asaiPlusMat (⟨1, 1, 1⟩ : ResGLLGroup n C) =
      antiDiagProdMat (0 : C) (fun _ ↦ (1 : C)) (fun _ ↦ (1 : C)) := by
    ext p q
    simp [antiDiagProdMat, Matrix.one_apply]
  rw [heq, det_antiDiagProdMat]
  simp [card_offDiagPairs]

/-- General determinant formula for `asaiPlusMat ⟨g₁, g₂, 1⟩` over any commutative ring $C$:
$\det(\mathrm{Asai}^+(g_1, g_2, 1)) = (-1)^{\binom{n}{2}} (\det g_1)^n (\det g_2)^n$. -/
theorem det_asaiPlusMat_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (asaiPlusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C)).det =
      (-1 : C) ^ n.choose 2 * (g₁.val.det ^ n * g₂.val.det ^ n) := by
  rw [coset_decomp_gal_one, asaiPlusMat_mul, Matrix.det_mul]
  rw [asaiPlusMat_gal_zero, Matrix.det_kronecker, Fintype.card_fin]
  rw [det_asaiPlusMat_one_one_one, mul_comm]

/-- General determinant formula for `asaiMinusMat ⟨g₁, g₂, 1⟩`:
$\det(\mathrm{Asai}^-(g_1, g_2, 1)) = (-1)^{n^2} (-1)^{\binom{n}{2}} (\det g_1)^n (\det g_2)^n$. -/
theorem det_asaiMinusMat_gal_one {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) C) :
    (asaiMinusMat (⟨g₁, g₂, 1⟩ : ResGLLGroup n C)).det =
      (-1 : C) ^ (n ^ 2) * ((-1 : C) ^ n.choose 2 * (g₁.val.det ^ n * g₂.val.det ^ n)) := by
  rw [asaiMinusMat_gal_one, Matrix.det_neg, Fintype.card_prod, Fintype.card_fin, ← sq]
  rw [det_asaiPlusMat_gal_one]

/-! ### 3. Representation Equivalence Obstruction & Characteristic-$2$ Sharpness -/

/-- Two representations of `ResGLLGroup n C` on `Matrix (Fin n) (Fin n) C` are equivalent
(`IsEquivLGroupRep`) if there exists a $C$-linear automorphism $\Phi$ intertwining all group
elements. -/
def IsEquivLGroupRep {n : ℕ} {C : Type*} [CommRing C]
    (ρ₁ ρ₂ : ResGLLGroup n C →* (Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C)) :
    Prop :=
  ∃ Φ : Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C,
    ∀ w : ResGLLGroup n C, ∀ X : Matrix (Fin n) (Fin n) C, Φ (ρ₁ w X) = ρ₂ w (Φ X)

/-- Any intertwining $C$-linear equivalence preserves the matrix trace of every $L$-group
element. -/
theorem trace_eq_of_isEquivLGroupRep {n : ℕ} {C : Type*} [CommRing C]
    {ρ₁ ρ₂ : ResGLLGroup n C →* (Matrix (Fin n) (Fin n) C ≃ₗ[C] Matrix (Fin n) (Fin n) C)}
    (h : IsEquivLGroupRep ρ₁ ρ₂) (w : ResGLLGroup n C) :
    Matrix.trace (matEndAlgEquiv n C (ρ₁ w).toLinearMap) =
      Matrix.trace (matEndAlgEquiv n C (ρ₂ w).toLinearMap) := by
  rcases h with ⟨Φ, hΦ⟩
  let P := matEndAlgEquiv n C Φ.toLinearMap
  let Pinv := matEndAlgEquiv n C Φ.symm.toLinearMap
  let M₁ := matEndAlgEquiv n C (ρ₁ w).toLinearMap
  let M₂ := matEndAlgEquiv n C (ρ₂ w).toLinearMap
  have hPinvP : Pinv * P = 1 := by
    change matEndAlgEquiv n C Φ.symm.toLinearMap * matEndAlgEquiv n C Φ.toLinearMap = 1
    rw [← map_mul]
    have hid : Φ.symm.toLinearMap * Φ.toLinearMap = 1 := by
      ext X i j
      exact congrArg (fun Y ↦ Y i j) (Φ.symm_apply_apply X)
    rw [hid, map_one]
  have hPPinv : P * Pinv = 1 := by
    change matEndAlgEquiv n C Φ.toLinearMap * matEndAlgEquiv n C Φ.symm.toLinearMap = 1
    rw [← map_mul]
    have hid : Φ.toLinearMap * Φ.symm.toLinearMap = 1 := by
      ext X i j
      exact congrArg (fun Y ↦ Y i j) (Φ.apply_symm_apply X)
    rw [hid, map_one]
  have hinter : P * M₁ = M₂ * P := by
    change matEndAlgEquiv n C Φ.toLinearMap * matEndAlgEquiv n C (ρ₁ w).toLinearMap =
      matEndAlgEquiv n C (ρ₂ w).toLinearMap * matEndAlgEquiv n C Φ.toLinearMap
    rw [← map_mul, ← map_mul]
    congr 1
    ext X i j
    exact congrArg (fun Y ↦ Y i j) (hΦ w X)
  have hconj : M₁ = Pinv * M₂ * P := by
    calc
      M₁ = 1 * M₁ := (Matrix.one_mul M₁).symm
      _ = (Pinv * P) * M₁ := by rw [hPinvP]
      _ = Pinv * (P * M₁) := Matrix.mul_assoc Pinv P M₁
      _ = Pinv * (M₂ * P) := by rw [hinter]
      _ = Pinv * M₂ * P := (Matrix.mul_assoc Pinv M₂ P).symm
  change Matrix.trace M₁ = Matrix.trace M₂
  rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul]

/-- General trace obstruction: whenever $(2 : C) \cdot n \ne 0$, $\mathrm{Asai}^+$ and
$\mathrm{Asai}^-$ are **not** equivalent representations of `ResGLLGroup n C`. -/
theorem not_isEquivLGroupRep_asaiPlus_asaiMinus_of_two_mul_natCast_ne_zero
    {n : ℕ} {C : Type*} [CommRing C] (hne : (2 : C) * (n : C) ≠ 0) :
    ¬ IsEquivLGroupRep (asaiPlusRep n C) (asaiMinusRep n C) := by
  intro heq
  have htr := trace_eq_of_isEquivLGroupRep heq (⟨1, 1, 1⟩ : ResGLLGroup n C)
  rw [matEndAlgEquiv_asaiPlusRep, matEndAlgEquiv_asaiMinusRep] at htr
  rw [trace_asaiPlusMat_gal_one, trace_asaiMinusMat_gal_one] at htr
  simp only [Units.val_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] at htr
  apply hne
  calc
    (2 : C) * (n : C) = (n : C) + (n : C) := two_mul (n : C)
    _ = -(n : C) + (n : C) := by rw [← htr]
    _ = 0 := neg_add_cancel (n : C)

/-- Over any characteristic-zero commutative ring $C$ and any $n \ge 1$, $\mathrm{Asai}^+$ and
$\mathrm{Asai}^-$ are non-isomorphic representations of `ResGLLGroup n C`. -/
theorem not_isEquivLGroupRep_asaiPlus_asaiMinus_of_charZero
    {n : ℕ} (hn : 1 ≤ n) (C : Type*) [CommRing C] [CharZero C] :
    ¬ IsEquivLGroupRep (asaiPlusRep n C) (asaiMinusRep n C) := by
  apply not_isEquivLGroupRep_asaiPlus_asaiMinus_of_two_mul_natCast_ne_zero
  have hcast : (2 : C) * (n : C) = ((2 * n : ℕ) : C) := by norm_cast
  rw [hcast]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- **Sharpness counterexample over $\mathbb{Q}$**: for every $n \ge 1$, $\mathrm{Asai}^+$ and
$\mathrm{Asai}^-$ have identical restrictions to the index-$2$ Weil subgroup `weilSubgroup n ℚ`,
yet they are **not** equivalent representations of `ResGLLGroup n ℚ` (at `⟨1, 1, 1⟩`,
`trace(Asai⁺) = n` while `trace(Asai⁻) = -n ≠ n`). -/
theorem not_isEquivLGroupRep_asaiPlus_asaiMinus_rat {n : ℕ} (hn : 1 ≤ n) :
    (asaiMinusRep n ℚ).comp (weilSubgroup n ℚ).subtype =
        (asaiPlusRep n ℚ).comp (weilSubgroup n ℚ).subtype ∧
      Matrix.trace (asaiPlusMat (⟨1, 1, 1⟩ : ResGLLGroup n ℚ)) = (n : ℚ) ∧
      Matrix.trace (asaiMinusMat (⟨1, 1, 1⟩ : ResGLLGroup n ℚ)) = -(n : ℚ) ∧
      ¬ IsEquivLGroupRep (asaiPlusRep n ℚ) (asaiMinusRep n ℚ) := by
  refine ⟨asaiMinusRep_restrict_weilSubgroup n ℚ, ?_, ?_,
    not_isEquivLGroupRep_asaiPlus_asaiMinus_of_charZero hn ℚ⟩
  · simp
  · simp

/-- **Characteristic-$2$ sharpness witness**: over `ZMod 2` (where $2 = 0$, so $+1 = -1$),
`asaiPlusRep` and `asaiMinusRep` coincide identically for every $n$, showing that the
characteristic assumption $2 \ne 0$ in `not_isEquivLGroupRep_asaiPlus_asaiMinus_of_charZero`
cannot be dropped. -/
theorem asaiPlusRep_eq_asaiMinusRep_zmod_two (n : ℕ) :
    asaiPlusRep n (ZMod 2) = asaiMinusRep n (ZMod 2) := by
  ext w X i j
  rcases gal_eq_zero_or_one w with h0 | h1
  · rw [asaiMinusRep_eq_asaiPlusRep_of_gal_zero h0]
  · rcases w with ⟨g₁, g₂, ε⟩
    simp only at h1
    subst h1
    simp only [asaiPlusRep_apply_gal_one, asaiMinusRep_apply_gal_one, Matrix.neg_apply]
    have hval : ∀ x : ZMod 2, -x = x := fun x ↦ by
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc
        -x = -x + (2 : ZMod 2) * x := by rw [h2, zero_mul, add_zero]
        _ = x := by ring
    exact (hval _).symm

theorem isEquivLGroupRep_asaiPlus_asaiMinus_zmod_two (n : ℕ) :
    IsEquivLGroupRep (asaiPlusRep n (ZMod 2)) (asaiMinusRep n (ZMod 2)) := by
  refine ⟨LinearEquiv.refl (ZMod 2) _, fun w X ↦ ?_⟩
  rw [asaiPlusRep_eq_asaiMinusRep_zmod_two]
  rfl

/-- Factor-swap automorphism `(g₁, g₂, ε) ↦ (g₂, g₁, ε)` of `ResGLLGroup n C`. -/
def factorSwapLGroupHom (n : ℕ) (C : Type*) [CommRing C] :
    ResGLLGroup n C →* ResGLLGroup n C where
  toFun w := ⟨w.rightGL, w.leftGL, w.gal⟩
  map_one' := rfl
  map_mul' w₁ w₂ := by
    rcases w₁ with ⟨g₁, g₂, ε₁⟩
    rcases w₂ with ⟨h₁, h₂, ε₂⟩
    rcases TwistedTensorRep.gal_eq_zero_or_one (⟨g₁, g₂, ε₁⟩ : ResGLLGroup n C) with h0 | h1
    · change ε₁ = 0 at h0
      subst h0
      simp
    · change ε₁ = 1 at h1
      subst h1
      simp

/-- Characteristic-zero equivalence witness: over $\mathbb{Q}$, matrix transposition intertwines
`asaiPlusRep n ℚ` with `(asaiPlusRep n ℚ).comp (factorSwapLGroupHom n ℚ)`. -/
theorem isEquivLGroupRep_asaiPlus_factorSwap_rat (n : ℕ) :
    IsEquivLGroupRep (asaiPlusRep n ℚ) ((asaiPlusRep n ℚ).comp (factorSwapLGroupHom n ℚ)) := by
  refine ⟨TwistedTensorRep.transposeLinearEquiv n ℚ, fun w X ↦ ?_⟩
  rcases w with ⟨g₁, g₂, ε⟩
  simp only [MonoidHom.comp_apply, factorSwapLGroupHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rcases TwistedTensorRep.gal_eq_zero_or_one (⟨g₁, g₂, ε⟩ : ResGLLGroup n ℚ) with h0 | h1
  · change ε = 0 at h0
    subst h0
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · change ε = 1 at h1
    subst h1
    simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-! ### 4. Concrete Non-Vacuity Evaluations for $n = 1, 2, 3$ over $\mathbb{Z}$ and $\mathbb{Q}$ -/

/-- Non-vacuity evaluation for $n = 1$ over $\mathbb{Q}$ at diagonal units $\beta_0 = 2,
\gamma_0 = 3$: `trace(Asai⁺) = 6`, `trace(Asai⁻) = -6`, and reverse characteristic polynomials
$1 - 6 X$ and $1 + 6 X$. -/
theorem eval_n1_diag_rat :
    let β : Fin 1 → ℚˣ := fun _ ↦ Units.mk0 2 (by norm_num)
    let γ : Fin 1 → ℚˣ := fun _ ↦ Units.mk0 3 (by norm_num)
    let w : ResGLLGroup 1 ℚ := ⟨diagGL β, diagGL γ, 1⟩
    Matrix.trace (asaiPlusMat w) = 6 ∧
      Matrix.trace (asaiMinusMat w) = -6 ∧
      reverseCharpoly (asaiPlusMat w) = 1 - Polynomial.C 6 * Polynomial.X ∧
      reverseCharpoly (asaiMinusMat w) = 1 + Polynomial.C 6 * Polynomial.X := by
  dsimp only
  have hoff : offDiagPairs 1 = ∅ := by
    ext ⟨i, j⟩
    simp [Fin.eq_zero i, Fin.eq_zero j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trace_asaiPlusMat_gal_one, val_diagGL, val_diagGL, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_one]
    norm_num
  · rw [trace_asaiMinusMat_gal_one, val_diagGL, val_diagGL, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_one]
    norm_num
  · rw [reverseCharpoly_def, det_one_sub_X_smul_asaiPlusMat_diag, hoff]
    simp only [Finset.prod_empty, mul_one, Fin.prod_univ_one, Units.val_mk0]
    norm_num
  · rw [reverseCharpoly_def, det_one_sub_X_smul_asaiMinusMat_diag, hoff]
    simp only [Finset.prod_empty, mul_one, Fin.prod_univ_one, Units.val_mk0]
    norm_num

/-- Explicit unipotent shear element $\begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Z})$. -/
def shearGL2Z : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of ![![1, 2], ![0, 1]]
  inv := Matrix.of ![![1, -2], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · decide
      · decide
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · decide
      · decide

@[simp]
theorem val_shearGL2Z : shearGL2Z.val = Matrix.of ![![1, 2], ![0, 1]] := rfl

@[simp]
theorem inv_shearGL2Z : (shearGL2Z⁻¹).val = Matrix.of ![![1, -2], ![0, 1]] := rfl

/-- Concrete $n = 2$ evaluations over $\mathbb{Z}$ on the $4 \times 4$ matrices `asaiPlusMat` and
`asaiMinusMat`: traces, determinants, off-diagonal shear swap entry, and non-commutativity in
`ResGLLGroup 2 ℤ`. -/
theorem eval_n2_int_shear_and_swap :
    let wSwap : ResGLLGroup 2 ℤ := ⟨1, 1, 1⟩
    let wShear : ResGLLGroup 2 ℤ := ⟨shearGL2Z, 1, 0⟩
    Matrix.trace (asaiPlusMat wSwap) = 2 ∧
      Matrix.trace (asaiMinusMat wSwap) = -2 ∧
      (asaiPlusMat wSwap).det = -1 ∧
      (asaiMinusMat wSwap).det = -1 ∧
      asaiPlusMat (⟨shearGL2Z, 1, 1⟩ : ResGLLGroup 2 ℤ) (0, 0) (0, 1) = 2 ∧
      wSwap * wShear ≠ wShear * wSwap := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [det_asaiPlusMat_one_one_one]
    decide
  · rw [det_asaiMinusMat_gal_one]
    norm_num
  · simp [shearGL2Z]
  · intro hcomm
    have hleft := congrArg (fun w ↦ w.leftGL.val 0 1) hcomm
    simp [shearGL2Z] at hleft

/-- Concrete $n = 2$ evaluation over $\mathbb{Q}$ at diagonal Satake parameters
$\beta = (2, 3)$ and $\gamma = (5, 7)$: traces $\pm 31$, determinant $-44100$, and exact degree-$4$
reverse characteristic polynomials $(1 \mp 10 X)(1 \mp 21 X)(1 - 210 X^2)$. -/
theorem eval_n2_diag_rat :
    let β : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
    let γ : Fin 2 → ℚˣ := ![Units.mk0 5 (by norm_num), Units.mk0 7 (by norm_num)]
    let w : ResGLLGroup 2 ℚ := ⟨diagGL β, diagGL γ, 1⟩
    Matrix.trace (asaiPlusMat w) = 31 ∧
      Matrix.trace (asaiMinusMat w) = -31 ∧
      (asaiPlusMat w).det = -44100 ∧
      reverseCharpoly (asaiPlusMat w) =
        (1 - Polynomial.C 10 * Polynomial.X) * (1 - Polynomial.C 21 * Polynomial.X) *
          (1 - Polynomial.C 210 * Polynomial.X ^ 2) ∧
      reverseCharpoly (asaiMinusMat w) =
        (1 + Polynomial.C 10 * Polynomial.X) * (1 + Polynomial.C 21 * Polynomial.X) *
          (1 - Polynomial.C 210 * Polynomial.X ^ 2) := by
  dsimp only
  have hoff2 : offDiagPairs 2 = {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · decide
      · decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [trace_asaiPlusMat_gal_one, val_diagGL, val_diagGL, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  · rw [trace_asaiMinusMat_gal_one, val_diagGL, val_diagGL, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  · rw [det_asaiPlusMat_gal_one]
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  · rw [reverseCharpoly_def, det_one_sub_X_smul_asaiPlusMat_diag, hoff2, Fin.prod_univ_two]
    simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0]
    norm_num
  · rw [reverseCharpoly_def, det_one_sub_X_smul_asaiMinusMat_diag, hoff2, Fin.prod_univ_two]
    simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0]
    norm_num

/-- Concrete $n = 3$ evaluation over $\mathbb{Z}$ and $\mathbb{Q}$: at $n = 3$, the $9 \times 9$
swap matrices `asaiPlusMat ⟨1, 1, 1⟩` and `asaiMinusMat ⟨1, 1, 1⟩` have traces $3$ and $-3$ AND
opposite determinants $-1$ and $+1$ (since $n^2 = 9$ is odd while $\binom{3}{2} = 3$), and at
diagonal parameters $\beta = (1, 2, 3), \gamma = (1, 1, 2)$ over $\mathbb{Q}$ the trace is $9$. -/
theorem eval_n3_int_and_rat :
    let β : Fin 3 → ℚˣ :=
      ![Units.mk0 1 (by norm_num), Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
    let γ : Fin 3 → ℚˣ :=
      ![Units.mk0 1 (by norm_num), Units.mk0 1 (by norm_num), Units.mk0 2 (by norm_num)]
    Matrix.trace (asaiPlusMat (⟨1, 1, 1⟩ : ResGLLGroup 3 ℤ)) = 3 ∧
      Matrix.trace (asaiMinusMat (⟨1, 1, 1⟩ : ResGLLGroup 3 ℤ)) = -3 ∧
      (asaiPlusMat (⟨1, 1, 1⟩ : ResGLLGroup 3 ℤ)).det = -1 ∧
      (asaiMinusMat (⟨1, 1, 1⟩ : ResGLLGroup 3 ℤ)).det = 1 ∧
      (offDiagPairs 3).card = 3 ∧
      Matrix.trace (asaiPlusMat (⟨diagGL β, diagGL γ, 1⟩ : ResGLLGroup 3 ℚ)) = 9 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [det_asaiPlusMat_one_one_one]
    decide
  · rw [det_asaiMinusMat_gal_one]
    norm_num
  · rw [card_offDiagPairs]
    decide
  · rw [trace_asaiPlusMat_gal_one, val_diagGL, val_diagGL, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num

end AsaiTensorFactorization.AsaiCharPoly

end
