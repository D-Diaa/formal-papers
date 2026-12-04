module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.SignRegularity.SignVariations

/-!
# Gantmacher–Krein Variation-Diminishing Theorem for Totally Positive Matrices

This module proves Gantmacher–Krein's variation-diminishing theorem for strictly totally positive
real matrices `K : Matrix (Fin d) (Fin r) ℝ` and nonzero vectors `g : Fin r → ℝ`, established
under standard Lean axioms from block sign-partitions (`Matrix.exists_signBlockPartition`), the
Cauchy–Binet minor formula (`Matrix.det_submatrix_mul_eq_sum_powersetCard`), and multilinear
column expansion of determinants:

- `Matrix.IsTotallyPositive.strictSignChanges_mulVec_le`: if `K *ᵥ g` strictly alternates in sign
  along `s + 1` strictly increasing row indices `a : Fin (s + 1) → Fin d`, then
  `s ≤ Matrix.weakSignChanges g`.
- `Matrix.IsTotallyPositive.weakSignChanges_mulVec_le`: `Matrix.weakSignChanges (K *ᵥ g) ≤
  Matrix.weakSignChanges g` for every strictly totally positive real matrix `K` and nonzero
  vector `g`.
- `Matrix.IsTotallyPositive.exists_variationDiminishing_witness`: explicit `2 × 2`
  exponential-kernel witness realizing the variation-diminishing inequality.

## Main declarations

- `Matrix.IsTotallyPositive.strictSignChanges_mulVec_le`: lower bound on `Matrix.weakSignChanges g`
  from a strictly alternating subsequence of `K *ᵥ g`.
- `Matrix.IsTotallyPositive.weakSignChanges_mulVec_le`: Gantmacher–Krein variation-diminishing
  inequality `Matrix.weakSignChanges (K *ᵥ g) ≤ Matrix.weakSignChanges g`.
- `Matrix.IsTotallyPositive.exists_variationDiminishing_witness`: non-vacuity witness on
  `Matrix (Fin 2) (Fin 2) ℝ` built from `Matrix.isTotallyPositive_exp_mul`.
-/

namespace Matrix

public section

section VariationDiminishing

private def inBlock {m r : ℕ} (p : Fin (m + 2) → ℕ) (b : Fin (m + 1)) (k : Fin r) : Prop :=
  p b.castSucc ≤ k.1 ∧ k.1 < p b.succ

private lemma inBlock_disjoint {m r : ℕ} {p : Fin (m + 2) → ℕ} (hp : StrictMono p)
    {b₁ b₂ : Fin (m + 1)} {k : Fin r} (h₁ : inBlock p b₁ k) (h₂ : inBlock p b₂ k) :
    b₁ = b₂ := by
  rcases h₁ with ⟨h₁_lo, h₁_hi⟩
  rcases h₂ with ⟨h₂_lo, h₂_hi⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : p b₁.succ ≤ p b₂.castSucc := hp.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    omega
  · have hle : p b₂.succ ≤ p b₁.castSucc := hp.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    omega

private lemma inBlock_strictMono_k {m r : ℕ} {p : Fin (m + 2) → ℕ} (hp : StrictMono p)
    {b₁ b₂ : Fin (m + 1)} {k₁ k₂ : Fin r} (h₁ : inBlock p b₁ k₁) (h₂ : inBlock p b₂ k₂)
    (hb : b₁ < b₂) : k₁ < k₂ := by
  rcases h₁ with ⟨_, h₁_hi⟩
  rcases h₂ with ⟨h₂_lo, _⟩
  have hle : p b₁.succ ≤ p b₂.castSucc := hp.monotone (Fin.succ_le_castSucc_iff.mpr hb)
  exact Fin.lt_def.mpr (by omega)

private lemma exists_inBlock {m r : ℕ} {p : Fin (m + 2) → ℕ}
    (hp0 : p 0 = 0) (hplast : p (Fin.last (m + 1)) = r) (k : Fin r) :
    ∃ b : Fin (m + 1), inBlock p b k := by
  let S : Finset (Fin (m + 2)) := Finset.univ.filter fun i ↦ p i ≤ k.1
  have h0S : (0 : Fin (m + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  let imax : Fin (m + 2) := S.max' ⟨0, h0S⟩
  have himax_le : p imax ≤ k.1 := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  rcases Fin.eq_castSucc_or_eq_last imax with ⟨b, hb⟩ | hlast
  · rw [hb] at himax_le
    refine ⟨b, himax_le, ?_⟩
    by_contra hnot
    have hsucc_mem : b.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hle : b.succ ≤ imax := Finset.le_max' S b.succ hsucc_mem
    rw [hb] at hle
    exact not_lt_of_ge hle Fin.castSucc_lt_succ
  · rw [hlast, hplast] at himax_le
    omega

private noncomputable def blockWeightMatrix {m r : ℕ} (σ : ℤˣ) (p : Fin (m + 2) → ℕ)
    (g : Fin r → ℝ) : Matrix (Fin r) (Fin (m + 1)) ℝ :=
  Matrix.of fun k b ↦
    if p b.castSucc ≤ k.1 ∧ k.1 < p b.succ then (σ : ℝ) * (-1 : ℝ) ^ b.1 * g k else 0

private lemma blockWeightMatrix_apply_of_inBlock {m r : ℕ} (σ : ℤˣ) {p : Fin (m + 2) → ℕ}
    (g : Fin r → ℝ) {b : Fin (m + 1)} {k : Fin r} (hk : inBlock p b k) :
    blockWeightMatrix σ p g k b = (σ : ℝ) * (-1 : ℝ) ^ b.1 * g k := by
  simp only [blockWeightMatrix, Matrix.of_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

private lemma blockWeightMatrix_apply_of_not_inBlock {m r : ℕ} (σ : ℤˣ) {p : Fin (m + 2) → ℕ}
    (g : Fin r → ℝ) {b : Fin (m + 1)} {k : Fin r} (hk : ¬ inBlock p b k) :
    blockWeightMatrix σ p g k b = 0 := by
  simp only [blockWeightMatrix, Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

private lemma blockWeightMatrix_nonneg {m r : ℕ} {σ : ℤˣ} {p : Fin (m + 2) → ℕ}
    {g : Fin r → ℝ} (hsign : ∀ b : Fin (m + 1), ∀ k : Fin r,
      inBlock p b k → 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b.1 * g k)
    (k : Fin r) (b : Fin (m + 1)) : 0 ≤ blockWeightMatrix σ p g k b := by
  by_cases hk : inBlock p b k
  · rw [blockWeightMatrix_apply_of_inBlock σ g hk]
    exact hsign b k hk
  · rw [blockWeightMatrix_apply_of_not_inBlock σ g hk]

private lemma blockWeightMatrix_pos_of_ne_zero {m r : ℕ} {σ : ℤˣ} {p : Fin (m + 2) → ℕ}
    {g : Fin r → ℝ} {b : Fin (m + 1)} {k : Fin r} (hk : inBlock p b k)
    (hsign : 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b.1 * g k) (hne : g k ≠ 0) :
    0 < blockWeightMatrix σ p g k b := by
  rw [blockWeightMatrix_apply_of_inBlock σ g hk]
  refine lt_of_le_of_ne hsign (Ne.symm ?_)
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))) hne
  exact_mod_cast Units.ne_zero σ

private lemma unitsInt_cast_mul_self (σ : ℤˣ) : (σ : ℝ) * (σ : ℝ) = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma blockWeightMatrix_mulVec {m r : ℕ} (σ : ℤˣ) {p : Fin (m + 2) → ℕ}
    (hp : StrictMono p) (hp0 : p 0 = 0) (hplast : p (Fin.last (m + 1)) = r) (g : Fin r → ℝ) :
    blockWeightMatrix σ p g *ᵥ (fun b : Fin (m + 1) ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1) = g := by
  ext k
  obtain ⟨b₀, hb₀⟩ := exists_inBlock hp0 hplast k
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single b₀]
  · rw [blockWeightMatrix_apply_of_inBlock σ g hb₀]
    calc ((σ : ℝ) * (-1 : ℝ) ^ b₀.1 * g k) * ((σ : ℝ) * (-1 : ℝ) ^ b₀.1)
        = ((σ : ℝ) * (σ : ℝ)) * ((-1 : ℝ) ^ b₀.1 * (-1 : ℝ) ^ b₀.1) * g k := by ring
      _ = g k := by rw [unitsInt_cast_mul_self, neg_one_pow_mul_self, one_mul, one_mul]
  · intro b _ hb
    have hnot : ¬ inBlock p b k := fun h ↦ hb (inBlock_disjoint hp h hb₀)
    rw [blockWeightMatrix_apply_of_not_inBlock σ g hnot, zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ b₀)).elim

private lemma strictMono_fin_self_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    f = id := by
  ext j
  have hge : j ≤ f j := hf.id_le j
  have hrev : StrictMono (Fin.rev ∘ f ∘ Fin.rev) := fun a b hab ↦
    Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
  have hle_rev := hrev.id_le (Fin.rev j)
  simp only [Function.comp_apply, Fin.rev_rev] at hle_rev
  exact le_antisymm (Fin.rev_le_rev.mp hle_rev) hge

private lemma det_blockWeightMatrix_submatrix_nonneg {m r k : ℕ} {σ : ℤˣ}
    {p : Fin (m + 2) → ℕ} (hp : StrictMono p) {g : Fin r → ℝ}
    (hsign : ∀ b : Fin (m + 1), ∀ j : Fin r,
      inBlock p b j → 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b.1 * g j)
    {c : Fin k → Fin r} (hc : StrictMono c)
    {cols : Fin k → Fin (m + 1)} (hcols : StrictMono cols) :
    0 ≤ ((blockWeightMatrix σ p g).submatrix c cols).det := by
  let M : Matrix (Fin k) (Fin k) ℝ := (blockWeightMatrix σ p g).submatrix c cols
  change 0 ≤ M.det
  by_cases hall : ∀ j : Fin k, inBlock p (cols j) (c j)
  · have hdiag : M = Matrix.diagonal (fun j ↦ M j j) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Matrix.diagonal_apply_ne _ hij]
        have hnot : ¬ inBlock p (cols j) (c i) := fun h ↦
          hij (hcols.injective (inBlock_disjoint hp (hall i) h))
        simpa [M] using blockWeightMatrix_apply_of_not_inBlock σ g hnot
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_nonneg fun j _ ↦ blockWeightMatrix_nonneg hsign (c j) (cols j)
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hzero_col : ∃ j : Fin k, ∀ i : Fin k, M i j = 0 := by
      by_contra hno
      push Not at hno
      choose f hf using hno
      have hf_in : ∀ j : Fin k, inBlock p (cols j) (c (f j)) := fun j ↦ by
        by_contra hnot
        exact hf j (blockWeightMatrix_apply_of_not_inBlock σ g hnot)
      have hf_mono : StrictMono f := fun j₁ j₂ hj ↦
        hc.lt_iff_lt.mp (inBlock_strictMono_k hp (hf_in j₁) (hf_in j₂) (hcols hj))
      have hfid := strictMono_fin_self_eq_id hf_mono
      have hj₀_in := hf_in j₀
      rw [hfid] at hj₀_in
      exact hj₀ hj₀_in
    obtain ⟨j, hj⟩ := hzero_col
    rw [Matrix.det_eq_zero_of_column_eq_zero j hj]

private lemma det_blockWeightMatrix_submatrix_pos_of_witness {m r k : ℕ} {σ : ℤˣ}
    {p : Fin (m + 2) → ℕ} (hp : StrictMono p) {g : Fin r → ℝ}
    (hsign : ∀ b : Fin (m + 1), ∀ j : Fin r,
      inBlock p b j → 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b.1 * g j)
    {k₀ : Fin (m + 1) → Fin r} (hk₀ : ∀ b : Fin (m + 1), inBlock p b (k₀ b) ∧ g (k₀ b) ≠ 0)
    {cols : Fin k → Fin (m + 1)} (hcols : StrictMono cols) :
    0 < ((blockWeightMatrix σ p g).submatrix (k₀ ∘ cols) cols).det := by
  let M : Matrix (Fin k) (Fin k) ℝ := (blockWeightMatrix σ p g).submatrix (k₀ ∘ cols) cols
  change 0 < M.det
  have hall : ∀ j : Fin k, inBlock p (cols j) ((k₀ ∘ cols) j) := fun j ↦ (hk₀ (cols j)).1
  have hdiag : M = Matrix.diagonal (fun j ↦ M j j) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.diagonal_apply_ne _ hij]
      have hnot : ¬ inBlock p (cols j) ((k₀ ∘ cols) i) := fun h ↦
        hij (hcols.injective (inBlock_disjoint hp (hall i) h))
      simpa [M] using blockWeightMatrix_apply_of_not_inBlock σ g hnot
  rw [hdiag, Matrix.det_diagonal]
  refine Finset.prod_pos fun j _ ↦ ?_
  exact blockWeightMatrix_pos_of_ne_zero (hall j) (hsign (cols j) _ (hall j)) (hk₀ (cols j)).2

private lemma isTotallyPositive_submatrix_mul_blockWeightMatrix {d r m : ℕ}
    {K : Matrix (Fin d) (Fin r) ℝ} (hK : K.IsTotallyPositive)
    {a : Fin (m + 1) → Fin d} (ha : StrictMono a)
    {σ : ℤˣ} {p : Fin (m + 2) → ℕ} (hp : StrictMono p) {g : Fin r → ℝ}
    (hsign : ∀ b : Fin (m + 1), ∀ j : Fin r,
      inBlock p b j → 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b.1 * g j)
    {k₀ : Fin (m + 1) → Fin r} (hk₀ : ∀ b : Fin (m + 1), inBlock p b (k₀ b) ∧ g (k₀ b) ≠ 0) :
    ((K.submatrix a id) * blockWeightMatrix σ p g).IsTotallyPositive := by
  intro k rows cols hrows hcols
  rw [Matrix.det_submatrix_mul_eq_sum_powersetCard]
  have hnonneg : ∀ s ∈ (Finset.univ : Finset {s : Finset (Fin r) // s.card = k}),
      0 ≤ ((K.submatrix a id).submatrix rows (s.1.orderEmbOfFin s.2)).det *
        ((blockWeightMatrix σ p g).submatrix (s.1.orderEmbOfFin s.2) cols).det := by
    intro s _
    have hK_minor : 0 < ((K.submatrix a id).submatrix rows (s.1.orderEmbOfFin s.2)).det := by
      simpa [Matrix.submatrix_submatrix] using
        hK (ha.comp hrows) (s.1.orderEmbOfFin s.2).strictMono
    exact mul_nonneg hK_minor.le
      (det_blockWeightMatrix_submatrix_nonneg hp hsign (s.1.orderEmbOfFin s.2).strictMono hcols)
  have hk₀_cols_mono : StrictMono (k₀ ∘ cols) := fun j₁ j₂ hj ↦
    inBlock_strictMono_k hp (hk₀ (cols j₁)).1 (hk₀ (cols j₂)).1 (hcols hj)
  let emb : Fin k ↪ Fin r := ⟨k₀ ∘ cols, hk₀_cols_mono.injective⟩
  let s₀ : {s : Finset (Fin r) // s.card = k} := ⟨Finset.univ.map emb, by simp⟩
  have hemb_eq : s₀.1.orderEmbOfFin s₀.2 = k₀ ∘ cols := by
    refine (s₀.1.orderEmbOfFin s₀.2).strictMono.eq_of_range_eq hk₀_cols_mono ?_
    ext x
    simp [s₀, emb, Finset.range_orderEmbOfFin]
  refine Finset.sum_pos' hnonneg ⟨s₀, Finset.mem_univ s₀, ?_⟩
  have hK_s₀ : 0 < ((K.submatrix a id).submatrix rows (s₀.1.orderEmbOfFin s₀.2)).det := by
    simpa [Matrix.submatrix_submatrix] using
      hK (ha.comp hrows) (s₀.1.orderEmbOfFin s₀.2).strictMono
  have hW_s₀ : 0 < ((blockWeightMatrix σ p g).submatrix (s₀.1.orderEmbOfFin s₀.2) cols).det := by
    rw [hemb_eq]
    exact det_blockWeightMatrix_submatrix_pos_of_witness hp hsign hk₀ hcols
  exact mul_pos hK_s₀ hW_s₀

private lemma sum_alt_mul_det_submatrix_eq {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : Fin (m + 1) → ℝ) :
    ∑ u : Fin (m + 1), (-1 : ℝ) ^ (u : ℕ) * (B *ᵥ v) u *
      (B.submatrix u.succAbove Fin.succ).det = v 0 * B.det := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := B.updateCol 0 (B *ᵥ v)
  have hcol_sum : M = B.updateCol 0 (fun u ↦ ∑ b, v b • B u b) := by
    simp only [M]
    congr 1
    ext u
    simp [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
  have hdet1 : M.det = v 0 * B.det := by
    rw [hcol_sum, Matrix.det_updateCol_sum, smul_eq_mul]
  have hdet2 : M.det = ∑ u : Fin (m + 1), (-1 : ℝ) ^ (u : ℕ) * (B *ᵥ v) u *
      (B.submatrix u.succAbove Fin.succ).det := by
    rw [Matrix.det_succ_column_zero M]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hM0 : M u 0 = (B *ᵥ v) u := Matrix.updateCol_self
    have hMsub : M.submatrix u.succAbove Fin.succ = B.submatrix u.succAbove Fin.succ := by
      ext i j
      simp [M, Matrix.updateCol_ne, Fin.succ_ne_zero]
    rw [hM0, hMsub]
  exact hdet2.symm.trans hdet1

private lemma signed_unit_mul_pos_of_alt {d r m : ℕ} {K : Matrix (Fin d) (Fin r) ℝ}
    (hK : K.IsTotallyPositive) {g : Fin r → ℝ} {a' : Fin (m + 1) → Fin d} (ha' : StrictMono a')
    {σ : ℤˣ} {p : Fin (m + 2) → ℕ} (hp : StrictMono p) (hp0 : p 0 = 0)
    (hplast : p (Fin.last (m + 1)) = r)
    (hsign : ∀ b : Fin (m + 1), ∀ j : Fin r,
      inBlock p b j → 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b.1 * g j)
    {k₀ : Fin (m + 1) → Fin r} (hk₀ : ∀ b : Fin (m + 1), inBlock p b (k₀ b) ∧ g (k₀ b) ≠ 0)
    {α : ℝ} (halt : ∀ u : Fin (m + 1), 0 < (-1 : ℝ) ^ (u : ℕ) * α * (K *ᵥ g) (a' u)) :
    0 < α * (σ : ℝ) := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (K.submatrix a' id) * blockWeightMatrix σ p g
  have hB_tp : B.IsTotallyPositive :=
    isTotallyPositive_submatrix_mul_blockWeightMatrix hK ha' hp hsign hk₀
  let v : Fin (m + 1) → ℝ := fun b ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1
  have hBv : B *ᵥ v = fun u ↦ (K *ᵥ g) (a' u) := by
    rw [← Matrix.mulVec_mulVec, blockWeightMatrix_mulVec σ hp hp0 hplast g]
    ext u
    simp [Matrix.mulVec, dotProduct]
  have hid := sum_alt_mul_det_submatrix_eq B v
  rw [hBv] at hid
  have hv0 : v 0 = (σ : ℝ) := by simp [v]
  rw [hv0] at hid
  have hsum_pos : 0 < ∑ u : Fin (m + 1),
      α * ((-1 : ℝ) ^ (u : ℕ) * (K *ᵥ g) (a' u) * (B.submatrix u.succAbove Fin.succ).det) := by
    refine Finset.sum_pos (fun u _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩
    have hc : 0 < (B.submatrix u.succAbove Fin.succ).det :=
      hB_tp u.strictMono_succAbove Fin.strictMono_succ
    have hterm : α * ((-1 : ℝ) ^ (u : ℕ) * (K *ᵥ g) (a' u) *
        (B.submatrix u.succAbove Fin.succ).det) =
        ((-1 : ℝ) ^ (u : ℕ) * α * (K *ᵥ g) (a' u)) *
          (B.submatrix u.succAbove Fin.succ).det := by ring
    rw [hterm]
    exact mul_pos (halt u) hc
  rw [← Finset.mul_sum, hid] at hsum_pos
  have hmul : 0 < (α * (σ : ℝ)) * B.det := by linarith
  exact pos_of_mul_pos_left hmul hB_tp.det_pos.le

private lemma strictSignChanges_mulVec_le_aux {d r s m : ℕ}
    {K : Matrix (Fin d) (Fin r) ℝ} (hK : K.IsTotallyPositive)
    {g : Fin r → ℝ} (hg : g ≠ 0) (hm : Matrix.weakSignChanges g = m)
    {a : Fin (s + 1) → Fin d} (ha : StrictMono a)
    {η : ℝ} (halt : ∀ u : Fin (s + 1), 0 < (-1 : ℝ) ^ (u : ℕ) * η * (K *ᵥ g) (a u)) :
    s ≤ m := by
  by_contra hlt
  push Not at hlt
  have hex := Matrix.exists_signBlockPartition hg
  rw [hm] at hex
  obtain ⟨σ, p, _, hp_mono, hp0, hplast, hp_sign, hp_nz⟩ := hex
  choose k₀ hk₀_ge hk₀_lt hk₀_ne using hp_nz
  have hk₀ : ∀ b : Fin (m + 1), inBlock p b (k₀ b) ∧ g (k₀ b) ≠ 0 :=
    fun b ↦ ⟨⟨hk₀_ge b, hk₀_lt b⟩, hk₀_ne b⟩
  let a₁ : Fin (m + 1) → Fin d := fun u ↦ a ⟨u.1, by omega⟩
  have ha₁ : StrictMono a₁ := fun u v huv ↦ ha (Fin.lt_def.mpr huv)
  have hpos₁ : 0 < η * (σ : ℝ) :=
    signed_unit_mul_pos_of_alt hK ha₁ hp_mono hp0 hplast (fun b j h ↦ hp_sign b j h.1 h.2) hk₀
      fun u ↦ halt ⟨u.1, by omega⟩
  let a₂ : Fin (m + 1) → Fin d := fun u ↦ a ⟨u.1 + 1, by omega⟩
  have ha₂ : StrictMono a₂ := fun u v huv ↦ ha (Fin.lt_def.mpr (by dsimp; omega))
  have hpos₂ : 0 < (-η) * (σ : ℝ) :=
    signed_unit_mul_pos_of_alt hK ha₂ hp_mono hp0 hplast (fun b j h ↦ hp_sign b j h.1 h.2) hk₀
      fun u ↦ by
      have hu := halt ⟨u.1 + 1, by omega⟩
      have hpow : (-1 : ℝ) ^ (u : ℕ) * (-η) * (K *ᵥ g) (a₂ u) =
          (-1 : ℝ) ^ (u.1 + 1) * η * (K *ᵥ g) (a ⟨u.1 + 1, by omega⟩) := by
        simp only [a₂, pow_succ]
        ring
      rwa [hpow]
  linarith

/-- **Gantmacher–Krein variation-diminishing theorem (alternating-subsequence form)**: if
`K : Matrix (Fin d) (Fin r) ℝ` is strictly totally positive, `g : Fin r → ℝ` is nonzero, and
`K *ᵥ g` strictly alternates in sign along `s + 1` strictly increasing row indices
`a : Fin (s + 1) → Fin d`, then `s ≤ Matrix.weakSignChanges g`. -/
theorem IsTotallyPositive.strictSignChanges_mulVec_le {d r s : ℕ}
    {K : Matrix (Fin d) (Fin r) ℝ} (hK : K.IsTotallyPositive)
    {g : Fin r → ℝ} (hg : g ≠ 0)
    {a : Fin (s + 1) → Fin d} (ha : StrictMono a)
    {η : ℝ} (hη : η ≠ 0)
    (halt : ∀ u : Fin (s + 1), 0 < (-1 : ℝ) ^ (u : ℕ) * η * (K *ᵥ g) (a u)) :
    s ≤ Matrix.weakSignChanges g := by
  have _ := hη
  exact strictSignChanges_mulVec_le_aux hK hg rfl ha halt

/-- **Gantmacher–Krein variation-diminishing theorem**: for any strictly totally positive real
matrix `K : Matrix (Fin d) (Fin r) ℝ` and nonzero vector `g : Fin r → ℝ`,
`Matrix.weakSignChanges (K *ᵥ g) ≤ Matrix.weakSignChanges g`. -/
theorem IsTotallyPositive.weakSignChanges_mulVec_le {d r : ℕ}
    {K : Matrix (Fin d) (Fin r) ℝ} (hK : K.IsTotallyPositive)
    {g : Fin r → ℝ} (hg : g ≠ 0) :
    Matrix.weakSignChanges (K *ᵥ g) ≤ Matrix.weakSignChanges g := by
  by_cases hKg : K *ᵥ g = 0
  · simp [hKg]
  · obtain ⟨a, θ, ha, halt⟩ :=
      (Matrix.le_weakSignChanges_iff_exists_strictMono hKg
        (Matrix.weakSignChanges (K *ᵥ g))).mp le_rfl
    have hθ : (θ : ℝ) ≠ 0 := by exact_mod_cast Units.ne_zero θ
    refine hK.strictSignChanges_mulVec_le hg ha hθ fun u ↦ ?_
    have hu := halt u
    have hcomm : (-1 : ℝ) ^ (u : ℕ) * (θ : ℝ) * (K *ᵥ g) (a u) =
        (θ : ℝ) * (-1 : ℝ) ^ (u : ℕ) * (K *ᵥ g) (a u) := by ring
    rwa [hcomm]

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: the exponential kernel
`(exp (i * j))_{i, j < 2}` is strictly totally positive and diminishes weak sign changes on
`![1, -1]`. -/
theorem IsTotallyPositive.exists_variationDiminishing_witness :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ),
      K.IsTotallyPositive ∧ g ≠ 0 ∧ Matrix.weakSignChanges (K *ᵥ g) ≤ Matrix.weakSignChanges g := by
  let x : Fin 2 → ℝ := fun i ↦ (i.1 : ℝ)
  have hx : StrictMono x := fun i j hij ↦ Nat.cast_lt.mpr hij
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ Real.exp (x i * x j)
  have hK : K.IsTotallyPositive := Matrix.isTotallyPositive_exp_mul hx hx
  let g : Fin 2 → ℝ := ![1, -1]
  have hg : g ≠ 0 := fun h ↦ by simpa [g] using congr_fun h 0
  exact ⟨K, g, hK, hg, hK.weakSignChanges_mulVec_le hg⟩

end VariationDiminishing

end

end Matrix
