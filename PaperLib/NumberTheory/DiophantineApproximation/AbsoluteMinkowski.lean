/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.ExteriorSquare
public import PaperLib.NumberTheory.DiophantineApproximation.PlaneMinkowski

/-!
# Absolute Minkowski Theorem for Twisted Heights

Establishes Roy–Thunder's Absolute Minkowski Theorem for twisted heights on arbitrary
`k`-dimensional subspaces `V ⊆ K^n`, via exterior-square induction from the 2-dimensional
Cramer reduction and twisted second vector in `PlaneMinkowski` and the exterior-square
infrastructure in `ExteriorSquare`:

1. `twistedSubspaceDet_wedge_le`:
   `twistedSubspaceDet (wedgeForms L) (wedgeWeights c) Q (V.map (wedgeMap x₀))` is bounded by
   `2 ^ k * twistedHeight L c Q x₀ ^ (k - 1) * twistedSubspaceDet L c Q V`.
2. `exists_basis_twistedHeight_prod_le`:
   for any `k`-dimensional subspace `V ⊆ K^n` (`1 ≤ k`), there exist a finite extension `E / K`
   and `k` linearly independent vectors `v : Fin k → Fin n → E` in `liftSubmodule K E V` with
   `∏ j, twistedHeight (liftForms K E L) (liftWeights K E c) Q (v j) ≤
      absMinkowskiConst k * twistedSubspaceDet L c Q V`.
3. `exists_twistedHeight_le_of_finrank`:
   first minimum bound `(absMinkowskiConst k * twistedSubspaceDet L c Q V) ^ (1 / k)`.
-/

public section

noncomputable section

open Module Set Set.powersetCard TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField
open NumberField NumberField.InfinitePlace
open IsDedekindDomain
open scoped NumberField Matrix

namespace NumberField

universe u

private theorem finite_range_of_out_eq {α β : Type*} {S : Finset α} {f : α → β} {f₀ : β}
    (hf : ∀ v ∉ S, f v = f₀) : (Set.range f).Finite := by
  refine ((S.finite_toSet.image f).insert f₀).subset ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ S
  · exact Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩
  · left
    exact hf v hv

/-! ### Determinant bound for the image `V.map (wedgeMap x₀)` -/

section WedgeDetBound

/-- Multilinearity expansion of `det (α r * A r s - β r * B r s)` into `2^k` determinants. -/
private theorem det_sub_rows {K : Type*} [Field K] {k : ℕ}
    (α β : Fin k → K) (A B : Matrix (Fin k) (Fin k) K) :
    (Matrix.of fun r s ↦ α r * A r s - β r * B r s).det =
      ∑ t : Finset (Fin k),
        (∏ r : Fin k, if r ∈ t then α r else -β r) *
        (Matrix.of fun r s ↦ if r ∈ t then A r s else B r s).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hrow (τ : Equiv.Perm (Fin k)) :
      ∏ r : Fin k, (α r * A r (τ r) - β r * B r (τ r)) =
        ∑ t : Finset (Fin k),
          (∏ r : Fin k, if r ∈ t then α r else -β r) *
          (∏ r : Fin k, if r ∈ t then A r (τ r) else B r (τ r)) := by
    have h1 : ∏ r : Fin k, (α r * A r (τ r) - β r * B r (τ r)) =
        ∏ r ∈ (Finset.univ : Finset (Fin k)), (α r * A r (τ r) + (-β r) * B r (τ r)) := by
      refine Finset.prod_congr rfl fun r _ ↦ by ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsplit (f g : Fin k → K) :
        (∏ r ∈ t, f r) * (∏ r ∈ Finset.univ \ t, g r) =
          ∏ r : Fin k, if r ∈ t then f r else g r := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ t)
        (fun r ↦ if r ∈ t then f r else g r)]
      congr 1
      · refine Finset.prod_congr (by ext r; simp) fun r hr ↦ ?_
        rw [Finset.mem_filter] at hr; simp [hr.2]
      · refine Finset.prod_congr (by ext r; simp) fun r hr ↦ ?_
        rw [Finset.mem_filter] at hr; simp [hr.2]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    calc (∏ x ∈ t, α x) * (∏ x ∈ t, A x (τ x)) *
            ((∏ x ∈ Finset.univ \ t, -β x) * (∏ x ∈ Finset.univ \ t, B x (τ x)))
        = ((∏ x ∈ t, α x) * (∏ x ∈ Finset.univ \ t, -β x)) *
            ((∏ x ∈ t, A x (τ x)) * (∏ x ∈ Finset.univ \ t, B x (τ x))) := by ring
      _ = _ := by rw [hsplit α (fun r ↦ -β r), hsplit (fun r ↦ A r (τ r)) (fun r ↦ B r (τ r))]
  have hLHS :
      (∑ τ : Equiv.Perm (Fin k),
        Equiv.Perm.sign τ • ∏ r : Fin k, (Matrix.of fun r s ↦ α r * A r s - β r * B r s)ᵀ (τ r) r) =
      ∑ τ : Equiv.Perm (Fin k),
        Equiv.Perm.sign τ • ∏ r : Fin k, (α r * A r (τ r) - β r * B r (τ r)) := rfl
  rw [hLHS]
  simp_rw [hrow, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  ring

/-- Column-pivot elimination identity:
`a₀ * det (U r s - (α r / a₀) * u₀ s) = det (block matrix with top row (a₀, u₀) and col 0 (a₀, α))`.
-/
private theorem det_column_pivot_mul {K : Type*} [Field K] {k : ℕ}
    {a₀ : K} (ha₀ : a₀ ≠ 0) (α u₀ : Fin k → K) (U : Matrix (Fin k) (Fin k) K) :
    a₀ * (Matrix.of fun r s ↦ U r s - (α r / a₀) * u₀ s).det =
      (Matrix.of (Fin.cons (Fin.cons a₀ u₀) (fun r ↦ Fin.cons (α r) (U r)))).det := by
  let L_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
    Matrix.of (Fin.cons (Fin.cons 1 (0 : Fin k → K))
      (fun r ↦ Fin.cons (α r / a₀) ((1 : Matrix (Fin k) (Fin k) K) r)))
  let B_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
    Matrix.of (Fin.cons (Fin.cons a₀ u₀)
      (fun r ↦ Fin.cons 0 (fun s ↦ U r s - (α r / a₀) * u₀ s)))
  have hprod : L_mat * B_mat =
      Matrix.of (Fin.cons (Fin.cons a₀ u₀) (fun r ↦ Fin.cons (α r) (U r))) := by
    ext p q
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun r ↦ ?_) p <;> refine Fin.cases ?_ (fun s ↦ ?_) q
    · simp [L_mat, B_mat]
    · simp [L_mat, B_mat]
    · simp [L_mat, B_mat, div_mul_cancel₀ _ ha₀]
    · simp only [L_mat, B_mat, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; simp [hr'.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hL_det : L_mat.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · have hsub : L_matᵀ.submatrix (0 : Fin (k + 1)).succAbove Fin.succ = 1 := by
        ext r s
        simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.succAbove_zero, L_mat,
          Matrix.of_apply, Fin.cons_succ, Matrix.one_apply]
        rcases eq_or_ne r s with rfl | h
        · simp
        · simp [h, h.symm]
      rw [hsub, Matrix.det_one]
      simp [L_mat]
    · intro i _ hi
      obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp [L_mat]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hB_det : B_mat.det = a₀ * (Matrix.of fun r s ↦ U r s - (α r / a₀) * u₀ s).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · have hsub : B_mat.submatrix (0 : Fin (k + 1)).succAbove Fin.succ =
          Matrix.of (fun r s ↦ U r s - (α r / a₀) * u₀ s) := by
        ext r s
        simp [B_mat, Matrix.submatrix_apply]
      rw [hsub]
      simp [B_mat]
    · intro i _ hi
      obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp [B_mat]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [← hprod, Matrix.det_mul, hL_det, one_mul, hB_det]

/-- Bound on `normAbs v` of an `m × m` determinant of form rows against
`localTwistedSubspaceDet`. -/
private theorem normAbs_det_rows_le_localTwistedSubspaceDet {K : Type*} [Field K] [NumberField K]
    {n m : ℕ} (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ)
    {Q : ℝ} (hQ : 0 < Q) (v : Place K) (b_vec : Fin m → Fin n → K) (f : Fin m → Fin n) :
    normAbs v (Matrix.of fun r j ↦ L v (f r) ⬝ᵥ b_vec j).det * Q ^ (-∑ r : Fin m, c v (f r)) ≤
      localTwistedSubspaceDet L c Q v b_vec := by
  by_cases hf : Function.Injective f
  · let S_f : Finset (Fin n) := Finset.univ.image f
    have hcard : S_f.card = m := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let s_f : powersetCard (Fin n) m := ⟨S_f, hcard⟩
    let e₁ : Fin m ≃ S_f :=
      Equiv.ofBijective (fun r ↦ ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
        ⟨fun r₁ r₂ h ↦ hf (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
           exact ⟨r, rfl⟩⟩
    let e₂ : Fin m ≃ S_f := (Finset.orderIsoOfFin S_f hcard).toEquiv
    let σ : Equiv.Perm (Fin m) := e₁.trans e₂.symm
    have hσ_eq (r : Fin m) : ofFinEmbEquiv.symm s_f (σ r) = f r := by
      rw [ofFinEmbEquiv_symm_apply]
      have h1 : (e₂ (σ r)).val = f r := by
        simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
      simpa [e₂, s_f] using h1
    have hdet_eq : normAbs v (Matrix.of fun r j ↦ L v (f r) ⬝ᵥ b_vec j).det =
        normAbs v (plucker (fun j i ↦ L v i ⬝ᵥ b_vec j) s_f) := by
      let M₀ : Matrix (Fin m) (Fin m) K :=
        Matrix.of fun r j ↦ L v (ofFinEmbEquiv.symm s_f r) ⬝ᵥ b_vec j
      have hsub : (Matrix.of fun r j ↦ L v (f r) ⬝ᵥ b_vec j) = M₀.submatrix σ id := by
        ext r j
        simp [M₀, Matrix.submatrix_apply, hσ_eq]
      rw [hsub, Matrix.det_permute, plucker_apply]
      have hT : (Matrix.of fun j r ↦ L v (ofFinEmbEquiv.symm s_f r) ⬝ᵥ b_vec j) = M₀ᵀ := by
        ext j r; rfl
      rw [hT, Matrix.det_transpose]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
      · rw [hpos]; simp
      · rw [hneg]; simp
    have hsum_eq : ∑ r : Fin m, c v (f r) = ∑ i ∈ s_f.1, c v i := by
      change ∑ r : Fin m, c v (f r) = ∑ i ∈ Finset.univ.image f, c v i
      rw [Finset.sum_image (fun a _ b _ h ↦ hf h)]
    rw [hdet_eq, hsum_eq, localTwistedSubspaceDet_def]
    exact le_ciSup (f := fun s : powersetCard (Fin n) m ↦
      normAbs v (plucker (fun j i ↦ L v i ⬝ᵥ b_vec j) s) * Q ^ (-∑ i ∈ s.1, c v i))
      (Set.finite_range _).bddAbove s_f
  · obtain ⟨r₁, r₂, hfr, hne⟩ := Function.not_injective_iff.mp hf
    have hdet0 : (Matrix.of fun r j ↦ L v (f r) ⬝ᵥ b_vec j).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext j; simp [hfr])
    rw [hdet0, map_zero, zero_mul]
    exact localTwistedSubspaceDet_nonneg L c hQ.le v b_vec

/-- **Exterior-Square Subspace Determinant Bound**:
for a `(k + 1)`-dimensional subspace `V ⊆ K^n` (`1 ≤ k`) and a nonzero `x₀ ∈ V`,
`twistedSubspaceDet (wedgeForms L) (wedgeWeights c) Q (V.map (wedgeMap x₀))` is at most
`2 ^ k * twistedHeight L c Q x₀ ^ (k - 1) * twistedSubspaceDet L c Q V`. -/
theorem twistedSubspaceDet_wedge_le {K : Type u} [Field K] [NumberField K]
    {n k : ℕ} (hk : 1 ≤ k) {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) {V : Submodule K (Fin n → K)}
    (hV : Module.finrank K V = k + 1) {x₀ : Fin n → K} (hx₀V : x₀ ∈ V) (hx₀_ne : x₀ ≠ 0) :
    twistedSubspaceDet (wedgeForms L) (wedgeWeights c) Q (V.map (wedgeMap x₀)) ≤
      (2 : ℝ) ^ k * twistedHeight L c Q x₀ ^ (k - 1) * twistedSubspaceDet L c Q V := by
  classical
  -- Extend `x₀` to a basis `Fin.cons x₀ y` of `V`; then `wedgeMap x₀ ∘ y` is a basis of `V.map`.
  let x₀V : V := ⟨x₀, hx₀V⟩
  have hx₀V_ne : x₀V ≠ 0 := fun h ↦ hx₀_ne (congrArg Subtype.val h)
  let L₀ : Submodule K V := Submodule.span K ({x₀V} : Set V)
  obtain ⟨U, hU_compl⟩ := Submodule.exists_isCompl L₀
  have hL₀_rank : Module.finrank K L₀ = 1 := finrank_span_singleton hx₀V_ne
  have hU_rank : Module.finrank K U = k := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L₀ U
    rw [hU_compl.sup_eq_top, hU_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hV,
      hL₀_rank] at hadd
    omega
  let u : Module.Basis (Fin k) K U := Module.finBasisOfFinrankEq K U hU_rank
  let y : Fin k → Fin n → K := fun j ↦ ((u j : V) : Fin n → K)
  let b_vec : Fin (k + 1) → V := Fin.cons x₀V (fun j ↦ (u j : V))
  have hb_li : LinearIndependent K b_vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [b_vec, Fin.cons_zero, Fin.cons_succ] at hg
    have hmem_L₀ : g 0 • x₀V ∈ L₀ :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hmem_U : ∑ j : Fin k, g j.succ • (u j : V) ∈ U :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (u j).2
    have hneg_mem : g 0 • x₀V ∈ U := by
      have h1 : g 0 • x₀V = -(∑ j : Fin k, g j.succ • (u j : V)) := eq_neg_of_add_eq_zero_left hg
      rw [h1]; exact Submodule.neg_mem _ hmem_U
    have h0_eq : g 0 • x₀V = 0 := by
      have : g 0 • x₀V ∈ L₀ ⊓ U := ⟨hmem_L₀, hneg_mem⟩
      rw [hU_compl.inf_eq_bot] at this
      exact this
    have hg0 : g 0 = 0 := (smul_eq_zero.mp h0_eq).resolve_right hx₀V_ne
    have hsum0 : ∑ j : Fin k, g j.succ • u j = 0 := by
      apply Subtype.ext
      simpa [hg0] using hg
    have hgj : ∀ j : Fin k, g j.succ = 0 :=
      Fintype.linearIndependent_iff.mp u.linearIndependent _ hsum0
    intro r
    exact Fin.cases hg0 hgj r
  let b : Module.Basis (Fin (k + 1)) K V :=
    Module.Basis.mk hb_li (hb_li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hV])).ge
  have hb_coe : (fun j : Fin (k + 1) ↦ (b j : Fin n → K)) = Fin.cons x₀ y := by
    ext j r
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [b, b_vec, x₀V, y]
  -- Build a basis `bw` of `V.map (wedgeMap x₀)` from `wedgeMap x₀ (y j)`.
  let bw_vec : Fin k → V.map (wedgeMap x₀) :=
    fun j ↦ ⟨wedgeMap x₀ (y j), ⟨y j, (u j : V).2, rfl⟩⟩
  have hbw_li : LinearIndependent K bw_vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval : wedgeMap x₀ (∑ j : Fin k, g j • y j) = 0 := by
      rw [map_sum]
      simpa [bw_vec, map_smul] using congrArg Subtype.val hg
    have hmem_span : ∑ j : Fin k, g j • y j ∈ Submodule.span K ({x₀} : Set (Fin n → K)) := by
      rw [← ker_wedgeMap hx₀_ne]; exact hval
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hV_eq : ∑ j : Fin k, g j • (u j : V) = t • x₀V := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      simpa [y, x₀V] using ht.symm
    have hmem_inf : ∑ j : Fin k, g j • (u j : V) ∈ L₀ ⊓ U :=
      ⟨hV_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
       Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (u j).2⟩
    rw [hU_compl.inf_eq_bot] at hmem_inf
    have hsum0 : ∑ j : Fin k, g j • u j = 0 := Subtype.ext (by simpa using hmem_inf)
    exact Fintype.linearIndependent_iff.mp u.linearIndependent g hsum0
  have hbw_span : ⊤ ≤ Submodule.span K (Set.range bw_vec) := by
    rintro ⟨w, ⟨z, hzV, rfl⟩⟩ _
    have hz_eq := b.sum_repr ⟨z, hzV⟩
    rw [Fin.sum_univ_succ] at hz_eq
    have hz_val : z = b.repr ⟨z, hzV⟩ 0 • x₀ + ∑ j : Fin k, b.repr ⟨z, hzV⟩ j.succ • y j := by
      have h := congrArg Subtype.val hz_eq
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sum] at h
      have hb0 : (b 0 : Fin n → K) = x₀ := congrFun hb_coe 0
      have hbj (j : Fin k) : (b j.succ : Fin n → K) = y j := congrFun hb_coe j.succ
      simpa [hb0, hbj] using h.symm
    have hw_val : wedgeMap x₀ z =
        ∑ j : Fin k, b.repr ⟨z, hzV⟩ j.succ • (bw_vec j : Fin (pairDim n) → K) := by
      conv_lhs => rw [hz_val]
      rw [map_add, map_smul, wedgeMap_self, smul_zero, zero_add, map_sum]
      simp [bw_vec, map_smul]
    have hw_eq : (⟨wedgeMap x₀ z, ⟨z, hzV, rfl⟩⟩ : V.map (wedgeMap x₀)) =
        ∑ j : Fin k, b.repr ⟨z, hzV⟩ j.succ • bw_vec j := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa using hw_val
    rw [hw_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bw : Module.Basis (Fin k) K (V.map (wedgeMap x₀)) := Module.Basis.mk hbw_li hbw_span
  have hbw_coe (j : Fin k) : (bw j : Fin (pairDim n) → K) = wedgeMap x₀ (y j) := by
    simp [bw, bw_vec]
  -- Nonemptiness of index types `Fin n` and `powersetCard (Fin (pairDim n)) k`.
  have hn_pos : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    subst h0'
    exact hx₀_ne (Subsingleton.elim x₀ 0)
  have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hne_pc_k : Nonempty (powersetCard (Fin (pairDim n)) k) := by
    have hle : k ≤ pairDim n := by
      calc k = Module.finrank K (V.map (wedgeMap x₀)) := by
            rw [finrank_eq_card_basis bw, Fintype.card_fin]
        _ ≤ Module.finrank K (Fin (pairDim n) → K) := Submodule.finrank_le _
        _ = pairDim n := by simp
    obtain ⟨S_k, _, hcard_k⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (pairDim n)))) (by simpa using hle)
    exact ⟨⟨S_k, hcard_k⟩⟩
  -- Local bound at each place `v : Place K`.
  have hloc (v : Place K) :
      localTwistedSubspaceDet (wedgeForms L) (wedgeWeights c) Q v
          (fun j ↦ (bw j : Fin (pairDim n) → K)) ≤
        placeArchFactor ((2 : ℝ) ^ k) v *
          twistedLocalHeight L c Q v x₀ ^ (k - 1) *
          localTwistedSubspaceDet L c Q v (fun j ↦ (b j : Fin n → K)) := by
    have hH_pos : 0 < twistedLocalHeight L c Q v x₀ := twistedLocalHeight_pos hQ (hL v) hx₀_ne
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ normAbs v (L v i ⬝ᵥ x₀) * Q ^ (-c v i))
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    let a₀ : K := L v i₀ ⬝ᵥ x₀
    have ha₀_eq : normAbs v a₀ * Q ^ (-c v i₀) = twistedLocalHeight L c Q v x₀ := by
      rw [twistedLocalHeight_def]
      exact le_antisymm
        (le_ciSup (f := fun i : Fin n ↦ normAbs v (L v i ⬝ᵥ x₀) * Q ^ (-c v i))
          (Set.finite_range _).bddAbove i₀)
        (ciSup_le fun i ↦ hi₀_max i (Finset.mem_univ i))
    have ha₀_ne : a₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at ha₀_eq
      exact hH_pos.ne' ha₀_eq.symm
    rw [localTwistedSubspaceDet_def]
    refine ciSup_le fun s ↦ ?_
    let a : Fin k → Fin (pairDim n) := fun r ↦ ofFinEmbEquiv.symm s r
    let p : Fin k → Fin n := fun r ↦ pairIdx n (a r) 0
    let q : Fin k → Fin n := fun r ↦ pairIdx n (a r) 1
    let R : Fin n → Fin k → K := fun i j ↦ L v i ⬝ᵥ y j - ((L v i ⬝ᵥ x₀) / a₀) * (L v i₀ ⬝ᵥ y j)
    let M : Matrix (Fin k) (Fin k) K :=
      Matrix.of fun r j ↦ (L v (p r) ⬝ᵥ x₀) * R (q r) j - (L v (q r) ⬝ᵥ x₀) * R (p r) j
    have hpl_eq : plucker (fun j a' ↦ wedgeForms L v a' ⬝ᵥ (bw j : Fin (pairDim n) → K)) s =
        M.det := by
      rw [plucker_apply, ← Matrix.det_transpose]
      congr 1
      ext r j
      simp only [Matrix.transpose_apply, Matrix.of_apply, hbw_coe,
        wedgeForms_dotProduct_wedgeMap, M, R, a, p, q]
      ring
    have hsum_w : ∑ a' ∈ s.1, wedgeWeights c v a' = ∑ r : Fin k, (c v (p r) + c v (q r)) := by
      rw [← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm]
      simp only [wedgeWeights_apply, a, p, q]
    -- Expand `a₀ * M.det` into `2^k` `(k + 1) × (k + 1)` determinants via `det_sub_rows` + pivot.
    let idx_t (t : Finset (Fin k)) (r : Fin k) : Fin n := if r ∈ t then q r else p r
    let oth_t (t : Finset (Fin k)) (r : Fin k) : Fin n := if r ∈ t then p r else q r
    let coeff_t (t : Finset (Fin k)) : K :=
      ∏ r : Fin k, if r ∈ t then L v (p r) ⬝ᵥ x₀ else -(L v (q r) ⬝ᵥ x₀)
    let Mbig (t : Finset (Fin k)) : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      Matrix.of fun r' j' ↦
        L v (Fin.cons (α := fun _ ↦ Fin n) i₀ (idx_t t) r') ⬝ᵥ (b j' : Fin n → K)
    have hMbig_det (t : Finset (Fin k)) :
        a₀ * (Matrix.of fun r j ↦ if r ∈ t then R (q r) j else R (p r) j).det = (Mbig t).det := by
      have h1 : (Matrix.of fun r j ↦ if r ∈ t then R (q r) j else R (p r) j) =
          Matrix.of fun r j ↦
            L v (idx_t t r) ⬝ᵥ y j - ((L v (idx_t t r) ⬝ᵥ x₀) / a₀) * (L v i₀ ⬝ᵥ y j) := by
        ext r j
        by_cases hr : r ∈ t <;> simp [idx_t, hr, R]
      rw [h1, det_column_pivot_mul ha₀_ne (fun r ↦ L v (idx_t t r) ⬝ᵥ x₀)
        (fun j ↦ L v i₀ ⬝ᵥ y j) (fun r j ↦ L v (idx_t t r) ⬝ᵥ y j)]
      congr 1
      ext r' j'
      refine Fin.cases ?_ (fun r ↦ ?_) r' <;> refine Fin.cases ?_ (fun j ↦ ?_) j'
      · simp [Mbig, congrFun hb_coe 0, a₀]
      · simp [Mbig, congrFun hb_coe j.succ]
      · simp [Mbig, congrFun hb_coe 0]
      · simp [Mbig, congrFun hb_coe j.succ]
    have haM_eq : a₀ * M.det = ∑ t : Finset (Fin k), coeff_t t * (Mbig t).det := by
      dsimp only [M]
      rw [det_sub_rows (fun r ↦ L v (p r) ⬝ᵥ x₀) (fun r ↦ L v (q r) ⬝ᵥ x₀)
        (fun r j ↦ R (q r) j) (fun r j ↦ R (p r) j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← hMbig_det t]
      simp only [coeff_t]
      ring
    -- Apply `normAbs_sum_le` over the `2^k` terms and multiply by the weight factor.
    have hbound_mul :
        twistedLocalHeight L c Q v x₀ *
          (normAbs v M.det * Q ^ (-∑ r : Fin k, (c v (p r) + c v (q r)))) ≤
        placeArchFactor ((2 : ℝ) ^ k) v *
          twistedLocalHeight L c Q v x₀ ^ k *
          localTwistedSubspaceDet L c Q v (fun j ↦ (b j : Fin n → K)) := by
      have hLHS :
          twistedLocalHeight L c Q v x₀ *
            (normAbs v M.det * Q ^ (-∑ r : Fin k, (c v (p r) + c v (q r)))) =
          normAbs v (a₀ * M.det) * Q ^ (-c v i₀ + -∑ r : Fin k, (c v (p r) + c v (q r))) := by
        rw [← ha₀_eq, map_mul, Real.rpow_add hQ]
        ring
      rw [hLHS, haM_eq]
      have hsum := normAbs_sum_le v (Finset.univ : Finset (Finset (Fin k)))
        (fun t ↦ coeff_t t * (Mbig t).det)
      have hcard_pow : ((Finset.univ : Finset (Finset (Fin k))).card : ℝ) = (2 : ℝ) ^ k := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      rw [hcard_pow, max_eq_right h1_le_2k] at hsum
      have hQp : 0 < Q ^ (-c v i₀ + -∑ r : Fin k, (c v (p r) + c v (q r))) :=
        Real.rpow_pos_of_pos hQ _
      refine (mul_le_mul_of_nonneg_right hsum hQp.le).trans ?_
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (placeArchFactor_nonneg (by positivity) v)
      have _ : Nonempty ↥(Finset.univ : Finset (Finset (Fin k))) := ⟨⟨∅, Finset.mem_univ _⟩⟩
      rw [← le_div_iff₀ hQp]
      refine ciSup_le fun ⟨t, _⟩ ↦ (le_div_iff₀ hQp).mpr ?_
      have hsum_split :
          -c v i₀ + -∑ r : Fin k, (c v (p r) + c v (q r)) =
          (∑ r : Fin k, -c v (oth_t t r)) +
            (-∑ r' : Fin (k + 1), c v (Fin.cons (α := fun _ ↦ Fin n) i₀ (idx_t t) r')) := by
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        have hpair : ∑ r : Fin k, (c v (p r) + c v (q r)) =
            (∑ r : Fin k, c v (oth_t t r)) + ∑ r : Fin k, c v (idx_t t r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr : r ∈ t <;> simp [oth_t, idx_t, hr, add_comm]
        rw [hpair, Finset.sum_neg_distrib]
        ring
      have hterm_eq :
          normAbs v (coeff_t t * (Mbig t).det) *
            Q ^ (-c v i₀ + -∑ r : Fin k, (c v (p r) + c v (q r))) =
          (∏ r : Fin k, normAbs v (L v (oth_t t r) ⬝ᵥ x₀) * Q ^ (-c v (oth_t t r))) *
          (normAbs v (Mbig t).det *
            Q ^ (-∑ r' : Fin (k + 1), c v (Fin.cons (α := fun _ ↦ Fin n) i₀ (idx_t t) r'))) := by
        rw [hsum_split, Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, map_mul, map_prod,
          Finset.prod_mul_distrib]
        have hprod_eq :
            (∏ r : Fin k, normAbs v (if r ∈ t then L v (p r) ⬝ᵥ x₀ else -(L v (q r) ⬝ᵥ x₀))) =
            ∏ r : Fin k, normAbs v (L v (oth_t t r) ⬝ᵥ x₀) := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          by_cases hr : r ∈ t <;> simp [oth_t, hr]
        rw [hprod_eq]
        ring
      rw [hterm_eq]
      have hprod_le :
          ∏ r : Fin k, normAbs v (L v (oth_t t r) ⬝ᵥ x₀) * Q ^ (-c v (oth_t t r)) ≤
          twistedLocalHeight L c Q v x₀ ^ k := by
        calc _ ≤ ∏ _r : Fin k, twistedLocalHeight L c Q v x₀ := by
              refine Finset.prod_le_prod₀
                (fun r _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
                fun r _ ↦ ?_
              rw [twistedLocalHeight_def]
              exact le_ciSup (f := fun i : Fin n ↦ normAbs v (L v i ⬝ᵥ x₀) * Q ^ (-c v i))
                (Set.finite_range _).bddAbove (oth_t t r)
          _ = twistedLocalHeight L c Q v x₀ ^ k := by simp
      have hdet_le := normAbs_det_rows_le_localTwistedSubspaceDet L c hQ v
        (fun j' ↦ (b j' : Fin n → K)) (Fin.cons i₀ (idx_t t))
      exact mul_le_mul hprod_le hdet_le
        (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
        (pow_nonneg hH_pos.le k)
    rw [hpl_eq, hsum_w]
    have hpow_split : twistedLocalHeight L c Q v x₀ ^ k =
        twistedLocalHeight L c Q v x₀ * twistedLocalHeight L c Q v x₀ ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow_split] at hbound_mul
    have hmul_le :
        twistedLocalHeight L c Q v x₀ *
          (normAbs v M.det * Q ^ (-∑ r : Fin k, (c v (p r) + c v (q r)))) ≤
        twistedLocalHeight L c Q v x₀ *
          (placeArchFactor ((2 : ℝ) ^ k) v *
            twistedLocalHeight L c Q v x₀ ^ (k - 1) *
            localTwistedSubspaceDet L c Q v (fun j ↦ (b j : Fin n → K))) := by
      linarith
    exact le_of_mul_le_mul_left hmul_le hH_pos
  -- Multiply the local bounds over all places `v : Place K`.
  rw [twistedSubspaceDet_eq_of_basis (wedgeForms L) (wedgeWeights c) Q bw,
    twistedSubspaceDet_eq_of_basis L c Q b, twistedHeight_of_ne_zero hx₀_ne]
  have hfin_bw :
      Function.HasFiniteMulSupport
        (fun v : Place K ↦
          localTwistedSubspaceDet (wedgeForms L) (wedgeWeights c) Q v
            (fun j ↦ (bw j : Fin (pairDim n) → K))) :=
    hasFiniteMulSupport_localTwistedSubspaceDet (S := S)
      (fun v hv ↦ wedgeForms_out hLout hv) (fun v hv ↦ wedgeWeights_out hcout hv) Q
      (bw.linearIndependent.map' (V.map (wedgeMap x₀)).subtype (V.map (wedgeMap x₀)).ker_subtype)
  have hfin_b :
      Function.HasFiniteMulSupport
        (fun v : Place K ↦ localTwistedSubspaceDet L c Q v (fun j ↦ (b j : Fin n → K))) :=
    hasFiniteMulSupport_localTwistedSubspaceDet (S := S) hLout hcout Q
      (b.linearIndependent.map' V.subtype V.ker_subtype)
  have hfin_x₀ :
      Function.HasFiniteMulSupport (fun v : Place K ↦ twistedLocalHeight L c Q v x₀) :=
    hasFiniteMulSupport_twistedLocalHeight hL
      (finite_range_of_out_eq (f₀ := fun i : Fin n ↦ Pi.single i (1 : K)) fun v hv ↦ by
        rw [hLout v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
      (hasFiniteSupport_of_out_eq_zero hcout) hx₀_ne
  have hfin_x₀p :
      Function.HasFiniteMulSupport (fun v : Place K ↦ twistedLocalHeight L c Q v x₀ ^ (k - 1)) := by
    refine hfin_x₀.subset fun v hv ↦ ?_
    intro h1
    exact hv (by simp [h1])
  have hfin_arch : Function.HasFiniteMulSupport (placeArchFactor ((2 : ℝ) ^ k) (K := K)) :=
    hasFiniteMulSupport_placeArchFactor _
  have hfin_ax :
      Function.HasFiniteMulSupport
        (fun v : Place K ↦
          placeArchFactor ((2 : ℝ) ^ k) v * twistedLocalHeight L c Q v x₀ ^ (k - 1)) :=
    hfin_arch.mul hfin_x₀p
  calc ∏ᶠ v : Place K,
          localTwistedSubspaceDet (wedgeForms L) (wedgeWeights c) Q v
            (fun j ↦ (bw j : Fin (pairDim n) → K))
      ≤ ∏ᶠ v : Place K,
          (placeArchFactor ((2 : ℝ) ^ k) v * twistedLocalHeight L c Q v x₀ ^ (k - 1)) *
            localTwistedSubspaceDet L c Q v (fun j ↦ (b j : Fin n → K)) :=
        finprod_le_finprod₀ hfin_bw
          (fun v ↦ localTwistedSubspaceDet_nonneg _ _ hQ.le v _)
          (hfin_ax.mul hfin_b) hloc
    _ = (∏ᶠ v : Place K,
            placeArchFactor ((2 : ℝ) ^ k) v * twistedLocalHeight L c Q v x₀ ^ (k - 1)) *
          (∏ᶠ v : Place K, localTwistedSubspaceDet L c Q v (fun j ↦ (b j : Fin n → K))) :=
        finprod_mul_distrib hfin_ax hfin_b
    _ = (∏ᶠ v : Place K, placeArchFactor ((2 : ℝ) ^ k) v) *
          (∏ᶠ v : Place K, twistedLocalHeight L c Q v x₀ ^ (k - 1)) *
          (∏ᶠ v : Place K, localTwistedSubspaceDet L c Q v (fun j ↦ (b j : Fin n → K))) := by
        rw [finprod_mul_distrib hfin_arch hfin_x₀p]
    _ = (2 : ℝ) ^ k * (∏ᶠ v : Place K, twistedLocalHeight L c Q v x₀) ^ (k - 1) *
          (∏ᶠ v : Place K, localTwistedSubspaceDet L c Q v (fun j ↦ (b j : Fin n → K))) := by
        rw [finprod_placeArchFactor_eq (by positivity), finprod_pow hfin_x₀]

end WedgeDetBound

/-! ### Absolute Minkowski Theorem for arbitrary subspaces -/

section AbsoluteMinkowskiMain

/-- Explicit constant in Roy–Thunder's Absolute Minkowski basis theorem:
`absMinkowskiConst 1 = 1` and `absMinkowskiConst (k + 1) = 1600 ^ k * absMinkowskiConst k`. -/
def absMinkowskiConst : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 1 => (1600 : ℝ) ^ k * absMinkowskiConst k

@[simp]
theorem absMinkowskiConst_zero : absMinkowskiConst 0 = 1 := by rfl

@[simp]
theorem absMinkowskiConst_one : absMinkowskiConst 1 = 1 := by rfl

theorem absMinkowskiConst_succ {k : ℕ} (hk : 1 ≤ k) :
    absMinkowskiConst (k + 1) = (1600 : ℝ) ^ k * absMinkowskiConst k := by
  cases k with
  | zero => omega
  | succ m => rfl

theorem absMinkowskiConst_pos (k : ℕ) : 0 < absMinkowskiConst k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      rw [absMinkowskiConst_succ (Nat.succ_pos m)]
      positivity

/-- Helper: sequentially lift `r` 2-planes `P_0, ..., P_{r-1}` containing `x₀` to obtain
a single finite extension `F / E₁` and second vectors `z_0, ..., z_{r-1}` satisfying the
twisted second-vector bound for each plane. -/
private theorem exists_second_vectors_planes {E₁ : Type u} [Field E₁] [NumberField E₁]
    {n k : ℕ} {S₁ : Finset (Place E₁)}
    {L₁ : Place E₁ → Fin n → Fin n → E₁} {c₁ : Place E₁ → Fin n → ℝ}
    (hL₁ : ∀ v, LinearIndependent E₁ (L₁ v))
    (hL₁out : ∀ v ∉ S₁, L₁ v = coordForms E₁ n v) (hc₁out : ∀ v ∉ S₁, c₁ v = 0)
    {Q : ℝ} (hQ : 0 < Q)
    {x₀ : Fin n → E₁} (hx₀_ne : x₀ ≠ 0)
    {P : Fin k → Submodule E₁ (Fin n → E₁)}
    (hP_rank : ∀ j, Module.finrank E₁ (P j) = 2)
    (hx₀P : ∀ j, x₀ ∈ P j)
    (hsq : ∀ j, twistedHeight L₁ c₁ Q x₀ ^ 2 ≤ 400 * twistedSubspaceDet L₁ c₁ Q (P j))
    (r : ℕ) (hr : r ≤ k) :
    ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (_ : Algebra E₁ F)
      (z : Fin r → Fin n → F),
      (∀ j : Fin r, z j ∈ liftSubmodule E₁ F (P ⟨j.1, lt_of_lt_of_le j.2 hr⟩)) ∧
      (∀ j : Fin r, LinearIndependent F ![liftVec E₁ F x₀, z j]) ∧
      ∀ j : Fin r,
        twistedHeight L₁ c₁ Q x₀ *
          twistedHeight (liftForms E₁ F L₁) (liftWeights E₁ F c₁) Q (z j) ≤
        800 * twistedSubspaceDet L₁ c₁ Q (P ⟨j.1, lt_of_lt_of_le j.2 hr⟩) := by
  induction r with
  | zero =>
    exact ⟨E₁, inferInstance, inferInstance, inferInstance, Fin.elim0,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ r ih =>
    obtain ⟨F, _, hNF_F, _, z_prev, hz_mem, hz_li, hz_bd⟩ := ih (Nat.le_of_succ_le hr)
    let j_last : Fin k := ⟨r, hr⟩
    have hP_F_rank : Module.finrank F (liftSubmodule E₁ F (P j_last)) = 2 := by
      rw [finrank_liftSubmodule, hP_rank j_last]
    have hx₀_F_mem : liftVec E₁ F x₀ ∈ liftSubmodule E₁ F (P j_last) :=
      mem_liftSubmodule_of_mem (E := F) (hx₀P j_last)
    have hx₀_F_ne : liftVec E₁ F x₀ ≠ 0 := mt (liftVec_eq_zero_iff x₀).mp hx₀_ne
    have hsq_F :
        twistedHeight (liftForms E₁ F L₁) (liftWeights E₁ F c₁) Q (liftVec E₁ F x₀) ^ 2 ≤
          400 * twistedSubspaceDet (liftForms E₁ F L₁) (liftWeights E₁ F c₁) Q
            (liftSubmodule E₁ F (P j_last)) := by
      rw [twistedHeight_lift hL₁ hL₁out hc₁out hQ x₀,
        twistedSubspaceDet_lift hL₁out hc₁out hQ.le (P j_last)]
      exact hsq j_last
    obtain ⟨F', _, hNF_F', _, z_last, hz_last_mem, hz_last_li, hz_last_bd⟩ :=
      exists_second_vector_of_finrank_two
        (S := liftPlaces (E := F) E₁ S₁) (liftForms_linearIndependent hL₁)
        (fun w hw ↦ liftForms_out hL₁out hw) (fun w hw ↦ liftWeights_out hc₁out hw)
        hQ hP_F_rank hx₀_F_mem hx₀_F_ne hsq_F
    let _ : Algebra E₁ F' := RingHom.toAlgebra ((algebraMap F F').comp (algebraMap E₁ F))
    have _ : IsScalarTower E₁ F F' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hlift_x₀_eq : liftVec F F' (liftVec E₁ F x₀) = liftVec E₁ F' x₀ := by
      ext i; simp [liftVec_apply, IsScalarTower.algebraMap_apply E₁ F F']
    let z : Fin (r + 1) → Fin n → F' :=
      Fin.snoc (fun j : Fin r ↦ liftVec F F' (z_prev j)) z_last
    refine ⟨F', inferInstance, hNF_F', inferInstance, z, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa only [z, Fin.snoc_last, liftSubmodule_liftSubmodule, Fin.val_last] using hz_last_mem
      · dsimp only [z]
        rw [Fin.snoc_castSucc, ← liftSubmodule_liftSubmodule (E := F)]
        exact mem_liftSubmodule_of_mem (E := F') (hz_mem i)
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa only [z, Fin.snoc_last, hlift_x₀_eq] using hz_last_li
      · dsimp only [z]
        rw [Fin.snoc_castSucc, ← hlift_x₀_eq]
        have hli_i := hz_li i
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let U_i : Submodule F (Fin n → F) :=
          Submodule.span F (Set.range ![liftVec E₁ F x₀, z_prev i])
        let b_i : Module.Basis (Fin 2) F U_i := Module.Basis.span hli_i
        have hbi_coe (t : Fin 2) :
            (liftBasis (E := F') b_i t : Fin n → F') =
              ![liftVec F F' (liftVec E₁ F x₀), liftVec F F' (z_prev i)] t := by
          rw [liftBasis_coe]
          have h : liftVec F F' (b_i t : Fin n → F) =
              liftVec F F' (![liftVec E₁ F x₀, z_prev i] t) :=
            congrArg (liftVec F F') (Module.Basis.coe_span_apply hli_i t)
          rw [h]
          fin_cases t <;> rfl
        have hsum : ∑ t : Fin 2, g t • (liftBasis (E := F') b_i t : Fin n → F') = 0 := by
          simpa only [hbi_coe] using hg
        have hli' := (liftBasis (E := F') b_i).linearIndependent.map'
          (liftSubmodule F F' U_i).subtype (liftSubmodule F F' U_i).ker_subtype
        exact Fintype.linearIndependent_iff.mp hli' g hsum
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · dsimp only [z]
        rw [Fin.snoc_last]
        rw [liftForms_liftForms, liftWeights_liftWeights] at hz_last_bd
        rw [twistedHeight_lift hL₁ hL₁out hc₁out hQ x₀,
          twistedSubspaceDet_lift hL₁out hc₁out hQ.le (P j_last)] at hz_last_bd
        simpa only [Fin.val_last] using hz_last_bd
      · dsimp only [z]
        rw [Fin.snoc_castSucc, ← liftForms_liftForms (E := F), ← liftWeights_liftWeights (E := F),
          twistedHeight_lift (S := liftPlaces (E := F) E₁ S₁) (liftForms_linearIndependent hL₁)
            (fun w hw ↦ liftForms_out hL₁out hw) (fun w hw ↦ liftWeights_out hc₁out hw) hQ]
        exact hz_bd i

/-- **Roy–Thunder Absolute Minkowski Basis Theorem for Twisted Heights**:
for any `k`-dimensional subspace `V ⊆ K^n` (`1 ≤ k`), there exist a finite extension `E / K`
(in the same universe) and `k` linearly independent vectors `v : Fin k → Fin n → E` in
`liftSubmodule K E V` whose product of twisted heights is bounded by
`absMinkowskiConst k * twistedSubspaceDet L c Q V`. -/
theorem exists_basis_twistedHeight_prod_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} {S : Finset (Place K)}
      {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
      (_hL : ∀ v, LinearIndependent K (L v))
      (_hLout : ∀ v ∉ S, L v = coordForms K n v) (_hcout : ∀ v ∉ S, c v = 0)
      {Q : ℝ} (_hQ : 0 < Q) {V : Submodule K (Fin n → K)}
      (_hV : Module.finrank K V = k),
      ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
        (v : Fin k → Fin n → E),
        (∀ j, v j ∈ liftSubmodule K E V) ∧
        LinearIndependent E v ∧
        ∏ j : Fin k, twistedHeight (liftForms K E L) (liftWeights K E c) Q (v j) ≤
          absMinkowskiConst k * twistedSubspaceDet L c Q V := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro K _ hNF_K n S L c hL hLout hcout Q hQ V hV
    by_cases hk0 : k = 0
    · -- Base case: `finrank K V = 1`.
      subst hk0
      let b : Module.Basis (Fin 1) K V := Module.finBasisOfFinrankEq K V hV
      let v : Fin 1 → Fin n → K := fun j ↦ (b j : Fin n → K)
      have hv_li : LinearIndependent K v := b.linearIndependent.map' V.subtype V.ker_subtype
      have hspan : Submodule.span K ({v 0} : Set (Fin n → K)) = V := by
        refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b 0).2)) ?_
        intro x hx
        have hx_eq : b.repr ⟨x, hx⟩ 0 • v 0 = x := by
          have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
          rw [Fin.sum_univ_one, Submodule.coe_smul_of_tower] at h
          exact h
        rw [← hx_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      refine ⟨K, inferInstance, hNF_K, inferInstance, v,
        fun j ↦ mem_liftSubmodule_of_mem (E := K) (b j).2, hv_li, ?_⟩
      rw [Fin.prod_univ_one, absMinkowskiConst_one, one_mul]
      have hlift_id :
          twistedHeight (liftForms K K L) (liftWeights K K c) Q (v 0) =
            twistedHeight L c Q (v 0) :=
        twistedHeight_lift hL hLout hcout hQ (v 0)
      rw [hlift_id, ← hspan, twistedSubspaceDet_span_singleton L c Q (hv_li.ne_zero 0)]
    · -- Inductive step: `finrank K V = k + 1` with `1 ≤ k`.
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      obtain ⟨cmin, hcmin_pos, hcmin_le⟩ := exists_twistedHeight_ge_uniform hL hLout hcout hQ
      -- Inner induction on `m : ℕ`: if some `x₀ ∈ liftSubmodule K E V \ {0}` has
      -- `H_E(x₀) < 2 ^ m * cmin`, then the conclusion holds for `V` over `K`.
      have hinner : ∀ (m : ℕ) (E : Type u) [Field E] [NumberField E] [Algebra K E]
          (x₀ : Fin n → E),
          x₀ ∈ liftSubmodule K E V → x₀ ≠ 0 →
          twistedHeight (liftForms K E L) (liftWeights K E c) Q x₀ < (2 : ℝ) ^ m * cmin →
          ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
            (v : Fin (k + 1) → Fin n → F),
            (∀ j, v j ∈ liftSubmodule K F V) ∧
            LinearIndependent F v ∧
            ∏ j : Fin (k + 1), twistedHeight (liftForms K F L) (liftWeights K F c) Q (v j) ≤
              absMinkowskiConst (k + 1) * twistedSubspaceDet L c Q V := by
        intro m
        induction m with
        | zero =>
          intro E _ _ _ x₀ _ hx₀_ne hlt
          rw [pow_zero, one_mul] at hlt
          exact (lt_irrefl _ (hlt.trans_le (hcmin_le E x₀ hx₀_ne))).elim
        | succ m ihm =>
          intro E _ hNF_E _ x₀ hx₀V hx₀_ne hlt
          by_cases hdrop :
              ∃ (E' : Type u) (_ : Field E') (_ : NumberField E') (_ : Algebra E E')
                (y : Fin n → E'),
                y ∈ liftSubmodule E E' (liftSubmodule K E V) ∧ y ≠ 0 ∧
                2 * twistedHeight (liftForms E E' (liftForms K E L))
                      (liftWeights E E' (liftWeights K E c)) Q y <
                  twistedHeight (liftForms K E L) (liftWeights K E c) Q x₀
          · -- Case 1: there exists a vector over `E' / E` with height `< H(x₀) / 2`.
            obtain ⟨E', _, hNF_E', _, y, hyV, hy_ne, hy_lt⟩ := hdrop
            let _ : Algebra K E' := RingHom.toAlgebra ((algebraMap E E').comp (algebraMap K E))
            have _ : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
            rw [liftSubmodule_liftSubmodule] at hyV
            rw [liftForms_liftForms, liftWeights_liftWeights] at hy_lt
            have hy_lt' : twistedHeight (liftForms K E' L) (liftWeights K E' c) Q y <
                (2 : ℝ) ^ m * cmin := by
              rw [pow_succ'] at hlt
              linarith
            exact ihm E' y hyV hy_ne hy_lt'
          · -- Case 2: `x₀` is minimal up to factor `2` across all extensions `E' / E`.
            have hmin : ∀ (E' : Type u) [Field E'] [NumberField E'] [Algebra E E']
                (y : Fin n → E'),
                y ∈ liftSubmodule E E' (liftSubmodule K E V) → y ≠ 0 →
                twistedHeight (liftForms K E L) (liftWeights K E c) Q x₀ ≤
                  2 * twistedHeight (liftForms E E' (liftForms K E L))
                        (liftWeights E E' (liftWeights K E c)) Q y := by
              intro E' _ _ _ y hyV hy_ne
              by_contra hlt'
              exact hdrop ⟨E', inferInstance, inferInstance, inferInstance, y, hyV, hy_ne,
                not_le.mp hlt'⟩
            let L_E := liftForms K E L
            let c_E := liftWeights K E c
            let S_E := liftPlaces (E := E) K S
            have hL_E : ∀ w, LinearIndependent E (L_E w) := liftForms_linearIndependent hL
            have hL_Eout : ∀ w ∉ S_E, L_E w = coordForms E n w :=
              fun w hw ↦ liftForms_out hLout hw
            have hc_Eout : ∀ w ∉ S_E, c_E w = 0 := fun w hw ↦ liftWeights_out hcout hw
            let V_E : Submodule E (Fin n → E) := liftSubmodule K E V
            have hV_E_rank : Module.finrank E V_E = k + 1 := by
              rw [finrank_liftSubmodule, hV]
            -- Apply exterior-square determinant bound to `W = V_E.map (wedgeMap x₀)`.
            let W : Submodule E (Fin (pairDim n) → E) := V_E.map (wedgeMap x₀)
            have hW_rank : Module.finrank E W = k := by
              have hker : LinearMap.ker ((wedgeMap x₀).domRestrict V_E) =
                  Submodule.span E ({(⟨x₀, hx₀V⟩ : V_E)} : Set V_E) := by
                ext ⟨z, hzV⟩
                simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply,
                  Submodule.mem_span_singleton]
                have h1 : z ∈ LinearMap.ker (wedgeMap x₀) ↔
                    z ∈ Submodule.span E ({x₀} : Set (Fin n → E)) := by
                  rw [ker_wedgeMap hx₀_ne]
                rw [LinearMap.mem_ker, Submodule.mem_span_singleton] at h1
                rw [h1]
                constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by simpa [Subtype.ext_iff] using ht⟩
              have hrn := LinearMap.finrank_range_add_finrank_ker ((wedgeMap x₀).domRestrict V_E)
              have hrange_eq : LinearMap.range ((wedgeMap x₀).domRestrict V_E) = W := by
                ext w; simp [W]
              have hker_rank : Module.finrank E (LinearMap.ker ((wedgeMap x₀).domRestrict V_E)) =
                  1 := by
                rw [hker]
                exact finrank_span_singleton (fun h ↦ hx₀_ne (congrArg Subtype.val h))
              rw [hrange_eq, hker_rank, hV_E_rank] at hrn
              omega
            have hΔW_le :
                twistedSubspaceDet (wedgeForms L_E) (wedgeWeights c_E) Q W ≤
                  (2 : ℝ) ^ k * twistedHeight L_E c_E Q x₀ ^ (k - 1) *
                    twistedSubspaceDet L_E c_E Q V_E :=
              twistedSubspaceDet_wedge_le hk1 hL_E hL_Eout hc_Eout hQ hV_E_rank hx₀V hx₀_ne
            -- Apply Outer IH (`k`) to `W` over `E` with `(wedgeForms L_E, wedgeWeights c_E)`.
            obtain ⟨E₁, _, hNF_E₁, _, w, hw_mem, hw_li, hw_prod⟩ :=
              ih hk1 (S := S_E) (wedgeForms_linearIndependent hL_E)
                (fun v hv ↦ wedgeForms_out hL_Eout hv)
                (fun v hv ↦ wedgeWeights_out hc_Eout hv) hQ hW_rank
            let L₁ := liftForms E E₁ L_E
            let c₁ := liftWeights E E₁ c_E
            let S₁ := liftPlaces (E := E₁) E S_E
            have hL₁ : ∀ v, LinearIndependent E₁ (L₁ v) := liftForms_linearIndependent hL_E
            have hL₁out : ∀ v ∉ S₁, L₁ v = coordForms E₁ n v :=
              fun v hv ↦ liftForms_out hL_Eout hv
            have hc₁out : ∀ v ∉ S₁, c₁ v = 0 := fun v hv ↦ liftWeights_out hc_Eout hv
            let x₀₁ : Fin n → E₁ := liftVec E E₁ x₀
            have hx₀₁_ne : x₀₁ ≠ 0 := mt (liftVec_eq_zero_iff x₀).mp hx₀_ne
            have hW₁_eq : liftSubmodule E E₁ W =
                (liftSubmodule E E₁ V_E).map (wedgeMap x₀₁) :=
              liftSubmodule_map_wedgeMap V_E x₀
            -- Pull each `w j` back to `y_j ∈ liftSubmodule E E₁ V_E` and form 2-planes `P j`.
            have hy_exists (j : Fin k) :
                ∃ y : Fin n → E₁, y ∈ liftSubmodule E E₁ V_E ∧ wedgeMap x₀₁ y = w j := by
              have hm := hw_mem j
              rw [hW₁_eq] at hm
              exact hm
            choose y_vec hy_mem hy_wedge using hy_exists
            let P : Fin k → Submodule E₁ (Fin n → E₁) :=
              fun j ↦ Submodule.span E₁ ({x₀₁, y_vec j} : Set (Fin n → E₁))
            have hLI_pair (j : Fin k) : LinearIndependent E₁ ![x₀₁, y_vec j] := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              rw [Fin.sum_univ_two] at hg
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one] at hg
              have hwg := congrArg (wedgeMap x₀₁) hg
              rw [map_add, map_smul, map_smul, wedgeMap_self, smul_zero, zero_add, map_zero,
                hy_wedge j] at hwg
              have hg1 : g 1 = 0 := (smul_eq_zero.mp hwg).resolve_right (hw_li.ne_zero j)
              have hg0 : g 0 = 0 := by
                rw [hg1, zero_smul, add_zero] at hg
                exact (smul_eq_zero.mp hg).resolve_right hx₀₁_ne
              intro r; fin_cases r <;> [exact hg0; exact hg1]
            have hP_rank (j : Fin k) : Module.finrank E₁ (P j) = 2 := by
              have hrange : Set.range ![x₀₁, y_vec j] = ({x₀₁, y_vec j} : Set (Fin n → E₁)) := by
                ext z; simp [or_comm]
              rw [show P j = Submodule.span E₁ (Set.range ![x₀₁, y_vec j]) by rw [hrange],
                finrank_span_eq_card (hLI_pair j), Fintype.card_fin]
            have hx₀P (j : Fin k) : x₀₁ ∈ P j :=
              Submodule.subset_span (Set.mem_insert _ _)
            have hP_le (j : Fin k) : P j ≤ liftSubmodule E E₁ V_E := by
              rw [Submodule.span_le]
              rintro z (rfl | rfl)
              · exact mem_liftSubmodule_of_mem (E := E₁) hx₀V
              · exact hy_mem j
            have hΔP_eq (j : Fin k) :
                twistedSubspaceDet L₁ c₁ Q (P j) =
                  twistedHeight (liftForms E E₁ (wedgeForms L_E))
                    (liftWeights E E₁ (wedgeWeights c_E)) Q (w j) := by
              rw [liftForms_wedgeForms, liftWeights_wedgeWeights, ← hy_wedge j,
                twistedHeight_wedgeMap_eq_twistedSubspaceDet (hLI_pair j)]
            -- Check `H(x₀₁)^2 ≤ 400 * Δ(P j)` from Case 2 minimality + 2D first minimum.
            have hsq (j : Fin k) :
                twistedHeight L₁ c₁ Q x₀₁ ^ 2 ≤ 400 * twistedSubspaceDet L₁ c₁ Q (P j) := by
              obtain ⟨E', _, hNF_E', _, u, huP, hu_ne, hu_le⟩ :=
                exists_twistedHeight_le_of_finrank_two hL₁ hL₁out hc₁out hQ (hP_rank j) zero_lt_one
              let _ : Algebra E E' := RingHom.toAlgebra ((algebraMap E₁ E').comp (algebraMap E E₁))
              have _ : IsScalarTower E E₁ E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
              have huV : u ∈ liftSubmodule E E' V_E := by
                rw [← liftSubmodule_liftSubmodule (E := E₁)]
                exact liftSubmodule_mono (hP_le j) huP
              have hmin_u : twistedHeight L_E c_E Q x₀ ≤
                  2 * twistedHeight (liftForms E E' L_E) (liftWeights E E' c_E) Q u :=
                hmin E' u huV hu_ne
              rw [← liftForms_liftForms (E := E₁), ← liftWeights_liftWeights (E := E₁)] at hmin_u
              have hHx₀₁ : twistedHeight L₁ c₁ Q x₀₁ = twistedHeight L_E c_E Q x₀ :=
                twistedHeight_lift hL_E hL_Eout hc_Eout hQ x₀
              have hle10 : twistedHeight L₁ c₁ Q x₀₁ ≤
                  10 * twistedSubspaceDet L₁ c₁ Q (P j) ^ ((1 : ℝ) / 2) := by
                rw [hHx₀₁]
                calc twistedHeight L_E c_E Q x₀
                    ≤ 2 * twistedHeight (liftForms E₁ E' L₁) (liftWeights E₁ E' c₁) Q u := hmin_u
                  _ ≤ 2 * ((4 + 1) * twistedSubspaceDet L₁ c₁ Q (P j) ^ ((1 : ℝ) / 2)) :=
                      mul_le_mul_of_nonneg_left hu_le zero_le_two
                  _ = 10 * twistedSubspaceDet L₁ c₁ Q (P j) ^ ((1 : ℝ) / 2) := by ring
              have hΔ_nn : 0 ≤ twistedSubspaceDet L₁ c₁ Q (P j) :=
                (twistedSubspaceDet_pos hQ hL₁ (P j)).le
              calc twistedHeight L₁ c₁ Q x₀₁ ^ 2
                  ≤ (10 * twistedSubspaceDet L₁ c₁ Q (P j) ^ ((1 : ℝ) / 2)) ^ 2 :=
                    pow_le_pow_left₀ (twistedHeight_nonneg hQ.le _) hle10 2
                _ = 100 * twistedSubspaceDet L₁ c₁ Q (P j) := by
                    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hΔ_nn]
                    norm_num
                _ ≤ 400 * twistedSubspaceDet L₁ c₁ Q (P j) := by linarith
            -- Sequentially apply `exists_second_vector_of_finrank_two` to all `k` planes `P j`.
            obtain ⟨F, _, hNF_F, _, z, hz_mem, hz_li, hz_bd⟩ :=
              exists_second_vectors_planes hL₁ hL₁out hc₁out hQ hx₀₁_ne hP_rank hx₀P hsq k le_rfl
            let _ : Algebra E F := RingHom.toAlgebra ((algebraMap E₁ F).comp (algebraMap E E₁))
            have _ : IsScalarTower E E₁ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
            let _ : Algebra K F := RingHom.toAlgebra ((algebraMap E F).comp (algebraMap K E))
            have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
            let x₀F : Fin n → F := liftVec E₁ F x₀₁
            let v_out : Fin (k + 1) → Fin n → F := Fin.cons x₀F z
            have hv_mem : ∀ j : Fin (k + 1), v_out j ∈ liftSubmodule K F V := by
              intro j
              refine Fin.cases ?_ (fun i ↦ ?_) j
              · dsimp only [v_out]
                rw [Fin.cons_zero]
                have hx₀F_eq : x₀F = liftVec E F x₀ := by
                  ext r; simp [x₀F, x₀₁, liftVec_apply, IsScalarTower.algebraMap_apply E E₁ F]
                rw [hx₀F_eq, ← liftSubmodule_liftSubmodule (E := E)]
                exact mem_liftSubmodule_of_mem (E := F) hx₀V
              · dsimp only [v_out]
                rw [Fin.cons_succ, ← liftSubmodule_liftSubmodule (E := E),
                  ← liftSubmodule_liftSubmodule (E := E₁)]
                exact liftSubmodule_mono (hP_le i) (hz_mem i)
            -- Show `v_out` is linearly independent over `F` via `wedgeMap x₀F`.
            have hv_li : LinearIndependent F v_out := by
              have hsc (j : Fin k) :
                  ∃ β : F, β ≠ 0 ∧ wedgeMap x₀F (z j) = β • liftVec E₁ F (w j) := by
                have hPz :
                    z j ∈ Submodule.span F ({x₀F, liftVec E₁ F (y_vec j)} : Set (Fin n → F)) := by
                  have hm := hz_mem j
                  have hspan_eq : liftSubmodule E₁ F (P j) =
                      Submodule.span F ({x₀F, liftVec E₁ F (y_vec j)} : Set (Fin n → F)) := by
                    refine le_antisymm ?_ ?_
                    · intro u hu
                      let bP := Module.finBasis E₁ (P j)
                      let bPF := liftBasis (E := F) bP
                      have hsum :
                          u = ∑ r, bPF.repr ⟨u, hu⟩ r • liftVec E₁ F (bP r : Fin n → E₁) := by
                        have h := congrArg Subtype.val (bPF.sum_repr ⟨u, hu⟩).symm
                        simpa only [bPF, Submodule.coe_sum, SetLike.val_smul, liftBasis_coe] using h
                      rw [hsum]
                      refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
                      have huP : (bP r : Fin n → E₁) ∈ P j := (bP r).2
                      dsimp only [P] at huP
                      rw [Submodule.mem_span_pair] at huP
                      obtain ⟨a, b, hab⟩ := huP
                      have h1 : liftVec E₁ F (bP r : Fin n → E₁) =
                          algebraMap E₁ F a • x₀F +
                            algebraMap E₁ F b • liftVec E₁ F (y_vec j) := by
                        rw [← hab]
                        ext idx; simp [x₀F, liftVec_apply, map_add, map_mul, Algebra.smul_def]
                      rw [h1]
                      exact Submodule.add_mem _
                        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
                        (Submodule.smul_mem _ _
                          (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
                    · rw [Submodule.span_le]
                      rintro _ (rfl | rfl)
                      · exact mem_liftSubmodule_of_mem (E := F) (hx₀P j)
                      · exact mem_liftSubmodule_of_mem (E := F)
                          (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
                  rw [← hspan_eq]; exact hm
                rw [Submodule.mem_span_pair] at hPz
                obtain ⟨α, β, hαβ⟩ := hPz
                have hβ_ne : β ≠ 0 := by
                  intro h0
                  rw [h0, zero_smul, add_zero] at hαβ
                  have hlin : ∑ t : Fin 2, (![α, (-1 : F)] t) • (![x₀F, z j] t) = 0 := by
                    rw [Fin.sum_univ_two]
                    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                      Matrix.cons_val_fin_one, neg_smul, one_smul, hαβ, add_neg_cancel]
                  have hc := Fintype.linearIndependent_iff.mp (hz_li j) ![α, (-1 : F)] hlin 1
                  simp at hc
                refine ⟨β, hβ_ne, ?_⟩
                rw [← hαβ, map_add, map_smul, map_smul, wedgeMap_self, smul_zero, zero_add,
                  ← liftVec_wedgeMap, hy_wedge j]
              choose β hβ_ne hβ_eq using hsc
              have hwF_li : LinearIndependent F (fun j : Fin k ↦ liftVec E₁ F (w j)) := by
                let U_w : Submodule E₁ (Fin (pairDim n) → E₁) := Submodule.span E₁ (Set.range w)
                let b_w : Module.Basis (Fin k) E₁ U_w := Module.Basis.span hw_li
                have hbw_eq (j : Fin k) :
                    (liftBasis (E := F) b_w j : Fin (pairDim n) → F) = liftVec E₁ F (w j) := by
                  rw [liftBasis_coe]
                  exact congrArg (liftVec E₁ F) (Module.Basis.coe_span_apply hw_li j)
                have hli' := (liftBasis (E := F) b_w).linearIndependent.map'
                  (liftSubmodule E₁ F U_w).subtype (liftSubmodule E₁ F U_w).ker_subtype
                simpa only [Function.comp_def, Submodule.coe_subtype, hbw_eq] using hli'
              rw [Fintype.linearIndependent_iff]
              intro g hg
              rw [Fin.sum_univ_succ] at hg
              simp only [v_out, Fin.cons_zero, Fin.cons_succ] at hg
              have hwg := congrArg (wedgeMap x₀F) hg
              rw [map_add, map_smul, wedgeMap_self, smul_zero, zero_add, map_sum, map_zero] at hwg
              have hsum_w : ∑ j : Fin k, (g j.succ * β j) • liftVec E₁ F (w j) = 0 := by
                convert hwg using 2 with j
                rw [map_smul, hβ_eq j, smul_smul]
              have hcoeff := Fintype.linearIndependent_iff.mp hwF_li _ hsum_w
              have hgj (j : Fin k) : g j.succ = 0 :=
                (mul_eq_zero.mp (hcoeff j)).resolve_right (hβ_ne j)
              have hg0 : g 0 = 0 := by
                have hsum0 : ∑ j : Fin k, g j.succ • z j = 0 :=
                  Finset.sum_eq_zero fun j _ ↦ by rw [hgj j, zero_smul]
                rw [hsum0, add_zero] at hg
                exact (smul_eq_zero.mp hg).resolve_right (mt (liftVec_eq_zero_iff x₀₁).mp hx₀₁_ne)
              intro r; exact Fin.cases hg0 hgj r
            -- Combine the `k` height bounds and cancel `H(x₀)^(k-1) > 0`.
            have hLF : liftForms K F L = liftForms E₁ F L₁ := by
              rw [← liftForms_liftForms (E := E), ← liftForms_liftForms (E := E₁)]
            have hcF : liftWeights K F c = liftWeights E₁ F c₁ := by
              rw [← liftWeights_liftWeights (E := E), ← liftWeights_liftWeights (E := E₁)]
            have hHx₀_eq : twistedHeight L₁ c₁ Q x₀₁ = twistedHeight L_E c_E Q x₀ :=
              twistedHeight_lift hL_E hL_Eout hc_Eout hQ x₀
            have hHx₀F_eq : twistedHeight (liftForms K F L) (liftWeights K F c) Q x₀F =
                twistedHeight L_E c_E Q x₀ := by
              rw [hLF, hcF, twistedHeight_lift hL₁ hL₁out hc₁out hQ x₀₁, hHx₀_eq]
            have hHx₀_pos : 0 < twistedHeight L_E c_E Q x₀ :=
              lt_of_lt_of_le hcmin_pos (hcmin_le E x₀ hx₀_ne)
            have hΔV_eq : twistedSubspaceDet L_E c_E Q V_E = twistedSubspaceDet L c Q V :=
              twistedSubspaceDet_lift hLout hcout hQ.le V
            have hprod_bound :
                twistedHeight L_E c_E Q x₀ ^ k *
                  ∏ j : Fin k, twistedHeight (liftForms K F L) (liftWeights K F c) Q (z j) ≤
                absMinkowskiConst (k + 1) * twistedHeight L_E c_E Q x₀ ^ (k - 1) *
                  twistedSubspaceDet L c Q V := by
              have hprod_step :
                  twistedHeight L_E c_E Q x₀ ^ k *
                    ∏ j : Fin k, twistedHeight (liftForms K F L) (liftWeights K F c) Q (z j) =
                  ∏ j : Fin k, (twistedHeight L₁ c₁ Q x₀₁ *
                    twistedHeight (liftForms E₁ F L₁) (liftWeights E₁ F c₁) Q (z j)) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  hHx₀_eq, hLF, hcF]
              rw [hprod_step]
              calc ∏ j : Fin k, (twistedHeight L₁ c₁ Q x₀₁ *
                      twistedHeight (liftForms E₁ F L₁) (liftWeights E₁ F c₁) Q (z j))
                  ≤ ∏ j : Fin k, (800 * twistedSubspaceDet L₁ c₁ Q (P j)) :=
                    Finset.prod_le_prod₀
                      (fun j _ ↦ mul_nonneg (twistedHeight_nonneg hQ.le _)
                        (twistedHeight_nonneg hQ.le _))
                      (fun j _ ↦ hz_bd j)
                _ = (800 : ℝ) ^ k * ∏ j : Fin k,
                      twistedHeight (liftForms E E₁ (wedgeForms L_E))
                        (liftWeights E E₁ (wedgeWeights c_E)) Q (w j) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                      Fintype.card_fin]
                    congr 1
                    exact Finset.prod_congr rfl fun j _ ↦ hΔP_eq j
                _ ≤ (800 : ℝ) ^ k * (absMinkowskiConst k *
                      twistedSubspaceDet (wedgeForms L_E) (wedgeWeights c_E) Q W) :=
                    mul_le_mul_of_nonneg_left hw_prod (by positivity)
                _ ≤ (800 : ℝ) ^ k * (absMinkowskiConst k *
                      ((2 : ℝ) ^ k * twistedHeight L_E c_E Q x₀ ^ (k - 1) *
                        twistedSubspaceDet L_E c_E Q V_E)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hΔW_le (absMinkowskiConst_pos k).le)
                      (by positivity)
                _ = absMinkowskiConst (k + 1) * twistedHeight L_E c_E Q x₀ ^ (k - 1) *
                      twistedSubspaceDet L c Q V := by
                    rw [absMinkowskiConst_succ hk1, hΔV_eq]
                    have h1600 : (800 : ℝ) ^ k * (2 : ℝ) ^ k = (1600 : ℝ) ^ k := by
                      rw [← mul_pow]; norm_num
                    calc (800 : ℝ) ^ k * (absMinkowskiConst k *
                            ((2 : ℝ) ^ k * twistedHeight L_E c_E Q x₀ ^ (k - 1) *
                              twistedSubspaceDet L c Q V))
                        = ((800 : ℝ) ^ k * (2 : ℝ) ^ k) * absMinkowskiConst k *
                            twistedHeight L_E c_E Q x₀ ^ (k - 1) *
                            twistedSubspaceDet L c Q V := by ring
                      _ = _ := by rw [h1600]
            refine ⟨F, inferInstance, hNF_F, inferInstance, v_out, hv_mem, hv_li, ?_⟩
            rw [Fin.prod_univ_succ]
            simp only [v_out, Fin.cons_zero, Fin.cons_succ, hHx₀F_eq]
            have hpow_split : twistedHeight L_E c_E Q x₀ ^ k =
                twistedHeight L_E c_E Q x₀ ^ (k - 1) * twistedHeight L_E c_E Q x₀ := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [hpow_split] at hprod_bound
            have hmul_le :
                twistedHeight L_E c_E Q x₀ ^ (k - 1) *
                  (twistedHeight L_E c_E Q x₀ *
                    ∏ j : Fin k, twistedHeight (liftForms K F L) (liftWeights K F c) Q (z j)) ≤
                twistedHeight L_E c_E Q x₀ ^ (k - 1) *
                  (absMinkowskiConst (k + 1) * twistedSubspaceDet L c Q V) := by
              linarith
            exact le_of_mul_le_mul_left hmul_le (pow_pos hHx₀_pos (k - 1))
      -- Initialize inner induction with any nonzero `x₀ ∈ V`.
      let bV : Module.Basis (Fin (k + 1)) K V := Module.finBasisOfFinrankEq K V hV
      let x₀ : Fin n → K := (bV 0 : Fin n → K)
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0
        exact bV.ne_zero 0 (Subtype.ext h0)
      obtain ⟨m, hm⟩ := exists_nat_gt (twistedHeight L c Q x₀ / cmin)
      have hm_lt : twistedHeight (liftForms K K L) (liftWeights K K c) Q x₀ <
          (2 : ℝ) ^ m * cmin := by
        have hlift_id :
            twistedHeight (liftForms K K L) (liftWeights K K c) Q x₀ =
              twistedHeight L c Q x₀ :=
          twistedHeight_lift hL hLout hcout hQ x₀
        rw [hlift_id]
        have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
          exact_mod_cast Nat.lt_two_pow_self (n := m)
        have h1 : twistedHeight L c Q x₀ < (m : ℝ) * cmin :=
          (div_lt_iff₀ hcmin_pos).mp hm
        exact h1.trans (mul_lt_mul_of_pos_right h2m hcmin_pos)
      exact hinner m K x₀ (mem_liftSubmodule_of_mem (E := K) (bV 0).2) hx₀_ne hm_lt

/-- **Roy–Thunder Absolute Minkowski First Minimum for Arbitrary `k`-Dimensional Subspaces**:
for any `k`-dimensional subspace `V ⊆ K^n` (`1 ≤ k`), there exist a finite extension `E / K`
(in the same universe) and a nonzero vector `x ∈ liftSubmodule K E V` with
`twistedHeight (liftForms K E L) (liftWeights K E c) Q x` bounded by
`(absMinkowskiConst k * twistedSubspaceDet L c Q V) ^ (1 / k)`. -/
theorem exists_twistedHeight_le_of_finrank {K : Type u} [Field K] [NumberField K]
    {n k : ℕ} (hk : 1 ≤ k) {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) {V : Submodule K (Fin n → K)}
    (hV : Module.finrank K V = k) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (x : Fin n → E),
      x ∈ liftSubmodule K E V ∧ x ≠ 0 ∧
      twistedHeight (liftForms K E L) (liftWeights K E c) Q x ≤
        (absMinkowskiConst k * twistedSubspaceDet L c Q V) ^ ((1 : ℝ) / k) := by
  obtain ⟨E, _, hNF_E, _, v, hv_mem, hv_li, hv_prod⟩ :=
    exists_basis_twistedHeight_prod_le hk hL hLout hcout hQ hV
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hB_pos : 0 < absMinkowskiConst k * twistedSubspaceDet L c Q V :=
    mul_pos (absMinkowskiConst_pos k) (twistedSubspaceDet_pos hQ hL V)
  have hex : ∃ j : Fin k,
      twistedHeight (liftForms K E L) (liftWeights K E c) Q (v j) ≤
        (absMinkowskiConst k * twistedSubspaceDet L c Q V) ^ ((1 : ℝ) / k) := by
    by_contra h
    push Not at h
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hgt : ∏ _j : Fin k,
          (absMinkowskiConst k * twistedSubspaceDet L c Q V) ^ ((1 : ℝ) / k) <
        ∏ j : Fin k, twistedHeight (liftForms K E L) (liftWeights K E c) Q (v j) :=
      Finset.prod_lt_prod_of_nonempty₀
        (fun _ _ ↦ Real.rpow_pos_of_pos hB_pos _) (fun j _ ↦ h j) hne
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul hB_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hgt
    exact hgt.not_ge hv_prod
  obtain ⟨j, hj⟩ := hex
  exact ⟨E, inferInstance, hNF_E, inferInstance, v j, hv_mem j, hv_li.ne_zero j, hj⟩

end AbsoluteMinkowskiMain

end NumberField

end
