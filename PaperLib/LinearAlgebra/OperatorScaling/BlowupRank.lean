module

public import PaperLib.LinearAlgebra.OperatorScaling.SymbolDivisionAlgebra

/-!
# Kronecker Blow-Up Rank, Wong's Augmenting Sequence, and Integer Witnesses

Over `ℂ`, a matrix tuple `A : ι → Matrix n n ℂ` avoids `c`-shrunk subspaces if and only if some
Kronecker blow-up `∑ i, D i ⊗ₖ A i` of block size `1 ≤ d ≤ (card n + 1)!` achieves matrix rank at
least `d * (card n - c + 1)`, with `d ∣ maxBlowupRank d A` via `SymbolDivAlg d`
(`\label{thm:la-opscaling-blowup}`). In particular, when `A` has no shrunk subspace, there exists
a nonnegative integer blow-up witness with bounded squared `ℓ₂` entry norm.

## Main declarations

- `maxBlowupRank`, `maxBlowupRank_map_ringHom`, `dvd_maxBlowupRank`,
  `not_hasCShrunkSubspace_iff_exists_blowup_rank`,
  `not_hasCShrunkSubspace_iff_exists_blowup_rank_of_dvd`,
  `hasCShrunkSubspace_map_algebraMap_iff`,
  `exists_nat_blowup_det_ne_zero_of_not_hasShrunkSubspace`.

## Source correspondence

- `thm:la-opscaling-blowup`(1)-(2) in `OperatorScaling.tex`.
-/

@[expose] public section

open scoped Kronecker

namespace Matrix

section SymbolDivisionAlgebra

private lemma map_ringHom_det {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix n n R) :
    (M.map φ).det = φ M.det := (φ.map_det M).symm

private lemma rank_ge_iff_submatrix_det {m n K : Type*} [Finite m] [Fintype n] [Field K]
    {A : Matrix m n K} {k : ℕ} :
    k ≤ A.rank ↔ ∃ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det ≠ 0 := by
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨r, c, h⟩ ↦ ⟨r, c, h⟩, fun ⟨r, c, h⟩ ↦ ?_⟩
  have hr : Function.Injective r := fun i j hij ↦ by
    by_contra hne; exact h (Matrix.det_zero_of_row_eq hne (by ext q; simp [hij]))
  have hc : Function.Injective c := fun i j hij ↦ by
    by_contra hne; exact h (Matrix.det_zero_of_column_eq hne (by intro p; simp [hij]))
  exact ⟨⟨r, hr⟩, ⟨c, hc⟩, h⟩

private lemma rank_map_ringHom {m n F E : Type*} [Finite m] [Fintype n] [Field F] [Field E]
    (f : F →+* E) (M : Matrix m n F) : (M.map f).rank = M.rank :=
  M.rank_map f

private lemma exists_sum_smul_of_mem_span_range {R V ι' : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [Fintype ι'] {v : ι' → V} {x : V} (hx : x ∈ Submodule.span R (Set.range v)) :
    ∃ c : ι' → R, x = ∑ i, c i • v i := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  exact ⟨hx.choose, hx.choose_spec.symm⟩

/-- Maximum matrix rank of Kronecker blow-ups `∑ i, D i ⊗ₖ A i` of block size `d`. -/
noncomputable def maxBlowupRank {ι n F : Type*} [Fintype ι] [Fintype n] [Field F]
    (d : ℕ) (A : ι → Matrix n n F) : ℕ :=
  sSup { r : ℕ | ∃ D : ι → Matrix (Fin d) (Fin d) F, (∑ i, D i ⊗ₖ A i).rank = r }

/-- Definitional expansion of `Matrix.maxBlowupRank`. -/
theorem maxBlowupRank_def {ι n F : Type*} [Fintype ι] [Fintype n] [Field F]
    (d : ℕ) (A : ι → Matrix n n F) : maxBlowupRank d A =
      sSup { r : ℕ | ∃ D : ι → Matrix (Fin d) (Fin d) F, (∑ i, D i ⊗ₖ A i).rank = r } := by rfl

private noncomputable def blowupPolyPencil {ι n F : Type*} [Fintype ι] [Field F]
    (d : ℕ) (A : ι → Matrix n n F) :
    Matrix (Fin d × n) (Fin d × n) (MvPolynomial (ι × Fin d × Fin d) F) :=
  ∑ i : ι, (Matrix.of fun k l : Fin d ↦
    (MvPolynomial.X (i, k, l) : MvPolynomial (ι × Fin d × Fin d) F)) ⊗ₖ (A i).map MvPolynomial.C

private lemma map_eval_blowupPolyPencil {ι n F : Type*} [Fintype ι] [Field F]
    (d : ℕ) (A : ι → Matrix n n F) (D : ι → Matrix (Fin d) (Fin d) F) :
    (blowupPolyPencil d A).map (MvPolynomial.eval fun ikl ↦ D ikl.1 ikl.2.1 ikl.2.2) =
      ∑ i : ι, D i ⊗ₖ A i := by
  refine Matrix.ext fun ⟨k, j₁⟩ ⟨l, j₂⟩ ↦ ?_
  rw [Matrix.map_apply, blowupPolyPencil, Matrix.sum_apply, Matrix.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [kroneckerMap_apply]

private lemma maxBlowupRank_eq_commRank {ι n F : Type*} [Fintype ι] [Fintype n] [Field F]
    [CharZero F] (d : ℕ) (A : ι → Matrix n n F) :
    maxBlowupRank d A = commRank (blowupPolyPencil d A) := by
  rw [maxBlowupRank_def, commRank_eq_sSup_eval_rank]; congr 1; ext r; constructor
  · rintro ⟨D, rfl⟩; exact ⟨fun ikl ↦ D ikl.1 ikl.2.1 ikl.2.2, by rw [map_eval_blowupPolyPencil]⟩
  · rintro ⟨c, rfl⟩; refine ⟨fun i ↦ Matrix.of fun k l ↦ c (i, k, l), ?_⟩
    have hev := map_eval_blowupPolyPencil d A (fun i ↦ Matrix.of fun k l ↦ c (i, k, l))
    rw [show (fun ikl : ι × Fin d × Fin d ↦
      (Matrix.of fun k l ↦ c (ikl.1, k, l)) ikl.2.1 ikl.2.2) = c from rfl] at hev; rw [← hev]

private lemma blowup_rank_le_maxBlowupRank {ι n F : Type*} [Fintype ι] [Fintype n] [Field F]
    (d : ℕ) (A : ι → Matrix n n F) (D : ι → Matrix (Fin d) (Fin d) F) :
    (∑ i, D i ⊗ₖ A i).rank ≤ maxBlowupRank d A := by
  refine le_csSup ⟨Fintype.card (Fin d × n), ?_⟩ ⟨D, rfl⟩; rintro _ ⟨D', rfl⟩
  rw [← (∑ i : ι, D' i ⊗ₖ A i).divRingRank_eq_rank_of_field]
  exact (∑ i : ι, D' i ⊗ₖ A i).divRingRank_le_card_cols

private lemma exists_blowup_rank_eq_maxBlowupRank {ι n F : Type*} [Fintype ι] [Fintype n]
    [Field F] [CharZero F] (d : ℕ) (A : ι → Matrix n n F) :
    ∃ D : ι → Matrix (Fin d) (Fin d) F, (∑ i, D i ⊗ₖ A i).rank = maxBlowupRank d A := by
  obtain ⟨_, c₀, hc₀⟩ := exists_eval_rank_eq_commRank (blowupPolyPencil d A)
  refine ⟨fun i ↦ Matrix.of fun k l ↦ c₀ (i, k, l), ?_⟩
  have hev := map_eval_blowupPolyPencil d A (fun i ↦ Matrix.of fun k l ↦ c₀ (i, k, l))
  rw [show (fun ikl : ι × Fin d × Fin d ↦
    (Matrix.of fun k l ↦ c₀ (ikl.1, k, l)) ikl.2.1 ikl.2.2) = c₀ from rfl] at hev
  rw [← hev, hc₀, maxBlowupRank_eq_commRank]

/-- Invariance of `maxBlowupRank` under any field embedding in characteristic zero. -/
theorem maxBlowupRank_map_ringHom {ι n F E : Type*} [Fintype ι] [Fintype n]
    [Field F] [CharZero F] [Field E] [CharZero E]
    (d : ℕ) (A : ι → Matrix n n F) (f : F →+* E) :
    maxBlowupRank d (fun i ↦ (A i).map f) = maxBlowupRank d A := by
  classical
  rw [maxBlowupRank_eq_commRank, maxBlowupRank_eq_commRank]
  have hmap : blowupPolyPencil d (fun i ↦ (A i).map f) =
      (blowupPolyPencil d A).map (MvPolynomial.map f) := by
    refine Matrix.ext fun ⟨k, j₁⟩ ⟨l, j₂⟩ ↦ ?_
    rw [blowupPolyPencil, blowupPolyPencil, Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply,
      map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [kroneckerMap_apply]
  have hinj := MvPolynomial.map_injective (σ := ι × Fin d × Fin d) f f.injective
  rw [hmap]; apply le_antisymm
  · obtain ⟨rF, cF, hdet⟩ := (le_commRank_iff_exists_submatrix_det_ne_zero
      ((blowupPolyPencil d A).map (MvPolynomial.map f)) _).mp le_rfl
    refine (le_commRank_iff_exists_submatrix_det_ne_zero (blowupPolyPencil d A) _).mpr
      ⟨rF, cF, fun h0 ↦ hdet ?_⟩
    change (((blowupPolyPencil d A).submatrix rF cF).map (MvPolynomial.map f)).det = 0
    rw [map_ringHom_det, h0, map_zero]
  · obtain ⟨rF, cF, hdet⟩ :=
      (le_commRank_iff_exists_submatrix_det_ne_zero (blowupPolyPencil d A) _).mp le_rfl
    refine (le_commRank_iff_exists_submatrix_det_ne_zero
      ((blowupPolyPencil d A).map (MvPolynomial.map f)) _).mpr ⟨rF, cF, ?_⟩
    change (((blowupPolyPencil d A).submatrix rF cF).map (MvPolynomial.map f)).det ≠ 0
    rw [map_ringHom_det]; exact fun h0 ↦ hdet (hinj (h0.trans (map_zero _).symm))

private lemma symbolDivAlg_coe_sum {α : Type*} {d : ℕ} [Fact (1 ≤ d)] (s : Finset α)
    (g : α → SymbolDivAlg d) : (∑ x ∈ s, g x : SymbolDivAlg d).1 = ∑ x ∈ s, (g x).1 := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private def blockFlatten {m q : Type*} {d : ℕ} [Fact (1 ≤ d)]
    (M : Matrix m q (SymbolDivAlg d)) : Matrix (Fin d × m) (Fin d × q) SymbolField :=
  Matrix.of fun kj₁ kj₂ ↦ (M kj₁.2 kj₂.2).1 kj₁.1 kj₂.1

private lemma blockFlatten_mul {m p q : Type*} [Fintype p] {d : ℕ} [Fact (1 ≤ d)]
    (P : Matrix m p (SymbolDivAlg d)) (Q : Matrix p q (SymbolDivAlg d)) :
    blockFlatten (P * Q) = blockFlatten P * blockFlatten Q := by
  refine Matrix.ext fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ ↦ ?_
  simp only [blockFlatten, of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, symbolDivAlg_coe_sum, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma blockFlatten_one {m : Type*} [DecidableEq m] {d : ℕ} [Fact (1 ≤ d)] :
    blockFlatten (1 : Matrix m m (SymbolDivAlg d)) = 1 := by
  refine Matrix.ext fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ ↦ ?_
  by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;> simp [blockFlatten, Matrix.one_apply, hj, hk]

private lemma rank_blockFlatten {m q : Type*} [Finite m] [Fintype q] {d : ℕ} [Fact (1 ≤ d)]
    (M : Matrix m q (SymbolDivAlg d)) : (blockFlatten M).rank = d * M.divRingRank := by
  classical
  let instFT : Fintype m := Fintype.ofFinite m
  set ρ := M.divRingRank; apply le_antisymm
  · obtain ⟨U, V, hUV⟩ := M.exists_eq_mul_fin_divRingRank
    rw [← (blockFlatten M).divRingRank_eq_rank_of_field,
      (congrArg blockFlatten hUV).trans (blockFlatten_mul U V)]
    exact (divRingRank_mul_le_left _ _).trans
      ((blockFlatten U).divRingRank_le_card_cols.trans_eq (by simp [ρ]))
  · obtain ⟨s_col, hs_card, hs_li⟩ := M.exists_linearIndependent_cols_card_eq_divRingRank
    let e_col : Fin ρ ≃ s_col :=
      (finCongr (by rw [Fintype.card_coe, hs_card])).symm.trans (Fintype.equivFin s_col).symm
    let M₁ : Matrix m (Fin ρ) (SymbolDivAlg d) := M.submatrix id (fun k ↦ (e_col k).1)
    let uFin : Finset (Fin ρ) := Finset.univ
    have hM₁_ge := M₁.card_le_divRingRank_of_linearIndependent_cols (s := uFin)
      ((hs_li.comp e_col e_col.injective).comp (Subtype.val : uFin → Fin ρ) Subtype.val_injective)
    rw [Finset.card_univ, Fintype.card_fin] at hM₁_ge
    have hM₁_rk : M₁.divRingRank = ρ :=
      le_antisymm (M₁.divRingRank_le_card_cols.trans_eq (Fintype.card_fin ρ)) hM₁_ge
    let M₁_opT : Matrix (Fin ρ) m (SymbolDivAlg d)ᵐᵒᵖ := (M₁.map MulOpposite.op)ᵀ
    obtain ⟨s_row, hs_row_card, hs_row_li⟩ :=
      M₁_opT.exists_linearIndependent_cols_card_eq_divRingRank
    have hT_rk : M₁_opT.divRingRank = ρ := (divRingRank_map_op_transpose M₁).trans hM₁_rk
    let e_row : Fin ρ ≃ s_row :=
      (finCongr (by rw [Fintype.card_coe, hs_row_card, hT_rk])).symm.trans
        (Fintype.equivFin s_row).symm
    let M_sub := M.submatrix (fun k ↦ (e_row k).1) (fun k ↦ (e_col k).1)
    have hsub_ge := ((M_sub.map MulOpposite.op)ᵀ).card_le_divRingRank_of_linearIndependent_cols
      (s := uFin) ((hs_row_li.comp e_row e_row.injective).comp
        (Subtype.val : uFin → Fin ρ) Subtype.val_injective)
    rw [Finset.card_univ] at hsub_ge
    have hsub_rk : M_sub.divRingRank = Fintype.card (Fin ρ) := by
      rw [← divRingRank_map_op_transpose]
      exact le_antisymm ((M_sub.map MulOpposite.op)ᵀ).divRingRank_le_card_cols hsub_ge
    obtain ⟨u_sub, hu_sub⟩ := (isUnit_iff_divRingRank_eq M_sub).mpr hsub_rk
    have hflat_unit : IsUnit (blockFlatten M_sub) :=
      ⟨⟨blockFlatten u_sub.1, blockFlatten (↑u_sub⁻¹),
        by rw [← blockFlatten_mul, Units.mul_inv, blockFlatten_one],
        by rw [← blockFlatten_mul, Units.inv_mul, blockFlatten_one]⟩, congrArg blockFlatten hu_sub⟩
    rw [← (blockFlatten M).divRingRank_eq_rank_of_field,
      ← show (blockFlatten M_sub).divRingRank = d * ρ by
        simpa [ρ] using (isUnit_iff_divRingRank_eq _).mp hflat_unit]
    exact (blockFlatten M).divRingRank_submatrix_le
      (Prod.map id fun k ↦ (e_row k).1) (Prod.map id fun k ↦ (e_col k).1)

private noncomputable def complexToSymbolDivAlg (d : ℕ) [Fact (1 ≤ d)] : ℂ →+* SymbolDivAlg d :=
  (algebraMap (symbolCenterSubfield d) (SymbolDivAlg d)).comp
    { toFun := fun z ↦ ⟨algebraMap ℂ SymbolField z, algebraMap_complex_mem_symbolCenter d z⟩
      map_zero' := Subtype.ext (map_zero _), map_one' := Subtype.ext (map_one _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y) }

private lemma charZero_symbolField : CharZero SymbolField :=
  ⟨fun a b h ↦ Nat.cast_injective (R := ℂ)
    ((algebraMap ℂ SymbolField).injective (by simpa only [map_natCast] using h))⟩

private lemma complexToSymbolDivAlg_coe_eq (d : ℕ) [Fact (1 ≤ d)] (z : ℂ) :
    (complexToSymbolDivAlg d z).1 =
      algebraMap ℂ SymbolField z • (1 : Matrix (Fin d) (Fin d) SymbolField) := by
  change (algebraMap (symbolCenterSubfield d) (SymbolDivAlg d)
    ⟨algebraMap ℂ SymbolField z, algebraMap_complex_mem_symbolCenter d z⟩).1 = _
  rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]; rfl

private lemma exists_symbolDivAlg_witness {ι n : Type*} [Fintype ι] [Fintype n]
    (d : ℕ) [Fact (1 ≤ d)] (A : ι → Matrix n n ℂ) :
    ∃ G : ι → SymbolDivAlg d, maxBlowupRank d A =
      d * (∑ i : ι, (A i).map (fun z ↦ complexToSymbolDivAlg d z * G i)).divRingRank := by
  classical
  have : CharZero SymbolField := charZero_symbolField
  set r := maxBlowupRank d A
  obtain ⟨D₀, hD₀⟩ := exists_blowup_rank_eq_maxBlowupRank d A
  have hspan_all : ∀ i : ι, ∃ c : Fin d × Fin d → SymbolField,
      (D₀ i).map (algebraMap ℂ SymbolField) = ∑ ab, c ab • symbolBasis d ab := fun i ↦ by
    have htop : (D₀ i).map (algebraMap ℂ SymbolField) ∈
        Submodule.span SymbolField (SymbolDivAlg d : Set _) := by
      rw [span_symbolDivAlg_eq_top]; trivial
    refine exists_sum_smul_of_mem_span_range (Submodule.span_le.mpr (fun M hM ↦ ?_) htop)
    have hM' : M ∈ Submodule.span (symbolCenterSubfield d) (Set.range (symbolBasis d)) := hM
    exact Submodule.span_induction (R := symbolCenterSubfield d)
      (p := fun M _ ↦ M ∈ Submodule.span SymbolField (Set.range (symbolBasis d)))
      (fun _ hx ↦ Submodule.subset_span hx) (Submodule.zero_mem _)
      (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun s _ _ hx ↦ Submodule.smul_mem _ (s : SymbolField) hx) hM'
  choose c hc using hspan_all
  let P_term (i : ι) : Matrix (Fin d) (Fin d) (MvPolynomial (ι × (Fin d × Fin d)) SymbolField) :=
    ∑ ab, (MvPolynomial.X (i, ab) : MvPolynomial _ SymbolField) •
      (symbolBasis d ab).map MvPolynomial.C
  let P_mat := ∑ i : ι, P_term i ⊗ₖ (A i).map (MvPolynomial.C.comp (algebraMap ℂ SymbolField))
  obtain ⟨f_sub, g_sub, hdet_sf⟩ :=
    (rank_ge_iff_submatrix_det (A := (∑ i : ι, D₀ i ⊗ₖ A i).map (algebraMap ℂ SymbolField))).mp
      ((rank_map_ringHom (algebraMap ℂ SymbolField) (∑ i : ι, D₀ i ⊗ₖ A i)).trans hD₀).ge
  have heval_c : P_mat.map (MvPolynomial.eval fun iab ↦ c iab.1 iab.2) =
      (∑ i : ι, D₀ i ⊗ₖ A i).map (algebraMap ℂ SymbolField) := by
    refine Matrix.ext fun ⟨k, j₁⟩ ⟨l, j₂⟩ ↦ ?_; dsimp only [P_mat]
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [P_term, kroneckerMap_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, map_sum, MvPolynomial.eval_X, RingHom.comp_apply, MvPolynomial.eval_C]
    rw [show ∑ x, c i x * symbolBasis d x k l = algebraMap ℂ SymbolField (D₀ i k l)
      by simpa [Matrix.sum_apply] using (congrArg (fun M ↦ M k l) (hc i)).symm]
  have hP_det : (P_mat.submatrix f_sub g_sub).det ≠ 0 := fun h0 ↦ hdet_sf <| by
    rw [← heval_c]
    change ((P_mat.submatrix f_sub g_sub).map (MvPolynomial.eval fun iab ↦ c iab.1 iab.2)).det = 0
    rw [map_ringHom_det, h0, map_zero]
  obtain ⟨m, _, _, _, hm_eval⟩ := MvPolynomial.exists_nat_eval_ne_zero_le_totalDegree hP_det
  let G : ι → SymbolDivAlg d := fun i ↦
    ∑ ab, m (i, ab) • ⟨symbolBasis d ab, by
      change symbolBasis d ab ∈ (SymbolDivAlg d).toSubmodule
      rw [symbolDivAlg_def]; exact Submodule.subset_span ⟨ab, rfl⟩⟩
  let M₀ : Matrix n n (SymbolDivAlg d) :=
    ∑ i : ι, (A i).map (fun z ↦ complexToSymbolDivAlg d z * G i)
  have hG_val : ∀ (i : ι) (k l : Fin d), (G i).1 k l =
      ∑ ab, (m (i, ab) : SymbolField) * symbolBasis d ab k l := fun i k l ↦ by
    rw [symbolDivAlg_coe_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    change (m (i, ab) • symbolBasis d ab) k l = _; rw [Matrix.smul_apply, nsmul_eq_mul]
  have hflat_blowup : blockFlatten M₀ =
      ∑ i : ι, (G i).1 ⊗ₖ (A i).map (algebraMap ℂ SymbolField) := by
    refine Matrix.ext fun ⟨k, j₁⟩ ⟨l, j₂⟩ ↦ ?_
    have hM₀_val : (M₀ j₁ j₂).1 = ∑ i : ι, algebraMap ℂ SymbolField (A i j₁ j₂) • (G i).1 := by
      have hsum : M₀ j₁ j₂ = ∑ i : ι, complexToSymbolDivAlg d (A i j₁ j₂) * G i := by
        dsimp only [M₀]; rw [Matrix.sum_apply]; rfl
      rw [congrArg Subtype.val hsum, symbolDivAlg_coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (complexToSymbolDivAlg d (A i j₁ j₂)).1 * (G i).1 = _
      rw [complexToSymbolDivAlg_coe_eq, Matrix.smul_mul, Matrix.one_mul]
    rw [blockFlatten, Matrix.of_apply, hM₀_val, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, Matrix.map_apply]
      rw [mul_comm]
  have hflat_eq : blockFlatten M₀ =
      P_mat.map (MvPolynomial.eval fun iab ↦ (m iab : SymbolField)) := by
    rw [hflat_blowup]; refine Matrix.ext fun ⟨k, j₁⟩ ⟨l, j₂⟩ ↦ ?_; dsimp only [P_mat]
    rw [Matrix.sum_apply, Matrix.map_apply, Matrix.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [P_term, kroneckerMap_apply, Matrix.sum_apply, hG_val]
  have hr_ge : r ≤ (blockFlatten M₀).rank := by
    rw [hflat_eq]; refine rank_ge_iff_submatrix_det.mpr ⟨f_sub, g_sub, ?_⟩
    change ((P_mat.submatrix f_sub g_sub).map
      (MvPolynomial.eval fun iab ↦ (m iab : SymbolField))).det ≠ 0
    rw [map_ringHom_det]; exact hm_eval
  have hr_le : (blockFlatten M₀).rank ≤ r := by
    rw [hflat_blowup]
    exact (blowup_rank_le_maxBlowupRank d _ _).trans_eq
      (maxBlowupRank_map_ringHom d A (algebraMap ℂ SymbolField))
  have hr_eq := le_antisymm hr_le hr_ge
  rw [rank_blockFlatten] at hr_eq; exact ⟨G, hr_eq.symm⟩

/-- **Blow-Up Rank Divisibility**: for every `d ≥ 1` and every complex matrix tuple
`A : ι → Matrix n n ℂ`, `d` divides `maxBlowupRank d A`. -/
theorem dvd_maxBlowupRank {ι n : Type*} [Fintype ι] [Fintype n] {d : ℕ} (hd : 1 ≤ d)
    (A : ι → Matrix n n ℂ) : d ∣ maxBlowupRank d A := by
  have : Fact (1 ≤ d) := ⟨hd⟩
  obtain ⟨G, hG⟩ := exists_symbolDivAlg_witness d A; exact ⟨_, hG⟩

end SymbolDivisionAlgebra

section WongAugmentationAndIntegerWitness

private def piOpEquiv (m D : Type*) [Semiring D] : (m → D) ≃ₗ[Dᵐᵒᵖ] (m → Dᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x i)
  invFun x i := MulOpposite.unop (x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := funext fun i ↦ by
    change MulOpposite.op (x i * c.unop) = c * MulOpposite.op (x i)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

private lemma finite_pi_op (m D : Type*) [Finite m] [DivisionRing D] :
    Module.Finite Dᵐᵒᵖ (m → D) := Module.Finite.equiv (piOpEquiv m D).symm

private lemma blowup_rank_lt_of_hasCShrunkSubspace {ι n F : Type*} [Fintype ι] [Fintype n]
    [Field F] {r d : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card n) (hd : 1 ≤ d)
    {A : ι → Matrix n n F} (h : HasCShrunkSubspace (Fintype.card n - r + 1) A) :
    maxBlowupRank d A < d * r := by
  rw [hasCShrunkSubspace_def] at h; rcases h with ⟨U, hU⟩
  rw [isCShrunkSubspace_def] at hU; rcases hU with ⟨W, hUW, hdim⟩
  have hr_sub : (r - 1) + 1 = r := by omega
  have hn_sub : (Fintype.card n - r) + r = Fintype.card n := by omega
  let liftSub (S : Submodule F (n → F)) : Submodule F (Fin d × n → F) :=
    { carrier := { x | ∀ k : Fin d, (fun j ↦ x (k, j)) ∈ S }, zero_mem' := fun _ ↦ S.zero_mem
      add_mem' := fun hx hy k ↦ S.add_mem (hx k) (hy k)
      smul_mem' := fun c _ hx k ↦ S.smul_mem c (hx k) }
  have hfinrank_lift : ∀ S : Submodule F (n → F),
      Module.finrank F (liftSub S) = d * Module.finrank F S := fun S ↦ by
    let e : liftSub S ≃ₗ[F] (Fin d → S) :=
      { toFun := fun x k ↦ ⟨fun j ↦ x.1 (k, j), x.2 k⟩
        invFun := fun f ↦ ⟨fun kj ↦ (f kj.1).1 kj.2, fun k ↦ (f k).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hM_bound : ∀ D : ι → Matrix (Fin d) (Fin d) F,
      (∑ i, D i ⊗ₖ A i).rank ≤ d * (r - 1) := fun D ↦ by
    let M := ∑ i, D i ⊗ₖ A i
    have hmap : (liftSub U).map M.mulVecLin ≤ liftSub W := by
      rintro _ ⟨x, hx, rfl⟩ k
      have hsingle : ∀ i : ι, (fun j₁ ↦ ((D i ⊗ₖ A i) *ᵥ x) (k, j₁)) =
          ∑ l : Fin d, D i k l • ((A i) *ᵥ (fun j₂ ↦ x (l, j₂))) := fun i ↦ funext fun j₁ ↦ by
        simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      have htot : (fun j₁ ↦ (M *ᵥ x) (k, j₁)) =
          ∑ i : ι, (fun j₁ ↦ ((D i ⊗ₖ A i) *ᵥ x) (k, j₁)) := funext fun j₁ ↦ by
        simp only [M, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
        exact Finset.sum_comm
      rw [mulVecLin_apply, htot]; refine W.sum_mem fun i _ ↦ ?_
      rw [hsingle]; exact W.sum_mem fun l _ ↦ W.smul_mem _ (hUW i ⟨_, hx l, rfl⟩)
    let f_res := M.mulVecLin.domRestrict (liftSub U)
    have hrng : LinearMap.range f_res ≤ liftSub W := by
      rintro _ ⟨x, rfl⟩; exact hmap ⟨x.1, x.2, rfl⟩
    let inc : LinearMap.ker f_res →ₗ[F] LinearMap.ker M.mulVecLin :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinc_inj : Function.Injective inc := fun z₁ z₂ h ↦ Subtype.ext (Subtype.ext
      (congrArg (fun w : LinearMap.ker M.mulVecLin ↦ w.1) h))
    have hker_le := LinearMap.finrank_le_finrank_of_injective hinc_inj
    have hrn1 := f_res.finrank_range_add_finrank_ker
    have hrn2 := M.mulVecLin.finrank_range_add_finrank_ker
    rw [hfinrank_lift U] at hrn1
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrn2
    have hrng_le := (Submodule.finrank_mono hrng).trans_eq (hfinrank_lift W)
    have hrank_def : M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
    nlinarith
  rw [maxBlowupRank_def]
  have hsup_le : sSup { rk : ℕ | ∃ D : ι → Matrix (Fin d) (Fin d) F,
      (∑ i, D i ⊗ₖ A i).rank = rk } ≤ d * (r - 1) := by
    refine csSup_le ⟨(∑ i : ι, (0 : Matrix (Fin d) (Fin d) F) ⊗ₖ A i).rank, 0, rfl⟩ ?_
    rintro _ ⟨D, rfl⟩; exact hM_bound D
  exact hsup_le.trans_lt (by nlinarith)

private lemma hasCShrunkSubspace_of_kronecker_one {ι n E : Type*} [Fintype n] [Field E]
    {d c₀ : ℕ} (hc₀ : 1 ≤ c₀) {B : ι → Matrix n n E}
    {U W : Submodule E (Fin d × n → E)}
    (hUW : ∀ i, U.map (((1 : Matrix (Fin d) (Fin d) E) ⊗ₖ B i).mulVecLin) ≤ W)
    (hdim : Module.finrank E W + (d * (c₀ - 1) + 1) ≤ Module.finrank E U) :
    HasCShrunkSubspace c₀ B := by
  let filtSub (m : ℕ) (V : Submodule E (Fin d × n → E)) : Submodule E (Fin d × n → E) :=
    { carrier := { x | x ∈ V ∧ ∀ (k : Fin d) (j : n), k.1 < m → x (k, j) = 0 }
      zero_mem' := ⟨V.zero_mem, fun _ _ _ ↦ rfl⟩
      add_mem' := fun hx hy ↦
        ⟨V.add_mem hx.1 hy.1, fun k j hk ↦ by simp [hx.2 k j hk, hy.2 k j hk]⟩
      smul_mem' := fun r _ hx ↦ ⟨V.smul_mem r hx.1, fun k j hk ↦ by simp [hx.2 k j hk]⟩ }
  let sliceMap (k : Fin d) (V : Submodule E (Fin d × n → E)) : filtSub k.1 V →ₗ[E] (n → E) :=
    { toFun := fun x j ↦ x.1 (k, j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sliceSub (k : Fin d) (V : Submodule E (Fin d × n → E)) : Submodule E (n → E) :=
    LinearMap.range (sliceMap k V)
  have hstep : ∀ (k : Fin d) (V : Submodule E (Fin d × n → E)),
      Module.finrank E (filtSub k.1 V) =
        Module.finrank E (sliceSub k V) + Module.finrank E (filtSub (k.1 + 1) V) := fun k V ↦ by
    let e_ker : LinearMap.ker (sliceMap k V) ≃ₗ[E] filtSub (k.1 + 1) V :=
      { toFun := fun z ↦ ⟨z.1.1, z.1.2.1, fun k' j hk' ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq
          · exact z.1.2.2 k' j hlt
          · rw [show k' = k from Fin.ext heq]; exact congrFun z.2 j⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1, fun k' j hk' ↦ y.2.2 k' j (Nat.lt_succ_of_lt hk')⟩,
          funext fun j ↦ y.2.2 k j (Nat.lt_succ_self k.1)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hrn := (sliceMap k V).finrank_range_add_finrank_ker
    rw [e_ker.finrank_eq] at hrn; exact hrn.symm
  have hslice_map : ∀ (k : Fin d) (i : ι),
      (sliceSub k U).map (B i).mulVecLin ≤ sliceSub k W := fun k i ↦ by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    let z := ((1 : Matrix (Fin d) (Fin d) E) ⊗ₖ B i) *ᵥ x.1
    have hz_blk : ∀ k' : Fin d, (fun j₁ ↦ z (k', j₁)) = (B i) *ᵥ (fun j₂ ↦ x.1 (k', j₂)) :=
      fun k' ↦ funext fun j₁ ↦ by
        simp only [z, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k']
        · simp
        · intro l _ hlk'; simp [Ne.symm hlk']
        · intro hk'; exact absurd (Finset.mem_univ k') hk'
    refine ⟨⟨z, hUW i ⟨x.1, x.2.1, rfl⟩, fun k' j₁ hk' ↦ ?_⟩, ?_⟩
    · have h0 : (fun j₂ ↦ x.1 (k', j₂)) = 0 := funext fun j₂ ↦ x.2.2 k' j₂ hk'
      simpa [h0] using congrFun (hz_blk k') j₁
    · change (fun j₁ ↦ z (k, j₁)) = (B i) *ᵥ (fun j₂ ↦ x.1 (k, j₂)); exact hz_blk k
  by_contra hnot
  have hall : ∀ k : Fin d,
      Module.finrank E (sliceSub k U) ≤ Module.finrank E (sliceSub k W) + (c₀ - 1) := fun k ↦ by
    by_contra hk; apply hnot; rw [hasCShrunkSubspace_def]
    exact ⟨sliceSub k U, (isCShrunkSubspace_def _ _ _).mpr ⟨sliceSub k W, hslice_map k, by omega⟩⟩
  have hind : ∀ p ≤ d, Module.finrank E (filtSub (d - p) U) ≤
      Module.finrank E (filtSub (d - p) W) + p * (c₀ - 1) := by
    intro p; induction p with
    | zero =>
      intro _; have hbot : ∀ V, filtSub d V = ⊥ := fun V ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦
        funext fun ⟨k, j⟩ ↦ hx.2 k j k.2
      rw [Nat.sub_zero, hbot U, hbot W, finrank_bot]; omega
    | succ p ih =>
      intro hp; let k₀ : Fin d := ⟨d - (p + 1), by omega⟩
      have hk₀_succ : k₀.1 + 1 = d - p := by dsimp [k₀]; omega
      have hU0 := hstep k₀ U; have hW0 := hstep k₀ W; rw [hk₀_succ] at hU0 hW0
      have hih := ih (by omega); have hk₀ := hall k₀; dsimp [k₀] at hU0 hW0; nlinarith
  have hfilt0 : ∀ V, filtSub 0 V = V := fun V ↦ le_antisymm (fun _ hx ↦ hx.1)
    (fun _ hx ↦ ⟨hx, fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩)
  have htop := hind d le_rfl; rw [Nat.sub_self, hfilt0 U, hfilt0 W] at htop; omega

private lemma exists_common_denom {α : Type*} [Finite α] (x : α → SymbolField) :
    ∃ (q₀ : MvPolynomial (Fin 2) ℂ) (p : α → MvPolynomial (Fin 2) ℂ), q₀ ≠ 0 ∧ ∀ a : α,
      algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField q₀ * x a =
        algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (p a) := by
  classical
  let instFT : Fintype α := Fintype.ofFinite α
  choose pq hpq using fun a ↦ IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) ℂ)) (x a)
  refine ⟨∏ a : α, (pq a).2.1, fun a ↦ (pq a).1 * ∏ b ∈ Finset.univ.erase a, (pq b).2.1,
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ nonZeroDivisors.ne_zero (pq a).2.2, fun a ↦ ?_⟩
  have hsp := (Finset.mul_prod_erase Finset.univ (fun b ↦ (pq b).2.1) (Finset.mem_univ a)).symm
  rw [hsp, map_mul, map_mul]
  calc (algebraMap _ SymbolField (pq a).2.1 *
          algebraMap _ SymbolField (∏ b ∈ Finset.univ.erase a, (pq b).2.1)) * x a
      = (x a * algebraMap _ SymbolField (pq a).2.1) *
          algebraMap _ SymbolField (∏ b ∈ Finset.univ.erase a, (pq b).2.1) := by ring
    _ = _ := by rw [hpq a]

private lemma hasCShrunkSubspace_symbolField_of_symbolDivAlg {ι n : Type*} [Fintype n]
    {d c₀ : ℕ} [Fact (1 ≤ d)] (hc₀ : 1 ≤ c₀) {A : ι → Matrix n n ℂ}
    {U_div W_div : Submodule (SymbolDivAlg d)ᵐᵒᵖ (n → SymbolDivAlg d)}
    (hUW : ∀ i, U_div.map ((A i).map (complexToSymbolDivAlg d)).rightMulVecLin ≤ W_div)
    (hdim : Module.finrank (SymbolDivAlg d)ᵐᵒᵖ W_div + c₀ ≤
      Module.finrank (SymbolDivAlg d)ᵐᵒᵖ U_div) :
    HasCShrunkSubspace c₀ (fun i ↦ (A i).map (algebraMap ℂ SymbolField)) := by
  classical
  have hd : 1 ≤ d := Fact.out
  have hc₀_sub : (c₀ - 1) + 1 = c₀ := by omega
  have : Module.Finite (SymbolDivAlg d)ᵐᵒᵖ (n → SymbolDivAlg d) := finite_pi_op n (SymbolDivAlg d)
  set u := Module.finrank (SymbolDivAlg d)ᵐᵒᵖ U_div
  set w := Module.finrank (SymbolDivAlg d)ᵐᵒᵖ W_div
  let bU := Module.finBasis (SymbolDivAlg d)ᵐᵒᵖ U_div
  let bW := Module.finBasis (SymbolDivAlg d)ᵐᵒᵖ W_div
  let MU : Matrix n (Fin u) (SymbolDivAlg d) := of fun j p ↦ (bU p : n → SymbolDivAlg d) j
  let MW : Matrix n (Fin w) (SymbolDivAlg d) := of fun j q ↦ (bW q : n → SymbolDivAlg d) j
  have hMU_li : LinearIndependent (SymbolDivAlg d)ᵐᵒᵖ (fun p : Fin u ↦ MU.col p) :=
    bU.linearIndependent.map' U_div.subtype U_div.ker_subtype
  let uFin : Finset (Fin u) := Finset.univ
  have hMU_ge := MU.card_le_divRingRank_of_linearIndependent_cols (s := uFin)
    (hMU_li.comp (Subtype.val : uFin → Fin u) Subtype.val_injective)
  rw [Finset.card_univ, Fintype.card_fin] at hMU_ge
  have hMU_rk : MU.divRingRank = u :=
    le_antisymm (MU.divRingRank_le_card_cols.trans_eq (Fintype.card_fin u)) hMU_ge
  let C_div (i : ι) : Matrix (Fin w) (Fin u) (SymbolDivAlg d) := of fun q p ↦
    (bW.repr ⟨((A i).map (complexToSymbolDivAlg d)) *ᵥ (bU p : n → SymbolDivAlg d),
      hUW i ⟨bU p, (bU p).2, rfl⟩⟩ q).unop
  have hfac_div : ∀ i, (A i).map (complexToSymbolDivAlg d) * MU = MW * C_div i := fun i ↦
    Matrix.ext fun j p ↦ by
      have hrepr := congrArg (fun v : W_div ↦ (v : n → SymbolDivAlg d) j)
        (bW.sum_repr ⟨((A i).map (complexToSymbolDivAlg d)) *ᵥ (bU p : n → SymbolDivAlg d),
          hUW i ⟨bU p, (bU p).2, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        MulOpposite.smul_eq_mul_unop] at hrepr
      simpa [MU, MW, C_div, Matrix.mul_apply, mulVec, dotProduct] using hrepr.symm
  have hflat_A : ∀ i, blockFlatten ((A i).map (complexToSymbolDivAlg d)) =
      (1 : Matrix (Fin d) (Fin d) SymbolField) ⊗ₖ (A i).map (algebraMap ℂ SymbolField) := fun i ↦
    Matrix.ext fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ ↦ by
      simp only [blockFlatten, of_apply, Matrix.map_apply, complexToSymbolDivAlg_coe_eq,
        Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, Matrix.one_apply]
      by_cases hk : k₁ = k₂ <;> simp [hk, mul_comm]
  let U_big := LinearMap.range (blockFlatten MU).mulVecLin
  let W_big := LinearMap.range (blockFlatten MW).mulVecLin
  have hU_rk : Module.finrank SymbolField U_big = d * u :=
    (rank_blockFlatten MU).trans (by rw [hMU_rk])
  have hW_rk : Module.finrank SymbolField W_big ≤ d * w :=
    (rank_blockFlatten MW).trans_le (Nat.mul_le_mul_left d
      (MW.divRingRank_le_card_cols.trans_eq (Fintype.card_fin w)))
  refine hasCShrunkSubspace_of_kronecker_one hc₀ (U := U_big) (W := W_big)
    (fun i ↦ ?_) (by nlinarith)
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨(blockFlatten (C_div i)) *ᵥ x, ?_⟩
  change (blockFlatten MW) *ᵥ ((blockFlatten (C_div i)) *ᵥ x) =
    ((1 : Matrix (Fin d) (Fin d) SymbolField) ⊗ₖ (A i).map (algebraMap ℂ SymbolField)) *ᵥ
      ((blockFlatten MU) *ᵥ x)
  rw [mulVec_mulVec, ← blockFlatten_mul, ← hfac_div i, blockFlatten_mul, hflat_A i, mulVec_mulVec]

private lemma hasCShrunkSubspace_of_symbolField {ι n : Type*} [Finite ι] [Fintype n]
    {c₀ : ℕ} {A : ι → Matrix n n ℂ}
    (hsf : HasCShrunkSubspace c₀ (fun i ↦ (A i).map (algebraMap ℂ SymbolField))) :
    HasCShrunkSubspace c₀ A := by
  classical
  obtain ⟨u', w', MU', MW', C_sf, hMU'_rk, hdim_sf, hfac_sf⟩ :=
    (hasCShrunkSubspace_iff_exists_fac c₀ _).mp hsf
  obtain ⟨f_sub, g_sub, hdet_MU'⟩ :=
    rank_ge_iff_submatrix_det.mp hMU'_rk.ge
  let entries : (n × Fin u') ⊕ (n × Fin w') ⊕ (ι × Fin w' × Fin u') → SymbolField :=
    Sum.elim (fun jr ↦ MU' jr.1 jr.2)
      (Sum.elim (fun js ↦ MW' js.1 js.2) (fun isr ↦ C_sf isr.1 isr.2.1 isr.2.2))
  obtain ⟨q₀, p_ent, hq₀, hp_ent⟩ := exists_common_denom entries
  let MU_p : Matrix n (Fin u') (MvPolynomial (Fin 2) ℂ) := of fun j r ↦ p_ent (Sum.inl (j, r))
  let MW_p : Matrix n (Fin w') (MvPolynomial (Fin 2) ℂ) :=
    of fun j s ↦ p_ent (Sum.inr (Sum.inl (j, s)))
  let C_p (i : ι) : Matrix (Fin w') (Fin u') (MvPolynomial (Fin 2) ℂ) :=
    of fun s r ↦ p_ent (Sum.inr (Sum.inr (i, s, r)))
  set q_sf := algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField q₀
  have hq_sf : q_sf ≠ 0 := fun h0 ↦
    hq₀ (IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) SymbolField (h0.trans (map_zero _).symm))
  have hMU_p : q_sf • MU' = MU_p.map (algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField) :=
    Matrix.ext fun j r ↦ hp_ent (Sum.inl (j, r))
  have hfac_p : ∀ i, q₀ • ((A i).map MvPolynomial.C * MU_p) = MW_p * C_p i := fun i ↦
    Matrix.ext fun j r ↦ IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) SymbolField <| by
      have hmul := congrArg (fun M : Matrix n (Fin u') SymbolField ↦
        (q_sf * q_sf) * M j r) (hfac_sf i)
      let P_lhs : Matrix n (Fin u') (MvPolynomial (Fin 2) ℂ) :=
        q₀ • ((A i).map MvPolynomial.C * MU_p)
      have hlhs : (q_sf * q_sf) * ((A i).map (algebraMap ℂ SymbolField) * MU') j r =
          algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField (P_lhs j r) := by
        simp only [P_lhs, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          map_mul, map_sum, Finset.mul_sum,
          IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) SymbolField]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkr := hp_ent (Sum.inl (k, r)); change q_sf * MU' k r = _ at hkr
        calc (q_sf * q_sf) * (algebraMap _ SymbolField (MvPolynomial.C (A i j k)) * MU' k r)
            = q_sf * (algebraMap _ SymbolField (MvPolynomial.C (A i j k)) *
                (q_sf * MU' k r)) := by ring
          _ = _ := by rw [hkr]; rfl
      have hrhs : (q_sf * q_sf) * (MW' * C_sf i) j r =
          algebraMap (MvPolynomial (Fin 2) ℂ) SymbolField ((MW_p * C_p i) j r) := by
        simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have h1 := hp_ent (Sum.inr (Sum.inl (j, s))); change q_sf * MW' j s = _ at h1
        have h2 := hp_ent (Sum.inr (Sum.inr (i, s, r))); change q_sf * C_sf i s r = _ at h2
        calc (q_sf * q_sf) * (MW' j s * C_sf i s r) =
              (q_sf * MW' j s) * (q_sf * C_sf i s r) := by ring
          _ = _ := by rw [h1, h2]; rfl
      exact hlhs.symm.trans (hmul.trans hrhs)
  have hdet_p : (MU_p.submatrix f_sub g_sub).det ≠ 0 := fun h0 ↦ by
    have h1 : ((MU_p.map (algebraMap _ SymbolField)).submatrix f_sub g_sub).det = 0 := by
      change ((MU_p.submatrix f_sub g_sub).map (algebraMap _ SymbolField)).det = 0
      rw [map_ringHom_det, h0, map_zero]
    have hsub_smul : (q_sf • MU').submatrix f_sub g_sub = q_sf • (MU'.submatrix f_sub g_sub) := rfl
    rw [← hMU_p, hsub_smul, Matrix.det_smul, Fintype.card_fin] at h1
    exact mul_ne_zero (pow_ne_zero u' hq_sf) hdet_MU' h1
  obtain ⟨pt, _, _, _, hpt⟩ :=
    MvPolynomial.exists_nat_eval_ne_zero_le_totalDegree (mul_ne_zero hq₀ hdet_p)
  rw [map_mul] at hpt
  let ev := MvPolynomial.eval fun k : Fin 2 ↦ (pt k : ℂ)
  let MU_C := MU_p.map ev; let MW_C := MW_p.map ev
  have hMU_C_ge : u' ≤ MU_C.rank := rank_ge_iff_submatrix_det.mpr
    ⟨f_sub, g_sub, by
      change ((MU_p.submatrix f_sub g_sub).map ev).det ≠ 0
      rw [map_ringHom_det]; exact right_ne_zero_of_mul hpt⟩
  have hMU_C_rk : MU_C.rank = u' := le_antisymm
    ((MU_C.divRingRank_eq_rank_of_field.symm.trans_le MU_C.divRingRank_le_card_cols).trans_eq
      (Fintype.card_fin u')) hMU_C_ge
  refine (hasCShrunkSubspace_iff_exists_fac c₀ A).mpr
    ⟨u', w', MU_C, MW_C, fun i ↦ (ev q₀)⁻¹ • (C_p i).map ev, hMU_C_rk, hdim_sf, fun i ↦ ?_⟩
  have hmap := congrArg (Matrix.map · ev) (hfac_p i)
  have hl : (q₀ • ((A i).map MvPolynomial.C * MU_p)).map ev = ev q₀ • (A i * MU_C) := by
    ext j r; simp [ev, MU_C, Matrix.mul_apply, Finset.mul_sum]
  rw [hl, Matrix.map_mul] at hmap
  rw [Matrix.mul_smul, ← hmap, smul_smul, inv_mul_cancel₀ (left_ne_zero_of_mul hpt), one_smul]

private def HasWongPath {ι m D : Type*} [Fintype m] [DivisionRing D]
    (M₀ : Matrix m m D) (B : ι → Matrix m m D) : ℕ → (m → D) → Prop
  | 0, u => M₀ *ᵥ u = 0
  | s + 1, u => ∃ (i : ι) (v : m → D), HasWongPath M₀ B s v ∧ M₀ *ᵥ u = B i *ᵥ v

private lemma unpack_wongPath {ι m D : Type*} [Fintype m] [DivisionRing D]
    (M₀ : Matrix m m D) (B : ι → Matrix m m D) :
    ∀ (s : ℕ) {v : m → D}, HasWongPath M₀ B s v → ∀ (i_last : ι),
      ∃ (u : Fin (s + 1) → m → D) (idx : Fin (s + 1) → ι),
        M₀ *ᵥ u 0 = 0 ∧ (∀ r : Fin s, M₀ *ᵥ u r.succ = B (idx r.castSucc) *ᵥ u r.castSucc) ∧
        u (Fin.last s) = v ∧ idx (Fin.last s) = i_last
  | 0, v, hv, i_last => ⟨fun _ ↦ v, fun _ ↦ i_last, hv, fun r ↦ Fin.elim0 r, rfl, rfl⟩
  | s + 1, v, ⟨i_prev, v_prev, hprev, heq⟩, i_last => by
    obtain ⟨u', idx', hu0, hstep, hulast, hilast⟩ := unpack_wongPath M₀ B s hprev i_prev
    refine ⟨Fin.snoc u' v, Fin.snoc idx' i_last, ?_, fun r ↦ ?_,
      Fin.snoc_last _ _, Fin.snoc_last _ _⟩
    · rw [show (0 : Fin (s + 2)) = (0 : Fin (s + 1)).castSucc from rfl, Fin.snoc_castSucc]
      exact hu0
    · by_cases hr : r = Fin.last s
      · subst hr; rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc,
          hulast, hilast, heq]
      · let r₀ : Fin s := ⟨r.1, by have := r.2; have : r.1 ≠ s := fun h ↦ hr (Fin.ext h); omega⟩
        rw [show r.succ = r₀.succ.castSucc from Fin.ext rfl,
          show r.castSucc = r₀.castSucc.castSucc from Fin.ext rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep r₀

private def bidiagMat {ι m D : Type*} [Zero D] [Sub D]
    (M₀ : Matrix m m D) (B : ι → Matrix m m D) (t : ℕ) (idx : Fin t → ι) :
    Matrix (Fin (t + 1) × m) (Fin (t + 1) × m) D :=
  Matrix.of fun tj₁ tj₂ ↦
    (if tj₁.1 = tj₂.1 then M₀ tj₁.2 tj₂.2 else 0) -
    (if h : tj₂.1.1 + 1 = tj₁.1.1 then B (idx ⟨tj₂.1.1, by omega⟩) tj₁.2 tj₂.2 else 0)

private lemma mem_ker_bidiagMat_iff {ι m D : Type*} [Fintype m] [DivisionRing D]
    (M₀ : Matrix m m D) (B : ι → Matrix m m D) (t : ℕ) (idx : Fin t → ι)
    (y : Fin (t + 1) × m → D) :
    y ∈ LinearMap.ker (bidiagMat M₀ B t idx).rightMulVecLin ↔
      M₀ *ᵥ (fun j ↦ y (0, j)) = 0 ∧
      ∀ r : Fin t, M₀ *ᵥ (fun j ↦ y (r.succ, j)) = B (idx r) *ᵥ (fun j ↦ y (r.castSucc, j)) := by
  have hzero : ∀ j₁ : m,
      (bidiagMat M₀ B t idx *ᵥ y) (0, j₁) = (M₀ *ᵥ (fun j₂ ↦ y (0, j₂))) j₁ := fun j₁ ↦ by
    conv_lhs => simp only [bidiagMat, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, sub_mul,
      Finset.sum_sub_distrib]
    have h1 : (∑ t₂ : Fin (t + 1), ∑ j₂ : m,
        (if (0 : Fin (t + 1)) = t₂ then M₀ j₁ j₂ else 0) * y (t₂, j₂)) =
        (M₀ *ᵥ (fun j₂ ↦ y (0, j₂))) j₁ := by
      rw [Finset.sum_eq_single 0]
      · simp [mulVec, dotProduct]
      · intro t₂ _ ht₂; simp [Ne.symm ht₂]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have h2 : (∑ t₂ : Fin (t + 1), ∑ j₂ : m,
        (if h : t₂.1 + 1 = (0 : Fin (t + 1)).1 then
          B (idx ⟨t₂.1, by omega⟩) j₁ j₂ else 0) * y (t₂, j₂)) = 0 :=
      Finset.sum_eq_zero fun t₂ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        split_ifs with h
        · exact absurd h (by dsimp; omega)
        · exact zero_mul _
    rw [h1, h2, sub_zero]
  have hsucc : ∀ (r : Fin t) (j₁ : m),
      (bidiagMat M₀ B t idx *ᵥ y) (r.succ, j₁) = (M₀ *ᵥ (fun j₂ ↦ y (r.succ, j₂))) j₁ -
        (B (idx r) *ᵥ (fun j₂ ↦ y (r.castSucc, j₂))) j₁ := fun r j₁ ↦ by
    conv_lhs => simp only [bidiagMat, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, sub_mul,
      Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single r.succ]
      · simp [mulVec, dotProduct]
      · intro t₂ _ ht₂; simp [Ne.symm ht₂]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [Finset.sum_eq_single r.castSucc]
      · refine (Finset.sum_congr rfl fun j₂ _ ↦ ?_)
        split_ifs with h
        · rfl
        · exact absurd rfl h
      · intro t₂ _ ht₂
        refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
        split_ifs with h
        · exact absurd (Fin.ext (by dsimp at h ⊢; omega)) ht₂
        · exact zero_mul _
      · intro h0; exact absurd (Finset.mem_univ _) h0
  constructor
  · intro hy; have h0 : bidiagMat M₀ B t idx *ᵥ y = 0 := hy
    exact ⟨funext fun j₁ ↦ by rw [← hzero]; exact congrFun h0 (0, j₁),
      fun r ↦ funext fun j₁ ↦ sub_eq_zero.mp (by rw [← hsucc]; exact congrFun h0 (r.succ, j₁))⟩
  · rintro ⟨hy0, hys⟩; change bidiagMat M₀ B t idx *ᵥ y = 0; ext ⟨t₁, j₁⟩
    refine Fin.cases ?_ (fun r ↦ ?_) t₁
    · rw [hzero, Pi.zero_apply]; exact congrFun hy0 j₁
    · rw [hsucc, Pi.zero_apply, sub_eq_zero]; exact congrFun (hys r) j₁

private lemma bidiag_divRingRank_ge {ι m D : Type*} [Fintype m] [DivisionRing D]
    (M₀ : Matrix m m D) (B : ι → Matrix m m D) (s : ℕ)
    (u : Fin (s + 1) → m → D) (idx : Fin (s + 1) → ι) (hu0 : M₀ *ᵥ u 0 = 0)
    (hstep_u : ∀ r : Fin s, M₀ *ᵥ u r.succ = B (idx r.castSucc) *ᵥ u r.castSucc)
    (hnot_rng : B (idx (Fin.last s)) *ᵥ u (Fin.last s) ∉ LinearMap.range M₀.rightMulVecLin) :
    ((s + 1) + 1) * M₀.divRingRank + 1 ≤ (bidiagMat M₀ B (s + 1) idx).divRingRank := by
  set c := M₀.divRingRank
  have hc_le : c ≤ Fintype.card m := M₀.divRingRank_le_card_cols
  have hker_M₀ : Module.finrank Dᵐᵒᵖ (LinearMap.ker M₀.rightMulVecLin) = Fintype.card m - c := by
    have hrn := M₀.finrank_ker_rightMulVecLin_add_divRingRank; omega
  have hproj_step : ∀ (t : ℕ) (idx_t : Fin (t + 1) → ι),
      ∃ π : LinearMap.ker (bidiagMat M₀ B (t + 1) idx_t).rightMulVecLin →ₗ[Dᵐᵒᵖ]
          LinearMap.ker (bidiagMat M₀ B t (Fin.init idx_t)).rightMulVecLin,
        Module.finrank Dᵐᵒᵖ (LinearMap.ker π) = Fintype.card m - c ∧
        ∀ y, (π y).1 = fun rj ↦ y.1 (rj.1.castSucc, rj.2) := fun t idx_t ↦ by
    let raw := LinearMap.funLeft Dᵐᵒᵖ D (Prod.map (Fin.castSucc (n := t + 1)) (@id m))
    let π : LinearMap.ker (bidiagMat M₀ B (t + 1) idx_t).rightMulVecLin →ₗ[Dᵐᵒᵖ]
        LinearMap.ker (bidiagMat M₀ B t (Fin.init idx_t)).rightMulVecLin :=
      { toFun := fun y ↦ ⟨raw y.1, (mem_ker_bidiagMat_iff M₀ B t _ _).mpr <| by
          obtain ⟨hy0, hys⟩ := (mem_ker_bidiagMat_iff M₀ B (t + 1) idx_t y.1).mp y.2
          refine ⟨hy0, fun r ↦ ?_⟩
          simpa [raw, Fin.init, ← Fin.castSucc_succ] using hys r.castSucc⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (raw.map_add y₁.1 y₂.1)
        map_smul' := fun a y ↦ Subtype.ext (raw.map_smul a y.1) }
    let e_ker : LinearMap.ker π ≃ₗ[Dᵐᵒᵖ] LinearMap.ker M₀.rightMulVecLin :=
      { toFun := fun z ↦ ⟨fun j ↦ z.1.1 (Fin.last (t + 1), j), by
          have heq := ((mem_ker_bidiagMat_iff M₀ B (t + 1) idx_t z.1.1).mp z.1.2).2 (Fin.last t)
          have h0 : (fun j ↦ z.1.1 ((Fin.last t).castSucc, j)) = 0 := funext fun j ↦
            congrFun (congrArg Subtype.val z.2) (Fin.last t, j)
          rw [Fin.succ_last, h0, mulVec_zero] at heq; exact heq⟩
        invFun := fun w ↦ ⟨⟨fun pj ↦ if pj.1 = Fin.last (t + 1) then w.1 pj.2 else 0,
          (mem_ker_bidiagMat_iff M₀ B (t + 1) idx_t _).mpr ⟨by
            rw [show (fun j ↦ if (0 : Fin (t + 2)) = Fin.last (t + 1) then w.1 j else 0) = 0 by
              ext; simp [show (0 : Fin (t + 2)) ≠ Fin.last (t + 1) from
                fun h ↦ by have := congrArg Fin.val h; simp at this]]
            exact mulVec_zero M₀, fun r ↦ by
              rw [show (fun j ↦ if r.castSucc = Fin.last (t + 1) then w.1 j else 0) = 0 by
                ext; simp [Fin.castSucc_ne_last], mulVec_zero]
              by_cases hrs : r.succ = Fin.last (t + 1)
              · rw [show (fun j ↦ if r.succ = Fin.last (t + 1) then w.1 j else 0) = w.1 by
                  ext; simp [hrs]]; exact w.2
              · rw [show (fun j ↦ if r.succ = Fin.last (t + 1) then w.1 j else 0) = 0 by
                  ext; simp [hrs]]; exact mulVec_zero M₀⟩⟩,
          Subtype.ext <| funext fun ⟨r, j⟩ ↦ by dsimp [π, raw]; simp [Fin.castSucc_ne_last]⟩
        left_inv := fun z ↦ Subtype.ext <| Subtype.ext <| funext fun ⟨p, j⟩ ↦ by
          refine Fin.lastCases (by dsimp; simp) (fun r ↦ ?_) p
          dsimp; simp only [Fin.castSucc_ne_last, ↓reduceIte]
          exact (congrFun (congrArg Subtype.val z.2) (r, j)).symm
        right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by dsimp; simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨π, e_ker.finrank_eq.trans hker_M₀, fun _ ↦ rfl⟩
  have hker_bound : ∀ (t : ℕ) (idx_t : Fin t → ι),
      Module.finrank Dᵐᵒᵖ (LinearMap.ker (bidiagMat M₀ B t idx_t).rightMulVecLin) ≤
        (t + 1) * (Fintype.card m - c) := by
    intro t; induction t with
    | zero =>
      intro idx_0
      let e0 : LinearMap.ker (bidiagMat M₀ B 0 idx_0).rightMulVecLin ≃ₗ[Dᵐᵒᵖ]
          LinearMap.ker M₀.rightMulVecLin :=
        { toFun := fun y ↦ ⟨fun j ↦ y.1 (0, j), ((mem_ker_bidiagMat_iff M₀ B 0 idx_0 y.1).mp y.2).1⟩
          invFun := fun z ↦ ⟨fun pj ↦ z.1 pj.2,
            (mem_ker_bidiagMat_iff M₀ B 0 idx_0 _).mpr ⟨z.2, fun r ↦ Fin.elim0 r⟩⟩
          left_inv := fun y ↦ Subtype.ext <| funext fun ⟨p, j⟩ ↦ by
            rw [show p = 0 from Fin.ext (by have := p.2; omega)]
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [e0.finrank_eq, hker_M₀]; omega
    | succ t ih =>
      intro idx_t
      have : Module.Finite Dᵐᵒᵖ (Fin (t + 2) × m → D) := finite_pi_op _ D
      have : Module.Finite Dᵐᵒᵖ (Fin (t + 1) × m → D) := finite_pi_op _ D
      obtain ⟨π, hker_π, _⟩ := hproj_step t idx_t
      have hrn := π.finrank_range_add_finrank_ker
      have hrng_le := Submodule.finrank_le (LinearMap.range π)
      have hih := ih (Fin.init idx_t)
      rw [hker_π] at hrn; rw [Nat.succ_mul]; omega
  have : Module.Finite Dᵐᵒᵖ (Fin ((s + 1) + 1) × m → D) := finite_pi_op _ D
  have : Module.Finite Dᵐᵒᵖ (Fin (s + 1) × m → D) := finite_pi_op _ D
  obtain ⟨π_s, hker_πs, hπs_val⟩ := hproj_step s idx
  let y_star : LinearMap.ker (bidiagMat M₀ B s (Fin.init idx)).rightMulVecLin :=
    ⟨fun rj ↦ u rj.1 rj.2, (mem_ker_bidiagMat_iff M₀ B s (Fin.init idx) _).mpr ⟨hu0, hstep_u⟩⟩
  have hy_not : y_star ∉ LinearMap.range π_s := by
    rintro ⟨y_ext, hy_eq⟩; apply hnot_rng
    have heq := ((mem_ker_bidiagMat_iff M₀ B (s + 1) idx y_ext.1).mp y_ext.2).2 (Fin.last s)
    have hcast : (fun j ↦ y_ext.1 ((Fin.last s).castSucc, j)) = u (Fin.last s) := funext fun j ↦
      (congrFun (hπs_val y_ext) (Fin.last s, j)).symm.trans
        (congrFun (congrArg Subtype.val hy_eq) (Fin.last s, j))
    rw [hcast] at heq; exact ⟨fun j ↦ y_ext.1 ((Fin.last s).succ, j), heq⟩
  have hrng_lt : Module.finrank Dᵐᵒᵖ (LinearMap.range π_s) <
      Module.finrank Dᵐᵒᵖ (LinearMap.ker (bidiagMat M₀ B s (Fin.init idx)).rightMulVecLin) :=
    Submodule.finrank_lt fun htop ↦ hy_not (by rw [htop]; trivial)
  have hrn_s := π_s.finrank_range_add_finrank_ker
  have hks := hker_bound s (Fin.init idx)
  have hker_top : Module.finrank Dᵐᵒᵖ
      (LinearMap.ker (bidiagMat M₀ B (s + 1) idx).rightMulVecLin) + 1 ≤
      ((s + 1) + 1) * (Fintype.card m - c) := by rw [hker_πs] at hrn_s; rw [Nat.succ_mul]; omega
  have hrn_H := (bidiagMat M₀ B (s + 1) idx).finrank_ker_rightMulVecLin_add_divRingRank
  have hmc_sub : (Fintype.card m - c) + c = Fintype.card m := by omega
  rw [Fintype.card_prod, Fintype.card_fin] at hrn_H; nlinarith

private lemma wong_step_divRing {ι m D : Type*} [Fintype m] [DivisionRing D]
    (M₀ : Matrix m m D) (B : ι → Matrix m m D) :
    (∃ U W : Submodule Dᵐᵒᵖ (m → D),
      (∀ i, U.map (B i).rightMulVecLin ≤ W) ∧
        Module.finrank Dᵐᵒᵖ W + (Fintype.card m - M₀.divRingRank) ≤ Module.finrank Dᵐᵒᵖ U) ∨
    ∃ (k : ℕ) (idx : Fin k → ι), 1 ≤ k ∧ k ≤ M₀.divRingRank + 1 ∧
      (k + 1) * M₀.divRingRank + 1 ≤ (bidiagMat M₀ B k idx).divRingRank := by
  have : Module.Finite Dᵐᵒᵖ (m → D) := finite_pi_op m D
  set c := M₀.divRingRank
  have hker_M₀ : Module.finrank Dᵐᵒᵖ (LinearMap.ker M₀.rightMulVecLin) = Fintype.card m - c := by
    have hrn := M₀.finrank_ker_rightMulVecLin_add_divRingRank; omega
  let V_span (t : ℕ) : Submodule Dᵐᵒᵖ (m → D) :=
    Submodule.span Dᵐᵒᵖ { u : m → D | ∃ s ≤ t, HasWongPath M₀ B s u }
  let W_span (t : ℕ) : Submodule Dᵐᵒᵖ (m → D) := ⨆ i : ι, (V_span t).map (B i).rightMulVecLin
  have hV0 : V_span 0 = LinearMap.ker M₀.rightMulVecLin := by
    have hset : { u : m → D | ∃ s ≤ 0, HasWongPath M₀ B s u } =
        (LinearMap.ker M₀.rightMulVecLin : Set (m → D)) := by ext u; simp [HasWongPath]
    rw [show V_span 0 = Submodule.span Dᵐᵒᵖ { u | ∃ s ≤ 0, HasWongPath M₀ B s u } from rfl,
      hset, Submodule.span_eq]
  have hW_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → W_span t₁ ≤ W_span t₂ := fun hle ↦
    iSup_mono fun i ↦ Submodule.map_mono
      (Submodule.span_mono fun _ ⟨s, hs, hp⟩ ↦ ⟨s, hs.trans hle, hp⟩)
  have hcomap : ∀ t, W_span t ≤ LinearMap.range M₀.rightMulVecLin →
      Module.finrank Dᵐᵒᵖ (V_span (t + 1)) =
        Module.finrank Dᵐᵒᵖ (W_span t) + (Fintype.card m - c) := by
    intro t hsub
    have hW_le_map : W_span t ≤ (V_span (t + 1)).map M₀.rightMulVecLin := by
      refine iSup_le fun i ↦ ?_
      rw [show V_span t = Submodule.span Dᵐᵒᵖ _ from rfl, LinearMap.map_span, Submodule.span_le]
      rintro _ ⟨v, ⟨s, hs, hv⟩, rfl⟩
      obtain ⟨u₀, hu₀⟩ := hsub (le_iSup (fun j ↦ (V_span t).map (B j).rightMulVecLin) i
        ⟨v, Submodule.subset_span ⟨s, hs, hv⟩, rfl⟩)
      exact ⟨u₀, Submodule.subset_span ⟨s + 1, Nat.succ_le_succ hs, i, v, hv, hu₀⟩, hu₀⟩
    have hle1 : V_span (t + 1) ≤ (W_span t).comap M₀.rightMulVecLin := by
      rw [show V_span (t + 1) = Submodule.span Dᵐᵒᵖ _ from rfl, Submodule.span_le]
      rintro u ⟨s, hs, hu⟩
      cases s with
      | zero => change M₀ *ᵥ u ∈ W_span t; rw [hu]; exact (W_span t).zero_mem
      | succ s =>
        rcases hu with ⟨i, v, hv, heq⟩; change M₀ *ᵥ u ∈ W_span t; rw [heq]
        exact le_iSup (fun j ↦ (V_span t).map (B j).rightMulVecLin) i
          ⟨v, Submodule.subset_span ⟨s, by omega, hv⟩, rfl⟩
    have hle2 : (W_span t).comap M₀.rightMulVecLin ≤ V_span (t + 1) := fun u hu ↦ by
      obtain ⟨u', hu', heq⟩ := hW_le_map (show M₀.rightMulVecLin u ∈ W_span t from hu)
      have hdiff : u - u' ∈ V_span (t + 1) := Submodule.subset_span ⟨0, Nat.zero_le _, by
        change M₀.rightMulVecLin (u - u') = 0; rw [map_sub, heq]; exact sub_self _⟩
      simpa using (V_span (t + 1)).add_mem hdiff hu'
    have hV_eq := le_antisymm hle1 hle2
    let f_res := M₀.rightMulVecLin.domRestrict ((W_span t).comap M₀.rightMulVecLin)
    have hrng : LinearMap.range f_res = W_span t := le_antisymm
      (by rintro _ ⟨x, rfl⟩; exact x.2)
      (fun y hy ↦ by obtain ⟨x, rfl⟩ := hsub hy; exact ⟨⟨x, hy⟩, rfl⟩)
    let e_ker : LinearMap.ker f_res ≃ₗ[Dᵐᵒᵖ] LinearMap.ker M₀.rightMulVecLin :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, by
          change M₀.rightMulVecLin z.1 ∈ W_span t; rw [z.2]; exact (W_span t).zero_mem⟩, z.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hrn := f_res.finrank_range_add_finrank_ker
    rw [hrng, e_ker.finrank_eq, hker_M₀, ← hV_eq] at hrn; omega
  by_cases hall : ∀ t ≤ c, W_span t ≤ LinearMap.range M₀.rightMulVecLin
  · left
    by_cases hW0 : W_span 0 = ⊥
    · refine ⟨V_span 0, ⊥, fun i ↦ ?_, by rw [finrank_bot, zero_add, hV0, hker_M₀]⟩
      exact (le_iSup (fun j ↦ (V_span 0).map (B j).rightMulVecLin) i).trans_eq hW0
    · have hex_eq : ∃ t < c, W_span (t + 1) = W_span t := by
        by_contra hneq; push Not at hneq
        have hpos : 1 ≤ Module.finrank Dᵐᵒᵖ (W_span 0) :=
          Nat.pos_of_ne_zero fun h0 ↦ hW0 ((Submodule.finrank_eq_zero).mp h0)
        have hgrow : ∀ t ≤ c, t + 1 ≤ Module.finrank Dᵐᵒᵖ (W_span t) := by
          intro t; induction t with
          | zero => intro _; exact hpos
          | succ t ih =>
            intro htc
            have hlt : Module.finrank Dᵐᵒᵖ (W_span t) < Module.finrank Dᵐᵒᵖ (W_span (t + 1)) :=
              lt_of_le_of_ne (Submodule.finrank_mono (hW_mono (Nat.le_succ t))) fun heq ↦
                hneq t (by omega)
                  (Submodule.eq_of_le_of_finrank_eq (hW_mono (Nat.le_succ t)) heq).symm
            have hih := ih (by omega); omega
        have htop := (hgrow c le_rfl).trans (Submodule.finrank_mono (hall c le_rfl))
        change c + 1 ≤ c at htop; omega
      obtain ⟨t, htc, heq⟩ := hex_eq
      refine ⟨V_span (t + 1), W_span t, fun i ↦ ?_, by rw [hcomap t (hall t (by omega))]⟩
      exact (le_iSup (fun j ↦ (V_span (t + 1)).map (B j).rightMulVecLin) i).trans_eq heq
  · right; push Not at hall; obtain ⟨t₀, ht₀_le, ht₀_not⟩ := hall
    have hex_witness : ∃ (s : ℕ) (i_last : ι) (v_s : m → D), s ≤ t₀ ∧ HasWongPath M₀ B s v_s ∧
        B i_last *ᵥ v_s ∉ LinearMap.range M₀.rightMulVecLin := by
      by_contra hnow; push Not at hnow; apply ht₀_not; refine iSup_le fun i ↦ ?_
      rw [show V_span t₀ = Submodule.span Dᵐᵒᵖ _ from rfl, LinearMap.map_span, Submodule.span_le]
      rintro _ ⟨v, ⟨s, hs, hv⟩, rfl⟩; exact hnow s i v hs hv
    obtain ⟨s, i_last, v_s, hs_le, hv_s, hnot_rng⟩ := hex_witness
    obtain ⟨u, idx, hu0, hstep_u, hulast, hilast⟩ := unpack_wongPath M₀ B s hv_s i_last
    exact ⟨s + 1, idx, by omega, by omega,
      bidiag_divRingRank_ge M₀ B s u idx hu0 hstep_u (by rwa [hulast, hilast])⟩

/-- **Non-Shrunk Blow-Up Rank Characterization**: for `r ≤ Fintype.card n` and
`A : ι → Matrix n n ℂ`, `A` has no `(card n - r + 1)`-shrunk subspace iff some blow-up size
`1 ≤ d ≤ (card n + 1)!` achieves `d * r ≤ maxBlowupRank d A`. -/
theorem not_hasCShrunkSubspace_iff_exists_blowup_rank {ι n : Type*} [Fintype ι] [Fintype n]
    {r : ℕ} (hr : r ≤ Fintype.card n) (A : ι → Matrix n n ℂ) :
    ¬ HasCShrunkSubspace (Fintype.card n - r + 1) A ↔
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ (Fintype.card n + 1).factorial ∧ d * r ≤ maxBlowupRank d A := by
  classical
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · have hind : ∀ t ≤ r, ∃ d : ℕ, 1 ≤ d ∧ d ≤ (t + 1).factorial ∧ d * t ≤ maxBlowupRank d A := by
      intro t; induction t with
      | zero => intro _; exact ⟨1, le_rfl, Nat.succ_le_of_lt (Nat.factorial_pos _), by simp⟩
      | succ t ih =>
        intro htr; obtain ⟨d, hd1, hd_fac, hdt⟩ := ih (by omega)
        have : Fact (1 ≤ d) := ⟨hd1⟩
        obtain ⟨G, hG⟩ := exists_symbolDivAlg_witness d A
        let M₀ : Matrix n n (SymbolDivAlg d) :=
          ∑ i : ι, (A i).map (fun z ↦ complexToSymbolDivAlg d z * G i)
        set c := M₀.divRingRank
        have hc_ge : t ≤ c := by nlinarith
        by_cases htc : t + 1 ≤ c
        · exact ⟨d, hd1, hd_fac.trans (Nat.monotone_factorial (by omega)), by nlinarith⟩
        · have hct : c = t := by omega
          rcases wong_step_divRing M₀ (fun i ↦ (A i).map (complexToSymbolDivAlg d)) with
            ⟨U_div, W_div, hUW, hdim⟩ | ⟨k, idx, hk1, hk_le, hH_rk⟩
          · exfalso; apply hnot
            exact hasCShrunkSubspace_mono (by omega) (hasCShrunkSubspace_of_symbolField
              (hasCShrunkSubspace_symbolField_of_symbolDivAlg
                (c₀ := Fintype.card n - c) (by omega) hUW hdim))
          · let d' := (k + 1) * d
            have hd'1 : 1 ≤ d' := by dsimp [d']; nlinarith
            let e_prod : Fin (k + 1) × Fin d ≃ Fin d' := finProdFinEquiv
            let e_all : (Fin d × (Fin (k + 1) × n)) ≃ (Fin d' × n) :=
              { toFun := fun ⟨l, t₀, j⟩ ↦ (e_prod (t₀, l), j)
                invFun := fun ⟨p, j⟩ ↦ ((e_prod.symm p).2, (e_prod.symm p).1, j)
                left_inv := fun ⟨_, _, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
            let H := bidiagMat M₀ (fun i ↦ (A i).map (complexToSymbolDivAlg d)) k idx
            let D'_sf (i : ι) : Matrix (Fin d') (Fin d') SymbolField := Matrix.of fun p q ↦
              let tl₁ := e_prod.symm p; let tl₂ := e_prod.symm q
              (if tl₁.1 = tl₂.1 then (G i).1 tl₁.2 tl₂.2 else 0) -
              (if h : tl₂.1.1 + 1 = tl₁.1.1 then
                if i = idx ⟨tl₂.1.1, by omega⟩ ∧ tl₁.2 = tl₂.2 then 1 else 0 else 0)
            have hH_eq : (blockFlatten H).reindex e_all e_all =
                ∑ i : ι, D'_sf i ⊗ₖ (A i).map (algebraMap ℂ SymbolField) := by
              refine Matrix.ext fun ⟨p, j₁⟩ ⟨q, j₂⟩ ↦ ?_
              rcases hp : e_prod.symm p with ⟨t₁, k₁⟩; rcases hq : e_prod.symm q with ⟨t₂, k₂⟩
              have hM₀_entry : (M₀ j₁ j₂).1 k₁ k₂ =
                  ∑ i : ι, (G i).1 k₁ k₂ * algebraMap ℂ SymbolField (A i j₁ j₂) := by
                have hsum : M₀ j₁ j₂ = ∑ i : ι, complexToSymbolDivAlg d (A i j₁ j₂) * G i := by
                  dsimp only [M₀]; rw [Matrix.sum_apply]; rfl
                rw [congrArg (fun x : SymbolDivAlg d ↦ x.1 k₁ k₂) hsum, symbolDivAlg_coe_sum,
                  Matrix.sum_apply]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                change ((complexToSymbolDivAlg d (A i j₁ j₂)).1 * (G i).1) k₁ k₂ = _
                rw [complexToSymbolDivAlg_coe_eq, Matrix.smul_mul, Matrix.one_mul,
                  Matrix.smul_apply, smul_eq_mul, mul_comm]
              simp only [reindex_apply, submatrix_apply, e_all, Equiv.coe_fn_symm_mk, hp, hq,
                blockFlatten, H, bidiagMat, of_apply, Matrix.sum_apply, kroneckerMap_apply,
                Matrix.map_apply, D'_sf, sub_mul, Finset.sum_sub_distrib]
              change (if t₁ = t₂ then M₀ j₁ j₂ else 0).1 k₁ k₂ - _ = _
              congr 1
              · by_cases ht : t₁ = t₂
                · simp [ht, hM₀_entry]
                · simp [ht]
              · split_ifs with hsub_idx
                · rw [Finset.sum_eq_single (idx ⟨t₂.1, by omega⟩)]
                  · simp only [true_and, complexToSymbolDivAlg_coe_eq,
                      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
                    by_cases hk_eq : k₁ = k₂ <;> simp [hk_eq]
                  · intro i _ hi; simp [hi]
                  · intro hi₀; exact absurd (Finset.mem_univ _) hi₀
                · simp
            have : CharZero SymbolField := charZero_symbolField
            have hle_max : d * ((k + 1) * c + 1) ≤ maxBlowupRank d' A := by
              have hrk_re :
                  ((blockFlatten H).reindex e_all e_all).rank = (blockFlatten H).rank := by
                rw [← ((blockFlatten H).reindex e_all e_all).divRingRank_eq_rank_of_field,
                  ← (blockFlatten H).divRingRank_eq_rank_of_field, divRingRank_reindex]
              calc d * ((k + 1) * c + 1) ≤ d * H.divRingRank := Nat.mul_le_mul_left d hH_rk
                _ = ((blockFlatten H).reindex e_all e_all).rank := by rw [hrk_re, rank_blockFlatten]
                _ ≤ maxBlowupRank d' (fun i ↦ (A i).map (algebraMap ℂ SymbolField)) := by
                    rw [hH_eq]; exact blowup_rank_le_maxBlowupRank d' _ D'_sf
                _ = maxBlowupRank d' A := maxBlowupRank_map_ringHom d' A (algebraMap ℂ SymbolField)
            obtain ⟨q_div, hq_div⟩ := dvd_maxBlowupRank hd'1 A
            rw [hq_div] at hle_max
            have hq_ge : c + 1 ≤ q_div := by
              have hstrict : d' * c < d' * q_div := by dsimp [d'] at hle_max ⊢; nlinarith
              exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_left hd'1).mp hstrict)
            have hd'_fac : d' ≤ (t + 2).factorial := by
              rw [Nat.factorial_succ]; exact Nat.mul_le_mul (by omega) hd_fac
            exact ⟨d', hd'1, hd'_fac, by rw [hq_div, ← hct]; exact Nat.mul_le_mul_left d' hq_ge⟩
    obtain ⟨d, hd1, hd_fac, hdr⟩ := hind r le_rfl
    exact ⟨d, hd1, hd_fac.trans (Nat.monotone_factorial (by omega)), hdr⟩
  · rintro ⟨d, hd1, _, hdr⟩ hshrunk
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · rw [hasCShrunkSubspace_def] at hshrunk; rcases hshrunk with ⟨U, hU⟩
      rw [isCShrunkSubspace_def] at hU; rcases hU with ⟨W, _, hdim⟩
      have hU_le := (Submodule.finrank_le U).trans_eq (Module.finrank_pi ℂ); omega
    · exact absurd hdr (not_le_of_gt (blowup_rank_lt_of_hasCShrunkSubspace hr1 hr hd1 hshrunk))

/-- **General Characteristic-Zero Blow-Up Rank Characterization**: over any characteristic-zero
field `F` whose blow-up ranks satisfy `∀ d ≥ 1, d ∣ maxBlowupRank d A`, `A` avoids
`(card n - r + 1)`-shrunk subspaces (`r ≤ card n`) iff some `1 ≤ d` achieves
`d * r ≤ maxBlowupRank d A`. -/
theorem not_hasCShrunkSubspace_iff_exists_blowup_rank_of_dvd {ι n F : Type*} [Fintype ι]
    [Fintype n] [Field F] [CharZero F] {r : ℕ} (hr : r ≤ Fintype.card n) (A : ι → Matrix n n F)
    (hdvd : ∀ {d : ℕ}, 1 ≤ d → d ∣ maxBlowupRank d A) :
    ¬ HasCShrunkSubspace (Fintype.card n - r + 1) A ↔
      ∃ d : ℕ, 1 ≤ d ∧ d * r ≤ maxBlowupRank d A := by
  classical
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · set c := Fintype.card n - r + 1
    have hc1 : 1 ≤ c := by dsimp [c]; omega
    have hc_sub : (c - 1) + 1 = c := by omega
    have hind : ∀ t ≤ r, ∃ d : ℕ, 1 ≤ d ∧ d * t ≤ maxBlowupRank d A := by
      intro t; induction t with
      | zero => intro _; exact ⟨1, le_rfl, by simp⟩
      | succ t ih =>
        intro htr; obtain ⟨d, hd1, hdt⟩ := ih (by omega)
        obtain ⟨c_rk, hc_rk⟩ := hdvd hd1
        obtain ⟨D₀, hD₀⟩ := exists_blowup_rank_eq_maxBlowupRank d A
        by_cases htc : t + 1 ≤ c_rk
        · exact ⟨d, hd1, by rw [hc_rk]; exact Nat.mul_le_mul_left d htc⟩
        · rw [hc_rk] at hdt
          have hct : c_rk = t := by nlinarith
          let M₀ := ∑ M : ι, D₀ M ⊗ₖ A M
          have hM₀_rk : M₀.divRingRank = d * c_rk :=
            M₀.divRingRank_eq_rank_of_field.trans (hD₀.trans hc_rk)
          rcases wong_step_divRing M₀ (fun M ↦ (1 : Matrix (Fin d) (Fin d) F) ⊗ₖ A M) with
            ⟨U_op, W_op, hUW_op, hdim_op⟩ | ⟨k, idx, hk1, _, hH_rk⟩
          · exfalso; apply hnot
            let toSubF (S : Submodule Fᵐᵒᵖ (Fin d × n → F)) : Submodule F (Fin d × n → F) :=
              { carrier := S.carrier, zero_mem' := S.zero_mem, add_mem' := S.add_mem
                smul_mem' := fun a x hx ↦ by
                  rw [show a • x = MulOpposite.op a • x from funext fun ij ↦ mul_comm a (x ij)]
                  exact S.smul_mem _ hx }
            have hfin_eq : ∀ S : Submodule Fᵐᵒᵖ (Fin d × n → F),
                Module.finrank Fᵐᵒᵖ S = Module.finrank F (toSubF S) := fun S ↦ by
              have : Module.Finite Fᵐᵒᵖ (Fin d × n → F) := finite_pi_op _ F
              let b := Module.finBasis F (toSubF S)
              let v : Fin (Module.finrank F (toSubF S)) → S := fun p ↦ ⟨(b p).1, (b p).2⟩
              have hli_op : LinearIndependent Fᵐᵒᵖ v := by
                rw [Fintype.linearIndependent_iff]; intro g hg p
                have hg' : ∑ q, (g q).unop • b q = 0 := Subtype.ext <| funext fun x ↦ by
                  have hx := congrFun (congrArg Subtype.val hg) x
                  simpa [v, Finset.sum_apply, MulOpposite.smul_eq_mul_unop, mul_comm] using hx
                exact MulOpposite.unop_injective
                  ((Fintype.linearIndependent_iff.mp b.linearIndependent) _ hg' p)
              have hsp_op : ⊤ ≤ Submodule.span Fᵐᵒᵖ (Set.range v) := fun ⟨y, hy⟩ _ ↦ by
                have hrepr := b.sum_repr ⟨y, hy⟩
                have hy_eq : (⟨y, hy⟩ : S) = ∑ p, MulOpposite.op (b.repr ⟨y, hy⟩ p) • v p :=
                  Subtype.ext <| funext fun x ↦ by
                    have hx := congrFun (congrArg Subtype.val hrepr) x
                    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
                      Pi.smul_apply, smul_eq_mul] at hx
                    simp only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
                      Pi.smul_apply, MulOpposite.smul_eq_mul_unop, ← hx]
                    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
                rw [hy_eq]; exact Submodule.sum_mem _ fun p _ ↦
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
              rw [Module.finrank_eq_card_basis (Module.Basis.mk hli_op hsp_op),
                Module.finrank_eq_card_basis b]; simp
            rw [hM₀_rk, Fintype.card_prod, Fintype.card_fin, ← Nat.mul_sub,
              hfin_eq W_op, hfin_eq U_op] at hdim_op
            have hge_sub : c ≤ Fintype.card n - c_rk := by dsimp [c]; omega
            refine hasCShrunkSubspace_of_kronecker_one hc1 (U := toSubF U_op) (W := toSubF W_op)
              (fun M ↦ ?_) (by nlinarith)
            rintro _ ⟨x, hx, rfl⟩; exact hUW_op M ⟨x, hx, rfl⟩
          · let d' := (k + 1) * d
            have hd'1 : 1 ≤ d' := by dsimp [d']; nlinarith
            let e_prod : Fin (k + 1) × Fin d ≃ Fin d' := finProdFinEquiv
            let e_all : (Fin (k + 1) × (Fin d × n)) ≃ (Fin d' × n) :=
              { toFun := fun ⟨t₀, l, j⟩ ↦ (e_prod (t₀, l), j)
                invFun := fun ⟨p, j⟩ ↦ ((e_prod.symm p).1, (e_prod.symm p).2, j)
                left_inv := fun ⟨_, _, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
            let H := bidiagMat M₀ (fun M ↦ (1 : Matrix (Fin d) (Fin d) F) ⊗ₖ A M) k idx
            let D' (M : ι) : Matrix (Fin d') (Fin d') F := Matrix.of fun p q ↦
              let tl₁ := e_prod.symm p; let tl₂ := e_prod.symm q
              (if tl₁.1 = tl₂.1 then D₀ M tl₁.2 tl₂.2 else 0) -
              (if h : tl₂.1.1 + 1 = tl₁.1.1 then
                if M = idx ⟨tl₂.1.1, by omega⟩ ∧ tl₁.2 = tl₂.2 then 1 else 0 else 0)
            have hH_eq : H.reindex e_all e_all = ∑ M : ι, D' M ⊗ₖ A M := by
              refine Matrix.ext fun ⟨p, j₁⟩ ⟨q, j₂⟩ ↦ ?_
              rcases hp : e_prod.symm p with ⟨t₁, k₁⟩; rcases hq : e_prod.symm q with ⟨t₂, k₂⟩
              simp only [reindex_apply, submatrix_apply, e_all, Equiv.coe_fn_symm_mk, hp, hq, H,
                bidiagMat, M₀, of_apply, Matrix.sum_apply, kroneckerMap_apply, D', sub_mul,
                Finset.sum_sub_distrib]
              congr 1
              · by_cases ht : t₁ = t₂ <;> simp [ht]
              · by_cases hsub_idx : t₂.1 + 1 = t₁.1
                · simp only [hsub_idx, ↓reduceDIte, Matrix.one_apply]
                  rw [Finset.sum_eq_single (idx ⟨t₂.1, by omega⟩)]
                  · by_cases hk_eq : k₁ = k₂ <;> simp [hk_eq]
                  · intro M _ hM; simp [hM]
                  · intro hM; exact absurd (Finset.mem_univ _) hM
                · simp only [hsub_idx, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
            have hle_max : (k + 1) * (d * c_rk) + 1 ≤ maxBlowupRank d' A := by
              rw [hM₀_rk] at hH_rk
              calc (k + 1) * (d * c_rk) + 1 ≤ H.divRingRank := hH_rk
                _ = (H.reindex e_all e_all).rank := by
                    rw [← (H.reindex e_all e_all).divRingRank_eq_rank_of_field, divRingRank_reindex]
                _ ≤ maxBlowupRank d' A := by rw [hH_eq]; exact blowup_rank_le_maxBlowupRank d' A D'
            obtain ⟨q_div, hq_div⟩ := hdvd hd'1
            rw [hq_div] at hle_max
            have hq_ge : c_rk + 1 ≤ q_div := by
              have hstrict : d' * c_rk < d' * q_div := by dsimp [d'] at hle_max ⊢; nlinarith
              exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_left hd'1).mp hstrict)
            exact ⟨d', hd'1, by rw [hq_div, ← hct]; exact Nat.mul_le_mul_left d' hq_ge⟩
    exact hind r le_rfl
  · rintro ⟨d, hd1, hdr⟩ hshrunk
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · rw [hasCShrunkSubspace_def] at hshrunk; rcases hshrunk with ⟨U, hU⟩
      rw [isCShrunkSubspace_def] at hU; rcases hU with ⟨W, _, hdim⟩
      have hU_le := (Submodule.finrank_le U).trans_eq (Module.finrank_pi F); omega
    · exact absurd hdr (not_le_of_gt (blowup_rank_lt_of_hasCShrunkSubspace hr1 hr hd1 hshrunk))

/-- **Characteristic-Zero Field Descent for Shrunk Subspaces**: for any characteristic-zero field
`F` admitting a ring homomorphism `f : F →+* ℂ`, `(A i).map f` has a `c`-shrunk subspace over `ℂ`
iff `A` has a `c`-shrunk subspace over `F`. -/
theorem hasCShrunkSubspace_map_algebraMap_iff {ι n F : Type*} [Fintype n] [Field F]
    [CharZero F] (c : ℕ) (A : ι → Matrix n n F) (f : F →+* ℂ) :
    HasCShrunkSubspace c (fun i ↦ (A i).map f) ↔ HasCShrunkSubspace c A := by
  classical
  refine ⟨fun hC ↦ ?_, hasCShrunkSubspace_map_of_ringHom c f⟩
  obtain ⟨b_set, hb_sub, hspan_eq, hli⟩ := exists_linearIndependent F (Set.range A)
  have : Finite b_set := hli.finite
  cases nonempty_fintype b_set
  choose g hg using fun M : b_set ↦ hb_sub M.2
  let A' : b_set → Matrix n n F := fun M ↦ A (g M)
  have hrange_le : ∀ i : ι, A i ∈ Submodule.span F (Set.range A') := fun i ↦ by
    have hmem : A i ∈ Submodule.span F b_set := hspan_eq ▸ Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.span_le.mpr (fun M hM ↦ ?_) hmem
    exact Submodule.subset_span ⟨⟨M, hM⟩, hg ⟨M, hM⟩⟩
  have hA'_C : HasCShrunkSubspace c (fun M ↦ (A' M).map f) := by
    rw [hasCShrunkSubspace_def] at hC ⊢; rcases hC with ⟨U, hU⟩
    rw [isCShrunkSubspace_def] at hU; rcases hU with ⟨W, hUW, hdim⟩
    exact ⟨U, (isCShrunkSubspace_def _ _ _).mpr ⟨W, fun M ↦ hUW (g M), hdim⟩⟩
  suffices hA' : HasCShrunkSubspace c A' by
    rw [hasCShrunkSubspace_def] at hA' ⊢; rcases hA' with ⟨U, hU⟩
    rw [isCShrunkSubspace_def] at hU; rcases hU with ⟨W, hUW, hdim⟩
    refine ⟨U, (isCShrunkSubspace_def _ _ _).mpr ⟨W, fun i ↦ ?_, hdim⟩⟩
    obtain ⟨coeff, hcoeff⟩ := exists_sum_smul_of_mem_span_range (hrange_le i)
    rintro _ ⟨x, hx, rfl⟩
    have hmul : (A i) *ᵥ x = ∑ M : b_set, coeff M • ((A' M) *ᵥ x) := by
      rw [hcoeff]; ext j
      simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [mulVecLin_apply, hmul]
    exact W.sum_mem fun M _ ↦ W.smul_mem (coeff M) (hUW M ⟨x, hx, rfl⟩)
  by_contra hnot
  rcases Nat.eq_zero_or_pos c with rfl | hc1
  · exact hnot (hasCShrunkSubspace_zero A')
  have hc_le : c ≤ Fintype.card n := by
    rw [hasCShrunkSubspace_def] at hA'_C; rcases hA'_C with ⟨U, hU⟩
    rw [isCShrunkSubspace_def] at hU; rcases hU with ⟨W, _, hdim⟩
    have hU := (Submodule.finrank_le U).trans_eq (Module.finrank_pi ℂ); omega
  let r := Fintype.card n - c + 1
  have hr1 : 1 ≤ r := by omega
  have hr_le : r ≤ Fintype.card n := by omega
  have hc_eq : Fintype.card n - r + 1 = c := by omega
  have hdvd_F : ∀ {d : ℕ}, 1 ≤ d → d ∣ maxBlowupRank d A' := fun {d} hd ↦ by
    rw [← maxBlowupRank_map_ringHom d A' f]
    exact dvd_maxBlowupRank hd (fun M ↦ (A' M).map f)
  obtain ⟨d, hd1, hdr⟩ := (not_hasCShrunkSubspace_iff_exists_blowup_rank_of_dvd hr_le A'
    hdvd_F).mp (hc_eq.symm ▸ hnot)
  rw [← maxBlowupRank_map_ringHom d A' f] at hdr
  rw [← hc_eq] at hA'_C
  exact absurd hdr (not_le_of_gt (blowup_rank_lt_of_hasCShrunkSubspace hr1 hr_le hd1 hA'_C))

private lemma sum_sq_le_sq_sum_nat {α : Type*} (s : Finset α) (g : α → ℕ) :
    (∑ x ∈ s, (g x : ℤ) ^ 2) ≤ (∑ x ∈ s, (g x : ℤ)) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hnonneg : (0 : ℤ) ≤ ∑ x ∈ s, (g x : ℤ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have ha0 : (0 : ℤ) ≤ (g a : ℤ) := Nat.cast_nonneg _
    nlinarith

private lemma exists_col_bounded_nat_blowup {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {d : ℕ} {A : ι → Matrix n n ℂ} {D₀ : ι → Matrix (Fin d) (Fin d) ℂ}
    (hD₀_det : (∑ i : ι, D₀ i ⊗ₖ A i).det ≠ 0) :
    ∃ D : ι → Matrix (Fin d) (Fin d) ℕ,
      (∑ i : ι, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ A i).det ≠ 0 ∧
      ∀ l : Fin d, ∑ i : ι, ∑ k : Fin d, D i k l ≤ Fintype.card n := by
  classical
  have hcol_ind : ∀ m ≤ d, ∃ D_C : ι → Matrix (Fin d) (Fin d) ℂ,
      (∑ i : ι, D_C i ⊗ₖ A i).det ≠ 0 ∧
      ∀ (l : Fin d), l.1 < m → ∃ a : ι → Fin d → ℕ,
        (∀ i k, D_C i k l = (a i k : ℂ)) ∧ ∑ i : ι, ∑ k : Fin d, a i k ≤ Fintype.card n := by
    intro m; induction m with
    | zero => intro _; exact ⟨D₀, hD₀_det, fun _ hl ↦ absurd hl (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm; obtain ⟨D_C, hdet_C, hprev⟩ := ih (by omega)
      let l₀ : Fin d := ⟨m, hm⟩
      let D_poly (i : ι) : Matrix (Fin d) (Fin d) (MvPolynomial (ι × Fin d) ℂ) :=
        of fun k l ↦ if l = l₀ then MvPolynomial.X (i, k) else MvPolynomial.C (D_C i k l)
      let M_poly := ∑ i : ι, D_poly i ⊗ₖ (A i).map MvPolynomial.C
      have hev0 : M_poly.map (MvPolynomial.eval fun ik ↦ D_C ik.1 ik.2 l₀) =
          ∑ i : ι, D_C i ⊗ₖ A i := Matrix.ext fun ⟨k, j₁⟩ ⟨l, j₂⟩ ↦ by
        simp only [M_poly, Matrix.map_apply, Matrix.sum_apply, kroneckerMap_apply, map_sum, D_poly,
          of_apply, map_mul, MvPolynomial.eval_C]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hl : l = l₀ <;> simp [hl]
      have hdet_poly : M_poly.det ≠ 0 := fun h0 ↦ hdet_C <| by
        rw [← hev0, map_ringHom_det, h0, map_zero]
      have htdeg : M_poly.det.totalDegree ≤ Fintype.card n := by
        rw [Matrix.det_apply']
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
        have hsign : ((((Equiv.Perm.sign σ : ℤ) : MvPolynomial (ι × Fin d) ℂ)) *
            ∏ lj : Fin d × n, M_poly (σ lj) lj).totalDegree ≤
            (∏ lj : Fin d × n, M_poly (σ lj) lj).totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans <| by
            rw [show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (ι × Fin d) ℂ) =
              MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp,
              MvPolynomial.totalDegree_C, zero_add]
        refine hsign.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
        have hentry : ∀ lj : Fin d × n,
            (M_poly (σ lj) lj).totalDegree ≤ if lj.1 = l₀ then 1 else 0 := fun ⟨l, j⟩ ↦ by
          dsimp only [M_poly]; rw [Matrix.sum_apply]
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
          simp only [kroneckerMap_apply, D_poly, of_apply, Matrix.map_apply]
          by_cases hl : l = l₀
          · simp only [hl, ↓reduceIte]
            exact (MvPolynomial.totalDegree_mul _ _).trans (by
              rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
          · simp only [hl, ↓reduceIte, ← map_mul, MvPolynomial.totalDegree_C, le_rfl]
        refine (Finset.sum_le_sum fun lj _ ↦ hentry lj).trans ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single l₀]
        · simp
        · intro l _ hl; simp [hl]
        · intro hl₀; exact absurd (Finset.mem_univ l₀) hl₀
      obtain ⟨a, ha_supp, ha_sum, _, ha_eval⟩ :=
        MvPolynomial.exists_nat_eval_ne_zero_le_totalDegree hdet_poly
      have ha_tot : ∑ i : ι, ∑ k : Fin d, a (i, k) ≤ Fintype.card n := by
        rw [← Fintype.sum_prod_type]
        have hsub : ∑ ik : ι × Fin d, a ik = ∑ ik ∈ M_poly.det.vars, a ik :=
          (Finset.sum_subset (Finset.subset_univ _) fun ik _ hik ↦ ha_supp ik hik).symm
        exact hsub ▸ ha_sum.trans htdeg
      let D_next (i : ι) : Matrix (Fin d) (Fin d) ℂ :=
        of fun k l ↦ if l = l₀ then (a (i, k) : ℂ) else D_C i k l
      have hev_a : M_poly.map (MvPolynomial.eval fun ik ↦ (a ik : ℂ)) =
          ∑ i : ι, D_next i ⊗ₖ A i := Matrix.ext fun ⟨k, j₁⟩ ⟨l, j₂⟩ ↦ by
        simp only [M_poly, D_next, Matrix.map_apply, Matrix.sum_apply, kroneckerMap_apply,
          map_sum, D_poly, of_apply, map_mul, MvPolynomial.eval_C]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hl : l = l₀ <;> simp [hl]
      refine ⟨D_next, by rw [← hev_a, map_ringHom_det]; exact ha_eval, fun l hl ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | heq
      · obtain ⟨a_prev, ha_prev, hsum_prev⟩ := hprev l hlt
        refine ⟨a_prev, fun i k ↦ ?_, hsum_prev⟩
        simp [D_next, show l ≠ l₀ from fun h ↦ by subst h; dsimp [l₀] at hlt; omega, ha_prev i k]
      · refine ⟨fun i k ↦ a (i, k), fun i k ↦ ?_, ha_tot⟩
        rw [show l = l₀ from Fin.ext heq]; simp [D_next]
  obtain ⟨D_C, hdet_C, hall_col⟩ := hcol_ind d le_rfl
  choose a_col ha_val ha_sum using fun l : Fin d ↦ hall_col l l.2
  let D : ι → Matrix (Fin d) (Fin d) ℕ := fun i ↦ of fun k l ↦ a_col l i k
  have hDC_i : ∀ i, (D i).map (Nat.cast : ℕ → ℂ) = D_C i :=
    fun i ↦ Matrix.ext fun k l ↦ (ha_val l i k).symm
  refine ⟨D, ?_, fun l ↦ ha_sum l⟩; simp_rw [hDC_i]; exact hdet_C

/-- **Bounded Nonnegative Integer Blow-Up Witness**: for `[Nonempty n]` and `A : ι → Matrix n n ℂ`
without a shrunk subspace, there exist `1 ≤ d ≤ (card n + 1)!` and
`D : ι → Matrix (Fin d) (Fin d) ℕ` such that `det (∑ i, D i ⊗ₖ A i) ≠ 0` and
`∑ i, ∑ k, ∑ l, (D i k l)^2 ≤ (card n)^2 * d`. -/
theorem exists_nat_blowup_det_ne_zero_of_not_hasShrunkSubspace {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n] {A : ι → Matrix n n ℂ}
    (hA : ¬ HasShrunkSubspace A) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ (Fintype.card n + 1).factorial ∧
      ∃ D : ι → Matrix (Fin d) (Fin d) ℕ,
        (∑ i, (D i).map (Nat.cast : ℕ → ℂ) ⊗ₖ A i).det ≠ 0 ∧
        (∑ i, ∑ k, ∑ l, (D i k l : ℤ) ^ 2) ≤ (Fintype.card n : ℤ) ^ 2 * (d : ℤ) := by
  have hn_pos : 1 ≤ Fintype.card n := Fintype.card_pos
  have hnot : ¬ HasCShrunkSubspace (Fintype.card n - Fintype.card n + 1) A := by
    rwa [Nat.sub_self, zero_add, ← hasShrunkSubspace_def]
  obtain ⟨d, hd1, hd_fac, hdr⟩ :=
    (not_hasCShrunkSubspace_iff_exists_blowup_rank (by omega) A).mp hnot
  obtain ⟨D₀, hD₀⟩ := exists_blowup_rank_eq_maxBlowupRank d A
  have hD₀_det : (∑ i : ι, D₀ i ⊗ₖ A i).det ≠ 0 := by
    have hrk : (∑ i : ι, D₀ i ⊗ₖ A i).divRingRank = Fintype.card (Fin d × n) := le_antisymm
      (∑ i : ι, D₀ i ⊗ₖ A i).divRingRank_le_card_cols
      (by rw [divRingRank_eq_rank_of_field, hD₀, Fintype.card_prod, Fintype.card_fin]; exact hdr)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      ((isUnit_iff_divRingRank_eq _).mpr hrk)).ne_zero
  obtain ⟨D, hdet_D, hcol_sum⟩ := exists_col_bounded_nat_blowup hD₀_det
  refine ⟨d, hd1, hd_fac, D, hdet_D, ?_⟩
  have hswap : (∑ i : ι, ∑ k : Fin d, ∑ l : Fin d, (D i k l : ℤ) ^ 2) =
      ∑ l : Fin d, ∑ ik : ι × Fin d, (D ik.1 ik.2 l : ℤ) ^ 2 := by
    calc (∑ i : ι, ∑ k : Fin d, ∑ l : Fin d, (D i k l : ℤ) ^ 2)
        = ∑ i : ι, ∑ l : Fin d, ∑ k : Fin d, (D i k l : ℤ) ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin d, ∑ i : ι, ∑ k : Fin d, (D i k l : ℤ) ^ 2 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ ↦
            (Fintype.sum_prod_type fun ik : ι × Fin d ↦ (D ik.1 ik.2 l : ℤ) ^ 2).symm
  rw [hswap]
  have hper_col : ∀ l : Fin d,
      (∑ ik : ι × Fin d, (D ik.1 ik.2 l : ℤ) ^ 2) ≤ (Fintype.card n : ℤ) ^ 2 := fun l ↦ by
    refine (sum_sq_le_sq_sum_nat Finset.univ (fun ik : ι × Fin d ↦ D ik.1 ik.2 l)).trans ?_
    have hsum_z : (∑ ik : ι × Fin d, (D ik.1 ik.2 l : ℤ)) ≤ (Fintype.card n : ℤ) := by
      rw [Fintype.sum_prod_type fun ik : ι × Fin d ↦ (D ik.1 ik.2 l : ℤ)]
      exact_mod_cast hcol_sum l
    have h0 : (0 : ℤ) ≤ ∑ ik : ι × Fin d, (D ik.1 ik.2 l : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith
  calc (∑ l : Fin d, ∑ ik : ι × Fin d, (D ik.1 ik.2 l : ℤ) ^ 2)
      ≤ ∑ _ : Fin d, (Fintype.card n : ℤ) ^ 2 := Finset.sum_le_sum fun l _ ↦ hper_col l
    _ = (Fintype.card n : ℤ) ^ 2 * (d : ℤ) := by simp [mul_comm]

end WongAugmentationAndIntegerWitness

end Matrix
