module

public import PaperLib.AlgebraicGeometry.FlagVarieties.KazhdanLusztigIdeal.Basic

/-!
# Knutson's Descent Recursion for Type-A Kazhdan–Lusztig Ideals

This module proves the algebraic minor inclusions, exact last-variable minor membership,
point-level descent equivalence over any field, and concrete witnesses in $\mathfrak{S}_2$ and
$\mathfrak{S}_3$ for Kazhdan–Lusztig ideals and varieties on the Elek–Lu top Bott–Samelson chart
in type $A_{n-1}$ when $v s < v$ and $v \not\le w'$ ($w = w' s > w'$).

## Main declarations

- `Matrix.oppSchubertMinorIdeal_le_mul_pinnedSimple_of_isRightDescent`: universal minor inclusion
  `oppSchubertMinorIdeal (v * transposition s) M ≤ oppSchubertMinorIdeal v (M * pinnedSimpleMatrix)`
  over any commutative ring $A$ whenever `IsRightDescent v s`.
- `Matrix.X_last_mem_kazhdanLusztigIdeal`: exact last-variable minor showing that
  $X_{|Q'|} \in I_{Q' \mathbin{++} [s]}(X^{w' s}_{v\circ})$ over any commutative ring $R$ whenever
  $Q'$ is reduced for $w'$, $w' s > w'$, and $v \not\le w'$.
- `Matrix.mem_kazhdanLusztigPoints_append_singleton_iff`,
  `Matrix.kazhdanLusztigPointsEquivOfIsRightDescent`,
  `Matrix.kazhdanLusztigPointsEquivOfIsRightDescent_apply`,
  `Matrix.kazhdanLusztigPointsEquivOfIsRightDescent_symm_apply`: point-level descent
  characterization, explicit equivalence $X^{w' s}_{v\circ}(K) \simeq X^{w'}_{(v s)\circ}(K)$ over
  any field $K$, and its forward/inverse coordinate formulas.
- `Matrix.kazhdanLusztigIdeal_two_swap`, `Matrix.kazhdanLusztigPoints_three_witness`: concrete
  witnesses in $\mathfrak{S}_2$ and $\mathfrak{S}_3$.
-/

@[expose] public section

namespace Matrix

open TauCeti TauCeti.BraidGroup

/-! ### Section 1: Descent Minor Inclusion and Exact Last-Variable Minor ($v s < v$) -/

section DescentRecursion

/-- Determinant of a submatrix with a repeated column vanishes. -/
private theorem det_submatrix_eq_zero_of_col_eq {A : Type*} [CommRing A] {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (r c : Fin k → Fin n) {a b : Fin k} (hab : a ≠ b)
    (hc : c a = c b) : (M.submatrix r c).det = 0 :=
  Matrix.det_zero_of_column_eq hab (fun i ↦ by simp [Matrix.submatrix_apply, hc])

/-- Splitting `oppSchubertRank w p (s + 1)` at column `s`. -/
private theorem oppSchubertRank_succ_eq_add_ite {n : ℕ} (w : Equiv.Perm (Fin n)) (p : ℕ)
    (s : Fin (n - 1)) :
    oppSchubertRank w p (s.1 + 1) =
      (Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 ∧ (w b).1 < p).card +
        if (w (strand s)).1 < p then 1 else 0 := by
  rw [oppSchubertRank_def]
  by_cases hw : (w (strand s)).1 < p
  · have hset : (Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 + 1 ∧ (w b).1 < p) =
        insert (strand s) (Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 ∧ (w b).1 < p) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hb, hwb⟩
        by_cases hbs : b.1 < s.1
        · exact Or.inr ⟨hbs, hwb⟩
        · exact Or.inl (Fin.ext (by simp only [val_strand]; omega))
      · rintro (rfl | ⟨hb, hwb⟩)
        · exact ⟨by simp, hw⟩
        · exact ⟨by omega, hwb⟩
    rw [hset, Finset.card_insert_of_notMem (by simp [val_strand])]; simp [hw]
  · have hset : (Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 + 1 ∧ (w b).1 < p) =
        Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 ∧ (w b).1 < p := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hb, hwb⟩
        refine ⟨?_, hwb⟩
        by_contra hge
        have hbeq : b = strand s := Fin.ext (by simp only [val_strand]; omega)
        subst hbeq; exact hw hwb
      · rintro ⟨hb, hwb⟩; exact ⟨by omega, hwb⟩
    rw [hset]; simp [hw]

/-- The prefix filter `{b < s : (w * s_s)(b) < p}` agrees with `{b < s : w(b) < p}`. -/
private theorem filter_lt_transposition_eq {n : ℕ} (w : Equiv.Perm (Fin n)) (p : ℕ)
    (s : Fin (n - 1)) :
    (Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 ∧ ((w * transposition s) b).1 < p) =
      Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 ∧ (w b).1 < p := by
  ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hbs ↦ ?_
  have hfix : transposition s b = b := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; simp only [val_strand] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; simp only [val_strandSucc] at this; omega)
  simp [Equiv.Perm.mul_apply, hfix]

/-- Combinatorial rank identity at a right descent $v(s+1) < v(s)$:
$r_{vs}(p, q) = r_v(p, q)$ for $q \ne s + 1$, and
$r_v(p, s + 1) \le r_{vs}(p, s + 1)$. -/
private theorem oppSchubertRank_mul_transposition_of_isRightDescent {n : ℕ}
    {v : Equiv.Perm (Fin n)} {s : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent v s) (p q : ℕ) :
    (q ≠ s.1 + 1 → oppSchubertRank (v * transposition s) p q = oppSchubertRank v p q) ∧
    (q = s.1 + 1 →
      oppSchubertRank v p (s.1 + 1) ≤ oppSchubertRank (v * transposition s) p (s.1 + 1)) := by
  have hvlt : v (strandSucc s) < v (strand s) := isRightDescent_permCoxeterSystem_iff.mp hdesc
  constructor
  · intro hq
    rw [oppSchubertRank_def, oppSchubertRank_def]
    refine Finset.card_bij (fun b _ ↦ transposition s b) (fun b hb ↦ ?_)
      (fun _ _ _ _ h ↦ (transposition s).injective h) (fun b hb ↦ ?_)
    · obtain ⟨hbq, hvb⟩ := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [val_transposition_apply]; split_ifs <;> omega
      · simpa [Equiv.Perm.mul_apply] using hvb
    · obtain ⟨hbq, hvb⟩ := (Finset.mem_filter.mp hb).2
      refine ⟨transposition s b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        by rw [transposition_eq_swap, Equiv.swap_apply_self]⟩
      · rw [val_transposition_apply]; split_ifs <;> omega
      · rw [Equiv.Perm.mul_apply, transposition_eq_swap, Equiv.swap_apply_self]; exact hvb
  · intro _
    rw [oppSchubertRank_succ_eq_add_ite v, oppSchubertRank_succ_eq_add_ite (v * transposition s),
      filter_lt_transposition_eq, Equiv.Perm.mul_apply, transposition_apply_strand]
    have hvlt' : (v (strandSucc s)).1 < (v (strand s)).1 := hvlt
    split_ifs <;> omega

/-- Entrywise formula for `topChartMatrix A n Q z` via its upper-unitriangular factorization
`U * diag(δ) * P_w`, where `U ∈ U_w` and `w = wordProd Q`. -/
private theorem topChartMatrix_entry_eq_unitriangular_mul_diag {A : Type*} [CommRing A] {n : ℕ}
    (Q : List (Fin (n - 1))) (z : Fin Q.length → A)
    {δ : Fin n → Aˣ}
    (hP : pinnedWordGL A n Q =
      TauCeti.diagGL δ * TauCeti.permutationGL (k := A) ((permCoxeterSystem n).wordProd Q))
    (x y : Fin n) :
    topChartMatrix A n Q z x y =
      ((topChartGL A n Q z * (pinnedWordGL A n Q)⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
        x ((permCoxeterSystem n).wordProd Q y) * (δ ((permCoxeterSystem n).wordProd Q y) : A) := by
  set w := (permCoxeterSystem n).wordProd Q
  set U : GL (Fin n) A := topChartGL A n Q z * (pinnedWordGL A n Q)⁻¹
  have hfac : topChartGL A n Q z =
      U * (TauCeti.diagGL δ * TauCeti.permutationGL (k := A) w) := by
    rw [← hP]; dsimp only [U]; group
  have hmat := congrArg (fun g : GL (Fin n) A ↦ (g : Matrix (Fin n) (Fin n) A) x y) hfac
  simp only [coe_topChartGL, Units.val_mul, TauCeti.diagGL_coe,
    TauCeti.permutationGL_coe] at hmat
  rw [hmat, Matrix.mul_apply, Finset.sum_eq_single (w y)]
  · rw [Matrix.diagonal_mul]
    have hpm : w⁻¹.permMatrix A (w y) y = 1 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [hpm, mul_one]
  · intro k _ hkw
    rw [Matrix.diagonal_mul]
    have hpm : w⁻¹.permMatrix A k y = 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Equiv.symm_apply_eq, hkw]
    rw [hpm, mul_zero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For a reduced word $Q$ with $w = w_Q$, every $(p, q)$ admits a square submatrix of
`topChartMatrix A n Q z` of size $r_w(p, q)$ in rows $< p$ and columns $< q$ whose determinant is a
unit in $A$. -/
private theorem exists_unit_minor_topChartMatrix {A : Type*} [CommRing A] {n : ℕ}
    {Q : List (Fin (n - 1))} (hQ : (permCoxeterSystem n).IsReduced Q)
    (z : Fin Q.length → A) (p q : ℕ) :
    ∃ (r c : Fin (oppSchubertRank ((permCoxeterSystem n).wordProd Q) p q) → Fin n),
      (∀ a, (r a).1 < p) ∧ (∀ a, (c a).1 < q) ∧
        IsUnit ((topChartMatrix A n Q z).submatrix r c).det := by
  set w := (permCoxeterSystem n).wordProd Q
  let S : Finset (Fin n) := Finset.univ.filter fun b : Fin n ↦ b.1 < q ∧ (w b).1 < p
  have hS_card : S.card = oppSchubertRank w p q := rfl
  let R_rows : Finset (Fin n) := S.image w
  have hR_card : R_rows.card = oppSchubertRank w p q := by
    rw [Finset.card_image_of_injective S w.injective, hS_card]
  let rowEmb : Fin (oppSchubertRank w p q) ↪o Fin n := R_rows.orderEmbOfFin hR_card
  let r : Fin (oppSchubertRank w p q) → Fin n := fun i ↦ rowEmb i
  let c : Fin (oppSchubertRank w p q) → Fin n := fun j ↦ w.symm (rowEmb j)
  have hr_lt : ∀ a, (r a).1 < p := fun a ↦ by
    have hmem : r a ∈ R_rows := Finset.orderEmbOfFin_mem R_rows hR_card a
    obtain ⟨b, hb, hwb⟩ := Finset.mem_image.mp hmem
    rw [← hwb]; exact (Finset.mem_filter.mp hb).2.2
  have hc_lt : ∀ a, (c a).1 < q := fun a ↦ by
    have hmem : r a ∈ R_rows := Finset.orderEmbOfFin_mem R_rows hR_card a
    obtain ⟨b, hb, hwb⟩ := Finset.mem_image.mp hmem
    have hcb : c a = b := by dsimp only [c, r] at hwb ⊢; rw [← hwb, Equiv.symm_apply_apply]
    rw [hcb]; exact (Finset.mem_filter.mp hb).2.1
  let U : GL (Fin n) A := topChartGL A n Q z * (pinnedWordGL A n Q)⁻¹
  have hU_tri : (U : Matrix (Fin n) (Fin n) A).IsUpperUnitriangular :=
    (TauCeti.mem_unitriangularInversionGroup_iff.mp
      (topChartGL_mul_pinnedWordGL_inv_mem_unitriangularInversionGroup A hQ z)).1
  obtain ⟨δ, _, hP⟩ := pinnedWordGL_eq_diagGL_mul_permutationGL A Q
  have hM_entry : ∀ x y : Fin n,
      topChartMatrix A n Q z x y = (U : Matrix (Fin n) (Fin n) A) x (w y) * (δ (w y) : A) :=
    topChartMatrix_entry_eq_unitriangular_mul_diag Q z hP
  have hsub_tri : ((topChartMatrix A n Q z).submatrix r c).IsUpperTriangular := by
    intro i j hji
    have hji' : j < i := hji
    simp only [Matrix.submatrix_apply, hM_entry, c, r, Equiv.apply_symm_apply]
    rw [hU_tri.isUpperTriangular (rowEmb.strictMono hji'), zero_mul]
  refine ⟨r, c, hr_lt, hc_lt, ?_⟩
  rw [Matrix.det_of_isUpperTriangular hsub_tri]
  have hdiag : ∀ i : Fin (oppSchubertRank w p q),
      ((topChartMatrix A n Q z).submatrix r c) i i = (δ (rowEmb i) : A) := fun i ↦ by
    simp only [Matrix.submatrix_apply, hM_entry, c, r, Equiv.apply_symm_apply,
      hU_tri.apply_diag, one_mul]
  simp_rw [hdiag]
  exact IsUnit.of_mul_eq_one
    ((∏ i : Fin (oppSchubertRank w p q), (δ (rowEmb i))⁻¹ : Aˣ) : A)
    (by
      rw [Units.coe_prod, ← Finset.prod_mul_distrib]
      simp)

/-- **Universal Minor Inclusion at $z_\ell = 0$ (Descent Case, $v s < v$)**: over any commutative
ring $A$ and any matrix $M \in \mathrm{M}_n(A)$, whenever `IsRightDescent v s`,
`oppSchubertMinorIdeal (v * transposition s) M ≤ oppSchubertMinorIdeal v (M * pinnedSimpleMatrix)`.
-/
theorem oppSchubertMinorIdeal_le_mul_pinnedSimple_of_isRightDescent
    {A : Type*} [CommRing A] {n : ℕ} {v : Equiv.Perm (Fin n)} {s : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent v s) (M : Matrix (Fin n) (Fin n) A) :
    oppSchubertMinorIdeal (v * transposition s) M ≤
      oppSchubertMinorIdeal v (M * pinnedSimpleMatrix A n s) := by
  set M' := M * pinnedSimpleMatrix A n s
  have hne : strand s ≠ strandSucc s := strand_ne_strandSucc s
  have hM_eq : ∀ a b : Fin n,
      M a b = if b = strand s then -M' a (strandSucc s)
        else if b = strandSucc s then M' a (strand s)
        else M' a b := fun a b ↦ by
    dsimp only [M']
    by_cases hb1 : b = strand s
    · subst hb1; simp only [↓reduceIte, mul_pinnedSimpleMatrix_apply, hne.symm, neg_neg]
    · by_cases hb2 : b = strandSucc s
      · subst hb2; simp only [hb1, ↓reduceIte, mul_pinnedSimpleMatrix_apply]
      · simp only [hb1, hb2, ↓reduceIte, mul_pinnedSimpleMatrix_apply]
  rw [oppSchubertMinorIdeal_def, Ideal.span_le]
  rintro d ⟨p, q, r, c, hr, hc, rfl⟩
  by_cases hcinj : Function.Injective c
  · let c' : Fin (oppSchubertRank (v * transposition s) p q + 1) → Fin n := transposition s ∘ c
    have hdet_rel : (M.submatrix r c).det =
        (if ∃ j, c j = strand s then (-1 : A) else 1) * (M'.submatrix r c').det := by
      by_cases hs1 : ∃ j₁, c j₁ = strand s
      · obtain ⟨j₁, hj₁⟩ := hs1
        simp only [show ∃ j, c j = strand s from ⟨j₁, hj₁⟩, ↓reduceIte]
        have hupd : M.submatrix r c =
            (M'.submatrix r c').updateCol j₁ ((-1 : A) • (M'.submatrix r c').col j₁) := by
          ext i j; rw [Matrix.updateCol_apply]
          by_cases hj : j = j₁
          · subst hj; simp [Matrix.submatrix_apply, hj₁, c', hM_eq]
          · have hne1 : c j ≠ strand s := fun h ↦ hj (hcinj (h.trans hj₁.symm))
            simp only [hj, ↓reduceIte, Matrix.submatrix_apply, Function.comp_apply, c']
            rw [hM_eq]
            by_cases h2 : c j = strandSucc s
            · simp [h2, hne.symm]
            · have hfix : transposition s (c j) = c j := by
                rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hne1 h2
              simp [hne1, h2, hfix]
        rw [hupd, Matrix.det_updateCol_smul]
        have hupd_id : (M'.submatrix r c').updateCol j₁ ((M'.submatrix r c').col j₁) =
            M'.submatrix r c' := by
          ext i j; rw [Matrix.updateCol_apply]; split_ifs with h <;> simp [h]
        rw [hupd_id]
      · simp only [hs1, ↓reduceIte, one_mul]
        congr 1; ext i j
        have hne1 : c j ≠ strand s := fun h ↦ hs1 ⟨j, h⟩
        simp only [Matrix.submatrix_apply, Function.comp_apply, c']
        rw [hM_eq]
        by_cases h2 : c j = strandSucc s
        · simp [h2, hne.symm]
        · have hfix : transposition s (c j) = c j := by
            rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hne1 h2
          simp [hne1, h2, hfix]
    rw [hdet_rel]
    refine Ideal.mul_mem_left _ _ ?_
    by_cases hq : q = s.1 + 1
    · by_cases hs1 : ∃ j₁, c j₁ = strand s
      · obtain ⟨j₁, hj₁⟩ := hs1
        have hc_other : ∀ j, j ≠ j₁ → (c j).1 < s.1 := fun j hj ↦ by
          have hlt1 : (c j).1 < s.1 + 1 := hq ▸ hc j
          have hne1 : (c j).1 ≠ s.1 := fun h ↦
            hj (hcinj (by rw [hj₁]; exact Fin.ext (by simp [h])))
          omega
        by_cases hp : (v (strand s)).1 < p
        · have hvlt : (v (strandSucc s)).1 < (v (strand s)).1 :=
            isRightDescent_permCoxeterSystem_iff.mp hdesc
          have hp2 : (v (strandSucc s)).1 < p := lt_trans hvlt hp
          have hrank_eq : oppSchubertRank (v * transposition s) p (s.1 + 1) =
              oppSchubertRank v p s.1 + 1 := by
            rw [oppSchubertRank_def, oppSchubertRank_def]
            have hset : (Finset.univ.filter fun b : Fin n ↦
                b.1 < s.1 + 1 ∧ ((v * transposition s) b).1 < p) =
                insert (strand s)
                  (Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 ∧ (v b).1 < p) := by
              ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hb, hvb⟩
                by_cases hbs : b.1 < s.1
                · have hfix : transposition s b = b := by
                    rw [transposition_eq_swap]
                    exact Equiv.swap_apply_of_ne_of_ne
                      (fun h ↦ by
                        have := congrArg Fin.val h; simp only [val_strand] at this; omega)
                      (fun h ↦ by
                        have := congrArg Fin.val h; simp only [val_strandSucc] at this; omega)
                  exact Or.inr ⟨hbs, by simpa [Equiv.Perm.mul_apply, hfix] using hvb⟩
                · exact Or.inl (Fin.ext (by simp only [val_strand]; omega))
              · rintro (rfl | ⟨hb, hvb⟩)
                · exact ⟨by simp, by simpa [Equiv.Perm.mul_apply] using hp2⟩
                · have hfix : transposition s b = b := by
                    rw [transposition_eq_swap]
                    exact Equiv.swap_apply_of_ne_of_ne
                      (fun h ↦ by
                        have := congrArg Fin.val h; simp only [val_strand] at this; omega)
                      (fun h ↦ by
                        have := congrArg Fin.val h; simp only [val_strandSucc] at this; omega)
                  exact ⟨by omega, by simpa [Equiv.Perm.mul_apply, hfix] using hvb⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [val_strand])]
          have hk_eq : oppSchubertRank (v * transposition s) p q + 1 =
              (oppSchubertRank v p s.1 + 1) + 1 := by rw [hq, hrank_eq]
          let e : Fin (oppSchubertRank (v * transposition s) p q + 1) ≃
              Fin ((oppSchubertRank v p s.1 + 1) + 1) := finCongr hk_eq
          have hdet_eq : (M'.submatrix r c').det =
              (M'.submatrix (r ∘ e.symm) (c' ∘ e.symm)).det := by
            rw [← Matrix.det_submatrix_equiv_self e.symm (M'.submatrix r c')]; rfl
          rw [hdet_eq, Matrix.det_succ_column _ (e j₁)]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          refine Ideal.mul_mem_left _ _ ?_
          have hsub : ((M'.submatrix (r ∘ e.symm) (c' ∘ e.symm)).submatrix
              i.succAbove (e j₁).succAbove) =
              M'.submatrix ((r ∘ e.symm) ∘ i.succAbove)
                ((c' ∘ e.symm) ∘ (e j₁).succAbove) := by ext a b; rfl
          rw [hsub]
          refine det_submatrix_mem_oppSchubertMinorIdeal v M' p s.1 _ _ (fun a ↦ hr _) fun a ↦ ?_
          have hne_j : e.symm ((e j₁).succAbove a) ≠ j₁ := fun h ↦ by
            have h' := congrArg e h; simp only [Equiv.apply_symm_apply] at h'
            exact Fin.succAbove_ne (e j₁) a h'
          have hlt_s := hc_other _ hne_j
          simp only [Function.comp_apply, c', val_transposition_apply]
          split_ifs <;> omega
        · have hrank_eq : oppSchubertRank v p (s.1 + 2) =
              oppSchubertRank (v * transposition s) p (s.1 + 1) := by
            rw [oppSchubertRank_def, oppSchubertRank_def]
            refine Finset.card_bij (fun b _ ↦ transposition s b) (fun b hb ↦ ?_)
              (fun _ _ _ _ h ↦ (transposition s).injective h) (fun b hb ↦ ?_)
            · obtain ⟨hbq, hvb⟩ := (Finset.mem_filter.mp hb).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · have hb_ne : b ≠ strand s := fun h ↦ hp (h ▸ hvb)
                have hb_val : b.1 ≠ s.1 := fun h ↦ hb_ne (Fin.ext (by simp [h]))
                rw [val_transposition_apply]; split_ifs <;> omega
              · rw [Equiv.Perm.mul_apply, transposition_eq_swap, Equiv.swap_apply_self]; exact hvb
            · obtain ⟨hbq, hvb⟩ := (Finset.mem_filter.mp hb).2
              refine ⟨transposition s b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
                by rw [transposition_eq_swap, Equiv.swap_apply_self]⟩
              · rw [val_transposition_apply]; split_ifs <;> omega
              · simpa [Equiv.Perm.mul_apply] using hvb
          refine det_submatrix_mem_oppSchubertMinorIdeal_of_gt v M' p (s.1 + 2) _ ?_ r c' hr ?_
          · rw [hq, hrank_eq]; omega
          · intro a
            simp only [Function.comp_apply, c', val_transposition_apply]
            have := hc a; split_ifs <;> omega
      · have hle := (oppSchubertRank_mul_transposition_of_isRightDescent hdesc p q).2 hq
        refine det_submatrix_mem_oppSchubertMinorIdeal_of_gt v M' p q _ (by rw [hq]; omega) r c'
          hr ?_
        intro a
        have ha_lt := hc a
        have ha_ne : (c a).1 ≠ s.1 := fun h ↦ hs1 ⟨a, Fin.ext (by simp [h])⟩
        simp only [Function.comp_apply, c', val_transposition_apply]
        split_ifs <;> omega
    · have hrank_eq := (oppSchubertRank_mul_transposition_of_isRightDescent hdesc p q).1 hq
      refine det_submatrix_mem_oppSchubertMinorIdeal_of_gt v M' p q _ (by omega) r c' hr ?_
      intro a
      have ha_lt := hc a
      simp only [Function.comp_apply, c', val_transposition_apply]
      split_ifs <;> omega
  · unfold Function.Injective at hcinj; push Not at hcinj
    obtain ⟨a, b, hcab, hab⟩ := hcinj
    rw [det_submatrix_eq_zero_of_col_eq M r c hab hcab]
    exact Submodule.zero_mem _

/-- **Exact Last-Variable Minor ($ws < w$, $v \not\le ws$)**: over any commutative ring $R$, if $Q'$
is a reduced word for $w'$, $s$ is a right ascent of $w'$, and $v \not\le w'$ in strong Bruhat
order, then the last variable $X_{|Q'|}$ belongs to the Kazhdan–Lusztig ideal
$I_{Q' \mathbin{++} [s]}(X^{w' s}_{v\circ})$. (No right-descent assumption on $v$ is needed: when
$v \le w' s$ the lifting property forces $v s < v$, while when $v \not\le w' s$ the ideal contains
a unit minor and equals $\top$.) -/
theorem X_last_mem_kazhdanLusztigIdeal
    (R : Type*) [CommRing R] {n : ℕ} {Q' : List (Fin (n - 1))}
    (hQ' : (permCoxeterSystem n).IsReduced Q') {s : Fin (n - 1)}
    (hws_asc : ¬ (permCoxeterSystem n).IsRightDescent ((permCoxeterSystem n).wordProd Q') s)
    {v : Equiv.Perm (Fin n)}
    (hnotle : ¬ (permCoxeterSystem n).BruhatLE v ((permCoxeterSystem n).wordProd Q')) :
    MvPolynomial.X ⟨Q'.length, by simp⟩ ∈ kazhdanLusztigIdeal R n v (Q' ++ [s]) := by
  classical
  set A := MvPolynomial (Fin (Q' ++ [s]).length) R
  set w' := (permCoxeterSystem n).wordProd Q'
  set w := (permCoxeterSystem n).wordProd (Q' ++ [s])
  have hQ_red : (permCoxeterSystem n).IsReduced (Q' ++ [s]) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
      List.length_append, List.length_singleton]
    have h := (permCoxeterSystem n).not_isRightDescent_iff.mp hws_asc
    rw [hQ'.eq] at h
    exact h
  by_cases hvw : (permCoxeterSystem n).BruhatLE v w
  · have hex : ∃ p q : ℕ, oppSchubertRank v p q < oppSchubertRank w' p q := by
      by_contra hall; push Not at hall
      exact hnotle ((bruhatLE_iff_oppSchubertRank_le v w').mpr hall)
    obtain ⟨p, q, hpq⟩ := hex
    have hw_le : oppSchubertRank w p q ≤ oppSchubertRank v p q :=
      (bruhatLE_iff_oppSchubertRank_le v w).mp hvw p q
    have hw_eq : w = w' * transposition s := by simp [w, w', CoxeterSystem.wordProd_append]
    have hq_eq : q = s.1 + 1 := by
      by_contra hq_ne
      have hdesc_w : (permCoxeterSystem n).IsRightDescent w s := by
        rw [hw_eq, isRightDescent_permCoxeterSystem_iff, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          transposition_apply_strand, transposition_apply_strandSucc]
        exact lt_of_le_of_ne (not_lt.mp (isRightDescent_permCoxeterSystem_iff.not.mp hws_asc))
          (w'.injective.ne (strand_ne_strandSucc s))
      have hsame := (oppSchubertRank_mul_transposition_of_isRightDescent hdesc_w p q).1 hq_ne
      rw [hw_eq, mul_transposition_mul_self] at hsame
      rw [← hw_eq] at hsame
      omega
    subst hq_eq
    have hw'_lt : (w' (strand s)).1 < p ∧ p ≤ (w' (strandSucc s)).1 := by
      have hstrict : oppSchubertRank (w' * transposition s) p (s.1 + 1) <
          oppSchubertRank w' p (s.1 + 1) := by
        rw [← hw_eq]; omega
      rw [oppSchubertRank_succ_eq_add_ite w',
        oppSchubertRank_succ_eq_add_ite (w' * transposition s),
        filter_lt_transposition_eq, Equiv.Perm.mul_apply, transposition_apply_strand] at hstrict
      split_ifs at hstrict with h1 h2 <;> omega
    let S : Finset (Fin n) := Finset.univ.filter fun b : Fin n ↦ b.1 < s.1 + 1 ∧ (w' b).1 < p
    have hS_card : S.card = oppSchubertRank w' p (s.1 + 1) := rfl
    let R_rows : Finset (Fin n) := S.image w'
    have hR_card : R_rows.card = S.card := Finset.card_image_of_injective S w'.injective
    let rowEmb : Fin S.card ↪o Fin n := R_rows.orderEmbOfFin hR_card
    let r : Fin S.card → Fin n := fun i ↦ rowEmb i
    let c : Fin S.card → Fin n := fun j ↦ w'.symm (rowEmb j)
    have hr_lt : ∀ a, (r a).1 < p := fun a ↦ by
      have hmem : r a ∈ R_rows := Finset.orderEmbOfFin_mem R_rows hR_card a
      obtain ⟨b, hb, hwb⟩ := Finset.mem_image.mp hmem
      rw [← hwb]; exact (Finset.mem_filter.mp hb).2.2
    have hc_lt : ∀ a, (c a).1 < s.1 + 1 := fun a ↦ by
      have hmem : r a ∈ R_rows := Finset.orderEmbOfFin_mem R_rows hR_card a
      obtain ⟨b, hb, hwb⟩ := Finset.mem_image.mp hmem
      have hcb : c a = b := by dsimp only [c, r] at hwb ⊢; rw [← hwb, Equiv.symm_apply_apply]
      rw [hcb]; exact (Finset.mem_filter.mp hb).2.1
    have hs_mem : strand s ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, hw'_lt.1⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin S.card, rowEmb j₀ = w' (strand s) := by
      have hmem : w' (strand s) ∈ R_rows := Finset.mem_image_of_mem w' hs_mem
      have hrange : Set.range rowEmb = (R_rows : Set (Fin n)) := by
        rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
          Finset.image_orderEmbOfFin_univ]
      rw [← Set.mem_range, hrange]
      exact hmem
    let z' : Fin Q'.length → A := fun k ↦ MvPolynomial.X ⟨k.1, by simp⟩
    let Xlast : A := MvPolynomial.X ⟨Q'.length, by simp⟩
    let M₀ : Matrix (Fin n) (Fin n) A := topChartMatrix A n Q' z'
    have hM'_eq : genericTopChartMatrix R n (Q' ++ [s]) =
        M₀ * (posRootMatrix A n s Xlast * pinnedSimpleMatrix A n s) := by
      rw [genericTopChartMatrix_def, topChartMatrix_append_singleton]
    let U₀ : GL (Fin n) A := topChartGL A n Q' z' * (pinnedWordGL A n Q')⁻¹
    have hU₀_mem : U₀ ∈ TauCeti.unitriangularInversionGroup A w' :=
      topChartGL_mul_pinnedWordGL_inv_mem_unitriangularInversionGroup A hQ' z'
    obtain ⟨hU₀_tri, hU₀_inv⟩ := TauCeti.mem_unitriangularInversionGroup_iff.mp hU₀_mem
    obtain ⟨δ, _, hP₀⟩ := pinnedWordGL_eq_diagGL_mul_permutationGL A Q'
    have hM₀_entry : ∀ x y : Fin n,
        M₀ x y = (U₀ : Matrix (Fin n) (Fin n) A) x (w' y) * (δ (w' y) : A) :=
      topChartMatrix_entry_eq_unitriangular_mul_diag Q' z' hP₀
    have hM₀_succ_zero : ∀ i : Fin S.card, M₀ (r i) (strandSucc s) = 0 := fun i ↦ by
      rw [hM₀_entry]
      have hri_lt : r i < w' (strandSucc s) := Fin.lt_def.mpr (lt_of_lt_of_le (hr_lt i) hw'_lt.2)
      have hci_lt : w'.symm (r i) < w'.symm (w' (strandSucc s)) := by
        have hci := hc_lt i
        change (c i).1 < s.1 + 1 at hci
        simpa [c, r, Fin.lt_def, val_strandSucc] using hci
      rw [hU₀_inv (r i) (w' (strandSucc s)) hri_lt hci_lt, zero_mul]
    have hsub_entry : ∀ i j : Fin S.card,
        ((genericTopChartMatrix R n (Q' ++ [s])).submatrix r c) i j =
          (if j = j₀ then Xlast else 1) *
            ((U₀ : Matrix (Fin n) (Fin n) A) (rowEmb i) (rowEmb j) * (δ (rowEmb j) : A)) := by
      intro i j
      rw [Matrix.submatrix_apply, hM'_eq, mul_posRootMatrix_mul_pinnedSimpleMatrix_apply]
      by_cases hj : j = j₀
      · subst hj
        have hcj : c j = strand s := by simp [c, hj₀]
        simp only [hcj, ↓reduceIte, hM₀_succ_zero i, add_zero, hM₀_entry, r, hj₀]
      · have hcj1 : c j ≠ strand s := fun h ↦
          hj (rowEmb.injective (by rw [hj₀]; simpa [c] using congrArg w' h))
        have hcj2 : c j ≠ strandSucc s := fun h ↦ by
          have := hc_lt j; have hval := congrArg Fin.val h
          rw [val_strandSucc] at hval; omega
        simp only [hj, hcj1, hcj2, ↓reduceIte, one_mul, hM₀_entry, r, c, Equiv.apply_symm_apply]
    have hsub_tri :
        ((genericTopChartMatrix R n (Q' ++ [s])).submatrix r c).IsUpperTriangular := by
      intro i j hji
      have hji' : j < i := hji
      rw [hsub_entry, hU₀_tri.isUpperTriangular (rowEmb.strictMono hji'), zero_mul, mul_zero]
    have hdet_eq : ((genericTopChartMatrix R n (Q' ++ [s])).submatrix r c).det =
        (∏ j : Fin S.card, (δ (rowEmb j) : A)) * Xlast := by
      rw [Matrix.det_of_isUpperTriangular hsub_tri]
      have hdiag : ∀ j : Fin S.card,
          ((genericTopChartMatrix R n (Q' ++ [s])).submatrix r c) j j =
            (δ (rowEmb j) : A) * (if j = j₀ then Xlast else 1) := fun j ↦ by
        rw [hsub_entry, hU₀_tri.apply_diag, one_mul, mul_comm]
      simp_rw [hdiag, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hmem_det : ((genericTopChartMatrix R n (Q' ++ [s])).submatrix r c).det ∈
        kazhdanLusztigIdeal R n v (Q' ++ [s]) :=
      det_submatrix_mem_oppSchubertMinorIdeal_of_gt v (genericTopChartMatrix R n (Q' ++ [s]))
        p (s.1 + 1) S.card (by rw [hS_card]; exact hpq) r c hr_lt hc_lt
    rw [hdet_eq] at hmem_det
    have hX : Xlast = (∏ j : Fin S.card, ((δ (rowEmb j))⁻¹ : Aˣ)) *
        ((∏ j : Fin S.card, (δ (rowEmb j) : A)) * Xlast) := by
      rw [← mul_assoc]
      have hprod : (↑(∏ j : Fin S.card, (δ (rowEmb j))⁻¹) : A) *
          (∏ j : Fin S.card, (δ (rowEmb j) : A)) = 1 := by
        rw [Units.coe_prod, ← Finset.prod_mul_distrib]
        simp
      rw [hprod, one_mul]
    rw [show MvPolynomial.X ⟨Q'.length, by simp⟩ = Xlast from rfl, hX]
    exact Ideal.mul_mem_left _ _ hmem_det
  · have hex : ∃ p q : ℕ, oppSchubertRank v p q < oppSchubertRank w p q := by
      by_contra hall; push Not at hall
      exact hvw ((bruhatLE_iff_oppSchubertRank_le v w).mpr hall)
    obtain ⟨p, q, hpq⟩ := hex
    obtain ⟨r, c, hr_lt, hc_lt, hunit⟩ :=
      exists_unit_minor_topChartMatrix hQ_red (MvPolynomial.X : Fin (Q' ++ [s]).length → A) p q
    have hmem_det : ((genericTopChartMatrix R n (Q' ++ [s])).submatrix r c).det ∈
        kazhdanLusztigIdeal R n v (Q' ++ [s]) := by
      rw [kazhdanLusztigIdeal_def, genericTopChartMatrix_def]
      exact det_submatrix_mem_oppSchubertMinorIdeal_of_gt v _ p q _ hpq r c hr_lt hc_lt
    obtain ⟨u_det, hu_det⟩ := hunit
    have h1 : (1 : A) ∈ kazhdanLusztigIdeal R n v (Q' ++ [s]) := by
      rw [show (1 : A) = ((u_det⁻¹ : Aˣ) : A) *
          ((genericTopChartMatrix R n (Q' ++ [s])).submatrix r c).det by
        rw [genericTopChartMatrix_def, ← hu_det]; simp]
      exact Ideal.mul_mem_left _ _ hmem_det
    simpa using Ideal.mul_mem_left _ (MvPolynomial.X ⟨Q'.length, by simp⟩) h1

/-- **Point-Level Descent Characterization over any Field $K$**: when $Q'$ is reduced for $w'$,
$s$ is a right ascent of $w'$ and a right descent of $v$, and $v \not\le w'$, a point
$(z', z_\ell) \in K^{|Q'| + 1}$ lies in $X^{w' s}_{v\circ}(K)$ if and only if $z_\ell = 0$ and
$z' \in X^{w'}_{(v s)\circ}(K)$. -/
theorem mem_kazhdanLusztigPoints_append_singleton_iff
    {K : Type*} [Field K] {n : ℕ} {Q' : List (Fin (n - 1))}
    (hQ' : (permCoxeterSystem n).IsReduced Q') {s : Fin (n - 1)}
    (hws_asc : ¬ (permCoxeterSystem n).IsRightDescent ((permCoxeterSystem n).wordProd Q') s)
    {v : Equiv.Perm (Fin n)} (hv_desc : (permCoxeterSystem n).IsRightDescent v s)
    (hnotle : ¬ (permCoxeterSystem n).BruhatLE v ((permCoxeterSystem n).wordProd Q'))
    (z' : Fin Q'.length → K) (z_last : K) :
    (Fin.snoc z' z_last ∘ Fin.cast (by simp) : Fin (Q' ++ [s]).length → K) ∈
        kazhdanLusztigPoints K n v (Q' ++ [s]) ↔
      z_last = 0 ∧ z' ∈ kazhdanLusztigPoints K n (v * transposition s) Q' := by
  let z : Fin (Q' ++ [s]).length → K := Fin.snoc z' z_last ∘ Fin.cast (by simp)
  have hz_pref : (fun k : Fin Q'.length ↦ z ⟨k.1, by simp⟩) = z' := by
    funext k
    simp only [z, Function.comp_apply]
    have hcast : Fin.cast (by simp) (⟨k.1, by simp⟩ : Fin (Q' ++ [s]).length) = k.castSucc :=
      Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc]
  have hz_last : z ⟨Q'.length, by simp⟩ = z_last := by
    simp only [z, Function.comp_apply]
    have hcast : Fin.cast (by simp) (⟨Q'.length, by simp⟩ : Fin (Q' ++ [s]).length) =
        Fin.last Q'.length := Fin.ext rfl
    rw [hcast, Fin.snoc_last]
  change z ∈ kazhdanLusztigPoints K n v (Q' ++ [s]) ↔ _
  constructor
  · intro hz
    have hX := X_last_mem_kazhdanLusztigIdeal K hQ' hws_asc hnotle
    have hlast0 : z_last = 0 := by
      have hev := hz _ hX
      rw [MvPolynomial.eval_X, hz_last] at hev
      exact hev
    refine ⟨hlast0, ?_⟩
    rw [mem_kazhdanLusztigPoints_iff_oppSchubertMinorIdeal_eq_bot] at hz ⊢
    rw [topChartMatrix_append_singleton, hz_pref, hz_last, hlast0, posRootMatrix_zero,
      one_mul] at hz
    have hle := oppSchubertMinorIdeal_le_mul_pinnedSimple_of_isRightDescent hv_desc
      (topChartMatrix K n Q' z')
    exact le_bot_iff.mp (hz ▸ hle)
  · rintro ⟨rfl, hz'⟩
    rw [mem_kazhdanLusztigPoints_iff_oppSchubertMinorIdeal_eq_bot] at hz' ⊢
    rw [topChartMatrix_append_singleton, hz_pref, hz_last, posRootMatrix_zero, one_mul]
    have hz'_gl : oppSchubertMinorIdeal (v * transposition s)
        ((topChartGL K n Q' z' : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = ⊥ := by
      simpa using hz'
    obtain ⟨u, hvsu, b₁, b₂, hdecomp⟩ :=
      (oppSchubertMinorIdeal_eq_bot_iff_exists_bruhatLE (v * transposition s)
        (topChartGL K n Q' z')).mp hz'_gl
    set w' := (permCoxeterSystem n).wordProd Q'
    have huw' : (permCoxeterSystem n).BruhatLE u w' := by
      rw [bruhatLE_iff_oppSchubertRank_le]
      intro p q
      by_contra hlt_rk
      push Not at hlt_rk
      have hu_bot : oppSchubertMinorIdeal u (topChartMatrix K n Q' z') = ⊥ := by
        rw [← coe_topChartGL]
        exact (oppSchubertMinorIdeal_eq_bot_iff_exists_bruhatLE u (topChartGL K n Q' z')).mpr
          ⟨u, (permCoxeterSystem n).bruhatLE_refl u, b₁, b₂, hdecomp⟩
      obtain ⟨r, c, hr_lt, hc_lt, hunit⟩ := exists_unit_minor_topChartMatrix hQ' z' p q
      have hdet_zero : ((topChartMatrix K n Q' z').submatrix r c).det = 0 := by
        have hmem := det_submatrix_mem_oppSchubertMinorIdeal_of_gt u (topChartMatrix K n Q' z')
          p q _ hlt_rk r c hr_lt hc_lt
        rwa [hu_bot, Ideal.mem_bot] at hmem
      exact hunit.ne_zero hdet_zero
    have hu_asc : ¬ (permCoxeterSystem n).IsRightDescent u s := fun hu_desc ↦ by
      have hvu : (permCoxeterSystem n).BruhatLE v u := by
        have h := hvsu.mul_simple_of_isRightDescent s hu_desc
        simpa [permCoxeterSystem_simple] using h
      exact hnotle (hvu.trans huw')
    have hb₂_up : ((b₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
      TauCeti.UpperTriangularGroup.isUpperTriangular b₂
    have hb₂_diag_ne :
        ((b₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (strand s) (strand s) ≠ 0 := by
      have hdet := Matrix.GeneralLinearGroup.det_ne_zero (b₂ : GL (Fin n) K)
      rw [Matrix.det_of_isUpperTriangular hb₂_up] at hdet
      exact (Finset.prod_ne_zero_iff.mp hdet) (strand s) (Finset.mem_univ _)
    let c₀ : K := -(((b₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (strand s) (strand s))⁻¹ *
      ((b₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (strand s) (strandSucc s)
    let b₂' : GL (Fin n) K := (b₂ : GL (Fin n) K) * posRootGL K n s c₀
    have hb₂'_mem : b₂' ∈ TauCeti.upperTriangularGroup (Fin n) K := by
      refine mul_mem b₂.2 ?_
      exact TauCeti.transvectionUnit_mem_upperTriangularGroup (Fin.lt_def.mpr (by simp)) c₀
    have hb₂'_zero : (b₂' : Matrix (Fin n) (Fin n) K) (strand s) (strandSucc s) = 0 := by
      rw [show (b₂' : Matrix (Fin n) (Fin n) K) =
          ((b₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
            (1 + Matrix.single (strand s) (strandSucc s) c₀) by
        simp [b₂', Units.val_mul, posRootMatrix_def]]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_eq_single (strand s)]
      · simp only [Matrix.single_apply, and_self, ↓reduceIte, c₀]
        field_simp [hb₂_diag_ne]
        ring
      · intro x _ hx; simp [hx.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    obtain ⟨εs, _, hs_eq⟩ := pinnedSimpleGL_eq_diagGL_mul_permutationGL K s
    have hconj_b₂' : (TauCeti.permutationGL (k := K) (transposition s))⁻¹ *
        (b₂' * TauCeti.diagGL εs) * TauCeti.permutationGL (k := K) (transposition s) ∈
        TauCeti.upperTriangularGroup (Fin n) K := by
      rw [TauCeti.UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff]
      intro i j hji
      have hprod_up : ((b₂' * TauCeti.diagGL εs : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
        TauCeti.UpperTriangularGroup.mem_iff.mp
          (mul_mem hb₂'_mem (TauCeti.UpperTriangularGroup.diagonalTorus_le
            (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨εs, rfl⟩)))
      by_cases hpair : j = strand s ∧ i = strandSucc s
      · obtain ⟨rfl, rfl⟩ := hpair
        simp only [transposition_apply_strand, transposition_apply_strandSucc, Units.val_mul,
          TauCeti.diagGL_coe, Matrix.mul_diagonal, hb₂'_zero, zero_mul]
      · have hord : transposition s j < transposition s i := by
          by_contra hge
          have hlt' : transposition s i < transposition s j :=
            lt_of_le_of_ne (not_lt.mp hge) ((transposition s).injective.ne hji.ne).symm
          exact hpair (eq_strand_of_transposition_lt hji hlt')
        exact hprod_up hord
    let zc : Fin (Q' ++ [s]).length → K := Fin.snoc z' c₀ ∘ Fin.cast (by simp)
    have hzc_pref : (fun k : Fin Q'.length ↦ zc ⟨k.1, by simp⟩) = z' := by
      funext k; simp only [zc, Function.comp_apply]
      have hcast : Fin.cast (by simp) (⟨k.1, by simp⟩ : Fin (Q' ++ [s]).length) = k.castSucc :=
        Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
    have hzc_last : zc ⟨Q'.length, by simp⟩ = c₀ := by
      simp only [zc, Function.comp_apply]
      have hcast : Fin.cast (by simp) (⟨Q'.length, by simp⟩ : Fin (Q' ++ [s]).length) =
          Fin.last Q'.length := Fin.ext rfl
      rw [hcast, Fin.snoc_last]
    have hzc_decomp : topChartGL K n (Q' ++ [s]) zc =
        lowerTriangularToGL b₁ * TauCeti.permutationGL (k := K) (u * transposition s) *
          ((TauCeti.permutationGL (k := K) (transposition s))⁻¹ *
            (b₂' * TauCeti.diagGL εs) * TauCeti.permutationGL (k := K) (transposition s)) := by
      rw [topChartGL_append_singleton, hzc_pref, hzc_last, hdecomp, hs_eq, map_mul]
      dsimp only [b₂']
      group
    have hvus : (permCoxeterSystem n).BruhatLE v (u * transposition s) := by
      have h := hvsu.mul_simple_of_not_isRightDescent s hu_asc
      simpa [permCoxeterSystem_simple] using h
    have hzc_mem : zc ∈ kazhdanLusztigPoints K n v (Q' ++ [s]) := by
      rw [mem_kazhdanLusztigPoints_iff_oppSchubertMinorIdeal_eq_bot, ← coe_topChartGL]
      exact (oppSchubertMinorIdeal_eq_bot_iff_exists_bruhatLE v _).mpr
        ⟨u * transposition s, hvus, b₁, ⟨_, hconj_b₂'⟩, hzc_decomp⟩
    have hc₀_zero : c₀ = 0 := by
      have hX := X_last_mem_kazhdanLusztigIdeal K hQ' hws_asc hnotle
      have hev := hzc_mem _ hX
      simpa [MvPolynomial.eval_X, hzc_last] using hev
    rw [mem_kazhdanLusztigPoints_iff_oppSchubertMinorIdeal_eq_bot, topChartMatrix_append_singleton,
      hzc_pref, hzc_last, hc₀_zero, posRootMatrix_zero, one_mul] at hzc_mem
    exact hzc_mem

/-- **Point-Level Descent Equivalence**: over any field $K$, when $Q'$ is reduced for $w'$, $s$ is
a right ascent of $w'$ and a right descent of $v$, and $v \not\le w'$, projecting off the last
coordinate (which vanishes identically) induces an explicit equivalence
$X^{w' s}_{v\circ}(K) \simeq X^{w'}_{(v s)\circ}(K)$. -/
def kazhdanLusztigPointsEquivOfIsRightDescent
    {K : Type*} [Field K] {n : ℕ} {Q' : List (Fin (n - 1))}
    (hQ' : (permCoxeterSystem n).IsReduced Q') {s : Fin (n - 1)}
    (hws_asc : ¬ (permCoxeterSystem n).IsRightDescent ((permCoxeterSystem n).wordProd Q') s)
    {v : Equiv.Perm (Fin n)} (hv_desc : (permCoxeterSystem n).IsRightDescent v s)
    (hnotle : ¬ (permCoxeterSystem n).BruhatLE v ((permCoxeterSystem n).wordProd Q')) :
    kazhdanLusztigPoints K n v (Q' ++ [s]) ≃
      kazhdanLusztigPoints K n (v * transposition s) Q' where
  toFun z := ⟨fun k ↦ z.1 ⟨k.1, by simp⟩, by
    have hsnoc : z.1 =
        Fin.snoc (fun k : Fin Q'.length ↦ z.1 ⟨k.1, by simp⟩) (z.1 ⟨Q'.length, by simp⟩) ∘
          Fin.cast (by simp) := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k.1 < Q'.length
      · have hcast : Fin.cast (by simp) k = (⟨k.1, hk⟩ : Fin Q'.length).castSucc := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
      · have hklt : k.1 < Q'.length + 1 := by simpa using k.isLt
        have hkeq : k.1 = Q'.length := by omega
        have hcast : Fin.cast (by simp) k = Fin.last Q'.length := Fin.ext hkeq
        rw [hcast, Fin.snoc_last]
        have hkeq' : k = ⟨Q'.length, by simp⟩ := Fin.ext hkeq
        rw [hkeq']
    have hmem := z.2
    rw [hsnoc, mem_kazhdanLusztigPoints_append_singleton_iff hQ' hws_asc hv_desc hnotle] at hmem
    exact hmem.2⟩
  invFun z' := ⟨Fin.snoc z'.1 0 ∘ Fin.cast (by simp),
    (mem_kazhdanLusztigPoints_append_singleton_iff hQ' hws_asc hv_desc hnotle z'.1 0).mpr
      ⟨rfl, z'.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    have hX := X_last_mem_kazhdanLusztigIdeal K hQ' hws_asc hnotle
    have hz0 : z.1 ⟨Q'.length, by simp⟩ = 0 := by
      simpa [MvPolynomial.eval_X] using z.2 _ hX
    funext k
    simp only [Function.comp_apply]
    by_cases hk : k.1 < Q'.length
    · have hcast : Fin.cast (by simp) k = (⟨k.1, hk⟩ : Fin Q'.length).castSucc := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
    · have hklt : k.1 < Q'.length + 1 := by simpa using k.isLt
      have hkeq : k.1 = Q'.length := by omega
      have hcast : Fin.cast (by simp) k = Fin.last Q'.length := Fin.ext hkeq
      rw [hcast, Fin.snoc_last]
      have hkeq' : k = ⟨Q'.length, by simp⟩ := Fin.ext hkeq
      rw [hkeq', hz0]
  right_inv z' := by
    apply Subtype.ext
    funext k
    simp only [Function.comp_apply]
    have hcast : Fin.cast (by simp) (⟨k.1, by simp⟩ : Fin (Q' ++ [s]).length) = k.castSucc :=
      Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc]

/-- Forward coordinate formula for `kazhdanLusztigPointsEquivOfIsRightDescent`: projecting a point
of $X^{w' s}_{v\circ}(K)$ onto its first $|Q'|$ coordinates. -/
@[simp] theorem kazhdanLusztigPointsEquivOfIsRightDescent_apply
    {K : Type*} [Field K] {n : ℕ} {Q' : List (Fin (n - 1))}
    (hQ' : (permCoxeterSystem n).IsReduced Q') {s : Fin (n - 1)}
    (hws_asc : ¬ (permCoxeterSystem n).IsRightDescent ((permCoxeterSystem n).wordProd Q') s)
    {v : Equiv.Perm (Fin n)} (hv_desc : (permCoxeterSystem n).IsRightDescent v s)
    (hnotle : ¬ (permCoxeterSystem n).BruhatLE v ((permCoxeterSystem n).wordProd Q'))
    (z : kazhdanLusztigPoints K n v (Q' ++ [s])) (k : Fin Q'.length) :
    (kazhdanLusztigPointsEquivOfIsRightDescent hQ' hws_asc hv_desc hnotle z : Fin Q'.length → K)
        k = z.1 ⟨k.1, by simp⟩ := rfl

/-- Inverse coordinate formula for `kazhdanLusztigPointsEquivOfIsRightDescent`: appending a trailing
zero coordinate to a point of $X^{w'}_{(v s)\circ}(K)$. -/
@[simp] theorem kazhdanLusztigPointsEquivOfIsRightDescent_symm_apply
    {K : Type*} [Field K] {n : ℕ} {Q' : List (Fin (n - 1))}
    (hQ' : (permCoxeterSystem n).IsReduced Q') {s : Fin (n - 1)}
    (hws_asc : ¬ (permCoxeterSystem n).IsRightDescent ((permCoxeterSystem n).wordProd Q') s)
    {v : Equiv.Perm (Fin n)} (hv_desc : (permCoxeterSystem n).IsRightDescent v s)
    (hnotle : ¬ (permCoxeterSystem n).BruhatLE v ((permCoxeterSystem n).wordProd Q'))
    (z' : kazhdanLusztigPoints K n (v * transposition s) Q') (k : Fin (Q' ++ [s]).length) :
    ((kazhdanLusztigPointsEquivOfIsRightDescent hQ' hws_asc hv_desc hnotle).symm z' :
        Fin (Q' ++ [s]).length → K) k =
      Fin.snoc (α := fun _ ↦ K) z'.1 0 (Fin.cast (by simp) k) := rfl

end DescentRecursion

/-! ### Section 2: Concrete Witnesses in $\mathfrak{S}_2$ and $\mathfrak{S}_3$ -/

section Witnesses

/-- **Concrete witness in $\mathfrak{S}_2$**: for $n = 2$, $Q = [0]$, and $v = s_0$, the
Kazhdan–Lusztig ideal over any commutative ring $R$ is generated by the single indeterminate
$X_0$. -/
theorem kazhdanLusztigIdeal_two_swap (R : Type*) [CommRing R] :
    kazhdanLusztigIdeal R 2 (transposition (n := 2) 0) [0] =
      Ideal.span {MvPolynomial.X (0 : Fin ([0] : List (Fin 1)).length)} := by
  have hQ'_red : (permCoxeterSystem 2).IsReduced ([] : List (Fin 1)) := by
    simp [CoxeterSystem.IsReduced]
  have hws_asc : ¬ (permCoxeterSystem 2).IsRightDescent
      ((permCoxeterSystem 2).wordProd ([] : List (Fin 1))) 0 := by
    rw [CoxeterSystem.wordProd_nil, isRightDescent_permCoxeterSystem_iff]
    simp [Fin.lt_def]
  have hnotle : ¬ (permCoxeterSystem 2).BruhatLE (transposition (n := 2) 0)
      ((permCoxeterSystem 2).wordProd ([] : List (Fin 1))) := by
    rw [CoxeterSystem.wordProd_nil, (permCoxeterSystem 2).bruhatLE_one_iff]
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ (σ 0).1) h
    have hval : (transposition (n := 2) 0 0).1 = 1 := by
      rw [val_transposition_apply]; simp
    simp [hval] at h0
  refine le_antisymm ?_ ?_
  · rw [kazhdanLusztigIdeal_def, oppSchubertMinorIdeal_def, Ideal.span_le]
    rintro d ⟨p, q, r, c, hr, hc, rfl⟩
    by_cases hpq : oppSchubertRank (transposition (n := 2) 0) p q = 0
    · by_cases h11 : p = 1 ∧ q = 1
      · obtain ⟨rfl, rfl⟩ := h11
        have hlen : oppSchubertRank (transposition (n := 2) 0) 1 1 = 0 := hpq
        have hr0 : ∀ a, r a = 0 := fun a ↦ Fin.ext (by have := hr a; omega)
        have hc0 : ∀ a, c a = 0 := fun a ↦ Fin.ext (by have := hc a; omega)
        have hdet : ((genericTopChartMatrix R 2 [0]).submatrix r c).det =
            MvPolynomial.X (0 : Fin ([0] : List (Fin 1)).length) := by
          have heq : oppSchubertRank (transposition (n := 2) 0) 1 1 + 1 = 1 := by rw [hlen]
          let e : Fin (oppSchubertRank (transposition (n := 2) 0) 1 1 + 1) ≃ Fin 1 := finCongr heq
          rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_one]
          simp only [Matrix.submatrix_apply, hr0, hc0, genericTopChartMatrix_def]
          change topChartMatrix _ 2 ([] ++ [0]) MvPolynomial.X 0 0 = _
          rw [topChartMatrix_append_singleton, topChartMatrix_nil, one_mul,
            posRootMatrix_mul_pinnedSimpleMatrix_apply]
          have h0s : (0 : Fin 2) = strand (n := 2) 0 := Fin.ext (by simp)
          simp [h0s]
        rw [hdet]
        exact Ideal.subset_span (Set.mem_singleton _)
      · exfalso
        have hp0 : p ≠ 0 := fun h ↦ by have := hr ⟨0, by omega⟩; omega
        have hq0 : q ≠ 0 := fun h ↦ by have := hc ⟨0, by omega⟩; omega
        have hgt : 2 ≤ p ∨ 2 ≤ q := by omega
        have hpos : 0 < oppSchubertRank (transposition (n := 2) 0) p q := by
          rw [oppSchubertRank_def, Finset.card_pos]
          rcases hgt with hp2 | hq2
          · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩⟩
            have : (transposition (n := 2) 0 0).1 = 1 := by
              rw [val_transposition_apply]; simp
            omega
          · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩⟩
            have : (transposition (n := 2) 0 1).1 = 0 := by
              rw [val_transposition_apply]; simp
            omega
        omega
    · by_cases hge2 : 2 ≤ oppSchubertRank (transposition (n := 2) 0) p q
      · have hnotinj : ¬ Function.Injective c := fun hinj ↦ by
          have := Fintype.card_le_of_injective c hinj
          simp only [Fintype.card_fin] at this; omega
        unfold Function.Injective at hnotinj; push Not at hnotinj
        obtain ⟨a, b, hcab, hab⟩ := hnotinj
        rw [det_submatrix_eq_zero_of_col_eq _ r c hab hcab]
        exact Submodule.zero_mem _
      · have hcard2 : oppSchubertRank (transposition (n := 2) 0) p q = 1 := by omega
        by_cases hp2 : p < 2
        · have hr0 : ∀ a, r a = 0 := fun a ↦ Fin.ext (by have := hr a; omega)
          have h01 : (⟨0, by omega⟩ : Fin (oppSchubertRank (transposition (n := 2) 0) p q + 1)) ≠
              ⟨1, by omega⟩ := by simp [Fin.ext_iff]
          have hdet0 : ((genericTopChartMatrix R 2 [0]).submatrix r c).det = 0 :=
            Matrix.det_zero_of_row_eq h01 (funext fun j ↦ by simp [Matrix.submatrix_apply, hr0])
          rw [hdet0]; exact Submodule.zero_mem _
        · by_cases hq2 : q < 2
          · have hc0 : ∀ a, c a = 0 := fun a ↦ Fin.ext (by have := hc a; omega)
            have h01 : (⟨0, by omega⟩ : Fin (oppSchubertRank (transposition (n := 2) 0) p q + 1)) ≠
                ⟨1, by omega⟩ := by simp [Fin.ext_iff]
            rw [det_submatrix_eq_zero_of_col_eq _ r c h01 (by rw [hc0, hc0])]
            exact Submodule.zero_mem _
          · exfalso
            have hfull : oppSchubertRank (transposition (n := 2) 0) p q = 2 := by
              rw [oppSchubertRank_def]
              have hfilt : (Finset.univ.filter fun b : Fin 2 ↦
                  b.1 < q ∧ (transposition (n := 2) 0 b).1 < p) = Finset.univ := by
                ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                exact ⟨lt_of_lt_of_le b.isLt (Nat.le_of_not_lt hq2),
                  lt_of_lt_of_le (transposition (n := 2) 0 b).isLt (Nat.le_of_not_lt hp2)⟩
              rw [hfilt, Finset.card_univ, Fintype.card_fin]
            omega
  · rw [Ideal.span_singleton_le_iff_mem]
    simpa using X_last_mem_kazhdanLusztigIdeal R hQ'_red hws_asc hnotle

/-- **Concrete witness in $\mathfrak{S}_3$**: for $n = 3$, $Q' = [0, 1]$ ($w' = s_0 s_1$),
$s = 0$ ($w = s_0 s_1 s_0 = w_0$), and $v = s_1 s_0$ ($v s_0 = s_1 < v$, $v \not\le w'$),
over any field $K$ the origin $(0, 0, 0)$ lies in $X^{w_0}_{(s_1 s_0)\circ}(K)$ while
$(0, 0, 1)$ does not. -/
theorem kazhdanLusztigPoints_three_witness (K : Type*) [Field K] :
    (fun _ : Fin ([0, 1, 0] : List (Fin 2)).length ↦ (0 : K)) ∈
      kazhdanLusztigPoints K 3 (transposition (n := 3) 1 * transposition (n := 3) 0) [0, 1, 0] ∧
    (Fin.snoc (fun _ : Fin 2 ↦ (0 : K)) (1 : K) ∘ Fin.cast (by simp) :
        Fin ([0, 1, 0] : List (Fin 2)).length → K) ∉
      kazhdanLusztigPoints K 3 (transposition (n := 3) 1 * transposition (n := 3) 0) [0, 1, 0] := by
  let Q' : List (Fin 2) := [0, 1]
  have hs0 : ∀ x : Fin 3, (transposition (n := 3) 0 x).1 =
      if x.1 = 0 then 1 else if x.1 = 1 then 0 else 2 := fun x ↦ by
    rw [val_transposition_apply]; fin_cases x <;> simp
  have hs1 : ∀ x : Fin 3, (transposition (n := 3) 1 x).1 =
      if x.1 = 1 then 2 else if x.1 = 2 then 1 else 0 := fun x ↦ by
    rw [val_transposition_apply]; fin_cases x <;> simp
  have hw'_eq : (permCoxeterSystem 3).wordProd Q' =
      transposition (n := 3) 0 * transposition (n := 3) 1 := by
    simp only [Q', CoxeterSystem.wordProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, permCoxeterSystem_simple]
  have hw'_val : ∀ x : Fin 3, ((permCoxeterSystem 3).wordProd Q' x).1 =
      if x.1 = 0 then 1 else if x.1 = 1 then 2 else 0 := fun x ↦ by
    rw [hw'_eq, Equiv.Perm.mul_apply, hs0, hs1]; fin_cases x <;> simp
  have hv_val : ∀ x : Fin 3, ((transposition (n := 3) 1 * transposition (n := 3) 0) x).1 =
      if x.1 = 0 then 2 else if x.1 = 1 then 0 else 1 := fun x ↦ by
    rw [Equiv.Perm.mul_apply, hs1, hs0]; fin_cases x <;> simp
  have hQ'_red : (permCoxeterSystem 3).IsReduced Q' := by
    rw [CoxeterSystem.IsReduced, permCoxeterSystem_length_eq_card_inversion]
    have hcard : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        p.1 < p.2 ∧ (permCoxeterSystem 3).wordProd Q' p.2 <
          (permCoxeterSystem 3).wordProd Q' p.1) = {(0, 2), (1, 2)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hw'_val,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      fin_cases a <;> fin_cases b <;> simp
    rw [hcard]; simp [Q']
  have hws_asc : ¬ (permCoxeterSystem 3).IsRightDescent ((permCoxeterSystem 3).wordProd Q') 0 := by
    rw [isRightDescent_permCoxeterSystem_iff, Fin.lt_def, hw'_val, hw'_val]
    simp
  have hv_desc : (permCoxeterSystem 3).IsRightDescent
      (transposition (n := 3) 1 * transposition (n := 3) 0) 0 := by
    rw [isRightDescent_permCoxeterSystem_iff, Fin.lt_def, hv_val, hv_val]
    simp
  have hnotle : ¬ (permCoxeterSystem 3).BruhatLE
      (transposition (n := 3) 1 * transposition (n := 3) 0)
      ((permCoxeterSystem 3).wordProd Q') := by
    rw [bruhatLE_iff_oppSchubertRank_le]
    intro h
    have h21 := h 2 1
    rw [oppSchubertRank_def, oppSchubertRank_def] at h21
    have h1 : (Finset.univ.filter fun b : Fin 3 ↦
        b.1 < 1 ∧ ((permCoxeterSystem 3).wordProd Q' b).1 < 2) = {0} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw'_val,
        Finset.mem_singleton]
      fin_cases b <;> simp
    have h2 : (Finset.univ.filter fun b : Fin 3 ↦
        b.1 < 1 ∧ ((transposition (n := 3) 1 * transposition (n := 3) 0) b).1 < 2) = ∅ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_val, Finset.notMem_empty]
      fin_cases b <;> simp
    rw [h1, h2] at h21
    simp at h21
  have hiff := fun z' z_last ↦
    mem_kazhdanLusztigPoints_append_singleton_iff (K := K) hQ'_red hws_asc hv_desc hnotle z' z_last
  constructor
  · have hzero_eq : (fun _ : Fin (Q' ++ [0]).length ↦ (0 : K)) =
        Fin.snoc (fun _ : Fin Q'.length ↦ (0 : K)) (0 : K) ∘ Fin.cast (by simp) := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k.1 < Q'.length
      · have hcast : Fin.cast (by simp) k = (⟨k.1, hk⟩ : Fin Q'.length).castSucc :=
          Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
      · have hkeq : k.1 = Q'.length := by have := k.isLt; simp at this; omega
        have hcast : Fin.cast (by simp) k = Fin.last Q'.length := Fin.ext hkeq
        rw [hcast, Fin.snoc_last]
    change (fun _ : Fin (Q' ++ [0]).length ↦ (0 : K)) ∈
      kazhdanLusztigPoints K 3 (transposition (n := 3) 1 * transposition (n := 3) 0) (Q' ++ [0])
    rw [hzero_eq, hiff]
    refine ⟨rfl, ?_⟩
    rw [mem_kazhdanLusztigPoints_iff_oppSchubertMinorIdeal_eq_bot, ← coe_topChartGL]
    rw [oppSchubertMinorIdeal_eq_bot_iff_exists_bruhatLE]
    obtain ⟨ε, _, hP⟩ := pinnedWordGL_eq_diagGL_mul_permutationGL K (n := 3) Q'
    have hle : (permCoxeterSystem 3).BruhatLE
        (transposition (n := 3) 1 * transposition (n := 3) 0 * transposition (n := 3) 0)
        ((permCoxeterSystem 3).wordProd Q') := by
      rw [mul_assoc, transposition_mul_self, mul_one, hw'_eq]
      have h1 : (permCoxeterSystem 3).BruhatLE 1 (transposition (n := 3) 0) :=
        (permCoxeterSystem 3).one_bruhatLE _
      have hnot0 : ¬ (permCoxeterSystem 3).IsRightDescent (transposition (n := 3) 0) 1 := by
        rw [isRightDescent_permCoxeterSystem_iff, Fin.lt_def, hs0, hs0]
        simp
      have h2 := h1.mul_simple_of_not_isRightDescent 1 hnot0
      rw [permCoxeterSystem_simple] at h2
      exact h2
    let b₁_gl : GL (Fin 3)ᵒᵈ K := OrderDual.toDual.reindexGL K (TauCeti.diagGL ε)
    have hb₁_mem : b₁_gl ∈ TauCeti.upperTriangularGroup (Fin 3)ᵒᵈ K := by
      rw [TauCeti.UpperTriangularGroup.mem_iff]
      intro i j hji
      have hij : OrderDual.ofDual i ≠ OrderDual.ofDual j := by
        intro h; exact hji.ne (OrderDual.ofDual.injective h).symm
      simp [b₁_gl, Equiv.coe_reindexGL, hij]
    refine ⟨(permCoxeterSystem 3).wordProd Q', hle, ⟨b₁_gl, hb₁_mem⟩, 1, ?_⟩
    rw [Subgroup.coe_one, mul_one]
    change topChartGL K 3 Q' 0 = _
    rw [show topChartGL K 3 Q' 0 = pinnedWordGL K 3 Q' from rfl, hP]
    congr 1; apply Units.ext; ext i j
    simp [coe_lowerTriangularToGL, b₁_gl, Equiv.coe_reindexGL, Matrix.diagonal_apply]
  · intro hmem
    have hmem' := (hiff (fun _ : Fin Q'.length ↦ (0 : K)) (1 : K)).mp hmem
    exact one_ne_zero hmem'.1

end Witnesses

end Matrix
