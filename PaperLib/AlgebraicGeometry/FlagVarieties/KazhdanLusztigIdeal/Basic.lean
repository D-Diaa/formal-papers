module

public import PaperLib.AlgebraicGeometry.FlagVarieties.KazhdanLusztigIdeal.Chart
public import Mathlib.Algebra.MvPolynomial.CommRing

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Opposite Schubert Determinantal Ideals and Field Bridge to Opposite Bruhat Cells

This module defines the opposite Schubert rank function `Matrix.oppSchubertRank`, the universal
opposite Schubert determinantal ideal `Matrix.oppSchubertMinorIdeal` over any commutative ring,
the Kazhdan–Lusztig ideal `Matrix.kazhdanLusztigIdeal` and variety `Matrix.kazhdanLusztigPoints`
on the Elek–Lu top Bott–Samelson chart, and proves the field-level bridge showing that
`oppSchubertMinorIdeal v g = ⊥` if and only if $g \in B^- P_u B$ for some $u \ge v$ in strong
Bruhat order.

## Main declarations

- `Matrix.oppSchubertRank`, `Matrix.oppSchubertRank_def`, `Matrix.bruhatLE_iff_oppSchubertRank_le`.
- `Matrix.oppSchubertMinorIdeal`, `Matrix.oppSchubertMinorIdeal_def`,
  `Matrix.det_submatrix_mem_oppSchubertMinorIdeal`,
  `Matrix.det_submatrix_mem_oppSchubertMinorIdeal_of_gt`, `Matrix.oppSchubertMinorIdeal_map`.
- `Matrix.genericTopChartMatrix`, `Matrix.genericTopChartMatrix_def`,
  `Matrix.genericTopChartMatrix_map_eval`, `Matrix.kazhdanLusztigIdeal`,
  `Matrix.kazhdanLusztigIdeal_def`, `Matrix.kazhdanLusztigPoints`,
  `Matrix.mem_kazhdanLusztigPoints_iff_oppSchubertMinorIdeal_eq_bot`.
- `Matrix.lowerTriangularToGL`, `Matrix.coe_lowerTriangularToGL`,
  `Matrix.oppSchubertMinorIdeal_eq_bot_iff_exists_bruhatLE`.
-/

@[expose] public section

namespace Matrix

open TauCeti TauCeti.BraidGroup

/-! ### Section 1: Opposite Schubert Rank Matrix and Determinantal Ideals -/

section OppSchubertIdeal

/-- The opposite Schubert rank function $r_v(p, q) = |\{b < q : v(b) < p\}|$ (the rank of the
top-left $p \times q$ submatrix of the permutation matrix $P_v$). -/
def oppSchubertRank {n : ℕ} (v : Equiv.Perm (Fin n)) (p q : ℕ) : ℕ :=
  (Finset.univ.filter fun b : Fin n ↦ b.1 < q ∧ (v b).1 < p).card

/-- Definitional unfolding of `Matrix.oppSchubertRank`. -/
theorem oppSchubertRank_def {n : ℕ} (v : Equiv.Perm (Fin n)) (p q : ℕ) :
    oppSchubertRank v p q =
      (Finset.univ.filter fun b : Fin n ↦ b.1 < q ∧ (v b).1 < p).card := rfl

@[simp]
theorem oppSchubertRank_zero_left {n : ℕ} (v : Equiv.Perm (Fin n)) (q : ℕ) :
    oppSchubertRank v 0 q = 0 := by
  simp [oppSchubertRank]

@[simp]
theorem oppSchubertRank_zero_right {n : ℕ} (v : Equiv.Perm (Fin n)) (p : ℕ) :
    oppSchubertRank v p 0 = 0 := by
  simp [oppSchubertRank]

/-- Strong Bruhat order characterization via the opposite Schubert rank function:
$u \le v$ if and only if $r_v(p, q) \le r_u(p, q)$ for all $p, q \in \mathbb{N}$. -/
theorem bruhatLE_iff_oppSchubertRank_le {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE u v ↔
      ∀ p q : ℕ, oppSchubertRank v p q ≤ oppSchubertRank u p q := by
  rw [Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_ge]
  constructor
  · intro h p q
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    by_cases hpn : p ≤ n
    · by_cases hqn : q ≤ n
      · let a : Fin n := ⟨q - 1, by omega⟩
        let b : Fin n := ⟨p - 1, by omega⟩
        have hfilt : ∀ w : Equiv.Perm (Fin n),
            (Finset.univ.filter fun i : Fin n ↦ i.1 < q ∧ (w i).1 < p) =
              Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ w i ≤ b := fun w ↦ by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, a, b]; omega
        rw [oppSchubertRank, oppSchubertRank, hfilt v, hfilt u]
        exact h a b
      · have hfilt : ∀ w : Equiv.Perm (Fin n),
            (Finset.univ.filter fun i : Fin n ↦ i.1 < q ∧ (w i).1 < p) =
              Finset.univ.filter fun i : Fin n ↦ (w i).1 < p := fun w ↦ by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := i.isLt; omega
        have hcard : ∀ w : Equiv.Perm (Fin n),
            (Finset.univ.filter fun i : Fin n ↦ (w i).1 < p).card = p := fun w ↦ by
          have : (Finset.univ.filter fun i : Fin n ↦ (w i).1 < p).card =
              (Finset.univ.filter fun j : Fin n ↦ j.1 < p).card :=
            Finset.card_bij (fun i _ ↦ w i)
              (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h ↦ w.injective h)
              (fun j hj ↦ ⟨w.symm j,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by simpa using (Finset.mem_filter.mp hj).2⟩,
                by simp⟩)
          rw [this, Fin.card_filter_val_lt, Nat.min_eq_right hpn]
        rw [oppSchubertRank, oppSchubertRank, hfilt v, hfilt u, hcard v, hcard u]
    · have hfilt : ∀ w : Equiv.Perm (Fin n),
          (Finset.univ.filter fun i : Fin n ↦ i.1 < q ∧ (w i).1 < p) =
            Finset.univ.filter fun i : Fin n ↦ i.1 < q := fun w ↦ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := (w i).isLt; omega
      rw [oppSchubertRank, oppSchubertRank, hfilt v, hfilt u]
  · intro h a b
    have hfilt : ∀ w : Equiv.Perm (Fin n),
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ w i ≤ b) =
          Finset.univ.filter fun i : Fin n ↦ i.1 < a.1 + 1 ∧ (w i).1 < b.1 + 1 := fun w ↦ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hfilt v, hfilt u]
    exact h (b.1 + 1) (a.1 + 1)

/-- The **opposite Schubert determinantal ideal** of a matrix $M \in \mathrm{M}_n(A)$ attached to
a permutation $v \in \mathfrak{S}_n$: the ideal generated by all $(r_v(p, q) + 1)$-minors of the
top-left $p \times q$ submatrix of $M$. -/
def oppSchubertMinorIdeal {A : Type*} [CommRing A] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) A) : Ideal A :=
  Ideal.span { d : A | ∃ (p q : ℕ) (r c : Fin (oppSchubertRank v p q + 1) → Fin n),
    (∀ a, (r a).1 < p) ∧ (∀ a, (c a).1 < q) ∧ d = (M.submatrix r c).det }

/-- Definitional unfolding of `Matrix.oppSchubertMinorIdeal`. -/
theorem oppSchubertMinorIdeal_def {A : Type*} [CommRing A] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) A) :
    oppSchubertMinorIdeal v M =
      Ideal.span { d : A | ∃ (p q : ℕ) (r c : Fin (oppSchubertRank v p q + 1) → Fin n),
        (∀ a, (r a).1 < p) ∧ (∀ a, (c a).1 < q) ∧ d = (M.submatrix r c).det } := rfl

/-- Any $(r_v(p, q) + 1)$-minor of the top-left $p \times q$ submatrix lies in
`oppSchubertMinorIdeal v M`. -/
theorem det_submatrix_mem_oppSchubertMinorIdeal {A : Type*} [CommRing A] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) A) (p q : ℕ)
    (r c : Fin (oppSchubertRank v p q + 1) → Fin n)
    (hr : ∀ a, (r a).1 < p) (hc : ∀ a, (c a).1 < q) :
    (M.submatrix r c).det ∈ oppSchubertMinorIdeal v M :=
  Ideal.subset_span ⟨p, q, r, c, hr, hc, rfl⟩

/-- Any $k$-minor of the top-left $p \times q$ submatrix with $k \ge r_v(p, q) + 1$ lies in
`oppSchubertMinorIdeal v M` (by Laplace expansion along columns). -/
theorem det_submatrix_mem_oppSchubertMinorIdeal_of_gt {A : Type*} [CommRing A] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) A) (p q k : ℕ)
    (hk : oppSchubertRank v p q < k) (r c : Fin k → Fin n)
    (hr : ∀ a, (r a).1 < p) (hc : ∀ a, (c a).1 < q) :
    (M.submatrix r c).det ∈ oppSchubertMinorIdeal v M := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hkeq : k = oppSchubertRank v p q
    · subst hkeq
      exact det_submatrix_mem_oppSchubertMinorIdeal v M p q r c hr hc
    · have hklt : oppSchubertRank v p q < k := by omega
      rw [Matrix.det_succ_column_zero]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      refine Ideal.mul_mem_left _ _ ?_
      have hsub : ((M.submatrix r c).submatrix i.succAbove Fin.succ) =
          M.submatrix (r ∘ i.succAbove) (c ∘ Fin.succ) := by
        ext a b; rfl
      rw [hsub]
      exact ih hklt (r ∘ i.succAbove) (c ∘ Fin.succ) (fun a ↦ hr _) (fun a ↦ hc _)

/-- Functoriality of `oppSchubertMinorIdeal` under any ring homomorphism $f : A \to B$. -/
theorem oppSchubertMinorIdeal_map {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}
    (f : A →+* B) (v : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) A) :
    Ideal.map f (oppSchubertMinorIdeal v M) = oppSchubertMinorIdeal v (M.map f) := by
  rw [oppSchubertMinorIdeal, oppSchubertMinorIdeal, Ideal.map_span]
  congr 1
  ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨p, q, r, c, hr, hc, rfl⟩, rfl⟩
    exact ⟨p, q, r, c, hr, hc, by simp [Matrix.submatrix_map, RingHom.map_det]⟩
  · rintro ⟨p, q, r, c, hr, hc, rfl⟩
    exact ⟨(M.submatrix r c).det, ⟨p, q, r, c, hr, hc, rfl⟩,
      by simp [Matrix.submatrix_map, RingHom.map_det]⟩

/-- The generic top Elek–Lu chart matrix with polynomial indeterminates $X_0, \dots, X_{\ell-1}$. -/
noncomputable def genericTopChartMatrix (R : Type*) [CommRing R] (n : ℕ)
    (Q : List (Fin (n - 1))) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin Q.length) R) :=
  topChartMatrix (MvPolynomial (Fin Q.length) R) n Q MvPolynomial.X

/-- Definitional unfolding of `Matrix.genericTopChartMatrix`. -/
theorem genericTopChartMatrix_def (R : Type*) [CommRing R] (n : ℕ) (Q : List (Fin (n - 1))) :
    genericTopChartMatrix R n Q =
      topChartMatrix (MvPolynomial (Fin Q.length) R) n Q MvPolynomial.X := rfl

/-- Evaluating `genericTopChartMatrix R n Q` at $z : \mathrm{Fin}\,|Q| \to R$ recovers
`topChartMatrix R n Q z`. -/
@[simp]
theorem genericTopChartMatrix_map_eval {R : Type*} [CommRing R] {n : ℕ} (Q : List (Fin (n - 1)))
    (z : Fin Q.length → R) :
    (genericTopChartMatrix R n Q).map (MvPolynomial.eval z) = topChartMatrix R n Q z := by
  rw [genericTopChartMatrix, topChartMatrix_map]
  congr 1; funext k; simp

/-- The **Kazhdan–Lusztig ideal** $I_Q(X^w_{v\circ}) \subseteq R[z_0, \dots, z_{|Q|-1}]$: the
opposite Schubert determinantal ideal of $v$ pulled back along the generic top Elek–Lu chart
$\phi^Q$. -/
noncomputable def kazhdanLusztigIdeal (R : Type*) [CommRing R] (n : ℕ)
    (v : Equiv.Perm (Fin n)) (Q : List (Fin (n - 1))) : Ideal (MvPolynomial (Fin Q.length) R) :=
  oppSchubertMinorIdeal v (genericTopChartMatrix R n Q)

/-- Definitional unfolding of `Matrix.kazhdanLusztigIdeal`. -/
theorem kazhdanLusztigIdeal_def (R : Type*) [CommRing R] (n : ℕ)
    (v : Equiv.Perm (Fin n)) (Q : List (Fin (n - 1))) :
    kazhdanLusztigIdeal R n v Q = oppSchubertMinorIdeal v (genericTopChartMatrix R n Q) := rfl

/-- The affine **Kazhdan–Lusztig variety** (set of $K$-points) $X^w_{v\circ}(K) \subseteq K^{|Q|}$
cut out by the Kazhdan–Lusztig ideal $I_Q(X^w_{v\circ})$. -/
def kazhdanLusztigPoints (K : Type*) [CommRing K] (n : ℕ)
    (v : Equiv.Perm (Fin n)) (Q : List (Fin (n - 1))) : Set (Fin Q.length → K) :=
  { z | ∀ f ∈ kazhdanLusztigIdeal K n v Q, MvPolynomial.eval z f = 0 }

/-- Membership characterization of `Matrix.kazhdanLusztigPoints`. -/
@[simp]
theorem mem_kazhdanLusztigPoints_iff {K : Type*} [CommRing K] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (Q : List (Fin (n - 1))) (z : Fin Q.length → K) :
    z ∈ kazhdanLusztigPoints K n v Q ↔
      ∀ f ∈ kazhdanLusztigIdeal K n v Q, MvPolynomial.eval z f = 0 := Iff.rfl

/-- Membership in `kazhdanLusztigPoints` is equivalent to vanishing of the specialized opposite
Schubert minor ideal. -/
theorem mem_kazhdanLusztigPoints_iff_oppSchubertMinorIdeal_eq_bot {K : Type*} [CommRing K]
    {n : ℕ} (v : Equiv.Perm (Fin n)) (Q : List (Fin (n - 1))) (z : Fin Q.length → K) :
    z ∈ kazhdanLusztigPoints K n v Q ↔
      oppSchubertMinorIdeal v (topChartMatrix K n Q z) = ⊥ := by
  have hmap := oppSchubertMinorIdeal_map (MvPolynomial.eval z) v (genericTopChartMatrix K n Q)
  rw [genericTopChartMatrix_map_eval] at hmap
  rw [← hmap, kazhdanLusztigPoints, Set.mem_ofPred_eq, kazhdanLusztigIdeal,
    Ideal.map_eq_bot_iff_le_ker]
  rfl

end OppSchubertIdeal

/-! ### Section 2: Field-Level Bridge to Opposite Bruhat Cells -/

section FieldBridge

/-- Selecting `k` linearly independent vectors from a finite family whose span has
dimension `≥ k`. -/
private theorem exists_fin_linearIndependent_of_le_finrank_span_range {K : Type*} [Field K]
    {ι : Type*} [Finite ι] {V : Type*} [AddCommGroup V] [Module K V]
    (v : ι → V) {k : ℕ} (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ f : Fin k → ι, LinearIndependent K (fun j ↦ v (f j)) := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_indep⟩ := exists_linearIndependent K (Set.range v)
  have hfin_t : t.Finite := (Set.finite_range v).subset ht_sub
  let tFin : Finset V := hfin_t.toFinset
  have htFin_indep : LinearIndependent K (fun x : tFin ↦ (x : V)) :=
    ht_indep.comp (fun x : tFin ↦ ⟨x.1, hfin_t.mem_toFinset.mp x.2⟩) fun a b h ↦
      Subtype.ext (congrArg (fun x : t ↦ (x : V)) h)
  have htFin_span : Submodule.span K (tFin : Set V) = Submodule.span K (Set.range v) := by
    rw [Set.Finite.coe_toFinset, ht_span]
  have hcard : k ≤ tFin.card := by
    have hfr : Module.finrank K (Submodule.span K (Set.range v)) = tFin.card := by
      have hrange : Set.range (fun x : tFin ↦ (x : V)) = (tFin : Set V) := Subtype.range_coe
      rw [← htFin_span, ← hrange, finrank_span_eq_card htFin_indep, Fintype.card_coe]
    omega
  obtain ⟨t', ht'_sub, ht'_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ t' := (Fintype.equivFinOfCardEq (by simp [ht'_card])).symm
  have hmem : ∀ j : Fin k, (e j : V) ∈ Set.range v := fun j ↦
    ht_sub (hfin_t.mem_toFinset.mp (ht'_sub (e j).2))
  choose f hf using hmem
  refine ⟨f, ?_⟩
  have hcomp := htFin_indep.comp
    (fun j : Fin k ↦ (⟨(e j : V), ht'_sub (e j).2⟩ : tFin))
    (fun a b h ↦ e.injective (Subtype.ext (congrArg (fun x : tFin ↦ (x : V)) h)))
  convert hcomp using 1
  funext j; exact hf j

/-- Over a field $K$, all $(r + 1)$-minors of a matrix $A : \mathrm{M}_{p \times q}(K)$ vanish
if and only if $\mathrm{rank}(A) \le r$. -/
private theorem rank_le_iff_forall_det_submatrix_eq_zero {K : Type*} [Field K]
    {p q : ℕ} (A : Matrix (Fin p) (Fin q) K) (r : ℕ) :
    A.rank ≤ r ↔
      ∀ (row : Fin (r + 1) → Fin p) (col : Fin (r + 1) → Fin q),
        (A.submatrix row col).det = 0 := by
  constructor
  · intro hrank row col
    by_contra hdet
    have hsub := Matrix.rank_of_det_ne_zero (A := A.submatrix row col) hdet
    have hle := Matrix.rank_submatrix_le A row col
    rw [Fintype.card_fin] at hsub
    omega
  · intro hzero
    by_contra hgt
    have hge : r + 1 ≤ A.rank := by omega
    rw [Matrix.rank_eq_finrank_span_cols] at hge
    obtain ⟨col, hcol_indep⟩ :=
      exists_fin_linearIndependent_of_le_finrank_span_range A.col hge
    let B : Matrix (Fin p) (Fin (r + 1)) K := A.submatrix id col
    have hB_rank : B.rank = r + 1 := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have hBcol : B.col = fun j ↦ A.col (col j) := by funext j i; rfl
      rw [hBcol, finrank_span_eq_card hcol_indep, Fintype.card_fin]
    have hBT_rank : r + 1 ≤ Module.finrank K (Submodule.span K (Set.range Bᵀ.col)) := by
      rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, hB_rank]
    obtain ⟨row, hrow_indep⟩ :=
      exists_fin_linearIndependent_of_le_finrank_span_range Bᵀ.col hBT_rank
    have hrow_eq : (A.submatrix row col).row = fun i ↦ Bᵀ.col (row i) := by
      funext i j; rfl
    have hrow_indep' : LinearIndependent K (A.submatrix row col).row := hrow_eq ▸ hrow_indep
    have hdet_ne : (A.submatrix row col).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.linearIndependent_row_iff_isUnit.mp hrow_indep')).ne_zero
    exact hdet_ne (hzero row col)

/-- Top-left $p \times q$ submatrix of a matrix $M \in \mathrm{M}_n(R)$ (clamped to $n$). -/
private def topLeftSubmatrix {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p q : ℕ) :
    Matrix (Fin (min p n)) (Fin (min q n)) R :=
  M.submatrix (fun i ↦ ⟨i.1, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)
    (fun j ↦ ⟨j.1, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩)

/-- Coerce an element of `upperTriangularGroup (Fin n)ᵒᵈ R` to `GL (Fin n) R`
(an invertible lower-triangular matrix). -/
def lowerTriangularToGL {R : Type*} [CommRing R] {n : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin n)ᵒᵈ R) : GL (Fin n) R :=
  OrderDual.ofDual.reindexGL R (b : GL (Fin n)ᵒᵈ R)

theorem coe_lowerTriangularToGL {R : Type*} [CommRing R] {n : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin n)ᵒᵈ R) (i j : Fin n) :
    (lowerTriangularToGL b : Matrix (Fin n) (Fin n) R) i j =
      ((b : GL (Fin n)ᵒᵈ R) : Matrix (Fin n)ᵒᵈ (Fin n)ᵒᵈ R) (OrderDual.toDual i)
        (OrderDual.toDual j) := by
  simp [lowerTriangularToGL, Equiv.coe_reindexGL]

private theorem isLowerTriangular_lowerTriangularToGL {R : Type*} [CommRing R] {n : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin n)ᵒᵈ R) :
    (lowerTriangularToGL b : Matrix (Fin n) (Fin n) R).IsLowerTriangular := by
  intro i j hij
  rw [coe_lowerTriangularToGL]
  have hlt : OrderDual.toDual j < OrderDual.toDual i := OrderDual.toDual_lt_toDual.mpr hij
  exact TauCeti.UpperTriangularGroup.isUpperTriangular b hlt

/-- For any invertible matrix $g \in \mathrm{GL}_n(K)$ over a field $K$, $g$ admits an opposite
Bruhat decomposition $g = b_1 P_u b_2$ with $b_1$ lower triangular and $b_2$ upper triangular. -/
private theorem exists_lower_mul_permutationGL_mul_upper {K : Type*} [Field K] {n : ℕ}
    (g : GL (Fin n) K) :
    ∃ (u : Equiv.Perm (Fin n)) (b₁ : TauCeti.upperTriangularGroup (Fin n)ᵒᵈ K)
      (b₂ : TauCeti.upperTriangularGroup (Fin n) K),
      g = lowerTriangularToGL b₁ * TauCeti.permutationGL (k := K) u * (b₂ : GL (Fin n) K) := by
  set w₀ : Equiv.Perm (Fin n) := Fin.revPerm
  obtain ⟨τ, hτ⟩ := TauCeti.exists_mem_doubleCoset_permutationGL
    (TauCeti.permutationGL (k := K) w₀ * g)
  obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp hτ
  let x' : GL (Fin n) K :=
    (TauCeti.permutationGL (k := K) w₀)⁻¹ * x * TauCeti.permutationGL (k := K) w₀
  let b₁_gl : GL (Fin n)ᵒᵈ K := OrderDual.toDual.reindexGL K x'
  have hb₁_mem : b₁_gl ∈ TauCeti.upperTriangularGroup (Fin n)ᵒᵈ K := by
    rw [TauCeti.UpperTriangularGroup.mem_iff]
    intro i j hji
    have hlt : OrderDual.ofDual i < OrderDual.ofDual j := OrderDual.toDual_lt_toDual.mp hji
    have hentry : (b₁_gl : Matrix (Fin n)ᵒᵈ (Fin n)ᵒᵈ K) i j =
        (x' : Matrix (Fin n) (Fin n) K) (OrderDual.ofDual i) (OrderDual.ofDual j) := by
      simp [b₁_gl, Equiv.coe_reindexGL]
    rw [hentry, show (x' : Matrix (Fin n) (Fin n) K) (OrderDual.ofDual i) (OrderDual.ofDual j) =
        (x : Matrix (Fin n) (Fin n) K) (w₀ (OrderDual.ofDual i)) (w₀ (OrderDual.ofDual j)) from
      TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply w₀ x _ _]
    have hrev : w₀ (OrderDual.ofDual j) < w₀ (OrderDual.ofDual i) := Fin.rev_lt_rev.mpr hlt
    exact (TauCeti.UpperTriangularGroup.mem_iff.mp hx) hrev
  let b₁ : TauCeti.upperTriangularGroup (Fin n)ᵒᵈ K := ⟨b₁_gl, hb₁_mem⟩
  have hb₁_eq : lowerTriangularToGL b₁ = x' := by
    apply Units.ext; ext i j
    simp [lowerTriangularToGL, b₁, b₁_gl, Equiv.coe_reindexGL]
  refine ⟨w₀⁻¹ * τ, b₁, ⟨y, hy⟩, ?_⟩
  rw [hb₁_eq, map_mul, map_inv]
  have hg : g = (TauCeti.permutationGL (k := K) w₀)⁻¹ *
      (x * TauCeti.permutationGL (k := K) τ * y) := by
    rw [← hxy]; group
  rw [hg]
  dsimp only [x']
  group

/-- For lower-triangular $b_1$, permutation matrix $P_u$, and upper-triangular $b_2$ over a field
$K$, the top-left $p \times q$ submatrix of $b_1 P_u b_2$ has rank equal to
`oppSchubertRank u p q`. -/
private theorem rank_topLeftSubmatrix_lower_mul_perm_mul_upper {K : Type*} [Field K] {n : ℕ}
    (u : Equiv.Perm (Fin n)) (b₁ : TauCeti.upperTriangularGroup (Fin n)ᵒᵈ K)
    (b₂ : TauCeti.upperTriangularGroup (Fin n) K) (p q : ℕ) :
    (topLeftSubmatrix ((lowerTriangularToGL b₁ * TauCeti.permutationGL (k := K) u *
      (b₂ : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p q).rank =
      oppSchubertRank u p q := by
  set p' := min p n
  set q' := min q n
  let ιp : Fin p' → Fin n := fun i ↦ ⟨i.1, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
  let ιq : Fin q' → Fin n := fun j ↦ ⟨j.1, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩
  have hιp_inj : Function.Injective ιp := fun a b h ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.1) h)
  have hιq_inj : Function.Injective ιq := fun a b h ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.1) h)
  let M₁ : Matrix (Fin n) (Fin n) K := (lowerTriangularToGL b₁ : Matrix (Fin n) (Fin n) K)
  let MP : Matrix (Fin n) (Fin n) K := (TauCeti.permutationGL (k := K) u : Matrix (Fin n) (Fin n) K)
  let M₂ : Matrix (Fin n) (Fin n) K := ((b₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hM₁ : M₁.IsLowerTriangular := isLowerTriangular_lowerTriangularToGL b₁
  have hM₂ : M₂.IsUpperTriangular := TauCeti.UpperTriangularGroup.isUpperTriangular b₂
  let B₁ : Matrix (Fin p') (Fin p') K := M₁.submatrix ιp ιp
  let P : Matrix (Fin p') (Fin q') K := MP.submatrix ιp ιq
  let B₂ : Matrix (Fin q') (Fin q') K := M₂.submatrix ιq ιq
  have hsub_mul : topLeftSubmatrix ((lowerTriangularToGL b₁ * TauCeti.permutationGL (k := K) u *
      (b₂ : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) p q = B₁ * P * B₂ := by
    ext i j
    change (M₁ * MP * M₂) (ιp i) (ιq j) = (B₁ * P * B₂) i j
    have hmul_right : ∀ x : Fin n, (M₁ * MP * M₂) x (ιq j) =
        ∑ k : Fin q', (M₁ * MP) x (ιq k) * M₂ (ιq k) (ιq j) := fun x ↦ by
      rw [Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 < q')]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k.1 < q'),
          (M₁ * MP) x k * M₂ k (ιq j) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot : ¬ k.1 < q' := (Finset.mem_filter.mp hk).2
        have hgt : ιq j < k := Fin.lt_def.mpr (by have := j.isLt; dsimp [ιq]; omega)
        rw [hM₂ hgt, mul_zero]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun k _ ↦ ιq k)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun _ _ _ _ h ↦ hιq_inj h)
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hmul_left : ∀ y : Fin n, (M₁ * MP) (ιp i) y =
        ∑ l : Fin p', M₁ (ιp i) (ιp l) * MP (ιp l) y := fun y ↦ by
      rw [Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l.1 < p')]
      have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬ l.1 < p'),
          M₁ (ιp i) l * MP l y = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hnot : ¬ l.1 < p' := (Finset.mem_filter.mp hl).2
        have hlt : ιp i < l := Fin.lt_def.mpr (by have := i.isLt; dsimp [ιp]; omega)
        rw [hM₁ hlt, zero_mul]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun l _ ↦ ιp l)
        (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun _ _ _ _ h ↦ hιp_inj h)
        (fun l hl ↦ ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hmul_right (ιp i)]
    simp_rw [hmul_left]
    simp only [B₁, P, B₂, Matrix.mul_apply, Matrix.submatrix_apply]
  have hB₁_det : B₁.det ≠ 0 := by
    have hlow : B₁.IsLowerTriangular := fun i j hij ↦ hM₁ (Fin.lt_def.mpr hij)
    rw [Matrix.det_of_isLowerTriangular B₁ hlow]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hdet1 : M₁.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero (lowerTriangularToGL b₁)
    rw [Matrix.det_of_isLowerTriangular M₁ hM₁] at hdet1
    exact (Finset.prod_ne_zero_iff.mp hdet1) (ιp i) (Finset.mem_univ _)
  have hB₂_det : B₂.det ≠ 0 := by
    have hup : B₂.IsUpperTriangular := fun i j hij ↦ hM₂ (Fin.lt_def.mpr hij)
    rw [Matrix.det_of_isUpperTriangular hup]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have hdet2 : M₂.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero (b₂ : GL (Fin n) K)
    rw [Matrix.det_of_isUpperTriangular hM₂] at hdet2
    exact (Finset.prod_ne_zero_iff.mp hdet2) (ιq j) (Finset.mem_univ _)
  rw [hsub_mul, Matrix.rank_mul_eq_left_of_det_ne_zero B₂ (B₁ * P) hB₂_det,
    Matrix.rank_mul_eq_right_of_det_ne_zero B₁ P hB₁_det]
  have hP_entry : ∀ (i : Fin p') (j : Fin q'), P i j = if ιp i = u (ιq j) then 1 else 0 := by
    intro i j
    change (TauCeti.permutationGL (k := K) u : Matrix (Fin n) (Fin n) K) (ιp i) (ιq j) = _
    rw [TauCeti.permutationGL_coe]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.symm_apply_eq]
  let S : Finset (Fin q') := Finset.univ.filter fun j : Fin q' ↦ (u (ιq j)).1 < p'
  have hS_card : S.card = oppSchubertRank u p q := by
    rw [oppSchubertRank]
    refine Finset.card_bij (fun j _ ↦ ιq j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ hιq_inj h) (fun b hb ↦ ?_)
    · have hju := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact lt_of_lt_of_le j.isLt (min_le_left _ _)
      · exact lt_of_lt_of_le hju (min_le_left _ _)
    · obtain ⟨hbq, hbp⟩ := (Finset.mem_filter.mp hb).2
      have hbq' : b.1 < q' := lt_min hbq b.isLt
      have hbp' : (u b).1 < p' := lt_min hbp (u b).isLt
      exact ⟨⟨b.1, hbq'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp'⟩, rfl⟩
  rw [← hS_card, Matrix.rank_eq_finrank_span_cols]
  have hcol_zero : ∀ j : Fin q', j ∉ S → P.col j = 0 := fun j hj ↦ by
    funext i
    rw [Matrix.col_apply, hP_entry, Pi.zero_apply]
    split_ifs with h
    · exfalso
      have hi : (u (ιq j)).1 < p' := h ▸ i.isLt
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · rfl
  have hspan_eq :
      Submodule.span K (Set.range P.col) = Submodule.span K (Set.range fun j : S ↦ P.col j.1) := by
    refine le_antisymm ?_ (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩))
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ S
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · rw [hcol_zero j hj]; exact Submodule.zero_mem _
  have hindep : LinearIndependent K (fun j : S ↦ P.col j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hi_lt : (u (ιq j.1)).1 < p' := (Finset.mem_filter.mp j.2).2
    let i₀ : Fin p' := ⟨(u (ιq j.1)).1, hi_lt⟩
    have hval := congrFun hc i₀
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      Pi.zero_apply] at hval
    rw [Finset.sum_eq_single j] at hval
    · rw [hP_entry] at hval
      have heq : ιp i₀ = u (ιq j.1) := Fin.ext rfl
      simpa [heq] using hval
    · intro k _ hkj
      rw [hP_entry]
      split_ifs with h
      · exfalso
        have h1 : u (ιq j.1) = u (ιq k.1) := h
        exact hkj (Subtype.ext (hιq_inj (u.injective h1.symm)))
      · simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hspan_eq, finrank_span_eq_card hindep, Fintype.card_coe]

/-- **Field-level bridge to opposite Bruhat cells**: over any field $K$ and any
$g \in \mathrm{GL}_n(K)$, the opposite Schubert determinantal ideal `oppSchubertMinorIdeal v g`
vanishes if and only if $g$ lies in an opposite Bruhat cell $B^- P_u B$ with $v \le u$ in strong
Bruhat order. -/
theorem oppSchubertMinorIdeal_eq_bot_iff_exists_bruhatLE {K : Type*} [Field K] {n : ℕ}
    (v : Equiv.Perm (Fin n)) (g : GL (Fin n) K) :
    oppSchubertMinorIdeal v (g : Matrix (Fin n) (Fin n) K) = ⊥ ↔
      ∃ u : Equiv.Perm (Fin n), (permCoxeterSystem n).BruhatLE v u ∧
        ∃ (b₁ : TauCeti.upperTriangularGroup (Fin n)ᵒᵈ K)
          (b₂ : TauCeti.upperTriangularGroup (Fin n) K),
          g = lowerTriangularToGL b₁ * TauCeti.permutationGL (k := K) u * (b₂ : GL (Fin n) K) := by
  have hbot_iff : oppSchubertMinorIdeal v (g : Matrix (Fin n) (Fin n) K) = ⊥ ↔
      ∀ p q : ℕ, (topLeftSubmatrix (g : Matrix (Fin n) (Fin n) K) p q).rank ≤
        oppSchubertRank v p q := by
    rw [oppSchubertMinorIdeal, Ideal.span_eq_bot]
    constructor
    · intro h p q
      rw [rank_le_iff_forall_det_submatrix_eq_zero]
      intro row col
      refine h _ ⟨p, q,
        fun a ↦ ⟨(row a).1, lt_of_lt_of_le (row a).isLt (min_le_right _ _)⟩,
        fun a ↦ ⟨(col a).1, lt_of_lt_of_le (col a).isLt (min_le_right _ _)⟩,
        fun a ↦ lt_of_lt_of_le (row a).isLt (min_le_left _ _),
        fun a ↦ lt_of_lt_of_le (col a).isLt (min_le_left _ _), rfl⟩
    · intro h d hd
      obtain ⟨p, q, r, c, hr, hc, rfl⟩ := hd
      have hrank := (rank_le_iff_forall_det_submatrix_eq_zero _ _).mp (h p q)
      exact hrank (fun a ↦ ⟨(r a).1, lt_min (hr a) (r a).isLt⟩)
        (fun a ↦ ⟨(c a).1, lt_min (hc a) (c a).isLt⟩)
  rw [hbot_iff]
  constructor
  · intro hrank
    obtain ⟨u, b₁, b₂, rfl⟩ := exists_lower_mul_permutationGL_mul_upper g
    refine ⟨u, ?_, b₁, b₂, rfl⟩
    rw [bruhatLE_iff_oppSchubertRank_le]
    intro p q
    rw [← rank_topLeftSubmatrix_lower_mul_perm_mul_upper u b₁ b₂ p q]
    exact hrank p q
  · rintro ⟨u, hvu, b₁, b₂, rfl⟩ p q
    rw [rank_topLeftSubmatrix_lower_mul_perm_mul_upper u b₁ b₂ p q]
    exact (bruhatLE_iff_oppSchubertRank_le v u).mp hvu p q

end FieldBridge

end Matrix
