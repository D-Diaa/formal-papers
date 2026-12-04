module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import PaperLib.LinearAlgebra.Matrix.TotallyNonneg.Basic

/-!
# Three-Term Grassmann–Plücker Identity and Whitney's Reduction Theorem

This module proves the three-term Grassmann–Plücker determinant identity for `(k + 1) × k` matrices
over an arbitrary commutative ring (`PaperLib.Matrix.plucker_three_term_succ_row`) and deduces
Whitney's reduction theorem (`PaperLib.Matrix.IsTotallyNonneg.whitney_mul`, Whitney 1952;
Fallat–Johnson Theorem 2.2.1; Goodearl–Lenagan Proposition 2.6) over any strictly linearly ordered
field `K`:

Given a totally nonnegative `n × n` matrix `A : Matrix (Fin n) (Fin n) K` and indices `s, t : Fin n`
with `s.1 + 1 < n` such that:
1. `A i j = 0` whenever `s ≤ i` and `j < t`,
2. `A s t ≠ 0`, and
3. `A i t = 0` whenever `s.1 + 1 < i.1`,

subtracting `(A ⟨s.1 + 1, _⟩ t / A s t)` times row `s` from row `⟨s.1 + 1, _⟩` preserves total
nonnegativity:
`(transvection ⟨s.1 + 1, _⟩ s (-(A ⟨s.1 + 1, _⟩ t / A s t)) * A).IsTotallyNonneg`.

## Main results

* `PaperLib.Matrix.plucker_three_term_succ_row`: three-term Grassmann–Plücker identity for
  `(m + 3) × (m + 2)` matrices over any commutative ring.
* `PaperLib.Matrix.IsTotallyNonneg.whitney_mul`,
  `PaperLib.Matrix.IsTotallyNonneg.whitney_updateRow`: Whitney's elementary row-elimination theorem
  preserving total nonnegativity over any linearly ordered field.
* `PaperLib.Matrix.exists_not_isTotallyNonneg_whitney_without_below_zero`: `3 × 3` sharpness
  witness over `ℚ` showing that the vanishing condition `A i t = 0` for `i > s + 1` cannot be
  omitted.

## References

* A. M. Whitney, *A reduction theorem for totally positive matrices*, J. Analyse Math. 2 (1952),
  88–92.
* S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press, 2011.
* A. Pinkus, *Totally Positive Matrices*, Cambridge University Press, 2010.
* K. R. Goodearl and T. H. Lenagan, *Quantum determinantal ideals*, Duke Math. J. 103 (2000),
  165–190.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section PluckerThreeTerm

private lemma strictMono_insertNth_of_lt_gt {m n : ℕ} {g : Fin m → Fin n} (hg : StrictMono g)
    (p : Fin (m + 1)) (u : Fin n)
    (hbelow : ∀ j : Fin m, p.succAbove j < p → g j < u)
    (habove : ∀ j : Fin m, p < p.succAbove j → u < g j) :
    StrictMono (p.insertNth u g : Fin (m + 1) → Fin n) := by
  intro x y hxy
  by_cases hxp : x = p
  · subst hxp
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxy.ne'
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact habove j hxy
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxp
    by_cases hyp : y = p
    · subst hyp
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      exact hbelow i hxy
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hyp
      simp only [Fin.insertNth_apply_succAbove]
      exact hg ((Fin.strictMono_succAbove p).lt_iff_lt.mp hxy)

private lemma exists_insertNth_strictMono {m n : ℕ} {g : Fin m → Fin n} (hg : StrictMono g)
    {u : Fin n} (hu : ∀ j, g j ≠ u) :
    ∃ p : Fin (m + 1),
      (p : ℕ) = ((Finset.univ : Finset (Fin m)).filter (fun j ↦ g j < u)).card ∧
      StrictMono (p.insertNth u g : Fin (m + 1) → Fin n) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun j ↦ g j < u)
  have hS_le : S.card ≤ m := by
    simpa using Finset.card_le_univ S
  let p : Fin (m + 1) := ⟨S.card, Nat.lt_succ_of_le hS_le⟩
  have hmem_S_iff : ∀ j : Fin m, j ∈ S ↔ (j : ℕ) < S.card := by
    intro j
    have hdown : ∀ i j : Fin m, i ≤ j → j ∈ S → i ∈ S := by
      intro i j hij hjS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS ⊢
      exact (hg.monotone hij).trans_lt hjS
    constructor
    · intro hjS
      have hsub : Finset.univ.filter (· ≤ j) ⊆ S := fun i hi ↦
        hdown i j (Finset.mem_filter.mp hi).2 hjS
      have hcard_le := Finset.card_le_card hsub
      have hcard_le_j : (Finset.univ.filter (· ≤ j)).card = (j : ℕ) + 1 := by
        have heq : Finset.univ.filter (· ≤ j) = Finset.Iic j := by ext x; simp
        rw [heq, Fin.card_Iic]
      omega
    · intro hj_lt
      by_contra hj_not
      have hsub : S ⊆ Finset.univ.filter (· < j) := by
        intro i hiS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hj_not (hdown j i (not_lt.mp hge) hiS)
      have hcard_le := Finset.card_le_card hsub
      have hcard_lt_j : (Finset.univ.filter (· < j)).card = (j : ℕ) := by
        have heq : Finset.univ.filter (· < j) = Finset.Iio j := by ext x; simp
        rw [heq, Fin.card_Iio]
      omega
  refine ⟨p, rfl, strictMono_insertNth_of_lt_gt hg p u ?_ ?_⟩
  · intro j hlt
    have hj_lt : (j : ℕ) < S.card := by
      have hpj : (p.succAbove j : ℕ) < S.card := hlt
      by_cases h : j.castSucc < p
      · rwa [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc] at hpj
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.val_succ] at hpj
        omega
    exact (Finset.mem_filter.mp ((hmem_S_iff j).mpr hj_lt)).2
  · intro j hgt
    have hj_ge : S.card ≤ (j : ℕ) := by
      have hpj : S.card < (p.succAbove j : ℕ) := hgt
      by_cases h : j.castSucc < p
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc] at hpj
        omega
      · exact not_lt.mp h
    have hnot : ¬ g j < u := fun hlt ↦ not_lt_of_ge hj_ge ((hmem_S_iff j).mp
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    exact lt_of_le_of_ne (not_lt.mp hnot) (hu j).symm

private lemma det_cons_eq_sign_mul_det_insert {m n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin (m + 1)) R) {S : Finset (Fin n)} (hS : S.card = m)
    {x : Fin n} (hx : x ∉ S)
    (hSx : (insert x S).card = m + 1) :
    (M.submatrix (Fin.cons x (S.orderEmbOfFin hS)) id).det =
      (-1 : R) ^ ((S.filter (· < x)).card) *
        (M.submatrix ((insert x S).orderEmbOfFin hSx) id).det := by
  let g : Fin m → Fin n := S.orderEmbOfFin hS
  have hg : StrictMono g := (S.orderEmbOfFin hS).strictMono
  have hx_ne : ∀ j, g j ≠ x := fun j h ↦ hx (h ▸ Finset.orderEmbOfFin_mem S hS j)
  obtain ⟨p, hp_val, hp_mono⟩ := exists_insertNth_strictMono hg hx_ne
  have hrange : Set.range (p.insertNth x g : Fin (m + 1) → Fin n) =
      ((insert x S : Finset (Fin n)) : Set (Fin n)) := by
    ext y
    rw [Finset.coe_insert]
    simp only [Set.mem_range, Set.mem_insert_iff, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hip : i = p
      · subst hip; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hip
        simp only [Fin.insertNth_apply_succAbove]
        exact Or.inr (Finset.orderEmbOfFin_mem S hS j)
    · rintro (rfl | hyS)
      · exact ⟨p, Fin.insertNth_apply_same _ _ _⟩
      · have hy_r : y ∈ Set.range g := by
          rw [Finset.range_orderEmbOfFin]
          exact hyS
        obtain ⟨j, rfl⟩ := hy_r
        exact ⟨p.succAbove j, Fin.insertNth_apply_succAbove _ _ _ _⟩
  have hins_eq : (p.insertNth x g : Fin (m + 1) → Fin n) = (insert x S).orderEmbOfFin hSx :=
    hp_mono.eq_of_range_eq ((insert x S).orderEmbOfFin hSx).strictMono
      (hrange.trans (Finset.range_orderEmbOfFin (insert x S) hSx).symm)
  have hcard_eq :
      (Finset.univ.filter (fun j : Fin m ↦ g j < x)).card = (S.filter (· < x)).card := by
    refine Finset.card_bij (fun j _ ↦ g j) ?_ (fun _ _ _ _ h ↦ hg.injective h) ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S hS j, (Finset.mem_filter.mp hj).2⟩
    · intro y hy
      obtain ⟨hyS, hyx⟩ := Finset.mem_filter.mp hy
      have hy_r : y ∈ Set.range g := by
        rw [Finset.range_orderEmbOfFin]
        exact hyS
      obtain ⟨j, rfl⟩ := hy_r
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩, rfl⟩
  have hperm : M.submatrix ((insert x S).orderEmbOfFin hSx) id =
      (M.submatrix (Fin.cons x g) id).submatrix p.cycleRange id := by
    rw [← hins_eq, ← Fin.cons_comp_cycleRange]
    rfl
  have hdet_perm : (M.submatrix ((insert x S).orderEmbOfFin hSx) id).det =
      (-1 : R) ^ (S.filter (· < x)).card * (M.submatrix (Fin.cons x g) id).det := by
    rw [hperm, det_permute, Fin.sign_cycleRange, hp_val, hcard_eq]
    push_cast
    rfl
  rw [hdet_perm, ← mul_assoc]
  have hsq : (-1 : R) ^ (S.filter (· < x)).card * (-1 : R) ^ (S.filter (· < x)).card = 1 := by
    rw [← mul_pow]; norm_num
  rw [hsq, one_mul]

/-- **Three-term Grassmann–Plücker determinant identity** for an `(m + 3) × (m + 2)` matrix `M`
over a commutative ring `R`. Given row indices `a < b < c` in `Fin (m + 3)` and a column index
`c₀ : Fin (m + 2)`, let `S_P = Fin (m + 3) \ {a, b, c}`, and for `x ∈ {a, b, c}` let `insert x S_P`
be ordered increasingly. Then
`det(M[a.succAbove, id]) * det(M[insert a S_P, c₀.succAbove])
  - det(M[b.succAbove, id]) * det(M[insert b S_P, c₀.succAbove])
  + det(M[c.succAbove, id]) * det(M[insert c S_P, c₀.succAbove]) = 0`. -/
theorem plucker_three_term_succ_row {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 3)) (Fin (m + 2)) R)
    {a b c : Fin (m + 3)} (hab : a < b) (hbc : b < c) (c₀ : Fin (m + 2))
    (hSP : (((Finset.univ : Finset (Fin (m + 3))).erase a).erase b |>.erase c).card = m)
    (hSa : (insert a (((Finset.univ : Finset (Fin (m + 3))).erase a).erase b |>.erase c)).card =
      m + 1)
    (hSb : (insert b (((Finset.univ : Finset (Fin (m + 3))).erase a).erase b |>.erase c)).card =
      m + 1)
    (hSc : (insert c (((Finset.univ : Finset (Fin (m + 3))).erase a).erase b |>.erase c)).card =
      m + 1) :
    let S_P := (((Finset.univ : Finset (Fin (m + 3))).erase a).erase b).erase c
    (M.submatrix a.succAbove id).det *
        (M.submatrix ((insert a S_P).orderEmbOfFin hSa) c₀.succAbove).det -
      (M.submatrix b.succAbove id).det *
        (M.submatrix ((insert b S_P).orderEmbOfFin hSb) c₀.succAbove).det +
      (M.submatrix c.succAbove id).det *
        (M.submatrix ((insert c S_P).orderEmbOfFin hSc) c₀.succAbove).det =
      0 := by
  intro S_P
  let g : Fin m → Fin (m + 3) := S_P.orderEmbOfFin hSP
  let N : Matrix (Fin (m + 3)) (Fin (m + 1)) R := M.submatrix id c₀.succAbove
  let v : Fin (m + 3) → R := fun x ↦ (N.submatrix (Fin.cons x g) id).det
  let W : Matrix (Fin (m + 3)) (Fin (m + 3)) R :=
    Matrix.of fun i j ↦ Fin.cases (v i) (fun k ↦ M i k) j
  have hv_lin : ∀ x : Fin (m + 3),
      v x = ∑ u : Fin (m + 1),
        ((-1 : R) ^ (u : ℕ) * (N.submatrix g u.succAbove).det) * M x (c₀.succAbove u) := by
    intro x
    change (N.submatrix (Fin.cons x g) id).det = _
    rw [det_succ_row_zero]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsub : (N.submatrix (Fin.cons x g) id).submatrix Fin.succ u.succAbove =
        N.submatrix g u.succAbove := by
      ext i j; simp
    rw [hsub]
    simp only [submatrix_apply, Fin.cons_zero, id_eq, N]
    ring
  -- Column 0 of `W` is a linear combination of columns `Fin.succ ∘ c₀.succAbove`, so `W.det = 0`
  have hW_det : W.det = 0 := by
    classical
    let coeff : Fin (m + 3) → R := Fin.cases 1 fun k ↦
      if hk : k ∈ Set.range c₀.succAbove then
        -(let u := Classical.choose hk; (-1 : R) ^ (u : ℕ) * (N.submatrix g u.succAbove).det)
      else 0
    have hsum0 : ∀ i : Fin (m + 3), ∑ j : Fin (m + 3), coeff j • W i j = 0 := by
      intro i
      rw [Fin.sum_univ_succ]
      have h0 : coeff 0 • W i 0 = v i := by simp [coeff, W]
      have hrest : (∑ k : Fin (m + 2), coeff k.succ • W i k.succ) = -v i := by
        have hsplit : (∑ k : Fin (m + 2), coeff k.succ • W i k.succ) =
            ∑ u : Fin (m + 1), coeff (c₀.succAbove u).succ • W i (c₀.succAbove u).succ := by
          have hc₀ : coeff c₀.succ = 0 := by simp [coeff]
          have hsum_fn :=
            Fin.sum_univ_succAbove (fun k : Fin (m + 2) ↦ coeff k.succ • W i k.succ) c₀
          rw [hsum_fn, hc₀, zero_smul, zero_add]
        rw [hsplit, hv_lin i, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hmem : c₀.succAbove u ∈ Set.range c₀.succAbove := ⟨u, rfl⟩
        have hchoose : Classical.choose hmem = u :=
          (Fin.strictMono_succAbove c₀).injective (Classical.choose_spec hmem)
        simp only [coeff, Fin.cases_succ, hmem, ↓reduceDIte, hchoose, W,
          Matrix.of_apply, smul_eq_mul, neg_mul]
      rw [h0, hrest, add_neg_cancel]
    have hupd := det_updateCol_sum W 0 coeff
    have hcoeff0 : coeff 0 = 1 := by simp [coeff]
    have hcol0 : W.updateCol 0 (fun i ↦ ∑ j, coeff j • W i j) = W.updateCol 0 0 := by
      rw [show (fun i ↦ ∑ j, coeff j • W i j) = 0 from funext hsum0]
    rw [hcol0, hcoeff0, one_smul] at hupd
    rw [← hupd]
    exact det_eq_zero_of_column_eq_zero 0 (fun i ↦ by simp)
  -- Expand `W.det` along column 0 using `det_succ_column_zero`
  rw [det_succ_column_zero] at hW_det
  have hsub_W :
      ∀ i : Fin (m + 3), W.submatrix i.succAbove Fin.succ = M.submatrix i.succAbove id := by
    intro i; ext x y; simp [W]
  have hv_zero : ∀ i ∈ S_P, v i = 0 := by
    intro i hi
    have hi_r : i ∈ Set.range g := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j, hj⟩ := hi_r
    exact det_zero_of_row_eq (Fin.succ_ne_zero j).symm (by ext y; simp [N, hj])
  have habc_ne : a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨hab.ne, hbc.ne, (hab.trans hbc).ne⟩
  have hsum_abc : (∑ i : Fin (m + 3), (-1 : R) ^ (i : ℕ) * W i 0 *
        (W.submatrix i.succAbove Fin.succ).det) =
      (-1 : R) ^ (a : ℕ) * v a * (M.submatrix a.succAbove id).det +
      (-1 : R) ^ (b : ℕ) * v b * (M.submatrix b.succAbove id).det +
      (-1 : R) ^ (c : ℕ) * v c * (M.submatrix c.succAbove id).det := by
    simp_rw [hsub_W]
    have huniv : (Finset.univ : Finset (Fin (m + 3))) = insert a (insert b (insert c S_P)) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, S_P, Finset.mem_erase, true_iff]
      tauto
    have ha_not : a ∉ insert b (insert c S_P) := by
      simp [S_P, habc_ne.1, habc_ne.2.2]
    have hb_not : b ∉ insert c S_P := by
      simp [S_P, habc_ne.2.1]
    have hc_not : c ∉ S_P := by simp [S_P]
    rw [huniv, Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not]
    have hSP_sum : ∑ x ∈ S_P, (-1 : R) ^ (x : ℕ) * W x 0 * (M.submatrix x.succAbove id).det = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hWx : W x 0 = v x := by simp [W]
        rw [hWx, hv_zero x hx, mul_zero, zero_mul]
    rw [hSP_sum, add_zero]
    have hWa : W a 0 = v a := by simp [W]
    have hWb : W b 0 = v b := by simp [W]
    have hWc : W c 0 = v c := by simp [W]
    rw [hWa, hWb, hWc]
    ring
  rw [hsum_abc] at hW_det
  -- Relate `v a`, `v b`, `v c` to the ordered `insert` minors
  have ha_card : (S_P.filter (· < a)).card = (a : ℕ) := by
    have heq : S_P.filter (· < a) = Finset.Iio a := by
      ext x
      simp only [S_P, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_Iio]
      refine ⟨fun h ↦ h.2, fun hxa ↦ ⟨⟨(hxa.trans (hab.trans hbc)).ne, (hxa.trans hab).ne,
        hxa.ne⟩, hxa⟩⟩
    rw [heq, Fin.card_Iio]
  have hb_card : (S_P.filter (· < b)).card + 1 = (b : ℕ) := by
    have hins : insert a (S_P.filter (· < b)) = Finset.Iio b := by
      ext x
      simp only [Finset.mem_insert, S_P, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, Finset.mem_Iio]
      constructor
      · rintro (rfl | ⟨_, hxb⟩)
        · exact hab
        · exact hxb
      · intro hxb
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨⟨(hxb.trans hbc).ne, hxb.ne, hxa⟩, hxb⟩
    have ha_not_f : a ∉ S_P.filter (· < b) := by simp [S_P]
    have hc_eq := congrArg Finset.card hins
    rwa [Finset.card_insert_of_notMem ha_not_f, Fin.card_Iio] at hc_eq
  have hc_card : (S_P.filter (· < c)).card + 2 = (c : ℕ) := by
    have hins : insert a (insert b (S_P.filter (· < c))) = Finset.Iio c := by
      ext x
      simp only [Finset.mem_insert, S_P, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, Finset.mem_Iio]
      constructor
      · rintro (rfl | rfl | ⟨_, hxc⟩)
        · exact hab.trans hbc
        · exact hbc
        · exact hxc
      · intro hxc
        by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          · exact Or.inr (Or.inr ⟨⟨hxc.ne, hxb, hxa⟩, hxc⟩)
    have ha_not_f : a ∉ insert b (S_P.filter (· < c)) := by simp [S_P, habc_ne.1]
    have hb_not_f : b ∉ S_P.filter (· < c) := by simp [S_P]
    have hc_eq := congrArg Finset.card hins
    rw [Finset.card_insert_of_notMem ha_not_f, Finset.card_insert_of_notMem hb_not_f,
      Fin.card_Iio] at hc_eq
    omega
  have hva := det_cons_eq_sign_mul_det_insert N hSP (by simp [S_P] : a ∉ S_P) hSa
  have hvb := det_cons_eq_sign_mul_det_insert N hSP (by simp [S_P] : b ∉ S_P) hSb
  have hvc := det_cons_eq_sign_mul_det_insert N hSP (by simp [S_P] : c ∉ S_P) hSc
  change v a = _ at hva
  change v b = _ at hvb
  change v c = _ at hvc
  have hsa_sign : (-1 : R) ^ (a : ℕ) * (-1 : R) ^ (S_P.filter (· < a)).card = 1 := by
    rw [ha_card, ← mul_pow]; norm_num
  have hsb_sign : (-1 : R) ^ (b : ℕ) * (-1 : R) ^ (S_P.filter (· < b)).card = -1 := by
    rw [← hb_card, pow_add, pow_one, mul_right_comm, ← mul_pow]; norm_num
  have hsc_sign : (-1 : R) ^ (c : ℕ) * (-1 : R) ^ (S_P.filter (· < c)).card = 1 := by
    have hc_eq : (c : ℕ) = (S_P.filter (· < c)).card + 2 := hc_card.symm
    rw [hc_eq, pow_add, mul_right_comm, ← mul_pow]; norm_num
  have hNa : (N.submatrix ((insert a S_P).orderEmbOfFin hSa) id).det =
      (M.submatrix ((insert a S_P).orderEmbOfFin hSa) c₀.succAbove).det := rfl
  have hNb : (N.submatrix ((insert b S_P).orderEmbOfFin hSb) id).det =
      (M.submatrix ((insert b S_P).orderEmbOfFin hSb) c₀.succAbove).det := rfl
  have hNc : (N.submatrix ((insert c S_P).orderEmbOfFin hSc) id).det =
      (M.submatrix ((insert c S_P).orderEmbOfFin hSc) c₀.succAbove).det := rfl
  rw [hva, hvb, hvc, hNa, hNb, hNc] at hW_det
  calc
    (M.submatrix a.succAbove id).det *
          (M.submatrix ((insert a S_P).orderEmbOfFin hSa) c₀.succAbove).det -
        (M.submatrix b.succAbove id).det *
          (M.submatrix ((insert b S_P).orderEmbOfFin hSb) c₀.succAbove).det +
        (M.submatrix c.succAbove id).det *
          (M.submatrix ((insert c S_P).orderEmbOfFin hSc) c₀.succAbove).det
      = ((-1 : R) ^ (a : ℕ) * (-1 : R) ^ (S_P.filter (· < a)).card) *
          ((M.submatrix a.succAbove id).det *
            (M.submatrix ((insert a S_P).orderEmbOfFin hSa) c₀.succAbove).det) +
        ((-1 : R) ^ (b : ℕ) * (-1 : R) ^ (S_P.filter (· < b)).card) *
          ((M.submatrix b.succAbove id).det *
            (M.submatrix ((insert b S_P).orderEmbOfFin hSb) c₀.succAbove).det) +
        ((-1 : R) ^ (c : ℕ) * (-1 : R) ^ (S_P.filter (· < c)).card) *
          ((M.submatrix c.succAbove id).det *
            (M.submatrix ((insert c S_P).orderEmbOfFin hSc) c₀.succAbove).det) := by
          rw [hsa_sign, hsb_sign, hsc_sign]; ring
    _ = (-1 : R) ^ (a : ℕ) *
          ((-1 : R) ^ (S_P.filter (· < a)).card *
            (M.submatrix ((insert a S_P).orderEmbOfFin hSa) c₀.succAbove).det) *
          (M.submatrix a.succAbove id).det +
        (-1 : R) ^ (b : ℕ) *
          ((-1 : R) ^ (S_P.filter (· < b)).card *
            (M.submatrix ((insert b S_P).orderEmbOfFin hSb) c₀.succAbove).det) *
          (M.submatrix b.succAbove id).det +
        (-1 : R) ^ (c : ℕ) *
          ((-1 : R) ^ (S_P.filter (· < c)).card *
            (M.submatrix ((insert c S_P).orderEmbOfFin hSc) c₀.succAbove).det) *
          (M.submatrix c.succAbove id).det := by ring
    _ = 0 := hW_det

end PluckerThreeTerm


section WhitneyReduction

private lemma strictMono_cons {m n : ℕ} {u : Fin n} {g : Fin (m + 1) → Fin n}
    (hu : u < g 0) (hg : StrictMono g) :
    StrictMono (Fin.cons u g : Fin (m + 2) → Fin n) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j' =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact hu.trans_le (hg.monotone (Fin.zero_le j'))
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact absurd hij (not_lt_of_ge (Fin.zero_le _))
    | succ j' =>
      simp only [Fin.cons_succ]
      exact hg (Fin.succ_lt_succ_iff.mp hij)

private lemma strictMono_update_pred {k n : ℕ} {rows : Fin k → Fin n} (hrows : StrictMono rows)
    {s s1 : Fin n} (hs1 : (s1 : ℕ) = (s : ℕ) + 1) {p : Fin k} (hp : rows p = s1)
    (hs_not : ∀ i, rows i ≠ s) :
    StrictMono (Function.update rows p s) := by
  intro i j hij
  by_cases hip : i = p
  · subst hip
    have hjp : j ≠ i := hij.ne'
    simp only [Function.update_self, Function.update_of_ne hjp]
    have hgt : s1 < rows j := hp ▸ hrows hij
    change (s : ℕ) < (rows j : ℕ)
    have : (s1 : ℕ) < (rows j : ℕ) := hgt
    omega
  · by_cases hjp : j = p
    · subst hjp
      simp only [Function.update_of_ne hip, Function.update_self]
      have hlt : rows i < s1 := hp ▸ hrows hij
      have hne_val : (rows i : ℕ) ≠ (s : ℕ) := Fin.val_ne_of_ne (hs_not i)
      have hlt_val : (rows i : ℕ) < (s1 : ℕ) := hlt
      change (rows i : ℕ) < (s : ℕ)
      omega
    · simp only [Function.update_of_ne hip, Function.update_of_ne hjp]
      exact hrows hij

/-- **Whitney's reduction theorem** (Whitney 1952; Fallat–Johnson, Theorem 2.2.1;
Goodearl–Lenagan, Proposition 2.6): over any strictly linearly ordered field `K`, if
`A : Matrix (Fin n) (Fin n) K` is totally nonnegative and `s, s₁, t : Fin n` satisfy
`(s₁ : ℕ) = (s : ℕ) + 1`, `A i j = 0` for all `s ≤ i` and `j < t`, `A s t ≠ 0`, and `A i t = 0`
for all `s₁ < i`, then subtracting `(A s₁ t / A s t)` times row `s` from row `s₁` preserves total
nonnegativity: `(transvection s₁ s (-(A s₁ t / A s t)) * A).IsTotallyNonneg`. -/
theorem IsTotallyNonneg.whitney_mul {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K} (hA : A.IsTotallyNonneg)
    {s s₁ t : Fin n} (hs₁ : (s₁ : ℕ) = (s : ℕ) + 1)
    (hzero_left : ∀ i j : Fin n, s ≤ i → j < t → A i j = 0)
    (hst : A s t ≠ 0)
    (hzero_below : ∀ i : Fin n, s₁ < i → A i t = 0) :
    (transvection s₁ s (-(A s₁ t / A s t)) * A).IsTotallyNonneg := by
  let c : K := A s₁ t / A s t
  let B : Matrix (Fin n) (Fin n) K := transvection s₁ s (-c) * A
  change B.IsTotallyNonneg
  have hss₁ : s < s₁ := by
    change (s : ℕ) < (s₁ : ℕ)
    omega
  have hast_pos : 0 < A s t := lt_of_le_of_ne (hA.nonneg s t) hst.symm
  have hB_other : ∀ {i : Fin n} (hi : i ≠ s₁) (j : Fin n), B i j = A i j := fun hi j ↦
    transvection_mul_apply_of_ne s₁ s _ j hi (-c) A
  have hB_s₁ : ∀ j : Fin n, B s₁ j = A s₁ j - c * A s j := fun j ↦ by
    simpa only [sub_eq_add_neg, neg_mul] using transvection_mul_apply_same s₁ s j (-c) A
  have hB_s₁_t : B s₁ t = 0 := by
    rw [hB_s₁, div_mul_cancel₀ _ hst, sub_self]
  suffices hind : ∀ k : ℕ, ∀ (rows cols : Fin k → Fin n),
      StrictMono rows → StrictMono cols → 0 ≤ (B.submatrix rows cols).det by
    intro k rows cols hrows hcols
    exact hind k rows cols hrows hcols
  intro k
  induction k with
  | zero =>
    intro rows cols _ _
    simp
  | succ m ih =>
    intro rows cols hrows hcols
    by_cases hs₁_mem : ∃ p : Fin (m + 1), rows p = s₁
    · obtain ⟨p, hp⟩ := hs₁_mem
      by_cases hs_mem : ∃ q : Fin (m + 1), rows q = s
      · obtain ⟨q, hq⟩ := hs_mem
        have hqp : q ≠ p := fun h ↦ hss₁.ne (hq ▸ hp ▸ congrArg rows h)
        have hupd : B.submatrix rows cols =
            (A.submatrix rows cols).updateRow p
              ((A.submatrix rows cols) p + (-c) • (A.submatrix rows cols) q) := by
          ext i j
          by_cases hip : i = p
          · subst hip
            simp only [submatrix_apply, hp, hB_s₁, updateRow_self, Pi.add_apply, Pi.smul_apply,
              hq, smul_eq_mul, neg_mul, sub_eq_add_neg]
          · have hne : rows i ≠ s₁ := fun h ↦ hip (hrows.injective (h.trans hp.symm))
            simp only [submatrix_apply, updateRow_ne hip, hB_other hne]
        rw [hupd, det_updateRow_add_smul_self _ hqp.symm]
        exact hA hrows hcols
      · push Not at hs_mem
        let rows' : Fin (m + 1) → Fin n := Function.update rows p s
        have hrows' : StrictMono rows' := strictMono_update_pred hrows hs₁ hp hs_mem
        have hdet_lin : (B.submatrix rows cols).det =
            (A.submatrix rows cols).det - c * (A.submatrix rows' cols).det := by
          have hB_eq : B.submatrix rows cols =
              (A.submatrix rows cols).updateRow p
                ((A.submatrix rows cols) p + (-c) • (A.submatrix rows' cols) p) := by
            ext i j
            by_cases hip : i = p
            · subst hip
              simp only [submatrix_apply, hp, hB_s₁, updateRow_self, Pi.add_apply, Pi.smul_apply,
                rows', Function.update_self, smul_eq_mul, neg_mul, sub_eq_add_neg]
            · have hne : rows i ≠ s₁ := fun h ↦ hip (hrows.injective (h.trans hp.symm))
              simp only [submatrix_apply, updateRow_ne hip, hB_other hne]
          have hA'_eq : (A.submatrix rows cols).updateRow p ((A.submatrix rows' cols) p) =
              A.submatrix rows' cols := by
            ext i j
            by_cases hip : i = p
            · subst hip; simp [rows']
            · simp [rows', hip]
          rw [hB_eq, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, hA'_eq]
          ring
        cases m with
        | zero =>
          have hp0 : p = 0 := Fin.ext (by omega)
          subst hp0
          rw [det_fin_one]
          simp only [submatrix_apply, hp]
          rcases lt_trichotomy (cols 0) t with hlt | heq | hgt
          · rw [hB_s₁, hzero_left s₁ (cols 0) hss₁.le hlt, hzero_left s (cols 0) le_rfl hlt]
            simp
          · rw [heq, hB_s₁_t]
          · have hr2 : StrictMono ![s, s₁] := fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> simp_all
            have hc2 : StrictMono ![t, cols 0] := fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> simp_all
            have hm2 := hA hr2 hc2
            rw [det_fin_two] at hm2
            simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hm2
            rw [hB_s₁]
            have hmul : A s t * (A s₁ (cols 0) - c * A s (cols 0)) =
                A s t * A s₁ (cols 0) - A s (cols 0) * A s₁ t := by
              have hc_mul : A s t * (c * A s (cols 0)) = A s₁ t * A s (cols 0) := by
                dsimp [c]
                rw [← mul_assoc, mul_div_cancel₀ _ hst]
              linarith [hc_mul]
            exact nonneg_of_mul_nonneg_right (hmul ▸ hm2) hast_pos
        | succ m' =>
          by_cases hp0 : p = 0
          · subst hp0
            by_cases hcol0 : cols 0 ≤ t
            · have hcol_zero : ∀ i : Fin (m' + 2), B (rows i) (cols 0) = 0 := by
                intro i
                rcases eq_or_lt_of_le (hrows.monotone (Fin.zero_le i)) with h_eq | h_gt
                · rw [← h_eq, hp]
                  rcases eq_or_lt_of_le hcol0 with hct | hct
                  · rw [hct, hB_s₁_t]
                  · rw [hB_s₁, hzero_left s₁ _ hss₁.le hct, hzero_left s _ le_rfl hct]
                    simp
                · have hs₁_lt : s₁ < rows i := hp ▸ h_gt
                  rw [hB_other hs₁_lt.ne']
                  rcases eq_or_lt_of_le hcol0 with hct | hct
                  · rw [hct, hzero_below (rows i) hs₁_lt]
                  · exact hzero_left (rows i) (cols 0) (hss₁.trans hs₁_lt).le hct
              rw [det_eq_zero_of_column_eq_zero 0 (fun i ↦ hcol_zero i)]
            · have ht_lt : t < cols 0 := lt_of_not_ge hcol0
              let rExt : Fin (m' + 3) → Fin n := Fin.cons s rows
              let cExt : Fin (m' + 3) → Fin n := Fin.cons t cols
              have hrExt : StrictMono rExt := strictMono_cons (hp ▸ hss₁) hrows
              have hcExt : StrictMono cExt := strictMono_cons ht_lt hcols
              have hdet_ext : 0 ≤ (A.submatrix rExt cExt).det := hA hrExt hcExt
              rw [det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ] at hdet_ext
              have hsub0 : (A.submatrix rExt cExt).submatrix (0 : Fin (m' + 3)).succAbove
                  Fin.succ = A.submatrix rows cols := by
                ext i j; simp [rExt, cExt]
              have hsub1 : (A.submatrix rExt cExt).submatrix
                  (Fin.succ (0 : Fin (m' + 2))).succAbove Fin.succ = A.submatrix rows' cols := by
                ext i j
                cases i using Fin.cases with
                | zero => simp [rExt, cExt, rows']
                | succ i' => simp [rExt, cExt, rows']
              have hrest_zero : ∀ u : Fin (m' + 1),
                  (-1 : K) ^ ((u.succ.succ : Fin (m' + 3)) : ℕ) *
                    (A.submatrix rExt cExt) u.succ.succ 0 *
                    ((A.submatrix rExt cExt).submatrix u.succ.succ.succAbove Fin.succ).det = 0 := by
                intro u
                have hgt : s₁ < rows u.succ := by
                  rw [← hp]; exact hrows (Fin.succ_pos u)
                have hval0 : (A.submatrix rExt cExt) u.succ.succ 0 = 0 := by
                  simpa [rExt, cExt] using hzero_below (rows u.succ) hgt
                rw [hval0, mul_zero, zero_mul]
              rw [Finset.sum_eq_zero (fun u _ ↦ hrest_zero u), add_zero, hsub0, hsub1] at hdet_ext
              have h00 : (A.submatrix rExt cExt) 0 0 = A s t := rfl
              have h10 : (A.submatrix rExt cExt) (Fin.succ 0) 0 = A s₁ t := by
                simp [rExt, cExt, ← hp]
              rw [h00, h10] at hdet_ext
              simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one,
                neg_one_mul] at hdet_ext
              have hcomb : A s t * (B.submatrix rows cols).det =
                  A s t * (A.submatrix rows cols).det +
                    -A s₁ t * (A.submatrix rows' cols).det := by
                rw [hdet_lin]
                have hc_mul : A s t * (c * (A.submatrix rows' cols).det) =
                    A s₁ t * (A.submatrix rows' cols).det := by
                  dsimp [c]
                  rw [← mul_assoc, mul_div_cancel₀ _ hst]
                linarith [hc_mul]
              exact nonneg_of_mul_nonneg_right (hcomb.symm ▸ hdet_ext) hast_pos
          · have h0_lt_p : (0 : Fin (m' + 2)) < p := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hp0)
            by_cases hall_zero : ∀ c₀ : Fin (m' + 2),
                (A.submatrix (rows' ∘ (0 : Fin (m' + 2)).succAbove) (cols ∘ c₀.succAbove)).det = 0
            · have hdet_rows'_zero : (A.submatrix rows' cols).det = 0 := by
                rw [det_succ_row_zero]
                refine Finset.sum_eq_zero fun c₀ _ ↦ ?_
                have hsub : (A.submatrix rows' cols).submatrix Fin.succ c₀.succAbove =
                    A.submatrix (rows' ∘ (0 : Fin (m' + 2)).succAbove) (cols ∘ c₀.succAbove) := rfl
                rw [hsub, hall_zero c₀, mul_zero]
              rw [hdet_lin, hdet_rows'_zero, mul_zero, sub_zero]
              exact hA hrows hcols
            · push Not at hall_zero
              obtain ⟨c₀, hc₀_ne⟩ := hall_zero
              have hΔ_mono : StrictMono (rows' ∘ (0 : Fin (m' + 2)).succAbove) :=
                hrows'.comp (Fin.strictMono_succAbove 0)
              have hΔ_pos : 0 < (A.submatrix (rows' ∘ (0 : Fin (m' + 2)).succAbove)
                  (cols ∘ c₀.succAbove)).det :=
                lt_of_le_of_ne (hA hΔ_mono (hcols.comp (Fin.strictMono_succAbove c₀))) hc₀_ne.symm
              let p_ins : Fin (m' + 3) := p.castSucc
              let rBig : Fin (m' + 3) → Fin n := p_ins.insertNth s rows
              have hrBig : StrictMono rBig := by
                refine strictMono_insertNth_of_lt_gt hrows p_ins s ?_ ?_
                · intro j hj
                  have hjp : j < p := by
                    by_cases h : j.castSucc < p_ins
                    · exact h
                    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)] at hj
                      have hjv : (j : ℕ) + 1 < (p : ℕ) := hj
                      omega
                  have hlt_s₁ : rows j < s₁ := hp ▸ hrows hjp
                  have hne_v : (rows j : ℕ) ≠ (s : ℕ) := Fin.val_ne_of_ne (hs_mem j)
                  have hlt_v : (rows j : ℕ) < (s₁ : ℕ) := hlt_s₁
                  change (rows j : ℕ) < (s : ℕ)
                  omega
                · intro j hj
                  have hjp : p ≤ j := by
                    by_cases h : j.castSucc < p_ins
                    · rw [Fin.succAbove_of_castSucc_lt _ _ h] at hj
                      exact absurd (h.trans hj) (lt_irrefl _)
                    · exact not_lt.mp h
                  exact hss₁.trans_le (hp ▸ hrows.monotone hjp)
              let aIdx : Fin (m' + 3) := 0
              let bIdx : Fin (m' + 3) := p.castSucc
              let cIdx : Fin (m' + 3) := p.succ
              have hab : aIdx < bIdx := h0_lt_p
              have hbc : bIdx < cIdx := Fin.castSucc_lt_succ
              let M : Matrix (Fin (m' + 3)) (Fin (m' + 2)) K := B.submatrix rBig cols
              set S_P := (((Finset.univ : Finset (Fin (m' + 3))).erase aIdx).erase bIdx).erase cIdx
              have hSP_card : S_P.card = m' := by
                have hac : aIdx ≠ cIdx := (hab.trans hbc).ne
                simp [S_P, Finset.card_erase_of_mem, hab.ne', hbc.ne', hac.symm]
              have hSa_card : (insert aIdx S_P).card = m' + 1 := by
                have hac : aIdx ≠ cIdx := (hab.trans hbc).ne
                rw [Finset.card_insert_of_notMem (by simp [S_P, hab.ne, hac]), hSP_card]
              have hSb_card : (insert bIdx S_P).card = m' + 1 := by
                rw [Finset.card_insert_of_notMem (by simp [S_P, hbc.ne]), hSP_card]
              have hSc_card : (insert cIdx S_P).card = m' + 1 := by
                rw [Finset.card_insert_of_notMem (by simp [S_P]), hSP_card]
              have hpl := plucker_three_term_succ_row M hab hbc c₀ hSP_card hSa_card hSb_card
                hSc_card
              dsimp only at hpl
              have hM_b : M.submatrix bIdx.succAbove id = B.submatrix rows cols := by
                ext i j
                simp [M, rBig, bIdx, p_ins]
              have hrBig_c : rBig ∘ cIdx.succAbove = rows' := by
                ext i
                simp only [Function.comp_apply]
                rcases lt_trichotomy i p with hi_lt | rfl | hi_gt
                · have h1 : cIdx.succAbove i = i.castSucc :=
                    Fin.succAbove_of_castSucc_lt cIdx i
                      (by change (i : ℕ) < (p : ℕ) + 1; have : (i : ℕ) < (p : ℕ) := hi_lt; omega)
                  have h2 : p_ins.succAbove i = i.castSucc :=
                    Fin.succAbove_of_castSucc_lt p_ins i hi_lt
                  rw [h1, ← h2]
                  simp [rows', hi_lt.ne, rBig]
                · have h1 : cIdx.succAbove i = i.castSucc :=
                    Fin.succAbove_of_castSucc_lt cIdx i Fin.castSucc_lt_succ
                  rw [h1]
                  simp [rows', rBig, p_ins]
                · have h1 : cIdx.succAbove i = i.succ :=
                    Fin.succAbove_of_le_castSucc cIdx i
                      (by change (p : ℕ) + 1 ≤ (i : ℕ); have : (p : ℕ) < (i : ℕ) := hi_gt; omega)
                  have h2 : p_ins.succAbove i = i.succ :=
                    Fin.succAbove_of_le_castSucc p_ins i hi_gt.le
                  rw [h1, ← h2]
                  simp [rows', hi_gt.ne', rBig]
              have hM_c : (M.submatrix cIdx.succAbove id).det = (A.submatrix rows' cols).det := by
                have hsub : M.submatrix cIdx.succAbove id = A.submatrix rows' cols := by
                  ext i j
                  change B ((rBig ∘ cIdx.succAbove) i) (cols j) = A (rows' i) (cols j)
                  rw [hrBig_c, hB_other]
                  intro heq
                  by_cases hip : i = p
                  · subst hip
                    simp only [rows', Function.update_self] at heq
                    exact hss₁.ne heq
                  · simp only [rows', Function.update_of_ne hip] at heq
                    exact hip (hrows.injective (heq.trans hp.symm))
                rw [hsub]
              have hM_a_nonneg : 0 ≤ (M.submatrix aIdx.succAbove id).det := by
                let q_s : Fin (m' + 2) := ⟨(p : ℕ) - 1, by omega⟩
                have hq_s_succ : q_s.succ = p.castSucc := by
                  ext; simp [q_s]
                  have hp_pos : 0 < (p : ℕ) := h0_lt_p
                  omega
                have hq_s_val : rBig (aIdx.succAbove q_s) = s := by
                  have haq : aIdx.succAbove q_s = p_ins := by
                    simp [aIdx, hq_s_succ, p_ins]
                  rw [haq]
                  exact Fin.insertNth_apply_same (α := fun _ ↦ Fin n) p_ins s rows
                have hp_val : rBig (aIdx.succAbove p) = s₁ := by
                  have hap : aIdx.succAbove p = p_ins.succAbove p := by
                    simp only [aIdx, Fin.zero_succAbove]
                    exact (Fin.succAbove_of_le_castSucc p_ins p le_rfl).symm
                  rw [hap]
                  exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n) p_ins s rows p).trans hp
                have hqp_ne : q_s ≠ p := by
                  intro heq
                  have h_eq := congrArg (fun x ↦ rBig (aIdx.succAbove x)) heq
                  rw [hq_s_val, hp_val] at h_eq
                  exact hss₁.ne h_eq
                have hupd : M.submatrix aIdx.succAbove id =
                    (A.submatrix (rBig ∘ aIdx.succAbove) cols).updateRow p
                      ((A.submatrix (rBig ∘ aIdx.succAbove) cols) p +
                        (-c) • (A.submatrix (rBig ∘ aIdx.succAbove) cols) q_s) := by
                  ext i j
                  by_cases hip : i = p
                  · subst hip
                    change B (rBig (aIdx.succAbove i)) (cols j) = _
                    simp only [updateRow_self, Pi.add_apply, Pi.smul_apply, submatrix_apply,
                      Function.comp_apply, smul_eq_mul]
                    rw [hp_val, hq_s_val, hB_s₁]
                    ring
                  · have hne_s₁ : rBig (aIdx.succAbove i) ≠ s₁ := fun h ↦
                      hip ((hrBig.comp (Fin.strictMono_succAbove aIdx)).injective
                        (h.trans hp_val.symm))
                    change B (rBig (aIdx.succAbove i)) (cols j) = _
                    simp only [updateRow_ne hip, submatrix_apply, Function.comp_apply,
                      hB_other hne_s₁]
                rw [hupd, det_updateRow_add_smul_self _ hqp_ne.symm]
                exact hA (hrBig.comp (Fin.strictMono_succAbove aIdx)) hcols
              have hSb_eq_Δ : rBig ∘ ((insert bIdx S_P).orderEmbOfFin hSb_card) =
                  rows' ∘ (0 : Fin (m' + 2)).succAbove := by
                have hset : insert bIdx S_P = (Finset.univ.erase aIdx).erase cIdx := by
                  ext x
                  simp only [Finset.mem_insert, S_P, Finset.mem_erase, Finset.mem_univ, and_true]
                  constructor
                  · rintro (rfl | ⟨hxc, _, hxa⟩)
                    · exact ⟨hbc.ne, hab.ne'⟩
                    · exact ⟨hxc, hxa⟩
                  · rintro ⟨hxc, hxa⟩
                    by_cases hxb : x = bIdx
                    · exact Or.inl hxb
                    · exact Or.inr ⟨hxc, hxb, hxa⟩
                apply (hrBig.comp
                  ((insert bIdx S_P).orderEmbOfFin hSb_card).strictMono).eq_of_range_eq hΔ_mono
                ext y
                simp only [Set.mem_range, Function.comp_apply]
                constructor
                · rintro ⟨u, rfl⟩
                  have hu_mem : (insert bIdx S_P).orderEmbOfFin hSb_card u ∈
                      (Finset.univ.erase aIdx).erase cIdx :=
                    hset ▸ Finset.orderEmbOfFin_mem _ hSb_card u
                  obtain ⟨hne_c, hne_a⟩ := Finset.mem_erase.mp hu_mem
                  have hne_a' : (insert bIdx S_P).orderEmbOfFin hSb_card u ≠ aIdx :=
                    (Finset.mem_erase.mp hne_a).1
                  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne_c
                  have hj0 : j ≠ 0 := by
                    intro hj0
                    subst hj0
                    have hc0_eq : cIdx.succAbove 0 = 0 :=
                      Fin.succAbove_of_castSucc_lt cIdx 0 (Fin.succ_pos p)
                    exact hne_a' (hj.symm.trans hc0_eq)
                  obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hj0
                  refine ⟨v, ?_⟩
                  rw [← hj]
                  exact (congrFun hrBig_c (Fin.succAbove 0 v)).symm
                · rintro ⟨v, rfl⟩
                  rw [← congrFun hrBig_c (Fin.succAbove 0 v)]
                  have h_in : cIdx.succAbove (Fin.succAbove 0 v) ∈ insert bIdx S_P := by
                    rw [hset]
                    refine Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _,
                      Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
                    intro heq
                    have hc0_eq : cIdx.succAbove 0 = 0 :=
                      Fin.succAbove_of_castSucc_lt cIdx 0 (Fin.succ_pos p)
                    have hinj := (Fin.strictMono_succAbove cIdx).injective (heq.trans hc0_eq.symm)
                    exact Fin.succAbove_ne 0 v hinj
                  have h_rng : cIdx.succAbove (Fin.succAbove 0 v) ∈
                      Set.range ((insert bIdx S_P).orderEmbOfFin hSb_card) := by
                    rw [Finset.range_orderEmbOfFin]
                    exact h_in
                  obtain ⟨u, hu⟩ := h_rng
                  exact ⟨u, congrArg rBig hu⟩
              have hM_Δ :
                  (M.submatrix ((insert bIdx S_P).orderEmbOfFin hSb_card) c₀.succAbove).det =
                    (A.submatrix (rows' ∘ (0 : Fin (m' + 2)).succAbove)
                      (cols ∘ c₀.succAbove)).det := by
                have hsub : M.submatrix ((insert bIdx S_P).orderEmbOfFin hSb_card) c₀.succAbove =
                    A.submatrix (rows' ∘ (0 : Fin (m' + 2)).succAbove) (cols ∘ c₀.succAbove) := by
                  ext i j
                  change B ((rBig ∘ ((insert bIdx S_P).orderEmbOfFin hSb_card)) i)
                      ((cols ∘ c₀.succAbove) j) =
                    A ((rows' ∘ (0 : Fin (m' + 2)).succAbove) i) ((cols ∘ c₀.succAbove) j)
                  rw [hSb_eq_Δ, hB_other]
                  intro heq
                  simp only [Function.comp_apply, Fin.zero_succAbove] at heq
                  by_cases hip : i.succ = p
                  · rw [hip] at heq
                    simp only [rows', Function.update_self] at heq
                    exact hss₁.ne heq
                  · simp only [rows', Function.update_of_ne hip] at heq
                    exact hip (hrows.injective (heq.trans hp.symm))
                rw [hsub]
              have hSa_nonneg : 0 ≤ (M.submatrix ((insert aIdx S_P).orderEmbOfFin hSa_card)
                  c₀.succAbove).det :=
                ih _ _ (hrBig.comp ((insert aIdx S_P).orderEmbOfFin hSa_card).strictMono)
                  (hcols.comp (Fin.strictMono_succAbove c₀))
              have hSc_nonneg : 0 ≤ (M.submatrix ((insert cIdx S_P).orderEmbOfFin hSc_card)
                  c₀.succAbove).det :=
                ih _ _ (hrBig.comp ((insert cIdx S_P).orderEmbOfFin hSc_card).strictMono)
                  (hcols.comp (Fin.strictMono_succAbove c₀))
              have hMc_nonneg : 0 ≤ (M.submatrix cIdx.succAbove id).det := by
                rw [hM_c]
                exact hA hrows' hcols
              have hprod_eq : (B.submatrix rows cols).det *
                    (A.submatrix (rows' ∘ (0 : Fin (m' + 2)).succAbove) (cols ∘ c₀.succAbove)).det =
                  (M.submatrix aIdx.succAbove id).det *
                    (M.submatrix ((insert aIdx S_P).orderEmbOfFin hSa_card) c₀.succAbove).det +
                  (M.submatrix cIdx.succAbove id).det *
                    (M.submatrix ((insert cIdx S_P).orderEmbOfFin hSc_card) c₀.succAbove).det := by
                rw [← hM_b, ← hM_Δ]
                linarith [hpl]
              have hrhs_nonneg : 0 ≤
                  (M.submatrix aIdx.succAbove id).det *
                    (M.submatrix ((insert aIdx S_P).orderEmbOfFin hSa_card) c₀.succAbove).det +
                  (M.submatrix cIdx.succAbove id).det *
                    (M.submatrix ((insert cIdx S_P).orderEmbOfFin hSc_card) c₀.succAbove).det :=
                add_nonneg (mul_nonneg hM_a_nonneg hSa_nonneg) (mul_nonneg hMc_nonneg hSc_nonneg)
              exact nonneg_of_mul_nonneg_left (hprod_eq.symm ▸ hrhs_nonneg) hΔ_pos
    · push Not at hs₁_mem
      have hsub : B.submatrix rows cols = A.submatrix rows cols := by
        ext i j
        exact hB_other (hs₁_mem i) (cols j)
      rw [hsub]
      exact hA hrows hcols

/-- Update-row formulation of Whitney's reduction theorem. -/
theorem IsTotallyNonneg.whitney_updateRow {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K} (hA : A.IsTotallyNonneg)
    {s s₁ t : Fin n} (hs₁ : (s₁ : ℕ) = (s : ℕ) + 1)
    (hzero_left : ∀ i j : Fin n, s ≤ i → j < t → A i j = 0)
    (hst : A s t ≠ 0)
    (hzero_below : ∀ i : Fin n, s₁ < i → A i t = 0) :
    (A.updateRow s₁ (A s₁ - (A s₁ t / A s t) • A s)).IsTotallyNonneg := by
  have heq : A.updateRow s₁ (A s₁ - (A s₁ t / A s t) • A s) =
      transvection s₁ s (-(A s₁ t / A s t)) * A := by
    ext i j
    by_cases hi : i = s₁
    · subst hi
      simp [sub_eq_add_neg, neg_mul]
    · simp [hi]
  rw [heq]
  exact IsTotallyNonneg.whitney_mul hA hs₁ hzero_left hst hzero_below

/-- **Sharpness of the last-nonzero hypothesis in Whitney's reduction theorem**:
`A = !![1, 1, 0; 1, 2, 0; 1, 2, 1]` over `ℚ` is totally nonnegative with `A 0 0 = 1 ≠ 0`,
but `A 2 0 = 1 ≠ 0` violates `hzero_below` for `(s, s₁, t) = (0, 1, 0)`, and
`transvection 1 0 (-1) * A` is not totally nonnegative (its `[1, 2 | 0, 1]` minor is `-1 < 0`). -/
theorem exists_not_isTotallyNonneg_whitney_without_below_zero :
    ∃ A : Matrix (Fin 3) (Fin 3) ℚ,
      A.IsTotallyNonneg ∧ A 0 0 ≠ 0 ∧
      ¬ (transvection (1 : Fin 3) 0 (-(A 1 0 / A 0 0)) * A).IsTotallyNonneg := by
  let L₁ : Matrix (Fin 3) (Fin 3) ℚ := transvection 2 1 1
  let L₂ : Matrix (Fin 3) (Fin 3) ℚ := transvection 1 0 1
  let U₁ : Matrix (Fin 3) (Fin 3) ℚ := transvection 0 1 1
  let A : Matrix (Fin 3) (Fin 3) ℚ := L₁ * L₂ * U₁
  have hL₁ : L₁.IsTotallyNonneg := isTotallyNonneg_transvection_succ_left rfl zero_le_one
  have hL₂ : L₂.IsTotallyNonneg := isTotallyNonneg_transvection_succ_left rfl zero_le_one
  have hU₁ : U₁.IsTotallyNonneg := isTotallyNonneg_transvection_left_succ rfl zero_le_one
  refine ⟨A, IsTotallyNonneg.mul_of_ordered (IsTotallyNonneg.mul_of_ordered hL₁ hL₂) hU₁, ?_, ?_⟩
  · have hA00 : A 0 0 = 1 := by
      simp [A, L₁, L₂, U₁, transvection, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hA00]
    exact one_ne_zero
  · intro hB
    let r : Fin 2 → Fin 3 := ![1, 2]
    let c : Fin 2 → Fin 3 := ![0, 1]
    have hr : StrictMono r := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [r]
    have hc : StrictMono c := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [c]
    have hm := hB hr hc
    rw [det_fin_two] at hm
    have hval : ((transvection (1 : Fin 3) 0 (-(A 1 0 / A 0 0)) * A).submatrix r c) 0 0 *
          ((transvection (1 : Fin 3) 0 (-(A 1 0 / A 0 0)) * A).submatrix r c) 1 1 -
        ((transvection (1 : Fin 3) 0 (-(A 1 0 / A 0 0)) * A).submatrix r c) 0 1 *
          ((transvection (1 : Fin 3) 0 (-(A 1 0 / A 0 0)) * A).submatrix r c) 1 0 = -1 := by
      simp [A, L₁, L₂, U₁, r, c, transvection, Matrix.mul_apply, Fin.sum_univ_three]
    linarith

end WhitneyReduction

end PaperLib.Matrix
