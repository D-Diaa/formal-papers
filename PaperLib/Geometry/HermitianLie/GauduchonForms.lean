module

public import PaperLib.Geometry.HermitianLie.Forms

import Mathlib.Data.Finset.NoncommProd

/-!
# Gauduchon, Balanced, Top Holomorphic, and Astheno-Kähler Identities

Power-of-Kähler-form and top holomorphic form identities on a Hermitian metric Lie algebra
`(L, J, ⟪·, ·⟫_ℝ)` with unitary frame `e : J.UnitaryFrame n`:

1. **Top holomorphic form Maurer–Cartan identity (`ceDeriv_topHolForm`)**:
   - `d(φ_0 ∧ ⋯ ∧ φ_{n-1}) = ζ̄ ∧ φ_0 ∧ ⋯ ∧ φ_{n-1}`.
2. **Balanced and Gauduchon torsion identities (`del_kahlerForm_pow_pred`, balanced criteria)**:
   - `∂(ω^{n-1}) = -η ∧ ω^{n-1}`.
   - `∂(ω^{n-1}) = 0 ↔ η = 0` and `d(ω^{n-1}) = 0 ↔ η = 0`.
3. **Automatic unimodular Gauduchon theorem (`del_dbar_kahlerForm_pow_pred_of_isUnimodular`)**:
   - Every Hermitian structure on a unimodular finite-dimensional real metric Lie algebra satisfies
     `∂∂̄(ω^{n-1}) = 0`.
4. **Astheno-Kähler Leibniz expansion (`del_dbar_kahlerForm_pow_sub_two`)**:
   - `∂∂̄(ω^{n-2}) = (n - 2) • (∂∂̄ω ∧ ω^{n-3} + (n - 3) • (∂ω ∧ ∂̄ω ∧ ω^{n-4}))` for `n ≥ 2`.

## Main declarations

- `LieAlgebra.HermitianStructure.UnitaryFrame.del_topHolForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.dbar_topHolForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.ceDeriv_topHolForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del_kahlerForm_pow_pred`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del_kahlerForm_pow_pred_eq_zero_iff`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.ceDeriv_kahlerForm_pow_pred_eq_zero_iff`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del_dbar_kahlerForm_pow_pred_of_isUnimodular`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del_dbar_kahlerForm_pow_sub_two`.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

namespace LieAlgebra

namespace HermitianStructure.UnitaryFrame

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
variable {J : HermitianStructure L} {n : ℕ}

private def etaBarForm (e : J.UnitaryFrame n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  ∑ i : Fin n,
    star (∑ r : Fin n, (-e.structC r r i - e.structD r r i + e.structD r i r)) • e.formBar i

private lemma involute_etaBarForm (e : J.UnitaryFrame n) :
    CliffordAlgebra.involute (Q := 0) (etaBarForm e) = -etaBarForm e := by
  rw [etaBarForm, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, e.involute_formBar, smul_neg]

/-! ### 1. Top Holomorphic Form Differential `dΩ = ζ̄ ∧ Ω` -/

private lemma form_mul_formBar_swap (e : J.UnitaryFrame n) (i j : Fin n) :
    e.form i * e.formBar j = -(e.formBar j * e.form i) := by
  rw [e.formBar_mul_form_swap j i, neg_neg]

private lemma list_prod_mul_anticomm
    (x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (l : List (ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))))
    (h : ∀ y ∈ l, y * x = -(x * y)) :
    l.prod * x = ((-1 : ℂ) ^ l.length) • (x * l.prod) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.prod_cons, mul_assoc, ih (fun y hy ↦ h y (List.mem_cons_of_mem a hy)),
      mul_smul_comm, ← mul_assoc, h a List.mem_cons_self, neg_mul, mul_assoc, smul_neg,
      ← neg_smul, List.length_cons, pow_succ, mul_neg_one]

private lemma form_mul_holListProd_of_mem (e : J.UnitaryFrame n) {m : Fin n} :
    ∀ {l : List (Fin n)}, m ∈ l → e.form m * (l.map e.form).prod = 0
  | [], hm => by simp at hm
  | a :: as, hm => by
    rcases List.mem_cons.mp hm with rfl | hmas
    · rw [List.map_cons, List.prod_cons, ← mul_assoc, e.form_mul_self, zero_mul]
    · rw [List.map_cons, List.prod_cons, ← mul_assoc, e.form_mul_form_swap m a, neg_mul,
        mul_assoc, form_mul_holListProd_of_mem e hmas, mul_zero, neg_zero]

private lemma holListProd_mul_form_of_mem (e : J.UnitaryFrame n) {m : Fin n} :
    ∀ {l : List (Fin n)}, m ∈ l → (l.map e.form).prod * e.form m = 0
  | [], hm => by simp at hm
  | a :: as, hm => by
    rcases List.mem_cons.mp hm with rfl | hmas
    · rw [List.map_cons, List.prod_cons, mul_assoc]
      have hcomm : (as.map e.form).prod * e.form m =
          ((-1 : ℂ) ^ (as.map e.form).length) • (e.form m * (as.map e.form).prod) :=
        list_prod_mul_anticomm (e.form m) (as.map e.form) fun y hy ↦ by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
          exact e.form_mul_form_swap b m
      rw [hcomm, mul_smul_comm, ← mul_assoc, e.form_mul_self, zero_mul, smul_zero]
    · rw [List.map_cons, List.prod_cons, mul_assoc, holListProd_mul_form_of_mem e hmas, mul_zero]

private lemma deriv_holListProd (e : J.UnitaryFrame n)
    (δ : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (hmul : ∀ x y, δ (x * y) = δ x * y + CliffordAlgebra.involute (Q := 0) x * δ y)
    (hone : δ 1 = 0) :
    ∀ l : List (Fin n),
      δ (l.map e.form).prod =
        ∑ p : Fin l.length, ((-1 : ℂ) ^ (p : ℕ)) •
          (((l.take p).map e.form).prod * δ (e.form l[p]) *
            ((l.drop (p + 1)).map e.form).prod)
  | [] => by simp [hone]
  | a :: as => by
    symm
    rw [List.map_cons, List.prod_cons, hmul]
    refine (Fintype.sum_equiv (finCongr List.length_cons) _
      (fun p : Fin (as.length + 1) ↦ ((-1 : ℂ) ^ (p : ℕ)) •
        ((((a :: as).take p).map e.form).prod *
          δ (e.form ((a :: as)[(p : ℕ)]'(Nat.lt_succ_iff.mp (by simpa using p.isLt)))) *
          (((a :: as).drop (p + 1)).map e.form).prod))
      fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp) ?_
    calc
      ∑ x : Fin as.length,
          ((-1 : ℂ) ^ ((x.succ : Fin (as.length + 1)) : ℕ)) •
            ((((a :: as).take x.succ).map e.form).prod *
              δ (e.form ((a :: as)[(x.succ : ℕ)]'(by simp))) *
              (((a :: as).drop (x.succ + 1)).map e.form).prod)
          = ∑ x : Fin as.length, CliffordAlgebra.involute (Q := 0) (e.form a) *
              (((-1 : ℂ) ^ (x : ℕ)) •
                (((as.take x).map e.form).prod * δ (e.form as[x]) *
                  ((as.drop (x + 1)).map e.form).prod)) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              simp only [Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons,
                List.drop_succ_cons, List.map_cons, List.prod_cons, e.involute_form, neg_mul,
                mul_smul_comm, ← mul_assoc, pow_succ, mul_neg_one, neg_smul, ← smul_neg]
              rfl
        _ = CliffordAlgebra.involute (Q := 0) (e.form a) *
              δ (as.map e.form).prod := by
              rw [← Finset.mul_sum, deriv_holListProd e δ hmul hone as]

private lemma mem_take_or_drop_of_ne_getElem {α : Type*} {l : List α}
    (p : Fin l.length) {j : α} (hjl : j ∈ l) (hjne : j ≠ l[p]) :
    j ∈ l.take p ∨ j ∈ l.drop (p + 1) := by
  have hsplit : l = l.take p ++ l[p] :: l.drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop p l]
    rw [List.drop_eq_getElem_cons p.isLt]; rfl
  have hjmem : j ∈ l.take p ++ l[p] :: l.drop (p + 1) := hsplit ▸ hjl
  rcases List.mem_append.mp hjmem with htake | htail
  · exact Or.inl htake
  · exact Or.inr ((List.mem_cons.mp htail).resolve_left hjne)

private lemma holListProd_take_mul_getElem_mul_drop (e : J.UnitaryFrame n)
    (l : List (Fin n)) (p : Fin l.length) :
    ((l.take p).map e.form).prod * e.form l[p] * ((l.drop (p + 1)).map e.form).prod =
      (l.map e.form).prod := by
  have hsplit : l = l.take p ++ l[p] :: l.drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop p l]
    rw [List.drop_eq_getElem_cons p.isLt]; rfl
  conv_rhs => rw [hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    ← mul_assoc]

/-- Vanishing of the `(1, 0)`-Dolbeault differential on the top holomorphic `(n, 0)`-form:
`∂(φ_0 ∧ ⋯ ∧ φ_{n-1}) = 0`. -/
theorem del_topHolForm (e : J.UnitaryFrame n) : e.del e.topHolForm = 0 := by
  rw [topHolForm_def, List.ofFn_eq_map,
    deriv_holListProd e e.del e.del_mul e.del_one (List.finRange n)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [e.del_form, mul_smul_comm, smul_mul_assoc, smul_eq_zero]
  right
  rw [smul_eq_zero]
  right
  have hkill2 (j k : Fin n) :
      ((List.finRange n).take p |>.map e.form).prod *
          (e.structC (List.finRange n)[p] j k • (e.form j * e.form k)) *
        ((List.finRange n).drop (p + 1) |>.map e.form).prod = 0 := by
    rw [mul_smul_comm, smul_mul_assoc]
    suffices h : ((List.finRange n).take p |>.map e.form).prod * (e.form j * e.form k) *
        ((List.finRange n).drop (p + 1) |>.map e.form).prod = 0 by
      rw [h, smul_zero]
    by_cases hjk : j = k
    · subst hjk; rw [e.form_mul_self, mul_zero, zero_mul]
    · have hne : j ≠ (List.finRange n)[p] ∨ k ≠ (List.finRange n)[p] := by
        by_contra hboth; push Not at hboth; exact hjk (hboth.1.trans hboth.2.symm)
      rcases hne with hjne | hkne
      · rcases mem_take_or_drop_of_ne_getElem p (List.mem_finRange j) hjne with htake | hdrop
        · rw [← mul_assoc _ (e.form j) (e.form k),
            holListProd_mul_form_of_mem e htake, zero_mul, zero_mul]
        · rw [e.form_mul_form_swap j k, mul_neg, neg_mul,
            ← mul_assoc _ (e.form k) (e.form j),
            mul_assoc (_ * e.form k) (e.form j), form_mul_holListProd_of_mem e hdrop,
            mul_zero, neg_zero]
      · rcases mem_take_or_drop_of_ne_getElem p (List.mem_finRange k) hkne with htake | hdrop
        · rw [e.form_mul_form_swap j k, mul_neg, neg_mul,
            ← mul_assoc _ (e.form k) (e.form j),
            holListProd_mul_form_of_mem e htake, zero_mul, zero_mul, neg_zero]
        · rw [← mul_assoc _ (e.form j) (e.form k),
            mul_assoc (_ * e.form j) (e.form k),
            form_mul_holListProd_of_mem e hdrop, mul_zero]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ hkill2 j k

/-- **Top holomorphic `(n, 0)`-form `(0, 1)`-Dolbeault identity**:
`∂̄(φ_0 ∧ ⋯ ∧ φ_{n-1}) = ζ̄ ∧ φ_0 ∧ ⋯ ∧ φ_{n-1}`. -/
theorem dbar_topHolForm (e : J.UnitaryFrame n) :
    e.dbar e.topHolForm = e.zetaBarForm * e.topHolForm := by
  let l := List.finRange n
  rw [topHolForm_def, List.ofFn_eq_map,
    deriv_holListProd e e.dbar e.dbar_mul e.dbar_one l]
  have hterm (p : Fin l.length) :
      ((-1 : ℂ) ^ (p : ℕ)) •
          (((l.take p).map e.form).prod * e.dbar (e.form l[p]) *
            ((l.drop (p + 1)).map e.form).prod) =
        ∑ k : Fin n, star (e.structD l[p] l[p] k) •
          (e.formBar k * (l.map e.form).prod) := by
    rw [e.dbar_form, mul_neg, neg_mul, smul_neg, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    have hj (j : Fin n) :
        -(((-1 : ℂ) ^ (p : ℕ)) •
            (((l.take p).map e.form).prod *
              (∑ k : Fin n, star (e.structD j l[p] k) • (e.form j * e.formBar k)) *
              ((l.drop (p + 1)).map e.form).prod)) =
          if j = l[p] then
            ∑ k : Fin n, star (e.structD l[p] l[p] k) • (e.formBar k * (l.map e.form).prod)
          else 0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      by_cases hjp : j = l[p]
      · subst hjp
        rw [ite_eq_left rfl, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, smul_smul]
        have hswap : ((l.take p).map e.form).prod * (e.form l[p] * e.formBar k) *
            ((l.drop (p + 1)).map e.form).prod =
          -(((-1 : ℂ) ^ (p : ℕ)) • (e.formBar k * (l.map e.form).prod)) := by
          have hanti : ((l.take p).map e.form).prod * e.formBar k =
              ((-1 : ℂ) ^ (p : ℕ)) • (e.formBar k * ((l.take p).map e.form).prod) := by
            have h := list_prod_mul_anticomm (e.formBar k) ((l.take p).map e.form) fun y hy ↦ by
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
              exact form_mul_formBar_swap e b k
            rwa [List.length_map, List.length_take_of_le p.isLt.le] at h
          rw [form_mul_formBar_swap e l[p] k, mul_neg, neg_mul]
          congr 1
          rw [← mul_assoc _ (e.formBar k) (e.form l[p]), hanti, smul_mul_assoc, smul_mul_assoc,
            mul_assoc (e.formBar k), mul_assoc (e.formBar k),
            holListProd_take_mul_getElem_mul_drop]
        rw [hswap, smul_neg, neg_neg, smul_smul, mul_right_comm ((-1 : ℂ) ^ (p : ℕ)),
          ← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul]
      · rw [ite_eq_right hjp, neg_eq_zero, smul_eq_zero]
        right
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc]
        suffices h0 : ((l.take p).map e.form).prod * (e.form j * e.formBar k) *
            ((l.drop (p + 1)).map e.form).prod = 0 by rw [h0, smul_zero]
        rcases mem_take_or_drop_of_ne_getElem p (List.mem_finRange j) hjp with htake | hdrop
        · rw [← mul_assoc _ (e.form j) (e.formBar k),
            holListProd_mul_form_of_mem e htake, zero_mul, zero_mul]
        · rw [form_mul_formBar_swap e j k, mul_neg, neg_mul,
            ← mul_assoc _ (e.formBar k) (e.form j),
            mul_assoc (_ * e.formBar k) (e.form j), form_mul_holListProd_of_mem e hdrop,
            mul_zero, neg_zero]
    simp_rw [hj]
    simp
  simp_rw [hterm]
  have hre :
      ∑ p : Fin l.length, ∑ k : Fin n, star (e.structD l[p] l[p] k) •
          (e.formBar k * (l.map e.form).prod) =
        ∑ i : Fin n, ∑ k : Fin n, star (e.structD i i k) •
          (e.formBar k * (l.map e.form).prod) := by
    let eIdx : Fin l.length ≃ Fin n := finCongr List.length_finRange
    refine Fintype.sum_equiv eIdx _ _ fun p ↦ ?_
    have hp : l[p] = eIdx p := by simp [l, eIdx]
    rw [hp]
  rw [hre, Finset.sum_comm, zetaBarForm_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_sum, smul_mul_assoc, Finset.sum_smul]

/-- **Top holomorphic `(n, 0)`-form Maurer–Cartan identity**:
`d(φ_0 ∧ ⋯ ∧ φ_{n-1}) = ζ̄ ∧ φ_0 ∧ ⋯ ∧ φ_{n-1}`. -/
theorem ceDeriv_topHolForm (e : J.UnitaryFrame n) :
    e.ceDeriv e.topHolForm = e.zetaBarForm * e.topHolForm := by
  rw [← e.del_add_dbar, e.del_topHolForm, e.dbar_topHolForm, zero_add]

/-! ### 2. Powers of `ω`, Balanced Criteria, Unimodular Gauduchon, and Astheno-Kähler -/

private def kahlerAtom (e : J.UnitaryFrame n) (m : Fin n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  Complex.I • (e.form m * e.formBar m)

private lemma form_mul_formBar_eq (e : J.UnitaryFrame n) (m : Fin n) :
    e.form m * e.formBar m = (-Complex.I) • kahlerAtom e m := by
  rw [kahlerAtom, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private lemma kahlerAtom_commute (e : J.UnitaryFrame n) (m : Fin n)
    (x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    Commute (kahlerAtom e m) x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r (kahlerAtom e m)).symm
  | ι w =>
    rw [Commute, SemiconjBy, kahlerAtom, smul_mul_assoc, mul_smul_comm]
    congr 1; exact ExteriorAlgebra.mul_ι_comm_of_two _ _ w
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

private lemma kahlerAtom_mul_self (e : J.UnitaryFrame n) (m : Fin n) :
    kahlerAtom e m * kahlerAtom e m = 0 := by
  rw [kahlerAtom, smul_mul_assoc, mul_smul_comm, mul_assoc (e.form m),
    ← mul_assoc (e.formBar m), e.formBar_mul_form_swap m m, neg_mul, mul_neg,
    ← mul_assoc (e.form m) (e.form m * e.formBar m) (e.formBar m),
    ← mul_assoc (e.form m) (e.form m) (e.formBar m), e.form_mul_self, zero_mul, zero_mul,
    neg_zero, smul_zero, smul_zero]

private lemma form_mul_kahlerAtom (e : J.UnitaryFrame n) (m : Fin n) :
    e.form m * kahlerAtom e m = 0 := by
  rw [kahlerAtom, mul_smul_comm, ← mul_assoc, e.form_mul_self, zero_mul, smul_zero]

private lemma formBar_mul_kahlerAtom (e : J.UnitaryFrame n) (m : Fin n) :
    e.formBar m * kahlerAtom e m = 0 := by
  rw [kahlerAtom, mul_smul_comm, ← mul_assoc, e.formBar_mul_form_swap m m, neg_mul,
    mul_assoc, e.formBar_mul_self, mul_zero, neg_zero, smul_zero]

private def atomProd (e : J.UnitaryFrame n) (s : Finset (Fin n)) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  s.noncommProd (kahlerAtom e) fun a _ _ _ _ ↦ kahlerAtom_commute e a _

private lemma atomProd_empty (e : J.UnitaryFrame n) : atomProd e ∅ = 1 := rfl

private lemma atomProd_commute (e : J.UnitaryFrame n) (s : Finset (Fin n))
    (x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    Commute (atomProd e s) x :=
  (Finset.noncommProd_commute s (kahlerAtom e) _ x fun m _ ↦
    (kahlerAtom_commute e m x).symm).symm

private lemma kahlerAtom_mul_atomProd_of_not_mem (e : J.UnitaryFrame n)
    {s : Finset (Fin n)} {m : Fin n} (hms : m ∉ s) :
    kahlerAtom e m * atomProd e s = atomProd e (insert m s) :=
  (Finset.noncommProd_insert_of_notMem s m (kahlerAtom e) _ hms).symm

private lemma mul_atomProd_of_mem (e : J.UnitaryFrame n)
    {s : Finset (Fin n)} {m : Fin n} (hm : m ∈ s)
    {x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))} (hx : x * kahlerAtom e m = 0) :
    x * atomProd e s = 0 := by
  rw [← Finset.insert_erase hm, ← kahlerAtom_mul_atomProd_of_not_mem e (Finset.notMem_erase m s),
    ← mul_assoc, hx, zero_mul]

private lemma kahlerForm_pow_eq_atomProd (e : J.UnitaryFrame n) :
    ∀ k : ℕ, e.kahlerForm ^ k =
      k.factorial • ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, atomProd e s
  | 0 => by simp [atomProd_empty]
  | k + 1 => by
    rw [pow_succ', kahlerForm_pow_eq_atomProd e k, mul_smul_comm]
    have hK : e.kahlerForm = ∑ m : Fin n, kahlerAtom e m := by
      rw [e.kahlerForm_def, Finset.smul_sum]; rfl
    rw [hK, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hm_sum (m : Fin n) :
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, kahlerAtom e m * atomProd e s =
          ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (m ∉ ·),
            atomProd e (insert m s) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hms : m ∈ s
      · simp [hms, mul_atomProd_of_mem e hms (kahlerAtom_mul_self e m)]
      · simp [hms, kahlerAtom_mul_atomProd_of_not_mem e hms]
    simp_rw [hm_sum]
    have hbij (m : Fin n) :
        ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter (m ∉ ·),
          atomProd e (insert m s) =
        ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter (m ∈ ·),
          atomProd e t := by
      refine Finset.sum_bij (fun s _ ↦ insert m s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          at hs ⊢
        exact ⟨by rw [Finset.card_insert_of_notMem hs.2, hs.1], Finset.mem_insert_self m s⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_filter] at hs₁ hs₂
        have h := congrArg (fun t ↦ Finset.erase t m) heq
        simpa [Finset.erase_insert hs₁.2, Finset.erase_insert hs₂.2] using h
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht
        refine ⟨t.erase m, ?_, Finset.insert_erase ht.2⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true]
        rw [Finset.card_erase_of_mem ht.2, ht.1, Nat.add_sub_cancel]
    simp_rw [hbij]
    have hdouble :
        ∑ m : Fin n, ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter (m ∈ ·),
          atomProd e t =
        (k + 1) • ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1), atomProd e t := by
      simp_rw [Finset.sum_filter, Finset.sum_comm (s := Finset.univ)]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_powersetCard] at ht
      simp [ht.2]
    rw [hdouble, smul_smul, Nat.mul_comm, ← Nat.factorial_succ]

private lemma kahlerForm_pow_pred_eq (e : J.UnitaryFrame n) (hn : 1 ≤ n) :
    e.kahlerForm ^ (n - 1) = (n - 1).factorial • ∑ r : Fin n, atomProd e (Finset.univ.erase r) := by
  rw [kahlerForm_pow_eq_atomProd e (n - 1)]
  congr 1; symm
  refine Finset.sum_bij (fun r _ ↦ Finset.univ.erase r)
    (fun r _ ↦ by simp [Finset.card_erase_of_mem]) ?_ ?_ (fun _ _ ↦ rfl)
  · intro r₁ _ r₂ _ h
    have h1 : r₁ ∉ Finset.univ.erase r₁ := Finset.notMem_erase r₁ _
    rw [h] at h1
    by_contra hne
    exact h1 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩)
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hsc : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
        Fintype.card_fin, hs.2]
      omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hsc
    refine ⟨r, Finset.mem_univ r, ?_⟩
    ext x
    have hx : x ∈ Finset.univ \ s ↔ x = r := by rw [hr, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq]
      at hx ⊢
    tauto

private lemma contract_atomProd_of_not_mem (e : J.UnitaryFrame n) {a : Fin n} :
    ∀ s : Finset (Fin n), a ∉ s →
      CliffordAlgebra.contractLeft (Q := 0) (evalVec (e a)) (atomProd e s) = 0 ∧
      CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar a)) (atomProd e s) = 0 := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    rw [atomProd_empty]
    change CliffordAlgebra.contractLeft (Q := 0) (evalVec (e a)) (algebraMap ℂ _ 1) = 0 ∧
      CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar a)) (algebraMap ℂ _ 1) = 0
    simp
  | insert b s hbs ih =>
    intro hmem
    have hba : b ≠ a := fun h ↦ hmem (h ▸ Finset.mem_insert_self b s)
    obtain ⟨ih1, ih2⟩ := ih fun h ↦ hmem (Finset.mem_insert_of_mem h)
    rw [← kahlerAtom_mul_atomProd_of_not_mem e hbs, kahlerAtom, smul_mul_assoc, mul_assoc]
    constructor
    · rw [map_smul, e.contract_form_mul, e.contract_formBar_mul, ih1, coframe_apply_frame,
        coframeBar_apply_frame, ite_eq_right hba, zero_smul, zero_smul, mul_zero, sub_self,
        mul_zero, sub_zero, smul_zero]
    · rw [map_smul, e.contract_form_mul, e.contract_formBar_mul, ih2, coframe_apply_bar,
        coframeBar_apply_bar, ite_eq_right hba, zero_smul, zero_smul, mul_zero, sub_self,
        mul_zero, sub_zero, smul_zero]

private lemma exists_eval_atomProd (e : J.UnitaryFrame n) :
    ∀ s : Finset (Fin n),
      ∃ φ : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) →ₗ[ℂ] ℂ,
        φ (atomProd e s) = Complex.I ^ s.card := by
  intro s
  induction s using Finset.induction with
  | empty =>
    refine ⟨ExteriorAlgebra.algebraMapInv.toLinearMap, ?_⟩
    simp [atomProd_empty]
  | insert a s has ih =>
    obtain ⟨ψ, hψ⟩ := ih
    obtain ⟨hc1, hc2⟩ := contract_atomProd_of_not_mem e s has
    refine ⟨ψ ∘ₗ CliffordAlgebra.contractLeft (Q := 0) (evalVec (e.bar a)) ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) (evalVec (e a)), ?_⟩
    simp only [LinearMap.comp_apply, ← kahlerAtom_mul_atomProd_of_not_mem e has, kahlerAtom,
      smul_mul_assoc, mul_assoc, map_smul]
    rw [e.contract_form_mul, e.contract_formBar_mul, hc1, coframe_apply_frame,
      coframeBar_apply_frame, ite_eq_left rfl, one_smul, zero_smul, mul_zero,
      sub_self, mul_zero, sub_zero, e.contract_formBar_mul, hc2, coframeBar_apply_bar,
      ite_eq_left rfl, one_smul, mul_zero, sub_zero, hψ, smul_eq_mul,
      Finset.card_insert_of_notMem has, pow_succ']

private lemma eq_zero_of_smul_atomProd_univ (e : J.UnitaryFrame n) {c : ℂ}
    (h : c • atomProd e Finset.univ = 0) : c = 0 := by
  obtain ⟨φ, hφ⟩ := exists_eval_atomProd e Finset.univ
  have heval := congrArg φ h
  rw [map_smul, map_zero, hφ, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at heval
  exact (mul_eq_zero.mp heval).resolve_right (pow_ne_zero n Complex.I_ne_zero)

private lemma atomProd_powerset_collapse {i k : Fin n} (hik : i ≠ k)
    (f : Finset (Fin n) → ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (hkill : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2),
      s ≠ (Finset.univ.erase i).erase k → f s = 0) :
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2), f s =
      f ((Finset.univ.erase i).erase k) := by
  have hmem : (Finset.univ.erase i).erase k ∈
      (Finset.univ : Finset (Fin n)).powersetCard (n - 2) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.sum_eq_single_of_mem _ hmem]
  intro s hs hne; exact hkill s hs hne

private lemma sdiff_pair_eq_erase_erase {i k : Fin n} (hik : i ≠ k) {s : Finset (Fin n)}
    (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2)) (hsi : i ∉ s) (hsk : k ∉ s) :
    s = (Finset.univ.erase i).erase k := by
  rw [Finset.mem_powersetCard] at hs
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun hxk ↦ hsk (hxk ▸ hx),
      Finset.mem_erase.mpr ⟨fun hxi ↦ hsi (hxi ▸ hx), Finset.mem_univ x⟩⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hs.2]
    omega

private lemma insert_erase_erase_eq {i k : Fin n} (hik : i ≠ k) :
    insert i ((Finset.univ.erase i).erase k) = Finset.univ.erase k := by
  ext x; by_cases hx : x = i <;> simp [hx, hik]

private lemma del_monomial_mul_atomProd_sum (e : J.UnitaryFrame n) (i j k : Fin n) :
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2),
        (e.form i * e.form k * e.formBar j) * atomProd e s =
      if i = k then 0
      else if j = i then Complex.I • (e.form k * atomProd e (Finset.univ.erase k))
      else if j = k then (-Complex.I) • (e.form i * atomProd e (Finset.univ.erase i))
      else 0 := by
  by_cases hik : i = k
  · subst hik; simp [e.form_mul_self]
  rw [ite_eq_right hik]
  have hcol := atomProd_powerset_collapse hik
      (fun s ↦ (e.form i * e.form k * e.formBar j) * atomProd e s) fun s hs hne ↦ by
    by_cases hsi : i ∈ s
    · have hcomm : e.form i * (e.form k * e.formBar j) = (e.form k * e.formBar j) * e.form i := by
        rw [e.form_def, e.formBar_def]; exact (ExteriorAlgebra.mul_ι_comm_of_two _ _ _).symm
      rw [mul_assoc (e.form i), hcomm, mul_assoc (e.form k * e.formBar j),
        mul_atomProd_of_mem e hsi (form_mul_kahlerAtom e i), mul_zero]
    · by_cases hsk : k ∈ s
      · rw [mul_assoc (e.form i) (e.form k) (e.formBar j), e.form_mul_formBar_swap k j,
          mul_neg, neg_mul, ← mul_assoc (e.form i) (e.formBar j) (e.form k),
          mul_assoc (e.form i * e.formBar j) (e.form k),
          mul_atomProd_of_mem e hsk (form_mul_kahlerAtom e k), mul_zero, neg_zero]
      · exact absurd (sdiff_pair_eq_erase_erase hik hs hsi hsk) hne
  rw [hcol]
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left rfl, mul_assoc (e.form j) (e.form k) (e.formBar j),
      e.form_mul_formBar_swap k j, mul_neg, neg_mul,
      ← mul_assoc (e.form j) (e.formBar j) (e.form k), e.form_mul_formBar_eq j,
      neg_smul, neg_mul, neg_mul, neg_neg, smul_mul_assoc, smul_mul_assoc,
      (kahlerAtom_commute e j (e.form k)).eq, mul_assoc (e.form k),
      kahlerAtom_mul_atomProd_of_not_mem e (fun h ↦ Finset.notMem_erase j _
        (Finset.mem_of_mem_erase h)), insert_erase_erase_eq hik]
  · rw [ite_eq_right hji]
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl, mul_assoc (e.form i),
        e.form_mul_formBar_eq j, mul_smul_comm, smul_mul_assoc, mul_assoc (e.form i),
        kahlerAtom_mul_atomProd_of_not_mem e (Finset.notMem_erase j _),
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    · rw [ite_eq_right hjk, mul_assoc (e.form i * e.form k),
        mul_atomProd_of_mem e (Finset.mem_erase.mpr ⟨hjk,
          Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩) (formBar_mul_kahlerAtom e j),
        mul_zero]

private lemma dbar_monomial_mul_atomProd_sum (e : J.UnitaryFrame n) (j i k : Fin n) :
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2),
        (e.form j * e.formBar i * e.formBar k) * atomProd e s =
      if i = k then 0
      else if j = i then (-Complex.I) • (e.formBar k * atomProd e (Finset.univ.erase k))
      else if j = k then Complex.I • (e.formBar i * atomProd e (Finset.univ.erase i))
      else 0 := by
  by_cases hik : i = k
  · subst hik; simp [mul_assoc, e.formBar_mul_self]
  rw [ite_eq_right hik]
  have hcol := atomProd_powerset_collapse hik
      (fun s ↦ (e.form j * e.formBar i * e.formBar k) * atomProd e s) fun s hs hne ↦ by
    by_cases hsi : i ∈ s
    · rw [mul_assoc (e.form j) (e.formBar i) (e.formBar k), e.formBar_mul_formBar_swap i k,
        mul_neg, neg_mul, ← mul_assoc (e.form j) (e.formBar k) (e.formBar i),
        mul_assoc (e.form j * e.formBar k) (e.formBar i),
        mul_atomProd_of_mem e hsi (formBar_mul_kahlerAtom e i), mul_zero, neg_zero]
    · by_cases hsk : k ∈ s
      · rw [mul_assoc (e.form j * e.formBar i),
          mul_atomProd_of_mem e hsk (formBar_mul_kahlerAtom e k), mul_zero]
      · exact absurd (sdiff_pair_eq_erase_erase hik hs hsi hsk) hne
  rw [hcol]
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left rfl, e.form_mul_formBar_eq j, smul_mul_assoc,
      smul_mul_assoc, (kahlerAtom_commute e j _).eq, mul_assoc (e.formBar k),
      kahlerAtom_mul_atomProd_of_not_mem e (fun h ↦ Finset.notMem_erase j _
        (Finset.mem_of_mem_erase h)), insert_erase_erase_eq hik]
  · rw [ite_eq_right hji]
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl, mul_assoc (e.form j) (e.formBar i) (e.formBar j),
        e.formBar_mul_formBar_swap i j, mul_neg, neg_mul,
        ← mul_assoc (e.form j) (e.formBar j) (e.formBar i), e.form_mul_formBar_eq j,
        neg_smul, neg_mul, neg_mul, neg_neg, smul_mul_assoc, smul_mul_assoc,
        (kahlerAtom_commute e j (e.formBar i)).eq, mul_assoc (e.formBar i),
        kahlerAtom_mul_atomProd_of_not_mem e (Finset.notMem_erase j _),
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    · rw [ite_eq_right hjk]
      have hcomm : e.form j * (e.formBar i * e.formBar k) =
          (e.formBar i * e.formBar k) * e.form j := by
        rw [e.form_def, e.formBar_def]; exact (ExteriorAlgebra.mul_ι_comm_of_two _ _ _).symm
      rw [mul_assoc (e.form j), hcomm, mul_assoc (e.formBar i * e.formBar k),
        mul_atomProd_of_mem e (Finset.mem_erase.mpr ⟨hjk,
          Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩) (form_mul_kahlerAtom e j),
        mul_zero]

private lemma sum_two_branch_coeff (T : Fin n → Fin n → Fin n → ℂ)
    (hT_skew : ∀ j i k, T j i k = -T j k i)
    (hT_self : ∀ i, T i i i = 0)
    (s : ℂ) (f : Fin n → ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        T j i k • (if i = k then (0 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
          else if j = i then s • f k
          else if j = k then (-s) • f i
          else 0) =
      (2 * s) • ∑ k : Fin n, (∑ i : Fin n, T i i k) • f k := by
  have hj (i k : Fin n) :
      ∑ j : Fin n, T j i k •
          (if i = k then (0 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
            else if j = i then s • f k else if j = k then (-s) • f i else 0) =
        T i i k • (s • f k) + T k i k • ((-s) • f i) := by
    by_cases hik : i = k
    · subst hik; simp [hT_self]
    · have hsplit (j : Fin n) :
          T j i k • (if i = k then (0 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
            else if j = i then s • f k else if j = k then (-s) • f i else 0) =
            (if j = i then T j i k • (s • f k) else 0) +
              (if j = k then T j i k • ((-s) • f i) else 0) := by
        rw [ite_eq_right hik]
        by_cases hji : j = i <;> by_cases hjk : j = k
        · subst hji; exact absurd hjk hik
        · simp [hji, hik]
        · simp [hjk, Ne.symm hik]
        · simp [hji, hjk]
      rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib,
        Finset.sum_eq_single i (fun _ _ h ↦ ite_eq_right h)
          (fun h ↦ absurd (Finset.mem_univ i) h),
        ite_eq_left rfl,
        Finset.sum_eq_single k (fun _ _ h ↦ ite_eq_right h)
          (fun h ↦ absurd (Finset.mem_univ k) h),
        ite_eq_left rfl]
  have hswap_jk :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          T j i k • (if i = k then (0 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
            else if j = i then s • f k
            else if j = k then (-s) • f i
            else 0) =
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          T j i k • (if i = k then (0 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
            else if j = i then s • f k
            else if j = k then (-s) • f i
            else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap_jk]
  simp_rw [hj, Finset.sum_add_distrib]
  have h2 : ∑ i : Fin n, ∑ k : Fin n, T k i k • ((-s) • f i) =
      ∑ i : Fin n, ∑ k : Fin n, T i i k • (s • f k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hT_skew k i k, neg_smul, neg_smul, smul_neg, neg_neg]
  rw [h2, ← two_smul ℂ]
  have hswap : ∑ i : Fin n, ∑ k : Fin n, T i i k • (s • f k) =
      s • ∑ k : Fin n, (∑ i : Fin n, T i i k) • f k := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      ∑ i : Fin n, T i i k • (s • f k)
          = ∑ i : Fin n, (s * T i i k) • f k :=
            Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
      _ = (∑ i : Fin n, s * T i i k) • f k := Finset.sum_smul.symm
      _ = s • (∑ i : Fin n, T i i k) • f k := by rw [← Finset.mul_sum, smul_smul]
  rw [hswap, smul_smul]

private lemma oneForm_sum_mul_kahlerForm_pow_pred (e : J.UnitaryFrame n) (hn : 1 ≤ n)
    (c : Fin n → ℂ) (g : Fin n → ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (hkill : ∀ i r, i ≠ r → g i * atomProd e (Finset.univ.erase r) = 0) :
    (∑ i : Fin n, c i • g i) * e.kahlerForm ^ (n - 1) =
      ((n - 1).factorial : ℂ) • ∑ k : Fin n, c k • (g k * atomProd e (Finset.univ.erase k)) := by
  rw [kahlerForm_pow_pred_eq e hn, ← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun r _ hrk ↦ hkill k r hrk.symm

/-- **Balanced / Gauduchon torsion formula**:
`∂(ω^{n-1}) = -η ∧ ω^{n-1}`. -/
theorem del_kahlerForm_pow_pred (e : J.UnitaryFrame n) :
    e.del (e.kahlerForm ^ (n - 1)) = -(e.etaForm * e.kahlerForm ^ (n - 1)) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · simp
  · have heta : e.etaForm = 0 := by rw [etaForm_def, Fin.sum_univ_one]; simp
    simp [heta]
  · let T : Fin n → Fin n → Fin n → ℂ := fun j i k ↦
      -e.structC j i k - e.structD j i k + e.structD j k i
    have hT_skew (j i k : Fin n) : T j i k = -T j k i := by
      simp only [T]; rw [e.structC_skew j i k]; ring
    have hT_self (i : Fin n) : T i i i = 0 := by simp only [T, e.structC_self]; ring
    have hpow : e.del (e.kahlerForm ^ (n - 1)) =
        ((n - 1 : ℕ) : ℂ) • (e.del e.kahlerForm * e.kahlerForm ^ (n - 2)) := by
      rw [e.del_kahlerForm_pow, ← Nat.cast_smul_eq_nsmul ℂ, show n - 1 - 1 = n - 2 by omega]
    rw [hpow, e.del_kahlerForm, kahlerForm_pow_eq_atomProd e (n - 2),
      ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    have hnat : (n - 1) * (n - 2).factorial = (n - 1).factorial := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
    have hfac : ((n - 1 : ℕ) : ℂ) * (Complex.I / 2) * ((n - 2).factorial : ℂ) =
        ((n - 1).factorial : ℂ) * (Complex.I / 2) := by
      rw [mul_right_comm, ← Nat.cast_mul, hnat]
    rw [hfac]
    have hprod2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            T j i k • (e.form i * e.form k * e.formBar j)) *
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2), atomProd e s =
        (2 * Complex.I) • ∑ k : Fin n, (∑ i : Fin n, T i i k) •
          (e.form k * atomProd e (Finset.univ.erase k)) := by
      rw [Finset.sum_mul]
      have h1 : ∑ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n, T j i k • (e.form i * e.form k * e.formBar j)) *
            ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2), atomProd e s =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            T j i k • (if i = k then (0 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
              else if j = i then Complex.I • (e.form k * atomProd e (Finset.univ.erase k))
              else if j = k then (-Complex.I) • (e.form i * atomProd e (Finset.univ.erase i))
              else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_mul_assoc, Finset.mul_sum, del_monomial_mul_atomProd_sum]
      rw [h1]
      exact sum_two_branch_coeff T hT_skew hT_self Complex.I
        (fun k ↦ e.form k * atomProd e (Finset.univ.erase k))
    rw [hprod2, smul_smul, show ((n - 1).factorial : ℂ) * (Complex.I / 2) * (2 * Complex.I) =
      -((n - 1).factorial : ℂ) by
        calc ((n - 1).factorial : ℂ) * (Complex.I / 2) * (2 * Complex.I)
          = ((n - 1).factorial : ℂ) * (Complex.I * Complex.I) := by ring
          _ = -((n - 1).factorial : ℂ) := by rw [Complex.I_mul_I]; ring,
      neg_smul]
    congr 1; rw [etaForm_def]
    exact (oneForm_sum_mul_kahlerForm_pow_pred e (by omega)
      (fun i ↦ ∑ r : Fin n, T r r i) e.form fun i r hir ↦
        mul_atomProd_of_mem e (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
          (form_mul_kahlerAtom e i)).symm

private lemma dbar_kahlerForm_pow_pred (e : J.UnitaryFrame n) :
    e.dbar (e.kahlerForm ^ (n - 1)) = -(etaBarForm e * e.kahlerForm ^ (n - 1)) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · simp [etaBarForm]
  · have heta : etaBarForm e = 0 := by rw [etaBarForm, Fin.sum_univ_one]; simp
    simp [heta]
  · let T : Fin n → Fin n → Fin n → ℂ := fun j i k ↦
      star (-e.structC j i k - e.structD j i k + e.structD j k i)
    have hT_skew (j i k : Fin n) : T j i k = -T j k i := by
      simp only [T]; rw [e.structC_skew j i k]
      simp only [star_add, star_sub, star_neg]; ring
    have hT_self (i : Fin n) : T i i i = 0 := by simp only [T, e.structC_self]; simp
    have hpow : e.dbar (e.kahlerForm ^ (n - 1)) =
        ((n - 1 : ℕ) : ℂ) • (e.dbar e.kahlerForm * e.kahlerForm ^ (n - 2)) := by
      rw [e.dbar_kahlerForm_pow, ← Nat.cast_smul_eq_nsmul ℂ, show n - 1 - 1 = n - 2 by omega]
    rw [hpow, e.dbar_kahlerForm, kahlerForm_pow_eq_atomProd e (n - 2),
      ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    have hnat : (n - 1) * (n - 2).factorial = (n - 1).factorial := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
    have hfac : ((n - 1 : ℕ) : ℂ) * -(Complex.I / 2) * ((n - 2).factorial : ℂ) =
        -((n - 1).factorial : ℂ) * (Complex.I / 2) := by
      rw [mul_neg, neg_mul, mul_right_comm, ← Nat.cast_mul, hnat, neg_mul]
    rw [hfac]
    have hprod2 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            T j i k • (e.form j * e.formBar i * e.formBar k)) *
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2), atomProd e s =
        (2 * -Complex.I) • ∑ k : Fin n, (∑ i : Fin n, T i i k) •
          (e.formBar k * atomProd e (Finset.univ.erase k)) := by
      rw [Finset.sum_mul]
      have h1 : ∑ i : Fin n,
          (∑ j : Fin n, ∑ k : Fin n, T j i k • (e.form j * e.formBar i * e.formBar k)) *
            ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2), atomProd e s =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            T j i k • (if i = k then (0 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
              else if j = i then (-Complex.I) • (e.formBar k * atomProd e (Finset.univ.erase k))
              else if j = k then Complex.I • (e.formBar i * atomProd e (Finset.univ.erase i))
              else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_mul_assoc, Finset.mul_sum, dbar_monomial_mul_atomProd_sum]
      have h1_rhs :
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            T j i k • (if i = k then (0 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
              else if j = i then (-Complex.I) • (e.formBar k * atomProd e (Finset.univ.erase k))
              else if j = k then Complex.I • (e.formBar i * atomProd e (Finset.univ.erase i))
              else 0) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            T j i k • (if i = k then (0 : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
              else if j = i then (-Complex.I) • (e.formBar k * atomProd e (Finset.univ.erase k))
              else if j = k then
                (-(-Complex.I)) • (e.formBar i * atomProd e (Finset.univ.erase i))
              else 0) := by
        simp only [neg_neg]
      rw [h1, h1_rhs]
      exact sum_two_branch_coeff T hT_skew hT_self (-Complex.I)
        (fun k ↦ e.formBar k * atomProd e (Finset.univ.erase k))
    rw [hprod2, smul_smul, show -((n - 1).factorial : ℂ) * (Complex.I / 2) * (2 * -Complex.I) =
      -((n - 1).factorial : ℂ) by
        calc -((n - 1).factorial : ℂ) * (Complex.I / 2) * (2 * -Complex.I)
          = ((n - 1).factorial : ℂ) * (Complex.I * Complex.I) := by ring
          _ = -((n - 1).factorial : ℂ) := by rw [Complex.I_mul_I]; ring,
      neg_smul]
    congr 1; rw [etaBarForm]
    have hsum : ∑ i : Fin n,
        star (∑ r : Fin n, (-e.structC r r i - e.structD r r i + e.structD r i r)) •
          e.formBar i =
        ∑ i : Fin n, (∑ r : Fin n, T r r i) • e.formBar i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [star_sum]
    rw [hsum]
    exact (oneForm_sum_mul_kahlerForm_pow_pred e (by omega)
      (fun i ↦ ∑ r : Fin n, T r r i) e.formBar fun i r hir ↦
        mul_atomProd_of_mem e (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
          (formBar_mul_kahlerAtom e i)).symm

private lemma form_mul_formBar_mul_atomProd_erase (e : J.UnitaryFrame n) (k i m : Fin n) :
    (e.form k * e.formBar i) * atomProd e (Finset.univ.erase m) =
      if k = m ∧ i = m then (-Complex.I) • atomProd e Finset.univ else 0 := by
  by_cases hkm : k = m
  · subst k
    by_cases him : i = m
    · subst i
      rw [ite_eq_left ⟨rfl, rfl⟩, e.form_mul_formBar_eq, smul_mul_assoc,
        kahlerAtom_mul_atomProd_of_not_mem e (Finset.notMem_erase m _),
        Finset.insert_erase (Finset.mem_univ m)]
    · rw [ite_eq_right (mt And.right him), mul_assoc,
        mul_atomProd_of_mem e (Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩)
          (formBar_mul_kahlerAtom e i), mul_zero]
  · rw [ite_eq_right (mt And.left hkm), e.form_mul_formBar_swap k i, neg_mul,
      mul_assoc, mul_atomProd_of_mem e (Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩)
        (form_mul_kahlerAtom e k), mul_zero, neg_zero]

private lemma etaForm_mul_kahlerForm_pow_pred_mul_formBar (e : J.UnitaryFrame n) (k : Fin n) :
    e.etaForm * e.kahlerForm ^ (n - 1) * e.formBar k =
      ((n - 1).factorial : ℂ) •
        ((-Complex.I) * ∑ r : Fin n, (-e.structC r r k - e.structD r r k + e.structD r k r)) •
        atomProd e Finset.univ := by
  have hn : 1 ≤ n := Fin.pos k
  rw [etaForm_def, oneForm_sum_mul_kahlerForm_pow_pred e hn _ e.form fun i r hir ↦
      mul_atomProd_of_mem e (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
        (form_mul_kahlerAtom e i),
    smul_mul_assoc, Finset.sum_mul]
  congr 1
  have hterm (i : Fin n) :
      ((∑ r : Fin n, (-e.structC r r i - e.structD r r i + e.structD r i r)) •
          (e.form i * atomProd e (Finset.univ.erase i))) * e.formBar k =
        if i = k then
          ((-Complex.I) * ∑ r : Fin n, (-e.structC r r k - e.structD r r k + e.structD r k r)) •
            atomProd e Finset.univ
        else 0 := by
    rw [smul_mul_assoc, mul_assoc, (atomProd_commute e (Finset.univ.erase i) (e.formBar k)).eq,
      ← mul_assoc, form_mul_formBar_mul_atomProd_erase e i k i]
    by_cases hik : i = k
    · subst hik; simp [smul_smul, mul_comm]
    · simp [hik, Ne.symm hik]
  simp_rw [hterm]
  simp

private lemma etaBarForm_mul_kahlerForm_pow_pred_mul_formBar (e : J.UnitaryFrame n) (k : Fin n) :
    etaBarForm e * e.kahlerForm ^ (n - 1) * e.formBar k = 0 := by
  have hn : 1 ≤ n := Fin.pos k
  rw [etaBarForm, oneForm_sum_mul_kahlerForm_pow_pred e hn _ e.formBar fun i r hir ↦
      mul_atomProd_of_mem e (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)
        (formBar_mul_kahlerAtom e i),
    smul_mul_assoc, Finset.sum_mul, Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [smul_mul_assoc, mul_assoc, (atomProd_commute e (Finset.univ.erase i) (e.formBar k)).eq,
    ← mul_assoc]
  by_cases hik : i = k
  · subst hik; simp [e.formBar_mul_self]
  · rw [mul_assoc, mul_atomProd_of_mem e
        (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)
        (formBar_mul_kahlerAtom e k), mul_zero, smul_zero]

/-- **Balanced equivalence (`∂(ω^{n-1}) = 0`)**:
`∂(ω^{n-1}) = 0` iff the Gauduchon torsion form `η` vanishes identically. -/
theorem del_kahlerForm_pow_pred_eq_zero_iff (e : J.UnitaryFrame n) :
    e.del (e.kahlerForm ^ (n - 1)) = 0 ↔
      ∀ i : Fin n, ∑ r : Fin n, (-e.structC r r i - e.structD r r i + e.structD r i r) = 0 := by
  constructor
  · intro h k
    have hmul := congrArg (· * e.formBar k) h
    rw [zero_mul, e.del_kahlerForm_pow_pred, neg_mul, etaForm_mul_kahlerForm_pow_pred_mul_formBar,
      neg_eq_zero, smul_smul] at hmul
    have hc := eq_zero_of_smul_atomProd_univ e hmul
    have hfac : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc2 := (mul_eq_zero.mp hc).resolve_left hfac
    exact (mul_eq_zero.mp hc2).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  · intro h; rw [e.del_kahlerForm_pow_pred, e.etaForm_def]; simp [h]

/-- **Balanced equivalence (`d(ω^{n-1}) = 0`)**:
`d(ω^{n-1}) = 0` iff the Gauduchon torsion form `η` vanishes identically. -/
theorem ceDeriv_kahlerForm_pow_pred_eq_zero_iff (e : J.UnitaryFrame n) :
    e.ceDeriv (e.kahlerForm ^ (n - 1)) = 0 ↔
      ∀ i : Fin n, ∑ r : Fin n, (-e.structC r r i - e.structD r r i + e.structD r i r) = 0 := by
  constructor
  · intro h
    refine e.del_kahlerForm_pow_pred_eq_zero_iff.mp ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · apply e.del_kahlerForm_pow_pred_eq_zero_iff.mpr; intro k
      have hmul := congrArg (· * e.formBar k) h
      rw [zero_mul, ← e.del_add_dbar, add_mul, e.dbar_kahlerForm_pow_pred, neg_mul,
        etaBarForm_mul_kahlerForm_pow_pred_mul_formBar, neg_zero, add_zero,
        e.del_kahlerForm_pow_pred, neg_mul, etaForm_mul_kahlerForm_pow_pred_mul_formBar,
        neg_eq_zero, smul_smul] at hmul
      have hc := eq_zero_of_smul_atomProd_univ e hmul
      have hfac : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hc2 := (mul_eq_zero.mp hc).resolve_left hfac
      exact (mul_eq_zero.mp hc2).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  · intro h
    rw [← e.del_add_dbar, e.del_kahlerForm_pow_pred, e.dbar_kahlerForm_pow_pred,
      e.etaForm_def, etaBarForm]
    simp [h]

private lemma doubleSum_form_mul_formBar_mul_pow_pred (e : J.UnitaryFrame n) (hn : 1 ≤ n)
    (a : Fin n → Fin n → ℂ) :
    (∑ k : Fin n, ∑ i : Fin n, a k i • (e.form k * e.formBar i)) * e.kahlerForm ^ (n - 1) =
      ((n - 1).factorial : ℂ) • (-Complex.I * ∑ m : Fin n, a m m) • atomProd e Finset.univ := by
  rw [kahlerForm_pow_pred_eq e hn, ← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm, Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_mul, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum,
    form_mul_formBar_mul_atomProd_erase]
  have hterm (k i : Fin n) :
      ∑ m : Fin n, a k i • (if k = m ∧ i = m then (-Complex.I) • atomProd e Finset.univ else 0) =
        if k = i then (a k k * -Complex.I) • atomProd e Finset.univ else 0 := by
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl]
      refine (Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun m _ hmk ↦ ?_).trans ?_
      · simp [Ne.symm hmk]
      · simp [smul_smul]
    · rw [ite_eq_right hki]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hkm : k = m
      · subst hkm; simp [Ne.symm hki]
      · simp [hkm]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_smul,
    mul_comm (-Complex.I)]

/-- **Automatic Gauduchon property for unimodular Hermitian Lie algebras**:
every Hermitian structure on a unimodular finite-dimensional real metric Lie algebra satisfies
`∂∂̄(ω^{n-1}) = 0`. -/
theorem del_dbar_kahlerForm_pow_pred_of_isUnimodular [FiniteDimensional ℝ L]
    [IsUnimodular ℝ L] (e : J.UnitaryFrame n) :
    e.del (e.dbar (e.kahlerForm ^ (n - 1))) = 0 := by
  by_cases hn2 : n < 2
  · have hn1 : n - 1 = 0 := by omega
    rw [hn1, pow_zero, e.dbar_one, map_zero]
  · have hn : 1 ≤ n := by omega
    have hunim := (e.isUnimodular_iff_sum_structC_add_structD).mp ‹IsUnimodular ℝ L›
    have heta_eq (r : Fin n) :
        ∑ m : Fin n, e.structD m r m =
          ∑ m : Fin n, (-e.structC m m r - e.structD m m r + e.structD m r m) := by
      have hsplit : ∑ m : Fin n, (-e.structC m m r - e.structD m m r + e.structD m r m) =
          -(∑ m : Fin n, (e.structC m m r + e.structD m m r)) + ∑ m : Fin n, e.structD m r m := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsplit, hunim r, neg_zero, zero_add]
    have heta_comm : etaBarForm e * e.etaForm = -(e.etaForm * etaBarForm e) := by
      let c (i : Fin n) : ℂ := ∑ r : Fin n, (-e.structC r r i - e.structD r r i + e.structD r i r)
      change (∑ i : Fin n, star (c i) • e.formBar i) * (∑ j : Fin n, c j • e.form j) =
        -((∑ j : Fin n, c j • e.form j) * (∑ i : Fin n, star (c i) • e.formBar i))
      calc
        (∑ i : Fin n, star (c i) • e.formBar i) * (∑ j : Fin n, c j • e.form j)
            = ∑ i : Fin n, ∑ j : Fin n, (star (c i) • e.formBar i) * (c j • e.form j) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ j : Fin n, ∑ i : Fin n, -((c j • e.form j) * (star (c i) • e.formBar i)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
                e.formBar_mul_form_swap, smul_neg, smul_neg, smul_smul, smul_smul, mul_comm]
        _ = -((∑ j : Fin n, c j • e.form j) * (∑ i : Fin n, star (c i) • e.formBar i)) := by
              rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [e.dbar_kahlerForm_pow_pred, map_neg, e.del_mul, e.involute_etaBarForm, neg_mul,
      e.del_kahlerForm_pow_pred, mul_neg, neg_neg, ← mul_assoc, heta_comm, neg_mul,
      ← sub_eq_add_neg, neg_eq_zero, sub_eq_zero]
    have hdel_eq :
        e.del (etaBarForm e) =
          ∑ k : Fin n, ∑ i : Fin n,
            (∑ r : Fin n,
              star (∑ m : Fin n, (-e.structC m m r - e.structD m m r + e.structD m r m)) *
                e.structD i r k) • (e.form k * e.formBar i) := by
      rw [etaBarForm, map_sum]
      simp_rw [map_smul, e.del_formBar, Finset.smul_sum]
      trans ∑ r : Fin n, ∑ k : Fin n, ∑ i : Fin n,
          (star (∑ m : Fin n, (-e.structC m m r - e.structD m m r + e.structD m r m)) *
            e.structD i r k) • (e.form k * e.formBar i)
      · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_smul]
    have heta_prod :
        e.etaForm * etaBarForm e =
          ∑ k : Fin n, ∑ i : Fin n,
            ((∑ m : Fin n, (-e.structC m m k - e.structD m m k + e.structD m k m)) *
              star (∑ m : Fin n, (-e.structC m m i - e.structD m m i + e.structD m i m))) •
              (e.form k * e.formBar i) := by
      rw [etaForm_def, etaBarForm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hdel_eq, heta_prod, doubleSum_form_mul_formBar_mul_pow_pred e hn,
      doubleSum_form_mul_formBar_mul_pow_pred e hn]
    congr 2; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, heta_eq r, mul_comm]

private lemma sum_three_swap_three {M : Type*} [AddCommMonoid M] {m : ℕ}
    (f : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → M) :
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c =
      ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, f i j k a b c := by
  let g (p q : Fin m × Fin m × Fin m) := f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2
  have h1 : (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c) = ∑ p, ∑ q, g p q := by
    simp only [Fintype.sum_prod_type, g]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, f i j k a b c) = ∑ q, ∑ p, g p q := by
    simp only [Fintype.sum_prod_type, g]
  rw [h1, h2, Finset.sum_comm]

private lemma del_kahlerForm_mul_dbar_kahlerForm (e : J.UnitaryFrame n) :
    e.del e.kahlerForm * e.dbar e.kahlerForm = -(e.dbar e.kahlerForm * e.del e.kahlerForm) := by
  let T (j i k : Fin n) : ℂ := -e.structC j i k - e.structD j i k + e.structD j k i
  let A (i j k : Fin n) := T j i k • (e.form i * e.form k * e.formBar j)
  let B (a b c : Fin n) := star (T b a c) • (e.form b * e.formBar a * e.formBar c)
  have hS : (∑ i, ∑ j, ∑ k, A i j k) * (∑ a, ∑ b, ∑ c, B a b c) =
      -((∑ a, ∑ b, ∑ c, B a b c) * (∑ i, ∑ j, ∑ k, A i j k)) := by
    have hL : (∑ i, ∑ j, ∑ k, A i j k) * (∑ a, ∑ b, ∑ c, B a b c) =
        ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, A i j k * B a b c := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hR : (∑ a, ∑ b, ∑ c, B a b c) * (∑ i, ∑ j, ∑ k, A i j k) =
        ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, B a b c * A i j k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hL, hR, sum_three_swap_three]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [A, B, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (T j i k), ← smul_neg]
    congr 1
    simp only [e.form_def, e.formBar_def]
    exact ExteriorAlgebra.three_mul_three_anticomm _ _ _ _ _ _
  rw [e.del_kahlerForm, e.dbar_kahlerForm]
  change (Complex.I / 2) • (∑ i, ∑ j, ∑ k, A i j k) *
      (-(Complex.I / 2) • ∑ a, ∑ b, ∑ c, B a b c) =
    -((-(Complex.I / 2) • ∑ a, ∑ b, ∑ c, B a b c) *
      ((Complex.I / 2) • ∑ i, ∑ j, ∑ k, A i j k))
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hS]
  simp only [neg_smul, smul_neg, neg_mul, neg_neg, smul_smul, mul_comm (Complex.I / 2)]

/-- **Astheno-Kähler Leibniz identity** (`∂∂̄(ω^{n-2})`) for `n ≥ 2`:
`∂(∂̄(ω^{n-2})) = (n - 2) • (∂(∂̄ω) ∧ ω^{n-3} + (n - 3) • (∂ω ∧ ∂̄ω ∧ ω^{n-4}))`. -/
theorem del_dbar_kahlerForm_pow_sub_two (e : J.UnitaryFrame n) (hn : 2 ≤ n) :
    e.del (e.dbar (e.kahlerForm ^ (n - 2))) =
      ((n - 2 : ℕ) : ℂ) • (e.del (e.dbar e.kahlerForm) * e.kahlerForm ^ (n - 3) +
        ((n - 3 : ℕ) : ℂ) •
          (e.del e.kahlerForm * e.dbar e.kahlerForm * e.kahlerForm ^ (n - 4))) := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
  · simp [e.dbar_one]
  · simp
  · rw [e.dbar_kahlerForm_pow (n - 2), ← Nat.cast_smul_eq_nsmul ℂ, map_smul,
      show n - 2 - 1 = n - 3 by omega, e.del_mul, e.involute_dbar, e.involute_kahlerForm,
      e.del_kahlerForm_pow (n - 3), ← Nat.cast_smul_eq_nsmul ℂ,
      show n - 3 - 1 = n - 4 by omega, mul_smul_comm, neg_mul, ← mul_assoc, ← neg_mul,
      ← e.del_kahlerForm_mul_dbar_kahlerForm]

end HermitianStructure.UnitaryFrame

end LieAlgebra
