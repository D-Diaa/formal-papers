module

public import PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Coordinates
public import PaperLib.RingTheory.WordSeries.Jacobi

/-!
# Cyclic Symmetrisation and the Noncommutative Euler Identity

Cyclic differential operators and the noncommutative Euler identity on `TauCeti.WordSeries ι R`
and `FreeAlgebra R ι`:
1. Left strike-off derivative (`leftStrikeDeriv`), homogeneous projection (`homogeneousPart`),
   cyclic symmetrisation (`cyclicSymm`), `IsCyclicallySymmetric`, commutator decomposition, and
   the Euler identity.
2. `FreeAlgebra` counterparts (`FreeAlgebra.leftStrikeDeriv`, `FreeAlgebra.cyclicSymm`,
   `FreeAlgebra.IsCyclicallySymmetric`) and their Euler identity.

## Main declarations
- `TauCeti.WordSeries.leftStrikeDeriv`, `TauCeti.WordSeries.homogeneousPart`,
  `TauCeti.WordSeries.cyclicSymm`, `TauCeti.WordSeries.IsCyclicallySymmetric`,
  `TauCeti.WordSeries.cyclicDeriv_eq_leftStrikeDeriv_cyclicSymm`,
  `TauCeti.WordSeries.sum_X_mul_leftStrikeDeriv_sub_eq_zero_iff_coeff_mul_comm`,
  `TauCeti.WordSeries.sum_X_mul_leftStrikeDeriv_sub_eq_zero_of_isCyclicallySymmetric`.
- `FreeAlgebra.leftStrikeDeriv`, `FreeAlgebra.cyclicSymm`,
  `FreeAlgebra.IsCyclicallySymmetric`,
  `FreeAlgebra.sum_ι_mul_leftStrikeDeriv_sub_eq_zero_iff_coeff_mul_comm`,
  `FreeAlgebra.sum_ι_mul_leftStrikeDeriv_sub_eq_zero_of_isCyclicallySymmetric`.
-/

public section

noncomputable section

private lemma list_rot_add {α : Type*} (l : List α) (k a : ℕ) (hk : k < l.length)
    (ha : a ≤ l.length) :
    (l.drop k ++ l.take k).drop a ++ (l.drop k ++ l.take k).take a =
      l.drop ((k + a) % l.length) ++ l.take ((k + a) % l.length) := by
  by_cases hsum : k + a < l.length
  · have h := congrArg (List.take (k + a)) (List.take_append_drop k l)
    rw [List.take_append, List.length_take, Nat.min_eq_left hk.le, Nat.add_sub_cancel_left,
      List.take_take, Nat.min_eq_right (Nat.le_add_right k a)] at h
    rw [Nat.mod_eq_of_lt hsum, List.drop_append, List.take_append,
      show a - (l.drop k).length = 0 by simp; omega, List.drop_zero, List.take_zero,
      List.append_nil, List.drop_drop, List.append_assoc, h]
  · have hmod : (k + a) % l.length = k + a - l.length := by
      conv_lhs => rw [show k + a = (k + a - l.length) + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hle : (l.drop k).length ≤ a := by simp; omega
    have hdrop : l.drop (k + a - l.length) = (l.take k).drop (k + a - l.length) ++ l.drop k := by
      have h := congrArg (List.drop (k + a - l.length)) (List.take_append_drop k l)
      rw [List.drop_append, List.length_take, Nat.min_eq_left hk.le,
        show k + a - l.length - k = 0 by omega, List.drop_zero] at h; exact h.symm
    rw [hmod, List.drop_append, List.take_append, show a - (l.drop k).length = k + a - l.length by
        simp; omega, List.drop_eq_nil_of_le hle, List.nil_append, List.take_of_length_le hle,
      hdrop, List.take_take, Nat.min_eq_left (by omega), List.append_assoc]

private lemma list_rot_eq_iff {α : Type*} {l₁ l₂ : List α} (hl : l₁.length = l₂.length)
    {k : ℕ} (hk : k < l₁.length) :
    let k' := if k = 0 then 0 else l₁.length - k
    l₁.drop k ++ l₁.take k = l₂ ↔ l₁ = l₂.drop k' ++ l₂.take k' := by
  dsimp only
  have hmod : (k + (if k = 0 then 0 else l₁.length - k)) % l₁.length = 0 := by
    split_ifs with hk0 <;> [simp [hk0]; simp [show k + (l₁.length - k) = l₁.length by omega]]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h := list_rot_add l₁ k (if k = 0 then 0 else l₁.length - k) hk (by split_ifs <;> omega)
    rw [heq, hmod, List.drop_zero, List.take_zero, List.append_nil] at h; exact h.symm
  · have h := list_rot_add l₂ (if k = 0 then 0 else l₁.length - k) k (by split_ifs <;> omega)
      (by omega)
    rw [← heq, ← hl, add_comm _ k, hmod, List.drop_zero, List.take_zero, List.append_nil] at h
    exact h

private lemma sum_rot_eq_mul_comm {α R : Type*} [AddCommMonoid R]
    (c : FreeMonoid α → R) (u v : FreeMonoid α) :
    (∑ k : Fin (u * v).toList.length,
      c (FreeMonoid.ofList ((u * v).toList.drop k.1 ++ (u * v).toList.take k.1))) =
    ∑ k : Fin (v * u).toList.length,
      c (FreeMonoid.ofList ((v * u).toList.drop k.1 ++ (v * u).toList.take k.1)) := by
  by_cases hv : v.toList.length = 0
  · obtain rfl : v = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hv)
    rw [mul_one, one_mul]
  · have hlen : (v * u).toList.length = (u * v).toList.length := by
      simp [FreeMonoid.toList_mul, add_comm]
    let m := (u * v).toList.length; let a := u.toList.length
    have ham : a < m := by simp [m, a, FreeMonoid.toList_mul]; omega
    have hpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le a) ham
    let fwd (k : Fin (u * v).toList.length) : Fin (v * u).toList.length :=
      ⟨(k.1 + (m - a)) % m, by rw [hlen]; exact Nat.mod_lt _ hpos⟩
    refine Finset.sum_nbij' fwd
      (fun k : Fin (v * u).toList.length ↦ ⟨(k.1 + a) % m, Nat.mod_lt _ hpos⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ by ext; dsimp only [fwd]; rw [Nat.mod_add_mod, add_assoc,
        Nat.sub_add_cancel ham.le, Nat.add_mod_right, Nat.mod_eq_of_lt k.2])
      (fun k _ ↦ by ext; dsimp only [fwd]; rw [Nat.mod_add_mod, add_assoc, add_comm a (m - a),
        Nat.sub_add_cancel ham.le, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq k.2 hlen)]) fun k _ ↦ ?_
    have hrot := list_rot_add (u * v).toList a (fwd k).1 ham (Nat.mod_lt _ hpos).le
    rw [show (u * v).toList.drop a ++ (u * v).toList.take a = (v * u).toList by
        simp [FreeMonoid.toList_mul, a],
      show (a + (fwd k).1) % (u * v).toList.length = k.1 by
        dsimp only [fwd]; rw [Nat.add_mod_mod, add_comm a (k.1 + (m - a)), add_assoc,
          Nat.sub_add_cancel ham.le, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]] at hrot
    rw [FreeMonoid.ext (by simpa using hrot.symm : (u * v).toList.drop k.1 ++
      (u * v).toList.take k.1 = (v * u).toList.drop (fwd k).1 ++ (v * u).toList.take (fwd k).1)]

private lemma sum_rot_eq_nsmul_of_comm {α R : Type*} [AddCommMonoid R]
    (c : FreeMonoid α → R) (hc : ∀ u v, c (u * v) = c (v * u)) (w : FreeMonoid α) :
    (∑ k : Fin w.toList.length,
      c (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1))) =
      w.toList.length • c w := by
  have hterm (k : Fin w.toList.length) :
      c (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1)) = c w := by
    have hrot : FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1) =
        FreeMonoid.ofList (w.toList.drop k.1) * FreeMonoid.ofList (w.toList.take k.1) :=
      FreeMonoid.ext (by simp)
    rw [hrot, hc, FreeMonoid.ext (by simp :
      (FreeMonoid.ofList (w.toList.take k.1) * FreeMonoid.ofList (w.toList.drop k.1)).toList =
        w.toList)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma coeff_mul_comm_of_sum_rot {α R : Type*} [AddCommMonoid R] [IsAddTorsionFree R]
    (c : FreeMonoid α → R)
    (hsym : ∀ w : FreeMonoid α,
      (∑ k : Fin w.toList.length,
        c (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1))) = w.toList.length • c w)
    (u v : FreeMonoid α) : c (u * v) = c (v * u) := by
  by_cases h0 : (u * v).toList.length = 0
  · obtain rfl : u = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by
      simp only [FreeMonoid.toList_mul, List.length_append] at h0; omega))
    obtain rfl : v = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by simpa using h0))
    rfl
  · have hns : (u * v).toList.length • c (u * v) = (u * v).toList.length • c (v * u) := by
      rw [← hsym (u * v), sum_rot_eq_mul_comm c u v, hsym (v * u),
        show (v * u).toList.length = (u * v).toList.length by
          simp [FreeMonoid.toList_mul, add_comm]]
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute h0 (AddCommute.all _ _) hns

namespace TauCeti.WordSeries

/-! ### 1. Left strike-off derivative, cyclic symmetrisation, and the Euler identity -/

section LeftStrikeAndCyclicSymm
variable {ι R : Type*}

private lemma coeff_finset_sum' [AddCommMonoid R] {α : Type*} (w : FreeMonoid ι) (s : Finset α)
    (f : α → WordSeries ι R) : coeff w (∑ a ∈ s, f a) = ∑ a ∈ s, coeff w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_nsmul' [AddCommMonoid R] (n : ℕ) (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (n • f) = n • coeff w f := by
  induction n with | zero => simp | succ n ih => simp [succ_nsmul, coeff_add, ih]

private lemma len_mul_of_mem {w : FreeMonoid ι} {p : FreeMonoid ι × FreeMonoid ι}
    (hp : p ∈ Finset.mulAntidiagonal w) :
    p.1.toList.length + p.2.toList.length = w.toList.length := by
  simpa only [FreeMonoid.toList_mul, List.length_append] using
    congrArg (fun v : FreeMonoid ι ↦ v.toList.length) (Finset.mem_mulAntidiagonal.mp hp)

private lemma coeff_mul_eq_sum_fin [Semiring R] (w : FreeMonoid ι) (f g : WordSeries ι R) :
    coeff w (f * g) = ∑ a : Fin (w.toList.length + 1),
      coeff (FreeMonoid.ofList (w.toList.take a.1)) f *
        coeff (FreeMonoid.ofList (w.toList.drop a.1)) g := by
  rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal, ← Fin.sum_univ_eq_sum_range]

private lemma mul_of_ne_one {u : FreeMonoid ι} {i : ι} : u * FreeMonoid.of i ≠ 1 := fun h ↦ by
  have := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) h; simp at this

private lemma coeff_one_sum_X_mul [Fintype ι] [Semiring R] (g : ι → WordSeries ι R) :
    coeff (1 : FreeMonoid ι) (∑ i : ι, X i * g i) = 0 := by
  classical
  rw [coeff_finset_sum']; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [coeff_mul]; exact Finset.sum_eq_zero fun p hp ↦ by
      have h1 := len_mul_of_mem hp; simp at h1; simp [coeff_X, FreeMonoid.ext h1.1]

private lemma coeff_one_sum_mul_X [Fintype ι] [Semiring R] (g : ι → WordSeries ι R) :
    coeff (1 : FreeMonoid ι) (∑ i : ι, g i * X i) = 0 := by
  classical
  rw [coeff_finset_sum']; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [coeff_mul]; exact Finset.sum_eq_zero fun p hp ↦ by
      have h1 := len_mul_of_mem hp; simp at h1; simp [coeff_X, FreeMonoid.ext h1.2]

section SemiringOps
variable [Semiring R]

/-- The left strike-off derivative `δ_i` on `WordSeries ι R`, stripping a leading letter `i`. -/
def leftStrikeDeriv (i : ι) : WordSeries ι R →ₗ[R] WordSeries ι R where
  toFun f := mk fun w ↦ coeff (FreeMonoid.of i * w) f
  map_add' _ _ := by ext w; simp
  map_smul' _ _ := by ext w; simp

theorem leftStrikeDeriv_def (i : ι) (f : WordSeries ι R) :
    leftStrikeDeriv i f = mk fun w ↦ coeff (FreeMonoid.of i * w) f := by rfl

@[simp] theorem coeff_leftStrikeDeriv (i : ι) (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (leftStrikeDeriv i f) = coeff (FreeMonoid.of i * w) f := by
  rw [leftStrikeDeriv_def, coeff_mk]

/-- Left strike-off derivative of a monomial whose word begins with `j`. -/
theorem leftStrikeDeriv_monomial_of_mul [DecidableEq ι] (i j : ι) (v : FreeMonoid ι) (r : R) :
    leftStrikeDeriv i (monomial (FreeMonoid.of j * v) r) =
      if j = i then monomial v r else 0 := by
  ext w; rw [coeff_leftStrikeDeriv, coeff_monomial]
  by_cases hj : j = i
  · subst hj
    have heq : (FreeMonoid.of j * w = FreeMonoid.of j * v) ↔ w = v := by
      simp only [FreeMonoid.ext_iff, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.singleton_append, List.cons.injEq, true_and]
    by_cases h : w = v <;> simp [coeff_monomial, heq, h]
  · have hne : FreeMonoid.of i * w ≠ FreeMonoid.of j * v := fun h ↦ by
      have hl := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq] at hl
      exact hj hl.1.symm
    simp [hj, hne]

/-- Left strike-off derivative of an arbitrary monomial `monomial u r`. -/
theorem leftStrikeDeriv_monomial [DecidableEq ι] (i : ι) (u : FreeMonoid ι) (r : R) :
    leftStrikeDeriv i (monomial u r) =
      match u.toList with
      | [] => 0
      | j :: l => if j = i then monomial (FreeMonoid.ofList l) r else 0 := by
  cases hl : u.toList with
  | nil => obtain rfl : u = 1 := FreeMonoid.ext hl; ext w; simp [coeff_monomial]
  | cons j l =>
    rw [FreeMonoid.ext (by simp [hl] : u.toList = (FreeMonoid.of j * FreeMonoid.ofList l).toList),
      leftStrikeDeriv_monomial_of_mul]

@[simp] theorem leftStrikeDeriv_C (i : ι) (r : R) :
    leftStrikeDeriv i (C r : WordSeries ι R) = 0 := by classical ext w; simp [coeff_C]

@[simp] theorem leftStrikeDeriv_one (i : ι) :
    leftStrikeDeriv i (1 : WordSeries ι R) = 0 := by
  simpa only [map_one] using leftStrikeDeriv_C (ι := ι) i (1 : R)

theorem leftStrikeDeriv_X [DecidableEq ι] (i j : ι) :
    leftStrikeDeriv i (X j : WordSeries ι R) = if j = i then 1 else 0 := by
  rw [X_eq_monomial, ← mul_one (FreeMonoid.of j), leftStrikeDeriv_monomial_of_mul,
    one_eq_monomial_one]

@[simp] theorem leftStrikeDeriv_X_self (i : ι) :
    leftStrikeDeriv i (X i : WordSeries ι R) = 1 := by
  classical rw [leftStrikeDeriv_X, ite_eq_left rfl]

theorem leftStrikeDeriv_X_of_ne {i j : ι} (hij : j ≠ i) :
    leftStrikeDeriv i (X j : WordSeries ι R) = 0 := by
  classical rw [leftStrikeDeriv_X, ite_eq_right hij]

/-- Left strike-off derivative satisfies the twisted Leibniz rule on products. -/
theorem leftStrikeDeriv_mul (i : ι) (f g : WordSeries ι R) :
    leftStrikeDeriv i (f * g) =
      C (constantCoeff f) * leftStrikeDeriv i g + leftStrikeDeriv i f * g := by
  ext w
  rw [coeff_add, coeff_C_mul, constantCoeff_apply, coeff_leftStrikeDeriv, coeff_leftStrikeDeriv,
    coeff_mul, coeff_mul, FreeMonoid.sum_mulAntidiagonal, FreeMonoid.sum_mulAntidiagonal,
    show (FreeMonoid.of i * w).toList = i :: w.toList by simp [FreeMonoid.toList_mul],
    List.length_cons, Finset.sum_range_succ', add_comm]
  congr 1; simp

@[simp] theorem leftStrikeDeriv_X_self_mul (i : ι) (f : WordSeries ι R) :
    leftStrikeDeriv i (X i * f) = f := by
  rw [leftStrikeDeriv_mul, constantCoeff_X, map_zero, zero_mul, zero_add,
    leftStrikeDeriv_X_self, one_mul]

/-- Left strike-off differentiation shifts the degree filtration down by one. -/
theorem leftStrikeDeriv_mem_filtration {i : ι} {n : ℕ} {f : WordSeries ι R}
    (hf : f ∈ filtration (n + 1)) : leftStrikeDeriv i f ∈ filtration n := by
  rw [mem_filtration] at hf ⊢; intro w hw; rw [coeff_leftStrikeDeriv]; exact hf _ (by simp; omega)

/-- **Left-factor expansion**: every word series over a finite alphabet decomposes as
`C (constantCoeff f) + ∑ i, X i * leftStrikeDeriv i f`. -/
theorem eq_C_add_sum_X_mul_leftStrikeDeriv [Fintype ι] (f : WordSeries ι R) :
    f = C (constantCoeff f) + ∑ i : ι, X i * leftStrikeDeriv i f := by
  classical
  ext w; rw [coeff_add, coeff_C, constantCoeff_apply]
  cases hl : w.toList with
  | nil =>
    obtain rfl : w = 1 := FreeMonoid.ext hl; rw [ite_eq_left rfl, coeff_one_sum_X_mul, add_zero]
  | cons j l =>
    have hw : w = FreeMonoid.of j * FreeMonoid.ofList l := FreeMonoid.ext (by simp [hl])
    have hwne : w ≠ 1 := fun h ↦ by
      have := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) h; simp [hl] at this
    rw [ite_eq_right hwne, zero_add, coeff_finset_sum', Finset.sum_eq_single j]
    · rw [hw, X_eq_monomial, coeff_monomial_mul, one_mul, coeff_leftStrikeDeriv]
    · intro i _ hij; rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases hp1 : p.1 = FreeMonoid.of i
      · exfalso; apply hij; have hp' := Finset.mem_mulAntidiagonal.mp hp; rw [hp1, hw] at hp'
        have hl' := congrArg FreeMonoid.toList hp'
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
          List.cons.injEq] at hl'
        exact hl'.1
      · simp [coeff_X, hp1]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- The cyclic symmetrisation operator `Σ_cyc` on `WordSeries ι R`. -/
def cyclicSymm : WordSeries ι R →ₗ[R] WordSeries ι R where
  toFun f := mk fun w ↦
    ∑ k : Fin w.toList.length,
      coeff (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1)) f
  map_add' _ _ := by ext w; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext w; simp only [RingHom.id_apply, coeff_mk, coeff_smul, smul_eq_mul, Finset.mul_sum]

theorem cyclicSymm_def (f : WordSeries ι R) :
    cyclicSymm f = mk fun w ↦
      ∑ k : Fin w.toList.length,
        coeff (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1)) f := by rfl

@[simp] theorem coeff_cyclicSymm (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (cyclicSymm f) =
      ∑ k : Fin w.toList.length,
        coeff (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1)) f := by
  rw [cyclicSymm_def, coeff_mk]

/-- Cyclic symmetrisation of a single monomial sums all cyclic rotations of its word. -/
theorem cyclicSymm_monomial (u : FreeMonoid ι) (r : R) :
    cyclicSymm (monomial u r) =
      ∑ k : Fin u.toList.length,
        monomial (FreeMonoid.ofList (u.toList.drop k.1 ++ u.toList.take k.1)) r := by
  classical
  ext w; rw [coeff_cyclicSymm, coeff_finset_sum']
  by_cases hlen : w.toList.length = u.toList.length
  · let fwd (k : Fin w.toList.length) : Fin u.toList.length :=
      ⟨if k.1 = 0 then 0 else u.toList.length - k.1, by split_ifs <;> omega⟩
    refine Finset.sum_nbij' fwd (fun k : Fin u.toList.length ↦
        (⟨if k.1 = 0 then 0 else u.toList.length - k.1, by split_ifs <;> omega⟩ :
          Fin w.toList.length)) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ by dsimp only [fwd]; split_ifs <;> ext <;> dsimp <;> omega)
      (fun k _ ↦ by dsimp only [fwd]; split_ifs <;> ext <;> dsimp <;> omega) fun k _ ↦ ?_
    rw [coeff_monomial, coeff_monomial]
    have hiff : (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1) = u) ↔
        (w = FreeMonoid.ofList (u.toList.drop (fwd k).1 ++ u.toList.take (fwd k).1)) := by
      simpa only [FreeMonoid.ext_iff, FreeMonoid.toList_ofList, ← hlen, fwd] using
        list_rot_eq_iff hlen k.2
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;>
      · intro k _; rw [coeff_monomial, ite_eq_right_iff]; intro h; exfalso; apply hlen
        have := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) h; simp at this; omega

@[simp] theorem cyclicSymm_C (r : R) : cyclicSymm (C r : WordSeries ι R) = 0 := by
  classical
  rw [show (C r : WordSeries ι R) = monomial 1 r by ext w; simp [coeff_C, coeff_monomial],
    cyclicSymm_monomial]; simp

@[simp] theorem cyclicSymm_one : cyclicSymm (1 : WordSeries ι R) = 0 := by
  simpa only [map_one] using cyclicSymm_C (ι := ι) (1 : R)

@[simp] theorem cyclicSymm_X (i : ι) : cyclicSymm (X i : WordSeries ι R) = X i := by
  rw [X_eq_monomial, cyclicSymm_monomial]
  have h1 : (FreeMonoid.of i).toList.length = 1 := by simp
  rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun k _ hk ↦ (hk (Fin.ext (by omega))).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

/-- Cyclic symmetrisation preserves every degree filtration ideal `filtration n`. -/
theorem cyclicSymm_mem_filtration {n : ℕ} {f : WordSeries ι R} (hf : f ∈ filtration n) :
    cyclicSymm f ∈ filtration n := by
  rw [mem_filtration] at hf ⊢; intro w hw; rw [coeff_cyclicSymm]
  exact Finset.sum_eq_zero fun k _ ↦ hf _ (by simp; omega)

/-- Cyclic invariance of coefficients of `cyclicSymm f`. -/
theorem coeff_cyclicSymm_mul_comm (f : WordSeries ι R) (u v : FreeMonoid ι) :
    coeff (u * v) (cyclicSymm f) = coeff (v * u) (cyclicSymm f) := by
  rw [coeff_cyclicSymm, coeff_cyclicSymm]; exact sum_rot_eq_mul_comm (coeff · f) u v

/-- Repeated cyclic symmetrisation multiplies the coefficient at `w` by `w.toList.length`. -/
theorem coeff_cyclicSymm_cyclicSymm (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (cyclicSymm (cyclicSymm f)) = w.toList.length • coeff w (cyclicSymm f) := by
  rw [coeff_cyclicSymm]
  have hconst : ∀ k : Fin w.toList.length,
      coeff (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1)) (cyclicSymm f) =
        coeff w (cyclicSymm f) := fun k ↦ by
    have hrot : FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1) =
        FreeMonoid.ofList (w.toList.drop k.1) * FreeMonoid.ofList (w.toList.take k.1) :=
      FreeMonoid.ext (by simp)
    rw [hrot, coeff_cyclicSymm_mul_comm f, FreeMonoid.ext (by simp :
      (FreeMonoid.ofList (w.toList.take k.1) * FreeMonoid.ofList (w.toList.drop k.1)).toList =
        w.toList)]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Exact identity relating `cyclicDeriv` and `leftStrikeDeriv ∘ cyclicSymm`:
`∂_i f = δ_i (Σ_cyc f)`. -/
theorem cyclicDeriv_eq_leftStrikeDeriv_cyclicSymm (i : ι) (f : WordSeries ι R) :
    cyclicDeriv i f = leftStrikeDeriv i (cyclicSymm f) := by
  ext w
  rw [coeff_cyclicDeriv, FreeMonoid.sum_mulAntidiagonal, coeff_leftStrikeDeriv, coeff_cyclicSymm,
    Fin.sum_univ_eq_sum_range fun k ↦
      coeff (FreeMonoid.ofList ((FreeMonoid.of i * w).toList.drop k ++
        (FreeMonoid.of i * w).toList.take k)) f,
    show (FreeMonoid.of i * w).toList = i :: w.toList by simp [FreeMonoid.toList_mul],
    List.length_cons, Finset.sum_range_succ, Finset.sum_range_succ']
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [List.take_succ_cons, List.drop_succ_cons,
      mul_assoc]
  · simp

/-- Cyclic derivative of `cyclicSymm (monomial u r)` equals `|u| • ∂_i (monomial u r)`. -/
theorem cyclicDeriv_cyclicSymm_monomial (i : ι) (u : FreeMonoid ι) (r : R) :
    cyclicDeriv i (cyclicSymm (monomial u r)) =
      u.toList.length • cyclicDeriv i (monomial u r) := by
  classical
  ext w
  rw [cyclicDeriv_eq_leftStrikeDeriv_cyclicSymm, coeff_leftStrikeDeriv,
    coeff_cyclicSymm_cyclicSymm, coeff_nsmul', cyclicDeriv_eq_leftStrikeDeriv_cyclicSymm,
    coeff_leftStrikeDeriv]
  by_cases hlen : (FreeMonoid.of i * w).toList.length = u.toList.length
  · rw [hlen]
  · rw [coeff_cyclicSymm, Finset.sum_eq_zero fun k _ ↦ ?_, nsmul_zero, nsmul_zero]
    rw [coeff_monomial, ite_eq_right_iff]; intro h; exfalso; apply hlen
    have hl := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) h
    simp only [List.length_append, List.length_drop, List.length_take] at hl
    have hk := k.2; omega

/-- Degree-`n` homogeneous projection `H_n : WordSeries ι R →ₗ[R] WordSeries ι R`. -/
def homogeneousPart (n : ℕ) : WordSeries ι R →ₗ[R] WordSeries ι R where
  toFun f := mk fun w ↦ if w.toList.length = n then coeff w f else 0
  map_add' _ _ := by ext w; simp only [coeff_mk, coeff_add]; split_ifs <;> simp
  map_smul' _ _ := by
    ext w; simp only [RingHom.id_apply, coeff_mk, coeff_smul, smul_eq_mul]
    split_ifs <;> simp

theorem homogeneousPart_def (n : ℕ) (f : WordSeries ι R) :
    homogeneousPart n f = mk fun w ↦ if w.toList.length = n then coeff w f else 0 := by rfl

@[simp] theorem coeff_homogeneousPart (n : ℕ) (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (homogeneousPart n f) = if w.toList.length = n then coeff w f else 0 := by
  rw [homogeneousPart_def, coeff_mk]

end SemiringOps

section CommSemiringSymm
variable [CommSemiring R]

/-- Cyclic symmetrisation commutes with `homogeneousPart`. -/
theorem cyclicSymm_homogeneousPart (n : ℕ) (f : WordSeries ι R) :
    cyclicSymm (homogeneousPart n f) = homogeneousPart n (cyclicSymm f) := by
  ext w; rw [coeff_cyclicSymm, coeff_homogeneousPart, coeff_cyclicSymm]
  by_cases hw : w.toList.length = n
  · rw [ite_eq_left hw]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_homogeneousPart, ite_eq_left (by simp; omega)]
  · rw [ite_eq_right hw]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [coeff_homogeneousPart, ite_eq_right (by simp; omega)]

/-- Repeated cyclic symmetrisation on a homogeneous series scales by its degree. -/
theorem cyclicSymm_cyclicSymm_homogeneousPart (n : ℕ) (f : WordSeries ι R) :
    cyclicSymm (cyclicSymm (homogeneousPart n f)) =
      n • cyclicSymm (homogeneousPart n f) := by
  ext w; rw [coeff_cyclicSymm_cyclicSymm, coeff_nsmul']
  by_cases hw : w.toList.length = n
  · rw [hw]
  · rw [coeff_cyclicSymm, Finset.sum_eq_zero fun k _ ↦ by
      rw [coeff_homogeneousPart, ite_eq_right (by simp; omega)], nsmul_zero, nsmul_zero]

/-- Cyclic derivative of `cyclicSymm (homogeneousPart n f)` scales by `n`. -/
theorem cyclicDeriv_cyclicSymm_homogeneousPart (i : ι) (n : ℕ) (f : WordSeries ι R) :
    cyclicDeriv i (cyclicSymm (homogeneousPart n f)) =
      n • cyclicDeriv i (homogeneousPart n f) := by
  rw [cyclicDeriv_eq_leftStrikeDeriv_cyclicSymm, cyclicSymm_cyclicSymm_homogeneousPart,
    map_nsmul, ← cyclicDeriv_eq_leftStrikeDeriv_cyclicSymm]

/-- Cyclic invariance of `cyclicSymm` on products: `Σ_cyc (f * g) = Σ_cyc (g * f)`. -/
theorem cyclicSymm_mul_comm (f g : WordSeries ι R) :
    cyclicSymm (f * g) = cyclicSymm (g * f) := by
  ext w; rw [coeff_cyclicSymm, coeff_cyclicSymm]
  by_cases hn : w.toList.length = 0
  · simp [hn]
  · have hpos : 0 < w.toList.length := Nat.pos_of_ne_zero hn
    let n := w.toList.length
    have hcoeff (A B : WordSeries ι R) (k : Fin n) :
        coeff (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1)) (A * B) =
          ∑ a : Fin (n + 1),
            coeff (FreeMonoid.ofList ((w.toList.drop k.1 ++ w.toList.take k.1).take a.1)) A *
            coeff (FreeMonoid.ofList ((w.toList.drop k.1 ++ w.toList.take k.1).drop a.1)) B := by
      have hlen1 :
          (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1)).toList.length + 1 =
            n + 1 := by simp [n]
      rw [coeff_mul_eq_sum_fin]
      exact Finset.sum_nbij' (Fin.cast hlen1) (Fin.cast hlen1.symm)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)
    simp_rw [hcoeff, Finset.sum_sigma']
    let fwd (s : Σ _ : Fin n, Fin (n + 1)) : Σ _ : Fin n, Fin (n + 1) :=
      ⟨⟨(s.1.1 + s.2.1) % n, Nat.mod_lt _ hpos⟩, ⟨n - s.2.1, by omega⟩⟩
    have hinv (s : Σ _ : Fin n, Fin (n + 1)) (_ : s ∈ Finset.univ) : fwd (fwd s) = s :=
      Sigma.ext (Fin.ext (by dsimp only [fwd]; rw [Nat.mod_add_mod, add_assoc,
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp s.2.2), Nat.add_mod_right,
        Nat.mod_eq_of_lt s.1.2]))
        (heq_of_eq (Fin.ext (by simp [fwd, Nat.sub_sub_self (Nat.lt_succ_iff.mp s.2.2)])))
    refine Finset.sum_nbij' fwd fwd (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      hinv hinv fun s _ ↦ ?_
    have hrot := list_rot_add w.toList s.1.1 s.2.1 s.1.2 (Nat.lt_succ_iff.mp s.2.2)
    have hdl : ((w.toList.drop s.1.1 ++ w.toList.take s.1.1).drop s.2.1).length = n - s.2.1 := by
      simp [n]
    dsimp only [fwd]; rw [← hrot, List.take_left' hdl, List.drop_left' hdl, mul_comm]

end CommSemiringSymm

section RingCommutators
variable [Ring R]
/-- Exact commutator decomposition of `|u| • monomial u r - cyclicSymm (monomial u r)`. -/
theorem nsmul_monomial_sub_cyclicSymm_eq_sum (u : FreeMonoid ι) (r : R) :
    u.toList.length • monomial u r - cyclicSymm (monomial u r) =
      ∑ k : Fin u.toList.length,
        (monomial (FreeMonoid.ofList (u.toList.take k.1)) r *
            monomial (FreeMonoid.ofList (u.toList.drop k.1)) 1 -
          monomial (FreeMonoid.ofList (u.toList.drop k.1)) 1 *
            monomial (FreeMonoid.ofList (u.toList.take k.1)) r) := by
  rw [cyclicSymm_monomial, show u.toList.length • monomial u r =
    ∑ _ : Fin u.toList.length, monomial u r by simp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [monomial_mul_monomial, mul_one, monomial_mul_monomial, one_mul,
    show FreeMonoid.ofList (u.toList.take k.1) * FreeMonoid.ofList (u.toList.drop k.1) = u from
      FreeMonoid.ext (by simp)]; rfl

/-- For every monomial, `|u| • monomial u r - cyclicSymm (monomial u r)` lies in `[A, A]`. -/
theorem nsmul_monomial_sub_cyclicSymm_mem_commutatorIdeal (u : FreeMonoid ι) (r : R) :
    u.toList.length • monomial u r - cyclicSymm (monomial u r) ∈
      TwoSidedIdeal.commutatorIdeal (WordSeries ι R) := by
  rw [nsmul_monomial_sub_cyclicSymm_eq_sum]
  exact sum_mem fun k _ ↦ TwoSidedIdeal.mul_sub_mul_mem_commutatorIdeal _ _
end RingCommutators

section CommRingCommutators
variable [CommRing R]
theorem cyclicSymm_commutator (f g : WordSeries ι R) : cyclicSymm (f * g - g * f) = 0 := by
  rw [map_sub, cyclicSymm_mul_comm, sub_self]

theorem nsmul_monomial_sub_cyclicSymm_mem_commutatorSpan (u : FreeMonoid ι) (r : R) :
    u.toList.length • monomial u r - cyclicSymm (monomial u r) ∈
      Submodule.span R {c : WordSeries ι R | ∃ a b : WordSeries ι R, c = a * b - b * a} := by
  rw [nsmul_monomial_sub_cyclicSymm_eq_sum]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨_, _, rfl⟩

/-- Over a finite alphabet, `n • homogeneousPart n f - cyclicSymm (homogeneousPart n f)`
lies in the `R`-linear span of commutators. -/
theorem nsmul_homogeneousPart_sub_cyclicSymm_mem_commutatorSpan [Finite ι] (n : ℕ)
    (f : WordSeries ι R) :
    n • homogeneousPart n f - cyclicSymm (homogeneousPart n f) ∈
      Submodule.span R {c : WordSeries ι R | ∃ a b : WordSeries ι R, c = a * b - b * a} := by
  classical cases nonempty_fintype ι
  have hsum : homogeneousPart n f = ∑ u ∈ wordsOfLength n, monomial u (coeff u f) := by
    ext w; rw [coeff_homogeneousPart, coeff_finset_sum']
    by_cases hw : w.toList.length = n
    · rw [ite_eq_left hw, Finset.sum_eq_single w
        (fun u _ hu ↦ by simp [coeff_monomial, Ne.symm hu])
        (fun h ↦ (h (mem_wordsOfLength.mpr hw)).elim), coeff_monomial, ite_eq_left rfl]
    · rw [ite_eq_right hw, Finset.sum_eq_zero fun u hu ↦ by
        simp [coeff_monomial, show w ≠ u from fun h ↦ hw (h ▸ mem_wordsOfLength.mp hu)]]
  rw [hsum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  rw [← mem_wordsOfLength.mp hu]; exact nsmul_monomial_sub_cyclicSymm_mem_commutatorSpan u _
end CommRingCommutators

section IsCyclicallySymmetricSec
variable [CommSemiring R]
/-- A word series `f` is cyclically symmetric if
`cyclicSymm (homogeneousPart n f) = n • homogeneousPart n f` for all `n`. -/
def IsCyclicallySymmetric (f : WordSeries ι R) : Prop :=
  ∀ n : ℕ, cyclicSymm (homogeneousPart n f) = n • homogeneousPart n f

theorem isCyclicallySymmetric_def (f : WordSeries ι R) :
    IsCyclicallySymmetric f =
      ∀ n : ℕ, cyclicSymm (homogeneousPart n f) = n • homogeneousPart n f := by rfl

theorem isCyclicallySymmetric_iff (f : WordSeries ι R) :
    IsCyclicallySymmetric f ↔
      ∀ n : ℕ, cyclicSymm (homogeneousPart n f) = n • homogeneousPart n f := Iff.rfl

/-- Coefficientwise characterization of `IsCyclicallySymmetric`. -/
theorem isCyclicallySymmetric_iff_coeff (f : WordSeries ι R) :
    IsCyclicallySymmetric f ↔
      ∀ w : FreeMonoid ι, coeff w (cyclicSymm f) = w.toList.length • coeff w f := by
  refine ⟨fun h w ↦ ?_, fun h n ↦ ?_⟩
  · have hn := congrArg (coeff w) (h w.toList.length)
    rwa [cyclicSymm_homogeneousPart, coeff_homogeneousPart, ite_eq_left rfl, coeff_nsmul',
      coeff_homogeneousPart, ite_eq_left rfl] at hn
  · ext w; rw [cyclicSymm_homogeneousPart, coeff_homogeneousPart, coeff_nsmul',
      coeff_homogeneousPart]
    by_cases hw : w.toList.length = n
    · rw [ite_eq_left hw, ite_eq_left hw, ← hw]; exact h w
    · rw [ite_eq_right hw, ite_eq_right hw, nsmul_zero]

/-- Series with cyclically invariant coefficients are cyclically symmetric. -/
theorem isCyclicallySymmetric_of_coeff_mul_comm {f : WordSeries ι R}
    (hcomm : ∀ u v : FreeMonoid ι, coeff (u * v) f = coeff (v * u) f) :
    IsCyclicallySymmetric f :=
  (isCyclicallySymmetric_iff_coeff f).mpr fun w ↦ by
    rw [coeff_cyclicSymm]; exact sum_rot_eq_nsmul_of_comm (coeff · f) hcomm w

/-- Over an additively torsion-free ring, cyclic symmetry equals cyclic invariance of coeffs. -/
theorem isCyclicallySymmetric_iff_coeff_mul_comm [IsAddTorsionFree R] (f : WordSeries ι R) :
    IsCyclicallySymmetric f ↔ ∀ u v : FreeMonoid ι, coeff (u * v) f = coeff (v * u) f :=
  ⟨fun hsym ↦ coeff_mul_comm_of_sum_rot (coeff · f) fun w ↦ by
      rw [← coeff_cyclicSymm]; exact (isCyclicallySymmetric_iff_coeff f).mp hsym w,
    isCyclicallySymmetric_of_coeff_mul_comm⟩

theorem isCyclicallySymmetric_cyclicSymm (f : WordSeries ι R) :
    IsCyclicallySymmetric (cyclicSymm f) := fun n ↦ by
  rw [← cyclicSymm_homogeneousPart]; exact cyclicSymm_cyclicSymm_homogeneousPart n f
end IsCyclicallySymmetricSec

section EulerIdentity
variable [Fintype ι] [Ring R]
private lemma coeff_sum_leftStrikeDeriv_mul_X (f : WordSeries ι R) (u : FreeMonoid ι) (k : ι) :
    coeff (u * FreeMonoid.of k) (∑ i : ι, leftStrikeDeriv i f * X i) =
      coeff (FreeMonoid.of k * u) f := by
  classical rw [coeff_finset_sum', Finset.sum_eq_single k]
  · rw [X_eq_monomial, coeff_mul_monomial, mul_one, coeff_leftStrikeDeriv]
  · intro i _ hik; rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases hp2 : p.2 = FreeMonoid.of i
    · exfalso; apply hik; have hp' := Finset.mem_mulAntidiagonal.mp hp; rw [hp2] at hp'
      have hlast := congrArg (List.getLast? ∘ FreeMonoid.toList) hp'
      simp only [Function.comp_apply, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ [])] at hlast
      exact Option.some.inj (by simpa using hlast)
    · simp [coeff_X, hp2]
  · exact fun hk ↦ (hk (Finset.mem_univ k)).elim

/-- **Noncommutative Euler identity characterization**:
`∑ i, (X i * δ_i f - δ_i f * X i) = 0 ↔ ∀ u v, coeff (u * v) f = coeff (v * u) f`. -/
theorem sum_X_mul_leftStrikeDeriv_sub_eq_zero_iff_coeff_mul_comm (f : WordSeries ι R) :
    (∑ i : ι, (X i * leftStrikeDeriv i f - leftStrikeDeriv i f * X i)) = 0 ↔
      ∀ u v : FreeMonoid ι, coeff (u * v) f = coeff (v * u) f := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]; refine ⟨fun h u v ↦ ?_, fun h ↦ ?_⟩
  · have hstep (x : FreeMonoid ι) (a : ι) :
        coeff (x * FreeMonoid.of a) f = coeff (FreeMonoid.of a * x) f := by
      have hex := congrArg (coeff (x * FreeMonoid.of a)) (eq_C_add_sum_X_mul_leftStrikeDeriv f)
      rw [coeff_add, coeff_C, ite_eq_right mul_of_ne_one, zero_add] at hex
      have hc := congrArg (coeff (x * FreeMonoid.of a)) h
      rwa [← hex, coeff_sum_leftStrikeDeriv_mul_X] at hc
    induction v using FreeMonoid.recOn with
    | ofList l => induction l generalizing u with
      | nil => simp
      | cons a l ih =>
        rw [FreeMonoid.ofList_cons, ← mul_assoc, ih (u * FreeMonoid.of a), ← mul_assoc, hstep,
          ← mul_assoc]
  · ext w; cases hl : w.toList using List.reverseRecOn with
    | nil =>
      obtain rfl : w = 1 := FreeMonoid.ext hl; rw [coeff_one_sum_X_mul, coeff_one_sum_mul_X]
    | append_singleton l a =>
      have hw : w = FreeMonoid.ofList l * FreeMonoid.of a := FreeMonoid.ext (by simp [hl])
      have hex := congrArg (coeff w) (eq_C_add_sum_X_mul_leftStrikeDeriv f)
      rw [coeff_add, coeff_C, ite_eq_right (hw ▸ mul_of_ne_one), zero_add] at hex
      rw [hw, coeff_sum_leftStrikeDeriv_mul_X, ← hw, ← hex, hw, h]

theorem sum_X_mul_leftStrikeDeriv_sub_eq_zero_of_coeff_mul_comm {f : WordSeries ι R}
    (hcomm : ∀ u v : FreeMonoid ι, coeff (u * v) f = coeff (v * u) f) :
    (∑ i : ι, (X i * leftStrikeDeriv i f - leftStrikeDeriv i f * X i)) = 0 :=
  (sum_X_mul_leftStrikeDeriv_sub_eq_zero_iff_coeff_mul_comm f).mpr hcomm
end EulerIdentity

section EulerIdentityCommRing
variable [Fintype ι] [CommRing R]
/-- **Noncommutative Euler identity** for cyclically symmetric series over torsion-free rings. -/
theorem sum_X_mul_leftStrikeDeriv_sub_eq_zero_of_isCyclicallySymmetric [IsAddTorsionFree R]
    {f : WordSeries ι R} (hsym : IsCyclicallySymmetric f) :
    (∑ i : ι, (X i * leftStrikeDeriv i f - leftStrikeDeriv i f * X i)) = 0 :=
  (sum_X_mul_leftStrikeDeriv_sub_eq_zero_iff_coeff_mul_comm f).mpr
    ((isCyclicallySymmetric_iff_coeff_mul_comm f).mp hsym)
end EulerIdentityCommRing

end LeftStrikeAndCyclicSymm
end TauCeti.WordSeries

namespace FreeAlgebra

section CyclicSymmOps

/-- Left strike-off derivative on `FreeAlgebra R ι`. -/
def leftStrikeDeriv (R : Type*) {ι : Type*} [CommSemiring R] (i : ι) :
    FreeAlgebra R ι →ₗ[R] FreeAlgebra R ι := by
  classical exact (basisFreeMonoid R ι).constr R fun u ↦ match u.toList with
    | [] => 0
    | j :: l => if j = i then basisFreeMonoid R ι (FreeMonoid.ofList l) else 0

theorem leftStrikeDeriv_def (R : Type*) {ι : Type*} [CommSemiring R] [DecidableEq ι] (i : ι) :
    leftStrikeDeriv R i = (basisFreeMonoid R ι).constr R fun u ↦
      match u.toList with
      | [] => 0
      | j :: l => if j = i then basisFreeMonoid R ι (FreeMonoid.ofList l) else 0 := by
  classical dsimp only [leftStrikeDeriv]; refine congrArg _ (funext fun u ↦ ?_)
  cases u.toList with | nil => rfl | cons j l => by_cases h : j = i <;> simp [h]

theorem leftStrikeDeriv_basisFreeMonoid {R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (i : ι) (u : FreeMonoid ι) :
    leftStrikeDeriv R i (basisFreeMonoid R ι u) = match u.toList with
      | [] => 0
      | j :: l => if j = i then basisFreeMonoid R ι (FreeMonoid.ofList l) else 0 := by
  rw [leftStrikeDeriv_def, Module.Basis.constr_basis]

@[simp] theorem coeff_leftStrikeDeriv {R ι : Type*} [CommSemiring R] (i : ι)
    (p : FreeAlgebra R ι) (w : FreeMonoid ι) :
    coeff R w (leftStrikeDeriv R i p) = coeff R (FreeMonoid.of i * w) p := by
  classical
  refine LinearMap.congr_fun
    (f := (coeff R w).comp (leftStrikeDeriv R i))
    (g := coeff R (FreeMonoid.of i * w))
    ((basisFreeMonoid R ι).ext fun u ↦ ?_) p
  simp only [LinearMap.comp_apply, leftStrikeDeriv_basisFreeMonoid]
  cases hl : u.toList with
  | nil =>
    have hu : u = 1 := FreeMonoid.ext hl
    have hne : FreeMonoid.of i * w ≠ 1 := fun h ↦ by
      have := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) h; simp at this
    rw [map_zero, hu, coeff_basisFreeMonoid_of_ne (Ne.symm hne)]
  | cons j l =>
    dsimp only
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, coeff_basisFreeMonoid, coeff_basisFreeMonoid]
      simp [FreeMonoid.toList_mul, FreeMonoid.toList_of, hl]
    · rw [ite_eq_right hji, map_zero, coeff_basisFreeMonoid, eq_comm, ite_eq_right_iff]
      intro h
      rw [hl, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at h
      exact absurd (List.cons.inj h).1 hji

/-- Cyclic symmetrisation operator on `FreeAlgebra R ι`. -/
def cyclicSymm (R : Type*) {ι : Type*} [CommSemiring R] :
    FreeAlgebra R ι →ₗ[R] FreeAlgebra R ι :=
  (basisFreeMonoid R ι).constr R fun u ↦ ∑ k : Fin u.toList.length,
    basisFreeMonoid R ι (FreeMonoid.ofList (u.toList.drop k.1 ++ u.toList.take k.1))

theorem cyclicSymm_def (R : Type*) {ι : Type*} [CommSemiring R] :
    cyclicSymm R (ι := ι) = (basisFreeMonoid R ι).constr R fun u ↦
      ∑ k : Fin u.toList.length, basisFreeMonoid R ι
        (FreeMonoid.ofList (u.toList.drop k.1 ++ u.toList.take k.1)) := by rfl

theorem cyclicSymm_basisFreeMonoid {R ι : Type*} [CommSemiring R] (u : FreeMonoid ι) :
    cyclicSymm R (basisFreeMonoid R ι u) = ∑ k : Fin u.toList.length,
      basisFreeMonoid R ι
        (FreeMonoid.ofList (u.toList.drop k.1 ++ u.toList.take k.1)) := by
  rw [cyclicSymm_def, Module.Basis.constr_basis]

@[simp] theorem coeff_cyclicSymm {R ι : Type*} [CommSemiring R]
    (p : FreeAlgebra R ι) (w : FreeMonoid ι) :
    coeff R w (cyclicSymm R p) =
      ∑ k : Fin w.toList.length,
        coeff R (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1)) p := by
  classical
  have h : (coeff R w).comp (cyclicSymm R) = ∑ k : Fin w.toList.length,
      coeff R (FreeMonoid.ofList (w.toList.drop k.1 ++ w.toList.take k.1)) := by
    refine (basisFreeMonoid R ι).ext fun u ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
      cyclicSymm_basisFreeMonoid, map_sum, coeff_basisFreeMonoid]
    by_cases hlen : w.toList.length = u.toList.length
    · let fwd (k : Fin u.toList.length) : Fin w.toList.length :=
        ⟨if k.1 = 0 then 0 else u.toList.length - k.1, by split_ifs <;> omega⟩
      refine Finset.sum_nbij' fwd (fun k : Fin w.toList.length ↦
          (⟨if k.1 = 0 then 0 else u.toList.length - k.1, by split_ifs <;> omega⟩ :
            Fin u.toList.length)) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun k _ ↦ by dsimp only [fwd]; split_ifs <;> ext <;> dsimp <;> omega)
        (fun k _ ↦ by dsimp only [fwd]; split_ifs <;> ext <;> dsimp <;> omega) fun k _ ↦ ?_
      have hiff : (u.toList.drop k.1 ++ u.toList.take k.1 = w.toList) ↔
          (u.toList = w.toList.drop (fwd k).1 ++ w.toList.take (fwd k).1) := by
        simpa only [fwd] using list_rot_eq_iff hlen.symm k.2
      exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;>
        · intro k _; simp only [ite_eq_right_iff]
          intro h1; exfalso; apply hlen
          have := congrArg List.length h1; simp at this; omega
  simpa [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply] using
    LinearMap.congr_fun h p

/-- Cyclic invariance of coefficients of `cyclicSymm R p`. -/
theorem coeff_cyclicSymm_mul_comm {R ι : Type*} [CommSemiring R] (p : FreeAlgebra R ι)
    (u v : FreeMonoid ι) :
    coeff R (u * v) (cyclicSymm R p) = coeff R (v * u) (cyclicSymm R p) := by
  rw [coeff_cyclicSymm, coeff_cyclicSymm]
  exact sum_rot_eq_mul_comm (fun w ↦ coeff R w p) u v

/-- Cyclic symmetry predicate on `FreeAlgebra R ι`. -/
def IsCyclicallySymmetric {R ι : Type*} [CommSemiring R] (p : FreeAlgebra R ι) : Prop :=
  ∀ w : FreeMonoid ι,
    coeff R w (cyclicSymm R p) = w.toList.length • coeff R w p

theorem isCyclicallySymmetric_def {R ι : Type*} [CommSemiring R] (p : FreeAlgebra R ι) :
    IsCyclicallySymmetric p = ∀ w : FreeMonoid ι,
      coeff R w (cyclicSymm R p) =
        w.toList.length • coeff R w p := by rfl

theorem isCyclicallySymmetric_iff {R ι : Type*} [CommSemiring R] (p : FreeAlgebra R ι) :
    IsCyclicallySymmetric p ↔ ∀ w : FreeMonoid ι,
      coeff R w (cyclicSymm R p) =
        w.toList.length • coeff R w p := Iff.rfl

/-- Over an additively torsion-free commutative semiring, `FreeAlgebra` cyclic symmetry equals
cyclic invariance of word coefficients. -/
theorem isCyclicallySymmetric_iff_coeff_mul_comm {R ι : Type*} [CommSemiring R]
    [IsAddTorsionFree R] (p : FreeAlgebra R ι) :
    IsCyclicallySymmetric p ↔ ∀ u v : FreeMonoid ι, coeff R (u * v) p = coeff R (v * u) p :=
  ⟨fun hsym ↦ coeff_mul_comm_of_sum_rot (fun w ↦ coeff R w p) (fun w ↦ by
      rw [← coeff_cyclicSymm]; exact hsym w),
    fun hcomm w ↦ by rw [coeff_cyclicSymm]; exact sum_rot_eq_nsmul_of_comm _ hcomm w⟩

private lemma coeff_one_sum_ι_mul_leftStrikeDeriv {R ι : Type*} [Fintype ι] [CommSemiring R]
    (p : FreeAlgebra R ι) :
    coeff R (1 : FreeMonoid ι) (∑ i : ι, FreeAlgebra.ι R i * leftStrikeDeriv R i p) = 0 := by
  classical
  let φ : FreeAlgebra R ι →ₗ[R] FreeAlgebra R ι :=
    ∑ i : ι, (LinearMap.mulLeft R (FreeAlgebra.ι R i)).comp (leftStrikeDeriv R i)
  have h : (coeff R (1 : FreeMonoid ι)).comp φ = 0 := by
    refine (basisFreeMonoid R ι).ext fun u ↦ ?_
    simp only [φ, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.mulLeft_apply, leftStrikeDeriv_basisFreeMonoid, LinearMap.zero_apply]
    cases hl : u.toList with
    | nil => simp
    | cons j l =>
      dsimp only
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right hij.symm, mul_zero])
        (fun h ↦ (h (Finset.mem_univ j)).elim), ite_eq_left rfl, TauCeti.basisFreeMonoid_apply,
        ← FreeMonoid.toList_ofList l, ← List.prod_cons, ← List.map_cons, ← hl,
        ← TauCeti.basisFreeMonoid_apply, coeff_basisFreeMonoid]
      simp [hl]
  simpa [φ, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply] using
    LinearMap.congr_fun h p

private lemma coeff_ne_one_sum_ι_mul_leftStrikeDeriv {R ι : Type*} [Fintype ι] [CommSemiring R]
    (p : FreeAlgebra R ι) {w : FreeMonoid ι} (hw : w ≠ 1) :
    coeff R w (∑ i : ι, FreeAlgebra.ι R i * leftStrikeDeriv R i p) = coeff R w p := by
  classical
  let φ : FreeAlgebra R ι →ₗ[R] FreeAlgebra R ι :=
    ∑ i : ι, (LinearMap.mulLeft R (FreeAlgebra.ι R i)).comp (leftStrikeDeriv R i)
  have h : (coeff R w).comp φ = coeff R w := by
    refine (basisFreeMonoid R ι).ext fun u ↦ ?_
    simp only [φ, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.mulLeft_apply, leftStrikeDeriv_basisFreeMonoid]
    cases hl : u.toList with
    | nil =>
      have hu : u = 1 := FreeMonoid.ext hl
      simpa [hu] using (coeff_basisFreeMonoid_of_ne (R := R) (Ne.symm hw)).symm
    | cons j l =>
      dsimp only
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right hij.symm, mul_zero])
        (fun h ↦ (h (Finset.mem_univ j)).elim), ite_eq_left rfl, TauCeti.basisFreeMonoid_apply,
        ← FreeMonoid.toList_ofList l, ← List.prod_cons, ← List.map_cons, ← hl,
        ← TauCeti.basisFreeMonoid_apply]
  simpa [φ, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply] using
    LinearMap.congr_fun h p

private lemma coeff_one_sum_leftStrikeDeriv_mul_ι {R ι : Type*} [Fintype ι] [CommSemiring R]
    (p : FreeAlgebra R ι) :
    coeff R (1 : FreeMonoid ι) (∑ i : ι, leftStrikeDeriv R i p * FreeAlgebra.ι R i) = 0 := by
  classical
  let φ : FreeAlgebra R ι →ₗ[R] FreeAlgebra R ι :=
    ∑ i : ι, (LinearMap.mulRight R (FreeAlgebra.ι R i)).comp (leftStrikeDeriv R i)
  have h : (coeff R (1 : FreeMonoid ι)).comp φ = 0 := by
    refine (basisFreeMonoid R ι).ext fun u ↦ ?_
    simp only [φ, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.mulRight_apply, leftStrikeDeriv_basisFreeMonoid, LinearMap.zero_apply]
    cases hl : u.toList with
    | nil => simp
    | cons j l =>
      dsimp only
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right hij.symm, zero_mul])
        (fun h ↦ (h (Finset.mem_univ j)).elim), ite_eq_left rfl,
        show basisFreeMonoid R ι (FreeMonoid.ofList l) * FreeAlgebra.ι R j =
          basisFreeMonoid R ι (FreeMonoid.ofList (l ++ [j])) by
          simp [TauCeti.basisFreeMonoid_apply], coeff_basisFreeMonoid]
      simp
  simpa [φ, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply] using
    LinearMap.congr_fun h p

private lemma coeff_mul_of_sum_leftStrikeDeriv_mul_ι {R ι : Type*} [Fintype ι] [CommSemiring R]
    (p : FreeAlgebra R ι) (u : FreeMonoid ι) (a : ι) :
    coeff R (u * FreeMonoid.of a) (∑ i : ι, leftStrikeDeriv R i p * FreeAlgebra.ι R i) =
      coeff R (FreeMonoid.of a * u) p := by
  classical
  let φ : FreeAlgebra R ι →ₗ[R] FreeAlgebra R ι :=
    ∑ i : ι, (LinearMap.mulRight R (FreeAlgebra.ι R i)).comp (leftStrikeDeriv R i)
  have h : (coeff R (u * FreeMonoid.of a)).comp φ = coeff R (FreeMonoid.of a * u) := by
    refine (basisFreeMonoid R ι).ext fun v ↦ ?_
    simp only [φ, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.mulRight_apply, leftStrikeDeriv_basisFreeMonoid]
    cases hl : v.toList with
    | nil =>
      have hv : v = 1 := FreeMonoid.ext hl
      have hne : FreeMonoid.of a * u ≠ 1 := fun h1 ↦ by
        have := congrArg (fun x : FreeMonoid ι ↦ x.toList.length) h1; simp at this
      rw [Finset.sum_eq_zero (fun _ _ ↦ by simp), map_zero, hv,
        coeff_basisFreeMonoid_of_ne (Ne.symm hne)]
    | cons j l =>
      dsimp only
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [ite_eq_right hij.symm, zero_mul])
        (fun h ↦ (h (Finset.mem_univ j)).elim), ite_eq_left rfl,
        show basisFreeMonoid R ι (FreeMonoid.ofList l) * FreeAlgebra.ι R j =
          basisFreeMonoid R ι (FreeMonoid.ofList (l ++ [j])) by
          simp [TauCeti.basisFreeMonoid_apply], coeff_basisFreeMonoid, coeff_basisFreeMonoid]
      simp [FreeMonoid.toList_mul, FreeMonoid.toList_of, hl, and_comm]
  simpa [φ, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply] using
    LinearMap.congr_fun h p

/-- **Euler identity on `FreeAlgebra R ι` (commuting-coefficient form)**. -/
theorem sum_ι_mul_leftStrikeDeriv_sub_eq_zero_iff_coeff_mul_comm {R ι : Type*} [Fintype ι]
    [CommRing R] (p : FreeAlgebra R ι) :
    (∑ i : ι, (FreeAlgebra.ι R i * leftStrikeDeriv R i p -
        leftStrikeDeriv R i p * FreeAlgebra.ι R i)) = 0 ↔
      ∀ u v : FreeMonoid ι, coeff R (u * v) p = coeff R (v * u) p := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine ⟨fun h u v ↦ ?_, fun h ↦ ?_⟩
  · have hstep (x : FreeMonoid ι) (a : ι) :
        coeff R (x * FreeMonoid.of a) p = coeff R (FreeMonoid.of a * x) p := by
      have hne : x * FreeMonoid.of a ≠ 1 := fun h1 ↦ by
        have := congrArg (fun y : FreeMonoid ι ↦ y.toList.length) h1; simp at this
      have hc := congrArg (coeff R (x * FreeMonoid.of a)) h
      rwa [coeff_ne_one_sum_ι_mul_leftStrikeDeriv p hne,
        coeff_mul_of_sum_leftStrikeDeriv_mul_ι] at hc
    induction v using FreeMonoid.recOn with
    | ofList l => induction l generalizing u with
      | nil => simp
      | cons a l ih =>
        rw [FreeMonoid.ofList_cons, ← mul_assoc, ih (u * FreeMonoid.of a), ← mul_assoc, hstep,
          ← mul_assoc]
  · refine ext_coeff fun w ↦ ?_
    cases hl : w.toList using List.reverseRecOn with
    | nil =>
      obtain rfl : w = 1 := FreeMonoid.ext hl
      rw [coeff_one_sum_ι_mul_leftStrikeDeriv, coeff_one_sum_leftStrikeDeriv_mul_ι]
    | append_singleton l a =>
      have hw : w = FreeMonoid.ofList l * FreeMonoid.of a := FreeMonoid.ext (by simp [hl])
      have hne : w ≠ 1 := fun h1 ↦ by
        have := congrArg (fun y : FreeMonoid ι ↦ y.toList.length) h1; simp [hl] at this
      rw [coeff_ne_one_sum_ι_mul_leftStrikeDeriv p hne, hw,
        coeff_mul_of_sum_leftStrikeDeriv_mul_ι, h]

/-- **Euler identity on `FreeAlgebra R ι` for cyclically symmetric polynomials**. -/
theorem sum_ι_mul_leftStrikeDeriv_sub_eq_zero_of_isCyclicallySymmetric {R ι : Type*}
    [Fintype ι] [CommRing R] [IsAddTorsionFree R] {p : FreeAlgebra R ι}
    (hsym : IsCyclicallySymmetric p) :
    (∑ i : ι, (FreeAlgebra.ι R i * leftStrikeDeriv R i p -
        leftStrikeDeriv R i p * FreeAlgebra.ι R i)) = 0 :=
  (sum_ι_mul_leftStrikeDeriv_sub_eq_zero_iff_coeff_mul_comm p).mpr
    ((isCyclicallySymmetric_iff_coeff_mul_comm p).mp hsym)

end CyclicSymmOps
end FreeAlgebra
