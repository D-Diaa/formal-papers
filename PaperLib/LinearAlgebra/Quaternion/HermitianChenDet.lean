module

public import PaperLib.LinearAlgebra.Quaternion.ChenDeterminant
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Order.WithBot

/-!
# Chen's Determinant for Hermitian Quaternionic Matrices

Following L. Chen (*Acta Math. Sinica (N.S.)* 7 (1991), 171–180; *Sci. China Ser. A* 34 (1991),
528–540), for any Hermitian quaternionic matrix `H : Matrix α α ℍ[ℝ]`, Chen's normal-form cycle
determinant `H.chenDet` is self-adjoint, hence real and central in `ℍ[ℝ]` (coinciding on Hermitian
matrices with E. H. Moore's determinant). Its real part admits a signed product expansion over
real parts of normal-cycle products, making `H.chenDet` invariant under arbitrary bijective
simultaneous reindexing `H.submatrix e e`. Moreover, whenever the principal submatrix away from the
maximum index `m` is Hermitian and row `m` duplicates another row `r ≠ m` (column `m` remaining
arbitrary), `X.chenDet = 0`, whence `H.chenDet = 0` for any Hermitian matrix with duplicate rows or
columns.

## Main declarations

* `Matrix.IsHermitian.star_chenDet`, `Matrix.IsHermitian.chenDet_eq_re`,
  `Matrix.IsHermitian.commute_chenDet`.
* `Matrix.IsHermitian.re_chenDet_eq_sum`, `Matrix.IsHermitian.chenDet_submatrix_equiv`,
  `Matrix.IsHermitian.chenDet_submatrix_perm`.
* `Matrix.chenDet_eq_zero_of_row_max_eq_of_isHermitian`,
  `Matrix.chenDet_eq_zero_of_row_last_eq_of_isHermitian`,
  `Matrix.IsHermitian.chenDet_eq_zero_of_row_eq`,
  `Matrix.IsHermitian.chenDet_eq_zero_of_col_eq`.
-/

public section
open scoped Matrix Quaternion
namespace Matrix

section Helpers
private lemma sum_congr_any {A M : Type*} {inst1 inst2 : Fintype A} [AddCommMonoid M]
    {f g : A → M} (h : ∀ x, f x = g x) :
    @Finset.sum A M _ (@Finset.univ A inst1) f = @Finset.sum A M _ (@Finset.univ A inst2) g := by
  obtain rfl := Subsingleton.elim inst1 inst2; exact Fintype.sum_congr f g h

private lemma chenDet_congr_fintype {γ R : Type*} {inst1 inst2 : Fintype γ} [LinearOrder γ]
    [Ring R] (A : Matrix γ γ R) :
    @Matrix.chenDet γ inst1 _ R _ A = @Matrix.chenDet γ inst2 _ R _ A := by
  cases Subsingleton.elim inst1 inst2; rfl

private lemma perm_sign_congr {γ : Type*} [Fintype γ] (d1 d2 : DecidableEq γ) (τ : Equiv.Perm γ) :
    @Equiv.Perm.sign γ d1 _ τ = @Equiv.Perm.sign γ d2 _ τ := by
  cases Subsingleton.elim d1 d2; rfl

private lemma quat_re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

private lemma quat_re_mul_coe (a : ℍ[ℝ]) (r : ℝ) : (a * (r : ℍ[ℝ])).re = a.re * r := by
  rw [Quaternion.mul_coe_eq_smul, Quaternion.re_smul, smul_eq_mul, mul_comm]

private lemma quat_re_coe_mul (r : ℝ) (a : ℍ[ℝ]) : ((r : ℍ[ℝ]) * a).re = r * a.re := by
  rw [Quaternion.coe_mul_eq_smul, Quaternion.re_smul, smul_eq_mul]

private lemma re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [Finset.sum_cons, ih]

private lemma zipWith_submatrix_map {α β R : Type*} (A : Matrix α α R) (f : β → α) :
    ∀ (u : β) (l : List β) (v : β),
      List.zipWith (fun i j ↦ A (f i) (f j)) (u :: l) (l ++ [v]) =
        List.zipWith (fun i j ↦ A i j) (f u :: l.map f) (l.map f ++ [f v])
  | _, [], _ => rfl
  | _, a :: l, v => by simp [zipWith_submatrix_map A f a l v]

private lemma zipWith_append_single {α R : Type*} (A : Matrix α α R) [Ring R] :
    ∀ (u : α) (xs : List α) (x a : α),
      (List.zipWith (fun i j ↦ A i j) (u :: xs) (xs ++ [x])).prod * A x a =
        (List.zipWith (fun i j ↦ A i j) (u :: (xs ++ [x])) ((xs ++ [x]) ++ [a])).prod
  | _, [], _, _ => by simp
  | u, y :: ys, x, a => by
    simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons, mul_assoc]
    exact congrArg (A u y * ·) (zipWith_append_single A y ys x a)

private lemma star_zipWith_hermitian {α : Type*} {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) :
    ∀ (a : α) (l : List α) (b : α),
      star (List.zipWith (fun i j ↦ H i j) (a :: l) (l ++ [b])).prod =
        (List.zipWith (fun i j ↦ H i j) (b :: l.reverse) (l.reverse ++ [a])).prod
  | a, [], b => by simp [hH.apply b a]
  | a, x :: xs, b => by
    simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons, star_mul,
      star_zipWith_hermitian hH x xs b, hH.apply x a, List.reverse_cons]
    exact zipWith_append_single H b xs.reverse x a

private lemma list_map_prod_eq_finset_prod {α M : Type*} [CommMonoid M] [DecidableEq α]
    (f : α → M) : ∀ {L : List α}, L.Nodup → (L.map f).prod = ∏ x ∈ L.toFinset, f x
  | [], _ => by simp
  | _ :: _, h => by
    rw [List.nodup_cons] at h; simp [List.toFinset_cons,
      Finset.prod_insert (List.mem_toFinset.not.mpr h.1), list_map_prod_eq_finset_prod f h.2]
end Helpers

section NodupListExpansion
@[ext] private structure NodupList (γ : Type*) where
  val : List γ
  nodup : val.Nodup

private noncomputable def toNodupList {α γ : Type*} [Fintype α] [Fintype γ]
    (_ : Fintype.card γ < Fintype.card α) :
    (Σ k : Fin (Fintype.card α), {f : Fin k.1 → γ // Function.Injective f}) → NodupList γ
  | ⟨_, f⟩ => ⟨List.ofFn f.1, List.nodup_ofFn.mpr f.2⟩

private lemma bijective_toNodupList {α γ : Type*} [Fintype α] [Fintype γ]
    (hcard : Fintype.card γ < Fintype.card α) :
    Function.Bijective (toNodupList (α := α) (γ := γ) hcard) := by
  refine ⟨fun ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ h ↦ ?_, fun ⟨l, hnd⟩ ↦ ?_⟩
  · obtain rfl : k₁ = k₂ := Fin.ext (by
      simpa [toNodupList] using congrArg (List.length ∘ NodupList.val) h)
    exact congrArg (Sigma.mk k₁) (Subtype.ext (funext fun i ↦ by
      simpa [toNodupList] using congrArg (fun x : NodupList γ ↦ x.val[i.1]?) h))
  · exact ⟨⟨⟨l.length, lt_of_le_of_lt hnd.length_le_card hcard⟩,
      ⟨fun i ↦ l[i.1], fun _ _ hij ↦ Fin.ext (hnd.getElem_inj_iff.mp hij)⟩⟩,
      NodupList.ext List.ofFn_getElem⟩

private noncomputable instance instFintypeNodupList (γ : Type*) [Fintype γ] :
    Fintype (NodupList γ) := by
  classical
  exact Fintype.ofBijective (toNodupList (α := Option γ) (γ := γ) (by simp))
    (bijective_toNodupList (α := Option γ) (γ := γ) (by simp))

private lemma chenDet_eq_nodupList_expansion {α : Type*} [Fintype α] [LinearOrder α]
    {R : Type*} [Ring R] {m : α} (hm : ∀ x : α, x ≤ m) (A : Matrix α α R) :
    A.chenDet = ∑ l : NodupList {x : α // x ≠ m},
      ((-1 : ℤ) ^ l.val.length) • ((List.zipWith (fun i j ↦ A i j) (m :: l.val.map Subtype.val)
        (l.val.map Subtype.val ++ [m])).prod *
        (A.submatrix (Subtype.val : {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1} → α)
          Subtype.val).chenDet) := by
  have hcard : Fintype.card {x : α // x ≠ m} < Fintype.card α :=
    Fintype.card_lt_of_injective_of_notMem (Subtype.val : {x : α // x ≠ m} → α)
      Subtype.val_injective (fun ⟨⟨_, h⟩, heq⟩ ↦ h heq)
  rw [chenDet_eq_max_expansion hm A, ← Fintype.sum_bijective (toNodupList (α := α) hcard)
    (bijective_toNodupList (α := α) hcard) _ _ (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  let eo : {x : α // x ≠ m ∧ ∀ i : Fin k.1, x ≠ (f.1 i).1} ≃o
      {x : α // x ≠ m ∧ ∀ y ∈ List.ofFn f.1, x ≠ y.1} :=
    { toFun := fun x ↦ ⟨x.1, x.2.1, fun y hy ↦ by
        rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩; exact x.2.2 i⟩
      invFun := fun x ↦ ⟨x.1, x.2.1, fun i ↦ x.2.2 (f.1 i) (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hlist : (List.ofFn f.1).map Subtype.val = List.ofFn fun i : Fin k.1 ↦ (f.1 i).1 := by
    simp [List.map_ofFn, Function.comp_def]
  have hsub := chenDet_submatrix_orderIso eo
    (A.submatrix (Subtype.val : {x : α // x ≠ m ∧ ∀ y ∈ List.ofFn f.1, x ≠ y.1} → α) Subtype.val)
  have hcomp : (Subtype.val : {x : α // x ≠ m ∧ ∀ y ∈ List.ofFn f.1, x ≠ y.1} → α) ∘ ⇑eo =
      Subtype.val := rfl
  rw [Matrix.submatrix_submatrix, hcomp] at hsub
  simp only [toNodupList, List.length_ofFn, hlist]; exact congrArg _ (congrArg _ hsub)
end NodupListExpansion

section HermitianReality
private lemma star_chenDet_of_card_le : ∀ n : ℕ,
    ∀ {α : Type*} [Fintype α] [LinearOrder α], Fintype.card α ≤ n →
      ∀ {H : Matrix α α ℍ[ℝ]}, H.IsHermitian → star H.chenDet = H.chenDet := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α _ _ hcard H hH; by_cases hα : (Finset.univ : Finset α).Nonempty
    · let m := Finset.univ.max' hα
      have hm : ∀ x : α, x ≤ m := fun x ↦ Finset.le_max' _ x (Finset.mem_univ x)
      rw [chenDet_eq_nodupList_expansion hm H, star_sum]
      refine Fintype.sum_equiv
        { toFun := fun l ↦ ⟨l.val.reverse, List.nodup_reverse.mpr l.nodup⟩
          invFun := fun l ↦ ⟨l.val.reverse, List.nodup_reverse.mpr l.nodup⟩
          left_inv := fun l ↦ NodupList.ext (List.reverse_reverse l.val)
          right_inv := fun l ↦ NodupList.ext (List.reverse_reverse l.val) } _ _ fun l ↦ ?_
      let U := {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1}
      let U' := {x : α // x ≠ m ∧ ∀ y ∈ l.val.reverse, x ≠ y.1}
      let H_U : Matrix U U ℍ[ℝ] := H.submatrix Subtype.val Subtype.val
      have hcard_U : Fintype.card U < Fintype.card α :=
        Fintype.card_lt_of_injective_of_notMem (Subtype.val : U → α) Subtype.val_injective
          (fun ⟨⟨_, hx⟩, heq⟩ ↦ hx.1 heq)
      have hstar_U : star H_U.chenDet = H_U.chenDet :=
        ih (Fintype.card U) (lt_of_lt_of_le hcard_U hcard) le_rfl (hH.submatrix Subtype.val)
      have hcomm_U : ∀ q : ℍ[ℝ], Commute q H_U.chenDet := fun q ↦ by
        rw [Quaternion.star_eq_self.mp hstar_U]; exact (Quaternion.coe_commute _ q).symm
      let eo : U' ≃o U :=
        { toFun := fun x ↦ ⟨x.1, x.2.1, fun y hy ↦ x.2.2 y (List.mem_reverse.mpr hy)⟩
          invFun := fun x ↦ ⟨x.1, x.2.1, fun y hy ↦ x.2.2 y (List.mem_reverse.mp hy)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      have hcyc : star (List.zipWith (fun i j ↦ H i j) (m :: l.val.map Subtype.val)
            (l.val.map Subtype.val ++ [m])).prod =
          (List.zipWith (fun i j ↦ H i j) (m :: l.val.reverse.map Subtype.val)
            (l.val.reverse.map Subtype.val ++ [m])).prod := by
        simpa [List.map_reverse] using star_zipWith_hermitian hH m (l.val.map Subtype.val) m
      have hU_eq : (H.submatrix (Subtype.val : U' → α) Subtype.val).chenDet = H_U.chenDet :=
        chenDet_submatrix_orderIso eo H_U
      dsimp only [Equiv.coe_fn_mk]
      rw [star_zsmul, star_mul, hstar_U, ← (hcomm_U _).eq, hcyc, hU_eq, List.length_reverse]
    · have : IsEmpty α := ⟨fun x ↦ hα ⟨x, Finset.mem_univ x⟩⟩; rw [chenDet_isEmpty, star_one]

/-- For a Hermitian quaternionic matrix `H`, `H.chenDet` is self-adjoint. -/
theorem IsHermitian.star_chenDet {α : Type*} [Fintype α] [LinearOrder α]
    {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) : star H.chenDet = H.chenDet :=
  star_chenDet_of_card_le (Fintype.card α) le_rfl hH

/-- For a Hermitian quaternionic matrix `H`, `H.chenDet` equals its real part coerced to `ℍ[ℝ]`. -/
theorem IsHermitian.chenDet_eq_re {α : Type*} [Fintype α] [LinearOrder α]
    {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) : H.chenDet = ((H.chenDet).re : ℍ[ℝ]) :=
  Quaternion.star_eq_self.mp hH.star_chenDet

/-- For a Hermitian quaternionic matrix `H`, `H.chenDet` is central in `ℍ[ℝ]`. -/
theorem IsHermitian.commute_chenDet {α : Type*} [Fintype α] [LinearOrder α]
    {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) (q : ℍ[ℝ]) : Commute H.chenDet q := by
  rw [hH.chenDet_eq_re]; exact Quaternion.coe_commute _ q
end HermitianReality

section OrbitCyclesAndInvariance
private noncomputable def orbitCycle {α : Type*} (σ : Equiv.Perm α) (m : α) : List α :=
  List.ofFn fun k : Fin (Function.minimalPeriod σ m) ↦ (σ^[k.1]) m

private lemma minimalPeriod_perm_pos {α : Type*} [Finite α] (σ : Equiv.Perm α) (m : α) :
    0 < Function.minimalPeriod σ m := by
  refine Function.minimalPeriod_pos_of_mem_periodicPts ?_
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦ (σ^[n]) m
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  exact ⟨j - i, Nat.sub_pos_of_lt hlt, σ.injective.iterate i
    (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq])⟩

private lemma nodup_orbitCycle {α : Type*} (σ : Equiv.Perm α) (m : α) :
    (orbitCycle σ m).Nodup := by
  rw [orbitCycle, List.nodup_ofFn]; intro ⟨i, hi⟩ ⟨j, hj⟩ hij; by_contra hne
  have hne' : i ≠ j := fun h ↦ hne (Fin.ext h)
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm (Ne.symm hne) (Ne.symm hne')
      (lt_of_le_of_ne (not_lt.mp hlt) hne'.symm)
  have hper : Function.IsPeriodicPt σ (j - i) m := σ.injective.iterate i (by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact hij.symm)
  exact absurd (hper.minimalPeriod_le (Nat.sub_pos_of_lt hlt)) (by omega)

private lemma iterate_mod_minimalPeriod {α : Type*} (σ : Equiv.Perm α) (m : α) (n : ℕ) :
    (σ^[n % Function.minimalPeriod σ m]) m = (σ^[n]) m := by
  conv_rhs => rw [← Nat.div_add_mod n (Function.minimalPeriod σ m), add_comm,
    Function.iterate_add_apply]
  rw [(Function.isPeriodicPt_minimalPeriod σ m).mul_const (n / Function.minimalPeriod σ m)]

private lemma mem_orbitCycle_iff {α : Type*} [Finite α] (σ : Equiv.Perm α) (m x : α) :
    x ∈ orbitCycle σ m ↔ ∃ n : ℕ, (σ^[n]) m = x := by
  simp only [orbitCycle, List.mem_ofFn]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩, fun ⟨n, hn⟩ ↦
    ⟨⟨n % Function.minimalPeriod σ m, Nat.mod_lt _ (minimalPeriod_perm_pos σ m)⟩,
      (iterate_mod_minimalPeriod σ m n).trans hn⟩⟩

private lemma mem_orbitCycle_symm {α : Type*} [Finite α] (σ : Equiv.Perm α) {x y : α}
    (hy : y ∈ orbitCycle σ x) : x ∈ orbitCycle σ y := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_ofFn.mp (by simpa [orbitCycle] using hy)
  refine (mem_orbitCycle_iff σ _ x).mpr ⟨Function.minimalPeriod σ x - k, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le,
    (Function.isPeriodicPt_minimalPeriod σ x).eq]

private lemma orbitCycle_map_injective {α β : Type*} [Finite α] [Finite β] (g : β → α)
    (hg : Function.Injective g) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (hστ : ∀ y : β, σ (g y) = g (τ y)) (y : β) :
    orbitCycle σ (g y) = (orbitCycle τ y).map g := by
  have hiter (n : ℕ) : (σ^[n]) (g y) = g ((τ^[n]) y) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hστ]
  have hper : Function.minimalPeriod σ (g y) = Function.minimalPeriod τ y := le_antisymm
    (Function.IsPeriodicPt.minimalPeriod_le (minimalPeriod_perm_pos τ y) (by
      change (σ^[Function.minimalPeriod τ y]) (g y) = g y
      rw [hiter, (Function.isPeriodicPt_minimalPeriod τ y).eq]))
    (Function.IsPeriodicPt.minimalPeriod_le (minimalPeriod_perm_pos σ (g y)) (by
      change (τ^[Function.minimalPeriod σ (g y)]) y = y
      exact hg ((hiter _).symm.trans (Function.isPeriodicPt_minimalPeriod σ (g y)).eq)))
  simp [orbitCycle, List.map_ofFn, Function.comp_def, hiter, hper]

private lemma orbitCycle_rotate_re {α : Type*} [Finite α] (H : Matrix α α ℍ[ℝ])
    (σ : Equiv.Perm α) {x y : α} (hy : y ∈ orbitCycle σ x) :
    ((orbitCycle σ y).map fun z ↦ H z (σ z)).prod.re =
      ((orbitCycle σ x).map fun z ↦ H z (σ z)).prod.re := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_ofFn.mp (by simpa [orbitCycle] using hy)
  let p := Function.minimalPeriod σ x
  have heq : ∀ n : ℕ, Function.IsPeriodicPt σ n ((σ^[k]) x) ↔ Function.IsPeriodicPt σ n x :=
    fun n ↦ by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt]
      rw [← Function.iterate_add_apply, add_comm n k, Function.iterate_add_apply,
        (σ.injective.iterate k).eq_iff]
  have hp : Function.minimalPeriod σ ((σ^[k]) x) = p := le_antisymm
    (Function.IsPeriodicPt.minimalPeriod_le (minimalPeriod_perm_pos σ x)
      ((heq _).mpr (Function.isPeriodicPt_minimalPeriod σ x)))
    (Function.IsPeriodicPt.minimalPeriod_le (minimalPeriod_perm_pos σ ((σ^[k]) x))
      ((heq _).mp (Function.isPeriodicPt_minimalPeriod σ ((σ^[k]) x))))
  let q := (orbitCycle σ x).map fun z ↦ H z (σ z)
  have hlen : q.length = p := by simp [q, orbitCycle, p]
  have hq : ((orbitCycle σ ((σ^[k]) x)).map fun z ↦ H z (σ z)) = q.drop k ++ q.take k := by
    refine List.ext_getElem (by simp [orbitCycle, hp, hlen]; omega) fun i hi1 _ ↦ ?_
    have hi : i < p := by simpa [orbitCycle, hp] using hi1
    simp only [orbitCycle, List.getElem_map, List.getElem_ofFn, Fin.val_cast, hp,
      ← Function.iterate_add_apply, ← iterate_mod_minimalPeriod σ x (i + k)]
    by_cases hlt : i < p - k
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_drop]
      simp [q, orbitCycle, add_comm i k]
    · rw [List.getElem_append_right (by simp [hlen]; omega)]
      have hmod : (i + k) % p = i - (p - k) := by
        rw [show i + k = (i - (p - k)) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp [q, orbitCycle, p, hmod]
  rw [hq, List.prod_append, quat_re_mul_comm, ← List.prod_append, List.take_append_drop]

private noncomputable def maxCyclePerm {α : Type*} [Fintype α] [DecidableEq α] (m : α)
    (w : Σ l : NodupList {x : α // x ≠ m},
      Equiv.Perm {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1}) : Equiv.Perm α :=
  (m :: w.1.val.map Subtype.val).formPerm * Equiv.Perm.ofSubtype w.2

private lemma nodup_maxCycleCons {α : Type*} (m : α) (l : NodupList {x : α // x ≠ m}) :
    (m :: l.val.map Subtype.val).Nodup :=
  List.nodup_cons.mpr ⟨fun hm ↦ by rcases List.mem_map.mp hm with ⟨y, _, hy⟩; exact y.2 hy,
    l.nodup.map Subtype.val_injective⟩

private lemma maxCyclePerm_apply_mem {α : Type*} [Fintype α] [DecidableEq α] {m : α}
    (w : Σ l : NodupList {x : α // x ≠ m},
      Equiv.Perm {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1})
    {x : α} (hx : x ∈ m :: w.1.val.map Subtype.val) :
    maxCyclePerm m w x = (m :: w.1.val.map Subtype.val).formPerm x := by
  have hnp : ¬ (x ≠ m ∧ ∀ y ∈ w.1.val, x ≠ y.1) := by
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp
    · rcases List.mem_map.mp hmem with ⟨y, hy, rfl⟩; exact fun h ↦ h.2 y hy rfl
  simp [maxCyclePerm, Equiv.Perm.ofSubtype_apply_of_not_mem w.2 hnp]

private lemma maxCyclePerm_apply_compl {α : Type*} [Fintype α] [DecidableEq α] {m : α}
    (w : Σ l : NodupList {x : α // x ≠ m},
      Equiv.Perm {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1})
    (y : {x : α // x ≠ m ∧ ∀ z ∈ w.1.val, x ≠ z.1}) :
    maxCyclePerm m w y.1 = (w.2 y).1 := by
  have hnot : (w.2 y).1 ∉ m :: w.1.val.map Subtype.val := by
    simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
    exact ⟨(w.2 y).2.1, fun z hz hzx ↦ (w.2 y).2.2 z hz hzx.symm⟩
  rw [maxCyclePerm, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem w.2 y.2,
    List.formPerm_apply_of_notMem hnot]

private lemma maxCyclePerm_orbit {α : Type*} [Fintype α] [DecidableEq α] {m : α}
    (w : Σ l : NodupList {x : α // x ≠ m},
      Equiv.Perm {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1}) :
    orbitCycle (maxCyclePerm m w) m = m :: w.1.val.map Subtype.val := by
  let L := m :: w.1.val.map Subtype.val; have hnd : L.Nodup := nodup_maxCycleCons m w.1
  have hiter (j : ℕ) (hj : j < L.length) : ((maxCyclePerm m w)^[j]) m = L[j] := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj0 : j < L.length := Nat.lt_of_succ_lt hj
      rw [Function.iterate_succ_apply', ih hj0, maxCyclePerm_apply_mem w (List.getElem_mem hj0),
        List.formPerm_apply_getElem L hnd j hj0]; simp [Nat.mod_eq_of_lt hj]
  have hper : Function.minimalPeriod (maxCyclePerm m w) m = L.length := by
    have hk0 : w.1.val.length < L.length := by simp [L]
    have hisPer : Function.IsPeriodicPt (maxCyclePerm m w) (w.1.val.length + 1) m := by
      change ((maxCyclePerm m w)^[w.1.val.length + 1]) m = m
      rw [Function.iterate_succ_apply', hiter w.1.val.length hk0,
        maxCyclePerm_apply_mem w (List.getElem_mem hk0),
        List.formPerm_apply_getElem L hnd w.1.val.length hk0]; simp [L]
    apply le_antisymm (by simpa [L] using hisPer.minimalPeriod_le (Nat.succ_pos _)); by_contra! hlt
    have hs_pos := minimalPeriod_perm_pos (maxCyclePerm m w) m
    have heq : L[Function.minimalPeriod (maxCyclePerm m w) m] = L[0] := by
      rw [← hiter _ hlt, (Function.isPeriodicPt_minimalPeriod _ m).eq]; rfl
    exact hs_pos.ne' (hnd.getElem_inj_iff.mp heq)
  exact List.ext_getElem (by simp [orbitCycle, hper])
    fun j _ hj2 ↦ by simp only [orbitCycle, List.getElem_ofFn]; exact hiter j hj2

private lemma bijective_maxCyclePerm {α : Type*} [Fintype α] [DecidableEq α] (m : α) :
    Function.Bijective (maxCyclePerm m) := by
  refine ⟨fun ⟨l₁, τ₁⟩ ⟨l₂, τ₂⟩ hσ ↦ ?_, fun σ ↦ ?_⟩
  · have hL : m :: l₁.val.map Subtype.val = m :: l₂.val.map Subtype.val := by
      have hc := maxCyclePerm_orbit ⟨l₁, τ₁⟩
      rw [hσ] at hc; exact hc.symm.trans (maxCyclePerm_orbit ⟨l₂, τ₂⟩)
    obtain rfl : l₁ = l₂ :=
      NodupList.ext (List.map_injective_iff.mpr Subtype.val_injective (List.cons.inj hL).2)
    refine congrArg (Sigma.mk l₁) (Equiv.ext fun y ↦ Subtype.ext ?_)
    have hy := maxCyclePerm_apply_compl ⟨l₁, τ₁⟩ y
    rw [hσ, maxCyclePerm_apply_compl] at hy; exact hy.symm
  · have hnd_orb := nodup_orbitCycle σ m
    have hcons_orb : orbitCycle σ m = m :: (orbitCycle σ m).tail := by
      rcases Nat.exists_eq_succ_of_ne_zero (minimalPeriod_perm_pos σ m).ne' with ⟨k, hk⟩
      have hh : (orbitCycle σ m).head? = some m := by simp [orbitCycle, hk]
      rcases h : orbitCycle σ m with _ | ⟨a, as⟩
      · simp [h] at hh
      · rw [h, List.head?_cons, Option.some.injEq] at hh; simp [hh]
    have htail_ne : ∀ y ∈ (orbitCycle σ m).tail, y ≠ m := fun y hy hEq ↦
      (List.nodup_cons.mp (hcons_orb ▸ hnd_orb)).1 (hEq ▸ hy)
    let l : NodupList {x : α // x ≠ m} := ⟨(orbitCycle σ m).tail.pmap Subtype.mk htail_ne,
      (List.nodup_map_iff Subtype.val_injective).mp (by
        rw [List.map_pmap, List.pmap_eq_map, List.map_id']
        exact (List.nodup_cons.mp (hcons_orb ▸ hnd_orb)).2)⟩
    have hl_map : m :: l.val.map Subtype.val = orbitCycle σ m := by
      simp [l, List.map_pmap, List.pmap_eq_map, ← hcons_orb]
    have hinv : ∀ x : α, (σ x ≠ m ∧ ∀ y ∈ l.val, σ x ≠ y.1) ↔
        (x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1) := by
      have hnp_iff : ∀ z : α, (z ≠ m ∧ ∀ y ∈ l.val, z ≠ y.1) ↔ z ∉ orbitCycle σ m := fun z ↦ by
        rw [← hl_map, List.mem_cons, List.mem_map]; push Not
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun y hy hEq ↦ h2 y hy hEq.symm⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun y hy hEq ↦ h2 y hy hEq.symm⟩⟩
      intro x; rw [hnp_iff (σ x), hnp_iff x, not_iff_not]
      refine ⟨fun hσx ↦ ?_, fun hx ↦ ?_⟩
      · rcases (mem_orbitCycle_iff σ m (σ x)).mp hσx with ⟨n, hn⟩
        have hs := minimalPeriod_perm_pos σ m
        refine (mem_orbitCycle_iff σ m x).mpr
          ⟨n + (Function.minimalPeriod σ m - 1), σ.injective ?_⟩
        rw [← Function.iterate_succ_apply' σ, ← hn,
          show (n + (Function.minimalPeriod σ m - 1)).succ =
            n + Function.minimalPeriod σ m by omega,
          Function.iterate_add_apply, (Function.isPeriodicPt_minimalPeriod σ m).eq]
      · rcases (mem_orbitCycle_iff σ m x).mp hx with ⟨n, rfl⟩
        exact (mem_orbitCycle_iff σ m _).mpr ⟨n + 1, Function.iterate_succ_apply' σ n m⟩
    refine ⟨⟨l, σ.subtypePerm hinv⟩, Equiv.ext fun x ↦ ?_⟩
    by_cases hx : x ∈ m :: l.val.map Subtype.val
    · rw [maxCyclePerm_apply_mem _ hx, hl_map]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hl_map ▸ hx)
      rw [List.formPerm_apply_getElem _ hnd_orb i hi]
      simp only [orbitCycle, List.length_ofFn, List.getElem_ofFn]
      rw [iterate_mod_minimalPeriod σ m (i + 1), Function.iterate_succ_apply' σ]
    · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and] at hx
      exact maxCyclePerm_apply_compl ⟨l, σ.subtypePerm hinv⟩
        ⟨x, hx.1, fun y hy hxy ↦ hx.2 y hy hxy.symm⟩

private lemma maxCyclePerm_normalCycles {α : Type*} [Fintype α] [LinearOrder α]
    {m : α} (hm : ∀ x : α, x ≤ m) (l : NodupList {x : α // x ≠ m})
    (τ : Equiv.Perm {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1}) :
    (maxCyclePerm m ⟨l, τ⟩).normalCycles =
      (m :: l.val.map Subtype.val) :: τ.normalCycles.map (List.map Subtype.val) := by
  let σ := maxCyclePerm m ⟨l, τ⟩; let c₀ := m :: l.val.map Subtype.val
  let L₂ := c₀ :: τ.normalCycles.map (List.map Subtype.val)
  suffices hunique : ∀ (L₁ L₂ : List (List α)),
      (∀ c ∈ L₁, c ≠ [] ∧ ∃ x, c = orbitCycle σ x ∧ c.head? = some x ∧ ∀ y ∈ c, y ≤ x) →
      (∀ c ∈ L₂, c ≠ [] ∧ ∃ x, c = orbitCycle σ x ∧ c.head? = some x ∧ ∀ y ∈ c, y ≤ x) →
      (L₁.filterMap List.head?).Pairwise (· > ·) → (L₂.filterMap List.head?).Pairwise (· > ·) →
      L₁.flatten.Nodup → L₂.flatten.Nodup → (∀ x, x ∈ L₁.flatten ↔ x ∈ L₂.flatten) → L₁ = L₂ by
    refine hunique σ.normalCycles L₂
      (fun c hc ↦ let ⟨h1, _, x, h2, h3, h4⟩ := Equiv.Perm.mem_normalCycles_head_max σ hc
        ⟨h1, x, h2, h3, h4⟩)
      ?_ (Equiv.Perm.pairwise_normalCycles_head σ) ?_
      (Equiv.Perm.nodup_flatten_normalCycles σ) ?_ ?_
    · intro c hc; rcases List.mem_cons.mp hc with rfl | hd
      · exact ⟨List.cons_ne_nil _ _, m, (maxCyclePerm_orbit ⟨l, τ⟩).symm, rfl, fun x _ ↦ hm x⟩
      · rcases List.mem_map.mp hd with ⟨d, hd', rfl⟩
        obtain ⟨hne, _, md, rfl, hhd, hmx⟩ := Equiv.Perm.mem_normalCycles_head_max τ hd'
        refine ⟨mt List.map_eq_nil_iff.mp hne, md.1,
          (orbitCycle_map_injective Subtype.val Subtype.val_injective σ τ
            (maxCyclePerm_apply_compl ⟨l, τ⟩) md).symm,
          by rw [List.head?_map, hhd]; rfl, fun x hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hmx y hy
    · rw [List.filterMap_cons_some (rfl : c₀.head? = some m), List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_filterMap.mp hx with ⟨d, hd, hdx⟩
        rcases List.mem_map.mp hd with ⟨d', hd', rfl⟩
        obtain ⟨_, _, md, _, hhd', _⟩ := Equiv.Perm.mem_normalCycles_head_max τ hd'
        rw [List.head?_map, hhd', Option.map_some, Option.some.injEq] at hdx; subst hdx
        exact lt_of_le_of_ne (hm md.1) md.2.1
      · have hfm : (τ.normalCycles.map (List.map Subtype.val)).filterMap List.head? =
            (τ.normalCycles.filterMap List.head?).map Subtype.val := by
          induction τ.normalCycles with
          | nil => simp
          | cons d ds ih =>
            rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, List.head?_map, ih]
            cases d.head? <;> simp
        rw [hfm]; exact List.pairwise_map.mpr
          ((Equiv.Perm.pairwise_normalCycles_head τ).imp fun h ↦ h)
    · rw [List.flatten_cons, List.nodup_append]
      have hfl : (τ.normalCycles.map (List.map Subtype.val)).flatten =
          τ.normalCycles.flatten.map Subtype.val := by
        induction τ.normalCycles with
        | nil => simp
        | cons d ds ih =>
          rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]
      rw [hfl]; refine ⟨nodup_maxCycleCons m l,
        (Equiv.Perm.nodup_flatten_normalCycles τ).map Subtype.val_injective,
        fun x hxc y hyf hxy ↦ ?_⟩
      subst hxy; rcases List.mem_map.mp hyf with ⟨u, _, rfl⟩
      rcases List.mem_cons.mp hxc with hxm | hmem
      · exact u.2.1 hxm
      · rcases List.mem_map.mp hmem with ⟨z, hz, hzx⟩; exact u.2.2 z hz hzx.symm
    · intro x; simp only [Equiv.Perm.mem_flatten_normalCycles, true_iff, L₂, List.flatten_cons,
        List.mem_append]
      by_cases hx : x ∈ c₀
      · exact Or.inl hx
      · simp only [c₀, List.mem_cons, List.mem_map, not_or, not_exists, not_and] at hx
        let u : {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1} :=
          ⟨x, hx.1, fun y hy hxy ↦ hx.2 y hy hxy.symm⟩
        rcases List.mem_flatten.mp (Equiv.Perm.mem_flatten_normalCycles τ u) with ⟨d', hd', hxd'⟩
        exact Or.inr (List.mem_flatten.mpr ⟨d'.map Subtype.val, List.mem_map.mpr ⟨d', hd', rfl⟩,
          List.mem_map.mpr ⟨u, hxd', rfl⟩⟩)
  intro L₁ L₂; induction L₁ generalizing L₂ with
  | nil =>
    intro _ hL₂ _ _ _ _ hmem; cases L₂ with
    | nil => rfl
    | cons c₂ _ =>
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c₂ (hL₂ c₂ List.mem_cons_self).1
      exact absurd ((hmem x).mpr (List.mem_flatten.mpr ⟨c₂, List.mem_cons_self, hx⟩)) (by simp)
  | cons c₁ cs₁ ih =>
    intro hL₁ hL₂ hp₁ hp₂ hnd₁ hnd₂ hmem; cases L₂ with
    | nil =>
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c₁ (hL₁ c₁ List.mem_cons_self).1
      exact absurd ((hmem x).mp (List.mem_flatten.mpr ⟨c₁, List.mem_cons_self, hx⟩)) (by simp)
    | cons c₂ cs₂ =>
      obtain ⟨_, m₁, rfl, hhd₁, hmx₁⟩ := hL₁ c₁ List.mem_cons_self
      obtain ⟨_, m₂, rfl, hhd₂, hmx₂⟩ := hL₂ c₂ List.mem_cons_self
      rw [List.filterMap_cons_some hhd₁, List.pairwise_cons] at hp₁
      rw [List.filterMap_cons_some hhd₂, List.pairwise_cons] at hp₂
      have hle₁ : ∀ x ∈ (orbitCycle σ m₁ :: cs₁).flatten, x ≤ m₁ := fun x hx ↦ by
        rcases List.mem_flatten.mp hx with ⟨d, hd, hxd⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hmx₁ x hxd
        · obtain ⟨_, m', rfl, hhd', hmx'⟩ := hL₁ _ (List.mem_cons_of_mem _ hd')
          exact (hmx' x hxd).trans (hp₁.1 m' (List.mem_filterMap.mpr ⟨_, hd', hhd'⟩)).le
      have hle₂ : ∀ x ∈ (orbitCycle σ m₂ :: cs₂).flatten, x ≤ m₂ := fun x hx ↦ by
        rcases List.mem_flatten.mp hx with ⟨d, hd, hxd⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hmx₂ x hxd
        · obtain ⟨_, m', rfl, hhd', hmx'⟩ := hL₂ _ (List.mem_cons_of_mem _ hd')
          exact (hmx' x hxd).trans (hp₂.1 m' (List.mem_filterMap.mpr ⟨_, hd', hhd'⟩)).le
      obtain rfl : m₁ = m₂ := le_antisymm
        (hle₂ m₁ ((hmem m₁).mp (List.mem_flatten.mpr ⟨_, List.mem_cons_self,
          List.mem_of_head? hhd₁⟩)))
        (hle₁ m₂ ((hmem m₂).mpr (List.mem_flatten.mpr ⟨_, List.mem_cons_self,
          List.mem_of_head? hhd₂⟩)))
      rw [List.flatten_cons, List.nodup_append] at hnd₁ hnd₂
      refine congrArg (orbitCycle σ m₁ :: ·) (ih cs₂
        (fun d hd ↦ hL₁ d (List.mem_cons_of_mem _ hd))
        (fun d hd ↦ hL₂ d (List.mem_cons_of_mem _ hd)) hp₁.2 hp₂.2 hnd₁.2.1 hnd₂.2.1 fun x ↦ ?_)
      have h1 := hmem x; rw [List.flatten_cons, List.flatten_cons, List.mem_append,
        List.mem_append] at h1
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hnot : x ∉ orbitCycle σ m₁ := fun hxm ↦ hnd₁.2.2 x hxm x hx rfl
        simpa [hnot] using h1.mp (Or.inr hx)
      · have hnot : x ∉ orbitCycle σ m₁ := fun hxm ↦ hnd₂.2.2 x hxm x hx rfl
        simpa [hnot] using h1.mpr (Or.inr hx)

private lemma re_chenDet_eq_sum_of_card_le : ∀ n : ℕ,
    ∀ {α : Type*} [Fintype α] [LinearOrder α], Fintype.card α ≤ n →
      ∀ {H : Matrix α α ℍ[ℝ]}, H.IsHermitian →
        (H.chenDet).re = ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℝ) *
          (σ.normalCycles.map fun c ↦ ((c.map fun x ↦ H x (σ x)).prod).re).prod := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro α _ _ hcard H hH; by_cases hα : (Finset.univ : Finset α).Nonempty
    · let m := Finset.univ.max' hα
      have hm : ∀ x : α, x ≤ m := fun x ↦ Finset.le_max' _ x (Finset.mem_univ x)
      rw [chenDet_eq_nodupList_expansion hm H, re_finset_sum]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have instF : ∀ l : NodupList {x : α // x ≠ m},
          Fintype (Equiv.Perm {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1}) := fun _ ↦ inferInstance
      have instS : Fintype ((l : NodupList {x : α // x ≠ m}) ×
          Equiv.Perm {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1}) :=
        @Sigma.instFintype _ _ instF inferInstance
      have hsum_bij : ∀ G : Equiv.Perm α → ℝ, (∑ σ : Equiv.Perm α, G σ) =
          ∑ l : NodupList {x : α // x ≠ m},
            ∑ τ : Equiv.Perm {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1},
              G (maxCyclePerm m ⟨l, τ⟩) := fun G ↦
        (@Fintype.sum_bijective _ _ ℝ instS inferInstance inferInstance (maxCyclePerm m)
          (bijective_maxCyclePerm m) (fun w ↦ G (maxCyclePerm m w)) G (fun _ ↦ rfl)).symm.trans
          ((sum_congr_any fun _ ↦ rfl).trans ((@Fintype.sum_sigma _ _ ℝ inferInstance instF
            inferInstance _).trans (Finset.sum_congr rfl fun _ _ ↦ sum_congr_any fun _ ↦ rfl)))
      rw [hsum_bij]; refine sum_congr_any fun l ↦ ?_
      let U := {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1}
      let H_U : Matrix U U ℍ[ℝ] := H.submatrix Subtype.val Subtype.val
      have hH_U : H_U.IsHermitian := hH.submatrix Subtype.val
      have hcard_U : Fintype.card U < Fintype.card α :=
        Fintype.card_lt_of_injective_of_notMem (Subtype.val : U → α) Subtype.val_injective
          (fun ⟨⟨_, hx⟩, heq⟩ ↦ hx.1 heq)
      have hIH := ih (Fintype.card U) (lt_of_lt_of_le hcard_U hcard) le_rfl hH_U
      have hhead_prod : ∀ τ : Equiv.Perm U,
          ((m :: l.val.map Subtype.val).map fun x ↦ H x (maxCyclePerm m ⟨l, τ⟩ x)).prod =
          (List.zipWith (fun i j ↦ H i j) (m :: l.val.map Subtype.val)
            (l.val.map Subtype.val ++ [m])).prod := fun τ ↦ by
        have hnd := nodup_maxCycleCons m l
        rw [List.map_congr_left fun x hx ↦ congrArg (H x) (maxCyclePerm_apply_mem ⟨l, τ⟩ hx)]
        refine congrArg List.prod (List.ext_getElem (by simp) fun j hj1 _ ↦ ?_)
        have hj1' : j < (m :: l.val.map Subtype.val).length := by
          simpa only [List.length_map] using hj1
        simp only [List.getElem_map, List.getElem_zipWith]
        rw [List.formPerm_apply_getElem _ hnd j hj1']
        by_cases hj : j < (l.val.map Subtype.val).length
        · have hs : (j + 1) % (m :: l.val.map Subtype.val).length = j + 1 :=
            Nat.mod_eq_of_lt (by simpa only [List.length_cons] using Nat.succ_lt_succ hj)
          simp only [hs, List.getElem_cons_succ, List.getElem_append_left hj]
        · have hlen_l : (m :: l.val.map Subtype.val).length =
              (l.val.map Subtype.val).length + 1 := by simp only [List.length_cons]
          obtain rfl : j = (l.val.map Subtype.val).length := by omega
          have hm0 : ((l.val.map Subtype.val).length + 1) %
              (m :: l.val.map Subtype.val).length = 0 := by rw [hlen_l, Nat.mod_self]
          simp only [hm0, List.getElem_cons_zero, List.getElem_append_right le_rfl, Nat.sub_self]
      have hsign : ∀ τ : Equiv.Perm U, (Equiv.Perm.sign (maxCyclePerm m ⟨l, τ⟩) : ℝ) =
          (-1 : ℝ) ^ l.val.length * (Equiv.Perm.sign τ : ℝ) := fun τ ↦ by
        have hsign_int : (Equiv.Perm.sign (maxCyclePerm m ⟨l, τ⟩) : ℤ) =
            (-1 : ℤ) ^ l.val.length * (Equiv.Perm.sign τ : ℤ) := by
          have hsU : (Equiv.Perm.sign τ : ℤ) =
              (-1 : ℤ) ^ (Fintype.card U - τ.normalCycles.length) := by
            rw [perm_sign_congr _ LinearOrder.toDecidableEq τ]
            exact Equiv.Perm.sign_eq_neg_one_pow_card_sub_normalCycles_length τ
          rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_normalCycles_length, hsU,
            maxCyclePerm_normalCycles hm l τ, List.length_cons, List.length_map]
          have hcard_eq : Fintype.card α = (l.val.length + 1) + Fintype.card U := by
            let g : U ↪ α := Function.Embedding.subtype _
            have hdisj : Disjoint (m :: l.val.map Subtype.val).toFinset (Finset.univ.map g) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              rcases Finset.mem_map.mp hx2 with ⟨y, _, rfl⟩
              rcases List.mem_cons.mp (List.mem_toFinset.mp hx1) with hxm | hmem
              · exact y.2.1 hxm
              · rcases List.mem_map.mp hmem with ⟨z, hz, hzx⟩; exact y.2.2 z hz hzx.symm
            have hunion : (m :: l.val.map Subtype.val).toFinset ∪ Finset.univ.map g =
                Finset.univ := by
              ext x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.mem_map,
                Finset.mem_map, Finset.mem_univ, true_and, iff_true, g]
              by_cases hx : x = m ∨ ∃ y ∈ l.val, y.1 = x
              · exact Or.inl hx
              · push Not at hx; exact Or.inr ⟨⟨x, hx.1, fun y hy hxy ↦ hx.2 y hy hxy.symm⟩, rfl⟩
            rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj,
              List.toFinset_card_of_nodup (nodup_maxCycleCons m l), Finset.card_map,
              Finset.card_univ]; simp
          have hlen_le := Equiv.Perm.normalCycles_length_le_card τ
          rw [show Fintype.card α - (τ.normalCycles.length + 1) =
            l.val.length + (Fintype.card U - τ.normalCycles.length) by omega, pow_add]
        exact_mod_cast hsign_int
      rw [hH_U.chenDet_eq_re, show ((-(1 : ℍ[ℝ])) ^ l.val.length) =
        (((-1 : ℝ) ^ l.val.length : ℝ) : ℍ[ℝ]) by push_cast; rfl,
        ← mul_assoc, quat_re_mul_coe, hIH, Finset.mul_sum]
      refine sum_congr_any fun τ ↦ ?_
      rw [maxCyclePerm_normalCycles hm l τ, List.map_cons, List.prod_cons, hhead_prod τ, hsign τ]
      have htail : ((τ.normalCycles.map (List.map Subtype.val)).map
          fun c ↦ ((c.map fun x ↦ H x (maxCyclePerm m ⟨l, τ⟩ x)).prod).re).prod =
          (τ.normalCycles.map fun c ↦ ((c.map fun y ↦ H_U y (τ y)).prod).re).prod := by
        simp only [List.map_map, Function.comp_def]
        exact congrArg List.prod (List.map_congr_left fun c _ ↦
          congrArg (fun q : ℍ[ℝ] ↦ q.re) (congrArg List.prod (List.map_congr_left fun y _ ↦
            congrArg (H y.1) (maxCyclePerm_apply_compl ⟨l, τ⟩ y))))
      have hsign_eq : ((@Equiv.Perm.sign U LinearOrder.toDecidableEq _ τ : ℤ) : ℝ) =
          (Equiv.Perm.sign τ : ℝ) := by
        rw [perm_sign_congr LinearOrder.toDecidableEq inferInstance τ]
      rw [htail, quat_re_coe_mul, hsign_eq]; ring
    · have : IsEmpty α := ⟨fun x ↦ hα ⟨x, Finset.mem_univ x⟩⟩
      rw [chenDet_isEmpty, Quaternion.re_one, Fintype.sum_eq_single (1 : Equiv.Perm α)]
      · simp [Equiv.Perm.normalCycles_eq_nil_of_isEmpty]
      · intro σ hσ; exact absurd (Subsingleton.elim σ 1) hσ

/-- For a Hermitian quaternionic matrix `H`, `(H.chenDet).re` expands as a sum of signed products
of real parts of normal-cycle products. -/
theorem IsHermitian.re_chenDet_eq_sum {α : Type*} [Fintype α] [LinearOrder α]
    {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) :
    (H.chenDet).re = ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℝ) *
      (σ.normalCycles.map fun c ↦ ((c.map fun x ↦ H x (σ x)).prod).re).prod :=
  re_chenDet_eq_sum_of_card_le (Fintype.card α) le_rfl hH

private lemma nodup_of_flatten_nodup_ne_nil {α : Type*} :
    ∀ {L : List (List α)}, L.flatten.Nodup → (∀ c ∈ L, c ≠ []) → L.Nodup
  | [], _, _ => List.nodup_nil
  | c :: _, hfl, hne => by
    rw [List.flatten_cons, List.nodup_append] at hfl
    refine List.nodup_cons.mpr ⟨fun hc ↦ ?_,
      nodup_of_flatten_nodup_ne_nil hfl.2.1 (fun d hd ↦ hne d (List.mem_cons_of_mem _ hd))⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (hne c List.mem_cons_self)
    exact hfl.2.2 x hx x (List.mem_flatten.mpr ⟨c, hc, hx⟩) rfl

private lemma eq_of_mem_flatten_nodup {α : Type*} :
    ∀ {L : List (List α)}, L.flatten.Nodup →
      ∀ {c₁ c₂ : List α}, c₁ ∈ L → c₂ ∈ L → ∀ {x : α}, x ∈ c₁ → x ∈ c₂ → c₁ = c₂
  | [], _, _, _, hc₁, _, _, _, _ => absurd hc₁ List.not_mem_nil
  | _ :: _, hfl, c₁, c₂, hc₁, hc₂, x, hx₁, hx₂ => by
    rw [List.flatten_cons, List.nodup_append] at hfl
    rcases List.mem_cons.mp hc₁ with rfl | hcs₁ <;> rcases List.mem_cons.mp hc₂ with rfl | hcs₂
    · rfl
    · exact absurd rfl (hfl.2.2 x hx₁ x (List.mem_flatten.mpr ⟨c₂, hcs₂, hx₂⟩))
    · exact absurd rfl (hfl.2.2 x hx₂ x (List.mem_flatten.mpr ⟨c₁, hcs₁, hx₁⟩))
    · exact eq_of_mem_flatten_nodup hfl.2.1 hcs₁ hcs₂ hx₁ hx₂

private noncomputable def cycleOf {α : Type*} [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) (x : α) : List α :=
  (List.mem_flatten.mp (Equiv.Perm.mem_flatten_normalCycles σ x)).choose

private lemma cycleOf_spec {α : Type*} [Fintype α] [LinearOrder α] (σ : Equiv.Perm α) (x : α) :
    cycleOf σ x ∈ σ.normalCycles ∧ x ∈ cycleOf σ x :=
  (List.mem_flatten.mp (Equiv.Perm.mem_flatten_normalCycles σ x)).choose_spec

private lemma cycleOf_eq_of_mem {α : Type*} [Fintype α] [LinearOrder α] (σ : Equiv.Perm α)
    {c : List α} (hc : c ∈ σ.normalCycles) {x : α} (hx : x ∈ c) : cycleOf σ x = c :=
  eq_of_mem_flatten_nodup (Equiv.Perm.nodup_flatten_normalCycles σ)
    (cycleOf_spec σ x).1 hc (cycleOf_spec σ x).2 hx

private lemma cycleOf_head {α : Type*} [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) {c : List α} (hc : c ∈ σ.normalCycles) :
    ∃ m : α, c = orbitCycle σ m ∧ c.head? = some m := by
  obtain ⟨_, _, m, hc_eq, hhd, _⟩ := Equiv.Perm.mem_normalCycles_head_max σ hc
  exact ⟨m, hc_eq, hhd⟩

/-- Simultaneous reindexing by any bijection preserves `Matrix.chenDet` for Hermitian
quaternionic matrices. -/
theorem IsHermitian.chenDet_submatrix_equiv {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) (e : β ≃ α) :
    (H.submatrix e e).chenDet = H.chenDet := by
  classical
  have hHe : (H.submatrix e e).IsHermitian := hH.submatrix e
  rw [hHe.chenDet_eq_re, hH.chenDet_eq_re]; congr 1
  rw [hHe.re_chenDet_eq_sum, hH.re_chenDet_eq_sum]
  refine Fintype.sum_equiv e.permCongr _ _ fun τ ↦ ?_
  let σ := e.permCongr τ
  have hsign : (Equiv.Perm.sign σ : ℝ) = (Equiv.Perm.sign τ : ℝ) := by simp [σ]
  rw [hsign]; congr 1
  rw [list_map_prod_eq_finset_prod _ (nodup_of_flatten_nodup_ne_nil
      (Equiv.Perm.nodup_flatten_normalCycles τ) fun c hc ↦
        (Equiv.Perm.mem_normalCycles_head_max τ hc).1),
    list_map_prod_eq_finset_prod _ (nodup_of_flatten_nodup_ne_nil
      (Equiv.Perm.nodup_flatten_normalCycles σ) fun d hd ↦
        (Equiv.Perm.mem_normalCycles_head_max σ hd).1)]
  have hστ : ∀ y : β, σ (e y) = e (τ y) := fun y ↦ by simp [σ]
  let i : List β → List α := fun c ↦ match c.head? with
    | some mc => cycleOf σ (e mc)
    | none => []
  let j : List α → List β := fun d ↦ match d.head? with
    | some md => cycleOf τ (e.symm md)
    | none => []
  refine Finset.prod_bij' (fun c _ ↦ i c) (fun d _ ↦ j d)
    (fun c hc ↦ by
      obtain ⟨mc, _, hhd⟩ := cycleOf_head τ (List.mem_toFinset.mp hc)
      simp only [i, hhd]; exact List.mem_toFinset.mpr (cycleOf_spec σ _).1)
    (fun d hd ↦ by
      obtain ⟨md, _, hhd⟩ := cycleOf_head σ (List.mem_toFinset.mp hd)
      simp only [j, hhd]; exact List.mem_toFinset.mpr (cycleOf_spec τ _).1) ?_ ?_ ?_
  · intro c hc; obtain ⟨mc, hceq, hhd_c⟩ := cycleOf_head τ (List.mem_toFinset.mp hc)
    have hd_spec := cycleOf_spec σ (e mc); obtain ⟨md, hdeq, hhd_d⟩ := cycleOf_head σ hd_spec.1
    simp only [i, j, hhd_c, hhd_d]; refine cycleOf_eq_of_mem τ (List.mem_toFinset.mp hc) ?_
    have hmd_in : md ∈ orbitCycle σ (e mc) := mem_orbitCycle_symm σ (hdeq ▸ hd_spec.2)
    rw [orbitCycle_map_injective e e.injective σ τ hστ mc, ← hceq] at hmd_in
    rcases List.mem_map.mp hmd_in with ⟨y, hyc, hyd⟩; rw [← hyd, e.symm_apply_apply]; exact hyc
  · intro d hd; obtain ⟨md, hdeq, hhd_d⟩ := cycleOf_head σ (List.mem_toFinset.mp hd)
    have hc_spec := cycleOf_spec τ (e.symm md); obtain ⟨mc, hceq, hhd_c⟩ := cycleOf_head τ hc_spec.1
    simp only [i, j, hhd_d, hhd_c]; refine cycleOf_eq_of_mem σ (List.mem_toFinset.mp hd) ?_
    have hmd_in : md ∈ orbitCycle σ (e mc) := by
      rw [orbitCycle_map_injective e e.injective σ τ hστ mc]
      exact List.mem_map.mpr ⟨e.symm md, hceq ▸ hc_spec.2, e.apply_symm_apply md⟩
    exact hdeq.symm ▸ mem_orbitCycle_symm σ hmd_in
  · intro c hc; obtain ⟨mc, hceq, hhd_c⟩ := cycleOf_head τ (List.mem_toFinset.mp hc)
    have hd_spec := cycleOf_spec σ (e mc); obtain ⟨md, hdeq, _⟩ := cycleOf_head σ hd_spec.1
    have hmap : orbitCycle σ (e mc) = c.map e := by
      rw [hceq]; exact orbitCycle_map_injective e e.injective σ τ hστ mc
    have hprod_eq : (c.map fun y ↦ H (e y) (e (τ y))) =
        ((orbitCycle σ (e mc)).map fun x ↦ H x (σ x)) := by
      rw [hmap, List.map_map]; exact List.map_congr_left fun y _ ↦ by simp [hστ]
    simp only [Matrix.submatrix_apply, hprod_eq, i, hhd_c]
    change ((orbitCycle σ (e mc)).map fun x ↦ H x (σ x)).prod.re =
      ((cycleOf σ (e mc)).map fun x ↦ H x (σ x)).prod.re
    rw [hdeq]; exact (orbitCycle_rotate_re H σ (mem_orbitCycle_symm σ (hdeq ▸ hd_spec.2))).symm

/-- Simultaneous conjugation by a permutation preserves `Matrix.chenDet` for Hermitian
quaternionic matrices. -/
theorem IsHermitian.chenDet_submatrix_perm {α : Type*} [Fintype α] [LinearOrder α]
    {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) (π : Equiv.Perm α) :
    (H.submatrix π π).chenDet = H.chenDet :=
  hH.chenDet_submatrix_equiv π
end OrbitCyclesAndInvariance

section RowDuplicationVanishing
private lemma chenDet_submatrix_equiv_any {α β : Type*} (inst1 : Fintype α) [LinearOrder α]
    (inst2 : Fintype β) [LinearOrder β] {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) (e : β ≃ α) :
    @Matrix.chenDet β inst2 _ ℍ[ℝ] _ (H.submatrix e e) = @Matrix.chenDet α inst1 _ ℍ[ℝ] _ H :=
  @IsHermitian.chenDet_submatrix_equiv α β inst1 _ inst2 _ H hH e

private lemma zipWith_X_eq_H0 {α : Type*} {m r : α} (hr : r ≠ m) (X : Matrix α α ℍ[ℝ])
    (hrow : X m = X r) (y : {x : α // x ≠ m}) (l : List {x : α // x ≠ m}) :
    (List.zipWith (fun i j ↦ X i j) (m :: (l.map Subtype.val ++ [y.1]))
      ((l.map Subtype.val ++ [y.1]) ++ [m])).prod =
      (List.zipWith (fun i j ↦ X.submatrix (Subtype.val : {x : α // x ≠ m} → α)
        Subtype.val i j) (⟨r, hr⟩ :: l) (l ++ [y])).prod * X y.1 m := by
  have hr_list : (List.zipWith (fun i j ↦ X i j) (m :: (l.map Subtype.val ++ [y.1]))
      ((l.map Subtype.val ++ [y.1]) ++ [m])).prod =
      (List.zipWith (fun i j ↦ X i j) (r :: (l.map Subtype.val ++ [y.1]))
        ((l.map Subtype.val ++ [y.1]) ++ [m])).prod := by
    cases l with
    | nil => simp [congrFun hrow y.1]
    | cons a _ => simp [congrFun hrow a.1]
  rw [hr_list, ← zipWith_append_single X r (l.map Subtype.val) y.1 m]
  have hsub := congrArg List.prod (zipWith_submatrix_map X (Subtype.val : {x : α // x ≠ m} → α)
    ⟨r, hr⟩ l y)
  simp only [Matrix.submatrix_apply]; rw [hsub]

private lemma zipWith_append_middle {α R : Type*} [Ring R] (A : Matrix α α R) (r : α) :
    ∀ (u : α) (w z : List α) (y : α),
      (List.zipWith (fun i j ↦ A i j) (u :: (w ++ r :: z)) ((w ++ r :: z) ++ [y])).prod =
        (List.zipWith (fun i j ↦ A i j) (u :: w) (w ++ [r])).prod *
          (List.zipWith (fun i j ↦ A i j) (r :: z) (z ++ [y])).prod
  | _, [], _, _ => by simp
  | u, a :: ws, z, y => by
    simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons, mul_assoc]
    exact congrArg (A u a * ·) (zipWith_append_middle A r a ws z y)

private lemma withTop_equiv_chenDet_eq {γ : Type*} [Fintype γ] [LinearOrder γ]
    {H : Matrix γ γ ℍ[ℝ]} (hH : H.IsHermitian) (a : γ) :
    H.chenDet = ∑ w : NodupList {x : γ // x ≠ a},
      ((-1 : ℤ) ^ w.val.length) • ((List.zipWith (fun i j ↦ H i j) (a :: w.val.map Subtype.val)
        (w.val.map Subtype.val ++ [a])).prod *
        (H.submatrix (Subtype.val : {x : γ // x ≠ a ∧ ∀ y ∈ w.val, x ≠ y.1} → γ)
          Subtype.val).chenDet) := by
  let e : WithTop {x : γ // x ≠ a} ≃ γ :=
    { toFun := WithTop.recTopCoe a Subtype.val
      invFun := fun x ↦ if hx : x = a then ⊤ else (⟨x, hx⟩ : {x : γ // x ≠ a})
      left_inv := fun z ↦ by induction z using WithTop.recTopCoe with
        | top => simp
        | coe x => simp [x.2]
      right_inv := fun x ↦ by by_cases hx : x = a <;> simp [hx] }
  rw [← hH.chenDet_submatrix_equiv e, chenDet_eq_nodupList_expansion (fun _ ↦ le_top) _]
  let φ : {x : γ // x ≠ a} ≃ {z : WithTop {x : γ // x ≠ a} // z ≠ ⊤} :=
    { toFun := fun x ↦ ⟨(x : WithTop _), WithTop.coe_ne_top⟩
      invFun := fun z ↦ WithTop.untop z.1 z.2
      left_inv := fun _ ↦ WithTop.untop_coe _ _
      right_inv := fun z ↦ Subtype.ext (WithTop.coe_untop z.1 z.2) }
  let eL : NodupList {x : γ // x ≠ a} ≃ NodupList {z : WithTop {x : γ // x ≠ a} // z ≠ ⊤} :=
    { toFun := fun w ↦ ⟨w.val.map φ, w.nodup.map φ.injective⟩
      invFun := fun w ↦ ⟨w.val.map φ.symm, w.nodup.map φ.symm.injective⟩
      left_inv := fun w ↦ NodupList.ext (by simp [List.map_map])
      right_inv := fun w ↦ NodupList.ext (by simp [List.map_map]) }
  symm; refine @Fintype.sum_equiv _ _ _ _ _ _ eL _ _ fun w ↦ ?_
  have he_φ : ∀ x : {x : γ // x ≠ a}, e (φ x).1 = x.1 := fun x ↦ by simp [e, φ]
  have hcyc : (List.zipWith (fun i j ↦ (H.submatrix e e) i j)
      (⊤ :: (w.val.map φ).map Subtype.val) ((w.val.map φ).map Subtype.val ++ [⊤])).prod =
      (List.zipWith (fun i j ↦ H i j) (a :: w.val.map Subtype.val)
        (w.val.map Subtype.val ++ [a])).prod := by
    have hz := congrArg List.prod (zipWith_submatrix_map H e ⊤ ((w.val.map φ).map Subtype.val) ⊤)
    change (List.zipWith (fun i j ↦ H (e i) (e j)) (⊤ :: (w.val.map φ).map Subtype.val)
      ((w.val.map φ).map Subtype.val ++ [⊤])).prod = _
    simp only [List.map_map, Function.comp_def, he_φ] at hz ⊢; rw [hz]; simp [e]
  let U1 := {x : γ // x ≠ a ∧ ∀ y ∈ w.val, x ≠ y.1}
  let U2 := {z : WithTop {x : γ // x ≠ a} // z ≠ ⊤ ∧ ∀ y ∈ w.val.map φ, z ≠ y.1}
  let eU : U1 ≃ U2 :=
    { toFun := fun x ↦ ⟨(φ ⟨x.1, x.2.1⟩).1, WithTop.coe_ne_top, fun y hy hEq ↦ by
        rcases List.mem_map.mp hy with ⟨y', hy', rfl⟩
        exact x.2.2 y' hy' (Subtype.ext_iff.mp (WithTop.coe_injective hEq))⟩
      invFun := fun z ↦ ⟨(WithTop.untop z.1 z.2.1).1, (WithTop.untop z.1 z.2.1).2,
        fun y hy hEq ↦ z.2.2 (φ y) (List.mem_map.mpr ⟨y, hy, rfl⟩) (by
          rw [← WithTop.coe_untop z.1 z.2.1]; exact congrArg WithTop.some (Subtype.ext hEq))⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [φ])
      right_inv := fun z ↦ Subtype.ext (by simp [φ, WithTop.coe_untop]) }
  have hsub_eq : ∀ inst2 : Fintype U2,
      @Matrix.chenDet U2 inst2 _ ℍ[ℝ] _
        ((H.submatrix e e).submatrix (Subtype.val : U2 → _) Subtype.val) =
      (H.submatrix (Subtype.val : U1 → γ) Subtype.val).chenDet := fun inst2 ↦ by
    have heq := chenDet_submatrix_equiv_any inst2 inferInstance
      ((hH.submatrix e).submatrix (Subtype.val : U2 → _)) eU
    rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix] at heq
    have hc : e ∘ (Subtype.val : U2 → _) ∘ ⇑eU = Subtype.val := by ext x; simp [e, eU, φ]
    rw [← heq, hc]
  dsimp only [eL, Equiv.coe_fn_mk]; rw [List.length_map, hcyc, hsub_eq]

private def splitAt {δ : Type*} [DecidableEq δ] (a : δ) : List δ → List δ × List δ
  | [] => ([], [])
  | x :: xs => if x = a then ([], xs) else let p := splitAt a xs; (x :: p.1, p.2)

private lemma splitAt_eq {δ : Type*} [DecidableEq δ] (a : δ) :
    ∀ {l : List δ}, a ∈ l → (splitAt a l).1 ++ a :: (splitAt a l).2 = l
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    simp only [splitAt]; by_cases hx : x = a
    · subst hx; simp
    · simp only [hx, ↓reduceIte, List.cons_append]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hx
      · exact congrArg (x :: ·) (splitAt_eq a hxs)

private lemma not_mem_splitAt {δ : Type*} [DecidableEq δ] (a : δ) :
    ∀ {l : List δ}, l.Nodup → a ∈ l →
      a ∉ (splitAt a l).1 ∧ a ∉ (splitAt a l).2 ∧ ((splitAt a l).1 ++ (splitAt a l).2).Nodup
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, hnd, h => by
    rw [List.nodup_cons] at hnd; simp only [splitAt]; by_cases hx : x = a
    · subst hx; simp [hnd.1, hnd.2]
    · simp only [hx, ↓reduceIte, List.mem_cons, List.cons_append, List.nodup_cons, List.mem_append,
        not_or]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hx
      · obtain ⟨h1, h2, h3⟩ := not_mem_splitAt a hnd.2 hxs
        have hx' : x ∉ (splitAt a xs).1 ++ a :: (splitAt a xs).2 :=
          (splitAt_eq a hxs).symm ▸ hnd.1
        simp only [List.mem_append, List.mem_cons, not_or] at hx'
        exact ⟨⟨Ne.symm hx, h1⟩, h2, ⟨hx'.1, hx'.2.2⟩, h3⟩

private lemma splitAt_append_cons {δ : Type*} [DecidableEq δ] (a : δ) :
    ∀ {w z : List δ}, (w ++ a :: z).Nodup → splitAt a (w ++ a :: z) = (w, z)
  | [], _, _ => by simp [splitAt]
  | x :: ws, z, hnd => by
    rw [List.cons_append, List.nodup_cons] at hnd
    have hxa : x ≠ a := fun h ↦ hnd.1 (h ▸ List.mem_append_right ws List.mem_cons_self)
    simp only [List.cons_append, splitAt, hxa, ↓reduceIte, splitAt_append_cons a hnd.2]

/-- If the principal submatrix away from the maximum index `m` is Hermitian and row `m` equals row
`r` (`r ≠ m`), then `X.chenDet = 0` (even when column `m` is arbitrary). -/
theorem chenDet_eq_zero_of_row_max_eq_of_isHermitian {α : Type*} [Fintype α] [LinearOrder α]
    {m : α} (hm : ∀ x : α, x ≤ m) {X : Matrix α α ℍ[ℝ]}
    (hH : (X.submatrix (Subtype.val : {x : α // x ≠ m} → α) Subtype.val).IsHermitian)
    {r : α} (hr : r ≠ m) (hrow : X m = X r) : X.chenDet = 0 := by
  let β := {x : α // x ≠ m}; let H₀ : Matrix β β ℍ[ℝ] := X.submatrix Subtype.val Subtype.val
  let r' : β := ⟨r, hr⟩
  rw [chenDet_eq_nodupList_expansion hm X,
    ← Finset.sum_fiberwise Finset.univ (fun l : NodupList β ↦ l.val.getLast?), Fintype.sum_option]
  let F : NodupList β → ℍ[ℝ] := fun l ↦ ((-1 : ℤ) ^ l.val.length) •
    ((List.zipWith (fun i j ↦ X i j) (m :: l.val.map Subtype.val)
      (l.val.map Subtype.val ++ [m])).prod *
      (X.submatrix (Subtype.val : {x : α // x ≠ m ∧ ∀ y ∈ l.val, x ≠ y.1} → α)
        Subtype.val).chenDet)
  have hnone : (∑ l ∈ Finset.univ.filter (fun l : NodupList β ↦ l.val.getLast? = none), F l) =
      H₀.chenDet * X r' m := by
    let l_nil : NodupList β := ⟨[], List.nodup_nil⟩
    have hs : Finset.univ.filter (fun l : NodupList β ↦ l.val.getLast? = none) = {l_nil} := by
      ext l; simp [NodupList.ext_iff, List.getLast?_eq_none_iff, l_nil]
    rw [hs, Finset.sum_singleton]
    let e0 : β ≃o {x : α // x ≠ m ∧ ∀ y ∈ l_nil.val, x ≠ y.1} :=
      { toFun := fun x ↦ ⟨x.1, x.2, fun _ hy ↦ absurd hy List.not_mem_nil⟩
        invFun := fun x ↦ ⟨x.1, x.2.1⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hsub := chenDet_submatrix_orderIso e0
      (X.submatrix (Subtype.val : {x : α // x ≠ m ∧ ∀ y ∈ l_nil.val, x ≠ y.1} → α) Subtype.val)
    rw [Matrix.submatrix_submatrix] at hsub
    simp only [F, l_nil, List.length_nil, pow_zero, one_smul, List.map_nil, List.nil_append,
      List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil, mul_one]
    rw [← hsub, congrFun hrow m]; exact (hH.commute_chenDet (X r m)).eq.symm
  let U (y : β) (l₀ : NodupList {x : β // x ≠ y}) := {x : β // x ≠ y ∧ ∀ z ∈ l₀.val, x ≠ z.1}
  let G (y : β) (l₀ : NodupList {x : β // x ≠ y}) : ℍ[ℝ] := ((-1 : ℤ) ^ (l₀.val.length + 1)) •
    ((H₀.submatrix (Subtype.val : U y l₀ → β) Subtype.val).chenDet *
      (List.zipWith (fun i j ↦ H₀ i j) (r' :: l₀.val.map Subtype.val)
        (l₀.val.map Subtype.val ++ [y])).prod)
  have hfiber : ∀ y : β,
      (∑ l ∈ Finset.univ.filter (fun l : NodupList β ↦ l.val.getLast? = some y), F l) =
        (∑ l₀ : NodupList {x : β // x ≠ y}, G y l₀) * X y.1 m := fun y ↦ by
    rw [Finset.sum_mul]; symm
    refine Finset.sum_bij (fun l₀ _ ↦ ⟨l₀.val.map Subtype.val ++ [y], by
        rw [List.nodup_append]
        refine ⟨l₀.nodup.map Subtype.val_injective, List.nodup_singleton y, fun a ha b hb hEq ↦ ?_⟩
        rcases List.mem_map.mp ha with ⟨z, _, rfl⟩
        exact z.2 (hEq.trans (List.mem_singleton.mp hb))⟩)
      (fun l₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun l₁ _ l₂ _ h ↦ NodupList.ext (List.map_injective_iff.mpr Subtype.val_injective
        (List.append_cancel_right (congrArg NodupList.val h))))
      (fun l hl ↦ by
        have hne : l.val ≠ [] := fun h ↦ by
          have := (Finset.mem_filter.mp hl).2; simp [h] at this
        have hlast : l.val.getLast hne = y := Option.some.inj
          ((List.getLast?_eq_some_getLast hne).symm.trans (Finset.mem_filter.mp hl).2)
        have hdl := List.dropLast_append_getLast hne; rw [hlast] at hdl
        have hnd := hdl ▸ l.nodup; rw [List.nodup_append] at hnd
        have hd_ne : ∀ x ∈ l.val.dropLast, x ≠ y := fun x hx hEq ↦
          hnd.2.2 x hx y (@List.mem_singleton_self β y) hEq
        exact ⟨⟨l.val.dropLast.pmap Subtype.mk hd_ne, (List.nodup_map_iff Subtype.val_injective).mp
          (by rw [List.map_pmap, List.pmap_eq_map, List.map_id']; exact hnd.1)⟩,
          Finset.mem_univ _, NodupList.ext (by simp [List.map_pmap, List.pmap_eq_map, hdl])⟩)
      (fun l₀ _ ↦ ?_)
    let l' : NodupList β := ⟨l₀.val.map Subtype.val ++ [y], by
      rw [List.nodup_append]; exact ⟨l₀.nodup.map Subtype.val_injective, List.nodup_singleton y,
        fun a ha b hb hEq ↦ by
          rcases List.mem_map.mp ha with ⟨z, _, rfl⟩
          exact z.2 (hEq.trans (List.mem_singleton.mp hb))⟩⟩
    let U' := {x : α // x ≠ m ∧ ∀ z ∈ l'.val, x ≠ z.1}
    let eo : U y l₀ ≃ U' :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun z hz hEq ↦ by
          simp only [l', List.mem_append, List.mem_map, List.mem_singleton] at hz
          rcases hz with ⟨u, hu, rfl⟩ | rfl
          · exact x.2.2 u hu (Subtype.ext hEq)
          · exact x.2.1 (Subtype.ext hEq)⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩,
          fun hEq ↦ x.2.2 y (by simp [l']) (congrArg Subtype.val hEq),
          fun z hz hEq ↦ x.2.2 z.1 (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
            (congrArg Subtype.val hEq)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hU'_herm : (X.submatrix (Subtype.val : U' → α) Subtype.val).IsHermitian := by
      have hc : (Subtype.val : U' → α) = Subtype.val ∘ (fun x : U' ↦ (⟨x.1, x.2.1⟩ : β)) := rfl
      rw [hc, ← Matrix.submatrix_submatrix]; exact hH.submatrix _
    have hsub' : (H₀.submatrix (Subtype.val : U y l₀ → β) Subtype.val).chenDet =
        (X.submatrix (Subtype.val : U' → α) Subtype.val).chenDet := by
      have hsub := chenDet_submatrix_equiv_any inferInstance inferInstance hU'_herm eo
      have hc : (Subtype.val : U' → α) ∘ ⇑eo =
          (Subtype.val : β → α) ∘ (Subtype.val : U y l₀ → β) := rfl
      rw [Matrix.submatrix_submatrix, hc, ← Matrix.submatrix_submatrix] at hsub; exact hsub
    have hcomm := ((hH.submatrix (Subtype.val : U y l₀ → β)).commute_chenDet
      ((List.zipWith (fun i j ↦ H₀ i j) (r' :: l₀.val.map Subtype.val)
        (l₀.val.map Subtype.val ++ [y])).prod * X y.1 m)).eq
    have hzip := zipWith_X_eq_H0 hr X hrow y (l₀.val.map Subtype.val)
    have hmap2 : (l₀.val.map Subtype.val ++ [y]).map Subtype.val =
        (l₀.val.map Subtype.val).map Subtype.val ++ [y.1] := by simp
    have hlen : l'.val.length = l₀.val.length + 1 := by simp [l']
    change G y l₀ * X y.1 m = F l'; dsimp only [G, F]
    rw [hlen, smul_mul_assoc, mul_assoc, hcomm, hsub']; congr 2
    change _ = (List.zipWith (fun i j ↦ X i j)
      (m :: (l₀.val.map Subtype.val ++ [y]).map Subtype.val)
      ((l₀.val.map Subtype.val ++ [y]).map Subtype.val ++ [m])).prod
    rw [hmap2, hzip]
  have hr_term : (∑ l₀ : NodupList {x : β // x ≠ r'}, G r' l₀) * X r' m =
      - (H₀.chenDet * X r' m) := by
    have hsum : (∑ l₀ : NodupList {x : β // x ≠ r'}, G r' l₀) = - H₀.chenDet := by
      rw [withTop_equiv_chenDet_eq hH r', ← Finset.sum_neg_distrib]
      refine sum_congr_any fun l₀ ↦ ?_
      have hcomm := ((hH.submatrix (Subtype.val : U r' l₀ → β)).commute_chenDet
        (List.zipWith (fun i j ↦ H₀ i j) (r' :: l₀.val.map Subtype.val)
          (l₀.val.map Subtype.val ++ [r'])).prod).eq
      dsimp only [G]; rw [hcomm, pow_succ, mul_neg_one, neg_smul, chenDet_congr_fintype]
    rw [hsum, neg_mul]
  have hne_term : ∀ y ∈ Finset.univ.erase r',
      (∑ l₀ : NodupList {x : β // x ≠ y}, G y l₀) * X y.1 m = 0 := fun y hy ↦ by
    have hyr : y ≠ r' := (Finset.mem_erase.mp hy).1; let r'' : {x : β // x ≠ y} := ⟨r', hyr.symm⟩
    suffices hzero : (∑ l₀ : NodupList {x : β // x ≠ y}, G y l₀) = 0 by rw [hzero, zero_mul]
    let s₂ := Finset.univ.filter (fun l₀ : NodupList {x : β // x ≠ y} ↦ r'' ∈ l₀.val)
    let s₁ := Finset.univ.filter (fun l₀ : NodupList {x : β // x ≠ y} ↦ r'' ∉ l₀.val)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l₀ : NodupList {x : β // x ≠ y} ↦
      r'' ∈ l₀.val), add_comm]; refine add_eq_zero_iff_eq_neg.mpr ?_
    change (∑ z ∈ s₁, G y z) = - ∑ l₀ ∈ s₂, G y l₀
    let r_U (z : {z : NodupList {x : β // x ≠ y} // z ∈ s₁}) : U y z.1 :=
      ⟨r', hyr.symm,
        fun u hu hEq ↦ (Finset.mem_filter.mp z.2).2 ((Subtype.ext hEq : r'' = u) ▸ hu)⟩
    let liftU (z : {z : NodupList {x : β // x ≠ y} // z ∈ s₁})
        (u : {u : U y z.1 // u ≠ r_U z}) : {x : β // x ≠ y} := ⟨u.1.1, u.1.2.1⟩
    have hlift_inj : ∀ z, Function.Injective (liftU z) := fun _ _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : {x : β // x ≠ y} → β) h))
    have hset1 : (∑ z ∈ s₁, G y z) = ∑ p ∈ s₁.attach.sigma (fun z ↦
        (Finset.univ : Finset (NodupList {u : U y z.1 // u ≠ r_U z}))),
        ((-1 : ℤ) ^ (p.1.1.val.length + 1 + p.2.val.length)) •
          (((H₀.submatrix (Subtype.val : U y p.1.1 → β) Subtype.val).submatrix
            (Subtype.val : {u : U y p.1.1 // u ≠ r_U p.1 ∧ ∀ v ∈ p.2.val, u ≠ v.1} → U y p.1.1)
            Subtype.val).chenDet *
            ((List.zipWith (fun i j ↦ H₀ i j) (r' :: p.2.val.map (fun u ↦ u.1.1))
              (p.2.val.map (fun u ↦ u.1.1) ++ [r'])).prod *
              (List.zipWith (fun i j ↦ H₀ i j) (r' :: p.1.1.val.map Subtype.val)
                (p.1.1.val.map Subtype.val ++ [y])).prod)) := by
      rw [← Finset.sum_attach s₁ (fun z ↦ G y z), Finset.sum_sigma]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [G]; rw [withTop_equiv_chenDet_eq (hH.submatrix (Subtype.val : U y z.1 → β))
        (r_U z), Finset.sum_mul, Finset.smul_sum]; refine sum_congr_any fun w ↦ ?_
      let V := {u : U y z.1 // u ≠ r_U z ∧ ∀ v ∈ w.val, u ≠ v.1}
      have hcomm := (((hH.submatrix (Subtype.val : U y z.1 → β)).submatrix
        (Subtype.val : V → U y z.1)).commute_chenDet
        (List.zipWith (fun i j ↦ (H₀.submatrix (Subtype.val : U y z.1 → β) Subtype.val) i j)
          (r_U z :: w.val.map Subtype.val) (w.val.map Subtype.val ++ [r_U z])).prod).eq
      have hzip : (List.zipWith (fun i j ↦ (H₀.submatrix (Subtype.val : U y z.1 → β)
            Subtype.val) i j) (r_U z :: w.val.map Subtype.val)
            (w.val.map Subtype.val ++ [r_U z])).prod =
          (List.zipWith (fun i j ↦ H₀ i j) (r' :: w.val.map (fun u ↦ u.1.1))
            (w.val.map (fun u ↦ u.1.1) ++ [r'])).prod := by
        have hz := congrArg List.prod (zipWith_submatrix_map H₀ (Subtype.val : U y z.1 → β)
          (r_U z) (w.val.map Subtype.val) (r_U z))
        simpa only [Matrix.submatrix_apply, List.map_map, Function.comp_def, r_U] using hz
      rw [smul_mul_assoc, smul_smul, ← pow_add, chenDet_congr_fintype, ← hcomm, hzip, mul_assoc]
    have hnd_concat : ∀ (z : {z : NodupList {x : β // x ≠ y} // z ∈ s₁})
        (w : NodupList {u : U y z.1 // u ≠ r_U z}),
        (w.val.map (liftU z) ++ r'' :: z.1.val).Nodup := fun z w ↦ by
      rw [List.nodup_append]
      refine ⟨w.nodup.map (hlift_inj z), List.nodup_cons.mpr ⟨(Finset.mem_filter.mp z.2).2,
        z.1.nodup⟩, fun a ha b hb hEq ↦ ?_⟩
      rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
      rcases List.mem_cons.mp hb with rfl | hbz
      · exact u.2 (Subtype.ext (congrArg (Subtype.val : {x : β // x ≠ y} → β) hEq))
      · exact u.1.2.2 b hbz (congrArg (Subtype.val : {x : β // x ≠ y} → β) hEq)
    rw [hset1, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ ↦
        ⟨p.2.val.map (liftU p.1) ++ r'' :: p.1.1.val, hnd_concat p.1 p.2⟩)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        List.mem_append_right _ List.mem_cons_self⟩)
      (fun ⟨z₁, w₁⟩ _ ⟨z₂, w₂⟩ _ hEq ↦ by
        have hval := congrArg (splitAt r'' ∘ NodupList.val) hEq
        dsimp only [Function.comp_def] at hval
        rw [splitAt_append_cons r'' (hnd_concat z₁ w₁),
          splitAt_append_cons r'' (hnd_concat z₂ w₂)] at hval
        obtain rfl : z₁ = z₂ := Subtype.ext (NodupList.ext (congrArg Prod.snd hval))
        exact congrArg (Sigma.mk z₁) (NodupList.ext
          (List.map_injective_iff.mpr (hlift_inj z₁) (congrArg Prod.fst hval))))
      (fun l₀ hl₀ ↦ by
        have hr_in : r'' ∈ l₀.val := (Finset.mem_filter.mp hl₀).2
        have hsp := splitAt_eq r'' hr_in
        obtain ⟨h1, h2, h3⟩ := not_mem_splitAt r'' l₀.nodup hr_in
        have hnd3 := List.nodup_append.mp h3
        let z : {z : NodupList {x : β // x ≠ y} // z ∈ s₁} :=
          ⟨⟨(splitAt r'' l₀.val).2, hnd3.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        have hmk : ∀ x ∈ (splitAt r'' l₀.val).1,
            x ≠ r'' ∧ ∀ v ∈ z.1.val, x.1 ≠ v.1 := fun x hx ↦
          ⟨fun hEq ↦ h1 (hEq ▸ hx), fun v hv hEq ↦ hnd3.2.2 x hx v hv (Subtype.ext hEq)⟩
        let mkU : ∀ x : {x : β // x ≠ y}, x ∈ (splitAt r'' l₀.val).1 →
            {u : U y z.1 // u ≠ r_U z} := fun x hx ↦
          ⟨⟨x.1, x.2, (hmk x hx).2⟩, fun hEq ↦ (hmk x hx).1 (Subtype.ext (congrArg
            (fun t : U y z.1 ↦ t.1) hEq))⟩
        have hmap_mkU : ((splitAt r'' l₀.val).1.pmap mkU fun x hx ↦ hx).map (liftU z) =
            (splitAt r'' l₀.val).1 := by simp [List.map_pmap, liftU, mkU]
        let w : NodupList {u : U y z.1 // u ≠ r_U z} :=
          ⟨(splitAt r'' l₀.val).1.pmap mkU fun x hx ↦ hx,
            (List.nodup_map_iff (hlift_inj z)).mp (hmap_mkU.symm ▸ hnd3.1)⟩
        exact ⟨⟨z, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩,
          NodupList.ext (by dsimp only [w]; rw [hmap_mkU, hsp])⟩)
      (fun ⟨z, w⟩ _ ↦ ?_)
    let l₀_val := w.val.map (liftU z) ++ r'' :: z.1.val
    let V1 := {u : U y z.1 // u ≠ r_U z ∧ ∀ v ∈ w.val, u ≠ v.1}
    let V2 := {x : β // x ≠ y ∧ ∀ t ∈ l₀_val, x ≠ t.1}
    let eV : V1 ≃ V2 :=
      { toFun := fun u ↦ ⟨u.1.1, u.1.2.1, fun t ht hEq ↦ by
          simp only [l₀_val, List.mem_append, List.mem_map, List.mem_cons] at ht
          rcases ht with ⟨v, hv, rfl⟩ | rfl | htz
          · exact u.2.2 v hv (Subtype.ext hEq)
          · exact u.2.1 (Subtype.ext hEq)
          · exact u.1.2.2 t htz hEq⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1, fun t ht hEq ↦
            x.2.2 t (List.mem_append_right _ (List.mem_cons_of_mem _ ht)) hEq⟩,
          fun hEq ↦ x.2.2 r'' (List.mem_append_right _ List.mem_cons_self)
            (congrArg (fun t : U y z.1 ↦ t.1) hEq),
          fun v hv hEq ↦ x.2.2 (liftU z v)
            (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
            (congrArg (fun t : U y z.1 ↦ t.1) hEq)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hsub := chenDet_submatrix_equiv_any inferInstance inferInstance
      (hH.submatrix (Subtype.val : V2 → β)) eV
    rw [Matrix.submatrix_submatrix] at hsub
    have hsub' : ((H₀.submatrix (Subtype.val : U y z.1 → β) Subtype.val).submatrix
        (Subtype.val : V1 → U y z.1) Subtype.val).chenDet =
        (H₀.submatrix (Subtype.val : V2 → β) Subtype.val).chenDet := by
      have hc : (Subtype.val : V2 → β) ∘ ⇑eV =
          (Subtype.val : U y z.1 → β) ∘ (Subtype.val : V1 → U y z.1) := rfl
      rw [← hsub, hc, ← Matrix.submatrix_submatrix]
    have hmap_val : l₀_val.map Subtype.val =
        w.val.map (fun u ↦ u.1.1) ++ r' :: z.1.val.map Subtype.val := by
      simp [l₀_val, liftU, r'', List.map_map, Function.comp_def]
    have hlen : l₀_val.length + 1 = (z.1.val.length + 1 + w.val.length) + 1 := by
      simp [l₀_val]; omega
    dsimp only [G]; rw [hlen, pow_succ, mul_neg_one, neg_smul, neg_neg, hsub', hmap_val,
      zipWith_append_middle H₀ r' r' (w.val.map fun u ↦ u.1.1) (z.1.val.map Subtype.val) y]
  change (∑ l ∈ Finset.univ.filter (fun l : NodupList β ↦ l.val.getLast? = none), F l) +
    ∑ y : β, (∑ l ∈ Finset.univ.filter (fun l : NodupList β ↦ l.val.getLast? = some y), F l) = 0
  rw [hnone]; simp_rw [hfiber]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r'), hr_term,
    Finset.sum_eq_zero hne_term, add_zero, add_neg_cancel]

/-- Specialization of row-duplication vanishing to `Fin (n + 1)` at the last row `Fin.last n`. -/
theorem chenDet_eq_zero_of_row_last_eq_of_isHermitian {n : ℕ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]}
    (hH : (X.submatrix Fin.castSucc Fin.castSucc).IsHermitian)
    (r : Fin n) (hrow : X (Fin.last n) = X r.castSucc) : X.chenDet = 0 := by
  let e : {x : Fin (n + 1) // x ≠ Fin.last n} ≃ Fin n :=
    { toFun := fun x ↦ x.1.castPred x.2, invFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      left_inv := fun x ↦ Subtype.ext (Fin.castSucc_castPred x.1 x.2)
      right_inv := fun _ ↦ Fin.castPred_castSucc }
  have hH' : (X.submatrix (Subtype.val : {x : Fin (n + 1) // x ≠ Fin.last n} → Fin (n + 1))
      Subtype.val).IsHermitian := by
    have hc : (Subtype.val : {x : Fin (n + 1) // x ≠ Fin.last n} → Fin (n + 1)) =
        Fin.castSucc ∘ ⇑e := funext fun x ↦ (Fin.castSucc_castPred x.1 x.2).symm
    rw [hc]; exact hH.submatrix e
  exact chenDet_eq_zero_of_row_max_eq_of_isHermitian Fin.le_last hH' (Fin.castSucc_ne_last r) hrow

/-- A Hermitian quaternionic matrix with two equal rows has zero Chen determinant. -/
theorem IsHermitian.chenDet_eq_zero_of_row_eq {α : Type*} [Fintype α] [LinearOrder α]
    {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) {i j : α} (hij : i ≠ j) (hrow : H i = H j) :
    H.chenDet = 0 := by
  let e : WithTop {x : α // x ≠ i} ≃ α :=
    { toFun := WithTop.recTopCoe i Subtype.val
      invFun := fun x ↦ if hx : x = i then ⊤ else (⟨x, hx⟩ : {x : α // x ≠ i})
      left_inv := fun z ↦ by induction z using WithTop.recTopCoe with
        | top => simp
        | coe x => simp [x.2]
      right_inv := fun x ↦ by by_cases hx : x = i <;> simp [hx] }
  rw [← hH.chenDet_submatrix_equiv e]
  let r : WithTop {x : α // x ≠ i} := (⟨j, hij.symm⟩ : {x : α // x ≠ i})
  have hrow' : (H.submatrix e e) ⊤ = (H.submatrix e e) r := by
    funext k; simp only [Matrix.submatrix_apply, e, r, Equiv.coe_fn_mk, WithTop.recTopCoe_top,
      WithTop.recTopCoe_coe]
    exact congrFun hrow (WithTop.recTopCoe i Subtype.val k)
  exact chenDet_eq_zero_of_row_max_eq_of_isHermitian (fun _ ↦ le_top)
    ((hH.submatrix e).submatrix Subtype.val) WithTop.coe_ne_top hrow'

/-- A Hermitian quaternionic matrix with two equal columns has zero Chen determinant. -/
theorem IsHermitian.chenDet_eq_zero_of_col_eq {α : Type*} [Fintype α] [LinearOrder α]
    {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian) {i j : α} (hij : i ≠ j)
    (hcol : (fun k ↦ H k i) = (fun k ↦ H k j)) : H.chenDet = 0 := by
  have hrow : H i = H j := funext fun k ↦ by
    rw [← hH.apply i k, ← hH.apply j k, congrFun hcol k]
  exact hH.chenDet_eq_zero_of_row_eq hij hrow
end RowDuplicationVanishing

end Matrix
