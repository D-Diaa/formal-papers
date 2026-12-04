module

public import PaperLib.FieldTheory.GaloisGroups.DisjointCritWreath.PolynomialTower
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree

import Mathlib.FieldTheory.SeparableClosure
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RatFunc

/-!
# Constant-Field Descent for Iterated Preimage Extensions

Let $K$ be an arbitrary field (of arbitrary characteristic, not necessarily perfect) and
$(p, q) \in K[X]^2$ a rational map pair of formal degree $d \ge 1$ with nonvanishing Wronskian
$W(p, q) \ne 0$. Given an overfield $E / \mathrm{RatFunc}\,K$ in which the level-$1$ preimage
polynomial $F_1(X) = p(X) - t\,q(X)$ splits, write $L_n = (\mathrm{RatFunc}\,K)(F_n^{-1}(0))
\subseteq E$, let $F = L_1 \cap \overline{K}$ be the relative algebraic closure of $K$ in $L_1$
(`Polynomial.preimageConstField`), and let $F(t) = (\mathrm{RatFunc}\,K)(F) \subseteq L_1$
(`Polynomial.preimageConstFunctionField`).

This module establishes the characteristic-free constant-field descent theorems needed to pass
between $F(t)$ and $\overline{K}(t)$:

1. **Tower inclusion and structural properties of the constant field**:
   For every $n \ge 1$ such that $F_n$ splits in $E$, $L_1 \le L_n$
   (`Polynomial.adjoin_rootSet_iteratedPreimagePoly_one_le`) and hence $F(t) \le L_n$.
   The constant field $F = L_1 \cap \overline{K}$ is finite, normal, and separable over $K$
   (`Polynomial.finiteDimensional_preimageConstField`, `Polynomial.normal_preimageConstField`,
   `Polynomial.isSeparable_preimageConstField`), even when $K$ is imperfect in positive
   characteristic.
2. **Exact level-$1$ invariance and level-$n$ lower bound over $\overline{K}$**:
   Splitting the extension $F \hookrightarrow \overline{K}$ across the separable closure
   $F^{\mathrm{sep}} \subseteq \overline{K}$ and applying Stichtenoth's constant-extension degree
   preservation for separable exact extensions together with linear disjointness of separable
   and purely inseparable extensions yields the exact level-$1$ equality
   $[L_1 : F(t)] = [E_{1,\overline{K}} : \mathrm{RatFunc}\,\overline{K}]$ and the unconditional
   level-$n$ lower bound
   $[E_{n,\overline{K}} : \mathrm{RatFunc}\,\overline{K}] \le [L_n : F(t)]$.
3. **Tower-degree lower bounds under disjoint critical orbits**:
   Combining constant descent with the geometric and tame-polynomial tower theorems yields
   $[L_1 : F(t)]^{\sum_{k < n} d^k} \le [L_n : F(t)]$ for all $n \ge 1$ under disjoint
   projective critical orbits on $\mathbb{P}^1(\overline{K})$ (arbitrary characteristic) and for
   polynomials $p$ with $(d : K) \ne 0$ and disjoint affine critical orbits on $\overline{K}$.

## Main declarations

* `Polynomial.preimageConstField`, `Polynomial.preimageConstField_def`,
  `Polynomial.mem_preimageConstField_iff`
* `Polynomial.preimageConstFunctionField`, `Polynomial.preimageConstFunctionField_def`
* `Polynomial.adjoin_rootSet_iteratedPreimagePoly_one_le`,
  `Polynomial.preimageConstFunctionField_le_adjoin_rootSet_one`,
  `Polynomial.preimageConstFunctionField_le_adjoin_rootSet`
* `Polynomial.finiteDimensional_preimageConstField`, `Polynomial.normal_preimageConstField`,
  `Polynomial.isSeparable_preimageConstField`
* `Polynomial.finrank_adjoin_rootSet_one_over_preimageConstFunctionField_eq`,
  `Polynomial.finrank_adjoin_rootSet_over_preimageConstFunctionField_ge`
* `Polynomial.pow_sum_finrank_le_finrank_of_disjoint_critOrbits`,
  `Polynomial.pow_sum_finrank_le_finrank_one_right_of_disjoint_affineCritOrbits`
-/

@[expose] public section

open Polynomial IntermediateField Module

namespace Polynomial

section ConstantFieldDefs

variable {K : Type*} [Field K]

/-- The **constant field** $F = L_1 \cap \overline{K}$ of the level-$1$ preimage splitting field
$L_1 = (\mathrm{RatFunc}\,K)(F_1^{-1}(0)) \subseteq E$, consisting of all elements of $L_1$ that
are algebraic over $K$. -/
noncomputable def preimageConstField (d : ℕ) (p q : K[X]) (E : Type*) [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E] : IntermediateField K E where
  carrier :=
    {x : E | x ∈ IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) ∧ IsAlgebraic K x}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, hx.2.add hy.2⟩
  zero_mem' := ⟨zero_mem _, isAlgebraic_zero⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, hx.2.mul hy.2⟩
  one_mem' := ⟨one_mem _, isAlgebraic_one⟩
  inv_mem' _ hx := ⟨inv_mem hx.1, hx.2.inv⟩
  algebraMap_mem' a :=
    ⟨IsScalarTower.algebraMap_apply K (RatFunc K) E a ▸ IntermediateField.algebraMap_mem _ _,
      isAlgebraic_algebraMap a⟩

/-- Definitional unfolding of `Polynomial.preimageConstField`. -/
lemma preimageConstField_def (d : ℕ) (p q : K[X]) (E : Type*) [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E] :
    (preimageConstField d p q E : Set E) =
      {x : E | x ∈ IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) ∧ IsAlgebraic K x} :=
  rfl

/-- Membership characterization for `Polynomial.preimageConstField`. -/
@[simp, grind =]
lemma mem_preimageConstField_iff {E : Type*} [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E] {d : ℕ} {p q : K[X]} {x : E} :
    x ∈ preimageConstField d p q E ↔
      x ∈ IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) ∧ IsAlgebraic K x :=
  Iff.rfl

/-- The **constant-extended rational function field** $F(t) = (\mathrm{RatFunc}\,K)(F) \le L_1$
inside $E$, generated over `RatFunc K` by `preimageConstField d p q E`. -/
noncomputable def preimageConstFunctionField (d : ℕ) (p q : K[X]) (E : Type*) [Field E]
    [Algebra K E] [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E] :
    IntermediateField (RatFunc K) E :=
  IntermediateField.adjoin (RatFunc K) (preimageConstField d p q E : Set E)

/-- Definitional unfolding of `Polynomial.preimageConstFunctionField`. -/
lemma preimageConstFunctionField_def (d : ℕ) (p q : K[X]) (E : Type*) [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E] :
    preimageConstFunctionField d p q E =
      IntermediateField.adjoin (RatFunc K) (preimageConstField d p q E : Set E) := rfl

/-- `preimageConstFunctionField d p q E` is contained in the level-$1$ preimage splitting field
$L_1$. -/
theorem preimageConstFunctionField_le_adjoin_rootSet_one (d : ℕ) (p q : K[X]) (E : Type*)
    [Field E] [Algebra K E] [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E] :
    preimageConstFunctionField d p q E ≤
      IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) :=
  IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ hx.1

variable {E : Type*} [Field E] [Algebra K E] [Algebra (RatFunc K) E]
  [IsScalarTower K (RatFunc K) E]

/-- For every $n \ge 1$ such that $F_n$ splits in $E$ (with $d \ge 1$ and $W(p, q) \ne 0$), the
level-$1$ preimage splitting field $L_1$ is contained in $L_n$. -/
theorem adjoin_rootSet_iteratedPreimagePoly_one_le {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) ≤
      IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  refine IntermediateField.adjoin_le_iff.mpr fun u hu ↦ ?_
  have hdvd := iteratedPreimagePoly_dvd_succ_of_mem_rootSet_one hd h hW m hu
  have hsplit_u : (iteratedPreimagePoly d p q m u).Splits :=
    hsplit.of_dvd (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h (m + 1) ht)) hdvd
  have hu_tr : Transcendental K u := transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht hu
  have hdeg_pos : 0 < (iteratedPreimagePoly d p q m u).natDegree := by
    rw [natDegree_iteratedPreimagePoly h m hu_tr]
    exact one_le_pow₀ hd
  have hrc_pos : 0 < (iteratedPreimagePoly d p q m u).roots.card := by
    rw [splits_iff_card_roots.mp hsplit_u]
    exact hdeg_pos
  obtain ⟨z, hz_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hrc_pos
  have hz_root_u : (iteratedPreimagePoly d p q m u).IsRoot z :=
    (mem_roots (iteratedPreimagePoly_ne_zero h m hu_tr)).mp hz_mem
  have hz_mem_m1 : z ∈ (iteratedPreimagePoly d p q (m + 1) (RatFunc.X : RatFunc K)).rootSet E := by
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h (m + 1) ht), aeval_def,
      eval₂_eq_eval_map]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz_root_u
  have hz_eq : aeval z (iterateP d p q m) = u * aeval z (iterateQ d p q m) := by
    have h0 := hz_root_u.eq_zero
    rw [← eval₂_id, ← @Algebra.algebraMap_self E _, ← aeval_def, aeval_iteratedPreimagePoly,
      @Algebra.algebraMap_self E _, RingHom.id_apply, sub_eq_zero] at h0
    exact h0
  have hq_ne : aeval z (iterateQ d p q m) ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hz_eq
    obtain ⟨a, b, hab⟩ := h.isCoprime_iterate m
    have h1 := congrArg (aeval z) hab
    simp [hz_eq, hq0] at h1
  have hu_eq : u = aeval z (iterateP d p q m) / aeval z (iterateQ d p q m) :=
    (eq_div_iff hq_ne).mpr hz_eq.symm
  have haev_mem : ∀ r : K[X], aeval z r ∈ IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q (m + 1) (RatFunc.X : RatFunc K)).rootSet E) := fun r ↦ by
    rw [aeval_def, Polynomial.eval₂_eq_sum]
    refine sum_mem fun k _ ↦ mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin _ _ hz_mem_m1) k)
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) E]
    exact IntermediateField.algebraMap_mem _ _
  rw [hu_eq]
  exact div_mem (haev_mem (iterateP d p q m)) (haev_mem (iterateQ d p q m))

/-- For every $n \ge 1$ such that $F_n$ splits in $E$, `preimageConstFunctionField d p q E` is
contained in $L_n$. -/
theorem preimageConstFunctionField_le_adjoin_rootSet {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    preimageConstFunctionField d p q E ≤
      IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet E) :=
  (preimageConstFunctionField_le_adjoin_rootSet_one d p q E).trans
    (adjoin_rootSet_iteratedPreimagePoly_one_le hd h hW hn hsplit)

end ConstantFieldDefs

section ConstantFieldProps

private noncomputable def preimageConstFieldEquivAlgebraicClosure {K : Type*} [Field K]
    (d : ℕ) (p q : K[X]) (E : Type*) [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E] :
    preimageConstField d p q E ≃ₐ[K]
      _root_.algebraicClosure K (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E)) where
  toFun x := ⟨⟨x.1, x.2.1⟩, mem_algebraicClosure_iff.mpr <|
    (isAlgebraic_algebraMap_iff
      (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E)).val.injective).mp
      x.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, by
    have hy := mem_algebraicClosure_iff.mp y.2
    exact hy.algHom ((IntermediateField.val _).restrictScalars K)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
  [IsScalarTower K (RatFunc K) E]

private lemma isSeparable_preimageConstField_elem {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    {x : E} (hxL1 : x ∈ IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E))
    (hxalg : IsAlgebraic K x) : IsSeparable K x := by
  set F1 := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
  set L1 := IntermediateField.adjoin (RatFunc K) (F1.rootSet E)
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  have hsep_F1 : F1.Separable := separable_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW 1 ht
  have _ : Algebra.IsSeparable (RatFunc K) L1 :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (RatFunc K) E).mpr fun y hy ↦
      hsep_F1.of_dvd (minpoly.dvd (RatFunc K) y (aeval_eq_zero_of_mem_rootSet hy))
  have hx_sep_RF : IsSeparable (RatFunc K) x := by
    let x1 : L1 := ⟨x, hxL1⟩
    have hx1 : IsSeparable (RatFunc K) x1 := Algebra.IsSeparable.isSeparable (RatFunc K) x1
    have hmin : minpoly (RatFunc K) x = minpoly (RatFunc K) x1 :=
      minpoly.algHom_eq L1.val Subtype.val_injective x1
    rw [IsSeparable, hmin]
    exact hx1
  have hmin_eq : (minpoly K x).map (algebraMap K (RatFunc K)) = minpoly (RatFunc K) x :=
    TauCeti.minpoly.map_algebraMap_of_isIntegrallyClosedIn
      (TauCeti.isIntegrallyClosedIn_ratFunc) hxalg.isIntegral
  have hsep_map : ((minpoly K x).map (algebraMap K (RatFunc K))).Separable := by
    rw [hmin_eq]
    exact hx_sep_RF
  exact (Polynomial.separable_map (algebraMap K (RatFunc K))).mp hsep_map

/-- The constant field `preimageConstField d p q E` is finite-dimensional over $K$. -/
theorem finiteDimensional_preimageConstField {d : ℕ} {p q : K[X]}
    (hsplit1 : ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    FiniteDimensional K (preimageConstField d p q E) := by
  set F1 := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
  set L1 := IntermediateField.adjoin (RatFunc K) (F1.rootSet E)
  have _ : IsSplittingField (RatFunc K) L1 F1 :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit1
  have _ : FiniteDimensional (RatFunc K) L1 := IsSplittingField.finiteDimensional L1 F1
  have hL1_ff : TauCeti.IsFunctionField K L1 :=
    (TauCeti.IsFunctionField.ratFunc K).finite_extension
  have _ : FiniteDimensional K (_root_.algebraicClosure K L1) :=
    hL1_ff.finiteDimensional_algebraicClosure
  exact (preimageConstFieldEquivAlgebraicClosure d p q E).symm.toLinearEquiv.finiteDimensional

/-- The constant field `preimageConstField d p q E` is separable over $K$ (even when $K$ is
imperfect). -/
theorem isSeparable_preimageConstField {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0) :
    Algebra.IsSeparable K (preimageConstField d p q E) := by
  refine ⟨fun x ↦ ?_⟩
  have hx := isSeparable_preimageConstField_elem hd h hW x.2.1 x.2.2
  have hmin : minpoly K x = minpoly K (x : E) :=
    (minpoly.algHom_eq (preimageConstField d p q E).val Subtype.val_injective x).symm
  rw [IsSeparable, hmin]
  exact hx

/-- The constant field `preimageConstField d p q E` is normal over $K$. -/
theorem normal_preimageConstField {d : ℕ} {p q : K[X]}
    (hsplit1 : ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    Normal K (preimageConstField d p q E) := by
  set F1 := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
  set L1 := IntermediateField.adjoin (RatFunc K) (F1.rootSet E)
  have _ : IsSplittingField (RatFunc K) L1 F1 :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit1
  have hnorm : Normal (RatFunc K) L1 := Normal.of_isSplittingField F1
  have _ : Algebra.IsAlgebraic K (preimageConstField d p q E) := ⟨fun x ↦
    (isAlgebraic_algebraMap_iff (preimageConstField d p q E).val.injective).mp x.2.2⟩
  refine ⟨fun x ↦ ?_⟩
  have hx_int : IsIntegral K (x : E) := x.2.2.isIntegral
  have hmin_map :
      (minpoly K (x : E)).map (algebraMap K (RatFunc K)) = minpoly (RatFunc K) (x : E) :=
    TauCeti.minpoly.map_algebraMap_of_isIntegrallyClosedIn
      TauCeti.isIntegrallyClosedIn_ratFunc hx_int
  have hmin_eq : minpoly K x = minpoly K (x : E) :=
    (minpoly.algHom_eq (preimageConstField d p q E).val Subtype.val_injective x).symm
  have hmin_L1 : ((minpoly K (x : E)).map (algebraMap K L1)).Splits := by
    let x1 : L1 := ⟨x.1, x.2.1⟩
    have hsp_RF := Normal.splits hnorm x1
    have hmin_x1 : minpoly (RatFunc K) x1 = minpoly (RatFunc K) (x : E) :=
      (minpoly.algHom_eq L1.val Subtype.val_injective x1).symm
    rw [hmin_x1, ← hmin_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hsp_RF
    exact hsp_RF
  let φ : preimageConstField d p q E →+* L1 :=
    { toFun := fun y ↦ ⟨y.1, y.2.1⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcomp_L1 : φ.comp (algebraMap K (preimageConstField d p q E)) = algebraMap K L1 :=
    RingHom.ext fun c ↦ Subtype.ext <| by
      change algebraMap K E c = algebraMap L1 E (algebraMap K L1 c)
      rw [← IsScalarTower.algebraMap_apply K L1 E]
  have hmap_eq : ((minpoly K x).map (algebraMap K (preimageConstField d p q E))).map φ =
      (minpoly K (x : E)).map (algebraMap K L1) := by
    rw [hmin_eq, Polynomial.map_map, hcomp_L1]
  refine Splits.of_splits_map φ (hmap_eq ▸ hmin_L1) fun r hr ↦ ?_
  rw [hmap_eq] at hr
  have hr_ne : (minpoly K (x : E)).map (algebraMap K L1) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hx_int)
  have hr_root : IsRoot ((minpoly K (x : E)).map (algebraMap K L1)) r :=
    isRoot_of_mem_roots hr
  have hr_ev : aeval (r : E) (minpoly K (x : E)) = 0 := by
    have hr0 := (congrArg L1.val hr_root.eq_zero).trans (map_zero L1.val)
    rw [eval_map, eval₂_eq_sum_range] at hr0
    rw [aeval_def, eval₂_eq_sum_range, ← hr0, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow]
    change (algebraMap K E) ((minpoly K (x : E)).coeff k) * (r : E) ^ k =
      algebraMap L1 E (algebraMap K L1 ((minpoly K (x : E)).coeff k)) * (r : E) ^ k
    rw [← IsScalarTower.algebraMap_apply K L1 E]
  have hr_alg : IsAlgebraic K (r : E) :=
    ⟨minpoly K (x : E), minpoly.ne_zero hx_int, hr_ev⟩
  exact ⟨⟨r.1, r.2, hr_alg⟩, rfl⟩

end ConstantFieldProps

section BaseChangeHelpers

/-- Polynomial-map preservation of `Polynomial.IsRationalMapPair`. -/
private lemma IsRationalMapPair.map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) :
    IsRationalMapPair d (p.map f) (q.map f) := by
  refine ⟨?_, ?_, h.isCoprime.map (Polynomial.mapRingHom f)⟩
  · rcases h.ne_zero_or_ne_zero with hp | hq
    · exact Or.inl ((Polynomial.map_ne_zero_iff f.injective).mpr hp)
    · exact Or.inr ((Polynomial.map_ne_zero_iff f.injective).mpr hq)
  · rw [natDegree_map_eq_of_injective f.injective, natDegree_map_eq_of_injective f.injective,
      h.max_natDegree]

/-- Polynomial-map preservation of `Polynomial.wronskian`. -/
lemma wronskian_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p q : R[X]) :
    wronskian (p.map f) (q.map f) = (wronskian p q).map f := by
  simp [wronskian, derivative_map]

/-- Polynomial-map preservation of `wronskian p q ≠ 0` along a field homomorphism. -/
lemma wronskian_map_ne_zero {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {p q : K[X]} (hW : wronskian p q ≠ 0) : wronskian (p.map f) (q.map f) ≠ 0 := by
  rw [wronskian_map]
  exact (Polynomial.map_ne_zero_iff f.injective).mpr hW

end BaseChangeHelpers

section ConstantDescentDegrees

open scoped IntermediateField

private lemma carrier_adjoin_const_X_eq_sub {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    {d : ℕ} {p q : K[X]}
    (L : IntermediateField (RatFunc K) E)
    (hkL : ∀ x ∈ preimageConstField d p q E, x ∈ L) :
    let k0 : IntermediateField K L :=
      { carrier := {y : L | (y : E) ∈ preimageConstField d p q E}
        add_mem' := fun hx hy ↦ (preimageConstField d p q E).add_mem hx hy
        zero_mem' := (preimageConstField d p q E).zero_mem
        mul_mem' := fun hx hy ↦ (preimageConstField d p q E).mul_mem hx hy
        one_mem' := (preimageConstField d p q E).one_mem
        inv_mem' := fun {_} hx ↦ (preimageConstField d p q E).inv_mem hx
        algebraMap_mem' := fun a ↦ by
          simpa [IsScalarTower.algebraMap_apply K L E] using
            (preimageConstField d p q E).algebraMap_mem a }
    let tL : L := algebraMap (RatFunc K) L RatFunc.X
    let FtL : IntermediateField (RatFunc K) L := IntermediateField.adjoin (RatFunc K) (k0 : Set L)
    (k0⟮tL⟯.toSubfield : Set L) = (FtL.toSubfield : Set L) ∧
      ((k0⟮tL⟯.toSubfield : Set L) =
        {y : L | (y : E) ∈ preimageConstFunctionField d p q E}) := by
  intro k0 tL FtL
  have hsub1 : (k0⟮tL⟯.toSubfield : Set L) = (FtL.toSubfield : Set L) := by
    apply SetLike.coe_set_eq.mpr
    apply le_antisymm
    · rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro x (⟨c, rfl⟩ | hx)
      · exact IntermediateField.subset_adjoin (RatFunc K) (k0 : Set L) c.2
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact FtL.algebraMap_mem RatFunc.X
    · rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro x (⟨r, rfl⟩ | hx)
      · have hr_mem : r ∈ (IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} :
            IntermediateField K (RatFunc K)) := by
          rw [RatFunc.adjoin_X]; exact IntermediateField.mem_top
        have hle : IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} ≤
            (k0⟮tL⟯.restrictScalars K).comap (IsScalarTower.toAlgHom K (RatFunc K) L) := by
          rw [IntermediateField.adjoin_le_iff]
          rintro y hy
          obtain rfl := Set.mem_singleton_iff.mp hy
          exact IntermediateField.mem_adjoin_simple_self k0 tL
        exact hle hr_mem
      · exact k0⟮tL⟯.algebraMap_mem (⟨x, hx⟩ : k0)
  have hmap : FtL.map L.val = preimageConstFunctionField d p q E := by
    rw [preimageConstFunctionField_def, IntermediateField.adjoin_map]
    congr 1
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, k0]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hkL x hx⟩, hx, rfl⟩⟩
  refine ⟨hsub1, hsub1.trans ?_⟩
  ext y
  rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, Set.mem_ofPred_eq, ← hmap,
    IntermediateField.mem_map]
  exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ (L.val.injective hzy) ▸ hz⟩

private lemma finrank_extendScalars_eq_finrank_adjoin_const_X
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    {d : ℕ} {p q : K[X]}
    (L : IntermediateField (RatFunc K) E)
    (hle : preimageConstFunctionField d p q E ≤ L)
    (k0 : Type*) [Field k0] [Algebra k0 L]
    (hk0_car : Set.range (algebraMap k0 L) = {y : L | (y : E) ∈ preimageConstField d p q E}) :
    Module.finrank (preimageConstFunctionField d p q E) (IntermediateField.extendScalars hle) =
      Module.finrank k0⟮algebraMap (RatFunc K) L RatFunc.X⟯ L := by
  have hkL : ∀ x ∈ preimageConstField d p q E, x ∈ L := fun x hx ↦
    hle (IntermediateField.subset_adjoin (RatFunc K) _ hx)
  obtain ⟨_, hcar2⟩ := carrier_adjoin_const_X_eq_sub L hkL
  set tL : L := algebraMap (RatFunc K) L RatFunc.X
  let k0_L : IntermediateField K L :=
    { carrier := {y : L | (y : E) ∈ preimageConstField d p q E}
      add_mem' := fun hx hy ↦ (preimageConstField d p q E).add_mem hx hy
      zero_mem' := (preimageConstField d p q E).zero_mem
      mul_mem' := fun hx hy ↦ (preimageConstField d p q E).mul_mem hx hy
      one_mem' := (preimageConstField d p q E).one_mem
      inv_mem' := fun {_} hx ↦ (preimageConstField d p q E).inv_mem hx
      algebraMap_mem' := fun a ↦ by
        simpa [IsScalarTower.algebraMap_apply K L E] using
          (preimageConstField d p q E).algebraMap_mem a }
  have hsub_eq : k0⟮tL⟯.toSubfield = k0_L⟮tL⟯.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield, hk0_car]
    congr 1
    ext y
    simp [k0_L]
  have hmem_iff : ∀ y : L, y ∈ k0⟮tL⟯ ↔ (y : E) ∈ preimageConstFunctionField d p q E := fun y ↦ by
    have h1 : y ∈ k0⟮tL⟯ ↔ y ∈ k0⟮tL⟯.toSubfield := Iff.rfl
    rw [h1, hsub_eq, ← IntermediateField.mem_toSubfield]
    change y ∈ (k0_L⟮tL⟯.toSubfield : Set L) ↔ _
    rw [hcar2]
    rfl
  let e_base : preimageConstFunctionField d p q E ≃+* k0⟮tL⟯ :=
    { toFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, (hmem_iff ⟨x.1, hle x.2⟩).mpr x.2⟩
      invFun := fun y ↦ ⟨y.1.1, (hmem_iff y.1).mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e_top : IntermediateField.extendScalars hle ≃+* L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun y ↦ ⟨y.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact Algebra.finrank_eq_of_equiv_equiv e_base e_top (RingHom.ext fun _ ↦ rfl)

private lemma constantExtension_isSplittingField_finrank
    {K k0 L : Type*} [Field K] [Field k0] [Field L]
    [Algebra K k0] [Algebra K L]
    [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) (n : ℕ)
    (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) L)).Splits)
    (hL_gen : IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet L) = ⊤)
    (ι_F : k0 →ₐ[K] AlgebraicClosure K)
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [Algebra L Ω] [Algebra k0 Ω]
    [IsScalarTower K L Ω] [IsScalarTower K k0 Ω]
    [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsScalarTower (RatFunc K) L Ω] :
    let Kbar := AlgebraicClosure K
    let _ : Algebra k0 Kbar := ι_F.toRingHom.toAlgebra
    have _ : Algebra.IsAlgebraic K Kbar := AlgebraicClosure.isAlgebraic K
    have _ : IsScalarTower K k0 Kbar := IsScalarTower.of_algebraMap_eq fun c ↦ (ι_F.commutes c).symm
    have _ : Algebra.IsAlgebraic k0 Kbar :=
      @Algebra.IsAlgebraic.tower_top K k0 Kbar _ _ _ _ _ _ _ (AlgebraicClosure.isAlgebraic K)
    let ι_Kbar : Kbar →ₐ[k0] Ω := IsAlgClosed.lift
    let _ : Algebra Kbar Ω := ι_Kbar.toRingHom.toAlgebra
    have _ : IsScalarTower k0 Kbar Ω :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (ι_Kbar.commutes c).symm
    let Cbar := TauCeti.constantCompositum L Kbar Ω
    let _ : Algebra Kbar Cbar := TauCeti.constantCompositumAlgebra L Kbar Ω
    have _ : IsScalarTower Kbar Cbar Ω := TauCeti.isScalarTower_constantCompositum L Kbar Ω
    let tC : Cbar := algebraMap L Cbar (algebraMap (RatFunc K) L RatFunc.X)
    let pBar := p.map (algebraMap K Kbar)
    let qBar := q.map (algebraMap K Kbar)
    let Ωbar := AlgebraicClosure (RatFunc Kbar)
    Module.finrank Kbar⟮tC⟯ Cbar =
      Module.finrank (RatFunc Kbar)
        (IntermediateField.adjoin (RatFunc Kbar)
          ((iteratedPreimagePoly d pBar qBar n (RatFunc.X : RatFunc Kbar)).rootSet Ωbar)) := by
  intro Kbar _ _ _ _ ι_Kbar _ _ Cbar _ _ tC pBar qBar Ωbar
  have _ : IsScalarTower K Kbar Ω := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K Ω c = ι_Kbar (algebraMap K Kbar c)
    rw [(ι_F.commutes c).symm]
    change algebraMap K Ω c = ι_Kbar (algebraMap k0 Kbar (algebraMap K k0 c))
    rw [ι_Kbar.commutes, ← IsScalarTower.algebraMap_apply K k0 Ω]
  have _ : IsScalarTower K Kbar Cbar := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change (algebraMap K Cbar c : Ω) = (algebraMap Kbar Cbar (algebraMap K Kbar c) : Ω)
    have h1 : (algebraMap K Cbar c : Ω) = algebraMap K Ω c := rfl
    have h2 : (algebraMap Kbar Cbar (algebraMap K Kbar c) : Ω) =
        algebraMap Kbar Ω (algebraMap K Kbar c) := rfl
    rw [h1, h2, ← IsScalarTower.algebraMap_apply K Kbar Ω]
  have _ : Algebra.IsIntegral K Kbar := Algebra.IsAlgebraic.isIntegral
  have htC_tr : Transcendental Kbar tC := by
    have ht_Ω : Transcendental K (tC : Ω) := by
      have ht_eq : (tC : Ω) = algebraMap (RatFunc K) Ω RatFunc.X :=
        (IsScalarTower.algebraMap_apply (RatFunc K) L Ω RatFunc.X).symm
      rw [ht_eq]
      exact RatFunc.transcendental_X.algHom (Algebra.algHom K (RatFunc K) Ω)
        (FaithfulSMul.algebraMap_injective (RatFunc K) Ω)
    have ht_Kbar : Transcendental Kbar (tC : Ω) := fun halg ↦
      ht_Ω (isAlgebraic_iff_isIntegral.mpr
        (isIntegral_trans (R := K) (A := Kbar) _ halg.isIntegral))
    exact (transcendental_algebraMap_iff (algebraMap Cbar Ω).injective).mp ht_Kbar
  let _ : Algebra (RatFunc Kbar) Cbar := TauCeti.ratFuncAlgebraOfTranscendental htC_tr
  have _ : IsScalarTower Kbar (RatFunc Kbar) Cbar :=
    TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental htC_tr
  have hrank_X : Module.finrank Kbar⟮tC⟯ Cbar = Module.finrank (RatFunc Kbar) Cbar := by
    rw [← TauCeti.finrank_adjoin_algebraMap_X (k := Kbar) (F := Cbar),
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X htC_tr]
  set Fn := iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)
  set FnBar := iteratedPreimagePoly d pBar qBar n (RatFunc.X : RatFunc Kbar)
  have hcomp_hom : ((algebraMap (RatFunc Kbar) Cbar).comp (algebraMap Kbar (RatFunc Kbar))).comp
      (algebraMap K Kbar) = ((algebraMap L Cbar).comp (algebraMap (RatFunc K) L)).comp
      (algebraMap K (RatFunc K)) := by
    ext c
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply Kbar (RatFunc Kbar) Cbar,
      ← IsScalarTower.algebraMap_apply K Kbar Cbar,
      ← IsScalarTower.algebraMap_apply K (RatFunc K) L,
      ← IsScalarTower.algebraMap_apply K L Cbar]
  have hpoly_eq : FnBar.map (algebraMap (RatFunc Kbar) Cbar) =
      Fn.map ((algebraMap L Cbar).comp (algebraMap (RatFunc K) L)) := by
    have hX_eq : algebraMap (RatFunc Kbar) Cbar (RatFunc.X : RatFunc Kbar) =
        ((algebraMap L Cbar).comp (algebraMap (RatFunc K) L)) (RatFunc.X : RatFunc K) :=
      TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X htC_tr
    simp only [FnBar, Fn, iteratedPreimagePoly_def, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_map, hX_eq]
    have hP_eq : ((iterateP d pBar qBar n).map
          ((algebraMap (RatFunc Kbar) Cbar).comp (algebraMap Kbar (RatFunc Kbar)))) =
        (iterateP d p q n).map
          (((algebraMap L Cbar).comp (algebraMap (RatFunc K) L)).comp
            (algebraMap K (RatFunc K))) := by
      rw [show iterateP d pBar qBar n = (iterateP d p q n).map (algebraMap K Kbar) from
            (map_iterateP (algebraMap K Kbar) d p q n).symm,
          Polynomial.map_map, hcomp_hom]
    have hQ_eq : ((iterateQ d pBar qBar n).map
          ((algebraMap (RatFunc Kbar) Cbar).comp (algebraMap Kbar (RatFunc Kbar)))) =
        (iterateQ d p q n).map
          (((algebraMap L Cbar).comp (algebraMap (RatFunc K) L)).comp
            (algebraMap K (RatFunc K))) := by
      rw [show iterateQ d pBar qBar n = (iterateQ d p q n).map (algebraMap K Kbar) from
            (map_iterateQ (algebraMap K Kbar) d p q n).symm,
          Polynomial.map_map, hcomp_hom]
    rw [hP_eq, hQ_eq]
  have hsp_Cbar : (FnBar.map (algebraMap (RatFunc Kbar) Cbar)).Splits := by
    rw [hpoly_eq, ← Polynomial.map_map]
    exact hsplit.map (algebraMap L Cbar)
  set A := IntermediateField.adjoin (RatFunc Kbar) (FnBar.rootSet Cbar)
  have hL_to_A : ∀ y : L, algebraMap L Cbar y ∈ A := by
    have hFnBar_ne : FnBar ≠ 0 :=
      iteratedPreimagePoly_ne_zero (h.map (algebraMap K Kbar)) n RatFunc.transcendental_X
    have hRF_to_A : ∀ r : RatFunc K, algebraMap L Cbar (algebraMap (RatFunc K) L r) ∈ A := by
      let subRF : IntermediateField K (RatFunc K) :=
        { carrier := {r : RatFunc K | algebraMap L Cbar (algebraMap (RatFunc K) L r) ∈ A}
          add_mem' := fun hx hy ↦ by
            change algebraMap L Cbar (algebraMap (RatFunc K) L (_ + _)) ∈ A
            rw [map_add, map_add]; exact A.add_mem hx hy
          zero_mem' := by
            change algebraMap L Cbar (algebraMap (RatFunc K) L 0) ∈ A
            rw [map_zero, map_zero]; exact A.zero_mem
          mul_mem' := fun hx hy ↦ by
            change algebraMap L Cbar (algebraMap (RatFunc K) L (_ * _)) ∈ A
            rw [map_mul, map_mul]; exact A.mul_mem hx hy
          one_mem' := by
            change algebraMap L Cbar (algebraMap (RatFunc K) L 1) ∈ A
            rw [map_one, map_one]; exact A.one_mem
          inv_mem' := fun {_} hx ↦ by
            change algebraMap L Cbar (algebraMap (RatFunc K) L _⁻¹) ∈ A
            rw [map_inv₀, map_inv₀]; exact A.inv_mem hx
          algebraMap_mem' := fun c ↦ by
            change algebraMap L Cbar (algebraMap (RatFunc K) L (algebraMap K (RatFunc K) c)) ∈ A
            rw [← IsScalarTower.algebraMap_apply K (RatFunc K) L,
              ← IsScalarTower.algebraMap_apply K L Cbar,
              IsScalarTower.algebraMap_apply K Kbar Cbar,
              IsScalarTower.algebraMap_apply Kbar (RatFunc Kbar) Cbar]
            exact A.algebraMap_mem _ }
      have hX_mem : (RatFunc.X : RatFunc K) ∈ subRF := by
        change tC ∈ A
        rw [← TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X htC_tr]
        exact A.algebraMap_mem RatFunc.X
      have htop : (⊤ : IntermediateField K (RatFunc K)) ≤ subRF := by
        rw [← RatFunc.adjoin_X, IntermediateField.adjoin_le_iff]
        rintro y hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact hX_mem
      exact fun r ↦ htop IntermediateField.mem_top
    let subL : IntermediateField (RatFunc K) L :=
      { carrier := {y : L | algebraMap L Cbar y ∈ A}
        add_mem' := fun hx hy ↦ by
          change algebraMap L Cbar (_ + _) ∈ A; rw [map_add]; exact A.add_mem hx hy
        zero_mem' := by change algebraMap L Cbar 0 ∈ A; rw [map_zero]; exact A.zero_mem
        mul_mem' := fun hx hy ↦ by
          change algebraMap L Cbar (_ * _) ∈ A; rw [map_mul]; exact A.mul_mem hx hy
        one_mem' := by change algebraMap L Cbar 1 ∈ A; rw [map_one]; exact A.one_mem
        inv_mem' := fun {_} hx ↦ by
          change algebraMap L Cbar _⁻¹ ∈ A; rw [map_inv₀]; exact A.inv_mem hx
        algebraMap_mem' := hRF_to_A }
    have hle : IntermediateField.adjoin (RatFunc K) (Fn.rootSet L) ≤ subL := by
      refine IntermediateField.adjoin_le_iff.mpr fun z hz ↦ ?_
      change algebraMap L Cbar z ∈ A
      refine IntermediateField.subset_adjoin (RatFunc Kbar) _ ?_
      rw [mem_rootSet_of_ne hFnBar_ne, aeval_def, eval₂_eq_eval_map, hpoly_eq,
        ← Polynomial.map_map, eval_map]
      simpa using congrArg (algebraMap L Cbar) (aeval_eq_zero_of_mem_rootSet hz)
    rw [hL_gen] at hle
    exact fun y ↦ hle IntermediateField.mem_top
  have hgen_Cbar : A = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let M : Subfield Ω := A.toSubfield.map Cbar.val.toRingHom
    have hCbar_le : Cbar.toSubfield ≤ M := by
      rw [show Cbar = TauCeti.constantCompositum L Kbar Ω from rfl,
        TauCeti.constantCompositum_def, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨y, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨algebraMap L Cbar y, hL_to_A y, rfl⟩
      · refine ⟨algebraMap Kbar Cbar c, ?_, rfl⟩
        rw [IsScalarTower.algebraMap_apply Kbar (RatFunc Kbar) Cbar c]
        exact A.algebraMap_mem _
    obtain ⟨a, ha, haz⟩ := hCbar_le z.2
    exact Subtype.ext haz ▸ ha
  have _ : IsSplittingField (RatFunc Kbar) A FnBar :=
    IntermediateField.adjoin_rootSet_isSplittingField hsp_Cbar
  have _ : IsSplittingField (RatFunc Kbar)
      (IntermediateField.adjoin (RatFunc Kbar) (FnBar.rootSet Ωbar)) FnBar :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let e_top : A ≃ₐ[RatFunc Kbar] Cbar :=
    (IntermediateField.equivOfEq hgen_Cbar).trans IntermediateField.topEquiv
  rw [hrank_X, ← e_top.toLinearEquiv.finrank_eq]
  exact ((IsSplittingField.algEquiv A FnBar).trans
    (IsSplittingField.algEquiv _ FnBar).symm).toLinearEquiv.finrank_eq

private lemma constantDescent_level_one_step
    {K k0 ksep Kbar L Ω : Type*} [Field K] [Field k0] [Field ksep] [Field Kbar]
    [Field L] [Field Ω] [Algebra k0 L]
    [Algebra (RatFunc K) L]
    [Algebra k0 ksep] [Algebra.IsSeparable k0 ksep]
    [Algebra ksep Kbar] [IsPurelyInseparable ksep Kbar]
    [Algebra L Ω] [Algebra k0 Ω] [Algebra Kbar Ω] [Algebra ksep Ω]
    [IsScalarTower k0 L Ω]
    [IsScalarTower k0 ksep Ω] [IsScalarTower ksep Kbar Ω]
    (hex : IsIntegrallyClosedIn k0 L)
    (hsep : Algebra.IsSeparable k0⟮algebraMap (RatFunc K) L RatFunc.X⟯ L) :
    let Csep := TauCeti.constantCompositum L ksep Ω
    let _ : Algebra ksep Csep := TauCeti.constantCompositumAlgebra L ksep Ω
    have _ : IsScalarTower ksep Csep Ω := TauCeti.isScalarTower_constantCompositum L ksep Ω
    have _ : IsScalarTower k0 ksep Csep := TauCeti.isScalarTower_base_constantCompositum k0 L ksep Ω
    let Cbar := TauCeti.constantCompositum L Kbar Ω
    let _ : Algebra Kbar Cbar := TauCeti.constantCompositumAlgebra L Kbar Ω
    have _ : IsScalarTower Kbar Cbar Ω := TauCeti.isScalarTower_constantCompositum L Kbar Ω
    let tL : L := algebraMap (RatFunc K) L RatFunc.X
    let tCbar : Cbar := algebraMap L Cbar tL
    Module.finrank k0⟮tL⟯ L = Module.finrank Kbar⟮tCbar⟯ Cbar := by
  intro Csep _ _ _ Cbar _ _ tL tCbar
  let tCsep : Csep := algebraMap L Csep tL
  have hCsep_top : TauCeti.constantCompositum L ksep Csep = ⊤ :=
    (TauCeti.constantCompositum_eq_top_iff L ksep Ω Csep).mpr rfl
  have hstep1 : Module.finrank ksep⟮tCsep⟯ Csep = Module.finrank k0⟮tL⟯ L :=
    TauCeti.finrank_over_adjoin_simple_eq_of_constantCompositum_eq_top hex hCsep_top tL
  have hC_le : Csep ≤ Cbar := (TauCeti.constantCompositum_le_iff L ksep Ω).mpr fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ksep Kbar Ω]
    exact TauCeti.algebraMap_mem_constantCompositum L Kbar Ω (algebraMap ksep Kbar c)
  let _ : Algebra Csep Cbar := (IntermediateField.inclusion hC_le).toRingHom.toAlgebra
  let _ : Algebra ksep Cbar := ((algebraMap Kbar Cbar).comp (algebraMap ksep Kbar)).toAlgebra
  have _ : IsScalarTower ksep Kbar Cbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ksep Csep Cbar := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    have hL : ((algebraMap ksep Cbar c : Cbar) : Ω) = algebraMap Kbar Ω (algebraMap ksep Kbar c) :=
      rfl
    have hR : ((algebraMap Csep Cbar (algebraMap ksep Csep c) : Cbar) : Ω) =
        algebraMap ksep Ω c := rfl
    rw [hL, hR, IsScalarTower.algebraMap_apply ksep Kbar Ω]
  have hsep_Csep : Algebra.IsSeparable ksep⟮tCsep⟯ Csep := by
    have _ : Algebra.IsSeparable (IntermediateField.adjoin k0 ({tL} : Set L)) L := hsep
    have hsep_ad := TauCeti.isSeparable_adjoin_image_of_constantCompositum_eq_top
      (k := k0) (k' := ksep) (F := L) (F' := Csep) hCsep_top (S := ({tL} : Set L))
    rw [Set.image_singleton] at hsep_ad
    exact hsep_ad
  have hCsep_bar : TauCeti.constantCompositum Csep Kbar Cbar = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let M : Subfield Ω :=
      (TauCeti.constantCompositum Csep Kbar Cbar).toSubfield.map Cbar.val.toRingHom
    have hCbar_le : Cbar.toSubfield ≤ M := by
      rw [show Cbar = TauCeti.constantCompositum L Kbar Ω from rfl,
        TauCeti.constantCompositum_def, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨y, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨algebraMap L Cbar y,
          (TauCeti.constantCompositum Csep Kbar Cbar).algebraMap_mem (algebraMap L Csep y), rfl⟩
      · exact ⟨algebraMap Kbar Cbar c,
          TauCeti.algebraMap_mem_constantCompositum Csep Kbar Cbar c, rfl⟩
    obtain ⟨a, ha, haz⟩ := hCbar_le z.2
    exact Subtype.ext haz ▸ ha
  have hstep2 := TauCeti.finrank_over_constantCompositum_eq_finrank_of_isPurelyInseparable
    (k := ksep) (k' := Kbar) (F := Csep) (F' := Cbar) (E := ksep⟮tCsep⟯) hCsep_bar
  have hcomp_eq : (TauCeti.constantCompositum ksep⟮tCsep⟯ Kbar Cbar).toSubfield =
      Kbar⟮tCbar⟯.toSubfield := by
    apply le_antisymm
    · rw [TauCeti.constantCompositum_def, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨x, rfl⟩ | ⟨c, rfl⟩)
      · have hx_sub : x.1 ∈ (ksep⟮tCsep⟯.toSubfield : Set Csep) := x.2
        have hle_ksep : ksep⟮tCsep⟯.toSubfield ≤ Kbar⟮tCbar⟯.toSubfield.comap
            (algebraMap Csep Cbar) := by
          rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
          rintro u (⟨a, rfl⟩ | hu)
          · change algebraMap Csep Cbar (algebraMap ksep Csep a) ∈ Kbar⟮tCbar⟯.toSubfield
            rw [← IsScalarTower.algebraMap_apply ksep Csep Cbar,
              IsScalarTower.algebraMap_apply ksep Kbar Cbar]
            exact Kbar⟮tCbar⟯.algebraMap_mem (algebraMap ksep Kbar a)
          · obtain rfl := Set.mem_singleton_iff.mp hu
            exact IntermediateField.mem_adjoin_simple_self Kbar tCbar
        exact hle_ksep hx_sub
      · exact Kbar⟮tCbar⟯.algebraMap_mem c
    · rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨c, rfl⟩ | hw)
      · exact TauCeti.algebraMap_mem_constantCompositum ksep⟮tCsep⟯ Kbar Cbar c
      · obtain rfl := Set.mem_singleton_iff.mp hw
        exact (TauCeti.constantCompositum ksep⟮tCsep⟯ Kbar Cbar).algebraMap_mem
          ⟨tCsep, IntermediateField.mem_adjoin_simple_self ksep tCsep⟩
  have hcomp_set : ∀ w : Cbar, w ∈ TauCeti.constantCompositum ksep⟮tCsep⟯ Kbar Cbar ↔
      w ∈ Kbar⟮tCbar⟯ := fun w ↦ by
    change w ∈ (TauCeti.constantCompositum ksep⟮tCsep⟯ Kbar Cbar).toSubfield ↔
      w ∈ Kbar⟮tCbar⟯.toSubfield
    rw [hcomp_eq]
  let e_base : TauCeti.constantCompositum ksep⟮tCsep⟯ Kbar Cbar ≃+* Kbar⟮tCbar⟯ :=
    { toFun := fun x ↦ ⟨x.1, (hcomp_set x.1).mp x.2⟩
      invFun := fun y ↦ ⟨y.1, (hcomp_set y.1).mpr y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hstep2_eq : Module.finrank (TauCeti.constantCompositum ksep⟮tCsep⟯ Kbar Cbar) Cbar =
      Module.finrank Kbar⟮tCbar⟯ Cbar :=
    Algebra.finrank_eq_of_equiv_equiv e_base (RingEquiv.refl Cbar) (RingHom.ext fun _ ↦ rfl)
  exact hstep1.symm.trans (hstep2.symm.trans hstep2_eq)

private lemma constantDescent_level_one_aux
    {K k0 L : Type*} [Field K] [Field k0] [Field L]
    [Algebra K k0] [Algebra.IsAlgebraic K k0]
    [Algebra K L] [Algebra k0 L] [IsScalarTower K k0 L]
    [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q)
    (hsplit : ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) L)).Splits)
    (hL_gen : IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet L) = ⊤)
    (hex : IsIntegrallyClosedIn k0 L)
    (hsep : Algebra.IsSeparable k0⟮algebraMap (RatFunc K) L RatFunc.X⟯ L) :
    let Kbar := AlgebraicClosure K
    let pBar := p.map (algebraMap K Kbar)
    let qBar := q.map (algebraMap K Kbar)
    let Ωbar := AlgebraicClosure (RatFunc Kbar)
    Module.finrank k0⟮algebraMap (RatFunc K) L RatFunc.X⟯ L =
      Module.finrank (RatFunc Kbar)
        (IntermediateField.adjoin (RatFunc Kbar)
          ((iteratedPreimagePoly d pBar qBar 1 (RatFunc.X : RatFunc Kbar)).rootSet Ωbar)) := by
  intro Kbar pBar qBar Ωbar
  let Ω := AlgebraicClosure L
  let ι_F : k0 →ₐ[K] Kbar := IsAlgClosed.lift
  let _ : Algebra k0 Kbar := ι_F.toRingHom.toAlgebra
  have _ : IsScalarTower K k0 Kbar := IsScalarTower.of_algebraMap_eq fun c ↦ (ι_F.commutes c).symm
  have _ : Algebra.IsAlgebraic k0 Kbar :=
    @Algebra.IsAlgebraic.tower_top K k0 Kbar _ _ _ _ _ _ _ (AlgebraicClosure.isAlgebraic K)
  let ι_Kbar : Kbar →ₐ[k0] Ω := IsAlgClosed.lift
  let _ : Algebra Kbar Ω := ι_Kbar.toRingHom.toAlgebra
  have _ : IsScalarTower k0 Kbar Ω :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ι_Kbar.commutes c).symm
  let ksep : IntermediateField k0 Kbar := separableClosure k0 Kbar
  let _ : Algebra ksep Ω :=
    { algebraMap := (algebraMap Kbar Ω).comp ksep.val.toRingHom
      smul := (· • ·)
      commutes' := fun a ω ↦ Algebra.commutes (a : Kbar) ω
      smul_def' := fun a ω ↦ Algebra.smul_def (a : Kbar) ω }
  have _ : IsScalarTower k0 ksep Ω := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k0 Ω c = algebraMap Kbar Ω (algebraMap k0 Kbar c)
    rw [← IsScalarTower.algebraMap_apply k0 Kbar Ω]
  have _ : IsScalarTower ksep Kbar Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (constantDescent_level_one_step (K := K) (k0 := k0) (ksep := ksep) (Kbar := Kbar)
    (L := L) (Ω := Ω) hex hsep).trans
    (constantExtension_isSplittingField_finrank h 1 hsplit hL_gen ι_F (Ω := Ω))

private lemma constantDescent_level_n_aux
    {K k0 L : Type*} [Field K] [Field k0] [Field L]
    [Algebra K k0] [Algebra.IsAlgebraic K k0]
    [Algebra K L] [Algebra k0 L] [IsScalarTower K k0 L]
    [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) (n : ℕ)
    (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) L)).Splits)
    (hL_gen : IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).rootSet L) = ⊤)
    [FiniteDimensional k0⟮algebraMap (RatFunc K) L RatFunc.X⟯ L] :
    let Kbar := AlgebraicClosure K
    let pBar := p.map (algebraMap K Kbar)
    let qBar := q.map (algebraMap K Kbar)
    let Ωbar := AlgebraicClosure (RatFunc Kbar)
    Module.finrank (RatFunc Kbar)
        (IntermediateField.adjoin (RatFunc Kbar)
          ((iteratedPreimagePoly d pBar qBar n (RatFunc.X : RatFunc Kbar)).rootSet Ωbar)) ≤
      Module.finrank k0⟮algebraMap (RatFunc K) L RatFunc.X⟯ L := by
  intro Kbar pBar qBar Ωbar
  let Ω := AlgebraicClosure L
  let ι_F : k0 →ₐ[K] Kbar := IsAlgClosed.lift
  let _ : Algebra k0 Kbar := ι_F.toRingHom.toAlgebra
  have _ : Algebra.IsAlgebraic k0 Kbar := by
    have _ : IsScalarTower K k0 Kbar := IsScalarTower.of_algebraMap_eq fun c ↦ (ι_F.commutes c).symm
    exact @Algebra.IsAlgebraic.tower_top K k0 Kbar _ _ _ _ _ _ _ (AlgebraicClosure.isAlgebraic K)
  let ι_Kbar : Kbar →ₐ[k0] Ω := IsAlgClosed.lift
  let _ : Algebra Kbar Ω := ι_Kbar.toRingHom.toAlgebra
  have _ : IsScalarTower k0 Kbar Ω :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ι_Kbar.commutes c).symm
  let Cbar := TauCeti.constantCompositum L Kbar Ω
  let _ : Algebra Kbar Cbar := TauCeti.constantCompositumAlgebra L Kbar Ω
  have _ : IsScalarTower Kbar Cbar Ω := TauCeti.isScalarTower_constantCompositum L Kbar Ω
  have _ : IsScalarTower k0 Kbar Cbar := TauCeti.isScalarTower_base_constantCompositum k0 L Kbar Ω
  let tL : L := algebraMap (RatFunc K) L RatFunc.X
  have hCbar_top : TauCeti.constantCompositum L Kbar Cbar = ⊤ :=
    (TauCeti.constantCompositum_eq_top_iff L Kbar Ω Cbar).mpr rfl
  have hle_deg := TauCeti.finrank_over_adjoin_simple_le_of_constantCompositum_eq_top
    (k := k0) (k' := Kbar) (F := L) (F' := Cbar) hCbar_top tL
  have hsplit_fin := constantExtension_isSplittingField_finrank h n hsplit hL_gen ι_F (Ω := Ω)
  exact hsplit_fin.symm.trans_le hle_deg

/-- **Exact constant-descent degree equality at level $1$**: for any field $K$, any rational map
pair $(p, q) \in K[X]^2$ of formal degree $d \ge 1$ with $W(p, q) \ne 0$, and any extension
$E / \mathrm{RatFunc}\,K$ in which $F_1$ splits,
$$[L_1 : F(t)] = [E_{1,\overline{K}} : \mathrm{RatFunc}\,\overline{K}],$$
where $F = L_1 \cap \overline{K}$. Holds in arbitrary characteristic (without perfection). -/
theorem finrank_adjoin_rootSet_one_over_preimageConstFunctionField_eq
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hsplit1 : ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    let Ft := preimageConstFunctionField d p q E
    let Kbar := AlgebraicClosure K
    let pBar := p.map (algebraMap K Kbar)
    let qBar := q.map (algebraMap K Kbar)
    let Ωbar := AlgebraicClosure (RatFunc Kbar)
    Module.finrank Ft
        (IntermediateField.extendScalars
          (preimageConstFunctionField_le_adjoin_rootSet_one d p q E)) =
      Module.finrank (RatFunc Kbar)
        (IntermediateField.adjoin (RatFunc Kbar)
          ((iteratedPreimagePoly d pBar qBar 1 (RatFunc.X : RatFunc Kbar)).rootSet Ωbar)) := by
  intro Ft Kbar pBar qBar Ωbar
  set F1 := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
  set L1 := IntermediateField.adjoin (RatFunc K) (F1.rootSet E)
  set k0 := _root_.algebraicClosure K L1
  have _ : Algebra.IsAlgebraic K k0 := inferInstance
  have hex : IsIntegrallyClosedIn k0 L1 := TauCeti.isIntegrallyClosedIn_algebraicClosure
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  have hsep_F1 : F1.Separable := separable_iteratedPreimagePoly_of_wronskian_ne_zero hd h hW 1 ht
  have _ : Algebra.IsSeparable (RatFunc K) L1 :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (RatFunc K) E).mpr fun y hy ↦
      hsep_F1.of_dvd (minpoly.dvd (RatFunc K) y (aeval_eq_zero_of_mem_rootSet hy))
  have hsplit_L1 : (F1.map (algebraMap (RatFunc K) L1)).Splits :=
    (IntermediateField.adjoin_rootSet_isSplittingField hsplit1).splits
  have hL1_gen : IntermediateField.adjoin (RatFunc K) (F1.rootSet L1) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hsub : L1 ≤ (IntermediateField.adjoin (RatFunc K) (F1.rootSet L1)).map L1.val := by
      refine IntermediateField.adjoin_le_iff.mpr fun w hw ↦ ?_
      have hw1 : (⟨w, IntermediateField.subset_adjoin (RatFunc K) _ hw⟩ : L1) ∈ F1.rootSet L1 :=
        (mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h 1 ht)).mpr <| by
          apply L1.val.injective
          change L1.val (aeval (⟨w, _⟩ : L1) F1) = 0
          rw [← aeval_algHom_apply L1.val]
          exact aeval_eq_zero_of_mem_rootSet hw
      exact ⟨⟨w, IntermediateField.subset_adjoin (RatFunc K) _ hw⟩,
        IntermediateField.subset_adjoin (RatFunc K) _ hw1, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hsub hz
    exact (@Subtype.ext E _ y ⟨z, hz⟩ hyz) ▸ hy
  have hk0_car :
      Set.range (algebraMap k0 L1) = {y : L1 | (y : E) ∈ preimageConstField d p q E} := by
    ext y
    simp only [Set.mem_range, Set.mem_ofPred_eq, mem_preimageConstField_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a.1.2, ?_⟩
      have ha := mem_algebraicClosure_iff.mp a.2
      exact ha.algHom (L1.val.restrictScalars K)
    · rintro ⟨_, hyalg⟩
      refine ⟨⟨y, mem_algebraicClosure_iff.mpr
        ((isAlgebraic_algebraMap_iff (L1.val.restrictScalars K).injective).mp hyalg)⟩, rfl⟩
  have hsep_k0t : Algebra.IsSeparable k0⟮algebraMap (RatFunc K) L1 RatFunc.X⟯ L1 := by
    have hRF_le : ∀ r : RatFunc K, algebraMap (RatFunc K) L1 r ∈
        k0⟮algebraMap (RatFunc K) L1 RatFunc.X⟯ := fun r ↦ by
      have hr_mem : r ∈ (IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} :
            IntermediateField K (RatFunc K)) := by
        rw [RatFunc.adjoin_X]; exact IntermediateField.mem_top
      have hle : IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} ≤
          (k0⟮algebraMap (RatFunc K) L1 RatFunc.X⟯.restrictScalars K).comap
            (IsScalarTower.toAlgHom K (RatFunc K) L1) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact IntermediateField.mem_adjoin_simple_self k0 (algebraMap (RatFunc K) L1 RatFunc.X)
      exact hle hr_mem
    let φ : RatFunc K →+* k0⟮algebraMap (RatFunc K) L1 RatFunc.X⟯ :=
      (algebraMap (RatFunc K) L1).codRestrict _ hRF_le
    let _ : Algebra (RatFunc K) k0⟮algebraMap (RatFunc K) L1 RatFunc.X⟯ := φ.toAlgebra
    have _ : IsScalarTower (RatFunc K) k0⟮algebraMap (RatFunc K) L1 RatFunc.X⟯ L1 :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact ⟨fun x ↦ (Algebra.IsSeparable.isSeparable (RatFunc K) x).tower_top
      k0⟮algebraMap (RatFunc K) L1 RatFunc.X⟯⟩
  rw [finrank_extendScalars_eq_finrank_adjoin_const_X L1
    (preimageConstFunctionField_le_adjoin_rootSet_one d p q E) k0 hk0_car]
  exact constantDescent_level_one_aux h hsplit_L1 hL1_gen hex hsep_k0t

/-- **Unconditional level-$n$ constant-descent degree inequality**: for any field $K$, any rational
map pair $(p, q) \in K[X]^2$ of formal degree $d \ge 1$ with $W(p, q) \ne 0$, and any $n \ge 1$
such that $F_n$ splits in $E$,
$$[E_{n,\overline{K}} : \mathrm{RatFunc}\,\overline{K}] \le [L_n : F(t)].$$ -/
theorem finrank_adjoin_rootSet_over_preimageConstFunctionField_ge
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    let Ft := preimageConstFunctionField d p q E
    let Kbar := AlgebraicClosure K
    let pBar := p.map (algebraMap K Kbar)
    let qBar := q.map (algebraMap K Kbar)
    let Ωbar := AlgebraicClosure (RatFunc Kbar)
    Module.finrank (RatFunc Kbar)
        (IntermediateField.adjoin (RatFunc Kbar)
          ((iteratedPreimagePoly d pBar qBar n (RatFunc.X : RatFunc Kbar)).rootSet Ωbar)) ≤
      Module.finrank Ft
        (IntermediateField.extendScalars
          (preimageConstFunctionField_le_adjoin_rootSet hd h hW hn hsplit)) := by
  intro Ft Kbar pBar qBar Ωbar
  set Fn := iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)
  set Ln := IntermediateField.adjoin (RatFunc K) (Fn.rootSet E)
  set k0 := preimageConstField d p q E
  have hle_L1 : IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)).rootSet E) ≤ Ln :=
    adjoin_rootSet_iteratedPreimagePoly_one_le hd h hW hn hsplit
  have hle_k0 : ∀ x ∈ k0, x ∈ Ln := fun x hx ↦ hle_L1 hx.1
  let ι0 : k0 →+* Ln := (k0.val.toRingHom).codRestrict Ln.toSubfield fun x ↦ hle_k0 x x.2
  let _ : Algebra k0 Ln := ι0.toAlgebra
  have _ : IsScalarTower K k0 Ln := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap K E c = (k0.val (algebraMap K k0 c) : E)
    rw [k0.val.commutes c]
  have _ : Algebra.IsAlgebraic K k0 := ⟨fun x ↦
    (isAlgebraic_algebraMap_iff k0.val.injective).mp x.2.2⟩
  have hk0_car :
      Set.range (algebraMap k0 Ln) = {y : Ln | (y : E) ∈ preimageConstField d p q E} := by
    ext y
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hy ↦ ⟨⟨y.1, hy⟩, Subtype.ext rfl⟩⟩
  have hsplit_Ln : (Fn.map (algebraMap (RatFunc K) Ln)).Splits :=
    (IntermediateField.adjoin_rootSet_isSplittingField hsplit).splits
  have hLn_gen : IntermediateField.adjoin (RatFunc K) (Fn.rootSet Ln) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hsub : Ln ≤ (IntermediateField.adjoin (RatFunc K) (Fn.rootSet Ln)).map Ln.val := by
      refine IntermediateField.adjoin_le_iff.mpr fun w hw ↦ ?_
      have hw1 : (⟨w, IntermediateField.subset_adjoin (RatFunc K) _ hw⟩ : Ln) ∈ Fn.rootSet Ln :=
        (mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n RatFunc.transcendental_X)).mpr <| by
          apply Ln.val.injective
          change Ln.val (aeval (⟨w, _⟩ : Ln) Fn) = 0
          rw [← aeval_algHom_apply Ln.val]
          exact aeval_eq_zero_of_mem_rootSet hw
      exact ⟨⟨w, IntermediateField.subset_adjoin (RatFunc K) _ hw⟩,
        IntermediateField.subset_adjoin (RatFunc K) _ hw1, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hsub hz
    exact (@Subtype.ext E _ y ⟨z, hz⟩ hyz) ▸ hy
  have _ : FiniteDimensional (RatFunc K) Ln :=
    let _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit
    IsSplittingField.finiteDimensional Ln Fn
  have _ : FiniteDimensional k0⟮algebraMap (RatFunc K) Ln RatFunc.X⟯ Ln := by
    have hRF_le : ∀ r : RatFunc K, algebraMap (RatFunc K) Ln r ∈
        k0⟮algebraMap (RatFunc K) Ln RatFunc.X⟯ := fun r ↦ by
      have hr_mem : r ∈ (IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} :
            IntermediateField K (RatFunc K)) := by
        rw [RatFunc.adjoin_X]; exact IntermediateField.mem_top
      have hle : IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} ≤
          (k0⟮algebraMap (RatFunc K) Ln RatFunc.X⟯.restrictScalars K).comap
            (IsScalarTower.toAlgHom K (RatFunc K) Ln) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact IntermediateField.mem_adjoin_simple_self k0 (algebraMap (RatFunc K) Ln RatFunc.X)
      exact hle hr_mem
    let φ : RatFunc K →+* k0⟮algebraMap (RatFunc K) Ln RatFunc.X⟯ :=
      (algebraMap (RatFunc K) Ln).codRestrict _ hRF_le
    let _ : Algebra (RatFunc K) k0⟮algebraMap (RatFunc K) Ln RatFunc.X⟯ := φ.toAlgebra
    have _ : IsScalarTower (RatFunc K) k0⟮algebraMap (RatFunc K) Ln RatFunc.X⟯ Ln :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.of_restrictScalars_finite (RatFunc K)
      k0⟮algebraMap (RatFunc K) Ln RatFunc.X⟯ Ln
  rw [finrank_extendScalars_eq_finrank_adjoin_const_X Ln
    (preimageConstFunctionField_le_adjoin_rootSet hd h hW hn hsplit) k0 hk0_car]
  exact constantDescent_level_n_aux h n hsplit_Ln hLn_gen

private lemma evalP1_map_alg_eq {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {d : ℕ} {p q : K[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    evalP1 Kbar d (p.map (algebraMap K Kbar)) (q.map (algebraMap K Kbar)) =
      evalP1 Kbar d p q := by
  ext z : 1
  cases z with
  | finite x =>
    rw [Polynomial.evalP1_finite (natDegree_map_le.trans hp) (natDegree_map_le.trans hq),
      Polynomial.evalP1_finite hp hq, aeval_map_algebraMap, aeval_map_algebraMap]
  | infty =>
    rw [Polynomial.evalP1_infty, Polynomial.evalP1_infty, coeff_map, coeff_map]
    simp

/-- **Geometric tower-degree lower bound under disjoint projective critical orbits**:
for any field $K$ (in arbitrary characteristic), any rational map pair $(p, q)$ of formal degree
$d \ge 1$ with $W(p, q) \ne 0$ whose projective critical orbits on $\mathbb{P}^1(\overline{K})$
are pairwise disjoint and injective, and any $n \ge 1$ such that $F_n$ splits in $E$,
$$[L_1 : F(t)]^{\sum_{k < n} d^k} \le [L_n : F(t)].$$ -/
theorem pow_sum_finrank_le_finrank_of_disjoint_critOrbits
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 1 ≤ d) {p q : K[X]} (h : IsRationalMapPair d p q) (hW : wronskian p q ≠ 0)
    (hdisj : ∀ a ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ b ∈ criticalPointsP1 d p q (AlgebraicClosure K),
      ∀ m n : ℕ, (evalP1 (AlgebraicClosure K) d p q)^[m] a =
        (evalP1 (AlgebraicClosure K) d p q)^[n] b ↔ m = n ∧ a = b)
    {n : ℕ} (hn : 1 ≤ n)
    (hsplit : ((iteratedPreimagePoly d p q n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    let Ft := preimageConstFunctionField d p q E
    (Module.finrank Ft
        (IntermediateField.extendScalars
          (preimageConstFunctionField_le_adjoin_rootSet_one d p q E))) ^
        (∑ k ∈ Finset.range n, d ^ k) ≤
      Module.finrank Ft
        (IntermediateField.extendScalars
          (preimageConstFunctionField_le_adjoin_rootSet hd h hW hn hsplit)) := by
  intro Ft
  set F1 := iteratedPreimagePoly d p q 1 (RatFunc.X : RatFunc K)
  have hsplit1 : (F1.map (algebraMap (RatFunc K) E)).Splits :=
    splits_iteratedPreimagePoly_one_of_splits hd h (n - 1) RatFunc.transcendental_X <| by
      rwa [Nat.sub_add_cancel hn]
  set Kbar := AlgebraicClosure K
  set pBar := p.map (algebraMap K Kbar)
  set qBar := q.map (algebraMap K Kbar)
  set Ωbar := AlgebraicClosure (RatFunc Kbar)
  have hbar : IsRationalMapPair d pBar qBar := h.map (algebraMap K Kbar)
  have hWbar : wronskian pBar qBar ≠ 0 := wronskian_map_ne_zero (algebraMap K Kbar) hW
  have hdisjBar : ∀ a ∈ criticalPointsP1 d pBar qBar Kbar,
      ∀ b ∈ criticalPointsP1 d pBar qBar Kbar,
      ∀ m₁ m₂ : ℕ, (evalP1 Kbar d pBar qBar)^[m₁] a =
        (evalP1 Kbar d pBar qBar)^[m₂] b ↔ m₁ = m₂ ∧ a = b := by
    rw [criticalPointsP1_map (F := K) (M := Kbar) (L := Kbar) d p q,
      evalP1_map_alg_eq h.natDegree_left_le h.natDegree_right_le]
    exact hdisj
  have htower := finrank_adjoin_rootSet_iteratedPreimagePoly_of_disjoint_critOrbits
    hd hbar hWbar hdisjBar n (E := Ωbar) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
  have heq1 := finrank_adjoin_rootSet_one_over_preimageConstFunctionField_eq hd h hW hsplit1
  have hge := finrank_adjoin_rootSet_over_preimageConstFunctionField_ge hd h hW hn hsplit
  dsimp only at heq1 hge htower
  change (Module.finrank Ft
      (IntermediateField.extendScalars
        (preimageConstFunctionField_le_adjoin_rootSet_one d p q E))) ^
      (∑ k ∈ Finset.range n, d ^ k) ≤ _
  rw [heq1]
  exact htower.symm.trans_le hge

/-- **Tame polynomial tower-degree lower bound under disjoint affine critical orbits**:
for any field $K$, any polynomial $p \in K[X]$ of degree $d \ge 2$ with $(d : K) \ne 0$ whose
affine critical orbits $\{p^{\circ m}(a) : p'(a) = 0,\, m \in \mathbb{N}\}$ in $\overline{K}$ are
pairwise disjoint and injective, and any $n \ge 1$ such that $F_n$ splits in $E$,
$$[L_1 : F(t)]^{\sum_{k < n} d^k} \le [L_n : F(t)].$$ -/
theorem pow_sum_finrank_le_finrank_one_right_of_disjoint_affineCritOrbits
    {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d) (hd_cast : (d : K) ≠ 0)
    (hdisj : ∀ a : AlgebraicClosure K, aeval a p.derivative = 0 →
      ∀ b : AlgebraicClosure K, aeval b p.derivative = 0 →
      ∀ m n : ℕ, (fun y ↦ aeval y p)^[m] a = (fun y ↦ aeval y p)^[n] b ↔ m = n ∧ a = b)
    {n : ℕ} (hn : 1 ≤ n)
    (hsplit : ((iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    let Ft := preimageConstFunctionField d p 1 E
    (Module.finrank Ft
        (IntermediateField.extendScalars
          (preimageConstFunctionField_le_adjoin_rootSet_one d p 1 E))) ^
        (∑ k ∈ Finset.range n, d ^ k) ≤
      Module.finrank Ft
        (IntermediateField.extendScalars
          (preimageConstFunctionField_le_adjoin_rootSet (by omega)
            ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
            (by
              rw [show (1 : K[X]) = C 1 from C_1.symm, wronskian_C_right, C_1, one_mul,
                neg_ne_zero]
              intro h0
              have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt (hp_deg ▸ (by omega : 0 < d))
              have hcoeff := congrArg (fun f : K[X] ↦ f.coeff (d - 1)) h0
              rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ d),
                Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel,
                mul_eq_zero] at hcoeff
              rcases hcoeff with hdc | hdlc
              · exact (leadingCoeff_ne_zero.mpr hp_ne) (by rw [leadingCoeff, hp_deg]; exact hdc)
              · exact hd_cast hdlc)
            hn hsplit)) := by
  intro Ft
  set F1 := iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)
  have h : IsRationalMapPair d p 1 := ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
  have hW : wronskian p 1 ≠ 0 := by
    rw [show (1 : K[X]) = C 1 from C_1.symm, wronskian_C_right, C_1, one_mul, neg_ne_zero]
    intro h0
    have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt (hp_deg ▸ (by omega : 0 < d))
    have hcoeff := congrArg (fun f : K[X] ↦ f.coeff (d - 1)) h0
    rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel, mul_eq_zero] at hcoeff
    rcases hcoeff with hdc | hdlc
    · exact (leadingCoeff_ne_zero.mpr hp_ne) (by rw [leadingCoeff, hp_deg]; exact hdc)
    · exact hd_cast hdlc
  have hsplit1 : (F1.map (algebraMap (RatFunc K) E)).Splits :=
    splits_iteratedPreimagePoly_one_of_splits (by omega) h (n - 1) RatFunc.transcendental_X <| by
      rwa [Nat.sub_add_cancel hn]
  set Kbar := AlgebraicClosure K
  set pBar := p.map (algebraMap K Kbar)
  set Ωbar := AlgebraicClosure (RatFunc Kbar)
  have hpBar_deg : pBar.natDegree = d := by
    rw [natDegree_map_eq_of_injective (algebraMap K Kbar).injective, hp_deg]
  have hd_castBar : (d : Kbar) ≠ 0 := by
    rw [← map_natCast (algebraMap K Kbar) d]
    exact (map_ne_zero_iff _ (algebraMap K Kbar).injective).mpr hd_cast
  have hdisjBar : ∀ a : Kbar, aeval a pBar.derivative = 0 →
      ∀ b : Kbar, aeval b pBar.derivative = 0 →
      ∀ m₁ m₂ : ℕ, (fun y ↦ pBar.eval y)^[m₁] a = (fun y ↦ pBar.eval y)^[m₂] b ↔
        m₁ = m₂ ∧ a = b := by
    intro a ha b hb m₁ m₂
    have ha' : aeval a p.derivative = 0 := by
      simpa [pBar, derivative_map, aeval_map_algebraMap] using ha
    have hb' : aeval b p.derivative = 0 := by
      simpa [pBar, derivative_map, aeval_map_algebraMap] using hb
    have hev : (fun y : Kbar ↦ pBar.eval y) = (fun y : Kbar ↦ aeval y p) := by
      funext y
      change (p.map (algebraMap K Kbar)).eval y = aeval y p
      rw [eval_map_algebraMap, aeval_def]
    rw [hev]
    exact hdisj a ha' b hb' m₁ m₂
  have htower := finrank_adjoin_rootSet_iteratedPreimagePoly_one_right_of_disjoint_affineCritOrbits
    hd hpBar_deg hd_castBar hdisjBar n (E := Ωbar) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
  have heq1 := finrank_adjoin_rootSet_one_over_preimageConstFunctionField_eq (by omega) h hW hsplit1
  have hge := finrank_adjoin_rootSet_over_preimageConstFunctionField_ge (by omega) h hW hn hsplit
  dsimp only [pBar] at heq1 hge htower
  have h1eq : (1 : K[X]).map (algebraMap K Kbar) = 1 := Polynomial.map_one _
  rw [h1eq] at heq1 hge
  change (Module.finrank Ft
      (IntermediateField.extendScalars
        (preimageConstFunctionField_le_adjoin_rootSet_one d p 1 E))) ^
      (∑ k ∈ Finset.range n, d ^ k) ≤ _
  rw [heq1]
  exact htower.symm.trans_le hge

end ConstantDescentDegrees

end Polynomial
