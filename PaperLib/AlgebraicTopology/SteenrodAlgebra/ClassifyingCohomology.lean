module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Classifying Space Cohomology, Bockstein–Adem Relations, and the Even-Degree Steenrod Bridge

This module constructs the canonical graded cohomology ring model of the classifying space
$B\mathbb{Z}/p\mathbb{Z}$, proves its Steenrod reduced power algebra structure and low-degree
Bockstein–Adem relations, and develops the halved-degree even subring bridge between mod-$2$
Steenrod reduced power algebras and Steenrod square algebras:
1. The $\mathbb{N}$-graded classifying space cohomology carrier
   `AlgebraicTopology.ClassifyingCohomology` with `DirectSum.GRing` cup multiplication, Steenrod
   reduced powers $\mathcal{P}^k_n(x) = \binom{\lfloor n/2 \rfloor}{k} x$, Bockstein differential
   $d_{1,n}$, `AlgebraicTopology.IsReducedPowerAlgebra` structure for every prime $p$, non-vacuity
   and non-tautology witnesses (`AlgebraicTopology.exists_isReducedPowerAlgebra`,
   `AlgebraicTopology.exists_not_isReducedPowerAlgebra`), and low-degree mod-$2$ Adem relations
   $\mathcal{P}^1 \circ \mathcal{P}^{2k} = \mathcal{P}^{2k+1}$ and
   $\mathcal{P}^1 \circ \mathcal{P}^{2k+1} = 0$.
2. The graded Bockstein Leibniz derivation rule
   $d_1(x \smile y) = (d_1 x) \smile y + (-1)^m x \smile (d_1 y)$
   (`AlgebraicTopology.classifyingCohomology_bockstein_gMulHom`) and the general-prime
   $\mathcal{P}^1$-Adem relation $\mathcal{P}^1 \circ \mathcal{P}^b = (b + 1)\mathcal{P}^{b+1}$
   (`AlgebraicTopology.classifyingCohomology_reducedPower_one_comp`,
   `AlgebraicTopology.classifyingCohomology_reducedPower_one_comp_pred_mul`).
3. Degree-transport additive equivalences (`AlgebraicTopology.gradedCastAddEquiv`), the
   halved-degree even sub-grading (`AlgebraicTopology.EvenGrading`), induced Steenrod squares and
   `AlgebraicTopology.IsSteenrodAlgebra` structure from any mod-$2$ Steenrod reduced power algebra,
   zero-operation negative witnesses, and the canonical graded isomorphism
   `AlgebraicTopology.evenClassifyingPolyAddEquiv` identifying
   `EvenGrading (ClassifyingCohomology 2)` with `Polynomial.monomialSubmodule (ZMod 2)` while
   preserving `GradedMonoid.GOne`, `GradedMonoid.GMul`, and `SteenrodSquares.sq`.

## Main declarations

- `AlgebraicTopology.ClassifyingCohomology`,
  `AlgebraicTopology.ClassifyingCohomology.instGRing`,
  `AlgebraicTopology.ClassifyingCohomology.instReducedPowerOps`,
  `AlgebraicTopology.ClassifyingCohomology.instIsReducedPowerAlgebra`: the $\mathbb{N}$-graded
  cohomology ring $H^\bullet(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$ and its Steenrod
  reduced power algebra structure for every prime $p$.
- `AlgebraicTopology.exists_isReducedPowerAlgebra`,
  `AlgebraicTopology.exists_not_isReducedPowerAlgebra`: positive and negative witnesses for
  `AlgebraicTopology.IsReducedPowerAlgebra` on nontrivial graded rings.
- `AlgebraicTopology.ClassifyingCohomology.reducedPower_two_one_comp_even`,
  `AlgebraicTopology.ClassifyingCohomology.reducedPower_two_one_comp_odd`,
  `AlgebraicTopology.classifyingCohomology_bockstein_gMulHom`,
  `AlgebraicTopology.classifyingCohomology_reducedPower_one_comp`,
  `AlgebraicTopology.classifyingCohomology_reducedPower_one_comp_pred_mul`: mod-$2$ Adem relations,
  graded Bockstein Leibniz rule, and general-prime $\mathcal{P}^1$-Adem relations on
  `ClassifyingCohomology`.
- `AlgebraicTopology.gradedCastAddEquiv`, `AlgebraicTopology.EvenGrading`,
  `AlgebraicTopology.EvenGrading.instGNonUnitalNonAssocSemiring`,
  `AlgebraicTopology.EvenGrading.instSteenrodSquares`,
  `AlgebraicTopology.EvenGrading.instIsSteenrodAlgebra`: degree-transport additive equivalence,
  halved-degree even subring, and induced `IsSteenrodAlgebra` structure from any mod-$2$
  `IsReducedPowerAlgebra`.
- `AlgebraicTopology.evenClassifyingPolyAddEquiv`,
  `AlgebraicTopology.evenClassifyingPolyAddEquiv_gOne`,
  `AlgebraicTopology.evenClassifyingPolyAddEquiv_gMul`,
  `AlgebraicTopology.evenClassifyingPolyAddEquiv_sq`: canonical degreewise isomorphism between
  `EvenGrading (ClassifyingCohomology 2)` and `Polynomial.monomialSubmodule (ZMod 2)` preserving
  unit, multiplication, and Steenrod squares.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Part 1: Classifying Space Cohomology Ring and Reduced Power Algebra Model -/

section ClassifyingCohomologyRing

/-- The $\mathbb{N}$-graded cohomology group
$H^n(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z}) \cong \mathbb{Z}/p\mathbb{Z}$ in degree
$n \in \mathbb{N}$, carrying the graded anticommutative cup product that vanishes when both factors
have odd degree and coincides with multiplication in $\mathbb{Z}/p\mathbb{Z}$ otherwise. -/
def ClassifyingCohomology (p : ℕ) : ℕ → Type :=
  Function.const ℕ (ZMod p)

/-- Definitional unfolding of `AlgebraicTopology.ClassifyingCohomology`. -/
lemma classifyingCohomology_def (p n : ℕ) :
    ClassifyingCohomology p n = ZMod p := rfl

private lemma add_two_mul_mul_mod_two (m a b : ℕ) : (m + 2 * a * b) % 2 = m % 2 := by
  rw [(by ring : m + 2 * a * b = m + 2 * (a * b)), Nat.add_mul_mod_self_left]

namespace ClassifyingCohomology

/-- Additive commutative group structure on degree-$n$ classes in `ClassifyingCohomology p n`. -/
instance instAddCommGroup (p n : ℕ) : AddCommGroup (ClassifyingCohomology p n) :=
  inferInstanceAs (AddCommGroup (ZMod p))

/-- Nontriviality of `ClassifyingCohomology p n` for $1 < p$. -/
instance instNontrivial (p n : ℕ) [Fact (1 < p)] : Nontrivial (ClassifyingCohomology p n) :=
  inferInstanceAs (Nontrivial (ZMod p))

/-- Canonical additive isomorphism from $\mathbb{Z}/p\mathbb{Z}$ onto
`ClassifyingCohomology p n`. -/
def ofZMod (p n : ℕ) : ZMod p ≃+ ClassifyingCohomology p n :=
  AddEquiv.refl (ZMod p)

/-- Canonical additive isomorphism from `ClassifyingCohomology p n` onto
$\mathbb{Z}/p\mathbb{Z}$. -/
def toZMod (p n : ℕ) : ClassifyingCohomology p n ≃+ ZMod p :=
  AddEquiv.refl (ZMod p)

/-- Applying `toZMod` after `ofZMod` recovers the underlying element of `ZMod p`. -/
@[simp, grind =]
theorem toZMod_ofZMod (p n : ℕ) (x : ZMod p) :
    toZMod p n (ofZMod p n x) = x := rfl

/-- Applying `ofZMod` after `toZMod` recovers the classifying cohomology class. -/
@[simp, grind =]
theorem ofZMod_toZMod (p n : ℕ) (x : ClassifyingCohomology p n) :
    ofZMod p n (toZMod p n x) = x := rfl

/-- The inverse of `ofZMod p n` is `toZMod p n`. -/
@[simp, grind =]
theorem symm_ofZMod (p n : ℕ) :
    (ofZMod p n).symm = toZMod p n := rfl

/-- The inverse of `toZMod p n` is `ofZMod p n`. -/
@[simp, grind =]
theorem symm_toZMod (p n : ℕ) :
    (toZMod p n).symm = ofZMod p n := rfl

/-- Two classes in `ClassifyingCohomology p n` are equal when their `toZMod` coordinates agree. -/
@[ext]
theorem ext {p n : ℕ} {x y : ClassifyingCohomology p n}
    (h : toZMod p n x = toZMod p n y) : x = y :=
  h

/-- Coordinate invariance of `ClassifyingCohomology.toZMod` under degree equality transport. -/
theorem toZMod_eq_rec (p : ℕ) {u v : ℕ} (h : u = v) (x : ClassifyingCohomology p u) :
    toZMod p v (h ▸ x) = toZMod p u x := by
  subst h
  rfl

/-- Multiplicative identity $1 \in H^0(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$. -/
instance instGOne (p : ℕ) : GradedMonoid.GOne (ClassifyingCohomology p) where
  one := ofZMod p 0 1

/-- The `ZMod p` coordinate of the graded multiplicative identity in degree $0$ is $1$. -/
@[simp, grind =]
theorem toZMod_gOne (p : ℕ) :
    toZMod p 0 (GradedMonoid.GOne.one : ClassifyingCohomology p 0) = 1 := rfl

/-- Graded bi-additive cup multiplication on `ClassifyingCohomology p`, vanishing when both input
degrees are odd and multiplying in $\mathbb{Z}/p\mathbb{Z}$ otherwise. -/
instance instGNonUnitalNonAssocSemiring (p : ℕ) :
    DirectSum.GNonUnitalNonAssocSemiring (ClassifyingCohomology p) where
  mul {m n} x y :=
    ofZMod p (m + n) (if m % 2 = 1 ∧ n % 2 = 1 then 0 else toZMod p m x * toZMod p n y)
  mul_zero {i j} a := by ext; simp
  zero_mul {i j} b := by ext; simp
  mul_add {i j} a b c := by ext; split_ifs <;> simp [mul_add]
  add_mul {i j} a b c := by ext; split_ifs <;> simp [add_mul]

/-- Coordinate formula for `GradedMonoid.GMul.mul` on `ClassifyingCohomology p`. -/
@[simp, grind =]
theorem toZMod_gMul (p m n : ℕ) (x : ClassifyingCohomology p m)
    (y : ClassifyingCohomology p n) :
    toZMod p (m + n) (GradedMonoid.GMul.mul x y) =
      if m % 2 = 1 ∧ n % 2 = 1 then 0 else toZMod p m x * toZMod p n y := rfl

/-- Coordinate formula for `DirectSum.gMulHom` on `ClassifyingCohomology p`. -/
theorem toZMod_gMulHom (p m n : ℕ) (x : ClassifyingCohomology p m)
    (y : ClassifyingCohomology p n) :
    toZMod p (m + n) (DirectSum.gMulHom (ClassifyingCohomology p) x y) =
      if m % 2 = 1 ∧ n % 2 = 1 then 0 else toZMod p m x * toZMod p n y := rfl

/-- Equality criterion in `GradedMonoid (ClassifyingCohomology p)` from degree equality and
`toZMod` coordinate equality. -/
theorem mk_eq_of_toZMod_eq {p u v : ℕ} {x : ClassifyingCohomology p u}
    {y : ClassifyingCohomology p v} (h : u = v) (hxy : toZMod p u x = toZMod p v y) :
    GradedMonoid.mk u x = GradedMonoid.mk v y := by
  subst h
  exact congrArg (GradedMonoid.mk u) (ext hxy)

/-- Graded associative monoid structure on `ClassifyingCohomology p`. -/
instance instGMonoid (p : ℕ) : GradedMonoid.GMonoid (ClassifyingCohomology p) where
  one_mul a := by
    rcases a with ⟨n, x⟩
    change GradedMonoid.mk 0 GradedMonoid.GOne.one * GradedMonoid.mk n x = GradedMonoid.mk n x
    rw [GradedMonoid.mk_mul_mk]
    exact mk_eq_of_toZMod_eq (zero_add n) (by simp)
  mul_one a := by
    rcases a with ⟨m, x⟩
    change GradedMonoid.mk m x * GradedMonoid.mk 0 GradedMonoid.GOne.one = GradedMonoid.mk m x
    rw [GradedMonoid.mk_mul_mk]
    exact mk_eq_of_toZMod_eq (add_zero m) (by
      rw [toZMod_gMul p m 0, toZMod_gOne]
      simp)
  mul_assoc a b c := by
    rcases a with ⟨i, x⟩
    rcases b with ⟨j, y⟩
    rcases c with ⟨k, z⟩
    change (GradedMonoid.mk i x * GradedMonoid.mk j y) * GradedMonoid.mk k z =
      GradedMonoid.mk i x * (GradedMonoid.mk j y * GradedMonoid.mk k z)
    simp only [GradedMonoid.mk_mul_mk]
    refine mk_eq_of_toZMod_eq (add_assoc i j k) ?_
    simp only [toZMod_gMul]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    all_goals
      have hij : (i + j) % 2 = (i % 2 + j % 2) % 2 := Nat.add_mod i j 2
      have hjk : (j + k) % 2 = (j % 2 + k % 2) % 2 := Nat.add_mod j k 2
      simp [hi, hj, hk, hij, hjk, mul_assoc]

/-- Graded unital ring structure `DirectSum.GRing` on `ClassifyingCohomology p`, inducing a
genuine `Ring` instance on the external direct sum across all degrees. -/
instance instGRing (p : ℕ) : DirectSum.GRing (ClassifyingCohomology p) where
  natCast n := ofZMod p 0 n
  natCast_zero := by ext; simp
  natCast_succ n := by
    apply ext
    rw [map_add, toZMod_ofZMod, toZMod_ofZMod, toZMod_gOne, Nat.cast_succ]
  intCast z := ofZMod p 0 z
  intCast_ofNat n := by ext; simp
  intCast_negSucc_ofNat n := by
    apply ext
    rw [map_neg, toZMod_ofZMod, toZMod_ofZMod, Int.cast_negSucc]

/-- Coordinate formula for `DirectSum.GSemiring.natCast` in degree $0$ of
`ClassifyingCohomology p`. -/
@[simp, grind =]
theorem toZMod_natCast (p k : ℕ) :
    toZMod p 0 (DirectSum.GSemiring.natCast k : ClassifyingCohomology p 0) = k := rfl

/-- Coordinate formula for `DirectSum.GRing.intCast` in degree $0$ of `ClassifyingCohomology p`. -/
@[simp, grind =]
theorem toZMod_intCast (p : ℕ) (z : ℤ) :
    toZMod p 0 (DirectSum.GRing.intCast z : ClassifyingCohomology p 0) = z := rfl

/-- When $m$ and $n$ are not both odd, the graded cup product on `ClassifyingCohomology p`
multiplies underlying $\mathbb{Z}/p\mathbb{Z}$ coordinates. -/
theorem toZMod_gMulHom_of_not_odd (p m n : ℕ) (h : ¬ (m % 2 = 1 ∧ n % 2 = 1))
    (x : ClassifyingCohomology p m) (y : ClassifyingCohomology p n) :
    toZMod p (m + n) (DirectSum.gMulHom (ClassifyingCohomology p) x y) =
      toZMod p m x * toZMod p n y := by
  simp [h]

/-- When $m$ and $n$ are both odd, the graded cup product on `ClassifyingCohomology p` vanishes. -/
theorem gMulHom_of_odd (p m n : ℕ) (h : m % 2 = 1 ∧ n % 2 = 1)
    (x : ClassifyingCohomology p m) (y : ClassifyingCohomology p n) :
    DirectSum.gMulHom (ClassifyingCohomology p) x y = 0 := by
  ext
  simp [h]

/-- Canonical Steenrod reduced power operations
$\mathcal{P}^k_n(x) = \binom{\lfloor n/2 \rfloor}{k} x$ and Bockstein differential $d_{1,n}$
(identity in odd degrees, zero in even degrees) on `ClassifyingCohomology p`. -/
instance instReducedPowerOps (p : ℕ) : ReducedPowerOps p (ClassifyingCohomology p) where
  reducedPower k n :=
    (ofZMod p (n + 2 * k * (p - 1))).toAddMonoidHom.comp <|
      (AddMonoidHom.mulLeft (Nat.choose (n / 2) k : ZMod p)).comp (toZMod p n).toAddMonoidHom
  bockstein n :=
    if n % 2 = 1 then
      (ofZMod p (n + 1)).toAddMonoidHom.comp (toZMod p n).toAddMonoidHom
    else 0

/-- Coordinate formula for $\mathcal{P}^k_n$ on `ClassifyingCohomology p`. -/
@[simp, grind =]
theorem toZMod_reducedPower (p k n : ℕ) (x : ClassifyingCohomology p n) :
    toZMod p (n + 2 * k * (p - 1)) (reducedPower (p := p) k n x) =
      (Nat.choose (n / 2) k : ZMod p) * toZMod p n x := rfl

/-- Coordinate formula for the Bockstein homomorphism $d_{1,n}$ on `ClassifyingCohomology p`. -/
@[simp, grind =]
theorem toZMod_bockstein (p n : ℕ) (x : ClassifyingCohomology p n) :
    toZMod p (n + 1) (bockstein (p := p) n x) =
      if n % 2 = 1 then toZMod p n x else 0 := by
  change toZMod p (n + 1)
    ((if n % 2 = 1 then
        (ofZMod p (n + 1)).toAddMonoidHom.comp (toZMod p n).toAddMonoidHom
      else 0) x) = _
  split_ifs <;> simp

/-- In even degree $2k$, the iterated graded cup power in `ClassifyingCohomology p` equals
$(x)^{r+1}$ in $\mathbb{Z}/p\mathbb{Z}$ coordinates. -/
theorem toZMod_gCupPow_two_mul (p k : ℕ) (x : ClassifyingCohomology p (2 * k)) (r : ℕ) :
    toZMod p (2 * k + 2 * k * r) (gCupPow (2 * k) x r) = (toZMod p (2 * k) x) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [gCupPow_succ, toZMod_eq_rec p,
      toZMod_gMulHom_of_not_odd p _ _ (by rw [add_two_mul_mul_mod_two]; omega),
      ih, ← pow_succ]

/-- Explicit binomial formula for the $i$-th Cartan term on `ClassifyingCohomology p` when
$i \le k$. -/
theorem toZMod_gCartanTerm_of_le (p m n k i : ℕ)
    (x : ClassifyingCohomology p m) (y : ClassifyingCohomology p n) (hi : i ≤ k) :
    toZMod p ((m + n) + 2 * k * (p - 1)) (gCartanTerm p m n k i x y) =
      if m % 2 = 1 ∧ n % 2 = 1 then 0
      else (Nat.choose (m / 2) i : ZMod p) * toZMod p m x *
        ((Nat.choose (n / 2) (k - i) : ZMod p) * toZMod p n y) := by
  rw [gCartanTerm_of_le p m n k i x y hi, toZMod_eq_rec p, toZMod_gMulHom,
    toZMod_reducedPower, toZMod_reducedPower,
    add_two_mul_mul_mod_two m i (p - 1), add_two_mul_mul_mod_two n (k - i) (p - 1)]

/-- For every prime $p$, `ClassifyingCohomology p` is a genuine Steenrod reduced power algebra
(`AlgebraicTopology.IsReducedPowerAlgebra`). -/
instance instIsReducedPowerAlgebra (p : ℕ) [Fact p.Prime] :
    IsReducedPowerAlgebra p (ClassifyingCohomology p) where
  reducedPower_zero n x := by
    ext
    rw [toZMod_eq_rec p, toZMod_reducedPower]
    simp
  reducedPower_two_mul k x := by
    ext
    rw [toZMod_reducedPower, toZMod_gCupPow_two_mul, (by omega : 2 * k / 2 = k),
      Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_add_cancel (Nat.Prime.pos Fact.out), ZMod.pow_card]
  reducedPower_eq_zero_of_lt n k x hk := by
    ext
    rw [toZMod_reducedPower, Nat.choose_eq_zero_of_lt (by omega : n / 2 < k),
      Nat.cast_zero, zero_mul, map_zero]
  reducedPower_mul m n k x y := by
    ext
    rw [map_sum]
    by_cases hodd : m % 2 = 1 ∧ n % 2 = 1
    · rw [gMulHom_of_odd p m n hodd, map_zero, map_zero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [toZMod_gCartanTerm_of_le p m n k i x y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      simp [hodd]
    · rw [toZMod_reducedPower, toZMod_gMulHom_of_not_odd p m n hodd]
      have hsum : ∑ i ∈ Finset.range (k + 1),
          toZMod p ((m + n) + 2 * k * (p - 1)) (gCartanTerm p m n k i x y) =
          (∑ i ∈ Finset.range (k + 1), (Nat.choose (m / 2) i : ZMod p) *
            (Nat.choose (n / 2) (k - i) : ZMod p)) * (toZMod p m x * toZMod p n y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [toZMod_gCartanTerm_of_le p m n k i x y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        simp only [hodd, ↓reduceIte]
        ring
      rw [hsum, (by omega : (m + n) / 2 = m / 2 + n / 2), Nat.add_choose_eq]
      push_cast
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (Nat.choose (m / 2) i : ZMod p) * (Nat.choose (n / 2) j : ZMod p)) k]
  bockstein_bockstein n x := by
    ext
    rw [toZMod_bockstein, toZMod_bockstein, map_zero]
    by_cases hn : n % 2 = 1
    · have hn1 : (n + 1) % 2 ≠ 1 := by omega
      simp [hn1]
    · simp [hn]

end ClassifyingCohomology

/-- Non-vacuity witness: for every prime $p$, `ClassifyingCohomology p` has a nontrivial degree-$0$
component and carries a `ReducedPowerOps` structure satisfying `IsReducedPowerAlgebra`. -/
theorem exists_isReducedPowerAlgebra (p : ℕ) [Fact p.Prime] :
    Nontrivial (ClassifyingCohomology p 0) ∧
      ∃ ops : ReducedPowerOps p (ClassifyingCohomology p),
        @IsReducedPowerAlgebra p (ClassifyingCohomology p) _ _ ops := by
  have : Fact (1 < p) := ⟨Nat.Prime.one_lt Fact.out⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Non-tautology witness: for every prime $p$, `ClassifyingCohomology p` has a nontrivial
degree-$0$ component and admits a `ReducedPowerOps` structure (`zeroReducedPowerOps`) violating
`IsReducedPowerAlgebra`. -/
theorem exists_not_isReducedPowerAlgebra (p : ℕ) [Fact p.Prime] :
    Nontrivial (ClassifyingCohomology p 0) ∧
      ∃ ops : ReducedPowerOps p (ClassifyingCohomology p),
        ¬ @IsReducedPowerAlgebra p (ClassifyingCohomology p) _ _ ops := by
  have : Fact (1 < p) := ⟨Nat.Prime.one_lt Fact.out⟩
  exact ⟨inferInstance, zeroReducedPowerOps p (ClassifyingCohomology p),
    not_isReducedPowerAlgebra_zero p (ClassifyingCohomology p)⟩

end ClassifyingCohomologyRing

/-! ### Part 2: Graded Bockstein Leibniz Rule and General-Prime P¹-Adem Relation -/

section ClassifyingLeibnizAndAdem

/-- Coordinate form of the graded Bockstein Leibniz derivation rule on
`AlgebraicTopology.ClassifyingCohomology`: for all $p, m, n \in \mathbb{N}$,
$x \in H^m(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$, and
$y \in H^n(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$,
$d_1(x \smile y) = (d_1 x) \smile y + (-1)^m x \smile (d_1 y)$. -/
theorem toZMod_bockstein_gMulHom (p m n : ℕ) (x : ClassifyingCohomology p m)
    (y : ClassifyingCohomology p n) :
    ClassifyingCohomology.toZMod p ((m + n) + 1)
      (bockstein (p := p) (m + n) (DirectSum.gMulHom (ClassifyingCohomology p) x y)) =
      ClassifyingCohomology.toZMod p ((m + 1) + n)
        (DirectSum.gMulHom (ClassifyingCohomology p) (bockstein (p := p) m x) y) +
      (-1 : ZMod p) ^ m *
        ClassifyingCohomology.toZMod p (m + (n + 1))
          (DirectSum.gMulHom (ClassifyingCohomology p) x (bockstein (p := p) n y)) := by
  simp only [ClassifyingCohomology.toZMod_bockstein, ClassifyingCohomology.toZMod_gMulHom]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 = 1 := by omega
    have hm2 : Even m := Nat.even_iff.mpr hm
    simp [hm, hn, hmn, hm2.neg_one_pow]
  · have hmn : (m + n) % 2 = 1 := by omega
    have hm1 : (m + 1) % 2 = 0 := by omega
    simp [hm, hn, hmn, hm1]
  · have hm1 : (m + 1) % 2 = 0 := by omega
    have hn1 : (n + 1) % 2 = 0 := by omega
    have hm2 : Odd m := Nat.odd_iff.mpr hm
    simp [hm, hn, hm1, hn1, hm2.neg_one_pow]

/-- Intrinsic graded Bockstein Leibniz derivation rule on
`AlgebraicTopology.ClassifyingCohomology`: for all $p, m, n \in \mathbb{N}$,
$x \in H^m(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$, and
$y \in H^n(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$,
$d_{1, m+n}(x \smile y) = (d_{1,m} x) \smile y + (-1)^m \cdot (x \smile d_{1,n} y)$. -/
theorem classifyingCohomology_bockstein_gMulHom (p m n : ℕ) (x : ClassifyingCohomology p m)
    (y : ClassifyingCohomology p n) :
    bockstein (p := p) (m + n) (DirectSum.gMulHom (ClassifyingCohomology p) x y) =
      (by omega : (m + 1) + n = (m + n) + 1) ▸
        DirectSum.gMulHom (ClassifyingCohomology p) (bockstein (p := p) m x) y +
      (-1 : ℤ) ^ m •
        DirectSum.gMulHom (ClassifyingCohomology p) x (bockstein (p := p) n y) := by
  apply ClassifyingCohomology.ext
  rw [map_add, ClassifyingCohomology.toZMod_eq_rec p, map_zsmul, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact toZMod_bockstein_gMulHom p m n x y

/-- Coordinate form of the general-prime $\mathcal{P}^1$-Adem relation on
`AlgebraicTopology.ClassifyingCohomology`: for every $p \ge 1$ and all $b, n \in \mathbb{N}$ and
$x \in H^n(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$,
$\mathcal{P}^1(\mathcal{P}^b(x)) = (b + 1)\,\mathcal{P}^{b+1}(x)$. -/
theorem toZMod_reducedPower_one_comp {p : ℕ} (hp : 1 ≤ p) (b n : ℕ)
    (x : ClassifyingCohomology p n) :
    ClassifyingCohomology.toZMod p ((n + 2 * b * (p - 1)) + 2 * 1 * (p - 1))
      (reducedPower (p := p) 1 (n + 2 * b * (p - 1))
        (reducedPower (p := p) b n x)) =
      ((b + 1 : ℕ) : ZMod p) *
        ClassifyingCohomology.toZMod p (n + 2 * (b + 1) * (p - 1))
          (reducedPower (p := p) (b + 1) n x) := by
  simp only [ClassifyingCohomology.toZMod_reducedPower]
  rw [(by rw [mul_assoc, Nat.add_mul_div_left _ _ (by omega : 0 < 2)] :
      (n + 2 * b * (p - 1)) / 2 = n / 2 + b * (p - 1)),
    Nat.choose_one_right, ← mul_assoc, ← mul_assoc]
  congr 1
  rcases lt_or_ge (n / 2) b with hlt | hge
  · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : n / 2 < b + 1)]
  · have hident : (n / 2 + b * (p - 1)) * (n / 2).choose b =
        (b + 1) * (n / 2).choose (b + 1) + p * (b * (n / 2).choose b) := by
      have hc := Nat.choose_succ_right_eq (n / 2) b
      have h1 : n / 2 + b * (p - 1) = (n / 2 - b) + p * b := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_comm b p]
        have hbp : b ≤ p * b := Nat.le_mul_of_pos_left b hp
        omega
      calc
        (n / 2 + b * (p - 1)) * (n / 2).choose b =
          ((n / 2 - b) + p * b) * (n / 2).choose b := by rw [h1]
        _ = (n / 2).choose b * (n / 2 - b) + p * (b * (n / 2).choose b) := by ring
        _ = (b + 1) * (n / 2).choose (b + 1) + p * (b * (n / 2).choose b) := by
              rw [← hc, mul_comm ((n / 2).choose (b + 1)) (b + 1)]
    have hcast := congrArg (Nat.cast (R := ZMod p)) hident
    push_cast at hcast ⊢
    simpa [ZMod.natCast_self] using hcast

/-- Intrinsic general-prime $\mathcal{P}^1$-Adem relation on
`AlgebraicTopology.ClassifyingCohomology`: for every $p \ge 1$ and all $b, n \in \mathbb{N}$ and
$x \in H^n(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$,
$\mathcal{P}^1(\mathcal{P}^b(x)) = (b + 1) \cdot \mathcal{P}^{b+1}(x)$. -/
theorem classifyingCohomology_reducedPower_one_comp {p : ℕ} (hp : 1 ≤ p) (b n : ℕ)
    (x : ClassifyingCohomology p n) :
    reducedPower (p := p) 1 (n + 2 * b * (p - 1)) (reducedPower (p := p) b n x) =
      (b + 1) • ((by ring : n + 2 * (b + 1) * (p - 1) =
        (n + 2 * b * (p - 1)) + 2 * 1 * (p - 1)) ▸
        reducedPower (p := p) (b + 1) n x) := by
  apply ClassifyingCohomology.ext
  rw [map_nsmul, ClassifyingCohomology.toZMod_eq_rec p, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  simpa only [Nat.cast_add, Nat.cast_one] using toZMod_reducedPower_one_comp hp b n x

/-- Vanishing specialization of the general-prime $\mathcal{P}^1$-Adem relation at $b = p k - 1$:
for all $p \ge 1$, $k \ge 1$, $n \in \mathbb{N}$, and
$x \in H^n(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$,
$\mathcal{P}^1(\mathcal{P}^{pk-1}(x)) = 0$. -/
theorem classifyingCohomology_reducedPower_one_comp_pred_mul {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    (n : ℕ) (x : ClassifyingCohomology p n) :
    reducedPower (p := p) 1 (n + 2 * (p * k - 1) * (p - 1))
      (reducedPower (p := p) (p * k - 1) n x) = 0 := by
  apply ClassifyingCohomology.ext
  rw [toZMod_reducedPower_one_comp hp (p * k - 1) n x, map_zero]
  have hpk : 1 ≤ p * k := Nat.mul_pos hp hk
  rw [Nat.sub_add_cancel hpk, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

/-- At $p = 2$, $\mathcal{P}^1 \circ \mathcal{P}^{2k} = \mathcal{P}^{2k+1}$ in every degree
$n \in \mathbb{N}$ on `ClassifyingCohomology 2`. -/
theorem ClassifyingCohomology.reducedPower_two_one_comp_even (k n : ℕ)
    (x : ClassifyingCohomology 2 n) :
    reducedPower (p := 2) 1 (n + 2 * (2 * k) * (2 - 1))
      (reducedPower (p := 2) (2 * k) n x) =
      (by omega : n + 2 * (2 * k + 1) * (2 - 1) =
        (n + 2 * (2 * k) * (2 - 1)) + 2 * 1 * (2 - 1)) ▸
        reducedPower (p := 2) (2 * k + 1) n x := by
  rw [classifyingCohomology_reducedPower_one_comp (by omega) (2 * k) n x]
  ext
  simp [nsmul_eq_mul, (by decide : (2 : ZMod 2) = 0)]

/-- At $p = 2$, $\mathcal{P}^1 \circ \mathcal{P}^{2k+1} = 0$ in every degree $n \in \mathbb{N}$ on
`ClassifyingCohomology 2`. -/
theorem ClassifyingCohomology.reducedPower_two_one_comp_odd (k n : ℕ)
    (x : ClassifyingCohomology 2 n) :
    reducedPower (p := 2) 1 (n + 2 * (2 * k + 1) * (2 - 1))
      (reducedPower (p := 2) (2 * k + 1) n x) = 0 := by
  have h := classifyingCohomology_reducedPower_one_comp_pred_mul (p := 2) (k := k + 1)
    (by omega) (by omega) n x
  rwa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h

end ClassifyingLeibnizAndAdem

/-! ### Part 3: Halved-Degree Even Subring and Homogeneous Polynomial Isomorphism -/

section EvenDegreeSteenrodBridge

universe u

/-- Canonical additive equivalence $A_m \simeq_+ A_n$ induced by a degree equality $m = n$ on an
$\mathbb{N}$-graded family of additive commutative monoids $A = (A_n)_{n \in \mathbb{N}}$. -/
def gradedCastAddEquiv {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] {m n : ℕ} (h : m = n) :
    A m ≃+ A n :=
  h ▸ AddEquiv.refl (A m)

/-- Definitional unfolding of `AlgebraicTopology.gradedCastAddEquiv`. -/
lemma gradedCastAddEquiv_def {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] {m n : ℕ} (h : m = n) :
    gradedCastAddEquiv (A := A) h = h ▸ AddEquiv.refl (A m) := rfl

/-- Applying `AlgebraicTopology.gradedCastAddEquiv` along $h : m = n$ transports $x$ along $h$. -/
@[simp, grind =]
theorem gradedCastAddEquiv_apply {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] {m n : ℕ}
    (h : m = n) (x : A m) :
    gradedCastAddEquiv h x = h ▸ x := by
  subst h
  rfl

/-- For any graded additive commutative monoid $A = (A_k)_{k \in \mathbb{N}}$ and degree equality
$h : m = n$, the inverse of `AlgebraicTopology.gradedCastAddEquiv` along $h$ equals
`AlgebraicTopology.gradedCastAddEquiv` along $h^{-1} : n = m$. -/
@[simp, grind =]
theorem gradedCastAddEquiv_symm {A : ℕ → Type u} [∀ k, AddCommMonoid (A k)] {m n : ℕ}
    (h : m = n) :
    (gradedCastAddEquiv (A := A) h).symm = gradedCastAddEquiv (A := A) h.symm := by
  subst h
  rfl

/-- Applying the inverse of `AlgebraicTopology.gradedCastAddEquiv` transports along $h^{-1}$. -/
@[grind =]
theorem gradedCastAddEquiv_symm_apply {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] {m n : ℕ}
    (h : m = n) (y : A n) :
    (gradedCastAddEquiv h).symm y = h.symm ▸ y := by
  subst h
  rfl

/-- Along the reflexivity proof $m = m$, `AlgebraicTopology.gradedCastAddEquiv` acts as the
identity. -/
theorem gradedCastAddEquiv_refl {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] (m : ℕ) (x : A m) :
    gradedCastAddEquiv (rfl : m = m) x = x := rfl

/-- Composing two `AlgebraicTopology.gradedCastAddEquiv` maps coincides with transporting along the
transitive equality. -/
theorem gradedCastAddEquiv_trans {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] {k m n : ℕ}
    (h₁ : k = m) (h₂ : m = n) (x : A k) :
    gradedCastAddEquiv h₂ (gradedCastAddEquiv h₁ x) = gradedCastAddEquiv (h₁.trans h₂) x := by
  subst h₁ h₂
  rfl

/-- On a constant graded additive commutative monoid $A_n = M$,
`AlgebraicTopology.gradedCastAddEquiv` acts as the identity for every equality $h : m = n$. -/
theorem gradedCastAddEquiv_const {M : Type u} [AddCommMonoid M] {m n : ℕ} (h : m = n) (x : M) :
    gradedCastAddEquiv (A := fun _ ↦ M) h x = x := by
  subst h
  rfl

/-- The halved-degree even sub-grading $B_m = A_{2m}$ ($m \in \mathbb{N}$) of an
$\mathbb{N}$-graded family $A = (A_n)_{n \in \mathbb{N}}$. -/
def EvenGrading (A : ℕ → Type u) (m : ℕ) : Type u :=
  A (2 * m)

/-- Definitional unfolding of `AlgebraicTopology.EvenGrading`. -/
lemma evenGrading_def (A : ℕ → Type u) (m : ℕ) :
    EvenGrading A m = A (2 * m) := rfl

namespace EvenGrading

section MonoidCarrier

variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]

/-- Additive commutative monoid structure on degree-$m$ elements of `EvenGrading A`. -/
instance instAddCommMonoid (m : ℕ) : AddCommMonoid (EvenGrading A m) :=
  inferInstanceAs (AddCommMonoid (A (2 * m)))

/-- Canonical additive equivalence from $A_{2m}$ onto `EvenGrading A m`. -/
def ofEven (m : ℕ) : A (2 * m) ≃+ EvenGrading A m :=
  AddEquiv.refl (A (2 * m))

/-- Canonical additive equivalence from `EvenGrading A m` onto $A_{2m}$. -/
def toEven (m : ℕ) : EvenGrading A m ≃+ A (2 * m) :=
  AddEquiv.refl (A (2 * m))

/-- Applying `toEven` after `ofEven` recovers the element of $A_{2m}$. -/
@[simp, grind =]
theorem toEven_ofEven (m : ℕ) (x : A (2 * m)) :
    toEven m (ofEven m x) = x := rfl

/-- Applying `ofEven` after `toEven` recovers the element of `EvenGrading A m`. -/
@[simp, grind =]
theorem ofEven_toEven (m : ℕ) (x : EvenGrading A m) :
    ofEven m (toEven m x) = x := rfl

/-- The inverse of `ofEven m` is `toEven m`. -/
@[simp, grind =]
theorem symm_ofEven (m : ℕ) :
    (ofEven (A := A) m).symm = toEven m := rfl

/-- The inverse of `toEven m` is `ofEven m`. -/
@[simp, grind =]
theorem symm_toEven (m : ℕ) :
    (toEven (A := A) m).symm = ofEven m := rfl

/-- Extensionality for `EvenGrading A m` via `toEven`. -/
@[ext]
theorem ext {m : ℕ} {x y : EvenGrading A m} (h : toEven m x = toEven m y) : x = y :=
  h

/-- Compatibility of `EvenGrading.toEven` with equality transport across degrees. -/
theorem toEven_eq_rec {u v : ℕ} (h : u = v) (x : EvenGrading A u) :
    toEven v (h ▸ x) = congrArg (2 * ·) h ▸ toEven u x := by
  subst h
  rfl

end MonoidCarrier

section GroupAndNontrivial

/-- Additive commutative group structure on degree-$m$ elements of `EvenGrading A`. -/
instance instAddCommGroup {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] (m : ℕ) :
    AddCommGroup (EvenGrading A m) :=
  inferInstanceAs (AddCommGroup (A (2 * m)))

/-- Nontriviality of `EvenGrading A m` inherited from $A_{2m}$. -/
instance instNontrivial {A : ℕ → Type u} (m : ℕ) [Nontrivial (A (2 * m))] :
    Nontrivial (EvenGrading A m) :=
  inferInstanceAs (Nontrivial (A (2 * m)))

end GroupAndNontrivial

section GradedOne

variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] [GradedMonoid.GOne A]

/-- Multiplicative identity in degree $0$ on `EvenGrading A`, inherited from
$A_0 = A_{2 \cdot 0}$. -/
instance instGOne : GradedMonoid.GOne (EvenGrading A) where
  one := ofEven 0 (GradedMonoid.GOne.one : A 0)

/-- Coordinate formula for `GradedMonoid.GOne.one` on `EvenGrading A`. -/
@[simp, grind =]
theorem toEven_gOne :
    toEven 0 (GradedMonoid.GOne.one : EvenGrading A 0) = (GradedMonoid.GOne.one : A 0) := rfl

end GradedOne

section GradedMul

variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] [GradedMonoid.GMul A]

/-- Graded multiplication $\mu^{\mathrm{ev}}_{p,q} : A_{2p} \times A_{2q} \to A_{2(p+q)}$ on
`EvenGrading A`, transporting `GradedMonoid.GMul.mul` along $2p + 2q = 2(p + q)$. -/
instance instGMul : GradedMonoid.GMul (EvenGrading A) where
  mul {p q} x y :=
    ofEven (p + q)
      (gradedCastAddEquiv (A := A) (mul_add 2 p q).symm
        (GradedMonoid.GMul.mul (toEven p x) (toEven q y)))

/-- Coordinate formula for `GradedMonoid.GMul.mul` on `EvenGrading A`. -/
@[simp, grind =]
theorem toEven_gMul (p q : ℕ) (x : EvenGrading A p) (y : EvenGrading A q) :
    toEven (p + q) (GradedMonoid.GMul.mul x y) =
      (mul_add 2 p q).symm ▸ GradedMonoid.GMul.mul (toEven p x) (toEven q y) := by
  simp [GradedMonoid.GMul.mul]

end GradedMul

section GradedNonUnitalSemiring

variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] [DirectSum.GNonUnitalNonAssocSemiring A]

/-- Graded non-unital non-associative semiring structure on `EvenGrading A` inherited from $A$. -/
instance instGNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring (EvenGrading A) where
  mul_zero {p q} x := by
    apply ext
    rw [toEven_gMul, map_zero, DirectSum.GNonUnitalNonAssocSemiring.mul_zero, map_zero,
      ← gradedCastAddEquiv_apply (A := A), map_zero]
  zero_mul {p q} y := by
    apply ext
    rw [toEven_gMul, map_zero, DirectSum.GNonUnitalNonAssocSemiring.zero_mul, map_zero,
      ← gradedCastAddEquiv_apply (A := A), map_zero]
  mul_add {p q} x y z := by
    apply ext
    rw [toEven_gMul, map_add, map_add, toEven_gMul, toEven_gMul,
      DirectSum.GNonUnitalNonAssocSemiring.mul_add, ← gradedCastAddEquiv_apply (A := A), map_add,
      gradedCastAddEquiv_apply, gradedCastAddEquiv_apply]
  add_mul {p q} x y z := by
    apply ext
    rw [toEven_gMul, map_add, map_add, toEven_gMul, toEven_gMul,
      DirectSum.GNonUnitalNonAssocSemiring.add_mul, ← gradedCastAddEquiv_apply (A := A), map_add,
      gradedCastAddEquiv_apply, gradedCastAddEquiv_apply]

/-- Coordinate formula for `DirectSum.gMulHom` on `EvenGrading A`. -/
theorem toEven_gMulHom (p q : ℕ) (x : EvenGrading A p) (y : EvenGrading A q) :
    toEven (p + q) (DirectSum.gMulHom (EvenGrading A) x y) =
      (mul_add 2 p q).symm ▸ DirectSum.gMulHom A (toEven p x) (toEven q y) :=
  toEven_gMul p q x y

end GradedNonUnitalSemiring

section SquaresAndAlgebraBridge

variable {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]

/-- Canonical `SteenrodSquares` structure on `EvenGrading A` induced by any mod-$2$
`AlgebraicTopology.ReducedPowerOps` structure on $A$, setting
$\mathrm{Sq}^i_m = \tau_{2m + 2i(2-1),\, 2(m+i)} \circ \mathcal{P}^i_{2m}$. -/
instance instSteenrodSquares [ReducedPowerOps 2 A] : SteenrodSquares (EvenGrading A) where
  sq i m :=
    (ofEven (m + i)).toAddMonoidHom.comp <|
      (gradedCastAddEquiv (A := A)
        (by omega : 2 * m + 2 * i * (2 - 1) = 2 * (m + i))).toAddMonoidHom.comp <|
        (reducedPower (p := 2) i (2 * m)).comp (toEven m).toAddMonoidHom

/-- Coordinate formula for the $i$-th Steenrod square on `EvenGrading A` in halved degree $m$. -/
@[simp, grind =]
theorem toEven_sq [ReducedPowerOps 2 A] (i m : ℕ) (x : EvenGrading A m) :
    toEven (m + i) (SteenrodSquares.sq i m x) =
      (by omega : 2 * m + 2 * i * (2 - 1) = 2 * (m + i)) ▸
        reducedPower (p := 2) i (2 * m) (toEven m x) := by
  simp [SteenrodSquares.sq]

/-- Compatibility of Cartan terms on `EvenGrading A` for $0 \le i \le k$. -/
theorem toEven_cartanTerm_of_le [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps 2 A]
    (p q k i : ℕ) (x : EvenGrading A p) (y : EvenGrading A q) (hi : i ≤ k) :
    toEven (p + q + k) (SteenrodSquares.cartanTerm p q k i x y) =
      (by omega : (2 * p + 2 * q) + 2 * k * (2 - 1) = 2 * (p + q + k)) ▸
        gCartanTerm 2 (2 * p) (2 * q) k i (toEven p x) (toEven q y) := by
  rw [SteenrodSquares.cartanTerm_of_le p q k i x y hi, toEven_eq_rec, toEven_gMul,
    toEven_sq, toEven_sq, gCartanTerm_of_le 2 (2 * p) (2 * q) k i (toEven p x) (toEven q y) hi]
  have hcast : ∀ {u₁ u₂ v₁ v₂ r₁ r₂ w : ℕ} (hu : u₁ = 2 * u₂) (hv : v₁ = 2 * v₂)
      (hr : 2 * r₁ = 2 * r₂) (hw1 : u₁ + v₁ = w) (hw2 : 2 * u₂ + 2 * v₂ = 2 * r₁)
      (hw3 : w = 2 * r₂) (a : A u₁) (b : A v₁),
      (hr ▸ (hw2 ▸ DirectSum.gMulHom A (hu ▸ a) (hv ▸ b) : A (2 * r₁)) : A (2 * r₂)) =
        hw3 ▸ (hw1 ▸ DirectSum.gMulHom A a b) := by
    intro u₁ u₂ v₁ v₂ r₁ r₂ w hu hv hr hw1 hw2 hw3 a b
    have hr' : r₁ = r₂ := by omega
    subst hu hv hr' hw1
    rfl
  exact hcast (by omega) (by omega) (by omega)
    (cartanDegree_eq 2 (2 * p) (2 * q) k i hi) (mul_add 2 (p + i) (q + (k - i))).symm
    (by omega) _ _

/-- Every mod-$2$ Steenrod reduced power algebra (`AlgebraicTopology.IsReducedPowerAlgebra`)
canonically induces a Steenrod square algebra (`AlgebraicTopology.IsSteenrodAlgebra`) on its
halved-degree even subring `EvenGrading A`. -/
instance instIsSteenrodAlgebra [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps 2 A]
    [IsReducedPowerAlgebra 2 A] :
    IsSteenrodAlgebra (EvenGrading A) where
  sq_zero n x := by
    apply ext
    rw [toEven_sq]
    exact IsReducedPowerAlgebra.reducedPower_zero (p := 2) (2 * n) (toEven n x)
  sq_self p x := by
    apply ext
    rw [toEven_sq, toEven_gMul,
      IsReducedPowerAlgebra.reducedPower_two_mul (p := 2) p (toEven p x),
      gCupPow_succ, gCupPow_zero, ← gradedCastAddEquiv_apply (A := A),
      ← gradedCastAddEquiv_apply (A := A), gradedCastAddEquiv_trans, gradedCastAddEquiv_apply]
    rfl
  sq_of_gt {p i} x hi := by
    apply ext
    rw [toEven_sq,
      IsReducedPowerAlgebra.reducedPower_eq_zero_of_lt (p := 2) (2 * p) i (toEven p x) (by omega),
      map_zero, ← gradedCastAddEquiv_apply (A := A), map_zero]
  sq_mul p q k x y := by
    apply ext
    rw [map_sum]
    have hsum : ∑ i ∈ Finset.range (k + 1),
        toEven (p + q + k) (SteenrodSquares.cartanTerm p q k i x y) =
        gradedCastAddEquiv (A := A)
          (by omega : (2 * p + 2 * q) + 2 * k * (2 - 1) = 2 * (p + q + k))
          (∑ i ∈ Finset.range (k + 1),
            gCartanTerm 2 (2 * p) (2 * q) k i (toEven p x) (toEven q y)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [toEven_cartanTerm_of_le p q k i x y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
        gradedCastAddEquiv_apply]
    rw [hsum, gradedCastAddEquiv_apply,
      ← IsReducedPowerAlgebra.reducedPower_mul (p := 2) (2 * p) (2 * q) k (toEven p x) (toEven q y),
      toEven_sq, toEven_gMul]
    have hcast : ∀ {m₁ m₂ r : ℕ} (hm : m₁ = m₂) (z : A m₁)
        (hr1 : m₁ + 2 * k * (2 - 1) = r) (hr2 : m₂ + 2 * k * (2 - 1) = r),
        hr2 ▸ reducedPower (p := 2) k m₂ (hm ▸ z) = hr1 ▸ reducedPower (p := 2) k m₁ z := by
      intro m₁ m₂ r hm z hr1 hr2
      subst hm hr1
      rfl
    exact hcast (mul_add 2 p q).symm _ _ _

end SquaresAndAlgebraBridge

section ZeroWitness

attribute [local instance] zeroReducedPowerOps

/-- Equipping $A$ with `AlgebraicTopology.zeroReducedPowerOps` at $p = 2$ induces the identically
zero `SteenrodSquares` homomorphisms on `EvenGrading A`. -/
theorem sq_zeroReducedPowerOps {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] (i m : ℕ) :
    SteenrodSquares.sq (A := EvenGrading A) i m = 0 := by
  ext x
  apply EvenGrading.ext
  rw [toEven_sq, zeroReducedPowerOps_reducedPower, AddMonoidHom.zero_apply,
    AddMonoidHom.zero_apply, map_zero, ← gradedCastAddEquiv_apply (A := A), map_zero]

/-- On any graded non-unital semiring $A$ with nontrivial degree-$0$ component, the
`SteenrodSquares` structure on `EvenGrading A` induced by `zeroReducedPowerOps 2 A` violates
`AlgebraicTopology.IsSteenrodAlgebra`. -/
theorem not_isSteenrodAlgebra_zeroReducedPowerOps (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [Nontrivial (A 0)] :
    ¬ IsSteenrodAlgebra (EvenGrading A) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : A 0)
  have h0 : SteenrodSquares.sq (A := EvenGrading A) 0 0 (ofEven 0 x) = ofEven 0 x :=
    h.sq_zero 0 (ofEven 0 x)
  rw [sq_zeroReducedPowerOps 0 0, AddMonoidHom.zero_apply] at h0
  exact hx (by simpa using congrArg (toEven 0) h0.symm)

end ZeroWitness

end EvenGrading

/-- Canonical degreewise additive isomorphism
$H^{2m}(B\mathbb{Z}/2\mathbb{Z}; \mathbb{F}_2) \simeq_+ \mathbb{F}_2[X]_m$ identifying the halved
even grading `EvenGrading (ClassifyingCohomology 2) m` with the $m$-th homogeneous monomial
submodule `Polynomial.monomialSubmodule (ZMod 2) m`. -/
noncomputable def evenClassifyingPolyAddEquiv (m : ℕ) :
    EvenGrading (ClassifyingCohomology 2) m ≃+ Polynomial.monomialSubmodule (ZMod 2) m :=
  (EvenGrading.toEven m).trans
    ((ClassifyingCohomology.toZMod 2 (2 * m)).trans
      (Polynomial.monomialLinearEquiv (ZMod 2) m).toAddEquiv)

/-- Definitional unfolding of `AlgebraicTopology.evenClassifyingPolyAddEquiv`. -/
lemma evenClassifyingPolyAddEquiv_def (m : ℕ) :
    evenClassifyingPolyAddEquiv m =
      (EvenGrading.toEven m).trans
        ((ClassifyingCohomology.toZMod 2 (2 * m)).trans
          (Polynomial.monomialLinearEquiv (ZMod 2) m).toAddEquiv) := rfl

/-- Applying `AlgebraicTopology.evenClassifyingPolyAddEquiv` maps an even classifying class $x$ to
the degree-$m$ monomial with coefficient `toZMod 2 (2 * m) (toEven m x)`. -/
@[simp, grind =]
theorem evenClassifyingPolyAddEquiv_apply (m : ℕ)
    (x : EvenGrading (ClassifyingCohomology 2) m) :
    evenClassifyingPolyAddEquiv m x =
      Polynomial.monomialLinearEquiv (ZMod 2) m
        (ClassifyingCohomology.toZMod 2 (2 * m) (EvenGrading.toEven m x)) := rfl

/-- Applying the inverse of `AlgebraicTopology.evenClassifyingPolyAddEquiv` extracts the degree-$m$
polynomial coefficient into `EvenGrading (ClassifyingCohomology 2) m`. -/
@[simp, grind =]
theorem evenClassifyingPolyAddEquiv_symm_apply (m : ℕ)
    (f : Polynomial.monomialSubmodule (ZMod 2) m) :
    (evenClassifyingPolyAddEquiv m).symm f =
      EvenGrading.ofEven m
        (ClassifyingCohomology.ofZMod 2 (2 * m)
          ((Polynomial.monomialLinearEquiv (ZMod 2) m).symm f)) :=
  rfl

/-- `AlgebraicTopology.evenClassifyingPolyAddEquiv` preserves the graded multiplicative identity in
degree $0$. -/
theorem evenClassifyingPolyAddEquiv_gOne :
    evenClassifyingPolyAddEquiv 0
      (GradedMonoid.GOne.one : EvenGrading (ClassifyingCohomology 2) 0) =
      GradedMonoid.GOne.one (A := fun m ↦ Polynomial.monomialSubmodule (ZMod 2) m) := by
  rw [evenClassifyingPolyAddEquiv_apply, EvenGrading.toEven_gOne,
    ClassifyingCohomology.toZMod_gOne, Polynomial.gOne_eq_monomialLinearEquiv]

/-- `AlgebraicTopology.evenClassifyingPolyAddEquiv` intertwines the graded cup product on
`EvenGrading (ClassifyingCohomology 2)` with the graded polynomial product on
`Polynomial.monomialSubmodule (ZMod 2)`. -/
theorem evenClassifyingPolyAddEquiv_gMul (p q : ℕ)
    (x : EvenGrading (ClassifyingCohomology 2) p)
    (y : EvenGrading (ClassifyingCohomology 2) q) :
    evenClassifyingPolyAddEquiv (p + q) (GradedMonoid.GMul.mul x y) =
      GradedMonoid.GMul.mul (A := fun m ↦ Polynomial.monomialSubmodule (ZMod 2) m)
        (evenClassifyingPolyAddEquiv p x) (evenClassifyingPolyAddEquiv q y) := by
  rw [evenClassifyingPolyAddEquiv_apply, EvenGrading.toEven_gMul,
    ClassifyingCohomology.toZMod_eq_rec 2, evenClassifyingPolyAddEquiv_apply,
    evenClassifyingPolyAddEquiv_apply, Polynomial.gMul_monomialLinearEquiv]
  congr 1
  exact ClassifyingCohomology.toZMod_gMulHom_of_not_odd 2 (2 * p) (2 * q) (by omega)
    (EvenGrading.toEven p x) (EvenGrading.toEven q y)

/-- `AlgebraicTopology.evenClassifyingPolyAddEquiv` intertwines all Steenrod square operations
$\mathrm{Sq}^i_m$ on `EvenGrading (ClassifyingCohomology 2)` with those on
`Polynomial.monomialSubmodule (ZMod 2)`. -/
theorem evenClassifyingPolyAddEquiv_sq (i m : ℕ)
    (x : EvenGrading (ClassifyingCohomology 2) m) :
    evenClassifyingPolyAddEquiv (m + i) (SteenrodSquares.sq i m x) =
      SteenrodSquares.sq (A := fun m ↦ Polynomial.monomialSubmodule (ZMod 2) m) i m
        (evenClassifyingPolyAddEquiv m x) := by
  rw [evenClassifyingPolyAddEquiv_apply, EvenGrading.toEven_sq,
    ClassifyingCohomology.toZMod_eq_rec 2, ClassifyingCohomology.toZMod_reducedPower,
    evenClassifyingPolyAddEquiv_apply, Polynomial.sq_monomialLinearEquiv,
    (by omega : 2 * m / 2 = m)]

end EvenDegreeSteenrodBridge

end AlgebraicTopology
