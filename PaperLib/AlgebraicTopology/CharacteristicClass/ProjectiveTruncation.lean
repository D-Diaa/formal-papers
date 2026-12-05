module

public import PaperLib.AlgebraicTopology.CharacteristicClass.EquivariantFormality
public import TauCeti.RingTheory.FormalGroup.Rescale.Basic
public import TauCeti.RingTheory.FormalGroup.ZSMul

import TauCeti.RingTheory.FormalGroup.Rescale.Hom

/-!
# Nilpotent Formal Group Evaluation and Projective Cohomology Truncations

Over any commutative ring $R$, a one-dimensional formal group law $F \in R\llbracket X, Y
\rrbracket$ evaluates algebraically via finite sums on nilpotent elements of any commutative
$R$-algebra $A$. In $H_R^*(\mathbb{CP}^N) = R[X] / (X^{N+1})$, the orientation class $\xi_N =
\pi_N^*(X)$ satisfies $\xi_N^{N+1} = 0$, making formal group laws, coordinate reorientations, and
line-bundle orientation classes computable by bounded polynomial truncations.

## Main declarations

- `PaperLib.FormalGroup.evalNilpotent1`, `PaperLib.FormalGroup.evalNilpotent2`,
  `PaperLib.FormalGroup.NilpotentPoint`, `PaperLib.FormalGroup.NilpotentPoint.instAddGroup`,
  `PaperLib.FormalGroup.NilpotentPoint.instAddCommGroup`,
  `PaperLib.FormalGroup.NilpotentPoint.map`, `PaperLib.FormalGroupHom.toNilpotentPointHom`,
  `PaperLib.FormalGroupIso.toNilpotentPointEquiv`,
  `PaperLib.FormalGroup.additiveNilpotentPointEquiv`, `PaperLib.FormalGroup.unipotentSubgroup`,
  `PaperLib.FormalGroup.multiplicativeNilpotentPointEquiv`.
- `PaperLib.AlgebraicTopology.projectiveOrientationClass`,
  `PaperLib.AlgebraicTopology.projectiveOrientationPoint`,
  `PaperLib.AlgebraicTopology.lineBundleOrientationClass`,
  `PaperLib.AlgebraicTopology.reorientedProjectiveClass`,
  `PaperLib.AlgebraicTopology.hopfTransitionAlgHom`,
  `PaperLib.AlgebraicTopology.reorientProjectiveAlgEquiv`,
  `PaperLib.AlgebraicTopology.one_sub_mul_lineBundleOrientationClass_natCast`,
  `PaperLib.AlgebraicTopology.one_sub_mul_lineBundleOrientationClass_neg_one`,
  `PaperLib.AlgebraicTopology.lineBundleOrientationClass_one`,
  `PaperLib.AlgebraicTopology.lineBundleOrientationClass_two_two_int`,
  `PaperLib.AlgebraicTopology.lineBundleOrientationClass_two_two_int_ne`.

## References

- D. Quillen, *On the formal group laws of unoriented and complex cobordism theory*,
  Bull. Amer. Math. Soc. **75** (1969), 1293–1298, doi:10.1090/s0002-9904-1969-12401-8.
- D. Quillen, *Elementary proofs of some results of cobordism theory using Steenrod operations*,
  Adv. Math. **7** (1971), 29–56, doi:10.1016/0001-8708(71)90041-7.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974.
- M. Hazewinkel, *Formal Groups and Applications*, Academic Press, 1978, ISBN 0-12-335150-2.
- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, AMS Chelsea Publishing,
  2003 (original 1986), doi:10.1090/chel/347.
-/

public section

namespace PaperLib

namespace FormalGroup

section EvalNilpotent
variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
/-- Finite-sum evaluation $\sum_{n \ge 0} c_n \cdot a^n$ of $g \in R\llbracket T \rrbracket$ at
$a \in A$. -/
noncomputable def evalNilpotent1 (g : PowerSeries R) (a : A) : A :=
  ∑ᶠ n : ℕ, PowerSeries.coeff n g • a ^ n

/-- Explicit finite-sum unfolding for `evalNilpotent1`. -/
lemma evalNilpotent1_def (g : PowerSeries R) (a : A) :
    evalNilpotent1 g a = ∑ᶠ n : ℕ, PowerSeries.coeff n g • a ^ n := (rfl)

/-- Finite-sum evaluation $\sum_{(i, j) \in \mathbb{N}^2} g_{i,j} \cdot a^i b^j$ of
$G \in R\llbracket X, Y \rrbracket$ at $a, b \in A$. -/
noncomputable def evalNilpotent2 (G : MvPowerSeries (Fin 2) R) (a b : A) : A :=
  ∑ᶠ p : ℕ × ℕ,
    MvPowerSeries.coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) G • (a ^ p.1 * b ^ p.2)

/-- Explicit finite-sum unfolding for `evalNilpotent2`. -/
lemma evalNilpotent2_def (G : MvPowerSeries (Fin 2) R) (a b : A) :
    evalNilpotent2 G a b = ∑ᶠ p : ℕ × ℕ,
      MvPowerSeries.coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) G • (a ^ p.1 * b ^ p.2) :=
  (rfl)

/-- Bounded-sum formula `evalNilpotent1 g a = ∑ n ∈ range M, coeff n g • a ^ n` when `a ^ M = 0`. -/
theorem evalNilpotent1_eq_sum_range (g : PowerSeries R) {a : A} {M : ℕ} (ha : a ^ M = 0) :
    evalNilpotent1 g a = ∑ n ∈ Finset.range M, PowerSeries.coeff n g • a ^ n := by
  rw [evalNilpotent1_def]
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range M) fun n hn ↦ ?_
  rw [Function.mem_support] at hn; simp only [Finset.coe_range, Set.mem_Iio]
  by_contra! hle; exact hn (by rw [pow_eq_zero_of_le hle ha, smul_zero])

/-- Bounded double-sum formula for `evalNilpotent2 G a b` when `a ^ M = 0` and `b ^ N = 0`. -/
theorem evalNilpotent2_eq_sum_range (G : MvPowerSeries (Fin 2) R) {a b : A} {M N : ℕ}
    (ha : a ^ M = 0) (hb : b ^ N = 0) :
    evalNilpotent2 G a b = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) G • (a ^ i * b ^ j) := by
  rw [evalNilpotent2_def, finsum_eq_sum_of_support_subset _ (s := Finset.range M ×ˢ Finset.range N)]
  · exact Finset.sum_product _ _ _
  · intro p hp
    rw [Function.mem_support] at hp
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨?_, ?_⟩ <;> by_contra! hle
    · exact hp (by rw [pow_eq_zero_of_le hle ha, zero_mul, smul_zero])
    · exact hp (by rw [pow_eq_zero_of_le hle hb, mul_zero, smul_zero])

/-- Evaluating a power series `g` at `0 : A` recovers the image of its constant coefficient. -/
@[simp, grind =] theorem evalNilpotent1_zero_right (g : PowerSeries R) :
    evalNilpotent1 g (0 : A) = algebraMap R A (PowerSeries.constantCoeff g) := by
  rw [evalNilpotent1_eq_sum_range g (pow_one (0 : A)), Finset.sum_range_one, pow_zero,
    Algebra.smul_def, mul_one, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Evaluating the zero power series at any `a : A` gives `0`. -/
@[simp, grind =] theorem evalNilpotent1_zero_left (a : A) :
    evalNilpotent1 (0 : PowerSeries R) a = 0 := by simp [evalNilpotent1_def]

/-- Evaluating the indeterminate `PowerSeries.X` at any nilpotent element `a` returns `a`. -/
@[simp, grind =] theorem evalNilpotent1_X {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (PowerSeries.X : PowerSeries R) a = a := by
  obtain ⟨M, haM⟩ := ha
  rw [evalNilpotent1_eq_sum_range _ (pow_eq_zero_of_le (n := M + 2) (by omega) haM),
    Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; rw [PowerSeries.coeff_X, ite_eq_right hb, zero_smul]
  · simp

private lemma subst_C_eq_C_evalNilpotent1 (g : PowerSeries R) {a : A} (ha : IsNilpotent a) :
    PowerSeries.subst (PowerSeries.C a) g = PowerSeries.C (evalNilpotent1 g a) := by
  have hc : PowerSeries.HasSubst (PowerSeries.C a : PowerSeries A) := PowerSeries.HasSubst.C ha
  ext k; rw [PowerSeries.coeff_C, PowerSeries.coeff_subst' hc g k]
  rcases k with _ | k
  · rw [ite_eq_left rfl, evalNilpotent1_def]; refine finsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← map_pow, PowerSeries.constantCoeff_C]
  · rw [ite_eq_right (Nat.succ_ne_zero k)]; refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    rw [← map_pow, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k), smul_zero]

private lemma subst_map_C_eq_C_evalNilpotent1 (g : PowerSeries R) {a : A} (ha : IsNilpotent a) :
    PowerSeries.subst (PowerSeries.C a) (PowerSeries.map (algebraMap R A) g) =
      PowerSeries.C (evalNilpotent1 g a) := by
  rw [subst_C_eq_C_evalNilpotent1 _ ha]; obtain ⟨M, haM⟩ := ha; congr 1
  rw [evalNilpotent1_eq_sum_range _ haM, evalNilpotent1_eq_sum_range _ haM]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [Algebra.smul_def]

private lemma constantCoeff_subst_pair_C (G : MvPowerSeries (Fin 2) R) {a b : A}
    (ha : IsNilpotent a) (hb : IsNilpotent b) :
    PowerSeries.constantCoeff (MvPowerSeries.subst ![PowerSeries.C a, PowerSeries.C b]
      (MvPowerSeries.map (algebraMap R A) G)) = evalNilpotent2 G a b := by
  have hxy : MvPowerSeries.HasSubst ![PowerSeries.C a, PowerSeries.C b] :=
    MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.C ha) (PowerSeries.HasSubst.C hb)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff,
    Finsupp.single_zero, MvPowerSeries.coeff_subst hxy _ 0, evalNilpotent2_def]
  let e : (ℕ × ℕ) ≃ (Fin 2 →₀ ℕ) :=
    ⟨fun p ↦ Finsupp.single 0 p.1 + Finsupp.single 1 p.2, fun d ↦ (d 0, d 1),
      fun p ↦ by ext <;> simp, fun d ↦ by ext s; fin_cases s <;> simp⟩
  rw [← finsum_comp_equiv e]; refine finsum_congr fun p ↦ ?_
  have he : e p = Finsupp.single 0 p.1 + Finsupp.single 1 p.2 := rfl
  have hd0 : (e p) 0 = p.1 := by simp [e]
  have hd1 : (e p) 1 = p.2 := by simp [e]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, hd0, hd1, he]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.constantCoeff_eq,
    ← map_pow, ← map_mul, PowerSeries.constantCoeff_C, Algebra.smul_def,
    Algebra.algebraMap_self, RingHom.id_apply]

private lemma subst_pair_C_eq_C_evalNilpotent2 (G : MvPowerSeries (Fin 2) R) {a b : A}
    (ha : IsNilpotent a) (hb : IsNilpotent b) :
    MvPowerSeries.subst ![PowerSeries.C a, PowerSeries.C b]
      (MvPowerSeries.map (algebraMap R A) G) = PowerSeries.C (evalNilpotent2 G a b) := by
  have hxy : MvPowerSeries.HasSubst ![PowerSeries.C a, PowerSeries.C b] :=
    MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.C ha) (PowerSeries.HasSubst.C hb)
  ext k; rcases k with _ | k
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_pair_C G ha hb]
  · rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k), PowerSeries.coeff,
      MvPowerSeries.coeff_subst hxy]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      ← PowerSeries.coeff_def rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← map_pow, ← map_mul, PowerSeries.coeff_C,
      Finsupp.single_eq_same, ite_eq_right (Nat.succ_ne_zero k), smul_zero]

/-- Univariate nilpotent evaluation is multiplicative at nilpotent arguments. -/
theorem evalNilpotent1_mul (f g : PowerSeries R) {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (f * g) a = evalNilpotent1 f a * evalNilpotent1 g a := by
  have h := PowerSeries.subst_mul (PowerSeries.HasSubst.C ha) f g
  rw [subst_C_eq_C_evalNilpotent1 _ ha, subst_C_eq_C_evalNilpotent1 _ ha,
    subst_C_eq_C_evalNilpotent1 _ ha, ← map_mul] at h
  simpa using congrArg PowerSeries.constantCoeff h

/-- Evaluating a univariate series with zero constant term at a nilpotent element is nilpotent. -/
theorem isNilpotent_evalNilpotent1 {g : PowerSeries R} (hg : g.constantCoeff = 0)
    {a : A} (ha : IsNilpotent a) : IsNilpotent (evalNilpotent1 g a) := by
  have hnil : IsNilpotent (MvPowerSeries.constantCoeff (PowerSeries.subst (PowerSeries.C a) g)) :=
    MvPowerSeries.IsNilpotent_subst (PowerSeries.HasSubst.C ha).const
      (by simpa [PowerSeries.constantCoeff_eq] using (hg ▸ IsNilpotent.zero))
  simpa [subst_C_eq_C_evalNilpotent1 g ha, ← PowerSeries.constantCoeff_eq] using hnil

/-- Evaluating a bivariate series with zero constant term at nilpotent elements is nilpotent. -/
theorem isNilpotent_evalNilpotent2 {G : MvPowerSeries (Fin 2) R} (hG : G.constantCoeff = 0)
    {a b : A} (ha : IsNilpotent a) (hb : IsNilpotent b) : IsNilpotent (evalNilpotent2 G a b) := by
  rw [← constantCoeff_subst_pair_C G ha hb, PowerSeries.constantCoeff_eq]
  exact MvPowerSeries.IsNilpotent_subst
    (MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.C ha) (PowerSeries.HasSubst.C hb))
    (by simp [MvPowerSeries.constantCoeff_map, hG, IsNilpotent.zero])

/-- Composition of univariate nilpotent evaluations corresponds to power-series substitution. -/
theorem evalNilpotent1_subst (g : PowerSeries R) {f : PowerSeries R} (hf : f.constantCoeff = 0)
    {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (g.subst f) a = evalNilpotent1 g (evalNilpotent1 f a) := by
  have h1 := subst_C_eq_C_evalNilpotent1 (g.subst f) ha
  rw [PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hf) (PowerSeries.HasSubst.C ha),
    subst_C_eq_C_evalNilpotent1 f ha,
    subst_C_eq_C_evalNilpotent1 g (isNilpotent_evalNilpotent1 hf ha)] at h1
  simpa using congrArg PowerSeries.constantCoeff h1.symm

/-- Every $R$-algebra homomorphism $\psi : A \to B$ commutes with `evalNilpotent1` at nilpotent
elements. -/
theorem map_evalNilpotent1 (ψ : A →ₐ[R] B) (g : PowerSeries R) {a : A} (ha : IsNilpotent a) :
    ψ (evalNilpotent1 g a) = evalNilpotent1 g (ψ a) := by
  obtain ⟨M, haM⟩ := ha
  rw [evalNilpotent1_eq_sum_range g haM,
    evalNilpotent1_eq_sum_range g (show (ψ a) ^ M = 0 by rw [← map_pow, haM, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [AlgHom.map_smul_of_tower, map_pow]

/-- Every $R$-algebra homomorphism $\psi : A \to B$ commutes with `evalNilpotent2` at nilpotent
elements. -/
theorem map_evalNilpotent2 (ψ : A →ₐ[R] B) (G : MvPowerSeries (Fin 2) R) {a b : A}
    (ha : IsNilpotent a) (hb : IsNilpotent b) :
    ψ (evalNilpotent2 G a b) = evalNilpotent2 G (ψ a) (ψ b) := by
  obtain ⟨M, haM⟩ := ha; obtain ⟨N, hbN⟩ := hb
  rw [evalNilpotent2_eq_sum_range G haM hbN, evalNilpotent2_eq_sum_range G
      (show (ψ a) ^ M = 0 by rw [← map_pow, haM, map_zero])
      (show (ψ b) ^ N = 0 by rw [← map_pow, hbN, map_zero]), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [AlgHom.map_smul_of_tower, map_mul, map_pow, map_pow]
end EvalNilpotent

section NilpotentPoint
variable {R : Type*} [CommRing R]
/-- The carrier $\mathfrak{N}_F(A)$ of **nilpotent points** of `F : FormalGroup R` in `A`. -/
structure NilpotentPoint (F : _root_.FormalGroup R) (A : Type*) [CommRing A] where
  /-- Underlying nilpotent coordinate in `A`. -/
  val : A
  /-- Witness that `val` belongs to the nilradical of `A`. -/
  isNilpotent : IsNilpotent val

namespace NilpotentPoint

/-- Two nilpotent points of `F` in `A` are equal if their underlying coordinates in `A` agree. -/
@[ext (iff := false)]
theorem ext {F : _root_.FormalGroup R} {A : Type*} [CommRing A]
    {x y : NilpotentPoint F A} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Two nilpotent points of `F` in `A` are equal if and only if their underlying coordinates in `A`
agree. -/
theorem ext_iff {F : _root_.FormalGroup R} {A : Type*} [CommRing A]
    {x y : NilpotentPoint F A} : x = y ↔ x.val = y.val :=
  ⟨congrArg NilpotentPoint.val, NilpotentPoint.ext⟩

section Carrier
variable (F : _root_.FormalGroup R) {A : Type*} [CommRing A]
/-- Zero point $0 \in \mathfrak{N}_F(A)$. -/
instance instZero : Zero (NilpotentPoint F A) := ⟨⟨0, IsNilpotent.zero⟩⟩

/-- The underlying element of the zero nilpotent point is `0`. -/
@[simp, grind =] theorem val_zero : (0 : NilpotentPoint F A).val = 0 := rfl

/-- Constructing a nilpotent point from `0` yields the zero point `0`. -/
@[simp, grind =] theorem mk_zero : (⟨0, IsNilpotent.zero⟩ : NilpotentPoint F A) = 0 := rfl

/-- Inhabited instance on `NilpotentPoint F A` witnessed by `0`. -/
instance instInhabited : Inhabited (NilpotentPoint F A) := ⟨0⟩
end Carrier

section GroupLaw
variable (F : _root_.FormalGroup R) {A : Type*} [CommRing A] [Algebra R A]
private noncomputable def toConstantPoint (x : NilpotentPoint F A) :
    (F.map (algebraMap R A)).Point Unit :=
  ⟨PowerSeries.C x.val, PowerSeries.HasSubst.C x.isNilpotent⟩

@[simp] private lemma val_toConstantPoint (x : NilpotentPoint F A) :
    (toConstantPoint F x).val = PowerSeries.C x.val := rfl

private lemma toConstantPoint_injective :
    Function.Injective (toConstantPoint (F := F) (A := A)) := fun x y h ↦ NilpotentPoint.ext <| by
  simpa [val_toConstantPoint] using
    congrArg (fun p : (F.map (algebraMap R A)).Point Unit ↦ PowerSeries.constantCoeff p.val) h

/-- Formal-group addition $x +_F y = \sum_{i,j \ge 0} a_{i,j} x^i y^j$ on `NilpotentPoint F A`. -/
noncomputable instance instAdd : Add (NilpotentPoint F A) :=
  ⟨fun x y ↦ ⟨evalNilpotent2 F.toPowerSeries x.val y.val,
    isNilpotent_evalNilpotent2 F.zero_constantCoeff x.isNilpotent y.isNilpotent⟩⟩

/-- Formal-group negation $-_F x = \sum_{n \ge 0} (\mathrm{coeff}_n\,\iota_F) x^n$. -/
noncomputable instance instNeg : Neg (NilpotentPoint F A) :=
  ⟨fun x ↦ ⟨evalNilpotent1 F.addInvX x.val,
    isNilpotent_evalNilpotent1 F.constantCoeff_addInvX x.isNilpotent⟩⟩

/-- Formal-group subtraction $x -_F y = x +_F (-_F y)$ on `NilpotentPoint F A`. -/
noncomputable instance instSub : Sub (NilpotentPoint F A) := ⟨fun x y ↦ x + -y⟩

/-- Natural-number formal multiple $n \cdot x = [n]_F(x)$ on `NilpotentPoint F A`. -/
noncomputable instance instSMulNat : SMul ℕ (NilpotentPoint F A) :=
  ⟨fun n x ↦ ⟨evalNilpotent1 (F.nsmulSeries n) x.val,
    isNilpotent_evalNilpotent1 (F.constantCoeff_nsmulSeries n) x.isNilpotent⟩⟩

/-- Integer formal multiple $k \cdot x = [k]_F(x)$ on `NilpotentPoint F A`. -/
noncomputable instance instSMulInt : SMul ℤ (NilpotentPoint F A) :=
  ⟨fun k x ↦ ⟨evalNilpotent1 (F.zsmulSeries k) x.val,
    isNilpotent_evalNilpotent1 (F.constantCoeff_zsmulSeries k) x.isNilpotent⟩⟩

/-- Underlying element of the formal-group sum `x + y`. -/
@[simp, grind =] theorem val_add (x y : NilpotentPoint F A) :
    (x + y).val = evalNilpotent2 F.toPowerSeries x.val y.val := rfl

/-- Underlying element of the formal-group negation `-x`. -/
@[simp, grind =] theorem val_neg (x : NilpotentPoint F A) :
    (-x).val = evalNilpotent1 F.addInvX x.val := rfl

/-- Underlying element of the formal-group difference `x - y`. -/
@[simp, grind =] theorem val_sub (x y : NilpotentPoint F A) : (x - y).val = (x + -y).val := rfl

/-- Underlying element of the natural-number formal multiple `n • x`. -/
@[simp, grind =] theorem val_nsmul (n : ℕ) (x : NilpotentPoint F A) :
    (n • x).val = evalNilpotent1 (F.nsmulSeries n) x.val := rfl

/-- Underlying element of the integer formal multiple `k • x`. -/
@[simp, grind =] theorem val_zsmul (k : ℤ) (x : NilpotentPoint F A) :
    (k • x).val = evalNilpotent1 (F.zsmulSeries k) x.val := rfl

private lemma toConstantPoint_zero : toConstantPoint F (0 : NilpotentPoint F A) = 0 :=
  Subtype.ext (map_zero PowerSeries.C)

private lemma toConstantPoint_add (x y : NilpotentPoint F A) :
    toConstantPoint F (x + y) = toConstantPoint F x + toConstantPoint F y := Subtype.ext <| by
  rw [val_toConstantPoint, val_add, _root_.FormalGroup.add_apply, val_toConstantPoint,
    val_toConstantPoint, _root_.FormalGroup.map_toPowerSeries,
    subst_pair_C_eq_C_evalNilpotent2 F.toPowerSeries x.isNilpotent y.isNilpotent]

private lemma toConstantPoint_neg (x : NilpotentPoint F A) :
    toConstantPoint F (-x) = -toConstantPoint F x := Subtype.ext <| by
  rw [val_toConstantPoint, val_neg, _root_.FormalGroup.neg_apply, val_toConstantPoint,
    ← F.map_addInvX, subst_map_C_eq_C_evalNilpotent1 F.addInvX x.isNilpotent]

private lemma toConstantPoint_nsmul (n : ℕ) (x : NilpotentPoint F A) :
    toConstantPoint F (n • x) = n • toConstantPoint F x := Subtype.ext <| by
  rw [val_toConstantPoint, val_nsmul, ← (F.map (algebraMap R A)).subst_nsmulSeries,
    val_toConstantPoint, ← F.map_nsmulSeries,
    subst_map_C_eq_C_evalNilpotent1 (F.nsmulSeries n) x.isNilpotent]

private lemma toConstantPoint_zsmul (k : ℤ) (x : NilpotentPoint F A) :
    toConstantPoint F (k • x) = k • toConstantPoint F x := Subtype.ext <| by
  rw [val_toConstantPoint, val_zsmul, ← (F.map (algebraMap R A)).subst_zsmulSeries,
    val_toConstantPoint, ← F.map_zsmulSeries,
    subst_map_C_eq_C_evalNilpotent1 (F.zsmulSeries k) x.isNilpotent]

/-- The nilpotent points $\mathfrak{N}_F(A)$ form an additive group under $0$, $+_F$, and $-_F$,
with integer scalar multiplication given by $[k]_F$. -/
noncomputable instance instAddGroup : AddGroup (NilpotentPoint F A) where
  add_assoc x y z := by
    apply toConstantPoint_injective F; simp only [toConstantPoint_add, _root_.add_assoc]
  zero_add x := by
    apply toConstantPoint_injective F; simp [toConstantPoint_add, toConstantPoint_zero]
  add_zero x := by
    apply toConstantPoint_injective F; simp [toConstantPoint_add, toConstantPoint_zero]
  nsmul n x := n • x
  nsmul_zero x := by
    apply toConstantPoint_injective F; simp [toConstantPoint_nsmul, toConstantPoint_zero]
  nsmul_succ n x := by
    apply toConstantPoint_injective F; simp [toConstantPoint_nsmul, succ_nsmul, toConstantPoint_add]
  zsmul k x := k • x
  zsmul_zero' x := by
    apply toConstantPoint_injective F; simp [toConstantPoint_zsmul, toConstantPoint_zero]
  zsmul_succ' n x := by
    apply toConstantPoint_injective F; simp [toConstantPoint_add, toConstantPoint_zsmul, add_zsmul]
  zsmul_neg' n x := by
    apply toConstantPoint_injective F
    rw [toConstantPoint_zsmul, toConstantPoint_neg, toConstantPoint_zsmul, ← neg_zsmul]; rfl
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel x := by
    apply toConstantPoint_injective F
    simp [toConstantPoint_add, toConstantPoint_neg, toConstantPoint_zero]

/-- When `F` is a commutative formal group law, $\mathfrak{N}_F(A)$ is an abelian group. -/
noncomputable instance instAddCommGroup [F.IsComm] : AddCommGroup (NilpotentPoint F A) where
  __ := instAddGroup F
  add_comm x y := by
    apply toConstantPoint_injective F
    rw [toConstantPoint_add, toConstantPoint_add, _root_.add_comm]

/-- Bounded truncation formula for formal-group addition when $x^M = 0$ and $y^N = 0$. -/
theorem val_add_eq_sum_range {x y : NilpotentPoint F A} {M N : ℕ}
    (hx : x.val ^ M = 0) (hy : y.val ^ N = 0) :
    (x + y).val = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) F.toPowerSeries •
        (x.val ^ i * y.val ^ j) :=
  evalNilpotent2_eq_sum_range F.toPowerSeries hx hy

/-- Bounded truncation formula for formal-group negation when $x^M = 0$. -/
theorem val_neg_eq_sum_range {x : NilpotentPoint F A} {M : ℕ} (hx : x.val ^ M = 0) :
    (-x).val = ∑ n ∈ Finset.range M, PowerSeries.coeff n F.addInvX • x.val ^ n :=
  evalNilpotent1_eq_sum_range F.addInvX hx

/-- Bounded truncation formula for natural-number formal multiples when $x^M = 0$. -/
theorem val_nsmul_eq_sum_range (n : ℕ) {x : NilpotentPoint F A} {M : ℕ} (hx : x.val ^ M = 0) :
    (n • x).val = ∑ m ∈ Finset.range M, PowerSeries.coeff m (F.nsmulSeries n) • x.val ^ m :=
  evalNilpotent1_eq_sum_range (F.nsmulSeries n) hx

/-- Bounded truncation formula for integer formal multiples when $x^M = 0$. -/
theorem val_zsmul_eq_sum_range (k : ℤ) {x : NilpotentPoint F A} {M : ℕ} (hx : x.val ^ M = 0) :
    (k • x).val = ∑ n ∈ Finset.range M, PowerSeries.coeff n (F.zsmulSeries k) • x.val ^ n :=
  evalNilpotent1_eq_sum_range (F.zsmulSeries k) hx
end GroupLaw

section Map
variable (F : _root_.FormalGroup R) {A B C : Type*}
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
/-- Functorial pushforward $\psi_* : \mathfrak{N}_F(A) \to_+ \mathfrak{N}_F(B)$ along
$\psi : A \toₐ[R] B$. -/
noncomputable def map (ψ : A →ₐ[R] B) : NilpotentPoint F A →+ NilpotentPoint F B where
  toFun x := ⟨ψ x.val, x.isNilpotent.map ψ⟩
  map_zero' := by ext; exact map_zero ψ
  map_add' x y := by ext; exact map_evalNilpotent2 ψ F.toPowerSeries x.isNilpotent y.isNilpotent

/-- Explicit unfolding formula for `PaperLib.FormalGroup.NilpotentPoint.map`. -/
lemma map_def (ψ : A →ₐ[R] B) (x : NilpotentPoint F A) :
    map F ψ x = ⟨ψ x.val, x.isNilpotent.map ψ⟩ := (rfl)

/-- The underlying element of `map F ψ x` is `ψ x.val`. -/
@[simp, grind =] theorem val_map (ψ : A →ₐ[R] B) (x : NilpotentPoint F A) :
    (map F ψ x).val = ψ x.val := (rfl)

/-- Functoriality on identities: `map F (AlgHom.id R A)` is the identity additive map. -/
@[simp, grind =] theorem map_id : map F (AlgHom.id R A) = AddMonoidHom.id (NilpotentPoint F A) := by
  ext; rfl

/-- Functoriality on compositions: `map F (ψ₂.comp ψ₁)` is `(map F ψ₂).comp (map F ψ₁)`. -/
@[simp, grind =] theorem map_comp (ψ₂ : B →ₐ[R] C) (ψ₁ : A →ₐ[R] B) :
    map F (ψ₂.comp ψ₁) = (map F ψ₂).comp (map F ψ₁) := by ext; rfl
end Map
end NilpotentPoint

/-- Evaluation of $f : F \to G$ preserves formal-group addition on nilpotent points. -/
theorem evalNilpotent1_hom_add {A : Type*} [CommRing A] [Algebra R A]
    {F G : _root_.FormalGroup R} (f : TauCeti.FormalGroupHom F G) (x y : NilpotentPoint F A) :
    evalNilpotent1 f.toPowerSeries (x + y).val =
      evalNilpotent2 G.toPowerSeries (evalNilpotent1 f.toPowerSeries x.val)
        (evalNilpotent1 f.toPowerSeries y.val) := by
  let fA := f.map (algebraMap R A)
  have h := congrArg (fun p : (G.map (algebraMap R A)).Point Unit ↦ PowerSeries.constantCoeff p.val)
    (fA.applyPoint_add (NilpotentPoint.toConstantPoint F x) (NilpotentPoint.toConstantPoint F y))
  have hfx : (fA.applyPoint (NilpotentPoint.toConstantPoint F x)).val =
      PowerSeries.C (evalNilpotent1 f.toPowerSeries x.val) := by
    rw [TauCeti.FormalGroupHom.applyPoint_val, NilpotentPoint.val_toConstantPoint,
      TauCeti.FormalGroupHom.map_toPowerSeries]
    exact subst_map_C_eq_C_evalNilpotent1 f.toPowerSeries x.isNilpotent
  have hfy : (fA.applyPoint (NilpotentPoint.toConstantPoint F y)).val =
      PowerSeries.C (evalNilpotent1 f.toPowerSeries y.val) := by
    rw [TauCeti.FormalGroupHom.applyPoint_val, NilpotentPoint.val_toConstantPoint,
      TauCeti.FormalGroupHom.map_toPowerSeries]
    exact subst_map_C_eq_C_evalNilpotent1 f.toPowerSeries y.isNilpotent
  have hlhs : PowerSeries.constantCoeff
      (fA.applyPoint (NilpotentPoint.toConstantPoint F x + NilpotentPoint.toConstantPoint F y)).val
      = evalNilpotent1 f.toPowerSeries (x + y).val := by
    rw [← NilpotentPoint.toConstantPoint_add, TauCeti.FormalGroupHom.applyPoint_val,
      NilpotentPoint.val_toConstantPoint, TauCeti.FormalGroupHom.map_toPowerSeries,
      subst_map_C_eq_C_evalNilpotent1 f.toPowerSeries (x + y).isNilpotent,
      PowerSeries.constantCoeff_C]
  have hrhs : PowerSeries.constantCoeff
      (fA.applyPoint (NilpotentPoint.toConstantPoint F x) +
        fA.applyPoint (NilpotentPoint.toConstantPoint F y)).val =
      evalNilpotent2 G.toPowerSeries (evalNilpotent1 f.toPowerSeries x.val)
        (evalNilpotent1 f.toPowerSeries y.val) := by
    rw [_root_.FormalGroup.add_apply, hfx, hfy, _root_.FormalGroup.map_toPowerSeries]
    exact constantCoeff_subst_pair_C G.toPowerSeries
      (isNilpotent_evalNilpotent1 f.zero_constantCoeff x.isNilpotent)
      (isNilpotent_evalNilpotent1 f.zero_constantCoeff y.isNilpotent)
  exact hlhs.symm.trans (h.trans hrhs)
end NilpotentPoint
end FormalGroup

section HomAndIso
open TauCeti
variable {R : Type*} [CommRing R] {F G H : _root_.FormalGroup R}

namespace FormalGroupHom
/-- Group homomorphism $f_A : \mathfrak{N}_F(A) \to_+ \mathfrak{N}_G(A)$ induced by $f : F \to G$.
-/
noncomputable def toNilpotentPointHom (f : TauCeti.FormalGroupHom F G) (A : Type*)
    [CommRing A] [Algebra R A] :
    FormalGroup.NilpotentPoint F A →+ FormalGroup.NilpotentPoint G A :=
  AddMonoidHom.mk'
    (fun x ↦ ⟨FormalGroup.evalNilpotent1 f.toPowerSeries x.val,
      FormalGroup.isNilpotent_evalNilpotent1 f.zero_constantCoeff x.isNilpotent⟩)
    (fun x y ↦ by ext; exact FormalGroup.evalNilpotent1_hom_add f x y)

section Props
variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
/-- Evaluating `toNilpotentPointHom f A x` in `A` applies `PaperLib.FormalGroup.evalNilpotent1`
to `f.toPowerSeries` and `x.val`. -/
@[simp, grind =] theorem val_toNilpotentPointHom (f : TauCeti.FormalGroupHom F G)
    (x : FormalGroup.NilpotentPoint F A) :
    (toNilpotentPointHom f A x).val = FormalGroup.evalNilpotent1 f.toPowerSeries x.val := (rfl)

/-- Functoriality on identities: `toNilpotentPointHom (id F) A` is the identity additive map. -/
@[simp, grind =] theorem toNilpotentPointHom_id :
    toNilpotentPointHom (TauCeti.FormalGroupHom.id F) A =
      AddMonoidHom.id (FormalGroup.NilpotentPoint F A) := by
  ext x; simp [FormalGroup.evalNilpotent1_X x.isNilpotent]

/-- Functoriality on compositions: `toNilpotentPointHom (g.comp f) A` is the composition of
`toNilpotentPointHom g A` and `toNilpotentPointHom f A`. -/
@[simp, grind =] theorem toNilpotentPointHom_comp (g : TauCeti.FormalGroupHom G H)
    (f : TauCeti.FormalGroupHom F G) : toNilpotentPointHom (g.comp f) A =
      (toNilpotentPointHom g A).comp (toNilpotentPointHom f A) := by
  ext x
  simp only [AddMonoidHom.comp_apply, val_toNilpotentPointHom,
    TauCeti.FormalGroupHom.comp_toPowerSeries]
  exact FormalGroup.evalNilpotent1_subst g.toPowerSeries f.zero_constantCoeff x.isNilpotent

/-- Naturality of `toNilpotentPointHom` with respect to $\psi : A \toₐ[R] B$. -/
theorem toNilpotentPointHom_map (f : TauCeti.FormalGroupHom F G) (ψ : A →ₐ[R] B)
    (x : FormalGroup.NilpotentPoint F A) :
    toNilpotentPointHom f B (FormalGroup.NilpotentPoint.map F ψ x) =
      FormalGroup.NilpotentPoint.map G ψ (toNilpotentPointHom f A x) :=
  FormalGroup.NilpotentPoint.ext
    (FormalGroup.map_evalNilpotent1 ψ f.toPowerSeries x.isNilpotent).symm
end Props
end FormalGroupHom

namespace FormalGroupIso
/-- Group isomorphism $f_A : \mathfrak{N}_F(A) \simeq_+ \mathfrak{N}_G(A)$ induced by
$f : F \xrightarrow{\sim} G$. -/
noncomputable def toNilpotentPointEquiv (f : TauCeti.FormalGroupIso F G) (A : Type*)
    [CommRing A] [Algebra R A] :
    FormalGroup.NilpotentPoint F A ≃+ FormalGroup.NilpotentPoint G A where
  toFun := FormalGroupHom.toNilpotentPointHom f.toHom A
  invFun := FormalGroupHom.toNilpotentPointHom f.invHom A
  left_inv x := by
    have h := congrArg (fun k : TauCeti.FormalGroupHom F F ↦
      FormalGroupHom.toNilpotentPointHom k A) f.invHom_comp_toHom
    simpa only [FormalGroupHom.toNilpotentPointHom_comp, FormalGroupHom.toNilpotentPointHom_id,
      AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using DFunLike.congr_fun h x
  right_inv x := by
    have h := congrArg (fun k : TauCeti.FormalGroupHom G G ↦
      FormalGroupHom.toNilpotentPointHom k A) f.toHom_comp_invHom
    simpa only [FormalGroupHom.toNilpotentPointHom_comp, FormalGroupHom.toNilpotentPointHom_id,
      AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using DFunLike.congr_fun h x
  map_add' := map_add _

section Props
variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
/-- Underlying additive homomorphism of `toNilpotentPointEquiv f A`. -/
lemma toNilpotentPointEquiv_def (f : TauCeti.FormalGroupIso F G) :
    (toNilpotentPointEquiv f A).toAddMonoidHom =
      FormalGroupHom.toNilpotentPointHom f.toHom A := (rfl)

/-- Forward application of `toNilpotentPointEquiv f A` agrees with
`FormalGroupHom.toNilpotentPointHom f.toHom`. -/
@[simp, grind =] theorem toNilpotentPointEquiv_apply (f : TauCeti.FormalGroupIso F G)
    (x : FormalGroup.NilpotentPoint F A) :
    toNilpotentPointEquiv f A x = FormalGroupHom.toNilpotentPointHom f.toHom A x := (rfl)

/-- Inverse application of `toNilpotentPointEquiv f A` agrees with
`FormalGroupHom.toNilpotentPointHom f.invHom`. -/
@[simp, grind =] theorem toNilpotentPointEquiv_symm_apply (f : TauCeti.FormalGroupIso F G)
    (y : FormalGroup.NilpotentPoint G A) :
    (toNilpotentPointEquiv f A).symm y = FormalGroupHom.toNilpotentPointHom f.invHom A y := (rfl)

/-- The reflexive formal group isomorphism induces `AddEquiv.refl` on nilpotent points. -/
@[simp, grind =] theorem toNilpotentPointEquiv_refl :
    toNilpotentPointEquiv (TauCeti.FormalGroupIso.refl F) A =
      AddEquiv.refl (FormalGroup.NilpotentPoint F A) := by ext; simp

/-- The inverse formal group isomorphism induces the inverse equivalence on nilpotent points. -/
@[simp, grind =] theorem toNilpotentPointEquiv_symm (f : TauCeti.FormalGroupIso F G) :
    toNilpotentPointEquiv f.symm A = (toNilpotentPointEquiv f A).symm := by ext; simp

/-- Transitivity of `toNilpotentPointEquiv`: `toNilpotentPointEquiv (f.trans g) A` is the
composition of the induced equivalences. -/
@[simp, grind =] theorem toNilpotentPointEquiv_trans (f : TauCeti.FormalGroupIso F G)
    (g : TauCeti.FormalGroupIso G H) : toNilpotentPointEquiv (f.trans g) A =
      (toNilpotentPointEquiv f A).trans (toNilpotentPointEquiv g A) := by ext; simp

/-- Naturality of `toNilpotentPointEquiv` with respect to $\psi : A \toₐ[R] B$. -/
theorem toNilpotentPointEquiv_map (f : TauCeti.FormalGroupIso F G) (ψ : A →ₐ[R] B)
    (x : FormalGroup.NilpotentPoint F A) :
    toNilpotentPointEquiv f B (FormalGroup.NilpotentPoint.map F ψ x) =
      FormalGroup.NilpotentPoint.map G ψ (toNilpotentPointEquiv f A x) :=
  FormalGroupHom.toNilpotentPointHom_map f.toHom ψ x
end Props
end FormalGroupIso
end HomAndIso

namespace FormalGroup
section Specializations
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-- Addition on nilpotent points of $\mathbb{G}_a$ is ordinary ring addition in $A$. -/
@[grind =] theorem val_add_𝔾ₐ (x y : NilpotentPoint (_root_.FormalGroup.𝔾ₐ (R := R)) A) :
    (x + y).val = x.val + y.val := by
  have hxy : MvPowerSeries.HasSubst ![PowerSeries.C x.val, PowerSeries.C y.val] :=
    MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.C x.isNilpotent)
      (PowerSeries.HasSubst.C y.isNilpotent)
  have h := congrArg (fun p : ((_root_.FormalGroup.𝔾ₐ (R := R)).map (algebraMap R A)).Point Unit ↦
    PowerSeries.constantCoeff p.val)
    (NilpotentPoint.toConstantPoint_add (_root_.FormalGroup.𝔾ₐ (R := R)) x y)
  simpa [NilpotentPoint.val_toConstantPoint, _root_.FormalGroup.add_apply,
    _root_.FormalGroup.map_𝔾ₐ, _root_.FormalGroup.𝔾ₐ_toPowerSeries,
    MvPowerSeries.subst_add hxy, MvPowerSeries.subst_X hxy] using h

/-- Canonical additive group isomorphism $\mathfrak{N}_{\mathbb{G}_a}(A) \simeq_+ \mathfrak{N}(A)$
between nilpotent points of $\mathbb{G}_a$ and the nilradical of $A$. -/
def additiveNilpotentPointEquiv :
    NilpotentPoint (_root_.FormalGroup.𝔾ₐ (R := R)) A ≃+ nilradical A where
  toFun x := ⟨x.val, mem_nilradical.mpr x.isNilpotent⟩
  invFun y := ⟨y.val, mem_nilradical.mp y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := Subtype.ext (val_add_𝔾ₐ x y)

/-- Coercion of `additiveNilpotentPointEquiv x` to `A` is `x.val`. -/
@[simp, grind =] theorem coe_additiveNilpotentPointEquiv_apply
    (x : NilpotentPoint (_root_.FormalGroup.𝔾ₐ (R := R)) A) :
    (additiveNilpotentPointEquiv x : A) = x.val := (rfl)

/-- The underlying element of `additiveNilpotentPointEquiv.symm y` is `(y : A)`. -/
@[simp, grind =] theorem val_additiveNilpotentPointEquiv_symm_apply (y : nilradical A) :
    ((additiveNilpotentPointEquiv (R := R)).symm y).val = (y : A) := (rfl)

variable (A) in
/-- The **unipotent subgroup** $1 + \mathfrak{N}(A) = \{u \in A^\times \mid u - 1 \in
\mathfrak{N}(A)\} \le A^\times$ of a commutative ring $A$. -/
def unipotentSubgroup : Subgroup Aˣ where
  carrier := {u : Aˣ | IsNilpotent ((u : A) - 1)}
  one_mem' := by simp [IsNilpotent.zero]
  mul_mem' {u v} hu hv := by
    have hu' : IsNilpotent ((u : A) - 1) := hu; have hv' : IsNilpotent ((v : A) - 1) := hv
    change IsNilpotent (((u * v : Aˣ) : A) - 1)
    rw [show ((u * v : Aˣ) : A) - 1 = ((u : A) - 1) * (v : A) + ((v : A) - 1) by push_cast; ring]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_right hu') hv'
  inv_mem' {u} hu := by
    have hu' : IsNilpotent ((u : A) - 1) := hu; change IsNilpotent (((u⁻¹ : Aˣ) : A) - 1)
    rw [show ((u⁻¹ : Aˣ) : A) - 1 = -((u⁻¹ : Aˣ) : A) * ((u : A) - 1) by
      calc ((u⁻¹ : Aˣ) : A) - 1 = ((u⁻¹ : Aˣ) : A) * (1 - (u : A)) := by
            rw [mul_sub, mul_one, u.inv_mul]
        _ = -((u⁻¹ : Aˣ) : A) * ((u : A) - 1) := by ring]
    exact (Commute.all _ _).isNilpotent_mul_left hu'

/-- Carrier set of `unipotentSubgroup A`. -/
lemma unipotentSubgroup_def :
    (unipotentSubgroup A : Set Aˣ) = {u : Aˣ | IsNilpotent ((u : A) - 1)} := (rfl)

/-- Membership criterion for `unipotentSubgroup A`: `u` is unipotent iff `u - 1` is nilpotent. -/
@[simp, grind =] theorem mem_unipotentSubgroup_iff {u : Aˣ} :
    u ∈ unipotentSubgroup A ↔ IsNilpotent ((u : A) - 1) := Iff.rfl

/-- Addition on nilpotent points of $\mathbb{G}_m$ is given by $x + y + x y$. -/
@[grind =] theorem val_add_𝔾ₘ (x y : NilpotentPoint (_root_.FormalGroup.𝔾ₘ (R := R)) A) :
    (x + y).val = x.val + y.val + x.val * y.val := by
  have hxy : MvPowerSeries.HasSubst ![PowerSeries.C x.val, PowerSeries.C y.val] :=
    MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.C x.isNilpotent)
      (PowerSeries.HasSubst.C y.isNilpotent)
  have h := congrArg (fun p : ((_root_.FormalGroup.𝔾ₘ (R := R)).map (algebraMap R A)).Point Unit ↦
    PowerSeries.constantCoeff p.val)
    (NilpotentPoint.toConstantPoint_add (_root_.FormalGroup.𝔾ₘ (R := R)) x y)
  simpa [NilpotentPoint.val_toConstantPoint, _root_.FormalGroup.add_apply,
    _root_.FormalGroup.map_𝔾ₘ, _root_.FormalGroup.𝔾ₘ_toPowerSeries,
    MvPowerSeries.subst_add hxy, MvPowerSeries.subst_mul hxy,
    MvPowerSeries.subst_X hxy] using h

/-- Canonical multiplicative group isomorphism
$\mathrm{Multiplicative}(\mathfrak{N}_{\mathbb{G}_m}(A)) \simeq_* 1 + \mathfrak{N}(A)$ sending
$x \mapsto 1 + x$ with inverse $u \mapsto u - 1$. -/
noncomputable def multiplicativeNilpotentPointEquiv :
    Multiplicative (NilpotentPoint (_root_.FormalGroup.𝔾ₘ (R := R)) A) ≃* unipotentSubgroup A where
  toFun x :=
    ⟨Units.copy (Multiplicative.toAdd x).isNilpotent.neg.isUnit_one_sub.unit
        (1 + (Multiplicative.toAdd x).val) (by rw [IsUnit.unit_spec, sub_neg_eq_add]) _ rfl,
      by simpa [mem_unipotentSubgroup_iff] using (Multiplicative.toAdd x).isNilpotent⟩
  invFun u := Multiplicative.ofAdd ⟨(u.val : A) - 1, u.prop⟩
  left_inv x := by ext; simp
  right_inv u := by ext; simp
  map_mul' x y := by
    ext; simp only [Subgroup.coe_mul, Units.val_mul, Units.val_copy, toAdd_mul, val_add_𝔾ₘ]; ring

/-- Coercion of `multiplicativeNilpotentPointEquiv x` to `A` is `1 + (Multiplicative.toAdd x).val`.
-/
@[simp, grind =] theorem coe_multiplicativeNilpotentPointEquiv_apply
    (x : Multiplicative (NilpotentPoint (_root_.FormalGroup.𝔾ₘ (R := R)) A)) :
    (((multiplicativeNilpotentPointEquiv x : unipotentSubgroup A) : Aˣ) : A) =
      1 + (Multiplicative.toAdd x).val := (rfl)

/-- The underlying element of `multiplicativeNilpotentPointEquiv.symm u` is `u - 1`. -/
@[simp, grind =] theorem toAdd_val_multiplicativeNilpotentPointEquiv_symm_apply
    (u : unipotentSubgroup A) :
    (Multiplicative.toAdd ((multiplicativeNilpotentPointEquiv (R := R)).symm u)).val =
      ((u : Aˣ) : A) - 1 := (rfl)
end Specializations
end FormalGroup

namespace AlgebraicTopology
open _root_.AlgebraicTopology

section ProjectiveOrientation
variable {R : Type*} [CommRing R]
variable (R) in
/-- Canonical projective orientation class $\xi_N = \pi_N^*(X) \in H_R^*(\mathbb{CP}^N)$. -/
noncomputable def projectiveOrientationClass (N : ℕ) : CPNCohomology R N :=
  hopfTruncationHom N Polynomial.X

/-- Explicit unfolding formula for `projectiveOrientationClass`. -/
lemma projectiveOrientationClass_def (N : ℕ) :
    projectiveOrientationClass R N = hopfTruncationHom N Polynomial.X := (rfl)

/-- In $H_R^*(\mathbb{CP}^N)$, $\xi_N^{N+1} = 0$. -/
@[simp, grind =] theorem projectiveOrientationClass_pow_succ (N : ℕ) :
    projectiveOrientationClass R N ^ (N + 1) = 0 := by
  rw [projectiveOrientationClass_def, ← map_pow, ← RingHom.mem_ker, ker_hopfTruncationHom,
    mem_hopfIdeal_iff]

/-- Every power $\xi_N^m$ with $N + 1 \le m$ vanishes in $H_R^*(\mathbb{CP}^N)$. -/
theorem projectiveOrientationClass_pow_eq_zero {N m : ℕ} (hm : N + 1 ≤ m) :
    projectiveOrientationClass R N ^ m = 0 :=
  pow_eq_zero_of_le hm (projectiveOrientationClass_pow_succ N)

/-- The canonical orientation class $\xi_N$ is nilpotent in $H_R^*(\mathbb{CP}^N)$. -/
theorem isNilpotent_projectiveOrientationClass (N : ℕ) :
    IsNilpotent (projectiveOrientationClass R N) := ⟨N + 1, projectiveOrientationClass_pow_succ N⟩

/-- Over any nontrivial commutative ring $R$, $\xi_N^k \neq 0$ for all $0 \le k \le N$. -/
theorem projectiveOrientationClass_pow_ne_zero [Nontrivial R] {k N : ℕ} (hk : k ≤ N) :
    projectiveOrientationClass R N ^ k ≠ 0 := by
  rw [projectiveOrientationClass_def, ← map_pow]; intro h0
  rw [← RingHom.mem_ker, ker_hopfTruncationHom, mem_hopfIdeal_iff] at h0; obtain ⟨q, hq⟩ := h0
  have hc := congrArg (fun p : Polynomial R ↦ p.coeff k) hq
  rw [Polynomial.coeff_X_pow, ite_eq_left rfl, Polynomial.coeff_X_pow_mul'] at hc
  split_ifs at hc <;> [omega; exact one_ne_zero hc]

/-- Over any nontrivial commutative ring $R$, $\xi_1 \neq 0$ in $H_R^*(\mathbb{CP}^1)$. -/
theorem projectiveOrientationClass_one_ne_zero [Nontrivial R] :
    projectiveOrientationClass R 1 ≠ 0 := by
  simpa using projectiveOrientationClass_pow_ne_zero (R := R) (k := 1) (N := 1) le_rfl

/-- Over any nontrivial commutative ring $R$, $H_R^*(\mathbb{CP}^N)$ is nontrivial. -/
instance instNontrivialCPNCohomology [Nontrivial R] (N : ℕ) : Nontrivial (CPNCohomology R N) :=
  ⟨⟨1, 0, by simpa using projectiveOrientationClass_pow_ne_zero (R := R) (Nat.zero_le N)⟩⟩

/-- Canonical nilpotent formal-group point $\xi_N \in \mathfrak{N}_F(H_R^*(\mathbb{CP}^N))$. -/
noncomputable def projectiveOrientationPoint (F : _root_.FormalGroup R) (N : ℕ) :
    FormalGroup.NilpotentPoint F (CPNCohomology R N) :=
  ⟨projectiveOrientationClass R N, isNilpotent_projectiveOrientationClass N⟩

/-- Explicit unfolding formula for `projectiveOrientationPoint`. -/
lemma projectiveOrientationPoint_def (F : _root_.FormalGroup R) (N : ℕ) :
    projectiveOrientationPoint F N =
      ⟨projectiveOrientationClass R N, isNilpotent_projectiveOrientationClass N⟩ := (rfl)

/-- The underlying element of `projectiveOrientationPoint F N` is `projectiveOrientationClass R N`.
-/
@[simp, grind =] theorem val_projectiveOrientationPoint (F : _root_.FormalGroup R) (N : ℕ) :
    (projectiveOrientationPoint F N).val = projectiveOrientationClass R N := (rfl)

/-- First $F$-orientation class $c_1^F(\mathcal{O}(k)) = [k]_F(\xi_N) \in H_R^*(\mathbb{CP}^N)$ of
the $k$-th tensor power of the dual tautological line bundle ($k \in \mathbb{Z}$). -/
noncomputable def lineBundleOrientationClass (F : _root_.FormalGroup R) (N : ℕ) (k : ℤ) :
    CPNCohomology R N := (k • projectiveOrientationPoint F N).val

/-- Explicit unfolding formula for `lineBundleOrientationClass`. -/
lemma lineBundleOrientationClass_def (F : _root_.FormalGroup R) (N : ℕ) (k : ℤ) :
    lineBundleOrientationClass F N k = (k • projectiveOrientationPoint F N).val := (rfl)

/-- Bounded-sum formula $[k]_F(\xi_N) = \sum_{n=0}^N (\mathrm{coeff}_n\,[k]_F) \cdot \xi_N^n$. -/
theorem lineBundleOrientationClass_eq_sum_range (F : _root_.FormalGroup R) (N : ℕ) (k : ℤ) :
    lineBundleOrientationClass F N k = ∑ n ∈ Finset.range (N + 1),
      PowerSeries.coeff n (F.zsmulSeries k) • projectiveOrientationClass R N ^ n :=
  FormalGroup.NilpotentPoint.val_zsmul_eq_sum_range F k (projectiveOrientationClass_pow_succ N)

/-- The trivial line bundle has vanishing first $F$-orientation class: $[0]_F(\xi_N) = 0$. -/
@[simp, grind =] theorem lineBundleOrientationClass_zero (F : _root_.FormalGroup R) (N : ℕ) :
    lineBundleOrientationClass F N 0 = 0 := by
  rw [lineBundleOrientationClass_def, zero_smul, FormalGroup.NilpotentPoint.val_zero]

/-- The dual tautological line bundle $\mathcal{O}(1)$ has orientation class $\xi_N$. -/
@[simp, grind =] theorem lineBundleOrientationClass_one_int (F : _root_.FormalGroup R) (N : ℕ) :
    lineBundleOrientationClass F N 1 = projectiveOrientationClass R N := by
  rw [lineBundleOrientationClass_def, one_smul, val_projectiveOrientationPoint]

/-- Reoriented projective generator $\xi_N^\varphi = \sum_{n=0}^N (\mathrm{coeff}_n\,\varphi)\,
\xi_N^n \in H_R^*(\mathbb{CP}^N)$ attached to `φ : TauCeti.FormalCoordinate R`. -/
noncomputable def reorientedProjectiveClass (N : ℕ) (φ : TauCeti.FormalCoordinate R) :
    CPNCohomology R N :=
  ∑ n ∈ Finset.range (N + 1),
    algebraMap R (CPNCohomology R N) (PowerSeries.coeff n φ.toPowerSeries) *
      projectiveOrientationClass R N ^ n

/-- Explicit finite-sum unfolding for `reorientedProjectiveClass`. -/
lemma reorientedProjectiveClass_def (N : ℕ) (φ : TauCeti.FormalCoordinate R) :
    reorientedProjectiveClass N φ = ∑ n ∈ Finset.range (N + 1),
      algebraMap R (CPNCohomology R N) (PowerSeries.coeff n φ.toPowerSeries) *
        projectiveOrientationClass R N ^ n := (rfl)

/-- Identification of `reorientedProjectiveClass N φ` with nilpotent power-series evaluation
`PaperLib.FormalGroup.evalNilpotent1 φ.toPowerSeries (projectiveOrientationClass R N)`. -/
theorem reorientedProjectiveClass_eq_evalNilpotent1 (N : ℕ) (φ : TauCeti.FormalCoordinate R) :
    reorientedProjectiveClass N φ =
      FormalGroup.evalNilpotent1 φ.toPowerSeries (projectiveOrientationClass R N) := by
  rw [reorientedProjectiveClass_def,
    FormalGroup.evalNilpotent1_eq_sum_range φ.toPowerSeries (projectiveOrientationClass_pow_succ N)]
  exact Finset.sum_congr rfl fun n _ ↦ (Algebra.smul_def _ _).symm

/-- Reorienting by the identity formal coordinate `1` leaves $\xi_N$ unchanged. -/
@[simp, grind =] theorem reorientedProjectiveClass_one (N : ℕ) :
    reorientedProjectiveClass N (1 : TauCeti.FormalCoordinate R) =
      projectiveOrientationClass R N := by
  rw [reorientedProjectiveClass_eq_evalNilpotent1, TauCeti.FormalCoordinate.toPowerSeries_one,
    FormalGroup.evalNilpotent1_X (isNilpotent_projectiveOrientationClass N)]

/-- Hopf transition $R$-algebra homomorphism $\pi_{M,N}^* : H_R^*(\mathbb{CP}^M) \toₐ[R]
H_R^*(\mathbb{CP}^N)$ for $N \le M$. -/
noncomputable def hopfTransitionAlgHom {N M : ℕ} (hNM : N ≤ M) :
    CPNCohomology R M →ₐ[R] CPNCohomology R N where
  __ := hopfTransitionHom hNM
  commutes' r := by
    have hC (K : ℕ) : hopfTruncationHom K (Polynomial.C r) = algebraMap R (CPNCohomology R K) r :=
      by rw [hopfTruncationHom_apply]; rfl
    rw [← hC M, ← hC N]
    exact DFunLike.congr_fun (hopfTransitionHom_comp_truncation hNM) (Polynomial.C r)

/-- The underlying ring homomorphism of `hopfTransitionAlgHom hNM` is `hopfTransitionHom hNM`. -/
lemma hopfTransitionAlgHom_def {N M : ℕ} (hNM : N ≤ M) :
    (hopfTransitionAlgHom (R := R) hNM).toRingHom = hopfTransitionHom hNM := (rfl)

/-- Coercion of `hopfTransitionAlgHom hNM` to a function agrees with `hopfTransitionHom hNM`. -/
@[simp, grind =] theorem coe_hopfTransitionAlgHom {N M : ℕ} (hNM : N ≤ M) :
    ⇑(hopfTransitionAlgHom (R := R) hNM) = hopfTransitionHom hNM := (rfl)

/-- Reflexivity of skeletal Hopf transitions: `hopfTransitionAlgHom (le_refl N)` is the identity
algebra homomorphism. -/
@[simp, grind =] theorem hopfTransitionAlgHom_refl (N : ℕ) :
    hopfTransitionAlgHom (R := R) (le_refl N) = AlgHom.id R (CPNCohomology R N) :=
  AlgHom.ext fun x ↦ DFunLike.congr_fun (hopfTransitionHom_refl (R := R) N) x

/-- Transitivity of skeletal Hopf transitions: composing `hNM` after `hMK` yields `hNM.trans hMK`.
-/
@[simp, grind =] theorem hopfTransitionAlgHom_comp {N M K : ℕ} (hNM : N ≤ M) (hMK : M ≤ K) :
    (hopfTransitionAlgHom (R := R) hNM).comp (hopfTransitionAlgHom (R := R) hMK) =
      hopfTransitionAlgHom (R := R) (hNM.trans hMK) :=
  AlgHom.ext fun x ↦ DFunLike.congr_fun (hopfTransitionHom_comp (R := R) hNM hMK) x

/-- Skeletal Hopf transition sends $\xi_M$ to $\xi_N$. -/
@[simp, grind =] theorem hopfTransitionHom_projectiveOrientationClass {N M : ℕ} (hNM : N ≤ M) :
    hopfTransitionHom hNM (projectiveOrientationClass R M) = projectiveOrientationClass R N := by
  rw [projectiveOrientationClass_def, projectiveOrientationClass_def]
  exact DFunLike.congr_fun (hopfTransitionHom_comp_truncation hNM) Polynomial.X

/-- Pushing `projectiveOrientationPoint F M` forward along `hopfTransitionAlgHom hNM` yields
`projectiveOrientationPoint F N`. -/
@[simp, grind =] theorem nilpotentPoint_map_projectiveOrientationPoint (F : _root_.FormalGroup R)
    {N M : ℕ} (hNM : N ≤ M) :
    FormalGroup.NilpotentPoint.map F (hopfTransitionAlgHom hNM) (projectiveOrientationPoint F M) =
      projectiveOrientationPoint F N := by ext; simp

/-- Skeletal Hopf transition commutes with all integer formal-group multiples:
$\pi_{M,N}^*([k]_F(\xi_M)) = [k]_F(\xi_N)$ for every $k \in \mathbb{Z}$ and $N \le M$. -/
@[simp, grind =] theorem hopfTransitionHom_lineBundleOrientationClass (F : _root_.FormalGroup R)
    {N M : ℕ} (hNM : N ≤ M) (k : ℤ) :
    hopfTransitionHom hNM (lineBundleOrientationClass F M k) =
      lineBundleOrientationClass F N k := by
  rw [lineBundleOrientationClass_def, lineBundleOrientationClass_def, ← coe_hopfTransitionAlgHom]
  change (FormalGroup.NilpotentPoint.map F (hopfTransitionAlgHom hNM)
    (k • projectiveOrientationPoint F M)).val = _
  rw [map_zsmul, nilpotentPoint_map_projectiveOrientationPoint]

/-- Every $R$-algebra homomorphism out of $H_R^*(\mathbb{CP}^N)$ is uniquely determined by its
value on $\xi_N$. -/
theorem cpnCohomology_algHom_ext {A : Type*} [CommRing A] [Algebra R A] {N : ℕ}
    {f g : CPNCohomology R N →ₐ[R] A}
    (h : f (projectiveOrientationClass R N) = g (projectiveOrientationClass R N)) : f = g :=
  Ideal.Quotient.algHom_ext R <| Polynomial.algHom_ext <| by
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← hopfTruncationHom_apply,
      ← projectiveOrientationClass_def] using h

/-- Universal property of $H_R^*(\mathbb{CP}^N) = R[X]/(X^{N+1})$: any element $a \in A$ satisfying
$a^{N+1} = 0$ induces a unique $R$-algebra homomorphism $H_R^*(\mathbb{CP}^N) \toₐ[R] A$ sending
$\xi_N \mapsto a$. -/
noncomputable def cpnCohomologyLiftAlgHom {A : Type*} [CommRing A] [Algebra R A] (N : ℕ) (a : A)
    (ha : a ^ (N + 1) = 0) : CPNCohomology R N →ₐ[R] A :=
  Ideal.Quotient.liftₐ (hopfIdeal N) (Polynomial.aeval a) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := (mem_hopfIdeal_iff N p).mp hp
    rw [map_mul, map_pow, Polynomial.aeval_X, ha, zero_mul]

/-- The universal lift `cpnCohomologyLiftAlgHom N a ha` sends the canonical generator $\xi_N$ to
`a`. -/
@[simp, grind =] theorem cpnCohomologyLiftAlgHom_projectiveOrientationClass
    {A : Type*} [CommRing A] [Algebra R A] (N : ℕ) (a : A) (ha : a ^ (N + 1) = 0) :
    cpnCohomologyLiftAlgHom N a ha (projectiveOrientationClass R N) = a := by
  rw [projectiveOrientationClass_def, hopfTruncationHom_apply, ← Ideal.Quotient.mkₐ_eq_mk R,
    cpnCohomologyLiftAlgHom, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact Polynomial.aeval_X a

/-- For every formal coordinate `φ`, $(\xi_N^\varphi)^{N+1} = 0$ in $H_R^*(\mathbb{CP}^N)$. -/
@[simp, grind =] theorem reorientedProjectiveClass_pow_succ (N : ℕ)
    (φ : TauCeti.FormalCoordinate R) : reorientedProjectiveClass N φ ^ (N + 1) = 0 := by
  have hshift := φ.toPowerSeries.eq_X_mul_shift_add_const
  rw [φ.constantCoeff_toPowerSeries, map_zero, add_zero] at hshift
  rw [reorientedProjectiveClass_eq_evalNilpotent1, hshift,
    FormalGroup.evalNilpotent1_mul _ _ (isNilpotent_projectiveOrientationClass N),
    FormalGroup.evalNilpotent1_X (isNilpotent_projectiveOrientationClass N), mul_pow,
    projectiveOrientationClass_pow_succ, zero_mul]

/-- Reorientation $R$-algebra endomorphism sending $\xi_N \mapsto \xi_N^\varphi$. -/
noncomputable def reorientProjectiveAlgHom (N : ℕ) (φ : TauCeti.FormalCoordinate R) :
    CPNCohomology R N →ₐ[R] CPNCohomology R N :=
  cpnCohomologyLiftAlgHom N (reorientedProjectiveClass N φ)
    (reorientedProjectiveClass_pow_succ N φ)

/-- The reorientation endomorphism `reorientProjectiveAlgHom N φ` sends $\xi_N$ to
$\xi_N^\varphi$. -/
@[simp, grind =] theorem reorientProjectiveAlgHom_projectiveOrientationClass (N : ℕ)
    (φ : TauCeti.FormalCoordinate R) :
    reorientProjectiveAlgHom N φ (projectiveOrientationClass R N) =
      reorientedProjectiveClass N φ :=
  cpnCohomologyLiftAlgHom_projectiveOrientationClass N _ _

/-- Reorienting by the identity coordinate `1` yields the identity algebra endomorphism on
$H_R^*(\mathbb{CP}^N)$. -/
@[simp, grind =] theorem reorientProjectiveAlgHom_one (N : ℕ) :
    reorientProjectiveAlgHom N (1 : TauCeti.FormalCoordinate R) =
      AlgHom.id R (CPNCohomology R N) := cpnCohomology_algHom_ext (by simp)

/-- Applying $\Phi_{N,\psi}$ to $\xi_N^\varphi$ evaluates $\varphi * \psi$:
$\Phi_{N,\psi}(\xi_N^\varphi) = \xi_N^{\varphi * \psi}$. -/
@[simp, grind =] theorem reorientProjectiveAlgHom_reorientedProjectiveClass (N : ℕ)
    (φ ψ : TauCeti.FormalCoordinate R) :
    reorientProjectiveAlgHom N ψ (reorientedProjectiveClass N φ) =
      reorientedProjectiveClass N (φ * ψ) := by
  rw [reorientedProjectiveClass_eq_evalNilpotent1, reorientedProjectiveClass_eq_evalNilpotent1,
    FormalGroup.map_evalNilpotent1 (reorientProjectiveAlgHom N ψ) φ.toPowerSeries
      (isNilpotent_projectiveOrientationClass N),
    reorientProjectiveAlgHom_projectiveOrientationClass,
    reorientedProjectiveClass_eq_evalNilpotent1, TauCeti.FormalCoordinate.toPowerSeries_mul,
    FormalGroup.evalNilpotent1_subst φ.toPowerSeries ψ.constantCoeff_toPowerSeries
      (isNilpotent_projectiveOrientationClass N)]

/-- Composition law $\Phi_{N,\psi} \circ \Phi_{N,\varphi} = \Phi_{N,\varphi * \psi}$. -/
@[simp, grind =] theorem reorientProjectiveAlgHom_comp (N : ℕ) (φ ψ : TauCeti.FormalCoordinate R) :
    (reorientProjectiveAlgHom N ψ).comp (reorientProjectiveAlgHom N φ) =
      reorientProjectiveAlgHom N (φ * ψ) := cpnCohomology_algHom_ext (by simp)

/-- Reorientation $R$-algebra automorphism $\Phi_{N,\varphi} : H_R^*(\mathbb{CP}^N) \simeqₐ[R]
H_R^*(\mathbb{CP}^N)$ sending $\xi_N \mapsto \xi_N^\varphi$ with inverse $\Phi_{N,\varphi^{-1}}$. -/
noncomputable def reorientProjectiveAlgEquiv (N : ℕ) (φ : TauCeti.FormalCoordinate R) :
    CPNCohomology R N ≃ₐ[R] CPNCohomology R N :=
  AlgEquiv.ofAlgHom (reorientProjectiveAlgHom N φ) (reorientProjectiveAlgHom N φ⁻¹)
    (by rw [reorientProjectiveAlgHom_comp, inv_mul_cancel, reorientProjectiveAlgHom_one])
    (by rw [reorientProjectiveAlgHom_comp, mul_inv_cancel, reorientProjectiveAlgHom_one])

/-- Underlying algebra homomorphism of `reorientProjectiveAlgEquiv N φ`. -/
lemma reorientProjectiveAlgEquiv_def (N : ℕ) (φ : TauCeti.FormalCoordinate R) :
    (reorientProjectiveAlgEquiv N φ).toAlgHom = reorientProjectiveAlgHom N φ := (rfl)

/-- The reorientation automorphism `reorientProjectiveAlgEquiv N φ` sends $\xi_N$ to
$\xi_N^\varphi$. -/
@[simp, grind =] theorem reorientProjectiveAlgEquiv_projectiveOrientationClass (N : ℕ)
    (φ : TauCeti.FormalCoordinate R) :
    reorientProjectiveAlgEquiv N φ (projectiveOrientationClass R N) =
      reorientedProjectiveClass N φ := reorientProjectiveAlgHom_projectiveOrientationClass N φ

/-- The inverse of `reorientProjectiveAlgEquiv N φ` is `reorientProjectiveAlgEquiv N φ⁻¹`. -/
@[simp, grind =] theorem reorientProjectiveAlgEquiv_symm (N : ℕ)
    (φ : TauCeti.FormalCoordinate R) :
    (reorientProjectiveAlgEquiv N φ).symm = reorientProjectiveAlgEquiv N φ⁻¹ :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Pointwise action of `(reorientProjectiveAlgEquiv N φ).symm` agrees with
`reorientProjectiveAlgEquiv N φ⁻¹`. -/
@[grind =] theorem reorientProjectiveAlgEquiv_symm_apply (N : ℕ)
    (φ : TauCeti.FormalCoordinate R) (x : CPNCohomology R N) :
    (reorientProjectiveAlgEquiv N φ).symm x = reorientProjectiveAlgEquiv N φ⁻¹ x := (rfl)

/-- Reorienting by `1` gives the identity algebra automorphism `AlgEquiv.refl`. -/
@[simp, grind =] theorem reorientProjectiveAlgEquiv_one (N : ℕ) :
    reorientProjectiveAlgEquiv N (1 : TauCeti.FormalCoordinate R) = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ DFunLike.congr_fun (reorientProjectiveAlgHom_one (R := R) N) x

/-- Multiplicativity of reorientation automorphisms: `reorientProjectiveAlgEquiv N (φ * ψ)` is the
composition `φ` followed by `ψ`. -/
@[simp, grind =] theorem reorientProjectiveAlgEquiv_mul (N : ℕ)
    (φ ψ : TauCeti.FormalCoordinate R) :
    reorientProjectiveAlgEquiv N (φ * ψ) =
      (reorientProjectiveAlgEquiv N φ).trans (reorientProjectiveAlgEquiv N ψ) :=
  AlgEquiv.ext fun x ↦ DFunLike.congr_fun (reorientProjectiveAlgHom_comp N φ ψ).symm x

/-- Skeletal Hopf transition commutes with coordinate reorientations:
$\pi_{M,N}^* \circ \Phi_{M,\varphi} = \Phi_{N,\varphi} \circ \pi_{M,N}^*$ for $N \le M$. -/
@[simp, grind =] theorem hopfTransitionAlgHom_comp_reorientProjectiveAlgEquiv {N M : ℕ}
    (hNM : N ≤ M) (φ : TauCeti.FormalCoordinate R) :
    (hopfTransitionAlgHom hNM).comp (reorientProjectiveAlgEquiv M φ).toAlgHom =
      (reorientProjectiveAlgEquiv N φ).toAlgHom.comp (hopfTransitionAlgHom hNM) := by
  refine cpnCohomology_algHom_ext ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
    reorientProjectiveAlgEquiv_projectiveOrientationClass,
    reorientedProjectiveClass_eq_evalNilpotent1,
    FormalGroup.map_evalNilpotent1 (hopfTransitionAlgHom hNM) φ.toPowerSeries
      (isNilpotent_projectiveOrientationClass M),
    coe_hopfTransitionAlgHom, hopfTransitionHom_projectiveOrientationClass,
    reorientProjectiveAlgEquiv_projectiveOrientationClass,
    reorientedProjectiveClass_eq_evalNilpotent1]

/-- Pointwise compatibility of skeletal Hopf transition with coordinate reorientation. -/
@[simp, grind =] theorem hopfTransitionHom_reorientProjectiveAlgEquiv {N M : ℕ} (hNM : N ≤ M)
    (φ : TauCeti.FormalCoordinate R) (x : CPNCohomology R M) :
    hopfTransitionHom hNM (reorientProjectiveAlgEquiv M φ x) =
      reorientProjectiveAlgEquiv N φ (hopfTransitionHom hNM x) :=
  DFunLike.congr_fun (hopfTransitionAlgHom_comp_reorientProjectiveAlgEquiv hNM φ) x

/-- Coordinate change `φ : FormalCoordinate R` transports $F$-addition on nilpotent elements of any
$R$-algebra $A$ to $(\varphi \cdot F)$-addition via `_root_.FormalGroup.smulIso φ F`. -/
theorem evalNilpotent1_coordinateChange_add {A : Type*} [CommRing A] [Algebra R A]
    (F : _root_.FormalGroup R) (φ : TauCeti.FormalCoordinate R)
    (x y : FormalGroup.NilpotentPoint F A) :
    (FormalGroupIso.toNilpotentPointEquiv (_root_.FormalGroup.smulIso φ F) A x +
        FormalGroupIso.toNilpotentPointEquiv (_root_.FormalGroup.smulIso φ F) A y).val =
      FormalGroup.evalNilpotent1 φ.toPowerSeries (x + y).val := by
  rw [← map_add (FormalGroupIso.toNilpotentPointEquiv (_root_.FormalGroup.smulIso φ F) A),
    FormalGroupIso.toNilpotentPointEquiv_apply,
    FormalGroupHom.val_toNilpotentPointHom, _root_.FormalGroup.smulIso_toHom_toPowerSeries]

/-- On $H_R^*(\mathbb{CP}^N)$, evaluating $\varphi$ transports $F$-addition to
$(\varphi \cdot F)$-addition: $\xi_N^\varphi +_{\varphi \cdot F} \varphi(\eta) =
\varphi(\xi_N +_F \eta)$. -/
theorem reorientedProjectiveClass_add_smul (F : _root_.FormalGroup R) (N : ℕ)
    (φ : TauCeti.FormalCoordinate R) (η : FormalGroup.NilpotentPoint F (CPNCohomology R N)) :
    FormalGroup.evalNilpotent2 (φ • F).toPowerSeries (reorientedProjectiveClass N φ)
        (FormalGroup.evalNilpotent1 φ.toPowerSeries η.val) =
      FormalGroup.evalNilpotent1 φ.toPowerSeries (projectiveOrientationPoint F N + η).val := by
  have h := evalNilpotent1_coordinateChange_add F φ (projectiveOrientationPoint F N) η
  simpa only [FormalGroup.NilpotentPoint.val_add,
    FormalGroupIso.toNilpotentPointEquiv_apply,
    FormalGroupHom.val_toNilpotentPointHom, _root_.FormalGroup.smulIso_toHom_toPowerSeries,
    val_projectiveOrientationPoint, ← reorientedProjectiveClass_eq_evalNilpotent1] using h

/-- Naturality of $\Phi_{N,\varphi}$ on formal-group sums in $\mathfrak{N}_F(H_R^*(\mathbb{CP}^N))$:
$\Phi_{N,\varphi}(x +_F y) = \Phi_{N,\varphi}(x) +_F \Phi_{N,\varphi}(y)$. -/
theorem reorientProjectiveAlgEquiv_val_add (F : _root_.FormalGroup R) (N : ℕ)
    (φ : TauCeti.FormalCoordinate R) (x y : FormalGroup.NilpotentPoint F (CPNCohomology R N)) :
    reorientProjectiveAlgEquiv N φ (x + y).val =
      (FormalGroup.NilpotentPoint.map F (reorientProjectiveAlgEquiv N φ).toAlgHom x +
        FormalGroup.NilpotentPoint.map F (reorientProjectiveAlgEquiv N φ).toAlgHom y).val := by
  rw [← map_add (FormalGroup.NilpotentPoint.map F (reorientProjectiveAlgEquiv N φ).toAlgHom)]; rfl
end ProjectiveOrientation

section RescaledMultiplicativeAndLowDegree
variable {R : Type*} [CommRing R]
private noncomputable def rescaledMultUnitHom {A : Type*} [CommRing A] [Algebra R A] (β : R) :
    Multiplicative
      (FormalGroup.NilpotentPoint ((_root_.FormalGroup.𝔾ₘ (R := R)).rescale (-β)) A) →* Aˣ :=
  (FormalGroup.unipotentSubgroup A).subtype.comp
    ((FormalGroup.multiplicativeNilpotentPointEquiv (R := R) (A := A)).toMonoidHom.comp
      (AddMonoidHom.toMultiplicative
        (FormalGroupHom.toNilpotentPointHom
          ((_root_.FormalGroup.𝔾ₘ (R := R)).rescaleHom (-β)) A)))

private lemma coe_rescaledMultUnitHom_apply {A : Type*} [CommRing A] [Algebra R A] (β : R)
    (x : FormalGroup.NilpotentPoint ((_root_.FormalGroup.𝔾ₘ (R := R)).rescale (-β)) A) :
    ((rescaledMultUnitHom β (Multiplicative.ofAdd x) : Aˣ) : A) =
      1 - algebraMap R A β * x.val := by
  simp only [rescaledMultUnitHom, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom, FormalGroup.coe_multiplicativeNilpotentPointEquiv_apply,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    FormalGroupHom.val_toNilpotentPointHom, _root_.FormalGroup.rescaleHom_toPowerSeries]
  obtain ⟨M, hxM⟩ := x.isNilpotent
  rw [FormalGroup.evalNilpotent1_eq_sum_range _ (pow_eq_zero_of_le (n := M + 2) (by omega) hxM),
    Finset.sum_eq_single 1]
  · simp [Algebra.smul_def, sub_eq_add_neg]
  · intro b _ hb
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_X, ite_eq_right hb, smul_zero, zero_smul]
  · simp

/-- For $F_\beta = \mathbb{G}_m^{-\beta}$ and every $n \in \mathbb{N}$,
$1 - \beta \cdot [n]_{F_\beta}(\xi_N) = (1 - \beta \xi_N)^n$ in $H_R^*(\mathbb{CP}^N)$. -/
theorem one_sub_mul_lineBundleOrientationClass_natCast (β : R) (N n : ℕ) :
    1 - algebraMap R (CPNCohomology R N) β *
        lineBundleOrientationClass ((_root_.FormalGroup.𝔾ₘ (R := R)).rescale (-β)) N (n : ℤ) =
      (1 - algebraMap R (CPNCohomology R N) β * projectiveOrientationClass R N) ^ n := by
  have h := congrArg (fun u : (CPNCohomology R N)ˣ ↦ (u : CPNCohomology R N)) (map_pow
    (rescaledMultUnitHom β)
    (Multiplicative.ofAdd
      (projectiveOrientationPoint ((_root_.FormalGroup.𝔾ₘ (R := R)).rescale (-β)) N))
    n)
  rw [← ofAdd_nsmul, coe_rescaledMultUnitHom_apply, Units.val_pow_eq_pow_val,
    coe_rescaledMultUnitHom_apply, val_projectiveOrientationPoint] at h
  rwa [lineBundleOrientationClass_def, natCast_zsmul]

/-- For $F_\beta = \mathbb{G}_m^{-\beta}$,
$1 - \beta \cdot [-1]_{F_\beta}(\xi_N) = \sum_{r=0}^N \beta^r \xi_N^r$ in $H_R^*(\mathbb{CP}^N)$. -/
theorem one_sub_mul_lineBundleOrientationClass_neg_one (β : R) (N : ℕ) :
    1 - algebraMap R (CPNCohomology R N) β *
        lineBundleOrientationClass ((_root_.FormalGroup.𝔾ₘ (R := R)).rescale (-β)) N (-1) =
      ∑ r ∈ Finset.range (N + 1),
        (algebraMap R (CPNCohomology R N) β * projectiveOrientationClass R N) ^ r := by
  let pt := projectiveOrientationPoint ((_root_.FormalGroup.𝔾ₘ (R := R)).rescale (-β)) N
  let u := rescaledMultUnitHom β (Multiplicative.ofAdd pt)
  have hmul : (u : CPNCohomology R N) * (1 - algebraMap R (CPNCohomology R N) β *
      lineBundleOrientationClass ((_root_.FormalGroup.𝔾ₘ (R := R)).rescale (-β)) N (-1)) = 1 := by
    have hinv : ((rescaledMultUnitHom β (Multiplicative.ofAdd (-pt)) : (CPNCohomology R N)ˣ) :
        CPNCohomology R N) = (u⁻¹ : (CPNCohomology R N)ˣ) := by rw [ofAdd_neg, map_inv]
    rw [lineBundleOrientationClass_def, neg_one_zsmul, ← coe_rescaledMultUnitHom_apply β (-pt),
      hinv, u.mul_inv]
  have hgeom : (u : CPNCohomology R N) * (∑ r ∈ Finset.range (N + 1),
      (algebraMap R (CPNCohomology R N) β * projectiveOrientationClass R N) ^ r) = 1 := by
    rw [coe_rescaledMultUnitHom_apply β pt, val_projectiveOrientationPoint, mul_comm,
      geom_sum_mul_neg, mul_pow, projectiveOrientationClass_pow_succ, mul_zero, sub_zero]
  exact u.mul_right_inj.mp (hmul.trans hgeom.symm)

/-- Universal linearity on $\mathbb{CP}^1$: $[k]_F(\xi_1) = k \cdot \xi_1$ for every formal group
law `F` and every $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem lineBundleOrientationClass_one (F : _root_.FormalGroup R) (k : ℤ) :
    lineBundleOrientationClass F 1 k = k • projectiveOrientationClass R 1 := by
  rw [lineBundleOrientationClass_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, F.constantCoeff_zsmulSeries, zero_smul,
    zero_add, F.coeff_one_zsmulSeries, pow_one, zsmul_eq_mul]
  exact (Algebra.smul_def (k : R) (projectiveOrientationClass R 1)).trans (by rw [map_intCast])

/-- Bott-normalized $K$-theory doubling on $\mathbb{CP}^2$ over $\mathbb{Z}$ ($\beta = 1$,
$F_1 = \mathbb{G}_m^{-1}$): $[2]_{F_1}(\xi_2) = 2 \xi_2 - \xi_2^2$. -/
theorem lineBundleOrientationClass_two_two_int :
    lineBundleOrientationClass ((_root_.FormalGroup.𝔾ₘ (R := ℤ)).rescale (-1)) 2 2 =
      2 * projectiveOrientationClass ℤ 2 - projectiveOrientationClass ℤ 2 ^ 2 := by
  have h := one_sub_mul_lineBundleOrientationClass_natCast (R := ℤ) (1 : ℤ) 2 2
  simp only [map_one, one_mul, Nat.cast_ofNat] at h; linear_combination -h

/-- Separation witness on $\mathbb{CP}^2$ over $\mathbb{Z}$: $[2]_{F_1}(\xi_2) \neq 2 \cdot \xi_2$.
-/
theorem lineBundleOrientationClass_two_two_int_ne :
    lineBundleOrientationClass ((_root_.FormalGroup.𝔾ₘ (R := ℤ)).rescale (-1)) 2 2 ≠
      (2 : ℤ) • projectiveOrientationClass ℤ 2 := by
  rw [lineBundleOrientationClass_two_two_int, two_zsmul, ← two_mul]; intro h
  exact projectiveOrientationClass_pow_ne_zero (R := ℤ) (k := 2) (N := 2) le_rfl
    (by linear_combination -h)
end RescaledMultiplicativeAndLowDegree

end AlgebraicTopology

end PaperLib
