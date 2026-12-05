module

public import PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SmallScaleLimit
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Formal Similarity Matrices, Generalized Rational Functions, and Formal Metric Magnitude

This module develops Leinster's ring of generalized polynomials
$\mathbb{Z}[q^{\mathbb{R}_{\ge 0}}]$ (`Metric.GenPoly`), its field of generalized rational functions
$\mathbb{Q}(q^{\mathbb{R}})$ (`Metric.GenRat`), real scale evaluation at $q > 0$, isolated zeros of
generalized exponential polynomials $t \mapsto f(\mathrm{e}^{-t})$, the formal similarity matrix
$Z_X^{\mathrm{form}}(x, y) = q^{d(x, y)}$, formal weightings, formal magnitude
$\mathrm{Mag}(X) \in \mathbb{Q}(q^{\mathbb{R}})$, and the bridge between formal magnitude and
small-scale metric magnitude limits (`MagnitudeHomology.HasSmallScaleMagnitudeLimit`).

## Main declarations

* `Metric.GenPoly`, `Metric.GenRat`, `Metric.genPolyMonomial`, `Metric.genRatMonomial`:
  generalized polynomial ring `AddMonoidAlgebra ℤ NNReal` (an integral domain of characteristic
  `0`), generalized rational function field `FractionRing GenPoly`, and formal monomials $q^r$
  ($r \ge 0$).
* `Metric.evalGenPoly`, `Metric.genPolyConstTerm`: evaluation ring homomorphism
  $\mathbb{Z}[q^{\mathbb{R}_{\ge 0}}] \to \mathbb{R}$ at $q > 0$ sending $q^r \mapsto q^r$, and
  constant-term ring homomorphism $\mathbb{Z}[q^{\mathbb{R}_{\ge 0}}] \to \mathbb{Z}$ sending
  $f \mapsto f_0$.
* `Metric.analyticOnNhd_evalGenPoly_exp`, `Metric.tendsto_evalGenPoly_exp_atTop`,
  `Metric.exists_forall_ge_evalGenPoly_exp_ne_zero`, `Metric.finite_zeros_evalGenPoly_exp`,
  `Metric.finite_zeros_evalGenPoly_exp_nonneg`,
  `Metric.eventually_evalGenPoly_exp_ne_zero_nhdsGT_zero`: real analyticity, large-scale limit, and
  finiteness of real zeros of $t \mapsto f(\mathrm{e}^{-t})$.
* `Metric.GenRat.IsDefinedAt`, `Metric.evalGenRat`, `Metric.evalGenRat_div`: domain of definition
  and representation-independent evaluation of generalized rational functions at $q > 0$, with ring
  and division homomorphism laws on defined elements.
* `Metric.formalSimilarityMatrix`, `Metric.genPolyConstTerm_det_formalSimilarityMatrix`,
  `Metric.det_formalSimilarityMatrix_ne_zero`, `Metric.isUnit_formalSimilarityMatrix_genRat`,
  `Metric.IsFormalWeighting`, `Metric.formalMag`, `Metric.existsUnique_isFormalWeighting`,
  `Metric.formalMag_eq_sum_of_isFormalWeighting`, `Metric.formalMag_eq_sum_adjugate_div_det`:
  formal similarity matrix $Z_X^{\mathrm{form}}$, unit constant term of its determinant on finite
  metric spaces, unique formal weightings, and formal magnitude $\mathrm{Mag}(X)$.
* `Metric.isUnit_similarityMatrix_iff_evalGenPoly_det_ne_zero`,
  `Metric.evalGenRat_formalMag_eq_metricMagnitude`,
  `Metric.finite_not_isUnit_similarityMatrix_exp_nonneg`,
  `Metric.eventually_isUnit_similarityMatrix_exp_atTop`,
  `Metric.eventually_isUnit_similarityMatrix_exp_nhdsGT_zero`,
  `Metric.hasSmallScaleMagnitudeLimit_iff_tendsto_evalGenRat_formalMag`,
  `Metric.hasSmallScaleMagnitudeLimit_of_tendsto_nhdsNE_one`: recovery of real metric magnitude
  $\mathrm{Mag}(X; \mathrm{e}^{-t})$ from $\mathrm{Mag}(X)$, finiteness of singular scales, and
  characterization of small-scale magnitude limits via $q \to 1^-$ and $q \to 1$.
* `Metric.formalMag_congr_isometryEquiv`, `Metric.formalMag_of_isEmpty`, `Metric.formalMag_unique`,
  `Metric.formalMag_singleton`, `Metric.formalMag_twoPointInt`,
  `Metric.formalMag_twoPointInt_ne_one`: isometry invariance, empty and singleton evaluations, and
  explicit two-point formal magnitude $\mathrm{Mag}(\{0, 1\}) = \frac{2}{1 + q}$.
-/

@[expose] public section

open Filter Matrix Set PaperLib
open scoped Topology

namespace Metric

/-! ### 1. Generalized polynomials, generalized rational functions, and formal monomials -/

/-- The ring $\mathbb{Z}[q^{\mathbb{R}_{\ge 0}}]$ of generalized polynomials with integer
coefficients and nonnegative real exponents, realized as `AddMonoidAlgebra ℤ NNReal`. -/
abbrev GenPoly : Type := AddMonoidAlgebra ℤ NNReal

/-- `GenPoly` has characteristic zero since `n ↦ (n : GenPoly).coeff 0 = (n : ℤ)` is injective. -/
instance instCharZeroGenPoly : CharZero GenPoly :=
  charZero_of_inj_zero fun n hn ↦ by
    have h0 : ((n : GenPoly).coeff 0 : ℤ) = 0 := by rw [hn]; rfl
    rw [AddMonoidAlgebra.coeff_natCast, Finsupp.single_eq_same] at h0
    exact Int.ofNat.inj h0

/-- The field $\mathbb{Q}(q^{\mathbb{R}})$ of generalized rational functions, realized as the
fraction field `FractionRing GenPoly` of the integral domain `GenPoly`. -/
abbrev GenRat : Type := FractionRing GenPoly

/-- `GenRat` has characteristic zero since `algebraMap GenPoly GenRat` is injective on `GenPoly`. -/
instance instCharZeroGenRat : CharZero GenRat :=
  charZero_of_inj_zero fun n hn ↦ by
    have hmap : algebraMap GenPoly GenRat (n : GenPoly) = 0 := by simpa only [map_natCast] using hn
    exact Nat.cast_eq_zero.mp ((IsFractionRing.to_map_eq_zero_iff (K := GenRat)).mp hmap)

/-- The formal monomial $q^r \in \mathbb{Z}[q^{\mathbb{R}_{\ge 0}}]$ for $r \in \mathbb{R}_{\ge 0}$,
defined as `AddMonoidAlgebra.single r 1`. -/
noncomputable def genPolyMonomial (r : NNReal) : GenPoly := AddMonoidAlgebra.single r 1

lemma genPolyMonomial_def (r : NNReal) : genPolyMonomial r = AddMonoidAlgebra.single r 1 := rfl

@[simp, grind =] lemma coeff_genPolyMonomial (r : NNReal) :
    (genPolyMonomial r).coeff = Finsupp.single r 1 := rfl

@[simp, grind =] theorem genPolyMonomial_zero : genPolyMonomial 0 = 1 := rfl

@[simp, grind =] theorem genPolyMonomial_add (r s : NNReal) :
    genPolyMonomial (r + s) = genPolyMonomial r * genPolyMonomial s := by
  rw [genPolyMonomial_def, genPolyMonomial_def, genPolyMonomial_def,
    AddMonoidAlgebra.single_mul_single, mul_one]

@[simp] theorem genPolyMonomial_ne_zero (r : NNReal) : genPolyMonomial r ≠ 0 := by
  rw [genPolyMonomial_def, AddMonoidAlgebra.single_ne_zero]; exact one_ne_zero

/-- The map `r ↦ genPolyMonomial r` is injective. -/
theorem genPolyMonomial_injective : Function.Injective genPolyMonomial :=
  AddMonoidAlgebra.single_left_injective (r := (1 : ℤ)) one_ne_zero

@[simp] theorem genPolyMonomial_inj {r s : NNReal} :
    genPolyMonomial r = genPolyMonomial s ↔ r = s := genPolyMonomial_injective.eq_iff

/-- Natural powers of formal monomials satisfy $(q^r)^n = q^{n r}$ in `GenPoly`. -/
theorem genPolyMonomial_pow (r : NNReal) (n : ℕ) :
    genPolyMonomial r ^ n = genPolyMonomial (n • r) := by
  rw [genPolyMonomial_def, genPolyMonomial_def, AddMonoidAlgebra.single_pow, one_pow]

/-- The formal monomial $q^r \in \mathbb{Q}(q^{\mathbb{R}})$ for $r \in \mathbb{R}_{\ge 0}$,
defined as the image of `genPolyMonomial r` in `GenRat`. -/
noncomputable def genRatMonomial (r : NNReal) : GenRat :=
  algebraMap GenPoly GenRat (genPolyMonomial r)

lemma genRatMonomial_def (r : NNReal) :
    genRatMonomial r = algebraMap GenPoly GenRat (genPolyMonomial r) := rfl

@[simp, grind =] theorem genRatMonomial_zero : genRatMonomial 0 = 1 := by
  rw [genRatMonomial_def, genPolyMonomial_zero, map_one]

@[simp, grind =] theorem genRatMonomial_add (r s : NNReal) :
    genRatMonomial (r + s) = genRatMonomial r * genRatMonomial s := by
  rw [genRatMonomial_def, genPolyMonomial_add, map_mul, genRatMonomial_def, genRatMonomial_def]

@[simp] theorem genRatMonomial_ne_zero (r : NNReal) : genRatMonomial r ≠ 0 := by
  rw [genRatMonomial_def, ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact genPolyMonomial_ne_zero r

/-- The map `r ↦ genRatMonomial r` into `GenRat` is injective. -/
theorem genRatMonomial_injective : Function.Injective genRatMonomial :=
  (IsFractionRing.injective GenPoly GenRat).comp genPolyMonomial_injective

@[simp] theorem genRatMonomial_inj {r s : NNReal} :
    genRatMonomial r = genRatMonomial s ↔ r = s := genRatMonomial_injective.eq_iff

/-- Quotient law $q^{r - s} = q^r / q^s$ in `GenRat` for $s \le r$. -/
theorem genRatMonomial_sub {r s : NNReal} (h : s ≤ r) :
    genRatMonomial (r - s) = genRatMonomial r / genRatMonomial s := by
  rw [eq_div_iff (genRatMonomial_ne_zero s), ← genRatMonomial_add, tsub_add_cancel_of_le h]

/-! ### 2. Real scale evaluation and constant-term homomorphism on `GenPoly` -/

/-- Evaluation ring homomorphism $\mathrm{ev}_q : \mathbb{Z}[q^{\mathbb{R}_{\ge 0}}] \to \mathbb{R}$
at a positive real scale $q > 0$, sending $\sum_r c_r q^r \mapsto \sum_r c_r q^r$. -/
noncomputable def evalGenPoly (q : ℝ) (hq : 0 < q) : GenPoly →+* ℝ :=
  (AddMonoidAlgebra.lift ℤ ℝ NNReal
    { toFun := fun x ↦ q ^ ((Multiplicative.toAdd x : NNReal) : ℝ)
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, NNReal.coe_add, Real.rpow_add hq] }).toRingHom

lemma evalGenPoly_def (q : ℝ) (hq : 0 < q) :
    evalGenPoly q hq =
      (AddMonoidAlgebra.lift ℤ ℝ NNReal
        { toFun := fun x ↦ q ^ ((Multiplicative.toAdd x : NNReal) : ℝ)
          map_one' := by simp
          map_mul' := fun x y ↦ by rw [toAdd_mul, NNReal.coe_add, Real.rpow_add hq] }).toRingHom :=
  rfl

@[simp, grind =] theorem evalGenPoly_single (q : ℝ) (hq : 0 < q) (r : NNReal) (c : ℤ) :
    evalGenPoly q hq (AddMonoidAlgebra.single r c) = (c : ℝ) * q ^ (r : ℝ) := by
  change AddMonoidAlgebra.lift ℤ ℝ NNReal _ (AddMonoidAlgebra.single r c) = _
  rw [AddMonoidAlgebra.lift_single]; simp [zsmul_eq_mul]

@[simp, grind =] theorem evalGenPoly_monomial (q : ℝ) (hq : 0 < q) (r : NNReal) :
    evalGenPoly q hq (genPolyMonomial r) = q ^ (r : ℝ) := by
  rw [genPolyMonomial_def, evalGenPoly_single, Int.cast_one, one_mul]

/-- Explicit finite-support sum formula for `evalGenPoly q hq f`. -/
theorem evalGenPoly_apply (q : ℝ) (hq : 0 < q) (f : GenPoly) :
    evalGenPoly q hq f = ∑ r ∈ f.coeff.support, (f.coeff r : ℝ) * q ^ (r : ℝ) := by
  change AddMonoidAlgebra.lift ℤ ℝ NNReal _ f = _
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [zsmul_eq_mul]

/-- Evaluation of an integer cast in `GenPoly` at $q > 0$ equals its real cast. -/
theorem evalGenPoly_intCast (q : ℝ) (hq : 0 < q) (n : ℤ) :
    evalGenPoly q hq (n : GenPoly) = (n : ℝ) := map_intCast (evalGenPoly q hq) n

/-- Evaluation of a natural-number cast in `GenPoly` at $q > 0$ equals its real cast. -/
theorem evalGenPoly_natCast (q : ℝ) (hq : 0 < q) (n : ℕ) :
    evalGenPoly q hq (n : GenPoly) = (n : ℝ) := map_natCast (evalGenPoly q hq) n

/-- Exponential-scale evaluation formula: $f(\mathrm{e}^{-t}) = \sum_{r \in \mathrm{supp}(f)}
c_r \mathrm{e}^{-t r}$. -/
theorem evalGenPoly_exp_apply (t : ℝ) (f : GenPoly) :
    evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f =
      ∑ r ∈ f.coeff.support, (f.coeff r : ℝ) * Real.exp (-(t * (r : ℝ))) := by
  rw [evalGenPoly_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.exp_mul, neg_mul]

/-- The constant-term ring homomorphism $\mathbb{Z}[q^{\mathbb{R}_{\ge 0}}] \to \mathbb{Z}$ sending
$f \mapsto f_0$, multiplicative because $r + s = 0 \iff r = 0 \wedge s = 0$ in $\mathbb{R}_{\ge 0}$.
-/
def genPolyConstTerm : GenPoly →+* ℤ where
  toFun f := f.coeff 0
  map_one' := AddMonoidAlgebra.coeff_one_zero
  map_mul' f g := by
    rw [AddMonoidAlgebra.coeff_mul_antidiag f g 0 {(0, 0)}, Finset.sum_singleton]
    intro p; rw [Finset.mem_singleton, Prod.ext_iff, add_eq_zero]
  map_zero' := rfl
  map_add' _ _ := rfl

lemma genPolyConstTerm_apply (f : GenPoly) : genPolyConstTerm f = f.coeff 0 := rfl

@[simp, grind =] theorem genPolyConstTerm_single_zero (c : ℤ) :
    genPolyConstTerm (AddMonoidAlgebra.single 0 c) = c := by simp [genPolyConstTerm_apply]

@[simp, grind =] theorem genPolyConstTerm_single_of_ne_zero {r : NNReal} (hr : r ≠ 0) (c : ℤ) :
    genPolyConstTerm (AddMonoidAlgebra.single r c) = 0 := by
  rw [genPolyConstTerm_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hr.symm]

@[simp, grind =] theorem genPolyConstTerm_monomial_of_ne_zero {r : NNReal} (hr : r ≠ 0) :
    genPolyConstTerm (genPolyMonomial r) = 0 := genPolyConstTerm_single_of_ne_zero hr 1

/-- Evaluation of `genPolyConstTerm` on an arbitrary `AddMonoidAlgebra.single r c`. -/
theorem genPolyConstTerm_single (r : NNReal) (c : ℤ) [Decidable (r = 0)] :
    genPolyConstTerm (AddMonoidAlgebra.single r c) = if r = 0 then c else 0 := by
  split_ifs with hr
  · subst hr; exact genPolyConstTerm_single_zero c
  · exact genPolyConstTerm_single_of_ne_zero hr c

/-- Constant term of a formal monomial $q^r$: $1$ if $r = 0$ and $0$ otherwise. -/
theorem genPolyConstTerm_monomial (r : NNReal) [Decidable (r = 0)] :
    genPolyConstTerm (genPolyMonomial r) = if r = 0 then 1 else 0 := genPolyConstTerm_single r 1

/-! ### 3. Real analyticity, large-scale limit, and finiteness of real zeros -/

/-- For every generalized polynomial $f$, the function $t \mapsto f(\mathrm{e}^{-t})$ is real
analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_evalGenPoly_exp (f : GenPoly) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f) univ := by
  have heq : (fun t : ℝ ↦ evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f) =
      ∑ r ∈ f.coeff.support, fun t : ℝ ↦ (f.coeff r : ℝ) * Real.exp (-(t * (r : ℝ))) := by
    funext t; rw [evalGenPoly_exp_apply, Finset.sum_apply]
  rw [heq]
  exact Finset.analyticOnNhd_sum f.coeff.support fun _ _ ↦
    analyticOnNhd_const.mul (((analyticOnNhd_id.mul analyticOnNhd_const).neg).rexp)

private lemma tendsto_sum_exp_neg_mul {S : Finset NNReal} {c e : NNReal → ℝ} {r₀ : NNReal}
    (hr₀ : r₀ ∈ S) (he₀ : e r₀ = 0) (he_pos : ∀ r ∈ S, r ≠ r₀ → 0 < e r) :
    Tendsto (fun t : ℝ ↦ ∑ r ∈ S, c r * Real.exp (-(t * e r))) atTop (𝓝 (c r₀)) := by
  classical
  have hval : c r₀ = ∑ r ∈ S, if r = r₀ then c r₀ else 0 := by simp [hr₀]
  rw [hval]
  refine tendsto_finsetSum S fun r hr ↦ ?_
  by_cases hrr₀ : r = r₀
  · subst hrr₀; simp only [↓reduceIte, he₀, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact tendsto_const_nhds
  · simp only [hrr₀, ↓reduceIte]
    have hlin : Tendsto (fun t : ℝ ↦ -(t * e r)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const (he_pos r hr hrr₀) tendsto_id)
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)

/-- As $t \to +\infty$ (so $q = \mathrm{e}^{-t} \to 0^+$), $f(\mathrm{e}^{-t})$ converges to the
constant term $f_0 \in \mathbb{Z} \subset \mathbb{R}$. -/
theorem tendsto_evalGenPoly_exp_atTop (f : GenPoly) :
    Tendsto (fun t : ℝ ↦ evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f)
      atTop (𝓝 (f.coeff 0 : ℝ)) := by
  classical
  let S : Finset NNReal := insert 0 f.coeff.support
  refine (tendsto_sum_exp_neg_mul (S := S) (c := fun r ↦ (f.coeff r : ℝ))
    (e := fun r ↦ (r : ℝ)) (Finset.mem_insert_self 0 _) NNReal.coe_zero
    (fun r _ hr ↦ NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr))).congr fun t ↦ ?_
  rw [evalGenPoly_exp_apply]
  refine (Finset.sum_subset (Finset.subset_insert 0 f.coeff.support) fun r _ hr ↦ ?_).symm
  rw [Finsupp.notMem_support_iff.mp hr, Int.cast_zero, zero_mul]

/-- If $f \in \mathbb{Z}[q^{\mathbb{R}_{\ge 0}}]$ has nonzero constant term $f_0 \neq 0$, then
there exists $T \in \mathbb{R}$ such that $f(\mathrm{e}^{-t}) \neq 0$ for all $t \ge T$. -/
theorem exists_forall_ge_evalGenPoly_exp_ne_zero {f : GenPoly} (hf : f.coeff 0 ≠ 0) :
    ∃ T : ℝ, ∀ t ≥ T, evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f ≠ 0 :=
  eventually_atTop.mp <| (tendsto_evalGenPoly_exp_atTop f).eventually_ne (Int.cast_ne_zero.mpr hf)

private lemma exists_forall_ge_evalGenPoly_exp_ne_zero_of_ne_zero {f : GenPoly} (hf : f ≠ 0) :
    ∃ T : ℝ, ∀ t ≥ T, evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f ≠ 0 := by
  have hsupp : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hf)
  let r₀ : NNReal := f.coeff.support.min' hsupp
  have hr₀_mem : r₀ ∈ f.coeff.support := Finset.min'_mem _ hsupp
  have hc₀ : (f.coeff r₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hr₀_mem)
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (t * (r₀ : ℝ)) *
      evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f) atTop (𝓝 (f.coeff r₀ : ℝ)) := by
    refine (tendsto_sum_exp_neg_mul (c := fun r ↦ (f.coeff r : ℝ))
      (e := fun r ↦ (r : ℝ) - (r₀ : ℝ)) hr₀_mem (sub_self (r₀ : ℝ)) fun r hr hne ↦
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (lt_of_le_of_ne (Finset.min'_le _ r hr) hne.symm))).congr
      fun t ↦ ?_
    rw [evalGenPoly_exp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually_ne hc₀)
  exact ⟨T, fun t ht hzero ↦ hT t ht (by rw [hzero, mul_zero])⟩

private lemma exists_forall_le_evalGenPoly_exp_ne_zero_of_ne_zero {f : GenPoly} (hf : f ≠ 0) :
    ∃ T : ℝ, ∀ t ≤ -T, evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f ≠ 0 := by
  have hsupp : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hf)
  let r₁ : NNReal := f.coeff.support.max' hsupp
  have hr₁_mem : r₁ ∈ f.coeff.support := Finset.max'_mem _ hsupp
  have hc₁ : (f.coeff r₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hr₁_mem)
  have hlim : Tendsto (fun u : ℝ ↦ Real.exp (-(u * (r₁ : ℝ))) *
      evalGenPoly (Real.exp (-(-u))) (Real.exp_pos (-(-u))) f) atTop (𝓝 (f.coeff r₁ : ℝ)) := by
    refine (tendsto_sum_exp_neg_mul (c := fun r ↦ (f.coeff r : ℝ))
      (e := fun r ↦ (r₁ : ℝ) - (r : ℝ)) hr₁_mem (sub_self (r₁ : ℝ)) fun r hr hne ↦
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (lt_of_le_of_ne (Finset.le_max' _ r hr) hne))).congr
      fun u ↦ ?_
    rw [evalGenPoly_exp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually_ne hc₁)
  refine ⟨T, fun t ht hzero ↦ hT (-t) (by linarith) ?_⟩
  simp only [neg_neg] at hzero ⊢; rw [hzero, mul_zero]

/-- Every nonzero generalized polynomial $f \in \mathbb{Z}[q^{\mathbb{R}_{\ge 0}}]$ has at most
finitely many real zeros $t \in \mathbb{R}$ of $t \mapsto f(\mathrm{e}^{-t})$. -/
theorem finite_zeros_evalGenPoly_exp {f : GenPoly} (hf : f ≠ 0) :
    {t : ℝ | evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f = 0}.Finite := by
  let g : ℝ → ℝ := fun t ↦ evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f
  have hg_anal : AnalyticOnNhd ℝ g univ := analyticOnNhd_evalGenPoly_exp f
  obtain ⟨T₁, hT₁⟩ := exists_forall_ge_evalGenPoly_exp_ne_zero_of_ne_zero hf
  obtain ⟨T₂, hT₂⟩ := exists_forall_le_evalGenPoly_exp_ne_zero_of_ne_zero hf
  let B : ℝ := max (max T₁ T₂) 0 + 1
  have hB₁ : T₁ ≤ B := by dsimp [B]; linarith [le_max_left T₁ T₂, le_max_left (max T₁ T₂) 0]
  have hB₂ : T₂ ≤ B := by dsimp [B]; linarith [le_max_right T₁ T₂, le_max_left (max T₁ T₂) 0]
  have hsub : {t : ℝ | g t = 0} ⊆ Icc (-B) B := fun t ht ↦
    ⟨by by_contra hlt; exact hT₂ t (by linarith) ht,
     by by_contra hgt; exact hT₁ t (by linarith) ht⟩
  have hnhds : ∀ x ∈ Icc (-B) B, {y : ℝ | y ≠ x → g y ≠ 0} ∈ 𝓝 x := fun x _ ↦ by
    rcases (hg_anal x (mem_univ x)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exact absurd (hg_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ x) hzero (mem_univ B)) (hT₁ B hB₁)
    · exact eventually_nhdsWithin_iff.mp hne
  obtain ⟨s, _, hcov⟩ := isCompact_Icc.elim_nhds_subcover _ hnhds
  refine s.finite_toSet.subset fun y hy ↦ ?_
  obtain ⟨x, hx_mem, hyx⟩ := mem_iUnion₂.mp (hcov (hsub hy))
  have hy_eq : y = x := by by_contra hne; exact hyx hne hy
  rwa [hy_eq]

/-- Every generalized polynomial $f$ with nonzero constant term $f_0 \neq 0$ has at most finitely
many nonnegative zeros $t \ge 0$ of $t \mapsto f(\mathrm{e}^{-t})$. -/
theorem finite_zeros_evalGenPoly_exp_nonneg {f : GenPoly} (hf : f.coeff 0 ≠ 0) :
    {t : ℝ | 0 ≤ t ∧ evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f = 0}.Finite :=
  (finite_zeros_evalGenPoly_exp fun h0 ↦ hf (by simp [h0])).subset fun _ ht ↦ ht.2

/-- Every nonzero generalized polynomial $f$ vanishes at most finitely many positive scales
$q > 0$. -/
theorem finite_zeros_evalGenPoly_pos {f : GenPoly} (hf : f ≠ 0) :
    {q : ℝ | ∃ hq : 0 < q, evalGenPoly q hq f = 0}.Finite := by
  refine ((finite_zeros_evalGenPoly_exp hf).image (fun t : ℝ ↦ Real.exp (-t))).subset ?_
  rintro q ⟨hq, hval⟩
  refine ⟨-Real.log q, ?_, by simp [Real.exp_log hq]⟩
  change evalGenPoly (Real.exp (- -Real.log q)) _ f = 0
  simpa [Real.exp_log hq] using hval

/-- Around any real point $t_0 \in \mathbb{R}$, a nonzero generalized polynomial satisfies
$f(\mathrm{e}^{-t}) \neq 0$ on a punctured neighborhood of $t_0$. -/
theorem eventually_evalGenPoly_exp_ne_zero_nhdsNE {f : GenPoly} (hf : f ≠ 0) (t₀ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] t₀, evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f ≠ 0 := by
  let Z : Set ℝ := {t : ℝ | evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f = 0}
  have hmem : (Z \ {t₀})ᶜ ∈ 𝓝 t₀ :=
    ((finite_zeros_evalGenPoly_exp hf).sdiff).isClosed.compl_mem_nhds (by simp)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hmem] with t ht hne hzero
  exact ht ⟨hzero, hne⟩

/-- If $f \in \mathbb{Z}[q^{\mathbb{R}_{\ge 0}}]$ has nonzero constant term $f_0 \neq 0$, then
$f(\mathrm{e}^{-t}) \neq 0$ eventually as $t \to 0^+$. -/
theorem eventually_evalGenPoly_exp_ne_zero_nhdsGT_zero {f : GenPoly} (hf : f.coeff 0 ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), evalGenPoly (Real.exp (-t)) (Real.exp_pos (-t)) f ≠ 0 :=
  (eventually_evalGenPoly_exp_ne_zero_nhdsNE (fun h0 ↦ hf (by simp [h0])) 0).filter_mono
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)

/-! ### 4. Evaluation of generalized rational functions at $q > 0$ -/

/-- A generalized rational function $r \in \mathbb{Q}(q^{\mathbb{R}})$ *is defined at* a positive
scale $q > 0$ if it admits a fraction representation $r = a / b$ with $a, b \in \mathrm{GenPoly}$
such that $b(q) \neq 0$. -/
def GenRat.IsDefinedAt (r : GenRat) (q : ℝ) (hq : 0 < q) : Prop :=
  ∃ a b : GenPoly,
    r = algebraMap GenPoly GenRat a / algebraMap GenPoly GenRat b ∧ evalGenPoly q hq b ≠ 0

lemma GenRat.isDefinedAt_def (r : GenRat) (q : ℝ) (hq : 0 < q) :
    r.IsDefinedAt q hq =
      ∃ a b : GenPoly,
        r = algebraMap GenPoly GenRat a / algebraMap GenPoly GenRat b ∧ evalGenPoly q hq b ≠ 0 :=
  rfl

@[grind =] lemma GenRat.isDefinedAt_iff {r : GenRat} {q : ℝ} {hq : 0 < q} :
    r.IsDefinedAt q hq ↔
      ∃ a b : GenPoly,
        r = algebraMap GenPoly GenRat a / algebraMap GenPoly GenRat b ∧ evalGenPoly q hq b ≠ 0 :=
  Iff.rfl

/-- Any fraction $a / b$ in `GenRat` with $b(q) \neq 0$ is defined at $q$. -/
theorem GenRat.isDefinedAt_div_of_ne_zero {q : ℝ} (hq : 0 < q) (a : GenPoly) {b : GenPoly}
    (hb : evalGenPoly q hq b ≠ 0) :
    (algebraMap GenPoly GenRat a / algebraMap GenPoly GenRat b).IsDefinedAt q hq :=
  ⟨a, b, rfl, hb⟩

private lemma algebraMap_ne_zero_of_evalGenPoly_ne_zero {q : ℝ} {hq : 0 < q} {b : GenPoly}
    (hb : evalGenPoly q hq b ≠ 0) : algebraMap GenPoly GenRat b ≠ 0 :=
  mt (IsFractionRing.to_map_eq_zero_iff (K := GenRat)).mp fun h0 ↦ hb (by simp [h0])

private lemma evalGenPoly_div_congr {q : ℝ} (hq : 0 < q) {a₁ b₁ a₂ b₂ : GenPoly}
    (hb₁ : evalGenPoly q hq b₁ ≠ 0) (hb₂ : evalGenPoly q hq b₂ ≠ 0)
    (heq : algebraMap GenPoly GenRat a₁ / algebraMap GenPoly GenRat b₁ =
      algebraMap GenPoly GenRat a₂ / algebraMap GenPoly GenRat b₂) :
    evalGenPoly q hq a₁ / evalGenPoly q hq b₁ = evalGenPoly q hq a₂ / evalGenPoly q hq b₂ := by
  rw [div_eq_div_iff (algebraMap_ne_zero_of_evalGenPoly_ne_zero hb₁)
    (algebraMap_ne_zero_of_evalGenPoly_ne_zero hb₂), ← map_mul, ← map_mul] at heq
  have heval := congrArg (evalGenPoly q hq) (IsFractionRing.injective GenPoly GenRat heq)
  rw [map_mul, map_mul] at heval
  exact (div_eq_div_iff hb₁ hb₂).mpr heval

/-- Evaluation of a generalized rational function $r \in \mathbb{Q}(q^{\mathbb{R}})$ at $q > 0$,
returning $a(q) / b(q)$ whenever $r = a / b$ with $b(q) \neq 0$ and $0$ when $r$ has a pole at $q$.
-/
noncomputable def evalGenRat (q : ℝ) (hq : 0 < q) (r : GenRat) : ℝ := by
  classical
  exact if h : r.IsDefinedAt q hq then
    evalGenPoly q hq h.choose / evalGenPoly q hq h.choose_spec.choose
  else 0

lemma evalGenRat_def (q : ℝ) (hq : 0 < q) (r : GenRat) :
    evalGenRat q hq r =
      @dite ℝ (r.IsDefinedAt q hq) (Classical.propDecidable _)
        (fun h ↦ evalGenPoly q hq h.choose / evalGenPoly q hq h.choose_spec.choose)
        (fun _ ↦ 0) := rfl

/-- When $r \in \mathrm{GenRat}$ is not defined at $q > 0$, `evalGenRat q hq r` returns $0$. -/
theorem evalGenRat_of_not_isDefinedAt {q : ℝ} (hq : 0 < q) {r : GenRat}
    (hr : ¬ r.IsDefinedAt q hq) : evalGenRat q hq r = 0 := by
  simp only [evalGenRat_def, hr, ↓reduceDIte]

/-- Representation-independent evaluation of a fraction $a / b \in \mathrm{GenRat}$ whenever
$b(q) \neq 0$. -/
theorem evalGenRat_div {q : ℝ} (hq : 0 < q) {a b : GenPoly} (hb : evalGenPoly q hq b ≠ 0) :
    evalGenRat q hq (algebraMap GenPoly GenRat a / algebraMap GenPoly GenRat b) =
      evalGenPoly q hq a / evalGenPoly q hq b := by
  have hdef : (algebraMap GenPoly GenRat a / algebraMap GenPoly GenRat b).IsDefinedAt q hq :=
    GenRat.isDefinedAt_div_of_ne_zero hq a hb
  simp only [evalGenRat_def, hdef, ↓reduceDIte]
  obtain ⟨hr_eq, hb'⟩ := hdef.choose_spec.choose_spec
  exact evalGenPoly_div_congr hq hb' hb hr_eq.symm

@[simp] theorem GenRat.isDefinedAt_algebraMap (a : GenPoly) (q : ℝ) (hq : 0 < q) :
    (algebraMap GenPoly GenRat a).IsDefinedAt q hq := ⟨a, 1, by simp, by simp⟩

@[simp, grind =] theorem evalGenRat_algebraMap (q : ℝ) (hq : 0 < q) (a : GenPoly) :
    evalGenRat q hq (algebraMap GenPoly GenRat a) = evalGenPoly q hq a := by
  simpa using evalGenRat_div hq (a := a) (show evalGenPoly q hq (1 : GenPoly) ≠ 0 by simp)

@[simp] theorem GenRat.isDefinedAt_genRatMonomial (r : NNReal) (q : ℝ) (hq : 0 < q) :
    (genRatMonomial r).IsDefinedAt q hq := GenRat.isDefinedAt_algebraMap (genPolyMonomial r) q hq

@[simp, grind =] theorem evalGenRat_genRatMonomial (q : ℝ) (hq : 0 < q) (r : NNReal) :
    evalGenRat q hq (genRatMonomial r) = q ^ (r : ℝ) := by
  rw [genRatMonomial_def, evalGenRat_algebraMap, evalGenPoly_monomial]

@[simp] theorem GenRat.isDefinedAt_zero (q : ℝ) (hq : 0 < q) : (0 : GenRat).IsDefinedAt q hq := by
  simpa using GenRat.isDefinedAt_algebraMap 0 q hq

@[simp, grind =] theorem evalGenRat_zero (q : ℝ) (hq : 0 < q) : evalGenRat q hq 0 = 0 := by
  simpa using evalGenRat_algebraMap q hq 0

@[simp] theorem GenRat.isDefinedAt_one (q : ℝ) (hq : 0 < q) : (1 : GenRat).IsDefinedAt q hq := by
  simpa using GenRat.isDefinedAt_algebraMap 1 q hq

@[simp, grind =] theorem evalGenRat_one (q : ℝ) (hq : 0 < q) : evalGenRat q hq 1 = 1 := by
  simpa using evalGenRat_algebraMap q hq 1

@[simp] theorem GenRat.isDefinedAt_natCast (n : ℕ) (q : ℝ) (hq : 0 < q) :
    (n : GenRat).IsDefinedAt q hq := by
  simpa only [map_natCast] using GenRat.isDefinedAt_algebraMap (n : GenPoly) q hq

@[simp, grind =] theorem evalGenRat_natCast (q : ℝ) (hq : 0 < q) (n : ℕ) :
    evalGenRat q hq (n : GenRat) = (n : ℝ) := by
  simpa only [map_natCast] using evalGenRat_algebraMap q hq (n : GenPoly)

@[simp] theorem GenRat.isDefinedAt_intCast (n : ℤ) (q : ℝ) (hq : 0 < q) :
    (n : GenRat).IsDefinedAt q hq := by
  simpa only [map_intCast] using GenRat.isDefinedAt_algebraMap (n : GenPoly) q hq

@[simp, grind =] theorem evalGenRat_intCast (q : ℝ) (hq : 0 < q) (n : ℤ) :
    evalGenRat q hq (n : GenRat) = (n : ℝ) := by
  simpa only [map_intCast] using evalGenRat_algebraMap q hq (n : GenPoly)

@[simp] theorem GenRat.isDefinedAt_ratCast (z : ℚ) (q : ℝ) (hq : 0 < q) :
    (z : GenRat).IsDefinedAt q hq :=
  ⟨(z.num : GenPoly), (z.den : GenPoly), by simp [Rat.cast_def], by simp [z.den_nz]⟩

@[simp, grind =] theorem evalGenRat_ratCast (q : ℝ) (hq : 0 < q) (z : ℚ) :
    evalGenRat q hq (z : GenRat) = (z : ℝ) := by
  have hden : evalGenPoly q hq (z.den : GenPoly) ≠ 0 := by simp [z.den_nz]
  have hcast : (z : GenRat) = algebraMap GenPoly GenRat (z.num : GenPoly) /
      algebraMap GenPoly GenRat (z.den : GenPoly) := by simp [Rat.cast_def]
  rw [hcast, evalGenRat_div hq hden, evalGenPoly_intCast, evalGenPoly_natCast, ← Rat.cast_def]

/-- Closure of `GenRat.IsDefinedAt` under negation. -/
theorem GenRat.IsDefinedAt.neg {r : GenRat} {q : ℝ} {hq : 0 < q} (hr : r.IsDefinedAt q hq) :
    (-r).IsDefinedAt q hq := by
  obtain ⟨a, b, rfl, hb⟩ := hr; exact ⟨-a, b, by rw [map_neg, neg_div], hb⟩

/-- Evaluation of `GenRat` commutes with negation on defined elements. -/
theorem evalGenRat_neg {q : ℝ} (hq : 0 < q) {r : GenRat} (hr : r.IsDefinedAt q hq) :
    evalGenRat q hq (-r) = -evalGenRat q hq r := by
  obtain ⟨a, b, rfl, hb⟩ := hr
  rw [← neg_div, ← map_neg, evalGenRat_div hq hb, evalGenRat_div hq hb, map_neg, neg_div]

/-- Closure of `GenRat.IsDefinedAt` under addition. -/
theorem GenRat.IsDefinedAt.add {r s : GenRat} {q : ℝ} {hq : 0 < q} (hr : r.IsDefinedAt q hq)
    (hs : s.IsDefinedAt q hq) : (r + s).IsDefinedAt q hq := by
  obtain ⟨a₁, b₁, rfl, hb₁⟩ := hr; obtain ⟨a₂, b₂, rfl, hb₂⟩ := hs
  refine ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, ?_, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂⟩
  rw [div_add_div _ _ (algebraMap_ne_zero_of_evalGenPoly_ne_zero hb₁)
    (algebraMap_ne_zero_of_evalGenPoly_ne_zero hb₂), map_add, map_mul, map_mul, map_mul]

/-- Evaluation of `GenRat` preserves addition on defined elements. -/
theorem evalGenRat_add {q : ℝ} (hq : 0 < q) {r s : GenRat} (hr : r.IsDefinedAt q hq)
    (hs : s.IsDefinedAt q hq) :
    evalGenRat q hq (r + s) = evalGenRat q hq r + evalGenRat q hq s := by
  obtain ⟨a₁, b₁, rfl, hb₁⟩ := hr; obtain ⟨a₂, b₂, rfl, hb₂⟩ := hs
  have hb12 : evalGenPoly q hq (b₁ * b₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb₁ hb₂
  rw [div_add_div _ _ (algebraMap_ne_zero_of_evalGenPoly_ne_zero hb₁)
    (algebraMap_ne_zero_of_evalGenPoly_ne_zero hb₂), ← map_mul, ← map_mul, ← map_add, ← map_mul,
    evalGenRat_div hq hb12, evalGenRat_div hq hb₁, evalGenRat_div hq hb₂,
    div_add_div _ _ hb₁ hb₂, map_add, map_mul, map_mul, map_mul]

/-- Closure of `GenRat.IsDefinedAt` under subtraction. -/
theorem GenRat.IsDefinedAt.sub {r s : GenRat} {q : ℝ} {hq : 0 < q} (hr : r.IsDefinedAt q hq)
    (hs : s.IsDefinedAt q hq) : (r - s).IsDefinedAt q hq := by
  rw [sub_eq_add_neg]; exact hr.add hs.neg

/-- Evaluation of `GenRat` preserves subtraction on defined elements. -/
theorem evalGenRat_sub {q : ℝ} (hq : 0 < q) {r s : GenRat} (hr : r.IsDefinedAt q hq)
    (hs : s.IsDefinedAt q hq) :
    evalGenRat q hq (r - s) = evalGenRat q hq r - evalGenRat q hq s := by
  rw [sub_eq_add_neg, evalGenRat_add hq hr hs.neg, evalGenRat_neg hq hs, sub_eq_add_neg]

/-- Closure of `GenRat.IsDefinedAt` under multiplication. -/
theorem GenRat.IsDefinedAt.mul {r s : GenRat} {q : ℝ} {hq : 0 < q} (hr : r.IsDefinedAt q hq)
    (hs : s.IsDefinedAt q hq) : (r * s).IsDefinedAt q hq := by
  obtain ⟨a₁, b₁, rfl, hb₁⟩ := hr; obtain ⟨a₂, b₂, rfl, hb₂⟩ := hs
  exact ⟨a₁ * a₂, b₁ * b₂, by rw [div_mul_div_comm, map_mul, map_mul],
    by rw [map_mul]; exact mul_ne_zero hb₁ hb₂⟩

/-- Evaluation of `GenRat` preserves multiplication on defined elements. -/
theorem evalGenRat_mul {q : ℝ} (hq : 0 < q) {r s : GenRat} (hr : r.IsDefinedAt q hq)
    (hs : s.IsDefinedAt q hq) :
    evalGenRat q hq (r * s) = evalGenRat q hq r * evalGenRat q hq s := by
  obtain ⟨a₁, b₁, rfl, hb₁⟩ := hr; obtain ⟨a₂, b₂, rfl, hb₂⟩ := hs
  have hb12 : evalGenPoly q hq (b₁ * b₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb₁ hb₂
  rw [div_mul_div_comm, ← map_mul, ← map_mul, evalGenRat_div hq hb12, evalGenRat_div hq hb₁,
    evalGenRat_div hq hb₂, div_mul_div_comm, map_mul, map_mul]

/-- Closure of `GenRat.IsDefinedAt` under finite sums. -/
theorem GenRat.IsDefinedAt.sum {ι : Type*} (s : Finset ι) {f : ι → GenRat} {q : ℝ} {hq : 0 < q}
    (hf : ∀ i ∈ s, (f i).IsDefinedAt q hq) : (∑ i ∈ s, f i).IsDefinedAt q hq := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Evaluation of `GenRat` preserves finite sums of defined elements. -/
theorem evalGenRat_sum {ι : Type*} (s : Finset ι) {f : ι → GenRat} {q : ℝ} (hq : 0 < q)
    (hf : ∀ i ∈ s, (f i).IsDefinedAt q hq) :
    evalGenRat q hq (∑ i ∈ s, f i) = ∑ i ∈ s, evalGenRat q hq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hfi := hf i (Finset.mem_insert_self i t)
    have hft : ∀ j ∈ t, (f j).IsDefinedAt q hq := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, evalGenRat_add hq hfi (GenRat.IsDefinedAt.sum t hft), ih hft,
      Finset.sum_insert hi]

/-- Closure of `GenRat.IsDefinedAt` under division when the denominator evaluates to a nonzero real
number. -/
theorem GenRat.IsDefinedAt.div {r s : GenRat} {q : ℝ} {hq : 0 < q} (hr : r.IsDefinedAt q hq)
    (hs : s.IsDefinedAt q hq) (hs0 : evalGenRat q hq s ≠ 0) : (r / s).IsDefinedAt q hq := by
  obtain ⟨a₁, b₁, rfl, hb₁⟩ := hr; obtain ⟨a₂, b₂, rfl, hb₂⟩ := hs
  rw [evalGenRat_div hq hb₂] at hs0
  have ha₂ : evalGenPoly q hq a₂ ≠ 0 := fun h0 ↦ hs0 (by rw [h0, zero_div])
  exact ⟨a₁ * b₂, b₁ * a₂, by rw [div_div_div_eq, map_mul, map_mul],
    by rw [map_mul]; exact mul_ne_zero hb₁ ha₂⟩

/-- Evaluation of `GenRat` preserves division when both arguments are defined and the denominator
has nonzero evaluation. -/
theorem evalGenRat_div_of_isDefinedAt {q : ℝ} (hq : 0 < q) {r s : GenRat}
    (hr : r.IsDefinedAt q hq) (hs : s.IsDefinedAt q hq) (hs0 : evalGenRat q hq s ≠ 0) :
    evalGenRat q hq (r / s) = evalGenRat q hq r / evalGenRat q hq s := by
  obtain ⟨a₁, b₁, rfl, hb₁⟩ := hr; obtain ⟨a₂, b₂, rfl, hb₂⟩ := hs
  rw [evalGenRat_div hq hb₂] at hs0
  have ha₂ : evalGenPoly q hq a₂ ≠ 0 := fun h0 ↦ hs0 (by rw [h0, zero_div])
  have hden : evalGenPoly q hq (b₁ * a₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb₁ ha₂
  rw [div_div_div_eq, ← map_mul, ← map_mul, evalGenRat_div hq hden, evalGenRat_div hq hb₁,
    evalGenRat_div hq hb₂, div_div_div_eq, map_mul, map_mul]

/-- Every generalized rational function $r \in \mathbb{Q}(q^{\mathbb{R}})$ is defined at
$q = \mathrm{e}^{-t}$ for all but finitely many $t \in \mathbb{R}$. -/
theorem finite_not_isDefinedAt_exp (r : GenRat) :
    {t : ℝ | ¬ r.IsDefinedAt (Real.exp (-t)) (Real.exp_pos (-t))}.Finite := by
  obtain ⟨a, b, hb_mem, hdiv⟩ := IsFractionRing.div_surjective GenPoly r
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  refine (finite_zeros_evalGenPoly_exp hb_ne).subset fun t ht ↦ ?_
  by_contra hne
  exact ht ⟨a, b, hdiv.symm, hne⟩

/-! ### 5. Formal similarity matrix, formal weightings, and formal magnitude -/

/-- The formal similarity matrix $Z_X^{\mathrm{form}}(x, y) := q^{d(x, y)} \in
\mathbb{Z}[q^{\mathbb{R}_{\ge 0}}]$ of a pseudo-metric space $X$. -/
noncomputable def formalSimilarityMatrix (X : Type*) [PseudoMetricSpace X] : Matrix X X GenPoly :=
  Matrix.of fun x y ↦ genPolyMonomial (NNReal.mk (dist x y) dist_nonneg)

lemma formalSimilarityMatrix_def (X : Type*) [PseudoMetricSpace X] :
    formalSimilarityMatrix X =
      Matrix.of fun x y ↦ genPolyMonomial (NNReal.mk (dist x y) dist_nonneg) := rfl

@[simp, grind =] lemma formalSimilarityMatrix_apply (X : Type*) [PseudoMetricSpace X] (x y : X) :
    formalSimilarityMatrix X x y = genPolyMonomial (NNReal.mk (dist x y) dist_nonneg) := rfl

/-- Entrywise evaluation of `formalSimilarityMatrix X` in terms of `nndist`. -/
theorem formalSimilarityMatrix_apply_nndist (X : Type*) [PseudoMetricSpace X] (x y : X) :
    formalSimilarityMatrix X x y = genPolyMonomial (nndist x y) := by
  rw [formalSimilarityMatrix_apply, show NNReal.mk (dist x y) dist_nonneg = nndist x y from
    NNReal.eq (coe_nndist x y).symm]

/-- Every diagonal entry of `formalSimilarityMatrix X` equals $q^0 = 1$. -/
@[simp] theorem formalSimilarityMatrix_diag (X : Type*) [PseudoMetricSpace X] :
    (formalSimilarityMatrix X).diag = 1 := by
  ext x
  rw [Matrix.diag_apply, formalSimilarityMatrix_apply_nndist, nndist_self, genPolyMonomial_zero,
    Pi.one_apply]

/-- The formal similarity matrix of any pseudo-metric space is symmetric. -/
theorem isSymm_formalSimilarityMatrix (X : Type*) [PseudoMetricSpace X] :
    (formalSimilarityMatrix X).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, formalSimilarityMatrix_apply_nndist,
    formalSimilarityMatrix_apply_nndist, nndist_comm]

@[simp] lemma transpose_formalSimilarityMatrix (X : Type*) [PseudoMetricSpace X] :
    (formalSimilarityMatrix X)ᵀ = formalSimilarityMatrix X := (isSymm_formalSimilarityMatrix X).eq

/-- Entrywise evaluation of `formalSimilarityMatrix X` at $q > 0$ recovers Leinster's real
similarity matrix `MagnitudeHomology.similarityMatrix X q`. -/
@[simp] theorem map_evalGenPoly_formalSimilarityMatrix (X : Type*) [PseudoMetricSpace X] (q : ℝ)
    (hq : 0 < q) :
    (formalSimilarityMatrix X).map (evalGenPoly q hq) = MagnitudeHomology.similarityMatrix X q := by
  ext x y
  rw [Matrix.map_apply, formalSimilarityMatrix_apply_nndist, evalGenPoly_monomial, coe_nndist,
    MagnitudeHomology.similarityMatrix_apply]

section FiniteMetricSpace

variable (X : Type*) [MetricSpace X] [Fintype X] [DecidableEq X]

/-- On any finite metric space $X$, the determinant of `formalSimilarityMatrix X` has constant term
$1$. -/
@[simp] theorem genPolyConstTerm_det_formalSimilarityMatrix :
    genPolyConstTerm (formalSimilarityMatrix X).det = 1 := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hmap : (formalSimilarityMatrix X).map genPolyConstTerm = 1 := by
    ext x y
    rw [Matrix.map_apply, formalSimilarityMatrix_apply_nndist]
    by_cases hxy : x = y
    · subst hxy
      rw [nndist_self, genPolyMonomial_zero, map_one, Matrix.one_apply_eq]
    · rw [genPolyConstTerm_monomial_of_ne_zero (nndist_eq_zero.not.mpr hxy),
        Matrix.one_apply_ne hxy]
  rw [hmap, Matrix.det_one]

@[simp] theorem coeff_zero_det_formalSimilarityMatrix :
    (formalSimilarityMatrix X).det.coeff 0 = 1 := genPolyConstTerm_det_formalSimilarityMatrix X

/-- On any finite metric space $X$, $\det(Z_X^{\mathrm{form}}) \neq 0$ in `GenPoly`. -/
@[simp] theorem det_formalSimilarityMatrix_ne_zero : (formalSimilarityMatrix X).det ≠ 0 := by
  intro h0; have h1 := genPolyConstTerm_det_formalSimilarityMatrix X
  rw [h0, map_zero] at h1; exact zero_ne_one h1

/-- On any finite metric space $X$, the formal similarity matrix over `GenRat` is invertible. -/
theorem isUnit_formalSimilarityMatrix_genRat :
    IsUnit ((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat)) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    isUnit_iff_ne_zero, ne_eq, IsFractionRing.to_map_eq_zero_iff]
  exact det_formalSimilarityMatrix_ne_zero X

/-- Leinster's *formal magnitude* $\mathrm{Mag}(X) \in \mathbb{Q}(q^{\mathbb{R}})$ of a finite
metric space $X$, defined as the sum of all entries of $(Z_X^{\mathrm{form}})^{-1}$ over `GenRat`.
-/
noncomputable def formalMag : GenRat :=
  ∑ x : X, ∑ y : X, ((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat))⁻¹ x y

lemma formalMag_def :
    formalMag X =
      ∑ x : X, ∑ y : X, ((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat))⁻¹ x y := rfl

end FiniteMetricSpace

section FormalWeighting

/-- A vector $w : X \to \mathrm{GenRat}$ is a *formal weighting* on a finite pseudo-metric space
$X$ if $Z_X^{\mathrm{form}} w = \mathbf{1}$ over `GenRat`. -/
def IsFormalWeighting (X : Type*) [PseudoMetricSpace X] [Fintype X] (w : X → GenRat) : Prop :=
  ((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat)) *ᵥ w = 1

lemma isFormalWeighting_def (X : Type*) [PseudoMetricSpace X] [Fintype X] (w : X → GenRat) :
    IsFormalWeighting X w =
      (((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat)) *ᵥ w = 1) := rfl

@[simp, grind =] lemma isFormalWeighting_iff {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {w : X → GenRat} :
    IsFormalWeighting X w ↔
      ((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat)) *ᵥ w = 1 := Iff.rfl

/-- Entrywise characterization of `IsFormalWeighting`: $\sum_{y \in X} q^{d(x, y)} w(y) = 1$ in
`GenRat` for every $x \in X$. -/
theorem isFormalWeighting_iff_sum {X : Type*} [PseudoMetricSpace X] [Fintype X] {w : X → GenRat} :
    IsFormalWeighting X w ↔
      ∀ x : X, ∑ y : X, genRatMonomial (nndist x y) * w y = 1 := by
  rw [isFormalWeighting_iff, funext_iff]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, formalSimilarityMatrix_apply_nndist,
    ← genRatMonomial_def, Pi.one_apply]

/-- Any two formal weightings on a finite pseudo-metric space have the same total sum. -/
theorem IsFormalWeighting.sum_eq_sum {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {w₁ w₂ : X → GenRat} (hw₁ : IsFormalWeighting X w₁) (hw₂ : IsFormalWeighting X w₂) :
    ∑ x : X, w₁ x = ∑ x : X, w₂ x := by
  calc
    ∑ x : X, w₁ x = ∑ x : X, (∑ y : X, genRatMonomial (nndist x y) * w₂ y) * w₁ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [isFormalWeighting_iff_sum.mp hw₂ x, one_mul]
    _ = ∑ y : X, (∑ x : X, genRatMonomial (nndist y x) * w₁ x) * w₂ y := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [nndist_comm]; ring
    _ = ∑ y : X, w₂ y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [isFormalWeighting_iff_sum.mp hw₁ y, one_mul]

section MetricFormalWeighting

variable {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]

/-- On a finite metric space $X$, $(Z_X^{\mathrm{form}})^{-1} \mathbf{1}$ is a formal weighting. -/
theorem isFormalWeighting_inv_mulVec_one :
    IsFormalWeighting X (((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat))⁻¹ *ᵥ 1) := by
  have hdet : IsUnit ((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_formalSimilarityMatrix_genRat X)
  rw [isFormalWeighting_iff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Every formal weighting on a finite metric space $X$ equals
$(Z_X^{\mathrm{form}})^{-1} \mathbf{1}$. -/
theorem IsFormalWeighting.eq_inv_mulVec_one {w : X → GenRat} (hw : IsFormalWeighting X w) :
    w = ((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat))⁻¹ *ᵥ 1 := by
  have hdet : IsUnit ((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_formalSimilarityMatrix_genRat X)
  have h := congrArg ((formalSimilarityMatrix X).map (algebraMap GenPoly GenRat))⁻¹.mulVec
    (isFormalWeighting_iff.mp hw)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h

/-- When $w : X \to \mathrm{GenRat}$ is a formal weighting on a finite metric space $X$,
`formalMag X` equals $\sum_{x \in X} w(x)$. -/
theorem formalMag_eq_sum_of_isFormalWeighting {w : X → GenRat} (hw : IsFormalWeighting X w) :
    formalMag X = ∑ x : X, w x := by
  rw [hw.eq_inv_mulVec_one, formalMag_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

variable (X) in
/-- Cramer's rule / adjugate quotient formula for formal magnitude:
$\mathrm{Mag}(X) = \frac{\sum_{x, y \in X} \mathrm{adj}(Z_X^{\mathrm{form}})_{x, y}}
{\det(Z_X^{\mathrm{form}})}$ in `GenRat`. -/
theorem formalMag_eq_sum_adjugate_div_det :
    formalMag X =
      algebraMap GenPoly GenRat (∑ x : X, ∑ y : X, (formalSimilarityMatrix X).adjugate x y) /
        algebraMap GenPoly GenRat (formalSimilarityMatrix X).det := by
  let φ : GenPoly →+* GenRat := algebraMap GenPoly GenRat
  let Z : Matrix X X GenPoly := formalSimilarityMatrix X
  have hdet : (Z.map φ).det = φ Z.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hadj : (Z.map φ).adjugate = Z.adjugate.map φ := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  have hinv : (Z.map φ)⁻¹ = (φ Z.det)⁻¹ • Z.adjugate.map φ := by
    rw [Matrix.inv_def, hdet, hadj, Ring.inverse_eq_inv']
  rw [formalMag_def, hinv]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div,
    ← map_sum]
  rfl

end MetricFormalWeighting

/-- Every finite metric space $X$ admits a unique formal weighting over `GenRat`. -/
theorem existsUnique_isFormalWeighting (X : Type*) [MetricSpace X] [Fintype X] :
    ∃! w : X → GenRat, IsFormalWeighting X w := by
  classical
  exact ⟨_, isFormalWeighting_inv_mulVec_one, fun _ hw ↦ hw.eq_inv_mulVec_one⟩

end FormalWeighting

/-! ### 6. Recovery of real magnitude, finiteness of singular scales, and small-scale limits -/

section FormalToRealMagnitude

variable (X : Type*) [MetricSpace X] [Fintype X] [DecidableEq X]

/-- At any positive scale $q > 0$, Leinster's real similarity matrix $Z_q$ is invertible if and
only if $\det(Z_X^{\mathrm{form}})(q) \neq 0$. -/
theorem isUnit_similarityMatrix_iff_evalGenPoly_det_ne_zero {q : ℝ} (hq : 0 < q) :
    IsUnit (MagnitudeHomology.similarityMatrix X q) ↔
      evalGenPoly q hq (formalSimilarityMatrix X).det ≠ 0 := by
  rw [← map_evalGenPoly_formalSimilarityMatrix X q hq, Matrix.isUnit_iff_isUnit_det,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]

variable {X} in
/-- Whenever $Z_q$ is invertible at $q > 0$, `formalMag X` is defined at $q$. -/
theorem isDefinedAt_formalMag_of_isUnit_similarityMatrix {q : ℝ} (hq : 0 < q)
    (hu : IsUnit (MagnitudeHomology.similarityMatrix X q)) :
    (formalMag X).IsDefinedAt q hq := by
  rw [formalMag_eq_sum_adjugate_div_det]
  exact GenRat.isDefinedAt_div_of_ne_zero hq _
    ((isUnit_similarityMatrix_iff_evalGenPoly_det_ne_zero X hq).mp hu)

variable {X} in
/-- Evaluating `formalMag X` at any positive scale $q > 0$ where $Z_q$ is invertible recovers the
real metric magnitude `MagnitudeHomology.metricMagnitude X q`. -/
theorem evalGenRat_formalMag_eq_metricMagnitude {q : ℝ} (hq : 0 < q)
    (hu : IsUnit (MagnitudeHomology.similarityMatrix X q)) :
    evalGenRat q hq (formalMag X) = MagnitudeHomology.metricMagnitude X q := by
  have hdet_ne : evalGenPoly q hq (formalSimilarityMatrix X).det ≠ 0 :=
    (isUnit_similarityMatrix_iff_evalGenPoly_det_ne_zero X hq).mp hu
  rw [formalMag_eq_sum_adjugate_div_det, evalGenRat_div hq hdet_ne]
  have hnum : evalGenPoly q hq (∑ x : X, ∑ y : X, (formalSimilarityMatrix X).adjugate x y) =
      ∑ x : X, ∑ y : X, (MagnitudeHomology.similarityMatrix X q).adjugate x y := by
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hadj := congrArg (fun M ↦ M x y)
      ((evalGenPoly q hq).map_adjugate (formalSimilarityMatrix X))
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply,
      map_evalGenPoly_formalSimilarityMatrix] using hadj
  have hden : evalGenPoly q hq (formalSimilarityMatrix X).det =
      (MagnitudeHomology.similarityMatrix X q).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_evalGenPoly_formalSimilarityMatrix]
  have hinv : (MagnitudeHomology.similarityMatrix X q)⁻¹ =
      ((MagnitudeHomology.similarityMatrix X q).det)⁻¹ •
        (MagnitudeHomology.similarityMatrix X q).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hnum, hden, MagnitudeHomology.metricMagnitude_def, hinv]
  simp only [Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div]

/-- On any finite metric space $X$, $Z_{\mathrm{e}^{-t}}$ fails to be invertible for at most
finitely many $t \in \mathbb{R}$. -/
theorem finite_not_isUnit_similarityMatrix_exp :
    {t : ℝ | ¬ IsUnit (MagnitudeHomology.similarityMatrix X (Real.exp (-t)))}.Finite :=
  (finite_zeros_evalGenPoly_exp (det_formalSimilarityMatrix_ne_zero X)).subset fun t ht ↦ by
    by_contra hne
    exact ht ((isUnit_similarityMatrix_iff_evalGenPoly_det_ne_zero X (Real.exp_pos (-t))).mpr hne)

/-- On any finite metric space $X$, $Z_{\mathrm{e}^{-t}}$ fails to be invertible for at most
finitely many nonnegative scales $t \ge 0$. -/
theorem finite_not_isUnit_similarityMatrix_exp_nonneg :
    {t : ℝ | 0 ≤ t ∧ ¬ IsUnit (MagnitudeHomology.similarityMatrix X (Real.exp (-t)))}.Finite :=
  (finite_not_isUnit_similarityMatrix_exp X).subset fun _ ht ↦ ht.2

/-- On any finite metric space $X$, $Z_{\mathrm{e}^{-t}}$ is invertible for all sufficiently large
$t$. -/
theorem eventually_isUnit_similarityMatrix_exp_atTop :
    ∀ᶠ t : ℝ in atTop, IsUnit (MagnitudeHomology.similarityMatrix X (Real.exp (-t))) := by
  obtain ⟨T, hT⟩ := exists_forall_ge_evalGenPoly_exp_ne_zero
    (show (formalSimilarityMatrix X).det.coeff 0 ≠ 0 by
      rw [coeff_zero_det_formalSimilarityMatrix]; exact one_ne_zero)
  exact eventually_atTop.mpr ⟨T, fun t ht ↦
    (isUnit_similarityMatrix_iff_evalGenPoly_det_ne_zero X (Real.exp_pos (-t))).mpr (hT t ht)⟩

/-- On any finite metric space $X$, $Z_{\mathrm{e}^{-t}}$ is invertible for all sufficiently small
$t > 0$. -/
theorem eventually_isUnit_similarityMatrix_exp_nhdsGT_zero :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), IsUnit (MagnitudeHomology.similarityMatrix X (Real.exp (-t))) := by
  have hc0 : (formalSimilarityMatrix X).det.coeff 0 ≠ 0 := by
    rw [coeff_zero_det_formalSimilarityMatrix]; exact one_ne_zero
  filter_upwards [eventually_evalGenPoly_exp_ne_zero_nhdsGT_zero hc0] with t ht
  exact (isUnit_similarityMatrix_iff_evalGenPoly_det_ne_zero X (Real.exp_pos (-t))).mpr ht

private lemma tendsto_exp_neg_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝[<] 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have h : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
        (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto
      simpa only [neg_zero, Real.exp_zero] using h.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [eventually_mem_nhdsWithin] with t ht
        exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

private lemma tendsto_neg_log_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ -Real.log q) (𝓝[<] 1) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have h : Tendsto (fun q : ℝ ↦ -Real.log q) (𝓝 1) (𝓝 (-Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).neg.tendsto
      simpa only [Real.log_one, neg_zero] using h.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
        exact neg_pos.mpr (Real.log_neg hq.1 hq.2))

variable {X} in
/-- Small-scale magnitude limit via formal magnitude: `HasSmallScaleMagnitudeLimit X L` holds if
and only if `evalGenRat q hq (formalMag X) → L` as $q \to 1^-$. -/
theorem hasSmallScaleMagnitudeLimit_iff_tendsto_evalGenRat_formalMag {L : ℝ} :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit X L ↔
      Tendsto (fun q : ℝ ↦ if hq : 0 < q then evalGenRat q hq (formalMag X) else 0)
        (𝓝[<] 1) (𝓝 L) := by
  let Φ : ℝ → ℝ := fun q ↦ if hq : 0 < q then evalGenRat q hq (formalMag X) else 0
  have heq_t : (fun t : ℝ ↦ Φ (Real.exp (-t))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ MagnitudeHomology.metricMagnitude X (Real.exp (-t)) := by
    filter_upwards [eventually_isUnit_similarityMatrix_exp_nhdsGT_zero X] with t hu
    simp only [Φ, Real.exp_pos (-t), ↓reduceDIte]
    exact evalGenRat_formalMag_eq_metricMagnitude (Real.exp_pos (-t)) hu
  rw [MagnitudeHomology.hasSmallScaleMagnitudeLimit_iff]
  refine ⟨fun hlim ↦ ((hlim.congr' heq_t.symm).comp tendsto_neg_log_nhdsLT_one).congr' ?_,
    fun hlim ↦ (hlim.comp tendsto_exp_neg_nhdsGT_zero).congr' heq_t⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  change Φ (Real.exp (- -Real.log q)) = Φ q; rw [neg_neg, Real.exp_log hq.1]

variable {X} in
/-- Two-sided punctured-limit criterion: if `evalGenRat q hq (formalMag X) → L` along the
two-sided punctured neighborhood $q \to 1$ (`𝓝[≠] 1`), then `HasSmallScaleMagnitudeLimit X L`
holds. -/
theorem hasSmallScaleMagnitudeLimit_of_tendsto_nhdsNE_one {L : ℝ}
    (h : Tendsto (fun q : ℝ ↦ if hq : 0 < q then evalGenRat q hq (formalMag X) else 0)
      (𝓝[≠] 1) (𝓝 L)) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit X L :=
  hasSmallScaleMagnitudeLimit_iff_tendsto_evalGenRat_formalMag.mpr <|
    h.mono_left (nhdsWithin_mono 1 fun _ hq ↦ ne_of_lt hq)

end FormalToRealMagnitude

/-! ### 7. Isometry invariance and empty, singleton, and two-point evaluations -/

/-- An isometry equivalence $e : X \simeq_i Y$ pulls back `formalSimilarityMatrix Y` to
`formalSimilarityMatrix X`. -/
theorem formalSimilarityMatrix_submatrix_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    (formalSimilarityMatrix Y).submatrix e e = formalSimilarityMatrix X := by
  ext x₁ x₂
  rw [Matrix.submatrix_apply, formalSimilarityMatrix_apply_nndist,
    formalSimilarityMatrix_apply_nndist, e.nndist_eq x₁ x₂]

/-- Formal magnitude is invariant under isometric equivalence of finite metric spaces. -/
theorem formalMag_congr_isometryEquiv {X Y : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    [MetricSpace Y] [Fintype Y] [DecidableEq Y] (e : X ≃ᵢ Y) :
    formalMag X = formalMag Y := by
  let φ : GenPoly →+* GenRat := algebraMap GenPoly GenRat
  have hsub : ((formalSimilarityMatrix Y).map φ).submatrix e.toEquiv e.toEquiv =
      (formalSimilarityMatrix X).map φ := by
    rw [← formalSimilarityMatrix_submatrix_isometryEquiv e]; ext x₁ x₂; rfl
  have hinv : ((formalSimilarityMatrix X).map φ)⁻¹ =
      (((formalSimilarityMatrix Y).map φ)⁻¹).submatrix e.toEquiv e.toEquiv := by
    rw [← hsub, Matrix.inv_submatrix_equiv]
  rw [formalMag_def, formalMag_def, hinv]; simp only [Matrix.submatrix_apply]
  calc
    ∑ x₁ : X, ∑ x₂ : X, ((formalSimilarityMatrix Y).map φ)⁻¹ (e x₁) (e x₂) =
        ∑ x₁ : X, ∑ y₂ : Y, ((formalSimilarityMatrix Y).map φ)⁻¹ (e x₁) y₂ :=
      Finset.sum_congr rfl fun x₁ _ ↦
        e.toEquiv.sum_comp fun y₂ ↦ ((formalSimilarityMatrix Y).map φ)⁻¹ (e x₁) y₂
    _ = ∑ y₁ : Y, ∑ y₂ : Y, ((formalSimilarityMatrix Y).map φ)⁻¹ y₁ y₂ :=
      e.toEquiv.sum_comp fun y₁ ↦ ∑ y₂ : Y, ((formalSimilarityMatrix Y).map φ)⁻¹ y₁ y₂

/-- The formal magnitude of an empty metric space is $0$. -/
@[simp] theorem formalMag_of_isEmpty (X : Type*) [MetricSpace X] [Fintype X] [DecidableEq X]
    [IsEmpty X] : formalMag X = 0 := by simp [formalMag_def]

/-- The formal magnitude of any nonempty subsingleton metric space is $1$. -/
theorem formalMag_of_subsingleton (X : Type*) [MetricSpace X] [Fintype X] [DecidableEq X]
    [Nonempty X] [Subsingleton X] : formalMag X = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have huniv : (Finset.univ : Finset X) = {x₀} := by ext y; simp [Subsingleton.elim y x₀]
  have hw : IsFormalWeighting X (fun _ ↦ 1) := by
    rw [isFormalWeighting_iff_sum]
    intro x
    rw [huniv, Finset.sum_singleton, Subsingleton.elim x x₀, nndist_self, genRatMonomial_zero,
      mul_one]
  rw [formalMag_eq_sum_of_isFormalWeighting hw, huniv, Finset.sum_singleton]

/-- The formal magnitude of any unique-element metric space is $1$. -/
@[simp] theorem formalMag_unique (X : Type*) [MetricSpace X] [Fintype X] [DecidableEq X]
    [Unique X] : formalMag X = 1 := formalMag_of_subsingleton X

/-- The formal magnitude of any singleton finite subset $\{x\} \subseteq M$ is $1$. -/
theorem formalMag_singleton {M : Type*} [MetricSpace M] [DecidableEq M] (x : M) :
    formalMag ↥({x} : Finset M) = 1 := by
  have : Nonempty ↥({x} : Finset M) := ⟨⟨x, Finset.mem_singleton_self x⟩⟩
  have : Subsingleton ↥({x} : Finset M) :=
    ⟨fun a b ↦ Subtype.ext <|
      (Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm⟩
  exact formalMag_of_subsingleton ↥({x} : Finset M)

private lemma twoPointInt_eq_zero_or_one (x : MagnitudeHomology.TwoPointInt) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨n, hn⟩; rw [Finset.mem_Icc] at hn
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl <;> simp

private lemma sum_twoPointInt_genRat (f : MagnitudeHomology.TwoPointInt → GenRat) :
    (∑ x : MagnitudeHomology.TwoPointInt, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset MagnitudeHomology.TwoPointInt) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma one_add_genRatMonomial_ne_zero (r : NNReal) (hr : r ≠ 0) :
    1 + genRatMonomial r ≠ 0 := by
  have hp : 1 + genPolyMonomial r ≠ 0 := fun h0 ↦ by
    have hc := congrArg genPolyConstTerm h0
    rw [map_add, map_one, genPolyConstTerm_monomial_of_ne_zero hr, add_zero, map_zero] at hc
    exact one_ne_zero hc
  have hmap : 1 + genRatMonomial r = algebraMap GenPoly GenRat (1 + genPolyMonomial r) := by
    rw [map_add, map_one, genRatMonomial_def]
  rw [hmap, ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact hp

/-- Explicit formal magnitude of the two-point unit-distance metric space `TwoPointInt`:
$\mathrm{Mag}(\{0, 1\}) = \frac{2}{1 + q} \in \mathbb{Q}(q^{\mathbb{R}})$. -/
theorem formalMag_twoPointInt :
    formalMag MagnitudeHomology.TwoPointInt = 2 / (1 + genRatMonomial 1) := by
  have h1q : 1 + genRatMonomial 1 ≠ 0 := one_add_genRatMonomial_ne_zero 1 one_ne_zero
  have hw : IsFormalWeighting MagnitudeHomology.TwoPointInt
      (fun _ ↦ (1 + genRatMonomial 1)⁻¹) := by
    rw [isFormalWeighting_iff_sum]
    intro x; rw [sum_twoPointInt_genRat]
    have hd01 : nndist (⟨0, by decide⟩ : MagnitudeHomology.TwoPointInt) ⟨1, by decide⟩ = 1 :=
      NNReal.eq (by simp [Subtype.dist_eq])
    have hd10 : nndist (⟨1, by decide⟩ : MagnitudeHomology.TwoPointInt) ⟨0, by decide⟩ = 1 :=
      NNReal.eq (by simp [Subtype.dist_eq])
    rcases twoPointInt_eq_zero_or_one x with rfl | rfl
    · rw [nndist_self, hd01, genRatMonomial_zero, ← add_mul, mul_inv_cancel₀ h1q]
    · rw [hd10, nndist_self, genRatMonomial_zero, ← add_mul, add_comm (genRatMonomial 1) 1,
        mul_inv_cancel₀ h1q]
  rw [formalMag_eq_sum_of_isFormalWeighting hw, sum_twoPointInt_genRat]; ring

/-- Non-tautology witness: the formal magnitude of `TwoPointInt` is not equal to $1$ in `GenRat`. -/
theorem formalMag_twoPointInt_ne_one : formalMag MagnitudeHomology.TwoPointInt ≠ 1 := by
  intro h1
  have h1q : 1 + genRatMonomial 1 ≠ 0 := one_add_genRatMonomial_ne_zero 1 one_ne_zero
  rw [formalMag_twoPointInt, div_eq_iff h1q, one_mul] at h1
  have hq1 : genRatMonomial 1 = 1 := by linear_combination -h1
  rw [← genRatMonomial_zero, genRatMonomial_inj] at hq1; exact one_ne_zero hq1

end Metric
