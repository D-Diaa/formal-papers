module

public import PaperLib.Analysis.CStarCategory.Compact

/-!
# Infinite Multiplier Direct Sums and Compact Operator Decomposition

This module constructs arbitrary small-indexed $*$-direct sums of right Hilbert modules over a
(possibly non-unital) complex $C^*$-category `A : CStarCategory.{u, v}`, proves completeness and
small generation, establishes strong convergence of finite projections and the multiplier direct-sum
property in $\mathcal{K}\mathsf{Hilb}(\mathcal{A})$, proves the norm-convergent rectangular compact
operator decomposition `\label{prop:csc-compact-direct-sum}`(ii), and supplies `[Nontrivial]`
positive, negative, and erratum counterexample witnesses.

## Main declarations

* `LargeRightHilbertModule.DirectSumCarrier`, `RightHilbertModule.DirectSumCarrier`,
  `LargeRightHilbertModule.DirectSumVec`, `LargeRightHilbertModule.iDirectSum`,
  `LargeRightHilbertModule.iDirectSumIn`, `LargeRightHilbertModule.isSmallGenerated_iDirectSum`,
  `RightHilbertModule.iDirectSum`
* `RightHilbertModule.iDirectSumIn`, `RightHilbertModule.iDirectSumProj`,
  `RightHilbertModule.iDirectSumIn_isIsometry`, `RightHilbertModule.iDirectSumIn_orth`,
  `RightHilbertModule.iDirectSumFinProj`, `RightHilbertModule.tendsto_iDirectSumFinProj_app`,
  `RightHilbertModule.tendsto_iDirectSumFinProj_relativeTopology`
* `AdjointableOp.toKHilbMultiplier`, `hilbToKHilbMultiplier`,
  `RightHilbertModule.isMultiplierDirectSum_iDirectSum`
* `AdjointableOp.directSumBlockIn`, `AdjointableOp.directSumBlockProj`,
  `AdjointableOp.isometry_directSumBlockIn`,
  `AdjointableOp.tendsto_sum_directSumBlock_of_isCompact`,
  `AdjointableOp.compactSubmodule_iDirectSum_eq_topologicalClosure_span`,
  `AdjointableOp.tendsto_sum_finset_directSumBlock_of_finite_support`
* Witnesses: `isMultiplierDirectSum_iDirectSum_nat_complex`,
  `not_isCompact_id_iDirectSum_nat_complex`,
  `exists_isCompact_not_tendsto_sum_finset_directSumBlock`
-/

@[expose] public section

namespace CStarCategory

open Filter Topology

universe u v w w'

/-! ### Finite-sum Cauchy–Schwarz and `DirectSumCarrier` -/

section DirectSumCarrier

variable {A : CStarCategory.{u, v}} {ι : Type w} (E : ι → LargeRightHilbertModule.{u, v} A)

/-- Carrier of the $\ell^2$-direct sum of a family of large right Hilbert `A`-modules at `x`. -/
structure LargeRightHilbertModule.DirectSumCarrier (x : A.Obj) : Type (max w v) where
  /-- Coordinate evaluation at `i : ι`. -/
  toFun : ∀ i : ι, (E i).carrier x
  /-- Unconditional summability of `⟨toFun i, toFun i⟩` in `A.Hom x x`. -/
  summable_inner : Summable (fun i : ι ↦ (E i).inner (toFun i) (toFun i))

/-- Carrier of the $\ell^2$-direct sum of a family of small right Hilbert `A`-modules at `x`. -/
abbrev RightHilbertModule.DirectSumCarrier (E : ι → RightHilbertModule A) (x : A.Obj) :
    Type (max w v) :=
  LargeRightHilbertModule.DirectSumCarrier (fun i ↦ (E i).toLargeRightHilbertModule) x

namespace LargeRightHilbertModule.DirectSumCarrier

variable {E}

@[ext] theorem ext {x : A.Obj} {u₁ u₂ : DirectSumCarrier E x}
    (h : ∀ i : ι, u₁.toFun i = u₂.toFun i) : u₁ = u₂ := by
  cases u₁; cases u₂; congr; exact funext h

private noncomputable abbrev finF (E : ι → LargeRightHilbertModule.{u, v} A) (s : Finset ι) :=
  fun k : Fin s.card ↦ E (s.equivFin.symm k).1
private noncomputable abbrev finV (s : Finset ι) {z : A.Obj} (a : ∀ i, (E i).carrier z) :
    (directSum (finF E s)).carrier z :=
  (⟨fun k ↦ a (s.equivFin.symm k).1⟩ : DirectSumSpace (finF E s) z)

private lemma sum_equivFin (s : Finset ι) {z w : A.Obj}
    (a : ∀ i : ι, (E i).carrier z) (b : ∀ i : ι, (E i).carrier w) :
    ∑ k : Fin s.card, (E (s.equivFin.symm k).1).inner (a (s.equivFin.symm k).1)
        (b (s.equivFin.symm k).1) = ∑ i ∈ s, (E i).inner (a i) (b i) :=
  (Equiv.sum_comp s.equivFin.symm (fun i : s ↦ (E i.1).inner (a i.1) (b i.1))).trans
    (Finset.sum_attach s (fun i ↦ (E i).inner (a i) (b i)))

/-- Finite-sum $C^*$-valued Cauchy–Schwarz inequality for families in `E`. -/
theorem finset_inner_comp_le (s : Finset ι) {x y : A.Obj}
    (e : ∀ i : ι, (E i).carrier y) (f : ∀ i : ι, (E i).carrier x) :
    A.comp (∑ i ∈ s, (E i).inner (e i) (f i)) (∑ i ∈ s, (E i).inner (f i) (e i)) ≤
      ‖∑ i ∈ s, (E i).inner (f i) (f i)‖ • ∑ i ∈ s, (E i).inner (e i) (e i) := by
  have hcs := (directSum (finF E s)).inner_comp_inner_le (finV s e) (finV s f)
  simpa only [directSum_inner, sum_equivFin] using hcs

/-- Finite-sum real Cauchy–Schwarz inequality for families in `E`. -/
theorem norm_finset_inner_le (s : Finset ι) {x y : A.Obj}
    (e : ∀ i : ι, (E i).carrier y) (f : ∀ i : ι, (E i).carrier x) :
    ‖∑ i ∈ s, (E i).inner (e i) (f i)‖ ≤ √‖∑ i ∈ s, (E i).inner (e i) (e i)‖ *
      √‖∑ i ∈ s, (E i).inner (f i) (f i)‖ := by
  have hle := (directSum (finF E s)).norm_inner_le (finV s e) (finV s f)
  rw [(directSum (finF E s)).norm_eq_sqrt_norm_inner,
    (directSum (finF E s)).norm_eq_sqrt_norm_inner] at hle
  simpa only [directSum_inner, sum_equivFin] using hle

/-- Finite-sum quadratic bound `‖∑_{i ∈ s} ⟨e_i + f_i, e_i + f_i⟩‖ ≤
2‖∑ ⟨e_i, e_i⟩‖ + 2‖∑ ⟨f_i, f_i⟩‖`. -/
theorem norm_finset_inner_add_le (s : Finset ι) {x : A.Obj} (e f : ∀ i : ι, (E i).carrier x) :
    ‖∑ i ∈ s, (E i).inner (e i + f i) (e i + f i)‖ ≤
      2 * ‖∑ i ∈ s, (E i).inner (e i) (e i)‖ +
        2 * ‖∑ i ∈ s, (E i).inner (f i) (f i)‖ := by
  have hsq : ‖finV s e + finV s f‖ ^ 2 ≤ 2 * ‖finV s e‖ ^ 2 + 2 * ‖finV s f‖ ^ 2 := by
    have := norm_add_le (finV s e) (finV s f)
    nlinarith [sq_nonneg (‖finV s e‖ - ‖finV s f‖), norm_nonneg (finV s e),
      norm_nonneg (finV s f), norm_nonneg (finV s e + finV s f)]
  have hL : (directSum (finF E s)).inner (finV s e + finV s f) (finV s e + finV s f) =
      ∑ i ∈ s, (E i).inner (e i + f i) (e i + f i) := by
    rw [(directSum (finF E s)).inner_add_left, (directSum (finF E s)).inner_add_right,
      (directSum (finF E s)).inner_add_right]
    simp only [directSum_inner, sum_equivFin, ← Finset.sum_add_distrib,
      (E _).inner_add_left, (E _).inner_add_right]
  simpa only [(directSum (finF E s)).norm_sq_eq, hL, directSum_inner, sum_equivFin] using hsq

/-- Summability of `i ↦ (E i).inner (e.toFun i) (f.toFun i)` for `e, f` in `DirectSumCarrier`. -/
theorem summable_inner_pair {x y : A.Obj} (e : DirectSumCarrier E y) (f : DirectSumCarrier E x) :
    Summable (fun i : ι ↦ (E i).inner (e.toFun i) (f.toFun i)) := by classical
  rw [summable_iff_vanishing_norm]; intro ε hε
  obtain ⟨s₁, hs₁⟩ := summable_iff_vanishing_norm.mp e.summable_inner ε hε
  obtain ⟨s₂, hs₂⟩ := summable_iff_vanishing_norm.mp f.summable_inner ε hε
  refine ⟨s₁ ∪ s₂, fun t ht ↦ (norm_finset_inner_le t e.toFun f.toFun).trans_lt ?_⟩
  rw [Finset.disjoint_union_right] at ht
  exact (mul_lt_mul' (Real.sqrt_lt_sqrt (norm_nonneg _) (hs₁ t ht.1)).le
    (Real.sqrt_lt_sqrt (norm_nonneg _) (hs₂ t ht.2)) (Real.sqrt_nonneg _)
    (Real.sqrt_pos.mpr hε)).trans_eq (Real.mul_self_sqrt hε.le)

lemma summable_inner_add {x : A.Obj} (e f : DirectSumCarrier E x) : Summable (fun i : ι ↦
    (E i).inner (e.toFun i + f.toFun i) (e.toFun i + f.toFun i)) := by classical
  rw [summable_iff_vanishing_norm]; intro ε hε
  obtain ⟨s₁, hs₁⟩ :=
    summable_iff_vanishing_norm.mp e.summable_inner (ε / 4) (by positivity)
  obtain ⟨s₂, hs₂⟩ :=
    summable_iff_vanishing_norm.mp f.summable_inner (ε / 4) (by positivity)
  refine ⟨s₁ ∪ s₂, fun t ht ↦ ?_⟩; rw [Finset.disjoint_union_right] at ht
  linarith [norm_finset_inner_add_le t e.toFun f.toFun, hs₁ t ht.1, hs₂ t ht.2]

lemma summable_inner_act {x y : A.Obj} (e : DirectSumCarrier E y) (a : A.Hom x y) :
    Summable (fun i : ι ↦ (E i).inner ((E i).act (e.toFun i) a) ((E i).act (e.toFun i) a)) := by
  let L : A.Hom y y →L[ℂ] A.Hom x x :=
    (A.compCLM (x := x) (A.starHom a)).comp ((A.compCLM (x := x) (y := y) (z := y)).flip a)
  rw [show (fun i ↦ (E i).inner ((E i).act (e.toFun i) a) ((E i).act (e.toFun i) a)) =
      L ∘ (fun i ↦ (E i).inner (e.toFun i) (e.toFun i)) from
    funext fun i ↦ by simp [L, (E i).inner_act_left, (E i).inner_act_right]]
  exact (e.summable_inner.hasSum.map L.toAddMonoidHom L.continuous).summable

instance instSmall [Small.{v} ι] (x : A.Obj) : Small.{v} (DirectSumCarrier E x) :=
  let e := equivShrink.{v} ι
  small_of_injective (f := fun (u : DirectSumCarrier E x) (j : Shrink.{v} ι) ↦
    u.toFun (e.symm j)) fun _ _ h ↦ ext fun i ↦ by
      obtain ⟨j, rfl⟩ := e.symm.surjective i; exact congrFun h j

end LargeRightHilbertModule.DirectSumCarrier

end DirectSumCarrier

/-! ### `iDirectSum` of large and small right Hilbert modules -/

section IDirectSum

variable {A : CStarCategory.{u, v}} {ι : Type w} {κ : Type w'}

/-- `v`-small carrier for the infinite $\ell^2$-direct sum of a small-indexed family of right
Hilbert `A`-modules at `x : A.Obj`. -/
structure LargeRightHilbertModule.DirectSumVec
    (E : ι → LargeRightHilbertModule.{u, v} A) [Small.{v} ι] (x : A.Obj) : Type v where
  /-- Wrapped `Shrink.{v}` representative of a `DirectSumCarrier` element. -/
  toShrink : Shrink.{v} (DirectSumCarrier E x)

namespace LargeRightHilbertModule.DirectSumVec

variable {E : ι → LargeRightHilbertModule.{u, v} A} [Small.{v} ι]

/-- Map from `DirectSumVec E x` to `DirectSumCarrier E x`. -/
noncomputable def toCarrier {x : A.Obj} (u : DirectSumVec E x) : DirectSumCarrier E x :=
  (equivShrink.{v} (DirectSumCarrier E x)).symm u.toShrink
/-- Map from `DirectSumCarrier E x` to `DirectSumVec E x`. -/
noncomputable def ofCarrier {x : A.Obj} (u : DirectSumCarrier E x) : DirectSumVec E x :=
  ⟨equivShrink.{v} (DirectSumCarrier E x) u⟩

@[simp, grind =] lemma toCarrier_ofCarrier {x : A.Obj} (u : DirectSumCarrier E x) :
    (ofCarrier u).toCarrier = u := (equivShrink.{v} (DirectSumCarrier E x)).symm_apply_apply u
@[simp, grind =] lemma ofCarrier_toCarrier {x : A.Obj} (u : DirectSumVec E x) :
    ofCarrier u.toCarrier = u := by
  cases u; exact congrArg mk ((equivShrink.{v} (DirectSumCarrier E x)).apply_symm_apply _)

/-- `i`-th coordinate of `u : DirectSumVec E x`. -/
noncomputable def coord {x : A.Obj} (u : DirectSumVec E x) (i : ι) : (E i).carrier x :=
  u.toCarrier.toFun i
@[simp, grind =] lemma coord_ofCarrier {x : A.Obj} (c : DirectSumCarrier E x) (i : ι) :
    (ofCarrier c).coord i = c.toFun i :=
  congrArg (fun d : DirectSumCarrier E x ↦ d.toFun i) (toCarrier_ofCarrier c)
lemma summable_inner_coord {x : A.Obj} (u : DirectSumVec E x) :
    Summable (fun i : ι ↦ (E i).inner (u.coord i) (u.coord i)) := u.toCarrier.summable_inner
lemma coord_injective (x : A.Obj) : Function.Injective (fun u : DirectSumVec E x ↦ u.coord) :=
  fun u₁ u₂ h ↦ (ofCarrier_toCarrier u₁).symm.trans <|
    (congrArg ofCarrier (DirectSumCarrier.ext (congrFun h))).trans (ofCarrier_toCarrier u₂)
@[ext] theorem ext {x : A.Obj} {u₁ u₂ : DirectSumVec E x}
    (h : ∀ i : ι, u₁.coord i = u₂.coord i) : u₁ = u₂ := coord_injective x (funext h)

noncomputable instance instZero (x : A.Obj) : Zero (DirectSumVec E x) :=
  ⟨ofCarrier ⟨0, by simp [summable_zero]⟩⟩
noncomputable instance instAdd (x : A.Obj) : Add (DirectSumVec E x) :=
  ⟨fun u v ↦ ofCarrier ⟨u.toCarrier.toFun + v.toCarrier.toFun,
    DirectSumCarrier.summable_inner_add u.toCarrier v.toCarrier⟩⟩
noncomputable instance instNeg (x : A.Obj) : Neg (DirectSumVec E x) :=
  ⟨fun u ↦ ofCarrier ⟨-u.toCarrier.toFun, by simpa using u.toCarrier.summable_inner⟩⟩
noncomputable instance instSub (x : A.Obj) : Sub (DirectSumVec E x) :=
  ⟨fun u v ↦ ofCarrier ⟨u.toCarrier.toFun - v.toCarrier.toFun, by
    simpa only [Pi.sub_apply, Pi.neg_apply, ← sub_eq_add_neg] using
      DirectSumCarrier.summable_inner_add u.toCarrier
        ⟨-v.toCarrier.toFun, by simpa using v.toCarrier.summable_inner⟩⟩⟩
noncomputable instance instSMulComplex (x : A.Obj) : SMul ℂ (DirectSumVec E x) :=
  ⟨fun c u ↦ ofCarrier ⟨c • u.toCarrier.toFun, by
    simpa [(E _).inner_smul_left, (E _).inner_smul_right, smul_smul] using
      u.toCarrier.summable_inner.const_smul (star c * c)⟩⟩
noncomputable instance instSMulNat (x : A.Obj) : SMul ℕ (DirectSumVec E x) :=
  ⟨fun k u ↦ (k : ℂ) • u⟩
noncomputable instance instSMulInt (x : A.Obj) : SMul ℤ (DirectSumVec E x) :=
  ⟨fun k u ↦ (k : ℂ) • u⟩
noncomputable instance instNorm (x : A.Obj) : Norm (DirectSumVec E x) :=
  ⟨fun u ↦ √‖∑' i : ι, (E i).inner (u.coord i) (u.coord i)‖⟩

lemma norm_def {x : A.Obj} (u : DirectSumVec E x) :
    ‖u‖ = √‖∑' i : ι, (E i).inner (u.coord i) (u.coord i)‖ := rfl
@[simp, grind =] lemma coord_zero {x : A.Obj} (i : ι) :
    (0 : DirectSumVec E x).coord i = 0 := coord_ofCarrier _ i
@[simp, grind =] lemma coord_add {x : A.Obj} (u v : DirectSumVec E x) (i : ι) :
    (u + v).coord i = u.coord i + v.coord i := coord_ofCarrier _ i
@[simp, grind =] lemma coord_neg {x : A.Obj} (u : DirectSumVec E x) (i : ι) :
    (-u).coord i = -u.coord i := coord_ofCarrier _ i
@[simp, grind =] lemma coord_sub {x : A.Obj} (u v : DirectSumVec E x) (i : ι) :
    (u - v).coord i = u.coord i - v.coord i := coord_ofCarrier _ i
@[simp, grind =] lemma coord_smul {x : A.Obj} (c : ℂ) (u : DirectSumVec E x) (i : ι) :
    (c • u).coord i = c • u.coord i := coord_ofCarrier _ i

noncomputable instance instAddCommGroup (x : A.Obj) : AddCommGroup (DirectSumVec E x) :=
  (coord_injective x).addCommGroup (fun u ↦ u.coord) (funext coord_zero)
    (fun u v ↦ funext (coord_add u v)) (fun u ↦ funext (coord_neg u))
    (fun u v ↦ funext (coord_sub u v))
    (fun u n ↦ funext fun i ↦ (coord_smul (n : ℂ) u i).trans (Nat.cast_smul_eq_nsmul ℂ n _))
    (fun u n ↦ funext fun i ↦ (coord_smul (n : ℂ) u i).trans (Int.cast_smul_eq_zsmul ℂ n _))

/-- Additive homomorphism sending `u : DirectSumVec E x` to `u.coord`. -/
noncomputable def coordAddHom (x : A.Obj) : DirectSumVec E x →+ (∀ i : ι, (E i).carrier x) :=
  ⟨⟨fun u ↦ u.coord, funext coord_zero⟩, fun u v ↦ funext (coord_add u v)⟩
noncomputable instance instModuleComplex (x : A.Obj) : Module ℂ (DirectSumVec E x) :=
  Function.Injective.module ℂ (coordAddHom x) (coord_injective x)
    (fun c u ↦ funext (coord_smul c u))
@[simp, grind =] lemma coord_sum {κ' : Type*} (s : Finset κ') {x : A.Obj}
    (f : κ' → DirectSumVec E x) (i : ι) :
    (∑ k ∈ s, f k).coord i = ∑ k ∈ s, (f k).coord i :=
  (congrFun (map_sum (coordAddHom x) f s) i).trans (Finset.sum_apply i s _)

/-- Coordinate insertion into `DirectSumVec E x`. -/
noncomputable def single (x : A.Obj) (i : ι) (v : (E i).carrier x) : DirectSumVec E x := by
  classical
  exact ofCarrier ⟨fun j ↦ if h : j = i then h ▸ v else 0,
    summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by simp_all⟩
@[simp, grind =] lemma coord_single_same {x : A.Obj} (i : ι) (v : (E i).carrier x) :
    (single x i v : DirectSumVec E x).coord i = v := by simp [single]
@[simp, grind =] lemma coord_single_ne {x : A.Obj} {i j : ι} (hij : j ≠ i)
    (v : (E i).carrier x) : (single x i v : DirectSumVec E x).coord j = 0 := by simp [single, hij]
lemma norm_single {x : A.Obj} (i : ι) (v : (E i).carrier x) :
    ‖(single x i v : DirectSumVec E x)‖ = ‖v‖ := by classical
  rw [norm_def, tsum_eq_single i (fun j hj ↦ by simp [hj]), coord_single_same,
    ← (E i).norm_sq_eq, Real.sqrt_sq (norm_nonneg v)]
lemma norm_coord_inner_le {x : A.Obj} (u : DirectSumVec E x) (i : ι) :
    ‖(E i).inner (u.coord i) (u.coord i)‖ ≤ ‖u‖ ^ 2 := by
  rw [norm_def, Real.sq_sqrt (norm_nonneg _)]
  have hle : (E i).inner (u.coord i) (u.coord i) ≤
      ∑' j : ι, (E j).inner (u.coord j) (u.coord j) := by
    simpa only [Finset.sum_singleton] using
      u.summable_inner_coord.sum_le_tsum ({i} : Finset ι) fun j _ ↦ (E j).inner_self_nonneg _
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hle ((E i).inner_self_nonneg _)
lemma norm_coord_le {x : A.Obj} (u : DirectSumVec E x) (i : ι) : ‖u.coord i‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp <| by
    rw [(E i).norm_sq_eq (u.coord i)]; exact norm_coord_inner_le u i

/-- Right `A`-action on `DirectSumVec`. -/
noncomputable def act {x y : A.Obj} (u : DirectSumVec E y) (a : A.Hom x y) : DirectSumVec E x :=
  ofCarrier
    ⟨fun i ↦ (E i).act (u.coord i) a, DirectSumCarrier.summable_inner_act u.toCarrier a⟩
@[simp, grind =] lemma coord_act {x y : A.Obj} (u : DirectSumVec E y) (a : A.Hom x y) (i : ι) :
    (act u a).coord i = (E i).act (u.coord i) a := coord_ofCarrier _ i

/-- `A`-valued inner product on `DirectSumVec`. -/
noncomputable def inner {x y : A.Obj} (u : DirectSumVec E y) (v : DirectSumVec E x) : A.Hom x y :=
  ∑' i : ι, (E i).inner (u.coord i) (v.coord i)
lemma inner_def {x y : A.Obj} (u : DirectSumVec E y) (v : DirectSumVec E x) :
    inner u v = ∑' i : ι, (E i).inner (u.coord i) (v.coord i) := rfl
lemma inner_add_right {x y : A.Obj} (e : DirectSumVec E y) (f₁ f₂ : DirectSumVec E x) :
    inner e (f₁ + f₂) = inner e f₁ + inner e f₂ := by
  simp only [inner_def, coord_add, (E _).inner_add_right]
  exact (DirectSumCarrier.summable_inner_pair e.toCarrier f₁.toCarrier).tsum_add
    (DirectSumCarrier.summable_inner_pair e.toCarrier f₂.toCarrier)
lemma inner_smul_right {x y : A.Obj} (c : ℂ) (e : DirectSumVec E y) (f : DirectSumVec E x) :
    inner e (c • f) = c • inner e f := by
  simp only [inner_def, coord_smul, (E _).inner_smul_right]
  exact (DirectSumCarrier.summable_inner_pair e.toCarrier f.toCarrier).tsum_const_smul c
lemma inner_symm {x y : A.Obj} (e : DirectSumVec E y) (f : DirectSumVec E x) :
    inner e f = A.starHom (inner f e) := by
  have hstar : Continuous (@A.starHom x y) := (Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← A.starHom_sub, A.norm_starHom]).continuous
  have h1 := ((DirectSumCarrier.summable_inner_pair e.toCarrier f.toCarrier).hasSum).map
    (⟨⟨A.starHom, A.starHom_zero⟩, A.starHom_add⟩ : A.Hom x y →+ A.Hom y x) hstar
  exact (A.starHom_involutive (inner e f)).symm.trans <| congrArg A.starHom <|
    h1.tsum_eq.symm.trans (tsum_congr fun i ↦ ((E i).inner_symm (f.coord i) (e.coord i)).symm)
lemma inner_act_right {w x y : A.Obj} (e : DirectSumVec E y) (f : DirectSumVec E x)
    (g : A.Hom w x) : inner e (act f g) = A.comp (inner e f) g := by
  simp only [inner_def, coord_act, (E _).inner_act_right]
  exact (((DirectSumCarrier.summable_inner_pair e.toCarrier f.toCarrier).hasSum).map
    (⟨⟨fun z ↦ A.comp z g, A.zero_comp g⟩, fun z₁ z₂ ↦ A.add_comp z₁ z₂ g⟩ :
      A.Hom x y →+ A.Hom w y) ((A.compCLM (x := w) (y := x) (z := y)).flip g).continuous).tsum_eq
lemma inner_self_nonneg {x : A.Obj} (f : DirectSumVec E x) : 0 ≤ inner f f :=
  tsum_nonneg fun i ↦ (E i).inner_self_nonneg (f.coord i)
lemma inner_self_eq_zero {x : A.Obj} (f : DirectSumVec E x) (hf : inner f f = 0) : f = 0 :=
  ext fun i ↦ by
    have h0 : ‖f‖ = 0 := by rw [norm_def, ← inner_def, hf, norm_zero, Real.sqrt_zero]
    rw [coord_zero]; exact norm_eq_zero.mp (le_antisymm ((norm_coord_le f i).trans_eq h0)
      (norm_nonneg _))

lemma finset_inner_sub_sum_single {x : A.Obj} (u : DirectSumVec E x) (s : Finset ι) :
    ∑' i : ι, (E i).inner ((u - ∑ j ∈ s, single x j (u.coord j)).coord i)
        ((u - ∑ j ∈ s, single x j (u.coord j)).coord i) =
      (∑' i : ι, (E i).inner (u.coord i) (u.coord i)) -
        ∑ i ∈ s, (E i).inner (u.coord i) (u.coord i) := by classical
  let d := u - ∑ j ∈ s, single x j (u.coord j)
  have hd : ∀ i, (E i).inner (d.coord i) (d.coord i) +
      (if i ∈ s then (E i).inner (u.coord i) (u.coord i) else 0) =
      (E i).inner (u.coord i) (u.coord i) := fun i ↦ by
    simp only [d, coord_sub, coord_sum]; by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ coord_single_ne hji.symm _)
        (fun h ↦ absurd hi h), coord_single_same, sub_self, (E i).inner_zero_left]; simp [hi]
    · rw [Finset.sum_eq_zero fun j hj ↦ coord_single_ne (ne_of_mem_of_not_mem hj hi).symm _]
      simp [hi]
  have hs0 : Summable (fun i ↦ if i ∈ s then (E i).inner (u.coord i) (u.coord i) else 0) :=
    summable_of_ne_finset_zero fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hsum := (d.summable_inner_coord.tsum_add hs0).symm.trans (tsum_congr hd)
  rw [(tsum_eq_sum fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi).trans
    (Finset.sum_congr rfl fun _ hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h)] at hsum
  exact eq_sub_of_add_eq hsum

lemma normedSpaceCore (x : A.Obj) : NormedSpace.Core ℂ (DirectSumVec E x) :=
  normedSpaceCoreOfInner act inner inner_add_right inner_smul_right inner_symm inner_act_right
    inner_self_nonneg inner_self_eq_zero (fun _ ↦ rfl) x

lemma completeSpace_ofCore (x : A.Obj) : @CompleteSpace (DirectSumVec E x)
    (NormedAddCommGroup.ofCore (normedSpaceCore x (E := E))).toUniformSpace := by
  let _ : NormedAddCommGroup (DirectSumVec E x) := NormedAddCommGroup.ofCore (normedSpaceCore x)
  let _ : NormedSpace ℂ (DirectSumVec E x) := NormedSpace.ofCore (normedSpaceCore x)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  choose l hl using fun i ↦ cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε; ⟨N, fun m hm n hn ↦ by
      simp only [dist_eq_norm] at hN ⊢; rw [← coord_sub]
      exact (norm_coord_le (u m - u n) i).trans_lt (hN m hm n hn)⟩ :
    CauchySeq (fun n ↦ (u n).coord i))
  have hfin : ∀ (t : Finset ι) (m : ℕ) {r : ℝ},
      0 ≤ r → (∀ n ≥ m, ‖u m - u n‖ ≤ r) →
      ‖∑ i ∈ t, (E i).inner ((u m).coord i - l i) ((u m).coord i - l i)‖ ≤ r ^ 2 :=
    fun t m r hr hbdd ↦ le_of_tendsto ((continuous_norm.tendsto _).comp <| tendsto_finsetSum t
      fun i _ ↦ ((E i).continuous_inner.tendsto _).comp ((tendsto_const_nhds.sub (hl i))
        |>.prodMk_nhds (tendsto_const_nhds.sub (hl i)))) (eventually_atTop.mpr ⟨m, fun n hn ↦ by
        have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg
          ((u m - u n).summable_inner_coord.sum_le_tsum t fun _ _ ↦ (E _).inner_self_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ (E _).inner_self_nonneg _)
        simpa only [Function.comp_apply, coord_sub] using hle.trans <|
          ((by change _ = (√‖_‖) ^ 2; rw [Real.sq_sqrt (norm_nonneg _)] :
            ‖∑' i, (E i).inner ((u m - u n).coord i) ((u m - u n).coord i)‖ =
              ‖u m - u n‖ ^ 2).le).trans (pow_le_pow_left₀ (norm_nonneg _) (hbdd n hn) 2)⟩)
  have hl_sum : Summable (fun i : ι ↦ (E i).inner (l i) (l i)) := by
    rw [summable_iff_vanishing_norm]; intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp hu (√(ε / 4)) (Real.sqrt_pos.mpr (by positivity))
    obtain ⟨s₀, hs₀⟩ :=
      summable_iff_vanishing_norm.mp (u N).summable_inner_coord (ε / 4) (by positivity)
    refine ⟨s₀, fun t ht ↦ ?_⟩
    have h1 := (hfin t N (Real.sqrt_nonneg _) fun n hn ↦ ((dist_eq_norm (u N) (u n)).symm.trans_lt
      (hN N le_rfl n hn)).le).trans_eq (Real.sq_sqrt (by positivity))
    have h3 := DirectSumCarrier.norm_finset_inner_add_le t (E := E) (u N).coord
      (fun i ↦ -((u N).coord i - l i))
    simp only [← sub_eq_add_neg, sub_sub_cancel, (E _).inner_neg_left, (E _).inner_neg_right,
      neg_neg] at h3; linarith [hs₀ t ht]
  refine ⟨ofCarrier ⟨l, hl_sum⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ (dist_eq_norm (u m) (ofCarrier ⟨l, hl_sum⟩)).trans_lt <|
    lt_of_le_of_lt ((Real.sqrt_le_sqrt <| le_of_tendsto ((continuous_norm.tendsto _).comp
      (u m - ofCarrier ⟨l, hl_sum⟩).summable_inner_coord.hasSum)
      (Eventually.of_forall fun t ↦ by
        simp only [Function.comp_apply, coord_sub, coord_ofCarrier]
        exact hfin t m (half_pos hε).le fun n hn ↦ ((dist_eq_norm (u m) (u n)).symm.trans_lt
          (hN m hm n (hm.trans hn))).le)).trans_eq (Real.sqrt_sq (half_pos hε).le))
      (half_lt_self hε)⟩

end LargeRightHilbertModule.DirectSumVec

private lemma adjointableOp_sum_app {A : CStarCategory.{u, v}} {E F : RightHilbertModule A}
    {α : Type*} (s : Finset α) (f : α → AdjointableOp E F) (x : A.Obj) (u : E.carrier x) :
    (∑ k ∈ s, f k).app x u = ∑ k ∈ s, (f k).app x u :=
  map_sum (⟨⟨fun T ↦ T.app x u, by simp⟩, fun _ _ ↦ by simp⟩ :
    AdjointableOp E F →+ F.carrier x) f s

namespace LargeRightHilbertModule

/-- Arbitrary small-indexed $*$-direct sum of large right Hilbert `A`-modules. -/
noncomputable def iDirectSum (E : ι → LargeRightHilbertModule.{u, v} A) [Small.{v} ι] :
    LargeRightHilbertModule.{u, v} A :=
  LargeRightHilbertModule.ofInner (DirectSumVec E) DirectSumVec.act
    (fun _ _ _ ↦ DirectSumVec.ext fun i ↦ by simp [(E i).act_add_left])
    (fun _ _ _ ↦ DirectSumVec.ext fun i ↦ by simp [(E i).act_smul_left])
    (fun _ _ _ ↦ DirectSumVec.ext fun i ↦ by simp [(E i).act_add_right])
    (fun _ _ _ ↦ DirectSumVec.ext fun i ↦ by simp [(E i).act_smul_right])
    (fun _ _ _ ↦ DirectSumVec.ext fun i ↦ by simp [(E i).act_comp])
    DirectSumVec.inner DirectSumVec.inner_add_right DirectSumVec.inner_smul_right
    DirectSumVec.inner_symm DirectSumVec.inner_act_right DirectSumVec.inner_self_nonneg
    DirectSumVec.inner_self_eq_zero (fun _ ↦ rfl) DirectSumVec.completeSpace_ofCore

lemma iDirectSum_carrier (E : ι → LargeRightHilbertModule.{u, v} A) [Small.{v} ι] (x : A.Obj) :
    (iDirectSum E).carrier x = DirectSumVec E x := rfl
lemma iDirectSum_inner_eq {E : ι → LargeRightHilbertModule.{u, v} A} [Small.{v} ι]
    {x y : A.Obj} (u : (iDirectSum E).carrier y) (v : (iDirectSum E).carrier x) :
    (iDirectSum E).inner u v =
      ∑' i : ι, (E i).inner (DirectSumVec.coord u i) (DirectSumVec.coord v i) := rfl

/-- Coordinate of `u : (iDirectSum E).carrier x` at `i : ι`. -/
noncomputable abbrev iDirectSumCoord {E : ι → LargeRightHilbertModule.{u, v} A} [Small.{v} ι]
    {x : A.Obj} (u : (iDirectSum E).carrier x) (i : ι) : (E i).carrier x :=
  DirectSumVec.coord u i

/-- Single-coordinate vector in `(iDirectSum E).carrier x`. -/
noncomputable abbrev iDirectSumSingle (E : ι → LargeRightHilbertModule.{u, v} A) [Small.{v} ι]
    (x : A.Obj) (i : ι) (v : (E i).carrier x) : (iDirectSum E).carrier x :=
  DirectSumVec.single x i v

/-- In `(iDirectSum E).carrier x`, finite coordinate truncations converge in norm to `u`. -/
theorem tendsto_sum_single {E : ι → LargeRightHilbertModule.{u, v} A} [Small.{v} ι]
    {x : A.Obj} (u : (iDirectSum E).carrier x) :
    Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, iDirectSumSingle E x i (iDirectSumCoord u i))
      atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, ← Real.sqrt_zero]
  have h0 : Tendsto (fun s : Finset ι ↦
      ‖(∑' i : ι, (E i).inner (iDirectSumCoord u i) (iDirectSumCoord u i)) -
        ∑ i ∈ s, (E i).inner (iDirectSumCoord u i) (iDirectSumCoord u i)‖)
      atTop (𝓝 0) := by
    simpa only [norm_sub_rev, SummationFilter.unconditional_filter] using
      tendsto_iff_norm_sub_tendsto_zero.mp (u : DirectSumVec E x).summable_inner_coord.hasSum
  exact ((Real.continuous_sqrt.tendsto 0).comp (h0.congr fun s ↦ by
    rw [norm_sub_rev _ u, (iDirectSum E).norm_sq_eq]
    exact congrArg norm (DirectSumVec.finset_inner_sub_sum_single u s).symm)).congr
      fun s ↦ Real.sqrt_sq (norm_nonneg _)

/-- Canonical coordinate inclusion `E i → iDirectSum E` between large modules. -/
noncomputable def iDirectSumIn (E : ι → LargeRightHilbertModule.{u, v} A) [Small.{v} ι]
    (i : ι) : LargeAdjointableOp (E i) (iDirectSum E) :=
  LargeAdjointableOp.ofAdjoint
    (fun x ↦ LinearMap.mkContinuous
      ⟨⟨fun v ↦ (iDirectSumSingle E x i v : DirectSumVec E x),
        fun v₁ v₂ ↦ DirectSumVec.ext fun j ↦ by
          change (DirectSumVec.single x i (v₁ + v₂)).coord j =
            ((DirectSumVec.single x i v₁ : DirectSumVec E x) +
              DirectSumVec.single x i v₂).coord j
          rw [DirectSumVec.coord_add]; by_cases h : j = i
          · subst h; rw [DirectSumVec.coord_single_same, DirectSumVec.coord_single_same,
              DirectSumVec.coord_single_same]
          · rw [DirectSumVec.coord_single_ne h, DirectSumVec.coord_single_ne h,
              DirectSumVec.coord_single_ne h, add_zero]⟩,
        fun c v ↦ DirectSumVec.ext fun j ↦ by
          change (DirectSumVec.single x i (c • v)).coord j =
            (c • (DirectSumVec.single x i v : DirectSumVec E x)).coord j
          rw [DirectSumVec.coord_smul]; by_cases h : j = i
          · subst h; rw [DirectSumVec.coord_single_same, DirectSumVec.coord_single_same]
          · rw [DirectSumVec.coord_single_ne h, DirectSumVec.coord_single_ne h, smul_zero]⟩
      1 fun v ↦ (DirectSumVec.norm_single i v).le.trans_eq (one_mul _).symm)
    (fun x ↦ LinearMap.mkContinuous
      ⟨⟨fun u : (iDirectSum E).carrier x ↦ iDirectSumCoord u i,
        fun _ _ ↦ DirectSumVec.coord_add _ _ i⟩, fun _ _ ↦ DirectSumVec.coord_smul _ _ i⟩
      1 fun u ↦ (DirectSumVec.norm_coord_le u i).trans_eq (one_mul _).symm)
    (fun {x y} e f ↦ by classical
      change (iDirectSum E).inner (iDirectSumSingle E y i e) f = (E i).inner e (iDirectSumCoord f i)
      rw [iDirectSum_inner_eq, tsum_eq_single i (fun j hj ↦ by simp [hj])]; simp)
    ⟨1, fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      (DirectSumVec.norm_single i v).le.trans_eq (one_mul _).symm⟩

@[simp, grind =] lemma iDirectSumIn_app {E : ι → LargeRightHilbertModule.{u, v} A} [Small.{v} ι]
    (i : ι) (x : A.Obj) (v : (E i).carrier x) :
    (iDirectSumIn E i).app x v = iDirectSumSingle E x i v :=
  congrArg (· v) (LargeAdjointableOp.ofAdjoint_app (E := E i) (F := iDirectSum E) x)
@[simp, grind =] lemma iDirectSumIn_adj {E : ι → LargeRightHilbertModule.{u, v} A} [Small.{v} ι]
    (i : ι) (x : A.Obj) (u : (iDirectSum E).carrier x) :
    (iDirectSumIn E i).adj x u = iDirectSumCoord u i :=
  congrArg (· u) (LargeAdjointableOp.ofAdjoint_adj (E := E i) (F := iDirectSum E) x)

/-- The arbitrary small-indexed direct sum of small-generated right Hilbert `A`-modules is
small-generated. -/
theorem isSmallGenerated_iDirectSum (E : ι → RightHilbertModule A) [Small.{v} ι] :
    (iDirectSum (fun i ↦ (E i).toLargeRightHilbertModule)).IsSmallGenerated := by
  let EL := fun i ↦ (E i).toLargeRightHilbertModule
  have hsmall : Small.{v} (Σ i : ι, (E i).GenIdx) := small_sigma (β := fun i ↦ (E i).GenIdx)
  let objOf : (Σ i : ι, (E i).GenIdx) → A.Obj := fun p ↦ (E p.1).genObj p.2
  let gen : ∀ p, (iDirectSum EL).carrier (objOf p) :=
    fun p ↦ iDirectSumSingle EL (objOf p) p.1 ((E p.1).gen p.2)
  refine (iDirectSum EL).isSmallGenerated_of_small (objOf := objOf) (gen := gen) ?_
  let M := (iDirectSum EL).generatedSubmodule objOf gen
  refine eq_top_iff.mpr fun x u _ ↦ (M.isClosed_sub x).mem_of_tendsto (tendsto_sum_single u)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun i _ ↦ ?_)
  let N : HilbertSubmodule (EL i) :=
    { sub := fun z ↦ (M.sub z).comap ((iDirectSumIn EL i).app z).toLinearMap
      isClosed_sub := fun z ↦ (M.isClosed_sub z).preimage ((iDirectSumIn EL i).app z).continuous
      act_mem := fun {w z} {e} a he ↦ by
        change (iDirectSumIn EL i).app w ((EL i).act e a) ∈ M.sub w
        rw [(iDirectSumIn EL i).map_act]; exact M.act_mem a he }
  have hle : (E i).generatedSubmodule (E i).genObj (E i).gen ≤ N := sInf_le fun k ↦ by
    change (iDirectSumIn EL i).app ((E i).genObj k) ((E i).gen k) ∈ M.sub ((E i).genObj k)
    rw [iDirectSumIn_app]; exact (iDirectSum EL).mem_generatedSubmodule objOf gen ⟨i, k⟩
  rw [(E i).generatedSubmodule_gen] at hle; exact hle x trivial

end LargeRightHilbertModule

namespace RightHilbertModule

open LargeRightHilbertModule (DirectSumVec)

/-- Arbitrary small-indexed $*$-direct sum of (small) right Hilbert `A`-modules. -/
noncomputable def iDirectSum (E : ι → RightHilbertModule A) [Small.{v} ι] :
    RightHilbertModule A where
  toLargeRightHilbertModule :=
    LargeRightHilbertModule.iDirectSum (fun i ↦ (E i).toLargeRightHilbertModule)
  isSmallGenerated := LargeRightHilbertModule.isSmallGenerated_iDirectSum E

/-- Coordinate of `u : (iDirectSum E).carrier x` at `i : ι`. -/
noncomputable def iDirectSumCoord {E : ι → RightHilbertModule A} [Small.{v} ι] {x : A.Obj}
    (u : (iDirectSum E).carrier x) (i : ι) : (E i).carrier x := DirectSumVec.coord u i

/-- Single-coordinate vector in `(iDirectSum E).carrier x`. -/
noncomputable def iDirectSumSingle (E : ι → RightHilbertModule A) [Small.{v} ι] (x : A.Obj)
    (i : ι) (v : (E i).carrier x) : (iDirectSum E).carrier x := DirectSumVec.single x i v

@[simp, grind =] lemma iDirectSumCoord_single_same {E : ι → RightHilbertModule A} [Small.{v} ι]
    (x : A.Obj) (i : ι) (v : (E i).carrier x) :
    iDirectSumCoord (iDirectSumSingle E x i v) i = v :=
  DirectSumVec.coord_single_same (E := fun j ↦ (E j).toLargeRightHilbertModule) i v
@[simp, grind =] lemma iDirectSumCoord_single_ne {E : ι → RightHilbertModule A} [Small.{v} ι]
    (x : A.Obj) {i j : ι} (hij : j ≠ i) (v : (E i).carrier x) :
    iDirectSumCoord (iDirectSumSingle E x i v) j = 0 :=
  DirectSumVec.coord_single_ne (E := fun k ↦ (E k).toLargeRightHilbertModule) hij v
@[simp, grind =] lemma iDirectSumCoord_zero (E : ι → RightHilbertModule A) [Small.{v} ι]
    (x : A.Obj) (i : ι) : iDirectSumCoord (0 : (iDirectSum E).carrier x) i = 0 :=
  DirectSumVec.coord_zero (E := fun j ↦ (E j).toLargeRightHilbertModule) i
@[simp, grind =] lemma iDirectSumCoord_smul {E : ι → RightHilbertModule A} [Small.{v} ι]
    {x : A.Obj} (c : ℂ) (u : (iDirectSum E).carrier x) (i : ι) :
    iDirectSumCoord (c • u) i = c • iDirectSumCoord u i := DirectSumVec.coord_smul c u i
@[simp, grind =] lemma iDirectSumCoord_sum {κ' : Type*} (s : Finset κ')
    {E : ι → RightHilbertModule A} [Small.{v} ι] {x : A.Obj}
    (f : κ' → (iDirectSum E).carrier x) (i : ι) :
    iDirectSumCoord (∑ k ∈ s, f k) i = ∑ k ∈ s, iDirectSumCoord (f k) i :=
  DirectSumVec.coord_sum s f i
@[simp, grind =] lemma iDirectSumCoord_act {E : ι → RightHilbertModule A} [Small.{v} ι]
    {x y : A.Obj} (u : (iDirectSum E).carrier y) (a : A.Hom x y) (i : ι) :
    iDirectSumCoord ((iDirectSum E).act u a) i = (E i).act (iDirectSumCoord u i) a :=
  DirectSumVec.coord_act u a i
lemma norm_iDirectSumSingle (E : ι → RightHilbertModule A) [Small.{v} ι] (x : A.Obj) (i : ι)
    (v : (E i).carrier x) : ‖iDirectSumSingle E x i v‖ = ‖v‖ :=
  DirectSumVec.norm_single (E := fun j ↦ (E j).toLargeRightHilbertModule) i v
lemma norm_iDirectSumCoord_le {E : ι → RightHilbertModule A} [Small.{v} ι] {x : A.Obj}
    (u : (iDirectSum E).carrier x) (i : ι) :
    ‖iDirectSumCoord u i‖ ≤ ‖u‖ := DirectSumVec.norm_coord_le u i
lemma iDirectSum_inner_eq {E : ι → RightHilbertModule A} [Small.{v} ι] {x y : A.Obj}
    (u : (iDirectSum E).carrier y) (v : (iDirectSum E).carrier x) : (iDirectSum E).inner u v =
      ∑' i : ι, (E i).inner (iDirectSumCoord u i) (iDirectSumCoord v i) := rfl
lemma iDirectSum_ext {E : ι → RightHilbertModule A} [Small.{v} ι] {x : A.Obj}
    {u₁ u₂ : (iDirectSum E).carrier x}
    (h : ∀ i : ι, iDirectSumCoord u₁ i = iDirectSumCoord u₂ i) : u₁ = u₂ :=
  DirectSumVec.ext h

/-- Canonical isometric inclusion `E i → iDirectSum E` in `A.hilbCategory`. -/
noncomputable def iDirectSumIn (E : ι → RightHilbertModule A) [Small.{v} ι] (i : ι) :
    AdjointableOp (E i) (iDirectSum E) := AdjointableOp.ofLarge
  (LargeRightHilbertModule.iDirectSumIn (fun j ↦ (E j).toLargeRightHilbertModule) i)

/-- Canonical orthogonal retraction `iDirectSum E → E i` onto the `i`-th summand. -/
noncomputable def iDirectSumProj (E : ι → RightHilbertModule A) [Small.{v} ι] (i : ι) :
    AdjointableOp (iDirectSum E) (E i) := (iDirectSumIn E i).symm

@[simp, grind =] lemma iDirectSumIn_app (E : ι → RightHilbertModule A) [Small.{v} ι] (i : ι)
    (x : A.Obj) (v : (E i).carrier x) : (iDirectSumIn E i).app x v = iDirectSumSingle E x i v :=
  (congrArg (· v) (AdjointableOp.app_ofLarge (E := E i) (F := iDirectSum E) _ x)).trans
    (LargeRightHilbertModule.iDirectSumIn_app
      (E := fun j ↦ (E j).toLargeRightHilbertModule) i x v)
@[simp, grind =] lemma iDirectSumIn_adj (E : ι → RightHilbertModule A) [Small.{v} ι] (i : ι)
    (x : A.Obj) (u : (iDirectSum E).carrier x) : (iDirectSumIn E i).adj x u = iDirectSumCoord u i :=
  (congrArg (· u) (AdjointableOp.adj_ofLarge (E := E i) (F := iDirectSum E) _ x)).trans
    (LargeRightHilbertModule.iDirectSumIn_adj
      (E := fun j ↦ (E j).toLargeRightHilbertModule) i x u)
@[simp, grind =] lemma iDirectSumProj_eq_symm (E : ι → RightHilbertModule A) [Small.{v} ι]
    (i : ι) : iDirectSumProj E i = (iDirectSumIn E i).symm := rfl
@[grind =] lemma iDirectSumProj_app (E : ι → RightHilbertModule A) [Small.{v} ι] (i : ι)
    (x : A.Obj) (u : (iDirectSum E).carrier x) :
    (iDirectSumProj E i).app x u = iDirectSumCoord u i := by simp [iDirectSumProj]

/-- Each inclusion `iDirectSumIn E i` is an isometry in `A.hilbCategory`. -/
theorem iDirectSumIn_isIsometry (E : ι → RightHilbertModule A) [Small.{v} ι] (i : ι) :
    A.hilbCategory.IsIsometry (iDirectSumIn E i) :=
  AdjointableOp.ext fun _ _ ↦ by simp [hilbCategory_comp, hilbCategory_starHom]

/-- Distinct inclusions `iDirectSumIn E i` and `iDirectSumIn E j` are orthogonal. -/
theorem iDirectSumIn_orth (E : ι → RightHilbertModule A) [Small.{v} ι] {i j : ι}
    (hij : i ≠ j) : (iDirectSumIn E i).symm.comp (iDirectSumIn E j) = 0 :=
  AdjointableOp.ext fun _ _ ↦ by simp [hij]

@[simp, grind =] lemma iDirectSumProj_comp_iDirectSumIn_self (E : ι → RightHilbertModule A)
    [Small.{v} ι] (i : ι) :
    (iDirectSumIn E i).symm.comp (iDirectSumIn E i) = AdjointableOp.id (E i) :=
  iDirectSumIn_isIsometry E i

lemma norm_iDirectSumIn_le_one (E : ι → RightHilbertModule A) [Small.{v} ι] (i : ι) :
    ‖iDirectSumIn E i‖ ≤ 1 := by
  have hsq : ‖iDirectSumIn E i‖ ^ 2 ≤ 1 := by
    rw [← A.hilbCategory.norm_star_comp_self]; change ‖(iDirectSumIn E i).symm.comp _‖ ≤ 1
    rw [iDirectSumProj_comp_iDirectSumIn_self, ← AdjointableOp.norm_toLarge,
      AdjointableOp.toLarge_id]
    exact LargeAdjointableOp.norm_le_of_forall zero_le_one fun _ ↦ ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (iDirectSumIn E i)]

/-- Finite orthogonal projection onto coordinates in `s : Finset ι`. -/
noncomputable def iDirectSumFinProj (E : ι → RightHilbertModule A) [Small.{v} ι]
    (s : Finset ι) : AdjointableOp (iDirectSum E) (iDirectSum E) :=
  ∑ i ∈ s, (iDirectSumIn E i).comp (iDirectSumIn E i).symm

@[simp, grind =] lemma iDirectSumFinProj_app (E : ι → RightHilbertModule A) [Small.{v} ι]
    (s : Finset ι) (x : A.Obj) (u : (iDirectSum E).carrier x) :
    (iDirectSumFinProj E s).app x u = ∑ i ∈ s, iDirectSumSingle E x i (iDirectSumCoord u i) :=
  (adjointableOp_sum_app s _ x u).trans (Finset.sum_congr rfl fun i _ ↦ by simp)

@[simp, grind =] lemma symm_iDirectSumFinProj (E : ι → RightHilbertModule A) [Small.{v} ι]
    (s : Finset ι) : (iDirectSumFinProj E s).symm = iDirectSumFinProj E s := by
  change A.hilbCategory.starHom (iDirectSumFinProj E s) = iDirectSumFinProj E s
  rw [iDirectSumFinProj, starHom_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    change ((iDirectSumIn E i).comp (iDirectSumIn E i).symm).symm = _
    simp [← hilbCategory_comp, ← hilbCategory_starHom, A.hilbCategory.starHom_comp]

/-- Every finite direct-sum projection `iDirectSumFinProj E s` has operator norm at most `1`. -/
theorem norm_iDirectSumFinProj_le_one (E : ι → RightHilbertModule A) [Small.{v} ι]
    (s : Finset ι) : ‖iDirectSumFinProj E s‖ ≤ 1 := by
  refine A.hilbCategory.norm_sum_orthogonal_isStarProjection_le_one
    (fun i ↦ (iDirectSumIn E i).comp (iDirectSumIn E i).symm) (fun i ↦ ⟨?_, ?_⟩)
    (fun i j hij ↦ ?_) s
  · simp only [← hilbCategory_comp, A.hilbCategory.comp_assoc (iDirectSumIn E i)]
    rw [← A.hilbCategory.comp_assoc (iDirectSumIn E i).symm, show A.hilbCategory.comp
      (iDirectSumIn E i).symm (iDirectSumIn E i) = AdjointableOp.id (E i) from
      iDirectSumProj_comp_iDirectSumIn_self E i, ← hilbCategory_idObj, A.hilbCategory.idObj_comp]
  · change ((iDirectSumIn E i).comp (iDirectSumIn E i).symm).symm = _
    simp [← hilbCategory_comp, ← hilbCategory_starHom, A.hilbCategory.starHom_comp]
  · simp only [← hilbCategory_comp, A.hilbCategory.comp_assoc (iDirectSumIn E i)]
    rw [← A.hilbCategory.comp_assoc (iDirectSumIn E i).symm, show A.hilbCategory.comp
      (iDirectSumIn E i).symm (iDirectSumIn E j) = 0 from iDirectSumIn_orth E hij,
      A.hilbCategory.zero_comp, A.hilbCategory.comp_zero]

/-- Strong convergence of `iDirectSumFinProj E s` to `id` on every component vector. -/
theorem tendsto_iDirectSumFinProj_app (E : ι → RightHilbertModule A) [Small.{v} ι] (x : A.Obj)
    (u : (iDirectSum E).carrier x) :
    Tendsto (fun s : Finset ι ↦ (iDirectSumFinProj E s).app x u) atTop (𝓝 u) :=
  (LargeRightHilbertModule.tendsto_sum_single (E := fun i ↦ (E i).toLargeRightHilbertModule) u)
    |>.congr fun s ↦ by rw [iDirectSumFinProj_app]; rfl

/-- Left composition with `iDirectSumFinProj E s` converges in operator norm to `T` for every
compact operator `T : AdjointableOp F (iDirectSum E)`. -/
theorem tendsto_iDirectSumFinProj_comp_of_isCompact (E : ι → RightHilbertModule A) [Small.{v} ι]
    {F : RightHilbertModule A} {T : AdjointableOp F (iDirectSum E)} (hT : T.IsCompact) :
    Tendsto (fun s : Finset ι ↦ (iDirectSumFinProj E s).comp T) atTop (𝓝 T) := by
  let K := AdjointableOp.compactSubmodule F (iDirectSum E)
  have hbd : ∀ (s : Finset ι) (S : K), ‖(iDirectSumFinProj E s).comp S.1‖ ≤ 1 * ‖S‖ :=
    fun s S ↦ (A.hilbCategory.norm_comp_le _ _).trans <| by
      rw [one_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_iDirectSumFinProj_le_one E s)
  let U : Finset ι → (K →L[ℂ] K) := fun s ↦ LinearMap.mkContinuous
    ⟨⟨fun S ↦ ⟨(iDirectSumFinProj E s).comp S.1, AdjointableOp.IsCompact.comp_left _ S.2⟩,
      fun S₁ S₂ ↦ Subtype.ext (A.hilbCategory.comp_add _ S₁.1 S₂.1)⟩,
      fun c S ↦ Subtype.ext (A.hilbCategory.comp_smul c _ S.1)⟩ 1 (hbd s)
  refine (continuous_subtype_val.tendsto ⟨T, hT⟩).comp <|
    CStarCategory.tendsto_id_of_dense_of_bdd
      (AdjointableOp.dense_finiteRankSubmodule_in_compactSubmodule F (iDirectSum E)) U ⟨1,
      Eventually.of_forall fun s ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one (hbd s)⟩
      ?_ ⟨T, hT⟩
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  refine (isometry_subtype_coe.tendsto_nhds_iff (g := fun s ↦ U s ⟨S, _⟩)).mpr ?_
  induction hS using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨x, f, e, rfl⟩; rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim :
        Tendsto (fun s ↦ ‖(iDirectSumFinProj E s).app x f - f‖ * ‖e‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_iff_norm_sub_tendsto_zero.mp
          (tendsto_iDirectSumFinProj_app E x f)).mul_const ‖e‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hlim
    change ‖(iDirectSumFinProj E s).comp (AdjointableOp.rankOne f e) -
      AdjointableOp.rankOne f e‖ ≤ _
    rw [AdjointableOp.comp_rankOne, sub_eq_add_neg, ← AdjointableOp.rankOne_neg_left,
      ← AdjointableOp.rankOne_add_left, ← sub_eq_add_neg]
    exact AdjointableOp.norm_rankOne_le _ _
  | zero => exact tendsto_const_nhds.congr fun s ↦ (A.hilbCategory.comp_zero _).symm
  | add _ _ _ _ h₁ h₂ =>
    exact (h₁.add h₂).congr fun s ↦ (A.hilbCategory.comp_add _ _ _).symm
  | smul c _ _ h₁ =>
    exact (h₁.const_smul c).congr fun s ↦ (A.hilbCategory.comp_smul c _ _).symm

/-- Right composition with `iDirectSumFinProj E s` converges in operator norm to `T` for every
compact operator `T : AdjointableOp (iDirectSum E) G`. -/
theorem tendsto_comp_iDirectSumFinProj_of_isCompact (E : ι → RightHilbertModule A) [Small.{v} ι]
    {G : RightHilbertModule A} {T : AdjointableOp (iDirectSum E) G} (hT : T.IsCompact) :
    Tendsto (fun s : Finset ι ↦ T.comp (iDirectSumFinProj E s)) atTop (𝓝 T) := by
  have hcont : Continuous (fun S : AdjointableOp G (iDirectSum E) ↦ S.symm) :=
    (Isometry.of_dist_eq fun S₁ S₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; change ‖A.hilbCategory.starHom S₁ -
        A.hilbCategory.starHom S₂‖ = ‖S₁ - S₂‖
      rw [← A.hilbCategory.starHom_sub]; exact AdjointableOp.norm_symm (S₁ - S₂)).continuous
  have ht := (hcont.tendsto T.symm).comp (tendsto_iDirectSumFinProj_comp_of_isCompact E hT.symm)
  rw [AdjointableOp.symm_symm] at ht; refine ht.congr fun s ↦ ?_
  change A.hilbCategory.starHom (A.hilbCategory.comp (iDirectSumFinProj E s) T.symm) = _
  rw [A.hilbCategory.starHom_comp, hilbCategory_starHom, AdjointableOp.symm_symm,
    hilbCategory_starHom, symm_iDirectSumFinProj]; rfl

/-- The finite direct-sum projections `iDirectSumFinProj E s` converge to `AdjointableOp.id` in
the `A.kHilbIdeal`-relative topology on `A.hilbCategory`. -/
theorem tendsto_iDirectSumFinProj_relativeTopology (E : ι → RightHilbertModule A)
    [Small.{v} ι] : Tendsto (fun s : Finset ι ↦ iDirectSumFinProj E s) atTop
      (@nhds _ (A.kHilbIdeal.relativeTopology (iDirectSum E) (iDirectSum E))
        (AdjointableOp.id (iDirectSum E))) := by
  rw [A.kHilbIdeal.tendsto_relativeTopology_iff]; refine ⟨fun F K ↦ ?_, fun G K ↦ ?_⟩
  · rw [← hilbCategory_idObj, A.hilbCategory.idObj_comp]
    simpa only [← hilbCategory_comp] using tendsto_iDirectSumFinProj_comp_of_isCompact E K.2
  · rw [← hilbCategory_idObj, A.hilbCategory.comp_idObj]
    simpa only [← hilbCategory_comp] using tendsto_comp_iDirectSumFinProj_of_isCompact E K.2

end RightHilbertModule

/-! ### Multiplier direct sum in $\mathcal{K}\mathsf{Hilb}(\mathcal{A})$ -/

namespace AdjointableOp

variable {A : CStarCategory.{u, v}}

/-- Canonical multiplier morphism in `A.kHilbCategory.multiplier` induced by an adjointable
operator `T : AdjointableOp E F` via left and right composition on compact operators. -/
noncomputable def toKHilbMultiplier {E F : RightHilbertModule A} (T : AdjointableOp E F) :
    MultiplierHom A.kHilbCategory E F where
  left := LinearMap.mkContinuous
    ⟨⟨fun K ↦ ⟨T.comp K.1, IsCompact.comp_left T K.2⟩,
      fun K₁ K₂ ↦ Subtype.ext (A.hilbCategory.comp_add T K₁.1 K₂.1)⟩,
      fun c K ↦ Subtype.ext (A.hilbCategory.comp_smul c T K.1)⟩
    ‖T‖ fun K ↦ A.hilbCategory.norm_comp_le T K.1
  right := LinearMap.mkContinuous
    ⟨⟨fun K ↦ ⟨K.1.comp T, IsCompact.comp_right K.2 T⟩,
      fun K₁ K₂ ↦ Subtype.ext (A.hilbCategory.add_comp K₁.1 K₂.1 T)⟩,
      fun c K ↦ Subtype.ext (A.hilbCategory.smul_comp c K.1 T)⟩
    ‖T‖ fun K ↦ (A.hilbCategory.norm_comp_le K.1 T).trans_eq (mul_comm _ _)
  central K₁ K₂ := Subtype.ext (A.hilbCategory.comp_assoc K₂.1 T K₁.1)

private lemma toKHilb_ext {E F : RightHilbertModule A}
    {M₁ M₂ : MultiplierHom A.kHilbCategory E F}
    (h : ∀ K : A.kHilbCategory.Hom E E, (M₁.left K).1 = (M₂.left K).1) : M₁ = M₂ :=
  MultiplierHom.ext_left <| ContinuousLinearMap.ext fun K ↦ Subtype.ext (h K)

@[simp, grind =] lemma toKHilbMultiplier_left {E F : RightHilbertModule A} (T : AdjointableOp E F)
    (K : A.kHilbCategory.Hom E E) : (T.toKHilbMultiplier.left K).1 = T.comp K.1 := rfl
@[simp, grind =] lemma toKHilbMultiplier_right {E F : RightHilbertModule A} (T : AdjointableOp E F)
    (K : A.kHilbCategory.Hom F F) : (T.toKHilbMultiplier.right K).1 = K.1.comp T := rfl
@[simp, grind =] lemma toKHilbMultiplier_id (E : RightHilbertModule A) :
    (id E).toKHilbMultiplier = A.kHilbCategory.multiplier.idObj E :=
  toKHilb_ext fun K ↦ A.hilbCategory.idObj_comp K.1
@[simp, grind =] lemma toKHilbMultiplier_zero (E F : RightHilbertModule A) :
    (0 : AdjointableOp E F).toKHilbMultiplier = 0 :=
  toKHilb_ext fun K ↦ A.hilbCategory.zero_comp K.1
@[simp, grind =] lemma toKHilbMultiplier_add {E F : RightHilbertModule A}
    (S T : AdjointableOp E F) :
    (S + T).toKHilbMultiplier = S.toKHilbMultiplier + T.toKHilbMultiplier :=
  toKHilb_ext fun K ↦ A.hilbCategory.add_comp S T K.1
@[simp, grind =] lemma toKHilbMultiplier_smul {E F : RightHilbertModule A} (c : ℂ)
    (T : AdjointableOp E F) : (c • T).toKHilbMultiplier = c • T.toKHilbMultiplier :=
  toKHilb_ext fun K ↦ A.hilbCategory.smul_comp c T K.1
@[simp, grind =] lemma toKHilbMultiplier_comp {E F G : RightHilbertModule A}
    (S : AdjointableOp F G) (T : AdjointableOp E F) :
    (S.comp T).toKHilbMultiplier = S.toKHilbMultiplier.comp T.toKHilbMultiplier :=
  toKHilb_ext fun K ↦ by
    obtain ⟨u, v, -, -, huv, -⟩ :=
      A.kHilbCategory.exists_comp_left_eq (T.toKHilbMultiplier.left K)
    rw [MultiplierHom.comp_left, huv, MultiplierHom.actLeft_comp, MultiplierHom.actLeft_eq_left]
    change A.hilbCategory.comp (A.hilbCategory.comp S T) K.1 =
      A.hilbCategory.comp (S.toKHilbMultiplier.left u).1 v.1
    rw [toKHilbMultiplier_left, ← hilbCategory_comp, A.hilbCategory.comp_assoc S u.1 v.1,
      A.hilbCategory.comp_assoc S T K.1,
      ← show (T.toKHilbMultiplier.left K).1 = A.hilbCategory.comp T K.1 from rfl, huv]; rfl
@[simp, grind =] lemma toKHilbMultiplier_symm {E F : RightHilbertModule A} (T : AdjointableOp E F) :
    T.symm.toKHilbMultiplier = T.toKHilbMultiplier.starHom :=
  toKHilb_ext fun K ↦ by
    change A.hilbCategory.comp (A.hilbCategory.starHom T) K.1 =
      A.hilbCategory.starHom (A.hilbCategory.comp (A.hilbCategory.starHom K.1) T)
    rw [A.hilbCategory.starHom_comp, A.hilbCategory.starHom_involutive]

end AdjointableOp

/-- Canonical $C^*$-functor `A.hilbCategory → A.kHilbCategory.multiplier`. -/
noncomputable def hilbToKHilbMultiplier (A : CStarCategory.{u, v}) :
    CStarFunctor A.hilbCategory A.kHilbCategory.multiplier where
  obj E := E; map T := T.toKHilbMultiplier; map_add := AdjointableOp.toKHilbMultiplier_add
  map_smul := AdjointableOp.toKHilbMultiplier_smul; map_comp := AdjointableOp.toKHilbMultiplier_comp
  map_starHom := AdjointableOp.toKHilbMultiplier_symm

namespace RightHilbertModule

/-- In $\mathcal{K}\mathsf{Hilb}(\mathcal{A})$, the multiplier images of the canonical inclusions
`iDirectSumIn E i` witness `iDirectSum E` as a multiplier direct sum of `(E i)_{i : ι}`. -/
theorem isMultiplierDirectSum_iDirectSum {A : CStarCategory.{u, v}} {ι : Type w}
    (E : ι → RightHilbertModule A) [Small.{v} ι] :
    A.kHilbCategory.IsMultiplierDirectSum E (iDirectSum E)
      (fun i ↦ (iDirectSumIn E i).toKHilbMultiplier) := by
  refine A.kHilbCategory.isMultiplierDirectSum_of_isIsometry E (iDirectSum E) _ (fun i ↦ ?_) ?_
  · change
      (iDirectSumIn E i).toKHilbMultiplier.starHom.comp (iDirectSumIn E i).toKHilbMultiplier = _
    rw [← AdjointableOp.toKHilbMultiplier_symm, ← AdjointableOp.toKHilbMultiplier_comp,
      iDirectSumProj_comp_iDirectSumIn_self, AdjointableOp.toKHilbMultiplier_id]
  · rw [A.kHilbCategory.tendsto_ultrastrong_iff_end]
    let φ : AdjointableOp (iDirectSum E) (iDirectSum E) →+
        MultiplierHom A.kHilbCategory (iDirectSum E) (iDirectSum E) :=
      ⟨⟨AdjointableOp.toKHilbMultiplier, AdjointableOp.toKHilbMultiplier_zero _ _⟩,
        AdjointableOp.toKHilbMultiplier_add⟩
    have hsum : ∀ s : Finset ι, (∑ i ∈ s, A.kHilbCategory.multiplier.comp
        (iDirectSumIn E i).toKHilbMultiplier (A.kHilbCategory.multiplier.starHom
          (iDirectSumIn E i).toKHilbMultiplier)) = (iDirectSumFinProj E s).toKHilbMultiplier :=
      fun s ↦ by
        change _ = φ (iDirectSumFinProj E s); rw [iDirectSumFinProj, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (iDirectSumIn E i).toKHilbMultiplier.comp
          (iDirectSumIn E i).toKHilbMultiplier.starHom = _
        rw [← AdjointableOp.toKHilbMultiplier_symm, ← AdjointableOp.toKHilbMultiplier_comp]; rfl
    simp_rw [hsum]
    exact ⟨fun K ↦ (isometry_subtype_coe.tendsto_nhds_iff (g := fun s ↦
        (iDirectSumFinProj E s).toKHilbMultiplier.left K)).mpr
        (tendsto_iDirectSumFinProj_comp_of_isCompact E K.2),
      fun K ↦ (isometry_subtype_coe.tendsto_nhds_iff (g := fun s ↦
        (iDirectSumFinProj E s).toKHilbMultiplier.right K)).mpr
        (tendsto_comp_iDirectSumFinProj_of_isCompact E K.2)⟩

end RightHilbertModule

/-! ### Compact operator decomposition on infinite direct sums (`\label{compactdirect}`) -/

namespace AdjointableOp

open RightHilbertModule (iDirectSum iDirectSumIn iDirectSumSingle iDirectSumCoord
  iDirectSumFinProj iDirectSum_ext norm_iDirectSumIn_le_one norm_iDirectSumFinProj_le_one
  iDirectSumFinProj_app iDirectSumCoord_sum tendsto_comp_iDirectSumFinProj_of_isCompact
  tendsto_iDirectSumFinProj_comp_of_isCompact)

variable {A : CStarCategory.{u, v}}

lemma norm_triple_comp_le {D E F G : RightHilbertModule A} (L : AdjointableOp F G)
    (hL : ‖L‖ ≤ 1) (M : AdjointableOp E F) (R : AdjointableOp D E) (hR : ‖R‖ ≤ 1) :
    ‖L.comp (M.comp R)‖ ≤ ‖M‖ := (A.hilbCategory.norm_comp_le L _).trans <|
  (mul_le_mul hL (A.hilbCategory.norm_comp_le M R) (norm_nonneg _) zero_le_one).trans <| by
    rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg M) hR

/-- Isometric block inclusion `AdjointableOp (E i) (F j) →L[ℂ] AdjointableOp (iDirectSum E)
(iDirectSum F)` sending `T ↦ ι_j ∘ T ∘ ι_i^*`. -/
noncomputable def directSumBlockIn (E : ι → RightHilbertModule A) [Small.{v} ι]
    (F : κ → RightHilbertModule A) [Small.{v} κ] (i : ι) (j : κ) :
    AdjointableOp (E i) (F j) →L[ℂ] AdjointableOp (iDirectSum E) (iDirectSum F) :=
  LinearMap.mkContinuous ⟨⟨fun T ↦ (iDirectSumIn F j).comp (T.comp (iDirectSumIn E i).symm),
    fun _ _ ↦ by
      simp only [← hilbCategory_comp, A.hilbCategory.add_comp, A.hilbCategory.comp_add]⟩,
    fun _ _ ↦ by simp only [RingHom.id_apply, ← hilbCategory_comp, A.hilbCategory.smul_comp,
      A.hilbCategory.comp_smul]⟩ 1 fun T ↦ (norm_triple_comp_le _ (norm_iDirectSumIn_le_one F j)
    T _ (by rw [norm_symm]; exact norm_iDirectSumIn_le_one E i)).trans_eq (one_mul _).symm

/-- Contractive block projection `AdjointableOp (iDirectSum E) (iDirectSum F) →L[ℂ]
AdjointableOp (E i) (F j)` sending `S ↦ ι_j^* ∘ S ∘ ι_i`. -/
noncomputable def directSumBlockProj (E : ι → RightHilbertModule A) [Small.{v} ι]
    (F : κ → RightHilbertModule A) [Small.{v} κ] (i : ι) (j : κ) :
    AdjointableOp (iDirectSum E) (iDirectSum F) →L[ℂ] AdjointableOp (E i) (F j) :=
  LinearMap.mkContinuous ⟨⟨fun S ↦ (iDirectSumIn F j).symm.comp (S.comp (iDirectSumIn E i)),
    fun _ _ ↦ by
      simp only [← hilbCategory_comp, A.hilbCategory.add_comp, A.hilbCategory.comp_add]⟩,
    fun _ _ ↦ by simp only [RingHom.id_apply, ← hilbCategory_comp, A.hilbCategory.smul_comp,
      A.hilbCategory.comp_smul]⟩ 1 fun S ↦ (norm_triple_comp_le _
    (by rw [norm_symm]; exact norm_iDirectSumIn_le_one F j) S _
    (norm_iDirectSumIn_le_one E i)).trans_eq (one_mul _).symm

@[grind =] lemma directSumBlockIn_apply (E : ι → RightHilbertModule A) [Small.{v} ι]
    (F : κ → RightHilbertModule A) [Small.{v} κ] (i : ι) (j : κ)
    (T : AdjointableOp (E i) (F j)) :
    directSumBlockIn E F i j T = (iDirectSumIn F j).comp (T.comp (iDirectSumIn E i).symm) := rfl
@[grind =] lemma directSumBlockProj_apply (E : ι → RightHilbertModule A) [Small.{v} ι]
    (F : κ → RightHilbertModule A) [Small.{v} κ] (i : ι) (j : κ)
    (S : AdjointableOp (iDirectSum E) (iDirectSum F)) :
    directSumBlockProj E F i j S = (iDirectSumIn F j).symm.comp (S.comp (iDirectSumIn E i)) := rfl
@[simp, grind =] lemma directSumBlockProj_directSumBlockIn (E : ι → RightHilbertModule A)
    [Small.{v} ι] (F : κ → RightHilbertModule A) [Small.{v} κ] (i : ι) (j : κ)
    (T : AdjointableOp (E i) (F j)) :
    directSumBlockProj E F i j (directSumBlockIn E F i j T) = T :=
  ext fun _ _ ↦ by simp [directSumBlockProj_apply, directSumBlockIn_apply]
@[simp, grind =] lemma norm_directSumBlockIn (E : ι → RightHilbertModule A) [Small.{v} ι]
    (F : κ → RightHilbertModule A) [Small.{v} κ] (i : ι) (j : κ)
    (T : AdjointableOp (E i) (F j)) : ‖directSumBlockIn E F i j T‖ = ‖T‖ :=
  le_antisymm (norm_triple_comp_le _ (norm_iDirectSumIn_le_one F j) T _
    (by rw [norm_symm]; exact norm_iDirectSumIn_le_one E i)) <| by
    nth_rw 1 [← directSumBlockProj_directSumBlockIn E F i j T]
    exact norm_triple_comp_le _ (by rw [norm_symm]; exact norm_iDirectSumIn_le_one F j) _ _
      (norm_iDirectSumIn_le_one E i)

/-- `directSumBlockIn` is a linear isometry (`\label{prop:csc-compact-direct-sum}`(ii)). -/
theorem isometry_directSumBlockIn (E : ι → RightHilbertModule A) [Small.{v} ι]
    (F : κ → RightHilbertModule A) [Small.{v} κ] (i : ι) (j : κ) :
    Isometry (directSumBlockIn E F i j) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_directSumBlockIn E F i j)

lemma IsCompact.directSumBlockIn (E : ι → RightHilbertModule A) [Small.{v} ι]
    (F : κ → RightHilbertModule A) [Small.{v} κ] (i : ι) (j : κ)
    {T : AdjointableOp (E i) (F j)} (hT : T.IsCompact) :
    (directSumBlockIn E F i j T).IsCompact := (hT.comp_right _).comp_left _
lemma IsCompact.directSumBlockProj (E : ι → RightHilbertModule A) [Small.{v} ι]
    (F : κ → RightHilbertModule A) [Small.{v} κ] (i : ι) (j : κ)
    {S : AdjointableOp (iDirectSum E) (iDirectSum F)} (hS : S.IsCompact) :
    (directSumBlockProj E F i j S).IsCompact := (hS.comp_right _).comp_left _

lemma sum_directSumBlock_eq (E : ι → RightHilbertModule A) [Small.{v} ι]
    (F : κ → RightHilbertModule A) [Small.{v} κ]
    (T : AdjointableOp (iDirectSum E) (iDirectSum F)) (s : Finset ι) (t : Finset κ) :
    ∑ i ∈ s, ∑ j ∈ t, directSumBlockIn E F i j (directSumBlockProj E F i j T) =
      (iDirectSumFinProj F t).comp (T.comp (iDirectSumFinProj E s)) := by
  ext x u; rw [comp_app, comp_app, adjointableOp_sum_app]
  simp_rw [Finset.sum_congr rfl fun i _ ↦ adjointableOp_sum_app t _ x u, iDirectSumFinProj_app]
  rw [Finset.sum_comm, map_sum (T.app x)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : ∀ g : ι → (F j).carrier x, iDirectSumSingle F x j (∑ k ∈ s, g k) =
      ∑ k ∈ s, iDirectSumSingle F x j (g k) :=
    fun g ↦ iDirectSum_ext fun r ↦ by
      by_cases h : r = j
      · subst h; simp
      · simp [h]
  rw [iDirectSumCoord_sum, hs]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [directSumBlockIn_apply, directSumBlockProj_apply]

/-- Rectangular norm-convergent compact operator decomposition (`\label{compactdirect}`,
`\label{prop:csc-compact-direct-sum}`(ii)): every compact operator `T` between infinite direct
sums is the operator-norm limit of its finite rectangular block truncations. -/
theorem tendsto_sum_directSumBlock_of_isCompact {E : ι → RightHilbertModule A} [Small.{v} ι]
    {F : κ → RightHilbertModule A} [Small.{v} κ]
    {T : AdjointableOp (iDirectSum E) (iDirectSum F)} (hT : T.IsCompact) :
    Tendsto (fun p : Finset ι × Finset κ ↦ ∑ i ∈ p.1, ∑ j ∈ p.2,
      directSumBlockIn E F i j (directSumBlockProj E F i j T)) atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, ← Filter.prod_atTop_atTop_eq]
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_comp_iDirectSumFinProj_of_isCompact E hT)).comp (tendsto_fst :
      Tendsto Prod.fst (atTop ×ˢ atTop : Filter (Finset ι × Finset κ)) atTop)
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_iDirectSumFinProj_comp_of_isCompact F hT)).comp (tendsto_snd :
      Tendsto Prod.snd (atTop ×ˢ atTop : Filter (Finset ι × Finset κ)) atTop)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (by simpa using h1.add h2)
  rw [sum_directSumBlock_eq, show (iDirectSumFinProj F p.2).comp (T.comp (iDirectSumFinProj E p.1))
      - T = (iDirectSumFinProj F p.2).comp (T.comp (iDirectSumFinProj E p.1) - T) +
      ((iDirectSumFinProj F p.2).comp T - T) from by
    simp only [← hilbCategory_comp, A.hilbCategory.comp_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add ((A.hilbCategory.norm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_iDirectSumFinProj_le_one F p.2))) le_rfl)

/-- The compact operator space between infinite direct sums is the norm-closed linear span of the
embedded block compact subspaces `directSumBlockIn E F i j (compactSubmodule (E i) (F j))`. -/
theorem compactSubmodule_iDirectSum_eq_topologicalClosure_span (E : ι → RightHilbertModule A)
    [Small.{v} ι] (F : κ → RightHilbertModule A) [Small.{v} κ] :
    compactSubmodule (iDirectSum E) (iDirectSum F) = (Submodule.span ℂ (⋃ (i : ι) (j : κ),
      Set.range (fun K : A.kHilbCategory.Hom (E i) (F j) ↦
        directSumBlockIn E F i j K.1))).topologicalClosure := by
  refine le_antisymm (fun T hT ↦ mem_closure_iff_nhds.mpr fun U hU ↦ ?_)
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun _ hmem ↦ ?_)
      (isClosed_compactSubmodule _ _))
  · obtain ⟨p, hp⟩ := (((tendsto_sum_directSumBlock_of_isCompact hT).mono_left
      Filter.prod_atTop_atTop_eq.le).eventually hU).exists
    exact ⟨_, hp, Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ⟨⟨
        directSumBlockProj E F i j T, IsCompact.directSumBlockProj E F i j hT⟩, rfl⟩⟩⟩)⟩
  · rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨j, ⟨K, rfl⟩⟩
    exact IsCompact.directSumBlockIn E F i j K.2

/-- Unrestricted finite-subset net convergence holds for operators whose block projections vanish
outside a finite rectangle `s₀ ×ˢ t₀`. -/
theorem tendsto_sum_finset_directSumBlock_of_finite_support {E : ι → RightHilbertModule A}
    [Small.{v} ι] {F : κ → RightHilbertModule A} [Small.{v} κ]
    {T : AdjointableOp (iDirectSum E) (iDirectSum F)} (hT : T.IsCompact) (s₀ : Finset ι)
    (t₀ : Finset κ)
    (hvanish : ∀ i j, (i ∉ s₀ ∨ j ∉ t₀) → directSumBlockProj E F i j T = 0) :
    Tendsto (fun S : Finset (ι × κ) ↦ ∑ p ∈ S,
      directSumBlockIn E F p.1 p.2 (directSumBlockProj E F p.1 p.2 T)) atTop (𝓝 T) := by
  classical
  have hsum :
      ∑ i ∈ s₀, ∑ j ∈ t₀, directSumBlockIn E F i j (directSumBlockProj E F i j T) =
        T := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop (s₀, t₀))
      |>.mono fun p hp ↦ ?_)) (tendsto_sum_directSumBlock_of_isCompact hT)
    rw [← Finset.sum_subset hp.1 fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hvanish i j (Or.inl hi), map_zero]]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_subset hp.2 fun j _ hj ↦ by
      rw [hvanish i j (Or.inr hj), map_zero]
  refine tendsto_const_nhds.congr'
    ((Filter.eventually_ge_atTop (s₀ ×ˢ t₀)).mono fun S hS ↦ ?_)
  conv_lhs => rw [← hsum, ← Finset.sum_product']
  exact Finset.sum_subset hS fun p _ hp ↦ by
    rw [hvanish p.1 p.2 (by by_contra h; push Not at h; exact hp (Finset.mem_product.mpr h)),
      map_zero]

end AdjointableOp

/-! ### Non-vacuity, sharpness, and source erratum witnesses -/

section Witnesses

open RightHilbertModule AdjointableOp

private noncomputable abbrev cAlg : CStarCategory.{0, 0} := ofCStarAlgebra.{0, 0} ℂ
private noncomputable abbrev cObj : cAlg.Obj := PUnit.unit
private noncomputable abbrev cNatMod : ℕ → RightHilbertModule cAlg :=
  fun _ ↦ cAlg.repModule cObj
private noncomputable def homToC (a : cAlg.Hom cObj cObj) : ℂ := a
private noncomputable def toMod (i : ℕ) (z : ℂ) : (cNatMod i).carrier cObj := z
private noncomputable def sgl (i : ℕ) (z : ℂ) : (iDirectSum cNatMod).carrier cObj :=
  iDirectSumSingle cNatMod cObj i (toMod i z)
private noncomputable def coordC (u : (iDirectSum cNatMod).carrier cObj) (i : ℕ) : ℂ :=
  iDirectSumCoord u i
private noncomputable def innerC (u v : (iDirectSum cNatMod).carrier cObj) : ℂ :=
  (iDirectSum cNatMod).inner u v
private noncomputable abbrev inC := directSumBlockIn cNatMod cNatMod
private noncomputable abbrev projC := directSumBlockProj cNatMod cNatMod

private lemma coordC_sgl_same (i : ℕ) (z : ℂ) : coordC (sgl i z) i = z :=
  congrArg homToC (iDirectSumCoord_single_same (E := cNatMod) cObj i (toMod i z))
private lemma coordC_sgl_ne {i j : ℕ} (hij : j ≠ i) (z : ℂ) : coordC (sgl i z) j = 0 :=
  congrArg homToC (iDirectSumCoord_single_ne (E := cNatMod) cObj hij (toMod i z))
private lemma coordC_smul (c : ℂ) (u : (iDirectSum cNatMod).carrier cObj) (i : ℕ) :
    coordC (c • u) i = c * coordC u i := by
  rw [coordC, iDirectSumCoord_smul]; exact smul_eq_mul c _
private lemma coordC_sum {α : Type*} (s : Finset α)
    (f : α → (iDirectSum cNatMod).carrier cObj) (i : ℕ) :
    coordC (∑ a ∈ s, f a) i = ∑ a ∈ s, coordC (f a) i :=
  congrArg homToC (iDirectSumCoord_sum s f i)
private lemma innerC_sgl_right (u : (iDirectSum cNatMod).carrier cObj) (j : ℕ) (z : ℂ) :
    innerC u (sgl j z) = star (coordC u j) * z := by
  change ∑' i : ℕ, star (coordC u i) * coordC (sgl j z) i = _
  rw [tsum_eq_single j (fun r hr ↦ by rw [coordC_sgl_ne hr, mul_zero]), coordC_sgl_same]
private lemma innerC_sgl (i j : ℕ) (z w : ℂ) :
    innerC (sgl i z) (sgl j w) = if i = j then star z * w else 0 := by
  rw [innerC_sgl_right]; split_ifs with h
  · subst h; rw [coordC_sgl_same]
  · rw [coordC_sgl_ne (Ne.symm h), star_zero, zero_mul]
private lemma norm_sgl (i : ℕ) (z : ℂ) : ‖sgl i z‖ = ‖z‖ :=
  (norm_iDirectSumSingle cNatMod cObj i (toMod i z)).trans <|
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <| by
      rw [(cNatMod i).norm_sq_eq (toMod i z)]; change ‖star z * z‖ = ‖z‖ ^ 2; simp [sq]

/-- Positive `[Nontrivial]` non-vacuity witness: on `ofCStarAlgebra ℂ`, $\ell^2(\mathbb{N})$ is
nontrivial and satisfies `IsMultiplierDirectSum` in $\mathcal{K}\mathsf{Hilb}(\mathbb{C})$. -/
theorem isMultiplierDirectSum_iDirectSum_nat_complex :
    let A := ofCStarAlgebra.{0, 0} ℂ
    let E : ℕ → RightHilbertModule A := fun _ ↦ A.repModule PUnit.unit
    Nontrivial ((iDirectSum E).carrier PUnit.unit) ∧
      A.kHilbCategory.IsMultiplierDirectSum E (iDirectSum E)
        (fun n ↦ (iDirectSumIn E n).toKHilbMultiplier) := by
  change Nontrivial ((iDirectSum cNatMod).carrier cObj) ∧
    cAlg.kHilbCategory.IsMultiplierDirectSum cNatMod (iDirectSum cNatMod)
      (fun n ↦ (iDirectSumIn cNatMod n).toKHilbMultiplier)
  refine ⟨⟨⟨sgl 0 1, 0, fun h ↦ (one_ne_zero (α := ℂ)) ?_⟩⟩,
    isMultiplierDirectSum_iDirectSum cNatMod⟩
  have h0 := congrArg (coordC · 0) h; rw [coordC_sgl_same] at h0
  exact h0.trans (congrArg homToC (iDirectSumCoord_zero cNatMod cObj 0))

/-- Negative `[Nontrivial]` non-vacuity witness: `id` on $\ell^2(\mathbb{N})$ is not compact. -/
theorem not_isCompact_id_iDirectSum_nat_complex :
    let A := ofCStarAlgebra.{0, 0} ℂ
    let E : ℕ → RightHilbertModule A := fun _ ↦ A.repModule PUnit.unit
    Nontrivial ((iDirectSum E).carrier PUnit.unit) ∧
      ¬ (AdjointableOp.id (iDirectSum E)).IsCompact := by
  change Nontrivial ((iDirectSum cNatMod).carrier cObj) ∧
    ¬ (AdjointableOp.id (iDirectSum cNatMod)).IsCompact
  refine ⟨(isMultiplierDirectSum_iDirectSum_nat_complex).1, fun hcomp ↦ ?_⟩
  let H := iDirectSum cNatMod
  obtain ⟨S, hS, hdist⟩ := Metric.mem_closure_iff.mp
    (hcomp : AdjointableOp.id H ∈ closure (finiteRankSubmodule H H : Set _)) (1 / 2) (by norm_num)
  obtain ⟨m, x, f, e, rfl⟩ := mem_finiteRankSubmodule_iff_exists_sum.mp hS
  have hterm : ∀ i : Fin m, Tendsto (fun n ↦ ‖f i‖ * ‖coordC (e i) n‖) atTop (𝓝 0) :=
    fun i ↦ by
      have hsum_e := LargeRightHilbertModule.DirectSumVec.summable_inner_coord
        (E := fun j ↦ (cNatMod j).toLargeRightHilbertModule) (e i)
      have hsq : Tendsto (fun n ↦ ‖coordC (e i) n‖ ^ 2) atTop (𝓝 0) :=
        (tendsto_zero_iff_norm_tendsto_zero.mp
          (hsum_e.tendsto_cofinite_zero.mono_left Nat.cofinite_eq_atTop.symm.le)).congr fun n ↦
          ((cNatMod n).norm_sq_eq _).symm
      simpa using (((Real.continuous_sqrt.tendsto 0).comp hsq).congr
        fun n ↦ Real.sqrt_sq (norm_nonneg _)).const_mul ‖f i‖
  have h_small : Tendsto (fun n : ℕ ↦
      ‖(∑ i : Fin m, rankOne (f i) (e i)).app cObj (sgl n 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hterm i)
    rw [adjointableOp_sum_app]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hxi : x i = cObj := rfl
    let f' : H.carrier cObj := hxi ▸ f i; let e' : H.carrier cObj := hxi ▸ e i
    change ‖(rankOne f' e').app cObj (sgl n 1)‖ ≤ ‖f i‖ * ‖coordC (e i) n‖
    rw [rankOne_app]
    refine (H.norm_act_le f' _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _))
    have he' : coordC e' n = coordC (e i) n := by cases hxi; rfl
    rw [← he']; change ‖innerC e' (sgl n 1)‖ = ‖coordC e' n‖
    rw [innerC_sgl_right, mul_one, norm_star]
  obtain ⟨N, hN⟩ :=
    (h_small.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  let u := sgl N 1; have hu : ‖u‖ = 1 := (norm_sgl N 1).trans norm_one
  have h1 := le_opNorm (AdjointableOp.id H - ∑ i : Fin m, rankOne (f i) (e i)) u
  rw [hu, mul_one, sub_app, sub_apply, id_app] at h1; rw [dist_eq_norm] at hdist
  linarith [hdist, h1, hN, hu,
    norm_sub_norm_le u ((∑ i : Fin m, rankOne (f i) (e i)).app cObj u)]

/-! #### Source Erratum Counterexample for `compactdirect` (`main.tex` line 1335) -/

private def walshSign : ℕ → ℕ → ℕ → ℂ
  | 0, _, _ => 1
  | d + 1, a, b =>
      (if 2 ^ d ≤ a ∧ 2 ^ d ≤ b then (-1 : ℂ) else 1) * walshSign d (a % 2 ^ d) (b % 2 ^ d)
private lemma walshSign_zero_left : ∀ d b : ℕ, walshSign d 0 b = 1
  | 0, _ => rfl
  | d + 1, _ => by simp [walshSign, Nat.not_le.mpr (pow_pos (zero_lt_two (α := ℕ)) d),
      walshSign_zero_left d]
private lemma walshSign_sq : ∀ d a b : ℕ, walshSign d a b ^ 2 = 1
  | 0, _, _ => by simp [walshSign]
  | d + 1, a, b => by simp only [walshSign, mul_pow, walshSign_sq d]; split_ifs <;> ring
private lemma walshSign_star : ∀ d a b : ℕ, star (walshSign d a b) = walshSign d a b
  | 0, _, _ => by simp [walshSign]
  | d + 1, a, b => by simp only [walshSign, star_mul, walshSign_star d]; split_ifs <;> simp

private lemma walshSign_orth : ∀ (d a a' : ℕ), a < 2 ^ d → a' < 2 ^ d →
    ∑ b ∈ Finset.range (2 ^ d), walshSign d a b * walshSign d a' b =
      if a = a' then (2 ^ d : ℂ) else 0
  | 0, a, a', ha, ha' => by
    simp only [pow_zero, Nat.lt_one_iff] at ha ha'; subst ha ha'; simp [walshSign]
  | d + 1, a, a', ha, ha' => by
    have hlt : ∀ m, m % 2 ^ d < 2 ^ d := fun m ↦ Nat.mod_lt m (pow_pos zero_lt_two d)
    have hsum1 : ∑ b ∈ Finset.range (2 ^ d),
        walshSign (d + 1) a b * walshSign (d + 1) a' b =
        ∑ b ∈ Finset.range (2 ^ d), walshSign d (a % 2 ^ d) b * walshSign d (a' % 2 ^ d) b :=
      Finset.sum_congr rfl fun b hb ↦ by
        simp [walshSign, Nat.not_le.mpr (Finset.mem_range.mp hb),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
    have hsum2 : ∑ b ∈ Finset.range (2 ^ d),
        walshSign (d + 1) a (2 ^ d + b) * walshSign (d + 1) a' (2 ^ d + b) =
        ∑ b ∈ Finset.range (2 ^ d),
          (if 2 ^ d ≤ a then (-1 : ℂ) else 1) * (if 2 ^ d ≤ a' then (-1 : ℂ) else 1) *
          (walshSign d (a % 2 ^ d) b * walshSign d (a' % 2 ^ d) b) :=
      Finset.sum_congr rfl fun b hb ↦ by
        simp only [walshSign, Nat.le_add_right, and_true, Nat.add_mod_left,
          Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
        ring
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add, hsum1, hsum2,
      ← Finset.mul_sum, walshSign_orth d _ _ (hlt a) (hlt a')]
    by_cases haa' : a = a'
    · subst haa'; simp only [↓reduceIte]; split_ifs <;> ring
    · simp only [haa', ↓reduceIte]; by_cases hmod : a % 2 ^ d = a' % 2 ^ d
      · simp only [hmod, ↓reduceIte]; by_cases h1 : 2 ^ d ≤ a <;> by_cases h2 : 2 ^ d ≤ a'
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by rw [pow_succ] at ha; omega),
            Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by rw [pow_succ] at ha'; omega)] at hmod
          omega
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (by simpa [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h1),
            Nat.mod_eq_of_lt (Nat.lt_of_not_ge h2)] using hmod) haa'
      · simp [hmod]

private lemma walshSign_pos_card_ge (d : ℕ) : (2 ^ (2 * d) : ℝ) / 2 ≤
    (((Finset.range (2 ^ d) ×ˢ Finset.range (2 ^ d)).filter
      (fun p ↦ walshSign d p.1 p.2 = 1)).card : ℝ) := by
  let U := Finset.range (2 ^ d) ×ˢ Finset.range (2 ^ d)
  have hS_eq : ∑ p ∈ U, walshSign d p.1 p.2 = 2 * ((U.filter
      (fun p ↦ walshSign d p.1 p.2 = 1)).card : ℂ) - ((2 ^ (2 * d) : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl fun p _ ↦ show walshSign d p.1 p.2 =
        (if walshSign d p.1 p.2 = 1 then (2 : ℂ) else 0) - 1 from by
        rcases sq_eq_one_iff.mp (walshSign_sq d p.1 p.2) with h1 | h1 <;> simp [h1] <;> norm_num,
      Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      show U.card = 2 ^ (2 * d) from by simp [U, Finset.card_product, two_mul, pow_add],
      nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have hrow : ∀ a ∈ Finset.range (2 ^ d),
      ∑ b ∈ Finset.range (2 ^ d), walshSign d a b = if a = 0 then (2 ^ d : ℂ) else 0 :=
    fun a ha ↦ by
      simpa [walshSign_zero_left] using
        walshSign_orth d a 0 (Finset.mem_range.mp ha) (pow_pos zero_lt_two d)
  have hsum : ∑ p ∈ U, walshSign d p.1 p.2 = ((2 ^ d : ℕ) : ℂ) := by
    rw [Finset.sum_product', Finset.sum_congr rfl hrow]
    simp [pow_pos (zero_lt_two (α := ℕ)) d]
  have hre := congrArg Complex.re (hS_eq.symm.trans hsum)
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hre
  push_cast at hre; linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) d]

private lemma walsh_sum_sq (d : ℕ) (x : ℕ → ℂ) : ∑ q ∈ Finset.range (2 ^ d),
    ‖∑ p ∈ Finset.range (2 ^ d), walshSign d p q * x p‖ ^ 2 =
      (2 ^ d : ℝ) * ∑ p ∈ Finset.range (2 ^ d), ‖x p‖ ^ 2 := by
  exact_mod_cast (by
    push_cast; simp_rw [show ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z from
      fun z ↦ by simpa using (Complex.conj_mul' z).symm, star_sum, star_mul, walshSign_star,
      Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ p ∈ Finset.range (2 ^ d),
        ∑ q ∈ Finset.range (2 ^ d), ∑ p' ∈ Finset.range (2 ^ d),
          star (x p) * walshSign d p q * (walshSign d p' q * x p') =
        (2 ^ d : ℂ) * (star (x p) * x p) := fun p hp ↦ by
      rw [Finset.sum_comm]
      have hterm : ∀ p' ∈ Finset.range (2 ^ d),
          ∑ q ∈ Finset.range (2 ^ d),
            star (x p) * walshSign d p q * (walshSign d p' q * x p') =
          star (x p) * x p' * (if p = p' then (2 ^ d : ℂ) else 0) := fun p' hp' ↦ by
        rw [← walshSign_orth d p p' (Finset.mem_range.mp hp) (Finset.mem_range.mp hp'),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_eq_single p (fun _ _ hpp' ↦ by simp [Ne.symm hpp']) (fun h ↦ absurd hp h)]
      simp [mul_comm]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum] :
    ((∑ q ∈ Finset.range (2 ^ d), ‖∑ p ∈ Finset.range (2 ^ d),
      walshSign d p q * x p‖ ^ 2 : ℝ) : ℂ) =
      ((2 ^ d : ℝ) * ∑ p ∈ Finset.range (2 ^ d), ‖x p‖ ^ 2 : ℝ))

private lemma norm_sq_sum_single_cNatMod (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : Function.Injective f) (c : ℕ → ℂ) :
    ‖∑ q ∈ s, sgl (f q) (c q)‖ ^ 2 = ∑ q ∈ s, ‖c q‖ ^ 2 := by
  rw [(iDirectSum cNatMod).norm_sq_eq]
  change ‖innerC (∑ q ∈ s, sgl (f q) (c q)) (∑ q ∈ s, sgl (f q) (c q))‖ = _
  have hinner : innerC (∑ q ∈ s, sgl (f q) (c q)) (∑ q' ∈ s, sgl (f q') (c q')) =
      ((∑ q ∈ s, ‖c q‖ ^ 2 : ℝ) : ℂ) := by
    let v := ∑ q' ∈ s, sgl (f q') (c q')
    let φL : (iDirectSum cNatMod).carrier cObj →+ ℂ :=
      ⟨⟨fun u ↦ innerC u v, (iDirectSum cNatMod).inner_zero_left v⟩,
        fun _ _ ↦ (iDirectSum cNatMod).inner_add_left _ _ v⟩
    change φL (∑ q ∈ s, sgl (f q) (c q)) = _
    rw [map_sum φL]; push_cast; refine Finset.sum_congr rfl fun q hq ↦ ?_
    let φR : (iDirectSum cNatMod).carrier cObj →+ ℂ :=
      ⟨⟨fun w ↦ innerC (sgl (f q) (c q)) w, (iDirectSum cNatMod).inner_zero_right _⟩,
        fun _ _ ↦ (iDirectSum cNatMod).inner_add_right _ _ _⟩
    change φR v = _; rw [map_sum φR]
    change ∑ q' ∈ s, innerC (sgl (f q) (c q)) (sgl (f q') (c q')) = _
    simp_rw [innerC_sgl, hf.eq_iff]; simp [Finset.sum_ite_eq, hq, Complex.conj_mul']
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private noncomputable def walshElem (i j : ℕ) :
    AdjointableOp (iDirectSum cNatMod) (iDirectSum cNatMod) := rankOne (sgl j 1) (sgl i 1)
private lemma walshElem_app (i j : ℕ) (u : (iDirectSum cNatMod).carrier cObj) :
    (walshElem i j).app cObj u = sgl j (coordC u i) := by
  apply iDirectSum_ext; intro r
  change coordC ((walshElem i j).app cObj u) r = coordC (sgl j (coordC u i)) r
  have hin : (iDirectSum cNatMod).inner (sgl i 1) u = (coordC u i : cAlg.Hom cObj cObj) := by
    change ∑' s : ℕ, star (coordC (sgl i 1) s) * coordC u s = _
    rw [tsum_eq_single i (fun s hs ↦ by rw [coordC_sgl_ne hs, star_zero, zero_mul]),
      coordC_sgl_same, star_one, one_mul]
  have hL : coordC ((walshElem i j).app cObj u) r = coordC (sgl j 1) r * coordC u i := by
    rw [coordC, walshElem, rankOne_app, iDirectSumCoord_act, hin]; rfl
  rw [hL]; by_cases hr : r = j
  · subst hr; rw [coordC_sgl_same, coordC_sgl_same, one_mul]
  · rw [coordC_sgl_ne hr, coordC_sgl_ne hr, zero_mul]
private lemma walshElem_proj (i j a b : ℕ) :
    projC a b (walshElem i j) = if a = i ∧ b = j then AdjointableOp.id (cNatMod a) else 0 := by
  ext y z; obtain rfl : y = cObj := by cases y; rfl
  rw [directSumBlockProj_apply, comp_app, comp_app, iDirectSumIn_app, symm_app,
    iDirectSumIn_adj, walshElem_app]
  change coordC (sgl j (coordC (sgl a (homToC z)) i)) b = _; by_cases h : a = i ∧ b = j
  · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, id_app, coordC_sgl_same]; rfl
  · simp only [h, ↓reduceIte, zero_app, zero_apply]; by_cases hai : a = i
    · subst hai; rw [coordC_sgl_same, coordC_sgl_ne fun h' ↦ h ⟨rfl, h'⟩]; rfl
    · rw [coordC_sgl_ne (Ne.symm hai)]
      by_cases hbj : b = j <;> simp [hbj, coordC_sgl_same, coordC_sgl_ne] <;> rfl

private def walshOffset (k : ℕ) : ℕ := ∑ m ∈ Finset.range k, 2 ^ (4 * m)
private noncomputable def walshScale (k : ℕ) : ℂ := ((1 / (2 ^ (2 * k) : ℝ) : ℝ) : ℂ)
private noncomputable def walshBlock (k : ℕ) :
    AdjointableOp (iDirectSum cNatMod) (iDirectSum cNatMod) :=
  walshScale k • ∑ p ∈ Finset.range (2 ^ (4 * k)), ∑ q ∈ Finset.range (2 ^ (4 * k)),
    walshSign (4 * k) p q • walshElem (walshOffset k + p) (walshOffset k + q)
private lemma isCompact_walshBlock (k : ℕ) : (walshBlock k).IsCompact :=
  Submodule.smul_mem _ _ ((compactSubmodule _ _).sum_mem fun _ _ ↦
    (compactSubmodule _ _).sum_mem fun _ _ ↦ (isCompact_rankOne _ _).smul _)

private lemma norm_walshBlock_le_one (k : ℕ) : ‖walshBlock k‖ ≤ 1 := by
  rw [← norm_toLarge]; refine LargeAdjointableOp.norm_le_of_forall zero_le_one fun y ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  obtain rfl : y = cObj := by cases y; rfl
  rw [one_mul]; let n := 2 ^ (4 * k)
  let c : ℕ → ℂ :=
    fun q ↦ ∑ p ∈ Finset.range n, walshSign (4 * k) p q * coordC u (walshOffset k + p)
  have hB_eq : (walshBlock k).app cObj u =
      walshScale k • ∑ q ∈ Finset.range n, sgl (walshOffset k + q) (c q) := by
    apply iDirectSum_ext; intro r; dsimp only [walshBlock]; change coordC _ r = coordC _ r
    rw [smul_app, _root_.smul_apply, coordC_smul, coordC_smul]; congr 1
    simp_rw [adjointableOp_sum_app, coordC_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; by_cases hr : r = walshOffset k + q
    · subst hr; rw [coordC_sgl_same]
      simp_rw [smul_app, _root_.smul_apply, walshElem_app, coordC_smul, coordC_sgl_same]; rfl
    · rw [coordC_sgl_ne hr]; exact Finset.sum_eq_zero fun p _ ↦ by
        rw [smul_app, _root_.smul_apply, walshElem_app, coordC_smul, coordC_sgl_ne hr, mul_zero]
  have hsq_v : ‖(walshBlock k).app cObj u‖ ^ 2 =
      ∑ p ∈ Finset.range n, ‖coordC u (walshOffset k + p)‖ ^ 2 := by
    rw [hB_eq, walshScale, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      show (2 ^ (2 * k) : ℝ) ^ 2 = (2 ^ (4 * k) : ℝ) from by ring,
      norm_sq_sum_single_cNatMod (Finset.range n) (fun q ↦ walshOffset k + q)
        (fun _ _ h ↦ Nat.add_left_cancel h) c,
      walsh_sum_sq (4 * k), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  let blk := (Finset.range n).image (walshOffset k + ·)
  have hsum_u := LargeRightHilbertModule.DirectSumVec.summable_inner_coord
    (E := fun j ↦ (cNatMod j).toLargeRightHilbertModule) u
  have hle := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (hsum_u.sum_le_tsum blk fun j _ ↦ (cNatMod j).inner_self_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ (cNatMod j).inner_self_nonneg _)
  have hnorm_blk :
      ‖∑ r ∈ blk, (cNatMod r).inner (iDirectSumCoord u r) (iDirectSumCoord u r)‖ =
      ∑ r ∈ blk, ‖coordC u r‖ ^ 2 := by
    have hsum_eq : homToC (∑ r ∈ blk,
        (cNatMod r).inner (iDirectSumCoord u r) (iDirectSumCoord u r)) =
        ((∑ r ∈ blk, ‖coordC u r‖ ^ 2 : ℝ) : ℂ) := by
      change (∑ r ∈ blk, star (coordC u r) * coordC u r : ℂ) = _; push_cast
      exact Finset.sum_congr rfl fun r _ ↦ Complex.conj_mul' (coordC u r)
    change ‖homToC (∑ r ∈ blk,
      (cNatMod r).inner (iDirectSumCoord u r) (iDirectSumCoord u r))‖ = _
    rw [hsum_eq, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  change ‖∑ r ∈ blk, (cNatMod r).inner (iDirectSumCoord u r) (iDirectSumCoord u r)‖ ≤ _
    at hle
  rw [hnorm_blk, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)] at hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg u) two_ne_zero).mp
    (hsq_v.trans_le (hle.trans_eq ((iDirectSum cNatMod).norm_sq_eq u).symm))

private lemma walshOffset_lt_of_ne {k m p i : ℕ} (hmk : m ≠ k) (hp : p < 2 ^ (4 * k))
    (hi : i < 2 ^ (4 * m)) : walshOffset k + p ≠ walshOffset m + i := by
  have hlt : ∀ {a b r : ℕ}, a < b → r < 2 ^ (4 * a) → walshOffset a + r < walshOffset b :=
    fun hab hr ↦ by
      have hle := Finset.sum_le_sum_of_subset (f := fun s ↦ 2 ^ (4 * s)) (Finset.range_mono hab)
      rw [Finset.sum_range_succ] at hle; dsimp only [walshOffset] at *; omega
  rcases lt_or_gt_of_ne hmk with h | h
  · exact (Nat.lt_of_lt_of_le (hlt h hi) (Nat.le_add_right _ _)).ne'
  · exact (Nat.lt_of_lt_of_le (hlt h hp) (Nat.le_add_right _ _)).ne

private lemma walshBlock_proj {k m p q : ℕ} (hp : p < 2 ^ (4 * k)) (hq : q < 2 ^ (4 * k)) :
    projC (walshOffset k + p) (walshOffset k + q) (walshBlock m) = if m = k then
      (walshScale k * walshSign (4 * k) p q) • AdjointableOp.id (cNatMod (walshOffset k + p))
      else 0 := by
  dsimp only [walshBlock]; rw [map_smul, map_sum]; split_ifs with hmk
  · subst m
    rw [Finset.sum_eq_single p]
    · rw [map_sum, Finset.sum_eq_single q]
      · rw [map_smul, walshElem_proj]; simp [smul_smul]
      · intro j _ hjq; rw [map_smul, walshElem_proj]; simp [hjq.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hq) h
    · intro i _ hip; rw [map_sum]
      exact Finset.sum_eq_zero fun _ _ ↦ by rw [map_smul, walshElem_proj]; simp [hip.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hp) h
  · exact smul_eq_zero.mpr <| Or.inr <| Finset.sum_eq_zero fun i hi ↦ by
      rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, walshElem_proj]; split_ifs with h
        · exact absurd h.1 (walshOffset_lt_of_ne hmk hp (Finset.mem_range.mp hi))
        · rw [smul_zero]

/-- Counterexample refuting unrestricted `Finset (I × J)` norm convergence for block sums:
there exists a compact
operator on $\ell^2(\mathbb{N})$ (over `ofCStarAlgebra ℂ`) whose net of finite block sums indexed
by arbitrary `S : Finset (ℕ × ℕ)` fails to converge in operator norm. -/
theorem exists_isCompact_not_tendsto_sum_finset_directSumBlock :
    let A := ofCStarAlgebra.{0, 0} ℂ
    let E : ℕ → RightHilbertModule A := fun _ ↦ A.repModule PUnit.unit
    Nontrivial ((iDirectSum E).carrier PUnit.unit) ∧
      ∃ T : AdjointableOp (iDirectSum E) (iDirectSum E), T.IsCompact ∧ ¬ Tendsto (fun
        S : Finset (ℕ × ℕ) ↦
          ∑ p ∈ S, directSumBlockIn E E p.1 p.2 (directSumBlockProj E E p.1 p.2 T))
        atTop (𝓝 T) := by
  change Nontrivial ((iDirectSum cNatMod).carrier cObj) ∧ ∃ T : AdjointableOp
    (iDirectSum cNatMod) (iDirectSum cNatMod), T.IsCompact ∧ ¬ Tendsto
      (fun S : Finset (ℕ × ℕ) ↦ ∑ p ∈ S, inC p.1 p.2 (projC p.1 p.2 T)) atTop (𝓝 T)
  refine ⟨(isMultiplierDirectSum_iDirectSum_nat_complex).1, ?_⟩
  let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hsum_op : Summable (fun k : ℕ ↦ (w k : ℂ) • walshBlock k) :=
    Summable.of_norm_bounded (g := w) summable_geometric_two fun k ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by norm_num) k)]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) k) (norm_walshBlock_le_one k)
  let T := ∑' k : ℕ, (w k : ℂ) • walshBlock k
  let blk : ℕ × ℕ → AdjointableOp (iDirectSum cNatMod) (iDirectSum cNatMod) :=
    fun p ↦ inC p.1 p.2 (projC p.1 p.2 T)
  refine ⟨T, (isClosed_compactSubmodule _ _).mem_of_tendsto hsum_op.hasSum (Eventually.of_forall
    fun s ↦ (compactSubmodule _ _).sum_mem fun k _ ↦ (isCompact_walshBlock k).smul _),
    fun hlim ↦ ?_⟩
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let k : ℕ := max (S₀.sup (fun p ↦ max p.1 p.2) + 1) 2
  let n : ℕ := 2 ^ (4 * k); let sqrtN : ℕ := 2 ^ (2 * k)
  let S_pos :=
    (Finset.range n ×ˢ Finset.range n).filter (fun pq ↦ walshSign (4 * k) pq.1 pq.2 = 1)
  let S₁ := S_pos.image (fun pq : ℕ × ℕ ↦ (walshOffset k + pq.1, walshOffset k + pq.2))
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun p hp₀ hp₁ ↦ by
    rcases Finset.mem_image.mp hp₁ with ⟨⟨p1, _⟩, _, rfl⟩
    have hoff : ∀ m : ℕ, m ≤ walshOffset m := Nat.rec (by simp [walshOffset]) fun m ih ↦ by
      rw [walshOffset, Finset.sum_range_succ]; exact Nat.add_le_add ih Nat.one_le_two_pow
    have h1 : walshOffset k + p1 < S₀.sup (fun p ↦ max p.1 p.2) + 1 :=
      Nat.lt_succ_of_le ((Finset.le_sup hp₀).trans' (le_max_left _ _))
    have hbk := (le_max_left _ _ : S₀.sup (fun p ↦ max p.1 p.2) + 1 ≤ k).trans (hoff k); omega
  have hS_norm_lt : ‖∑ p ∈ S₁, blk p‖ < 2 := by
    have h0 := hS₀ S₀ le_rfl; have h1 := hS₀ (S₀ ∪ S₁) Finset.subset_union_left
    rw [Finset.sum_union hdisj, dist_eq_norm] at h1; rw [dist_eq_norm] at h0
    rw [show ∑ p ∈ S₁, blk p = (∑ p ∈ S₀, blk p + ∑ p ∈ S₁, blk p - T) -
      (∑ p ∈ S₀, blk p - T) from by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hT_proj : ∀ p ∈ Finset.range n, ∀ q ∈ Finset.range n,
      projC (walshOffset k + p) (walshOffset k + q) T = (((w k / (sqrtN : ℝ) : ℝ) : ℂ) *
        walshSign (4 * k) p q) • AdjointableOp.id (cNatMod (walshOffset k + p)) :=
    fun p hp q hq ↦ by
      let φ := projC (walshOffset k + p) (walshOffset k + q)
      change φ.toAddMonoidHom (∑' m : ℕ, (w m : ℂ) • walshBlock m) = _
      rw [← (hsum_op.hasSum.map φ.toAddMonoidHom φ.continuous).tsum_eq,
        tsum_eq_single k fun m hmk ↦ by simp [φ,
          walshBlock_proj (Finset.mem_range.mp hp) (Finset.mem_range.mp hq), hmk]]
      change φ ((w k : ℂ) • walshBlock k) = _
      rw [map_smul, walshBlock_proj (Finset.mem_range.mp hp) (Finset.mem_range.mp hq)]
      simp only [↓reduceIte, smul_smul]; congr 1; dsimp [sqrtN, walshScale]; push_cast; ring
  let SOp := ∑ p ∈ S₁, blk p
  let u₀ : (iDirectSum cNatMod).carrier cObj :=
    walshScale k • ∑ p ∈ Finset.range n, sgl (walshOffset k + p) 1
  have hu₀ : ‖u₀‖ = 1 := by
    have hsn : ‖∑ p ∈ Finset.range n, sgl (walshOffset k + p) 1‖ = sqrtN :=
      (pow_left_inj₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).mp <|
        (norm_sq_sum_single_cNatMod (Finset.range n) (fun p ↦ walshOffset k + p)
          (fun _ _ h ↦ Nat.add_left_cancel h) (fun _ ↦ 1)).trans (by
          simp [n, sqrtN, ← pow_mul, show 4 * k = 2 * k * 2 from by omega])
    rw [norm_smul, walshScale, hsn, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    dsimp [sqrtN]; push_cast; exact one_div_mul_cancel (by positivity)
  have hinner_eq : innerC u₀ (SOp.app cObj u₀) =
      ((w k * (S₁.card : ℝ) / (sqrtN : ℝ) ^ 3 : ℝ) : ℂ) := by
    have hcu : ∀ p ∈ Finset.range n, coordC u₀ (walshOffset k + p) = walshScale k :=
      fun p hp ↦ by
        dsimp only [u₀]; rw [coordC_smul, coordC_sum, Finset.sum_eq_single p
          (fun _ _ _ ↦ coordC_sgl_ne (by omega) 1) (fun h ↦ absurd hp h),
          coordC_sgl_same, mul_one]
    let ψ : (iDirectSum cNatMod).carrier cObj →+ ℂ :=
      ⟨⟨fun v ↦ innerC u₀ v, (iDirectSum cNatMod).inner_zero_right u₀⟩,
        fun _ _ ↦ (iDirectSum cNatMod).inner_add_right u₀ _ _⟩
    rw [adjointableOp_sum_app]; change ψ (∑ p ∈ S₁, (blk p).app cObj u₀) = _
    rw [map_sum ψ]; change ∑ p ∈ S₁, innerC u₀ ((blk p).app cObj u₀) = _
    have htp : ∀ p ∈ S₁, innerC u₀ ((blk p).app cObj u₀) =
        ((w k / (sqrtN : ℝ) ^ 3 : ℝ) : ℂ) := fun p hp ↦ by
      simp only [S₁, S_pos, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hp
      rcases hp with ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hijW⟩, rfl⟩; dsimp only [blk]
      rw [directSumBlockIn_apply, comp_app, comp_app,
        hT_proj i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj), hijW, mul_one,
        iDirectSumIn_app, smul_app, _root_.smul_apply, id_app, symm_app, iDirectSumIn_adj]
      change innerC u₀ (sgl (walshOffset k + j)
        (((w k / (sqrtN : ℝ) : ℝ) : ℂ) * coordC u₀ (walshOffset k + i))) = _
      rw [innerC_sgl_right, hcu j (Finset.mem_range.mpr hj), hcu i (Finset.mem_range.mpr hi),
        walshScale, Complex.star_def, Complex.conj_ofReal]
      dsimp [sqrtN]; push_cast; ring
    rw [Finset.sum_congr rfl htp, Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  have hcard_S₁ : (2 ^ (8 * k) : ℝ) / 2 ≤ (S₁.card : ℝ) := by
    rw [Finset.card_image_of_injective S_pos fun a b h ↦ Prod.ext
      (Nat.add_left_cancel (congrArg Prod.fst h)) (Nat.add_left_cancel (congrArg Prod.snd h))]
    simpa [S_pos, n, show 2 * (4 * k) = 8 * k from by ring] using walshSign_pos_card_ge (4 * k)
  have hval_ge : (2 : ℝ) ≤ w k * (S₁.card : ℝ) / (sqrtN : ℝ) ^ 3 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard_S₁ (pow_nonneg (by norm_num) k))
      (by dsimp [sqrtN]; positivity : (0 : ℝ) ≤ (sqrtN : ℝ) ^ 3))
    rw [show w k * ((2 ^ (8 * k) : ℝ) / 2) / (sqrtN : ℝ) ^ 3 =
        ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (8 * k) / (sqrtN : ℝ) ^ 3) / 2 by ring,
      show (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (8 * k) / (sqrtN : ℝ) ^ 3 = (2 : ℝ) ^ k from by
        dsimp only [sqrtN]; push_cast; rw [one_div, inv_pow, show 8 * k = k + k + 3 * (2 * k)
          from by omega, pow_add, pow_add, ← pow_mul, mul_comm 3]; field_simp]
    linarith [(by norm_num : (4 : ℝ) = 2 ^ 2).le.trans
      (pow_le_pow_right₀ one_le_two (le_max_right _ _ : 2 ≤ k))]
  have hnorm_in := (iDirectSum cNatMod).norm_inner_le u₀ (SOp.app cObj u₀)
  change ‖innerC u₀ (SOp.app cObj u₀)‖ ≤ _ at hnorm_in
  rw [hinner_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu₀,
    one_mul] at hnorm_in
  exact absurd (hval_ge.trans (hnorm_in.trans (by simpa [hu₀] using le_opNorm SOp u₀)))
    (not_le.mpr hS_norm_lt)

end Witnesses

end IDirectSum

end CStarCategory
