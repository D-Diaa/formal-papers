module

public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.GeneralPosition
public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproxProd

import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import TauCeti.NumberTheory.Height.Northcott

/-!
# Projective Hyperplanes and Normalized Hyperplane Subspace Theorem

Under standard Lean axioms, projective hyperplane membership `Projectivization.MemHyperplane`,
normalized and
general-position $S$-adic approximation products `NumberField.normApproxProd` and
`NumberField.genPosApproxProd`, and the normalized hyperplane and projective Schmidt Subspace
Theorem corollaries deduced from `NumberField.schmidt_subspace_theorem`.

## Main declarations

- **Under standard Lean axioms, projective hyperplane API (`Projectivization`)**:
  `MemHyperplane`, `memHyperplane_iff`, `memHyperplane_mk`,
  `memHyperplane_iff_submodule_le_ker`, `exists_ne_zero_le_ker_of_ne_top`,
  `nontrivial_rat_fin_two`, `exists_nontrivial_memHyperplane`,
  `exists_nontrivial_not_memHyperplane`.
- **Under standard Lean axioms, normalized & general-position approximation products
  (`NumberField`)**:
  `normApproxProd`, `normApproxProd_def`, `normApproxProd_eq_approxProd_div`,
  `normApproxProd_nonneg`, `normApproxProd_empty`, `normApproxProd_smul`,
  `genPosApproxProd`, `genPosApproxProd_def`, `genPosApproxProd_empty`,
  `genPosApproxProd_nonneg`, `genPosApproxProd_smul`,
  `exists_finset_hyperplanes_covering_mulHeight_le`.
- **`@[megatheorem_corollary]` consequences of `NumberField.schmidt_subspace_theorem`**:
  `NumberField.schmidt_subspace_hyperplanes`, `NumberField.schmidt_subspace_projectivization`.
-/

public section

open AbsoluteValue Finset Height Module NumberField Real

/-! ### standard Lean axioms Projective Hyperplanes -/

namespace Projectivization

/-- Predicate asserting that a projective point `p ∈ ℙ(K^ι)` lies in the `K`-rational hyperplane
defined by the vanishing of `φ : Module.Dual K (ι → K)`. -/
def MemHyperplane {K ι : Type*} [Field K] (φ : Module.Dual K (ι → K))
    (p : Projectivization K (ι → K)) : Prop :=
  φ p.rep = 0

/-- Membership in a `K`-rational hyperplane `MemHyperplane φ p` holds if and only if
`φ p.rep = 0`. -/
@[grind =]
theorem memHyperplane_iff {K ι : Type*} [Field K] (φ : Module.Dual K (ι → K))
    (p : Projectivization K (ι → K)) : MemHyperplane φ p ↔ φ p.rep = 0 := Iff.rfl

/-- A projective point `[x]` lies in the hyperplane defined by `φ` if and only if `φ x = 0`. -/
@[simp]
theorem memHyperplane_mk {K ι : Type*} [Field K] (φ : Module.Dual K (ι → K))
    {x : ι → K} (hx : x ≠ 0) : MemHyperplane φ (Projectivization.mk K x hx) ↔ φ x = 0 := by
  rw [memHyperplane_iff]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _
    (Projectivization.rep_ne_zero (Projectivization.mk K x hx)) hx).mp
    (Projectivization.mk_rep (Projectivization.mk K x hx))
  rw [← hc, Units.smul_def, φ.map_smul, smul_eq_mul, mul_eq_zero, or_iff_right c.ne_zero]

/-- A projective point lies in the hyperplane cut out by `φ` if and only if its underlying
`1`-dimensional subspace is contained in `LinearMap.ker φ`. -/
theorem memHyperplane_iff_submodule_le_ker {K ι : Type*} [Field K] (φ : Module.Dual K (ι → K))
    (p : Projectivization K (ι → K)) :
    MemHyperplane φ p ↔ p.submodule ≤ LinearMap.ker φ :=
  Projectivization.ind (P := fun q ↦ MemHyperplane φ q ↔ q.submodule ≤ LinearMap.ker φ)
    (fun x hx ↦ by
      rw [memHyperplane_mk, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
        LinearMap.mem_ker]) p

/-- Every proper linear subspace `W ≠ ⊤` of a `K`-vector space is contained in the kernel of some
nonzero linear form `φ : Module.Dual K V`. -/
theorem exists_ne_zero_le_ker_of_ne_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (hW : W ≠ ⊤) : ∃ φ : Module.Dual K V, φ ≠ 0 ∧ W ≤ LinearMap.ker φ := by
  have hex : ∃ v : V, v ∉ W := by
    by_contra h; push Not at h; exact hW (eq_top_iff.mpr fun v _ ↦ h v)
  obtain ⟨v, hv⟩ := hex
  have hq : W.mkQ v ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using hv
  let B := Module.Basis.ofVectorSpace K (V ⧸ W)
  have hrep : ∃ i, B.repr (W.mkQ v) i ≠ 0 := by
    by_contra h; push Not at h
    exact hq (B.repr.injective (by ext i; simpa using h i))
  obtain ⟨i, hi⟩ := hrep
  refine ⟨(B.coord i).comp W.mkQ, fun h0 ↦ hi ?_, fun w hw ↦ ?_⟩
  · simpa [Module.Basis.coord_apply] using LinearMap.congr_fun h0 v
  · simp [LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero W).mpr hw]

/-- The rational projective line `ℙ(ℚ^2)` is nontrivial. -/
theorem nontrivial_rat_fin_two : Nontrivial (Projectivization ℚ (Fin 2 → ℚ)) := by
  have hx : (![(0 : ℚ), 1] : Fin 2 → ℚ) ≠ 0 := fun h ↦ one_ne_zero (α := ℚ) (congrFun h 1)
  have hy : (![(1 : ℚ), 0] : Fin 2 → ℚ) ≠ 0 := fun h ↦ one_ne_zero (α := ℚ) (congrFun h 0)
  refine ⟨⟨Projectivization.mk ℚ ![0, 1] hx, Projectivization.mk ℚ ![1, 0] hy, fun h ↦ ?_⟩⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ hx hy).mp h
  simpa [Units.smul_def] using congrFun hc 0

/-- Positive non-vacuity witness for `Projectivization.MemHyperplane` on `ℙ(ℚ^2)`. -/
theorem exists_nontrivial_memHyperplane :
    ∃ (K ι : Type) (_ : Field K) (_ : Nontrivial (Projectivization K (ι → K)))
      (φ : Module.Dual K (ι → K)) (_ : φ ≠ 0) (p : Projectivization K (ι → K)),
      p.MemHyperplane φ :=
  ⟨ℚ, Fin 2, inferInstance, nontrivial_rat_fin_two, LinearMap.proj 0,
    fun h ↦ one_ne_zero (α := ℚ) (by simpa using LinearMap.congr_fun h ![1, 0]),
    Projectivization.mk ℚ ![0, 1] (fun h ↦ one_ne_zero (α := ℚ) (congrFun h 1)), by simp⟩

/-- Negative non-tautology witness for `Projectivization.MemHyperplane` on `ℙ(ℚ^2)`. -/
theorem exists_nontrivial_not_memHyperplane :
    ∃ (K ι : Type) (_ : Field K) (_ : Nontrivial (Projectivization K (ι → K)))
      (φ : Module.Dual K (ι → K)) (_ : φ ≠ 0) (p : Projectivization K (ι → K)),
      ¬ p.MemHyperplane φ :=
  ⟨ℚ, Fin 2, inferInstance, nontrivial_rat_fin_two, LinearMap.proj 0,
    fun h ↦ one_ne_zero (α := ℚ) (by simpa using LinearMap.congr_fun h ![1, 0]),
    Projectivization.mk ℚ ![1, 0] (fun h ↦ one_ne_zero (α := ℚ) (congrFun h 0)), by simp⟩

end Projectivization

/-! ### standard Lean axioms Normalized & General-Position Approximation Products -/

namespace NumberField

section NormApproxProd

variable {K F ι : Type*} [Field K] [NumberField K] [Field F] [Algebra K F] [Fintype ι]
variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
variable (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
variable (L : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F))

/-- The `LinearMap.absNorm`-normalized $S$-adic approximation product of a tuple `x : ι → K`
relative to linear forms `L v.1 i` over `F` and absolute values `w v.1` on `F`. -/
noncomputable def normApproxProd (x : ι → K) : ℝ :=
  (∏ v ∈ Sinf,
    (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      (LinearMap.absNorm (w v.1) (L v.1 i) * ⨆ j, v (x j))) ^ v.mult) *
    ∏ v ∈ Sfin,
      ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
        (LinearMap.absNorm (w v.1) (L v.1 i) * ⨆ j, v (x j))

/-- Unfolding equation for `NumberField.normApproxProd`. -/
theorem normApproxProd_def (x : ι → K) :
    normApproxProd Sinf Sfin w L x =
      (∏ v ∈ Sinf,
        (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
          (LinearMap.absNorm (w v.1) (L v.1 i) * ⨆ j, v (x j))) ^ v.mult) *
        ∏ v ∈ Sfin,
          ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
            (LinearMap.absNorm (w v.1) (L v.1 i) * ⨆ j, v (x j)) := by
  rw [normApproxProd]

/-- Exact quotient relation between `NumberField.normApproxProd` and `NumberField.approxProd`. -/
theorem normApproxProd_eq_approxProd_div (x : ι → K) :
    normApproxProd Sinf Sfin w L x =
      approxProd Sinf Sfin w L x /
        ((∏ v ∈ Sinf, (∏ i, LinearMap.absNorm (w v.1) (L v.1 i)) ^ v.mult) *
          ∏ v ∈ Sfin, ∏ i, LinearMap.absNorm (w v.1) (L v.1 i)) := by
  simp only [normApproxProd_def, approxProd_def, div_mul_eq_div_div_swap, Finset.prod_div_distrib,
    div_pow, div_mul_div_comm]

/-- `NumberField.normApproxProd` is non-negative. -/
theorem normApproxProd_nonneg (x : ι → K) : 0 ≤ normApproxProd Sinf Sfin w L x := by
  rw [normApproxProd_eq_approxProd_div]
  exact div_nonneg (approxProd_nonneg x)
    (mul_nonneg (Finset.prod_nonneg fun v _ ↦
        pow_nonneg (Finset.prod_nonneg fun i _ ↦ LinearMap.absNorm_nonneg _ _) _)
      (Finset.prod_nonneg fun v _ ↦ Finset.prod_nonneg fun i _ ↦ LinearMap.absNorm_nonneg _ _))

/-- Over empty sets of infinite and finite places, `NumberField.normApproxProd` equals `1`. -/
@[simp]
theorem normApproxProd_empty (x : ι → K) : normApproxProd ∅ ∅ w L x = 1 := by
  simp [normApproxProd_def]

/-- Projective scale invariance of `NumberField.normApproxProd` when each `w v.1` lies over `v.1`.
-/
theorem normApproxProd_smul {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    {L : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F)}
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {c : K} (hc : c ≠ 0) (x : ι → K) :
    normApproxProd Sinf Sfin w L (c • x) = normApproxProd Sinf Sfin w L x := by
  rw [normApproxProd_eq_approxProd_div, normApproxProd_eq_approxProd_div,
    approxProd_smul hwInf hwFin hc]

end NormApproxProd

section GenPosApproxProd

variable {K F ι : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]
variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
variable (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
variable {IInf : InfinitePlace K → Type*} [∀ v, Fintype (IInf v)]
variable {IFin : FinitePlace K → Type*} [∀ v, Fintype (IFin v)]
variable (LInf : ∀ v, IInf v → Module.Dual F (ι → F)) (LFin : ∀ v, IFin v → Module.Dual F (ι → F))

/-- The general-position $S$-adic approximation product of `x : ι → K` over arbitrary finite
families of linear forms `LInf v` (`v ∈ Sinf`) and `LFin v` (`v ∈ Sfin`), truncated at `1`. -/
noncomputable def genPosApproxProd (x : ι → K) : ℝ :=
  (∏ v ∈ Sinf,
    (∏ i : IInf v, min 1 (w v.1 (LInf v i fun j ↦ algebraMap K F (x j)) /
      (LinearMap.absNorm (w v.1) (LInf v i) * ⨆ j, v (x j)))) ^ v.mult) *
    ∏ v ∈ Sfin,
      ∏ i : IFin v, min 1 (w v.1 (LFin v i fun j ↦ algebraMap K F (x j)) /
        (LinearMap.absNorm (w v.1) (LFin v i) * ⨆ j, v (x j)))

/-- Unfolding equation for `NumberField.genPosApproxProd`. -/
theorem genPosApproxProd_def (x : ι → K) :
    genPosApproxProd Sinf Sfin w LInf LFin x =
      (∏ v ∈ Sinf,
        (∏ i : IInf v, min 1 (w v.1 (LInf v i fun j ↦ algebraMap K F (x j)) /
          (LinearMap.absNorm (w v.1) (LInf v i) * ⨆ j, v (x j)))) ^ v.mult) *
        ∏ v ∈ Sfin,
          ∏ i : IFin v, min 1 (w v.1 (LFin v i fun j ↦ algebraMap K F (x j)) /
            (LinearMap.absNorm (w v.1) (LFin v i) * ⨆ j, v (x j))) := by
  rw [genPosApproxProd]

/-- Over empty sets of infinite and finite places, `NumberField.genPosApproxProd` equals `1`. -/
@[simp]
theorem genPosApproxProd_empty (x : ι → K) : genPosApproxProd ∅ ∅ w LInf LFin x = 1 := by
  simp [genPosApproxProd_def]

/-- `NumberField.genPosApproxProd` is non-negative. -/
theorem genPosApproxProd_nonneg (x : ι → K) : 0 ≤ genPosApproxProd Sinf Sfin w LInf LFin x := by
  rw [genPosApproxProd_def]
  have hfac {v : AbsoluteValue K ℝ} {φ : Module.Dual F (ι → F)} :
      0 ≤ min 1 (w v (φ fun j ↦ algebraMap K F (x j)) /
        (LinearMap.absNorm (w v) φ * ⨆ j, v (x j))) :=
    le_min zero_le_one (div_nonneg (apply_nonneg _ _)
      (mul_nonneg (LinearMap.absNorm_nonneg _ _) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)))
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Finset.prod_nonneg fun _ _ ↦ hfac) _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hfac)

/-- Projective scale invariance of `NumberField.genPosApproxProd` when each `w v.1` lies over
`v.1`. -/
theorem genPosApproxProd_smul {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {c : K} (hc : c ≠ 0) (x : ι → K) :
    genPosApproxProd Sinf Sfin w LInf LFin (c • x) = genPosApproxProd Sinf Sfin w LInf LFin x := by
  simp only [genPosApproxProd_def, InfinitePlace.coe_apply, FinitePlace.coe_apply]
  congr 1
  · refine Finset.prod_congr rfl fun v hv ↦ congrArg (· ^ v.mult) <|
      Finset.prod_congr rfl fun i _ ↦ congrArg (min 1) ?_
    have := hwInf v hv
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, apply_div_iSup_smul _ hc]
  · refine Finset.prod_congr rfl fun v hv ↦
      Finset.prod_congr rfl fun i _ ↦ congrArg (min 1) ?_
    have := hwFin v hv
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, apply_div_iSup_smul _ hc]

end GenPosApproxProd

/-! ### Bounded-Height Hyperplane Covering and Helper Lemmas -/

section HyperplaneHelpers

/-- Northcott hyperplane covering: for `2 ≤ Fintype.card ι` and any height bound `B : ℝ`, all
nonzero tuples `x : ι → K` with `Height.mulHeight x ≤ B` lie in the union of kernels of finitely
many nonzero `K`-linear forms. -/
theorem exists_finset_hyperplanes_covering_mulHeight_le {K ι : Type*} [Field K]
    [NumberField K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) (B : ℝ) :
    ∃ ℋ : Finset (Module.Dual K (ι → K)), (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ x : ι → K, x ≠ 0 → Height.mulHeight x ≤ B → ∃ φ ∈ ℋ, φ x = 0 := by
  classical
  have hfin : {p : Projectivization K (ι → K) | Projectivization.mulHeight p ≤ B}.Finite :=
    Northcott.finite_le B
  have hex : ∀ p : Projectivization K (ι → K),
      ∃ φ : Module.Dual K (ι → K), φ ≠ 0 ∧ p.MemHyperplane φ := fun p ↦ by
    have hne : Submodule.span K ({p.rep} : Set (ι → K)) ≠ ⊤ := fun htop ↦ by
      have hle : Module.finrank K (Submodule.span K ({p.rep} : Set (ι → K))) ≤ 1 := by
        simpa using finrank_span_le_card (R := K) ({p.rep} : Set (ι → K))
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hle; omega
    obtain ⟨φ, hφ, hle⟩ := Projectivization.exists_ne_zero_le_ker_of_ne_top hne
    exact ⟨φ, hφ, hle (Submodule.subset_span (Set.mem_singleton _))⟩
  choose φOf hφOf_ne hφOf_mem using hex
  refine ⟨hfin.toFinset.image φOf, fun φ hφ ↦ ?_, fun x hx hB ↦ ?_⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hφ; exact hφOf_ne p
  · set p := Projectivization.mk K x hx
    have hp : p ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (by simpa [p, Projectivization.mulHeight_mk hx] using hB)
    exact ⟨φOf p, Finset.mem_image_of_mem φOf hp,
      (Projectivization.memHyperplane_mk (φOf p) hx).mp (hφOf_mem p)⟩

private lemma projMulHeight_eq_rep {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    (p : Projectivization K (ι → K)) : Projectivization.mulHeight p = Height.mulHeight p.rep := by
  conv_lhs => rw [← p.mk_rep, Projectivization.mulHeight_mk p.rep_ne_zero]

private lemma mul_rpow_le_half_eps {C₀ H a ε : ℝ} (hH : 0 < H) (hε : 0 < ε)
    (hB : (max 1 C₀) ^ (2 / ε) < H) : C₀ * H ^ (-a - ε) ≤ H ^ (-a - ε / 2) := by
  have hC_pos : 0 < max 1 C₀ := zero_lt_one.trans_le (le_max_left 1 C₀)
  have hC₀_le : C₀ ≤ H ^ (ε / 2) := by
    have hr := Real.rpow_lt_rpow (by positivity : 0 ≤ (max 1 C₀) ^ (2 / ε)) hB (half_pos hε)
    rw [← Real.rpow_mul hC_pos.le, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one] at hr
    exact (le_max_right 1 C₀).trans hr.le
  calc C₀ * H ^ (-a - ε) ≤ H ^ (ε / 2) * H ^ (-a - ε) :=
        mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hH.le _)
    _ = H ^ (-a - ε / 2) := by rw [← Real.rpow_add hH]; congr 1; ring

end HyperplaneHelpers

/-! ### Normalized Hyperplane & Projective Schmidt Subspace Theorem -/

section HyperplaneSubspace

variable {K F ι : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]
  [Algebra.IsAlgebraic K F] [Fintype ι]

/-- **Normalized Hyperplane Schmidt Subspace Theorem**: let `K` be a number field, `F / K` an
algebraic extension, `2 ≤ Fintype.card ι`, and `Sinf`, `Sfin` finite sets of infinite and finite
places of `K` with extensions `w v.1` lying over `v.1` and linearly independent linear forms
`L v.1` over `F`. For every `ε > 0`, there exists a finite set `ℋ` of nonzero `K`-linear forms on
`K^ι` whose kernels contain every nonzero `x : ι → K` with
`normApproxProd Sinf Sfin w L x ≤ Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)`. -/
theorem schmidt_subspace_hyperplanes (hι : 2 ≤ Fintype.card ι)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℋ : Finset (Module.Dual K (ι → K)), (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ x : ι → K, x ≠ 0 →
        normApproxProd Sinf Sfin w L x ≤ Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ φ ∈ ℋ, φ x = 0 := by
  classical
  let D : ℝ :=
    (∏ v ∈ Sinf, (∏ i : ι, LinearMap.absNorm (w v.1) (L v.1 i)) ^ v.mult) *
      ∏ v ∈ Sfin, ∏ i : ι, LinearMap.absNorm (w v.1) (L v.1 i)
  have hD_pos : 0 < D :=
    mul_pos (Finset.prod_pos fun v hv ↦ pow_pos (Finset.prod_pos fun i _ ↦
        LinearMap.absNorm_pos_of_ne_zero _ ((hLInf v hv).ne_zero i)) _)
      (Finset.prod_pos fun v hv ↦ Finset.prod_pos fun i _ ↦
        LinearMap.absNorm_pos_of_ne_zero _ ((hLFin v hv).ne_zero i))
  let B : ℝ := (max 1 D) ^ (2 / ε)
  obtain ⟨ℋ_bdd, hℋ_bdd_ne, hℋ_bdd_cov⟩ :=
    exists_finset_hyperplanes_covering_mulHeight_le (K := K) (ι := ι) hι B
  obtain ⟨T, hT_prop, hT_cov⟩ := schmidt_subspace_theorem hι Sinf Sfin w hwInf hwFin L
    hLInf hLFin (half_pos hε)
  choose φT hφT_ne hφT_le using fun W : {W // W ∈ T} ↦
    Projectivization.exists_ne_zero_le_ker_of_ne_top (hT_prop W.1 W.2)
  refine ⟨ℋ_bdd ∪ Finset.univ.image φT, fun φ hφ ↦ ?_, fun x hx hnorm ↦ ?_⟩
  · rcases Finset.mem_union.mp hφ with h1 | h2
    · exact hℋ_bdd_ne φ h1
    · obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp h2; exact hφT_ne W
  · by_cases hH : Height.mulHeight x ≤ B
    · obtain ⟨φ, hφ, hφx⟩ := hℋ_bdd_cov x hx hH
      exact ⟨φ, Finset.mem_union_left _ hφ, hφx⟩
    push Not at hH
    rw [normApproxProd_eq_approxProd_div, div_le_iff₀ hD_pos, mul_comm] at hnorm
    obtain ⟨W, hWT, hxW⟩ := hT_cov x hx
      (hnorm.trans (mul_rpow_le_half_eps (Height.mulHeight_pos x) hε hH))
    exact ⟨φT ⟨W, hWT⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem φT (Finset.mem_univ _)),
      hφT_le ⟨W, hWT⟩ hxW⟩

/-- **Projective Hyperplane Schmidt Subspace Theorem**: projective-space formulation of
`NumberField.schmidt_subspace_hyperplanes` returning a finite set of nonzero `K`-linear forms
`φ` such that every solution `p : Projectivization K (ι → K)` satisfies `p.MemHyperplane φ`. -/
theorem schmidt_subspace_projectivization (hι : 2 ≤ Fintype.card ι)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℋ : Finset (Module.Dual K (ι → K)), (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ p : Projectivization K (ι → K),
        normApproxProd Sinf Sfin w L p.rep ≤
          Projectivization.mulHeight p ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  obtain ⟨ℋ, hℋ_ne, hℋ_cov⟩ := schmidt_subspace_hyperplanes hι Sinf Sfin w hwInf hwFin L
    hLInf hLFin hε
  exact ⟨ℋ, hℋ_ne, fun p hp ↦ hℋ_cov p.rep p.rep_ne_zero (projMulHeight_eq_rep p ▸ hp)⟩

end HyperplaneSubspace

end NumberField
