/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.Commutation
public import PaperLib.Algebra.Jordan.EuclideanSpectral.Eigenvalue
public import PaperLib.Analysis.Convex.StrictSchurNorm
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Strong Operator Commutation, Spectral Strict Convexity, and Baes's Subdifferential Formula

Spectral subdifferential calculus, strong operator commutation, and spectral strict convexity
on finite-dimensional Euclidean Jordan algebras `J` carrying `[IsCanonicalTraceInner J]`
(Baes 2007; Gowda 2019; Jeong–Sossa 2024; Lourenço–Takeda 2020):

1. **Eigenvalue additivity majorization**: `majorizedBy_eigvals_add`, showing that
   `eigvals (x + y)` is majorized by `eigvals x + eigvals y` for all `x, y : J`.
2. **Strong operator commutation (`StronglyOperatorCommute`)**: simultaneous diagonalization by a
   common ordered frame `F ∈ frames x ∩ frames y`, with full 3-way equivalence to
   `⟪x, y⟫_ℝ = ⟪eigvals x, eigvals y⟫_ℝ` and `eigvals (x + y) = eigvals x + eigvals y`.
3. **Permutation-invariant spectral convexity and strictly convex norms**:
   `IsPermInvariantFun`, exact equivalence between `ConvexOn ℝ Set.univ (f ∘ eigvals)` and
   `ConvexOn ℝ Set.univ f`, `StrictConvexOn ℝ Set.univ (f ∘ eigvals)` and
   `StrictConvexOn ℝ Set.univ f`, norm axioms, and
   `Convex.IsStrictlyConvexNorm (f ∘ eigvals) ↔ Convex.IsStrictlyConvexNorm f`.
4. **Baes's subdifferential formula and convex exactness**: for permutation-invariant convex `f`,
   `innerFrechetSubdiff`, `innerLimitingSubdiff`, `VariationalAnalysis.clarkeGradSubdiff`, and
   the global convex subdifferential coincide for `F := f ∘ eigvals` and equal
   `{v : J | StronglyOperatorCommute x v ∧ ∀ u, ⟪eigvals v, u - eigvals x⟫_ℝ ≤ f u - f x₀}`
   where `x₀ = eigvals x`.
5. **Eigenvalue strict monotonicity and transitivity**: subgradients of strictly convex spectral
   functions and strictly convex spectral norms preserve strict eigenvalue ordering, yielding
   transitivity of operator commutation across a strongly commuting monotone bridge
   (`operatorCommute_of_stronglyOperatorCommute_of_eigvals_mono`).
6. **Schatten $p$-norm and `[Nontrivial]` witnesses on `DiagJordan 2`**: `schattenNorm p`,
   strict convexity for `1 < p < ⊤`, failure at `p = 1` and `p = ⊤`, and separation witnesses
   for strong commutation, Baes's subdifferential formula, and non-transitivity.

## Main declarations

- `CommJordan.majorizedBy_eigvals_add`
- `CommJordan.StronglyOperatorCommute`, `CommJordan.stronglyOperatorCommute_def`,
  `CommJordan.stronglyOperatorCommute_iff`, `CommJordan.StronglyOperatorCommute.refl`,
  `CommJordan.StronglyOperatorCommute.symm`, `CommJordan.StronglyOperatorCommute.smul_nonneg`,
  `CommJordan.StronglyOperatorCommute.operatorCommute`,
  `CommJordan.StronglyOperatorCommute.inner_eq_inner_eigvals`,
  `CommJordan.StronglyOperatorCommute.eigvals_add_eq`,
  `CommJordan.stronglyOperatorCommute_iff_inner_eq_inner_eigvals`,
  `CommJordan.stronglyOperatorCommute_iff_eigvals_add_eq`
- `CommJordan.IsPermInvariantFun`, `CommJordan.isPermInvariantFun_def`,
  `CommJordan.isPermInvariantFun_iff`, `CommJordan.isWeaklySpectralFun_comp_eigvals`,
  `CommJordan.convexOn_comp_eigvals_iff`, `CommJordan.strictConvexOn_comp_eigvals_iff`,
  `CommJordan.forall_nonneg_comp_eigvals_iff`, `CommJordan.forall_pos_of_ne_zero_comp_eigvals_iff`,
  `CommJordan.forall_smul_comp_eigvals_iff`,
  `CommJordan.forall_add_le_comp_eigvals_iff_of_smul_nonneg`,
  `CommJordan.isStrictlyConvexNorm_comp_eigvals_iff`
- `CommJordan.innerFrechetSubdiff_comp_eigvals_eq_convexSubdiff`,
  `CommJordan.innerLimitingSubdiff_comp_eigvals_eq_convexSubdiff`,
  `CommJordan.clarkeGradSubdiff_comp_eigvals_eq_convexSubdiff`,
  `CommJordan.mem_convexSubdiff_comp_eigvals_iff`,
  `CommJordan.mem_innerLimitingSubdiff_comp_eigvals_iff`,
  `CommJordan.mem_clarkeGradSubdiff_comp_eigvals_iff`
- `CommJordan.eigvals_strict_mono_of_strictConvexOn`,
  `CommJordan.eigvals_strict_mono_of_isStrictlyConvexNorm`,
  `CommJordan.eigvals_strict_mono_of_strictConvexOn_clarke`,
  `CommJordan.eigvals_strict_mono_of_isStrictlyConvexNorm_clarke`,
  `CommJordan.operatorCommute_of_stronglyOperatorCommute_of_eigvals_mono`
- `CommJordan.schattenNorm`, `CommJordan.schattenNorm_def`, `CommJordan.schattenNorm_two`,
  `CommJordan.isWeaklySpectralFun_schattenNorm`, `CommJordan.isStrictlyConvexNorm_schattenNorm`,
  `CommJordan.not_isStrictlyConvexNorm_schattenNorm_one`
- `CommJordan.DiagJordan.exists_stronglyOperatorCommute_diagJordanTwo`,
  `CommJordan.DiagJordan.exists_operatorCommute_not_stronglyOperatorCommute_diagJordanTwo`,
  `CommJordan.DiagJordan.exists_schattenNorm_one_non_strict_diagJordanTwo`,
  `CommJordan.DiagJordan.exists_baes_subdiff_separation_diagJordanTwo`,
  `CommJordan.DiagJordan.exists_stronglyOperatorCommute_nonTransitive_diagJordanTwo`,
  `CommJordan.DiagJordan.exists_active_witness_transitivity_diagJordanTwo`
-/

@[expose] public section

open Filter Function
open scoped InnerProductSpace BigOperators Topology ENNReal

namespace CommJordan

/-! ### 1. Eigenvalue additivity majorization and strong operator commutation -/

section StrongCommutation

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Two elements `x, y : J` *strongly operator commute* if they share a common ordered Jordan
frame `F` in `frames x ∩ frames y`. -/
def StronglyOperatorCommute (x y : J) : Prop :=
  ∃ F : JordanFrame J (jordanRank J), F ∈ frames x ∧ F ∈ frames y

/-- Definitional unfolding of `StronglyOperatorCommute`. -/
theorem stronglyOperatorCommute_def (x y : J) :
    StronglyOperatorCommute x y ↔
      ∃ F : JordanFrame J (jordanRank J), F ∈ frames x ∧ F ∈ frames y := Iff.rfl

/-- Logical characterization of `StronglyOperatorCommute`. -/
@[grind =]
theorem stronglyOperatorCommute_iff {x y : J} :
    StronglyOperatorCommute x y ↔
      ∃ F : JordanFrame J (jordanRank J), F ∈ frames x ∧ F ∈ frames y := Iff.rfl

/-- Symmetry of `StronglyOperatorCommute`. -/
theorem StronglyOperatorCommute.symm {x y : J} (h : StronglyOperatorCommute x y) :
    StronglyOperatorCommute y x :=
  let ⟨F, hx, hy⟩ := h; ⟨F, hy, hx⟩

/-- Strong operator commutation implies operator commutation. -/
theorem StronglyOperatorCommute.operatorCommute {x y : J} (h : StronglyOperatorCommute x y) :
    OperatorCommute x y := by
  obtain ⟨F, hx, hy⟩ := h
  rw [operatorCommute_iff_exists_common_jordanFrame]
  exact ⟨F, (diag x F).ofLp, (diag y F).ofLp, (mem_frames_iff.mp hx).1, (mem_frames_iff.mp hy).1⟩

/-- Scaling the left argument by a nonnegative scalar preserves `StronglyOperatorCommute`. -/
theorem StronglyOperatorCommute.smul_nonneg {x y : J} {a : ℝ} (ha : 0 ≤ a)
    (h : StronglyOperatorCommute x y) : StronglyOperatorCommute (a • x) y := by
  obtain ⟨F, hx, hy⟩ := h
  rw [mem_frames_iff] at hx
  refine ⟨F, mem_frames_iff.mpr ⟨?_, fun i j hij ↦ ?_⟩, hy⟩
  · rw [diag_smul, Diag_smul, ← hx.1]
  · simp only [diag_smul, PiLp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hx.2 hij) ha

section CanonicalInnerStrongCommutation

variable [IsCanonicalTraceInner J]

/-- **Eigenvalue additivity majorization**: for all `x, y : J`, the ordered eigenvalue vector
`eigvals (x + y)` is majorized by `eigvals x + eigvals y`. -/
theorem majorizedBy_eigvals_add (x y : J) :
    TauCeti.MajorizedBy (eigvals (x + y)).ofLp (eigvals x + eigvals y).ofLp := by
  let F := (frames_nonempty (x + y)).choose
  have hF : F ∈ frames (x + y) := (frames_nonempty (x + y)).choose_spec
  have hxy : (eigvals (x + y)).ofLp = (diag x F).ofLp + (diag y F).ofLp := by
    rw [eigvals_eq_diag_of_mem_frames hF, diag_add]
    rfl
  rw [hxy]
  exact TauCeti.MajorizedBy.add_of_antitone (eigvals_antitone x) (eigvals_antitone y)
    (diag_majorizedBy_eigvals x F) (diag_majorizedBy_eigvals y F)

/-- Reflexivity of `StronglyOperatorCommute` under `IsCanonicalTraceInner J`. -/
theorem StronglyOperatorCommute.refl (x : J) : StronglyOperatorCommute x x :=
  let ⟨F, hF⟩ := frames_nonempty x
  ⟨F, hF, hF⟩

/-- Every element strongly operator commutes with the multiplicative identity `1`. -/
theorem StronglyOperatorCommute.one_left (x : J) : StronglyOperatorCommute 1 x := by
  obtain ⟨F, hF⟩ := frames_nonempty x
  have hdiag : diag (1 : J) F = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
    ext i
    rw [diag_apply, ← norm_sq_of_isIdempotentElem (F.idem_isIdempotent i),
      norm_eq_one_of_isPrimitiveIdempotent (F.isPrimitive i), one_pow]
  refine ⟨F, mem_frames_iff.mpr ⟨?_, fun i j _ ↦ ?_⟩, hF⟩
  · rw [hdiag, Diag_def]
    simpa only [one_smul] using F.sum_eq_one.symm
  · rw [hdiag]

/-- Every element strongly operator commutes with `1` on the right. -/
theorem StronglyOperatorCommute.one_right (x : J) : StronglyOperatorCommute x 1 :=
  (StronglyOperatorCommute.one_left x).symm

/-- Strongly commuting elements achieve equality in the Fan–Theobald–von Neumann inequality. -/
theorem StronglyOperatorCommute.inner_eq_inner_eigvals {x y : J}
    (h : StronglyOperatorCommute x y) : ⟪x, y⟫_ℝ = ⟪eigvals x, eigvals y⟫_ℝ := by
  obtain ⟨F, hx, hy⟩ := h
  rw [eigvals_eq_diag_of_mem_frames hx, eigvals_eq_diag_of_mem_frames hy]
  conv_lhs => rw [(mem_frames_iff.mp hx).1]
  rw [real_inner_comm, inner_Diag_eq_inner_diag, real_inner_comm]

/-- Strongly commuting elements satisfy eigenvalue additivity
`eigvals (x + y) = eigvals x + eigvals y`. -/
theorem StronglyOperatorCommute.eigvals_add_eq {x y : J} (h : StronglyOperatorCommute x y) :
    eigvals (x + y) = eigvals x + eigvals y := by
  obtain ⟨F, hx, hy⟩ := h
  have hx' := mem_frames_iff.mp hx
  have hy' := mem_frames_iff.mp hy
  have hxy : F ∈ frames (x + y) := by
    refine mem_frames_iff.mpr ⟨?_, fun i j hij ↦ ?_⟩
    · rw [diag_add, Diag_add, ← hx'.1, ← hy'.1]
    · simp only [diag_add, WithLp.ofLp_add, Pi.add_apply]
      exact add_le_add (hx'.2 hij) (hy'.2 hij)
  rw [eigvals_eq_diag_of_mem_frames hxy, eigvals_eq_diag_of_mem_frames hx,
    eigvals_eq_diag_of_mem_frames hy, diag_add]

private lemma operatorCommute_of_inner_eq_inner_eigvals {x y : J}
    (hinner : ⟪x, y⟫_ℝ = ⟪eigvals x, eigvals y⟫_ℝ) : OperatorCommute x y := by
  rw [operatorCommute_iff_inner_jordanInnerDerivation_eq_zero]
  intro u v
  let φ : ℝ → ℝ := fun t ↦ ⟪expInnerDeriv u v t x, y⟫_ℝ
  have hmax : IsLocalMax φ 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change ⟪expInnerDeriv u v t x, y⟫_ℝ ≤ ⟪expInnerDeriv u v 0 x, y⟫_ℝ
    rw [expInnerDeriv_zero, JordanAut.one_apply, hinner]
    have heig : eigvals (expInnerDeriv u v t x) = eigvals x :=
      eigvals_map_of_jordanAut (expInnerDeriv u v t).toLinearEquiv
        (expInnerDeriv u v t).map_one (expInnerDeriv u v t).map_mul x
    rw [← heig]
    exact inner_le_inner_eigvals (expInnerDeriv u v t x) y
  have hderiv : HasDerivAt φ
      ⟪y, (TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) x⟫_ℝ 0 := by
    have hcomp := (innerSL ℝ y).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expInnerDeriv u v x)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Function.comp_apply, innerSL_apply_apply]
    exact real_inner_comm y _
  exact IsLocalMax.hasDerivAt_eq_zero hmax hderiv

private lemma inner_swap_gt_of_lt_of_gt {r : ℕ} {u v : EuclideanSpace ℝ (Fin r)} {i j : Fin r}
    (hu : u.ofLp j < u.ofLp i) (hv : v.ofLp i < v.ofLp j) :
    ⟪u, v⟫_ℝ < ⟪u, WithLp.toLp 2 (v.ofLp ∘ Equiv.swap i j)⟫_ℝ := by
  have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hu
  let v' : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (v.ofLp ∘ Equiv.swap i j)
  have hdiff : ⟪u, v'⟫_ℝ - ⟪u, v⟫_ℝ =
      ∑ k : Fin r, u.ofLp k * (v'.ofLp k - v.ofLp k) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hrest : ∀ k ∈ Finset.univ, k ≠ i → k ≠ j →
      u.ofLp k * (v'.ofLp k - v.ofLp k) = 0 := fun k _ hki hkj ↦ by
    simp [v', Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.sum_eq_zero (fun k hk ↦ hrest k (Finset.mem_univ k)
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1),
    add_zero] at hdiff
  have hprod : 0 < (u.ofLp i - u.ofLp j) * (v.ofLp j - v.ofLp i) :=
    mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)
  have hcalc : u.ofLp i * (v'.ofLp i - v.ofLp i) + u.ofLp j * (v'.ofLp j - v.ofLp j) =
      (u.ofLp i - u.ofLp j) * (v.ofLp j - v.ofLp i) := by
    simp only [v', Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  linarith

/-- **Inner-product characterization of strong operator commutation**:
`StronglyOperatorCommute x y` holds if and only if `⟪x, y⟫_ℝ = ⟪eigvals x, eigvals y⟫_ℝ`. -/
theorem stronglyOperatorCommute_iff_inner_eq_inner_eigvals {x y : J} :
    StronglyOperatorCommute x y ↔ ⟪x, y⟫_ℝ = ⟪eigvals x, eigvals y⟫_ℝ := by
  refine ⟨StronglyOperatorCommute.inner_eq_inner_eigvals, fun hinner ↦ ?_⟩
  have hcomm := operatorCommute_of_inner_eq_inner_eigvals hinner
  obtain ⟨F₀, hF₀⟩ := commonFrames_nonempty_iff.mpr hcomm
  let a : Fin (jordanRank J) → ℝ := (diag x F₀).ofLp
  let b : Fin (jordanRank J) → ℝ := (diag y F₀).ofLp
  let p : Fin (jordanRank J) → ℝ ×ₗ ℝ := fun i ↦ toLex (a i, b i)
  let σ : Equiv.Perm (Fin (jordanRank J)) := Tuple.sortDesc p
  let F : JordanFrame J (jordanRank J) := F₀.reindex σ
  let u : EuclideanSpace ℝ (Fin (jordanRank J)) := WithLp.toLp 2 (a ∘ σ)
  let v : EuclideanSpace ℝ (Fin (jordanRank J)) := WithLp.toLp 2 (b ∘ σ)
  have hx_F : x = Diag u F := by
    rw [(mem_frames_iff.mp (mem_commonFrames_iff.mp hF₀).1).1, Diag_def, Diag_def]
    exact (Equiv.sum_comp σ fun i ↦ a i • F₀.idem i).symm
  have hy_F : y = Diag v F := by
    rw [(mem_commonFrames_iff.mp hF₀).2, Diag_def, Diag_def]
    exact (Equiv.sum_comp σ fun i ↦ b i • F₀.idem i).symm
  have hdx : diag x F = u := by rw [hx_F, diag_Diag]
  have hdy : diag y F = v := by rw [hy_F, diag_Diag]
  have hp_anti : Antitone (p ∘ σ) := Tuple.antitone_sortDesc p
  have hu_anti : Antitone u.ofLp := fun i j hij ↦ by
    rcases Prod.Lex.toLex_le_toLex.mp (hp_anti hij) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hFx : F ∈ frames x := mem_frames_iff.mpr ⟨hdx ▸ hx_F, hdx ▸ hu_anti⟩
  have hv_anti : Antitone v.ofLp := fun i j hij ↦ by
    by_contra! hlt
    have hlex := Prod.Lex.toLex_le_toLex.mp (hp_anti hij)
    have hult : u.ofLp j < u.ofLp i := by
      rcases hlex with h | ⟨_, hle⟩
      · exact h
      · exact False.elim (hlt.not_ge hle)
    let v' : EuclideanSpace ℝ (Fin (jordanRank J)) := WithLp.toLp 2 (v.ofLp ∘ Equiv.swap i j)
    let y' : J := Diag v' F
    have heig_y' : eigvals y' = eigvals y := by
      dsimp only [y']
      rw [eigvals_Diag, eigvals_eq_decSort_diag_of_eq_Diag (hdy ▸ hy_F), hdy]
      congr 1
      exact TauCeti.decSort_comp_perm v.ofLp (Equiv.swap i j)
    have hle_inner : ⟪u, v'⟫_ℝ ≤ ⟪u, v⟫_ℝ := by
      have h1 : ⟪u, v'⟫_ℝ = ⟪x, y'⟫_ℝ := by rw [hx_F, inner_Diag_eq]
      have h2 : ⟪x, y'⟫_ℝ ≤ ⟪eigvals x, eigvals y'⟫_ℝ := inner_le_inner_eigvals x y'
      have h3 : ⟪eigvals x, eigvals y⟫_ℝ = ⟪u, v⟫_ℝ := by
        rw [← hinner, hx_F, hy_F, inner_Diag_eq]
      linarith [heig_y' ▸ h2]
    exact (inner_swap_gt_of_lt_of_gt hult hlt).not_ge hle_inner
  have hFy : F ∈ frames y := mem_frames_iff.mpr ⟨hdy ▸ hy_F, hdy ▸ hv_anti⟩
  exact ⟨F, hFx, hFy⟩

/-- **Eigenvalue-additivity characterization of strong operator commutation**:
`StronglyOperatorCommute x y` holds if and only if `eigvals (x + y) = eigvals x + eigvals y`. -/
theorem stronglyOperatorCommute_iff_eigvals_add_eq {x y : J} :
    StronglyOperatorCommute x y ↔ eigvals (x + y) = eigvals x + eigvals y := by
  refine ⟨StronglyOperatorCommute.eigvals_add_eq, fun hadd ↦ ?_⟩
  rw [stronglyOperatorCommute_iff_inner_eq_inner_eigvals]
  have hsq : ‖x + y‖ ^ 2 = ‖eigvals x + eigvals y‖ ^ 2 := by
    rw [← norm_eigvals (x + y), hadd]
  rw [norm_add_sq_real, norm_add_sq_real, norm_eigvals, norm_eigvals] at hsq
  linarith

end CanonicalInnerStrongCommutation

end StrongCommutation

/-! ### 2. Permutation invariance, spectral convexity, and strictly convex norms -/

section SpectralConvexAndNorm

/-- A function `f : EuclideanSpace ℝ (Fin r) → α` is *permutation invariant* if
`f (WithLp.toLp 2 (u.ofLp ∘ σ)) = f u` for all permutations `σ : Equiv.Perm (Fin r)` and `u`. -/
def IsPermInvariantFun {r : ℕ} {α : Type*} (f : EuclideanSpace ℝ (Fin r) → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (u : EuclideanSpace ℝ (Fin r)),
    f (WithLp.toLp 2 (u.ofLp ∘ σ)) = f u

/-- Definitional unfolding of `IsPermInvariantFun`. -/
theorem isPermInvariantFun_def {r : ℕ} {α : Type*} (f : EuclideanSpace ℝ (Fin r) → α) :
    IsPermInvariantFun f ↔
      ∀ (σ : Equiv.Perm (Fin r)) (u : EuclideanSpace ℝ (Fin r)),
        f (WithLp.toLp 2 (u.ofLp ∘ σ)) = f u := Iff.rfl

/-- Characterization of `IsPermInvariantFun`. -/
@[grind =]
theorem isPermInvariantFun_iff {r : ℕ} {α : Type*} {f : EuclideanSpace ℝ (Fin r) → α} :
    IsPermInvariantFun f ↔
      ∀ (σ : Equiv.Perm (Fin r)) (u : EuclideanSpace ℝ (Fin r)),
        f (WithLp.toLp 2 (u.ofLp ∘ σ)) = f u := Iff.rfl

/-- Permutation invariance implies invariance under `TauCeti.decSort`. -/
theorem IsPermInvariantFun.apply_decSort {r : ℕ} {α : Type*} {f : EuclideanSpace ℝ (Fin r) → α}
    (hf : IsPermInvariantFun f) (u : EuclideanSpace ℝ (Fin r)) :
    f (WithLp.toLp 2 (TauCeti.decSort u.ofLp)) = f u := by
  rw [show TauCeti.decSort u.ofLp = u.ofLp ∘ Tuple.sortDesc u.ofLp from
    TauCeti.decSort_eq_comp_sortDesc u.ofLp]
  exact hf (Tuple.sortDesc u.ofLp) u

/-- Weak Schur–Ostrowski inequality on `EuclideanSpace ℝ (Fin r)` for permutation-invariant
convex functions. -/
theorem IsPermInvariantFun.apply_le_of_majorizedBy {r : ℕ} {f : EuclideanSpace ℝ (Fin r) → ℝ}
    (hf : IsPermInvariantFun f) (hf_conv : ConvexOn ℝ Set.univ f)
    {u v : EuclideanSpace ℝ (Fin r)} (huv : TauCeti.MajorizedBy u.ofLp v.ofLp) :
    f u ≤ f v := by
  let e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  have hconv : ConvexOn ℝ Set.univ (f ∘ e) := hf_conv.comp_linearMap e.toLinearMap
  have hperm : ∀ (σ : Equiv.Perm (Fin r)) (w : Fin r → ℝ), (f ∘ e) (w ∘ σ) = (f ∘ e) w :=
    fun σ w ↦ hf σ (e w)
  exact Convex.convexOn_decSort_le_of_majorizedBy hperm hconv huv

/-- Strict Schur–Ostrowski inequality on `EuclideanSpace ℝ (Fin r)` for permutation-invariant
strictly convex functions. -/
theorem IsPermInvariantFun.apply_lt_of_majorizedBy {r : ℕ} {f : EuclideanSpace ℝ (Fin r) → ℝ}
    (hf : IsPermInvariantFun f) (hf_sconv : StrictConvexOn ℝ Set.univ f)
    {u v : EuclideanSpace ℝ (Fin r)} (huv : TauCeti.MajorizedBy u.ofLp v.ofLp)
    (hne : TauCeti.decSort u.ofLp ≠ TauCeti.decSort v.ofLp) :
    f u < f v := by
  let e : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  have hsconv : StrictConvexOn ℝ Set.univ (f ∘ e) :=
    ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦
      hf_sconv.2 (Set.mem_univ _) (Set.mem_univ _) (e.injective.ne hxy) ha hb hab⟩
  have hperm : ∀ (σ : Equiv.Perm (Fin r)) (w : Fin r → ℝ), (f ∘ e) (w ∘ σ) = (f ∘ e) w :=
    fun σ w ↦ hf σ (e w)
  exact Convex.strictConvexOn_decSort_lt_of_majorizedBy hperm hsconv huv hne

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]

/-- Any function factoring through `eigvals` is weakly spectral. -/
theorem isWeaklySpectralFun_comp_eigvals {α : Type*}
    (f : EuclideanSpace ℝ (Fin (jordanRank J)) → α) :
    IsWeaklySpectralFun (fun x : J ↦ f (eigvals x)) := fun A x ↦
  congrArg f (eigvals_map_of_jordanAut A.toLinearEquiv A.map_one A.map_mul x)

/-- Evaluating `f ∘ eigvals` on `Diag u F` recovers `f u` when `f` is permutation invariant. -/
theorem IsPermInvariantFun.apply_eigvals_Diag {α : Type*}
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → α} (hf : IsPermInvariantFun f)
    (u : EuclideanSpace ℝ (Fin (jordanRank J))) (F : JordanFrame J (jordanRank J)) :
    f (eigvals (Diag u F)) = f u := by
  rw [eigvals_Diag, hf.apply_decSort]

/-- For permutation-invariant `f`, `f (eigvals (-x)) = f (-eigvals x)`. -/
theorem IsPermInvariantFun.apply_eigvals_neg {α : Type*}
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → α} (hf : IsPermInvariantFun f) (x : J) :
    f (eigvals (-x)) = f (-eigvals x) := by
  rw [eigvals_neg]
  exact hf Fin.revPerm (-eigvals x)

/-- For permutation-invariant `f` and any `c : ℝ`, `f (eigvals (c • x)) = f (c • eigvals x)`. -/
theorem IsPermInvariantFun.apply_eigvals_smul {α : Type*}
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → α} (hf : IsPermInvariantFun f) (c : ℝ) (x : J) :
    f (eigvals (c • x)) = f (c • eigvals x) := by
  rcases le_or_gt 0 c with hc | hc
  · rw [eigvals_smul_nonneg hc]
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc.le
    rw [show c • x = (-c) • (-x) by rw [neg_smul, smul_neg, neg_neg], eigvals_smul_nonneg hc',
      eigvals_neg]
    have hEq : (-c) • WithLp.toLp 2 (fun i ↦ -(eigvals x).ofLp i.rev) =
        WithLp.toLp 2 ((c • eigvals x).ofLp ∘ Fin.revPerm) := by
      ext i
      simp [Fin.revPerm]
    rw [hEq, hf Fin.revPerm]

/-- **Spectral convexity equivalence**: for permutation-invariant `f`, `f ∘ eigvals` is convex on
`J` if and only if `f` is convex on `EuclideanSpace ℝ (Fin (jordanRank J))`. -/
theorem convexOn_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ} (hf : IsPermInvariantFun f) :
    ConvexOn ℝ Set.univ (fun x : J ↦ f (eigvals x)) ↔ ConvexOn ℝ Set.univ f := by
  constructor
  · intro hF
    obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hineq := hF.2 (Set.mem_univ (Diag u F)) (Set.mem_univ (Diag v F)) ha hb hab
    simp only [smul_eq_mul] at hineq ⊢
    rw [← Diag_smul, ← Diag_smul, ← Diag_add, hf.apply_eigvals_Diag, hf.apply_eigvals_Diag,
      hf.apply_eigvals_Diag] at hineq
    exact hineq
  · intro hf_conv
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hmaj : TauCeti.MajorizedBy (eigvals (a • x + b • y)).ofLp
        (a • eigvals x + b • eigvals y).ofLp := by
      rw [← eigvals_smul_nonneg ha x, ← eigvals_smul_nonneg hb y]
      exact majorizedBy_eigvals_add (a • x) (b • y)
    calc f (eigvals (a • x + b • y))
        ≤ f (a • eigvals x + b • eigvals y) := hf.apply_le_of_majorizedBy hf_conv hmaj
      _ ≤ a * f (eigvals x) + b * f (eigvals y) :=
          hf_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- **Spectral strict convexity equivalence**: for permutation-invariant `f`, `f ∘ eigvals` is
strictly convex on `J` if and only if `f` is strictly convex on
`EuclideanSpace ℝ (Fin (jordanRank J))`. -/
theorem strictConvexOn_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ} (hf : IsPermInvariantFun f) :
    StrictConvexOn ℝ Set.univ (fun x : J ↦ f (eigvals x)) ↔ StrictConvexOn ℝ Set.univ f := by
  constructor
  · intro hF
    obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
    refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    have hDiag_ne : Diag u F ≠ Diag v F := fun h ↦
      huv (by simpa only [diag_Diag] using congrArg (fun z ↦ diag z F) h)
    have hlt := hF.2 (Set.mem_univ (Diag u F)) (Set.mem_univ (Diag v F)) hDiag_ne ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    rw [← Diag_smul, ← Diag_smul, ← Diag_add, hf.apply_eigvals_Diag, hf.apply_eigvals_Diag,
      hf.apply_eigvals_Diag] at hlt
    exact hlt
  · intro hf_sconv
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hmaj : TauCeti.MajorizedBy (eigvals (a • x + b • y)).ofLp
        (a • eigvals x + b • eigvals y).ofLp := by
      rw [← eigvals_smul_nonneg ha.le x, ← eigvals_smul_nonneg hb.le y]
      exact majorizedBy_eigvals_add (a • x) (b • y)
    rcases ne_or_eq (eigvals x) (eigvals y) with heig_ne | heig_eq
    · calc f (eigvals (a • x + b • y))
          ≤ f (a • eigvals x + b • eigvals y) := hf.apply_le_of_majorizedBy hf_sconv.convexOn hmaj
        _ < a * f (eigvals x) + b * f (eigvals y) :=
            hf_sconv.2 (Set.mem_univ _) (Set.mem_univ _) heig_ne ha hb hab
    · have hnot_scomm : ¬ StronglyOperatorCommute (a • x) (b • y) := by
        intro hsc
        have hsc' : StronglyOperatorCommute x y := by
          have h1 := hsc.smul_nonneg (inv_nonneg.mpr ha.le)
          have h2 := h1.symm.smul_nonneg (inv_nonneg.mpr hb.le)
          rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul,
            smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h2
          exact h2.symm
        obtain ⟨F, hFx, hFy⟩ := hsc'
        apply hxy
        calc x = Diag (diag x F) F := (mem_frames_iff.mp hFx).1
          _ = Diag (eigvals x) F := by rw [eigvals_eq_diag_of_mem_frames hFx]
          _ = Diag (eigvals y) F := by rw [heig_eq]
          _ = Diag (diag y F) F := by rw [eigvals_eq_diag_of_mem_frames hFy]
          _ = y := (mem_frames_iff.mp hFy).1.symm
      have hne_vec : eigvals (a • x + b • y) ≠ a • eigvals x + b • eigvals y := by
        intro heq
        apply hnot_scomm
        rw [stronglyOperatorCommute_iff_eigvals_add_eq, eigvals_smul_nonneg ha.le,
          eigvals_smul_nonneg hb.le]
        exact heq
      have hanti_rhs : Antitone (a • eigvals x + b • eigvals y).ofLp :=
        ((eigvals_antitone x).const_mul ha.le).add ((eigvals_antitone y).const_mul hb.le)
      have hne_dec : TauCeti.decSort (eigvals (a • x + b • y)).ofLp ≠
          TauCeti.decSort (a • eigvals x + b • eigvals y).ofLp := by
        rw [TauCeti.decSort_eq_self_of_antitone (eigvals_antitone _),
          TauCeti.decSort_eq_self_of_antitone hanti_rhs]
        exact fun h ↦ hne_vec (WithLp.ofLp_injective 2 h)
      have hlt := hf.apply_lt_of_majorizedBy hf_sconv hmaj hne_dec
      have hcomb : a • eigvals x + b • eigvals y = eigvals x := by
        rw [← heig_eq, ← add_smul, hab, one_smul]
      rw [hcomb] at hlt
      calc f (eigvals (a • x + b • y))
          < f (eigvals x) := hlt
        _ = a * f (eigvals x) + b * f (eigvals y) := by rw [← heig_eq, ← add_mul, hab, one_mul]

/-- Nonnegativity equivalence between `f ∘ eigvals` and `f`. -/
theorem forall_nonneg_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ} (hf : IsPermInvariantFun f) :
    (∀ x : J, 0 ≤ f (eigvals x)) ↔ ∀ u : EuclideanSpace ℝ (Fin (jordanRank J)), 0 ≤ f u := by
  refine ⟨fun h u ↦ ?_, fun h x ↦ h (eigvals x)⟩
  obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
  simpa only [hf.apply_eigvals_Diag] using h (Diag u F)

/-- Definiteness equivalence between `f ∘ eigvals` and `f`. -/
theorem forall_eq_zero_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ} (hf : IsPermInvariantFun f) :
    (∀ x : J, f (eigvals x) = 0 → x = 0) ↔
      ∀ u : EuclideanSpace ℝ (Fin (jordanRank J)), f u = 0 → u = 0 := by
  constructor
  · intro h u hu
    obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
    have hz : Diag u F = 0 := h (Diag u F) (by simpa only [hf.apply_eigvals_Diag] using hu)
    simpa only [diag_Diag, diag_zero] using congrArg (fun z ↦ diag z F) hz
  · intro h x hx
    have heig : eigvals x = 0 := h (eigvals x) hx
    exact norm_eq_zero.mp (by rw [← norm_eigvals, heig, norm_zero])

/-- Strict positivity away from zero equivalence between `f ∘ eigvals` and `f`. -/
theorem forall_pos_of_ne_zero_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ} (hf : IsPermInvariantFun f) :
    (∀ x : J, x ≠ 0 → 0 < f (eigvals x)) ↔
      ∀ u : EuclideanSpace ℝ (Fin (jordanRank J)), u ≠ 0 → 0 < f u := by
  constructor
  · intro h u hu
    obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
    have hne : Diag u F ≠ 0 := fun h0 ↦ hu (by
      simpa only [diag_Diag, diag_zero] using congrArg (fun z ↦ diag z F) h0)
    simpa only [hf.apply_eigvals_Diag] using h (Diag u F) hne
  · intro h x hx
    have heig : eigvals x ≠ 0 := fun h0 ↦ hx (norm_eq_zero.mp (by
      rw [← norm_eigvals, h0, norm_zero]))
    exact h (eigvals x) heig

/-- Absolute homogeneity equivalence between `f ∘ eigvals` and `f`. -/
theorem forall_smul_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ} (hf : IsPermInvariantFun f) :
    (∀ (c : ℝ) (x : J), f (eigvals (c • x)) = |c| * f (eigvals x)) ↔
      ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin (jordanRank J))), f (c • u) = |c| * f u := by
  constructor
  · intro h c u
    obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
    have hc := h c (Diag u F)
    rw [← Diag_smul, hf.apply_eigvals_Diag, hf.apply_eigvals_Diag] at hc
    exact hc
  · intro h c x
    rw [hf.apply_eigvals_smul]
    exact h c (eigvals x)

/-- Triangle-inequality equivalence between `f ∘ eigvals` and `f` under nonnegative homogeneity. -/
theorem forall_add_le_comp_eigvals_iff_of_smul_nonneg
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ} (hf : IsPermInvariantFun f)
    (hsmul : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin (jordanRank J))),
      0 ≤ c → f (c • u) = c * f u) :
    (∀ x y : J, f (eigvals (x + y)) ≤ f (eigvals x) + f (eigvals y)) ↔
      ∀ u v : EuclideanSpace ℝ (Fin (jordanRank J)), f (u + v) ≤ f u + f v := by
  constructor
  · intro h u v
    obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
    have htri := h (Diag u F) (Diag v F)
    rw [← Diag_add, hf.apply_eigvals_Diag, hf.apply_eigvals_Diag, hf.apply_eigvals_Diag] at htri
    exact htri
  · intro htri x y
    have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ by
      simp only [smul_eq_mul]
      calc f (a • u + b • v) ≤ f (a • u) + f (b • v) := htri _ _
        _ = a * f u + b * f v := by rw [hsmul a u ha, hsmul b v hb]⟩
    calc f (eigvals (x + y)) ≤ f (eigvals x + eigvals y) :=
          hf.apply_le_of_majorizedBy hf_conv (majorizedBy_eigvals_add x y)
      _ ≤ f (eigvals x) + f (eigvals y) := htri _ _

/-- **Spectral strictly convex norm equivalence**: for permutation-invariant `f`, `f ∘ eigvals` is a
strictly convex norm on `J` if and only if `f` is a strictly convex norm on
`EuclideanSpace ℝ (Fin (jordanRank J))`. -/
theorem isStrictlyConvexNorm_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ} (hf : IsPermInvariantFun f) :
    Convex.IsStrictlyConvexNorm (fun x : J ↦ f (eigvals x)) ↔ Convex.IsStrictlyConvexNorm f := by
  constructor
  · intro hF
    obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
    refine Convex.isStrictlyConvexNorm_iff.mpr
      ⟨(forall_nonneg_comp_eigvals_iff hf).mp hF.nonneg,
        (forall_eq_zero_comp_eigvals_iff hf).mp hF.2.1,
        (forall_smul_comp_eigvals_iff hf).mp hF.map_smul,
        (forall_add_le_comp_eigvals_iff_of_smul_nonneg hf fun c u hc ↦ by
          rw [(forall_smul_comp_eigvals_iff hf).mp hF.map_smul, abs_of_nonneg hc]).mp hF.add_le,
        fun u v hu hv huv ↦ ?_⟩
    have hDiag_ne : Diag u F ≠ Diag v F := fun h ↦
      huv (by simpa only [diag_Diag] using congrArg (fun z ↦ diag z F) h)
    have hx1 : f (eigvals (Diag u F)) = 1 := by rwa [hf.apply_eigvals_Diag]
    have hy1 : f (eigvals (Diag v F)) = 1 := by rwa [hf.apply_eigvals_Diag]
    have hlt := hF.add_lt_two hx1 hy1 hDiag_ne
    rwa [← Diag_add, hf.apply_eigvals_Diag] at hlt
  · intro hN
    refine Convex.isStrictlyConvexNorm_iff.mpr
      ⟨(forall_nonneg_comp_eigvals_iff hf).mpr hN.nonneg,
        (forall_eq_zero_comp_eigvals_iff hf).mpr hN.2.1,
        (forall_smul_comp_eigvals_iff hf).mpr hN.map_smul,
        (forall_add_le_comp_eigvals_iff_of_smul_nonneg hf
          (fun c u hc ↦ hN.map_smul_of_nonneg hc u)).mpr hN.add_le,
        fun x y hx1 hy1 hxy ↦ ?_⟩
    rcases ne_or_eq (eigvals x) (eigvals y) with heig_ne | heig_eq
    · calc f (eigvals (x + y))
          ≤ f (eigvals x + eigvals y) :=
            hf.apply_le_of_majorizedBy hN.convexOn (majorizedBy_eigvals_add x y)
        _ < 2 := hN.add_lt_two hx1 hy1 heig_ne
    · have hnot_scomm : ¬ StronglyOperatorCommute x y := by
        rintro ⟨F, hFx, hFy⟩
        apply hxy
        calc x = Diag (diag x F) F := (mem_frames_iff.mp hFx).1
          _ = Diag (eigvals x) F := by rw [eigvals_eq_diag_of_mem_frames hFx]
          _ = Diag (eigvals y) F := by rw [heig_eq]
          _ = Diag (diag y F) F := by rw [eigvals_eq_diag_of_mem_frames hFy]
          _ = y := (mem_frames_iff.mp hFy).1.symm
      have hne_vec : eigvals (x + y) ≠ eigvals x + eigvals y := fun heq ↦
        hnot_scomm (stronglyOperatorCommute_iff_eigvals_add_eq.mpr heq)
      have hanti_rhs : Antitone (eigvals x + eigvals y).ofLp :=
        (eigvals_antitone x).add (eigvals_antitone y)
      have hne_dec : TauCeti.decSort (eigvals (x + y)).ofLp ≠
          TauCeti.decSort (eigvals x + eigvals y).ofLp := by
        rw [TauCeti.decSort_eq_self_of_antitone (eigvals_antitone _),
          TauCeti.decSort_eq_self_of_antitone hanti_rhs]
        exact fun h ↦ hne_vec (WithLp.ofLp_injective 2 h)
      let e : (Fin (jordanRank J) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (jordanRank J)) :=
        (WithLp.linearEquiv 2 ℝ (Fin (jordanRank J) → ℝ)).symm
      have hN' : Convex.IsStrictlyConvexNorm (f ∘ e) := e.isStrictlyConvexNorm_comp hN
      have hperm : ∀ (σ : Equiv.Perm (Fin (jordanRank J))) (w : Fin (jordanRank J) → ℝ),
          (f ∘ e) (w ∘ σ) = (f ∘ e) w := fun σ w ↦ hf σ (e w)
      have hlt : f (eigvals (x + y)) < f (eigvals x + eigvals y) :=
        hN'.lt_of_majorizedBy hperm (majorizedBy_eigvals_add x y) hne_dec
      have h2 : f (eigvals x + eigvals y) = 2 := by
        rw [← heig_eq, show eigvals x + eigvals x = (2 : ℝ) • eigvals x by module,
          hN.map_smul_of_nonneg (by norm_num), hx1, mul_one]
      exact h2 ▸ hlt

end SpectralConvexAndNorm

/-! ### 3. Baes's subdifferential formula and convex subdifferential exactness -/

section BaesSubdifferential

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]

private lemma clarkeGradSubdiff_eq_innerFrechetSubdiff_of_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (g z : EReal)) x =
      {v : H | ∀ z : H, ⟪v, z - x⟫_ℝ ≤ g z - g x} := by
  have hepi : Convex ℝ {p : H × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using hg.convex_epigraph
  ext v
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hepi,
    TauCeti.mem_subdifferential_coe_iff]
  simp only [VariationalAnalysis.evalPairing_apply, Set.mem_ofPred_eq, innerSL_apply_apply]
  refine forall_congr' fun z ↦ ?_
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma innerLimitingSubdiff_eq_convexSubdiff_of_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g z : EReal)) x =
      {v : H | ∀ z : H, ⟪v, z - x⟫_ℝ ≤ g z - g x} := by
  have hcont : ContinuousAt g x := hg.locallyLipschitz.continuous.continuousAt
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt g x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg hcont
  refine Set.Subset.antisymm ?_ ?_
  · intro v hv
    have hv_clarke : v ∈ VariationalAnalysis.clarkeGradSubdiff g x := by
      rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip]
      exact subset_convexHull ℝ _ hv
    have hcg := VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hg hcont
    rw [hcg] at hv_clarke
    exact fun z ↦ by linarith [hv_clarke z]
  · intro v hv
    apply VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff
    rw [clarkeGradSubdiff_eq_innerFrechetSubdiff_of_convexOn hg x]
    exact hv

/-- For permutation-invariant convex `f`, the primal Fréchet subdifferential of `f ∘ eigvals`
at `x` equals the global convex subdifferential
`{v : J | ∀ z : J, ⟪v, z - x⟫_ℝ ≤ f (eigvals z) - f (eigvals x)}`. -/
theorem innerFrechetSubdiff_comp_eigvals_eq_convexSubdiff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hf_conv : ConvexOn ℝ Set.univ f) (x : J) :
    VariationalAnalysis.innerFrechetSubdiff (fun z : J ↦ (f (eigvals z) : EReal)) x =
      {v : J | ∀ z : J, ⟪v, z - x⟫_ℝ ≤ f (eigvals z) - f (eigvals x)} :=
  clarkeGradSubdiff_eq_innerFrechetSubdiff_of_convexOn
    ((convexOn_comp_eigvals_iff hf).mpr hf_conv) x

/-- For permutation-invariant convex `f`, the primal Mordukhovich limiting subdifferential of
`f ∘ eigvals` at `x` equals the global convex subdifferential. -/
theorem innerLimitingSubdiff_comp_eigvals_eq_convexSubdiff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hf_conv : ConvexOn ℝ Set.univ f) (x : J) :
    VariationalAnalysis.innerLimitingSubdiff (fun z : J ↦ (f (eigvals z) : EReal)) x =
      {v : J | ∀ z : J, ⟪v, z - x⟫_ℝ ≤ f (eigvals z) - f (eigvals x)} :=
  innerLimitingSubdiff_eq_convexSubdiff_of_convexOn
    ((convexOn_comp_eigvals_iff hf).mpr hf_conv) x

/-- For permutation-invariant convex `f`, the Clarke generalized gradient of `f ∘ eigvals` at `x`
equals the global convex subdifferential. -/
theorem clarkeGradSubdiff_comp_eigvals_eq_convexSubdiff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hf_conv : ConvexOn ℝ Set.univ f) (x : J) :
    VariationalAnalysis.clarkeGradSubdiff (fun z : J ↦ f (eigvals z)) x =
      {v : J | ∀ z : J, ⟪v, z - x⟫_ℝ ≤ f (eigvals z) - f (eigvals x)} := by
  have hF := (convexOn_comp_eigvals_iff hf).mpr hf_conv
  have hcont : ContinuousAt (fun z : J ↦ f (eigvals z)) x :=
    hF.locallyLipschitz.continuous.continuousAt
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hF hcont]
  ext v
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h z ↦ by linarith [h z], fun h z ↦ by linarith [h z]⟩

/-- **Baes's subdifferential formula (convex subdifferential form)**: for permutation-invariant
`f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ`, `v` belongs to the global convex subdifferential
of `f ∘ eigvals` at `x` if and only if `StronglyOperatorCommute x v` and `eigvals v` belongs to
the global convex subdifferential of `f` at `eigvals x`. -/
theorem mem_convexSubdiff_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) {x v : J} :
    (∀ z : J, ⟪v, z - x⟫_ℝ ≤ f (eigvals z) - f (eigvals x)) ↔
      StronglyOperatorCommute x v ∧
        ∀ u : EuclideanSpace ℝ (Fin (jordanRank J)),
          ⟪eigvals v, u - eigvals x⟫_ℝ ≤ f u - f (eigvals x) := by
  constructor
  · intro hv
    obtain ⟨F, hFv⟩ := frames_nonempty v
    have hdiag_v : diag v F = eigvals v := (eigvals_eq_diag_of_mem_frames hFv).symm
    have hinner_ge : ⟪eigvals v, eigvals x⟫_ℝ ≤ ⟪v, x⟫_ℝ := by
      let z₁ : J := Diag (eigvals x) F
      have heig_z₁ : eigvals z₁ = eigvals x := by
        dsimp only [z₁]
        rw [eigvals_Diag]
        ext i
        exact congrFun (TauCeti.decSort_eq_self_of_antitone (eigvals_antitone x)) i
      have hvz₁ : ⟪v, z₁⟫_ℝ = ⟪eigvals v, eigvals x⟫_ℝ := by
        dsimp only [z₁]
        rw [inner_Diag_eq_inner_diag, hdiag_v]
      have hz₁ := hv z₁
      rw [heig_z₁, sub_self, inner_sub_right, hvz₁] at hz₁
      linarith
    have hinner_vx : ⟪v, x⟫_ℝ = ⟪eigvals v, eigvals x⟫_ℝ :=
      le_antisymm (inner_le_inner_eigvals v x) hinner_ge
    have hinner_eq : ⟪x, v⟫_ℝ = ⟪eigvals x, eigvals v⟫_ℝ := by
      rw [real_inner_comm v x, real_inner_comm (eigvals v) (eigvals x)]
      exact hinner_vx
    refine ⟨stronglyOperatorCommute_iff_inner_eq_inner_eigvals.mpr hinner_eq, fun u ↦ ?_⟩
    let z₂ : J := Diag u F
    have hvz₂ : ⟪v, z₂⟫_ℝ = ⟪eigvals v, u⟫_ℝ := by
      dsimp only [z₂]
      rw [inner_Diag_eq_inner_diag, hdiag_v]
    have hz₂ := hv z₂
    rw [inner_sub_right, hvz₂, hinner_vx, ← inner_sub_right, hf.apply_eigvals_Diag] at hz₂
    exact hz₂
  · rintro ⟨hcomm, hsub⟩ z
    have hinner_vx : ⟪v, x⟫_ℝ = ⟪eigvals v, eigvals x⟫_ℝ := by
      rw [real_inner_comm x v, hcomm.inner_eq_inner_eigvals, real_inner_comm (eigvals x)]
    have hle := inner_le_inner_eigvals v z
    have hsub_z := hsub (eigvals z)
    rw [inner_sub_right] at hsub_z ⊢
    rw [hinner_vx]
    linarith

/-- **Baes's subdifferential formula (Fréchet subdifferential form)**. -/
theorem mem_innerFrechetSubdiff_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hf_conv : ConvexOn ℝ Set.univ f) {x v : J} :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z : J ↦ (f (eigvals z) : EReal)) x ↔
      StronglyOperatorCommute x v ∧
        ∀ u : EuclideanSpace ℝ (Fin (jordanRank J)),
          ⟪eigvals v, u - eigvals x⟫_ℝ ≤ f u - f (eigvals x) := by
  rw [innerFrechetSubdiff_comp_eigvals_eq_convexSubdiff hf hf_conv x]
  exact mem_convexSubdiff_comp_eigvals_iff hf

/-- **Baes's subdifferential formula (Mordukhovich limiting subdifferential form)**. -/
theorem mem_innerLimitingSubdiff_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hf_conv : ConvexOn ℝ Set.univ f) {x v : J} :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z : J ↦ (f (eigvals z) : EReal)) x ↔
      StronglyOperatorCommute x v ∧
        ∀ u : EuclideanSpace ℝ (Fin (jordanRank J)),
          ⟪eigvals v, u - eigvals x⟫_ℝ ≤ f u - f (eigvals x) := by
  rw [innerLimitingSubdiff_comp_eigvals_eq_convexSubdiff hf hf_conv x]
  exact mem_convexSubdiff_comp_eigvals_iff hf

/-- **Baes's subdifferential formula (Clarke generalized gradient form)**. -/
theorem mem_clarkeGradSubdiff_comp_eigvals_iff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hf_conv : ConvexOn ℝ Set.univ f) {x v : J} :
    v ∈ VariationalAnalysis.clarkeGradSubdiff (fun z : J ↦ f (eigvals z)) x ↔
      StronglyOperatorCommute x v ∧
        ∀ u : EuclideanSpace ℝ (Fin (jordanRank J)),
          ⟪eigvals v, u - eigvals x⟫_ℝ ≤ f u - f (eigvals x) := by
  rw [clarkeGradSubdiff_comp_eigvals_eq_convexSubdiff hf hf_conv x]
  exact mem_convexSubdiff_comp_eigvals_iff hf

/-- Equivalent form of Baes's formula expressing the eigenvalue condition via
`VariationalAnalysis.clarkeGradSubdiff f (eigvals x)`. -/
theorem mem_clarkeGradSubdiff_comp_eigvals_iff_mem_clarkeGradSubdiff
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hf_conv : ConvexOn ℝ Set.univ f) {x v : J} :
    v ∈ VariationalAnalysis.clarkeGradSubdiff (fun z : J ↦ f (eigvals z)) x ↔
      StronglyOperatorCommute x v ∧
        eigvals v ∈ VariationalAnalysis.clarkeGradSubdiff f (eigvals x) := by
  rw [mem_clarkeGradSubdiff_comp_eigvals_iff hf hf_conv,
    VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf_conv
      hf_conv.locallyLipschitz.continuous.continuousAt]
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ forall_congr' fun u ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end BaesSubdifferential

/-! ### 4. Eigenvalue strict monotonicity and operator-commutation transitivity -/

section MonotonicityAndTransitivity

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]

private lemma eigvals_lt_of_midpoint_lt {x v : J} {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    {i j : Fin (jordanRank J)} (hij_lt : (eigvals x).ofLp j < (eigvals x).ofLp i)
    (hsub : ∀ u : EuclideanSpace ℝ (Fin (jordanRank J)),
      ⟪eigvals v, u - eigvals x⟫_ℝ ≤ f u - f (eigvals x))
    (hmid : f ((1 / 2 : ℝ) • WithLp.toLp 2 ((eigvals x).ofLp ∘ Equiv.swap i j) +
      (1 / 2 : ℝ) • eigvals x) < f (eigvals x)) :
    (eigvals v).ofLp j < (eigvals v).ofLp i := by
  let u : EuclideanSpace ℝ (Fin (jordanRank J)) :=
    WithLp.toLp 2 ((eigvals x).ofLp ∘ Equiv.swap i j)
  let w : EuclideanSpace ℝ (Fin (jordanRank J)) := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • eigvals x
  have hw_sub : w - eigvals x = (1 / 2 : ℝ) • (u - eigvals x) := by
    dsimp only [w]
    module
  have hinner_neg : ⟪eigvals v, u - eigvals x⟫_ℝ < 0 := by
    have hw := hsub w
    rw [hw_sub, real_inner_smul_right] at hw
    linarith
  have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij_lt
  have hsum : ⟪eigvals v, u - eigvals x⟫_ℝ =
      -((eigvals x).ofLp i - (eigvals x).ofLp j) *
        ((eigvals v).ofLp i - (eigvals v).ofLp j) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hrest : ∀ k ∈ Finset.univ, k ≠ i → k ≠ j →
        (u - eigvals x).ofLp k * (eigvals v).ofLp k = 0 := fun k _ hki hkj ↦ by
      simp [u, Equiv.swap_apply_of_ne_of_ne hki hkj]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.sum_eq_zero (fun k hk ↦ hrest k (Finset.mem_univ k)
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1),
      add_zero]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, u, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hpos : 0 < ((eigvals x).ofLp i - (eigvals x).ofLp j) *
      ((eigvals v).ofLp i - (eigvals v).ofLp j) := by linarith
  have hdiff_v : 0 < (eigvals v).ofLp i - (eigvals v).ofLp j :=
    pos_of_mul_pos_right hpos (sub_pos.mpr hij_lt).le
  linarith

/-- **Eigenvalue strict monotonicity for strictly convex spectral functions**: if `f` is
permutation invariant and strictly convex on `EuclideanSpace ℝ (Fin (jordanRank J))`, and
`v ∈ innerLimitingSubdiff (fun z ↦ (f (eigvals z) : EReal)) x`, then
`(eigvals x).ofLp j < (eigvals x).ofLp i` implies `(eigvals v).ofLp j < (eigvals v).ofLp i`. -/
theorem eigvals_strict_mono_of_strictConvexOn
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hf_sconv : StrictConvexOn ℝ Set.univ f)
    {x v : J}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z : J ↦ (f (eigvals z) : EReal)) x)
    {i j : Fin (jordanRank J)} (hij_lt : (eigvals x).ofLp j < (eigvals x).ofLp i) :
    (eigvals v).ofLp j < (eigvals v).ofLp i := by
  have hsub := ((mem_innerLimitingSubdiff_comp_eigvals_iff hf hf_sconv.convexOn).mp hv).2
  let u : EuclideanSpace ℝ (Fin (jordanRank J)) :=
    WithLp.toLp 2 ((eigvals x).ofLp ∘ Equiv.swap i j)
  have hu_ne : u ≠ eigvals x := fun h ↦ by
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin (jordanRank J)) ↦ w.ofLp i) h
    simp only [u, Function.comp_apply, Equiv.swap_apply_left] at hi
    linarith
  have hmid : f ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • eigvals x) < f (eigvals x) := by
    have hlt := hf_sconv.2 (Set.mem_univ u) (Set.mem_univ (eigvals x)) hu_ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, u] at hlt ⊢
    rw [hf (Equiv.swap i j) (eigvals x)] at hlt
    linarith
  exact eigvals_lt_of_midpoint_lt hij_lt hsub hmid

/-- **Eigenvalue strict monotonicity for strictly convex spectral norms**: if `f` is a
permutation-invariant strictly convex norm on `EuclideanSpace ℝ (Fin (jordanRank J))`, and
`v ∈ innerLimitingSubdiff (fun z ↦ (f (eigvals z) : EReal)) x`, then
`(eigvals x).ofLp j < (eigvals x).ofLp i` implies `(eigvals v).ofLp j < (eigvals v).ofLp i`. -/
theorem eigvals_strict_mono_of_isStrictlyConvexNorm
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hN : Convex.IsStrictlyConvexNorm f)
    {x v : J}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z : J ↦ (f (eigvals z) : EReal)) x)
    {i j : Fin (jordanRank J)} (hij_lt : (eigvals x).ofLp j < (eigvals x).ofLp i) :
    (eigvals v).ofLp j < (eigvals v).ofLp i := by
  have hsub := ((mem_innerLimitingSubdiff_comp_eigvals_iff hf hN.convexOn).mp hv).2
  let u : EuclideanSpace ℝ (Fin (jordanRank J)) :=
    WithLp.toLp 2 ((eigvals x).ofLp ∘ Equiv.swap i j)
  have hu_ne : u ≠ eigvals x := fun h ↦ by
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin (jordanRank J)) ↦ w.ofLp i) h
    simp only [u, Function.comp_apply, Equiv.swap_apply_left] at hi
    linarith
  have heq_norm : f u = f (eigvals x) := hf (Equiv.swap i j) (eigvals x)
  have hsum_lt : f (u + eigvals x) < 2 * f (eigvals x) :=
    heq_norm ▸ hN.add_lt_two_mul_of_eq_of_ne heq_norm hu_ne
  have hmid : f ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • eigvals x) < f (eigvals x) := by
    rw [← smul_add, hN.map_smul_of_nonneg (by norm_num)]
    linarith
  exact eigvals_lt_of_midpoint_lt hij_lt hsub hmid

/-- **Eigenvalue strict monotonicity (Clarke generalized gradient form)** for strictly convex
spectral functions. -/
theorem eigvals_strict_mono_of_strictConvexOn_clarke
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hf_sconv : StrictConvexOn ℝ Set.univ f) {x v : J}
    (hv : v ∈ VariationalAnalysis.clarkeGradSubdiff (fun z : J ↦ f (eigvals z)) x)
    {i j : Fin (jordanRank J)} (hij_lt : (eigvals x).ofLp j < (eigvals x).ofLp i) :
    (eigvals v).ofLp j < (eigvals v).ofLp i := by
  rw [clarkeGradSubdiff_comp_eigvals_eq_convexSubdiff hf hf_sconv.convexOn x,
    ← innerLimitingSubdiff_comp_eigvals_eq_convexSubdiff hf hf_sconv.convexOn x] at hv
  exact eigvals_strict_mono_of_strictConvexOn hf hf_sconv hv hij_lt

/-- **Eigenvalue strict monotonicity (Clarke generalized gradient form)** for strictly convex
spectral norms. -/
theorem eigvals_strict_mono_of_isStrictlyConvexNorm_clarke
    {f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ}
    (hf : IsPermInvariantFun f) (hN : Convex.IsStrictlyConvexNorm f) {x v : J}
    (hv : v ∈ VariationalAnalysis.clarkeGradSubdiff (fun z : J ↦ f (eigvals z)) x)
    {i j : Fin (jordanRank J)} (hij_lt : (eigvals x).ofLp j < (eigvals x).ofLp i) :
    (eigvals v).ofLp j < (eigvals v).ofLp i := by
  rw [clarkeGradSubdiff_comp_eigvals_eq_convexSubdiff hf hN.convexOn x,
    ← innerLimitingSubdiff_comp_eigvals_eq_convexSubdiff hf hN.convexOn x] at hv
  exact eigvals_strict_mono_of_isStrictlyConvexNorm hf hN hv hij_lt

/-- **Transitivity of operator commutation across a strongly commuting monotone bridge**:
if `StronglyOperatorCommute a b`, `OperatorCommute b c`, and strict eigenvalue order of `a` is
preserved by `b`, then `OperatorCommute a c`. -/
theorem operatorCommute_of_stronglyOperatorCommute_of_eigvals_mono {a b c : J}
    (hab : StronglyOperatorCommute a b) (hbc : OperatorCommute b c)
    (hmono : ∀ i j : Fin (jordanRank J),
      (eigvals a).ofLp j < (eigvals a).ofLp i → (eigvals b).ofLp j < (eigvals b).ofLp i) :
    OperatorCommute a c := by
  classical
  obtain ⟨F, hFa, hFb⟩ := hab
  obtain ⟨F', hF'⟩ := commonFrames_nonempty_iff.mpr hbc
  have hF'b : F' ∈ frames b := (mem_commonFrames_iff.mp hF').1
  have hcF' : c = Diag (diag c F') F' := (mem_commonFrames_iff.mp hF').2
  have heq_a_of_b : ∀ i j : Fin (jordanRank J),
      (eigvals b).ofLp i = (eigvals b).ofLp j → (eigvals a).ofLp i = (eigvals a).ofLp j := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (lt_irrefl _ ((heq ▸ hmono j i hlt)))
    · exact (lt_irrefl _ ((heq ▸ hmono i j hgt)))
  let S : Finset ℝ := Finset.univ.image (eigvals b).ofLp
  have hblock_eq : ∀ β ∈ S,
      ∑ i ∈ Finset.univ with (eigvals b).ofLp i = β, (eigvals a).ofLp i • F.idem i =
        ∑ i ∈ Finset.univ with (eigvals b).ofLp i = β, (eigvals a).ofLp i • F'.idem i := by
    intro β hβ
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hβ
    have hfilt : (Finset.univ.filter fun i : Fin (jordanRank J) ↦
        (eigvals b).ofLp i = (eigvals b).ofLp q) = eigvalBlock b q := by
      ext i; simp [mem_eigvalBlock_iff]
    rw [hfilt]
    have hlhs : ∑ i ∈ eigvalBlock b q, (eigvals a).ofLp i • F.idem i =
        (eigvals a).ofLp q • ∑ i ∈ eigvalBlock b q, F.idem i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [heq_a_of_b i q (mem_eigvalBlock_iff.mp hi)]
    have hrhs : ∑ i ∈ eigvalBlock b q, (eigvals a).ofLp i • F'.idem i =
        (eigvals a).ofLp q • ∑ i ∈ eigvalBlock b q, F'.idem i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [heq_a_of_b i q (mem_eigvalBlock_iff.mp hi)]
    rw [hlhs, hrhs, ← spectralIdem_eq_sum_of_mem_frames hFb q,
      ← spectralIdem_eq_sum_of_mem_frames hF'b q]
  have ha_F' : a = ∑ i, (eigvals a).ofLp i • F'.idem i := by
    calc a = Diag (diag a F) F := (mem_frames_iff.mp hFa).1
      _ = ∑ i, (eigvals a).ofLp i • F.idem i := by
          rw [eigvals_eq_diag_of_mem_frames hFa, Diag_def]
      _ = ∑ β ∈ S, ∑ i ∈ Finset.univ with (eigvals b).ofLp i = β,
            (eigvals a).ofLp i • F.idem i :=
          (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
            (g := (eigvals b).ofLp)
            (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
            (fun i ↦ (eigvals a).ofLp i • F.idem i)).symm
      _ = ∑ β ∈ S, ∑ i ∈ Finset.univ with (eigvals b).ofLp i = β,
            (eigvals a).ofLp i • F'.idem i := Finset.sum_congr rfl hblock_eq
      _ = ∑ i, (eigvals a).ofLp i • F'.idem i :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
            (g := (eigvals b).ofLp)
            (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
            (fun i ↦ (eigvals a).ofLp i • F'.idem i)
  rw [operatorCommute_iff_exists_common_jordanFrame]
  exact ⟨F', (eigvals a).ofLp, (diag c F').ofLp, ha_F',
    by conv_lhs => rw [hcF', Diag_def]⟩

end MonotonicityAndTransitivity

/-! ### 5. Schatten p-norm -/

section SchattenNorm

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]

/-- The **Schatten `p`-norm** on a finite-dimensional Euclidean Jordan algebra `J`, defined as the
`ℓᵖ` norm of the ordered eigenvalue vector `eigvals x`. -/
noncomputable def schattenNorm (p : ℝ≥0∞) (x : J) : ℝ :=
  ‖WithLp.toLp p (eigvals x).ofLp‖

/-- Definitional unfolding of `schattenNorm`. -/
theorem schattenNorm_def (p : ℝ≥0∞) (x : J) :
    schattenNorm p x = ‖WithLp.toLp p (eigvals x).ofLp‖ := rfl

/-- Evaluation of `schattenNorm 2` coincides with the canonical trace norm `‖x‖`. -/
@[simp, grind =]
theorem schattenNorm_two (x : J) : schattenNorm 2 x = ‖x‖ := by
  rw [schattenNorm_def]
  change ‖eigvals x‖ = ‖x‖
  exact norm_eigvals x

/-- Evaluation of `schattenNorm 1` equals the sum of absolute eigenvalues. -/
theorem schattenNorm_one_eq_sum_abs_eigvals (x : J) :
    schattenNorm 1 x = ∑ i, |(eigvals x).ofLp i| := by
  rw [schattenNorm_def, PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]

/-- `schattenNorm p 0 = 0` for all `p : ℝ≥0∞`. -/
@[simp]
theorem schattenNorm_zero (p : ℝ≥0∞) : schattenNorm p (0 : J) = 0 := by
  rw [schattenNorm_def, eigvals_zero]
  change ‖WithLp.toLp p (0 : Fin (jordanRank J) → ℝ)‖ = 0
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]; simp
  · rw [PiLp.norm_eq_ciSup]; simp
  · rw [PiLp.norm_eq_sum hp]; simp [hp.ne']

/-- For every `p : ℝ≥0∞`, `schattenNorm p` is weakly spectral. -/
theorem isWeaklySpectralFun_schattenNorm (p : ℝ≥0∞) :
    IsWeaklySpectralFun (schattenNorm (J := J) p) := fun A x ↦ by
  rw [schattenNorm_def, schattenNorm_def,
    show A x = A.toLinearEquiv x from rfl,
    eigvals_map_of_jordanAut A.toLinearEquiv A.map_one A.map_mul x]

/-- For every `1 ≤ p`, `schattenNorm p` is convex on `J`. -/
theorem convexOn_schattenNorm {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (schattenNorm (J := J) p) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ := fun u ↦ ‖WithLp.toLp p u.ofLp‖
  have hf_perm : IsPermInvariantFun f := fun σ u ↦ Convex.norm_toLp_comp_perm p σ u.ofLp
  let e : EuclideanSpace ℝ (Fin (jordanRank J)) →ₗ[ℝ]
      PiLp p (fun _ : Fin (jordanRank J) ↦ ℝ) :=
    (WithLp.linearEquiv p ℝ (Fin (jordanRank J) → ℝ)).symm.toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin (jordanRank J) → ℝ)).toLinearMap
  have hf_conv : ConvexOn ℝ Set.univ f :=
    (convexOn_univ_norm (E := PiLp p (fun _ : Fin (jordanRank J) ↦ ℝ))).comp_linearMap e
  exact (convexOn_comp_eigvals_iff hf_perm).mpr hf_conv

/-- For `1 < p < ⊤`, `schattenNorm p` is a strictly convex norm on `J`. -/
theorem isStrictlyConvexNorm_schattenNorm {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Convex.IsStrictlyConvexNorm (schattenNorm (J := J) p) := by
  let f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ := fun u ↦ ‖WithLp.toLp p u.ofLp‖
  have hf_perm : IsPermInvariantFun f := fun σ u ↦ Convex.norm_toLp_comp_perm p σ u.ofLp
  have hf_norm : Convex.IsStrictlyConvexNorm f :=
    (WithLp.linearEquiv 2 ℝ (Fin (jordanRank J) → ℝ)).isStrictlyConvexNorm_comp
      (Convex.isStrictlyConvexNorm_norm_toLp hp hp_top)
  exact (isStrictlyConvexNorm_comp_eigvals_iff hf_perm).mpr hf_norm

/-- Whenever `2 ≤ jordanRank J`, the Schatten `1`-norm is NOT a strictly convex norm. -/
theorem not_isStrictlyConvexNorm_schattenNorm_one (hcard : 2 ≤ jordanRank J) :
    ¬ Convex.IsStrictlyConvexNorm (schattenNorm (J := J) 1) := by
  let f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ := fun u ↦ ‖WithLp.toLp 1 u.ofLp‖
  have hf_perm : IsPermInvariantFun f := fun σ u ↦ Convex.norm_toLp_comp_perm 1 σ u.ofLp
  let e : EuclideanSpace ℝ (Fin (jordanRank J)) ≃ₗ[ℝ]
      PiLp 1 (fun _ : Fin (jordanRank J) ↦ ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin (jordanRank J) → ℝ)).trans
      (WithLp.linearEquiv 1 ℝ (Fin (jordanRank J) → ℝ)).symm
  have hnot : ¬ Convex.IsStrictlyConvexNorm f := by
    intro hf_norm
    have hpi : Convex.IsStrictlyConvexNorm
        (fun x : PiLp 1 (fun _ : Fin (jordanRank J) ↦ ℝ) ↦ ‖x‖) :=
      (e.isStrictlyConvexNorm_comp_iff).mp hf_norm
    exact Convex.not_isStrictlyConvexNorm_norm_piLp_one
      (ι := Fin (jordanRank J)) (by simpa using hcard) hpi
  rw [show (schattenNorm (J := J) 1) = fun x : J ↦ f (eigvals x) from rfl,
    isStrictlyConvexNorm_comp_eigvals_iff hf_perm]
  exact hnot

/-- Whenever `2 ≤ jordanRank J`, the Schatten `∞`-norm is NOT a strictly convex norm. -/
theorem not_isStrictlyConvexNorm_schattenNorm_top (hcard : 2 ≤ jordanRank J) :
    ¬ Convex.IsStrictlyConvexNorm (schattenNorm (J := J) ⊤) := by
  let f : EuclideanSpace ℝ (Fin (jordanRank J)) → ℝ := fun u ↦ ‖WithLp.toLp ⊤ u.ofLp‖
  have hf_perm : IsPermInvariantFun f := fun σ u ↦ Convex.norm_toLp_comp_perm ⊤ σ u.ofLp
  let e : EuclideanSpace ℝ (Fin (jordanRank J)) ≃ₗ[ℝ]
      PiLp ⊤ (fun _ : Fin (jordanRank J) ↦ ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin (jordanRank J) → ℝ)).trans
      (WithLp.linearEquiv ⊤ ℝ (Fin (jordanRank J) → ℝ)).symm
  have hnot : ¬ Convex.IsStrictlyConvexNorm f := by
    intro hf_norm
    have hpi : Convex.IsStrictlyConvexNorm
        (fun x : PiLp ⊤ (fun _ : Fin (jordanRank J) ↦ ℝ) ↦ ‖x‖) :=
      (e.isStrictlyConvexNorm_comp_iff).mp hf_norm
    exact Convex.not_isStrictlyConvexNorm_norm_piLp_top
      (ι := Fin (jordanRank J)) (by simpa using hcard) hpi
  rw [show (schattenNorm (J := J) ⊤) = fun x : J ↦ f (eigvals x) from rfl,
    isStrictlyConvexNorm_comp_eigvals_iff hf_perm]
  exact hnot

end SchattenNorm

/-! ### 6. Concrete `[Nontrivial]` witnesses on `DiagJordan 2` -/

section ConcreteWitnesses

namespace DiagJordan

private lemma diagJordan2_cast_frame_mem {a b : ℝ} (hab : b ≤ a) :
    let x : DiagJordan 2 := ⟨WithLp.toLp 2 ![a, b]⟩
    let h2 := jordanRank_diagJordan 2
    let F : JordanFrame (DiagJordan 2) (jordanRank (DiagJordan 2)) :=
      { idem := fun i ↦ basisIdem (Fin.cast h2 i)
        isPrimitive := fun i ↦ isPrimitiveIdempotent_basisIdem _
        orthogonal := fun _ _ hij ↦ (stdFrame 2).orthogonal (by simpa using hij)
        sum_eq_one := (Equiv.sum_comp (finCongr h2) (stdFrame 2).idem).trans
          (stdFrame 2).sum_eq_one }
    F ∈ frames x := by
  intro x h2 F
  let u : EuclideanSpace ℝ (Fin (jordanRank (DiagJordan 2))) :=
    WithLp.toLp 2 fun i ↦ x.toLp.ofLp (Fin.cast h2 i)
  have hx : x = Diag u F := DiagJordan.ext (by
    ext k
    have hsum : ∀ (s : Finset (Fin (jordanRank (DiagJordan 2))))
        (f : Fin (jordanRank (DiagJordan 2)) → DiagJordan 2),
        (∑ i ∈ s, f i).toLp.ofLp k = ∑ i ∈ s, (f i).toLp.ofLp k := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [Diag_def, hsum, Finset.sum_eq_single (Fin.cast h2.symm k)]
    · simp [u, F]
    · intro i _ hik
      have hne : k ≠ Fin.cast h2 i := fun h ↦ hik (by rw [h]; ext; simp)
      simp [u, F, hne]
    · intro hk; exact (hk (Finset.mem_univ _)).elim)
  have hdiag : diag x F = u := by rw [hx, diag_Diag]
  refine mem_frames_iff.mpr ⟨hdiag ▸ hx, fun i j hij ↦ ?_⟩
  rw [hdiag]
  have h2_cases : ∀ k : Fin (jordanRank (DiagJordan 2)),
      Fin.cast h2 k = 0 ∨ Fin.cast h2 k = 1 := fun k ↦ by
    have hk := (Fin.cast h2 k).isLt
    rcases Nat.eq_zero_or_pos (Fin.cast h2 k).val with h0 | h1
    · left; exact Fin.ext h0
    · right; exact Fin.ext (by omega)
  rcases h2_cases i with hi0 | hi1 <;> rcases h2_cases j with hj0 | hj1
  · simp [u, x, hi0, hj0]
  · simpa [u, x, hi0, hj1] using hab
  · exfalso
    have hi_val : (Fin.cast h2 i).val = 1 := congrArg Fin.val hi1
    have hj_val : (Fin.cast h2 j).val = 0 := congrArg Fin.val hj0
    have hij_val : (Fin.cast h2 i).val ≤ (Fin.cast h2 j).val := hij
    omega
  · simp [u, x, hi1, hj1]

private lemma diagJordan2_inner_eq (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪(⟨WithLp.toLp 2 ![a₁, b₁]⟩ : DiagJordan 2), ⟨WithLp.toLp 2 ![a₂, b₂]⟩⟫_ℝ =
      a₁ * a₂ + b₁ * b₂ := by
  change ⟪WithLp.toLp 2 ![a₁, b₁], WithLp.toLp 2 ![a₂, b₂]⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma diagJordan2_eigvals_coords {a b : ℝ} (hab : b ≤ a) :
    let x : DiagJordan 2 := ⟨WithLp.toLp 2 ![a, b]⟩
    (eigvals x).ofLp (Fin.cast (jordanRank_diagJordan 2).symm 0) = a ∧
    (eigvals x).ofLp (Fin.cast (jordanRank_diagJordan 2).symm 1) = b := by
  intro x
  have hF := diagJordan2_cast_frame_mem hab
  rw [eigvals_eq_diag_of_mem_frames hF]
  constructor
  · change ⟪x, basisIdem (Fin.cast (jordanRank_diagJordan 2)
        (Fin.cast (jordanRank_diagJordan 2).symm 0))⟫_ℝ = a
    have heq : basisIdem (Fin.cast (jordanRank_diagJordan 2)
        (Fin.cast (jordanRank_diagJordan 2).symm 0)) = ⟨WithLp.toLp 2 ![1, 0]⟩ := by
      apply DiagJordan.ext; ext k; fin_cases k <;> simp [basisIdem_apply]
    rw [heq, diagJordan2_inner_eq]
    ring
  · change ⟪x, basisIdem (Fin.cast (jordanRank_diagJordan 2)
        (Fin.cast (jordanRank_diagJordan 2).symm 1))⟫_ℝ = b
    have heq : basisIdem (Fin.cast (jordanRank_diagJordan 2)
        (Fin.cast (jordanRank_diagJordan 2).symm 1)) = ⟨WithLp.toLp 2 ![0, 1]⟩ := by
      apply DiagJordan.ext; ext k; fin_cases k <;> simp [basisIdem_apply]
    rw [heq, diagJordan2_inner_eq]
    ring

private lemma diagJordan2_operatorCommute (x y : DiagJordan 2) : OperatorCommute x y := by
  rw [operatorCommute_iff]
  intro z
  apply DiagJordan.ext
  ext k
  change x.toLp.ofLp k * (y.toLp.ofLp k * z.toLp.ofLp k) =
    y.toLp.ofLp k * (x.toLp.ofLp k * z.toLp.ofLp k)
  ring

private lemma diagJordan2_eigvals_pair_inner {a₁ b₁ a₂ b₂ : ℝ} (h₁ : b₁ ≤ a₁) (h₂ : b₂ ≤ a₂) :
    ⟪eigvals (⟨WithLp.toLp 2 ![a₁, b₁]⟩ : DiagJordan 2),
      eigvals (⟨WithLp.toLp 2 ![a₂, b₂]⟩ : DiagJordan 2)⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  have hc₁ := diagJordan2_eigvals_coords h₁
  have hc₂ := diagJordan2_eigvals_coords h₂
  let h2 := jordanRank_diagJordan 2
  let e : Fin 2 ≃ Fin (jordanRank (DiagJordan 2)) := finCongr h2.symm
  rw [PiLp.inner_apply, ← Equiv.sum_comp e, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, e, finCongr_apply, hc₁.1, hc₁.2, hc₂.1, hc₂.2]
  ring

private lemma diagJordan2_not_scomm_3_1_1_3 :
    ¬ StronglyOperatorCommute (⟨WithLp.toLp 2 ![3, 1]⟩ : DiagJordan 2)
        ⟨WithLp.toLp 2 ![1, 3]⟩ := by
  let x : DiagJordan 2 := ⟨WithLp.toLp 2 ![3, 1]⟩
  let y : DiagJordan 2 := ⟨WithLp.toLp 2 ![1, 3]⟩
  intro hsc
  have hinner := hsc.inner_eq_inner_eigvals
  have hxy : ⟪x, y⟫_ℝ = 6 := by rw [diagJordan2_inner_eq]; norm_num
  have heig : ⟪eigvals x, eigvals y⟫_ℝ = 10 := by
    have hy_swap : y = swapDiagJordanTwo x := by
      apply DiagJordan.ext; ext k; fin_cases k <;> simp [x, y]
    rw [hy_swap, show swapDiagJordanTwo x = swapDiagJordanTwo.toLinearEquiv x from rfl,
      eigvals_map_of_jordanAut swapDiagJordanTwo.toLinearEquiv
        swapDiagJordanTwo.map_one swapDiagJordanTwo.map_mul x,
      diagJordan2_eigvals_pair_inner (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) ≤ 3)]
    norm_num
  linarith

/-- Positive `[Nontrivial]` witness for `StronglyOperatorCommute` on `DiagJordan 2`:
`(3, 1)` and `(2, 0)` are distinct nonzero non-scalar elements that strongly operator commute. -/
theorem exists_stronglyOperatorCommute_diagJordanTwo :
    ∃ x y : DiagJordan 2, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ StronglyOperatorCommute x y := by
  let x : DiagJordan 2 := ⟨WithLp.toLp 2 ![3, 1]⟩
  let y : DiagJordan 2 := ⟨WithLp.toLp 2 ![2, 0]⟩
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun z : DiagJordan 2 ↦ z.toLp.ofLp 0) h; simp [x] at h0
  · intro h; have h0 := congrArg (fun z : DiagJordan 2 ↦ z.toLp.ofLp 0) h; simp [y] at h0
  · intro h; have h0 := congrArg (fun z : DiagJordan 2 ↦ z.toLp.ofLp 0) h; simp [x, y] at h0
  · exact ⟨_, diagJordan2_cast_frame_mem (by norm_num : (1 : ℝ) ≤ 3),
      diagJordan2_cast_frame_mem (by norm_num : (0 : ℝ) ≤ 2)⟩

/-- Negative / separation witness on `DiagJordan 2`: `(3, 1)` and `(1, 3)` operator commute
(`OperatorCommute x y`), yet do NOT strongly operator commute (`¬ StronglyOperatorCommute x y`). -/
theorem exists_operatorCommute_not_stronglyOperatorCommute_diagJordanTwo :
    ∃ x y : DiagJordan 2, OperatorCommute x y ∧ ¬ StronglyOperatorCommute x y :=
  ⟨⟨WithLp.toLp 2 ![3, 1]⟩, ⟨WithLp.toLp 2 ![1, 3]⟩,
    diagJordan2_operatorCommute _ _, diagJordan2_not_scomm_3_1_1_3⟩

/-- Schatten norm witness on `DiagJordan 2`: `schattenNorm 2` is a strictly convex norm, whereas
`schattenNorm 1` is NOT a strictly convex norm as witnessed explicitly by `basisIdem 0` and
`basisIdem 1`. -/
theorem exists_schattenNorm_one_non_strict_diagJordanTwo :
    Convex.IsStrictlyConvexNorm (schattenNorm (J := DiagJordan 2) 2) ∧
      ¬ Convex.IsStrictlyConvexNorm (schattenNorm (J := DiagJordan 2) 1) ∧
      ∃ x y : DiagJordan 2, x ≠ y ∧
        schattenNorm 1 x = 1 ∧ schattenNorm 1 y = 1 ∧ schattenNorm 1 (x + y) = 2 := by
  refine ⟨isStrictlyConvexNorm_schattenNorm (by norm_num) ENNReal.ofNat_ne_top,
    not_isStrictlyConvexNorm_schattenNorm_one (by rw [jordanRank_diagJordan]), ?_⟩
  let x : DiagJordan 2 := basisIdem 0
  let y : DiagJordan 2 := basisIdem 1
  have hx_eq : x = ⟨WithLp.toLp 2 ![1, 0]⟩ := by
    apply DiagJordan.ext; ext k; fin_cases k <;> simp [x, basisIdem_apply]
  have hy_swap : y = swapDiagJordanTwo x := by
    apply DiagJordan.ext; ext k; fin_cases k <;> simp [x, y, basisIdem_apply]
  have hxy_eq : x + y = 1 := by
    apply DiagJordan.ext; ext k; fin_cases k <;> simp [x, y, basisIdem_apply]
  have hne : x ≠ y := fun h ↦ by
    have h0 := congrArg (fun z : DiagJordan 2 ↦ z.toLp.ofLp 0) h
    simp [x, y, basisIdem_apply] at h0
  have hx1 : schattenNorm 1 x = 1 := by
    rw [schattenNorm_one_eq_sum_abs_eigvals]
    let h2 := jordanRank_diagJordan 2
    let e : Fin 2 ≃ Fin (jordanRank (DiagJordan 2)) := finCongr h2.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    have hc := hx_eq ▸ diagJordan2_eigvals_coords (by norm_num : (0 : ℝ) ≤ 1)
    simp only [e, finCongr_apply, hc.1, hc.2, abs_one, abs_zero, add_zero]
  have hy1 : schattenNorm 1 y = 1 := by
    rw [hy_swap, isWeaklySpectralFun_schattenNorm 1 swapDiagJordanTwo x, hx1]
  have hsum2 : schattenNorm 1 (x + y) = 2 := by
    rw [hxy_eq, schattenNorm_one_eq_sum_abs_eigvals, eigvals_one]
    simp [Finset.sum_const, jordanRank_diagJordan]
  exact ⟨x, y, hne, hx1, hy1, hsum2⟩

/-- **Baes subdifferential separation witness on `DiagJordan 2`**: for `F(z) = (1/2) ‖eigvals z‖²`
and `x = (3, 1)`, `v₁ = (3, 1)` belongs to `innerLimitingSubdiff (coe ∘ F) x` and
`clarkeGradSubdiff F x`, whereas `v₂ = (1, 3)` satisfies
`eigvals v₂ ∈ clarkeGradSubdiff f (eigvals x)` and `OperatorCommute x v₂` yet fails
`v₂ ∈ innerLimitingSubdiff (coe ∘ F) x` because `¬ StronglyOperatorCommute x v₂`. -/
theorem exists_baes_subdiff_separation_diagJordanTwo :
    let f : EuclideanSpace ℝ (Fin (jordanRank (DiagJordan 2))) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let x : DiagJordan 2 := ⟨WithLp.toLp 2 ![3, 1]⟩
    let v₁ : DiagJordan 2 := ⟨WithLp.toLp 2 ![3, 1]⟩
    let v₂ : DiagJordan 2 := ⟨WithLp.toLp 2 ![1, 3]⟩
    IsPermInvariantFun f ∧ StrictConvexOn ℝ Set.univ f ∧
      v₁ ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z : DiagJordan 2 ↦ (f (eigvals z) : EReal)) x ∧
      v₁ ∈ VariationalAnalysis.clarkeGradSubdiff (fun z : DiagJordan 2 ↦ f (eigvals z)) x ∧
      eigvals v₂ ∈ VariationalAnalysis.clarkeGradSubdiff f (eigvals x) ∧
      OperatorCommute x v₂ ∧
      v₂ ∉ VariationalAnalysis.innerLimitingSubdiff
        (fun z : DiagJordan 2 ↦ (f (eigvals z) : EReal)) x := by
  intro f x v₁ v₂
  have hf_perm : IsPermInvariantFun f := fun σ u ↦ by
    dsimp only [f]
    have hnorm := Convex.norm_toLp_comp_perm 2 σ u.ofLp
    change (1 / 2 : ℝ) * ‖WithLp.toLp 2 (u.ofLp ∘ σ)‖ ^ 2 = (1 / 2 : ℝ) * ‖u‖ ^ 2
    rw [hnorm]
  have hf_sconv : StrictConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    have hpos : 0 < a * b * ‖u - v‖ ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr huv))
    have hsq_id : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 =
        a * b * ‖u - v‖ ^ 2 := by
      have ha1 : a * ‖u‖ ^ 2 = a * (a + b) * ‖u‖ ^ 2 := by rw [hab, mul_one]
      have hb1 : b * ‖v‖ ^ 2 = b * (a + b) * ‖v‖ ^ 2 := by rw [hab, mul_one]
      rw [ha1, hb1, norm_add_sq_real, norm_smul, norm_smul, norm_sub_sq_real,
        Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
        real_inner_smul_left, real_inner_smul_right]
      ring
    dsimp only [f]
    simp only [smul_eq_mul]
    linarith
  have hf_sub : ∀ u : EuclideanSpace ℝ (Fin (jordanRank (DiagJordan 2))),
      ⟪eigvals x, u - eigvals x⟫_ℝ ≤ f u - f (eigvals x) := fun u ↦ by
    dsimp only [f]
    have hsq : 0 ≤ ‖u - eigvals x‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm u (eigvals x), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hsq
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u (eigvals x)]
    linarith
  have hv₁_lim : v₁ ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z : DiagJordan 2 ↦ (f (eigvals z) : EReal)) x :=
    (mem_innerLimitingSubdiff_comp_eigvals_iff hf_perm hf_sconv.convexOn).mpr
      ⟨StronglyOperatorCommute.refl x, hf_sub⟩
  have hv₁_clarke : v₁ ∈ VariationalAnalysis.clarkeGradSubdiff
      (fun z : DiagJordan 2 ↦ f (eigvals z)) x :=
    (mem_clarkeGradSubdiff_comp_eigvals_iff hf_perm hf_sconv.convexOn).mpr
      ⟨StronglyOperatorCommute.refl x, hf_sub⟩
  have heig_v₂ : eigvals v₂ = eigvals x := by
    have hv₂_swap : v₂ = swapDiagJordanTwo x := by
      apply DiagJordan.ext; ext k; fin_cases k <;> simp [x, v₂]
    rw [hv₂_swap]
    exact eigvals_map_of_jordanAut swapDiagJordanTwo.toLinearEquiv
      swapDiagJordanTwo.map_one swapDiagJordanTwo.map_mul x
  have hv₂_clarke_f : eigvals v₂ ∈ VariationalAnalysis.clarkeGradSubdiff f (eigvals x) := by
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf_sconv.convexOn
      hf_sconv.convexOn.locallyLipschitz.continuous.continuousAt]
    intro u; rw [heig_v₂]; linarith [hf_sub u]
  have hv₂_not : v₂ ∉ VariationalAnalysis.innerLimitingSubdiff
      (fun z : DiagJordan 2 ↦ (f (eigvals z) : EReal)) x := fun hmem ↦
    diagJordan2_not_scomm_3_1_1_3
      ((mem_innerLimitingSubdiff_comp_eigvals_iff hf_perm hf_sconv.convexOn).mp hmem).1
  exact ⟨hf_perm, hf_sconv, hv₁_lim, hv₁_clarke, hv₂_clarke_f,
    diagJordan2_operatorCommute x v₂, hv₂_not⟩

/-- Non-transitivity separation witness for `StronglyOperatorCommute` on `DiagJordan 2`:
`a = (3, 1)` and `b = 1` strongly operator commute, `b = 1` and `c = (1, 3)` strongly operator
commute, yet `a` and `c` do NOT strongly operator commute (showing strict eigenvalue monotonicity
cannot be dropped to force frame alignment across repeated eigenvalues). -/
theorem exists_stronglyOperatorCommute_nonTransitive_diagJordanTwo :
    ∃ a b c : DiagJordan 2, StronglyOperatorCommute a b ∧
      StronglyOperatorCommute b c ∧ ¬ StronglyOperatorCommute a c :=
  ⟨⟨WithLp.toLp 2 ![3, 1]⟩, 1, ⟨WithLp.toLp 2 ![1, 3]⟩,
    StronglyOperatorCommute.one_right _, StronglyOperatorCommute.one_left _,
    diagJordan2_not_scomm_3_1_1_3⟩

/-- Active non-vacuity witness for `operatorCommute_of_stronglyOperatorCommute_of_eigvals_mono` on
`DiagJordan 2` with pairwise distinct nonzero non-scalar elements `a = (3, 1)`, `b = (5, 2)`,
`c = (1, 3)`. -/
theorem exists_active_witness_transitivity_diagJordanTwo :
    ∃ a b c : DiagJordan 2, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      StronglyOperatorCommute a b ∧ OperatorCommute b c ∧
      (∀ i j : Fin (jordanRank (DiagJordan 2)),
        (eigvals a).ofLp j < (eigvals a).ofLp i → (eigvals b).ofLp j < (eigvals b).ofLp i) ∧
      OperatorCommute a c := by
  let a : DiagJordan 2 := ⟨WithLp.toLp 2 ![3, 1]⟩
  let b : DiagJordan 2 := ⟨WithLp.toLp 2 ![5, 2]⟩
  let c : DiagJordan 2 := ⟨WithLp.toLp 2 ![1, 3]⟩
  have hab_ne : a ≠ b := fun h ↦ by
    have h0 := congrArg (fun z : DiagJordan 2 ↦ z.toLp.ofLp 0) h; simp [a, b] at h0
  have hbc_ne : b ≠ c := fun h ↦ by
    have h0 := congrArg (fun z : DiagJordan 2 ↦ z.toLp.ofLp 0) h; simp [b, c] at h0
  have hac_ne : a ≠ c := fun h ↦ by
    have h0 := congrArg (fun z : DiagJordan 2 ↦ z.toLp.ofLp 0) h; simp [a, c] at h0
  have hab : StronglyOperatorCommute a b :=
    ⟨_, diagJordan2_cast_frame_mem (by norm_num : (1 : ℝ) ≤ 3),
      diagJordan2_cast_frame_mem (by norm_num : (2 : ℝ) ≤ 5)⟩
  have hbc : OperatorCommute b c := diagJordan2_operatorCommute b c
  have hmono : ∀ i j : Fin (jordanRank (DiagJordan 2)),
      (eigvals a).ofLp j < (eigvals a).ofLp i → (eigvals b).ofLp j < (eigvals b).ofLp i := by
    intro i j hij
    have ha := diagJordan2_eigvals_coords (by norm_num : (1 : ℝ) ≤ 3)
    have hb := diagJordan2_eigvals_coords (by norm_num : (2 : ℝ) ≤ 5)
    let h2 := jordanRank_diagJordan 2
    have hi_val := (Fin.cast h2 i).isLt
    have hj_val := (Fin.cast h2 j).isLt
    interval_cases hvi : (Fin.cast h2 i).val <;> interval_cases hvj : (Fin.cast h2 j).val
    · have : i = j := by apply Fin.ext; exact hvi.trans hvj.symm
      subst this; exact absurd hij (lt_irrefl _)
    · have hi0 : i = Fin.cast h2.symm 0 := Fin.ext (by simpa using hvi)
      have hj1 : j = Fin.cast h2.symm 1 := Fin.ext (by simpa using hvj)
      rw [hi0, hj1, hb.1, hb.2]
      norm_num
    · have hi1 : i = Fin.cast h2.symm 1 := Fin.ext (by simpa using hvi)
      have hj0 : j = Fin.cast h2.symm 0 := Fin.ext (by simpa using hvj)
      rw [hi1, hj0, ha.1, ha.2] at hij
      norm_num at hij
    · have : i = j := by apply Fin.ext; exact hvi.trans hvj.symm
      subst this; exact absurd hij (lt_irrefl _)
  exact ⟨a, b, c, hab_ne, hbc_ne, hac_ne, hab, hbc, hmono,
    operatorCommute_of_stronglyOperatorCommute_of_eigvals_mono hab hbc hmono⟩

end DiagJordan

end ConcreteWitnesses

end CommJordan
