module

public import PaperLib.FieldTheory.RatFunc.UltrametricBall

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.RingTheory.AdjoinRoot

/-!
# Geometry of Numbers for Full-Rank $F[T]$-Lattices in $F((T^{-1}))^d$

Over a finite field $F$ ($q = |F| \ge 2$), let $K_\infty = F((T^{-1}))$ denote the normed
completion `RatFunc.InftyField F` of $F(T)$ at infinity normalized by $\|T\| = q$. Building on the
metric and Hausdorff foundations in `PaperLib.FieldTheory.RatFunc.UltrametricBall`, this module
develops Mahler's non-archimedean geometry of numbers for full-rank $F[T]$-lattices in
$K_\infty^d = \mathrm{Fin}\,d \to \mathrm{InftyField}\,F$:

1. **Ultrametric orthogonality and the Hadamard bound**: `IsOrthogonal`, linear independence of
   orthogonal nonzero families, orthogonality of the coordinate basis, the ultrametric Hadamard
   inequality, and exact determinant equality for orthogonal families.
2. **Full-rank $F[T]$-lattices, determinants, and sublattice index**: `IsInftyLattice`, the
   standard lattice `stdInftyLattice`, finite ball intersections and discrete subspace topology,
   well-defined covolume determinants `latticeDet` taking values in $q^{\mathbb{Z}}$, and the exact
   Smith-normal-form sublattice index formula
   $\det(\Lambda_1) = [\Lambda_2 : \Lambda_1]\det(\Lambda_2)$.
3. **Mahler's reduced orthogonal basis and Minkowski's second theorem**: successive minima
   `successiveMin`, existence of an ultrametrically orthogonal $F[T]$-basis attaining all successive
   minima simultaneously, characterization of ordered orthogonal bases, and the exact identity
   $\prod_{i=1}^d \lambda_i(\Lambda) = \det(\Lambda)$.
4. **Lattice-point counting and inhomogeneous covering**: exact and upper-bound lattice-point
   counts in closed balls, isometry invariance of `coveringGap`, and exact covering-gap identities
   for `coveringGap` and `coveringGapVal` on both $\Lambda$ and hyperplane cosets $\Lambda + H'$,
   along with non-vacuity and sharpness witnesses over $\mathbb{F}_2$.

## Main declarations

- `RatFunc.InftyField.IsOrthogonal`, `RatFunc.InftyField.isOrthogonal_def`,
  `RatFunc.InftyField.IsOrthogonal.norm_smul_le`,
  `RatFunc.InftyField.IsOrthogonal.linearIndependent`, `RatFunc.InftyField.isOrthogonal_basisFun`,
  `RatFunc.InftyField.norm_det_le_prod_norm`,
  `RatFunc.InftyField.IsOrthogonal.norm_det_eq_prod_norm`: ultrametric orthogonality and the
  ultrametric Hadamard bound.
- `RatFunc.InftyField.IsInftyLattice`, `RatFunc.InftyField.isInftyLattice_def`,
  `RatFunc.InftyField.stdInftyLattice`, `RatFunc.InftyField.mem_stdInftyLattice_iff`,
  `RatFunc.InftyField.isInftyLattice_std`,
  `RatFunc.InftyField.IsInftyLattice.finite_inter_closedBall`,
  `RatFunc.InftyField.IsInftyLattice.discrete`: full-rank $F[X]$-lattices and discreteness.
- `RatFunc.InftyField.latticeDet`, `RatFunc.InftyField.latticeDet_def`,
  `RatFunc.InftyField.latticeDet_of_polyBasis`, `RatFunc.InftyField.latticeDet_of_basis`,
  `RatFunc.InftyField.latticeDet_pos`, `RatFunc.InftyField.latticeDet_eq_q_zpow`,
  `RatFunc.InftyField.latticeDet_std`, `RatFunc.InftyField.latticeDet_sublattice_eq_index_mul`:
  covolume determinants and the sublattice index formula.
- `RatFunc.InftyField.successiveMin`, `RatFunc.InftyField.successiveMin_def`,
  `RatFunc.InftyField.IsOrthogonal.norm_eq_successiveMin_of_monotone`,
  `RatFunc.InftyField.exists_orthogonal_basis_successiveMin`,
  `RatFunc.InftyField.prod_successiveMin_eq_latticeDet`,
  `RatFunc.InftyField.successiveMin_pos`, `RatFunc.InftyField.successiveMin_mono`,
  `RatFunc.InftyField.successiveMin_eq_q_zpow`,
  `RatFunc.InftyField.successiveMin_zero_eq_min_norm`, `RatFunc.InftyField.successiveMin_std`:
  Mahler's orthogonal basis theorem and Minkowski's second theorem.
- `RatFunc.InftyField.card_lattice_inter_closedBall_le`,
  `RatFunc.InftyField.card_lattice_inter_closedBall_zpow`,
  `RatFunc.InftyField.coveringGap`, `RatFunc.InftyField.coveringGap_def`,
  `RatFunc.InftyField.coveringGapVal`, `RatFunc.InftyField.coveringGapVal_def`,
  `RatFunc.InftyField.coveringGap_isometry_invariant`,
  `RatFunc.InftyField.exists_mem_lattice_norm_sub_le`,
  `RatFunc.InftyField.natCard_mul_coveringGap_eq_successiveMin_last`,
  `RatFunc.InftyField.natCard_sq_mul_coveringGapVal_eq_successiveMin_last`,
  `RatFunc.InftyField.natCard_mul_coveringGap_add_hyperplane`,
  `RatFunc.InftyField.natCard_sq_mul_coveringGapVal_add_hyperplane`: lattice counting and
  covering-gap formulas.
- `RatFunc.InftyField.witness_geometryOfNumbers_zmod2`: non-vacuity and sharpness witnesses over
  $\mathbb{F}_2$.
-/

@[expose] public section

noncomputable section

open Polynomial Metric Set
open scoped Polynomial NNReal Pointwise

namespace RatFunc.InftyField

section LatticesAndMahler

private abbrev elemT (F : Type*) [Field F] [Finite F] : InftyField F :=
  algebraMap (RatFunc F) (InftyField F) RatFunc.X

variable {F : Type*} [Field F] [Finite F]

private lemma one_lt_q : (1 : ℝ) < (Nat.card F : ℝ) := by
  exact_mod_cast (Finite.one_lt_card (α := F))

private lemma q_pos : (0 : ℝ) < (Nat.card F : ℝ) := zero_lt_one.trans one_lt_q

private lemma q_ne_zero : (Nat.card F : ℝ) ≠ 0 := q_pos.ne'

private lemma norm_elemT : ‖elemT F‖ = (Nat.card F : ℝ) := norm_T F

private lemma elemT_ne_zero : elemT F ≠ 0 :=
  norm_ne_zero_iff.mp (norm_elemT.trans_ne q_ne_zero)

private lemma norm_sum_le_sup_pi {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → Fin d → InftyField F) :
    ‖∑ a ∈ s, f a‖ ≤ ((s.sup (α := ℝ≥0) fun a ↦ ‖f a‖₊) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (isNonarchimedean_pi _ _).trans (by rw [NNReal.coe_max, coe_nnNorm]; gcongr)

private lemma norm_sum_lt_of_forall_lt_pi {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → Fin d → InftyField F) {B : ℝ} (hB : 0 < B) (hf : ∀ a ∈ s, ‖f a‖ < B) :
    ‖∑ a ∈ s, f a‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (isNonarchimedean_pi _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

private lemma norm_sum_le_of_forall_le_field {α : Type*} (s : Finset α)
    (f : α → InftyField F) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a ∈ s, ‖f a‖ ≤ B) :
    ‖∑ a ∈ s, f a‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (isNonarchimedean F _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

/-- Ultrametric orthogonality of a finite family in `Fin d → InftyField F`: for all scalars `c`,
`‖∑ i, c i • v i‖ = sup_i ‖c i‖ * ‖v i‖`. -/
def IsOrthogonal {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin d → InftyField F) : Prop :=
  ∀ c : ι → InftyField F,
    ‖∑ i, c i • v i‖ = ((Finset.univ.sup (α := ℝ≥0) fun i ↦ ‖c i‖₊ * ‖v i‖₊) : ℝ)

/-- Unfolding lemma for `IsOrthogonal`. -/
theorem isOrthogonal_def {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin d → InftyField F) :
    IsOrthogonal v ↔ ∀ c : ι → InftyField F,
      ‖∑ i, c i • v i‖ = ((Finset.univ.sup (α := ℝ≥0) fun i ↦ ‖c i‖₊ * ‖v i‖₊) : ℝ) :=
  Iff.rfl

/-- Coordinate lower bound for an ultrametrically orthogonal family. -/
theorem IsOrthogonal.norm_smul_le {d : ℕ} {ι : Type*} [Fintype ι]
    {v : ι → Fin d → InftyField F} (hv : IsOrthogonal v) (c : ι → InftyField F) (i : ι) :
    ‖c i‖ * ‖v i‖ ≤ ‖∑ j, c j • v j‖ := by
  rw [hv c, ← coe_nnNorm, ← coe_nnNorm, ← NNReal.coe_mul, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun j ↦ ‖c j‖₊ * ‖v j‖₊) (Finset.mem_univ i)

/-- Every ultrametrically orthogonal family of nonzero vectors is linearly independent over
`InftyField F`. -/
theorem IsOrthogonal.linearIndependent {d : ℕ} {ι : Type*} [Fintype ι]
    {v : ι → Fin d → InftyField F} (hv : IsOrthogonal v) (h0 : ∀ i, v i ≠ 0) :
    LinearIndependent (InftyField F) v := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hle := hv.norm_smul_le c i
  rw [hc, norm_zero] at hle
  exact norm_eq_zero.mp
    ((mul_eq_zero.mp (le_antisymm hle (by positivity))).resolve_right (norm_ne_zero_iff.mpr (h0 i)))

/-- The standard coordinate basis of `Fin d → InftyField F` is ultrametrically orthogonal. -/
@[simp]
theorem isOrthogonal_basisFun (d : ℕ) :
    IsOrthogonal (Pi.basisFun (InftyField F) (Fin d)) := fun c ↦ by
  have hsum : (∑ i : Fin d, c i • Pi.basisFun (InftyField F) (Fin d) i) = c := by
    ext j; simp [Pi.basisFun_apply, Pi.single_apply]
  have h1 : ∀ i : Fin d, ‖Pi.basisFun (InftyField F) (Fin d) i‖₊ = 1 := fun i ↦ by
    ext; simp [Pi.basisFun_apply, Pi.norm_single]
  rw [hsum, ← coe_nnNorm]
  congr 1
  simp_rw [h1, mul_one]
  rfl

/-- Ultrametric Hadamard inequality: the determinant norm of a $d \times d$ column matrix over
`InftyField F` is at most the product of its column norms. -/
theorem norm_det_le_prod_norm {d : ℕ} (v : Fin d → Fin d → InftyField F) :
    ‖(Matrix.of fun i j ↦ v j i).det‖ ≤ ∏ j : Fin d, ‖v j‖ := by
  rw [Matrix.det_apply]
  refine norm_sum_le_of_forall_le_field _ _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    fun σ _ ↦ ?_
  have hprod_eq : (∏ i : Fin d, (Matrix.of fun i j ↦ v j i) (σ i) i) =
      ∏ i : Fin d, v i (σ i) := rfl
  have hsign : ‖(Equiv.Perm.sign σ •
      ∏ i : Fin d, (Matrix.of fun i j ↦ v j i) (σ i) i : InftyField F)‖ =
      ‖∏ i : Fin d, v i (σ i)‖ := by
    rw [hprod_eq]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  change ‖(Equiv.Perm.sign σ •
    ∏ i : Fin d, (Matrix.of fun i j ↦ v j i) (σ i) i : InftyField F)‖ ≤ _
  rw [hsign, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ norm_le_pi_norm (v j) (σ j)

/-- Equality in the ultrametric Hadamard bound for orthogonal families:
`‖det [v_1 … v_d]‖ = ∏_j ‖v_j‖`. -/
theorem IsOrthogonal.norm_det_eq_prod_norm {d : ℕ} {v : Fin d → Fin d → InftyField F}
    (hv : IsOrthogonal v) :
    ‖(Matrix.of fun i j ↦ v j i).det‖ = ∏ j : Fin d, ‖v j‖ := by
  by_cases h0 : ∃ j, v j = 0
  · obtain ⟨j, hj⟩ := h0
    rw [Matrix.det_eq_zero_of_column_eq_zero j (fun i ↦ by simp [hj]), norm_zero,
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
  · push Not at h0
    choose k hk using fun j ↦ norm_eq_q_zpow_pi (h0 j)
    let s : Fin d → InftyField F := fun j ↦ elemT F ^ (-k j)
    let w : Fin d → Fin d → InftyField F := fun j ↦ s j • v j
    have hs_norm : ∀ j, ‖s j‖ = ((Nat.card F : ℝ) ^ (k j))⁻¹ := fun j ↦ by
      simp [s, norm_zpow, zpow_neg]
    have hw_norm : ∀ j, ‖w j‖ = 1 := fun j ↦ by
      rw [norm_smul, hs_norm, hk, inv_mul_cancel₀ (zpow_ne_zero _ q_ne_zero)]
    have hw_nnnorm : ∀ j, ‖w j‖₊ = 1 := fun j ↦ NNReal.eq (by rw [coe_nnNorm, hw_norm]; rfl)
    have hw_orth : IsOrthogonal w := fun c ↦ by
      have heq : (∑ j, c j • w j) = ∑ j, (c j * s j) • v j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_smul]
      rw [heq, hv]
      congr 1; refine Finset.sup_congr rfl fun j _ ↦ ?_
      ext
      simp only [NNReal.coe_mul, coe_nnNorm, norm_mul, hs_norm, hk, hw_nnnorm,
        mul_one, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ q_ne_zero)]
    have hw_li : LinearIndependent (InftyField F) w :=
      hw_orth.linearIndependent fun j ↦ norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
    let bw : Module.Basis (Fin d) (InftyField F) (Fin d → InftyField F) :=
      basisOfLinearIndependentOfCardEqFinrank' w hw_li (by simp)
    have hbw : ∀ j, bw j = w j := fun j ↦ by simp [bw]
    let W : Matrix (Fin d) (Fin d) (InftyField F) := Matrix.of fun i j ↦ w j i
    let U : Matrix (Fin d) (Fin d) (InftyField F) :=
      Matrix.of fun j m ↦ bw.repr (Pi.single m 1) j
    have hWU : W * U = 1 := by
      ext i m
      have hsum := congrFun (bw.sum_repr (Pi.single m (1 : InftyField F))) i
      simp only [W, U, Matrix.mul_apply, Matrix.of_apply, hbw, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.one_apply] at hsum ⊢
      simpa [mul_comm, Pi.single_apply, eq_comm] using hsum
    have hW_le : ‖W.det‖ ≤ 1 := by
      simpa [hw_norm] using norm_det_le_prod_norm (F := F) w
    have hU_col : ∀ m : Fin d, ‖fun j ↦ bw.repr (Pi.single m 1) j‖ ≤ 1 := fun m ↦ by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have hle := hw_orth.norm_smul_le (fun n ↦ bw.repr (Pi.single m 1) n) j
      have hsum_eq : (∑ n, bw.repr (Pi.single m 1) n • w n) = Pi.single m 1 := by
        simpa [hbw] using bw.sum_repr (Pi.single m 1)
      rw [hw_norm j, mul_one, hsum_eq, Pi.norm_single, norm_one] at hle
      exact hle
    have hU_le : ‖U.det‖ ≤ 1 :=
      (norm_det_le_prod_norm (fun m j ↦ bw.repr (Pi.single m 1) j)).trans
        (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ hU_col m)
    have hWU_det : ‖W.det‖ * ‖U.det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, hWU, Matrix.det_one, norm_one]
    have hW_eq : ‖W.det‖ = 1 := by nlinarith [norm_nonneg W.det, norm_nonneg U.det]
    have hM : (Matrix.of fun i j ↦ v j i) = W * Matrix.diagonal fun j ↦ elemT F ^ k j := by
      ext i j
      simp only [W, w, s, Matrix.mul_diagonal, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_right_comm, ← zpow_add₀ elemT_ne_zero, neg_add_cancel, zpow_zero, one_mul]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, norm_mul, hW_eq, one_mul, norm_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_zpow, norm_elemT, hk]

/-- A submodule `Λ` of `Fin d → InftyField F` over $F[X]$ is a full-rank lattice if it is the
$F[X]$-span of an `InftyField F`-basis of `Fin d → InftyField F`. -/
def IsInftyLattice {d : ℕ} (Λ : Submodule F[X] (Fin d → InftyField F)) : Prop :=
  ∃ b : Module.Basis (Fin d) (InftyField F) (Fin d → InftyField F),
    Λ = Submodule.span F[X] (Set.range b)

/-- Unfolding lemma for `IsInftyLattice`. -/
theorem isInftyLattice_def {d : ℕ} (Λ : Submodule F[X] (Fin d → InftyField F)) :
    IsInftyLattice Λ ↔
      ∃ b : Module.Basis (Fin d) (InftyField F) (Fin d → InftyField F),
        Λ = Submodule.span F[X] (Set.range b) :=
  Iff.rfl

omit [Field F] [Finite F] in
/-- The standard polynomial lattice $F[T]^d \subseteq K_\infty^d$. -/
def stdInftyLattice (F : Type*) [Field F] [Finite F] (d : ℕ) :
    Submodule F[X] (Fin d → InftyField F) :=
  Submodule.span F[X] (Set.range (Pi.basisFun (InftyField F) (Fin d)))

/-- Coordinate characterization of membership in `stdInftyLattice F d`. -/
@[simp]
theorem mem_stdInftyLattice_iff {d : ℕ} {x : Fin d → InftyField F} :
    x ∈ stdInftyLattice F d ↔ ∀ i, ∃ p : F[X], x i = algebraMap F[X] (InftyField F) p := by
  rw [stdInftyLattice, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨p, hp⟩ i ↦ ⟨p i, ?_⟩, fun h ↦ ?_⟩
  · have hi := congrFun hp.symm i
    simpa [Pi.basisFun_apply, Algebra.smul_def, Pi.single_apply] using hi
  · choose p hp using h
    refine ⟨p, ?_⟩
    ext i
    simpa [Pi.basisFun_apply, Algebra.smul_def, Pi.single_apply] using (hp i).symm

/-- The standard lattice `stdInftyLattice F d` is a full-rank lattice. -/
@[simp]
theorem isInftyLattice_std (d : ℕ) : IsInftyLattice (stdInftyLattice F d) :=
  ⟨Pi.basisFun (InftyField F) (Fin d), rfl⟩

private def polyBasisOfBasis {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (b : Module.Basis (Fin d) (InftyField F) (Fin d → InftyField F))
    (hΛ : Λ = Submodule.span F[X] (Set.range b)) : Module.Basis (Fin d) F[X] Λ :=
  have hli : LinearIndependent F[X] b :=
    b.linearIndependent.restrict_scalars
      (by simpa [Algebra.smul_def] using (algebraMap_poly_injective (F := F)))
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hΛ.symm)

private lemma coe_polyBasisOfBasis {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (b : Module.Basis (Fin d) (InftyField F) (Fin d → InftyField F))
    (hΛ : Λ = Submodule.span F[X] (Set.range b)) (j : Fin d) :
    (polyBasisOfBasis b hΛ j : Fin d → InftyField F) = b j := by
  simp [polyBasisOfBasis]

/-- Every full-rank lattice in `Fin d → InftyField F` intersects every closed ball in a finite
set. -/
theorem IsInftyLattice.finite_inter_closedBall {d : ℕ}
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ) (r : ℝ) :
    ((Λ : Set (Fin d → InftyField F)) ∩ Metric.closedBall 0 r).Finite := by
  obtain ⟨b, rfl⟩ := hΛ
  let e : (Fin d → InftyField F) →L[InftyField F] (Fin d → InftyField F) :=
    b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  let C : ℝ := ‖e‖ * max r 0
  let S : Set F[X] := {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ C}
  have _ : Finite S := (finite_poly_norm_le C).to_subtype
  let g : (Fin d → S) → (Fin d → InftyField F) := fun p ↦ ∑ i, (p i).1 • b i
  refine (Set.finite_range g).subset fun x ⟨hxΛ, hxr⟩ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hxr
  obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F[X]).mp hxΛ
  have hex : ∀ i, e (∑ j, p j • b j) i = algebraMap F[X] (InftyField F) (p i) := fun i ↦ by
    have hsum : (∑ j, p j • b j) = ∑ j, algebraMap F[X] (InftyField F) (p j) • b j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [algebraMap_smul]
    change b.repr (∑ j, p j • b j) i = _
    rw [hsum, b.repr_sum_self]
  refine ⟨fun i ↦ ⟨p i, ?_⟩, rfl⟩
  change ‖algebraMap F[X] (InftyField F) (p i)‖ ≤ C
  rw [← hex i]
  exact (norm_le_pi_norm _ i).trans
    ((e.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hxr.trans (le_max_left r 0)) (norm_nonneg _)))

/-- Every full-rank lattice in `Fin d → InftyField F` is discrete in the subspace topology. -/
theorem IsInftyLattice.discrete {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (hΛ : IsInftyLattice Λ) : DiscreteTopology Λ := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  let U : Set Λ := Subtype.val ⁻¹' Metric.ball (0 : Fin d → InftyField F) 1
  have hU_open : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  have hU_fin : U.Finite := by
    refine ((hΛ.finite_inter_closedBall 1).preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    exact ⟨x.2, Metric.ball_subset_closedBall hx⟩
  have heq : ({0} : Set Λ) = U \ (U \ {0}) := by
    ext x; simp only [U, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_preimage, Metric.mem_ball]
    refine ⟨fun h ↦ by subst h; simp, fun h ↦ by_contra fun hne ↦ h.2 ⟨h.1, hne⟩⟩
  rw [heq]
  exact hU_open.sdiff (hU_fin.subset Set.sdiff_subset).isClosed

/-- Determinant (covolume) of a submodule `Λ` of `Fin d → InftyField F`, defined via any
$F[X]$-basis `Module.Basis (Fin d) F[X] Λ` when one exists and `0` otherwise. -/
def latticeDet {d : ℕ} (Λ : Submodule F[X] (Fin d → InftyField F)) : ℝ := by
  classical
  exact if h : Nonempty (Module.Basis (Fin d) F[X] Λ) then
    ‖(Matrix.of fun i j ↦ (h.some j : Fin d → InftyField F) i).det‖
  else 0

/-- Unfolding lemma for `latticeDet`. -/
theorem latticeDet_def {d : ℕ} (Λ : Submodule F[X] (Fin d → InftyField F)) :
    latticeDet Λ = by
      classical
      exact if h : Nonempty (Module.Basis (Fin d) F[X] Λ) then
        ‖(Matrix.of fun i j ↦ (h.some j : Fin d → InftyField F) i).det‖
      else 0 :=
  rfl

private lemma norm_det_polyBasis_eq {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (b₁ b₂ : Module.Basis (Fin d) F[X] Λ) :
    ‖(Matrix.of fun i j ↦ (b₁ j : Fin d → InftyField F) i).det‖ =
      ‖(Matrix.of fun i j ↦ (b₂ j : Fin d → InftyField F) i).det‖ := by
  let P := b₂.toMatrix b₁
  let Q := b₁.toMatrix b₂
  have hPQ : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, b₂.toMatrix_mul_toMatrix_flip b₁, Matrix.det_one]
  have hP0 : P.det ≠ 0 := left_ne_zero_of_mul_eq_one hPQ
  have hQ0 : Q.det ≠ 0 := right_ne_zero_of_mul_eq_one hPQ
  have hP_ge : 1 ≤ ‖algebraMap F[X] (InftyField F) P.det‖ := one_le_norm_poly hP0
  have hQ_ge : 1 ≤ ‖algebraMap F[X] (InftyField F) Q.det‖ := one_le_norm_poly hQ0
  have hprod : ‖algebraMap F[X] (InftyField F) P.det‖ *
      ‖algebraMap F[X] (InftyField F) Q.det‖ = 1 := by
    rw [← norm_mul, ← map_mul, hPQ, map_one, norm_one]
  have hP_norm : ‖algebraMap F[X] (InftyField F) P.det‖ = 1 := by nlinarith
  have hM : (Matrix.of fun i j ↦ (b₁ j : Fin d → InftyField F) i) =
      (Matrix.of fun i k ↦ (b₂ k : Fin d → InftyField F) i) *
        P.map (algebraMap F[X] (InftyField F)) := by
    ext i j
    have hsum := congrFun (congrArg Subtype.val (b₂.sum_repr (b₁ j))) i
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
      Module.Basis.toMatrix_apply] at hsum ⊢
    rw [Submodule.coe_sum, Finset.sum_apply] at hsum
    simpa [SetLike.val_smul, Pi.smul_apply, Algebra.smul_def, mul_comm] using hsum.symm
  have hdet_map : (P.map (algebraMap F[X] (InftyField F))).det =
      algebraMap F[X] (InftyField F) P.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (algebraMap F[X] (InftyField F)) P).symm
  rw [hM, Matrix.det_mul, norm_mul, hdet_map, hP_norm, mul_one]

/-- `latticeDet Λ` equals `‖(Matrix.of fun i j ↦ (b j : _ ) i).det‖` for any $F[X]$-basis `b` of
`Λ`. -/
theorem latticeDet_of_polyBasis {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (b : Module.Basis (Fin d) F[X] Λ) :
    latticeDet Λ = ‖(Matrix.of fun i j ↦ (b j : Fin d → InftyField F) i).det‖ := by
  have hne : Nonempty (Module.Basis (Fin d) F[X] Λ) := ⟨b⟩
  rw [latticeDet_def, dite_eq_left hne]
  exact norm_det_polyBasis_eq hne.some b

/-- `latticeDet Λ` equals `‖(Matrix.of fun i j ↦ b j i).det‖` for any `InftyField F`-basis `b`
spanning `Λ` over $F[X]$. -/
theorem latticeDet_of_basis {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (b : Module.Basis (Fin d) (InftyField F) (Fin d → InftyField F))
    (hΛ : Λ = Submodule.span F[X] (Set.range b)) :
    latticeDet Λ = ‖(Matrix.of fun i j ↦ b j i).det‖ := by
  rw [latticeDet_of_polyBasis (polyBasisOfBasis b hΛ)]
  simp [coe_polyBasisOfBasis]

private lemma det_basis_ne_zero {d : ℕ}
    (b : Module.Basis (Fin d) (InftyField F) (Fin d → InftyField F)) :
    (Matrix.of fun i j ↦ b j i).det ≠ 0 := by
  let P := (Pi.basisFun (InftyField F) (Fin d)).toMatrix b
  have hP : (Matrix.of fun i j ↦ b j i) = P := by
    ext i j; simp [P, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  rw [hP]
  exact left_ne_zero_of_mul_eq_one (by
    rw [← Matrix.det_mul, (Pi.basisFun (InftyField F) (Fin d)).toMatrix_mul_toMatrix_flip b,
      Matrix.det_one])

/-- Every full-rank lattice has strictly positive determinant. -/
theorem latticeDet_pos {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (hΛ : IsInftyLattice Λ) : 0 < latticeDet Λ := by
  obtain ⟨b, hb⟩ := hΛ
  rw [latticeDet_of_basis b hb]
  exact norm_pos_iff.mpr (det_basis_ne_zero b)

/-- Determinant value group: for every full-rank lattice `Λ`, `latticeDet Λ = |F|^k` for some
$k \in \mathbb{Z}$. -/
theorem latticeDet_eq_q_zpow {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (hΛ : IsInftyLattice Λ) : ∃ k : ℤ, latticeDet Λ = (Nat.card F : ℝ) ^ k := by
  obtain ⟨b, hb⟩ := hΛ
  rw [latticeDet_of_basis b hb]
  exact norm_eq_q_zpow F (det_basis_ne_zero b)

/-- The standard lattice `stdInftyLattice F d` has determinant $1$. -/
@[simp]
theorem latticeDet_std (d : ℕ) : latticeDet (stdInftyLattice F d) = 1 := by
  rw [stdInftyLattice, latticeDet_of_basis (Pi.basisFun (InftyField F) (Fin d)) rfl]
  have h1 : (Matrix.of fun i j : Fin d ↦ Pi.basisFun (InftyField F) (Fin d) j i) = 1 := by
    ext i j; simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
  rw [h1, Matrix.det_one, norm_one]

/-- Sublattice index formula: if `Λ₁ ≤ Λ₂` are both full-rank lattices in `Fin d → InftyField F`,
then `latticeDet Λ₁ = [Λ₂ : Λ₁] * latticeDet Λ₂`. -/
theorem latticeDet_sublattice_eq_index_mul {d : ℕ}
    {Λ₁ Λ₂ : Submodule F[X] (Fin d → InftyField F)}
    (hΛ₁ : IsInftyLattice Λ₁) (hΛ₂ : IsInftyLattice Λ₂) (hle : Λ₁ ≤ Λ₂) :
    latticeDet Λ₁ = (Nat.card (Λ₂ ⧸ Λ₁.comap Λ₂.subtype) : ℝ) * latticeDet Λ₂ := by
  obtain ⟨b₁, hb₁⟩ := hΛ₁
  obtain ⟨b₂, hb₂⟩ := hΛ₂
  let pB₁ := polyBasisOfBasis b₁ hb₁
  let pB₂ := polyBasisOfBasis b₂ hb₂
  let N : Submodule F[X] Λ₂ := Λ₁.comap Λ₂.subtype
  let pBN : Module.Basis (Fin d) F[X] N := pB₁.map (Submodule.comapSubtypeEquivOfLe hle).symm
  have h_rank : Module.finrank F[X] N = Module.finrank F[X] Λ₂ := by
    rw [Module.finrank_eq_card_basis pBN, Module.finrank_eq_card_basis pB₂]
  let a := Submodule.smithNormalFormCoeffs pB₂ h_rank
  let b' := Submodule.smithNormalFormTopBasis pB₂ h_rank
  let ab := Submodule.smithNormalFormBotBasis pB₂ h_rank
  have ab_eq := Submodule.smithNormalFormBotBasis_def pB₂ h_rank
  have ha_ne : ∀ j, a j ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero pB₂ h_rank
  let ab₁ : Module.Basis (Fin d) F[X] Λ₁ := ab.map (Submodule.comapSubtypeEquivOfLe hle)
  have hab₁ : ∀ j i, (ab₁ j : Fin d → InftyField F) i =
      (b' j : Fin d → InftyField F) i * algebraMap F[X] (InftyField F) (a j) := fun j i ↦ by
    have hcoe : (ab₁ j : Fin d → InftyField F) = ((ab j : Λ₂) : Fin d → InftyField F) := rfl
    rw [hcoe, ab_eq j]
    simp [a, b', Algebra.smul_def, mul_comm]
  have hcard_quot : ∀ j : Fin d,
      Nat.card (F[X] ⧸ Ideal.span ({a j} : Set F[X])) = Nat.card F ^ (a j).natDegree := fun j ↦ by
    change Nat.card (AdjoinRoot (a j)) = _
    rw [Nat.card_congr (AdjoinRoot.powerBasisAux (ha_ne j)).equivFun.toEquiv, Nat.card_fun,
      Nat.card_fin]
  have hcard : Nat.card (Λ₂ ⧸ N) = ∏ j : Fin d, Nat.card F ^ (a j).natDegree := by
    rw [Nat.card_congr (N.quotientEquivPiSpan pB₂ h_rank).toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun j _ ↦ hcard_quot j
  rw [latticeDet_of_polyBasis ab₁, latticeDet_of_polyBasis b', hcard]
  have hM : (Matrix.of fun i j ↦ (ab₁ j : Fin d → InftyField F) i) =
      (Matrix.of fun i j ↦ (b' j : Fin d → InftyField F) i) *
        Matrix.diagonal fun j ↦ algebraMap F[X] (InftyField F) (a j) := by
    ext i j; simp [Matrix.mul_diagonal, hab₁]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, norm_mul, mul_comm ‖_‖, norm_prod]
  congr 1
  push_cast
  exact Finset.prod_congr rfl fun j _ ↦ norm_polynomial F (ha_ne j)

/-- The $i$-th successive minimum $\lambda_{i+1}(\Lambda)$ ($i \in \mathrm{Fin}\,d$) of a submodule
`Λ` in `Fin d → InftyField F`. -/
def successiveMin {d : ℕ} (Λ : Submodule F[X] (Fin d → InftyField F)) (i : Fin d) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ v : Fin (i.1 + 1) → Fin d → InftyField F,
    (∀ j, v j ∈ Λ) ∧ LinearIndependent (InftyField F) v ∧ ∀ j, ‖v j‖ ≤ r}

/-- Unfolding lemma for `successiveMin`. -/
theorem successiveMin_def {d : ℕ} (Λ : Submodule F[X] (Fin d → InftyField F)) (i : Fin d) :
    successiveMin Λ i = sInf {r : ℝ | 0 < r ∧ ∃ v : Fin (i.1 + 1) → Fin d → InftyField F,
      (∀ j, v j ∈ Λ) ∧ LinearIndependent (InftyField F) v ∧ ∀ j, ‖v j‖ ≤ r} :=
  rfl

/-- Any monotone ultrametrically orthogonal `InftyField F`-linearly independent family spanning `Λ`
over $F[X]$ attains every successive minimum of `Λ`: `‖b i‖ = successiveMin Λ i`. -/
theorem IsOrthogonal.norm_eq_successiveMin_of_monotone {d : ℕ}
    {Λ : Submodule F[X] (Fin d → InftyField F)} {b : Fin d → Fin d → InftyField F}
    (hb_orth : IsOrthogonal b) (hb_li : LinearIndependent (InftyField F) b)
    (hb_span : Submodule.span F[X] (Set.range b) = Λ) (hb_mono : Monotone fun i ↦ ‖b i‖)
    (i : Fin d) :
    ‖b i‖ = successiveMin Λ i := by
  let S := {r : ℝ | 0 < r ∧ ∃ v : Fin (i.1 + 1) → Fin d → InftyField F,
    (∀ j, v j ∈ Λ) ∧ LinearIndependent (InftyField F) v ∧ ∀ j, ‖v j‖ ≤ r}
  have hbi_mem : ‖b i‖ ∈ S := by
    refine ⟨norm_pos_iff.mpr (hb_li.ne_zero i), fun j ↦ b (Fin.castLE i.2 j), ?_,
      hb_li.comp _ (Fin.castLE_injective _), fun j ↦ hb_mono (Fin.le_def.mpr j.is_le)⟩
    intro j; rw [← hb_span]; exact Submodule.subset_span (Set.mem_range_self _)
  refine le_antisymm ?_ (csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ hbi_mem)
  refine le_csInf ⟨‖b i‖, hbi_mem⟩ ?_
  rintro r ⟨-, v, hvΛ, hv_li, hvr⟩
  by_contra hlt; push Not at hlt
  let W : Submodule (InftyField F) (Fin d → InftyField F) :=
    Submodule.span (InftyField F) (Set.range fun k : Fin i.1 ↦ b ⟨k.1, k.2.trans i.2⟩)
  have hvW : ∀ j : Fin (i.1 + 1), v j ∈ W := fun j ↦ by
    have hj_span : v j ∈ Submodule.span F[X] (Set.range b) := hb_span ▸ hvΛ j
    obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun F[X]).mp hj_span
    have hp0 : ∀ k : Fin d, i ≤ k → p k = 0 := fun k hik ↦ by
      by_contra hne
      have h1 : 1 ≤ ‖algebraMap F[X] (InftyField F) (p k)‖ := one_le_norm_poly hne
      have hbi_pos : 0 < ‖b i‖ := norm_pos_iff.mpr (hb_li.ne_zero i)
      have hsum_eq : v j = ∑ m, algebraMap F[X] (InftyField F) (p m) • b m := by
        rw [← hp]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [algebraMap_smul]
      have hle := hb_orth.norm_smul_le (fun m ↦ algebraMap F[X] (InftyField F) (p m)) k
      rw [← hsum_eq] at hle
      have hge : ‖b i‖ ≤ ‖algebraMap F[X] (InftyField F) (p k)‖ * ‖b k‖ := by
        calc ‖b i‖ = 1 * ‖b i‖ := (one_mul _).symm
          _ ≤ ‖algebraMap F[X] (InftyField F) (p k)‖ * ‖b k‖ :=
            mul_le_mul h1 (hb_mono hik) hbi_pos.le (by positivity)
      linarith [hvr j]
    rw [← hp]
    refine sum_mem fun k _ ↦ ?_
    by_cases hlt_k : k.1 < i.1
    · rw [← algebraMap_smul (InftyField F)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k.1, hlt_k⟩, rfl⟩)
    · rw [hp0 k (Fin.le_def.mpr (not_lt.mp hlt_k)), zero_smul]; exact zero_mem W
  let vW : Fin (i.1 + 1) → W := fun j ↦ ⟨v j, hvW j⟩
  have hvW_li : LinearIndependent (InftyField F) vW :=
    LinearIndependent.of_comp W.subtype hv_li
  have hcard_le := hvW_li.fintype_card_le_finrank
  have hfin_le : Module.finrank (InftyField F) W ≤ i.1 :=
    (finrank_range_le_card (R := InftyField F)
      (fun k : Fin i.1 ↦ b ⟨k.1, k.2.trans i.2⟩)).trans_eq (Fintype.card_fin i.1)
  simp only [Fintype.card_fin] at hcard_le
  omega

/-- **Mahler's Reduced Orthogonal Basis Theorem**: every full-rank lattice `Λ` in
`Fin d → InftyField F` admits an ultrametrically orthogonal `InftyField F`-linearly independent
family `ξ` spanning `Λ` over $F[X]$ with `∀ i, ‖ξ i‖ = successiveMin Λ i`. -/
theorem exists_orthogonal_basis_successiveMin {d : ℕ}
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ) :
    ∃ ξ : Fin d → Fin d → InftyField F,
      IsOrthogonal ξ ∧ LinearIndependent (InftyField F) ξ ∧
      Submodule.span F[X] (Set.range ξ) = Λ ∧ ∀ i, ‖ξ i‖ = successiveMin Λ i := by
  classical
  have step : ∀ (W : Submodule (InftyField F) (Fin d → InftyField F)),
      Module.finrank (InftyField F) W < d →
      ∃ x ∈ (Λ : Set (Fin d → InftyField F)) \ (W : Set (Fin d → InftyField F)),
        ∀ y ∈ (Λ : Set (Fin d → InftyField F)) \ (W : Set (Fin d → InftyField F)),
          ‖x‖ ≤ ‖y‖ := by
    intro W hlt
    have hne : ((Λ : Set (Fin d → InftyField F)) \
        (W : Set (Fin d → InftyField F))).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      obtain ⟨b, hb⟩ := hΛ
      have htop : (⊤ : Submodule (InftyField F) (Fin d → InftyField F)) ≤ W := by
        rw [← b.span_eq, Submodule.span_le]
        exact (Submodule.subset_span.trans (hb ▸ hemp))
      have hge := Submodule.finrank_mono htop
      rw [finrank_top, Module.finrank_fin_fun] at hge
      omega
    obtain ⟨y₀, hy₀⟩ := hne
    let S₀ := ((Λ : Set (Fin d → InftyField F)) \ (W : Set (Fin d → InftyField F))) ∩
      Metric.closedBall 0 ‖y₀‖
    have hS₀_fin : S₀.Finite :=
      (hΛ.finite_inter_closedBall ‖y₀‖).subset fun _ ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩
    have hy₀S : y₀ ∈ hS₀_fin.toFinset :=
      hS₀_fin.mem_toFinset.mpr ⟨hy₀, by simp [Metric.mem_closedBall]⟩
    obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image hS₀_fin.toFinset norm ⟨y₀, hy₀S⟩
    have hxS := hS₀_fin.mem_toFinset.mp hx_mem
    refine ⟨x, hxS.1, fun y hy ↦ ?_⟩
    by_cases hyb : ‖y‖ ≤ ‖y₀‖
    · exact hx_min y (hS₀_fin.mem_toFinset.mpr ⟨hy, by simpa [Metric.mem_closedBall] using hyb⟩)
    · exact (hx_min y₀ hy₀S).trans (le_of_not_ge hyb)
  let seq : ∀ k : ℕ, Fin k → Fin d → InftyField F :=
    Nat.rec (fun i ↦ Fin.elim0 i) fun k prev ↦
      let Wk := Submodule.span (InftyField F) (Set.range prev)
      let xk : Fin d → InftyField F :=
        if hk : k < d then
          (step Wk ((finrank_range_le_card (R := InftyField F) prev).trans_lt
            (by simpa [Fintype.card_fin] using hk))).choose
        else 0
      Fin.snoc prev xk
  have seq_init : ∀ {k m : ℕ} (hkm : k ≤ m) (i : Fin k),
      seq m (Fin.castLE hkm i) = seq k i := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => intro i; rfl
    | succ m hkm ih =>
      intro i
      have hsnoc : seq (m + 1) (Fin.castSucc (Fin.castLE hkm i)) = seq m (Fin.castLE hkm i) :=
        Fin.snoc_castSucc _ _ _
      exact hsnoc.trans (ih i)
  let ξ : Fin d → Fin d → InftyField F := seq d
  let W : Fin d → Submodule (InftyField F) (Fin d → InftyField F) :=
    fun i ↦ Submodule.span (InftyField F) (Set.range (seq i.1))
  have hW_eq : ∀ i : Fin d, W i = Submodule.span (InftyField F) (ξ '' {j : Fin d | j < i}) := by
    intro i
    refine congrArg (Submodule.span (InftyField F)) ?_
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj⟩
      exact ⟨⟨j.1, j.2.trans i.2⟩, j.2, (seq_init i.2.le j).trans hj⟩
    · rintro ⟨j, hj, hv⟩
      exact ⟨⟨j.1, hj⟩, (seq_init i.2.le ⟨j.1, hj⟩).symm.trans hv⟩
  have hξ_spec : ∀ i : Fin d,
      ξ i ∈ (Λ : Set (Fin d → InftyField F)) \ (W i : Set (Fin d → InftyField F)) ∧
      ∀ y ∈ (Λ : Set (Fin d → InftyField F)) \ (W i : Set (Fin d → InftyField F)),
        ‖ξ i‖ ≤ ‖y‖ := by
    intro i
    have hi_eq : ξ i = seq (i.1 + 1) (Fin.last i.1) := by
      have h := seq_init i.2 (Fin.last i.1)
      have hcast : Fin.castLE i.2 (Fin.last i.1) = i := Fin.ext rfl
      rw [hcast] at h
      exact h
    have hlt_Wi : Module.finrank (InftyField F) (W i) < d :=
      (finrank_range_le_card (R := InftyField F) (seq i.1)).trans_lt
        (by simp [Fintype.card_fin])
    have hlast : seq (i.1 + 1) (Fin.last i.1) = (step (W i) hlt_Wi).choose := by
      simp [seq, i.2, W, Fin.snoc_last]
    rw [hi_eq, hlast]
    exact (step (W i) hlt_Wi).choose_spec
  have hmono : Monotone fun i : Fin d ↦ ‖ξ i‖ := fun i j hij ↦ by
    have hsub : (W i : Set (Fin d → InftyField F)) ⊆ (W j : Set (Fin d → InftyField F)) := by
      rw [hW_eq i, hW_eq j]
      exact Submodule.span_mono (Set.image_mono fun k (hk : k < i) ↦ hk.trans_le hij)
    exact (hξ_spec i).2 (ξ j) ⟨(hξ_spec j).1.1, fun hWi ↦ (hξ_spec j).1.2 (hsub hWi)⟩
  have hξ_pos : ∀ i : Fin d, 0 < ‖ξ i‖ := fun i ↦
    norm_pos_iff.mpr fun h0 ↦ (hξ_spec i).1.2 (h0 ▸ zero_mem (W i))
  have horth : IsOrthogonal ξ := fun c ↦ by
    refine le_antisymm ?_ ?_
    · refine (norm_sum_le_sup_pi Finset.univ fun i ↦ c i • ξ i).trans_eq ?_
      congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_; ext; simp [norm_smul]
    · let M_nn : ℝ≥0 := Finset.univ.sup fun i ↦ ‖c i‖₊ * ‖ξ i‖₊
      by_cases hM0 : (M_nn : ℝ) = 0
      · rw [hM0]; exact norm_nonneg _
      have hM_pos : 0 < (M_nn : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hM0)
      have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [M_nn, hemp] at hM0
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ fun i ↦ ‖c i‖₊ * ‖ξ i‖₊
      let J := Finset.univ.filter fun i : Fin d ↦ ‖c i‖₊ * ‖ξ i‖₊ = M_nn
      have hJ : J.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩⟩
      let m : Fin d := J.max' hJ
      have hm_eq : ‖c m‖ * ‖ξ m‖ = (M_nn : ℝ) := by
        simpa [coe_nnNorm] using
          congrArg ((↑) : ℝ≥0 → ℝ) (Finset.mem_filter.mp (Finset.max'_mem J hJ)).2
      have hcm0 : c m ≠ 0 := fun h0 ↦ by simp [h0] at hm_eq; exact hM0 hm_eq.symm
      let d_coeff : Fin d → InftyField F := fun i ↦ (c m)⁻¹ * c i
      choose p hp using fun i : Fin d ↦ existsUnique_polynomial_add_norm_lt_one F (d_coeff i)
      let s_lt := Finset.univ.filter (· < m)
      let s_gt := Finset.univ.filter (m < ·)
      let v_lat : Fin d → InftyField F :=
        ξ m + ∑ i ∈ s_lt, algebraMap F[X] (InftyField F) (p i) • ξ i
      let err₂ : Fin d → InftyField F :=
        ∑ i ∈ s_lt, (d_coeff i - algebraMap F[X] (InftyField F) (p i)) • ξ i
      let err₁ : Fin d → InftyField F := ∑ i ∈ s_gt, d_coeff i • ξ i
      have hv_lat_mem : v_lat ∈ (Λ : Set _) \ (W m : Set _) := by
        refine ⟨add_mem (hξ_spec m).1.1 (sum_mem fun i _ ↦ ?_), fun hWm ↦ (hξ_spec m).1.2 ?_⟩
        · rw [algebraMap_smul]; exact Submodule.smul_mem Λ (p i) (hξ_spec i).1.1
        · have hsum_Wm : (∑ i ∈ s_lt, algebraMap F[X] (InftyField F) (p i) • ξ i) ∈ W m := by
            rw [hW_eq m]
            exact sum_mem fun i hi ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
          simpa [v_lat] using sub_mem hWm hsum_Wm
      have hv_ge : ‖ξ m‖ ≤ ‖v_lat‖ := (hξ_spec m).2 v_lat hv_lat_mem
      have herr₂_lt : ‖err₂‖ < ‖ξ m‖ := by
        refine norm_sum_lt_of_forall_lt_pi s_lt _ (hξ_pos m) fun i hi ↦ ?_
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (hmono (Finset.mem_filter.mp hi).2.le)
          (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left (hξ_pos m) (hp i).1)
      have herr₁_lt : ‖err₁‖ < ‖ξ m‖ := by
        refine norm_sum_lt_of_forall_lt_pi s_gt _ (hξ_pos m) fun i hi ↦ ?_
        have hnotJ : i ∉ J := fun hiJ ↦ not_le_of_gt (Finset.mem_filter.mp hi).2 (J.le_max' i hiJ)
        have hlt_M : ‖c i‖ * ‖ξ i‖ < (M_nn : ℝ) := by
          have hle_M : ‖c i‖₊ * ‖ξ i‖₊ ≤ M_nn :=
            Finset.le_sup (f := fun j ↦ ‖c j‖₊ * ‖ξ j‖₊) (Finset.mem_univ i)
          have hne_M : ‖c i‖₊ * ‖ξ i‖₊ ≠ M_nn := fun heq ↦
            hnotJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
          exact_mod_cast lt_of_le_of_ne hle_M hne_M
        rw [norm_smul, show d_coeff i = (c m)⁻¹ * c i from rfl, norm_mul, norm_inv, mul_assoc]
        exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hcm0)).mpr (hlt_M.trans_eq hm_eq.symm)
      have herr_lt : ‖err₂ + err₁‖ < ‖v_lat‖ :=
        ((isNonarchimedean_pi err₂ err₁).trans_lt (max_lt herr₂_lt herr₁_lt)).trans_le hv_ge
      have hz'_decomp : (c m)⁻¹ • (∑ i, c i • ξ i) = v_lat + (err₂ + err₁) := by
        rw [Finset.smul_sum]
        have hpart : (∑ i : Fin d, (c m)⁻¹ • c i • ξ i) =
            (∑ i ∈ s_lt, d_coeff i • ξ i) + d_coeff m • ξ m + ∑ i ∈ s_gt, d_coeff i • ξ i := by
          have hs1 : Finset.univ = insert m (s_lt ∪ s_gt) := by
            ext i; simp only [s_lt, s_gt, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
              Finset.mem_filter, true_and, true_iff]
            rcases lt_trichotomy i m with hlt | rfl | hgt
            · simp [hlt]
            · simp
            · simp [hgt]
          have hdisj : Disjoint s_lt s_gt := Finset.disjoint_left.mpr fun i h1 h2 ↦
            ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2).false
          have hm_not : m ∉ s_lt ∪ s_gt := by simp [s_lt, s_gt]
          simp_rw [smul_smul]
          change (∑ i : Fin d, d_coeff i • ξ i) = _
          rw [hs1, Finset.sum_insert hm_not, Finset.sum_union hdisj]
          abel
        have hd_m : d_coeff m = 1 := inv_mul_cancel₀ hcm0
        have hsplit_lt : (∑ i ∈ s_lt, d_coeff i • ξ i) =
            (∑ i ∈ s_lt, algebraMap F[X] (InftyField F) (p i) • ξ i) + err₂ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← add_smul, add_sub_cancel]
        rw [hpart, hd_m, one_smul, hsplit_lt]
        dsimp only [v_lat, err₁]; abel
      have hz'_norm : ‖(c m)⁻¹ • (∑ i, c i • ξ i)‖ = ‖v_lat‖ := by
        rw [hz'_decomp, norm_add_eq_max_of_ne_pi herr_lt.ne', max_eq_left herr_lt.le]
      calc
        (M_nn : ℝ) = ‖c m‖ * ‖ξ m‖ := hm_eq.symm
        _ ≤ ‖c m‖ * ‖v_lat‖ := mul_le_mul_of_nonneg_left hv_ge (norm_nonneg _)
        _ = ‖c m • ((c m)⁻¹ • ∑ i, c i • ξ i)‖ := by rw [← hz'_norm, ← norm_smul]
        _ = ‖∑ i, c i • ξ i‖ := by rw [smul_inv_smul₀ hcm0]
  have hli : LinearIndependent (InftyField F) ξ :=
    IsOrthogonal.linearIndependent horth fun i ↦ norm_ne_zero_iff.mp (hξ_pos i).ne'
  have hspan : Submodule.span F[X] (Set.range ξ) = Λ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hxΛ ↦ ?_
    · rintro _ ⟨i, rfl⟩; exact (hξ_spec i).1.1
    · let bξ := basisOfLinearIndependentOfCardEqFinrank' ξ hli (by simp)
      have hbξ : ∀ i, bξ i = ξ i := fun i ↦ by simp [bξ]
      let c : Fin d → InftyField F := fun i ↦ bξ.repr x i
      choose p hp using fun i : Fin d ↦ existsUnique_polynomial_add_norm_lt_one F (c i)
      let v : Fin d → InftyField F := ∑ i, p i • ξ i
      have hv_span : v ∈ Submodule.span F[X] (Set.range ξ) :=
        sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hv_Λ : v ∈ Λ :=
        sum_mem fun i _ ↦ Submodule.smul_mem Λ (p i) (hξ_spec i).1.1
      have hx_eq : x = v + ∑ i, (c i - algebraMap F[X] (InftyField F) (p i)) • ξ i := by
        have hrepr := bξ.sum_repr x
        simp only [hbξ] at hrepr
        conv_lhs => rw [← hrepr]
        dsimp only [v, c]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsm : p i • ξ i = algebraMap F[X] (InftyField F) (p i) • ξ i :=
          (algebraMap_smul (InftyField F) (p i) (ξ i)).symm
        rw [hsm, ← add_smul, add_sub_cancel]
      suffices herr0 : (∑ i, (c i - algebraMap F[X] (InftyField F) (p i)) • ξ i) = 0 by
        rw [hx_eq, herr0, add_zero]; exact hv_span
      by_contra hne0
      let r : Fin d → InftyField F := fun i ↦ c i - algebraMap F[X] (InftyField F) (p i)
      have hex_r : (Finset.univ.filter fun i : Fin d ↦ r i ≠ 0).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine hne0 (Finset.sum_eq_zero fun i _ ↦ ?_)
        have hr0 : r i = 0 := by
          by_contra hri
          exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri⟩)
        change r i • ξ i = 0; rw [hr0, zero_smul]
      let m := (Finset.univ.filter fun i : Fin d ↦ r i ≠ 0).max' hex_r
      have hrm : r m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hex_r)).2
      have hle_norm : ‖ξ m‖ ≤ ‖∑ i, r i • ξ i‖ := by
        have hlt_m : ∀ i : Fin d, m < i → r i = 0 := fun i hmi ↦ by
          by_contra hri
          exact not_le_of_gt hmi
            (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri⟩))
        have hy_Λ : (∑ i, r i • ξ i) ∈ Λ := by
          have heq_sub : (∑ i, r i • ξ i) = x - v := eq_sub_of_add_eq' hx_eq.symm
          rw [heq_sub]; exact sub_mem hxΛ hv_Λ
        have hy_notW : (∑ i, r i • ξ i) ∉ W m := fun hWm ↦ by
          have hsub_sum : (∑ i, r i • ξ i) - r m • ξ m =
              ∑ i ∈ Finset.univ.filter (· < m), r i • ξ i := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m), add_sub_cancel_right]
            symm
            refine Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr
              ⟨(Finset.mem_filter.mp hi).2.ne, Finset.mem_univ i⟩) fun i hi hnot ↦ ?_
            have hgt : m < i := lt_of_le_of_ne
              (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
              (Ne.symm (Finset.mem_erase.mp hi).1)
            rw [hlt_m i hgt, zero_smul]
          have hlt_Wm : (∑ i ∈ Finset.univ.filter (· < m), r i • ξ i) ∈ W m := by
            rw [hW_eq m]
            exact sum_mem fun i hi ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
          have hrm_Wm : r m • ξ m ∈ W m := by
            have := sub_mem hWm (hsub_sum ▸ hlt_Wm)
            simpa using this
          exact (hξ_spec m).1.2
            (by simpa [inv_smul_smul₀ hrm] using Submodule.smul_mem (W m) (r m)⁻¹ hrm_Wm)
        exact (hξ_spec m).2 _ ⟨hy_Λ, hy_notW⟩
      have hlt_norm : ‖∑ i, r i • ξ i‖ < ‖ξ m‖ := by
        have hlt_m : ∀ i : Fin d, m < i → r i = 0 := fun i hmi ↦ by
          by_contra hri
          exact not_le_of_gt hmi
            (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri⟩))
        refine norm_sum_lt_of_forall_lt_pi Finset.univ _ (hξ_pos m) fun i _ ↦ ?_
        by_cases hmi : i ≤ m
        · rw [norm_smul]
          exact (mul_le_mul_of_nonneg_left (hmono hmi) (norm_nonneg _)).trans_lt
            (mul_lt_of_lt_one_left (hξ_pos m) (hp i).1)
        · rw [hlt_m i (not_le.mp hmi), zero_smul, norm_zero]; exact hξ_pos m
      linarith
  exact ⟨ξ, horth, hli, hspan,
    fun i ↦ IsOrthogonal.norm_eq_successiveMin_of_monotone horth hli hspan hmono i⟩

/-- **Minkowski's Second Theorem over $F((T^{-1}))$**: for every full-rank lattice `Λ`,
`∏ i, successiveMin Λ i = latticeDet Λ`. -/
theorem prod_successiveMin_eq_latticeDet {d : ℕ}
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ) :
    ∏ i : Fin d, successiveMin Λ i = latticeDet Λ := by
  obtain ⟨ξ, hξ_orth, hξ_li, hξ_span, hξ_min⟩ := exists_orthogonal_basis_successiveMin hΛ
  let bξ := basisOfLinearIndependentOfCardEqFinrank' ξ hξ_li (by simp)
  have hbξ : (Set.range bξ) = Set.range ξ := by simp [bξ]
  rw [latticeDet_of_basis bξ (hbξ ▸ hξ_span.symm)]
  have hM : (Matrix.of fun i j ↦ bξ j i) = Matrix.of fun i j ↦ ξ j i := by ext i j; simp [bξ]
  rw [hM, hξ_orth.norm_det_eq_prod_norm]
  exact Finset.prod_congr rfl fun i _ ↦ (hξ_min i).symm

/-- Every successive minimum of a full-rank lattice is strictly positive. -/
theorem successiveMin_pos {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (hΛ : IsInftyLattice Λ) (i : Fin d) : 0 < successiveMin Λ i := by
  obtain ⟨ξ, -, hξ_li, -, hξ_min⟩ := exists_orthogonal_basis_successiveMin hΛ
  rw [← hξ_min i]
  exact norm_pos_iff.mpr (hξ_li.ne_zero i)

/-- The successive minima of a full-rank lattice are monotone in the index `i : Fin d`. -/
theorem successiveMin_mono {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (hΛ : IsInftyLattice Λ) : Monotone (successiveMin Λ) := by
  intro i j hij
  obtain ⟨b, rfl⟩ := hΛ
  let R : ℝ := max 1 ((Finset.univ.sup (α := ℝ≥0) fun k : Fin d ↦ ‖b k‖₊) : ℝ)
  refine csInf_le_csInf ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨R, zero_lt_one.trans_le (le_max_left _ _),
    fun k ↦ b ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt j.2)⟩,
    fun _ ↦ Submodule.subset_span (Set.mem_range_self _),
    b.linearIndependent.comp _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)), fun k ↦ ?_⟩ ?_
  · refine le_trans ?_ (le_max_right 1 _)
    rw [← coe_nnNorm, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun m : Fin d ↦ ‖b m‖₊) (Finset.mem_univ _)
  · exact fun r ⟨hr, v, hvΛ, hv_li, hvr⟩ ↦
      ⟨hr, fun k ↦ v ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right hij 1)⟩, fun _ ↦ hvΛ _,
        hv_li.comp _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)), fun _ ↦ hvr _⟩

/-- Value group of successive minima: for every full-rank lattice `Λ` and `i : Fin d`,
`successiveMin Λ i = |F|^k` for some $k \in \mathbb{Z}$. -/
theorem successiveMin_eq_q_zpow {d : ℕ} {Λ : Submodule F[X] (Fin d → InftyField F)}
    (hΛ : IsInftyLattice Λ) (i : Fin d) :
    ∃ k : ℤ, successiveMin Λ i = (Nat.card F : ℝ) ^ k := by
  obtain ⟨ξ, -, hξ_li, -, hξ_min⟩ := exists_orthogonal_basis_successiveMin hΛ
  rw [← hξ_min i]
  exact norm_eq_q_zpow_pi (hξ_li.ne_zero i)

/-- The first successive minimum $\lambda_1(\Lambda)$ equals the minimum norm of a nonzero vector
in `Λ`. -/
theorem successiveMin_zero_eq_min_norm {d : ℕ} [NeZero d]
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ) :
    successiveMin Λ ⟨0, NeZero.pos d⟩ = sInf {r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ r = ‖v‖} := by
  obtain ⟨ξ, -, hξ_li, hξ_span, hξ_min⟩ := exists_orthogonal_basis_successiveMin hΛ
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let S := {r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ r = ‖v‖}
  have hmem0 : ‖ξ i₀‖ ∈ S :=
    ⟨ξ i₀, hξ_span ▸ Submodule.subset_span ⟨i₀, rfl⟩, hξ_li.ne_zero i₀, rfl⟩
  have hle1 : sInf S ≤ successiveMin Λ i₀ := by
    rw [← hξ_min i₀]
    exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ hmem0
  have hle2 : successiveMin Λ i₀ ≤ sInf S := by
    refine le_csInf ⟨‖ξ i₀‖, hmem0⟩ ?_
    rintro r ⟨v, hvΛ, hv0, rfl⟩
    have hli1 : LinearIndependent (InftyField F) (fun _ : Fin (i₀.1 + 1) ↦ v) :=
      (show LinearIndependent (InftyField F) (fun _ : Fin 1 ↦ v) from
        linearIndependent_unique_iff.mpr hv0)
    exact csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩
      ⟨norm_pos_iff.mpr hv0, fun _ ↦ v, fun _ ↦ hvΛ, hli1, fun _ ↦ le_rfl⟩
  exact le_antisymm hle2 hle1

/-- Every successive minimum of `stdInftyLattice F d` equals $1$. -/
@[simp]
theorem successiveMin_std (d : ℕ) (i : Fin d) :
    successiveMin (stdInftyLattice F d) i = 1 := by
  have hb := isOrthogonal_basisFun (F := F) d
  have hnorm : ∀ j : Fin d, ‖Pi.basisFun (InftyField F) (Fin d) j‖ = 1 := fun j ↦ by
    simp [Pi.basisFun_apply, Pi.norm_single]
  have hmono : Monotone fun j : Fin d ↦ ‖Pi.basisFun (InftyField F) (Fin d) j‖ := by
    intro _ _ _; simp_rw [hnorm]; exact le_rfl
  rw [← hb.norm_eq_successiveMin_of_monotone (Pi.basisFun (InftyField F) (Fin d)).linearIndependent
    (by rfl) hmono i, hnorm]

private lemma card_lattice_inter_closedBall_eq_prod {d : ℕ}
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ) {r : ℝ} (hr : 0 < r) :
    Nat.card ↥((Λ : Set (Fin d → InftyField F)) ∩ Metric.closedBall 0 r) =
      ∏ i : Fin d, Nat.card {p : F[X] |
        ‖algebraMap F[X] (InftyField F) p‖ ≤ r / successiveMin Λ i} := by
  obtain ⟨ξ, hξ_orth, hξ_li, hξ_span, hξ_min⟩ := exists_orthogonal_basis_successiveMin hΛ
  let bξ := basisOfLinearIndependentOfCardEqFinrank' ξ hξ_li (by simp)
  have hbξ_span : Λ = Submodule.span F[X] (Set.range bξ) := by simpa [bξ] using hξ_span.symm
  let pB : Module.Basis (Fin d) F[X] Λ := polyBasisOfBasis bξ hbξ_span
  have hpB_coe : ∀ i, (pB i : Fin d → InftyField F) = ξ i := fun i ↦ by
    simp [pB, bξ, coe_polyBasisOfBasis]
  have hnorm_iff : ∀ p : Fin d → F[X],
      ‖(pB.equivFun.symm p : Fin d → InftyField F)‖ ≤ r ↔
        ∀ i : Fin d, ‖algebraMap F[X] (InftyField F) (p i)‖ ≤ r / successiveMin Λ i := fun p ↦ by
    have hsum : (pB.equivFun.symm p : Fin d → InftyField F) =
        ∑ i, algebraMap F[X] (InftyField F) (p i) • ξ i := by
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [SetLike.val_smul, hpB_coe, algebraMap_smul]
    rw [hsum, hξ_orth]
    refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · have hi : ((Finset.univ.sup (α := ℝ≥0) fun j ↦
          ‖algebraMap F[X] (InftyField F) (p j)‖₊ * ‖ξ j‖₊ : ℝ≥0) : ℝ) ≤ r := h
      have hle : ‖algebraMap F[X] (InftyField F) (p i)‖ * ‖ξ i‖ ≤ r :=
        le_trans (by exact_mod_cast Finset.le_sup (f := fun j ↦
          ‖algebraMap F[X] (InftyField F) (p j)‖₊ * ‖ξ j‖₊) (Finset.mem_univ i)) hi
      rwa [← hξ_min i, le_div_iff₀ (norm_pos_iff.mpr (hξ_li.ne_zero i))]
    · rw [← NNReal.coe_mk r hr.le, NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      have hi := (le_div_iff₀ (successiveMin_pos hΛ i)).mp (h i)
      rw [← hξ_min i] at hi
      exact_mod_cast hi
  let e1 : ↥((Λ : Set (Fin d → InftyField F)) ∩ Metric.closedBall 0 r) ≃
      {x : Λ // ‖(x : Fin d → InftyField F)‖ ≤ r} :=
    { toFun := fun ⟨x, hxΛ, hxr⟩ ↦ ⟨⟨x, hxΛ⟩, by simpa [Metric.mem_closedBall] using hxr⟩
      invFun := fun ⟨x, hxr⟩ ↦ ⟨x.1, x.2, by simpa [Metric.mem_closedBall] using hxr⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : {x : Λ // ‖(x : Fin d → InftyField F)‖ ≤ r} ≃
      {p : Fin d → F[X] // ∀ i, ‖algebraMap F[X] (InftyField F) (p i)‖ ≤ r / successiveMin Λ i} :=
    Equiv.subtypeEquiv pB.equivFun.toEquiv fun x ↦ by
      rw [← hnorm_iff]; simp
  let e3 :
      {p : Fin d → F[X] // ∀ i, ‖algebraMap F[X] (InftyField F) (p i)‖ ≤ r / successiveMin Λ i} ≃
      ∀ i : Fin d, {q : F[X] | ‖algebraMap F[X] (InftyField F) q‖ ≤ r / successiveMin Λ i} :=
    { toFun := fun ⟨p, hp⟩ i ↦ ⟨p i, hp i⟩
      invFun := fun p ↦ ⟨fun i ↦ (p i).1, fun i ↦ (p i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr ((e1.trans e2).trans e3), Nat.card_pi]

/-- Lattice-point counting bound in closed balls: for every full-rank lattice `Λ` and $r > 0$,
`Nat.card (Λ ∩ closedBall 0 r) ≤ ∏ i, ⌈|F| * r / successiveMin Λ i⌉`. -/
theorem card_lattice_inter_closedBall_le {d : ℕ}
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ) {r : ℝ} (hr : 0 < r) :
    Nat.card ↥((Λ : Set (Fin d → InftyField F)) ∩ Metric.closedBall 0 r) ≤
      ∏ i : Fin d, Nat.ceil ((Nat.card F : ℝ) * r / successiveMin Λ i) := by
  rw [card_lattice_inter_closedBall_eq_prod hΛ hr]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  rw [mul_div_assoc]
  exact card_poly_norm_le_real (div_pos hr (successiveMin_pos hΛ i))

/-- Exact lattice-point count in closed balls of value-group radius $|F|^m$ ($m \in \mathbb{Z}$). -/
theorem card_lattice_inter_closedBall_zpow {d : ℕ}
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ) (m : ℤ) :
    Nat.card ↥((Λ : Set (Fin d → InftyField F)) ∩ Metric.closedBall 0 ((Nat.card F : ℝ) ^ m)) =
      ∏ i : Fin d, Nat.ceil ((Nat.card F : ℝ) * (Nat.card F : ℝ) ^ m / successiveMin Λ i) := by
  rw [card_lattice_inter_closedBall_eq_prod hΛ (zpow_pos q_pos m)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨k, hk⟩ := successiveMin_eq_q_zpow hΛ i
  rw [hk, mul_div_assoc, ← zpow_sub₀ q_ne_zero, card_poly_norm_le_zpow]

/-- The real covering gap of a subset `X` of `Fin d → InftyField F`: supremum of positive radii `r`
admitting a closed ball `closedBall α r` disjoint from `X`. -/
def coveringGap {d : ℕ} (X : Set (Fin d → InftyField F)) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∃ α : Fin d → InftyField F, Disjoint (Metric.closedBall α r) X}

/-- Unfolding lemma for `coveringGap`. -/
theorem coveringGap_def {d : ℕ} (X : Set (Fin d → InftyField F)) :
    coveringGap X =
      sSup {r : ℝ | 0 < r ∧ ∃ α : Fin d → InftyField F, Disjoint (Metric.closedBall α r) X} :=
  rfl

/-- The value-group covering gap of a subset `X` of `Fin d → InftyField F`: supremum of value-group
radii $|F|^m$ ($m \in \mathbb{Z}$) admitting a closed ball `closedBall α (|F|^m)` disjoint from
`X`. -/
def coveringGapVal {d : ℕ} (X : Set (Fin d → InftyField F)) : ℝ :=
  sSup {r : ℝ | (∃ m : ℤ, r = (Nat.card F : ℝ) ^ m) ∧
    ∃ α : Fin d → InftyField F, Disjoint (Metric.closedBall α r) X}

/-- Unfolding lemma for `coveringGapVal`. -/
theorem coveringGapVal_def {d : ℕ} (X : Set (Fin d → InftyField F)) :
    coveringGapVal X = sSup {r : ℝ | (∃ m : ℤ, r = (Nat.card F : ℝ) ^ m) ∧
      ∃ α : Fin d → InftyField F, Disjoint (Metric.closedBall α r) X} :=
  rfl

/-- `coveringGap` is invariant under every surjective isometry of `Fin d → InftyField F`. -/
theorem coveringGap_isometry_invariant {d : ℕ}
    {f : (Fin d → InftyField F) → (Fin d → InftyField F)} (hf_iso : Isometry f)
    (hf_surj : Function.Surjective f) (X : Set (Fin d → InftyField F)) :
    coveringGap (f '' X) = coveringGap X := by
  have hex : ∀ r : ℝ, (∃ β, Disjoint (Metric.closedBall β r) (f '' X)) ↔
      ∃ α, Disjoint (Metric.closedBall α r) X := fun r ↦ by
    refine ⟨fun ⟨β, hβ⟩ ↦ ?_, fun ⟨α, hα⟩ ↦ ⟨f α, ?_⟩⟩
    · obtain ⟨α, rfl⟩ := hf_surj β
      refine ⟨α, Set.disjoint_left.mpr fun x hx hX ↦ Set.disjoint_left.mp hβ ?_ ⟨x, hX, rfl⟩⟩
      simpa [Metric.mem_closedBall, hf_iso.dist_eq] using hx
    · refine Set.disjoint_left.mpr fun y hy ⟨x, hX, hfx⟩ ↦ Set.disjoint_left.mp hα ?_ hX
      rw [Metric.mem_closedBall, ← hf_iso.dist_eq, hfx]
      exact Metric.mem_closedBall.mp hy
  simp_rw [coveringGap_def, hex]

/-- Inhomogeneous lattice covering lemma: for $d \ge 1$ and any full-rank lattice `Λ`, every point
`x` in `Fin d → InftyField F` lies within distance `successiveMin Λ ⟨d - 1, _⟩ / |F|` of `Λ`. -/
theorem exists_mem_lattice_norm_sub_le {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ)
    (x : Fin d → InftyField F) :
    ∃ v ∈ Λ, ‖x - v‖ ≤ successiveMin Λ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ / (Nat.card F : ℝ) := by
  obtain ⟨ξ, -, hξ_li, hξ_span, hξ_min⟩ := exists_orthogonal_basis_successiveMin hΛ
  let bξ := basisOfLinearIndependentOfCardEqFinrank' ξ hξ_li (by simp)
  have hbξ : ∀ i, bξ i = ξ i := fun i ↦ by simp [bξ]
  choose p hp using fun i : Fin d ↦ existsUnique_polynomial_add_norm_lt_one F (bξ.repr x i)
  refine ⟨∑ i, p i • ξ i, ?_, ?_⟩
  · rw [← hξ_span]; exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have hsub : x - ∑ i, p i • ξ i =
        ∑ i, (bξ.repr x i - algebraMap F[X] (InftyField F) (p i)) • ξ i := by
      have hrepr := bξ.sum_repr x
      simp only [hbξ] at hrepr
      conv_lhs => rw [← hrepr]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm : p i • ξ i = algebraMap F[X] (InftyField F) (p i) • ξ i :=
        (algebraMap_smul (InftyField F) (p i) (ξ i)).symm
      rw [hsm, sub_smul]
    rw [hsub]
    let i_last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    have hpos : 0 ≤ successiveMin Λ i_last / (Nat.card F : ℝ) :=
      div_nonneg (successiveMin_pos hΛ i_last).le q_pos.le
    refine (norm_sum_le_sup_pi Finset.univ _).trans ?_
    rw [← NNReal.coe_mk (successiveMin Λ i_last / (Nat.card F : ℝ)) hpos, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    change ‖(bξ.repr x i - algebraMap F[X] (InftyField F) (p i)) • ξ i‖ ≤
      successiveMin Λ i_last / (Nat.card F : ℝ)
    rw [norm_smul, hξ_min i, div_eq_inv_mul]
    exact mul_le_mul (norm_le_inv_q_of_norm_lt_one (hp i).1)
      (successiveMin_mono hΛ (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2)))
      (successiveMin_pos hΛ i).le (by positivity)

private lemma norm_add_eq_max_of_ne_field {x y : InftyField F} (hne : ‖x‖ ≠ ‖y‖) :
    ‖x + y‖ = max ‖x‖ ‖y‖ := by
  have aux : ∀ {u v : InftyField F}, ‖v‖ < ‖u‖ → ‖u + v‖ = max ‖u‖ ‖v‖ := fun {u v} hlt ↦ by
    rw [max_eq_left hlt.le]
    refine le_antisymm ((isNonarchimedean F u v).trans (max_le le_rfl hlt.le)) ?_
    have hge : ‖u‖ ≤ max ‖u + v‖ ‖v‖ := by
      simpa [add_neg_cancel_right, norm_neg] using isNonarchimedean F (u + v) (-v)
    exact (le_max_iff.mp hge).resolve_right (not_le_of_gt hlt)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [add_comm, max_comm]; exact aux hlt
  · exact aux hgt

private lemma coveringGap_and_val_sandwich {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ)
    {ξ : Fin d → Fin d → InftyField F} (hξ_orth : IsOrthogonal ξ)
    (hξ_span : Submodule.span F[X] (Set.range ξ) = Λ)
    (hξ_min : ∀ i, ‖ξ i‖ = successiveMin Λ i)
    {X : Set (Fin d → InftyField F)} (hX_lo : (Λ : Set _) ⊆ X)
    (hX_hi : X ⊆ (Λ : Set _) +
      (Submodule.span (InftyField F) (ξ '' {i : Fin d | i.1 < d - 1}) : Set _)) :
    (Nat.card F : ℝ) * coveringGap X = successiveMin Λ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ∧
    (Nat.card F : ℝ) ^ 2 * coveringGapVal X =
      successiveMin Λ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  let i_last : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let lam_last := successiveMin Λ i_last
  have hlam_pos : 0 < lam_last := successiveMin_pos hΛ i_last
  have hnot_disj : ∀ {r : ℝ}, lam_last / (Nat.card F : ℝ) ≤ r →
      ∀ α, ¬ Disjoint (Metric.closedBall α r) X := fun {r} hr α hdisj ↦ by
    obtain ⟨v, hvΛ, hxv⟩ := exists_mem_lattice_norm_sub_le hd hΛ α
    have hv_ball : v ∈ Metric.closedBall α r := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hxv.trans hr
    exact Set.disjoint_left.mp hdisj hv_ball (hX_lo hvΛ)
  let α₀ : Fin d → InftyField F := (elemT F)⁻¹ • ξ i_last
  have hα₀_disj : ∀ {r : ℝ}, r < lam_last / (Nat.card F : ℝ) →
      Disjoint (Metric.closedBall α₀ r) X := fun {r} hr ↦ by
    refine Set.disjoint_left.mpr fun z hz hXz ↦ ?_
    obtain ⟨v, hvΛ, w, hwH, rfl⟩ := Set.mem_add.mp (hX_hi hXz)
    obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F[X]).mp (hξ_span ▸ hvΛ)
    have hw_sub : w ∈ Submodule.span (InftyField F)
        (Set.range fun j : {i : Fin d // i.1 < d - 1} ↦ ξ j.1) := by
      have heq : (Set.range fun j : {i : Fin d // i.1 < d - 1} ↦ ξ j.1) =
          ξ '' {i : Fin d | i.1 < d - 1} := by ext y; simp
      rwa [heq]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (InftyField F)).mp hw_sub
    let coeff : Fin d → InftyField F := fun i ↦
      algebraMap F[X] (InftyField F) (p i) +
        (if h : i.1 < d - 1 then c ⟨i, h⟩ else 0) -
        (if i = i_last then (elemT F)⁻¹ else 0)
    have hdiff_eq : (∑ i, p i • ξ i) + (∑ j : {i : Fin d // i.1 < d - 1}, c j • ξ j.1) - α₀ =
        ∑ i, coeff i • ξ i := by
      have hw_sum : (∑ j : {i : Fin d // i.1 < d - 1}, c j • ξ j.1) =
          ∑ i : Fin d, (if h : i.1 < d - 1 then c ⟨i, h⟩ else 0) • ξ i := by
        classical
        calc
          (∑ j : {i : Fin d // i.1 < d - 1}, c j • ξ j.1)
              = ∑ j : {i : Fin d // i.1 < d - 1}, ∑ i : Fin d,
                  if j.1 = i then c j • ξ j.1 else 0 :=
                Finset.sum_congr rfl fun j _ ↦ by simp
          _ = ∑ i : Fin d, ∑ j : {i : Fin d // i.1 < d - 1},
                  if j.1 = i then c j • ξ j.1 else 0 := Finset.sum_comm
          _ = ∑ i : Fin d, (if h : i.1 < d - 1 then c ⟨i, h⟩ else 0) • ξ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hi : i.1 < d - 1
              · rw [Finset.sum_eq_single ⟨i, hi⟩]
                · simp [hi]
                · intro j _ hne
                  have hne' : j.1 ≠ i := fun h ↦ hne (Subtype.ext h)
                  simp [hne']
                · simp
              · simp only [hi, ↓reduceDIte, zero_smul]
                exact Finset.sum_eq_zero fun j _ ↦ by
                  simp [show j.1 ≠ i from fun h ↦ hi (h ▸ j.2)]
      have hα_sum : α₀ = ∑ i : Fin d, (if i = i_last then (elemT F)⁻¹ else 0) • ξ i := by
        simp [α₀]
      rw [hw_sum, hα_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← algebraMap_smul (InftyField F), ← add_smul, ← sub_smul]
    have hcoeff_last : (Nat.card F : ℝ)⁻¹ ≤ ‖coeff i_last‖ := by
      have hnot : ¬ (i_last.1 < d - 1) := irrefl (d - 1)
      have hc_eq : coeff i_last = algebraMap F[X] (InftyField F) (p i_last) - (elemT F)⁻¹ := by
        simp [coeff, hnot]
      rw [hc_eq]
      have hinv_norm : ‖(elemT F)⁻¹‖ = (Nat.card F : ℝ)⁻¹ := by rw [norm_inv, norm_elemT]
      rcases eq_or_ne (p i_last) 0 with hp0 | hp_ne
      · simp [hp0, hinv_norm]
      · have hge1 : 1 ≤ ‖algebraMap F[X] (InftyField F) (p i_last)‖ := one_le_norm_poly hp_ne
        have hlt_inv : ‖-(elemT F)⁻¹‖ < ‖algebraMap F[X] (InftyField F) (p i_last)‖ := by
          rw [norm_neg, hinv_norm]
          exact (inv_lt_one_of_one_lt₀ one_lt_q).trans_le hge1
        rw [sub_eq_add_neg, norm_add_eq_max_of_ne_field hlt_inv.ne', max_eq_left hlt_inv.le]
        exact (inv_lt_one_of_one_lt₀ one_lt_q).le.trans hge1
    have hdist_ge : lam_last / (Nat.card F : ℝ) ≤
        dist ((∑ i, p i • ξ i) + (∑ j : {i : Fin d // i.1 < d - 1}, c j • ξ j.1)) α₀ := by
      rw [dist_eq_norm, hdiff_eq]
      calc
        lam_last / (Nat.card F : ℝ) = (Nat.card F : ℝ)⁻¹ * ‖ξ i_last‖ := by
          rw [hξ_min i_last, div_eq_inv_mul]
        _ ≤ ‖coeff i_last‖ * ‖ξ i_last‖ :=
          mul_le_mul_of_nonneg_right hcoeff_last (norm_nonneg _)
        _ ≤ ‖∑ i, coeff i • ξ i‖ := hξ_orth.norm_smul_le coeff i_last
    exact not_lt_of_ge hdist_ge ((Metric.mem_closedBall.mp hz).trans_lt hr)
  refine ⟨?_, ?_⟩
  · have hset : {r : ℝ | 0 < r ∧ ∃ α, Disjoint (Metric.closedBall α r) X} =
        Set.Ioo 0 (lam_last / (Nat.card F : ℝ)) := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      exact ⟨fun ⟨hr0, α, hα⟩ ↦ ⟨hr0, not_le.mp fun hge ↦ hnot_disj hge α hα⟩,
        fun ⟨hr0, hlt⟩ ↦ ⟨hr0, α₀, hα₀_disj hlt⟩⟩
    rw [coveringGap_def, hset, csSup_Ioo (div_pos hlam_pos q_pos), mul_div_cancel₀ _ q_ne_zero]
  · obtain ⟨k, hk⟩ := successiveMin_eq_q_zpow hΛ i_last
    let S_val := {r : ℝ | (∃ m : ℤ, r = (Nat.card F : ℝ) ^ m) ∧
      ∃ α, Disjoint (Metric.closedBall α r) X}
    have hmem_opt : (Nat.card F : ℝ) ^ (k - 2) ∈ S_val := by
      refine ⟨⟨k - 2, rfl⟩, α₀, hα₀_disj ?_⟩
      dsimp only [lam_last]
      rw [hk, div_eq_mul_inv, ← zpow_sub_one₀ q_ne_zero]
      exact zpow_lt_zpow_right₀ one_lt_q (by omega)
    have hub_opt : ∀ r ∈ S_val, r ≤ (Nat.card F : ℝ) ^ (k - 2) := by
      rintro r ⟨⟨m, rfl⟩, α, hα⟩
      have hlt : (Nat.card F : ℝ) ^ m < lam_last / (Nat.card F : ℝ) :=
        not_le.mp fun hge ↦ hnot_disj hge α hα
      dsimp only [lam_last] at hlt
      rw [hk, div_eq_mul_inv, ← zpow_sub_one₀ q_ne_zero, zpow_lt_zpow_iff_right₀ one_lt_q] at hlt
      exact zpow_le_zpow_right₀ one_lt_q.le (by omega)
    have hsup : coveringGapVal X = (Nat.card F : ℝ) ^ (k - 2) :=
      le_antisymm (csSup_le ⟨_, hmem_opt⟩ hub_opt)
        (le_csSup ⟨(Nat.card F : ℝ) ^ (k - 2), hub_opt⟩ hmem_opt)
    rw [hsup, hk, ← zpow_natCast _ 2, ← zpow_add₀ q_ne_zero]
    congr 1; omega

/-- Exact real covering-gap formula for a full-rank lattice:
`|F| * coveringGap Λ = successiveMin Λ ⟨d - 1, _⟩`. -/
theorem natCard_mul_coveringGap_eq_successiveMin_last {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ) :
    (Nat.card F : ℝ) * coveringGap (Λ : Set (Fin d → InftyField F)) =
      successiveMin Λ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  obtain ⟨ξ, hξ_orth, -, hξ_span, hξ_min⟩ := exists_orthogonal_basis_successiveMin hΛ
  exact (coveringGap_and_val_sandwich hd hΛ hξ_orth hξ_span hξ_min Subset.rfl
    fun x hx ↦ Set.mem_add.mpr ⟨x, hx, 0, zero_mem _, add_zero x⟩).1

/-- Exact value-group covering-gap formula for a full-rank lattice:
`|F|^2 * coveringGapVal Λ = successiveMin Λ ⟨d - 1, _⟩`. -/
theorem natCard_sq_mul_coveringGapVal_eq_successiveMin_last {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ) :
    (Nat.card F : ℝ) ^ 2 * coveringGapVal (Λ : Set (Fin d → InftyField F)) =
      successiveMin Λ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  obtain ⟨ξ, hξ_orth, -, hξ_span, hξ_min⟩ := exists_orthogonal_basis_successiveMin hΛ
  exact (coveringGap_and_val_sandwich hd hΛ hξ_orth hξ_span hξ_min Subset.rfl
    fun x hx ↦ Set.mem_add.mpr ⟨x, hx, 0, zero_mem _, add_zero x⟩).2

/-- Hyperplane coset covering-gap formula: for any orthogonal basis `ξ` spanning `Λ` over $F[X]$
with `‖ξ i‖ = successiveMin Λ i` and `H' = span_{K_∞} {ξ i | i < d - 1}`,
`|F| * coveringGap (Λ + H') = successiveMin Λ ⟨d - 1, _⟩`. -/
theorem natCard_mul_coveringGap_add_hyperplane {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ)
    {ξ : Fin d → Fin d → InftyField F} (hξ_orth : IsOrthogonal ξ)
    (hξ_span : Submodule.span F[X] (Set.range ξ) = Λ)
    (hξ_min : ∀ i, ‖ξ i‖ = successiveMin Λ i) :
    (Nat.card F : ℝ) * coveringGap ((Λ : Set (Fin d → InftyField F)) +
      (Submodule.span (InftyField F) (ξ '' {i : Fin d | i.1 < d - 1}) : Set _)) =
      successiveMin Λ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ :=
  (coveringGap_and_val_sandwich hd hΛ hξ_orth hξ_span hξ_min
    (fun x hx ↦ Set.mem_add.mpr ⟨x, hx, 0, zero_mem _, add_zero x⟩) Subset.rfl).1

/-- Value-group hyperplane coset covering-gap formula:
`|F|^2 * coveringGapVal (Λ + H') = successiveMin Λ ⟨d - 1, _⟩`. -/
theorem natCard_sq_mul_coveringGapVal_add_hyperplane {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule F[X] (Fin d → InftyField F)} (hΛ : IsInftyLattice Λ)
    {ξ : Fin d → Fin d → InftyField F} (hξ_orth : IsOrthogonal ξ)
    (hξ_span : Submodule.span F[X] (Set.range ξ) = Λ)
    (hξ_min : ∀ i, ‖ξ i‖ = successiveMin Λ i) :
    (Nat.card F : ℝ) ^ 2 * coveringGapVal ((Λ : Set (Fin d → InftyField F)) +
      (Submodule.span (InftyField F) (ξ '' {i : Fin d | i.1 < d - 1}) : Set _)) =
      successiveMin Λ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ :=
  (coveringGap_and_val_sandwich hd hΛ hξ_orth hξ_span hξ_min
    (fun x hx ↦ Set.mem_add.mpr ⟨x, hx, 0, zero_mem _, add_zero x⟩) Subset.rfl).2

end LatticesAndMahler

/-! ### Non-vacuity and sharpness witnesses over $\mathbb{F}_2$ -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness in dimension $2$ over $\mathbb{F}_2$:
- `stdInftyLattice (ZMod 2) 2` is a full-rank lattice with `latticeDet = 1`,
  `∀ i, successiveMin = 1`, `coveringGap = 1 / 2`, and `coveringGapVal = 1 / 4`;
- `(⊥ : Submodule (ZMod 2)[X] (Fin 2 → InftyField (ZMod 2)))` is not a full-rank lattice;
- there exists a linearly independent pair in `Fin 2 → InftyField (ZMod 2)` that is not
  ultrametrically orthogonal. -/
theorem witness_geometryOfNumbers_zmod2 :
    IsInftyLattice (stdInftyLattice (ZMod 2) 2) ∧
    latticeDet (stdInftyLattice (ZMod 2) 2) = 1 ∧
    (∀ i : Fin 2, successiveMin (stdInftyLattice (ZMod 2) 2) i = 1) ∧
    coveringGap (stdInftyLattice (ZMod 2) 2 : Set (Fin 2 → InftyField (ZMod 2))) = 1 / 2 ∧
    coveringGapVal (stdInftyLattice (ZMod 2) 2 : Set (Fin 2 → InftyField (ZMod 2))) = 1 / 4 ∧
    ¬ IsInftyLattice (⊥ : Submodule (ZMod 2)[X] (Fin 2 → InftyField (ZMod 2))) ∧
    ∃ v : Fin 2 → Fin 2 → InftyField (ZMod 2),
      LinearIndependent (InftyField (ZMod 2)) v ∧ ¬ IsOrthogonal v := by
  have hcard2 : (Nat.card (ZMod 2) : ℝ) = 2 := by simp
  have hcg := natCard_mul_coveringGap_eq_successiveMin_last (F := ZMod 2) (d := 2) (by omega)
    (isInftyLattice_std 2)
  have hcgv := natCard_sq_mul_coveringGapVal_eq_successiveMin_last (F := ZMod 2) (d := 2)
    (by omega) (isInftyLattice_std 2)
  rw [hcard2, successiveMin_std] at hcg hcgv
  refine ⟨isInftyLattice_std 2, latticeDet_std 2, successiveMin_std 2, by linarith, by linarith,
    ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb0 : b 0 ∈ (⊥ : Submodule (ZMod 2)[X] (Fin 2 → InftyField (ZMod 2))) :=
      hb.symm ▸ Submodule.subset_span ⟨0, rfl⟩
    exact b.ne_zero 0 ((Submodule.mem_bot (ZMod 2)[X]).mp hb0)
  · let v : Fin 2 → Fin 2 → InftyField (ZMod 2) :=
      ![Pi.single 0 1, Pi.single 0 (elemT (ZMod 2)) + Pi.single 1 1]
    refine ⟨v, ?_, ?_⟩
    · refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      have hc1 : c 1 = 0 := by simpa [v, Fin.sum_univ_two] using congrFun hc 1
      have hc0 : c 0 = 0 := by simpa [v, Fin.sum_univ_two, hc1] using congrFun hc 0
      intro i; fin_cases i <;> assumption
    · intro horth
      have hle := horth.norm_smul_le ![-elemT (ZMod 2), 1] 1
      have hsum : (∑ j : Fin 2, ![-elemT (ZMod 2), (1 : InftyField (ZMod 2))] j • v j) =
          Pi.single 1 1 := by
        ext i; fin_cases i <;> simp [v, Fin.sum_univ_two]
      have hv1 : (2 : ℝ) ≤ ‖v 1‖ := by
        have h0 := norm_le_pi_norm (v 1) 0
        simpa [v, norm_elemT, hcard2] using h0
      have hcoeff1 : ![-elemT (ZMod 2), (1 : InftyField (ZMod 2))] 1 = 1 := rfl
      rw [hsum, hcoeff1, norm_one, one_mul, Pi.norm_single, norm_one] at hle
      linarith

end Witnesses

end RatFunc.InftyField
