module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Quotient Lattice Metrics, Gram–Schmidt Covolumes, and Hermite Invariants

This module develops foundational geometry-of-numbers results in real normed and inner product
spaces:

* Quotient metric on `E ⧸ L` for discrete additive subgroups `L : AddSubgroup E`, including
  minimum-coset attainment in proper normed spaces.
* Gram determinant factorization into squared Gram–Schmidt norms, sublattice Euclidean volume
  `ZLattice.sublatticeVolume`, and $(D - 1)$-sublattice covolume factorization for `ℤ`-lattices.
* The Hermite invariant $\gamma_D(L)$ (`ZLattice.hermiteInvariant`), the dimension-$D$ Hermite
  constant $\gamma_D$ (`ZLattice.latticeHermite`), Minkowski's convex body theorem
  (`ZLattice.exists_nonzero_mem_of_convex_volume_gt`), and Minkowski's linear upper bound
  $\gamma_D \le 1 + D / 4$ (`ZLattice.latticeHermite_le_one_add_div_four`).

## Main declarations

* `QuotientAddGroup.dist_mk_eq_sInf`, `QuotientAddGroup.dist_mk_le_norm_sub`,
  `QuotientAddGroup.exists_dist_mk_eq_norm_sub`, `QuotientAddGroup.dist_mk_le_iff`,
  `QuotientAddGroup.dist_mk_lt_iff`.
* `InnerProductSpace.det_gram_eq_prod_norm_sq_gramSchmidt`, `ZLattice.sublatticeVolume`,
  `ZLattice.sublatticeVolume_def`, `ZLattice.sublatticeVolume_nonneg`,
  `ZLattice.sublatticeVolume_sq`, `ZLattice.sublatticeVolume_pos_iff`,
  `ZLattice.sublatticeVolume_eq_prod_norm_gramSchmidt`,
  `ZLattice.covolume_eq_prod_norm_gramSchmidt`,
  `ZLattice.covolume_eq_sqrt_det_gram_init_mul_gramSchmidt_last`.
* `ZLattice.exists_nonzero_mem_of_convex_volume_gt`, `ZLattice.hermiteInvariant`,
  `ZLattice.hermiteInvariant_def`, `ZLattice.hermiteInvariant_pos`,
  `ZLattice.hermiteInvariant_comap`, `ZLattice.exists_mem_norm_sq_eq_hermiteInvariant_mul`,
  `ZLattice.hermiteInvariant_le_one_add_div_four`, `ZLattice.latticeHermite`,
  `ZLattice.latticeHermite_def`, `ZLattice.latticeHermite_pos`,
  `ZLattice.hermiteInvariant_le_latticeHermite`, `ZLattice.latticeHermite_le_one_add_div_four`.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace BigOperators Pointwise

/-! ### 1. Quotient metric on `E ⧸ L` and shortest-coset attainment -/

namespace QuotientAddGroup

section General

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)

/-- Strict quotient ball characterization for an additive subgroup of a normed space. -/
theorem dist_mk_lt_iff (a b : E) (r : ℝ) :
    dist (a : E ⧸ L) (b : E ⧸ L) < r ↔ ∃ g ∈ L, ‖a - (b + g)‖ < r := by
  rw [dist_eq_norm]
  change ‖QuotientAddGroup.mk' L a - QuotientAddGroup.mk' L b‖ < r ↔ _
  rw [← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.norm_lt_iff]
  constructor
  · rintro ⟨m, hm, hmr⟩
    have hsub : (a - b) - m ∈ L := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact hm.symm
    refine ⟨(a - b) - m, hsub, ?_⟩
    rw [show a - (b + ((a - b) - m)) = m by abel]
    exact hmr
  · rintro ⟨g, hg, hlt⟩
    refine ⟨a - (b + g), ?_, hlt⟩
    rw [QuotientAddGroup.eq_iff_sub_mem]
    have hmem : (a - (b + g)) - (a - b) = -g := by abel
    simpa [hmem] using L.neg_mem hg

/-- The quotient metric on `E ⧸ L` satisfies
$\mathrm{dist}([a], [b]) = \inf_{g \in L} \|a - (b + g)\|$. -/
theorem dist_mk_eq_sInf (a b : E) :
    dist (a : E ⧸ L) (b : E ⧸ L) = sInf ((fun g : E ↦ ‖a - (b + g)‖) '' (L : Set E)) := by
  rw [dist_eq_norm]
  change ‖QuotientAddGroup.mk' L a - QuotientAddGroup.mk' L b‖ = _
  rw [← map_sub, _root_.quotient_norm_mk_eq]
  congr 1
  ext t
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨-g, L.neg_mem hg, ?_⟩
    dsimp only
    rw [show a - (b + -g) = a - b + g by abel]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨-g, L.neg_mem hg, ?_⟩
    dsimp only
    rw [show a - b + -g = a - (b + g) by abel]

/-- Distance between cosets is bounded above by the norm of any representative difference. -/
theorem dist_mk_le_norm_sub (a b : E) {g : E} (hg : g ∈ L) :
    dist (a : E ⧸ L) (b : E ⧸ L) ≤ ‖a - (b + g)‖ := by
  rw [dist_mk_eq_sInf]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨g, hg, rfl⟩

end General

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E) [DiscreteTopology L]

/-- In a proper normed space, the quotient distance between any two cosets of a discrete additive
subgroup `L` is attained at some lattice vector `g₀ ∈ L`. -/
theorem exists_dist_mk_eq_norm_sub [ProperSpace E] (a b : E) :
    ∃ g₀ ∈ L, dist (a : E ⧸ L) (b : E ⧸ L) = ‖a - (b + g₀)‖ := by
  let d : ℝ := dist (a : E ⧸ L) (b : E ⧸ L)
  have hd_norm : d = ‖QuotientAddGroup.mk' L (a - b)‖ := by
    change dist (a : E ⧸ L) (b : E ⧸ L) = _
    rw [dist_eq_norm]
    change ‖QuotientAddGroup.mk' L a - QuotientAddGroup.mk' L b‖ = _
    rw [← map_sub]
  obtain ⟨s, hsL, hs_lt⟩ := QuotientAddGroup.exists_norm_add_lt L (a - b) zero_lt_one
  rw [← hd_norm] at hs_lt
  let g₁ : E := -s
  have hg₁L : g₁ ∈ L := L.neg_mem hsL
  have hg₁_lt : ‖a - (b + g₁)‖ < d + 1 := by
    rw [show a - (b + g₁) = a - b + s by simp [g₁]; abel]
    exact hs_lt
  let S : Set E := Metric.closedBall (a - b) (d + 1) ∩ (L : Set E)
  have hSfin : S.Finite := AddSubgroup.finite_inter L Metric.isBounded_closedBall
  have hg₁S : g₁ ∈ S := by
    refine ⟨?_, hg₁L⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg,
      show -(g₁ - (a - b)) = a - (b + g₁) by abel]
    exact hg₁_lt.le
  obtain ⟨g₀, hg₀S, hg₀min⟩ :=
    Set.exists_min_image S (fun g ↦ ‖a - (b + g)‖) hSfin ⟨g₁, hg₁S⟩
  refine ⟨g₀, hg₀S.2, ?_⟩
  refine le_antisymm (dist_mk_le_norm_sub L a b hg₀S.2) ?_
  rw [dist_mk_eq_sInf]
  refine le_csInf ⟨‖a - (b + g₀)‖, ⟨g₀, hg₀S.2, rfl⟩⟩ ?_
  rintro _ ⟨g, hgL, rfl⟩
  by_cases hgS : g ∈ S
  · exact hg₀min g hgS
  · have hnotB : g ∉ Metric.closedBall (a - b) (d + 1) := fun h ↦ hgS ⟨h, hgL⟩
    rw [Metric.mem_closedBall, dist_eq_norm, not_le, ← norm_neg,
      show -(g - (a - b)) = a - (b + g) by abel] at hnotB
    have hg0_le : ‖a - (b + g₀)‖ ≤ d + 1 := by
      have hB := hg₀S.1
      rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg,
        show -(g₀ - (a - b)) = a - (b + g₀) by abel] at hB
      exact hB
    exact hg0_le.trans hnotB.le

/-- Non-strict quotient ball characterization for a discrete subgroup of a proper normed space. -/
theorem dist_mk_le_iff [ProperSpace E] (a b : E) (r : ℝ) :
    dist (a : E ⧸ L) (b : E ⧸ L) ≤ r ↔ ∃ g ∈ L, ‖a - (b + g)‖ ≤ r := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, hle⟩ ↦ (dist_mk_le_norm_sub L a b hg).trans hle⟩
  obtain ⟨g₀, hg₀, heq⟩ := exists_dist_mk_eq_norm_sub L a b
  exact ⟨g₀, hg₀, heq ▸ h⟩

end QuotientAddGroup

/-! ### 2. Gram–Schmidt covolume factorization and sublattice volume -/

namespace InnerProductSpace

private lemma gramSchmidt_subtype {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} (v : Fin r → E) {W : Submodule ℝ E} (hvW : ∀ i, v i ∈ W) :
    ∀ k : ℕ, ∀ hk : k < r,
      ((gramSchmidt ℝ (fun j : Fin r ↦ (⟨v j, hvW j⟩ : W)) ⟨k, hk⟩ : W) : E) =
        gramSchmidt ℝ v ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let i : Fin r := ⟨k, hk⟩
    let w : Fin r → W := fun j ↦ ⟨v j, hvW j⟩
    have h1 := eq_sub_of_add_eq (gramSchmidt_def'' ℝ w i).symm
    have h2 := eq_sub_of_add_eq (gramSchmidt_def'' ℝ v i).symm
    change ((gramSchmidt ℝ w i : W) : E) = gramSchmidt ℝ v i
    rw [h1, h2]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j.1 < k := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
    have hgj := ih j.1 hjlt (hjlt.trans hk)
    have hinner : ⟪gramSchmidt ℝ w j, w i⟫ = ⟪gramSchmidt ℝ v j, v i⟫ := by
      simp [w, Submodule.coe_inner, hgj]
    have hnorm : ‖gramSchmidt ℝ w j‖ = ‖gramSchmidt ℝ v j‖ := by
      rw [show ‖gramSchmidt ℝ w j‖ = ‖((gramSchmidt ℝ w j : W) : E)‖ from rfl, hgj]
    rw [hinner, hnorm, hgj]

private lemma gramSchmidt_castSucc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (v : Fin (d + 1) → E) :
    ∀ k : ℕ, ∀ hk : k < d,
      gramSchmidt ℝ (fun i : Fin d ↦ v i.castSucc) ⟨k, hk⟩ =
        gramSchmidt ℝ v (⟨k, hk⟩ : Fin d).castSucc := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let i : Fin d := ⟨k, hk⟩
    let v' : Fin d → E := fun j ↦ v j.castSucc
    have h1 := eq_sub_of_add_eq (gramSchmidt_def'' ℝ v' i).symm
    have h2 := eq_sub_of_add_eq (gramSchmidt_def'' ℝ v i.castSucc).symm
    change gramSchmidt ℝ v' i = gramSchmidt ℝ v i.castSucc
    rw [h1, h2]
    congr 1
    have himap : Finset.Iio i.castSucc = (Finset.Iio i).map Fin.castSuccEmb := by
      ext j
      simp only [Finset.mem_Iio, Finset.mem_map, Fin.castSuccEmb_apply, Fin.lt_def, i]
      constructor
      · intro hj
        exact ⟨⟨j.1, hj.trans hk⟩, hj, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [himap, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j.1 < k := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
    have hgj := ih j.1 hjlt (hjlt.trans hk)
    change _ = _
    rw [hgj]
    rfl

/-- The Gram determinant of any `Fin r`-indexed family in a real inner product space equals the
product of the squared norms of its Gram–Schmidt orthogonalized vectors. -/
theorem det_gram_eq_prod_norm_sq_gramSchmidt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℕ} (v : Fin r → E) :
    (Matrix.gram ℝ v).det = ∏ i : Fin r, ‖gramSchmidt ℝ v i‖ ^ 2 := by
  by_cases hli : LinearIndependent ℝ v
  · let W := Submodule.span ℝ (Set.range v)
    have hWfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have hvW : ∀ i, v i ∈ W := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
    let w : Fin r → W := fun i ↦ ⟨v i, hvW i⟩
    have hwli : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      exact Fintype.linearIndependent_iff.mp hli c (by simpa [w] using congrArg Subtype.val hc)
    have hcard : Module.finrank ℝ W = Fintype.card (Fin r) := by
      have hmap : (Submodule.span ℝ (Set.range w)).map W.subtype = W := by
        rw [Submodule.map_span]
        congr 1
        ext y
        simp [w]
      have htop : Submodule.span ℝ (Set.range w) = ⊤ :=
        Submodule.map_injective_of_injective W.injective_subtype
          (by rw [hmap, Submodule.map_top, Submodule.range_subtype])
      have hfin_span := finrank_span_eq_card hwli
      rwa [htop, finrank_top] at hfin_span
    set o := gramSchmidtOrthonormalBasis hcard w
    have hgram : Matrix.gram ℝ v = Matrix.gram ℝ w := by
      ext i j
      simp [w]
    rw [hgram, o.det_gram_eq_norm_det_sq w]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
    have hdet := gramSchmidtOrthonormalBasis_det hcard w
    change o.toBasis.det w = _ at hdet
    rw [hdet, ← Finset.prod_pow (s := Finset.univ) (f := fun i : Fin r ↦ ⟪o i, w i⟫) 2]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : gramSchmidtNormed ℝ w i ≠ 0 := by
      simpa [gramSchmidtNormed] using gramSchmidt_ne_zero i hwli
    change ⟪o i, w i⟫ ^ 2 = _
    rw [show o i = gramSchmidtNormed ℝ w i from gramSchmidtOrthonormalBasis_apply hcard hne,
      inner_gramSchmidtNormed_eq_norm, ← gramSchmidt_subtype v hvW i.1 i.2]
    rfl
  · have hdet0 : (Matrix.gram ℝ v).det = 0 := by
      by_contra hne
      exact hli (Matrix.linearIndependent_of_det_gram_ne_zero hne)
    rw [hdet0]
    have hzero : ∃ i : Fin r, gramSchmidt ℝ v i = 0 := by
      by_contra! hne
      have hne' : ∀ i : Fin r, gramSchmidtNormed ℝ v i ≠ 0 := fun i ↦ by
        simp [gramSchmidtNormed, hne i]
      have horth : Orthonormal ℝ (gramSchmidtNormed ℝ v) := by
        have horth' := gramSchmidtNormed_orthonormal' (𝕜 := ℝ) v
        refine ⟨fun i ↦ gramSchmidtNormed_unit_length' (hne' i), fun {i j} hij ↦ ?_⟩
        have hne_sub : (⟨i, hne' i⟩ : {k | gramSchmidtNormed ℝ v k ≠ 0}) ≠ ⟨j, hne' j⟩ := by
          simpa [Subtype.ext_iff] using hij
        exact horth'.2 hne_sub
      have hli_gs := horth.linearIndependent
      have hspan_gs := finrank_span_eq_card hli_gs
      rw [span_gramSchmidtNormed_range, span_gramSchmidt] at hspan_gs
      have hli_v : LinearIndependent ℝ v := by
        have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
          FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
        refine linearIndependent_iff_card_le_finrank_span.mpr ?_
        change Fintype.card (Fin r) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v))
        rw [hspan_gs]
      exact hli hli_v
    obtain ⟨i₀, hi₀⟩ := hzero
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

end InnerProductSpace

namespace ZLattice

section CovolumeAndSublattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The $r$-dimensional Euclidean volume spanned by a finite family `x : Fin r → E`, defined as
$\sqrt{\det(\mathrm{Gram}(x))}$. -/
def sublatticeVolume {r : ℕ} (x : Fin r → E) : ℝ :=
  Real.sqrt (Matrix.gram ℝ x).det

theorem sublatticeVolume_def {r : ℕ} (x : Fin r → E) :
    sublatticeVolume x = Real.sqrt (Matrix.gram ℝ x).det := (rfl)

theorem sublatticeVolume_nonneg {r : ℕ} (x : Fin r → E) : 0 ≤ sublatticeVolume x :=
  Real.sqrt_nonneg _

@[simp]
theorem sublatticeVolume_sq {r : ℕ} (x : Fin r → E) :
    sublatticeVolume x ^ 2 = (Matrix.gram ℝ x).det :=
  Real.sq_sqrt (Matrix.posSemidef_gram ℝ x).det_nonneg

theorem sublatticeVolume_pos_iff {r : ℕ} (x : Fin r → E) :
    0 < sublatticeVolume x ↔ LinearIndependent ℝ x := by
  rw [sublatticeVolume_def, Real.sqrt_pos, lt_iff_le_and_ne]
  simp only [(Matrix.posSemidef_gram ℝ x).det_nonneg, true_and, ne_eq, eq_comm (a := (0 : ℝ)),
    Matrix.det_gram_ne_zero_iff_linearIndependent]

theorem sublatticeVolume_eq_prod_norm_gramSchmidt {r : ℕ} (x : Fin r → E) :
    sublatticeVolume x = ∏ i : Fin r, ‖InnerProductSpace.gramSchmidt ℝ x i‖ := by
  have hsq : sublatticeVolume x ^ 2 =
      (∏ i : Fin r, ‖InnerProductSpace.gramSchmidt ℝ x i‖) ^ 2 := by
    rw [sublatticeVolume_sq, InnerProductSpace.det_gram_eq_prod_norm_sq_gramSchmidt,
      Finset.prod_pow]
  exact (pow_left_inj₀ (sublatticeVolume_nonneg x)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) two_ne_zero).mp hsq

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The covolume of a full lattice equals the product of the norms of the Gram–Schmidt
orthogonalization of any `ℤ`-basis. -/
theorem covolume_eq_prod_norm_gramSchmidt (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {n : ℕ} (b : Module.Basis (Fin n) ℤ L) :
    covolume L volume =
      ∏ i : Fin n, ‖InnerProductSpace.gramSchmidt ℝ (fun j ↦ (b j : E)) i‖ := by
  have hsq : covolume L volume ^ 2 =
      (∏ i : Fin n, ‖InnerProductSpace.gramSchmidt ℝ (fun j ↦ (b j : E)) i‖) ^ 2 := by
    rw [covolume_sq_eq_det_gram L b, InnerProductSpace.det_gram_eq_prod_norm_sq_gramSchmidt,
      Finset.prod_pow]
  exact (pow_left_inj₀ (covolume_pos L volume).le
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) two_ne_zero).mp hsq

/-- Factorization of the covolume along the first `d` vectors of a `(d + 1)`-element `ℤ`-basis
and the final Gram–Schmidt vector. -/
theorem covolume_eq_sqrt_det_gram_init_mul_gramSchmidt_last (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {d : ℕ} (b : Module.Basis (Fin (d + 1)) ℤ L) :
    covolume L volume =
      Real.sqrt (Matrix.gram ℝ fun i : Fin d ↦ (b i.castSucc : E)).det *
        ‖InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d)‖ := by
  rw [covolume_eq_prod_norm_gramSchmidt L b, Fin.prod_univ_castSucc, ← sublatticeVolume_def,
    sublatticeVolume_eq_prod_norm_gramSchmidt]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [InnerProductSpace.gramSchmidt_castSucc (fun j ↦ (b j : E)) i.1 i.2]

end CovolumeAndSublattice

/-! ### 3. Minkowski convex body theorem, Hermite invariants, and linear bound -/

section HermiteAndMinkowski

/-- **Minkowski's Convex Body Theorem**: if `L` is a full discrete lattice in a finite-dimensional
real normed space `E` and `S ⊆ E` is a symmetric convex set of finite measure satisfying
`2 ^ finrank ℝ E * covolume L μ < μ.real S`, then `S` contains a nonzero vector of `L`. -/
theorem exists_nonzero_mem_of_convex_volume_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E := by volume_tac)
    [μ.IsAddHaarMeasure] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {S : Set E}
    (hsymm : ∀ x ∈ S, -x ∈ S) (hconv : Convex ℝ S) (hfin : μ S ≠ ⊤)
    (hvol : 2 ^ Module.finrank ℝ E * covolume L μ < μ.real S) :
    ∃ x ∈ L, x ≠ 0 ∧ x ∈ S := by
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
  have hfundL : IsAddFundamentalDomain L F μ := by
    simpa [F] using ZLattice.isAddFundamentalDomain b μ
  have hfund : IsAddFundamentalDomain L.toAddSubgroup F μ :=
    ⟨hfundL.nullMeasurableSet, hfundL.ae_covers, fun x y hxy ↦
      hfundL.aedisjoint (i := ⟨x.1, x.2⟩) (j := ⟨y.1, y.2⟩)
        fun h ↦ hxy (Subtype.ext (congrArg Subtype.val h))⟩
  have hF_top : μ F ≠ ⊤ :=
    (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)).ne
  have hF_eq : μ F = ENNReal.ofReal (covolume L μ) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hfundL, measureReal_def,
      ENNReal.ofReal_toReal hF_top]
  have hS_pos : 0 < μ.real S :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (covolume_pos L μ).le) hvol
  have hmu_lt : μ F * 2 ^ Module.finrank ℝ E < μ S := by
    rw [hF_eq, ← ENNReal.ofReal_toReal hfin]
    have hpow : (2 : ENNReal) ^ Module.finrank ℝ E =
        ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    rw [hpow, ← ENNReal.ofReal_mul (covolume_pos L μ).le, mul_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hS_pos).mpr hvol
  have hcntL : Countable L :=
    Countable.of_equiv (Free.ChooseBasisIndex ℤ L →₀ ℤ) b.repr.toEquiv.symm
  have : Countable L.toAddSubgroup :=
    @Countable.of_equiv L L.toAddSubgroup hcntL
      ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hsymm hconv hmu_lt
  exact ⟨(x : E), x.2, by simpa using hx0, hxS⟩

section NormMin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_mem_norm_min (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hD : 0 < Module.finrank ℝ E) :
    ∃ x₀ ∈ L, x₀ ≠ 0 ∧ ∀ x ∈ L, x ≠ 0 → ‖x₀‖ ≤ ‖x‖ := by
  have hL : L ≠ ⊥ := by
    intro hbot
    have htop : Submodule.span ℝ (L : Set E) = ⊤ := IsZLattice.span_top
    have hspan : (⊤ : Submodule ℝ E) = ⊥ := by
      rw [← htop, hbot]
      simp
    have hfr := congrArg (fun M : Submodule ℝ E ↦ Module.finrank ℝ M) hspan
    simp at hfr
    omega
  exact Submodule.exists_norm_le_of_ne_bot L hL

end NormMin

section HermiteInvariant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Hermite invariant
$\gamma_D(L) = \inf \{ (\|x\| / \mathrm{covol}(L)^{1/D})^2 \mid x \in L \setminus \{0\} \}$. -/
def hermiteInvariant (L : Submodule ℤ E) : ℝ :=
  sInf {(‖x‖ / (covolume L volume) ^ ((1 : ℝ) / Module.finrank ℝ E)) ^ 2 |
    (x : E) (_ : x ∈ L) (_ : x ≠ 0)}

theorem hermiteInvariant_def (L : Submodule ℤ E) :
    hermiteInvariant L =
      sInf {(‖x‖ / (covolume L volume) ^ ((1 : ℝ) / Module.finrank ℝ E)) ^ 2 |
        (x : E) (_ : x ∈ L) (_ : x ≠ 0)} := (rfl)

/-- Attainment of the Hermite invariant: for `0 < finrank ℝ E`, some nonzero `x ∈ L` satisfies
`‖x‖ ^ 2 = hermiteInvariant L * covolume L volume ^ (2 / finrank ℝ E)`. -/
theorem exists_mem_norm_sq_eq_hermiteInvariant_mul (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hD : 0 < Module.finrank ℝ E) :
    ∃ x ∈ L, x ≠ 0 ∧
      ‖x‖ ^ 2 = hermiteInvariant L * (covolume L volume) ^ ((2 : ℝ) / Module.finrank ℝ E) := by
  obtain ⟨x₀, hx₀L, hx₀0, hmin⟩ := exists_mem_norm_min L hD
  let C : ℝ := covolume L volume
  have hC : 0 < C := covolume_pos L volume
  let denom : ℝ := C ^ ((1 : ℝ) / Module.finrank ℝ E)
  have hdenom : 0 < denom := Real.rpow_pos_of_pos hC _
  have hS : hermiteInvariant L = (‖x₀‖ / denom) ^ 2 := by
    rw [hermiteInvariant_def]
    refine le_antisymm ?_ (le_csInf ⟨(‖x₀‖ / denom) ^ 2, x₀, hx₀L, hx₀0, rfl⟩ ?_)
    · exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact sq_nonneg _⟩ ⟨x₀, hx₀L, hx₀0, rfl⟩
    · rintro _ ⟨x, hxL, hx0, rfl⟩
      have hle := hmin x hxL hx0
      gcongr
  refine ⟨x₀, hx₀L, hx₀0, ?_⟩
  rw [hS, div_pow, div_mul_eq_mul_div, show denom ^ 2 = C ^ ((2 : ℝ) / Module.finrank ℝ E) by
    rw [← Real.rpow_natCast denom 2, ← Real.rpow_mul hC.le]; ring_nf]
  change ‖x₀‖ ^ 2 = ‖x₀‖ ^ 2 * C ^ ((2 : ℝ) / Module.finrank ℝ E) /
    C ^ ((2 : ℝ) / Module.finrank ℝ E)
  field_simp [(Real.rpow_pos_of_pos hC _).ne']

/-- The Hermite invariant is strictly positive whenever `0 < finrank ℝ E`. -/
theorem hermiteInvariant_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hD : 0 < Module.finrank ℝ E) : 0 < hermiteInvariant L := by
  obtain ⟨x, -, hx0, heq⟩ := exists_mem_norm_sq_eq_hermiteInvariant_mul L hD
  have hC : 0 < (covolume L volume) ^ ((2 : ℝ) / Module.finrank ℝ E) :=
    Real.rpow_pos_of_pos (covolume_pos L volume) _
  have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  rw [heq] at hsq
  exact pos_of_mul_pos_left hsq hC.le

/-- Pullback along a linear isometry equivalence preserves the Hermite invariant. -/
theorem hermiteInvariant_comap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (e : F ≃ₗᵢ[ℝ] E) :
    hermiteInvariant (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) = hermiteInvariant L := by
  have hcov : covolume (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) volume =
      covolume L volume := by
    let b := Free.chooseBasis ℤ L
    let b' := b.ofZLatticeComap ℝ L e.toLinearEquiv
    have hsq1 := covolume_sq_eq_det_gram (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) b'
    have hsq2 := covolume_sq_eq_det_gram L b
    have hgram : (Matrix.gram ℝ fun i ↦ (b' i : F)) = Matrix.gram ℝ fun i ↦ (b i : E) := by
      ext i j
      simp [Matrix.gram_apply, b', Basis.ofZLatticeComap]
    have hpow : covolume (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) volume ^ 2 =
        covolume L volume ^ 2 := by
      rw [hsq1, hgram, ← hsq2]
    exact (pow_left_inj₀ (covolume_pos _ volume).le (covolume_pos _ volume).le
      two_ne_zero).mp hpow
  have hfr : Module.finrank ℝ F = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq
  rw [hermiteInvariant_def, hermiteInvariant_def, hcov, hfr]
  congr 1
  ext t
  constructor
  · rintro ⟨y, hy, hy0, rfl⟩
    refine ⟨e y, hy, fun h ↦ hy0 (e.injective (by simp [h])), ?_⟩
    simp
  · rintro ⟨x, hx, hx0, rfl⟩
    refine ⟨e.symm x, by simp [hx], fun h ↦ hx0 (e.symm.injective (by simp [h])), ?_⟩
    simp

private lemma vol_euclideanUnitBall_one :
    volume.real (ConvexBody.euclideanUnitBall 1 : Set (EuclideanSpace ℝ (Fin 1))) = 2 := by
  rw [ConvexBody.volume_real_euclideanUnitBall]
  simp only [Nat.cast_one]
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hsq : Real.pi ^ ((1 : ℝ) / 2) = Real.sqrt Real.pi := by rw [Real.sqrt_eq_rpow]
  rw [hsq]
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hp]

private lemma vol_euclideanUnitBall_two :
    volume.real (ConvexBody.euclideanUnitBall 2 : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi := by
  rw [ConvexBody.volume_real_euclideanUnitBall]
  have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
  have hgam : Real.Gamma ((1 : ℕ) + 1 : ℝ) = ((Nat.factorial 1 : ℕ) : ℝ) :=
    Real.Gamma_nat_eq_factorial 1
  simp only [Nat.cast_ofNat, hdiv, Real.rpow_one]
  rw [show (1 : ℝ) + 1 = ((1 : ℕ) + 1 : ℝ) by norm_num, hgam]
  norm_num

private lemma vol_euclideanUnitBall_add_two (d : ℕ) :
    volume.real (ConvexBody.euclideanUnitBall (d + 2) : Set (EuclideanSpace ℝ (Fin (d + 2)))) =
      (2 * Real.pi / ((d : ℝ) + 2)) *
        volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [ConvexBody.volume_real_euclideanUnitBall, ConvexBody.volume_real_euclideanUnitBall]
  have hexp : ((d + 2 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 := by push_cast; ring
  have hne : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
  rw [hexp, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.Gamma_add_one hne]
  have hd2 : ((d : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hd2]

private lemma choose_two_cast (m : ℕ) :
    (((m + 5).choose 2 : ℕ) : ℝ) = ((m : ℝ) + 5) * ((m : ℝ) + 4) / 2 := by
  have h : (m + 5).descFactorial 2 = Nat.factorial 2 * (m + 5).choose 2 :=
    Nat.descFactorial_eq_factorial_mul_choose (m + 5) 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero] at h
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 0 = m + 5 by omega,
    show Nat.factorial 2 = 2 by rfl] at h
  have hR := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hR
  linarith

private lemma choose_three_cast (m : ℕ) :
    (((m + 5).choose 3 : ℕ) : ℝ) = ((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) / 6 := by
  have h : (m + 5).descFactorial 3 = Nat.factorial 3 * (m + 5).choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose (m + 5) 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero] at h
  rw [show m + 5 - 2 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega,
    show m + 5 - 0 = m + 5 by omega, show Nat.factorial 3 = 6 by rfl] at h
  have hR := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hR
  linarith

private lemma choose_four_cast (m : ℕ) :
    (((m + 5).choose 4 : ℕ) : ℝ) =
      ((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m : ℝ) + 2) / 24 := by
  have h : (m + 5).descFactorial 4 = Nat.factorial 4 * (m + 5).choose 4 :=
    Nat.descFactorial_eq_factorial_mul_choose (m + 5) 4
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_zero] at h
  rw [show m + 5 - 3 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 1 = m + 4 by omega, show m + 5 - 0 = m + 5 by omega,
    show Nat.factorial 4 = 24 by rfl] at h
  have hR := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hR
  linarith

private lemma one_add_pow_ge_four_terms (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 + ((m : ℝ) + 5) * x + (((m : ℝ) + 5) * ((m : ℝ) + 4) / 2) * x ^ 2 +
        (((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) / 6) * x ^ 3 +
        (((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m : ℝ) + 2) / 24) * x ^ 4 ≤
      (1 + x) ^ (m + 5) := by
  have hadd : (1 + x) ^ (m + 5) =
      ∑ k ∈ Finset.range (m + 6), x ^ k * ((m + 5).choose k : ℝ) := by
    rw [add_comm 1 x, add_pow]
    simp only [one_pow, mul_one]
  rw [hadd]
  have hsub : ({0, 1, 2, 3, 4} : Finset ℕ) ⊆ Finset.range (m + 6) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k ↦ x ^ k * ((m + 5).choose k : ℝ)) hsub fun k _ _ ↦ by positivity
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, pow_zero, one_mul,
    Nat.choose_zero_right, Nat.cast_one, pow_one, Nat.choose_one_right, Nat.cast_add,
    Nat.cast_ofNat, choose_two_cast, choose_three_cast, choose_four_cast] at hle
  linarith

private lemma step_minkowski_poly (m : ℕ) :
    (8 * (((m : ℝ) + 5) + 2) / (((m : ℝ) + 5) + 6)) ^ 2 ≤
      Real.pi ^ 2 *
        (1 + ((m : ℝ) + 5) * (2 / (((m : ℝ) + 5) + 4)) +
          (((m : ℝ) + 5) * ((m : ℝ) + 4) / 2) * (2 / (((m : ℝ) + 5) + 4)) ^ 2 +
          (((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) / 6) *
            (2 / (((m : ℝ) + 5) + 4)) ^ 3 +
          (((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m : ℝ) + 2) / 24) *
            (2 / (((m : ℝ) + 5) + 4)) ^ 4) := by
  set t : ℝ := (m : ℝ)
  have ht : 0 ≤ t := Nat.cast_nonneg m
  set R4 : ℝ :=
    1 + (t + 5) * (2 / (t + 9)) + ((t + 5) * (t + 4) / 2) * (2 / (t + 9)) ^ 2 +
      ((t + 5) * (t + 4) * (t + 3) / 6) * (2 / (t + 9)) ^ 3 +
      ((t + 5) * (t + 4) * (t + 3) * (t + 2) / 24) * (2 / (t + 9)) ^ 4
  have hR4 : 0 < R4 := by positivity
  have hpi : (314 / 100 : ℝ) < Real.pi := by
    simpa [show (314 / 100 : ℝ) = 3.14 by norm_num] using Real.pi_gt_d2
  have hpi_sq : (314 / 100 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  have hdiff : 0 ≤ (314 / 100 : ℝ) ^ 2 * R4 - (8 * (t + 7) / (t + 11)) ^ 2 := by
    have ht9 : t + 9 ≠ 0 := by positivity
    have ht11 : t + 11 ≠ 0 := by positivity
    have hden : 0 < 7500 * (t + 9) ^ 4 * (t + 11) ^ 2 := by positivity
    have hid : (314 / 100 : ℝ) ^ 2 * R4 - (8 * (t + 7) / (t + 11)) ^ 2 =
        (37629 * t ^ 6 + 1536364 * t ^ 5 + 24701515 * t ^ 4 + 208515708 * t ^ 3 +
          1066412399 * t ^ 2 + 3479538488 * t + 5766559017) /
          (7500 * (t + 9) ^ 4 * (t + 11) ^ 2) := by
      simp only [R4]
      field_simp
      ring
    rw [hid]
    positivity
  have hmul : (314 / 100 : ℝ) ^ 2 * R4 ≤ Real.pi ^ 2 * R4 := by gcongr
  have h1 : (8 * (t + 7) / (t + 11)) ^ 2 ≤ (314 / 100 : ℝ) ^ 2 * R4 := sub_nonneg.mp hdiff
  simpa [t, R4, show (t + 5) + 2 = t + 7 by ring, show (t + 5) + 6 = t + 11 by ring,
    show (t + 5) + 4 = t + 9 by ring] using h1.trans hmul

private lemma pow_le_volume_real_euclideanUnitBall_sq :
    ∀ D : ℕ, 1 ≤ D →
      ((16 : ℝ) / ((D : ℝ) + 4)) ^ D ≤
        (volume.real (ConvexBody.euclideanUnitBall D : Set (EuclideanSpace ℝ (Fin D)))) ^ 2 := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro hD1
    rcases Nat.lt_or_ge D 7 with hlt | hge
    · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      interval_cases D
      · rw [vol_euclideanUnitBall_one]; norm_num
      · rw [vol_euclideanUnitBall_two]; nlinarith
      · rw [vol_euclideanUnitBall_add_two 1, vol_euclideanUnitBall_one]
        norm_num
        nlinarith
      · rw [vol_euclideanUnitBall_add_two 2, vol_euclideanUnitBall_two]
        have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
        norm_num
        nlinarith
      · rw [vol_euclideanUnitBall_add_two 3, vol_euclideanUnitBall_add_two 1,
          vol_euclideanUnitBall_one]
        have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
        norm_num
        nlinarith
      · rw [vol_euclideanUnitBall_add_two 4, vol_euclideanUnitBall_add_two 2,
          vol_euclideanUnitBall_two]
        have hpi27 : (27 : ℝ) < Real.pi ^ 3 := by nlinarith [sq_nonneg Real.pi]
        norm_num
        nlinarith
    · have hDeq : D = (D - 2) + 2 := by omega
      let d : ℕ := D - 2
      have hd5 : 5 ≤ d := by omega
      let m : ℕ := d - 5
      have hdm : d = m + 5 := by omega
      have hdmR : (d : ℝ) = (m : ℝ) + 5 := by exact_mod_cast hdm
      have hih := ih d (by omega) (by omega)
      rw [hDeq, vol_euclideanUnitBall_add_two d]
      change ((16 : ℝ) / (((d + 2 : ℕ) : ℝ) + 4)) ^ (d + 2) ≤
        ((2 * Real.pi / ((d : ℝ) + 2)) *
          volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))) ^ 2
      have hx : 0 ≤ (2 : ℝ) / (((m : ℝ) + 5) + 4) := by positivity
      have hpow_ge := one_add_pow_ge_four_terms m hx
      have hpoly := step_minkowski_poly m
      set R4 : ℝ :=
        1 + ((m : ℝ) + 5) * (2 / (((m : ℝ) + 5) + 4)) +
          (((m : ℝ) + 5) * ((m : ℝ) + 4) / 2) * (2 / (((m : ℝ) + 5) + 4)) ^ 2 +
          (((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) / 6) *
            (2 / (((m : ℝ) + 5) + 4)) ^ 3 +
          (((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m : ℝ) + 2) / 24) *
            (2 / (((m : ℝ) + 5) + 4)) ^ 4
      have hR4_pos : 0 < R4 := by positivity
      have hpoly' : (8 * ((d : ℝ) + 2) / ((d : ℝ) + 6)) ^ 2 ≤ Real.pi ^ 2 * R4 := by
        simpa [hdmR] using hpoly
      have hpow_ge' : R4 ≤ (1 + 2 / ((d : ℝ) + 4)) ^ d := by
        simpa [hdm, hdmR] using hpow_ge
      have h1x_eq : 1 + 2 / ((d : ℝ) + 4) = ((d : ℝ) + 6) / ((d : ℝ) + 4) := by
        have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
        field_simp
        ring
      have hratio_le : (((d : ℝ) + 4) / ((d : ℝ) + 6)) ^ d ≤ R4⁻¹ := by
        rw [← inv_inv (((d : ℝ) + 4) / ((d : ℝ) + 6)), inv_div, inv_pow, ← h1x_eq]
        exact inv_anti₀ hR4_pos hpow_ge'
      have hmain_step :
          ((16 : ℝ) / ((d : ℝ) + 6)) ^ 2 * (((d : ℝ) + 4) / ((d : ℝ) + 6)) ^ d ≤
            (2 * Real.pi / ((d : ℝ) + 2)) ^ 2 := by
        have hstep1 :
            ((16 : ℝ) / ((d : ℝ) + 6)) ^ 2 * (((d : ℝ) + 4) / ((d : ℝ) + 6)) ^ d ≤
              ((16 : ℝ) / ((d : ℝ) + 6)) ^ 2 * R4⁻¹ := by gcongr
        have hstep2 :
            ((16 : ℝ) / ((d : ℝ) + 6)) ^ 2 * R4⁻¹ ≤ (2 * Real.pi / ((d : ℝ) + 2)) ^ 2 := by
          have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
          have hd6 : (d : ℝ) + 6 ≠ 0 := by positivity
          rw [mul_inv_le_iff₀ hR4_pos, div_pow, div_pow]
          have h4 := mul_le_mul_of_nonneg_left hpoly'
            (by positivity : (0 : ℝ) ≤ 4 / ((d : ℝ) + 2) ^ 2)
          have hLHS : 4 / ((d : ℝ) + 2) ^ 2 * (8 * ((d : ℝ) + 2) / ((d : ℝ) + 6)) ^ 2 =
              (16 : ℝ) ^ 2 / ((d : ℝ) + 6) ^ 2 := by
            field_simp [hd2, hd6]
            ring
          have hRHS : 4 / ((d : ℝ) + 2) ^ 2 * (Real.pi ^ 2 * R4) =
              (2 * Real.pi) ^ 2 / ((d : ℝ) + 2) ^ 2 * R4 := by ring
          linarith
        exact hstep1.trans hstep2
      have hsplit : ((16 : ℝ) / (((d + 2 : ℕ) : ℝ) + 4)) ^ (d + 2) =
          (((16 : ℝ) / ((d : ℝ) + 6)) ^ 2 * (((d : ℝ) + 4) / ((d : ℝ) + 6)) ^ d) *
            ((16 : ℝ) / ((d : ℝ) + 4)) ^ d := by
        have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
        have hd6 : (d : ℝ) + 6 ≠ 0 := by positivity
        push_cast
        rw [show (d : ℝ) + 2 + 4 = (d : ℝ) + 6 by ring, mul_assoc, ← mul_pow]
        have hcancel : (((d : ℝ) + 4) / ((d : ℝ) + 6)) * ((16 : ℝ) / ((d : ℝ) + 4)) =
            (16 : ℝ) / ((d : ℝ) + 6) := by
          field_simp [hd4, hd6]
        rw [hcancel, ← pow_add, add_comm 2 d]
      rw [hsplit, mul_pow]
      exact mul_le_mul hmain_step hih (by positivity) (by positivity)

/-- **Minkowski's linear Hermite bound**: for every full discrete lattice `L` in `E`,
$\gamma_D(L) \le 1 + D / 4$ where $D = \dim_{\mathbb{R}} E$. -/
theorem hermiteInvariant_le_one_add_div_four (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : hermiteInvariant L ≤ 1 + (Module.finrank ℝ E : ℝ) / 4 := by
  set D : ℕ := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos D with hD0 | hD
  · have hEmpty : {(‖x‖ / (covolume L volume) ^ ((1 : ℝ) / Module.finrank ℝ E)) ^ 2 |
        (x : E) (_ : x ∈ L) (_ : x ≠ 0)} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro x _ hx0 -
      have hE0 : Subsingleton E := Module.finrank_zero_iff.mp hD0
      exact hx0 (Subsingleton.elim x 0)
    rw [hermiteInvariant_def, hEmpty, Real.sInf_empty]
    positivity
  · let b0 := stdOrthonormalBasis ℝ E
    let iso : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] E := b0.repr.symm
    let L' : Submodule ℤ (EuclideanSpace ℝ (Fin D)) :=
      ZLattice.comap ℝ L iso.toLinearEquiv.toLinearMap
    have hHerm : hermiteInvariant L' = hermiteInvariant L := hermiteInvariant_comap L iso
    rw [← hHerm]
    obtain ⟨v, hvL', hv0, hv_le⟩ := ZLattice.exists_nonzero_mem_norm_le_two_mul_gh L' hD
    set V : ℝ := volume.real (ConvexBody.euclideanUnitBall D : Set (EuclideanSpace ℝ (Fin D)))
    have hV : 0 < V := ConvexBody.volume_real_euclideanUnitBall_pos D
    set C : ℝ := covolume L' volume
    have hC : 0 < C := covolume_pos L' volume
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
    have h_inv_le : hermiteInvariant L' ≤
        (‖v‖ / C ^ ((1 : ℝ) / (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) : ℝ))) ^ 2 := by
      rw [hermiteInvariant_def]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact sq_nonneg _⟩ ⟨v, hvL', hv0, rfl⟩
    simp only [finrank_euclideanSpace_fin] at h_inv_le
    have h_div_le : ‖v‖ / C ^ ((1 : ℝ) / (D : ℝ)) ≤ 2 * V ^ (-(1 : ℝ) / (D : ℝ)) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hC _)]
      exact hv_le
    have h_sq_le : hermiteInvariant L' ≤ 4 * V ^ (-(2 : ℝ) / (D : ℝ)) := by
      calc hermiteInvariant L'
          ≤ (‖v‖ / C ^ ((1 : ℝ) / (D : ℝ))) ^ 2 := h_inv_le
        _ ≤ (2 * V ^ (-(1 : ℝ) / (D : ℝ))) ^ 2 := by
            have h0 : 0 ≤ ‖v‖ / C ^ ((1 : ℝ) / (D : ℝ)) := by positivity
            exact pow_le_pow_left₀ h0 h_div_le 2
        _ = 4 * V ^ (-(2 : ℝ) / (D : ℝ)) := by
            rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_natCast (V ^ _),
              ← Real.rpow_mul hV.le]
            congr 2
            ring
    have h_pow := pow_le_volume_real_euclideanUnitBall_sq D hD
    change ((16 : ℝ) / ((D : ℝ) + 4)) ^ D ≤ V ^ 2 at h_pow
    have h_rpow := Real.rpow_le_rpow (by positivity) h_pow (by positivity : (0 : ℝ) ≤ 1 / (D : ℝ))
    have hLHS : (((16 : ℝ) / ((D : ℝ) + 4)) ^ D) ^ ((1 : ℝ) / (D : ℝ)) =
        (16 : ℝ) / ((D : ℝ) + 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hD_ne,
        Real.rpow_one]
    have hRHS : (V ^ 2) ^ ((1 : ℝ) / (D : ℝ)) = V ^ ((2 : ℝ) / (D : ℝ)) := by
      rw [← Real.rpow_natCast V 2, ← Real.rpow_mul hV.le, mul_one_div]
      simp only [Nat.cast_ofNat]
    rw [hLHS, hRHS] at h_rpow
    have hV2 : 0 < V ^ ((2 : ℝ) / (D : ℝ)) := Real.rpow_pos_of_pos hV _
    have h4 : 4 * V ^ (-(2 : ℝ) / (D : ℝ)) ≤ 1 + (D : ℝ) / 4 := by
      rw [show -(2 : ℝ) / (D : ℝ) = -((2 : ℝ) / (D : ℝ)) by ring, Real.rpow_neg hV.le,
        ← div_eq_mul_inv, div_le_iff₀ hV2]
      have h4' := mul_le_mul_of_nonneg_left h_rpow (by positivity : (0 : ℝ) ≤ ((D : ℝ) + 4) / 4)
      have hlin : ((D : ℝ) + 4) / 4 * (16 / ((D : ℝ) + 4)) = 4 := by
        have hne : (D : ℝ) + 4 ≠ 0 := by positivity
        field_simp
        ring
      have hrhs_eq : ((D : ℝ) + 4) / 4 * V ^ ((2 : ℝ) / (D : ℝ)) =
          (1 + (D : ℝ) / 4) * V ^ ((2 : ℝ) / (D : ℝ)) := by ring
      linarith
    exact h_sq_le.trans h4

end HermiteInvariant

/-- The dimension-$D$ Hermite constant
$\gamma_D = \sup \{\gamma_D(L) \mid L \le \mathbb{R}^D \text{ full discrete lattice}\}$. -/
def latticeHermite (D : ℕ) : ℝ :=
  sSup {hermiteInvariant L | (L : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
    (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)}

theorem latticeHermite_def (D : ℕ) :
    latticeHermite D =
      sSup {hermiteInvariant L | (L : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
        (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)} := (rfl)

private lemma bddAbove_hermiteInvariant (D : ℕ) :
    BddAbove {hermiteInvariant L | (L : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)} := by
  refine ⟨1 + (D : ℝ) / 4, ?_⟩
  rintro _ ⟨L, hD, hL, rfl⟩
  simpa [finrank_euclideanSpace_fin] using hermiteInvariant_le_one_add_div_four L

/-- Every full discrete lattice in any real inner product space `E` of dimension `D` satisfies
`hermiteInvariant L ≤ latticeHermite D`. -/
theorem hermiteInvariant_le_latticeHermite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    hermiteInvariant L ≤ latticeHermite (Module.finrank ℝ E) := by
  let D : ℕ := Module.finrank ℝ E
  let b0 := stdOrthonormalBasis ℝ E
  let iso : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] E := b0.repr.symm
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin D)) :=
    ZLattice.comap ℝ L iso.toLinearEquiv.toLinearMap
  have hHerm : hermiteInvariant L' = hermiteInvariant L := hermiteInvariant_comap L iso
  rw [← hHerm, latticeHermite_def]
  exact le_csSup (bddAbove_hermiteInvariant D) ⟨L', inferInstance, inferInstance, rfl⟩

/-- The dimension-$D$ Hermite constant is strictly positive for `0 < D`. -/
theorem latticeHermite_pos {D : ℕ} (hD : 0 < D) : 0 < latticeHermite D := by
  let o := EuclideanSpace.basisFun (Fin D) ℝ
  let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin D)) := Submodule.span ℤ (Set.range o)
  have hpos : 0 < hermiteInvariant L₀ := by
    apply hermiteInvariant_pos L₀
    simpa using hD
  have hle : hermiteInvariant L₀ ≤ latticeHermite D := by
    simpa [finrank_euclideanSpace_fin] using hermiteInvariant_le_latticeHermite L₀
  exact hpos.trans_le hle

/-- **Minkowski's linear upper bound on Hermite's constant**: $\gamma_D \le 1 + D / 4$ for every
`D : ℕ`. -/
theorem latticeHermite_le_one_add_div_four (D : ℕ) : latticeHermite D ≤ 1 + (D : ℝ) / 4 := by
  rw [latticeHermite_def]
  refine csSup_le ?_ ?_
  · let o := EuclideanSpace.basisFun (Fin D) ℝ
    let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin D)) := Submodule.span ℤ (Set.range o)
    exact ⟨hermiteInvariant L₀, L₀, inferInstance, inferInstance, rfl⟩
  · rintro _ ⟨L, _, _, rfl⟩
    simpa [finrank_euclideanSpace_fin] using hermiteInvariant_le_one_add_div_four L

end HermiteAndMinkowski

end ZLattice
