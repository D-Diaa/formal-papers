module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Convex.Cone.Face.Generation
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Projection Cones and Extremal-Ray Support Bounds

This module defines the Fourier--Motzkin projection cone $\Lambda_D(A)$ associated to a matrix
$A \in \mathbb{K}^{M \times V}$ and an eliminated-variable subset $D \subseteq V$ over a linearly
ordered field $\mathbb{K}$, and establishes its polyhedrality, salience, and extremal-ray support
bounds:

1. **Projection cone and basic properties**: `PaperLib.Optimization.FourierMotzkin.projectionCone`
   models $\Lambda_D(A) = \{\lambda \in \mathbb{K}^M : \lambda \ge 0 \text{ and }
   (A^\top \lambda)_v = 0 \text{ for all } v \in D\}$, together with
   `PaperLib.Optimization.FourierMotzkin.projectionCone_def`,
   `PaperLib.Optimization.FourierMotzkin.mem_projectionCone_iff`, salience
   (`PaperLib.Optimization.FourierMotzkin.projectionCone_salient`), and finite generation via
   Minkowski--Weyl duality (`PaperLib.Optimization.FourierMotzkin.projectionCone_fg`).
2. **Extremal-ray support bound and ray uniqueness**: every nonzero extremal ray generator $\rho$ of
   $\Lambda_D(A)$ satisfies $|\mathrm{supp}(\rho)| \le |D| + 1$
   (`PaperLib.Optimization.FourierMotzkin.card_support_le_of_isFaceOf_projectionCone`), proved via
   rank--nullity on the restricted column map $\mathbb{K}^S \to \mathbb{K}^D$ and an
   $\varepsilon$-perturbation argument; moreover, two nonzero extremal ray generators with identical
   support are positive scalar multiples of one another
   (`PaperLib.Optimization.FourierMotzkin.exists_pos_smul_eq_of_isFaceOf_projectionCone`).
3. **Singly exponential generator bound**: deduplicating a minimal extremal-ray generating set by
   support yields a finite generating set $E$ of $\Lambda_D(A)$ injected into nonempty subsets of
   $M$ of size at most $|D| + 1$, giving
   $|E| \le \sum_{k=1}^{|D|+1} \binom{|M|}{k}$
   (`PaperLib.Optimization.FourierMotzkin.exists_finset_generators_projectionCone`).

## Main definitions

- `PaperLib.Optimization.FourierMotzkin.projectionCone`: the Fourier--Motzkin projection cone
  $\Lambda_D(A)$ as a `PointedCone K (M → K)`.

## Main results

- `PaperLib.Optimization.FourierMotzkin.projectionCone_def`: carrier equality for
  `projectionCone A D`.
- `PaperLib.Optimization.FourierMotzkin.mem_projectionCone_iff`: membership characterization for
  `projectionCone A D`.
- `PaperLib.Optimization.FourierMotzkin.projectionCone_salient`: salience of `projectionCone A D`.
- `PaperLib.Optimization.FourierMotzkin.projectionCone_fg`: finite generation of
  `projectionCone A D`.
- `PaperLib.Optimization.FourierMotzkin.card_support_le_of_isFaceOf_projectionCone`: every nonzero
  extremal ray generator of `projectionCone A D` has support size at most `D.card + 1`.
- `PaperLib.Optimization.FourierMotzkin.exists_pos_smul_eq_of_isFaceOf_projectionCone`: two nonzero
  extremal ray generators with the same support are positive scalar multiples of each other.
- `PaperLib.Optimization.FourierMotzkin.exists_finset_generators_projectionCone`: singly exponential
  bound on a finite generating set of `projectionCone A D`.

## References

- George B. Dantzig and B. Curtis Eaves, *Fourier-Motzkin elimination and its dual*,
  Journal of Combinatorial Theory, Series A **14** (1973), 288--297,
  DOI:10.1016/0097-3165(73)90004-6.
- Branko Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics **221**,
  Springer, New York, 2003, DOI:10.1007/978-1-4613-0019-9.
- Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Graduate Texts in Mathematics **271**, Springer, Cham, 2014, DOI:10.1007/978-3-319-11008-0.
-/

public section

open scoped Matrix

namespace PaperLib.Optimization.FourierMotzkin

/-! ### Projection cone definition, salience, and finite generation -/

section Basic

/-- The Fourier--Motzkin projection cone associated to `A : Matrix M V K` and `D : Finset V`,
consisting of coordinatewise nonnegative vectors `lam : M → K` satisfying `(Aᵀ *ᵥ lam) v = 0` for
all `v ∈ D`. -/
def projectionCone {M V K : Type*} [Fintype M] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (A : Matrix M V K) (D : Finset V) : PointedCone K (M → K) where
  carrier := {lam : M → K | (∀ i, 0 ≤ lam i) ∧ ∀ v ∈ D, (Aᵀ *ᵥ lam) v = 0}
  zero_mem' := ⟨fun _ ↦ le_rfl, fun v _ ↦ by simp⟩
  add_mem' {x y} hx hy := ⟨fun i ↦ add_nonneg (hx.1 i) (hy.1 i), fun v hv ↦ by
    rw [Matrix.mulVec_add, Pi.add_apply, hx.2 v hv, hy.2 v hv, add_zero]⟩
  smul_mem' c {x} hx := ⟨fun i ↦ mul_nonneg c.2 (hx.1 i), fun v hv ↦ by
    rw [← Nonneg.coe_smul, Matrix.mulVec_smul, Pi.smul_apply, hx.2 v hv, smul_zero]⟩

/-- Carrier equality for `projectionCone A D`. -/
lemma projectionCone_def {M V K : Type*} [Fintype M] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (A : Matrix M V K) (D : Finset V) :
    (projectionCone A D : Set (M → K)) =
      {lam : M → K | (∀ i, 0 ≤ lam i) ∧ ∀ v ∈ D, (Aᵀ *ᵥ lam) v = 0} := by
  rfl

/-- Membership characterization for `projectionCone A D`. -/
@[grind =]
lemma mem_projectionCone_iff {M V K : Type*} [Fintype M] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix M V K} {D : Finset V} {lam : M → K} :
    lam ∈ projectionCone A D ↔ (∀ i, 0 ≤ lam i) ∧ ∀ v ∈ D, (Aᵀ *ᵥ lam) v = 0 := by
  rfl

/-- The projection cone `projectionCone A D` is salient (contains no nontrivial line). -/
theorem projectionCone_salient {M V K : Type*} [Fintype M] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix M V K) (D : Finset V) :
    (projectionCone A D : ConvexCone K (M → K)).Salient := by
  intro x hx hx0 hnx
  rw [PointedCone.mem_toConvexCone, mem_projectionCone_iff] at hx hnx
  apply hx0
  ext i
  exact le_antisymm (neg_nonneg.mp (hnx.1 i)) (hx.1 i)

private def dotPairing (M K : Type*) [Fintype M] [Field K] :
    (M → K) →ₗ[K] (M → K) →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ x ⬝ᵥ y
      map_add' := dotProduct_add x
      map_smul' := fun c y ↦ dotProduct_smul c x y }
  map_add' x y := by ext z; simp [add_dotProduct]
  map_smul' c x := by ext z; simp [smul_dotProduct]

/-- The projection cone `projectionCone A D` is finitely generated. -/
theorem projectionCone_fg {M V K : Type*} [Fintype M] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix M V K) (D : Finset V) :
    (projectionCone A D).FG := by
  classical
  let p := dotPairing M K
  let sCoord : Finset (M → K) := Finset.univ.image fun i : M ↦ Pi.single i (1 : K)
  let sPos : Finset (M → K) := D.image fun v i ↦ A i v
  let sNeg : Finset (M → K) := D.image fun v i ↦ -A i v
  let s : Finset (M → K) := sCoord ∪ (sPos ∪ sNeg)
  have hdual : PointedCone.dual p (s : Set (M → K)) = projectionCone A D := by
    ext lam
    simp only [PointedCone.mem_dual, Finset.mem_coe, mem_projectionCone_iff]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
      · have hi : Pi.single i (1 : K) ∈ s :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        simpa [p, dotPairing] using h hi
      · have hp : (fun i ↦ A i v) ∈ s :=
          Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))
        have hn : (fun i ↦ -A i v) ∈ s :=
          Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))
        have h1 : 0 ≤ (Aᵀ *ᵥ lam) v := by
          simpa [p, dotPairing, Matrix.mulVec, dotProduct] using h hp
        have h2 : 0 ≤ -(Aᵀ *ᵥ lam) v := by
          simpa [p, dotPairing, Matrix.mulVec, dotProduct] using h hn
        exact le_antisymm (neg_nonneg.mp h2) h1
    · rintro ⟨hnonneg, hker⟩ x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        simpa [p, dotPairing] using hnonneg i
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
          simpa [p, dotPairing, Matrix.mulVec, dotProduct] using le_of_eq (hker v hv).symm
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
          change 0 ≤ -(fun i ↦ A i v) ⬝ᵥ lam
          rw [neg_dotProduct, neg_nonneg]
          simpa [Matrix.mulVec, dotProduct] using le_of_eq (hker v hv)
  rw [← hdual]
  exact (PointedCone.DualFG.dual_of_finset p s).fg

end Basic

/-! ### Extremal-ray support bound and equal-support ray uniqueness -/

section ExtremalRays

private lemma eq_smul_of_isFaceOf_projectionCone {M V K : Type*} [Fintype M]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix M V K} {D : Finset V}
    {rho mu : M → K} (hrho : rho ≠ 0)
    (hface : (K ∙₊ rho).IsFaceOf (projectionCone A D))
    (hsupp : ∀ i, rho i = 0 → mu i = 0)
    (hker : ∀ v ∈ D, (Aᵀ *ᵥ mu) v = 0) :
    ∃ t : K, mu = t • rho := by
  have hrhoMem : rho ∈ projectionCone A D := hface.le (PointedCone.subset_hull rfl)
  rw [mem_projectionCone_iff] at hrhoMem
  let S : Finset M := Finset.univ.filter fun i : M ↦ rho i ≠ 0
  have hS : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hrho
    ext i
    by_contra hi
    have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simp [hEmpty] at himem
  have hSpos : ∀ i ∈ S, 0 < rho i :=
    fun i hi ↦ lt_of_le_of_ne (hrhoMem.1 i) (Finset.mem_filter.mp hi).2.symm
  let B : K := 1 + S.sup' hS fun i ↦ |mu i| / rho i
  have hBpos : 0 < B := by
    obtain ⟨i₀, hi₀⟩ := hS
    have h0 : 0 ≤ |mu i₀| / rho i₀ := div_nonneg (abs_nonneg _) (hSpos i₀ hi₀).le
    exact lt_add_of_pos_of_le zero_lt_one (h0.trans (Finset.le_sup' (fun i ↦ |mu i| / rho i) hi₀))
  let eps : K := B⁻¹
  have hepsPos : 0 < eps := inv_pos.mpr hBpos
  have hcoord : ∀ i : M, eps * |mu i| ≤ rho i := by
    intro i
    by_cases hi : i ∈ S
    · have hrhoi : 0 < rho i := hSpos i hi
      have hdiv : |mu i| / rho i ≤ B :=
        (Finset.le_sup' (fun j ↦ |mu j| / rho j) hi).trans (le_add_of_nonneg_left zero_le_one)
      have hmul : |mu i| ≤ B * rho i := (div_le_iff₀ hrhoi).mp hdiv
      calc eps * |mu i| ≤ eps * (B * rho i) := mul_le_mul_of_nonneg_left hmul hepsPos.le
        _ = rho i := by simp [eps, hBpos.ne']
    · have hrho0 : rho i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hrho0, hsupp i hrho0]
  have hplus : rho + eps • mu ∈ projectionCone A D := by
    rw [mem_projectionCone_iff]
    refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
    · have h1 : -(eps * mu i) ≤ eps * |mu i| := by
        calc -(eps * mu i) ≤ |eps * mu i| := neg_le_abs (eps * mu i)
          _ = |eps| * |mu i| := abs_mul eps (mu i)
          _ = eps * |mu i| := by rw [abs_of_pos hepsPos]
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hcoord i]
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        hrhoMem.2 v hv, hker v hv, smul_zero, add_zero]
  have hminus : rho - eps • mu ∈ projectionCone A D := by
    rw [mem_projectionCone_iff]
    refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
    · have h1 : eps * mu i ≤ eps * |mu i| := by
        calc eps * mu i ≤ |eps * mu i| := le_abs_self (eps * mu i)
          _ = |eps| * |mu i| := abs_mul eps (mu i)
          _ = eps * |mu i| := by rw [abs_of_pos hepsPos]
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hcoord i]
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
        hrhoMem.2 v hv, hker v hv, smul_zero, sub_zero]
  have hsum2 : (1 : K) • (rho + eps • mu) + (rho - eps • mu) = (2 : K) • rho := by
    ext i
    simp
    ring
  have hmem2 : (1 : K) • (rho + eps • mu) + (rho - eps • mu) ∈ K ∙₊ rho := by
    rw [hsum2]
    exact PointedCone.mem_hull_singleton.mpr ⟨2, by norm_num, rfl⟩
  have hmemPlus : rho + eps • mu ∈ K ∙₊ rho :=
    hface.mem_of_smul_add_mem hplus hminus zero_lt_one hmem2
  obtain ⟨s, -, hs⟩ := PointedCone.mem_hull_singleton.mp hmemPlus
  refine ⟨eps⁻¹ * (s - 1), ?_⟩
  ext i
  have hsi : s * rho i = rho i + eps * mu i := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hs i
  have hmul : eps * mu i = (s - 1) * rho i := by linarith
  calc mu i = eps⁻¹ * (eps * mu i) := by simp [hepsPos.ne']
    _ = eps⁻¹ * ((s - 1) * rho i) := by rw [hmul]
    _ = ((eps⁻¹ * (s - 1)) • rho) i := by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Every nonzero extremal ray generator `rho` of `projectionCone A D` has support of cardinality
at most `D.card + 1`. -/
theorem card_support_le_of_isFaceOf_projectionCone {M V K : Type*} [Fintype M]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix M V K} {D : Finset V}
    {rho : M → K} (hrho : rho ≠ 0)
    (hface : (K ∙₊ rho).IsFaceOf (projectionCone A D)) :
    (Finset.univ.filter fun i : M ↦ rho i ≠ 0).card ≤ D.card + 1 := by
  classical
  have hrhoMem : rho ∈ projectionCone A D := hface.le (PointedCone.subset_hull rfl)
  rw [mem_projectionCone_iff] at hrhoMem
  let S : Finset M := Finset.univ.filter fun i : M ↦ rho i ≠ 0
  by_contra! hlt
  have hSlt : D.card + 1 < S.card := hlt
  let T : (↥S → K) →ₗ[K] (↥D → K) :=
    { toFun := fun mu v ↦ ∑ i : ↥S, mu i * A i.1 v.1
      map_add' := fun mu₁ mu₂ ↦ by
        ext v
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c mu ↦ by
        ext v
        simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hdom : Module.finrank K (↥S → K) = S.card := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hrange : Module.finrank K (LinearMap.range T) ≤ D.card := by
    calc Module.finrank K (LinearMap.range T)
        ≤ Module.finrank K (↥D → K) := (LinearMap.range T).finrank_le
      _ = D.card := by simp [Module.finrank_fintype_fun_eq_card]
  have hkerDim : 2 ≤ Module.finrank K (LinearMap.ker T) := by omega
  let rhoS : ↥S → K := fun i ↦ rho i.1
  have hkerNotLe : ¬ (LinearMap.ker T ≤ K ∙ rhoS) := by
    intro hle
    have h1 : Module.finrank K (LinearMap.ker T) ≤ Module.finrank K (K ∙ rhoS) :=
      Submodule.finrank_mono hle
    have h2 : Module.finrank K (K ∙ rhoS) ≤ 1 := by
      simpa using finrank_span_le_card ({rhoS} : Set (↥S → K))
    linarith [hkerDim, h1, h2]
  rw [IsConcreteLE.not_le_iff_exists] at hkerNotLe
  obtain ⟨mu, hmuKer, hmuNotSpan⟩ := hkerNotLe
  let muExt : M → K := fun i ↦ if hi : i ∈ S then mu ⟨i, hi⟩ else 0
  have hsupp : ∀ i, rho i = 0 → muExt i = 0 := by
    intro i hri
    have hi : i ∉ S := fun h ↦ (Finset.mem_filter.mp h).2 hri
    by_cases h : i ∈ S
    · exact False.elim (hi h)
    · simp [muExt, h]
  have hker : ∀ v ∈ D, (Aᵀ *ᵥ muExt) v = 0 := by
    intro v hv
    have hTv : T mu ⟨v, hv⟩ = 0 := congrFun (LinearMap.mem_ker.mp hmuKer) ⟨v, hv⟩
    have hsum : (Aᵀ *ᵥ muExt) v = ∑ i : ↥S, mu i * A i.1 v := by
      rw [Matrix.mulVec, dotProduct]
      have hsplit : ∑ i : M, Aᵀ v i * muExt i = ∑ i ∈ S, muExt i * A i v := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ S)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), Aᵀ v i * muExt i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hiNot : i ∉ S := (Finset.mem_filter.mp hi).2
          simp [muExt, hiNot]
        rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.transpose_apply, mul_comm]
      rw [hsplit, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [muExt]
    simpa [T] using hsum.trans hTv
  obtain ⟨t, ht⟩ := eq_smul_of_isFaceOf_projectionCone hrho hface hsupp hker
  apply hmuNotSpan
  rw [Submodule.mem_span_singleton]
  refine ⟨t, ?_⟩
  ext i
  have hti : muExt i.1 = (t • rho) i.1 := congrFun ht i.1
  simpa [muExt, rhoS, Pi.smul_apply, smul_eq_mul] using hti.symm

/-- Two nonzero extremal ray generators of `projectionCone A D` with equal support are positive
scalar multiples of one another. -/
theorem exists_pos_smul_eq_of_isFaceOf_projectionCone {M V K : Type*} [Fintype M]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix M V K} {D : Finset V}
    {rho₁ rho₂ : M → K} (hrho₁ : rho₁ ≠ 0) (hrho₂ : rho₂ ≠ 0)
    (hface₁ : (K ∙₊ rho₁).IsFaceOf (projectionCone A D))
    (hface₂ : (K ∙₊ rho₂).IsFaceOf (projectionCone A D))
    (hsupp : (Finset.univ.filter fun i ↦ rho₁ i ≠ 0) =
      (Finset.univ.filter fun i ↦ rho₂ i ≠ 0)) :
    ∃ c : K, 0 < c ∧ rho₂ = c • rho₁ := by
  have hmem₁ : rho₁ ∈ projectionCone A D := hface₁.le (PointedCone.subset_hull rfl)
  have hmem₂ : rho₂ ∈ projectionCone A D := hface₂.le (PointedCone.subset_hull rfl)
  rw [mem_projectionCone_iff] at hmem₁ hmem₂
  have hsuppDiff : ∀ i, rho₁ i = 0 → (rho₂ - rho₁) i = 0 := by
    intro i hi₁
    have hnot₁ : i ∉ Finset.univ.filter fun j ↦ rho₁ j ≠ 0 := by
      simp [hi₁]
    have hnot₂ : i ∉ Finset.univ.filter fun j ↦ rho₂ j ≠ 0 := hsupp ▸ hnot₁
    have hi₂ : rho₂ i = 0 := by
      by_contra hne
      exact hnot₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hi₁, hi₂]
  have hkerDiff : ∀ v ∈ D, (Aᵀ *ᵥ (rho₂ - rho₁)) v = 0 := by
    intro v hv
    rw [Matrix.mulVec_sub, Pi.sub_apply, hmem₂.2 v hv, hmem₁.2 v hv, sub_zero]
  obtain ⟨t, ht⟩ := eq_smul_of_isFaceOf_projectionCone hrho₁ hface₁ hsuppDiff hkerDiff
  let c : K := 1 + t
  have hceq : rho₂ = c • rho₁ := by
    ext i
    have hti : rho₂ i - rho₁ i = t * rho₁ i := by
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun ht i
    have hci : rho₂ i = (1 + t) * rho₁ i := by linarith
    simpa [c, Pi.smul_apply, smul_eq_mul] using hci
  have hcpos : 0 < c := by
    by_contra hle
    push Not at hle
    apply hrho₂
    ext i
    have h2 : 0 ≤ rho₂ i := hmem₂.1 i
    have h1 : 0 ≤ rho₁ i := hmem₁.1 i
    have hmul : c * rho₁ i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h1
    have hci : rho₂ i = c * rho₁ i := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hceq i
    exact le_antisymm (hci ▸ hmul) h2
  exact ⟨c, hcpos, hceq⟩

end ExtremalRays

/-! ### Singly exponential generator bound -/

section ExponentialBound

private lemma exists_dedup_finset_generators {M V K : Type*} [Fintype M]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix M V K} {D : Finset V}
    (E₀ : Finset (M → K))
    (hface : ∀ rho ∈ E₀, rho ≠ 0 ∧ (K ∙₊ rho).IsFaceOf (projectionCone A D)) :
    ∃ E : Finset (M → K),
      E ⊆ E₀ ∧
      PointedCone.hull K (E : Set (M → K)) = PointedCone.hull K (E₀ : Set (M → K)) ∧
      Set.InjOn (fun rho : M → K ↦ Finset.univ.filter fun i ↦ rho i ≠ 0) (E : Set (M → K)) := by
  classical
  induction E₀ using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, rfl, by simp⟩
  | @insert rho s hnotin ih =>
    have hfaceS : ∀ x ∈ s, x ≠ 0 ∧ (K ∙₊ x).IsFaceOf (projectionCone A D) :=
      fun x hx ↦ hface x (Finset.mem_insert_of_mem hx)
    obtain ⟨E, hEs, hhull, hinj⟩ := ih hfaceS
    let supp : (M → K) → Finset M := fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0
    by_cases hex : ∃ rho' ∈ E, supp rho' = supp rho
    · obtain ⟨rho', hrho'E, hsuppEq⟩ := hex
      refine ⟨E, hEs.trans (Finset.subset_insert _ _), le_antisymm ?_ ?_, hinj⟩
      · exact Submodule.span_mono (Finset.coe_subset.mpr (hEs.trans (Finset.subset_insert _ _)))
      · rw [PointedCone.hull, Finset.coe_insert, Submodule.span_insert, ← PointedCone.hull, hhull]
        refine sup_le ?_ le_rfl
        rw [Submodule.span_singleton_le_iff_mem]
        have hrhoFace := hface rho (Finset.mem_insert_self _ _)
        have hrho'Face := hfaceS rho' (hEs hrho'E)
        obtain ⟨c, hcpos, rfl⟩ := exists_pos_smul_eq_of_isFaceOf_projectionCone
          hrho'Face.1 hrhoFace.1 hrho'Face.2 hrhoFace.2 hsuppEq
        exact PointedCone.smul_mem _ hcpos.le (PointedCone.subset_hull (hEs hrho'E))
    · refine ⟨insert rho E, Finset.insert_subset_insert rho hEs, ?_, ?_⟩
      · rw [PointedCone.hull] at hhull ⊢
        rw [Finset.coe_insert, Submodule.span_insert, hhull, ← Submodule.span_insert,
          ← Finset.coe_insert]
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact False.elim (hex ⟨y, hy, hxy.symm⟩)
        · exact False.elim (hex ⟨x, hx, hxy⟩)
        · exact hinj hx hy hxy

/-- Every projection cone `projectionCone A D` is generated by a finite set `E` of nonzero vectors
whose supports have cardinality at most `D.card + 1` and are pairwise distinct, yielding the singly
exponential bound `E.card ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose (Fintype.card M) k`. -/
theorem exists_finset_generators_projectionCone {M V K : Type*} [Fintype M]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix M V K) (D : Finset V) :
    ∃ E : Finset (M → K),
      PointedCone.hull K (E : Set (M → K)) = projectionCone A D ∧
      (∀ rho ∈ E, rho ≠ 0 ∧ (Finset.univ.filter fun i ↦ rho i ≠ 0).card ≤ D.card + 1) ∧
      Set.InjOn (fun rho : M → K ↦ Finset.univ.filter fun i ↦ rho i ≠ 0)
        (E : Set (M → K)) ∧
      E.card ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose (Fintype.card M) k := by
  classical
  obtain ⟨E₀, hE₀hull, hE₀face⟩ := PointedCone.FG.exists_finset_hull_eq_isFaceOf
    (projectionCone_fg A D) (projectionCone_salient A D)
  obtain ⟨E, hEE₀, hEhull, hEinj⟩ := exists_dedup_finset_generators E₀ hE₀face
  have hEprop : ∀ rho ∈ E, rho ≠ 0 ∧ (Finset.univ.filter fun i ↦ rho i ≠ 0).card ≤ D.card + 1 := by
    intro rho hrho
    obtain ⟨hrhoNe, hrhoFace⟩ := hE₀face rho (hEE₀ hrho)
    exact ⟨hrhoNe, card_support_le_of_isFaceOf_projectionCone hrhoNe hrhoFace⟩
  refine ⟨E, hEhull.trans hE₀hull, hEprop, hEinj, ?_⟩
  let supp : (M → K) → Finset M := fun rho ↦ Finset.univ.filter fun i ↦ rho i ≠ 0
  let F : Finset (Finset M) :=
    (Finset.Icc 1 (D.card + 1)).biUnion fun k ↦ (Finset.univ : Finset M).powersetCard k
  have hMapsTo : ∀ rho ∈ E, supp rho ∈ F := by
    intro rho hrho
    obtain ⟨hrhoNe, hcardLe⟩ := hEprop rho hrho
    have hpos : 1 ≤ (supp rho).card := by
      by_contra hlt
      have hzero : (supp rho).card = 0 := by omega
      rw [Finset.card_eq_zero] at hzero
      apply hrhoNe
      ext i
      by_contra hi
      have himem : i ∈ supp rho := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hzero] at himem
      simp at himem
    refine Finset.mem_biUnion.mpr ⟨(supp rho).card, Finset.mem_Icc.mpr ⟨hpos, hcardLe⟩, ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  calc E.card
      ≤ F.card := Finset.card_le_card_of_injOn supp hMapsTo hEinj
    _ ≤ ∑ k ∈ Finset.Icc 1 (D.card + 1),
          ((Finset.univ : Finset M).powersetCard k).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.Icc 1 (D.card + 1), Nat.choose (Fintype.card M) k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.card_powersetCard, Finset.card_univ]

end ExponentialBound

/-! ### Concrete positive and negative witnesses on `Fin 2` / `ℚ` -/

section Witnesses

/-- Positive membership witness on `Fin 2` / `ℚ`: `(1, 1)` belongs to `projectionCone A {0}` when
column `0` of `A` is `(1, -1)`. -/
private theorem exists_mem_projectionCone_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (lam : Fin 2 → ℚ),
      lam ≠ 0 ∧ lam ∈ projectionCone A ({0} : Finset (Fin 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then -1 else 0
  refine ⟨A, fun _ ↦ 1, fun h ↦ by have h0 := congrFun h 0; norm_num at h0, ?_⟩
  rw [mem_projectionCone_iff]
  refine ⟨fun _ ↦ zero_le_one, fun v hv ↦ ?_⟩
  rw [Finset.mem_singleton] at hv
  subst hv
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Negative membership witness on `Fin 2` / `ℚ`: `(-1, 0)` violates coordinatewise nonnegativity
and therefore does not belong to `projectionCone A {0}`. -/
private theorem exists_not_mem_projectionCone_neg_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (lam : Fin 2 → ℚ),
      lam ∉ projectionCone A ({0} : Finset (Fin 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then -1 else 0
  refine ⟨A, fun i ↦ if i = 0 then -1 else 0, fun h ↦ ?_⟩
  have h0 := (mem_projectionCone_iff.mp h).1 0
  norm_num at h0

/-- Negative membership witness on `Fin 2` / `ℚ`: `(1, 2)` is coordinatewise nonnegative yet fails
`(Aᵀ *ᵥ lam) 0 = 0`, so it does not belong to `projectionCone A {0}`. -/
private theorem exists_not_mem_projectionCone_nonzero_mulVec_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (lam : Fin 2 → ℚ), (∀ i, 0 ≤ lam i) ∧
      lam ∉ projectionCone A ({0} : Finset (Fin 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then -1 else 0
  refine ⟨A, fun i ↦ if i = 0 then 1 else 2, fun i ↦ by fin_cases i <;> norm_num, fun h ↦ ?_⟩
  have h0 := (mem_projectionCone_iff.mp h).2 0 (Finset.mem_singleton_self 0)
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

/-- Positive extremal-ray witness on `Fin 2` / `ℚ`: `(1, 1)` spans a face of
`projectionCone A {0}` attaining the support bound `D.card + 1 = 2`. -/
private theorem exists_isFaceOf_projectionCone_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (rho : Fin 2 → ℚ), rho ≠ 0 ∧
      (ℚ ∙₊ rho).IsFaceOf (projectionCone A ({0} : Finset (Fin 2))) ∧
      (Finset.univ.filter fun i : Fin 2 ↦ rho i ≠ 0).card = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then -1 else 0
  let rho : Fin 2 → ℚ := fun _ ↦ 1
  refine ⟨A, rho, fun h ↦ by have h0 := congrFun h 0; norm_num at h0, ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := PointedCone.mem_hull_singleton.mp hx
    refine (projectionCone A {0}).smul_mem hc ?_
    rw [mem_projectionCone_iff]
    refine ⟨fun _ ↦ zero_le_one, fun v hv ↦ ?_⟩
    rw [Finset.mem_singleton] at hv
    subst hv
    simp [rho, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro x y a hx _ _ _
    rw [mem_projectionCone_iff] at hx
    have h0 : 0 ≤ x 0 := hx.1 0
    have heq : (Aᵀ *ᵥ x) 0 = 0 := hx.2 0 (Finset.mem_singleton_self 0)
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at heq
    have hx1 : x 1 = x 0 := by linarith
    refine PointedCone.mem_hull_singleton.mpr ⟨x 0, h0, ?_⟩
    ext i
    fin_cases i <;> simp [rho, hx1]
  · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ rho i ≠ 0) = Finset.univ := by
      ext i
      fin_cases i <;> simp [rho]
    rw [hfilt, Finset.card_fin]

/-- Negative extremal-ray witness on `Fin 2` / `ℚ`: `(1, 1)` lies in `projectionCone A ∅`
(the full nonnegative orthant) as the sum of `(1, 0)` and `(0, 1)`, so it does not span a
face. -/
private theorem exists_not_isFaceOf_projectionCone_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (rho : Fin 2 → ℚ),
      rho ∈ projectionCone A ∅ ∧ rho ≠ 0 ∧
      ¬ (ℚ ∙₊ rho).IsFaceOf (projectionCone A ∅) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then -1 else 0
  let rho : Fin 2 → ℚ := fun _ ↦ 1
  let e₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℚ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨A, rho, by rw [mem_projectionCone_iff]; exact ⟨fun _ ↦ zero_le_one, by simp⟩,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0, fun hface ↦ ?_⟩
  have he₀ : e₀ ∈ projectionCone A ∅ := by
    rw [mem_projectionCone_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [e₀], by simp⟩
  have he₁ : e₁ ∈ projectionCone A ∅ := by
    rw [mem_projectionCone_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp [e₁], by simp⟩
  have hsum : (1 : ℚ) • e₀ + e₁ = rho := by
    ext i
    fin_cases i <;> simp [e₀, e₁, rho]
  have hmem : (1 : ℚ) • e₀ + e₁ ∈ ℚ ∙₊ rho := by
    rw [hsum]
    exact PointedCone.subset_hull rfl
  obtain ⟨c, -, hc⟩ := PointedCone.mem_hull_singleton.mp
    (hface.mem_of_smul_add_mem he₀ he₁ zero_lt_one hmem)
  have hc0 : c = 1 := by simpa [e₀, rho] using congrFun hc 0
  have hc1 : c = 0 := by simpa [e₀, rho] using congrFun hc 1
  norm_num [hc0] at hc1

end Witnesses

end PaperLib.Optimization.FourierMotzkin
