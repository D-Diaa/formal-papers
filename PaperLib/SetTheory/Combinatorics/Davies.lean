module

public import PaperLib.LinearAlgebra.LinearIndependent.GeneralPosition

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# General-Position Linear Forms and Davies's Countable Section Theorem

This module develops coordinate-free linear general position for indexed vector families over
division rings, sound bridges to coordinate-space `TauCeti.InGeneralPosition` and Vandermonde
moment-curve families over arbitrary fields, joint-kernel triviality and transfinite functional
closure for linear forms in general position, and Davies's countable hyperplane-section covering
theorem:

1. **Linear general position, coordinate bridges, and Vandermonde moment vectors**
   (`PaperLib.Module.IsInLinearGeneralPosition`,
   `PaperLib.Module.isInLinearGeneralPosition_pi_iff`): an indexed family `u : I → V` in a left
   `K`-module over a division ring `K` is in `K`-linear general position if every finite subfamily
   of cardinality at most `Module.finrank K V` is `K`-linearly independent. We establish permanence
   under injective reindexing (`PaperLib.Module.IsInLinearGeneralPosition.comp_injective`), nonzero
   scalar rescaling (`PaperLib.Module.IsInLinearGeneralPosition.smul_of_ne_zero`), and `K`-linear
   equivalences (`PaperLib.Module.IsInLinearGeneralPosition.map_linearEquiv`), nonvanishing and
   injectivity in dimensions `≥ 1` and `≥ 2`, bridges to `TauCeti.InGeneralPosition` on `Fin d → K`
   (`PaperLib.Module.IsInLinearGeneralPosition.inGeneralPosition`,
   `PaperLib.Module.isInLinearGeneralPosition_pi_iff_of_exists_injective`,
   `PaperLib.Module.isInLinearGeneralPosition_pi_iff_of_card_le`,
   `PaperLib.Module.isInLinearGeneralPosition_pi_iff`), and general position of
   `TauCeti.vandermondeVec` along any injective parameter family over any field
   (`PaperLib.Module.isInLinearGeneralPosition_vandermondeVec`), yielding sequences of dual
   functionals in general position on every finite-dimensional space over an infinite field
   (`PaperLib.Module.exists_nat_isInLinearGeneralPosition_dual`).
2. **Joint-kernel triviality and functional closure**
   (`PaperLib.Module.evalLinearEquivOfCardEq`, `PaperLib.Module.functionalStep`,
   `PaperLib.Module.functionalClosure`, `PaperLib.Module.functionalCollisionSet`): for a family
   `φ : I → Module.Dual K V` in `K`-linear general position on a finite-dimensional `K`-vector space
   `V`, every `(Module.finrank K V)`-element subset `J` induces a `K`-linear evaluation equivalence
   `V ≃ₗ[K] (J → K)`, trivial joint kernel, and unique interpolation. When `I = ℕ` and
   `1 ≤ Module.finrank K V`, the iterated functional closure fixes `∅`, is closed under
   `PaperLib.Module.functionalStep`, satisfies `#(functionalClosure K φ Y) ≤ max (#Y) ℵ₀` across
   independent scalar and vector universes, and bounds the collision index set of any point outside
   `functionalStep K φ Y` to at most `Module.finrank K V - 1` indices.
3. **Davies's countable hyperplane-section theorem and sharpness**: for `1 ≤ Module.finrank K V`
   and `φ : ℕ → Module.Dual K V` in `K`-linear general position, every subset `X ⊆ V` admits a
   countable cover `X = ⋃ m, B m` such that `φ m` is injective on `B m` (equivalently every
   hyperplane fiber `{x ∈ B m | φ m x = c}` is a subsingleton)
   (`PaperLib.Module.exists_countable_cover_injOn_of_isInLinearGeneralPosition`), `V` admits
   simultaneous even-index and odd-index injective-section covers
   (`PaperLib.Module.exists_even_odd_countable_cover_injOn_of_isInLinearGeneralPosition`), and on
   `ℝ × ℝ` the constant first-coordinate projection fails general position and admits no such
   countable injective-section cover (`PaperLib.Module.not_isInLinearGeneralPosition_const_fst`,
   `PaperLib.Module.not_exists_countable_cover_injOn_const_fst`).

## Main declarations

- `PaperLib.Module.IsInLinearGeneralPosition`,
  `PaperLib.Module.isInLinearGeneralPosition_def`,
  `PaperLib.Module.isInLinearGeneralPosition_iff`
- `PaperLib.Module.IsInLinearGeneralPosition.linearIndependent_of_card_eq`,
  `PaperLib.Module.IsInLinearGeneralPosition.comp_injective`,
  `PaperLib.Module.IsInLinearGeneralPosition.smul_of_ne_zero`,
  `PaperLib.Module.IsInLinearGeneralPosition.map_linearEquiv`,
  `PaperLib.Module.IsInLinearGeneralPosition.ne_zero`,
  `PaperLib.Module.IsInLinearGeneralPosition.injective`
- `PaperLib.Module.IsInLinearGeneralPosition.inGeneralPosition`,
  `PaperLib.Module.isInLinearGeneralPosition_pi_iff_of_exists_injective`,
  `PaperLib.Module.isInLinearGeneralPosition_pi_iff_of_card_le`,
  `PaperLib.Module.isInLinearGeneralPosition_pi_iff`,
  `PaperLib.Module.isInLinearGeneralPosition_vandermondeVec`,
  `PaperLib.Module.exists_nat_isInLinearGeneralPosition_dual`
- `PaperLib.Module.IsInLinearGeneralPosition.eq_zero_of_forall_apply_eq_zero`,
  `PaperLib.Module.IsInLinearGeneralPosition.biInf_ker_eq_bot`,
  `PaperLib.Module.evalLinearEquivOfCardEq`,
  `PaperLib.Module.evalLinearEquivOfCardEq_apply`,
  `PaperLib.Module.apply_evalLinearEquivOfCardEq_symm`,
  `PaperLib.Module.IsInLinearGeneralPosition.existsUnique_eval_eq`,
  `PaperLib.Module.IsInLinearGeneralPosition.existsUnique_eval_comp_eq`
- `PaperLib.Module.functionalStep`, `PaperLib.Module.functionalClosure`,
  `PaperLib.Module.functionalCollisionSet`, `PaperLib.Module.functionalStep_empty`,
  `PaperLib.Module.functionalClosure_empty`, `PaperLib.Module.functionalStep_functionalClosure`,
  `PaperLib.Module.card_functionalClosure_le`,
  `PaperLib.Module.finite_functionalCollisionSet_of_notMem`,
  `PaperLib.Module.ncard_functionalCollisionSet_le`
- `PaperLib.Module.exists_countable_cover_injOn_of_isInLinearGeneralPosition`,
  `PaperLib.Module.exists_countable_cover_fiber_subsingleton_of_isInLinearGeneralPosition`,
  `PaperLib.Module.exists_countable_univ_cover_injOn_of_isInLinearGeneralPosition`,
  `PaperLib.Module.exists_even_odd_countable_cover_injOn_of_isInLinearGeneralPosition`,
  `PaperLib.Module.not_isInLinearGeneralPosition_const_fst`,
  `PaperLib.Module.not_exists_countable_cover_injOn_const_fst`

## References

- R. O. Davies, *Covering the Plane with Denumerably Many Curves*, Journal of the London
  Mathematical Society s1-38 (1963), no. 1, 433–438, `doi:10.1112/jlms/s1-38.1.433`.
- R. O. Davies, *Covering Space with Denumerably many Curves*, Bulletin of the London
  Mathematical Society 6 (1974), no. 2, 189–190, `doi:10.1112/blms/6.2.189`.
- P. Komjáth and V. Totik, *Problems and Theorems in Classical Set Theory*, Problem Books in
  Mathematics, Springer, New York, 2006, `doi:10.1007/0-387-36219-3`.
-/

public section

open Function Set Submodule
open scoped Cardinal Ordinal

namespace PaperLib.Module

/-! ### Linear general position and Vandermonde moment vectors -/

section LinearGeneralPosition

/-- An indexed family `u : I → V` in a left `K`-module over a division ring `K` is in
*`K`-linear general position* if every finite subfamily of cardinality at most
`Module.finrank K V` is `K`-linearly independent. -/
def IsInLinearGeneralPosition (K : Type*) [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] {I : Type*} (u : I → V) : Prop :=
  ∀ J : Finset I, J.card ≤ Module.finrank K V → LinearIndependent K (fun j : J ↦ u j.1)

/-- Definitional unfolding of `PaperLib.Module.IsInLinearGeneralPosition`. -/
theorem isInLinearGeneralPosition_def (K : Type*) [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] {I : Type*} (u : I → V) :
    IsInLinearGeneralPosition K u =
      (∀ J : Finset I, J.card ≤ Module.finrank K V → LinearIndependent K (fun j : J ↦ u j.1)) := by
  rfl

/-- Characterization of `PaperLib.Module.IsInLinearGeneralPosition` by linear independence of all
finite subfamilies of cardinality at most `Module.finrank K V`. -/
theorem isInLinearGeneralPosition_iff {K : Type*} [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] {I : Type*} {u : I → V} :
    IsInLinearGeneralPosition K u ↔
      ∀ J : Finset I, J.card ≤ Module.finrank K V → LinearIndependent K (fun j : J ↦ u j.1) :=
  Iff.rfl

namespace IsInLinearGeneralPosition

variable {K : Type*} [DivisionRing K] {V W : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {I I' : Type*} {u : I → V}

/-- Every `(Module.finrank K V)`-element subfamily of a family in `K`-linear general position is
`K`-linearly independent. -/
theorem linearIndependent_of_card_eq (hu : IsInLinearGeneralPosition K u)
    {J : Finset I} (hJ : J.card = Module.finrank K V) :
    LinearIndependent K (fun j : J ↦ u j.1) :=
  hu J hJ.le

/-- Precomposing with an injective map preserves `K`-linear general position. -/
theorem comp_injective (hu : IsInLinearGeneralPosition K u)
    {f : I' → I} (hf : Injective f) :
    IsInLinearGeneralPosition K (u ∘ f) := by
  intro J hJ
  have hli := hu (J.map ⟨f, hf⟩) (by simpa using hJ)
  exact hli.comp (fun j : J ↦ ⟨f j.1, Finset.mem_map_of_mem ⟨f, hf⟩ j.2⟩)
    (fun a b hab ↦ Subtype.ext (hf (congrArg Subtype.val hab)))

/-- Scaling each vector `u i` by a nonzero scalar `c i ≠ 0` preserves `K`-linear general
position. -/
theorem smul_of_ne_zero (hu : IsInLinearGeneralPosition K u)
    {c : I → K} (hc : ∀ i, c i ≠ 0) :
    IsInLinearGeneralPosition K (fun i ↦ c i • u i) := by
  intro J hJ
  have hli := hu J hJ
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg j hj
  have hg' : ∑ i ∈ s, (g i * c i.1) • u i.1 = 0 := by
    simpa only [mul_smul] using hg
  exact (mul_eq_zero.mp (hli s (fun i ↦ g i * c i.1) hg' j hj)).resolve_right (hc j.1)

/-- Pushing forward along a `K`-linear equivalence `e : V ≃ₗ[K] W` preserves `K`-linear general
position. -/
theorem map_linearEquiv (hu : IsInLinearGeneralPosition K u) (e : V ≃ₗ[K] W) :
    IsInLinearGeneralPosition K (fun i ↦ e (u i)) := by
  intro J hJ
  rw [← e.finrank_eq] at hJ
  exact (LinearMap.linearIndependent_iff e.toLinearMap e.ker).mpr (hu J hJ)

/-- When `1 ≤ Module.finrank K V`, every member of a family in `K`-linear general position is
nonzero. -/
theorem ne_zero (hu : IsInLinearGeneralPosition K u)
    (hd : 1 ≤ Module.finrank K V) (i : I) : u i ≠ 0 := by
  have hli := hu {i} (by simpa using hd)
  exact hli.ne_zero ⟨i, Finset.mem_singleton_self i⟩

/-- When `2 ≤ Module.finrank K V`, any family in `K`-linear general position is injective. -/
theorem injective (hu : IsInLinearGeneralPosition K u)
    (hd : 2 ≤ Module.finrank K V) : Injective u := by
  classical
  intro i₁ i₂ heq
  by_contra hne
  have hli := hu {i₁, i₂} (by rw [Finset.card_pair hne]; exact hd)
  have hinj := hli.injective
  have hmem₁ : i₁ ∈ ({i₁, i₂} : Finset I) := Finset.mem_insert_self i₁ {i₂}
  have hmem₂ : i₂ ∈ ({i₁, i₂} : Finset I) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
  exact hne (congrArg Subtype.val (hinj (a₁ := ⟨i₁, hmem₁⟩) (a₂ := ⟨i₂, hmem₂⟩) heq))

end IsInLinearGeneralPosition

/-- Equivalence invariance of `PaperLib.Module.IsInLinearGeneralPosition` under `K`-linear
equivalences. -/
theorem isInLinearGeneralPosition_map_linearEquiv_iff {K : Type*} [DivisionRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {I : Type*} {u : I → V} (e : V ≃ₗ[K] W) :
    IsInLinearGeneralPosition K (fun i ↦ e (u i)) ↔ IsInLinearGeneralPosition K u :=
  ⟨fun h ↦ by simpa using h.map_linearEquiv e.symm, fun h ↦ h.map_linearEquiv e⟩

/-- Every coordinate family `u : I → Fin d → K` over a field `K` in `K`-linear general position
satisfies `TauCeti.InGeneralPosition u`. -/
theorem IsInLinearGeneralPosition.inGeneralPosition {K : Type*} [Field K]
    {I : Type*} {d : ℕ} {u : I → Fin d → K} (hu : IsInLinearGeneralPosition K u) :
    TauCeti.InGeneralPosition u :=
  TauCeti.inGeneralPosition_iff_forall_finset_card_eq.mpr fun J hJ ↦
    hu J (by rw [Module.finrank_fin_fun, hJ])

/-- When `I` admits an injection from `Fin d`, a coordinate family `u : I → Fin d → K` over a field
`K` is in `K`-linear general position if and only if it satisfies `TauCeti.InGeneralPosition u`. -/
theorem isInLinearGeneralPosition_pi_iff_of_exists_injective {K : Type*} [Field K]
    {I : Type*} {d : ℕ} {u : I → Fin d → K} (hI : ∃ e : Fin d → I, Injective e) :
    IsInLinearGeneralPosition K u ↔ TauCeti.InGeneralPosition u := by
  refine ⟨IsInLinearGeneralPosition.inGeneralPosition, fun hu J hJ ↦ ?_⟩
  classical
  rw [Module.finrank_fin_fun] at hJ
  obtain ⟨e, he⟩ := hI
  have hd : d ≤ (J ∪ Finset.univ.image e).card := by
    calc
      d = (Finset.univ.image e).card := by
        rw [Finset.card_image_of_injective Finset.univ he, Finset.card_univ, Fintype.card_fin]
      _ ≤ (J ∪ Finset.univ.image e).card := Finset.card_le_card Finset.subset_union_right
  obtain ⟨T, hJT, _, hT⟩ :=
    Finset.exists_subsuperset_card_eq Finset.subset_union_left hJ hd
  exact hu.linearIndependent_of_subset_card_eq hJT hT

/-- For a finite index type `I` with `d ≤ Fintype.card I`,
`PaperLib.Module.IsInLinearGeneralPosition K u` coincides with `TauCeti.InGeneralPosition u` for
`u : I → Fin d → K`. -/
theorem isInLinearGeneralPosition_pi_iff_of_card_le {K : Type*} [Field K]
    {I : Type*} [Fintype I] {d : ℕ} {u : I → Fin d → K} (hd : d ≤ Fintype.card I) :
    IsInLinearGeneralPosition K u ↔ TauCeti.InGeneralPosition u := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  exact isInLinearGeneralPosition_pi_iff_of_exists_injective
    ⟨e ∘ Fin.castLEEmb hd, e.injective.comp (Fin.castLEEmb hd).injective⟩

/-- On an infinite index type `I`, `PaperLib.Module.IsInLinearGeneralPosition K u` coincides with
`TauCeti.InGeneralPosition u` for `u : I → Fin d → K`. -/
@[simp, grind =]
theorem isInLinearGeneralPosition_pi_iff {K : Type*} [Field K]
    {I : Type*} [Infinite I] {d : ℕ} {u : I → Fin d → K} :
    IsInLinearGeneralPosition K u ↔ TauCeti.InGeneralPosition u :=
  isInLinearGeneralPosition_pi_iff_of_exists_injective
    ⟨Infinite.natEmbedding I ∘ Fin.val, (Infinite.natEmbedding I).injective.comp Fin.val_injective⟩

/-- Over any field `K` and dimension `d : ℕ`, evaluating the Vandermonde moment curve
`t ↦ TauCeti.vandermondeVec d t` along an injective family `t : I → K` produces a family in
`K`-linear general position in `Fin d → K`. -/
theorem isInLinearGeneralPosition_vandermondeVec {K : Type*} [Field K] {I : Type*}
    (d : ℕ) {t : I → K} (ht : Injective t) :
    IsInLinearGeneralPosition K (fun i ↦ TauCeti.vandermondeVec d (t i)) := by
  intro J hJ
  rw [Module.finrank_fin_fun] at hJ
  have hli : LinearIndependent K (fun j : J ↦ TauCeti.vandermondeVec J.card (t j.1)) :=
    (TauCeti.inGeneralPosition_vandermondeVec (n := J.card) ht).linearIndependent J rfl
  have hcomp : (fun j : J ↦ LinearMap.funLeft K K (Fin.castLE hJ)
      (TauCeti.vandermondeVec d (t j.1))) =
        fun j : J ↦ TauCeti.vandermondeVec J.card (t j.1) := by
    ext j k
    simp [Fin.val_castLE]
  exact (hcomp ▸ hli).of_comp (LinearMap.funLeft K K (Fin.castLE hJ))

/-- Every finite-dimensional vector space `V` over an infinite field `K` admits a sequence
`φ : ℕ → Module.Dual K V` of linear forms in `K`-linear general position. -/
theorem exists_nat_isInLinearGeneralPosition_dual (K V : Type*)
    [Field K] [Infinite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ∃ φ : ℕ → Module.Dual K V, IsInLinearGeneralPosition K φ := by
  classical
  let b := Module.finBasis K V
  let e : (Fin (Module.finrank K V) → K) ≃ₗ[K] Module.Dual K V :=
    b.equivFun.symm.trans b.toDualEquiv
  refine ⟨fun m ↦ e (TauCeti.vandermondeVec (Module.finrank K V) (Infinite.natEmbedding K m)), ?_⟩
  exact (isInLinearGeneralPosition_vandermondeVec (Module.finrank K V)
    (Infinite.natEmbedding K).injective).map_linearEquiv e

end LinearGeneralPosition

/-! ### Joint-kernel triviality and evaluation equivalence -/

section EvaluationEquiv

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {I : Type*}

/-- If `φ : I → Module.Dual K V` is in `K`-linear general position on a finite-dimensional
`K`-vector space `V` and `J.card = Module.finrank K V`, then the only vector annihilated by all
`φ j` (`j ∈ J`) is `0`. -/
theorem IsInLinearGeneralPosition.eq_zero_of_forall_apply_eq_zero [FiniteDimensional K V]
    {φ : I → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ)
    {J : Finset I} (hJ : J.card = Module.finrank K V)
    {v : V} (hv : ∀ j ∈ J, φ j v = 0) : v = 0 := by
  have hcard : Fintype.card J = Module.finrank K (Module.Dual K V) := by
    rw [Fintype.card_coe, Subspace.dual_finrank_eq, hJ]
  have hli : LinearIndependent K (fun j : J ↦ φ j.1) :=
    hφ J (by rw [Subspace.dual_finrank_eq, hJ])
  let b : Module.Basis J K (Module.Dual K V) :=
    basisOfLinearIndependentOfCardEqFinrank' (fun j : J ↦ φ j.1) hli hcard
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ψ
  rw [← b.sum_repr ψ, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [b, hv j.1 j.2]

/-- Joint-kernel triviality: for any `(Module.finrank K V)`-element subset `J : Finset I` of a
general-position family of linear forms `φ : I → Module.Dual K V`, `⨅ j ∈ J, ker (φ j) = ⊥`. -/
theorem IsInLinearGeneralPosition.biInf_ker_eq_bot [FiniteDimensional K V]
    {φ : I → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ)
    {J : Finset I} (hJ : J.card = Module.finrank K V) :
    (⨅ j ∈ J, LinearMap.ker (φ j)) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv
  exact (Submodule.mem_bot K).mpr (hφ.eq_zero_of_forall_apply_eq_zero hJ hv)

/-- Evaluation `K`-linear equivalence `V ≃ₗ[K] (J → K)` (`v ↦ fun j ↦ φ j.1 v`) associated to a
`(Module.finrank K V)`-element index finset `J` of linear forms `φ` in `K`-linear general
position. -/
noncomputable def evalLinearEquivOfCardEq [FiniteDimensional K V]
    {φ : I → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ)
    {J : Finset I} (hJ : J.card = Module.finrank K V) : V ≃ₗ[K] (J → K) :=
  (LinearMap.pi fun j : J ↦ φ j.1).linearEquivOfInjective
    (LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun v hv ↦ by
      rw [LinearMap.mem_ker, funext_iff] at hv
      exact (Submodule.mem_bot K).mpr
        (hφ.eq_zero_of_forall_apply_eq_zero hJ fun j hj ↦ hv ⟨j, hj⟩))
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hJ])

/-- Definitional unfolding of `PaperLib.Module.evalLinearEquivOfCardEq` as a function on `V`. -/
theorem evalLinearEquivOfCardEq_def [FiniteDimensional K V]
    {φ : I → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ)
    {J : Finset I} (hJ : J.card = Module.finrank K V) (v : V) :
    evalLinearEquivOfCardEq hφ hJ v = fun j : J ↦ φ j.1 v := by
  rfl

@[simp, grind =]
theorem evalLinearEquivOfCardEq_apply [FiniteDimensional K V]
    {φ : I → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ)
    {J : Finset I} (hJ : J.card = Module.finrank K V) (v : V) (j : J) :
    evalLinearEquivOfCardEq hφ hJ v j = φ j.1 v := by
  rfl

/-- Evaluating `φ j.1` on `(evalLinearEquivOfCardEq hφ hJ).symm c` recovers `c j`. -/
theorem apply_evalLinearEquivOfCardEq_symm [FiniteDimensional K V]
    {φ : I → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ)
    {J : Finset I} (hJ : J.card = Module.finrank K V) (c : J → K) (j : J) :
    φ j.1 ((evalLinearEquivOfCardEq hφ hJ).symm c) = c j :=
  congrFun ((evalLinearEquivOfCardEq hφ hJ).apply_symm_apply c) j

/-- Unique interpolation along any `(Module.finrank K V)`-element subset `J` of linear forms in
`K`-linear general position: every tuple `c : J → K` is realized by a unique `v : V`. -/
theorem IsInLinearGeneralPosition.existsUnique_eval_eq [FiniteDimensional K V]
    {φ : I → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ)
    {J : Finset I} (hJ : J.card = Module.finrank K V) (c : J → K) :
    ∃! v : V, ∀ j : J, φ j.1 v = c j := by
  refine ⟨(evalLinearEquivOfCardEq hφ hJ).symm c,
    fun j ↦ apply_evalLinearEquivOfCardEq_symm hφ hJ c j, fun w hw ↦ ?_⟩
  exact (evalLinearEquivOfCardEq hφ hJ).eq_symm_apply.mpr (funext hw)

/-- Unique interpolation along an injective `(Module.finrank K V)`-tuple of indices
`σ : Fin (Module.finrank K V) ↪ I`. -/
theorem IsInLinearGeneralPosition.existsUnique_eval_comp_eq [FiniteDimensional K V]
    {φ : I → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ)
    (σ : Fin (Module.finrank K V) ↪ I) (c : Fin (Module.finrank K V) → K) :
    ∃! v : V, ∀ j : Fin (Module.finrank K V), φ (σ j) v = c j := by
  let J : Finset I := Finset.univ.map σ
  have hJ : J.card = Module.finrank K V := by simp [J]
  let f : Fin (Module.finrank K V) → J :=
    fun i ↦ ⟨σ i, Finset.mem_map_of_mem σ (Finset.mem_univ i)⟩
  have hf : Bijective f :=
    ⟨fun i₁ i₂ h ↦ σ.injective (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩⟩
  let e : Fin (Module.finrank K V) ≃ J := Equiv.ofBijective f hf
  have he : ∀ i : Fin (Module.finrank K V), (e i : I) = σ i := fun i ↦ by
    dsimp only [e]
    rw [Equiv.ofBijective_apply]
  obtain ⟨v, hv, huniq⟩ := hφ.existsUnique_eval_eq hJ (c ∘ e.symm)
  refine ⟨v, fun i ↦ ?_, fun w hw ↦ huniq w fun j ↦ ?_⟩
  · simpa [he] using hv (e i)
  · obtain ⟨i, rfl⟩ := e.surjective j
    simpa [he] using hw i

end EvaluationEquiv

/-! ### Functional closure and collision bounds -/

section FunctionalClosure

universe u v

section Defs

variable (K : Type u) [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- One-step functional closure `cl_φ(Y)` of `Y : Set V` with respect to `φ : ℕ → Module.Dual K V`,
adjoining all vectors `z : V` whose values under `d = Module.finrank K V` distinct forms `φ (σ j)`
match those of some `d`-tuple `y : Fin d → V` in `Y`. -/
def functionalStep (φ : ℕ → Module.Dual K V) (Y : Set V) : Set V :=
  Y ∪ {z : V | ∃ (σ : Fin (Module.finrank K V) ↪ ℕ) (y : Fin (Module.finrank K V) → V),
    (∀ j, y j ∈ Y) ∧ ∀ j, φ (σ j) z = φ (σ j) (y j)}

/-- Definitional unfolding of `PaperLib.Module.functionalStep`. -/
theorem functionalStep_def (φ : ℕ → Module.Dual K V) (Y : Set V) :
    functionalStep K φ Y =
      (Y ∪ {z : V | ∃ (σ : Fin (Module.finrank K V) ↪ ℕ) (y : Fin (Module.finrank K V) → V),
        (∀ j, y j ∈ Y) ∧ ∀ j, φ (σ j) z = φ (σ j) (y j)}) := by
  rfl

/-- Iterated `ω`-functional closure `⋃ k : ℕ, (functionalStep K φ)^[k] Y`. -/
def functionalClosure (φ : ℕ → Module.Dual K V) (Y : Set V) : Set V :=
  ⋃ k : ℕ, (functionalStep K φ)^[k] Y

/-- Definitional unfolding of `PaperLib.Module.functionalClosure`. -/
theorem functionalClosure_def (φ : ℕ → Module.Dual K V) (Y : Set V) :
    functionalClosure K φ Y = ⋃ k : ℕ, (functionalStep K φ)^[k] Y := by
  rfl

/-- Collision index set `{m : ℕ | ∃ y ∈ Y, φ m z = φ m y}` of `z : V` against `Y : Set V`. -/
def functionalCollisionSet (φ : ℕ → Module.Dual K V) (Y : Set V) (z : V) : Set ℕ :=
  {m : ℕ | ∃ y ∈ Y, φ m z = φ m y}

/-- Definitional unfolding of `PaperLib.Module.functionalCollisionSet`. -/
theorem functionalCollisionSet_def (φ : ℕ → Module.Dual K V) (Y : Set V) (z : V) :
    functionalCollisionSet K φ Y z = {m : ℕ | ∃ y ∈ Y, φ m z = φ m y} := by
  rfl

end Defs

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

@[grind =]
theorem mem_functionalStep_iff {φ : ℕ → Module.Dual K V} {Y : Set V} {z : V} :
    z ∈ functionalStep K φ Y ↔
      z ∈ Y ∨ ∃ (σ : Fin (Module.finrank K V) ↪ ℕ) (y : Fin (Module.finrank K V) → V),
        (∀ j, y j ∈ Y) ∧ ∀ j, φ (σ j) z = φ (σ j) (y j) :=
  Iff.rfl

/-- Every set `Y` is contained in its one-step functional closure `functionalStep K φ Y`. -/
theorem subset_functionalStep (φ : ℕ → Module.Dual K V) (Y : Set V) :
    Y ⊆ functionalStep K φ Y :=
  Set.subset_union_left

/-- Monotonicity of `PaperLib.Module.functionalStep`. -/
theorem functionalStep_mono (φ : ℕ → Module.Dual K V) :
    Monotone (functionalStep K φ) := by
  intro Y₁ Y₂ hY z hz
  rcases hz with hz | ⟨σ, y, hy, hφz⟩
  · exact Or.inl (hY hz)
  · exact Or.inr ⟨σ, y, fun j ↦ hY (hy j), hφz⟩

@[grind =]
theorem mem_functionalClosure_iff {φ : ℕ → Module.Dual K V} {Y : Set V} {z : V} :
    z ∈ functionalClosure K φ Y ↔ ∃ k : ℕ, z ∈ (functionalStep K φ)^[k] Y :=
  Set.mem_iUnion

/-- Extensiveness of `PaperLib.Module.functionalClosure`. -/
theorem subset_functionalClosure (φ : ℕ → Module.Dual K V) (Y : Set V) :
    Y ⊆ functionalClosure K φ Y :=
  fun _ hz ↦ Set.mem_iUnion.mpr ⟨0, hz⟩

private lemma iterate_functionalStep_mono_step (φ : ℕ → Module.Dual K V) :
    ∀ {m n : ℕ}, m ≤ n → ∀ Y : Set V,
      (functionalStep K φ)^[m] Y ⊆ (functionalStep K φ)^[n] Y := by
  intro m n hmn Y
  induction hmn with
  | refl => exact Subset.rfl
  | @step k _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_functionalStep φ _)

private lemma iterate_functionalStep_mono_set (φ : ℕ → Module.Dual K V) :
    ∀ k : ℕ, Monotone ((functionalStep K φ)^[k]) := by
  intro k
  induction k with
  | zero => exact fun _ _ h ↦ h
  | succ k ih =>
      intro Y₁ Y₂ hY
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact functionalStep_mono φ (ih hY)

/-- Monotonicity of `PaperLib.Module.functionalClosure`. -/
theorem functionalClosure_mono (φ : ℕ → Module.Dual K V) :
    Monotone (functionalClosure K φ) := by
  intro Y₁ Y₂ hY
  exact Set.iUnion_mono fun k ↦ iterate_functionalStep_mono_set φ k hY

@[grind =]
theorem mem_functionalCollisionSet_iff {φ : ℕ → Module.Dual K V} {Y : Set V} {z : V} {m : ℕ} :
    m ∈ functionalCollisionSet K φ Y z ↔ ∃ y ∈ Y, φ m z = φ m y :=
  Iff.rfl

/-- When `1 ≤ Module.finrank K V`, the one-step functional closure of `∅` is `∅`. -/
@[simp]
theorem functionalStep_empty (hd : 1 ≤ Module.finrank K V) (φ : ℕ → Module.Dual K V) :
    functionalStep K φ ∅ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  rcases hz with hz | ⟨_, y, hy, _⟩
  · exact hz
  · exact hy ⟨0, hd⟩

/-- When `1 ≤ Module.finrank K V`, the `ω`-functional closure of `∅` is `∅`. -/
@[simp]
theorem functionalClosure_empty (hd : 1 ≤ Module.finrank K V) (φ : ℕ → Module.Dual K V) :
    functionalClosure K φ ∅ = ∅ := by
  have hiter : ∀ k : ℕ, (functionalStep K φ)^[k] ∅ = ∅ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, functionalStep_empty hd]
  simp [functionalClosure_def, hiter]

/-- The `ω`-functional closure `functionalClosure K φ Y` is a fixed point of
`functionalStep K φ`. -/
@[simp]
theorem functionalStep_functionalClosure (φ : ℕ → Module.Dual K V) (Y : Set V) :
    functionalStep K φ (functionalClosure K φ Y) = functionalClosure K φ Y := by
  refine Subset.antisymm ?_ (subset_functionalStep φ _)
  rintro z (hz | ⟨σ, y, hy, hφz⟩)
  · exact hz
  · choose k hk using fun j ↦ Set.mem_iUnion.mp (hy j)
    let K₀ : ℕ := Finset.univ.sup k
    have hyK : ∀ j : Fin (Module.finrank K V), y j ∈ (functionalStep K φ)^[K₀] Y := fun j ↦
      iterate_functionalStep_mono_step φ (Finset.le_sup (Finset.mem_univ j)) Y (hk j)
    refine Set.mem_iUnion.mpr ⟨K₀ + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr ⟨σ, y, hyK, hφz⟩

/-- Idempotence of `PaperLib.Module.functionalClosure`. -/
@[simp]
theorem functionalClosure_idem (φ : ℕ → Module.Dual K V) (Y : Set V) :
    functionalClosure K φ (functionalClosure K φ Y) = functionalClosure K φ Y := by
  have hiter : ∀ k : ℕ,
      (functionalStep K φ)^[k] (functionalClosure K φ Y) = functionalClosure K φ Y := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, functionalStep_functionalClosure]
  refine Subset.antisymm (Set.iUnion_subset fun k ↦ by rw [hiter k]) (subset_functionalClosure φ _)

private lemma exists_finset_subset_mem_functionalClosure {φ : ℕ → Module.Dual K V}
    {Y : Set V} {z : V} (hz : z ∈ functionalClosure K φ Y) :
    ∃ G : Finset V, (↑G : Set V) ⊆ Y ∧ z ∈ functionalClosure K φ (↑G : Set V) := by
  classical
  have hiter : ∀ (k : ℕ) {w : V}, w ∈ (functionalStep K φ)^[k] Y →
      ∃ G : Finset V, (↑G : Set V) ⊆ Y ∧ w ∈ (functionalStep K φ)^[k] (↑G : Set V) := by
    intro k
    induction k with
    | zero =>
        intro w hw
        rw [Function.iterate_zero_apply] at hw
        refine ⟨{w}, by simpa using hw, ?_⟩
        rw [Function.iterate_zero_apply]
        exact Finset.mem_singleton_self w
    | succ k ih =>
        intro w hw
        rw [Function.iterate_succ_apply'] at hw
        rcases hw with hw | ⟨σ, y, hy, hφw⟩
        · obtain ⟨G, hGY, hwG⟩ := ih hw
          refine ⟨G, hGY, ?_⟩
          rw [Function.iterate_succ_apply']
          exact Or.inl hwG
        · choose G hGY hyG using fun j ↦ ih (hy j)
          let G₀ : Finset V := Finset.univ.biUnion G
          have hG₀Y : (↑G₀ : Set V) ⊆ Y := by
            intro x hx
            rw [Finset.mem_coe, Finset.mem_biUnion] at hx
            rcases hx with ⟨j, _, hxj⟩
            exact hGY j hxj
          refine ⟨G₀, hG₀Y, ?_⟩
          rw [Function.iterate_succ_apply']
          refine Or.inr ⟨σ, y, fun j ↦ ?_, hφw⟩
          exact iterate_functionalStep_mono_set φ k
            (by intro x hx; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩) (hyG j)
  rcases Set.mem_iUnion.mp hz with ⟨k, hzk⟩
  obtain ⟨G, hGY, hzG⟩ := hiter k hzk
  exact ⟨G, hGY, Set.mem_iUnion.mpr ⟨k, hzG⟩⟩

private lemma mk_fin_arrow_le {α : Type v} {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ)
    (hα : #α ≤ κ) : ∀ n : ℕ, #(Fin n → α) ≤ κ := by
  intro n
  induction n with
  | zero =>
      have huniq : #(Fin 0 → α) = 1 := Cardinal.mk_eq_one (Fin 0 → α)
      exact huniq.trans_le (Cardinal.one_le_aleph0.trans hκ)
  | succ n ih =>
      have heq : #(Fin (n + 1) → α) = #α * #(Fin n → α) := by
        rw [Cardinal.mk_congr (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).symm]
        simp only [Cardinal.mk_prod, Cardinal.lift_id]
      calc
        #(Fin (n + 1) → α) = #α * #(Fin n → α) := heq
        _ ≤ κ * κ := mul_le_mul' hα ih
        _ = κ := Cardinal.mul_eq_self hκ

/-- Cardinality bound for one-step functional closure under `K`-linear general position:
`#(functionalStep K φ Y) ≤ max (#Y) ℵ₀`. -/
theorem card_functionalStep_le [FiniteDimensional K V]
    {φ : ℕ → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ) (Y : Set V) :
    #(functionalStep K φ Y) ≤ max (#Y) Cardinal.aleph0 := by
  set d := Module.finrank K V
  set κ : Cardinal.{v} := max (#Y) Cardinal.aleph0
  have hκ_inf : Cardinal.aleph0 ≤ κ := le_max_right (#Y) Cardinal.aleph0
  have hY_le : #Y ≤ κ := le_max_left (#Y) Cardinal.aleph0
  let S : Set V := {z : V | ∃ (σ : Fin d ↪ ℕ) (y : Fin d → V),
    (∀ j, y j ∈ Y) ∧ ∀ j, φ (σ j) z = φ (σ j) (y j)}
  let f : ULift.{v} (Fin d ↪ ℕ) × (Fin d → ↥Y) → V := fun p ↦
    (hφ.existsUnique_eval_comp_eq p.1.down (fun j ↦ φ (p.1.down j) (p.2 j).1)).choose
  have hS_sub : S ⊆ Set.range f := by
    rintro z ⟨σ, y, hy, hφz⟩
    refine ⟨(ULift.up σ, fun j ↦ ⟨y j, hy j⟩), ?_⟩
    exact ((hφ.existsUnique_eval_comp_eq σ (fun j ↦ φ (σ j) (y j))).choose_spec.2 z hφz).symm
  have : Countable (Fin d ↪ ℕ) := (DFunLike.coe_injective (F := Fin d ↪ ℕ)).countable
  have hcnt_ulift : #(ULift.{v} (Fin d ↪ ℕ)) ≤ κ :=
    Cardinal.mk_le_aleph0.trans hκ_inf
  have hS_le : #S ≤ κ := by
    calc
      #S ≤ #(Set.range f) := Cardinal.mk_le_mk_of_subset hS_sub
      _ ≤ #(ULift.{v} (Fin d ↪ ℕ) × (Fin d → ↥Y)) := Cardinal.mk_range_le
      _ = #(ULift.{v} (Fin d ↪ ℕ)) * #(Fin d → ↥Y) := by
        simp only [Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ κ * κ := mul_le_mul' hcnt_ulift (mk_fin_arrow_le hκ_inf hY_le d)
      _ = κ := Cardinal.mul_eq_self hκ_inf
  calc
    #(functionalStep K φ Y) = #(Y ∪ S : Set V) := rfl
    _ ≤ #Y + #S := Cardinal.mk_union_le Y S
    _ ≤ κ + κ := add_le_add hY_le hS_le
    _ = κ := Cardinal.add_eq_self hκ_inf

/-- Cardinality bound for the `ω`-functional closure under `K`-linear general position:
`#(functionalClosure K φ Y) ≤ max (#Y) ℵ₀`. -/
theorem card_functionalClosure_le [FiniteDimensional K V]
    {φ : ℕ → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ) (Y : Set V) :
    #(functionalClosure K φ Y) ≤ max (#Y) Cardinal.aleph0 := by
  set κ : Cardinal.{v} := max (#Y) Cardinal.aleph0
  have hκ_inf : Cardinal.aleph0 ≤ κ := le_max_right (#Y) Cardinal.aleph0
  have hiter : ∀ k : ℕ, #((functionalStep K φ)^[k] Y) ≤ κ := by
    intro k
    induction k with
    | zero => exact le_max_left (#Y) Cardinal.aleph0
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (card_functionalStep_le hφ _).trans (max_le ih hκ_inf)
  have hu : functionalClosure K φ Y = ⋃ k : ULift.{v} ℕ, (functionalStep K φ)^[k.down] Y := by
    ext z
    simp [functionalClosure_def]
  rw [hu]
  calc
    #(⋃ k : ULift.{v} ℕ, (functionalStep K φ)^[k.down] Y)
        ≤ #(ULift.{v} ℕ) * ⨆ k : ULift.{v} ℕ, #((functionalStep K φ)^[k.down] Y) :=
      Cardinal.mk_iUnion_le _
    _ ≤ Cardinal.aleph0 * κ :=
      mul_le_mul' Cardinal.mk_le_aleph0 (ciSup_le' fun k ↦ hiter k.down)
    _ ≤ κ * κ := mul_le_mul' hκ_inf le_rfl
    _ = κ := Cardinal.mul_eq_self hκ_inf

private lemma not_exists_embedding_mem_functionalCollisionSet
    {φ : ℕ → Module.Dual K V} {Y : Set V} {z : V}
    (hz : z ∉ functionalStep K φ Y) :
    ¬ ∃ σ : Fin (Module.finrank K V) ↪ ℕ, ∀ j, σ j ∈ functionalCollisionSet K φ Y z := by
  rintro ⟨σ, hσ⟩
  choose y hy hφy using hσ
  exact hz (Or.inr ⟨σ, y, hy, hφy⟩)

/-- For every `z ∉ functionalStep K φ Y`, the collision index set `functionalCollisionSet K φ Y z`
is finite. -/
theorem finite_functionalCollisionSet_of_notMem {φ : ℕ → Module.Dual K V}
    {Y : Set V} {z : V} (hz : z ∉ functionalStep K φ Y) :
    (functionalCollisionSet K φ Y z).Finite := by
  by_contra hinf
  have : Infinite ↥(functionalCollisionSet K φ Y z) := Set.infinite_coe_iff.mpr hinf
  let σ : Fin (Module.finrank K V) ↪ ℕ :=
    (Fin.valEmbedding.trans (Infinite.natEmbedding ↥(functionalCollisionSet K φ Y z))).trans
      (Function.Embedding.subtype _)
  exact not_exists_embedding_mem_functionalCollisionSet hz
    ⟨σ, fun j ↦ (Infinite.natEmbedding ↥(functionalCollisionSet K φ Y z) j).2⟩

/-- For every `z ∉ functionalStep K φ Y`, the collision index set `functionalCollisionSet K φ Y z`
has cardinality strictly less than `Module.finrank K V`. -/
theorem ncard_functionalCollisionSet_lt {φ : ℕ → Module.Dual K V}
    {Y : Set V} {z : V} (hz : z ∉ functionalStep K φ Y) :
    (functionalCollisionSet K φ Y z).ncard < Module.finrank K V := by
  have hfin := finite_functionalCollisionSet_of_notMem hz
  rw [Set.ncard_eq_toFinset_card _ hfin]
  by_contra! hle
  let e := hfin.toFinset.equivFin.symm
  let σ : Fin (Module.finrank K V) ↪ ℕ :=
    ((Fin.castLEEmb hle).trans e.toEmbedding).trans (Function.Embedding.subtype _)
  exact not_exists_embedding_mem_functionalCollisionSet hz
    ⟨σ, fun j ↦ hfin.mem_toFinset.mp (e (Fin.castLE hle j)).2⟩

/-- When `1 ≤ Module.finrank K V` and `z ∉ functionalStep K φ Y`, the collision index set
`functionalCollisionSet K φ Y z` has cardinality at most `Module.finrank K V - 1`. -/
theorem ncard_functionalCollisionSet_le (hd : 1 ≤ Module.finrank K V)
    {φ : ℕ → Module.Dual K V} {Y : Set V} {z : V} (hz : z ∉ functionalStep K φ Y) :
    (functionalCollisionSet K φ Y z).ncard ≤ Module.finrank K V - 1 := by
  have hlt := ncard_functionalCollisionSet_lt hz
  omega

end FunctionalClosure

/-! ### Davies's countable hyperplane-section theorem and sharpness -/

section DaviesCountableCover

universe u v

private lemma exists_mod_disjoint_of_ncard_lt {d : ℕ} {S : Set ℕ}
    (hfin : S.Finite) (hlt : S.ncard < d) :
    ∃ r : Fin d, ∀ m ∈ S, m % d ≠ r.1 := by
  by_contra! hall
  choose g hgS hgm using hall
  have hginj : Injective g := fun r₁ r₂ h ↦ Fin.ext (by rw [← hgm r₁, ← hgm r₂, h])
  let F : Finset ℕ := Finset.univ.map ⟨g, hginj⟩
  have hFsub : (↑F : Set ℕ) ⊆ S := by
    intro m hm
    rcases Finset.mem_map.mp hm with ⟨r, _, rfl⟩
    exact hgS r
  have hle : d ≤ S.ncard := by
    have hcard : (↑F : Set ℕ).ncard = d := by rw [Set.ncard_coe_finset]; simp [F]
    rw [← hcard]
    exact Set.ncard_le_ncard hFsub hfin
  exact hlt.not_ge hle

private lemma uncountable_step_of_wellOrder {K : Type u} [Field K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hd : 1 ≤ Module.finrank K V) {X : Set V}
    [LinearOrder ↥X] [WellFoundedLT ↥X]
    (hord : (#↥X).ord = typeLT ↥X) (hinf : Cardinal.aleph0 < #↥X)
    {φ : ℕ → Module.Dual K V} (hφ : IsInLinearGeneralPosition K φ)
    (ih : ∀ (S : Set V), #↥S < #↥X →
      ∀ (ψ : ℕ → Module.Dual K V), IsInLinearGeneralPosition K ψ →
        ∃ C : ℕ → Set V, (∀ q, C q ⊆ S) ∧ (⋃ q, C q) = S ∧ ∀ q, Set.InjOn (ψ q) (C q)) :
    ∃ B : ℕ → Set V, (∀ m, B m ⊆ X) ∧ (⋃ m, B m) = X ∧ ∀ m, Set.InjOn (φ m) (B m) := by
  classical
  set d := Module.finrank K V
  let Zlt : ↥X → Set V := fun a ↦ functionalClosure K φ (Subtype.val '' Set.Iio a)
  let Zle : ↥X → Set V := fun a ↦ functionalClosure K φ (Subtype.val '' Set.Iic a)
  let Ylt : ↥X → Set V := fun a ↦ X ∩ Zlt a
  let Yle : ↥X → Set V := fun a ↦ X ∩ Zle a
  let L : ↥X → Set V := fun a ↦ Yle a \ Ylt a
  have hL_card : ∀ a : ↥X, #↥(L a) < #↥X := fun a ↦ by
    have hIic : #(Set.Iic a) < #↥X := Cardinal.mk_Iic_lt a hord hinf.le
    have himg : #(Subtype.val '' Set.Iic a) < #↥X := Cardinal.mk_image_le.trans_lt hIic
    have hZle : #(Zle a) < #↥X :=
      (card_functionalClosure_le hφ _).trans_lt (max_lt himg hinf)
    have hsub : L a ⊆ Zle a := fun _ hz ↦ hz.1.2
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt hZle
  have hX_mem_L : ∀ x : ↥X, ∃ a : ↥X, x.1 ∈ L a := fun x ↦ by
    let T : Set ↥X := {a : ↥X | x.1 ∈ Yle a}
    have hTne : T.Nonempty :=
      ⟨x, x.2, subset_functionalClosure φ _ ⟨x, self_mem_Iic, rfl⟩⟩
    let a : ↥X := wellFounded_lt.min T hTne
    have ha_mem : x.1 ∈ Yle a := wellFounded_lt.min_mem T hTne
    refine ⟨a, ha_mem, fun hx_lt ↦ ?_⟩
    obtain ⟨G, hG_sub, hxG⟩ := exists_finset_subset_mem_functionalClosure hx_lt.2
    by_cases hGne : G.Nonempty
    · have hmem_Iio : ∀ v ∈ G, ∃ b : ↥X, b < a ∧ b.1 = v := fun v hv ↦ by
        rcases hG_sub hv with ⟨b, hb, rfl⟩
        exact ⟨b, hb, rfl⟩
      choose bFn hb_lt hb_val using hmem_Iio
      let F : Finset ↥X := G.attach.image fun v ↦ bFn v.1 v.2
      have hFne : F.Nonempty := by
        rcases hGne with ⟨v, hv⟩
        exact ⟨bFn v hv, Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩⟩
      let b₀ : ↥X := F.max' hFne
      have hb₀_lt : b₀ < a := by
        rcases Finset.mem_image.mp (F.max'_mem hFne) with ⟨⟨v, hv⟩, _, hbv⟩
        dsimp only [b₀]
        rw [← hbv]
        exact hb_lt v hv
      have hG_Iic : (↑G : Set V) ⊆ Subtype.val '' Set.Iic b₀ := fun v hv ↦
        ⟨bFn v hv, Finset.le_max' F _
          (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩), hb_val v hv⟩
      have hx_b₀ : x.1 ∈ Yle b₀ := ⟨x.2, functionalClosure_mono φ hG_Iic hxG⟩
      exact wellFounded_lt.not_lt_min T hx_b₀ hb₀_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hGne
      subst hGne
      simp only [Finset.coe_empty, functionalClosure_empty hd, Set.mem_empty_iff_false] at hxG
  have hmod_avoid : ∀ (a : ↥X) (z : ↥(L a)),
      ∃ r : Fin d, ∀ m ∈ functionalCollisionSet K φ (Zlt a) z.1, m % d ≠ r.1 := fun a z ↦ by
    have hz_not : z.1 ∉ functionalStep K φ (Zlt a) := by
      rw [functionalStep_functionalClosure]
      exact fun hzZ ↦ z.2.2 ⟨z.2.1.1, hzZ⟩
    exact exists_mod_disjoint_of_ncard_lt
      (finite_functionalCollisionSet_of_notMem hz_not)
      (ncard_functionalCollisionSet_lt hz_not)
  choose rChoice hrChoice using hmod_avoid
  let Lpart : ↥X → Fin d → Set V := fun a r ↦ {z : V | ∃ hz : z ∈ L a, rChoice a ⟨z, hz⟩ = r}
  have hprog_gp : ∀ r : Fin d, IsInLinearGeneralPosition K (fun q : ℕ ↦ φ (d * q + r.1)) :=
    fun r ↦ hφ.comp_injective fun q₁ q₂ hq ↦
      Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel hq)
  have hLpart_ih : ∀ (a : ↥X) (r : Fin d), ∃ C : ℕ → Set V,
      (∀ q, C q ⊆ Lpart a r) ∧ (⋃ q, C q) = Lpart a r ∧
        ∀ q, Set.InjOn (φ (d * q + r.1)) (C q) := fun a r ↦ by
    have hsub : Lpart a r ⊆ L a := fun _ ⟨hz, _⟩ ↦ hz
    exact ih (Lpart a r) ((Cardinal.mk_le_mk_of_subset hsub).trans_lt (hL_card a))
      (fun q ↦ φ (d * q + r.1)) (hprog_gp r)
  choose C hC_sub hC_cov hC_inj using hLpart_ih
  let B : ℕ → Set V := fun m ↦ ⋃ a : ↥X, C a ⟨m % d, Nat.mod_lt m hd⟩ (m / d)
  have hlt_contra : ∀ {m : ℕ} {a a' : ↥X} {z z' : V},
      a < a' →
      z ∈ C a ⟨m % d, Nat.mod_lt m hd⟩ (m / d) →
      z' ∈ C a' ⟨m % d, Nat.mod_lt m hd⟩ (m / d) →
      φ m z = φ m z' → False := by
    intro m a a' z z' haa' hz hz' hφeq
    obtain ⟨hzL, _⟩ := hC_sub a ⟨m % d, Nat.mod_lt m hd⟩ (m / d) hz
    obtain ⟨hz'L, hr'⟩ := hC_sub a' ⟨m % d, Nat.mod_lt m hd⟩ (m / d) hz'
    have hIic_sub : Set.Iic a ⊆ Set.Iio a' := fun u hu ↦ lt_of_le_of_lt hu haa'
    have hz_Zlt : z ∈ Zlt a' :=
      functionalClosure_mono φ (Set.image_mono hIic_sub) hzL.1.2
    have hm_coll : m ∈ functionalCollisionSet K φ (Zlt a') z' :=
      ⟨z, hz_Zlt, hφeq.symm⟩
    have hne := hrChoice a' ⟨z', hz'L⟩ m hm_coll
    rw [hr'] at hne
    exact hne rfl
  refine ⟨B, fun m ↦ ?_, ?_, fun m ↦ ?_⟩
  · refine Set.iUnion_subset fun a z hz ↦ ?_
    exact (hC_sub a ⟨m % d, Nat.mod_lt m hd⟩ (m / d) hz).1.1.1
  · refine Subset.antisymm (Set.iUnion_subset fun m ↦ Set.iUnion_subset fun a z hz ↦
      (hC_sub a ⟨m % d, Nat.mod_lt m hd⟩ (m / d) hz).1.1.1) fun x hx ↦ ?_
    obtain ⟨a, hxa⟩ := hX_mem_L ⟨x, hx⟩
    let r : Fin d := rChoice a ⟨x, hxa⟩
    have hx_part : x ∈ Lpart a r := ⟨hxa, rfl⟩
    rw [← hC_cov a r, Set.mem_iUnion] at hx_part
    rcases hx_part with ⟨q, hxq⟩
    let m : ℕ := d * q + r.1
    have hm_mod : (⟨m % d, Nat.mod_lt m hd⟩ : Fin d) = r :=
      Fin.ext (by dsimp [m]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])
    have hm_div : m / d = q := by
      dsimp [m]
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.2, add_zero]
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
    simpa only [hm_mod, hm_div] using hxq
  · intro z hz z' hz' hφeq
    rcases Set.mem_iUnion.mp hz with ⟨a, hza⟩
    rcases Set.mem_iUnion.mp hz' with ⟨a', hz'a'⟩
    rcases lt_trichotomy a a' with haa' | rfl | ha'a
    · exact (hlt_contra haa' hza hz'a' hφeq).elim
    · have hm_eq : d * (m / d) + (⟨m % d, Nat.mod_lt m hd⟩ : Fin d).1 = m :=
        Nat.div_add_mod m d
      have hinj := hC_inj a ⟨m % d, Nat.mod_lt m hd⟩ (m / d)
      rw [hm_eq] at hinj
      exact hinj hza hz'a' hφeq
    · exact (hlt_contra ha'a hz'a' hza hφeq.symm).elim

/-- **Davies's countable hyperplane-section theorem**: if `V` is a finite-dimensional `K`-vector
space with `1 ≤ Module.finrank K V` and `φ : ℕ → Module.Dual K V` is in `K`-linear general
position, then every subset `X : Set V` is covered by a sequence `B : ℕ → Set V` of subsets of `X`
such that each `φ m` is injective on `B m`. -/
theorem exists_countable_cover_injOn_of_isInLinearGeneralPosition
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hd : 1 ≤ Module.finrank K V) {φ : ℕ → Module.Dual K V}
    (hφ : IsInLinearGeneralPosition K φ) (X : Set V) :
    ∃ B : ℕ → Set V, (∀ m, B m ⊆ X) ∧ (⋃ m, B m) = X ∧ ∀ m, Set.InjOn (φ m) (B m) := by
  suffices hmain : ∀ (κ : Cardinal.{v}) (S : Set V), #↥S = κ →
      ∀ (ψ : ℕ → Module.Dual K V), IsInLinearGeneralPosition K ψ →
        ∃ B : ℕ → Set V, (∀ m, B m ⊆ S) ∧ (⋃ m, B m) = S ∧ ∀ m, Set.InjOn (ψ m) (B m) from
    hmain (#↥X) X rfl φ hφ
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro S hSκ ψ hψ
    rcases le_or_gt κ Cardinal.aleph0 with hle | hgt
    · rcases S.eq_empty_or_nonempty with rfl | hSne
      · exact ⟨fun _ ↦ ∅, fun _ ↦ Subset.rfl, by simp, fun _ ↦ Set.injOn_empty _⟩
      · have hcnt : S.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hSκ ▸ hle)
        obtain ⟨g, rfl⟩ := hcnt.exists_eq_range hSne
        refine ⟨fun m ↦ {g m}, fun m ↦ Set.singleton_subset_iff.mpr ⟨m, rfl⟩,
          Set.iUnion_singleton_eq_range g, fun m ↦ Set.injOn_singleton _ _⟩
    · subst hSκ
      obtain ⟨linS, wfS, hord⟩ := Cardinal.exists_ord_eq_type_lt ↥S
      exact @uncountable_step_of_wellOrder K _ V _ _ _ hd S linS wfS hord hgt ψ hψ
        (fun T hT ↦ ih (#↥T) hT T rfl)

/-- Fiber-subsingleton formulation of Davies's countable hyperplane-section theorem: every
hyperplane fiber `{x ∈ B m | φ m x = c}` has at most one element. -/
theorem exists_countable_cover_fiber_subsingleton_of_isInLinearGeneralPosition
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hd : 1 ≤ Module.finrank K V) {φ : ℕ → Module.Dual K V}
    (hφ : IsInLinearGeneralPosition K φ) (X : Set V) :
    ∃ B : ℕ → Set V, (∀ m, B m ⊆ X) ∧ (⋃ m, B m) = X ∧
      ∀ m (c : K), {x ∈ B m | φ m x = c}.Subsingleton := by
  obtain ⟨B, hBX, hcov, hinj⟩ :=
    exists_countable_cover_injOn_of_isInLinearGeneralPosition hd hφ X
  refine ⟨B, hBX, hcov, fun m c x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  exact hinj m hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)

/-- Full-space specialization (`X = Set.univ`) of Davies's countable hyperplane-section theorem. -/
theorem exists_countable_univ_cover_injOn_of_isInLinearGeneralPosition
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hd : 1 ≤ Module.finrank K V) {φ : ℕ → Module.Dual K V}
    (hφ : IsInLinearGeneralPosition K φ) :
    ∃ B : ℕ → Set V, (⋃ m, B m) = Set.univ ∧ ∀ m, Set.InjOn (φ m) (B m) ∧
      ∀ c : K, {x ∈ B m | φ m x = c}.Subsingleton := by
  obtain ⟨B, _, hcov, hinj⟩ :=
    exists_countable_cover_injOn_of_isInLinearGeneralPosition hd hφ Set.univ
  refine ⟨B, hcov, fun m ↦ ⟨hinj m, fun c x₁ hx₁ x₂ hx₂ ↦ ?_⟩⟩
  exact hinj m hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)

/-- **Simultaneous even and odd coverings**: for `1 ≤ Module.finrank K V` and
`φ : ℕ → Module.Dual K V` in `K`-linear general position, there exists a sequence `A : ℕ → Set V`
such that each `φ m` is injective on `A m` and both `⋃ n, A (2 * n) = Set.univ` and
`⋃ n, A (2 * n + 1) = Set.univ`. -/
theorem exists_even_odd_countable_cover_injOn_of_isInLinearGeneralPosition
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hd : 1 ≤ Module.finrank K V) {φ : ℕ → Module.Dual K V}
    (hφ : IsInLinearGeneralPosition K φ) :
    ∃ A : ℕ → Set V, (∀ m, Set.InjOn (φ m) (A m)) ∧
      (⋃ n, A (2 * n)) = Set.univ ∧ (⋃ n, A (2 * n + 1)) = Set.univ := by
  have heven_gp : IsInLinearGeneralPosition K (fun n : ℕ ↦ φ (2 * n)) :=
    hφ.comp_injective fun a b h ↦ by omega
  have hodd_gp : IsInLinearGeneralPosition K (fun n : ℕ ↦ φ (2 * n + 1)) :=
    hφ.comp_injective fun a b h ↦ by omega
  obtain ⟨E, _, hE_cov, hE_inj⟩ :=
    exists_countable_cover_injOn_of_isInLinearGeneralPosition hd heven_gp Set.univ
  obtain ⟨O, _, hO_cov, hO_inj⟩ :=
    exists_countable_cover_injOn_of_isInLinearGeneralPosition hd hodd_gp Set.univ
  let A : ℕ → Set V := fun m ↦ if m % 2 = 0 then E (m / 2) else O (m / 2)
  refine ⟨A, fun m ↦ ?_, ?_, ?_⟩
  · by_cases hm : m % 2 = 0
    · have hm_eq : 2 * (m / 2) = m := by omega
      have hinj := hE_inj (m / 2)
      rw [hm_eq] at hinj
      simpa only [A, hm, ↓reduceIte] using hinj
    · have hm_eq : 2 * (m / 2) + 1 = m := by omega
      have hinj := hO_inj (m / 2)
      rw [hm_eq] at hinj
      simpa only [A, hm, ↓reduceIte] using hinj
  · have hAE : ∀ n : ℕ, A (2 * n) = E n := fun n ↦ by
      have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      simp only [A, hmod, hdiv, ↓reduceIte]
    simpa only [hAE] using hE_cov
  · have hAO : ∀ n : ℕ, A (2 * n + 1) = O n := fun n ↦ by
      have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp only [A, hmod, hdiv, ↓reduceIte]
    simpa only [hAO] using hO_cov

/-- On `ℝ × ℝ`, the constant sequence of first-coordinate projections `fun _ ↦ LinearMap.fst ℝ ℝ ℝ`
fails `ℝ`-linear general position in `Module.Dual ℝ (ℝ × ℝ)`. -/
theorem not_isInLinearGeneralPosition_const_fst :
    ¬ IsInLinearGeneralPosition ℝ (fun _ : ℕ ↦ LinearMap.fst ℝ ℝ ℝ) := by
  intro hgp
  have hdim : 2 ≤ Module.finrank ℝ (Module.Dual ℝ (ℝ × ℝ)) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]
  exact Nat.zero_ne_one (hgp.injective hdim (a₁ := 0) (a₂ := 1) rfl)

/-- **Sharpness of general position**: on `ℝ × ℝ`, there exists no countable covering
`ℝ × ℝ = ⋃ m : ℕ, B m` such that the first-coordinate projection `LinearMap.fst ℝ ℝ ℝ` is
injective on every `B m`. -/
theorem not_exists_countable_cover_injOn_const_fst :
    ¬ ∃ B : ℕ → Set (ℝ × ℝ),
      (⋃ m, B m) = Set.univ ∧ ∀ m, Set.InjOn (LinearMap.fst ℝ ℝ ℝ) (B m) := by
  rintro ⟨B, hcov, hinj⟩
  let vert : Set (ℝ × ℝ) := Set.range fun y : ℝ ↦ ((0 : ℝ), y)
  have hvert_eq : vert = ⋃ m : ℕ, vert ∩ B m := by
    rw [← Set.inter_iUnion, hcov, Set.inter_univ]
  have hvert_sub : ∀ m : ℕ, (vert ∩ B m).Subsingleton := by
    rintro m _ ⟨⟨y₁, rfl⟩, hp₁B⟩ _ ⟨⟨y₂, rfl⟩, hp₂B⟩
    exact hinj m hp₁B hp₂B rfl
  have hvert_cnt : vert.Countable := by
    rw [hvert_eq]
    exact Set.countable_iUnion fun m ↦ (hvert_sub m).countable
  have huniv_cnt : (Set.univ : Set ℝ).Countable := by
    have hinj_emb : Injective (fun y : ℝ ↦ ((0 : ℝ), y)) := fun _ _ h ↦ (Prod.mk.inj h).2
    have himg : (fun y : ℝ ↦ ((0 : ℝ), y)) '' Set.univ = vert := Set.image_univ
    exact Set.countable_of_injective_of_countable_image hinj_emb.injOn (himg.symm ▸ hvert_cnt)
  exact Cardinal.not_countable_real huniv_cnt

end DaviesCountableCover

end PaperLib.Module
