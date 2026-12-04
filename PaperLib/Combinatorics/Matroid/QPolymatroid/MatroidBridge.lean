module

public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Polymatroid.Basic
public import PaperLib.Combinatorics.Matroid.QPolymatroid.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TautoSet

/-!
# Basis-Induced Classical Matroids and Paving Constructions for `q`-Polymatroids

This module connects `q`-matroids on a finite-dimensional `F`-vector space `E` with classical
finite matroids via the Boolean sublattice of spans of subsets of an `F`-basis, establishes
linear representability transfer over extension fields `K`, constructs sparse-intersection
paving matroids and paving `q`-matroids together with their compatibility under basis induction,
and proves non-representability of the Vamos matroid `V_8` and its `q`-matroid counterpart over
every field.

## Main definitions

- `PaperLib.QPolymatroid.toMatroid`: classical finite matroid induced by a `q`-matroid along a
  finite basis.
- `PaperLib.QPolymatroid.pavingSetMatroid`, `PaperLib.QPolymatroid.pavingQMatroid`:
  sparse-intersection paving matroids and paving `q`-matroids.
- `PaperLib.QPolymatroid.vamosBlocks`, `PaperLib.QPolymatroid.vamosMatroid`,
  `PaperLib.QPolymatroid.vamosSubspaces`, `PaperLib.QPolymatroid.vamosQMatroid`: the rank-`4`
  Vamos matroid `V_8` on `Fin 8` and its `q`-matroid lift.

## Main results

- `PaperLib.QPolymatroid.toMatroid_ground`, `PaperLib.QPolymatroid.toMatroid_rk`,
  `PaperLib.QPolymatroid.toMatroid_rank`, `PaperLib.QPolymatroid.toMatroid_indep_iff`,
  `PaperLib.QPolymatroid.toMatroid_isRepresentableOver`,
  `PaperLib.QPolymatroid.toMatroid_isRepresentableOver_of_linearMap`: rank, independence, and
  extension-field linear representability transfer for basis-induced classical matroids.
- `PaperLib.QPolymatroid.pavingSetMatroid_ground`, `PaperLib.QPolymatroid.pavingSetMatroid_rk`,
  `PaperLib.QPolymatroid.pavingSetMatroid_indep_iff`,
  `PaperLib.QPolymatroid.pavingSetMatroid_dep_iff`,
  `PaperLib.QPolymatroid.pavingSetMatroid_isCircuit_iff`,
  `PaperLib.QPolymatroid.pavingSetMatroid_isPaving`: rank, independence, circuit, and paving
  characterizations of sparse-intersection paving matroids.
- `PaperLib.QPolymatroid.pavingQMatroid_rk`, `PaperLib.QPolymatroid.pavingQMatroid_isQMatroid`,
  `PaperLib.QPolymatroid.toMatroid_pavingQMatroid_eq`: rank and `q`-matroid structure of paving
  `q`-matroids and compatibility with `pavingSetMatroid` under basis induction.
- `PaperLib.QPolymatroid.not_isRepresentableOver_vamosMatroid`,
  `PaperLib.QPolymatroid.vamosQMatroid_isQMatroid`,
  `PaperLib.QPolymatroid.toMatroid_vamosQMatroid_eq`,
  `PaperLib.QPolymatroid.not_linearlyRepresentable_vamosQMatroid`: universal non-representability
  of `V_8` and its `q`-matroid counterpart over arbitrary fields.

## References

- E. Byrne, M. Ceria, and R. Jurrius, *Constructions of new $q$-cryptomorphisms* (2021), Journal
  of Combinatorial Theory, Series B 153, 149–194, doi:10.1016/j.jctb.2021.12.001.
- H. Gluesing-Luerssen and B. Jany, *$q$-polymatroids and their relation to rank-metric codes*
  (2022), Journal of Algebraic Combinatorics 56, 725–753, doi:10.1007/s10801-022-01129-y.
- R. Jurrius and R. Pellikaan, *Defining the $q$-analogue of a matroid* (2018), The Electronic
  Journal of Combinatorics 25(3), P3.2, doi:10.37236/6569.
- R. Lidl and H. Niederreiter, *Finite Fields* (1996), Cambridge University Press,
  doi:10.1017/cbo9780511525926.
- J. Oxley, *Matroid Theory* (2011), 2nd ed., Oxford University Press,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
-/

public section

namespace PaperLib

namespace QPolymatroid

/-! ### 1. Basis-Induced Classical Matroids and Representability Transfer -/

section BasisInduced

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

private lemma support_repr_subset_of_mem_span {ι : Type*} (b : Module.Basis ι F E)
    {S : Set ι} {x : E} (hx : x ∈ Submodule.span F (b '' S)) :
    ↑(b.repr x).support ⊆ S := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hiS, rfl⟩ := hy
    rw [b.repr_self]
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.single_apply] at hj
    split_ifs at hj with hij
    · exact hij ▸ hiS
    · exact absurd rfl hj
  | zero => simp
  | add u v _ _ ihu ihv =>
    intro j hj
    rw [map_add, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply] at hj
    by_cases hu : b.repr u j = 0
    · rw [hu, zero_add] at hj
      exact ihv (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hj))
    · exact ihu (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hu))
  | smul c u _ ihu =>
    intro j hj
    rw [map_smul, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.smul_apply] at hj
    exact ihu (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (right_ne_zero_of_smul hj)))

private lemma span_basis_image_inter {ι : Type*} (b : Module.Basis ι F E) (A B : Set ι) :
    Submodule.span F (b '' (A ∩ B)) =
      Submodule.span F (b '' A) ⊓ Submodule.span F (b '' B) := by
  refine le_antisymm
    (le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right))) ?_
  intro x ⟨hxA, hxB⟩
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hiA : i ∈ A := support_repr_subset_of_mem_span b hxA hi
  have hiB : i ∈ B := support_repr_subset_of_mem_span b hxB hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ⟨hiA, hiB⟩, rfl⟩)

private lemma finrank_span_basis_image {ι : Type*} (b : Module.Basis ι F E) (A : Set ι) :
    Module.finrank F (Submodule.span F (b '' A)) = A.ncard := by
  have hli : LinearIndepOn F id (b '' A) :=
    b.linearIndependent.linearIndepOn_id.mono (Set.image_subset_range b A)
  rw [finrank_span_set_eq_ncard hli, Set.ncard_image_of_injective A b.injective]

private lemma mem_span_basis_image_iff {ι : Type*} (b : Module.Basis ι F E) (S : Set ι) (i : ι) :
    b i ∈ Submodule.span F (b '' S) ↔ i ∈ S := by
  refine ⟨fun h ↦ ?_, fun hi ↦ Submodule.subset_span (Set.mem_image_of_mem b hi)⟩
  have hsupp := support_repr_subset_of_mem_span b h
  have hi_mem : i ∈ (b.repr (b i)).support := by
    rw [b.repr_self, Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  exact hsupp hi_mem

private lemma span_basis_image_inj {ι : Type*} (b : Module.Basis ι F E) {S T : Set ι}
    (h : Submodule.span F (b '' S) = Submodule.span F (b '' T)) : S = T := by
  ext i
  rw [← mem_span_basis_image_iff b S i, ← mem_span_basis_image_iff b T i, h]

/-- The classical finite matroid on `ι` induced by a `q`-matroid `M` along a basis `b` of `E`,
assigning rank `M.natRk (Submodule.span F (b '' A))` to each `A : Set ι`. -/
@[expose] noncomputable def toMatroid {M : QPolymatroid F E} (hM : M.IsQMatroid)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι F E) : Matroid ι :=
  (Polymatroid.ofSetRank Set.univ Set.finite_univ
    (fun A ↦ M.natRk (Submodule.span F (b '' A)))
    (by
      rw [Set.image_empty, Submodule.span_empty, natRk_def, M.rk_bot, Rat.num_zero,
        Int.natAbs_zero])
    (fun X Y hXY _ ↦ hM.natRk_mono (Submodule.span_mono (Set.image_mono hXY)))
    (fun X Y _ _ ↦ by
      rw [span_basis_image_inter b X Y, Set.image_union, Submodule.span_union, add_comm]
      exact hM.natRk_submod _ _)).toMatroid
    (by
      intro e _
      rw [Polymatroid.ofSetRank_rk, Set.inter_univ, Set.image_singleton]
      exact (hM.natRk_le_finrank _).trans (finrank_span_singleton (b.ne_zero e)).le)

/-- The induced matroid `toMatroid hM b` is finite. -/
instance instFiniteToMatroid {M : QPolymatroid F E} (hM : M.IsQMatroid)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι F E) :
    (toMatroid hM b).Finite :=
  ⟨Set.finite_univ⟩

/-- The ground set of `toMatroid hM b` is `Set.univ`. -/
@[simp] theorem toMatroid_ground {M : QPolymatroid F E}
    (hM : M.IsQMatroid) {ι : Type*} [Fintype ι] (b : Module.Basis ι F E) :
    (toMatroid hM b).E = Set.univ := rfl

/-- The rank of `A : Set ι` in `toMatroid hM b` is `M.natRk (Submodule.span F (b '' A))`. -/
@[simp] theorem toMatroid_rk {M : QPolymatroid F E}
    (hM : M.IsQMatroid) {ι : Type*} [Fintype ι] (b : Module.Basis ι F E)
    (A : Set ι) :
    (toMatroid hM b).rk A = M.natRk (Submodule.span F (b '' A)) := by
  rw [toMatroid, Polymatroid.toMatroid_rk, Polymatroid.ofSetRank_rk, Set.inter_univ]

/-- The total rank of `toMatroid hM b` equals `M.natRk ⊤`. -/
@[simp] theorem toMatroid_rank {M : QPolymatroid F E}
    (hM : M.IsQMatroid) {ι : Type*} [Fintype ι] (b : Module.Basis ι F E) :
    (toMatroid hM b).rank = M.natRk ⊤ := by
  rw [← Matroid.rk_ground, toMatroid_ground, toMatroid_rk, Set.image_univ, b.span_eq]

/-- A subset `I : Set ι` is independent in `toMatroid hM b` if and only if
`M.natRk (Submodule.span F (b '' I)) = I.ncard`. -/
theorem toMatroid_indep_iff {M : QPolymatroid F E}
    (hM : M.IsQMatroid) {ι : Type*} [Fintype ι] (b : Module.Basis ι F E)
    (I : Set ι) :
    (toMatroid hM b).Indep I ↔ M.natRk (Submodule.span F (b '' I)) = I.ncard := by
  have hIE : I ⊆ (toMatroid hM b).E := Set.subset_univ I
  have hIfin : I.Finite := Set.toFinite I
  rw [← (toMatroid hM b).nullity_eq_zero_iff_indep hIE hIfin, Matroid.nullity_def,
    toMatroid_ground, Set.inter_univ, toMatroid_rk]
  have hle : M.natRk (Submodule.span F (b '' I)) ≤ I.ncard := by
    have hSpanFin : Module.Finite F (Submodule.span F (b '' I)) :=
      Module.Finite.span_of_finite F (hIfin.image b)
    rw [← finrank_span_basis_image b I]
    exact hM.natRk_le_finrank _
  omega

private lemma matroid_eq_of_rk_eq {ι : Type*} [Finite ι] {M₁ M₂ : Matroid ι}
    (hE : M₁.E = M₂.E) (hrk : ∀ A : Set ι, M₁.rk A = M₂.rk A) : M₁ = M₂ := by
  refine Matroid.ext_indep hE fun I hIE ↦ ?_
  have hIfin : I.Finite := Set.toFinite I
  have hIE₂ : I ⊆ M₂.E := hE ▸ hIE
  rw [← M₁.nullity_eq_zero_iff_indep hIE hIfin, ← M₂.nullity_eq_zero_iff_indep hIE₂ hIfin,
    Matroid.nullity_def, Matroid.nullity_def, hE, hrk I]

/-- **Linear Representability Transfer (Matrix Form)**: if a `q`-matroid `M` admits a matrix
representation `G : Matrix (Fin k) (Fin n) K` over an extension field `K` of `F` with respect to
an `F`-basis `b : Module.Basis (Fin n) F E`, then the induced classical matroid `toMatroid hM b`
is linearly representable over `K`. -/
theorem toMatroid_isRepresentableOver {M : QPolymatroid F E}
    (hM : M.IsQMatroid) {K : Type*} [Field K] [Algebra F K] {n : ℕ}
    (b : Module.Basis (Fin n) F E)
    (hrep : ∃ (k : ℕ) (G : Matrix (Fin k) (Fin n) K),
      ∀ (t : ℕ) (Y : Matrix (Fin n) (Fin t) F),
        M.rk (Submodule.span F (Set.range (fun j : Fin t ↦ ∑ i : Fin n, Y i j • b i))) =
          ((G * Y.map (algebraMap F K)).rank : ℚ)) :
    (toMatroid hM b).IsRepresentableOver K := by
  classical
  obtain ⟨k, G, hG⟩ := hrep
  let v : Fin n → (Fin k → K) := fun j i ↦ G i j
  refine Matroid.IsRepresentableOver.of_vectorMatroid (v := v) ?_
  refine matroid_eq_of_rk_eq rfl fun A ↦ ?_
  rw [toMatroid_ground, toMatroid_rk]
  let t : ℕ := Fintype.card A
  let e : Fin t ≃ A := (Fintype.equivFin A).symm
  let Y : Matrix (Fin n) (Fin t) F := Matrix.of fun i j ↦ if i = (e j).1 then 1 else 0
  have hcol_span : Set.range (fun j : Fin t ↦ ∑ i : Fin n, Y i j • b i) = b '' A := by
    have hsum : ∀ j : Fin t, (∑ i : Fin n, Y i j • b i) = b (e j).1 := fun j ↦ by
      rw [Finset.sum_eq_single (e j).1]
      · simp [Y]
      · intro i _ hi
        simp [Y, hi]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsum]
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(e j).1, (e j).2, rfl⟩
    · rintro ⟨a, haA, rfl⟩
      exact ⟨e.symm ⟨a, haA⟩, by simp⟩
  let P : Matrix (Fin k) (Fin t) K := G * Y.map (algebraMap F K)
  have hP_col : ∀ j : Fin t, P.col j = v (e j).1 := fun j ↦ by
    ext r
    simp only [P, Matrix.col_apply, Matrix.mul_apply, Matrix.map_apply]
    rw [Finset.sum_eq_single (e j).1]
    · simp [Y, v]
    · intro i _ hi
      simp [Y, hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hP_range : Set.range P.col = v '' (A ∩ Set.univ) := by
    rw [funext hP_col]
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(e j).1, ⟨(e j).2, Set.mem_univ _⟩, rfl⟩
    · rintro ⟨a, ⟨haA, _⟩, rfl⟩
      exact ⟨e.symm ⟨a, haA⟩, by simp⟩
  have hnat_eq : M.natRk (Submodule.span F (b '' A)) = P.rank := by
    apply Nat.cast_injective (R := ℚ)
    rw [hM.natCast_natRk, ← hcol_span]
    exact hG t Y
  have hfin_span : Module.Finite K ↥(Submodule.span K (v '' (A ∩ Set.univ))) :=
    FiniteDimensional.finiteDimensional_submodule _
  rw [hnat_eq, P.rank_eq_finrank_span_cols, hP_range,
    Matroid.vectorMatroid_rk_eq_finrank K v Set.univ A]

/-- **Linear Representability Transfer (Linear-Map Form)**: if a `q`-matroid `M` is represented
over an extension field `K` of `F` by an `F`-linear map `φ : E →ₗ[F] (Fin k → K)`, then the
induced classical matroid `toMatroid hM b` is linearly representable over `K`. -/
theorem toMatroid_isRepresentableOver_of_linearMap {M : QPolymatroid F E}
    (hM : M.IsQMatroid) {K : Type*} [Field K] [Algebra F K] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι F E) {k : ℕ} (φ : E →ₗ[F] (Fin k → K))
    (hφ : ∀ U : Submodule F E,
      M.rk U = (Module.finrank K (Submodule.span K (φ '' (U : Set E))) : ℚ)) :
    (toMatroid hM b).IsRepresentableOver K := by
  let v : ι → (Fin k → K) := fun i ↦ φ (b i)
  refine Matroid.IsRepresentableOver.of_vectorMatroid (v := v) ?_
  refine matroid_eq_of_rk_eq rfl fun A ↦ ?_
  rw [toMatroid_ground, toMatroid_rk]
  have hspan_eq :
      Submodule.span K (φ '' (Submodule.span F (b '' A) : Set E)) =
        Submodule.span K (v '' (A ∩ Set.univ)) := by
    rw [Set.inter_univ]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hiA, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, hiA, rfl⟩
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add u v _ _ ihu ihv =>
        rw [map_add]
        exact Submodule.add_mem _ ihu ihv
      | smul c u _ ihu =>
        rw [map_smul, ← algebraMap_smul K c (φ u)]
        exact Submodule.smul_mem _ _ ihu
    · rintro _ ⟨i, hiA, rfl⟩
      exact ⟨b i, Submodule.subset_span ⟨i, hiA, rfl⟩, rfl⟩
  have hnat_eq :
      M.natRk (Submodule.span F (b '' A)) =
        Module.finrank K ↥(Submodule.span K (φ '' (Submodule.span F (b '' A) : Set E))) := by
    apply Nat.cast_injective (R := ℚ)
    rw [hM.natCast_natRk]
    exact hφ _
  have hfin_span : Module.Finite K ↥(Submodule.span K (v '' (A ∩ Set.univ))) :=
    FiniteDimensional.finiteDimensional_submodule _
  rw [hnat_eq, hspan_eq, Matroid.vectorMatroid_rk_eq_finrank K v Set.univ A]

end BasisInduced

/-! ### 2. Sparse-Intersection Paving Matroids and Paving `q`-Matroids -/

section PavingLattice

private lemma paving_mono {L : Type*} [PartialOrder L] (d : L → ℕ)
    (hmono : ∀ ⦃x y : L⦄, x ≤ y → d x ≤ d y)
    (hstrict : ∀ ⦃x y : L⦄, x < y → d x < d y)
    (k : ℕ) (hk1 : 1 ≤ k) (ℱ : Set L) (hcard : ∀ x ∈ ℱ, d x = k)
    {x y : L} (hxy : x ≤ y) :
    (@ite ℕ (x ∈ ℱ) (Classical.propDecidable _) (k - 1) (min (d x) k)) ≤
      (@ite ℕ (y ∈ ℱ) (Classical.propDecidable _) (k - 1) (min (d y) k)) := by
  by_cases heq : x = y
  · subst heq
    exact le_rfl
  · have hlt : d x < d y := hstrict (lt_of_le_of_ne hxy heq)
    split_ifs with hx hy hy
    · exact le_rfl
    · have hdx : d x = k := hcard x hx
      have hdy : k < d y := hdx ▸ hlt
      rw [min_eq_right hdy.le]
      omega
    · have hdy : d y = k := hcard y hy
      have hdx : d x < k := hdy ▸ hlt
      exact (min_le_left _ _).trans (Nat.le_sub_one_of_lt hdx)
    · exact min_le_min_right k (hmono hxy)

private lemma paving_submod {L : Type*} [Lattice L] (d : L → ℕ)
    (hstrict : ∀ ⦃x y : L⦄, x < y → d x < d y)
    (hmod : ∀ x y : L, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (k : ℕ) (hk1 : 1 ≤ k) (ℱ : Set L) (hcard : ∀ x ∈ ℱ, d x = k)
    (hinter : ∀ x ∈ ℱ, ∀ y ∈ ℱ, x ≠ y → d (x ⊓ y) + 2 ≤ k) (x y : L) :
    (@ite ℕ (x ⊔ y ∈ ℱ) (Classical.propDecidable _) (k - 1) (min (d (x ⊔ y)) k)) +
      (@ite ℕ (x ⊓ y ∈ ℱ) (Classical.propDecidable _) (k - 1) (min (d (x ⊓ y)) k)) ≤
      (@ite ℕ (x ∈ ℱ) (Classical.propDecidable _) (k - 1) (min (d x) k)) +
        (@ite ℕ (y ∈ ℱ) (Classical.propDecidable _) (k - 1) (min (d y) k)) := by
  by_cases hxy : x ≤ y
  · rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy, add_comm]
  by_cases hyx : y ≤ x
  · rw [sup_eq_left.mpr hyx, inf_eq_right.mpr hyx]
  have hne : x ≠ y := fun h ↦ hxy (h ▸ le_rfl)
  have hlt_x_sup : d x < d (x ⊔ y) :=
    hstrict (lt_of_le_of_ne le_sup_left fun h ↦ hyx (sup_eq_left.mp h.symm))
  have hlt_y_sup : d y < d (x ⊔ y) :=
    hstrict (lt_of_le_of_ne le_sup_right fun h ↦ hxy (sup_eq_right.mp h.symm))
  have hmod_xy := hmod x y
  by_cases hinf : x ⊓ y ∈ ℱ
  · have hd_inf : d (x ⊓ y) = k := hcard _ hinf
    have hx_not : x ∉ ℱ := fun hx ↦ by have := hcard x hx; omega
    have hy_not : y ∉ ℱ := fun hy ↦ by have := hcard y hy; omega
    have hsup_not : x ⊔ y ∉ ℱ := fun hsup ↦ by have := hcard _ hsup; omega
    rw [ite_eq_right hsup_not, ite_eq_left hinf, ite_eq_right hx_not,
      ite_eq_right hy_not, min_eq_right (by omega), min_eq_right (by omega),
      min_eq_right (by omega)]
    omega
  · rw [ite_eq_right hinf]
    by_cases hx : x ∈ ℱ <;> by_cases hy : y ∈ ℱ
    · have hdx : d x = k := hcard x hx
      have hsup_not : x ⊔ y ∉ ℱ := fun hsup ↦ by have := hcard _ hsup; omega
      have hle_inf : d (x ⊓ y) + 2 ≤ k := hinter x hx y hy hne
      rw [ite_eq_right hsup_not, ite_eq_left hx, ite_eq_left hy,
        min_eq_right (by omega), min_eq_left (by omega)]
      omega
    · have hdx : d x = k := hcard x hx
      have hsup_not : x ⊔ y ∉ ℱ := fun hsup ↦ by have := hcard _ hsup; omega
      rw [ite_eq_right hsup_not, ite_eq_left hx, ite_eq_right hy,
        min_eq_right (by omega), min_eq_left (by omega)]
      simp only [Nat.min_def]
      split_ifs <;> omega
    · have hdy : d y = k := hcard y hy
      have hsup_not : x ⊔ y ∉ ℱ := fun hsup ↦ by have := hcard _ hsup; omega
      rw [ite_eq_right hsup_not, ite_eq_right hx, ite_eq_left hy,
        min_eq_right (by omega), min_eq_left (by omega)]
      simp only [Nat.min_def]
      split_ifs <;> omega
    · rw [ite_eq_right hx, ite_eq_right hy]
      have hsup_le : (@ite ℕ (x ⊔ y ∈ ℱ) (Classical.propDecidable _) (k - 1)
          (min (d (x ⊔ y)) k)) ≤ min (d (x ⊔ y)) k := by
        split_ifs with hsup
        · rw [hcard _ hsup, min_self]
          exact Nat.sub_le k 1
        · exact le_rfl
      refine (Nat.add_le_add_right hsup_le _).trans ?_
      simp only [Nat.min_def]
      split_ifs <;> omega

end PavingLattice

section PavingSet

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Sparse-intersection paving matroid on ground set `Set.univ : Set α` determined by a family
`𝒜` of `k`-element subsets of `α` whose pairwise intersections have cardinality at most `k - 2`
(expressed without subtraction underflow as `(A ∩ B).card + 2 ≤ k`). -/
@[expose] noncomputable def pavingSetMatroid (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (𝒜 : Set (Finset α)) (hcard : ∀ A ∈ 𝒜, A.card = k)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k) : Matroid α :=
  (Polymatroid.ofSetRank Set.univ Set.finite_univ
    (fun X ↦
      let S : Finset α :=
        Finset.univ.filter (fun x : α ↦ @decide (x ∈ X) (Classical.propDecidable _))
      @ite ℕ (S ∈ 𝒜) (Classical.propDecidable _) (k - 1) (min S.card k))
    (by
      dsimp only
      have hemp :
          Finset.univ.filter (fun x : α ↦ @decide (x ∈ (∅ : Set α)) (Classical.propDecidable _)) =
            ∅ := by ext x; simp
      have hnot : (∅ : Finset α) ∉ 𝒜 := fun h ↦ by
        have := hcard ∅ h
        simp at this
        omega
      rw [hemp, ite_eq_right hnot]
      simp)
    (fun X Y hXY _ ↦ by
      dsimp only
      have hsub :
          Finset.univ.filter (fun x : α ↦ @decide (x ∈ X) (Classical.propDecidable _)) ⊆
            Finset.univ.filter (fun x : α ↦ @decide (x ∈ Y) (Classical.propDecidable _)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
        exact hXY hx
      exact paving_mono Finset.card (fun _ _ h ↦ Finset.card_le_card h)
        (fun _ _ h ↦ Finset.card_lt_card h) k hk1 𝒜 hcard hsub)
    (fun X Y _ _ ↦ by
      dsimp only
      have hinter_eq :
          Finset.univ.filter (fun x : α ↦ @decide (x ∈ X ∩ Y) (Classical.propDecidable _)) =
            Finset.univ.filter (fun x : α ↦ @decide (x ∈ X) (Classical.propDecidable _)) ∩
              Finset.univ.filter (fun x : α ↦ @decide (x ∈ Y) (Classical.propDecidable _)) := by
        ext x; simp
      have hunion_eq :
          Finset.univ.filter (fun x : α ↦ @decide (x ∈ X ∪ Y) (Classical.propDecidable _)) =
            Finset.univ.filter (fun x : α ↦ @decide (x ∈ X) (Classical.propDecidable _)) ∪
              Finset.univ.filter (fun x : α ↦ @decide (x ∈ Y) (Classical.propDecidable _)) := by
        ext x; simp
      rw [hinter_eq, hunion_eq, add_comm]
      exact paving_submod Finset.card (fun _ _ h ↦ Finset.card_lt_card h)
        Finset.card_union_add_card_inter k hk1 𝒜 hcard hinter _ _)).toMatroid
    (by
      intro e _
      rw [Polymatroid.ofSetRank_rk, Set.inter_univ]
      dsimp only
      have hsing :
          Finset.univ.filter (fun x : α ↦ @decide (x ∈ ({e} : Set α)) (Classical.propDecidable _)) =
            {e} := by ext x; simp
      rw [hsing, Finset.card_singleton]
      split_ifs with hmem
      · let _ := hkn
        have hcard_e := hcard {e} hmem
        rw [Finset.card_singleton] at hcard_e
        omega
      · exact min_le_left 1 k)

/-- `pavingSetMatroid` is a finite matroid. -/
instance instFinitePavingSetMatroid (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (𝒜 : Set (Finset α)) (hcard : ∀ A ∈ 𝒜, A.card = k)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k) :
    (pavingSetMatroid k hk1 hkn 𝒜 hcard hinter).Finite :=
  ⟨Set.finite_univ⟩

/-- The ground set of `pavingSetMatroid` is `Set.univ`. -/
@[simp] theorem pavingSetMatroid_ground (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (𝒜 : Set (Finset α)) (hcard : ∀ A ∈ 𝒜, A.card = k)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k) :
    (pavingSetMatroid k hk1 hkn 𝒜 hcard hinter).E = Set.univ := rfl

/-- Rank formula for `pavingSetMatroid` on finite subsets `X : Finset α`: the rank is `k - 1`
when `X ∈ 𝒜` and `min X.card k` otherwise. -/
theorem pavingSetMatroid_rk (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (𝒜 : Set (Finset α)) (hcard : ∀ A ∈ 𝒜, A.card = k)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k) (X : Finset α) :
    (pavingSetMatroid k hk1 hkn 𝒜 hcard hinter).rk (X : Set α) =
      @ite ℕ (X ∈ 𝒜) (Classical.propDecidable _) (k - 1) (min X.card k) := by
  rw [pavingSetMatroid, Polymatroid.toMatroid_rk, Polymatroid.ofSetRank_rk, Set.inter_univ]
  dsimp only
  have hcoe :
      Finset.univ.filter (fun x : α ↦ @decide (x ∈ (X : Set α)) (Classical.propDecidable _)) =
        X := by ext x; simp
  rw [hcoe]

/-- Rank of a block `X ∈ 𝒜` in `pavingSetMatroid`. -/
lemma pavingSetMatroid_rk_of_mem {k : ℕ} {hk1 : 1 ≤ k} {hkn : k ≤ Fintype.card α}
    {𝒜 : Set (Finset α)} {hcard : ∀ A ∈ 𝒜, A.card = k}
    {hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k} {X : Finset α} (hX : X ∈ 𝒜) :
    (pavingSetMatroid k hk1 hkn 𝒜 hcard hinter).rk (X : Set α) = k - 1 := by
  rw [pavingSetMatroid_rk, ite_eq_left hX]

/-- Rank of a non-block `X ∉ 𝒜` in `pavingSetMatroid`. -/
lemma pavingSetMatroid_rk_of_notMem {k : ℕ} {hk1 : 1 ≤ k} {hkn : k ≤ Fintype.card α}
    {𝒜 : Set (Finset α)} {hcard : ∀ A ∈ 𝒜, A.card = k}
    {hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k} {X : Finset α} (hX : X ∉ 𝒜) :
    (pavingSetMatroid k hk1 hkn 𝒜 hcard hinter).rk (X : Set α) = min X.card k := by
  rw [pavingSetMatroid_rk, ite_eq_right hX]

/-- Independence characterization in `pavingSetMatroid`: `X : Finset α` is independent if and
only if `X ∉ 𝒜` and `X.card ≤ k`. -/
theorem pavingSetMatroid_indep_iff (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (𝒜 : Set (Finset α)) (hcard : ∀ A ∈ 𝒜, A.card = k)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k) (X : Finset α) :
    (pavingSetMatroid k hk1 hkn 𝒜 hcard hinter).Indep (X : Set α) ↔ X ∉ 𝒜 ∧ X.card ≤ k := by
  let M := pavingSetMatroid k hk1 hkn 𝒜 hcard hinter
  have hXE : (X : Set α) ⊆ M.E := by
    rw [pavingSetMatroid_ground]
    exact Set.subset_univ _
  rw [← M.nullity_eq_zero_iff_indep hXE X.finite_toSet, Matroid.nullity_def,
    pavingSetMatroid_ground, Set.inter_univ, Set.ncard_coe_finset, Nat.sub_eq_zero_iff_le]
  have hrk : M.rk (X : Set α) =
      @ite ℕ (X ∈ 𝒜) (Classical.propDecidable _) (k - 1) (min X.card k) :=
    pavingSetMatroid_rk k hk1 hkn 𝒜 hcard hinter X
  rw [hrk]
  by_cases hX : X ∈ 𝒜
  · rw [ite_eq_left hX]
    have hXc := hcard X hX
    refine ⟨fun h ↦ by omega, fun h ↦ absurd hX h.1⟩
  · rw [ite_eq_right hX]
    simp only [hX, not_false_eq_true, true_and]
    omega

/-- Dependence characterization in `pavingSetMatroid`: `X : Finset α` is dependent if and only
if `X ∈ 𝒜` or `k + 1 ≤ X.card`. -/
theorem pavingSetMatroid_dep_iff (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (𝒜 : Set (Finset α)) (hcard : ∀ A ∈ 𝒜, A.card = k)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k) (X : Finset α) :
    (pavingSetMatroid k hk1 hkn 𝒜 hcard hinter).Dep (X : Set α) ↔ X ∈ 𝒜 ∨ k + 1 ≤ X.card := by
  rw [Matroid.dep_iff, pavingSetMatroid_ground, and_iff_left (Set.subset_univ _),
    pavingSetMatroid_indep_iff]
  by_cases hX : X ∈ 𝒜 <;> simp [hX]

/-- **Circuit Characterization of Sparse-Intersection Paving Matroids**: a finite subset
`C : Finset α` is a circuit of `pavingSetMatroid` if and only if either `C ∈ 𝒜` or `C` has
cardinality `k + 1` and contains no member of `𝒜`. -/
theorem pavingSetMatroid_isCircuit_iff (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (𝒜 : Set (Finset α)) (hcard : ∀ A ∈ 𝒜, A.card = k)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k) (C : Finset α) :
    (pavingSetMatroid k hk1 hkn 𝒜 hcard hinter).IsCircuit (C : Set α) ↔
      C ∈ 𝒜 ∨ (C.card = k + 1 ∧ ∀ A ∈ 𝒜, ¬ A ⊆ C) := by
  classical
  let M := pavingSetMatroid k hk1 hkn 𝒜 hcard hinter
  rw [Matroid.isCircuit_def]
  have hmin_iff : Minimal M.Dep (C : Set α) ↔
      M.Dep (C : Set α) ∧ ∀ D : Finset α, D ⊂ C → ¬ M.Dep (D : Set α) := by
    refine ⟨fun ⟨hC, hmin⟩ ↦ ⟨hC, fun D hDC hD ↦ hDC.ne ?_⟩,
      fun ⟨hC, hmin⟩ ↦ ⟨hC, fun S hS hSC ↦ ?_⟩⟩
    · exact le_antisymm hDC.subset
        (Finset.coe_subset.mp (hmin hD (Finset.coe_subset.mpr hDC.subset)))
    · let D : Finset α := (C.finite_toSet.subset hSC).toFinset
      have hDcoe : (D : Set α) = S := Set.Finite.coe_toFinset _
      have hDC : D ⊆ C := Finset.coe_subset.mp (hDcoe.symm ▸ hSC)
      by_cases heq : D = C
      · rw [← hDcoe, heq]
      · exact absurd (hDcoe ▸ hS) (hmin D (ssubset_iff_subset_ne.mpr ⟨hDC, heq⟩))
  rw [hmin_iff, pavingSetMatroid_dep_iff]
  refine ⟨fun ⟨hCdep, hmin⟩ ↦ ?_, ?_⟩
  · rcases hCdep with hCA | hCcard
    · exact Or.inl hCA
    · refine Or.inr ⟨?_, fun A hAA hAC ↦ ?_⟩
      · by_contra hne
        have hgt : k + 2 ≤ C.card := by omega
        obtain ⟨e, heC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
        have hsub : C.erase e ⊂ C := Finset.erase_ssubset heC
        have herase_card : (C.erase e).card = C.card - 1 := Finset.card_erase_of_mem heC
        exact hmin (C.erase e) hsub ((pavingSetMatroid_dep_iff k hk1 hkn 𝒜 hcard hinter _).mpr
          (Or.inr (by omega)))
      · have hAcard := hcard A hAA
        have hne : A ≠ C := fun h ↦ by subst h; omega
        exact hmin A (ssubset_iff_subset_ne.mpr ⟨hAC, hne⟩)
          ((pavingSetMatroid_dep_iff k hk1 hkn 𝒜 hcard hinter _).mpr (Or.inl hAA))
  · rintro (hCA | ⟨hCcard, hnoA⟩)
    · refine ⟨Or.inl hCA, fun D hDC hDdep ↦ ?_⟩
      have hDlt : D.card < k := (Finset.card_lt_card hDC).trans_eq (hcard C hCA)
      rcases (pavingSetMatroid_dep_iff k hk1 hkn 𝒜 hcard hinter D).mp hDdep with hDA | hDge
      · have := hcard D hDA; omega
      · omega
    · refine ⟨Or.inr (by omega), fun D hDC hDdep ↦ ?_⟩
      have hDle : D.card ≤ k := by have := Finset.card_lt_card hDC; omega
      rcases (pavingSetMatroid_dep_iff k hk1 hkn 𝒜 hcard hinter D).mp hDdep with hDA | hDge
      · exact hnoA D hDA hDC.subset
      · omega

/-- Every `pavingSetMatroid` is a paving matroid in the sense of `Matroid.IsPaving`. -/
theorem pavingSetMatroid_isPaving (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card α)
    (𝒜 : Set (Finset α)) (hcard : ∀ A ∈ 𝒜, A.card = k)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k) :
    (pavingSetMatroid k hk1 hkn 𝒜 hcard hinter).IsPaving := by
  classical
  let M := pavingSetMatroid k hk1 hkn 𝒜 hcard hinter
  rw [Matroid.isPaving_iff_forall_ncard_ge_rank]
  intro C hC
  let C' : Finset α := (Set.toFinite C).toFinset
  have hC'coe : (C' : Set α) = C := Set.Finite.coe_toFinset _
  rw [← hC'coe] at hC ⊢
  rw [Set.ncard_coe_finset]
  have hC'circ := (pavingSetMatroid_isCircuit_iff k hk1 hkn 𝒜 hcard hinter C').mp hC
  have hC'ge : k ≤ C'.card := by
    rcases hC'circ with hA | ⟨hcardC, _⟩
    · exact (hcard C' hA).ge
    · omega
  have hMrank : M.rank ≤ k := by
    rw [← Matroid.rk_ground, pavingSetMatroid_ground]
    have huniv : (Set.univ : Set α) = (Finset.univ : Finset α) := by simp
    rw [huniv]
    change M.rk ((Finset.univ : Finset α) : Set α) ≤ k
    rw [pavingSetMatroid_rk]
    split_ifs
    · omega
    · exact min_le_right _ _
  exact hMrank.trans hC'ge

end PavingSet

section PavingQ

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Sparse-intersection paving `q`-matroid on a finite-dimensional `F`-vector space `E` determined
by a family `𝒮` of `k`-dimensional subspaces whose pairwise intersections have dimension at most
`k - 2` (expressed without subtraction underflow as `Module.finrank F (V ⊓ W) + 2 ≤ k`). -/
@[expose] noncomputable def pavingQMatroid [FiniteDimensional F E] (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ Module.finrank F E) (𝒮 : Set (Submodule F E))
    (hdim : ∀ V ∈ 𝒮, Module.finrank F V = k)
    (hinter : ∀ V ∈ 𝒮, ∀ W ∈ 𝒮, V ≠ W → Module.finrank F (V ⊓ W : Submodule F E) + 2 ≤ k) :
    QPolymatroid F E where
  rk V :=
    @ite ℚ (V ∈ 𝒮) (Classical.propDecidable _) ((k - 1 : ℕ) : ℚ)
      (min (Module.finrank F V) k : ℚ)
  rk_nonneg V := by
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rk_le_finrank' V _ := by
    split_ifs with hV
    · let _ := hkn
      rw [hdim V hV]
      exact Nat.cast_le.mpr (by omega)
    · exact min_le_left _ _
  rk_mono' V W hVW := by
    have hcast : ∀ U : Submodule F E,
        (@ite ℚ (U ∈ 𝒮) (Classical.propDecidable _) ((k - 1 : ℕ) : ℚ)
          (min (Module.finrank F U) k : ℚ)) =
          ((@ite ℕ (U ∈ 𝒮) (Classical.propDecidable _) (k - 1) (min (Module.finrank F U) k) : ℕ) :
            ℚ) := fun U ↦ by
      split_ifs
      · rfl
      · exact (Nat.cast_min _ _).symm
    rw [hcast V, hcast W, Nat.cast_le]
    exact paving_mono (fun U : Submodule F E ↦ Module.finrank F U)
      (fun _ _ h ↦ Submodule.finrank_mono h)
      (fun _ _ h ↦ Submodule.finrank_lt_finrank_of_lt h)
      k hk1 𝒮 hdim hVW
  rk_submod' V W := by
    have hcast : ∀ U : Submodule F E,
        (@ite ℚ (U ∈ 𝒮) (Classical.propDecidable _) ((k - 1 : ℕ) : ℚ)
          (min (Module.finrank F U) k : ℚ)) =
          ((@ite ℕ (U ∈ 𝒮) (Classical.propDecidable _) (k - 1) (min (Module.finrank F U) k) : ℕ) :
            ℚ) := fun U ↦ by
      split_ifs
      · rfl
      · exact (Nat.cast_min _ _).symm
    rw [hcast (V ⊔ W), hcast (V ⊓ W), hcast V, hcast W, ← Nat.cast_add, ← Nat.cast_add,
      Nat.cast_le]
    exact paving_submod (fun U : Submodule F E ↦ Module.finrank F U)
      (fun _ _ h ↦ Submodule.finrank_lt_finrank_of_lt h)
      (fun U₁ U₂ ↦ Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂)
      k hk1 𝒮 hdim hinter V W

/-- Rank formula for `pavingQMatroid` on subspaces `V : Submodule F E`. -/
theorem pavingQMatroid_rk [FiniteDimensional F E] (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ Module.finrank F E) (𝒮 : Set (Submodule F E))
    (hdim : ∀ V ∈ 𝒮, Module.finrank F V = k)
    (hinter : ∀ V ∈ 𝒮, ∀ W ∈ 𝒮, V ≠ W → Module.finrank F (V ⊓ W : Submodule F E) + 2 ≤ k)
    (V : Submodule F E) :
    (pavingQMatroid k hk1 hkn 𝒮 hdim hinter).rk V =
      @ite ℚ (V ∈ 𝒮) (Classical.propDecidable _) ((k - 1 : ℕ) : ℚ)
        (min (Module.finrank F V) k : ℚ) := rfl

/-- Rank of a block subspace `V ∈ 𝒮` in `pavingQMatroid`. -/
lemma pavingQMatroid_rk_of_mem [FiniteDimensional F E] {k : ℕ} {hk1 : 1 ≤ k}
    {hkn : k ≤ Module.finrank F E} {𝒮 : Set (Submodule F E)}
    {hdim : ∀ V ∈ 𝒮, Module.finrank F V = k}
    {hinter : ∀ V ∈ 𝒮, ∀ W ∈ 𝒮, V ≠ W → Module.finrank F (V ⊓ W : Submodule F E) + 2 ≤ k}
    {V : Submodule F E} (hV : V ∈ 𝒮) :
    (pavingQMatroid k hk1 hkn 𝒮 hdim hinter).rk V = ((k - 1 : ℕ) : ℚ) := by
  rw [pavingQMatroid_rk, ite_eq_left hV]

/-- Rank of a non-block subspace `V ∉ 𝒮` in `pavingQMatroid`. -/
lemma pavingQMatroid_rk_of_notMem [FiniteDimensional F E] {k : ℕ} {hk1 : 1 ≤ k}
    {hkn : k ≤ Module.finrank F E} {𝒮 : Set (Submodule F E)}
    {hdim : ∀ V ∈ 𝒮, Module.finrank F V = k}
    {hinter : ∀ V ∈ 𝒮, ∀ W ∈ 𝒮, V ≠ W → Module.finrank F (V ⊓ W : Submodule F E) + 2 ≤ k}
    {V : Submodule F E} (hV : V ∉ 𝒮) :
    (pavingQMatroid k hk1 hkn 𝒮 hdim hinter).rk V = (min (Module.finrank F V) k : ℚ) := by
  rw [pavingQMatroid_rk, ite_eq_right hV]

/-- Every `pavingQMatroid` is a `q`-matroid (`IsQMatroid`). -/
theorem pavingQMatroid_isQMatroid [FiniteDimensional F E] (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ Module.finrank F E) (𝒮 : Set (Submodule F E))
    (hdim : ∀ V ∈ 𝒮, Module.finrank F V = k)
    (hinter : ∀ V ∈ 𝒮, ∀ W ∈ 𝒮, V ≠ W → Module.finrank F (V ⊓ W : Submodule F E) + 2 ≤ k) :
    (pavingQMatroid k hk1 hkn 𝒮 hdim hinter).IsQMatroid := by
  intro V
  rw [pavingQMatroid_rk]
  split_ifs
  · exact ⟨k - 1, rfl⟩
  · exact ⟨min (Module.finrank F V) k, (Nat.cast_min _ _).symm⟩

/-- Dimension bound `k ≤ Module.finrank F E` transferred along a finite basis `b`. -/
lemma basis_card_le_finrank {ι : Type*} [Fintype ι] (b : Module.Basis ι F E) {k : ℕ}
    (hkn : k ≤ Fintype.card ι) : k ≤ Module.finrank F E := by
  rwa [Module.finrank_eq_card_basis b]

/-- Spans of `k`-element subsets of a basis `b` have vector-space dimension `k`. -/
lemma pavingQMatroid_hdim_of_basis {ι : Type*} (b : Module.Basis ι F E) {k : ℕ}
    {𝒜 : Set (Finset ι)} (hcard : ∀ A ∈ 𝒜, A.card = k) :
    ∀ V ∈ {Submodule.span F (b '' (A : Set ι)) | A ∈ 𝒜}, Module.finrank F V = k := by
  rintro _ ⟨A, hAA, rfl⟩
  rw [finrank_span_basis_image b (A : Set ι), Set.ncard_coe_finset, hcard A hAA]

/-- Sparse-intersection condition transferred from `Finset ι` blocks to their spans along a
basis `b`. -/
lemma pavingQMatroid_hinter_of_basis {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι F E) {k : ℕ} {𝒜 : Set (Finset ι)}
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k) :
    ∀ V ∈ {Submodule.span F (b '' (A : Set ι)) | A ∈ 𝒜},
      ∀ W ∈ {Submodule.span F (b '' (A : Set ι)) | A ∈ 𝒜},
        V ≠ W → Module.finrank F (V ⊓ W : Submodule F E) + 2 ≤ k := by
  rintro _ ⟨A, hAA, rfl⟩ _ ⟨B, hBA, rfl⟩ hne
  have hAB : A ≠ B := fun h ↦ hne (by subst h; rfl)
  rw [← span_basis_image_inter b (A : Set ι) (B : Set ι), ← Finset.coe_inter,
    finrank_span_basis_image b ((A ∩ B : Finset ι) : Set ι), Set.ncard_coe_finset]
  exact hinter A hAA B hBA hAB

/-- **Compatibility of Paving Constructions under Basis Induction**: inducing a classical
matroid along a basis `b` from the sparse-intersection paving `q`-matroid generated by
`𝒮 = {Submodule.span F (b '' (A : Set ι)) | A ∈ 𝒜}` recovers `pavingSetMatroid` on `ι`. -/
theorem toMatroid_pavingQMatroid_eq [FiniteDimensional F E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι F E) (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ Fintype.card ι) (𝒜 : Set (Finset ι)) (hcard : ∀ A ∈ 𝒜, A.card = k)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → (A ∩ B).card + 2 ≤ k)
    {𝒮 : Set (Submodule F E)}
    (h𝒮 : 𝒮 = {Submodule.span F (b '' (A : Set ι)) | A ∈ 𝒜})
    (hkn' : k ≤ Module.finrank F E)
    (hdim : ∀ V ∈ 𝒮, Module.finrank F V = k)
    (hinter' : ∀ V ∈ 𝒮, ∀ W ∈ 𝒮, V ≠ W →
      Module.finrank F (V ⊓ W : Submodule F E) + 2 ≤ k) :
    toMatroid (pavingQMatroid_isQMatroid k hk1 hkn' 𝒮 hdim hinter') b =
      pavingSetMatroid k hk1 hkn 𝒜 hcard hinter := by
  classical
  subst h𝒮
  refine matroid_eq_of_rk_eq rfl fun X ↦ ?_
  let S : Finset ι := X.toFinset
  have hS : (S : Set ι) = X := Set.coe_toFinset X
  rw [← hS, toMatroid_rk, pavingSetMatroid_rk]
  have hmem_iff : Submodule.span F (b '' (S : Set ι)) ∈
      {Submodule.span F (b '' (A : Set ι)) | A ∈ 𝒜} ↔ S ∈ 𝒜 := by
    refine ⟨?_, fun hS ↦ ⟨S, hS, rfl⟩⟩
    rintro ⟨A, hAA, hEq⟩
    have hSA : S = A := Finset.coe_inj.mp (span_basis_image_inj b hEq.symm)
    rwa [hSA]
  have hQ_is := pavingQMatroid_isQMatroid k hk1 hkn'
    {Submodule.span F (b '' (A : Set ι)) | A ∈ 𝒜} hdim hinter'
  apply Nat.cast_injective (R := ℚ)
  rw [hQ_is.natCast_natRk, pavingQMatroid_rk]
  by_cases hSA : S ∈ 𝒜
  · have hVS : Submodule.span F (b '' (S : Set ι)) ∈
        {Submodule.span F (b '' (A : Set ι)) | A ∈ 𝒜} := hmem_iff.mpr hSA
    rw [ite_eq_left hVS, ite_eq_left hSA]
  · have hVS : Submodule.span F (b '' (S : Set ι)) ∉
        {Submodule.span F (b '' (A : Set ι)) | A ∈ 𝒜} := fun h ↦ hSA (hmem_iff.mp h)
    rw [ite_eq_right hVS, ite_eq_right hSA,
      finrank_span_basis_image b (S : Set ι), Set.ncard_coe_finset, Nat.cast_min]

end PavingQ

/-! ### 3. The Vamos Matroid `V_8` and Universal Non-Representability -/

section Vamos

/-- The five `4`-element circuit-blocks of the Vamos matroid `V_8` on `Fin 8`, formed from the
four pairs `{0, 3}`, `{1, 2}`, `{4, 5}`, `{6, 7}` by omitting `{4, 5, 6, 7}`. -/
@[expose] def vamosBlocks : Set (Finset (Fin 8)) :=
  {({0, 1, 2, 3} : Finset (Fin 8)), {0, 3, 4, 5}, {1, 2, 4, 5}, {0, 3, 6, 7}, {1, 2, 6, 7}}

/-- Every block in `vamosBlocks` has cardinality `4`. -/
lemma vamosBlocks_card : ∀ A ∈ vamosBlocks, A.card = 4 := by
  rintro A (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Distinct blocks in `vamosBlocks` intersect in at most `2` elements (`(A ∩ B).card + 2 ≤ 4`). -/
lemma vamosBlocks_inter : ∀ A ∈ vamosBlocks, ∀ B ∈ vamosBlocks, A ≠ B → (A ∩ B).card + 2 ≤ 4 := by
  rintro A (rfl | rfl | rfl | rfl | rfl) B (rfl | rfl | rfl | rfl | rfl) hne <;>
    first | exact absurd rfl hne | decide

/-- The rank-`4` Vamos matroid `V_8` on `Fin 8`, defined as the sparse-intersection paving matroid
with block family `vamosBlocks`. -/
@[expose] noncomputable def vamosMatroid : Matroid (Fin 8) :=
  pavingSetMatroid 4 (by decide) (by decide) vamosBlocks vamosBlocks_card vamosBlocks_inter

/-- The ground set of `vamosMatroid` is `Set.univ`. -/
@[simp] theorem vamosMatroid_ground : vamosMatroid.E = Set.univ := rfl

/-- Rank formula for `vamosMatroid` on finite subsets `X : Finset (Fin 8)`. -/
theorem vamosMatroid_rk (X : Finset (Fin 8)) :
    vamosMatroid.rk (X : Set (Fin 8)) =
      @ite ℕ (X ∈ vamosBlocks) (Classical.propDecidable _) 3 (min X.card 4) :=
  pavingSetMatroid_rk 4 (by decide) (by decide) vamosBlocks vamosBlocks_card vamosBlocks_inter X

/-- The total rank of `vamosMatroid` is `4`. -/
theorem vamosMatroid_rank : vamosMatroid.rank = 4 := by
  rw [← Matroid.rk_ground, vamosMatroid_ground]
  have huniv : (Set.univ : Set (Fin 8)) = ((Finset.univ : Finset (Fin 8)) : Set (Fin 8)) := by
    simp
  rw [huniv, vamosMatroid_rk]
  have hnot : (Finset.univ : Finset (Fin 8)) ∉ vamosBlocks := by
    intro h
    have := vamosBlocks_card _ h
    simp at this
  rw [ite_eq_right hnot]
  decide

/-- `vamosMatroid` is a paving matroid. -/
theorem vamosMatroid_isPaving : vamosMatroid.IsPaving :=
  pavingSetMatroid_isPaving 4 (by decide) (by decide) vamosBlocks vamosBlocks_card vamosBlocks_inter

private lemma finrank_span_image_of_rk {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {v : Fin 8 → V}
    (hv : vamosMatroid = Matroid.vectorMatroid K v vamosMatroid.E) (S : Finset (Fin 8)) :
    Module.finrank K ↥(Submodule.span K (v '' (S : Set (Fin 8)))) =
      vamosMatroid.rk (S : Set (Fin 8)) := by
  have hinter : (S : Set (Fin 8)) ∩ vamosMatroid.E = (S : Set (Fin 8)) := by
    rw [vamosMatroid_ground, Set.inter_univ]
  rw [hv, Matroid.vectorMatroid_rk_eq_finrank, hinter]

private lemma span_image_finset_union {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (v : Fin 8 → V) (A B : Finset (Fin 8)) :
    Submodule.span K (v '' ((A ∪ B : Finset (Fin 8)) : Set (Fin 8))) =
      Submodule.span K (v '' (A : Set (Fin 8))) ⊔ Submodule.span K (v '' (B : Set (Fin 8))) := by
  rw [Finset.coe_union, Set.image_union, Submodule.span_union]

private lemma finrank_inf_eq_one_of_sup_eq_three {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {A B : Submodule K V}
    (hA : Module.finrank K A = 2) (hB : Module.finrank K B = 2)
    (hAB : Module.finrank K ↥(A ⊔ B) = 3) :
    Module.finrank K ↥(A ⊓ B) = 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

private lemma sup_eq_of_finrank_one {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {U W P : Submodule K V}
    (hU : Module.finrank K U = 1) (hW : Module.finrank K W = 1)
    (hUW : U ⊓ W = ⊥) (hUP : U ≤ P) (hWP : W ≤ P) (hP : Module.finrank K P = 2) :
    U ⊔ W = P := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hUW, finrank_bot, add_zero, hU, hW] at hdim
  exact Submodule.eq_of_le_of_finrank_eq (sup_le hUP hWP) (by omega)

private lemma finrank_sup_le_add {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (U W : Submodule K V) :
    Module.finrank K ↥(U ⊔ W) ≤ Module.finrank K U + Module.finrank K W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

private lemma vamosMatroid_rk_pair (A : Finset (Fin 8)) (hcard : A.card = 2) :
    vamosMatroid.rk (A : Set (Fin 8)) = 2 := by
  rw [vamosMatroid_rk]
  have hnot : A ∉ vamosBlocks := fun h ↦ by have := vamosBlocks_card A h; omega
  rw [ite_eq_right hnot, hcard]
  decide

private lemma vamosMatroid_rk_block (A : Finset (Fin 8)) (hA : A ∈ vamosBlocks) :
    vamosMatroid.rk (A : Set (Fin 8)) = 3 := by
  rw [vamosMatroid_rk, ite_eq_left hA]

private lemma vamosMatroid_rk_nonblock_ge_four (A : Finset (Fin 8)) (hnot : A ∉ vamosBlocks)
    (hge : 4 ≤ A.card) : vamosMatroid.rk (A : Set (Fin 8)) = 4 := by
  rw [vamosMatroid_rk, ite_eq_right hnot, min_eq_right hge]

/-- **Universal Non-Representability of the Vamos Matroid**: for every field `K`, `vamosMatroid`
is not linearly representable over `K`. -/
theorem not_isRepresentableOver_vamosMatroid (K : Type*) [Field K] :
    ¬ vamosMatroid.IsRepresentableOver K := by
  rintro ⟨v, hv⟩
  let V := vamosMatroid.E →₀ K
  have _ : Fintype vamosMatroid.E := by
    rw [vamosMatroid_ground]
    infer_instance
  have _ : FiniteDimensional K V :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite K K vamosMatroid.E).symm
  let P₁ : Submodule K V := Submodule.span K (v '' (({0, 3} : Finset (Fin 8)) : Set (Fin 8)))
  let P₂ : Submodule K V := Submodule.span K (v '' (({1, 2} : Finset (Fin 8)) : Set (Fin 8)))
  let P₃ : Submodule K V := Submodule.span K (v '' (({4, 5} : Finset (Fin 8)) : Set (Fin 8)))
  let P₄ : Submodule K V := Submodule.span K (v '' (({6, 7} : Finset (Fin 8)) : Set (Fin 8)))
  have hP₁ : Module.finrank K P₁ = 2 :=
    (finrank_span_image_of_rk hv _).trans (vamosMatroid_rk_pair _ (by decide))
  have hP₂ : Module.finrank K P₂ = 2 :=
    (finrank_span_image_of_rk hv _).trans (vamosMatroid_rk_pair _ (by decide))
  have hP₃ : Module.finrank K P₃ = 2 :=
    (finrank_span_image_of_rk hv _).trans (vamosMatroid_rk_pair _ (by decide))
  have hP₄ : Module.finrank K P₄ = 2 :=
    (finrank_span_image_of_rk hv _).trans (vamosMatroid_rk_pair _ (by decide))
  have hu₁₂ : ({0, 3} : Finset (Fin 8)) ∪ {1, 2} = {0, 1, 2, 3} := by decide
  have hu₁₃ : ({0, 3} : Finset (Fin 8)) ∪ {4, 5} = {0, 3, 4, 5} := by decide
  have hu₂₃ : ({1, 2} : Finset (Fin 8)) ∪ {4, 5} = {1, 2, 4, 5} := by decide
  have hu₁₄ : ({0, 3} : Finset (Fin 8)) ∪ {6, 7} = {0, 3, 6, 7} := by decide
  have hu₂₄ : ({1, 2} : Finset (Fin 8)) ∪ {6, 7} = {1, 2, 6, 7} := by decide
  have hu₃₄ : ({4, 5} : Finset (Fin 8)) ∪ {6, 7} = {4, 5, 6, 7} := by decide
  have hu₁₂₃ : ({0, 1, 2, 3} : Finset (Fin 8)) ∪ {4, 5} = {0, 1, 2, 3, 4, 5} := by decide
  have hu₁₂₄ : ({0, 1, 2, 3} : Finset (Fin 8)) ∪ {6, 7} = {0, 1, 2, 3, 6, 7} := by decide
  have hP₁₂_span :
      P₁ ⊔ P₂ = Submodule.span K (v '' (({0, 1, 2, 3} : Finset (Fin 8)) : Set (Fin 8))) := by
    rw [← span_image_finset_union, hu₁₂]
  have hP₁₂ : Module.finrank K ↥(P₁ ⊔ P₂) = 3 := by
    rw [hP₁₂_span, finrank_span_image_of_rk hv]
    exact vamosMatroid_rk_block _ (by simp [vamosBlocks])
  have hP₁₃ : Module.finrank K ↥(P₁ ⊔ P₃) = 3 := by
    rw [← span_image_finset_union, hu₁₃, finrank_span_image_of_rk hv]
    exact vamosMatroid_rk_block _ (by simp [vamosBlocks])
  have hP₂₃ : Module.finrank K ↥(P₂ ⊔ P₃) = 3 := by
    rw [← span_image_finset_union, hu₂₃, finrank_span_image_of_rk hv]
    exact vamosMatroid_rk_block _ (by simp [vamosBlocks])
  have hP₁₄ : Module.finrank K ↥(P₁ ⊔ P₄) = 3 := by
    rw [← span_image_finset_union, hu₁₄, finrank_span_image_of_rk hv]
    exact vamosMatroid_rk_block _ (by simp [vamosBlocks])
  have hP₂₄ : Module.finrank K ↥(P₂ ⊔ P₄) = 3 := by
    rw [← span_image_finset_union, hu₂₄, finrank_span_image_of_rk hv]
    exact vamosMatroid_rk_block _ (by simp [vamosBlocks])
  have hnot₃₄ : ({4, 5, 6, 7} : Finset (Fin 8)) ∉ vamosBlocks := by
    simp only [vamosBlocks, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have hP₃₄ : Module.finrank K ↥(P₃ ⊔ P₄) = 4 := by
    rw [← span_image_finset_union, hu₃₄, finrank_span_image_of_rk hv]
    exact vamosMatroid_rk_nonblock_ge_four _ hnot₃₄ (by decide)
  have hinf₃₄ : P₃ ⊓ P₄ = ⊥ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P₃ P₄
    rw [hP₃₄, hP₃, hP₄] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hL₁₃ : Module.finrank K ↥(P₁ ⊓ P₃) = 1 :=
    finrank_inf_eq_one_of_sup_eq_three hP₁ hP₃ hP₁₃
  have hL₁₄ : Module.finrank K ↥(P₁ ⊓ P₄) = 1 :=
    finrank_inf_eq_one_of_sup_eq_three hP₁ hP₄ hP₁₄
  have hL₂₃ : Module.finrank K ↥(P₂ ⊓ P₃) = 1 :=
    finrank_inf_eq_one_of_sup_eq_three hP₂ hP₃ hP₂₃
  have hL₂₄ : Module.finrank K ↥(P₂ ⊓ P₄) = 1 :=
    finrank_inf_eq_one_of_sup_eq_three hP₂ hP₄ hP₂₄
  have hdisj₁ : (P₁ ⊓ P₃) ⊓ (P₁ ⊓ P₄) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans hinf₃₄.le)
  have hdisj₂ : (P₂ ⊓ P₃) ⊓ (P₂ ⊓ P₄) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans hinf₃₄.le)
  have hsup₁ : (P₁ ⊓ P₃) ⊔ (P₁ ⊓ P₄) = P₁ :=
    sup_eq_of_finrank_one hL₁₃ hL₁₄ hdisj₁ inf_le_left inf_le_left hP₁
  have hsup₂ : (P₂ ⊓ P₃) ⊔ (P₂ ⊓ P₄) = P₂ :=
    sup_eq_of_finrank_one hL₂₃ hL₂₄ hdisj₂ inf_le_left inf_le_left hP₂
  have hP₁₂_split : P₁ ⊔ P₂ = ((P₁ ⊓ P₃) ⊔ (P₂ ⊓ P₃)) ⊔ ((P₁ ⊓ P₄) ⊔ (P₂ ⊓ P₄)) := by
    calc
      P₁ ⊔ P₂ = ((P₁ ⊓ P₃) ⊔ (P₁ ⊓ P₄)) ⊔ ((P₂ ⊓ P₃) ⊔ (P₂ ⊓ P₄)) := by
        rw [hsup₁, hsup₂]
      _ = ((P₁ ⊓ P₃) ⊔ (P₂ ⊓ P₃)) ⊔ ((P₁ ⊓ P₄) ⊔ (P₂ ⊓ P₄)) := by ac_rfl
  have hnot₁₂₃ : ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) ∉ vamosBlocks := by
    simp only [vamosBlocks, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have hnot₁₂₄ : ({0, 1, 2, 3, 6, 7} : Finset (Fin 8)) ∉ vamosBlocks := by
    simp only [vamosBlocks, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have hP₁₂₃ : Module.finrank K ↥((P₁ ⊔ P₂) ⊔ P₃) = 4 := by
    rw [hP₁₂_span, ← span_image_finset_union, hu₁₂₃, finrank_span_image_of_rk hv]
    exact vamosMatroid_rk_nonblock_ge_four _ hnot₁₂₃ (by decide)
  have hP₁₂₄ : Module.finrank K ↥((P₁ ⊔ P₂) ⊔ P₄) = 4 := by
    rw [hP₁₂_span, ← span_image_finset_union, hu₁₂₄, finrank_span_image_of_rk hv]
    exact vamosMatroid_rk_nonblock_ge_four _ hnot₁₂₄ (by decide)
  have hinf₁₂_₃ : Module.finrank K ↥((P₁ ⊔ P₂) ⊓ P₃) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) P₃
    omega
  have hinf₁₂_₄ : Module.finrank K ↥((P₁ ⊔ P₂) ⊓ P₄) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) P₄
    omega
  have hle₃ : (P₁ ⊓ P₃) ⊔ (P₂ ⊓ P₃) ≤ (P₁ ⊔ P₂) ⊓ P₃ :=
    sup_le (inf_le_inf_right P₃ le_sup_left) (inf_le_inf_right P₃ le_sup_right)
  have hle₄ : (P₁ ⊓ P₄) ⊔ (P₂ ⊓ P₄) ≤ (P₁ ⊔ P₂) ⊓ P₄ :=
    sup_le (inf_le_inf_right P₄ le_sup_left) (inf_le_inf_right P₄ le_sup_right)
  have hdim_sum₃ : Module.finrank K ↥((P₁ ⊓ P₃) ⊔ (P₂ ⊓ P₃)) = 1 := by
    have h1 : 1 ≤ Module.finrank K ↥((P₁ ⊓ P₃) ⊔ (P₂ ⊓ P₃)) :=
      hL₁₃ ▸ Submodule.finrank_mono le_sup_left
    have h2 : Module.finrank K ↥((P₁ ⊓ P₃) ⊔ (P₂ ⊓ P₃)) ≤ 1 :=
      (Submodule.finrank_mono hle₃).trans_eq hinf₁₂_₃
    omega
  have hdim_sum₄ : Module.finrank K ↥((P₁ ⊓ P₄) ⊔ (P₂ ⊓ P₄)) = 1 := by
    have h1 : 1 ≤ Module.finrank K ↥((P₁ ⊓ P₄) ⊔ (P₂ ⊓ P₄)) :=
      hL₁₄ ▸ Submodule.finrank_mono le_sup_left
    have h2 : Module.finrank K ↥((P₁ ⊓ P₄) ⊔ (P₂ ⊓ P₄)) ≤ 1 :=
      (Submodule.finrank_mono hle₄).trans_eq hinf₁₂_₄
    omega
  have hcontra := finrank_sup_le_add ((P₁ ⊓ P₃) ⊔ (P₂ ⊓ P₃)) ((P₁ ⊓ P₄) ⊔ (P₂ ⊓ P₄))
  rw [← hP₁₂_split, hP₁₂, hdim_sum₃, hdim_sum₄] at hcontra
  omega

/-- The five `4`-dimensional subspace blocks in an `8`-dimensional `F`-vector space `E` spanned
by the subsets in `vamosBlocks` along a basis `b : Module.Basis (Fin 8) F E`. -/
@[expose] def vamosSubspaces {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (b : Module.Basis (Fin 8) F E) : Set (Submodule F E) :=
  {Submodule.span F (b '' (A : Set (Fin 8))) | A ∈ vamosBlocks}

/-- The rank-`4` Vamos `q`-matroid on an `8`-dimensional `F`-vector space `E` equipped with a
basis `b : Module.Basis (Fin 8) F E`. -/
@[expose] noncomputable def vamosQMatroid {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (b : Module.Basis (Fin 8) F E) : QPolymatroid F E :=
  pavingQMatroid 4 (by decide) (basis_card_le_finrank b (by decide)) (vamosSubspaces b)
    (pavingQMatroid_hdim_of_basis b vamosBlocks_card)
    (pavingQMatroid_hinter_of_basis b vamosBlocks_inter)

/-- `vamosQMatroid b` is a `q`-matroid (`IsQMatroid`). -/
theorem vamosQMatroid_isQMatroid {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (b : Module.Basis (Fin 8) F E) :
    (vamosQMatroid b).IsQMatroid :=
  pavingQMatroid_isQMatroid _ _ _ _ _ _

/-- Inducing a classical matroid from `vamosQMatroid b` along `b` recovers `vamosMatroid`. -/
theorem toMatroid_vamosQMatroid_eq {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (b : Module.Basis (Fin 8) F E) :
    toMatroid (vamosQMatroid_isQMatroid b) b = vamosMatroid :=
  toMatroid_pavingQMatroid_eq b 4 (by decide) (by decide) vamosBlocks vamosBlocks_card
    vamosBlocks_inter rfl (basis_card_le_finrank b (by decide))
    (pavingQMatroid_hdim_of_basis b vamosBlocks_card)
    (pavingQMatroid_hinter_of_basis b vamosBlocks_inter)

/-- **Non-Representability of the Vamos `q`-Matroid**: for every `8`-dimensional `F`-vector space
`E` with basis `b` and every extension field `K` of `F`, `vamosQMatroid b` admits no matrix
representation over `K`. -/
theorem not_linearlyRepresentable_vamosQMatroid {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (b : Module.Basis (Fin 8) F E)
    (K : Type*) [Field K] [Algebra F K] :
    ¬ ∃ (k : ℕ) (G : Matrix (Fin k) (Fin 8) K),
      ∀ (t : ℕ) (Y : Matrix (Fin 8) (Fin t) F),
        (vamosQMatroid b).rk
            (Submodule.span F (Set.range (fun j : Fin t ↦ ∑ i : Fin 8, Y i j • b i))) =
          ((G * Y.map (algebraMap F K)).rank : ℚ) := by
  intro hrep
  have hmat := toMatroid_isRepresentableOver (vamosQMatroid_isQMatroid b) b hrep
  rw [toMatroid_vamosQMatroid_eq b] at hmat
  exact not_isRepresentableOver_vamosMatroid K hmat

end Vamos

end QPolymatroid

end PaperLib
