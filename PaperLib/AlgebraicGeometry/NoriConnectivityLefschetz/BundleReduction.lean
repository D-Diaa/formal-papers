module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.TupleAction

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.ReducedRelative

/-!
# Bundle Reduction from Universal Incidence to the Base-Point Slice

Reduces the vanishing of relative rational singular cohomology
`universalCIRelCohomology N d S k` (`k ≤ K`) for any `GL_{N+1}(ℂ)`-invariant subset
`S ⊆ HomogTupleSpace N d` to the vanishing of relative cohomology (or homology) of the single
base-point slice pair `(S, S₀)`, where `S₀ = { F ∈ S | p₀ ∈ projectiveZeroLocus F }` for the
standard base point `p₀ = [1 : 0 : ⋯ : 0] ∈ (ℙ^N_ℂ)^{an}`.

## Main declarations

* `AlgebraicGeometry.baseVec`, `AlgebraicGeometry.basePoint`,
  `AlgebraicGeometry.baseZeroHyperplane`, `AlgebraicGeometry.baseZeroSlice`,
  `AlgebraicGeometry.baseSlicePair`.
* `AlgebraicGeometry.isZero_universalCIRelCohomology_of_baseSlice`:
  if `H^k(S, S₀; ℚ) = 0` for all `k ≤ K` and `S` is `GL_{N+1}(ℂ)`-invariant, then
  `universalCIRelCohomology N d S k` is zero (hence `Subsingleton`) for all `k ≤ K`.
* `AlgebraicGeometry.subsingleton_universalCIRelCohomology_of_homology`:
  reduces `Subsingleton (universalCIRelCohomology N d S k)` (`k ≤ K`) to path-connectedness of
  `S` and `S₀`, nonemptiness of `S₀`, `Epi` on `H_q(S₀; ℚ) ⟶ H_q(S; ℚ)` for `1 ≤ q ≤ K`, and
  `Mono` for `1 ≤ q < K`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial TopologicalSpace Topology

namespace AlgebraicGeometry

/-! ### Base point and base-zero slice -/

section BaseSlice

/-- Standard base vector `e₀ = (1, 0, …, 0) ∈ ℂ^{N+1}`. -/
def baseVec (N : ℕ) : Fin (N + 1) → ℂ :=
  Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ ↦ 0)

/-- The standard base vector `baseVec N` is nonzero. -/
theorem baseVec_ne_zero (N : ℕ) : baseVec N ≠ 0 :=
  insertNth_one_ne_zero 0 (fun _ ↦ 0)

/-- Standard base point `[1 : 0 : ⋯ : 0] ∈ (ℙ^N_ℂ)^{an}`. -/
noncomputable def basePoint (N : ℕ) : (projectiveSpace ℂ N).Analytification ℂ :=
  projectiveSpaceChartEmbedding ℂ N 0 0

/-- `basePoint N` is the projective point associated to `baseVec N`. -/
theorem basePoint_eq_projPointOfVec (N : ℕ) :
    basePoint N = projPointOfVec (baseVec N) (baseVec_ne_zero N) :=
  (projPointOfVec_insertNth 0 (fun _ ↦ 0)).symm

/-- Linear subspace `H ⊆ HomogTupleSpace N d` of tuples vanishing at `basePoint N`. -/
def baseZeroHyperplane (N : ℕ) {h : ℕ} (d : Fin h → ℕ) : Set (HomogTupleSpace N d) :=
  { F | basePoint N ∈ projectiveZeroLocus F }

/-- A tuple lies in `baseZeroHyperplane N d` iff every component vanishes at `baseVec N`. -/
theorem mem_baseZeroHyperplane_iff {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d) :
    F ∈ baseZeroHyperplane N d ↔
      ∀ j : Fin h, MvPolynomial.aeval (baseVec N) (F.component j).1 = 0 := by
  change basePoint N ∈ projectiveZeroLocus F ↔ _
  rw [basePoint_eq_projPointOfVec, projPointOfVec_mem_projectiveZeroLocus_iff]

/-- The `e₀`-evaluation of a degree-`k` homogeneous polynomial is its `X₀^k` coefficient. -/
theorem aeval_baseVec_eq_coeff {N k : ℕ} {p : MvPolynomial (Fin (N + 1)) ℂ}
    (hp : p.IsHomogeneous k) :
    MvPolynomial.aeval (baseVec N) p = p.coeff (Finsupp.single 0 k) := by
  rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    Finsupp.prod_fintype _ _ (by simp), MvPolynomial.coeff_monomial]
  have hdeg : s.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hs)
  by_cases hseq : s = Finsupp.single 0 k
  · subst hseq
    simp only [↓reduceIte]
    have hprod : ∏ i : Fin (N + 1), baseVec N i ^ (Finsupp.single (0 : Fin (N + 1)) k i) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi
        simp [baseVec]
      · simp [Finsupp.single_eq_of_ne hi]
    rw [hprod, mul_one]
  · simp only [hseq, ↓reduceIte]
    have hex : ∃ i : Fin (N + 1), i ≠ 0 ∧ s i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hseq
      ext i
      by_cases hi : i = 0
      · subst hi
        rw [Finsupp.single_eq_same, ← hdeg, Finsupp.degree_eq_sum]
        rw [Finset.sum_eq_single 0]
        · intro b _ hb0; exact hall b hb0
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      · rw [Finsupp.single_eq_of_ne hi]
        exact hall i hi
    obtain ⟨i, hi0, hsi⟩ := hex
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi0
    have hbi : baseVec N ((0 : Fin (N + 1)).succAbove r) = 0 := by
      simp [baseVec]
    have hprod : ∏ j : Fin (N + 1), baseVec N j ^ s j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ((0 : Fin (N + 1)).succAbove r))
        (by rw [hbi, zero_pow hsi])
    rw [hprod, mul_zero]

/-- A tuple lies in `baseZeroHyperplane N d` iff the `X₀^{d j}` coefficient of each component
vanishes. -/
theorem mem_baseZeroHyperplane_iff_coeff {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d) :
    F ∈ baseZeroHyperplane N d ↔
      ∀ j : Fin h, (F.component j).1.coeff (Finsupp.single 0 (d j)) = 0 := by
  rw [mem_baseZeroHyperplane_iff]
  refine forall_congr' fun j ↦ ?_
  rw [aeval_baseVec_eq_coeff ((MvPolynomial.mem_homogeneousSubmodule (d j) _).mp (F.component j).2)]

/-- The slice `S₀ = { F ∈ S | basePoint N ∈ projectiveZeroLocus F }` viewed as a subset of `S`. -/
def baseZeroSlice (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (S : Set (HomogTupleSpace N d)) : Set S :=
  Subtype.val ⁻¹' baseZeroHyperplane N d

/-- Membership characterization for `baseZeroSlice N d S`. -/
@[simp]
theorem mem_baseZeroSlice_iff {N h : ℕ} {d : Fin h → ℕ} {S : Set (HomogTupleSpace N d)} (F : S) :
    F ∈ baseZeroSlice N d S ↔ F.1 ∈ baseZeroHyperplane N d :=
  Iff.rfl

/-- Topological pair `(S, S₀)` of `S` relative to the base-point slice `S₀`. -/
@[expose] noncomputable def baseSlicePair (N : ℕ) {h : ℕ} (d : Fin h → ℕ)
    (S : Set (HomogTupleSpace N d)) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of S) (baseZeroSlice N d S)

/-- The ambient space of `baseSlicePair N d S` is `TopCat.of S`. -/
@[simp]
theorem baseSlicePair_fst (N : ℕ) {h : ℕ} (d : Fin h → ℕ) (S : Set (HomogTupleSpace N d)) :
    (baseSlicePair N d S).fst = TopCat.of S :=
  rfl

/-- The `0`-th coordinate of `baseVec N` is `1`. -/
@[simp]
theorem baseVec_zero (N : ℕ) : baseVec N 0 = 1 := by
  simp [baseVec]

/-- Every positive coordinate `i.succ` of `baseVec N` is `0`. -/
@[grind =]
theorem baseVec_succ (N : ℕ) (i : Fin N) : baseVec N i.succ = 0 := by
  simp [baseVec]

end BaseSlice

/-! ### Explicit chart trivialization in `GL_{N+1}(ℂ)` -/

section ChartTrivialization

/-- Unipotent column-0 matrix `L(u)` with `L(u) r 0 = u r` and identity on columns `c ≠ 0`. -/
private def unipotentColZero {N : ℕ} (u : Fin (N + 1) → ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun r c ↦ if c = 0 then u r else if r = c then 1 else 0

private lemma unipotentColZero_mul {N : ℕ} {u v : Fin (N + 1) → ℂ} (hu0 : u 0 = 1) (hv0 : v 0 = 1)
    (hsum : ∀ r : Fin (N + 1), r ≠ 0 → u r + v r = 0) :
    unipotentColZero u * unipotentColZero v = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hc : c = 0
  · subst hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
    by_cases hr : r = 0
    · subst hr
      have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin (N + 1)),
          unipotentColZero u 0 x * unipotentColZero v x 0 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp [unipotentColZero, hx0, hx0.symm]
      rw [hrest]
      simp [unipotentColZero, hu0, hv0]
    · have hrMem : r ∈ Finset.univ.erase (0 : Fin (N + 1)) :=
        Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
      have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin (N + 1)),
          unipotentColZero u r x * unipotentColZero v x 0 = v r := by
        rw [Finset.sum_eq_single r]
        · simp [unipotentColZero, hr]
        · intro x hx hxr
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          simp [unipotentColZero, hx0, hxr.symm]
        · intro hnr; exact absurd hrMem hnr
      rw [hrest]
      simp [unipotentColZero, hv0, hr, hsum r hr]
  · rw [Finset.sum_eq_single c]
    · simp [unipotentColZero, hc]
    · intro x _ hxc
      simp [unipotentColZero, hc, hxc]
    · intro hnc; exact absurd (Finset.mem_univ c) hnc

private lemma unipotentColZero_mulVec_baseVec {N : ℕ} (u : Fin (N + 1) → ℂ) :
    (unipotentColZero u).mulVec (baseVec N) = u := by
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · simp [unipotentColZero, baseVec]
  · intro c _ hc0
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hc0
    simp [baseVec]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Involution permutation matrix swapping coordinates `0` and `i`. -/
private def swapMatrix {N : ℕ} (i : Fin (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun r c ↦ if r = Equiv.swap 0 i c then 1 else 0

private lemma swapMatrix_mul_self {N : ℕ} (i : Fin (N + 1)) :
    swapMatrix i * swapMatrix i = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Equiv.swap 0 i c)]
  · simp [swapMatrix]
  · intro x _ hx
    simp [swapMatrix, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma swapMatrix_mulVec {N : ℕ} (i : Fin (N + 1)) (v : Fin (N + 1) → ℂ) :
    (swapMatrix i).mulVec v = fun r ↦ v (Equiv.swap 0 i r) := by
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Equiv.swap 0 i r)]
  · simp [swapMatrix]
  · intro c _ hc
    have hne : r ≠ Equiv.swap 0 i c := fun h ↦ hc (by
      have := congrArg (Equiv.swap 0 i) h
      simpa using this.symm)
    simp [swapMatrix, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Continuous `GL_{N+1}(ℂ)` section on chart `i` sending `baseVec N ↦ Fin.insertNth i 1 w`. -/
private def chartGL {N : ℕ} (i : Fin (N + 1)) (w : Fin N → ℂ) : GL (Fin (N + 1)) ℂ :=
  let u : Fin (N + 1) → ℂ := fun k ↦ Fin.insertNth (α := fun _ ↦ ℂ) i 1 w (Equiv.swap 0 i k)
  let u' : Fin (N + 1) → ℂ := fun k ↦ if k = 0 then 1 else -u k
  have hu0 : u 0 = 1 := by simp [u]
  have hu'0 : u' 0 = 1 := by simp [u']
  have h1 : unipotentColZero u * unipotentColZero u' = 1 :=
    unipotentColZero_mul hu0 hu'0 fun r hr ↦ by simp [u', hr]
  have h2 : unipotentColZero u' * unipotentColZero u = 1 :=
    unipotentColZero_mul hu'0 hu0 fun r hr ↦ by simp [u', hr]
  { val := swapMatrix i * unipotentColZero u
    inv := unipotentColZero u' * swapMatrix i
    val_inv := by
      calc (swapMatrix i * unipotentColZero u) * (unipotentColZero u' * swapMatrix i)
          = swapMatrix i * (unipotentColZero u * unipotentColZero u') * swapMatrix i := by
              simp [Matrix.mul_assoc]
        _ = swapMatrix i * swapMatrix i := by rw [h1, Matrix.mul_one]
        _ = 1 := swapMatrix_mul_self i
    inv_val := by
      calc (unipotentColZero u' * swapMatrix i) * (swapMatrix i * unipotentColZero u)
          = unipotentColZero u' * (swapMatrix i * swapMatrix i) * unipotentColZero u := by
              simp [Matrix.mul_assoc]
        _ = unipotentColZero u' * unipotentColZero u := by
              rw [swapMatrix_mul_self i, Matrix.mul_one]
        _ = 1 := h2 }

private lemma chartGL_mulVec_baseVec {N : ℕ} (i : Fin (N + 1)) (w : Fin N → ℂ) :
    (chartGL i w).1.mulVec (baseVec N) = Fin.insertNth (α := fun _ ↦ ℂ) i 1 w := by
  change (swapMatrix i * unipotentColZero _).mulVec (baseVec N) = _
  rw [← Matrix.mulVec_mulVec, unipotentColZero_mulVec_baseVec, swapMatrix_mulVec]
  ext r
  simp

private lemma continuous_chartGL_val {N : ℕ} (i : Fin (N + 1)) :
    Continuous (fun w : Fin N → ℂ ↦ (chartGL i w).1) := by
  have hIns (k : Fin (N + 1)) :
      Continuous (fun w : Fin N → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) i 1 w k) := by
    refine Fin.succAboveCases i ?_ (fun r ↦ ?_) k
    · simp [continuous_const]
    · simp [continuous_apply]
  have hUnip : Continuous (fun w : Fin N → ℂ ↦
      unipotentColZero fun k ↦ Fin.insertNth (α := fun _ ↦ ℂ) i 1 w (Equiv.swap 0 i k)) := by
    refine continuous_matrix fun r c ↦ ?_
    by_cases hc : c = 0
    · simp only [unipotentColZero, Matrix.of_apply, hc, ↓reduceIte]
      exact hIns (Equiv.swap 0 i r)
    · simp only [unipotentColZero, Matrix.of_apply, hc, ↓reduceIte]
      exact continuous_const
  exact continuous_const.mul hUnip

private lemma continuous_chartGL_inv {N : ℕ} (i : Fin (N + 1)) :
    Continuous (fun w : Fin N → ℂ ↦ (chartGL i w)⁻¹.1) := by
  have hIns (k : Fin (N + 1)) :
      Continuous (fun w : Fin N → ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) i 1 w k) := by
    refine Fin.succAboveCases i ?_ (fun r ↦ ?_) k
    · simp [continuous_const]
    · simp [continuous_apply]
  have hUnip : Continuous (fun w : Fin N → ℂ ↦
      unipotentColZero fun k ↦ if k = 0 then (1 : ℂ) else
        -(Fin.insertNth (α := fun _ ↦ ℂ) i 1 w (Equiv.swap 0 i k))) := by
    refine continuous_matrix fun r c ↦ ?_
    by_cases hc : c = 0
    · simp only [unipotentColZero, Matrix.of_apply, hc, ↓reduceIte]
      by_cases hr : r = 0
      · simp only [hr, ↓reduceIte]; exact continuous_const
      · simp only [hr, ↓reduceIte]; exact (hIns (Equiv.swap 0 i r)).neg
    · simp only [unipotentColZero, Matrix.of_apply, hc, ↓reduceIte]
      exact continuous_const
  exact hUnip.mul continuous_const

private lemma mem_baseZeroHyperplane_pullback_chartGL_iff {N h : ℕ} {d : Fin h → ℕ}
    (i : Fin (N + 1)) (F : HomogTupleSpace N d) (w : Fin N → ℂ) :
    homogTuplePullback (chartGL i w).1 F ∈ baseZeroHyperplane N d ↔
      projectiveSpaceChartEmbedding ℂ N i w ∈ projectiveZeroLocus F := by
  rw [mem_baseZeroHyperplane_iff, projectiveSpaceChartEmbedding_mem_projectiveZeroLocus_iff]
  refine forall_congr' fun j ↦ ?_
  rw [homogTuplePullback_component, aeval_homogPolyPullback, chartGL_mulVec_baseVec]

end ChartTrivialization

/-! ### Relative cohomology vanishing helpers: empty, Mayer–Vietoris, products -/

section CohomologyHelpers

/-- Coefficient module `ℚ` in `ModuleCat.{0} ℚ`. -/
abbrev QMod : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

private lemma isZero_biprod {U V : ModuleCat.{0} ℚ} (hU : IsZero U) (hV : IsZero V) :
    IsZero (U ⊞ V) := by
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext
  · exact hU.eq_of_tgt _ _
  · exact hV.eq_of_tgt _ _

private lemma isZero_singularCohomology_of_iso {P Q : TopPair.{0}} (e : P ≅ Q) {n : ℕ}
    (hQ : IsZero (Q.singularCohomology QMod ℚ QMod n)) :
    IsZero (P.singularCohomology QMod ℚ QMod n) :=
  hQ.of_iso ((TopPair.singularCohomologyFunctor QMod ℚ QMod n).mapIso e.op).symm

private lemma isZero_singularCohomology_pair_of_isEmpty (P : TopPair.{0}) [IsEmpty P.fst] (n : ℕ) :
    IsZero (P.singularCohomology QMod ℚ QMod n) := by
  have : IsEmpty P.snd := Function.isEmpty P.map
  have hEmpty : IsZero (P.fst.singularCohomology QMod ℚ QMod n) :=
    TauCeti.isZero_singularCohomology_of_isEmpty QMod ℚ QMod P.fst n
  exact hEmpty.of_iso (asIso (P.singularCohomologyπ QMod ℚ QMod n))

private lemma isZero_of_pairMayerVietoris {X : TopCat.{0}} {A B C D : Set X}
    (hCA : C ⊆ A) (hDB : D ⊆ B)
    (hA : IsOpen ((↑) ⁻¹' A : Set ↥(A ∪ B))) (hB : IsOpen ((↑) ⁻¹' B : Set ↥(A ∪ B)))
    (hC : IsOpen ((↑) ⁻¹' C : Set ↥(C ∪ D))) (hD : IsOpen ((↑) ⁻¹' D : Set ↥(C ∪ D)))
    {K : ℕ}
    (hAC : ∀ k ≤ K, IsZero ((TopPair.ofInclusion hCA).singularCohomology QMod ℚ QMod k))
    (hBD : ∀ k ≤ K, IsZero ((TopPair.ofInclusion hDB).singularCohomology QMod ℚ QMod k))
    (hAB : ∀ k < K,
      IsZero ((TopPair.ofInclusion (Set.inter_subset_inter hCA hDB)).singularCohomology
        QMod ℚ QMod k)) :
    ∀ k ≤ K,
      IsZero ((TopPair.ofInclusion (Set.union_subset_union hCA hDB)).singularCohomology
        QMod ℚ QMod k) := by
  intro k hk
  cases k with
  | zero =>
    have hMono := TopCat.mono_singularCohomologyPairMayerVietorisToBiprod_zero
      QMod ℚ QMod hCA hDB hA hB hC hD
    have hBip := isZero_biprod (hAC 0 (Nat.zero_le K)) (hBD 0 (Nat.zero_le K))
    rw [IsZero.iff_id_eq_zero]
    rw [← cancel_mono (TopCat.singularCohomologyPairMayerVietorisToBiprod QMod ℚ QMod hCA hDB 0)]
    exact hBip.eq_of_tgt _ _
  | succ n =>
    have hEx := TopCat.singularCohomologyPairMayerVietoris_exact₁
      QMod ℚ QMod hCA hDB hA hB hC hD n (n + 1) rfl
    have hSrc := hAB n (Nat.lt_of_succ_le hk)
    have hTgt := isZero_biprod (hAC (n + 1) hk) (hBD (n + 1) hk)
    exact hEx.isZero_X₂ (hSrc.eq_of_src _ _) (hTgt.eq_of_tgt _ _)

private lemma ofInclusion_congr {X : TopCat.{0}} {s₁ t₁ s₂ t₂ : Set X}
    (h₁ : s₁ ⊆ t₁) (h₂ : s₂ ⊆ t₂) (hs : s₁ = s₂) (ht : t₁ = t₂) :
    TopPair.ofInclusion (X := X) h₁ = TopPair.ofInclusion (X := X) h₂ := by
  subst hs; subst ht; rfl

/-- Multiplying a pair `(X, A)` by a contractible space `T` preserves relative cohomology. -/
private lemma isZero_prod_contractible {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    [ContractibleSpace T] {A : Set X} {n : ℕ}
    (hP : IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology QMod ℚ QMod n)) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (X × T)) (A ×ˢ Set.univ)).singularCohomology
      QMod ℚ QMod n) := by
  obtain ⟨t₀, ⟨H⟩⟩ := _root_.id_nullhomotopic T
  let P : TopPair.{0} := TopPair.ofSubset (X := TopCat.of X) A
  let PT : TopPair.{0} := TopPair.ofSubset (X := TopCat.of (X × T)) (A ×ˢ Set.univ)
  let p : PT ⟶ P := TopPair.ofSubsetMap (TopCat.ofHom ContinuousMap.fst) fun _ hx ↦ hx.1
  let s : P ⟶ PT := TopPair.ofSubsetMap
    (TopCat.ofHom (ContinuousMap.id X |>.prodMk (ContinuousMap.const X t₀)))
    fun x hx ↦ ⟨hx, Set.mem_univ _⟩
  have hsp : s ≫ p = 𝟙 P :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (fun _ h ↦ h)
      (by ext x; rfl)).trans (TopPair.ofSubsetMap_id _)
  let F : ContinuousMap.Homotopy (ContinuousMap.id (X × T))
      ((ContinuousMap.id X |>.prodMk (ContinuousMap.const X t₀)).comp ContinuousMap.fst) :=
    { toFun q := (q.2.1, H (q.1, q.2.2))
      continuous_toFun :=
        (continuous_fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      map_zero_left q := Prod.ext rfl (H.apply_zero q.2)
      map_one_left q := Prod.ext rfl (H.apply_one q.2) }
  have hpsEq : TopPair.ofSubsetMap (X := TopCat.of (X × T)) (Y := TopCat.of (X × T))
      (B := A ×ˢ Set.univ) (B' := A ×ˢ Set.univ)
      (TopCat.ofHom ((ContinuousMap.id X |>.prodMk (ContinuousMap.const X t₀)).comp
        ContinuousMap.fst))
      (fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩) = p ≫ s :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext q <;> rfl)).symm
  have hidEq : TopPair.ofSubsetMap (X := TopCat.of (X × T)) (Y := TopCat.of (X × T))
      (B := A ×ˢ Set.univ) (B' := A ×ˢ Set.univ)
      (TopCat.ofHom (ContinuousMap.id (X × T)))
      (fun _ hq ↦ hq) = 𝟙 PT := by
    apply TopPair.hom_ext_of_fst
    ext q
    simp [PT]
  let Hps : TopPair.Homotopy (p ≫ s) (𝟙 PT) :=
    hpsEq ▸ hidEq ▸ (TopPair.ofSubsetHomotopy (X := TopCat.of (X × T)) (Y := TopCat.of (X × T))
      (B := A ×ˢ Set.univ) (B' := A ×ˢ Set.univ)
      (g₀ := TopCat.ofHom (ContinuousMap.id (X × T)))
      (g₁ := TopCat.ofHom ((ContinuousMap.id X |>.prodMk (ContinuousMap.const X t₀)).comp
        ContinuousMap.fst))
      F (fun τ q hq ↦ ⟨hq.1, Set.mem_univ _⟩)).symm
  let Hsp : TopPair.Homotopy (s ≫ p) (𝟙 P) := hsp ▸ TopPair.Homotopy.refl (𝟙 P)
  have : IsIso (TopPair.singularCohomologyMap (R := QMod) (k := ℚ) (M := QMod) p n) :=
    TopPair.isIso_singularCohomologyMap p s Hps Hsp QMod ℚ QMod n
  exact hP.of_iso (asIso (TopPair.singularCohomologyMap (R := QMod) (k := ℚ) (M := QMod) p n)).symm

private lemma isZero_prod_puncturedComplex {X : Type} [TopologicalSpace X] {A : Set X} {K : ℕ}
    (hP : ∀ k ≤ K,
      IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology QMod ℚ QMod k)) :
    ∀ k ≤ K,
      IsZero ((TopPair.ofSubset (X := TopCat.of (X × ({0}ᶜ : Set ℂ)))
        (A ×ˢ Set.univ)).singularCohomology QMod ℚ QMod k) := by
  let Wpos : Set ℂ := { z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 0) }
  let Wneg : Set ℂ := { z : ℂ | ¬ (z.im = 0 ∧ 0 ≤ z.re) }
  let Hpos : Set ℂ := { z : ℂ | 0 < z.im }
  let Hneg : Set ℂ := { z : ℂ | z.im < 0 }
  have hOpenWpos : IsOpen Wpos :=
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le Complex.continuous_re continuous_const)).isOpen_compl
  have hOpenWneg : IsOpen Wneg :=
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)).isOpen_compl
  have hOpenHpos : IsOpen Hpos := isOpen_lt continuous_const Complex.continuous_im
  have hOpenHneg : IsOpen Hneg := isOpen_lt Complex.continuous_im continuous_const
  have hStarWpos : StarConvex ℝ (1 : ℂ) Wpos := by
    intro z hz a b ha hb hab ⟨him, hre⟩
    have him' : b * z.im = 0 := by simpa [Complex.add_im, Complex.real_smul] using him
    have hre' : a + b * z.re ≤ 0 := by simpa [Complex.add_re, Complex.real_smul] using hre
    rcases mul_eq_zero.mp him' with rfl | hzim
    · linarith
    · have hzre : 0 < z.re := by
        by_contra hle
        exact hz ⟨hzim, le_of_not_gt hle⟩
      have hbpos : 0 < b := lt_of_le_of_ne hb (by
        intro hb0; rw [← hb0] at hab hre'; linarith)
      nlinarith
  have hStarWneg : StarConvex ℝ (-1 : ℂ) Wneg := by
    intro z hz a b ha hb hab ⟨him, hre⟩
    have him' : b * z.im = 0 := by simpa [Complex.add_im, Complex.real_smul] using him
    have hre' : 0 ≤ -a + b * z.re := by simpa [Complex.add_re, Complex.real_smul] using hre
    rcases mul_eq_zero.mp him' with rfl | hzim
    · linarith
    · have hzre : z.re < 0 := by
        by_contra hge
        exact hz ⟨hzim, le_of_not_gt hge⟩
      have hbpos : 0 < b := lt_of_le_of_ne hb (by
        intro hb0; rw [← hb0] at hab hre'; linarith)
      nlinarith
  have hStarHpos : StarConvex ℝ Complex.I Hpos := by
    intro z hz a b ha hb hab
    have hzim : 0 < z.im := hz
    change 0 < (a • Complex.I + b • z).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · linarith
    · nlinarith
  have hStarHneg : StarConvex ℝ (-Complex.I) Hneg := by
    intro z hz a b ha hb hab
    have hzim : z.im < 0 := hz
    change (a • (-Complex.I) + b • z).im < 0
    simp only [Complex.add_im, Complex.neg_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, mul_neg]
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · linarith
    · nlinarith
  have : ContractibleSpace Wpos := hStarWpos.contractibleSpace ⟨1, by simp [Wpos]⟩
  have : ContractibleSpace Wneg := hStarWneg.contractibleSpace ⟨-1, by simp [Wneg]⟩
  have : ContractibleSpace Hpos := hStarHpos.contractibleSpace ⟨Complex.I, by simp [Hpos]⟩
  have : ContractibleSpace Hneg := hStarHneg.contractibleSpace ⟨-Complex.I, by simp [Hneg]⟩
  have hIsoProd (U : Set ℂ) :
      TopPair.ofInclusion (X := TopCat.of (X × ℂ)) (s := A ×ˢ U) (t := Set.univ ×ˢ U)
        (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl) ≅
      TopPair.ofSubset (X := TopCat.of (X × U)) (A ×ˢ Set.univ) := by
    let e : ↥(Set.univ ×ˢ U : Set (X × ℂ)) ≃ₜ X × U :=
      { toFun q := (q.1.1, ⟨q.1.2, q.2.2⟩)
        invFun q := ⟨(q.1, q.2.1), ⟨Set.mem_univ _, q.2.2⟩⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        continuous_invFun :=
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
    refine (TopPair.ofSubsetPreimageValIso (X := TopCat.of (X × ℂ))
        (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl)).symm ≪≫
      TopPair.ofSubsetIso (X := TopCat.of ↥(Set.univ ×ˢ U : Set (X × ℂ)))
        (Y := TopCat.of (X × U)) e (fun q ↦ by
          change q.1 ∈ A ×ˢ U ↔ (q.1.1, (⟨q.1.2, q.2.2⟩ : U)) ∈ A ×ˢ Set.univ
          simp [q.2.2])
  have hOpenInProd (U V W : Set ℂ) (hW : IsOpen W) (S : Set X) :
      IsOpen ((Subtype.val : ↥((S ×ˢ U) ∪ (S ×ˢ V)) → X × ℂ) ⁻¹' (S ×ˢ W)) := by
    have heq : (Subtype.val : ↥((S ×ˢ U) ∪ (S ×ˢ V)) → X × ℂ) ⁻¹' (S ×ˢ W) =
        (Subtype.val : ↥((S ×ˢ U) ∪ (S ×ˢ V)) → X × ℂ) ⁻¹' (Set.univ ×ˢ W) := by
      ext ⟨⟨x, z⟩, hxz⟩
      rcases hxz with ⟨hx, _⟩ | ⟨hx, _⟩ <;> simp [hx]
    rw [heq]
    exact (isOpen_univ.prod hW).preimage continuous_subtype_val
  have hH_union : ∀ k ≤ K,
      IsZero ((TopPair.ofInclusion (X := TopCat.of (X × ℂ))
        (s := (A ×ˢ Hpos) ∪ (A ×ˢ Hneg)) (t := (Set.univ ×ˢ Hpos) ∪ (Set.univ ×ˢ Hneg))
        (Set.union_subset_union (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl)
          (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl))).singularCohomology
        QMod ℚ QMod k) := by
    refine isZero_of_pairMayerVietoris
      (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl)
      (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl)
      (hOpenInProd Hpos Hneg Hpos hOpenHpos Set.univ)
      (hOpenInProd Hpos Hneg Hneg hOpenHneg Set.univ)
      (hOpenInProd Hpos Hneg Hpos hOpenHpos A)
      (hOpenInProd Hpos Hneg Hneg hOpenHneg A)
      (fun k hk ↦ isZero_singularCohomology_of_iso (hIsoProd Hpos)
        (isZero_prod_contractible (hP k hk)))
      (fun k hk ↦ isZero_singularCohomology_of_iso (hIsoProd Hneg)
        (isZero_prod_contractible (hP k hk)))
      (fun k _ ↦ ?_)
    have : IsEmpty (TopPair.ofInclusion (X := TopCat.of (X × ℂ))
        (Set.inter_subset_inter (Set.prod_mono (Set.subset_univ A) (Set.Subset.rfl : Hpos ⊆ Hpos))
          (Set.prod_mono (Set.subset_univ A) (Set.Subset.rfl : Hneg ⊆ Hneg)))).fst :=
      Set.isEmpty_coe_sort.mpr (Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, z⟩ ⟨h1, h2⟩ ↦
        lt_asymm (show (0 : ℝ) < z.im from h1.2) (show z.im < (0 : ℝ) from h2.2))
    exact isZero_singularCohomology_pair_of_isEmpty _ k
  have hInterW : Wpos ∩ Wneg = Hpos ∪ Hneg := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union, Wpos, Wneg, Hpos, Hneg, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hne : z.im ≠ 0 := fun him ↦ by
        rcases le_total z.re 0 with hle | hge
        · exact h1 ⟨him, hle⟩
        · exact h2 ⟨him, hge⟩
      exact (lt_or_gt_of_ne hne).symm
    · rintro (hpos | hneg)
      · exact ⟨fun h ↦ (ne_of_gt hpos) h.1, fun h ↦ (ne_of_gt hpos) h.1⟩
      · exact ⟨fun h ↦ (ne_of_lt hneg) h.1, fun h ↦ (ne_of_lt hneg) h.1⟩
  have hUnionW : Wpos ∪ Wneg = ({0}ᶜ : Set ℂ) := by
    ext z
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Wpos, Wneg,
      Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) rfl <;> exact h ⟨rfl, le_rfl⟩
    · intro hz
      by_cases him : z.im = 0
      · have hre : z.re ≠ 0 := fun hr ↦ hz (Complex.ext hr him)
        rcases lt_or_gt_of_ne hre with hlt | hgt
        · exact Or.inr fun h ↦ not_le_of_gt hlt h.2
        · exact Or.inl fun h ↦ not_le_of_gt hgt h.2
      · exact Or.inl fun h ↦ him h.1
  have hW_union : ∀ k ≤ K,
      IsZero ((TopPair.ofInclusion (X := TopCat.of (X × ℂ))
        (s := (A ×ˢ Wpos) ∪ (A ×ˢ Wneg)) (t := (Set.univ ×ˢ Wpos) ∪ (Set.univ ×ˢ Wneg))
        (Set.union_subset_union (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl)
          (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl))).singularCohomology
        QMod ℚ QMod k) := by
    refine isZero_of_pairMayerVietoris
      (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl)
      (Set.prod_mono (Set.subset_univ A) Set.Subset.rfl)
      (hOpenInProd Wpos Wneg Wpos hOpenWpos Set.univ)
      (hOpenInProd Wpos Wneg Wneg hOpenWneg Set.univ)
      (hOpenInProd Wpos Wneg Wpos hOpenWpos A)
      (hOpenInProd Wpos Wneg Wneg hOpenWneg A)
      (fun k hk ↦ isZero_singularCohomology_of_iso (hIsoProd Wpos)
        (isZero_prod_contractible (hP k hk)))
      (fun k hk ↦ isZero_singularCohomology_of_iso (hIsoProd Wneg)
        (isZero_prod_contractible (hP k hk)))
      (fun k hk ↦ ?_)
    have hsEq : (A ×ˢ Wpos) ∩ (A ×ˢ Wneg) = (A ×ˢ Hpos) ∪ (A ×ˢ Hneg) := by
      rw [Set.prod_inter_prod, Set.inter_self, hInterW, Set.prod_union]
    have htEq : ((Set.univ : Set X) ×ˢ Wpos) ∩ ((Set.univ : Set X) ×ˢ Wneg) =
        ((Set.univ : Set X) ×ˢ Hpos) ∪ ((Set.univ : Set X) ×ˢ Hneg) := by
      rw [Set.prod_inter_prod, Set.inter_self, hInterW, Set.prod_union]
    have hEqPair : TopPair.ofInclusion (X := TopCat.of (X × ℂ))
        (Set.inter_subset_inter
          (Set.prod_mono (Set.subset_univ A) (Set.Subset.rfl : Wpos ⊆ Wpos))
          (Set.prod_mono (Set.subset_univ A) (Set.Subset.rfl : Wneg ⊆ Wneg))) =
        TopPair.ofInclusion (X := TopCat.of (X × ℂ))
          (Set.union_subset_union
            (Set.prod_mono (Set.subset_univ A) (Set.Subset.rfl : Hpos ⊆ Hpos))
            (Set.prod_mono (Set.subset_univ A) (Set.Subset.rfl : Hneg ⊆ Hneg))) :=
      ofInclusion_congr _ _ hsEq htEq
    exact isZero_singularCohomology_of_iso (eqToIso hEqPair) (hH_union k (le_of_lt hk))
  intro k hk
  have hsEq : (A ×ˢ Wpos) ∪ (A ×ˢ Wneg) = A ×ˢ ({0}ᶜ : Set ℂ) := by
    rw [← Set.prod_union, hUnionW]
  have htEq : ((Set.univ : Set X) ×ˢ Wpos) ∪ ((Set.univ : Set X) ×ˢ Wneg) =
      (Set.univ : Set X) ×ˢ ({0}ᶜ : Set ℂ) := by
    rw [← Set.prod_union, hUnionW]
  have hEqPair : TopPair.ofInclusion (X := TopCat.of (X × ℂ))
      (Set.union_subset_union
        (Set.prod_mono (Set.subset_univ A) (Set.Subset.rfl : Wpos ⊆ Wpos))
        (Set.prod_mono (Set.subset_univ A) (Set.Subset.rfl : Wneg ⊆ Wneg))) =
      TopPair.ofInclusion (X := TopCat.of (X × ℂ))
        (Set.prod_mono (Set.subset_univ A) (Set.Subset.rfl : ({0}ᶜ : Set ℂ) ⊆ {0}ᶜ)) :=
    ofInclusion_congr _ _ hsEq htEq
  exact isZero_singularCohomology_of_iso ((hIsoProd ({0}ᶜ : Set ℂ)).symm ≪≫ (eqToIso hEqPair).symm)
    (hW_union k hk)

/-- Multiplying `(X, A)` by a product of `n` factors, each either `ℂ` or `ℂ \ {0}`, preserves
vanishing of `H^k(-; ℚ)` for all `k ≤ K`. -/
private lemma isZero_prod_affineTorus {X : Type} [TopologicalSpace X] {A : Set X} {K : ℕ}
    (hP : ∀ k ≤ K,
      IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology QMod ℚ QMod k))
    (n : ℕ) (B : Fin n → Set ℂ) (hB : ∀ r, B r = Set.univ ∨ B r = ({0}ᶜ : Set ℂ)) :
    ∀ k ≤ K,
      IsZero ((TopPair.ofSubset (X := TopCat.of (X × (∀ r : Fin n, B r)))
        (A ×ˢ Set.univ)).singularCohomology QMod ℚ QMod k) := by
  induction n generalizing X A with
  | zero =>
    have : ContractibleSpace (∀ r : Fin 0, B r) := inferInstance
    exact fun k hk ↦ isZero_prod_contractible (hP k hk)
  | succ m ih =>
    let Btail : Fin m → Set ℂ := fun r ↦ B r.succ
    have hTail := ih hP Btail (fun r ↦ hB r.succ)
    let ePi : (∀ r : Fin (m + 1), B r) ≃ₜ (∀ r : Fin m, Btail r) × B 0 :=
      { toFun f := (fun r ↦ f r.succ, f 0)
        invFun p := Fin.cons p.2 p.1
        left_inv f := by
          ext r
          refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp
        right_inv p := by
          ext <;> simp
        continuous_toFun :=
          (continuous_pi fun r ↦ continuous_apply r.succ).prodMk (continuous_apply 0)
        continuous_invFun := continuous_pi fun r ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) r
          · simpa using continuous_snd
          · change Continuous fun p : (∀ r : Fin m, Btail r) × B 0 ↦ p.1 j
            exact (continuous_apply j).comp continuous_fst }
    let eAll : X × (∀ r : Fin (m + 1), B r) ≃ₜ (X × (∀ r : Fin m, Btail r)) × B 0 :=
      ((Homeomorph.refl X).prodCongr ePi).trans (Homeomorph.prodAssoc _ _ _).symm
    have hIso : TopPair.ofSubset (X := TopCat.of (X × (∀ r : Fin (m + 1), B r))) (A ×ˢ Set.univ) ≅
        TopPair.ofSubset (X := TopCat.of ((X × (∀ r : Fin m, Btail r)) × B 0))
          ((A ×ˢ Set.univ) ×ˢ Set.univ) :=
      TopPair.ofSubsetIso eAll fun q ↦ by
        simp only [Set.mem_prod, Set.mem_univ, and_true]
        rfl
    intro k hk
    refine isZero_singularCohomology_of_iso hIso ?_
    rcases hB 0 with hU | hPunc
    · have e0 : B 0 ≃ₜ (Set.univ : Set ℂ) := Homeomorph.setCongr hU
      have : ContractibleSpace (Set.univ : Set ℂ) :=
        (convex_univ (𝕜 := ℝ) (E := ℂ)).starConvex (Set.mem_univ (0 : ℂ)) |>.contractibleSpace
          ⟨0, Set.mem_univ 0⟩
      have : ContractibleSpace (B 0) := e0.contractibleSpace
      exact isZero_prod_contractible (hTail k hk)
    · have e0 : B 0 ≃ₜ ({0}ᶜ : Set ℂ) := Homeomorph.setCongr hPunc
      let eProd := (Homeomorph.refl (X × (∀ r : Fin m, Btail r))).prodCongr e0
      have hIso0 : TopPair.ofSubset (X := TopCat.of ((X × (∀ r : Fin m, Btail r)) × B 0))
            ((A ×ˢ Set.univ) ×ˢ Set.univ) ≅
          TopPair.ofSubset (X := TopCat.of ((X × (∀ r : Fin m, Btail r)) × ({0}ᶜ : Set ℂ)))
            ((A ×ˢ Set.univ) ×ˢ Set.univ) :=
        TopPair.ofSubsetIso eProd fun q ↦ by simp [eProd]
      exact isZero_singularCohomology_of_iso hIso0 (isZero_prod_puncturedComplex hTail k hk)

end CohomologyHelpers

/-! ### Patch induction on `(ℙ^N_ℂ)^{an}` -/

section PatchInduction

/-- Standard affine chart open set `U_i ⊆ (ℙ^N_ℂ)^{an}`. -/
private noncomputable def chartOpen (N : ℕ) (i : Fin (N + 1)) :
    Set ((projectiveSpace ℂ N).Analytification ℂ) :=
  Set.range (projectiveSpaceChartEmbedding ℂ N i)

private lemma isOpen_chartOpen (N : ℕ) (i : Fin (N + 1)) : IsOpen (chartOpen N i) :=
  (isOpenEmbedding_projectiveSpaceChartEmbedding ℂ N i).isOpen_range

private lemma mem_chartOpen_projPointOfVec_iff {N : ℕ} {z : Fin (N + 1) → ℂ} (hz : z ≠ 0)
    (j : Fin (N + 1)) :
    projPointOfVec z hz ∈ chartOpen N j ↔ z j ≠ 0 := by
  constructor
  · rintro ⟨w, hw⟩ hzj
    let F : HomogTupleSpace N (fun _ : Fin 1 ↦ 1) := fun _ ↦
      ⟨MvPolynomial.X j, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
        (MvPolynomial.isHomogeneous_X ℂ j)⟩
    have hmem : projPointOfVec z hz ∈ projectiveZeroLocus F :=
      (projPointOfVec_mem_projectiveZeroLocus_iff F hz).mpr fun _ ↦ by
        change MvPolynomial.aeval z (MvPolynomial.X j) = 0
        simpa using hzj
    rw [← hw] at hmem
    have hw0 := (projectiveSpaceChartEmbedding_mem_projectiveZeroLocus_iff F j w).mp hmem 0
    change MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ ℂ) j 1 w) (MvPolynomial.X j) = 0 at hw0
    simp at hw0
  · intro hzj
    rw [projPointOfVec_eq_chartEmbedding z hz j hzj]
    exact ⟨_, rfl⟩

private lemma chartEmbedding_mem_chartOpen_iff {N : ℕ} (i j : Fin (N + 1)) (w : Fin N → ℂ) :
    projectiveSpaceChartEmbedding ℂ N i w ∈ chartOpen N j ↔
      Fin.insertNth (α := fun _ ↦ ℂ) i 1 w j ≠ 0 := by
  rw [← projPointOfVec_insertNth i w, mem_chartOpen_projPointOfVec_iff]

/-- Patch `W(F, G) = (⋃ i ∈ F, U_i) ∩ (⋂ j ∈ G, U_j) ⊆ (ℙ^N_ℂ)^{an}`. -/
private noncomputable def chartPatch (N : ℕ) (F G : Finset (Fin (N + 1))) :
    Set ((projectiveSpace ℂ N).Analytification ℂ) :=
  (⋃ i ∈ F, chartOpen N i) ∩ (⋂ j ∈ G, chartOpen N j)

private lemma isOpen_chartPatch (N : ℕ) (F G : Finset (Fin (N + 1))) :
    IsOpen (chartPatch N F G) :=
  (isOpen_biUnion fun i _ ↦ isOpen_chartOpen N i).inter
    (isOpen_biInter_finset fun j _ ↦ isOpen_chartOpen N j)

/-- **Bundle reduction (cohomology form)**: for any `GL_{N+1}(ℂ)`-invariant subset
`S ⊆ HomogTupleSpace N d`, vanishing of `H^k(S, S₀; ℚ)` for all `k ≤ K` implies vanishing of
`universalCIRelCohomology N d S k` for all `k ≤ K`. -/
theorem isZero_universalCIRelCohomology_of_baseSlice {N h : ℕ} {d : Fin h → ℕ}
    {S : Set (HomogTupleSpace N d)}
    (hInv : ∀ (g : GL (Fin (N + 1)) ℂ) (F : HomogTupleSpace N d),
      homogTuplePullback g.1 F ∈ S ↔ F ∈ S)
    {K : ℕ}
    (hSlice : ∀ k ≤ K,
      IsZero ((baseSlicePair N d S).singularCohomology QMod ℚ QMod k)) :
    ∀ k ≤ K, IsZero (universalCIRelCohomology N d S k) := by
  let Amb : TopCat.{0} := TopCat.of (S × (projectiveSpace ℂ N).Analytification ℂ)
  let Y : Set Amb := universalCIIncidence N d S
  let pairOver (U : Set ((projectiveSpace ℂ N).Analytification ℂ)) : TopPair.{0} :=
    TopPair.ofInclusion (X := Amb) (s := Y ∩ (Set.univ ×ˢ U)) (t := Set.univ ×ˢ U)
      Set.inter_subset_right
  -- Singleton patch case: `F = {i₀}`, arbitrary `G`.
  have hSingle (i₀ : Fin (N + 1)) (G : Finset (Fin (N + 1))) :
      ∀ k ≤ K, IsZero ((pairOver (chartPatch N {i₀} G)).singularCohomology QMod ℚ QMod k) := by
    let B : Fin N → Set ℂ := fun r ↦ if i₀.succAbove r ∈ G then ({0}ᶜ : Set ℂ) else Set.univ
    have hB : ∀ r, B r = Set.univ ∨ B r = ({0}ᶜ : Set ℂ) := fun r ↦ by
      by_cases hmem : i₀.succAbove r ∈ G <;> simp [B, hmem]
    let chart := projectiveSpaceChartEmbedding ℂ N i₀
    have hEmb : IsOpenEmbedding chart := isOpenEmbedding_projectiveSpaceChartEmbedding ℂ N i₀
    have hPre : ∀ w : Fin N → ℂ,
        chart w ∈ chartPatch N {i₀} G ↔ ∀ r : Fin N, w r ∈ B r := by
      intro w
      simp only [chartPatch, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_inter_iff,
        Set.mem_iInter]
      constructor
      · rintro ⟨_, hG⟩ r
        by_cases hr : i₀.succAbove r ∈ G
        · simp only [B, hr, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff]
          have hmem := (chartEmbedding_mem_chartOpen_iff i₀ (i₀.succAbove r) w).mp (hG _ hr)
          simpa using hmem
        · simp [B, hr]
      · intro hw
        refine ⟨⟨w, rfl⟩, fun j hj ↦ ?_⟩
        rw [chartEmbedding_mem_chartOpen_iff]
        refine Fin.succAboveCases i₀ ?_ (fun r ↦ ?_) j hj
        · intro _; simp
        · intro hr
          have hwr := hw r
          simp only [B, hr, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at hwr
          simpa using hwr
    let U : Set (Fin N → ℂ) := { w | ∀ r, w r ∈ B r }
    have hRange : chart '' U = chartPatch N {i₀} G := by
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩; exact (hPre w).mpr hw
      · intro hp
        have hp' : p ∈ chartOpen N i₀ := by
          simpa [chartPatch] using hp.1
        obtain ⟨w, rfl⟩ := hp'
        exact ⟨w, (hPre w).mp hp, rfl⟩
    let e1 : U ≃ₜ ↥(chartPatch N {i₀} G) :=
      (hEmb.isEmbedding.homeomorphImage U).trans (Homeomorph.setCongr hRange)
    let e2 : U ≃ₜ (∀ r : Fin N, B r) :=
      { toFun w r := ⟨w.1 r, w.2 r⟩
        invFun f := ⟨fun r ↦ (f r).1, fun r ↦ (f r).2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := continuous_pi fun r ↦
          ((continuous_apply r).comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          (continuous_pi fun r ↦ continuous_subtype_val.comp (continuous_apply r)).subtype_mk _ }
    let ePatch : ↥(chartPatch N {i₀} G) ≃ₜ (∀ r : Fin N, B r) := e1.symm.trans e2
    have hChart_ePatch (p : ↥(chartPatch N {i₀} G)) :
        chart (fun r ↦ (ePatch p r).1) = p.1 := by
      change (e1 (e1.symm p)).1 = p.1
      rw [e1.apply_symm_apply]
    let toVec (f : ∀ r : Fin N, B r) : Fin N → ℂ := fun r ↦ (f r).1
    have hContToVec : Continuous toVec :=
      continuous_pi fun r ↦ continuous_subtype_val.comp (continuous_apply r)
    let eTriv : ↥(Set.univ ×ˢ chartPatch N {i₀} G : Set Amb) ≃ₜ S × (∀ r : Fin N, B r) :=
      { toFun q :=
          let f := ePatch ⟨q.1.2, q.2.2⟩
          (⟨homogTuplePullback (chartGL i₀ (toVec f)).1 q.1.1.1,
            (hInv (chartGL i₀ (toVec f)) q.1.1.1).mpr q.1.1.2⟩, f)
        invFun p :=
          let g := chartGL i₀ (toVec p.2)
          let F : S := ⟨homogTuplePullback g⁻¹.1 p.1.1, (hInv g⁻¹ p.1.1).mpr p.1.2⟩
          let pt : ↥(chartPatch N {i₀} G) := ePatch.symm p.2
          ⟨(F, pt.1), ⟨Set.mem_univ _, pt.2⟩⟩
        left_inv q := by
          apply Subtype.ext
          apply Prod.ext
          · apply Subtype.ext
            simp only [homogTuplePullback_mul, Units.mul_inv, homogTuplePullback_one]
          · exact congrArg Subtype.val (ePatch.symm_apply_apply ⟨q.1.2, q.2.2⟩)
        right_inv p := by
          apply Prod.ext
          · apply Subtype.ext
            have hf : ePatch (ePatch.symm p.2) = p.2 := ePatch.apply_symm_apply p.2
            simp only [hf, homogTuplePullback_mul, Units.inv_mul, homogTuplePullback_one]
          · exact ePatch.apply_symm_apply p.2
        continuous_toFun := by
          have hf : Continuous (fun q : ↥(Set.univ ×ˢ chartPatch N {i₀} G : Set Amb) ↦
              ePatch ⟨q.1.2, q.2.2⟩) :=
            ePatch.continuous.comp
              ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
          have hMat : Continuous (fun q : ↥(Set.univ ×ˢ chartPatch N {i₀} G : Set Amb) ↦
              (chartGL i₀ (toVec (ePatch ⟨q.1.2, q.2.2⟩))).1) :=
            (continuous_chartGL_val i₀).comp (hContToVec.comp hf)
          have hF : Continuous (fun q : ↥(Set.univ ×ˢ chartPatch N {i₀} G : Set Amb) ↦
              q.1.1.1) :=
            continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
          exact ((continuous_homogTuplePullback.comp (hMat.prodMk hF)).subtype_mk _).prodMk hf
        continuous_invFun := by
          have hMat : Continuous (fun p : S × (∀ r : Fin N, B r) ↦
              (chartGL i₀ (toVec p.2))⁻¹.1) :=
            (continuous_chartGL_inv i₀).comp (hContToVec.comp continuous_snd)
          have hF : Continuous (fun p : S × (∀ r : Fin N, B r) ↦ p.1.1) :=
            continuous_subtype_val.comp continuous_fst
          have hF' : Continuous (fun p : S × (∀ r : Fin N, B r) ↦
              (⟨homogTuplePullback (chartGL i₀ (toVec p.2))⁻¹.1 p.1.1,
                (hInv (chartGL i₀ (toVec p.2))⁻¹ p.1.1).mpr p.1.2⟩ : S)) :=
            (continuous_homogTuplePullback.comp (hMat.prodMk hF)).subtype_mk _
          have hPt : Continuous (fun p : S × (∀ r : Fin N, B r) ↦
              (ePatch.symm p.2).1) :=
            continuous_subtype_val.comp (ePatch.symm.continuous.comp continuous_snd)
          exact (hF'.prodMk hPt).subtype_mk _ }
    have hIsoSingle : pairOver (chartPatch N {i₀} G) ≅
        TopPair.ofSubset (X := TopCat.of (S × (∀ r : Fin N, B r)))
          (baseZeroSlice N d S ×ˢ Set.univ) := by
      refine (TopPair.ofSubsetPreimageValIso (X := Amb)
          (s := Y ∩ (Set.univ ×ˢ chartPatch N {i₀} G))
          (t := Set.univ ×ˢ chartPatch N {i₀} G) Set.inter_subset_right).symm ≪≫
        TopPair.ofSubsetIso eTriv fun q ↦ ?_
      have hpt : chart (toVec (ePatch ⟨q.1.2, q.2.2⟩)) = q.1.2 :=
        hChart_ePatch ⟨q.1.2, q.2.2⟩
      change q.1 ∈ Y ∩ (Set.univ ×ˢ chartPatch N {i₀} G) ↔
        (⟨homogTuplePullback (chartGL i₀ (toVec (ePatch ⟨q.1.2, q.2.2⟩))).1 q.1.1.1,
          (hInv (chartGL i₀ (toVec (ePatch ⟨q.1.2, q.2.2⟩))) q.1.1.1).mpr q.1.1.2⟩ : S) ∈
            baseZeroSlice N d S ∧
          ePatch ⟨q.1.2, q.2.2⟩ ∈ Set.univ
      simp only [Set.mem_inter_iff, q.2, and_true, Set.mem_univ, baseZeroSlice, Set.mem_preimage]
      rw [mem_baseZeroHyperplane_pullback_chartGL_iff]
      have hpt' : projectiveSpaceChartEmbedding ℂ N i₀ (toVec (ePatch ⟨q.1.2, q.2.2⟩)) = q.1.2 :=
        hpt
      exact (mem_universalCIIncidence_iff N d S q.1).trans (by rw [hpt'])
    have hSlice' : ∀ k ≤ K,
        IsZero ((TopPair.ofSubset (X := TopCat.of S) (baseZeroSlice N d S)).singularCohomology
          QMod ℚ QMod k) := hSlice
    intro k hk
    exact isZero_singularCohomology_of_iso hIsoSingle (isZero_prod_affineTorus hSlice' N B hB k hk)
  -- Main Finset induction on `F`, for all `G` simultaneously.
  have hMain : ∀ (F G : Finset (Fin (N + 1))),
      ∀ k ≤ K, IsZero ((pairOver (chartPatch N F G)).singularCohomology QMod ℚ QMod k) := by
    intro F
    refine Finset.induction_on F ?_ ?_
    · intro G k _
      have hEmpty : chartPatch N ∅ G = ∅ := by simp [chartPatch]
      have : IsEmpty (pairOver (chartPatch N ∅ G)).fst :=
        Set.isEmpty_coe_sort.mpr (by simp [hEmpty])
      exact isZero_singularCohomology_pair_of_isEmpty _ k
    · intro i₀ F' hi₀ ih G
      have hUnion : chartPatch N (insert i₀ F') G =
          chartPatch N {i₀} G ∪ chartPatch N F' G := by
        ext p
        simp [chartPatch, or_and_right]
      have hInter : chartPatch N {i₀} G ∩ chartPatch N F' G =
          chartPatch N F' (insert i₀ G) := by
        ext p
        simp only [chartPatch, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_inter_iff,
          Set.mem_iUnion, Set.mem_iInter, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hi, hG⟩, ⟨hF', _⟩⟩
          refine ⟨hF', fun j hj ↦ ?_⟩
          rcases hj with rfl | hjG
          · exact hi
          · exact hG j hjG
        · rintro ⟨hF', hIns⟩
          exact ⟨⟨hIns i₀ (Or.inl rfl), fun j hj ↦ hIns j (Or.inr hj)⟩,
            ⟨hF', fun j hj ↦ hIns j (Or.inr hj)⟩⟩
      let U₁ := chartPatch N {i₀} G
      let U₂ := chartPatch N F' G
      have hOpenIn (U V W : Set ((projectiveSpace ℂ N).Analytification ℂ)) (hW : IsOpen W) :
          IsOpen ((Subtype.val : ↥((Set.univ ×ˢ U) ∪ (Set.univ ×ˢ V) : Set Amb) → Amb) ⁻¹'
            (Set.univ ×ˢ W)) :=
        (isOpen_univ.prod hW).preimage continuous_subtype_val
      have hOpenInY (U V W : Set ((projectiveSpace ℂ N).Analytification ℂ)) (hW : IsOpen W) :
          IsOpen ((Subtype.val : ↥((Y ∩ (Set.univ ×ˢ U)) ∪ (Y ∩ (Set.univ ×ˢ V)) : Set Amb) →
            Amb) ⁻¹' (Y ∩ (Set.univ ×ˢ W))) := by
        have heq : (Subtype.val : ↥((Y ∩ (Set.univ ×ˢ U)) ∪ (Y ∩ (Set.univ ×ˢ V)) : Set Amb) →
            Amb) ⁻¹' (Y ∩ (Set.univ ×ˢ W)) =
            (Subtype.val : ↥((Y ∩ (Set.univ ×ˢ U)) ∪ (Y ∩ (Set.univ ×ˢ V)) : Set Amb) →
            Amb) ⁻¹' (Set.univ ×ˢ W) := by
          ext ⟨x, hx⟩
          rcases hx with ⟨hY, _⟩ | ⟨hY, _⟩ <;> simp [hY]
        rw [heq]
        exact (isOpen_univ.prod hW).preimage continuous_subtype_val
      have hMV := isZero_of_pairMayerVietoris (X := Amb)
        (A := Set.univ ×ˢ U₁) (B := Set.univ ×ˢ U₂)
        (C := Y ∩ (Set.univ ×ˢ U₁)) (D := Y ∩ (Set.univ ×ˢ U₂))
        Set.inter_subset_right Set.inter_subset_right
        (hOpenIn U₁ U₂ U₁ (isOpen_chartPatch N {i₀} G))
        (hOpenIn U₁ U₂ U₂ (isOpen_chartPatch N F' G))
        (hOpenInY U₁ U₂ U₁ (isOpen_chartPatch N {i₀} G))
        (hOpenInY U₁ U₂ U₂ (isOpen_chartPatch N F' G))
        (hSingle i₀ G) (ih G) (fun k hk ↦ ?_)
      · intro k hk
        have hsEq : (Y ∩ (Set.univ ×ˢ U₁)) ∪ (Y ∩ (Set.univ ×ˢ U₂)) =
            Y ∩ (Set.univ ×ˢ chartPatch N (insert i₀ F') G) := by
          rw [← Set.inter_union_distrib_left, ← Set.prod_union, hUnion]
        have htEq : ((Set.univ : Set S) ×ˢ U₁) ∪ ((Set.univ : Set S) ×ˢ U₂) =
            (Set.univ : Set S) ×ˢ chartPatch N (insert i₀ F') G := by
          rw [← Set.prod_union, hUnion]
        have hEqPair : pairOver (chartPatch N (insert i₀ F') G) =
            TopPair.ofInclusion (X := Amb)
              (Set.union_subset_union (Set.inter_subset_right (s := Y) (t := Set.univ ×ˢ U₁))
                (Set.inter_subset_right (s := Y) (t := Set.univ ×ˢ U₂))) :=
          ofInclusion_congr _ _ hsEq.symm htEq.symm
        exact isZero_singularCohomology_of_iso (eqToIso hEqPair) (hMV k hk)
      · have hsEq : (Y ∩ (Set.univ ×ˢ U₁)) ∩ (Y ∩ (Set.univ ×ˢ U₂)) =
            Y ∩ (Set.univ ×ˢ chartPatch N F' (insert i₀ G)) := by
          rw [Set.inter_inter_inter_comm, Set.inter_self, Set.prod_inter_prod, Set.inter_self,
            hInter]
        have htEq : ((Set.univ : Set S) ×ˢ U₁) ∩ ((Set.univ : Set S) ×ˢ U₂) =
            (Set.univ : Set S) ×ˢ chartPatch N F' (insert i₀ G) := by
          rw [Set.prod_inter_prod, Set.inter_self, hInter]
        have hEqPair : TopPair.ofInclusion (X := Amb)
              (Set.inter_subset_inter (Set.inter_subset_right (s := Y) (t := Set.univ ×ˢ U₁))
                (Set.inter_subset_right (s := Y) (t := Set.univ ×ˢ U₂))) =
            pairOver (chartPatch N F' (insert i₀ G)) :=
          ofInclusion_congr _ _ hsEq htEq
        exact isZero_singularCohomology_of_iso (eqToIso hEqPair)
          (ih (insert i₀ G) k (le_of_lt hk))
  -- Specialize to `F = Finset.univ, G = ∅`, where `chartPatch N Finset.univ ∅ = Set.univ`.
  have hUniv : chartPatch N Finset.univ ∅ = Set.univ := by
    ext p
    simp only [chartPatch, chartOpen, Finset.mem_univ, Set.iUnion_true, Finset.notMem_empty,
      Set.iInter_false, Set.iInter_univ, Set.inter_univ,
      iUnion_range_projectiveSpaceChartEmbedding ℂ N]
  let eUniv : ↥(Set.univ ×ˢ chartPatch N Finset.univ ∅ : Set Amb) ≃ₜ Amb :=
    (Homeomorph.setCongr (by rw [hUniv, Set.univ_prod_univ])).trans (Homeomorph.Set.univ Amb)
  have hIsoUniv : universalCIPair N d S ≅ pairOver (chartPatch N Finset.univ ∅) :=
    (TopPair.ofSubsetIso eUniv fun q ↦ by
      change q.1 ∈ Y ∩ (Set.univ ×ˢ chartPatch N Finset.univ ∅) ↔ q.1 ∈ Y
      simp [hUniv]).symm ≪≫
    TopPair.ofSubsetPreimageValIso (X := Amb)
      (s := Y ∩ (Set.univ ×ˢ chartPatch N Finset.univ ∅))
      (t := Set.univ ×ˢ chartPatch N Finset.univ ∅) Set.inter_subset_right
  intro k hk
  exact isZero_singularCohomology_of_iso hIsoUniv (hMain Finset.univ ∅ k hk)

end PatchInduction

/-! ### Homology criterion for the base-point slice -/

section HomologyCriterion

/-- **Homology reduction to the base-point slice**: if `S` is `GL_{N+1}(ℂ)`-invariant, `S` and
`S₀` are path-connected, `S₀` is nonempty, and the inclusion `i : S₀ ⟶ S` induces an epimorphism
on `H_q(-; ℚ)` for `1 ≤ q ≤ K` and a monomorphism for `1 ≤ q < K`, then
`universalCIRelCohomology N d S k` is `Subsingleton` for all `k ≤ K`. -/
theorem subsingleton_universalCIRelCohomology_of_homology {N h : ℕ} {d : Fin h → ℕ}
    {S : Set (HomogTupleSpace N d)}
    (hInv : ∀ (g : GL (Fin (N + 1)) ℂ) (F : HomogTupleSpace N d),
      homogTuplePullback g.1 F ∈ S ↔ F ∈ S)
    [PathConnectedSpace S] [PathConnectedSpace (baseZeroSlice N d S)]
    [Nonempty (baseZeroSlice N d S)]
    {K : ℕ}
    (hEpi : ∀ q : ℕ, 1 ≤ q → q ≤ K →
      Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj QMod).map
        (baseSlicePair N d S).map))
    (hMono : ∀ q : ℕ, 1 ≤ q → q < K →
      Mono (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj QMod).map
        (baseSlicePair N d S).map)) :
    ∀ k ≤ K, Subsingleton (universalCIRelCohomology N d S k) := by
  let P := baseSlicePair N d S
  have : PathConnectedSpace P.fst := ‹PathConnectedSpace S›
  have : PathConnectedSpace P.snd := ‹PathConnectedSpace (baseZeroSlice N d S)›
  have : Nonempty P.snd := ‹Nonempty (baseZeroSlice N d S)›
  have hHom : ∀ q ≤ K, IsZero (P.singularHomology QMod q) := by
    intro q hq
    cases q with
    | zero =>
      exact TopPair.isZero_singularHomology_zero P QMod
    | succ m =>
      have hExRel := P.singularHomology_exact_relative QMod (m + 1) m rfl
      have hExSpace := P.singularHomology_exact_space QMod (m + 1)
      have hExSub := P.singularHomology_exact_subspace QMod (m + 1) m rfl
      have hEpiSucc : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) QMod (m + 1)) :=
        hEpi (m + 1) (Nat.succ_pos m) hq
      have hπ0 : P.singularHomologyπ QMod (m + 1) = 0 :=
        hExSpace.epi_f_iff.mp hEpiSucc
      have hMonoPred : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) QMod m) := by
        cases m with
        | zero =>
          have hMonoEps : Mono (P.snd.singularHomology₀ε QMod) :=
            mono_of_mono_fac (TauCeti.singularHomology₀ε_singularHomology₀Section QMod
              (Classical.arbitrary P.snd))
          have hfac :
              ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj QMod).map
                P.map ≫ P.fst.singularHomology₀ε QMod = P.snd.singularHomology₀ε QMod :=
            TauCeti.singularHomologyMap_singularHomology₀ε QMod P.map
          exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hMonoEps hfac
        | succ m' =>
          exact hMono (m' + 1) (Nat.succ_pos m') (Nat.lt_of_succ_le hq)
      have hδ0 : P.singularHomologyδ QMod (m + 1) m rfl = 0 :=
        hExSub.mono_g_iff.mp hMonoPred
      exact hExRel.isZero_X₂ hπ0 hδ0
  have hCoh : ∀ k ≤ K, IsZero (P.singularCohomology QMod ℚ QMod k) := fun k hk ↦
    P.isZero_singularCohomology_of_isZero_singularHomology QMod QMod k fun j hj ↦
      hHom j (hj.trans hk)
  intro k hk
  exact ModuleCat.subsingleton_of_isZero
    (isZero_universalCIRelCohomology_of_baseSlice hInv hCoh k hk)

end HomologyCriterion

end AlgebraicGeometry

end
