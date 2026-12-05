module
public import PaperLib.RepresentationTheory.VirasoroModule.InducedModule
public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic

/-!
# Positive-Part Induction, PBW Straightening, and Induced Module Irreducibility

For a module `N` over `VirasoroAlgebra.nonnegSubalgebra K` annihilated by all modes `l_i` (`i > k`,
`k ≥ 1`) on which `l_k` acts injectively, this module develops the negative-mode word calculus and
PBW straightening formula on `InducedCentral K θ N`, establishing:

1. **Injectivity of canonical lifts (`inducedCentralLift_injective`)**: for any
   `VirasoroAlgebra K`-module `M` of central charge `θ` and injective `nonnegSubalgebra K`-map
   `f : N →ₗ[K] M`, `inducedCentralLift K hθ f hf` is injective.
2. **Simplicity transfer (`isIrreducible_of_isIrreducible_inducedCentral`)**: if
   `InducedCentral K θ N` is irreducible over `VirasoroAlgebra K`, then `N` is irreducible over
   `nonnegSubalgebra K`.
3. **Positive-Part Induction Simplicity (`isIrreducible_inducedCentral`)**: when `N` is an
   irreducible `nonnegSubalgebra K`-module satisfying `(a)` injectivity of `l_k` (`k ≥ 1`) and
   `(b)` `l_i N = 0` for all `i > k`, `InducedCentral K θ N` is an irreducible
   `VirasoroAlgebra K`-module for every central charge `θ : K`.

## Main declarations

* `VirasoroAlgebra.NegIdx`, `VirasoroAlgebra.wordWt`, `VirasoroAlgebra.negWord`,
  `VirasoroAlgebra.sortedWord`, `VirasoroAlgebra.actNegWord`, `VirasoroAlgebra.lie_zero_actNegWord`.
* `VirasoroAlgebra.includeInducedCentral_injective`.
* `VirasoroAlgebra.inducedCentralLift_injective`, `VirasoroAlgebra.inducedCentralLift_bijective`.
* `VirasoroAlgebra.isIrreducible_of_isIrreducible_inducedCentral`.
* `VirasoroAlgebra.isIrreducible_inducedCentral`.
-/

public section
open TauCeti.UniversalEnvelopingAlgebra (pbwMonomial pbwMonomial_nil pbwMonomial_cons
  pbwMonomial_mem_pbwFiltration pbwFiltration envelopingDerivation envelopingDerivation_mul
  envelopingDerivation_ι map map_ι representation representation_ι_apply map_representation
  asModule isScalarTower_asModule asModule_smul_def asModule_ι_smul
  smul_mem_of_forall_ι_smul_mem)
namespace VirasoroAlgebra
section Straightening

/-- Negative Virasoro mode index subtype `{z : ℤ // z < 0}`. -/
abbrev NegIdx : Type := {z : ℤ // z < 0}

/-- Total positive Virasoro weight of a negative-mode word `w : List NegIdx`. -/
def wordWt (w : List NegIdx) : ℕ := (w.map fun z ↦ (-z.1).toNat).sum

/-- Definitional expansion of `wordWt`. -/
theorem wordWt_def (w : List NegIdx) : wordWt w = (w.map fun z ↦ (-z.1).toNat).sum := by rfl

@[simp] theorem wordWt_nil : wordWt [] = 0 := by rfl

@[simp] theorem wordWt_cons (z : NegIdx) (w : List NegIdx) :
    wordWt (z :: w) = (-z.1).toNat + wordWt w := by simp [wordWt]

/-- Enveloping-algebra product of negative-mode generators along `w : List NegIdx`. -/
noncomputable def negWord (K : Type*) [Field K] [CharZero K] (w : List NegIdx) :
    UniversalEnvelopingAlgebra K (negSubalgebra K) :=
  pbwMonomial K (negSubalgebra K) (negBasis K) w

/-- Definitional expansion of `negWord`. -/
theorem negWord_def (K : Type*) [Field K] [CharZero K] (w : List NegIdx) :
    negWord K w = pbwMonomial K (negSubalgebra K) (negBasis K) w := by rfl

@[simp] theorem negWord_nil (K : Type*) [Field K] [CharZero K] :
    negWord K [] = 1 := pbwMonomial_nil K (negSubalgebra K) (negBasis K)

theorem negWord_cons (K : Type*) [Field K] [CharZero K] (z : NegIdx) (w : List NegIdx) :
    negWord K (z :: w) = UniversalEnvelopingAlgebra.ι K (negBasis K z) * negWord K w :=
  pbwMonomial_cons K (negSubalgebra K) (negBasis K) z w

/-- Nondecreasing negative-mode word associated to an exponent vector `i : NegModeExp`. -/
noncomputable def sortedWord (i : NegModeExp) : List NegIdx :=
  i.toMultiset.sort (· ≤ ·)

/-- Definitional expansion of `sortedWord`. -/
theorem sortedWord_def (i : NegModeExp) : sortedWord i = i.toMultiset.sort (· ≤ ·) := by rfl

theorem pairwise_sortedWord (i : NegModeExp) : (sortedWord i).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem negWord_sortedWord (K : Type*) [Field K] [CharZero K] (i : NegModeExp) :
    negWord K (sortedWord i) = (negBasis K).pbwBasis i :=
  ((negBasis K).pbwBasis_apply i).symm

theorem length_sortedWord (i : NegModeExp) : (sortedWord i).length = NegModeExp.deg i := by
  rw [sortedWord, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, NegModeExp.deg_def]; rfl

private lemma list_count_eq_multiset_count (l : List NegIdx) (z : NegIdx) :
    l.count z = Multiset.count z (l : Multiset NegIdx) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = z
    · subst h; simp [ih]
    · simp [h, ih]

theorem count_sortedWord (i : NegModeExp) (z : NegIdx) :
    (sortedWord i).count z = i z := by
  rw [list_count_eq_multiset_count, sortedWord, Multiset.sort_eq, Finsupp.count_toMultiset]

theorem wordWt_sortedWord (i : NegModeExp) : wordWt (sortedWord i) = NegModeExp.wt i := by
  rw [wordWt, sortedWord, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq,
    NegModeExp.wt_def]
  induction i using Finsupp.induction with
  | zero => simp
  | single_add a b f haf hb ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.toMultiset_single, Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton, smul_eq_mul]

private lemma pbwMonomial_eq_pbwBasis_of_pairwise (K : Type*) [Field K] [CharZero K]
    {w : List NegIdx} (hw : w.Pairwise (· ≤ ·)) :
    negWord K w = (negBasis K).pbwBasis (Multiset.toFinsupp (w : Multiset NegIdx)) := by
  rw [(negBasis K).pbwBasis_apply, Multiset.toFinsupp_toMultiset, Multiset.coe_sort,
    List.mergeSort_eq_self (· ≤ ·) hw]; rfl

private lemma list_count_erase (l : List NegIdx) (y z : NegIdx) :
    (l.erase z).count y = l.count y - if y = z then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases haz : a = z
    · subst haz
      by_cases hy : y = a
      · subst hy; simp
      · have hay : (a == y) = false := by simp [mt Subtype.ext (Ne.symm hy)]
        rw [List.erase_cons_head, List.count_cons, hay]; simp [hy]
    · have hval : (a == z) = false := by simp [mt Subtype.ext haz]
      rw [List.erase_cons, hval]; dsimp
      by_cases hy : y = a
      · subst hy; simp [show y ≠ z from haz, ih]
      · have hya : (a == y) = false := by simp [mt Subtype.ext (Ne.symm hy)]
        rw [List.count_cons, List.count_cons, hya, ih]
        by_cases hyz : y = z
        · subst hyz; simp
        · simp [hyz]

theorem negWord_erase_sortedWord (K : Type*) [Field K] [CharZero K]
    (i : NegModeExp) (z : NegIdx) :
    negWord K ((sortedWord i).erase z) = (negBasis K).pbwBasis (i - Finsupp.single z 1) := by
  have hw : ((sortedWord i).erase z).Pairwise (· ≤ ·) :=
    (pairwise_sortedWord i).sublist List.erase_sublist
  rw [pbwMonomial_eq_pbwBasis_of_pairwise K hw]; congr 1; ext y
  rw [Multiset.toFinsupp_apply, ← list_count_eq_multiset_count, list_count_erase, count_sortedWord,
    Finsupp.tsub_apply]
  by_cases hy : y = z <;> [ (subst hy; simp); simp [hy, Finsupp.single_eq_of_ne hy] ]

theorem deg_le_length_of_mem_repr_negWord {K : Type*} [Field K] [CharZero K]
    {w : List NegIdx} {m : NegModeExp}
    (hm : m ∈ ((negBasis K).pbwBasis.repr (negWord K w)).support) :
    NegModeExp.deg m ≤ w.length := by
  have hfilt : negWord K w ∈ pbwFiltration K (negSubalgebra K) w.length :=
    pbwMonomial_mem_pbwFiltration K (negSubalgebra K) (negBasis K) w
  have hdeg := ((negBasis K).mem_pbwFiltration_iff_pbwBasis_repr.mp hfilt) m hm
  rw [NegModeExp.deg_def]; exact hdeg

private lemma neg_gen_zero_lie_mem_neg (K : Type*) [Field K] [CharZero K]
    (x : negSubalgebra K) : ⁅-gen K 0, (x : VirasoroAlgebra K)⁆ ∈ negSubalgebra K := by
  have hexp : x.1 ∈ Submodule.span K (basis K '' {idx | ∃ i < 0, idx = some i}) := by
    rw [← negSubalgebra_def]; exact x.2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hexp
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rw [basis_some, neg_lie, lie_gen_gen_of_add_ne_zero (by omega), zero_add]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (gen_mem_negSubalgebra K hi))
  · rw [lie_zero]; exact (negSubalgebra K).zero_mem
  · intro u v _ _ hu hv; rw [lie_add]; exact (negSubalgebra K).add_mem hu hv
  · intro c u _ hu; rw [lie_smul]; exact (negSubalgebra K).smul_mem c hu

private noncomputable def negEulerDeriv (K : Type*) [Field K] [CharZero K] :
    LieDerivation K (negSubalgebra K) (negSubalgebra K) where
  toFun x := ⟨⁅-gen K 0, x.1⁆, neg_gen_zero_lie_mem_neg K x⟩
  map_add' x y := Subtype.ext (lie_add (-gen K 0) x.1 y.1)
  map_smul' c x := Subtype.ext (lie_smul c (-gen K 0) x.1)
  leibniz' x y := Subtype.ext <| by
    change ⁅-gen K 0, ⁅x.1, y.1⁆⁆ = ⁅x.1, ⁅-gen K 0, y.1⁆⁆ - ⁅y.1, ⁅-gen K 0, x.1⁆⁆
    rw [leibniz_lie, ← lie_skew y.1]; abel

private lemma negEulerDeriv_negBasis (K : Type*) [Field K] [CharZero K] (z : NegIdx) :
    negEulerDeriv K (negBasis K z) = ((-z.1).toNat : K) • negBasis K z := by
  apply Subtype.ext
  change ⁅-gen K 0, (negBasis K z : VirasoroAlgebra K)⁆ =
    ((-z.1).toNat : K) • (negBasis K z : VirasoroAlgebra K)
  have hz : z.1 < 0 := z.2
  rw [coe_negBasis, neg_lie, lie_gen_gen_of_add_ne_zero (by omega), zero_add, sub_zero, ← neg_smul]
  congr 1
  have hnat : ((-z.1).toNat : ℤ) = -z.1 := by omega
  have hcast : ((-z.1).toNat : K) = -(z.1 : K) := by exact_mod_cast hnat
  exact hcast.symm

private lemma envelopingEuler_negWord (K : Type*) [Field K] [CharZero K] (w : List NegIdx) :
    (envelopingDerivation K (negSubalgebra K) (negEulerDeriv K) :
      Module.End K (UniversalEnvelopingAlgebra K (negSubalgebra K))) (negWord K w) =
      (wordWt w : K) • negWord K w := by
  let E : Module.End K (UniversalEnvelopingAlgebra K (negSubalgebra K)) :=
    envelopingDerivation K (negSubalgebra K) (negEulerDeriv K)
  change E (negWord K w) = (wordWt w : K) • negWord K w
  induction w with
  | nil =>
    rw [negWord_nil, wordWt_nil, Nat.cast_zero, zero_smul]
    exact TauCeti.derivationLieAlgebra.apply_one_eq_zero _
  | cons z w ih =>
    rw [negWord_cons, wordWt_cons]
    have hmul := envelopingDerivation_mul K (negSubalgebra K) (negEulerDeriv K)
      (UniversalEnvelopingAlgebra.ι K (negBasis K z)) (negWord K w)
    change E (UniversalEnvelopingAlgebra.ι K (negBasis K z) * negWord K w) = _ at hmul
    rw [hmul, envelopingDerivation_ι, negEulerDeriv_negBasis, map_smul, ih, smul_mul_assoc,
      mul_smul_comm, ← add_smul, Nat.cast_add]

private lemma envelopingEuler_pbwBasis (K : Type*) [Field K] [CharZero K] (m : NegModeExp) :
    (envelopingDerivation K (negSubalgebra K) (negEulerDeriv K) :
      Module.End K (UniversalEnvelopingAlgebra K (negSubalgebra K))) ((negBasis K).pbwBasis m) =
      (NegModeExp.wt m : K) • (negBasis K).pbwBasis m := by
  rw [← negWord_sortedWord K m, envelopingEuler_negWord, wordWt_sortedWord]

private lemma repr_envelopingEuler {K : Type*} [Field K] [CharZero K]
    (u : UniversalEnvelopingAlgebra K (negSubalgebra K)) (m : NegModeExp) :
    (negBasis K).pbwBasis.repr
      ((envelopingDerivation K (negSubalgebra K) (negEulerDeriv K) :
        Module.End K (UniversalEnvelopingAlgebra K (negSubalgebra K))) u) m =
      (NegModeExp.wt m : K) * (negBasis K).pbwBasis.repr u m := by
  let E : Module.End K (UniversalEnvelopingAlgebra K (negSubalgebra K)) :=
    envelopingDerivation K (negSubalgebra K) (negEulerDeriv K)
  let Φ : UniversalEnvelopingAlgebra K (negSubalgebra K) →ₗ[K] K :=
    ((Finsupp.lapply m).comp (negBasis K).pbwBasis.repr.toLinearMap).comp E
  let Ψ : UniversalEnvelopingAlgebra K (negSubalgebra K) →ₗ[K] K :=
    (LinearMap.mulLeft K (NegModeExp.wt m : K)).comp
      ((Finsupp.lapply m).comp (negBasis K).pbwBasis.repr.toLinearMap)
  suffices Φ = Ψ from LinearMap.congr_fun this u
  refine (negBasis K).pbwBasis.ext fun n ↦ ?_
  dsimp [Φ, Ψ]
  rw [envelopingEuler_pbwBasis, map_smul, Finsupp.smul_apply, (negBasis K).pbwBasis.repr_self,
    smul_eq_mul]
  by_cases hnm : n = m
  · subst hnm; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm hnm), mul_zero, mul_zero]

theorem wt_eq_wordWt_of_mem_repr_negWord {K : Type*} [Field K] [CharZero K]
    {w : List NegIdx} {m : NegModeExp}
    (hm : m ∈ ((negBasis K).pbwBasis.repr (negWord K w)).support) :
    NegModeExp.wt m = wordWt w := by
  have heq := repr_envelopingEuler (negWord K w) m
  rw [envelopingEuler_negWord, map_smul, Finsupp.smul_apply, smul_eq_mul] at heq
  rw [Finsupp.mem_support_iff] at hm
  have hcast : ((NegModeExp.wt m : K) - (wordWt w : K)) *
      ((negBasis K).pbwBasis.repr (negWord K w) m) = 0 := by
    rw [sub_mul]; exact sub_eq_zero.mpr heq.symm
  exact Nat.cast_injective (R := K) (sub_eq_zero.mp ((mul_eq_zero.mp hcast).resolve_right hm))

section ActNegWord
variable {K : Type*} [Field K] [CharZero K] (θ : K)
  {N : Type*} [AddCommGroup N] [Module K N]
  [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]

private lemma lie_list_sum {M : Type*} [AddCommGroup M]
    [LieRingModule (VirasoroAlgebra K) M] (x : VirasoroAlgebra K) (l : List M) :
    ⁅x, l.sum⁆ = (l.map (⁅x, ·⁆)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.sum_cons, lie_add, ih, List.map_cons, List.sum_cons]

/-- Action of a negative-mode word `w : List NegIdx` on an embedded vector `v : N` inside
`InducedCentral K θ N`. -/
noncomputable def actNegWord (w : List NegIdx) (v : N) : InducedCentral K θ N :=
  representation K (VirasoroAlgebra K) (InducedCentral K θ N)
    (map K (negSubalgebra K).incl (negWord K w)) (includeInducedCentral K θ N v)

/-- Definitional expansion of `actNegWord`. -/
theorem actNegWord_def (w : List NegIdx) (v : N) :
    actNegWord θ w v =
      representation K (VirasoroAlgebra K) (InducedCentral K θ N)
        (map K (negSubalgebra K).incl (negWord K w)) (includeInducedCentral K θ N v) := by rfl

@[simp] theorem actNegWord_nil (v : N) :
    actNegWord θ [] v = includeInducedCentral K θ N v := by
  simp [actNegWord, one_apply_eq_self]

theorem actNegWord_cons (z : NegIdx) (w : List NegIdx) (v : N) :
    actNegWord θ (z :: w) v = ⁅gen K z.1, actNegWord θ w v⁆ := by
  rw [actNegWord, negWord_cons, map_mul, map_mul, mul_apply_eq_comp, map_ι,
    LieSubalgebra.coe_incl, coe_negBasis, representation_ι_apply]; rfl

theorem actNegWord_sortedWord (i : NegModeExp) (v : N) :
    actNegWord θ (sortedWord i) v = (inducedCentralPBWEquiv K θ N).symm (Finsupp.single i v) := by
  rw [actNegWord, negWord_sortedWord, inducedCentralPBWEquiv_symm_single]

theorem actNegWord_erase_sortedWord (i : NegModeExp) (z : NegIdx) (v : N) :
    actNegWord θ ((sortedWord i).erase z) v =
      (inducedCentralPBWEquiv K θ N).symm (Finsupp.single (i - Finsupp.single z 1) v) := by
  rw [actNegWord, negWord_erase_sortedWord, inducedCentralPBWEquiv_symm_single]

theorem pbwEquiv_actNegWord_apply (w : List NegIdx) (v : N) (m : NegModeExp) :
    inducedCentralPBWEquiv K θ N (actNegWord θ w v) m =
      ((negBasis K).pbwBasis.repr (negWord K w) m) • v := by
  let c := (negBasis K).pbwBasis.repr (negWord K w)
  have hexp : ∑ i ∈ c.support, c i • (negBasis K).pbwBasis i = negWord K w := by
    have h := (negBasis K).pbwBasis.linearCombination_repr (negWord K w)
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
  conv_lhs =>
    rw [actNegWord, ← hexp, map_sum, map_sum, LinearMap.sum_apply, map_sum,
      ← Finsupp.lapply_apply (R := K) m, map_sum]
  simp only [Finsupp.lapply_apply, map_smul, LinearMap.smul_apply,
    ← inducedCentralPBWEquiv_symm_single, LinearEquiv.apply_symm_apply]
  by_cases hm : m ∈ c.support
  · rw [Finset.sum_eq_single m]
    · simp [c]
    · intro b _ hbm; simp [Finsupp.single_eq_of_ne (Ne.symm hbm)]
    · intro hnot; exact absurd hm hnot
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hm, zero_smul]
    intro b hb
    have hbm : m ≠ b := fun h ↦ hm (h ▸ hb)
    simp [Finsupp.single_eq_of_ne hbm]

private lemma wt_eq_and_deg_le_of_mem_support_actNegWord {w : List NegIdx} {v : N} {m : NegModeExp}
    (hm : m ∈ (inducedCentralPBWEquiv K θ N (actNegWord θ w v)).support) :
    NegModeExp.wt m = wordWt w ∧ NegModeExp.deg m ≤ w.length := by
  rw [Finsupp.mem_support_iff, pbwEquiv_actNegWord_apply] at hm
  have hrepr : m ∈ ((negBasis K).pbwBasis.repr (negWord K w)).support :=
    Finsupp.mem_support_iff.mpr fun h0 ↦ hm (by rw [h0, zero_smul])
  exact ⟨wt_eq_wordWt_of_mem_repr_negWord hrepr, deg_le_length_of_mem_repr_negWord hrepr⟩

private lemma wt_deg_of_lie_neg_pbw {z : NegIdx} {y : InducedCentral K θ N} {m : NegModeExp}
    (hm : m ∈ (inducedCentralPBWEquiv K θ N ⁅gen K z.1, y⁆).support) :
    ∃ m' ∈ (inducedCentralPBWEquiv K θ N y).support,
      NegModeExp.wt m = (-z.1).toNat + NegModeExp.wt m' ∧
      NegModeExp.deg m ≤ 1 + NegModeExp.deg m' := by
  let fy := inducedCentralPBWEquiv K θ N y
  have hy : y =
      ∑ m' ∈ fy.support, (inducedCentralPBWEquiv K θ N).symm (Finsupp.single m' (fy m')) := by
    apply (inducedCentralPBWEquiv K θ N).injective
    rw [map_sum]; simp only [LinearEquiv.apply_symm_apply]
    exact (Finsupp.sum_single fy).symm
  rw [hy, lie_sum, map_sum, Finsupp.mem_support_iff, ← Finsupp.lapply_apply (R := K) m,
    map_sum] at hm
  obtain ⟨m', hm'_mem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finsupp.lapply_apply, ← actNegWord_sortedWord, ← actNegWord_cons] at hne
  obtain ⟨hwt, hdeg⟩ := wt_eq_and_deg_le_of_mem_support_actNegWord θ
    (Finsupp.mem_support_iff.mpr hne)
  rw [wordWt_cons, wordWt_sortedWord] at hwt
  rw [List.length_cons, length_sortedWord, Nat.add_comm] at hdeg
  exact ⟨m', hm'_mem, hwt, hdeg⟩

/-- Commutation of `l_0` with `actNegWord θ w v` on `InducedCentral K θ N`. -/
theorem lie_zero_actNegWord (w : List NegIdx) (v : N) :
    ⁅gen K 0, actNegWord θ w v⁆ =
      -((wordWt w : K) • actNegWord θ w v) + actNegWord θ w ⁅nonnegGen K 0, v⁆ := by
  induction w with
  | nil =>
    rw [actNegWord_nil, actNegWord_nil, wordWt_nil, Nat.cast_zero, zero_smul, neg_zero, zero_add]
    rw [← Nat.cast_zero, ← coe_nonnegGen K 0]
    exact lie_nonneg_includeInducedCentral (K := K) (θ := θ) (nonnegGen K 0) v
  | cons z w ih =>
    have hz : z.1 < 0 := z.2
    rw [actNegWord_cons, leibniz_lie, ih, lie_add, lie_neg, lie_smul, ← actNegWord_cons,
      ← actNegWord_cons, lie_gen_gen_of_add_ne_zero (by omega), zero_add, sub_zero, smul_lie,
      ← actNegWord_cons, wordWt_cons, Nat.cast_add, add_smul, neg_add, ← add_assoc]
    congr 2
    have hcast : (z.1 : K) = -((-z.1).toNat : K) := by
      have h2 : z.1 = -((-z.1).toNat : ℤ) := by omega
      exact_mod_cast h2
    rw [hcast, neg_smul]

private lemma wt_deg_lie_same_neg_gen (s : ℕ) (w : List NegIdx) (v : N) {m : NegModeExp}
    (hm : m ∈ (inducedCentralPBWEquiv K θ N ⁅⁅gen K (s : ℤ), gen K (-(s : ℤ))⁆,
      actNegWord θ w v⁆).support) :
    NegModeExp.wt m = wordWt w ∧ NegModeExp.deg m ≤ w.length := by
  rw [lie_gen_neg_gen, add_lie, smul_lie, smul_lie, lie_central_inducedCentral, smul_smul,
    lie_zero_actNegWord, map_add, map_smul, map_smul, map_add, map_neg, map_smul] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h0 | hc
  · rcases Finset.mem_union.mp (Finsupp.support_add (Finsupp.support_smul h0)) with ha | hb
    · rw [Finsupp.support_neg] at ha
      exact wt_eq_and_deg_le_of_mem_support_actNegWord θ (Finsupp.support_smul ha)
    · exact wt_eq_and_deg_le_of_mem_support_actNegWord θ hb
  · exact wt_eq_and_deg_le_of_mem_support_actNegWord θ (Finsupp.support_smul hc)

private lemma wt_le_of_mem_support_lie_nonneg_actNegWord :
    ∀ (L : ℕ) (w : List NegIdx), w.length ≤ L → ∀ (r : ℕ) (v : N) (m : NegModeExp),
      m ∈ (inducedCentralPBWEquiv K θ N ⁅gen K (r : ℤ), actNegWord θ w v⁆).support →
      NegModeExp.wt m ≤ wordWt w ∧ NegModeExp.deg m ≤ w.length
  | _, [], _, r, v, m, hm => by
    rw [actNegWord_nil, ← coe_nonnegGen K r, lie_nonneg_includeInducedCentral,
      inducedCentralPBWEquiv_include] at hm
    have hm0 : m = 0 := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hm (Finsupp.single_eq_of_ne hne)
    subst hm0; exact ⟨by simp, by simp⟩
  | L + 1, z :: w, hlen, r, v, m, hm => by
    have hw_len : w.length ≤ L := Nat.le_of_succ_le_succ hlen
    by_cases hr0 : r = 0
    · subst hr0
      rw [Nat.cast_zero, lie_zero_actNegWord, map_add, map_neg, map_smul] at hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm1 | hm2
      · rw [Finsupp.support_neg] at hm1
        exact (wt_eq_and_deg_le_of_mem_support_actNegWord θ (Finsupp.support_smul hm1)).imp_left
          le_of_eq
      · exact (wt_eq_and_deg_le_of_mem_support_actNegWord θ hm2).imp_left le_of_eq
    · let s := (-z.1).toNat
      have hs : 1 ≤ s := by dsimp [s]; have := z.2; omega
      have hzs : z.1 = -(s : ℤ) := by dsimp [s]; have := z.2; omega
      rw [actNegWord_cons, leibniz_lie, map_add] at hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm1 | hm2
      · rcases lt_trichotomy r s with hrs | hrs_eq | hrs
        · let z' : NegIdx := ⟨(r : ℤ) - s, by omega⟩
          rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie, map_smul] at hm1
          have hmem := Finsupp.support_smul hm1
          have heq_z : (r : ℤ) + -(s : ℤ) = z'.1 := by dsimp [z']; omega
          rw [heq_z, ← actNegWord_cons] at hmem
          obtain ⟨hwt, hdeg⟩ := wt_eq_and_deg_le_of_mem_support_actNegWord θ hmem
          have hz' : (-z'.1).toNat = s - r := by dsimp [z']; omega
          exact ⟨by rw [wordWt_cons] at hwt ⊢; omega, hdeg⟩
        · rw [hzs, ← hrs_eq] at hm1
          obtain ⟨hwt, hdeg⟩ := wt_deg_lie_same_neg_gen θ r w v hm1
          exact ⟨by rw [wordWt_cons]; omega, hdeg.trans (Nat.le_succ _)⟩
        · rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie, map_smul] at hm1
          have hmem := Finsupp.support_smul hm1
          have hsub : (r : ℤ) + -(s : ℤ) = ((r - s : ℕ) : ℤ) := by omega
          rw [hsub] at hmem
          obtain ⟨hwt, hdeg⟩ := wt_le_of_mem_support_lie_nonneg_actNegWord L w hw_len (r - s) v m
            hmem
          exact ⟨by rw [wordWt_cons]; omega, hdeg.trans (Nat.le_succ _)⟩
      · obtain ⟨m', hm', hwt', hdeg'⟩ := wt_deg_of_lie_neg_pbw θ hm2
        obtain ⟨hwt0, hdeg0⟩ := wt_le_of_mem_support_lie_nonneg_actNegWord L w hw_len r v m' hm'
        exact ⟨by rw [wordWt_cons]; omega, by simp only [List.length_cons]; omega⟩

private lemma wt_lt_of_mem_support_comm_pos_actNegWord :
    ∀ (w : List NegIdx) {r : ℕ} (_ : 1 ≤ r) (v : N) {m : NegModeExp},
      m ∈ (inducedCentralPBWEquiv K θ N
        (⁅gen K (r : ℤ), actNegWord θ w v⁆ - actNegWord θ w ⁅nonnegGen K r, v⁆)).support →
      NegModeExp.wt m < wordWt w
  | [], r, _, v, m, hm => by
    rw [actNegWord_nil, actNegWord_nil, ← coe_nonnegGen K r, lie_nonneg_includeInducedCentral,
      sub_self, map_zero] at hm
    exact absurd hm (Finset.notMem_empty m)
  | z :: w, r, hr, v, m, hm => by
    let s := (-z.1).toNat
    have hs : 1 ≤ s := by dsimp [s]; have := z.2; omega
    have hzs : z.1 = -(s : ℤ) := by dsimp [s]; have := z.2; omega
    have hsplit : ⁅gen K (r : ℤ), actNegWord θ (z :: w) v⁆ -
        actNegWord θ (z :: w) ⁅nonnegGen K r, v⁆ =
        ⁅⁅gen K (r : ℤ), gen K z.1⁆, actNegWord θ w v⁆ +
          ⁅gen K z.1, ⁅gen K (r : ℤ), actNegWord θ w v⁆ - actNegWord θ w ⁅nonnegGen K r, v⁆⁆ := by
      rw [actNegWord_cons, actNegWord_cons, leibniz_lie, lie_sub, add_sub_assoc]
    rw [hsplit, map_add] at hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm1 | hm2
    · rcases lt_trichotomy r s with hrs | hrs_eq | hrs
      · let z' : NegIdx := ⟨(r : ℤ) - s, by omega⟩
        rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie, map_smul] at hm1
        have hmem := Finsupp.support_smul hm1
        have heq_z : (r : ℤ) + -(s : ℤ) = z'.1 := by dsimp [z']; omega
        rw [heq_z, ← actNegWord_cons] at hmem
        obtain ⟨hwt, -⟩ := wt_eq_and_deg_le_of_mem_support_actNegWord θ hmem
        have hz' : (-z'.1).toNat = s - r := by dsimp [z']; omega
        rw [wordWt_cons] at hwt ⊢; omega
      · rw [hzs, ← hrs_eq] at hm1
        obtain ⟨hwt, -⟩ := wt_deg_lie_same_neg_gen θ r w v hm1
        rw [wordWt_cons]; omega
      · rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie, map_smul] at hm1
        have hmem := Finsupp.support_smul hm1
        have hsub : (r : ℤ) + -(s : ℤ) = ((r - s : ℕ) : ℤ) := by omega
        rw [hsub] at hmem
        obtain ⟨hwt, -⟩ := wt_le_of_mem_support_lie_nonneg_actNegWord θ w.length w le_rfl
          (r - s) v m hmem
        rw [wordWt_cons]; omega
    · obtain ⟨m', hm', hwt', -⟩ := wt_deg_of_lie_neg_pbw θ hm2
      have hlt := wt_lt_of_mem_support_comm_pos_actNegWord w hr v hm'
      rw [wordWt_cons]; omega

private def eraseSplits (z₀ : NegIdx) : List NegIdx → List (List NegIdx)
  | [] => []
  | z :: w => (if z = z₀ then [w] else []) ++ (eraseSplits z₀ w).map (z :: ·)

private lemma mem_eraseSplits_length_wt {z₀ : NegIdx} {w u : List NegIdx}
    (hu : u ∈ eraseSplits z₀ w) :
    u.length + 1 = w.length ∧ wordWt u + (-z₀.1).toNat = wordWt w := by
  induction w generalizing u with
  | nil => simp [eraseSplits] at hu
  | cons z w ih =>
    simp only [eraseSplits, List.mem_append, List.mem_map] at hu
    rcases hu with hhead | ⟨u', hu', rfl⟩
    · split_ifs at hhead with hz
      · subst hz; simp only [List.mem_singleton] at hhead; subst hhead
        exact ⟨rfl, by rw [wordWt_cons, add_comm]⟩
      · simp at hhead
    · obtain ⟨hl, hw⟩ := ih hu'
      exact ⟨by simp [hl], by rw [wordWt_cons, wordWt_cons]; omega⟩

private lemma eraseSplits_of_pairwise {z₀ : NegIdx} {w : List NegIdx} (hw : w.Pairwise (· ≤ ·)) :
    (eraseSplits z₀ w).length = w.count z₀ ∧ ∀ u ∈ eraseSplits z₀ w, u = w.erase z₀ := by
  induction w with
  | nil => simp [eraseSplits]
  | cons z w ih =>
    obtain ⟨hzw, hw'⟩ := List.pairwise_cons.mp hw
    obtain ⟨hlen, hall⟩ := ih hw'
    dsimp only [eraseSplits]
    by_cases hz : z = z₀
    · subst hz
      simp only [↓reduceIte, List.length_append, List.length_singleton, List.length_map,
        List.count_cons_self, List.erase_cons_head]
      refine ⟨by omega, fun u hu ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hu
      rcases hu with rfl | ⟨u', hu', rfl⟩
      · rfl
      · have hu'eq := hall u' hu'
        have hlen_u' := (mem_eraseSplits_length_wt hu').1
        cases w with
        | nil => simp at hlen_u'
        | cons y w₂ =>
          have hyz : y = z := by
            have hle1 : z ≤ y := hzw y List.mem_cons_self
            have hmem_z : z ∈ y :: w₂ := by
              by_contra hnot
              rw [List.count_eq_zero.mpr hnot] at hlen
              rw [List.eq_nil_of_length_eq_zero hlen] at hu'; simp at hu'
            rcases List.mem_cons.mp hmem_z with rfl | hmem2
            · rfl
            · exact le_antisymm ((List.pairwise_cons.mp hw').1 z hmem2) hle1
          subst hyz; rw [hu'eq, List.erase_cons_head]
    · simp only [hz, ↓reduceIte, List.nil_append]
      have hbeq_ne : (z == z₀) = false := by simp [mt Subtype.ext hz]
      refine ⟨by rw [List.length_map, hlen, List.count_cons, hbeq_ne]; simp, fun u hu ↦ ?_⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      rw [hall u' hu', List.erase_cons_tail (by rw [hbeq_ne]; decide)]

private noncomputable def mainStraightenTerm (k p : ℕ) (hp : 1 ≤ p) (w : List NegIdx)
    (v : N) : InducedCentral K θ N :=
  (-((k + 2 * p : ℕ) : K)) •
    ((eraseSplits (NegModeExp.ofPosNat p hp) w).map
      fun u ↦ actNegWord θ u ⁅nonnegGen K k, v⁆).sum

private lemma wt_lt_of_gt_p_comm {k p : ℕ} (hk : 1 ≤ k) (_ : 1 ≤ p) {z : NegIdx}
    (hgt : p < (-z.1).toNat) (w : List NegIdx) (v : N) {m : NegModeExp}
    (hm : m ∈ (inducedCentralPBWEquiv K θ N
      ⁅⁅gen K ((k + p : ℕ) : ℤ), gen K z.1⁆, actNegWord θ w v⁆).support) :
    NegModeExp.wt m + p < wordWt (z :: w) := by
  let s := (-z.1).toNat
  have hzs : z.1 = -(s : ℤ) := by dsimp [s]; have := z.2; omega
  rcases lt_trichotomy (k + p) s with hkps | hkps | hkps
  · let z' : NegIdx := ⟨((k + p : ℕ) : ℤ) - s, by omega⟩
    rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie, map_smul] at hm
    have hmem := Finsupp.support_smul hm
    have heq_z : ((k + p : ℕ) : ℤ) + -(s : ℤ) = z'.1 := by dsimp [z']; omega
    rw [heq_z, ← actNegWord_cons] at hmem
    obtain ⟨hwt, -⟩ := wt_eq_and_deg_le_of_mem_support_actNegWord θ hmem
    have hz' : (-z'.1).toNat = s - (k + p) := by dsimp [z']; omega
    rw [wordWt_cons] at hwt ⊢; dsimp [s] at *; omega
  · rw [hzs, ← hkps] at hm
    obtain ⟨hwt, -⟩ := wt_deg_lie_same_neg_gen θ (k + p) w v hm
    rw [wordWt_cons]; dsimp [s] at *; omega
  · rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie, map_smul] at hm
    have hmem := Finsupp.support_smul hm
    have hsub : ((k + p : ℕ) : ℤ) + -(s : ℤ) = ((k + p - s : ℕ) : ℤ) := by omega
    rw [hsub] at hmem
    obtain ⟨hwt, -⟩ := wt_le_of_mem_support_lie_nonneg_actNegWord θ w.length w le_rfl
      (k + p - s) v m hmem
    rw [wordWt_cons]; dsimp [s] at *; omega

private lemma straighten_error_support {k : ℕ} (hk : 1 ≤ k)
    (hann : ∀ i : ℕ, k < i → ∀ v : N, ⁅nonnegGen K i, v⁆ = 0) :
    ∀ (w : List NegIdx) (p : ℕ) (hp : 1 ≤ p) (v : N) (m : NegModeExp),
      m ∈ (inducedCentralPBWEquiv K θ N
        (⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ w v⁆ - mainStraightenTerm θ k p hp w v)).support →
      NegModeExp.wt m + p < wordWt w ∨
        (NegModeExp.wt m + p = wordWt w ∧ NegModeExp.deg m + 2 ≤ w.length)
  | [], p, hp, v, m, hm => by
    have h0 : mainStraightenTerm θ k p hp [] v = 0 := by simp [mainStraightenTerm, eraseSplits]
    rw [h0, sub_zero, actNegWord_nil, ← coe_nonnegGen K (k + p), lie_nonneg_includeInducedCentral,
      hann (k + p) (by omega) v, map_zero, map_zero] at hm
    exact absurd hm (Finset.notMem_empty m)
  | z :: w, p, hp, v, m, hm => by
    let s := (-z.1).toNat
    have hs : 1 ≤ s := by dsimp [s]; have := z.2; omega
    have hzs : z.1 = -(s : ℤ) := by dsimp [s]; have := z.2; omega
    let zp := NegModeExp.ofPosNat p hp
    have hmain_cons : mainStraightenTerm θ k p hp (z :: w) v =
        (if z = zp then (-((k + 2 * p : ℕ) : K)) • actNegWord θ w ⁅nonnegGen K k, v⁆ else 0) +
          ⁅gen K z.1, mainStraightenTerm θ k p hp w v⁆ := by
      dsimp [mainStraightenTerm, eraseSplits]
      rw [List.map_append, List.sum_append, smul_add, lie_smul,
        lie_list_sum (M := InducedCentral K θ N)]
      congr 1
      · by_cases h : z = zp <;> simp [h, zp]
      · congr 2; rw [List.map_map, List.map_map]
        exact List.map_congr_left fun u _ ↦ actNegWord_cons θ z u _
    have hdecomp : ⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ (z :: w) v⁆ -
        mainStraightenTerm θ k p hp (z :: w) v =
        (⁅⁅gen K ((k + p : ℕ) : ℤ), gen K z.1⁆, actNegWord θ w v⁆ -
          if z = zp then (-((k + 2 * p : ℕ) : K)) • actNegWord θ w ⁅nonnegGen K k, v⁆ else 0) +
        ⁅gen K z.1, ⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ w v⁆ -
          mainStraightenTerm θ k p hp w v⁆ := by
      rw [actNegWord_cons, leibniz_lie, hmain_cons, lie_sub]; abel
    rw [hdecomp, map_add] at hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm1 | hm2
    · rcases lt_trichotomy s p with hsp | heq_sp | hgt_sp
      · have hne_zp : z ≠ zp := fun heq ↦ by
          have := congrArg Subtype.val heq; rw [hzs, NegModeExp.ofPosNat_def] at this; omega
        simp only [hne_zp, ↓reduceIte, sub_zero] at hm1
        rw [hzs, lie_gen_gen_of_add_ne_zero (by omega), smul_lie, map_smul] at hm1
        have hmem := Finsupp.support_smul hm1
        let p' := p - s
        have hp' : 1 ≤ p' := by omega
        have hsub : ((k + p : ℕ) : ℤ) + -(s : ℤ) = ((k + p' : ℕ) : ℤ) := by dsimp [p']; omega
        rw [hsub, show ⁅gen K ((k + p' : ℕ) : ℤ), actNegWord θ w v⁆ =
          mainStraightenTerm θ k p' hp' w v +
            (⁅gen K ((k + p' : ℕ) : ℤ), actNegWord θ w v⁆ -
              mainStraightenTerm θ k p' hp' w v) from (add_sub_cancel _ _).symm, map_add] at hmem
        rcases Finset.mem_union.mp (Finsupp.support_add hmem) with hm_main | hm_err
        · rw [mainStraightenTerm, map_smul] at hm_main
          have hm_sum := Finsupp.support_smul hm_main
          rw [Finsupp.mem_support_iff, map_list_sum, ← Finsupp.lapply_apply (R := K) m,
            map_list_sum] at hm_sum
          obtain ⟨y, hy_mem, hy_ne⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hm_sum
          obtain ⟨x, hx_mem, rfl⟩ := List.mem_map.mp hy_mem
          obtain ⟨x', hx'_mem, rfl⟩ := List.mem_map.mp hx_mem
          obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hx'_mem
          rw [Finsupp.lapply_apply] at hy_ne
          obtain ⟨hwt_u, hdeg_u⟩ := wt_eq_and_deg_le_of_mem_support_actNegWord θ
            (Finsupp.mem_support_iff.mpr hy_ne)
          obtain ⟨hu_len, hu_wt⟩ := mem_eraseSplits_length_wt hu_mem
          have hzp' : (-(NegModeExp.ofPosNat p' hp').1).toNat = p' := by
            rw [NegModeExp.ofPosNat_def]; omega
          exact Or.inr ⟨by dsimp only [p'] at *; rw [wordWt_cons]; omega,
            by simp only [List.length_cons]; omega⟩
        · rcases straighten_error_support hk hann w p' hp' v m hm_err with hlt | ⟨heq, hdeg⟩
          · exact Or.inl (by rw [wordWt_cons]; dsimp [p'] at hlt; omega)
          · exact Or.inr ⟨by rw [wordWt_cons]; dsimp [p'] at heq; omega,
              by simp only [List.length_cons]; omega⟩
      · have hzzp : z = zp := by apply Subtype.ext; rw [hzs, heq_sp, NegModeExp.ofPosNat_def]
        simp only [hzzp, ↓reduceIte] at hm1
        rw [show (zp : ℤ) = -(p : ℤ) from NegModeExp.ofPosNat_def p hp,
          lie_gen_gen_of_add_ne_zero (by omega)] at hm1
        have hcoef : ((-(p : ℤ) - ((k + p : ℕ) : ℤ) : ℤ) : K) •
              gen K (((k + p : ℕ) : ℤ) + -(p : ℤ)) =
            (-((k + 2 * p : ℕ) : K)) • gen K (k : ℤ) := by
          congr 1
          · push_cast; ring
          · congr 1; omega
        rw [hcoef, smul_lie, ← smul_sub, map_smul] at hm1
        have hlt := wt_lt_of_mem_support_comm_pos_actNegWord θ w hk v (Finsupp.support_smul hm1)
        refine Or.inl ?_
        rw [wordWt_cons]; dsimp [s] at heq_sp; omega
      · have hne_zp : z ≠ zp := fun heq ↦ by
          have := congrArg Subtype.val heq; rw [hzs, NegModeExp.ofPosNat_def] at this; omega
        simp only [hne_zp, ↓reduceIte, sub_zero] at hm1
        exact Or.inl (wt_lt_of_gt_p_comm θ hk hp hgt_sp w v hm1)
    · obtain ⟨m', hm', hwt', hdeg'⟩ := wt_deg_of_lie_neg_pbw θ hm2
      rcases straighten_error_support hk hann w p hp v m' hm' with hlt | ⟨heq, hdeg0⟩
      · exact Or.inl (by rw [wordWt_cons]; omega)
      · exact Or.inr ⟨by rw [wordWt_cons]; omega, by simp only [List.length_cons]; omega⟩

private lemma mainStraightenTerm_sortedWord (k p : ℕ) (hp : 1 ≤ p) (i : NegModeExp) (v : N) :
    mainStraightenTerm θ k p hp (sortedWord i) v =
      (-((i (NegModeExp.ofPosNat p hp) * (k + 2 * p) : ℕ) : K)) •
        (inducedCentralPBWEquiv K θ N).symm
          (Finsupp.single (i - Finsupp.single (NegModeExp.ofPosNat p hp) 1)
            ⁅nonnegGen K k, v⁆) := by
  let zp := NegModeExp.ofPosNat p hp
  obtain ⟨hlen, hall⟩ := eraseSplits_of_pairwise (z₀ := zp) (pairwise_sortedWord i)
  by_cases hiz : i zp = 0
  · have hnil : eraseSplits zp (sortedWord i) = [] :=
      List.eq_nil_of_length_eq_zero (hlen.trans (by rw [count_sortedWord, hiz]))
    simp [mainStraightenTerm, zp, hnil, hiz]
  · have hmap : (eraseSplits zp (sortedWord i)).map (fun u ↦ actNegWord θ u ⁅nonnegGen K k, v⁆) =
        List.replicate (i zp)
          ((inducedCentralPBWEquiv K θ N).symm
            (Finsupp.single (i - Finsupp.single zp 1) ⁅nonnegGen K k, v⁆)) := by
      refine List.eq_replicate_iff.mpr ⟨by rw [List.length_map, hlen, count_sortedWord], ?_⟩
      intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      rw [hall u hu, actNegWord, negWord_erase_sortedWord K i zp,
        inducedCentralPBWEquiv_symm_single]
    dsimp [mainStraightenTerm]
    change (-((k + 2 * p : ℕ) : K)) •
        ((eraseSplits zp (sortedWord i)).map fun u ↦ actNegWord θ u ⁅nonnegGen K k, v⁆).sum = _
    rw [hmap, List.sum_replicate, ← Nat.cast_smul_eq_nsmul K, smul_smul]
    congr 1; push_cast; ring

private lemma wt_deg_sub_single_of_ne_zero {j : NegModeExp} {p : ℕ} (hp : 1 ≤ p)
    (hjz : j (NegModeExp.ofPosNat p hp) ≠ 0) :
    NegModeExp.wt (j - Finsupp.single (NegModeExp.ofPosNat p hp) 1) + p = NegModeExp.wt j ∧
      NegModeExp.deg (j - Finsupp.single (NegModeExp.ofPosNat p hp) 1) + 1 = NegModeExp.deg j := by
  let zp := NegModeExp.ofPosNat p hp
  have hjzp : j zp ≠ 0 := hjz
  have hsplit : j = (j - Finsupp.single zp 1) + Finsupp.single zp 1 := by
    ext y; rw [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hy : y = zp
    · subst hy; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hy]; omega
  have hzp_nat : (-zp.1).toNat = p := by dsimp [zp]; rw [NegModeExp.ofPosNat_def]; omega
  refine ⟨?_, ?_⟩ <;> conv_rhs => rw [hsplit]
  · rw [NegModeExp.wt_add, NegModeExp.wt_single, one_mul, hzp_nat]
  · rw [NegModeExp.deg_add, NegModeExp.deg_single]

private lemma straighten_other_coord_zero {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hann : ∀ i : ℕ, k < i → ∀ v : N, ⁅nonnegGen K i, v⁆ = 0)
    {i j : NegModeExp} (hjzp : j (NegModeExp.ofPosNat p hp) ≠ 0)
    (hij : i ≠ j) (hmax : NegModeExp.PrincipalLt i j) (vi : N) :
    (inducedCentralPBWEquiv K θ N
      ⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ (sortedWord i) vi⁆)
        (j - Finsupp.single (NegModeExp.ofPosNat p hp) 1) = 0 := by
  let zp := NegModeExp.ofPosNat p hp
  let j' := j - Finsupp.single zp 1
  obtain ⟨hwt_j', hdeg_j'⟩ := wt_deg_sub_single_of_ne_zero hp hjzp
  rw [NegModeExp.principalLt_def] at hmax
  by_contra hne
  have hmem : j' ∈ (inducedCentralPBWEquiv K θ N
      (mainStraightenTerm θ k p hp (sortedWord i) vi +
        (⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ (sortedWord i) vi⁆ -
          mainStraightenTerm θ k p hp (sortedWord i) vi))).support := by
    rw [add_sub_cancel]; exact Finsupp.mem_support_iff.mpr hne
  rw [map_add] at hmem
  rcases Finset.mem_union.mp (Finsupp.support_add hmem) with hm_main | hm_err
  · rw [mainStraightenTerm_sortedWord] at hm_main
    by_cases hizp : i zp = 0
    · simp [zp, hizp] at hm_main
    · have hjzp' : j zp ≠ 0 := hjzp
      rw [map_smul, LinearEquiv.apply_symm_apply] at hm_main
      have hj'_eq : j' = i - Finsupp.single zp 1 := by
        by_contra hne'
        exact Finsupp.mem_support_iff.mp (Finsupp.support_smul hm_main)
          (Finsupp.single_eq_of_ne hne')
      apply hij; ext y
      have hy_eq := DFunLike.congr_fun hj'_eq y
      change j' y = (i - Finsupp.single zp 1 : NegModeExp) y at hy_eq
      dsimp only [j'] at hy_eq
      rw [Finsupp.tsub_apply, Finsupp.tsub_apply] at hy_eq
      by_cases hy : y = zp
      · subst hy; rw [Finsupp.single_eq_same] at hy_eq; omega
      · rw [Finsupp.single_eq_of_ne hy] at hy_eq; omega
  · rcases straighten_error_support θ hk hann (sortedWord i) p hp vi j' hm_err with
      hlt | ⟨heq, hdeg⟩
    · dsimp only [j', zp] at *
      rw [wordWt_sortedWord] at hlt
      rcases hmax with hw | ⟨hw, -⟩ <;> omega
    · dsimp only [j', zp] at *
      rw [wordWt_sortedWord] at heq
      rw [length_sortedWord] at hdeg
      rcases hmax with hw | ⟨_, hd | ⟨hd, -⟩⟩ <;> omega

private lemma straighten_descent {k : ℕ} (hk : 1 ≤ k)
    (hinj : Function.Injective (LieModule.toEnd K (nonnegSubalgebra K) N (nonnegGen K k)))
    (hann : ∀ i : ℕ, k < i → ∀ v : N, ⁅nonnegGen K i, v⁆ = 0)
    {z : InducedCentral K θ N} {j : NegModeExp}
    (hj_mem : j ∈ (inducedCentralPBWEquiv K θ N z).support) (hj_ne : j ≠ 0)
    (hj_max : ∀ i ∈ (inducedCentralPBWEquiv K θ N z).support,
      i ≠ j → NegModeExp.PrincipalLt i j) :
    ⁅gen K ((k + NegModeExp.minPosMode j hj_ne : ℕ) : ℤ), z⁆ ≠ 0 ∧
      ∀ m ∈ (inducedCentralPBWEquiv K θ N
        ⁅gen K ((k + NegModeExp.minPosMode j hj_ne : ℕ) : ℤ), z⁆).support,
        NegModeExp.wt m < NegModeExp.wt j := by
  let fz := inducedCentralPBWEquiv K θ N z
  let p := NegModeExp.minPosMode j hj_ne
  have hp : 1 ≤ p := NegModeExp.one_le_minPosMode hj_ne
  let zp := NegModeExp.ofPosNat p hp
  have hjzp : j zp ≠ 0 := NegModeExp.apply_ofPosNat_minPosMode_ne_zero hj_ne
  let j' := j - Finsupp.single zp 1
  obtain ⟨hwt_j', hdeg_j'⟩ := wt_deg_sub_single_of_ne_zero hp hjzp
  have hz_sum : z = ∑ i ∈ fz.support, actNegWord θ (sortedWord i) (fz i) := by
    apply (inducedCentralPBWEquiv K θ N).injective
    rw [map_sum]; simp only [actNegWord_sortedWord, LinearEquiv.apply_symm_apply]
    exact (Finsupp.sum_single fz).symm
  have hall_wt : ∀ m ∈ (inducedCentralPBWEquiv K θ N ⁅gen K ((k + p : ℕ) : ℤ), z⁆).support,
      NegModeExp.wt m < NegModeExp.wt j := by
    intro m hm
    rw [hz_sum, lie_sum, map_sum, Finsupp.mem_support_iff, ← Finsupp.lapply_apply (R := K) m,
      map_sum] at hm
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finsupp.lapply_apply] at hne
    have hle_ij : NegModeExp.wt i ≤ NegModeExp.wt j := by
      by_cases hij : i = j
      · exact hij ▸ le_rfl
      · have hmx := hj_max i hi hij
        rw [NegModeExp.principalLt_def] at hmx
        rcases hmx with hlt | ⟨heq, -⟩ <;> omega
    have hmem : m ∈ (inducedCentralPBWEquiv K θ N
        (mainStraightenTerm θ k p hp (sortedWord i) (fz i) +
          (⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ (sortedWord i) (fz i)⁆ -
            mainStraightenTerm θ k p hp (sortedWord i) (fz i)))).support := by
      rw [add_sub_cancel]; exact Finsupp.mem_support_iff.mpr hne
    rw [map_add] at hmem
    rcases Finset.mem_union.mp (Finsupp.support_add hmem) with hm_main | hm_err
    · rw [mainStraightenTerm_sortedWord] at hm_main
      by_cases hizp : i zp = 0
      · simp [zp, hizp] at hm_main
      · rw [map_smul, LinearEquiv.apply_symm_apply] at hm_main
        have hmeq : m = i - Finsupp.single zp 1 := by
          by_contra hne'
          exact Finsupp.mem_support_iff.mp (Finsupp.support_smul hm_main)
            (Finsupp.single_eq_of_ne hne')
        subst hmeq
        obtain ⟨hwt_i', -⟩ := wt_deg_sub_single_of_ne_zero hp hizp
        dsimp only [zp] at *; omega
    · rcases straighten_error_support θ hk hann (sortedWord i) p hp (fz i) m hm_err with
        hlt | ⟨heq, -⟩ <;> (rw [wordWt_sortedWord] at *; omega)
  have hj_coord : (inducedCentralPBWEquiv K θ N
      ⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ (sortedWord j) (fz j)⁆) j' ≠ 0 := by
    have herr0 : (inducedCentralPBWEquiv K θ N
        (⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ (sortedWord j) (fz j)⁆ -
          mainStraightenTerm θ k p hp (sortedWord j) (fz j))) j' = 0 := by
      by_contra hne
      rcases straighten_error_support θ hk hann (sortedWord j) p hp (fz j) j'
          (Finsupp.mem_support_iff.mpr hne) with hlt | ⟨-, hdeg⟩
      · dsimp only [j', zp] at *; rw [wordWt_sortedWord] at hlt; omega
      · dsimp only [j', zp] at *; rw [length_sortedWord] at hdeg; omega
    have hsplit : ⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ (sortedWord j) (fz j)⁆ =
        mainStraightenTerm θ k p hp (sortedWord j) (fz j) +
          (⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ (sortedWord j) (fz j)⁆ -
            mainStraightenTerm θ k p hp (sortedWord j) (fz j)) := (add_sub_cancel _ _).symm
    rw [hsplit, map_add, Finsupp.add_apply, herr0, add_zero, mainStraightenTerm_sortedWord,
      map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, Finsupp.single_eq_same]
    have hsc_ne : (-((j zp * (k + 2 * p) : ℕ) : K)) ≠ 0 := by
      rw [neg_ne_zero, Nat.cast_ne_zero]; exact Nat.mul_ne_zero hjzp (by omega)
    have hvec_ne : ⁅nonnegGen K k, fz j⁆ ≠ 0 := fun h0 ↦
      Finsupp.mem_support_iff.mp hj_mem
        (hinj (by rw [LieModule.toEnd_apply_apply, h0, map_zero]))
    exact smul_ne_zero hsc_ne hvec_ne
  refine ⟨fun hz0 ↦ ?_, hall_wt⟩
  have hcoord : (inducedCentralPBWEquiv K θ N ⁅gen K ((k + p : ℕ) : ℤ), z⁆) j' =
      (inducedCentralPBWEquiv K θ N
        ⁅gen K ((k + p : ℕ) : ℤ), actNegWord θ (sortedWord j) (fz j)⁆) j' := by
    rw [hz_sum, lie_sum, map_sum, ← Finsupp.lapply_apply (R := K) j', map_sum,
      Finset.sum_eq_single j]
    · rfl
    · intro i hi hij
      rw [Finsupp.lapply_apply]
      exact straighten_other_coord_zero θ hk hp hann hjzp hij (hj_max i hi hij) _
    · intro hnot; exact absurd hj_mem hnot
  rw [hz0, map_zero, Finsupp.zero_apply] at hcoord
  exact hj_coord hcoord.symm

private lemma exists_includeInducedCentral_mem_of_ne_bot {k : ℕ} (hk : 1 ≤ k)
    (hinj : Function.Injective (LieModule.toEnd K (nonnegSubalgebra K) N (nonnegGen K k)))
    (hann : ∀ i : ℕ, k < i → ∀ v : N, ⁅nonnegGen K i, v⁆ = 0)
    {M : LieSubmodule K (VirasoroAlgebra K) (InducedCentral K θ N)} (hM : M ≠ ⊥) :
    ∃ v : N, v ≠ 0 ∧ includeInducedCentral K θ N v ∈ M := by
  classical
  have hnonempty : ∀ (z : InducedCentral K θ N), z ≠ 0 →
      ((inducedCentralPBWEquiv K θ N z).support.map
        NegModeExp.toPrincipalExp.toEmbedding).Nonempty :=
    fun z hz ↦ (Finsupp.support_nonempty_iff.mpr fun h0 ↦
      hz ((inducedCentralPBWEquiv K θ N).injective (h0.trans (map_zero _).symm))).map
  let lead (z : InducedCentral K θ N) (hz : z ≠ 0) : NegModeExp :=
    NegModeExp.toPrincipalExp.symm <|
      ((inducedCentralPBWEquiv K θ N z).support.map NegModeExp.toPrincipalExp.toEmbedding).max'
        (hnonempty z hz)
  have hlead_mem : ∀ z (hz : z ≠ 0), lead z hz ∈ (inducedCentralPBWEquiv K θ N z).support := by
    intro z hz
    obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp <| Finset.max'_mem
      ((inducedCentralPBWEquiv K θ N z).support.map NegModeExp.toPrincipalExp.toEmbedding)
      (hnonempty z hz)
    change NegModeExp.toPrincipalExp a = _ at heq
    have ha_eq : a = lead z hz := by dsimp [lead]; rw [← heq, Equiv.symm_apply_apply]
    exact ha_eq ▸ ha
  have hlead_max : ∀ z (hz : z ≠ 0), ∀ i ∈ (inducedCentralPBWEquiv K θ N z).support,
      i ≠ lead z hz → NegModeExp.PrincipalLt i (lead z hz) := by
    intro z hz i hi hne
    have hle := Finset.le_max'
      ((inducedCentralPBWEquiv K θ N z).support.map NegModeExp.toPrincipalExp.toEmbedding)
      (NegModeExp.toPrincipalExp i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    have heq_l : NegModeExp.toPrincipalExp (lead z hz) =
        ((inducedCentralPBWEquiv K θ N z).support.map NegModeExp.toPrincipalExp.toEmbedding).max'
          (hnonempty z hz) := Equiv.apply_symm_apply _ _
    rw [← heq_l, NegModeExp.toPrincipalExp_le_iff] at hle
    exact hle.resolve_left fun h ↦ hne (NegModeExp.toPrincipalExp.injective h)
  obtain ⟨z₀, hz₀M, hz₀_ne⟩ : ∃ z ∈ M, z ≠ 0 := by
    by_contra hall
    exact hM ((LieSubmodule.eq_bot_iff M).mpr fun z hz ↦ Classical.not_not.mp fun hne ↦
      hall ⟨z, hz, hne⟩)
  let P : ℕ → Prop := fun W ↦ ∃ z ∈ M, ∃ hz : z ≠ 0, NegModeExp.wt (lead z hz) = W
  have hP₀ : ∃ W, P W := ⟨_, z₀, hz₀M, hz₀_ne, rfl⟩
  let m := Nat.find hP₀
  obtain ⟨z, hzM, hz_ne, hm_eq⟩ := Nat.find_spec hP₀
  by_cases hm0 : m = 0
  · have hj0 : lead z hz_ne = 0 := NegModeExp.wt_eq_zero_iff.mp (hm_eq.trans hm0)
    have hsupp_sub : (inducedCentralPBWEquiv K θ N z).support ⊆ {0} := by
      intro i hi; rw [Finset.mem_singleton]; by_contra hne
      have hlt := hlead_max z hz_ne i hi (hj0 ▸ hne)
      rw [hj0, NegModeExp.principalLt_def] at hlt
      rcases hlt with hw | ⟨hw, hd | ⟨-, hr⟩⟩
      · simp at hw
      · rw [NegModeExp.wt_zero] at hw; exact hne (NegModeExp.wt_eq_zero_iff.mp hw)
      · rw [NegModeExp.revLexLt_def] at hr
        obtain ⟨_, -, hlt_z⟩ := hr; simp at hlt_z
    let v := (inducedCentralPBWEquiv K θ N z) 0
    have hv_ne : v ≠ 0 := Finsupp.mem_support_iff.mp (hj0 ▸ hlead_mem z hz_ne)
    have hz_eq : z = includeInducedCentral K θ N v := by
      apply (inducedCentralPBWEquiv K θ N).injective
      rw [inducedCentralPBWEquiv_include]; ext i
      by_cases hi0 : i = 0
      · subst hi0; simp [v]
      · rw [Finsupp.single_eq_of_ne hi0]; by_contra hne
        exact hi0 (Finset.mem_singleton.mp (hsupp_sub (Finsupp.mem_support_iff.mpr hne)))
    refine ⟨v, hv_ne, ?_⟩
    rw [← hz_eq]; exact hzM
  · have hj_ne : lead z hz_ne ≠ 0 :=
      fun h0 ↦ hm0 (hm_eq.symm.trans (by rw [h0, NegModeExp.wt_zero]))
    obtain ⟨hz'_ne, hz'_wt⟩ := straighten_descent θ hk hinj hann (hlead_mem z hz_ne) hj_ne
      (hlead_max z hz_ne)
    let z' := ⁅gen K ((k + NegModeExp.minPosMode (lead z hz_ne) hj_ne : ℕ) : ℤ), z⁆
    have hz'_M : z' ∈ M := M.lie_mem hzM
    have hlt_m : NegModeExp.wt (lead z' hz'_ne) < m := by
      dsimp only [m]; rw [← hm_eq]; exact hz'_wt (lead z' hz'_ne) (hlead_mem z' hz'_ne)
    exact absurd (Nat.find_min' hP₀ ⟨z', hz'_M, hz'_ne, rfl⟩) (not_le_of_gt hlt_m)
end ActNegWord
end Straightening
section MainTheorems
variable {K : Type*} [Field K] [CharZero K]
/-- Canonical inclusion `includeInducedCentral K θ N` is injective for every `θ : K` and `N`. -/
theorem includeInducedCentral_injective (θ : K) {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] :
    Function.Injective (includeInducedCentral K θ N) := by
  intro v₁ v₂ h
  have h1 := congrArg (fun z ↦ (inducedCentralPBWEquiv K θ N z) 0) h
  simpa using h1

/-- When `N` is nontrivial, `InducedCentral K θ N` is nontrivial. -/
instance instNontrivialInducedCentral (θ : K) (N : Type*) [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] [Nontrivial N] :
    Nontrivial (InducedCentral K θ N) :=
  (includeInducedCentral_injective θ).nontrivial

/-- **Injectivity of Frobenius lifts (`inducedCentralLift_injective`)**:
if `1 ≤ k`, `l_k` acts injectively on `N`, `l_i N = 0` for all `i > k`, and `f : N →ₗ[K] M` is an
injective `nonnegSubalgebra K`-equivariant map into a central-charge-`θ` `VirasoroAlgebra K`-module
`M`, then `inducedCentralLift K hθ f hf` is injective. -/
theorem inducedCentralLift_injective {θ : K} {N M : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    [AddCommGroup M] [Module K M] [LieRingModule (VirasoroAlgebra K) M]
    [LieModule K (VirasoroAlgebra K) M] {k : ℕ} (hk : 1 ≤ k)
    (hinj : Function.Injective (LieModule.toEnd K (nonnegSubalgebra K) N (nonnegGen K k)))
    (hann : ∀ i : ℕ, k < i → ∀ v : N, ⁅nonnegGen K i, v⁆ = 0)
    (hθ : ∀ m : M, ⁅central K, m⁆ = θ • m) (f : N →ₗ[K] M) (hf_inj : Function.Injective f)
    (hf : ∀ (x : nonnegSubalgebra K) (n : N), f ⁅x, n⁆ = ⁅(x : VirasoroAlgebra K), f n⁆) :
    Function.Injective (inducedCentralLift K hθ f hf) := by
  rw [← LieModuleHom.ker_eq_bot]
  by_contra hker
  obtain ⟨v, hv_ne, hv_mem⟩ := exists_includeInducedCentral_mem_of_ne_bot θ hk hinj hann hker
  rw [LieModuleHom.mem_ker, inducedCentralLift_include] at hv_mem
  exact hv_ne (hf_inj (hv_mem.trans f.map_zero.symm))

/-- **Bijectivity of Frobenius lifts onto an irreducible Virasoro module**:
if `N` is nontrivial, `1 ≤ k`, `l_k` acts injectively on `N`, `l_i N = 0` (`i > k`), and `L` is an
irreducible `VirasoroAlgebra K`-module of central charge `θ`, any injective intertwining map
`f : N →ₗ[K] L` lifts to a bijective Lie module homomorphism. -/
theorem inducedCentralLift_bijective {θ : K} {N L : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N] [Nontrivial N]
    [AddCommGroup L] [Module K L] [LieRingModule (VirasoroAlgebra K) L]
    [LieModule K (VirasoroAlgebra K) L] [LieModule.IsIrreducible K (VirasoroAlgebra K) L]
    {k : ℕ} (hk : 1 ≤ k)
    (hinj : Function.Injective (LieModule.toEnd K (nonnegSubalgebra K) N (nonnegGen K k)))
    (hann : ∀ i : ℕ, k < i → ∀ v : N, ⁅nonnegGen K i, v⁆ = 0)
    (hθ : ∀ m : L, ⁅central K, m⁆ = θ • m) (f : N →ₗ[K] L) (hf_inj : Function.Injective f)
    (hf : ∀ (x : nonnegSubalgebra K) (n : N), f ⁅x, n⁆ = ⁅(x : VirasoroAlgebra K), f n⁆) :
    Function.Bijective (inducedCentralLift K hθ f hf) := by
  refine ⟨inducedCentralLift_injective hk hinj hann hθ f hf_inj hf, ?_⟩
  let Φ := inducedCentralLift K hθ f hf
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : N)
  have hrange_ne_bot : Φ.range ≠ ⊥ := by
    intro hbot
    have hmem : f v₀ ∈ Φ.range :=
      ⟨includeInducedCentral K θ N v₀, inducedCentralLift_include K hθ f hf v₀⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hv₀ (hf_inj (hmem.trans f.map_zero.symm))
  have hrange_top : Φ.range = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top Φ.range).resolve_left hrange_ne_bot
  intro y
  have hy : y ∈ Φ.range := by rw [hrange_top]; trivial
  exact hy

/-- **Simplicity transfer from `InducedCentral K θ N` to `N`**:
if `InducedCentral K θ N` is an irreducible `VirasoroAlgebra K`-module, then `N` is an irreducible
`nonnegSubalgebra K`-module. -/
theorem isIrreducible_of_isIrreducible_inducedCentral {θ : K} {N : Type*} [AddCommGroup N]
    [Module K N] [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    (h_irr : LieModule.IsIrreducible K (VirasoroAlgebra K) (InducedCentral K θ N)) :
    LieModule.IsIrreducible K (nonnegSubalgebra K) N := by
  let _ := h_irr
  have _ : Nontrivial (InducedCentral K θ N) :=
    LieModule.nontrivial_of_isIrreducible K (VirasoroAlgebra K) (InducedCentral K θ N)
  have _ : Nontrivial N := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have _ : Subsingleton (InducedCentral K θ N) :=
      (inducedCentralPBWEquiv K θ N).injective.subsingleton
    exact false_of_nontrivial_of_subsingleton (InducedCentral K θ N)
  refine LieModule.IsIrreducible.mk fun P hP_bot ↦ ?_
  by_contra hP_top
  obtain ⟨w, hwP, hw_ne⟩ : ∃ w ∈ P, w ≠ 0 := by
    by_contra hall
    exact hP_bot ((LieSubmodule.eq_bot_iff P).mpr fun z hz ↦ Classical.not_not.mp fun hne ↦
      hall ⟨z, hz, hne⟩)
  obtain ⟨v₀, hv₀_not⟩ : ∃ v₀ : N, v₀ ∉ P := by
    by_contra hall
    apply hP_top; ext v; simp only [LieSubmodule.mem_top, iff_true]
    exact Classical.not_not.mp fun hnot ↦ hall ⟨v, hnot⟩
  let Q := N ⧸ P
  let qMap : N →ₗ[K] InducedCentral K θ Q :=
    (includeInducedCentral K θ Q).comp (LieSubmodule.Quotient.mk' P).toLinearMap
  let piLift : InducedCentral K θ N →ₗ⁅K,VirasoroAlgebra K⁆ InducedCentral K θ Q :=
    inducedCentralLift K (lie_central_inducedCentral (K := K) (θ := θ) (N := Q)) qMap fun x n ↦ by
      dsimp [qMap]
      rw [(LieSubmodule.Quotient.mk' P).map_lie x n, lie_nonneg_includeInducedCentral]
  have hker_ne_bot : piLift.ker ≠ ⊥ := by
    intro hbot
    have hw_ker : includeInducedCentral K θ N w ∈ piLift.ker := by
      rw [LieModuleHom.mem_ker]; dsimp [piLift]
      rw [inducedCentralLift_include]; dsimp [qMap]
      rw [(LieSubmodule.Quotient.mk_eq_zero P).mpr hwP, map_zero]
    rw [hbot, LieSubmodule.mem_bot] at hw_ker
    exact hw_ne (includeInducedCentral_injective θ (hw_ker.trans (map_zero _).symm))
  have hker_ne_top : piLift.ker ≠ ⊤ := by
    intro htop
    have hv₀_ker : includeInducedCentral K θ N v₀ ∈ piLift.ker := by rw [htop]; trivial
    rw [LieModuleHom.mem_ker] at hv₀_ker; dsimp [piLift] at hv₀_ker
    rw [inducedCentralLift_include] at hv₀_ker; dsimp [qMap] at hv₀_ker
    have hmk0 : LieSubmodule.Quotient.mk' P v₀ = 0 :=
      includeInducedCentral_injective θ (hv₀_ker.trans (map_zero _).symm)
    exact hv₀_not ((LieSubmodule.Quotient.mk_eq_zero P).mp hmk0)
  rcases IsSimpleOrder.eq_bot_or_eq_top piLift.ker with h | h
  · exact hker_ne_bot h
  · exact hker_ne_top h

/-- **Positive-Part Induction Simplicity Theorem**:
Let `N` be an irreducible `VirasoroAlgebra.nonnegSubalgebra K`-module over a characteristic-zero
field `K`, and suppose there exists `k ≥ 1` such that:
1. `l_k` acts injectively on `N`, and
2. `l_i N = 0` for all `i > k`.
Then for every central charge `θ : K`, the induced Virasoro module `InducedCentral K θ N` is
irreducible over `VirasoroAlgebra K`. -/
theorem isIrreducible_inducedCentral (θ : K) {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (nonnegSubalgebra K) N] [LieModule K (nonnegSubalgebra K) N]
    [LieModule.IsIrreducible K (nonnegSubalgebra K) N] {k : ℕ} (hk : 1 ≤ k)
    (hinj : Function.Injective (LieModule.toEnd K (nonnegSubalgebra K) N (nonnegGen K k)))
    (hann : ∀ i : ℕ, k < i → ∀ v : N, ⁅nonnegGen K i, v⁆ = 0) :
    LieModule.IsIrreducible K (VirasoroAlgebra K) (InducedCentral K θ N) := by
  have _ : Nontrivial N := LieModule.nontrivial_of_isIrreducible K (nonnegSubalgebra K) N
  have _ : Nontrivial (InducedCentral K θ N) := instNontrivialInducedCentral θ N
  refine LieModule.IsIrreducible.mk fun M hM ↦ ?_
  obtain ⟨v₀, hv₀_ne, hv₀_M⟩ := exists_includeInducedCentral_mem_of_ne_bot θ hk hinj hann hM
  let P : LieSubmodule K (nonnegSubalgebra K) N :=
    { carrier := {v : N | includeInducedCentral K θ N v ∈ M}
      zero_mem' := by simp [M.zero_mem]
      add_mem' {a b} ha hb := by
        change includeInducedCentral K θ N (a + b) ∈ M; rw [map_add]; exact M.add_mem ha hb
      smul_mem' c {a} ha := by
        change includeInducedCentral K θ N (c • a) ∈ M; rw [map_smul]; exact M.smul_mem c ha
      lie_mem {x v} hv := by
        change includeInducedCentral K θ N ⁅x, v⁆ ∈ M
        rw [← lie_nonneg_includeInducedCentral]; exact M.lie_mem hv }
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hv₀_ne (by
    have hv₀_P : v₀ ∈ P := hv₀_M; rwa [hbot, LieSubmodule.mem_bot] at hv₀_P)
  have hP_top : P = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top P).resolve_left hP_ne_bot
  have hall_inc : ∀ v : N, includeInducedCentral K θ N v ∈ M := fun v ↦ by
    have hvP : v ∈ P := by rw [hP_top]; trivial
    exact hvP
  let _ : Module (UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) (InducedCentral K θ N) :=
    asModule K (VirasoroAlgebra K) (InducedCentral K θ N)
  have _ : IsScalarTower K (UniversalEnvelopingAlgebra K (VirasoroAlgebra K))
      (InducedCentral K θ N) := isScalarTower_asModule K (VirasoroAlgebra K) (InducedCentral K θ N)
  have hrep_mem : ∀ (u : UniversalEnvelopingAlgebra K (VirasoroAlgebra K)) (v : N),
      representation K (VirasoroAlgebra K) (InducedCentral K θ N) u
        (includeInducedCentral K θ N v) ∈ M := fun u v ↦ by
    rw [← asModule_smul_def]
    exact smul_mem_of_forall_ι_smul_mem (P := M.toSubmodule)
      (fun x m hm ↦ by rw [asModule_ι_smul]; exact M.lie_mem hm) u
      (includeInducedCentral K θ N v) (hall_inc v)
  ext z; simp only [LieSubmodule.mem_top, iff_true]
  let fz := inducedCentralPBWEquiv K θ N z
  have hz_eq : z =
      ∑ i ∈ fz.support, (inducedCentralPBWEquiv K θ N).symm (Finsupp.single i (fz i)) := by
    apply (inducedCentralPBWEquiv K θ N).injective
    rw [map_sum]; simp only [LinearEquiv.apply_symm_apply]
    exact (Finsupp.sum_single fz).symm
  rw [hz_eq]
  refine M.toSubmodule.sum_mem fun i _ ↦ ?_
  rw [inducedCentralPBWEquiv_symm_single]
  exact hrep_mem _ _
end MainTheorems
end VirasoroAlgebra
