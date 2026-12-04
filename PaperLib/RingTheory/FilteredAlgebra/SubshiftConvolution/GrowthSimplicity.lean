module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.RingTheory.FilteredAlgebra.FilterDimension
public import PaperLib.RingTheory.FilteredAlgebra.SubshiftConvolution.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Real.Irrational

/-!
# Growth, Corner Compression, Simplicity, and Return Bounds of Subshift Convolution Algebras

Develops Gelfand–Kirillov dimension, corner compression, finite return, ring simplicity,
recurrence–return lower bounds, periodic counterexamples, and an active Sturmian witness for
Nekrashevych's convolution algebra `PaperLib.Algebra.SubshiftConvolutionAlgebra` over a
`ℤ`-subshift.

## Main declarations

* Filtration dimension & GK-dimension: `instNonempty_hull_singleton`,
  `mem_hull_singleton_iff_biSlice`, `biSlice_set_hull_singleton`,
  `isFGGeneratingSubspace_genSubspace`, `instModuleFinite_cylinderFiltration`,
  `isRingFiltration_cylinderFiltration`, `isExhaustive_cylinderFiltration`,
  `finrank_cylinderFiltration`, `finrank_cylinderFiltration_hull_singleton`,
  `not_moduleFinite_of_nonempty`, `gkDim_hull_singleton_eq_two`.
* Corner compression & universal return: `natAbs_le_of_mem_cylinderFiltration`,
  `preimage_restrictShift_cylinderSet`, `cylinderIndicator_mem_cylinderFiltration`,
  `sliceIndicator_preimage_mem_cylinderFiltration`, `corner_compression_eq_smul`,
  `one_mem_cylinderFiltration_mul_cylinderIndicator_of_universal`,
  `one_mem_genSubspace_pow_of_corner`.
* Aperiodicity, finite return & simplicity: `IsAperiodicSubshift`, `isAperiodicSubshift_def`,
  `isAperiodicSubshift_iff`, `exists_uniform_disjoint_radius_of_isAperiodicSubshift`,
  `hasFiniteReturn_genSubspace_hull_singleton_of_aperiodic`,
  `isSimpleRing_hull_singleton_of_aperiodic`.
* Recurrence–return lower bounds: `biRecurrenceFunction_le_two_mul_add_of_forall_mem`,
  `biRecurrenceFunction_le_two_mul_returnFunctionENat_add`,
  `biRecurrenceFunction_le_two_mul_returnFunctionNat_add`,
  `asymptoticDominates_biRecurrenceFunction_returnFunctionNat_add`,
  `asymptoticDominates_biRecurrenceFunction_returnFunctionNat`,
  `biRecurrenceFunction_le_two_mul_returnFunctionNat_add_of_aperiodic`,
  `asymptoticDominates_biRecurrenceFunction_returnFunctionNat_of_aperiodic`.
* Counterexamples & Sturmian witness: `not_isSimpleRing_of_periodic`,
  `returnFunctionENat_eq_top_of_periodic`, `not_isSimpleRing_constantFalse`,
  `returnFunctionENat_constantFalse_eq_top`, `not_hasFiniteReturn_constantFalse`,
  `not_isAperiodicSubshift_constantFalse`, `not_isSimpleRing_alternating`,
  `returnFunctionENat_alternating_eq_top`, `not_hasFiniteReturn_alternating`,
  `not_two_mul_returnFunctionNat_add_ge_alternating`, `sturmianSqrtTwo`, `sturmianSqrtTwo_def`,
  `isAperiodicSubshift_hull_sturmianSqrtTwo`, `isUniformlyRecurrentBiInfinite_sturmianSqrtTwo`,
  `biComplexity_sturmianSqrtTwo`, `gkDim_hull_sturmianSqrtTwo`,
  `hasFiniteReturn_genSubspace_hull_sturmianSqrtTwo`, `isSimpleRing_hull_sturmianSqrtTwo`.
-/

public section

noncomputable section

open Set SymbolicDynamics.FullShift

namespace PaperLib.Algebra.SubshiftConvolutionAlgebra

/-! ### 1. Generating subspace, filtration dimension, and Gelfand–Kirillov dimension -/

section Growth

private lemma biSlice_get_eq {α : Type*} {w : ℤ → α} {a : ℤ} {n : ℕ} {u : List α}
    (h : InfiniteWord.biSlice w a n = u) {j : ℕ} (hj : j < n) (hju : j < u.length) :
    w (a + (j : ℤ)) = u[j] := by
  have hg := congrArg (·[j]?) h
  rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem?_eq_getElem hju,
    InfiniteWord.getElem_biSlice] at hg
  exact Option.some.inj hg

section HullHelpers
variable {α : Type*} [TopologicalSpace α]

/-- Every singleton subshift hull `Subshift.hull {w}` is nonempty. -/
instance instNonempty_hull_singleton (w : ℤ → α) :
    Nonempty (Subshift.hull ({w} : Set (ℤ → α))) :=
  ⟨⟨w, Subshift.subset_hull ({w} : Set (ℤ → α)) rfl⟩⟩

private lemma shift_mem_hull_singleton (g : ℤ) (w : ℤ → α) :
    shift g w ∈ Subshift.hull ({w} : Set (ℤ → α)) :=
  (Subshift.hull ({w} : Set (ℤ → α))).mapsTo g (Subshift.subset_hull ({w} : Set (ℤ → α)) rfl)

/-- Over a discrete alphabet, `x ∈ Subshift.hull {w}` iff every slice of `x` occurs in `w`. -/
theorem mem_hull_singleton_iff_biSlice [DiscreteTopology α] {w x : ℤ → α} :
    x ∈ Subshift.hull ({w} : Set (ℤ → α)) ↔
      ∀ (a : ℤ) (n : ℕ), InfiniteWord.biSlice x a n ∈ InfiniteWord.biLanguageOfLength w n := by
  classical
  rw [Subshift.mem_hull_iff]
  refine ⟨fun hx a n ↦ ?_, fun hx ↦ mem_closure_iff.mpr fun V hVo hxV ↦ ?_⟩
  · let I : Finset ℤ := (Finset.range n).image (fun k : ℕ ↦ a + (k : ℤ))
    obtain ⟨y, hyU, hyO⟩ := mem_closure_iff.mp hx ((I : Set ℤ).pi fun i ↦ {x i})
      (isOpen_set_pi I.finite_toSet fun _ _ ↦ isOpen_discrete _) fun _ _ ↦ rfl
    obtain ⟨g, z, hz, rfl⟩ := by simpa only [mem_iUnion, mem_image] using hyO
    rcases mem_singleton_iff.mp hz with rfl
    refine ⟨g + a, List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
    rw [InfiniteWord.length_biSlice] at hk
    have heq : shift g z (a + (k : ℤ)) = x (a + (k : ℤ)) :=
      hyU _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
    simp only [InfiniteWord.getElem_biSlice, shift_apply] at heq ⊢
    rwa [show g + a + (k : ℤ) = g + (a + (k : ℤ)) by ring]
  · obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hVo x hxV
    let M : ℕ := I.sup Int.natAbs
    obtain ⟨j, hj⟩ := hx (-(M : ℤ)) (2 * M + 1)
    refine ⟨shift (j + (M : ℤ)) w, hpi fun i hi ↦ ?_, mem_iUnion.mpr ⟨j + (M : ℤ), w, rfl, rfl⟩⟩
    have hiM : i.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (Finset.mem_coe.mp hi)
    let k : ℕ := (i + (M : ℤ)).toNat
    have hk : k < 2 * M + 1 := by omega
    have hv := biSlice_get_eq hj hk (by simp [hk])
    rw [InfiniteWord.getElem_biSlice] at hv
    rw [shift_apply, show j + (M : ℤ) + i = j + (k : ℤ) by omega, hv,
      show -(M : ℤ) + (k : ℤ) = i by omega]
    exact (hu i (Finset.mem_coe.mp hi)).2

/-- The length-`n` slices at `a` realized in `Subshift.hull {w}` equal `biLanguageOfLength w n`. -/
theorem biSlice_set_hull_singleton [DiscreteTopology α] (w : ℤ → α) (a : ℤ) (n : ℕ) :
    {u : List α | ∃ x ∈ Subshift.hull ({w} : Set (ℤ → α)), InfiniteWord.biSlice x a n = u} =
      InfiniteWord.biLanguageOfLength w n := by
  ext u
  refine ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ (mem_hull_singleton_iff_biSlice.mp hx) a n,
    fun ⟨i, hi⟩ ↦ ⟨shift (i - a) w, shift_mem_hull_singleton (i - a) w, hi ▸
      List.ext_getElem (by simp) fun k _ _ ↦ by
        simp only [InfiniteWord.getElem_biSlice, shift_apply]; congr 1; omega⟩⟩

end HullHelpers

section FiltrationAndGK
variable {k : Type*} [Field k] {α : Type*} [TopologicalSpace α]

/-- Over a field and a finite discrete alphabet, `genSubspace k X` is a finite-dimensional unital
generating subspace of `SubshiftConvolutionAlgebra k X`. -/
theorem isFGGeneratingSubspace_genSubspace [Finite α] [DiscreteTopology α] (X : Subshift α ℤ) :
    Algebra.IsFGGeneratingSubspace k (genSubspace k X) :=
  Algebra.isFGGeneratingSubspace_iff.mpr
    ⟨instModuleFinite_genSubspace k X, one_mem_genSubspace k X, iSup_genSubspace_pow_eq_top k X⟩

private def intNatAbsEquivFin (N : ℕ) : {n : ℤ // n.natAbs ≤ N} ≃ Fin (2 * N + 1) where
  toFun n := ⟨(n.1 + (N : ℤ)).toNat, by have := n.2; omega⟩
  invFun i := ⟨-(N : ℤ) + (i.1 : ℤ), by omega⟩
  left_inv n := Subtype.ext <| by
    change -(N : ℤ) + (((n.1 + (N : ℤ)).toNat : ℕ) : ℤ) = n.1; have := n.2; omega
  right_inv i := Fin.ext <| by
    change ((-(N : ℤ) + (i.1 : ℤ)) + (N : ℤ)).toNat = i.1; omega

private def realizedWordEquivBiSlice (X : Subshift α ℤ) (N : ℕ) :
    {w : Fin (2 * N + 1) → α //
        ∃ x : X, ∀ j : Fin (2 * N + 1), x.1 (-(N : ℤ) + j) = w j} ≃
      {u : List α // ∃ x ∈ X, InfiniteWord.biSlice x (-(N : ℤ)) (2 * N + 1) = u} where
  toFun w := ⟨List.ofFn w.1, let ⟨x, hx⟩ := w.2; ⟨x.1, x.2,
    List.ext_getElem (by simp) fun j hj _ ↦ by
      rw [InfiniteWord.length_biSlice] at hj
      simpa only [InfiniteWord.getElem_biSlice, List.getElem_ofFn] using hx ⟨j, hj⟩⟩⟩
  invFun u := ⟨fun j ↦ u.1[j.1]'(let ⟨_, _, hxu⟩ := u.2; by
      rw [← hxu, InfiniteWord.length_biSlice]; exact j.2),
    let ⟨x, hx, hxu⟩ := u.2; ⟨⟨x, hx⟩, fun j ↦
      biSlice_get_eq hxu j.2 (by rw [← hxu, InfiniteWord.length_biSlice]; exact j.2)⟩⟩
  left_inv w := Subtype.ext (funext fun j ↦ by simp only [List.getElem_ofFn])
  right_inv u := Subtype.ext <| let ⟨_, _, hxu⟩ := u.2
    List.ext_getElem (by rw [List.length_ofFn, ← hxu, InfiniteWord.length_biSlice])
      fun _ _ _ ↦ by simp only [List.getElem_ofFn]

/-- Each step `cylinderFiltration k X N` is finite-dimensional over `k` when `α` is finite and
discrete. -/
instance instModuleFinite_cylinderFiltration [Finite α] [DiscreteTopology α] (X : Subshift α ℤ)
    (N : ℕ) : Module.Finite k (cylinderFiltration k X N) :=
  have : Finite {n : ℤ // n.natAbs ≤ N} := Finite.of_equiv _ (intNatAbsEquivFin N).symm
  Module.Finite.equiv (cylinderFiltrationEquiv k X N).symm

/-- `cylinderFiltration k X` satisfies `IsRingFiltration` for `Algebra.Filtration.prev`. -/
theorem isRingFiltration_cylinderFiltration (X : Subshift α ℤ) :
    IsRingFiltration (cylinderFiltration k X) (Algebra.Filtration.prev (cylinderFiltration k X)) :=
  have _instGraded : SetLike.GradedMonoid (cylinderFiltration k X) :=
    { one_mem := one_mem_cylinderFiltration k X 0
      mul_mem := fun {_ _ _ _} hf hg ↦ mul_mem_cylinderFiltration k X hf hg }
  Algebra.Filtration.isRingFiltration (fun _ _ h ↦ cylinderFiltration_mono k X h)

/-- Over a compact subshift, the cylinder filtration is exhaustive. -/
theorem isExhaustive_cylinderFiltration {X : Subshift α ℤ} [CompactSpace X] :
    Algebra.Filtration.IsExhaustive (cylinderFiltration k X) :=
  (Algebra.Filtration.isExhaustive_iff_forall_exists_mem
    (fun _ _ h ↦ cylinderFiltration_mono k X h)).mpr (exists_mem_cylinderFiltration k X)

/-- **Exact `finrank` of the bilateral cylinder filtration**:
`dim_k W_N = (2N + 1) · #{biSlice x (-N) (2N + 1) | x ∈ X}`. -/
theorem finrank_cylinderFiltration [Finite α] [DiscreteTopology α] (X : Subshift α ℤ) (N : ℕ) :
    Module.finrank k (cylinderFiltration k X N) = (2 * N + 1) *
      ({u : List α | ∃ x ∈ X, InfiniteWord.biSlice x (-(N : ℤ)) (2 * N + 1) = u}).ncard := by
  classical
  have : Finite {n : ℤ // n.natAbs ≤ N} := Finite.of_equiv _ (intNatAbsEquivFin N).symm
  have _instFin1 : Fintype {n : ℤ // n.natAbs ≤ N} := Fintype.ofFinite _
  have _instFin2 : Fintype {w : Fin (2 * N + 1) → α //
      ∃ x : X, ∀ j : Fin (2 * N + 1), x.1 (-(N : ℤ) + j) = w j} := Fintype.ofFinite _
  let S : Set (List α) := {u : List α | ∃ x ∈ X, InfiniteWord.biSlice x (-(N : ℤ)) (2 * N + 1) = u}
  rw [(cylinderFiltrationEquiv k X N).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (intNatAbsEquivFin N), Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_congr (realizedWordEquivBiSlice X N)]
  exact congrArg ((2 * N + 1) * ·) (Nat.card_coe_set_eq S)

/-- Specialization of `finrank_cylinderFiltration` to a singleton subshift hull:
`dim_k W_N = (2N + 1) · p_w(2N + 1)`. -/
theorem finrank_cylinderFiltration_hull_singleton [Finite α] [DiscreteTopology α]
    (w : ℤ → α) (N : ℕ) :
    Module.finrank k (cylinderFiltration k (Subshift.hull ({w} : Set (ℤ → α))) N) =
      (2 * N + 1) * InfiniteWord.biComplexity w (2 * N + 1) := by
  rw [finrank_cylinderFiltration, biSlice_set_hull_singleton, InfiniteWord.biComplexity_def]

/-- For every nonempty subshift `X`, `SubshiftConvolutionAlgebra k X` is infinite-dimensional. -/
theorem not_moduleFinite_of_nonempty {X : Subshift α ℤ} [Nonempty X] :
    ¬ Module.Finite k (SubshiftConvolutionAlgebra k X) := fun _ ↦ by
  have h1 : (1 : EReal) ≤ Algebra.gkDim k (SubshiftConvolutionAlgebra k X) := by
    rw [← Algebra.gkDim_polynomial k]
    exact Algebra.gkDim_le_of_injective (Polynomial.aeval (R := k) (shiftGen k X))
      (injective_aeval_shiftGen k X)
  rw [Algebra.gkDim_eq_zero_of_finite k (SubshiftConvolutionAlgebra k X)] at h1
  exact not_lt_of_ge h1 (by norm_num)

/-- **Nekrashevych's GK-dimension theorem**: if a bi-infinite word `w` over a finite discrete
alphabet has linear complexity `C₁ · n ≤ p_w(n) ≤ C₂ · n` for all `n ≥ 1`, then
`gkDim k (SubshiftConvolutionAlgebra k (Subshift.hull {w})) = 2`. -/
theorem gkDim_hull_singleton_eq_two [Finite α] [DiscreteTopology α] {w : ℤ → α}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlow : ∀ n : ℕ, 1 ≤ n → C₁ * (n : ℝ) ≤ (InfiniteWord.biComplexity w n : ℝ))
    (hhigh : ∀ n : ℕ, 1 ≤ n → (InfiniteWord.biComplexity w n : ℝ) ≤ C₂ * (n : ℝ)) :
    Algebra.gkDim k (SubshiftConvolutionAlgebra k (Subshift.hull ({w} : Set (ℤ → α)))) = 2 := by
  let X := Subshift.hull ({w} : Set (ℤ → α))
  have _instRingFilt := isRingFiltration_cylinderFiltration (k := k) X
  have _instExh := isExhaustive_cylinderFiltration (k := k) (X := X)
  have hV_fin : Module.Finite k (genSubspace k X) := instModuleFinite_genSubspace k X
  have h1V : (1 : SubshiftConvolutionAlgebra k X) ∈ genSubspace k X := one_mem_genSubspace k X
  have hupper : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (Module.finrank k (cylinderFiltration k X N) : ℝ) ≤ C * (N : ℝ) ^ (2 : ℝ) := by
    refine ⟨9 * C₂, by positivity, fun N hN ↦ ?_⟩
    rw [finrank_cylinderFiltration_hull_singleton, Nat.cast_mul, Real.rpow_two]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hc : (InfiniteWord.biComplexity w (2 * N + 1) : ℝ) ≤ C₂ * (2 * (N : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_mul] using hhigh (2 * N + 1) (by omega)
    have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
    have hsq : (2 * (N : ℝ) + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by nlinarith
    rw [hcast]; nlinarith
  let C_low : ℝ := min (C₁ / 64) (1 / 64)
  have hlower : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      C * (m : ℝ) ^ (2 : ℝ) ≤ (Module.finrank k ↑(genSubspace k X ^ m) : ℝ) := by
    refine ⟨C_low, lt_min (by positivity) (by positivity), fun m hm ↦ ?_⟩
    rw [Real.rpow_two]
    by_cases hm8 : m < 8
    · have h1 : (1 : ℝ) ≤ (Module.finrank k ↑(genSubspace k X ^ m) : ℝ) :=
        Nat.one_le_cast.mpr (Algebra.one_le_finrank_pow hV_fin h1V m)
      have hm_le : (m : ℝ) ≤ 8 := by exact_mod_cast hm8.le
      nlinarith [min_le_right (C₁ / 64) (1 / 64), sq_nonneg (m : ℝ)]
    · let N : ℕ := m / 8
      have _instFinPow : Module.Finite k ↑(genSubspace k X ^ m) := Algebra.finite_pow hV_fin m
      have hfr : (Module.finrank k (cylinderFiltration k X N) : ℝ) ≤
          (Module.finrank k ↑(genSubspace k X ^ m) : ℝ) := Nat.cast_le.mpr <|
        Submodule.finrank_mono ((cylinderFiltration_le_genSubspace_pow k X (by omega)).trans
          (genSubspace_pow_mono k X (by omega)))
      have hcomp := hlow (2 * N + 1) (by omega)
      have hm_le : (m : ℝ) ≤ 8 * ((2 * N + 1 : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : m ≤ 8 * (2 * N + 1))
      rw [finrank_cylinderFiltration_hull_singleton, Nat.cast_mul] at hfr
      have hmin : C_low ≤ C₁ / 64 := min_le_left _ _
      have hsq : (m : ℝ) ^ 2 ≤ 64 * ((2 * N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N + 1), sq_nonneg (m : ℝ)]
  have hgk := Algebra.gkDim_eq_of_filtration (cylinderFiltration k X)
    (fun N ↦ instModuleFinite_cylinderFiltration X N) (genSubspace k X) h1V (by norm_num)
    hupper hlower
  simpa only [X] using hgk.trans (by norm_cast)

end FiltrationAndGK
end Growth

/-! ### 2. Corner compression identity and universal cylinder return -/

section CornerCompression

section GeneralRing
variable {R : Type*} [CommSemiring R] {α : Type*} [TopologicalSpace α] {X : Subshift α ℤ}

/-- Any nonzero evaluation `(k₀, ξ)` of `f ∈ cylinderFiltration R X n` satisfies `k₀.natAbs ≤ n`. -/
theorem natAbs_le_of_mem_cylinderFiltration {n : ℕ} {f : SubshiftConvolutionAlgebra R X}
    (hf : f ∈ cylinderFiltration R X n) {k₀ : ℤ} {ξ : X} (hne : f (k₀, ξ) ≠ 0) :
    k₀.natAbs ≤ n := by
  by_contra h; exact hne (((mem_cylinderFiltration_iff R X).mp hf).1 k₀ ξ (by omega))

/-- Preimage of a cylinder set under `X.restrictShift d` translates the starting index by `d`. -/
theorem preimage_restrictShift_cylinderSet (d p : ℤ) (v : List α) :
    X.restrictShift d ⁻¹' cylinderSet X p v = cylinderSet X (p + d) v := by
  ext x; simp only [mem_preimage, mem_cylinderSet_iff, Subshift.coe_restrictShift, shift_apply]
  exact forall_congr' fun j ↦ by rw [show d + (p + (j : ℤ)) = p + d + (j : ℤ) by ring]

/-- `cylinderIndicator R X q a v` belongs to `cylinderFiltration R X N` whenever `|q| ≤ N` and
`[a, a + |v|) ⊆ [-N, N]`. -/
theorem cylinderIndicator_mem_cylinderFiltration [DiscreteTopology α] {N : ℕ} {q a : ℤ}
    {v : List α} (hq : q.natAbs ≤ N) (ha : -(N : ℤ) ≤ a) (hb : a + (v.length : ℤ) ≤ (N : ℤ) + 1) :
    cylinderIndicator R X q a v ∈ cylinderFiltration R X N := by
  rw [mem_cylinderFiltration_iff]
  refine ⟨fun m _ hm ↦ by simp [show m ≠ q by omega], fun m x y hxy ↦ ?_⟩
  by_cases hm : m = q
  · subst hm
    have hiff : x ∈ cylinderSet X a v ↔ y ∈ cylinderSet X a v := by
      simp only [mem_cylinderSet_iff]
      exact forall_congr' fun j ↦ by rw [hxy (a + (j : ℤ)) (by have := j.2; omega)]
    by_cases hx : x ∈ cylinderSet X a v
    · simp [hx, hiff.mp hx]
    · simp [hx, show y ∉ cylinderSet X a v from fun hy ↦ hx (hiff.mpr hy)]
  · simp [hm]

/-- Preimage slice indicators of cylinders on `[-M, M]` shifted by `|k₀| ≤ n` lie in `W_{M + n}`. -/
theorem sliceIndicator_preimage_mem_cylinderFiltration [DiscreteTopology α] {M n : ℕ} {p k₀ : ℤ}
    {v : List α} (hp : -(M : ℤ) ≤ p) (hpv : p + (v.length : ℤ) ≤ (M : ℤ) + 1)
    (hk₀ : k₀.natAbs ≤ n) :
    sliceIndicator R X (-k₀) (X.restrictShift (-k₀) ⁻¹' cylinderSet X p v)
        ((isClopen_cylinderSet X p v).preimage (X.continuous_restrictShift (-k₀))) ∈
      cylinderFiltration R X (M + n) := by
  have heq : sliceIndicator R X (-k₀) (X.restrictShift (-k₀) ⁻¹' cylinderSet X p v)
      ((isClopen_cylinderSet X p v).preimage (X.continuous_restrictShift (-k₀))) =
      cylinderIndicator R X (-k₀) (p + (-k₀)) v := by
    ext ⟨m, x⟩
    simp only [sliceIndicator_apply, cylinderIndicator_apply, preimage_restrictShift_cylinderSet]
  rw [heq]; exact cylinderIndicator_mem_cylinderFiltration (by omega) (by omega) (by omega)

/-- **Corner compression identity**: compressing `f ∈ W_n` by a clopen set `W` on which
coordinates in `[-n, n]` match `ξ` and whose shifts by `0 < |d| ≤ 2n` are disjoint from `W`
isolates the scalar multiple `f (k₀, ξ) • 1_{{0} × W}`. -/
theorem corner_compression_eq_smul {n : ℕ} {f : SubshiftConvolutionAlgebra R X}
    (hf : f ∈ cylinderFiltration R X n) {k₀ : ℤ} (hk₀ : k₀.natAbs ≤ n) {ξ : X}
    {W : Set X} (hW : IsClopen W)
    (hW_agree : ∀ x ∈ W, ∀ i : ℤ, i.natAbs ≤ n → x.1 i = ξ.1 i)
    (hW_disj : ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ 2 * n → Disjoint W (X.restrictShift d ⁻¹' W)) :
    sliceIndicator R X (-k₀) (X.restrictShift (-k₀) ⁻¹' W)
        (hW.preimage (X.continuous_restrictShift (-k₀))) * f *
      sliceIndicator R X 0 W hW = f (k₀, ξ) • sliceIndicator R X 0 W hW := by
  ext ⟨m, x⟩
  rw [mul_assoc, mul_apply_eq_sum (supportSlice_sliceIndicator_subset R X (-k₀) _ _),
    Finset.sum_singleton, mul_apply_eq_sum_right (supportSlice_sliceIndicator_subset R X 0 W hW),
    Finset.sum_singleton]
  simp only [sliceIndicator_apply, ↓reduceIte, sub_neg_eq_add, sub_zero,
    Subshift.restrictShift_zero, smul_apply]
  have hshift : X.restrictShift (-k₀) (X.restrictShift (m + k₀) x) = X.restrictShift m x := by
    rw [← Subshift.restrictShift_add, show m + k₀ + -k₀ = m by ring]
  by_cases hxW : x ∈ W
  · simp only [Set.indicator_of_mem hxW, mul_one]
    by_cases hm : m = 0
    · subst hm
      have hx_pre : X.restrictShift k₀ x ∈ X.restrictShift (-k₀) ⁻¹' W := by
        rwa [mem_preimage, ← Subshift.restrictShift_add, add_neg_cancel,
          Subshift.restrictShift_zero]
      simp only [zero_add, ↓reduceIte, Set.indicator_of_mem hx_pre, one_mul, smul_eq_mul, mul_one]
      exact ((mem_cylinderFiltration_iff R X).mp hf).2 k₀ x ξ (hW_agree x hxW)
    · simp only [hm, ↓reduceIte, smul_zero]
      by_cases hmk : n < (m + k₀).natAbs
      · rw [((mem_cylinderFiltration_iff R X).mp hf).1 (m + k₀) x hmk, mul_zero]
      · have hnot : X.restrictShift (m + k₀) x ∉ X.restrictShift (-k₀) ⁻¹' W := by
          rw [mem_preimage, hshift]; exact Set.disjoint_left.mp (hW_disj m hm (by omega)) hxW
        rw [Set.indicator_of_notMem hnot, zero_mul]
  · simp [Set.indicator_of_notMem hxW]

private lemma sum_cylinderIndicator_fin [DiscreteTopology α] (K : ℕ)
    [Fintype (Fin K → α)] : ∑ u : Fin K → α, cylinderIndicator R X 0 0 (List.ofFn u) = 1 := by
  ext ⟨m, x⟩; rw [sum_apply, one_apply]
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte, cylinderIndicator_apply]
    let u₀ : Fin K → α := fun j ↦ x.1 (j : ℤ)
    rw [Finset.sum_eq_single u₀]
    · exact Set.indicator_of_mem ((mem_cylinderSet_iff X).mpr fun j ↦ by simp [u₀]) _
    · exact fun u _ hne ↦ Set.indicator_of_notMem (fun hx ↦ hne (funext fun j ↦ by
        simpa using ((mem_cylinderSet_iff X).mp hx ⟨j.1, by simp [j.2]⟩).symm)) _
    · exact fun h ↦ (h (Finset.mem_univ u₀)).elim
  · simp [hm]

/-- **Universal cylinder return**: in `X = Subshift.hull {w}`, if every length-`K` window of `w`
contains `v`, then `1 ∈ W_{K + |p|} · span_R {cylinderIndicator 0 p v} · W_{K + |p|}`. -/
theorem one_mem_cylinderFiltration_mul_cylinderIndicator_of_universal [Finite α]
    [DiscreteTopology α] {w : ℤ → α} {v : List α} {K : ℕ} (p : ℤ)
    (huniv : ∀ j : ℤ, ∃ i : ℤ,
      j ≤ i ∧ i + (v.length : ℤ) ≤ j + (K : ℤ) ∧ InfiniteWord.biSlice w i v.length = v) :
    (1 : SubshiftConvolutionAlgebra R (Subshift.hull ({w} : Set (ℤ → α)))) ∈
      cylinderFiltration R (Subshift.hull ({w} : Set (ℤ → α))) (K + p.natAbs) *
        Submodule.span R {cylinderIndicator R (Subshift.hull ({w} : Set (ℤ → α))) 0 p v} *
        cylinderFiltration R (Subshift.hull ({w} : Set (ℤ → α))) (K + p.natAbs) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let X := Subshift.hull ({w} : Set (ℤ → α))
  rw [← sum_cylinderIndicator_fin (R := R) (X := X) K]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  by_cases hne : (cylinderSet X 0 (List.ofFn u)).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨j, hj⟩ := (mem_hull_singleton_iff_biSlice.mp x.2) 0 K
    obtain ⟨i, hji, hiv, hiv_eq⟩ := huniv j
    let t : ℕ := (i - j).toNat
    have hsub : cylinderSet X 0 (List.ofFn u) ⊆ cylinderSet X (t : ℤ) v :=
      fun y hy ↦ (mem_cylinderSet_iff X).mpr fun r ↦ by
        have hrK : t + r.1 < K := by omega
        have hcoord : ∀ z ∈ cylinderSet X 0 (List.ofFn u),
            z.1 ((t : ℤ) + (r.1 : ℤ)) = u ⟨t + r.1, hrK⟩ := fun z hz ↦ by
          simpa [show (0 : ℤ) + ((t + r.1 : ℕ) : ℤ) = (t : ℤ) + (r.1 : ℤ) by omega] using
            (mem_cylinderSet_iff X).mp hz ⟨t + r.1, by simp [hrK]⟩
        have hwx := biSlice_get_eq hj hrK (by simp [hrK])
        rw [InfiniteWord.getElem_biSlice, zero_add, Nat.cast_add] at hwx
        rw [hcoord y hy, ← hcoord x hx, ← hwx, Fin.getElem_fin, ← biSlice_get_eq hiv_eq r.2 r.2]
        congr 1; omega
    let d : ℤ := (t : ℤ) - p
    have hd_le : d.natAbs ≤ K + p.natAbs := by
      have := Int.natAbs_sub_le (t : ℤ) p; rw [Int.natAbs_natCast] at this; omega
    have hprod : shiftPow R X (-d) * cylinderIndicator R X 0 p v *
        cylinderIndicator R X d 0 (List.ofFn u) = cylinderIndicator R X 0 0 (List.ofFn u) := by
      rw [cylinderIndicator_def, shiftPow_mul_sliceIndicator, add_zero, cylinderIndicator_def,
        sliceIndicator_mul_sliceIndicator, neg_add_cancel]
      have hset : cylinderSet X 0 (List.ofFn u) ∩ X.restrictShift d ⁻¹' cylinderSet X p v =
          cylinderSet X 0 (List.ofFn u) := by
        rw [preimage_restrictShift_cylinderSet, show p + d = (t : ℤ) by omega]
        exact Set.inter_eq_left.mpr hsub
      ext ⟨m, y⟩; simp [cylinderIndicator_apply, hset]
    rw [← hprod]
    exact Submodule.mul_mem_mul
      (Submodule.mul_mem_mul
        ((mem_cylinderFiltration_iff R X).mpr
          ⟨fun m _ hm ↦ by simp [show m ≠ -d by omega], fun _ _ _ _ ↦ by simp [shiftPow_apply]⟩)
        (Submodule.subset_span rfl))
      (cylinderIndicator_mem_cylinderFiltration hd_le (by omega) (by rw [List.length_ofFn]; omega))
  · have hemp : cylinderSet X 0 (List.ofFn u) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [show cylinderIndicator R X 0 0 (List.ofFn u) = 0 by ext ⟨m, y⟩; simp [hemp]]
    exact Submodule.zero_mem _

end GeneralRing

section FieldCorner
variable {k : Type*} [Field k] {α : Type*} [TopologicalSpace α] {X : Subshift α ℤ}

private lemma submodule_mul_mono {A : Type*} [Ring A] [Algebra k A]
    {M₁ M₂ N₁ N₂ : Submodule k A} (h₁ : M₁ ≤ N₁) (h₂ : M₂ ≤ N₂) : M₁ * M₂ ≤ N₁ * N₂ :=
  Submodule.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul (h₁ hx) (h₂ hy)

/-- Quantitative return bound via corner compression: if a cylinder indicator on `[-M, M]`
compresses `f ∈ W_n` onto a nonzero scalar multiple and generates `1` via `W_{L₁}` and `W_{L₂}`,
then `1 ∈ V ^ (8 * N₀) · span_k {f} · V ^ (8 * N₀)` whenever `N₀ ≥ max 1 (L₁ + M + n, M + L₂)`. -/
theorem one_mem_genSubspace_pow_of_corner [Finite α] [DiscreteTopology α]
    {n M L₁ L₂ N₀ : ℕ} {f : SubshiftConvolutionAlgebra k X}
    (hf : f ∈ cylinderFiltration k X n) {k₀ : ℤ} {ξ : X} (hf0 : f (k₀, ξ) ≠ 0)
    {p : ℤ} {v : List α} (hp : -(M : ℤ) ≤ p) (hpv : p + (v.length : ℤ) ≤ (M : ℤ) + 1)
    (hW_agree : ∀ x ∈ cylinderSet X p v, ∀ i : ℤ, i.natAbs ≤ n → x.1 i = ξ.1 i)
    (hW_disj : ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ 2 * n →
      Disjoint (cylinderSet X p v) (X.restrictShift d ⁻¹' cylinderSet X p v))
    (h1 : (1 : SubshiftConvolutionAlgebra k X) ∈
      cylinderFiltration k X L₁ * Submodule.span k {cylinderIndicator k X 0 p v} *
        cylinderFiltration k X L₂)
    (hN₀ : 1 ≤ N₀) (hL₁ : L₁ + M + n ≤ N₀) (hL₂ : M + L₂ ≤ N₀) :
    Algebra.OneMemTwoSidedSpan k (genSubspace k X) (8 * N₀) f := by
  have hk₀ : k₀.natAbs ≤ n := natAbs_le_of_mem_cylinderFiltration hf hf0
  let L := sliceIndicator k X (-k₀) (X.restrictShift (-k₀) ⁻¹' cylinderSet X p v)
    ((isClopen_cylinderSet X p v).preimage (X.continuous_restrictShift (-k₀)))
  let P := cylinderIndicator k X 0 p v
  have hcomp : L * f * P = f (k₀, ξ) • P := by
    simpa only [P, cylinderIndicator_def] using
      corner_compression_eq_smul hf hk₀ (isClopen_cylinderSet X p v) hW_agree hW_disj
  have hP_in : P ∈ cylinderFiltration k X (M + n) * Submodule.span k {f} *
      cylinderFiltration k X M := by
    rw [show P = ((f (k₀, ξ))⁻¹ • L) * f * P by
      rw [smul_mul_assoc, smul_mul_assoc, hcomp, smul_smul, inv_mul_cancel₀ hf0, one_smul]]
    exact Submodule.mul_mem_mul
      (Submodule.mul_mem_mul ((cylinderFiltration k X (M + n)).smul_mem _
          (sliceIndicator_preimage_mem_cylinderFiltration hp hpv hk₀))
        (Submodule.subset_span rfl))
      (cylinderIndicator_mem_cylinderFiltration (by simp) hp hpv)
  have hstep1 := submodule_mul_mono (submodule_mul_mono le_rfl
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hP_in))) le_rfl h1
  rw [show cylinderFiltration k X L₁ *
      (cylinderFiltration k X (M + n) * Submodule.span k {f} * cylinderFiltration k X M) *
      cylinderFiltration k X L₂ =
      (cylinderFiltration k X L₁ * cylinderFiltration k X (M + n)) * Submodule.span k {f} *
      (cylinderFiltration k X M * cylinderFiltration k X L₂) by simp only [mul_assoc]] at hstep1
  have h1_filt : (1 : SubshiftConvolutionAlgebra k X) ∈
      cylinderFiltration k X N₀ * Submodule.span k {f} * cylinderFiltration k X N₀ :=
    submodule_mul_mono
      (submodule_mul_mono ((cylinderFiltration_mul_le k X L₁ (M + n)).trans
        (cylinderFiltration_mono k X (by omega))) le_rfl)
      ((cylinderFiltration_mul_le k X M L₂).trans (cylinderFiltration_mono k X hL₂)) hstep1
  have hWN := cylinderFiltration_le_genSubspace_pow k X hN₀
  exact Algebra.oneMemTwoSidedSpan_iff.mpr
    (submodule_mul_mono (submodule_mul_mono hWN le_rfl) hWN h1_filt)

end FieldCorner
end CornerCompression

/-! ### 3. Aperiodicity, finite return, and simplicity -/

section Simplicity

/-- A `ℤ`-subshift `X` is aperiodic (free) if no configuration in `X` has a nonzero period. -/
def IsAperiodicSubshift {α : Type*} [TopologicalSpace α] (X : Subshift α ℤ) : Prop :=
  ∀ x : X, ∀ d : ℤ, d ≠ 0 → X.restrictShift d x ≠ x

/-- Definitional unfolding of `IsAperiodicSubshift`. -/
theorem isAperiodicSubshift_def {α : Type*} [TopologicalSpace α] (X : Subshift α ℤ) :
    IsAperiodicSubshift X = (∀ x : X, ∀ d : ℤ, d ≠ 0 → X.restrictShift d x ≠ x) := by rfl

@[grind =]
theorem isAperiodicSubshift_iff {α : Type*} [TopologicalSpace α] {X : Subshift α ℤ} :
    IsAperiodicSubshift X ↔ ∀ x : X, ∀ d : ℤ, d ≠ 0 → X.restrictShift d x ≠ x := Iff.rfl

private lemma mem_centralCylinder_iff {α : Type*} [TopologicalSpace α] {X : Subshift α ℤ}
    {M : ℕ} {x y : X} :
    y ∈ cylinderSet X (-(M : ℤ)) (InfiniteWord.biSlice x.1 (-(M : ℤ)) (2 * M + 1)) ↔
      ∀ i : ℤ, i.natAbs ≤ M → y.1 i = x.1 i := by
  rw [mem_cylinderSet_iff]
  refine ⟨fun h i hi ↦ ?_, fun h j ↦ ?_⟩
  · let k : ℕ := (i + (M : ℤ)).toNat
    have hspec := h ⟨k, by rw [InfiniteWord.length_biSlice]; omega⟩
    rw [Fin.getElem_fin, InfiniteWord.getElem_biSlice] at hspec
    rwa [show -(M : ℤ) + (k : ℤ) = i by omega] at hspec
  · have hj : j.1 < 2 * M + 1 := by simpa [InfiniteWord.length_biSlice] using j.2
    rw [Fin.getElem_fin, InfiniteWord.getElem_biSlice]; exact h (-(M : ℤ) + (j.1 : ℤ)) (by omega)

/-- **Compactness separation lemma**: in any compact aperiodic `ℤ`-subshift over a discrete
alphabet, for every `n : ℕ` there exists `M ≥ n` such that every `[-M, M]`-cylinder is disjoint
from its translates by `0 < |d| ≤ 2n`. -/
theorem exists_uniform_disjoint_radius_of_isAperiodicSubshift {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {X : Subshift α ℤ} [CompactSpace X] (hX : IsAperiodicSubshift X) (n : ℕ) :
    ∃ M : ℕ, n ≤ M ∧ ∀ x : X, ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ 2 * n →
      Disjoint
        (cylinderSet X (-(M : ℤ)) (InfiniteWord.biSlice x.1 (-(M : ℤ)) (2 * M + 1)))
        (X.restrictShift d ⁻¹'
          cylinderSet X (-(M : ℤ)) (InfiniteWord.biSlice x.1 (-(M : ℤ)) (2 * M + 1))) := by
  classical
  have hdiff : ∀ (x : X) (d : ℤ), d ≠ 0 → ∃ i : ℤ, x.1 (d + i) ≠ x.1 i := fun x d hd ↦ by
    by_contra h; push Not at h; exact hX x d hd (Subtype.ext (funext h))
  let rad : X → ℤ → ℕ := fun x d ↦
    if hd : d ≠ 0 then max (hdiff x d hd).choose.natAbs (d + (hdiff x d hd).choose).natAbs else 0
  let R : X → ℕ := fun x ↦ max n ((Finset.Icc (-2 * (n : ℤ)) (2 * (n : ℤ))).sup (rad x))
  let U : X → Set X := fun x ↦
    cylinderSet X (-(R x : ℤ)) (InfiniteWord.biSlice x.1 (-(R x : ℤ)) (2 * R x + 1))
  have hU_disj : ∀ x : X, ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ 2 * n →
      Disjoint (U x) (X.restrictShift d ⁻¹' U x) := fun x d hd hd2 ↦
    Set.disjoint_left.mpr fun y hy hdy ↦ by
      let i := (hdiff x d hd).choose
      have hrad_eq : rad x d = max i.natAbs (d + i).natAbs := dite_eq_left hd
      have hrad_le : max i.natAbs (d + i).natAbs ≤ R x := hrad_eq ▸
        (Finset.le_sup (f := rad x) (Finset.mem_Icc.mpr (by omega))).trans (le_max_right _ _)
      have h1 := mem_centralCylinder_iff.mp hy (d + i) ((le_max_right _ _).trans hrad_le)
      have h2 := mem_centralCylinder_iff.mp hdy i ((le_max_left _ _).trans hrad_le)
      simp only [Subshift.coe_restrictShift, shift_apply] at h2
      exact (hdiff x d hd).choose_spec (h1.symm.trans h2)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun x ↦ (isClopen_cylinderSet X _ _).isOpen)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_centralCylinder_iff.mpr fun _ _ ↦ rfl⟩)
  let M₀ : ℕ := max n (t.sup R)
  refine ⟨M₀, le_max_left _ _, fun z d hd hd2 ↦ ?_⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht (mem_univ z))
  have hRxM : R x ≤ M₀ := (Finset.le_sup (f := R) hx).trans (le_max_right _ _)
  have hsub : cylinderSet X (-(M₀ : ℤ))
      (InfiniteWord.biSlice z.1 (-(M₀ : ℤ)) (2 * M₀ + 1)) ⊆ U x := fun y hy ↦
    mem_centralCylinder_iff.mpr fun i hi ↦
      (mem_centralCylinder_iff.mp hy i (hi.trans hRxM)).trans (mem_centralCylinder_iff.mp hzx i hi)
  exact (hU_disj x d hd hd2).mono hsub (Set.preimage_mono hsub)

/-- **Finite return for minimal aperiodic subshifts**: if `w : ℤ → α` is uniformly recurrent over
a finite discrete alphabet and `Subshift.hull {w}` is aperiodic, then
`genSubspace k (Subshift.hull {w})` has finite return function. -/
theorem hasFiniteReturn_genSubspace_hull_singleton_of_aperiodic {k : Type*} [Field k]
    {α : Type*} [Finite α] [TopologicalSpace α] [DiscreteTopology α] {w : ℤ → α}
    (hw : InfiniteWord.IsUniformlyRecurrentBiInfinite w)
    (hap : IsAperiodicSubshift (Subshift.hull ({w} : Set (ℤ → α)))) :
    Algebra.HasFiniteReturn k (genSubspace k (Subshift.hull ({w} : Set (ℤ → α)))) := by
  let X := Subshift.hull ({w} : Set (ℤ → α))
  rw [Algebra.hasFiniteReturn_iff]; intro n
  obtain ⟨M, hnM, hMdisj⟩ := exists_uniform_disjoint_radius_of_isAperiodicSubshift hap n
  let K : ℕ := InfiniteWord.biRecurrenceFunction w (2 * M + 1)
  let N₀ : ℕ := max 1 (K + 2 * M + n)
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top (8 * N₀))
    (Algebra.returnFunctionENat_le_coe_of_forall fun f hf hf0 ↦ ?_)
  have hfW : f ∈ cylinderFiltration k X n := genSubspace_pow_le_cylinderFiltration k X n hf
  have hex : ∃ p : ℤ × X, f p ≠ 0 := by by_contra h; push Not at h; exact hf0 (ext h)
  obtain ⟨⟨k₀, ξ⟩, hfk₀⟩ := hex
  let v : List α := InfiniteWord.biSlice ξ.1 (-(M : ℤ)) (2 * M + 1)
  have huniv : ∀ j : ℤ, ∃ i : ℤ,
      j ≤ i ∧ i + (v.length : ℤ) ≤ j + (K : ℤ) ∧ InfiniteWord.biSlice w i v.length = v := by
    simpa only [v, InfiniteWord.length_biSlice] using InfiniteWord.biRecurrenceFunction_spec hw
      (2 * M + 1) v ((mem_hull_singleton_iff_biSlice.mp ξ.2) (-(M : ℤ)) (2 * M + 1))
  have h1 : (1 : SubshiftConvolutionAlgebra k X) ∈
      cylinderFiltration k X (K + M) * Submodule.span k {cylinderIndicator k X 0 (-(M : ℤ)) v} *
        cylinderFiltration k X (K + M) := by
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
      one_mem_cylinderFiltration_mul_cylinderIndicator_of_universal
        (R := k) (w := w) (v := v) (K := K) (-(M : ℤ)) huniv
  exact one_mem_genSubspace_pow_of_corner hfW hfk₀ (le_refl (-(M : ℤ)))
    (by rw [InfiniteWord.length_biSlice]; omega)
    (fun x hx i hi ↦ mem_centralCylinder_iff.mp hx i (hi.trans hnM))
    (hMdisj ξ) h1 (le_max_left 1 _) (by omega) (by omega)

/-- **Simplicity theorem (Nekrashevych / BCFS)**: the convolution algebra of the hull of a
uniformly recurrent bi-infinite word whose subshift hull is aperiodic is a simple ring. -/
theorem isSimpleRing_hull_singleton_of_aperiodic {k : Type*} [Field k]
    {α : Type*} [Finite α] [TopologicalSpace α] [DiscreteTopology α] {w : ℤ → α}
    (hw : InfiniteWord.IsUniformlyRecurrentBiInfinite w)
    (hap : IsAperiodicSubshift (Subshift.hull ({w} : Set (ℤ → α)))) :
    IsSimpleRing (SubshiftConvolutionAlgebra k (Subshift.hull ({w} : Set (ℤ → α)))) :=
  Algebra.isSimpleRing_of_hasFiniteReturn
    (isFGGeneratingSubspace_genSubspace (Subshift.hull ({w} : Set (ℤ → α))))
    (hasFiniteReturn_genSubspace_hull_singleton_of_aperiodic hw hap)

end Simplicity

/-! ### 4. Recurrence–return lower bound -/

section ReturnLowerBound
variable {k : Type*} [Field k] {α : Type*} [Finite α] [TopologicalSpace α] [DiscreteTopology α]

/-- Pointwise recurrence bound from a uniform return radius `r` on `V ^ (8 * n)`:
`Rec_w(n) ≤ 2 * r + n`. -/
theorem biRecurrenceFunction_le_two_mul_add_of_forall_mem {w : ℤ → α} {n r : ℕ}
    (hret : ∀ a ∈ genSubspace k (Subshift.hull ({w} : Set (ℤ → α))) ^ (8 * n), a ≠ 0 →
      Algebra.OneMemTwoSidedSpan k (genSubspace k (Subshift.hull ({w} : Set (ℤ → α)))) r a) :
    InfiniteWord.biRecurrenceFunction w n ≤ 2 * r + n := by
  let X := Subshift.hull ({w} : Set (ℤ → α)); let V := genSubspace k X
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine InfiniteWord.biRecurrenceFunction_le fun u ⟨i₀, hi₀⟩ j ↦ ?_
    have hulen : u.length = n := by rw [← hi₀, InfiniteWord.length_biSlice]
    let a : SubshiftConvolutionAlgebra k X := cylinderIndicator k X 0 0 u
    have haV : a ∈ V ^ (8 * n) := cylinderFiltration_le_genSubspace_pow k X hn
      (cylinderIndicator_mem_cylinderFiltration (by simp) (by omega) (by omega))
    have ha0 : a ≠ 0 := fun hz ↦ by
      let x₀ : X := ⟨shift i₀ w, shift_mem_hull_singleton i₀ w⟩
      have hx₀ : x₀ ∈ cylinderSet X 0 u := (mem_cylinderSet_iff X).mpr fun t ↦ by
        simpa [x₀, shift_apply] using biSlice_get_eq hi₀ (by omega) t.2
      have hval := DFunLike.congr_fun hz (0, x₀); simp [a, hx₀] at hval
    obtain ⟨m, f, g, hfV, _, hsum⟩ :=
      Algebra.oneMemTwoSidedSpan_iff_exists_sum.mp (hret a haV ha0)
    let y : X := ⟨shift (j + (r : ℤ)) w, shift_mem_hull_singleton (j + (r : ℤ)) w⟩
    obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun l : Fin m ↦ (f l * a * g l) (0, y))
      (by simpa using (DFunLike.congr_fun hsum (0, y)).trans_ne one_ne_zero)
    rw [mul_assoc, mul_apply] at hl
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    have hp_le : p.natAbs ≤ r := natAbs_le_of_mem_cylinderFiltration
      (genSubspace_pow_le_cylinderFiltration k X r (hfV l)) (left_ne_zero_of_mul hp)
    have hag_ne := right_ne_zero_of_mul hp
    have hsub_a : a.supportSlice ⊆ {0} := by
      simpa only [a, cylinderIndicator_def] using
        supportSlice_sliceIndicator_subset k X 0 (cylinderSet X 0 u) (isClopen_cylinderSet X 0 u)
    rw [mul_apply_eq_sum hsub_a, Finset.sum_singleton] at hag_ne
    have ha_ne := left_ne_zero_of_mul hag_ne
    have hmem_cyl : X.restrictShift (-p) y ∈ cylinderSet X 0 u := by
      by_contra hnot
      simp only [a, cylinderIndicator_apply, ↓reduceIte, zero_sub, sub_zero] at ha_ne
      exact ha_ne (Set.indicator_of_notMem hnot _)
    refine ⟨j + (r : ℤ) - p, by omega, by omega, List.ext_getElem (by simp [hulen]) fun t ht _ ↦ ?_⟩
    rw [InfiniteWord.length_biSlice] at ht
    have hspec := (mem_cylinderSet_iff X).mp hmem_cyl ⟨t, by omega⟩
    simp only [Subshift.coe_restrictShift, shift_apply, y, InfiniteWord.getElem_biSlice] at hspec ⊢
    rwa [show j + (r : ℤ) - p + (t : ℤ) = j + (r : ℤ) + (-p + (0 + (t : ℤ))) by ring]

/-- Unconditional `ℕ∞`-valued recurrence–return lower bound:
`(Rec_w(n) : ℕ∞) ≤ 2 * Ret_V(8 * n) + n`. -/
theorem biRecurrenceFunction_le_two_mul_returnFunctionENat_add (w : ℤ → α) (n : ℕ) :
    (InfiniteWord.biRecurrenceFunction w n : ℕ∞) ≤
      2 * Algebra.returnFunctionENat k (genSubspace k (Subshift.hull ({w} : Set (ℤ → α))))
        (8 * n) + n := by
  let V := genSubspace k (Subshift.hull ({w} : Set (ℤ → α)))
  by_cases htop : Algebra.returnFunctionENat k V (8 * n) = ⊤
  · rw [htop, ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0), top_add]; exact le_top
  · rw [← Algebra.coe_returnFunctionNat_of_ne_top htop]
    exact_mod_cast biRecurrenceFunction_le_two_mul_add_of_forall_mem
      (Algebra.forall_oneMemTwoSidedSpan_returnFunctionNat htop)

/-- Natural-number recurrence–return lower bound whenever `Ret_V(8 * n) ≠ ⊤`. -/
theorem biRecurrenceFunction_le_two_mul_returnFunctionNat_add {w : ℤ → α} {n : ℕ}
    (hne : Algebra.returnFunctionENat k
      (genSubspace k (Subshift.hull ({w} : Set (ℤ → α)))) (8 * n) ≠ ⊤) :
    InfiniteWord.biRecurrenceFunction w n ≤
      2 * Algebra.returnFunctionNat k
        (genSubspace k (Subshift.hull ({w} : Set (ℤ → α)))) (8 * n) + n :=
  biRecurrenceFunction_le_two_mul_add_of_forall_mem
    (Algebra.forall_oneMemTwoSidedSpan_returnFunctionNat hne)

/-- Asymptotic dominance `Rec_w ⪯ Ret_V + id` under `HasFiniteReturn`. -/
theorem asymptoticDominates_biRecurrenceFunction_returnFunctionNat_add {w : ℤ → α}
    (hfin : Algebra.HasFiniteReturn k (genSubspace k (Subshift.hull ({w} : Set (ℤ → α))))) :
    InfiniteWord.AsymptoticDominates (InfiniteWord.biRecurrenceFunction w)
      (fun n ↦ Algebra.returnFunctionNat k
        (genSubspace k (Subshift.hull ({w} : Set (ℤ → α)))) n + n) :=
  ⟨2, 8, by decide, by decide, Filter.Eventually.of_forall fun n ↦ by
    have hle := biRecurrenceFunction_le_two_mul_returnFunctionNat_add (k := k)
      ((Algebra.hasFiniteReturn_iff.mp hfin) (8 * n))
    dsimp only; omega⟩

omit [Finite α] in
private lemma genSubspace_le_iSup_homogeneous_one (X : Subshift α ℤ) :
    genSubspace k X ≤ ⨆ (i : ℤ) (_ : i.natAbs ≤ 1), homogeneousSubmodule k X i := by
  rw [genSubspace_def]
  exact Submodule.span_le.mpr fun f hf ↦ by
    rcases hf with hf | ⟨a, rfl⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by decide)
          (SetLike.one_mem_graded (homogeneousSubmodule k X)))
      · rw [shiftGen_def]
        exact Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide)
          (shiftPow_mem_homogeneousSubmodule k X 1))
      · rw [shiftInvGen_def]
        exact Submodule.mem_iSup_of_mem (-1) (Submodule.mem_iSup_of_mem (by decide)
          (shiftPow_mem_homogeneousSubmodule k X (-1)))
    · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by decide)
        (symbolGen_mem_homogeneousSubmodule k X a))

/-- Asymptotic dominance `Rec_w ⪯ Ret_V` under `HasFiniteReturn` (via `4 * n ≤ Ret_V(8 * n)`). -/
theorem asymptoticDominates_biRecurrenceFunction_returnFunctionNat {w : ℤ → α}
    (hfin : Algebra.HasFiniteReturn k (genSubspace k (Subshift.hull ({w} : Set (ℤ → α))))) :
    InfiniteWord.AsymptoticDominates (InfiniteWord.biRecurrenceFunction w)
      (Algebra.returnFunctionNat k (genSubspace k (Subshift.hull ({w} : Set (ℤ → α))))) := by
  let X := Subshift.hull ({w} : Set (ℤ → α))
  refine ⟨3, 8, by decide, by decide, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hne := (Algebra.hasFiniteReturn_iff.mp hfin) (8 * n)
  have hle := biRecurrenceFunction_le_two_mul_returnFunctionNat_add (k := k) hne
  have hmem : shiftPow k X ((8 * n : ℕ) : ℤ) ∈ genSubspace k X ^ (8 * n) := by
    simpa only [Int.natAbs_natCast] using shiftPow_mem_genSubspace_pow k X ((8 * n : ℕ) : ℤ)
  have hdeg := Algebra.natAbs_le_two_mul_of_oneMemTwoSidedSpan (homogeneousSubmodule k X)
    (genSubspace_le_iSup_homogeneous_one X)
    (shiftPow_mem_homogeneousSubmodule k X ((8 * n : ℕ) : ℤ))
    (Algebra.forall_oneMemTwoSidedSpan_returnFunctionNat hne _ hmem (shiftPow_ne_zero k X _))
  simp only [Int.natAbs_natCast, mul_one] at hdeg; omega

/-- Specialization of `biRecurrenceFunction_le_two_mul_returnFunctionNat_add` to aperiodic hulls. -/
theorem biRecurrenceFunction_le_two_mul_returnFunctionNat_add_of_aperiodic {w : ℤ → α}
    (hw : InfiniteWord.IsUniformlyRecurrentBiInfinite w)
    (hap : IsAperiodicSubshift (Subshift.hull ({w} : Set (ℤ → α)))) (n : ℕ) :
    InfiniteWord.biRecurrenceFunction w n ≤
      2 * Algebra.returnFunctionNat k
        (genSubspace k (Subshift.hull ({w} : Set (ℤ → α)))) (8 * n) + n :=
  biRecurrenceFunction_le_two_mul_returnFunctionNat_add
    ((Algebra.hasFiniteReturn_iff.mp
      (hasFiniteReturn_genSubspace_hull_singleton_of_aperiodic hw hap)) (8 * n))

/-- Specialization of `asymptoticDominates_biRecurrenceFunction_returnFunctionNat` to aperiodic
subshift hulls. -/
theorem asymptoticDominates_biRecurrenceFunction_returnFunctionNat_of_aperiodic {w : ℤ → α}
    (hw : InfiniteWord.IsUniformlyRecurrentBiInfinite w)
    (hap : IsAperiodicSubshift (Subshift.hull ({w} : Set (ℤ → α)))) :
    InfiniteWord.AsymptoticDominates (InfiniteWord.biRecurrenceFunction w)
      (Algebra.returnFunctionNat k (genSubspace k (Subshift.hull ({w} : Set (ℤ → α))))) :=
  asymptoticDominates_biRecurrenceFunction_returnFunctionNat
    (hasFiniteReturn_genSubspace_hull_singleton_of_aperiodic hw hap)

end ReturnLowerBound

/-! ### 5. Periodic counterexamples -/

section PeriodicCounterexamples

section GeneralPeriodic
variable {k : Type*} [Field k] {α : Type*} [TopologicalSpace α] {X : Subshift α ℤ}

private def sliceSum (f : SubshiftConvolutionAlgebra k X) (x : X) : k :=
  ∑ m ∈ f.supportSlice, f (m, x)

private lemma sliceSum_eq_sum {f : SubshiftConvolutionAlgebra k X} {s : Finset ℤ}
    (hs : f.supportSlice ⊆ s) (x : X) : sliceSum f x = ∑ m ∈ s, f (m, x) :=
  Finset.sum_subset hs fun _ _ hm ↦ apply_eq_zero_of_notMem_supportSlice hm x

private lemma sliceSum_add (f g : SubshiftConvolutionAlgebra k X) (x : X) :
    sliceSum (f + g) x = sliceSum f x + sliceSum g x := by
  rw [sliceSum_eq_sum (supportSlice_add_subset f g), sliceSum_eq_sum Finset.subset_union_left,
    sliceSum_eq_sum Finset.subset_union_right, ← Finset.sum_add_distrib]; rfl

private lemma sliceSum_sum {ι : Type*} (s : Finset ι)
    (f : ι → SubshiftConvolutionAlgebra k X) (x : X) :
    sliceSum (∑ i ∈ s, f i) x = ∑ i ∈ s, sliceSum (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sliceSum]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sliceSum_add, ih]

private lemma mul_shiftPow_sub_one_comm {p : ℕ}
    (hper : ∀ x : X, X.restrictShift (p : ℤ) x = x) (f : SubshiftConvolutionAlgebra k X) :
    (shiftPow k X (p : ℤ) - 1) * f = f * (shiftPow k X (p : ℤ) - 1) := by
  ext ⟨n, x⟩
  simp only [sub_mul, mul_sub, one_mul, mul_one, sub_apply, shiftPow_mul, mul_shiftPow, hper x]

private lemma sliceSum_mul_shiftPow_sub_one {p : ℕ}
    (hper : ∀ x : X, X.restrictShift (p : ℤ) x = x)
    (f : SubshiftConvolutionAlgebra k X) (x : X) :
    sliceSum (f * (shiftPow k X (p : ℤ) - 1)) x = 0 := by
  classical
  have hsub_add := sliceSum_add (f * (shiftPow k X (p : ℤ) - 1)) f x
  rw [show f * (shiftPow k X (p : ℤ) - 1) + f = f * shiftPow k X (p : ℤ) by
    rw [mul_sub, mul_one, sub_add_cancel]] at hsub_add
  have hsub : (f * shiftPow k X (p : ℤ)).supportSlice ⊆ f.supportSlice.image (· + (p : ℤ)) :=
    fun n hn ↦ by
      obtain ⟨y, hy⟩ := mem_supportSlice_iff.mp hn; rw [mul_shiftPow, hper y] at hy
      exact Finset.mem_image.mpr ⟨n - (p : ℤ), mem_supportSlice_iff.mpr ⟨y, hy⟩, sub_add_cancel n _⟩
  have heq : sliceSum (f * shiftPow k X (p : ℤ)) x = sliceSum f x := by
    rw [sliceSum_eq_sum hsub, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_shiftPow, add_sub_cancel_right, hper x]
  linear_combination heq - hsub_add

private lemma shiftPow_sub_one_ne_zero [Nonempty X] {p : ℕ} (hp : 0 < p) :
    shiftPow k X (p : ℤ) - 1 ≠ 0 := fun hz ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty X›; have h := DFunLike.congr_fun hz ((p : ℤ), x₀); simp [hp.ne'] at h

/-- On any nonempty `p`-periodic subshift (`0 < p`), the convolution algebra is not a simple ring
because the central element `shiftPow p - 1` generates a proper nonzero two-sided ideal. -/
theorem not_isSimpleRing_of_periodic [Nonempty X] {p : ℕ} (hp : 0 < p)
    (hper : ∀ x : X, X.restrictShift (p : ℤ) x = x) :
    ¬ IsSimpleRing (SubshiftConvolutionAlgebra k X) := fun _ ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let a : SubshiftConvolutionAlgebra k X := shiftPow k X (p : ℤ) - 1
  let I : TwoSidedIdeal (SubshiftConvolutionAlgebra k X) :=
    TwoSidedIdeal.mk' {f | ∃ h : SubshiftConvolutionAlgebra k X, f = h * a} ⟨0, by simp⟩
      (by rintro _ _ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩; exact ⟨h₁ + h₂, (add_mul h₁ h₂ a).symm⟩)
      (by rintro _ ⟨h, rfl⟩; exact ⟨-h, (neg_mul h a).symm⟩)
      (by rintro g _ ⟨h, rfl⟩; exact ⟨g * h, (mul_assoc g h a).symm⟩)
      (by rintro _ g ⟨h, rfl⟩; exact ⟨h * g, by
        dsimp only [a]; rw [mul_assoc, mul_shiftPow_sub_one_comm hper g, ← mul_assoc]⟩)
  obtain ⟨h, hh⟩ := (TwoSidedIdeal.mem_mk' ..).mp
    (IsSimpleRing.one_mem_of_ne_zero_mem I (shiftPow_sub_one_ne_zero hp)
      ((TwoSidedIdeal.mem_mk' ..).mpr ⟨1, (one_mul a).symm⟩))
  have h1 : sliceSum (1 : SubshiftConvolutionAlgebra k X) x₀ = 1 := by
    rw [sliceSum_eq_sum supportSlice_one_subset]; simp
  exact one_ne_zero <| h1.symm.trans <|
    (congrArg (fun u ↦ sliceSum u x₀) hh).trans (sliceSum_mul_shiftPow_sub_one hper h x₀)

/-- On any nonempty `p`-periodic subshift (`0 < p`), `returnFunctionENat k (genSubspace k X) n = ⊤`
for every `n ≥ p`. -/
theorem returnFunctionENat_eq_top_of_periodic [DiscreteTopology α] [Nonempty X] {p n : ℕ}
    (hp : 0 < p) (hpn : p ≤ n) (hper : ∀ x : X, X.restrictShift (p : ℤ) x = x) :
    Algebra.returnFunctionENat k (genSubspace k X) n = ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let a : SubshiftConvolutionAlgebra k X := shiftPow k X (p : ℤ) - 1
  have h1V : (1 : SubshiftConvolutionAlgebra k X) ∈ genSubspace k X ^ n := by
    simpa only [one_pow] using
      Submodule.pow_mem_pow (genSubspace k X) (one_mem_genSubspace k X) n
  have haV : a ∈ genSubspace k X ^ n := (genSubspace k X ^ n).sub_mem
    (genSubspace_pow_mono k X (by simpa using hpn) (shiftPow_mem_genSubspace_pow k X (p : ℤ))) h1V
  refine Algebra.returnFunctionENat_eq_top_iff.mpr
    fun r ↦ ⟨a, haV, shiftPow_sub_one_ne_zero hp, fun hret ↦ ?_⟩
  obtain ⟨m, f, g, -, -, hsum⟩ := Algebra.oneMemTwoSidedSpan_iff_exists_sum.mp hret
  have h1 : sliceSum (1 : SubshiftConvolutionAlgebra k X) x₀ = 1 := by
    rw [sliceSum_eq_sum supportSlice_one_subset]; simp
  refine one_ne_zero (h1.symm.trans ?_); rw [← hsum, sliceSum_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    dsimp only [a]; rw [mul_assoc, mul_shiftPow_sub_one_comm hper (g i), ← mul_assoc]
    exact sliceSum_mul_shiftPow_sub_one hper (f i * g i) x₀

private lemma restrictShift_eq_self_of_periodic [DiscreteTopology α] {w : ℤ → α} {p : ℕ}
    (hper : ∀ i : ℤ, w (i + (p : ℤ)) = w i) (x : Subshift.hull ({w} : Set (ℤ → α))) :
    (Subshift.hull ({w} : Set (ℤ → α))).restrictShift (p : ℤ) x = x := by
  refine Subtype.ext (funext fun i ↦ ?_)
  obtain ⟨j, hj⟩ := (mem_hull_singleton_iff_biSlice.mp x.2) i (p + 1)
  have h0 := biSlice_get_eq hj (Nat.zero_lt_succ p) (by simp)
  have hp := biSlice_get_eq hj (Nat.lt_succ_self p) (by simp)
  simp only [InfiniteWord.getElem_biSlice, Nat.cast_zero, add_zero] at h0 hp
  simp only [Subshift.coe_restrictShift, shift_apply]
  rw [show (p : ℤ) + i = i + (p : ℤ) by ring, ← hp, hper j, h0]

end GeneralPeriodic

section ConcreteCounterexamples
variable (k : Type*) [Field k]

/-- Period-1 counterexample: the convolution algebra of `Subshift.hull {fun _ ↦ false}` is not a
simple ring. -/
theorem not_isSimpleRing_constantFalse :
    ¬ IsSimpleRing (SubshiftConvolutionAlgebra k
      (Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool)))) :=
  not_isSimpleRing_of_periodic (p := 1) Nat.zero_lt_one
    (restrictShift_eq_self_of_periodic fun _ ↦ rfl)

/-- On `Subshift.hull {fun _ ↦ false}`, `returnFunctionENat` equals `⊤` for every `n ≥ 1`. -/
theorem returnFunctionENat_constantFalse_eq_top {n : ℕ} (hn : 1 ≤ n) :
    Algebra.returnFunctionENat k
      (genSubspace k (Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool)))) n = ⊤ :=
  returnFunctionENat_eq_top_of_periodic Nat.zero_lt_one hn
    (restrictShift_eq_self_of_periodic fun _ ↦ rfl)

/-- `genSubspace` on `Subshift.hull {fun _ ↦ false}` does not have finite return. -/
theorem not_hasFiniteReturn_constantFalse :
    ¬ Algebra.HasFiniteReturn k
      (genSubspace k (Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool)))) :=
  fun h ↦ (Algebra.hasFiniteReturn_iff.mp h) 1 (returnFunctionENat_constantFalse_eq_top k le_rfl)

/-- Negative witness for `IsAperiodicSubshift`: `constantSubshift false` is not aperiodic. -/
theorem not_isAperiodicSubshift_constantFalse : ¬ IsAperiodicSubshift (constantSubshift false) :=
  fun h ↦ h ⟨fun _ ↦ false, mem_constantSubshift_iff.mpr rfl⟩ 1 one_ne_zero (Subtype.ext rfl)

/-- Period-2 counterexample: the convolution algebra of the uniformly recurrent period-2
alternating word is not a simple ring. -/
theorem not_isSimpleRing_alternating :
    ¬ IsSimpleRing (SubshiftConvolutionAlgebra k
      (Subshift.hull ({fun i : ℤ ↦ decide (i % 2 = 0)} : Set (ℤ → Bool)))) :=
  not_isSimpleRing_of_periodic (p := 2) (by decide)
    (restrictShift_eq_self_of_periodic fun i ↦ by simp)

/-- On the period-2 alternating word hull, `returnFunctionENat` equals `⊤` for every `n ≥ 2`. -/
theorem returnFunctionENat_alternating_eq_top {n : ℕ} (hn : 2 ≤ n) :
    Algebra.returnFunctionENat k
      (genSubspace k (Subshift.hull ({fun i : ℤ ↦ decide (i % 2 = 0)} : Set (ℤ → Bool)))) n =
      ⊤ :=
  returnFunctionENat_eq_top_of_periodic (p := 2) (by decide) hn
    (restrictShift_eq_self_of_periodic fun i ↦ by simp)

/-- `genSubspace` on the period-2 alternating word hull does not have finite return. -/
theorem not_hasFiniteReturn_alternating :
    ¬ Algebra.HasFiniteReturn k
      (genSubspace k (Subshift.hull ({fun i : ℤ ↦ decide (i % 2 = 0)} : Set (ℤ → Bool)))) :=
  fun h ↦ (Algebra.hasFiniteReturn_iff.mp h) 2 (returnFunctionENat_alternating_eq_top k le_rfl)

/-- Sharpness counterexample for the `ℕ`-valued recurrence–return lower bound: on the uniformly
recurrent period-2 alternating word, `returnFunctionNat` truncates `⊤` to `0`, refuting
`Rec_w(n) ≤ 2 * Ret_V(8 * n) + n` for every `n ≥ 1`. -/
theorem not_two_mul_returnFunctionNat_add_ge_alternating {n : ℕ} (hn : 1 ≤ n) :
    ¬ (InfiniteWord.biRecurrenceFunction (fun i : ℤ ↦ decide (i % 2 = 0)) n ≤
      2 * Algebra.returnFunctionNat k
        (genSubspace k (Subshift.hull ({fun i : ℤ ↦ decide (i % 2 = 0)} : Set (ℤ → Bool))))
        (8 * n) + n) := by
  rw [Algebra.returnFunctionNat_def, returnFunctionENat_alternating_eq_top k (by omega),
    InfiniteWord.biRecurrenceFunction_alternating hn]; simp

end ConcreteCounterexamples
end PeriodicCounterexamples

/-! ### 6. Active Sturmian witness (aperiodicity, simplicity, finite return, and GK-dimension 2) -/

section SturmianWitness

private lemma slope_bounds : 0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 :=
  ⟨by linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)],
   by linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]⟩

private lemma irrational_slope : Irrational (Real.sqrt 2 - 1) := by
  simpa using irrational_sqrt_two.sub_intCast 1

private lemma fract_linear_comb (a b : ℝ) (m : ℤ) :
    Int.fract (a + (m : ℝ) * b) = Int.fract (Int.fract a + (m : ℝ) * Int.fract b) := by
  have h1 := Int.fract_add_floor a; have h2 := congrArg ((m : ℝ) * ·) (Int.fract_add_floor b)
  rw [show a + (m : ℝ) * b = (Int.fract a + (m : ℝ) * Int.fract b) +
      ((⌊a⌋ + m * ⌊b⌋ : ℤ) : ℝ) by push_cast; linarith, Int.fract_add_intCast]

/-- Lower mechanical Sturmian bi-infinite word of slope `√2 - 1`. -/
def sturmianSqrtTwo (i : ℤ) : Bool :=
  decide (⌊((i + 1 : ℤ) : ℝ) * (Real.sqrt 2 - 1)⌋ ≠ ⌊(i : ℝ) * (Real.sqrt 2 - 1)⌋)

/-- Definitional unfolding of `sturmianSqrtTwo`. -/
theorem sturmianSqrtTwo_def (i : ℤ) :
    sturmianSqrtTwo i = decide (⌊((i + 1 : ℤ) : ℝ) * (Real.sqrt 2 - 1)⌋ ≠
      ⌊(i : ℝ) * (Real.sqrt 2 - 1)⌋) := by rfl

private lemma sum_sturmianSqrtTwo_eq (j : ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, (if sturmianSqrtTwo (j + (t : ℤ)) then (1 : ℤ) else 0) =
      ⌊((j + (n : ℤ) : ℤ) : ℝ) * (Real.sqrt 2 - 1)⌋ - ⌊(j : ℝ) * (Real.sqrt 2 - 1)⌋ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show (j + ((n + 1 : ℕ) : ℤ) : ℤ) = j + (n : ℤ) + 1 by omega]
    set m : ℤ := j + (n : ℤ); have ⟨hpos, hlt⟩ := slope_bounds
    have hle : ⌊(m : ℝ) * (Real.sqrt 2 - 1)⌋ ≤ ⌊((m + 1 : ℤ) : ℝ) * (Real.sqrt 2 - 1)⌋ :=
      Int.floor_mono (by push_cast; linarith)
    have hle1 : ⌊((m + 1 : ℤ) : ℝ) * (Real.sqrt 2 - 1)⌋ ≤ ⌊(m : ℝ) * (Real.sqrt 2 - 1)⌋ + 1 := by
      simpa [Int.floor_add_one] using Int.floor_mono
        (by push_cast; linarith : ((m + 1 : ℤ) : ℝ) * (Real.sqrt 2 - 1) ≤
          (m : ℝ) * (Real.sqrt 2 - 1) + 1)
    rw [sturmianSqrtTwo]
    by_cases h : ⌊((m + 1 : ℤ) : ℝ) * (Real.sqrt 2 - 1)⌋ = ⌊(m : ℝ) * (Real.sqrt 2 - 1)⌋
    · rw [h]; simp
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte]; omega

private lemma sturmianSqrtTwo_eq_true_iff (m : ℤ) :
    sturmianSqrtTwo m = true ↔ 1 - (Real.sqrt 2 - 1) ≤ Int.fract ((m : ℝ) * (Real.sqrt 2 - 1)) := by
  rw [sturmianSqrtTwo, decide_eq_true_eq]
  set α := Real.sqrt 2 - 1; have ⟨hpos, hlt⟩ := slope_bounds
  have hfl := Int.fract_add_floor ((m : ℝ) * α)
  have hf0 := Int.fract_nonneg ((m : ℝ) * α); have hf1 := Int.fract_lt_one ((m : ℝ) * α)
  rw [show ((m + 1 : ℤ) : ℝ) * α = (Int.fract ((m : ℝ) * α) + α) + (⌊(m : ℝ) * α⌋ : ℝ) by
      push_cast; linarith, Int.floor_add_intCast]
  by_cases hge : 1 - α ≤ Int.fract ((m : ℝ) * α)
  · rw [show ⌊Int.fract ((m : ℝ) * α) + α⌋ = (1 : ℤ) from
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩]; simp [hge]
  · rw [Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩]; simp [hge]

/-- Positive witness for `IsAperiodicSubshift`: `Subshift.hull {sturmianSqrtTwo}` is aperiodic. -/
theorem isAperiodicSubshift_hull_sturmianSqrtTwo :
    IsAperiodicSubshift (Subshift.hull ({sturmianSqrtTwo} : Set (ℤ → Bool))) := by
  set α := Real.sqrt 2 - 1; intro x d hd hfix
  let p : ℕ := d.natAbs; have hp0 : 0 < p := Int.natAbs_pos.mpr hd
  have hper : ∀ i : ℤ, x.1 (i + (p : ℤ)) = x.1 i := fun i ↦ by
    have hfix' : ∀ j : ℤ, x.1 (d + j) = x.1 j := fun j ↦ congrFun (congrArg Subtype.val hfix) j
    rcases le_or_gt 0 d with hd0 | hd0
    · rw [show (p : ℤ) = d by omega, add_comm]; exact hfix' i
    · rw [show (p : ℤ) = -d by omega, show i + -d = i - d by ring]
      simpa [show d + (i - d) = i by ring] using (hfix' (i - d)).symm
  let c : ℤ := ∑ t ∈ Finset.range p, (if x.1 (t : ℤ) then (1 : ℤ) else 0)
  have hstep : ∀ q t : ℕ, x.1 ((q * p + t : ℕ) : ℤ) = x.1 (t : ℤ) := fun q t ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, show ((q * p + p + t : ℕ) : ℤ) = ((q * p + t : ℕ) : ℤ) + (p : ℤ) by omega,
        hper, ih]
  have hmul_sum : ∀ m : ℕ,
      ∑ t ∈ Finset.range (m * p), (if x.1 (t : ℤ) then (1 : ℤ) else 0) = (m : ℤ) * c := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_congr rfl fun t _ ↦ by rw [hstep m t]]
      push_cast; ring
  have hne : (c : ℝ) - (p : ℝ) * α ≠ 0 := fun h0 ↦ irrational_slope ⟨(c : ℚ) / (p : ℚ), by
    push_cast; exact (div_eq_iff (Nat.cast_ne_zero.mpr hp0.ne')).mpr (by linarith)⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / |(c : ℝ) - (p : ℝ) * α|)
  obtain ⟨j, hj⟩ := (mem_hull_singleton_iff_biSlice.mp x.2) 0 (m * p)
  have hsum_eq : (m : ℤ) * c =
      ⌊((j + ((m * p : ℕ) : ℤ) : ℤ) : ℝ) * α⌋ - ⌊(j : ℝ) * α⌋ := by
    rw [← hmul_sum m, ← sum_sturmianSqrtTwo_eq]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hlt := Finset.mem_range.mp ht; have hv := biSlice_get_eq hj hlt (by simp [hlt])
    rw [InfiniteWord.getElem_biSlice, zero_add] at hv; rw [hv]
  have hcast : ((m : ℤ) * c : ℝ) =
      (⌊((j + ((m * p : ℕ) : ℤ) : ℤ) : ℝ) * α⌋ : ℝ) - (⌊(j : ℝ) * α⌋ : ℝ) := by
    exact_mod_cast hsum_eq
  have habs : |(m : ℝ) * ((c : ℝ) - (p : ℝ) * α)| < 1 := by
    have h1 := Int.floor_le (((j + ((m * p : ℕ) : ℤ) : ℤ) : ℝ) * α)
    have h2 := Int.lt_floor_add_one (((j + ((m * p : ℕ) : ℤ) : ℤ) : ℝ) * α)
    have h3 := Int.floor_le ((j : ℝ) * α); have h4 := Int.lt_floor_add_one ((j : ℝ) * α)
    rw [abs_lt]; push_cast at hcast h1 h2 h3 h4; constructor <;> linarith
  have hgt : 1 < |(m : ℝ) * ((c : ℝ) - (p : ℝ) * α)| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]; exact (div_lt_iff₀ (abs_pos.mpr hne)).mp hm
  linarith

private lemma exists_small_fract_step {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℤ, q ≠ 0 ∧ 0 < Int.fract ((q : ℝ) * (Real.sqrt 2 - 1)) ∧
      Int.fract ((q : ℝ) * (Real.sqrt 2 - 1)) < δ := by
  set α := Real.sqrt 2 - 1; let M : ℕ := Nat.ceil (1 / δ) + 1
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hMlt : 1 / (M : ℝ) < δ := (div_lt_iff₀ hMposR).mpr <| by
    have h1 : 1 / δ < (M : ℝ) := by have := Nat.le_ceil (1 / δ); push_cast [M]; linarith
    rwa [div_lt_iff₀ hδ, mul_comm] at h1
  let bucket : Fin (M + 1) → Fin M := fun r ↦
    ⟨Nat.floor (Int.fract ((r.1 : ℝ) * α) * (M : ℝ)),
      (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hMposR.le)).mpr <| by
        simpa [one_mul] using mul_lt_mul_of_pos_right (Int.fract_lt_one ((r.1 : ℝ) * α)) hMposR⟩
  obtain ⟨r₁, r₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
  have hfl_eq : Nat.floor (Int.fract ((r₁.1 : ℝ) * α) * (M : ℝ)) =
      Nat.floor (Int.fract ((r₂.1 : ℝ) * α) * (M : ℝ)) := congrArg Fin.val hbeq
  have hdist : |Int.fract ((r₂.1 : ℝ) * α) - Int.fract ((r₁.1 : ℝ) * α)| < δ := by
    have h1a := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((r₁.1 : ℝ) * α)) hMposR.le)
    have h1b := Nat.lt_floor_add_one (Int.fract ((r₁.1 : ℝ) * α) * (M : ℝ))
    have h2a := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((r₂.1 : ℝ) * α)) hMposR.le)
    have h2b := Nat.lt_floor_add_one (Int.fract ((r₂.1 : ℝ) * α) * (M : ℝ))
    rw [hfl_eq] at h1a h1b; refine ((lt_div_iff₀ hMposR).mpr ?_).trans hMlt
    rw [← abs_of_pos hMposR, ← abs_mul, sub_mul, abs_lt]; constructor <;> linarith
  have hsub : ∀ {a b : ℤ}, Int.fract ((b : ℝ) * α) ≤ Int.fract ((a : ℝ) * α) →
      Int.fract (((a - b : ℤ) : ℝ) * α) = Int.fract ((a : ℝ) * α) - Int.fract ((b : ℝ) * α) := by
    intro a b hle
    rw [show (((a - b : ℤ) : ℝ) * α) = ((a : ℝ) * α) + ((-1 : ℤ) : ℝ) * ((b : ℝ) * α) by
        push_cast; ring, fract_linear_comb]
    simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] using
      Int.fract_eq_self.mpr ⟨by linarith,
        by linarith [Int.fract_nonneg ((b : ℝ) * α), Int.fract_lt_one ((a : ℝ) * α)]⟩
  have hne_fr : Int.fract ((r₁.1 : ℝ) * α) ≠ Int.fract ((r₂.1 : ℝ) * α) := fun heq ↦ by
    have hrne : ((r₂.1 : ℤ) - (r₁.1 : ℤ)) ≠ 0 := fun h0 ↦ hne (Fin.ext (by omega))
    have hrneR : ((r₂.1 : ℝ) - (r₁.1 : ℝ)) ≠ 0 := by exact_mod_cast hrne
    have h1 := Int.fract_add_floor ((r₁.1 : ℝ) * α); have h2 := Int.fract_add_floor ((r₂.1 : ℝ) * α)
    refine irrational_slope ⟨((⌊(r₂.1 : ℝ) * α⌋ - ⌊(r₁.1 : ℝ) * α⌋ : ℤ) : ℚ) /
      (((r₂.1 : ℤ) - (r₁.1 : ℤ)) : ℚ), by push_cast; exact (div_eq_iff hrneR).mpr (by linarith)⟩
  rcases lt_or_gt_of_ne hne_fr with hlt | hgt
  · refine ⟨(r₂.1 : ℤ) - (r₁.1 : ℤ), fun h0 ↦ hne (Fin.ext (by omega)), ?_⟩
    rw [hsub (by simpa using hlt.le)]; simp only [Int.cast_natCast]
    exact ⟨by linarith, by rw [abs_of_pos (by linarith)] at hdist; exact hdist⟩
  · refine ⟨(r₁.1 : ℤ) - (r₂.1 : ℤ), fun h0 ↦ hne (Fin.ext (by omega)), ?_⟩
    rw [hsub (by simpa using hgt.le)]; simp only [Int.cast_natCast]
    exact ⟨by linarith, by rw [abs_sub_comm, abs_of_pos (by linarith)] at hdist; exact hdist⟩

/-- The Sturmian bi-infinite word `sturmianSqrtTwo` is uniformly recurrent. -/
theorem isUniformlyRecurrentBiInfinite_sturmianSqrtTwo :
    InfiniteWord.IsUniformlyRecurrentBiInfinite sturmianSqrtTwo := by
  set α := Real.sqrt 2 - 1; intro u ⟨i₀, hi₀⟩; let n := u.length
  let gap : Fin n → ℝ := fun k ↦
    let t := Int.fract (((i₀ + (k.1 : ℤ) : ℤ) : ℝ) * α)
    if t < 1 - α then (1 - α) - t else 1 - t
  have hgap_pos : ∀ k : Fin n, 0 < gap k := fun k ↦ by
    dsimp only [gap]; split_ifs <;> linarith [Int.fract_lt_one (((i₀ + (k.1 : ℤ) : ℤ) : ℝ) * α)]
  let δ : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty then
    (Finset.univ : Finset (Fin n)).inf' h gap else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun k _ ↦ hgap_pos k
    · exact zero_lt_one
  have hδ_le : ∀ k : Fin n, δ ≤ gap k := fun k ↦ by
    dsimp only [δ]; rw [dite_eq_left ⟨k, Finset.mem_univ k⟩]
    exact Finset.inf'_le gap (Finset.mem_univ k)
  obtain ⟨q, _, hqs_pos, hqs_lt⟩ := exists_small_fract_step hδ_pos
  set s := Int.fract ((q : ℝ) * α); let N : ℕ := Nat.ceil (1 / s)
  refine ⟨N * q.natAbs + n, fun j ↦ ?_⟩
  let base : ℤ := if 0 ≤ q then j else j + ((N * q.natAbs : ℕ) : ℤ)
  set x := Int.fract (((base - i₀ : ℤ) : ℝ) * α)
  have hm_ex : ∃ m : ℕ, m ≤ N ∧ Int.fract (x + (m : ℝ) * s) < δ := by
    have hx0 : 0 ≤ x := Int.fract_nonneg _; have hx1 : x < 1 := Int.fract_lt_one _
    by_cases hxd : x < δ
    · exact ⟨0, Nat.zero_le N, by
        rw [Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]; exact hxd⟩
    · let m : ℕ := Nat.floor ((1 - x) / s) + 1
      have hfl_le : (Nat.floor ((1 - x) / s) : ℝ) ≤ (1 - x) / s :=
        Nat.floor_le (div_nonneg (by linarith) hqs_pos.le)
      have hm_le : m ≤ N := by
        have := Nat.lt_ceil.mpr
          (hfl_le.trans_lt (div_lt_div_of_pos_right (by linarith : 1 - x < 1) hqs_pos))
        omega
      have hlo := (div_lt_iff₀ hqs_pos).mp (Nat.lt_floor_add_one ((1 - x) / s))
      have hhi := (le_div_iff₀ hqs_pos).mp hfl_le
      have hmcast : (m : ℝ) * s = (Nat.floor ((1 - x) / s) : ℝ) * s + s := by push_cast [m]; ring
      refine ⟨m, hm_le, ?_⟩
      rw [show x + (m : ℝ) * s = ((x + (m : ℝ) * s) - 1) + (1 : ℤ) by push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]; linarith
  obtain ⟨m, hmN, hm_lt⟩ := hm_ex; let i : ℤ := base + (m : ℤ) * q
  have hi_bounds : j ≤ i ∧ i + (n : ℤ) ≤ j + ((N * q.natAbs + n : ℕ) : ℤ) := by
    dsimp only [i, base]; split_ifs with hq0
    · have h1 : ((N * q.natAbs + n : ℕ) : ℤ) = (N : ℤ) * q + (n : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, show (q.natAbs : ℤ) = q by omega]
      have : (m : ℤ) * q ≤ (N : ℤ) * q := mul_le_mul_of_nonneg_right (by omega) hq0
      exact ⟨by nlinarith, by rw [h1]; linarith⟩
    · have h1 : ((N * q.natAbs : ℕ) : ℤ) = (N : ℤ) * (-q) := by
        rw [Nat.cast_mul, show (q.natAbs : ℤ) = -q by omega]
      have : (m : ℤ) * (-q) ≤ (N : ℤ) * (-q) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      exact ⟨by rw [h1]; linarith, by rw [Nat.cast_add, h1]; nlinarith⟩
  refine ⟨i, hi_bounds.1, hi_bounds.2, ?_⟩
  have hfr_lt : Int.fract (((i - i₀ : ℤ) : ℝ) * α) < δ := by
    rw [show (((i - i₀ : ℤ) : ℝ) * α) = (((base - i₀ : ℤ) : ℝ) * α) + ((m : ℤ) : ℝ) * ((q : ℝ) * α)
        by dsimp only [i]; push_cast; ring, fract_linear_comb]
    simpa only [Int.cast_natCast] using hm_lt
  rw [← hi₀]; refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  have hk_n : k < n := by simpa only [InfiniteWord.length_biSlice] using hk
  simp only [InfiniteWord.getElem_biSlice]
  apply Bool.eq_iff_iff.mpr; rw [sturmianSqrtTwo_eq_true_iff, sturmianSqrtTwo_eq_true_iff]
  set t := Int.fract (((i₀ + (k : ℤ) : ℤ) : ℝ) * α); set e := Int.fract (((i - i₀ : ℤ) : ℝ) * α)
  have hgap_k : δ ≤ gap ⟨k, hk_n⟩ := hδ_le ⟨k, hk_n⟩
  have hte1 : t + e < 1 := by
    dsimp only [gap] at hgap_k; split_ifs at hgap_k <;> linarith [slope_bounds.1]
  have hfr_sum : Int.fract (((i + (k : ℤ) : ℤ) : ℝ) * α) = t + e := by
    rw [show (((i + (k : ℤ) : ℤ) : ℝ) * α) =
          (((i₀ + (k : ℤ) : ℤ) : ℝ) * α) + ((1 : ℤ) : ℝ) * (((i - i₀ : ℤ) : ℝ) * α) by
        push_cast; ring, fract_linear_comb]
    simpa only [Int.cast_one, one_mul] using
      Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _), hte1⟩
  simp_rw [← show α = Real.sqrt 2 - 1 from rfl]; rw [hfr_sum]; dsimp only [gap] at hgap_k
  split_ifs at hgap_k <;>
    (constructor <;> intro <;> linarith [Int.fract_nonneg (((i - i₀ : ℤ) : ℝ) * α)])

/-- The Sturmian word `sturmianSqrtTwo` has exact linear complexity `p(n) = n + 1`. -/
theorem biComplexity_sturmianSqrtTwo (n : ℕ) :
    InfiniteWord.biComplexity sturmianSqrtTwo n = n + 1 := by
  classical
  set α := Real.sqrt 2 - 1
  have hnotper : ¬ InfiniteWord.IsPeriodicBiInfinite sturmianSqrtTwo := fun ⟨p, hp, hper⟩ ↦
    isAperiodicSubshift_hull_sturmianSqrtTwo ⟨sturmianSqrtTwo, Subshift.subset_hull _ rfl⟩ (p : ℤ)
      (by omega) (Subtype.ext (funext fun i ↦ by
        simp only [Subshift.coe_restrictShift, shift_apply, add_comm (p : ℤ) i]; exact hper i))
  have hge := InfiniteWord.add_one_le_biComplexity_of_not_periodic sturmianSqrtTwo hnotper n
  let S : Finset ℝ := (Finset.Icc 1 n).image (fun m : ℕ ↦ 1 - Int.fract ((m : ℝ) * α))
  let rank : ℤ → Fin (S.card + 1) := fun i ↦
    ⟨(S.filter (· ≤ Int.fract ((i : ℝ) * α))).card, Nat.lt_succ_of_le (Finset.card_filter_le S _)⟩
  have hdet : ∀ i₁ i₂ : ℤ, rank i₁ = rank i₂ →
      InfiniteWord.biSlice sturmianSqrtTwo i₁ n = InfiniteWord.biSlice sturmianSqrtTwo i₂ n := by
    intro i₁ i₂ hreq
    set t₁ := Int.fract ((i₁ : ℝ) * α); set t₂ := Int.fract ((i₂ : ℝ) * α)
    have hcard_eq : (S.filter (· ≤ t₁)).card = (S.filter (· ≤ t₂)).card := congrArg Fin.val hreq
    have hfilt_eq : S.filter (· ≤ t₁) = S.filter (· ≤ t₂) := by
      rcases le_total t₁ t₂ with hle | hle
      · exact Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hle⟩) hcard_eq.ge
      · exact (Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hle⟩) hcard_eq.le).symm
    have hfloor_eq : ∀ m : ℕ, m ≤ n → ⌊t₁ + (m : ℝ) * α⌋ = ⌊t₂ + (m : ℝ) * α⌋ := fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [Nat.cast_zero, zero_mul, add_zero, add_zero,
          Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
      · have hmemS : 1 - Int.fract ((m : ℝ) * α) ∈ S :=
          Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm0, hm⟩, rfl⟩
        have hiff : 1 - Int.fract ((m : ℝ) * α) ≤ t₁ ↔ 1 - Int.fract ((m : ℝ) * α) ≤ t₂ := by
          simpa [hmemS] using Finset.ext_iff.mp hfilt_eq (1 - Int.fract ((m : ℝ) * α))
        have hcalc : ∀ t : ℝ, 0 ≤ t → t < 1 → ⌊t + (m : ℝ) * α⌋ = ⌊(m : ℝ) * α⌋ +
            if 1 - Int.fract ((m : ℝ) * α) ≤ t then 1 else 0 := fun t ht0 ht1 ↦ by
          have hfl := Int.fract_add_floor ((m : ℝ) * α)
          rw [show t + (m : ℝ) * α = (t + Int.fract ((m : ℝ) * α)) + (⌊(m : ℝ) * α⌋ : ℝ) by
              linarith, Int.floor_add_intCast, add_comm]
          congr 1; split_ifs with h1
          · exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith,
              by push_cast; linarith [Int.fract_lt_one ((m : ℝ) * α)]⟩
          · exact Int.floor_eq_zero_iff.mpr
              ⟨by linarith [Int.fract_nonneg ((m : ℝ) * α)], by linarith⟩
        rw [hcalc t₁ (Int.fract_nonneg _) (Int.fract_lt_one _),
          hcalc t₂ (Int.fract_nonneg _) (Int.fract_lt_one _)]; simp only [hiff]
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    rw [InfiniteWord.length_biSlice] at hk
    simp only [InfiniteWord.getElem_biSlice, sturmianSqrtTwo_def]
    have hshift_fl : ∀ (i : ℤ) (m : ℕ), ⌊((i + (m : ℤ) : ℤ) : ℝ) * α⌋ =
        ⌊(i : ℝ) * α⌋ + ⌊Int.fract ((i : ℝ) * α) + (m : ℝ) * α⌋ := fun i m ↦ by
      have hfl := Int.fract_add_floor ((i : ℝ) * α)
      rw [show ((i + (m : ℤ) : ℤ) : ℝ) * α =
          (Int.fract ((i : ℝ) * α) + (m : ℝ) * α) + (⌊(i : ℝ) * α⌋ : ℝ) by push_cast; linarith,
        Int.floor_add_intCast, add_comm]
    have heq1 : ((i₁ + (k : ℤ) + 1 : ℤ) : ℝ) * α = ((i₁ + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α := by
      congr 1; push_cast; ring
    have heq2 : ((i₂ + (k : ℤ) + 1 : ℤ) : ℝ) * α = ((i₂ + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α := by
      congr 1; push_cast; ring
    simp_rw [← show α = Real.sqrt 2 - 1 from rfl]
    rw [heq1, heq2, hshift_fl i₁ (k + 1), hshift_fl i₁ k, hshift_fl i₂ (k + 1), hshift_fl i₂ k]
    simp only [ne_eq, add_right_inj]
    rw [show Int.fract ((i₁ : ℝ) * α) = t₁ from rfl, show Int.fract ((i₂ : ℝ) * α) = t₂ from rfl,
      hfloor_eq (k + 1) (by omega), hfloor_eq k (by omega)]
  let f : Fin (S.card + 1) → Option (List Bool) := fun r ↦
    if h : ∃ i : ℤ, rank i = r then some (InfiniteWord.biSlice sturmianSqrtTwo h.choose n) else none
  have hsub : InfiniteWord.biLanguageOfLength sturmianSqrtTwo n ⊆
      (fun x : Option (List Bool) ↦ x.getD []) '' Set.range f := by
    rintro u ⟨i, rfl⟩; refine ⟨f (rank i), ⟨rank i, rfl⟩, ?_⟩
    have hex : ∃ j : ℤ, rank j = rank i := ⟨i, rfl⟩
    simp only [f, dite_eq_left hex, Option.getD_some]; exact hdet hex.choose i hex.choose_spec
  have hcard : InfiniteWord.biComplexity sturmianSqrtTwo n ≤ S.card + 1 := by
    rw [InfiniteWord.biComplexity_def]
    calc (InfiniteWord.biLanguageOfLength sturmianSqrtTwo n).ncard
        ≤ (Set.range f).ncard := (Set.ncard_le_ncard hsub ((Set.finite_range f).image _)).trans
          (Set.ncard_image_le (Set.finite_range f))
      _ ≤ S.card + 1 := by
          rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans_eq
            (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
  exact le_antisymm
    (hcard.trans (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)) hge

/-- Active GK-dimension witness:
`gkDim k (SubshiftConvolutionAlgebra k (Subshift.hull {sturmianSqrtTwo})) = 2`. -/
theorem gkDim_hull_sturmianSqrtTwo (k : Type*) [Field k] :
    Algebra.gkDim k
      (SubshiftConvolutionAlgebra k (Subshift.hull ({sturmianSqrtTwo} : Set (ℤ → Bool)))) = 2 :=
  gkDim_hull_singleton_eq_two (C₁ := 1) (C₂ := 2) zero_lt_one (by norm_num)
    (fun n _ ↦ by rw [biComplexity_sturmianSqrtTwo]; push_cast; linarith)
    (fun n hn ↦ by
      rw [biComplexity_sturmianSqrtTwo]
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; push_cast; linarith)

/-- Active finite-return witness: `genSubspace k (Subshift.hull {sturmianSqrtTwo})` has finite
return function over every field `k`. -/
theorem hasFiniteReturn_genSubspace_hull_sturmianSqrtTwo (k : Type*) [Field k] :
    Algebra.HasFiniteReturn k
      (genSubspace k (Subshift.hull ({sturmianSqrtTwo} : Set (ℤ → Bool)))) :=
  hasFiniteReturn_genSubspace_hull_singleton_of_aperiodic
    isUniformlyRecurrentBiInfinite_sturmianSqrtTwo isAperiodicSubshift_hull_sturmianSqrtTwo

/-- Active simplicity witness: `SubshiftConvolutionAlgebra k (Subshift.hull {sturmianSqrtTwo})`
is a simple infinite-dimensional `k`-algebra. -/
theorem isSimpleRing_hull_sturmianSqrtTwo (k : Type*) [Field k] :
    IsSimpleRing (SubshiftConvolutionAlgebra k
      (Subshift.hull ({sturmianSqrtTwo} : Set (ℤ → Bool)))) :=
  isSimpleRing_hull_singleton_of_aperiodic
    isUniformlyRecurrentBiInfinite_sturmianSqrtTwo isAperiodicSubshift_hull_sturmianSqrtTwo

end SturmianWitness

end PaperLib.Algebra.SubshiftConvolutionAlgebra
