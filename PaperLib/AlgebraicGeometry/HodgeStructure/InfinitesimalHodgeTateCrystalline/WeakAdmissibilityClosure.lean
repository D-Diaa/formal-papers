/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicHodge.AcyclicPhiModule
public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.NumberTheory.NewtonPolygon.Roots

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Weak Admissibility Closure, Strictness, and Filtered $(\varphi, N)$-Morphisms

Under standard Lean axioms, this module develops:
1. Real-valued valuations (`withTopIntToReal`, `toRealAddValuation`), sorted Hodge slopes
   (`hodgeSlopesSorted`, `hodgeSlopeList`) and Cauchy/comap slope bounds, and the
   `TauScalar τ` scalar-extension wrapper for field embeddings `τ : K₀ →+* L`.
2. Linearized Frobenius `Φ = φ^f` (`semilinearPow`, `linearizedFrobenius`), determinant valuation
   and `σ`-invariance of its characteristic polynomial, and Newton slope sums.
3. Morphisms of filtered $(\varphi, N)$-modules (`Hom`, `Hom.Strict`), the **strictness and
   abelian closure** theorem (`strict_and_isWeaklyAdmissible_of_hom`), direct sums (`directSum`),
   and Tate twists (`tateTwist`), illustrated on a concrete `ℚ_[p]` endomorphism `swapDiagEndo`.

## Main declarations

* `PaperLib.PadicHodge.toRealAddValuation`, `PaperLib.PadicHodge.hodgeSlopesSorted`,
  `PaperLib.PadicHodge.TauScalar`.
* `PaperLib.FilteredPhiNModule.linearizedFrobenius`, `PaperLib.FilteredPhiNModule.Hom`,
  `PaperLib.FilteredPhiNModule.strict_and_isWeaklyAdmissible_of_hom`.
* `PaperLib.FilteredPhiNModule.directSum`, `PaperLib.FilteredPhiNModule.tateTwist`,
  `PaperLib.FilteredPhiNModule.swapDiagEndo_nontrivial`.

## References

* J.-M. Fontaine, *Modules galoisiens, modules filtrés et anneaux de Barsotti-Tate*,
  Astérisque 65 (1979), 3–80.
* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*,
  Astérisque 223 (1994), 321–347.
* P. Colmez and J.-M. Fontaine, *Construction des représentations $p$-adiques semi-stables*,
  Invent. Math. 140 (2000), 1–43.

## Formalization notes

* All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped TensorProduct

namespace PaperLib.PadicHodge

/-- Order embedding `WithTop ℤ →+o WithTop ℝ`. -/
noncomputable def withTopIntToReal : WithTop ℤ →+o WithTop ℝ :=
  { toFun := WithTop.map Int.cast, map_zero' := by simp,
    map_add' a b := by cases a <;> cases b <;> simp [← WithTop.coe_add],
    monotone' a b := by cases a <;> cases b <;> simp_all [WithTop.coe_le_coe] }

/-- Unfolded definition of `withTopIntToReal`. -/
theorem withTopIntToReal_def : ⇑withTopIntToReal = WithTop.map (Int.cast : ℤ → ℝ) := by
  rw [withTopIntToReal]; rfl

@[simp, grind =] theorem withTopIntToReal_apply (a : WithTop ℤ) : withTopIntToReal a = WithTop.map
    (Int.cast : ℤ → ℝ) a := by rw [withTopIntToReal_def]

/-- Real valuation from `WithTop ℤ`-valuation. -/
noncomputable def toRealAddValuation {K₀ : Type*} [Ring K₀] (v : AddValuation K₀ (WithTop ℤ)) :
    AddValuation K₀ (WithTop ℝ) := v.map withTopIntToReal (by rw [withTopIntToReal_apply]; rfl)

/-- Unfolded definition of `toRealAddValuation`. -/
theorem toRealAddValuation_def {K₀ : Type*} [Ring K₀] (v : AddValuation K₀ (WithTop ℤ)) :
    toRealAddValuation v = v.map withTopIntToReal (by rw [withTopIntToReal_apply]; rfl) := by
  rw [toRealAddValuation]

@[simp, grind =] theorem toRealAddValuation_apply {K₀ : Type*} [Ring K₀] (v : AddValuation K₀
    (WithTop ℤ)) (x : K₀) : toRealAddValuation v x = WithTop.map (Int.cast : ℤ → ℝ) (v x) := by
  rw [toRealAddValuation_def]; rfl

/-- Characterization of `toRealAddValuation v x = ⊤`. -/
theorem toRealAddValuation_eq_top_iff {K₀ : Type*} [DivisionRing K₀] (v : AddValuation K₀ (WithTop
    ℤ)) {x : K₀} : toRealAddValuation v x = ⊤ ↔ x = 0 := by
  rw [toRealAddValuation_apply]; exact ⟨fun h ↦ by_contra fun hx ↦ by
    simp [← v.coe_intVal_of_ne_zero hx] at h, fun h ↦ by simp [h]⟩

/-- Real valuation of a nonzero element equals `(v.intVal x : ℝ)`. -/
theorem untop₀_toRealAddValuation_of_ne_zero {K₀ : Type*} [DivisionRing K₀] (v : AddValuation K₀
    (WithTop ℤ)) {x : K₀} (hx : x ≠ 0) : (toRealAddValuation v x).untop₀ = (v.intVal x : ℝ) := by
  rw [toRealAddValuation_apply, ← v.coe_intVal_of_ne_zero hx]; simp

private abbrev IsESD {L V : Type*} [DivisionRing L] [AddCommGroup V] [Module L V] (F : ℤ →
    Submodule L V) := Submodule.IsExhaustiveSeparatedDecreasing F

section SortedHodgeSlopes

open Finset Submodule Module Tuple LinearMap

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]

private lemma eq_mc {n : ℕ} {f g : Fin n → ℤ} (hf : Monotone f) (hg : Monotone g)
    (hc : ∀ i, #{s : Fin n | f s = i} = #{s : Fin n | g s = i}) : f = g :=
  List.ofFn_injective <| (Multiset.coe_eq_coe.mp (Multiset.ext.mpr fun i ↦ by
    have c (u : Fin n → ℤ) : Multiset.count i (List.ofFn u : Multiset ℤ) = #{s | u s = i} := by
      rw [← Fin.univ_val_map, Multiset.count_map]; simp [eq_comm, card, filter_val]
    rw [c, c, hc i])).eq_of_pairwise' hf.sortedLE_ofFn.pairwise hg.sortedLE_ofFn.pairwise

private lemma cc_eq {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (f : J → ℤ) (P : ℤ → Prop)
    [DecidablePred P] : #{s : I | P ((f ∘ e) s)} = #{t : J | P (f t)} :=
  card_bij (fun s _ ↦ e s) (fun _ h ↦ by simpa using h) (fun _ _ _ _ h ↦ e.injective h)
    fun t h ↦ ⟨e.symm t, by simpa using h, e.apply_symm_apply t⟩

private lemma cwt {F : ℤ → Submodule L V} (hF : IsESD F) {I : Type*} [Fintype I] {b : Basis I L V}
    {w : I → ℤ} (hw : IsAdaptedZBasis F b w) (i : ℤ) : #{s : I | w s = i} = zGradedDim F i := by
  classical
  have hl (k) : #{s : I | k ≤ w s} = finrank L (F k) := by
    rw [hw.finrank_eq_card k, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hp : #{s : I | w s = i} + #{s : I | i + 1 ≤ w s} = #{s : I | i ≤ w s} := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]; congr 1; ext s;
      simp; omega
  rw [hl, hl] at hp; have := zGradedDim_eq_sub (hF.antitone (by omega : i ≤ i + 1)); omega

section WithF

variable (F : ℤ → Submodule L V)

/-- Sorted Hodge slopes of `F`. -/
noncomputable def hodgeSlopesSorted : Fin (finrank L V) → ℤ := by
  classical exact if hF : IsESD F then let w := Classical.choose (Classical.choose_spec
    hF.exists_isAdaptedZBasis); w ∘ sort w else fun _ ↦ 0

/-- Monotonicity of `hodgeSlopesSorted F`. -/
theorem monotone_hodgeSlopesSorted : Monotone (hodgeSlopesSorted F) := by
  classical rw [hodgeSlopesSorted]; split_ifs; exacts [monotone_sort _, monotone_const]

/-- Sorted list of Hodge slopes of `F`. -/
noncomputable def hodgeSlopeList : List ℤ := List.ofFn (hodgeSlopesSorted F)

/-- Unfolded definition of `hodgeSlopeList`. -/
theorem hodgeSlopeList_def : hodgeSlopeList F = List.ofFn (hodgeSlopesSorted F) := by
  rw [hodgeSlopeList]

@[simp] theorem length_hodgeSlopeList : (hodgeSlopeList F).length = finrank L V := by
  rw [hodgeSlopeList_def, List.length_ofFn]

/-- `hodgeSlopeList F` is sorted in nondecreasing order. -/
theorem pairwise_hodgeSlopeList : (hodgeSlopeList F).Pairwise (· ≤ ·) :=
  hodgeSlopeList_def F ▸ (monotone_hodgeSlopesSorted F).sortedLE_ofFn.pairwise

end WithF

/-- Any adapted `Fin (finrank L V)`-basis yields `hodgeSlopesSorted F`. -/
theorem hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis {F : ℤ → Submodule L V} {b : Basis (Fin
    (finrank L V)) L V} {w : Fin (finrank L V) → ℤ} (hw : IsAdaptedZBasis F b w) :
    hodgeSlopesSorted F = w ∘ sort w := by
  classical have hF := hw.isExhaustiveSeparatedDecreasing; have hex := hF.exists_isAdaptedZBasis
  rw [hodgeSlopesSorted]; simp only [hF, ↓reduceDIte]; let w₀ := hex.choose_spec.choose
  exact eq_mc (monotone_sort _) (monotone_sort w) fun i ↦ by rw [cc_eq (sort w₀) w₀ (· = i),
    cc_eq (sort w) w (· = i), cwt hF hex.choose_spec.choose_spec i, cwt hF hw i]

/-- Any indexed adapted basis yields `hodgeSlopesSorted F` after reindexing. -/
theorem hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis_equiv {F : ℤ → Submodule L V} {I : Type*}
    {b : Basis I L V} {w : I → ℤ} (hw : IsAdaptedZBasis F b w) (e : Fin (finrank L V) ≃ I) :
    hodgeSlopesSorted F = (w ∘ e) ∘ sort (w ∘ e) :=
  hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis (b := b.reindex e.symm) fun i ↦ by
    rw [hw i]; congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply,
      Basis.coe_reindex]; exact ⟨fun ⟨t, _, h⟩ ↦ ⟨e.symm t, by simpa, by simpa⟩,
      fun ⟨s, hs, h⟩ ↦ ⟨e s, hs, h⟩⟩

section WithHF

open PaperLib.PadicHodge renaming hodgeSlopesSorted_eq_sort_of_isAdaptedZBasis → hSSeq

variable {F : ℤ → Submodule L V} (hF : IsExhaustiveSeparatedDecreasing F)

include hF

/-- Multiplicity of `i` in `hodgeSlopesSorted F` equals `zGradedDim F i`. -/
theorem count_hodgeSlopesSorted (i : ℤ) : #{r : Fin (finrank L V) | hodgeSlopesSorted F r = i} =
    zGradedDim F i := by
  obtain ⟨_, _, hw⟩ := hF.exists_isAdaptedZBasis; rw [hSSeq hw, cc_eq (sort _) _ (· = i), cwt hF
    hw i]

/-- Count of slopes `≥ j` in `hodgeSlopesSorted F` equals `finrank L (F j)`. -/
theorem card_ge_hodgeSlopesSorted (j : ℤ) : #{r : Fin (finrank L V) | j ≤ hodgeSlopesSorted F r} =
    finrank L (F j) := by
  obtain ⟨_, _, hw⟩ := hF.exists_isAdaptedZBasis; rw [hSSeq hw, cc_eq (sort _) _ (j ≤ ·),
    hw.finrank_eq_card j, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Count of slopes `≤ a` in `hodgeSlopesSorted F` equals `finrank L V - finrank L (F (a + 1))`. -/
theorem card_le_hodgeSlopesSorted (a : ℤ) : #{r : Fin (finrank L V) | hodgeSlopesSorted F r ≤ a} =
    finrank L V - finrank L (F (a + 1)) := by
  have hp := card_filter_add_card_filter_not (s := (univ : Finset (Fin (finrank L V))))
    (hodgeSlopesSorted F · ≤ a)
  rw [card_univ, Fintype.card_fin, show univ.filter (fun r : Fin _ ↦ ¬hodgeSlopesSorted F r ≤ a) =
    univ.filter (a + 1 ≤ hodgeSlopesSorted F ·) from filter_congr fun _ _ ↦ by omega,
    card_ge_hodgeSlopesSorted hF (a + 1)] at hp; omega

/-- Sum of `hodgeSlopesSorted F` equals `hodgeEndpoint F`. -/
theorem sum_hodgeSlopesSorted : ∑ r : Fin (finrank L V), hodgeSlopesSorted F r = hodgeEndpoint F
    := by
  obtain ⟨_, w, hw⟩ := hF.exists_isAdaptedZBasis; rw [hSSeq hw, hw.hodgeEndpoint_eq_sum]; exact
    Equiv.sum_comp (sort w) w

/-- Sum of `hodgeSlopeList F` equals `hodgeEndpoint F`. -/
theorem sum_hodgeSlopeList : (hodgeSlopeList F).sum = hodgeEndpoint F := by
  rw [hodgeSlopeList_def, List.sum_ofFn, sum_hodgeSlopesSorted hF]

/-- Multiplicity of `i` in `hodgeSlopeList F` equals `zGradedDim F i`. -/
theorem count_hodgeSlopeList (i : ℤ) : (hodgeSlopeList F).count i = zGradedDim F i := by
  rw [hodgeSlopeList_def, ← count_hodgeSlopesSorted hF i, ← Multiset.coe_count, ←
    Fin.univ_val_map, Multiset.count_map]; simp [eq_comm, card, filter_val]

end WithHF

/-- Sorted Hodge slopes are invariant under linear equivalence pullback. -/
theorem hodgeSlopesSorted_pullback_linearEquiv {U : Type*} [AddCommGroup U] [Module L U]
    [FiniteDimensional L U] {F : ℤ → Submodule L V} (e : U ≃ₗ[L] V) (hF :
    IsExhaustiveSeparatedDecreasing F) (r : Fin (finrank L U)) : hodgeSlopesSorted
    (pullbackZFiltration e.toLinearMap F) r = hodgeSlopesSorted F (r.cast e.finrank_eq) := by
  refine congrFun (eq_mc (monotone_hodgeSlopesSorted _) (Monotone.comp (monotone_hodgeSlopesSorted
    F) (Fin.castOrderIso e.finrank_eq).monotone) fun i ↦ ?_) r
  rw [count_hodgeSlopesSorted (hF.pullback_linearEquiv e), zGradedDim_pullback_linearEquiv,
    ← count_hodgeSlopesSorted hF i]; exact (cc_eq (finCongr e.finrank_eq) _ (· = i)).symm

section PullbackInj

variable {U : Type*} [AddCommGroup U] [Module L U] [FiniteDimensional L U]
  {F : ℤ → Submodule L V} (hF : IsExhaustiveSeparatedDecreasing F) {ι : U →ₗ[L] V} (hι :
  Function.Injective ι)

include hF hι

/-- Termwise monotonicity of sorted Hodge slopes under injective pullback. -/
theorem hodgeSlopesSorted_le_pullback_of_injective (r : Fin (finrank L U)) : hodgeSlopesSorted F
    ⟨r.1, lt_of_lt_of_le r.2 (finrank_le_finrank_of_injective hι)⟩ ≤ hodgeSlopesSorted
    (pullbackZFiltration ι F) r := by
  let a := hodgeSlopesSorted (pullbackZFiltration ι F) r; let g := (F (a + 1)).mkQ.comp ι
  have hrU := (card_le_hodgeSlopesSorted (hF.pullback_of_injective hι) a) ▸
    (lt_card_le_iff_apply_le_of_monotone (monotone_hodgeSlopesSorted _)).mpr (le_refl a); have :=
    g.finrank_range_add_finrank_ker; rw [show LinearMap.ker g = pullbackZFiltration ι F (a + 1) by
    ext x; simp [g, Quotient.mk_eq_zero]] at this
  have := finrank_le (LinearMap.range g); have := finrank_quotient_add_finrank (F (a + 1))
  exact (lt_card_le_iff_apply_le_of_monotone (monotone_hodgeSlopesSorted F)).mp
    (by rw [card_le_hodgeSlopesSorted hF a]; exact lt_of_lt_of_le hrU (by omega))

/-- Lowest `finrank L U` slopes bound the injective pullback Hodge endpoint. -/
theorem sum_hodgeSlopesSorted_le_hodgeEndpoint_pullback_of_injective : (∑ r : Fin (finrank L U),
    hodgeSlopesSorted F ⟨r.1, lt_of_lt_of_le r.2 (finrank_le_finrank_of_injective hι)⟩) ≤
    hodgeEndpoint (pullbackZFiltration ι F) := (sum_hodgeSlopesSorted (hF.pullback_of_injective
    hι)) ▸ sum_le_sum fun r _ ↦ hodgeSlopesSorted_le_pullback_of_injective hF hι r

/-- Equality in the injective pullback slope bound holds iff all slopes match. -/
theorem sum_hodgeSlopesSorted_eq_hodgeEndpoint_pullback_of_injective_iff : ((∑ r : Fin (finrank L
    U), hodgeSlopesSorted F ⟨r.1, lt_of_lt_of_le r.2 (finrank_le_finrank_of_injective hι)⟩) =
    hodgeEndpoint (pullbackZFiltration ι F)) ↔ ∀ r : Fin (finrank L U), hodgeSlopesSorted
    (pullbackZFiltration ι F) r = hodgeSlopesSorted F ⟨r.1, lt_of_lt_of_le r.2
    (finrank_le_finrank_of_injective hι)⟩ := by
  rw [← sum_hodgeSlopesSorted (hF.pullback_of_injective hι)]
  refine ⟨fun heq r ↦ sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun s _ ↦ sub_nonneg.mpr
    (hodgeSlopesSorted_le_pullback_of_injective hF hι s)).mp (by rw [sum_sub_distrib, ← heq,
      sub_self]) r (mem_univ r)), fun h ↦ sum_congr rfl fun r _ ↦ (h r).symm⟩

end PullbackInj

section ComapHodge

variable {F : ℤ → Submodule L V} (hF : IsExhaustiveSeparatedDecreasing F) (W : Submodule L V)

include hF

/-- Termwise monotonicity of sorted Hodge slopes on a subspace. -/
theorem hodgeSlopesSorted_le_comap (r : Fin (finrank L W)) : hodgeSlopesSorted F ⟨r.1,
    lt_of_lt_of_le r.2 (finrank_le W)⟩ ≤ hodgeSlopesSorted (pullbackZFiltration W.subtype F) r :=
    hodgeSlopesSorted_le_pullback_of_injective hF W.injective_subtype r

/-- Lowest `finrank L W` slopes bound the subspace Hodge endpoint from below. -/
theorem sum_hodgeSlopesSorted_le_hodgeEndpoint_comap : (∑ r : Fin (finrank L W), hodgeSlopesSorted
    F ⟨r.1, lt_of_lt_of_le r.2 (finrank_le W)⟩) ≤ hodgeEndpoint (pullbackZFiltration W.subtype F)
    := sum_hodgeSlopesSorted_le_hodgeEndpoint_pullback_of_injective hF W.injective_subtype

/-- Equality in the subspace slope bound holds iff all slopes match. -/
theorem sum_hodgeSlopesSorted_eq_hodgeEndpoint_comap_iff : ((∑ r : Fin (finrank L W),
    hodgeSlopesSorted F ⟨r.1, lt_of_lt_of_le r.2 (finrank_le W)⟩) = hodgeEndpoint
    (pullbackZFiltration W.subtype F)) ↔ ∀ r : Fin (finrank L W), hodgeSlopesSorted
    (pullbackZFiltration W.subtype F) r = hodgeSlopesSorted F ⟨r.1, lt_of_lt_of_le r.2 (finrank_le
    W)⟩ := sum_hodgeSlopesSorted_eq_hodgeEndpoint_pullback_of_injective_iff hF W.injective_subtype

end ComapHodge

end SortedHodgeSlopes

private lemma mSA {L V : Type*} [DivisionRing L] [AddCommGroup V] [Module L V] {F : ℤ → Submodule
    L V} (hF : IsESD F) (x : V) : ∃ i : ℤ, x ∈ F i := (Submodule.mem_iSup_of_directed F fun a b ↦
    ⟨min a b, hF.antitone (min_le_left _ _), hF.antitone (min_le_right _ _)⟩).mp (hF.iSup_eq_top ▸
    Submodule.mem_top)

/-- Shift invariance of exhaustive, separated, decreasing filtrations. -/
theorem isExhaustiveSeparatedDecreasing_shift {L V : Type*} [DivisionRing L] [AddCommGroup V]
    [Module L V] {F : ℤ → Submodule L V} (hF : Submodule.IsExhaustiveSeparatedDecreasing F)
    (k : ℤ) : Submodule.IsExhaustiveSeparatedDecreasing fun i ↦ F (i + k) :=
  ⟨fun _ _ hij ↦ hF.antitone (by omega), eq_top_iff.mpr fun z _ ↦ let ⟨j, _⟩ := mSA hF z
    Submodule.mem_iSup_of_mem (j - k) (by simpa), eq_bot_iff.mpr fun z hz ↦
    hF.iInf_eq_bot ▸ (Submodule.mem_iInf _).mpr fun j ↦ by
      simpa [sub_add_cancel] using (Submodule.mem_iInf _).mp hz (j - k)⟩

/-- `L` as `K₀`-algebra via `τ`. -/
@[ext] structure TauScalar {K₀ L : Type*} [NonAssocSemiring K₀] [NonAssocSemiring L]
    (_τ : K₀ →+* L) where
  /-- Underlying element. -/
  val : L

namespace TauScalar

section BaseTau

variable {K₀ L : Type*} [NonAssocSemiring K₀] [NonAssocSemiring L]

/-- Equivalence `TauScalar τ ≃ L`. -/
def valEquiv (τ : K₀ →+* L) : TauScalar τ ≃ L :=
  ⟨TauScalar.val, TauScalar.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem valEquiv_apply (τ : K₀ →+* L) (x : TauScalar τ) : valEquiv τ x =
  x.val := by rw [valEquiv]; rfl

@[simp, grind =] theorem valEquiv_symm_apply (τ : K₀ →+* L) (y : L) : (valEquiv τ).symm y =
  ⟨y⟩ := by rw [valEquiv]; rfl

end BaseTau

section FieldTau

variable {K₀ L : Type*} [NonAssocSemiring K₀] [Field L]

/-- Transported `Field` instance on `TauScalar τ` via `valEquiv τ`. -/
noncomputable instance instField (τ : K₀ →+* L) : Field (TauScalar τ) := (valEquiv τ).field

/-- Ring isomorphism `TauScalar τ ≃+* L`. -/
noncomputable def ringEquiv (τ : K₀ →+* L) : TauScalar τ ≃+* L :=
  { toEquiv := valEquiv τ,
    map_mul' _ _ := by change valEquiv τ (_ * _) = _; rw [Equiv.mul_def]; simp,
    map_add' _ _ := by change valEquiv τ (_ + _) = _; rw [Equiv.add_def]; simp }

@[simp, grind =] theorem ringEquiv_apply (τ : K₀ →+* L) (x : TauScalar τ) : ringEquiv τ x =
  x.val := by rw [ringEquiv]; rfl

@[simp, grind =] theorem ringEquiv_symm_apply (τ : K₀ →+* L) (y : L) : (ringEquiv τ).symm y =
  ⟨y⟩ := by rw [ringEquiv]; rfl

@[simp, grind =] theorem val_zero {τ : K₀ →+* L} : (0 : TauScalar τ).val = 0 :=
  map_zero (ringEquiv τ)

@[simp, grind =] theorem val_one {τ : K₀ →+* L} : (1 : TauScalar τ).val = 1 := map_one (ringEquiv τ)
@[simp, grind =] theorem val_add {τ : K₀ →+* L} (x y : TauScalar τ) : (x + y).val = x.val + y.val :=
  map_add (ringEquiv τ) x y

@[simp, grind =] theorem val_mul {τ : K₀ →+* L} (x y : TauScalar τ) : (x * y).val = x.val * y.val :=
  map_mul (ringEquiv τ) x y

end FieldTau

section CommTau

variable {K₀ L : Type*} [CommSemiring K₀] [Field L]

/-- `K₀`-algebra structure on `TauScalar τ` induced by `τ : K₀ →+* L`. -/
noncomputable instance instAlgebra (τ : K₀ →+* L) :
    Algebra K₀ (TauScalar τ) := ((ringEquiv τ).symm.toRingHom.comp τ).toAlgebra

@[simp, grind =] theorem val_algebraMap (τ : K₀ →+* L)
    (a : K₀) : (algebraMap K₀ (TauScalar τ) a).val = τ a := by
  change ((ringEquiv τ).symm (τ a)).val = τ a; rw [ringEquiv_symm_apply]

end CommTau

end TauScalar

end PaperLib.PadicHodge

namespace PaperLib.FilteredPhiNModule

open PaperLib.PadicHodge (IsESD TauScalar isExhaustiveSeparatedDecreasing_shift hodgeSlopesSorted
  monotone_hodgeSlopesSorted sum_hodgeSlopesSorted sum_hodgeSlopesSorted_le_hodgeEndpoint_comap
  toRealAddValuation toRealAddValuation_eq_top_iff untop₀_toRealAddValuation_of_ne_zero)

open Submodule hiding map_top sum_mem mk_eq_zero
open Submodule renaming hodgeEndpoint_stepZFiltration → hEsZ,
  tmul_mem_cauchyTensorZFiltration → ctTm, cauchyTensorZFiltration_le_iff → ctLe, mem_comap → mCp,
  hodgeEndpoint_pullback_linearEquiv → hEpb, stepZFiltration_apply → sZFa,
  map_comap_eq_of_surjective → mcEs, hodgeEndpoint_eq_neg_mul_finrank_add_sum_range → hEnm,
  hodgeEndpoint → sHE

open LinearMap (baseChange_id rTensor_tmul lTensor_surjective mem_ker ker_eq_bot det_toMatrix
  charpoly_toMatrix inl inr inl_injective inr_injective charpoly_natDegree toMatrix_apply ker)

open LinearMap renaming baseChange_comp → bCcp, comp_apply → cAp, range → lRng, snd → lSnd,
  congr_fun → lCf, restrictScalars_injective → rSi

open LinearEquiv renaming coe_toLinearMap → cLM, newtonEndpoint_def → leNd
open TensorProduct (tmul_add smul_tmul inductionOn prodRight lid)
open Module (finrank finrank_baseChange finBasis)
open Module.Basis renaming semilinearToMatrix_apply → sTMa, newtonEndpoint_def → mbNd
open Finset (sum_le_sum mem_univ sum_mul prod_eq_multiset_prod sum_eq_multiset_sum
  sum_eq_zero_iff_of_nonneg)

open Finset renaming sum_congr → sCg, mem_range → mRg, sum_sub_distrib → sSd,
  sum_add_distrib → sAd, sum_const → sCs, card_univ → cUv

open Polynomial (trailingCoeff)
open Polynomial renaming natTrailingDegree_eq_zero_of_constantCoeff_ne_zero → nTd0
open Function (Injective Exact Surjective)
open Multiset (mem_map)
open _root_.FilteredPhiNModule
open _root_.FilteredPhiNModule renaming tensorProduct_filtration → tpFl,
  isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero → wAac,
  isWeaklyAdmissible_swapPadicModule → wAsw, swapPadicModule_filtration → swFl,
  ffDeg_of_finrank_eq_zero → ffDz, ffDeg_def → ffDd, subobject_filtration → sFl

private abbrev FMod := _root_.FilteredPhiNModule

private abbrev AVZ (K₀ : Type*) [DivisionRing K₀] := AddValuation K₀ (WithTop ℤ)

private abbrev SInv {K₀ : Type*} [DivisionRing K₀] (σ : K₀ ≃+* K₀) (v : AVZ K₀) :=
    v.IsSigmaInvariant σ.toRingHom

private noncomputable abbrev cTF := @cauchyTensorZFiltration

private lemma pba {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W]
    [Module K W] (f : V →ₗ[K] W) (F : ℤ → Submodule K W) (i : ℤ) : pullbackZFiltration f F i = (F
    i).comap f := rfl

private lemma bcl {K₀ K A B : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup A] [Module
    K₀ A] [AddCommGroup B] [Module K₀ B] (e : A ≃ₗ[K₀] B) : (e.baseChange K₀ K A B).toLinearMap =
    e.toLinearMap.baseChange K := rfl

private lemma sum_fin_eq {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α) (g :
    Fin n → α) (hfg : ∀ i : Fin m, f i = g (i.cast h)) : ∑ i, f i = ∑ j, g j := by
  subst h; exact sCg rfl fun i _ ↦ hfg i

section ModCtx

variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K]

variable {D : Type*} [AddCommGroup D] [Module K₀ D]

private lemma fESD (M : FMod p K₀ σ K D) : IsESD M.filtration :=
    M.filtration_exhaustiveSeparatedDecreasing

private lemma hEd (M : FMod p K₀ σ K D) : M.hodgeEndpoint = sHE M.filtration :=
  _root_.FilteredPhiNModule.hodgeEndpoint_def M

private lemma nEd [FiniteDimensional K₀ D] (M : FMod p K₀ σ K D) (v : AVZ K₀) : M.newtonEndpoint v
    = M.frobenius.newtonEndpoint v := _root_.FilteredPhiNModule.newtonEndpoint_def M v

private lemma ivP (v : AVZ K₀) (s : Multiset K₀) (hs : ∀ x ∈ s, x ≠ 0) : v.intVal s.prod = (s.map
    v.intVal).sum := by
  induction s using Multiset.induction_on with | empty => simp [v.intVal_one] | cons a t ih =>
    have ht : ∀ x ∈ t, x ≠ 0 :=
      fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx); rw [Multiset.prod_cons,
      Multiset.map_cons, Multiset.sum_cons,
        v.intVal_mul_of_ne_zero (hs a (Multiset.mem_cons_self a t))
      (Multiset.prod_ne_zero fun h0 ↦ ht 0 h0 rfl), ih ht]

private def sSL (c : K₀ˣ) (φ : D ≃ₛₗ[σ.toRingHom] D) : D ≃ₛₗ[σ.toRingHom] D :=
  { toFun x := (c : K₀) • φ x, invFun y := φ.symm (((c⁻¹ : K₀ˣ) : K₀) • y),
    left_inv x := by dsimp only; rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul, φ.symm_apply_apply],
    right_inv y := by dsimp only; rw [φ.apply_symm_apply, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul],
    map_add' _ _ := by rw [φ.map_add, smul_add], map_smul' _ _ := by rw [φ.map_smulₛₗ, smul_comm] }

private def slPow (φ : D ≃ₛₗ[σ.toRingHom] D) : (k : ℕ) → D ≃ₛₗ[(σ ^ k).toRingHom] D
  | 0 => { toFun := id, invFun := id, left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl,
           map_smul' _ _ := by rw [pow_zero]; rfl }
  | k + 1 =>
    { toFun x := φ (slPow φ k x), invFun x := (slPow φ k).symm (φ.symm x),
      left_inv _ := by dsimp only; rw [φ.symm_apply_apply, (slPow φ k).symm_apply_apply],
      right_inv _ := by dsimp only; rw [(slPow φ k).apply_symm_apply, φ.apply_symm_apply],
      map_add' _ _ := by rw [(slPow φ k).map_add, φ.map_add],
      map_smul' _ _ := by rw [(slPow φ k).map_smulₛₗ, φ.map_smulₛₗ, pow_succ']; rfl }

section WithMod

variable (M : FilteredPhiNModule p K₀ σ K D)

/-- $k$-th Frobenius iterate $\varphi^k$. -/
def semilinearPow (k : ℕ) : D ≃ₛₗ[(σ ^ k).toRingHom] D := slPow M.frobenius k

@[simp, grind =] theorem semilinearPow_zero (x : D) : semilinearPow M 0 x = x := by
  rw [semilinearPow]; rfl

@[simp, grind =] theorem semilinearPow_succ (k : ℕ) (x : D) : semilinearPow M (k + 1) x =
    M.frobenius (semilinearPow M k x) := by rw [semilinearPow]; rfl

/-- Right-shift identity `φ^(k + 1) x = φ^k (φ x)`. -/
theorem semilinearPow_succ_comm (k : ℕ) (x : D) : semilinearPow M (k + 1) x = semilinearPow M k
    (M.frobenius x) := Nat.rec (fun _ ↦ rfl) (fun _ ih x ↦ congrArg M.frobenius (ih x)) k x

/-- Linearized Frobenius $\Phi = \varphi^f$. -/
def linearizedFrobenius (f : ℕ) (hσ : σ ^ f = 1) : D ≃ₗ[K₀] D :=
  { toEquiv := (semilinearPow M f).toEquiv, map_add' := (semilinearPow M f).map_add,
    map_smul' r x := ((semilinearPow M f).map_smulₛₗ r x).trans (by
      rw [show (σ ^ f).toRingHom r = r from by change (σ ^ f : K₀ ≃+* K₀) r = r; rw [hσ]; rfl,
        RingHom.id_apply]; rfl) }

/-- Unfolded definition of `linearizedFrobenius`. -/
theorem linearizedFrobenius_def (f : ℕ) (hσ : σ ^ f = 1) : ⇑(linearizedFrobenius M f hσ) =
    ⇑(semilinearPow M f) := by rw [linearizedFrobenius]; rfl

@[simp, grind =] theorem linearizedFrobenius_apply (f : ℕ) (hσ : σ ^ f = 1) (x : D) :
    linearizedFrobenius M f hσ x = semilinearPow M f x := by rw [linearizedFrobenius_def]

/-- Frobenius commutes with `linearizedFrobenius`. -/
theorem frobenius_linearizedFrobenius (f : ℕ) (hσ : σ ^ f = 1) (x : D) : M.frobenius
    (linearizedFrobenius M f hσ x) = linearizedFrobenius M f hσ (M.frobenius x) := by
  simp only [linearizedFrobenius_apply]; rw [← semilinearPow_succ, semilinearPow_succ_comm]

end WithMod

variable {I : Type*}

private lemma sMc [Fintype I] {σ₁ σ₂ σ₃ : K₀ →+* K₀} (b : Module.Basis I K₀ D) (ψ₁ : D →ₛₗ[σ₁] D)
    (ψ₂ : D →ₛₗ[σ₂] D) (ψ₃ : D →ₛₗ[σ₃] D) (hψ : ∀ x, ψ₃ x = ψ₁ (ψ₂ x)) : b.semilinearToMatrix ψ₃ =
    b.semilinearToMatrix ψ₁ * (b.semilinearToMatrix ψ₂).map σ₁ := by
  ext i j; rw [sTMa, Matrix.mul_apply, hψ, b.apply_eq_sum_semilinearToMatrix ψ₂ j, map_sum,
    map_sum, ← Finsupp.applyAddHom_apply, map_sum]; refine sCg rfl fun k _ ↦ ?_; rw
    [Finsupp.applyAddHom_apply, ψ₁.map_smulₛₗ, b.repr.map_smul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Matrix.map_apply, sTMa, sTMa, mul_comm]

private lemma cp0 {V : Type*} [AddCommGroup V] [Module K₀ V] [FiniteDimensional K₀ V] (T : V
    →ₗ[K₀] V) : T.charpoly.coeff 0 = (-1) ^ finrank K₀ V * T.det := by
  have hd := Matrix.det_eq_sign_charpoly_coeff
    (LinearMap.toMatrix (finBasis K₀ V) (finBasis K₀ V) T)
  rw [det_toMatrix, charpoly_toMatrix, Fintype.card_fin] at hd
  rw [hd, ← mul_assoc, ← sq, ← pow_mul, mul_comm _ 2, pow_mul]; simp

private lemma cp0N [FiniteDimensional K₀ D] (Φ : D ≃ₗ[K₀] D) : Φ.toLinearMap.charpoly.coeff 0 ≠ 0
    := cp0 Φ.toLinearMap ▸ mul_ne_zero (pow_ne_zero _ (by norm_num))
  (by rw [← LinearEquiv.coe_det]; exact Units.ne_zero _)

/-- Semilinear matrix of `φ^0` is the identity matrix. -/
theorem semilinearToMatrix_semilinearPow_zero [DecidableEq I] (M : FilteredPhiNModule p K₀ σ K D)
    (b : Module.Basis I K₀ D) : b.semilinearToMatrix (semilinearPow M 0).toLinearMap = 1 := by
  ext i j; rw [sTMa, Matrix.one_apply]; change b.repr (semilinearPow M 0 (b j)) i = _; rw
    [semilinearPow_zero, b.repr_self]; simp [Finsupp.single_apply, eq_comm]

section MatFin

variable [Fintype I] (M : FilteredPhiNModule p K₀ σ K D) (b : Module.Basis I K₀ D)

/-- Left recurrence for the semilinear matrix of `φ^(k + 1)`. -/
theorem semilinearToMatrix_semilinearPow_succ (k : ℕ) : b.semilinearToMatrix (semilinearPow M (k +
    1)).toLinearMap = b.semilinearToMatrix M.frobenius.toLinearMap * (b.semilinearToMatrix
    (semilinearPow M k).toLinearMap).map σ.toRingHom := sMc b M.frobenius.toLinearMap _ _
    (semilinearPow_succ M k)

/-- Right recurrence for the semilinear matrix of `φ^(k + 1)`. -/
theorem semilinearToMatrix_semilinearPow_succ' (k : ℕ) : b.semilinearToMatrix (semilinearPow M (k
    + 1)).toLinearMap = b.semilinearToMatrix (semilinearPow M k).toLinearMap *
    (b.semilinearToMatrix M.frobenius.toLinearMap).map (σ ^ k).toRingHom := sMc b _
    M.frobenius.toLinearMap _ (semilinearPow_succ_comm M k)

/-- Product formula for the semilinear matrix of `φ^k`. -/
theorem semilinearToMatrix_semilinearPow [DecidableEq I] (k : ℕ) : b.semilinearToMatrix
    (semilinearPow M k).toLinearMap = (List.ofFn fun j : Fin k ↦ (b.semilinearToMatrix
    M.frobenius.toLinearMap).map (σ ^ (j : ℕ)).toRingHom).prod := Nat.rec
  (by rw [semilinearToMatrix_semilinearPow_zero, List.ofFn_zero, List.prod_nil])
  (fun k ih ↦ by rw [semilinearToMatrix_semilinearPow_succ', ih, List.ofFn_succ',
    List.concat_eq_append, List.prod_append, List.prod_singleton]; rfl) k

/-- Determinant of the semilinear matrix of `φ^k`. -/
theorem det_semilinearToMatrix_semilinearPow [DecidableEq I] (k : ℕ) : (b.semilinearToMatrix
    (semilinearPow M k).toLinearMap).det = ∏ j ∈ Finset.range k, (σ ^ j) (b.semilinearToMatrix
    M.frobenius.toLinearMap).det := Nat.rec
  (by rw [semilinearToMatrix_semilinearPow_zero, Matrix.det_one, Finset.prod_range_zero])
  (fun k ih ↦ by rw [semilinearToMatrix_semilinearPow_succ', Matrix.det_mul, ih,
    Finset.prod_range_succ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl) k

/-- Determinant of `linearizedFrobenius` in a basis `b`. -/
theorem det_semilinearToMatrix_linearizedFrobenius [DecidableEq I] (f : ℕ) (hσ : σ ^ f = 1) :
    (linearizedFrobenius M f hσ).toLinearMap.det = ∏ j ∈ Finset.range f, (σ ^ j)
    (b.semilinearToMatrix M.frobenius.toLinearMap).det := by
  rw [← det_toMatrix b, show LinearMap.toMatrix b b (linearizedFrobenius M f hσ).toLinearMap =
    b.semilinearToMatrix (semilinearPow M f).toLinearMap from by
      ext i j; rw [toMatrix_apply, sTMa]; rfl,
    det_semilinearToMatrix_semilinearPow]

end MatFin

section FiniteLinFrob

variable [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ) (hσ : σ ^ f = 1)

/-- Valuation of `det(φ^f)` equals `f * newtonEndpoint`. -/
theorem intVal_det_linearizedFrobenius {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant
    σ.toRingHom) : v.intVal (linearizedFrobenius M f hσ).toLinearMap.det = (f : ℤ) *
    M.newtonEndpoint v := by
  let b := finBasis K₀ D; let d := (b.semilinearToMatrix M.frobenius.toLinearMap).det
  have hvd (j : ℕ) : v ((σ ^ j) d) = v d := Nat.rec rfl (fun j ih ↦ by
    change v ((σ ^ (j + 1) : K₀ ≃+* K₀) d) = _; rw [pow_succ']; exact (hv _).trans ih) j
  rw [det_semilinearToMatrix_linearizedFrobenius M b f hσ, prod_eq_multiset_prod, ivP v _
    (fun _ h ↦ let ⟨j, _, e⟩ := mem_map.mp h
      e ▸ (map_ne_zero (σ ^ j).toRingHom).mpr (b.det_semilinearToMatrix_ne_zero M.frobenius)),
    Multiset.map_map, ← sum_eq_multiset_sum, sCg rfl fun j _ ↦ by
      rw [Function.comp_apply, AddValuation.intVal_def, hvd j, ← AddValuation.intVal_def],
    sCs, Finset.card_range, nsmul_eq_mul, nEd, leNd,
    mbNd]

/-- Characteristic polynomial of `linearizedFrobenius` is `σ`-invariant. -/
theorem map_charpoly_linearizedFrobenius : (linearizedFrobenius M f hσ).toLinearMap.charpoly.map
    σ.toRingHom = (linearizedFrobenius M f hσ).toLinearMap.charpoly := by
  let b := finBasis K₀ D; let Φ := b.semilinearToMatrix (semilinearPow M f).toLinearMap
  have hσf : (b.semilinearToMatrix M.frobenius.toLinearMap).map (σ ^ f).toRingHom =
      b.semilinearToMatrix M.frobenius.toLinearMap := by
    ext i j; change (σ ^ f) _ = _; rw [hσ]; rfl
  have hcomm : Φ * b.semilinearToMatrix M.frobenius.toLinearMap = b.semilinearToMatrix
      M.frobenius.toLinearMap * Φ.map σ.toRingHom := by
    conv_lhs => rw [← hσf]; rw [← semilinearToMatrix_semilinearPow_succ',
      semilinearToMatrix_semilinearPow_succ]
  rw [← charpoly_toMatrix _ b, show LinearMap.toMatrix b b (linearizedFrobenius M f
    hσ).toLinearMap = Φ from by dsimp only [Φ]; ext i j; rw [toMatrix_apply, sTMa]; rfl,
    ← Matrix.charpoly_map]
  exact (Matrix.charpoly_eq_of_mul_eq_mul (b.det_semilinearToMatrix_ne_zero M.frobenius) hcomm).symm

/-- Number of Newton slopes of `charpoly(φ^f)` equals `finrank K₀ D`. -/
theorem card_newtonSlopes_charpoly_linearizedFrobenius (v : AddValuation K₀ (WithTop ℤ)) :
    ((linearizedFrobenius M f hσ).toLinearMap.charpoly.newtonSlopes (toRealAddValuation v)).card =
    finrank K₀ D := by
  rw [Polynomial.card_newtonSlopes _ _ fun _ h ↦ (toRealAddValuation_eq_top_iff v).mp h,
    charpoly_natDegree, nTd0 (cp0N _), Nat.sub_zero]

/-- Sum of Newton slopes of `charpoly(φ^f)` equals `-(f * newtonEndpoint)`. -/
theorem sum_newtonSlopes_charpoly_linearizedFrobenius {v : AddValuation K₀ (WithTop ℤ)} (hv :
    v.IsSigmaInvariant σ.toRingHom) : ((linearizedFrobenius M f hσ).toLinearMap.charpoly
    |>.newtonSlopes (toRealAddValuation v)).sum = -(((f : ℤ) * M.newtonEndpoint v : ℤ) : ℝ) := by
  let Φ := linearizedFrobenius M f hσ; have ht := nTd0 (cp0N Φ)
  have htr : v.intVal Φ.toLinearMap.charpoly.trailingCoeff = v.intVal Φ.toLinearMap.det := by
    rw [trailingCoeff, ht, cp0, v.intVal_mul_of_ne_zero (pow_ne_zero _ (by norm_num))
      (by rw [← LinearEquiv.coe_det]; exact Units.ne_zero _)]
    rcases neg_one_pow_eq_or K₀ (finrank K₀ D) with h | h <;> simp [h, v.intVal_one]
  rw [Polynomial.sum_newtonSlopes _ _ fun _ h ↦ (toRealAddValuation_eq_top_iff v).mp h,
    Φ.toLinearMap.charpoly_monic.leadingCoeff, (toRealAddValuation v).map_one,
    WithTop.untop₀_zero, zero_sub, untop₀_toRealAddValuation_of_ne_zero v
      (by rw [trailingCoeff, ht]; exact cp0N Φ), htr, intVal_det_linearizedFrobenius M f hσ hv]

/-- Sum of Newton slopes of `reverse(charpoly(φ^f))` equals `f * newtonEndpoint`. -/
theorem sum_newtonSlopes_reverse_charpoly_linearizedFrobenius {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) : ((linearizedFrobenius M f hσ).toLinearMap.charpoly
    |>.reverse.newtonSlopes (toRealAddValuation v)).sum = (((f : ℤ) * M.newtonEndpoint v : ℤ) : ℝ)
    := by
  rw [Polynomial.newtonSlopes_reverse, Multiset.sum_map_neg, Multiset.map_id',
    sum_newtonSlopes_charpoly_linearizedFrobenius M f hσ hv, neg_neg]

end FiniteLinFrob

section MorphismsAndAbelian

variable {D₁ D₂ D₃ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
  [AddCommGroup D₃] [Module K₀ D₃]

/-- Morphism of filtered $(\varphi, N)$-modules. -/
@[ext] structure Hom (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) where
  /-- Underlying `K₀`-linear map. -/
  toLinearMap : D₁ →ₗ[K₀] D₂
  map_frobenius' : ∀ x : D₁, toLinearMap (M₁.frobenius x) = M₂.frobenius (toLinearMap x)
  map_monodromy' : ∀ x : D₁, toLinearMap (M₁.monodromy x) = M₂.monodromy (toLinearMap x)
  map_filtration' : ∀ i : ℤ, (M₁.filtration i).map (toLinearMap.baseChange K) ≤ M₂.filtration i

namespace Hom

variable {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂} {M₃ :
  FilteredPhiNModule p K₀ σ K D₃}

@[simp, grind =] theorem map_frobenius (f : Hom M₁ M₂) (x : D₁) : f.toLinearMap (M₁.frobenius x) =
    M₂.frobenius (f.toLinearMap x) := f.map_frobenius' x

@[simp, grind =] theorem map_monodromy (f : Hom M₁ M₂) (x : D₁) : f.toLinearMap (M₁.monodromy x) =
    M₂.monodromy (f.toLinearMap x) := f.map_monodromy' x

/-- A morphism preserves filtration steps after base change. -/
theorem map_filtration (f : Hom M₁ M₂) (i : ℤ) : (M₁.filtration i).map (f.toLinearMap.baseChange
    K) ≤ M₂.filtration i := f.map_filtration' i

/-- Identity morphism on `M`. -/
def id (M : FilteredPhiNModule p K₀ σ K D₁) : Hom M M :=
  { toLinearMap := LinearMap.id, map_frobenius' _ := rfl, map_monodromy' _ := rfl,
    map_filtration' i := by rw [baseChange_id, map_id] }

@[simp, grind =] theorem id_toLinearMap (M : FilteredPhiNModule p K₀ σ K D₁)
  : (Hom.id M).toLinearMap = LinearMap.id := by rw [Hom.id]

/-- Composition of morphisms. -/
def comp (g : Hom M₂ M₃) (f : Hom M₁ M₂) : Hom M₁ M₃ :=
  { toLinearMap := g.toLinearMap.comp f.toLinearMap,
    map_frobenius' x := by rw [cAp, f.map_frobenius, g.map_frobenius]; rfl,
    map_monodromy' x := by rw [cAp, f.map_monodromy, g.map_monodromy]; rfl,
    map_filtration' i := (by
      rw [bCcp, map_comp]; exact (map_mono (f.map_filtration i)).trans (g.map_filtration i)) }

@[simp, grind =] theorem comp_toLinearMap (g : Hom M₂ M₃) (f : Hom M₁ M₂) : (g.comp f).toLinearMap
    = g.toLinearMap.comp f.toLinearMap := by rw [Hom.comp]

/-- Kernel submodule of `f`. -/
def kerSubmodule (f : Hom M₁ M₂) : Submodule K₀ D₁ := ker f.toLinearMap

/-- Unfolded definition of `Hom.kerSubmodule`. -/
theorem kerSubmodule_def (f : Hom M₁ M₂) : f.kerSubmodule = ker f.toLinearMap := by
  rw [kerSubmodule]

/-- Image submodule of `f`. -/
def rangeSubmodule (f : Hom M₁ M₂) : Submodule K₀ D₂ := lRng f.toLinearMap

/-- Unfolded definition of `Hom.rangeSubmodule`. -/
theorem rangeSubmodule_def (f : Hom M₁ M₂) : f.rangeSubmodule = lRng f.toLinearMap :=
    by rw [rangeSubmodule]

/-- The kernel submodule of a morphism is `(φ, N)`-stable. -/
theorem isPhiNStable_ker (f : Hom M₁ M₂) : M₁.IsPhiNStable f.kerSubmodule := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> rw [kerSubmodule_def, mem_ker] at hx ⊢
  exacts [by rw [f.map_frobenius, hx, map_zero], by rw [f.map_monodromy, hx, map_zero]]

/-- The range submodule of a morphism is `(φ, N)`-stable. -/
theorem isPhiNStable_range (f : Hom M₁ M₂) : M₂.IsPhiNStable f.rangeSubmodule := by
  refine ⟨?_, ?_⟩ <;> rintro _ ⟨x, rfl⟩; exacts [⟨M₁.frobenius x, f.map_frobenius x⟩,
    ⟨M₁.monodromy x, f.map_monodromy x⟩]

/-- Strictness of `f` on filtrations. -/
def Strict (f : Hom M₁ M₂) : Prop := ∀ i : ℤ, (M₁.filtration i).map (f.toLinearMap.baseChange K) =
    M₂.filtration i ⊓ lRng (f.toLinearMap.baseChange K)

/-- Unfolded definition of `Hom.Strict`. -/
theorem strict_def (f : Hom M₁ M₂) : f.Strict = (∀ i : ℤ, (M₁.filtration i).map
    (f.toLinearMap.baseChange K) = M₂.filtration i ⊓ lRng (f.toLinearMap.baseChange K))
    := by rw [Strict]

/-- Equivalence characterization of `Hom.Strict`. -/
@[grind =] theorem strict_iff {f : Hom M₁ M₂} : f.Strict ↔ ∀ i : ℤ, (M₁.filtration i).map
    (f.toLinearMap.baseChange K) = M₂.filtration i ⊓ lRng (f.toLinearMap.baseChange K)
    := Iff.rfl

end Hom

private lemma cBc {A B C : Type*} [AddCommGroup A] [Module K₀ A] [AddCommGroup B] [Module K₀ B]
    [AddCommGroup C] [Module K₀ C] (f : A →ₗ[K₀] B) (g : B →ₗ[K₀] C) (h : A →ₗ[K₀] C) (hfg : g ∘ₗ
    f = h) (S : Submodule K (K ⊗[K₀] C)) : (S.comap (g.baseChange K)).comap (f.baseChange K) =
    S.comap (h.baseChange K) := by rw [← comap_comp, ← bCcp, hfg]

private lemma iBc {E₁ E₂ : Type*} [AddCommGroup E₁] [Module K₀ E₁] [AddCommGroup E₂]
    [Module K₀ E₂] {f : E₁ →ₗ[K₀] E₂} (hf : Injective f) :
    Injective (f.baseChange K) :=
  let ⟨r, hr⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun
    (by rw [← bCcp, hr, baseChange_id] : (r.baseChange K) ∘ₗ (f.baseChange K) = _) z

section EquivAndSubobject

variable [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂]

private lemma nEq {v : AVZ K₀} (hv : SInv σ v)
    (e : D₁ ≃ₗ[K₀] D₂) (φ₁ : D₁ ≃ₛₗ[σ.toRingHom] D₁) (φ₂ : D₂ ≃ₛₗ[σ.toRingHom] D₂) (hφ : ∀ x, φ₂
    (e x) = e (φ₁ x)) : φ₂.newtonEndpoint v = φ₁.newtonEndpoint v := by
  let b := finBasis K₀ D₁; rw [φ₁.newtonEndpoint_eq_basis hv b, φ₂.newtonEndpoint_eq_basis hv
    (b.map e), mbNd, mbNd]; congr 2; ext i j; rw [sTMa, sTMa, cLM, cLM, Module.Basis.map_apply,
    hφ, Module.Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply]

private lemma sEp {v : AVZ K₀} (hv : SInv σ v)
    {M₁ : FMod p K₀ σ K D₁} {M₂ : FMod p K₀ σ K D₂} (hWA : M₂.IsWeaklyAdmissible v) {ι : D₁ →ₗ[K₀]
    D₂} (hι : Injective ι) (hφ : ∀ x, M₂.frobenius (ι x) = ι (M₁.frobenius x)) (hN : ∀ x,
    M₂.monodromy (ι x) = ι (M₁.monodromy x)) (hfil : ∀ i, (M₂.filtration i).comap (ι.baseChange K)
    = M₁.filtration i) (U : Submodule K₀ D₁) (hU : M₁.IsPhiNStable U) : (M₁.subobject U
    hU).hodgeEndpoint ≤ (M₁.subobject U hU).newtonEndpoint v := by
  have hV : M₂.IsPhiNStable (U.map ι) := ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU.1 x hx,
    (hφ x).symm⟩, by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hU.2 x hx, (hN x).symm⟩⟩
  let e := equivMapOfInjective ι hι U; refine le_trans (le_of_eq (by
    rw [hEd, hEd, ← hEpb (e.baseChange K₀ K U _) _]; congr 1; funext i
    rw [pba, sFl, pba, sFl, pba, bcl e, ← hfil i,
      cBc U.subtype ι _ rfl, cBc e.toLinearMap (U.map ι).subtype (ι ∘ₗ U.subtype) rfl]))
    ((hWA.2 _ hV).trans_eq (by rw [nEd, nEd]; exact nEq hv e _ _ fun x ↦ Subtype.ext (hφ x.1)))

/-- Weak admissibility is preserved under filtered `(φ, N)`-isomorphism. -/
theorem isWeaklyAdmissible_of_equiv {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant
    σ.toRingHom) {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂} (e :
    D₁ ≃ₗ[K₀] D₂) (hφ : ∀ x, M₂.frobenius (e x) = e (M₁.frobenius x)) (hN : ∀ x, M₂.monodromy (e
    x) = e (M₁.monodromy x)) (hfil : pullbackZFiltration (e.baseChange K₀ K D₁ D₂).toLinearMap
    M₂.filtration = M₁.filtration) (hWA : M₁.IsWeaklyAdmissible v) : M₂.IsWeaklyAdmissible v :=
  ⟨by rw [nEd, nEq hv e _ _ hφ, ← nEd, hWA.1, hEd, ← hfil, hEpb, ← hEd], fun U hU ↦
    sEp hv hWA e.symm.injective (fun y ↦ e.injective (by rw [cLM, ← hφ (e.symm y),
      e.apply_symm_apply, e.apply_symm_apply])) (fun y ↦ e.injective (by rw [cLM,
      ← hN (e.symm y), e.apply_symm_apply, e.apply_symm_apply])) (fun i ↦ by
      rw [← hfil, pba, bcl e, cBc _ _ LinearMap.id (by ext; simp), baseChange_id, comap_id])
      U hU⟩

/-- Stable subobject of a weakly admissible module with `ffDeg = 0` is weakly admissible. -/
theorem isWeaklyAdmissible_subobject_of_ffDeg_eq_zero {M : FilteredPhiNModule p K₀ σ K D₁} {v :
    AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) (hWA : M.IsWeaklyAdmissible
    v) {D' : Submodule K₀ D₁} (hD' : M.IsPhiNStable D') (hff : (M.subobject D' hD').ffDeg v = 0) :
    (M.subobject D' hD').IsWeaklyAdmissible v :=
  ⟨by rw [ffDd] at hff; omega, fun U hU ↦
    sEp hv hWA D'.injective_subtype (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) U hU⟩

/-- **Strictness & Abelian Closure**. -/
theorem strict_and_isWeaklyAdmissible_of_hom {v : AddValuation K₀ (WithTop ℤ)} (hv :
    v.IsSigmaInvariant σ.toRingHom) {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule
    p K₀ σ K D₂} (hM₁ : M₁.IsWeaklyAdmissible v) (hM₂ : M₂.IsWeaklyAdmissible v) (f : Hom M₁ M₂) :
    f.Strict ∧ (M₁.subobject f.kerSubmodule f.isPhiNStable_ker).IsWeaklyAdmissible v ∧
    (M₂.subobject f.rangeSubmodule f.isPhiNStable_range).IsWeaklyAdmissible v ∧ (M₂.quotient
    f.rangeSubmodule f.isPhiNStable_range).IsWeaklyAdmissible v := by
  let K₁ := f.kerSubmodule; let R₂ := f.rangeSubmodule; let Q₁ := M₁.quotient K₁ f.isPhiNStable_ker
  let S₂ := M₂.subobject R₂ f.isPhiNStable_range; let Q₂ := M₂.quotient R₂ f.isPhiNStable_range
  let e : (D₁ ⧸ K₁) ≃ₗ[K₀] R₂ := f.toLinearMap.quotKerEquivRange; let eK := e.baseChange K₀ K _ _
  let F₂ := pullbackZFiltration eK.toLinearMap S₂.filtration
  have heK : R₂.subtype.baseChange K ∘ₗ eK.toLinearMap ∘ₗ K₁.mkQ.baseChange K =
      f.toLinearMap.baseChange K := by rw [bcl e, ← bCcp, ← bCcp]; rfl
  have hfl (i) : Q₁.filtration i ≤ F₂ i := by
    rintro _ ⟨z, hz, rfl⟩; have hc := lCf heK z; simp only [cAp, cLM] at hc; dsimp only [F₂]
    rw [pba, sFl, pba, mCp, mCp, cLM, hc]; exact f.map_filtration i (mem_map_of_mem hz)
  have hN : Q₁.newtonEndpoint v = S₂.newtonEndpoint v := (nEd Q₁ v).symm ▸ (nEd S₂ v).symm ▸
    (nEq hv e Q₁.frobenius S₂.frobenius fun q ↦ let ⟨_, hq⟩ := Submodule.Quotient.mk_surjective _ q
      hq ▸ Subtype.ext (f.map_frobenius _).symm).symm
  have hH : Q₁.hodgeEndpoint ≤ S₂.hodgeEndpoint := (hEd Q₁).symm ▸ (hEd S₂).symm ▸ hEpb eK _ ▸
    hodgeEndpoint_mono_of_le (fESD Q₁) ((fESD S₂).pullback_linearEquiv eK) hfl
  have hs₁ := M₁.ffDeg_subobject_add_quotient hv _ f.isPhiNStable_ker
  have hs₂ := M₂.ffDeg_subobject_add_quotient hv _ f.isPhiNStable_range
  simp only [ffDd] at hs₁ hs₂; dsimp only [Q₁, S₂, K₁, R₂] at hN hH
  have := hM₁.2 _ f.isPhiNStable_ker; have := hM₂.2 _ f.isPhiNStable_range
  have := hM₁.1; have := hM₂.1
  have hfe (i : ℤ) : Q₁.filtration i = F₂ i := by
    have h₁ := fESD Q₁; have h₂ : IsESD F₂ := (fESD S₂).pullback_linearEquiv eK
    obtain ⟨N₁, _, ht₁, hb₁⟩ := h₁.exists_stabilization
    obtain ⟨N₂, _, ht₂, hb₂⟩ := h₂.exists_stabilization
    let M := (max (max N₁ N₂) (max i (-i)) + 1).toNat
    have ha := hEnm h₁.antitone M (fun j _ ↦ ht₁ j (by omega)) (fun j _ ↦ hb₁ j (by omega))
    have hb := hEnm h₂.antitone M (fun j _ ↦ ht₂ j (by omega)) (fun j _ ↦ hb₂ j (by omega))
    have hEq : sHE Q₁.filtration = sHE F₂ := by
      dsimp only [F₂]; rw [hEpb, ← hEd, ← hEd]; dsimp only [Q₁, S₂, K₁, R₂]; omega
    have hfr := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun m _ ↦ sub_nonneg.mpr <|
      Int.ofNat_le.mpr <| finrank_mono (hfl _)).mp (by simp only [sSd]; omega : ∑ m ∈ Finset.range
      (2 * M), ((finrank K (F₂ (-(M : ℤ) + m + 1)) : ℤ) - finrank K (Q₁.filtration (-(M : ℤ) + m +
      1))) = 0) (i + M - 1).toNat (mRg.mpr (by omega)))
    rw [show -(M : ℤ) + ((i + M - 1).toNat : ℤ) + 1 = i by omega] at hfr
    exact eq_of_le_of_finrank_eq (hfl i) (Int.ofNat.inj hfr.symm)
  refine ⟨fun i ↦ ?_, isWeaklyAdmissible_subobject_of_ffDeg_eq_zero hv hM₁ _ (by rw [ffDd]; omega),
    isWeaklyAdmissible_subobject_of_ffDeg_eq_zero hv hM₂ _ (by rw [ffDd]; omega), (wAac Q₂ v).mpr
    ⟨hM₂.isAcyclic.of_strict_surjective hv R₂.mkQ_surjective (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl), by rw [ffDd]; dsimp only [Q₂, R₂]; omega⟩⟩
  let g := f.toLinearMap.codRestrict R₂ fun x ↦ ⟨x, rfl⟩
  have hrng : lRng (R₂.subtype.baseChange K) = lRng (f.toLinearMap.baseChange K) := by
    rw [← show R₂.subtype.baseChange K ∘ₗ g.baseChange K = f.toLinearMap.baseChange K by
        rw [← bCcp]; rfl, LinearMap.range_comp, (LinearMap.range_eq_top (f := g.baseChange K)).mpr
      (lTensor_surjective K fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩), Submodule.map_top]
  rw [← hrng, ← heK, map_comp, map_comp, show (M₁.filtration i).map (K₁.mkQ.baseChange K) =
    Q₁.filtration i from rfl, hfe i]; dsimp only [F₂]
  rw [pba, mcEs eK.surjective, show S₂.filtration i = _ from rfl, sFl, pba, map_comap_eq, inf_comm]

end EquivAndSubobject

end MorphismsAndAbelian

section DirectSumMod

variable {D₁ D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]

section WithDS

variable (M₁ : FilteredPhiNModule p K₀ σ K D₁) (M₂ : FilteredPhiNModule p K₀ σ K D₂)

/-- Direct sum on $D_1 \times D_2$. -/
noncomputable def directSum : FilteredPhiNModule p K₀ σ K (D₁ × D₂) :=
  { frobenius :=
      { toEquiv := M₁.frobenius.toEquiv.prodCongr M₂.frobenius.toEquiv,
        map_add' _ _ := Prod.ext (M₁.frobenius.map_add _ _) (M₂.frobenius.map_add _ _),
        map_smul' _ _ := Prod.ext (M₁.frobenius.map_smulₛₗ _ _) (M₂.frobenius.map_smulₛₗ _ _) },
    monodromy := M₁.monodromy.prodMap M₂.monodromy,
    filtration := pullbackZFiltration (prodRight K₀ K K D₁ D₂).toLinearMap
      fun i ↦ (M₁.filtration i).prod (M₂.filtration i),
    monodromy_nilpotent := let ⟨m₁, hm₁⟩ := M₁.monodromy_nilpotent
      let ⟨m₂, hm₂⟩ := M₂.monodromy_nilpotent; ⟨max m₁ m₂, LinearMap.ext fun x ↦ by
        have hp : ∀ k x, ((M₁.monodromy.prodMap M₂.monodromy) ^ k) x =
            ((M₁.monodromy ^ k) x.1, (M₂.monodromy ^ k) x.2) :=
          Nat.rec (fun _ ↦ rfl) fun _ ih _ ↦ by simp [pow_succ', Module.End.mul_eq_comp, ih]
        simp [hp, pow_eq_zero_of_le (le_max_left _ _) hm₁,
          pow_eq_zero_of_le (le_max_right _ _) hm₂]⟩,
    monodromy_frobenius x := Prod.ext (M₁.monodromy_frobenius x.1) (M₂.monodromy_frobenius x.2),
    filtration_exhaustiveSeparatedDecreasing := IsExhaustiveSeparatedDecreasing.pullback_linearEquiv
      (prodRight K₀ K K D₁ D₂) ⟨fun _ _ hij ↦ prod_mono ((fESD M₁).antitone hij) ((fESD M₂).antitone
      hij), eq_top_iff.mpr fun z _ ↦ let ⟨i, hi⟩ := PaperLib.PadicHodge.mSA (fESD M₁) z.1
      let ⟨j, hj⟩ := PaperLib.PadicHodge.mSA (fESD M₂) z.2
      mem_iSup_of_mem (min i j) ⟨(fESD M₁).antitone (min_le_left _ _) hi,
        (fESD M₂).antitone (min_le_right _ _) hj⟩, eq_bot_iff.mpr fun z hz ↦
      Prod.ext ((mem_bot K).mp ((fESD M₁).iInf_eq_bot ▸ (mem_iInf _).mpr fun i ↦ ((mem_iInf _).mp hz
      i).1)) ((mem_bot K).mp ((fESD M₂).iInf_eq_bot ▸ (mem_iInf _).mpr fun i ↦ ((mem_iInf _).mp hz
      i).2))⟩ }

@[simp] theorem directSum_frobenius_apply (x : D₁ × D₂) : (directSum M₁ M₂).frobenius x =
    (M₁.frobenius x.1, M₂.frobenius x.2) := by rw [directSum]; rfl

@[simp] theorem directSum_monodromy_apply (x : D₁ × D₂) : (directSum M₁ M₂).monodromy x =
    (M₁.monodromy x.1, M₂.monodromy x.2) := by rw [directSum]; rfl

@[simp] theorem directSum_filtration : (directSum M₁ M₂).filtration = pullbackZFiltration
    (prodRight K₀ K K D₁ D₂).toLinearMap fun i ↦ (M₁.filtration i).prod (M₂.filtration i) := by
  rw [directSum]

private lemma dF₁ (x : D₁) : (directSum M₁ M₂).frobenius (inl K₀ D₁ D₂ x) = inl K₀ D₁ D₂
    (M₁.frobenius x) := by rw [directSum_frobenius_apply]; exact Prod.ext rfl (map_zero _)

private lemma dM₁ (x : D₁) : (directSum M₁ M₂).monodromy (inl K₀ D₁ D₂ x) = inl K₀ D₁ D₂
    (M₁.monodromy x) := by rw [directSum_monodromy_apply]; exact Prod.ext rfl (map_zero _)

end WithDS

private lemma ds_ex : Exact (inl K₀ D₁ D₂) (lSnd K₀ D₁ D₂) :=
  fun ⟨_, _⟩ ↦ by simp [Set.mem_range, Prod.ext_iff, eq_comm]

section WithK'

variable {K' : Type*} [Field K'] [Algebra K₀ K']

private lemma pI (z : K' ⊗[K₀] D₂) : prodRight K₀ K' K' D₁ D₂ ((inr K₀ D₁ D₂).baseChange K' z) =
    (0, z) := z.inductionOn (fun _ _ ↦ by simp) fun _ _ a b ↦ by simp [a, b]

private lemma ds_inl (M₁ : FMod p K₀ σ K' D₁) (M₂ : FMod p K₀ σ K' D₂) (i : ℤ) : ((directSum M₁
    M₂).filtration i).comap ((inl K₀ D₁ D₂).baseChange K') = M₁.filtration i := by
  have h1 (z : K' ⊗[K₀] D₁) : prodRight K₀ K' K' D₁ D₂ ((inl K₀ D₁ D₂).baseChange K' z) = (z, 0) :=
    z.inductionOn (fun _ _ ↦ by simp) fun _ _ a b ↦ by simp [a, b]
  ext z; simp [directSum_filtration, h1]

private lemma ds_inr (M₁ : FMod p K₀ σ K' D₁) (M₂ : FMod p K₀ σ K' D₂) (i : ℤ) : ((directSum M₁
    M₂).filtration i).comap ((inr K₀ D₁ D₂).baseChange K') = M₂.filtration i := by
  ext z; simp [directSum_filtration, pI]

private lemma ds_snd (M₁ : FMod p K₀ σ K' D₁) (M₂ : FMod p K₀ σ K' D₂) (i : ℤ) : ((directSum M₁
    M₂).filtration i).map ((lSnd K₀ D₁ D₂).baseChange K') = M₂.filtration i := by
  have h2 (w : K' ⊗[K₀] (D₁ × D₂)) : (lSnd K₀ D₁ D₂).baseChange K' w =
      (prodRight K₀ K' K' D₁ D₂ w).2 :=
    w.inductionOn (fun _ _ ↦ by simp) fun _ _ a b ↦ by simp [a, b]
  ext z₂; refine ⟨fun ⟨w, hw, h⟩ ↦ by rw [← h, h2]; exact ((mCp.mp hw : _ ∈ _)).2,
    fun hz₂ ↦ ⟨(inr K₀ D₁ D₂).baseChange K' z₂, by simp [directSum_filtration, pI, hz₂], by
      rw [← cAp, ← bCcp, show (lSnd K₀ D₁ D₂).comp (inr K₀ D₁ D₂) =
        LinearMap.id by ext; rfl]; simp⟩⟩

end WithK'

section DirectSumFinite

variable [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂] (M₁ : FilteredPhiNModule p K₀ σ K D₁)
  (M₂ : FilteredPhiNModule p K₀ σ K D₂)

/-- Additivity of `newtonEndpoint` under direct sum. -/
theorem newtonEndpoint_directSum {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant
    σ.toRingHom) : (directSum M₁ M₂).newtonEndpoint v = M₁.newtonEndpoint v + M₂.newtonEndpoint v
    := LinearEquiv.newtonEndpoint_eq_add_of_exact hv inl_injective Prod.snd_surjective ds_ex (dF₁
    M₁ M₂) fun _ ↦ rfl

/-- Additivity of `hodgeEndpoint` under direct sum. -/
theorem hodgeEndpoint_directSum : (directSum M₁ M₂).hodgeEndpoint = M₁.hodgeEndpoint +
    M₂.hodgeEndpoint := by
  have hι : Injective (inl K₀ D₁ D₂) := inl_injective; have hπ : Surjective (lSnd K₀ D₁
    D₂) := Prod.snd_surjective; exact hodgeEndpoint_eq_add_of_strict_exact (K := K) (iBc hι)
    (lTensor_surjective K hπ) (show Exact ⇑((inl K₀ D₁ D₂).baseChange K) ⇑((lSnd K₀ D₁
    D₂).baseChange K) from lTensor_exact K ds_ex hπ) (fESD M₁) (fESD (directSum M₁ M₂)) (fESD M₂)
    (ds_inl M₁ M₂) (ds_snd M₁ M₂)

/-- Direct sum `M₁ ⊕ M₂` is weakly admissible iff both `M₁` and `M₂` are. -/
theorem isWeaklyAdmissible_directSum_iff {v : AddValuation K₀ (WithTop ℤ)} (hv :
    v.IsSigmaInvariant σ.toRingHom) : (directSum M₁ M₂).IsWeaklyAdmissible v ↔
    M₁.IsWeaklyAdmissible v ∧ M₂.IsWeaklyAdmissible v := by
  refine ⟨fun hWA ↦ ?_, fun ⟨h1, h2⟩ ↦ isWeaklyAdmissible_of_strict_exact hv inl_injective
    Prod.snd_surjective ds_ex (dF₁ M₁ M₂) (fun _ ↦ rfl) (dM₁ M₁ M₂) (fun _ ↦ rfl) (ds_inl M₁ M₂)
    (ds_snd M₁ M₂) h1 h2⟩; have hs₁ (U₁ hU₁) := sEp hv hWA inl_injective (dF₁ M₁ M₂) (dM₁ M₁ M₂)
    (ds_inl M₁ M₂) U₁ hU₁; have hs₂ (U₂ hU₂) := sEp hv (M₁ := M₂) hWA inr_injective
    (fun x ↦ by rw [directSum_frobenius_apply]; exact Prod.ext (map_zero _) rfl)
    (fun x ↦ by rw [directSum_monodromy_apply]; exact Prod.ext (map_zero _) rfl) (ds_inr M₁ M₂)
    U₂ hU₂
  have := hs₁ ⊤ M₁.isPhiNStable_top; have := hs₂ ⊤ M₂.isPhiNStable_top
  have h1 := M₁.ffDeg_subobject_top hv; have h2 := M₂.ffDeg_subobject_top hv
  rw [ffDd, ffDd] at h1 h2; have := newtonEndpoint_directSum M₁ M₂ hv
  have := hodgeEndpoint_directSum M₁ M₂; have := hWA.1; exact ⟨⟨by omega, hs₁⟩, ⟨by omega, hs₂⟩⟩

end DirectSumFinite

end DirectSumMod

section TateTwistAndScalarTwist

private def rTw (M : FMod p K₀ σ K D) (c : K₀ˣ) (k : ℤ) : FMod p K₀ σ K D :=
  { frobenius := sSL c M.frobenius, monodromy := M.monodromy, filtration i := M.filtration (i + k),
    monodromy_nilpotent := M.monodromy_nilpotent,
    monodromy_frobenius x := by
      change M.monodromy ((c : K₀) • M.frobenius x) = (p : K₀) • ((c : K₀) • M.frobenius _)
      rw [map_smul, M.monodromy_frobenius, smul_comm],
    filtration_exhaustiveSeparatedDecreasing :=
      isExhaustiveSeparatedDecreasing_shift M.filtration_exhaustiveSeparatedDecreasing k }

section WithTT

variable (M : FilteredPhiNModule p K₀ σ K D)

/-- Tate twist $\underline{D}(k)$ for $k \in \mathbb{Z}$. -/
def tateTwist (hp : (p : K₀) ≠ 0) (k : ℤ) : FilteredPhiNModule p K₀ σ K D :=
  rTw M (Units.mk0 ((p : K₀) ^ (-k)) (zpow_ne_zero (-k) hp)) k

@[simp, grind =] theorem tateTwist_frobenius_apply (hp : (p : K₀) ≠ 0) (k : ℤ) (x : D) :
    (tateTwist M hp k).frobenius x = ((p : K₀) ^ (-k)) • M.frobenius x := by
  rw [tateTwist, rTw]; rfl

@[simp, grind =] theorem tateTwist_monodromy (hp : (p : K₀) ≠ 0) (k : ℤ) :
    (tateTwist M hp k).monodromy = M.monodromy := by rw [tateTwist, rTw]

@[simp, grind =] theorem tateTwist_filtration (hp : (p : K₀) ≠ 0) (k i : ℤ) :
    (tateTwist M hp k).filtration i = M.filtration (i + k) := by rw [tateTwist, rTw]

/-- Additivity of Tate twists: `tateTwist (tateTwist M k₁) k₂ = tateTwist M (k₁ + k₂)`. -/
theorem tateTwist_tateTwist (hp : (p : K₀) ≠ 0) (k₁ k₂ : ℤ) :
    tateTwist (tateTwist M hp k₁) hp k₂ = tateTwist M hp (k₁ + k₂) := by
  ext x <;> [ (simp only [tateTwist_frobenius_apply, smul_smul, ← zpow_add₀ hp]; congr 2; ring);
    rfl; simp [add_assoc, add_comm k₂ k₁]]

end WithTT

private lemma zp1 {v : AVZ K₀} {c : K₀} (hc : v c = (1 : ℤ)) (k : ℤ) : v.intVal (c ^ k) = k := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have h1 : v.intVal c = 1 := WithTop.coe_injective ((v.coe_intVal_of_ne_zero hc0).trans hc)
  cases k with | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, v.intVal_pow_of_ne_zero hc0,
    h1, mul_one] | negSucc n => rw [Int.negSucc_eq, zpow_neg, v.intVal_inv, show (↑n + 1 : ℤ) =
      ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast, v.intVal_pow_of_ne_zero hc0, h1]; push_cast; ring

variable [FiniteDimensional K₀ D]

private lemma nSL (φ : D ≃ₛₗ[σ.toRingHom] D) (c : K₀ˣ) {v : AVZ K₀} : (sSL c φ).newtonEndpoint v =
    φ.newtonEndpoint v + v.intVal (c : K₀) * (finrank K₀ D : ℤ) := by
  let b := finBasis K₀ D; have hm : b.semilinearToMatrix (sSL c φ).toLinearMap =
      (c : K₀) • b.semilinearToMatrix φ.toLinearMap := by
    ext i j; change b.repr ((c : K₀) • φ (b j)) i = _; simp [smul_eq_mul]; rfl
  rw [leNd, mbNd, hm, Matrix.det_smul, Fintype.card_fin, v.intVal_mul_of_ne_zero (pow_ne_zero _
    c.ne_zero) (b.det_semilinearToMatrix_ne_zero φ), v.intVal_pow_of_ne_zero c.ne_zero, leNd,
    mbNd]; ring

private lemma hSh {F : ℤ → Submodule K (K ⊗[K₀] D)} (hF : IsESD F) (k : ℤ) :
    sHE (fun i ↦ F (i + k)) = sHE F - k * (finrank K₀ D :
    ℤ) := by
  obtain ⟨b, w, hw⟩ := hF.exists_isAdaptedZBasis
  have hw' : IsAdaptedZBasis (fun i ↦ F (i + k)) b (fun s ↦ w s - k) := fun i ↦ by
    dsimp; rw [hw (i + k)]; congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨s, _, h⟩ ↦ ⟨s, by omega, h⟩, fun ⟨s, _, h⟩ ↦ ⟨s, by omega, h⟩⟩
  rw [hw'.hodgeEndpoint_eq_sum, hw.hodgeEndpoint_eq_sum, sSd, sCs, cUv, Fintype.card_fin,
    nsmul_eq_mul, mul_comm _ k]; congr 2; exact congrArg Int.ofNat finrank_baseChange

private lemma rtD (N : FMod p K₀ σ K D) (c : K₀ˣ) (k : ℤ) {v : AVZ K₀} (hvc : v.intVal (c : K₀) =
    -k) : (rTw N c k).hodgeEndpoint - (rTw N c k).newtonEndpoint v = N.hodgeEndpoint -
    N.newtonEndpoint v := by
  rw [hEd, nEd, show (rTw N c k).filtration = fun i ↦ N.filtration (i + k) from rfl, show (rTw N c
    k).frobenius = sSL c N.frobenius from rfl, hSh (fESD N) k, nSL, hvc, ← hEd, ← nEd]; ring

private lemma rtWA (M : FMod p K₀ σ K D) (c : K₀ˣ) (k : ℤ) {v : AVZ K₀} (hvc : v.intVal (c : K₀) =
    -k) : (rTw M c k).IsWeaklyAdmissible v ↔ M.IsWeaklyAdmissible v := by
  have hstab (D' : Submodule K₀ D) : (rTw M c k).IsPhiNStable D' ↔ M.IsPhiNStable D' :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ (inv_smul_smul₀ c.ne_zero (M.frobenius x)) ▸
      D'.smul_mem (c : K₀)⁻¹ (h1 x hx), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ D'.smul_mem _ (h1 x hx),
      h2⟩⟩
  have hsub (D' h1) := (show (rTw M c k).subobject D' ((hstab D').mpr h1) =
    rTw (M.subobject D' h1) c k by ext <;> rfl) ▸ rtD (M.subobject D' h1) c k hvc
  have := rtD M c k hvc; rw [isWeaklyAdmissible_iff, isWeaklyAdmissible_iff]
  exact ⟨fun ⟨_, hle⟩ ↦ ⟨by omega, fun D' h1 ↦ by
    have := hle D' ((hstab D').mpr h1); have := hsub D' h1; omega⟩, fun ⟨_, hle⟩ ↦ ⟨by omega,
    fun D' h2 ↦ by have h1 := (hstab D').mp h2; have := hle D' h1; have := hsub D' h1; omega⟩⟩

variable (M : FilteredPhiNModule p K₀ σ K D)

/-- Shift formula for `newtonEndpoint` under Tate twist. -/
theorem newtonEndpoint_tateTwist {hp : (p : K₀) ≠ 0} (k : ℤ) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v (p : K₀) = (1 : ℤ)) : (tateTwist M hp k).newtonEndpoint v = M.newtonEndpoint v - k *
    (finrank K₀ D : ℤ) := by
  rw [tateTwist, nEd, show (rTw M _ k).frobenius = sSL _ M.frobenius from rfl, nSL, Units.val_mk0,
    zp1 hv (-k), ← nEd]; ring

/-- Shift formula for `hodgeEndpoint` under Tate twist. -/
theorem hodgeEndpoint_tateTwist (hp : (p : K₀) ≠ 0) (k : ℤ) : (tateTwist M hp k).hodgeEndpoint =
    M.hodgeEndpoint - k * (finrank K₀ D : ℤ) := by
  rw [tateTwist, hEd, show (rTw M _ k).filtration = fun i ↦ M.filtration (i + k) from rfl, hSh
    (fESD M) k, ← hEd]

/-- Weak admissibility is invariant under Tate twist. -/
theorem isWeaklyAdmissible_tateTwist_iff {hp : (p : K₀) ≠ 0} (k : ℤ)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v (p : K₀) = (1 : ℤ)) :
    (tateTwist M hp k).IsWeaklyAdmissible v ↔ M.IsWeaklyAdmissible v :=
  rtWA M _ k (by simpa using zp1 hv (-k))

end TateTwistAndScalarTwist

end ModCtx

section SharedHelpers

variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K]
  {D₁ D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]

/-- Invariance of Newton endpoint under linear equivalence intertwining Frobenius. -/
theorem newtonEndpoint_eq_of_equiv [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂]
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (e : D₁ ≃ₗ[K₀] D₂) (φ₁ : D₁ ≃ₛₗ[σ.toRingHom] D₁) (φ₂ : D₂ ≃ₛₗ[σ.toRingHom] D₂)
    (hφ : ∀ x, φ₂ (e x) = e (φ₁ x)) : φ₂.newtonEndpoint v = φ₁.newtonEndpoint v := nEq hv e φ₁ φ₂ hφ

/-- Hodge endpoint of a `k`-shifted exhaustive separated decreasing filtration. -/
theorem hodgeEndpoint_shift [FiniteDimensional K₀ D₁] {F : ℤ → Submodule K (K ⊗[K₀] D₁)}
    (hF : Submodule.IsExhaustiveSeparatedDecreasing F) (k : ℤ) :
    Submodule.hodgeEndpoint (fun i ↦ F (i + k)) =
      Submodule.hodgeEndpoint F - k * (Module.finrank K₀ D₁ : ℤ) := hSh hF k

/-- Frobenius of `M₁ ⊕ M₂` restricts along `LinearMap.inl` to `M₁.frobenius`. -/
theorem directSum_frobenius_inl (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) (x : D₁) :
    (directSum M₁ M₂).frobenius (LinearMap.inl K₀ D₁ D₂ x) =
      LinearMap.inl K₀ D₁ D₂ (M₁.frobenius x) := dF₁ M₁ M₂ x

/-- Monodromy of `M₁ ⊕ M₂` restricts along `LinearMap.inl` to `M₁.monodromy`. -/
theorem directSum_monodromy_inl (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) (x : D₁) :
    (directSum M₁ M₂).monodromy (LinearMap.inl K₀ D₁ D₂ x) =
      LinearMap.inl K₀ D₁ D₂ (M₁.monodromy x) := dM₁ M₁ M₂ x

/-- Pulling back direct-sum filtration along `LinearMap.inl` gives `M₁.filtration`. -/
theorem directSum_filtration_comap_inl (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) (i : ℤ) :
    ((directSum M₁ M₂).filtration i).comap ((LinearMap.inl K₀ D₁ D₂).baseChange K) =
      M₁.filtration i := ds_inl M₁ M₂ i

/-- Pulling back direct-sum filtration along `LinearMap.inr` gives `M₂.filtration`. -/
theorem directSum_filtration_comap_inr (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) (i : ℤ) :
    ((directSum M₁ M₂).filtration i).comap ((LinearMap.inr K₀ D₁ D₂).baseChange K) =
      M₂.filtration i := ds_inr M₁ M₂ i

/-- Pushing forward direct-sum filtration along `LinearMap.snd` gives `M₂.filtration`. -/
theorem directSum_filtration_map_snd (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) (i : ℤ) :
    ((directSum M₁ M₂).filtration i).map ((LinearMap.snd K₀ D₁ D₂).baseChange K) =
      M₂.filtration i := ds_snd M₁ M₂ i

end SharedHelpers

section SwapWitness

open Padic (addValuation)

variable (p : ℕ) [hp : Fact p.Prime]

/-- Nontrivial endomorphism of `swapPadicModule p`. -/
noncomputable def swapDiagEndo : Hom (swapPadicModule p) (swapPadicModule p) :=
  { toLinearMap :=
      { toFun v := ![v 0 + v 1, v 0 + v 1],
        map_add' _ _ := by ext i; fin_cases i <;> simp [add_add_add_comm],
        map_smul' _ _ := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_add] },
    map_frobenius' v := by ext i; fin_cases i <;> exact add_comm (v _) (v _),
    map_monodromy' _ := by simp only [swapPadicModule_monodromy, LinearMap.zero_apply, map_zero],
    map_filtration' i := by rw [swFl, sZFa]; split_ifs; exacts [le_top, by simp] }

/-- Nontriviality, strictness, and kernel/image weak admissibility of `swapDiagEndo p`. -/
theorem swapDiagEndo_nontrivial : (swapDiagEndo p).kerSubmodule ≠ ⊥ ∧ (swapDiagEndo
    p).rangeSubmodule ≠ ⊤ ∧ (swapDiagEndo p).Strict ∧ ((swapPadicModule p).subobject (swapDiagEndo
    p).kerSubmodule (swapDiagEndo p).isPhiNStable_ker).IsWeaklyAdmissible addValuation ∧
    ((swapPadicModule p).subobject (swapDiagEndo p).rangeSubmodule (swapDiagEndo
    p).isPhiNStable_range).IsWeaklyAdmissible addValuation ∧ ((swapPadicModule p).quotient
    (swapDiagEndo p).rangeSubmodule (swapDiagEndo p).isPhiNStable_range).IsWeaklyAdmissible
    addValuation :=
  ⟨fun h ↦ by
     have hm : (![1, -1] : Fin 2 → ℚ_[p]) ∈ (swapDiagEndo p).kerSubmodule := by
       rw [Hom.kerSubmodule_def, mem_ker]; ext i; fin_cases i <;> simp [swapDiagEndo]
     rw [h, mem_bot] at hm; exact one_ne_zero (congrFun hm 0),
   fun h ↦ let ⟨_, hv⟩ : (![1, 0] : Fin 2 → ℚ_[p]) ∈ (swapDiagEndo p).rangeSubmodule :=
     h ▸ mem_top; one_ne_zero ((congrFun hv 0).symm.trans (congrFun hv 1)),
   strict_and_isWeaklyAdmissible_of_hom (AddValuation.isSigmaInvariant_id _) (wAsw p) (wAsw p) _⟩

end SwapWitness

end PaperLib.FilteredPhiNModule
