module

public import PaperLib.ModelTheory.Saturation.CountablyIncomplete
public import PaperLib.ModelTheory.Saturation.KappaOneStep
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.ModelTheory.Saturation.Basic
import PaperLib.ModelTheory.Saturation.SpecialModel
import PaperLib.ModelTheory.Saturation.SpecialMorphism
import PaperLib.ModelTheory.Saturation.TupleEquivalence
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Countable
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.LanguageMap
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Regular Ultrafilters, Keisler $\aleph_1$-Saturation, Cardinality Dichotomy, and Uniqueness

This module extends `PaperLib.ModelTheory.Saturation.CountablyIncomplete` and
`PaperLib.ModelTheory.Saturation.KappaOneStep` under standard Lean axioms, building directly on
the canonical upstream carriers `Filter.IsCountablyIncomplete`,
`FirstOrder.Language.IsFinitelySatisfiableOver`, and `FirstOrder.Language.IsLambdaSaturated`:

- **Countable incompleteness functoriality and $\kappa$-regular ultrafilters**
  (`namespace PaperLib.Ultrafilter`): nonprincipal ultrafilters on $\mathbb{N}$ are countably
  incomplete (`PaperLib.Ultrafilter.isCountablyIncomplete_of_nonprincipal_nat`),
  pullback/pushforward/equivalence functoriality
  (`PaperLib.Ultrafilter.isCountablyIncomplete_of_map`,
  `PaperLib.Ultrafilter.isCountablyIncomplete_map_of_injective`,
  `PaperLib.Ultrafilter.isCountablyIncomplete_map_equiv_iff`), and $\kappa$-regular ultrafilters
  (`PaperLib.Ultrafilter.IsRegular`), including monotonicity, functoriality, and the equivalence
  `PaperLib.Ultrafilter.isRegular_aleph0_iff_isCountablyIncomplete` between $\aleph_0$-regularity
  and countable incompleteness.
- **Keisler's $\aleph_1$-saturation for arbitrary languages and finite tuples**
  (`namespace PaperLib.FirstOrder.Language.Ultraproduct`): over any countably incomplete
  ultrafilter `U` and any language `L` (without assuming `Countable L.Symbols`), every countable
  finitely satisfiable partial $1$-type (`exists_realize_of_countable_isFinitelySatisfiableOver`)
  and partial $n$-type (`exists_realize_fin_tuple_of_countable_isFinitelySatisfiableOver`) over
  parameters in `(U : Filter I).Product M` is realized in `(U : Filter I).Product M`, proved via
  `Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem` and Łoś's theorem.
- **Cardinality dichotomy for countably incomplete ultraproducts**
  (`PaperLib.FirstOrder.Language.Ultraproduct.finite_or_continuum_le_card`): every countably
  incomplete ultraproduct of nonempty types is either finite or has cardinality at least the
  continuum $\mathfrak{c} = 2^{\aleph_0}$, with infinite ultraproduct and ultrapower corollaries.
- **Cantor back-and-forth uniqueness and $\kappa$-saturated uniqueness**
  (`namespace PaperLib.FirstOrder.Language`): explicit Cantor back-and-forth isomorphism for
  countable elementarily equivalent $\aleph_0$-saturated structures
  (`PaperLib.FirstOrder.Language.elementaryEquiv_countablySaturated_backForth`), uniqueness of
  elementarily equivalent $\kappa$-saturated structures of cardinality $\kappa$
  (`PaperLib.FirstOrder.Language.elementaryEquiv_kappaSaturated_nonempty_equiv`), and concrete
  positive and negative sharpness witnesses on `Filter.hyperfilter ℕ`, `pure 0`, and
  `Language.empty`.
-/

public section

/-! ### Section 1: Countably Incomplete Functoriality and Regular Ultrafilters -/

namespace PaperLib.Ultrafilter

open Cardinal Filter Set

universe u v

/-- Every nonprincipal ultrafilter on `ℕ` is countably incomplete, witnessed by the descending
chain `fun n ↦ Set.Ici n`. -/
theorem isCountablyIncomplete_of_nonprincipal_nat {U : Ultrafilter ℕ}
    (hU : ∀ n : ℕ, U ≠ pure n) : U.toFilter.IsCountablyIncomplete := by
  rw [Ultrafilter.isCountablyIncomplete_iff_exists_seq_iInter_eq_empty]
  refine ⟨fun n ↦ Set.Ici n, ?_, ?_⟩
  · intro n
    have hfin : ((Finset.range n : Finset ℕ) : Set ℕ) ∉ (U : Filter ℕ) := by
      intro hmem
      have hbi : (⋃ m ∈ (Finset.range n : Finset ℕ), ({m} : Set ℕ)) ∈ (U : Filter ℕ) := by
        convert hmem using 1
        ext k
        simp
      obtain ⟨m, -, hm⟩ :=
        (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).mp hbi
      exact hU m (Ultrafilter.coe_injective
        ((U.neBot.eq_pure_iff.mpr hm).trans (Ultrafilter.coe_pure m).symm))
    have hcompl : (((Finset.range n : Finset ℕ) : Set ℕ)ᶜ) ∈ (U : Filter ℕ) :=
      (Ultrafilter.compl_mem_iff_notMem).mpr hfin
    convert hcompl using 1
    ext k
    simp [Set.mem_Ici]
  · ext k
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨k + 1, Nat.lt_succ_self k⟩

/-- Countable incompleteness of ultrafilters pulls back along any map `f : I → J`. -/
theorem isCountablyIncomplete_of_map {I : Type u} {J : Type v} {U : Ultrafilter I}
    {f : I → J} (h : (U.map f).toFilter.IsCountablyIncomplete) :
    U.toFilter.IsCountablyIncomplete := by
  rw [Ultrafilter.isCountablyIncomplete_iff_exists_seq_iInter_eq_empty] at h ⊢
  rcases h with ⟨S, hmem, hempty⟩
  refine ⟨fun n ↦ f ⁻¹' S n, fun n ↦ hmem n, ?_⟩
  rw [← preimage_iInter, hempty, preimage_empty]

/-- Countable incompleteness of ultrafilters pushes forward along any injective map `f : I → J`. -/
theorem isCountablyIncomplete_map_of_injective {I : Type u} {J : Type v}
    {U : Ultrafilter I} {f : I → J} (hf : Function.Injective f)
    (h : U.toFilter.IsCountablyIncomplete) :
    (U.map f).toFilter.IsCountablyIncomplete := by
  rw [Ultrafilter.isCountablyIncomplete_iff_exists_seq_iInter_eq_empty] at h ⊢
  rcases h with ⟨S, hmem, hempty⟩
  refine ⟨fun n ↦ f '' S n, ?_, ?_⟩
  · intro n
    change f ⁻¹' (f '' S n) ∈ (U : Filter I)
    rw [preimage_image_eq _ hf]
    exact hmem n
  · ext y
    simp only [mem_iInter, mem_image, mem_empty_iff_false, iff_false]
    intro hy
    obtain ⟨x, -, hfx⟩ := hy 0
    have hx : x ∈ ⋂ n, S n := mem_iInter.mpr fun n ↦ by
      obtain ⟨x', hx', hfx'⟩ := hy n
      exact hf (hfx'.trans hfx.symm) ▸ hx'
    rw [hempty] at hx
    exact hx

/-- Countable incompleteness of ultrafilters is invariant under equivalences of the index type. -/
theorem isCountablyIncomplete_map_equiv_iff {I : Type u} {J : Type v}
    (e : I ≃ J) (U : Ultrafilter I) :
    (U.map e).toFilter.IsCountablyIncomplete ↔ U.toFilter.IsCountablyIncomplete :=
  ⟨isCountablyIncomplete_of_map, isCountablyIncomplete_map_of_injective e.injective⟩

/-- An ultrafilter `U` on `I` is *$\kappa$-regular* if there exists a family `(E a)_{a : α}` of
cardinality `#α = κ` of sets in `U` such that each `i : I` belongs to only finitely many `E a`. -/
def IsRegular {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) : Prop :=
  ∃ (α : Type u) (_ : #α = κ) (E : α → Set I),
    (∀ a, E a ∈ (U : Filter I)) ∧ ∀ i : I, {a : α | i ∈ E a}.Finite

/-- Unfolding characterization of `PaperLib.Ultrafilter.IsRegular`. -/
@[grind =]
theorem isRegular_iff {I : Type u} {U : Ultrafilter I} {κ : Cardinal.{u}} :
    IsRegular U κ ↔
      ∃ (α : Type u) (_ : #α = κ) (E : α → Set I),
        (∀ a, E a ∈ (U : Filter I)) ∧ ∀ i : I, {a : α | i ∈ E a}.Finite :=
  Iff.rfl

/-- Definitional equality for `PaperLib.Ultrafilter.IsRegular`. -/
theorem isRegular_def {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) :
    IsRegular U κ =
      (∃ (α : Type u) (_ : #α = κ) (E : α → Set I),
        (∀ a, E a ∈ (U : Filter I)) ∧ ∀ i : I, {a : α | i ∈ E a}.Finite) :=
  propext isRegular_iff

/-- Every ultrafilter is $0$-regular, witnessed by the empty index type. -/
@[simp]
theorem isRegular_zero {I : Type u} (U : Ultrafilter I) : IsRegular U 0 :=
  ⟨PEmpty.{u + 1}, Cardinal.mk_eq_zero _, PEmpty.elim, fun a ↦ a.elim, fun _ ↦ Set.toFinite _⟩

/-- Regularity of ultrafilters is downward monotone in the cardinal `κ`. -/
theorem IsRegular.mono {I : Type u} {U : Ultrafilter I} {κ₁ κ₂ : Cardinal.{u}}
    (hle : κ₁ ≤ κ₂) (h : IsRegular U κ₂) : IsRegular U κ₁ := by
  rcases h with ⟨α₂, hα₂, E, hmem, hfin⟩
  have hle' : #(κ₁.out) ≤ #α₂ := by
    rw [Cardinal.mk_out, hα₂]
    exact hle
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle'
  refine ⟨κ₁.out, Cardinal.mk_out κ₁, fun a ↦ E (f a), fun a ↦ hmem (f a), fun i ↦ ?_⟩
  exact (hfin i).preimage f.injective.injOn

/-- An ultrafilter is $\aleph_0$-regular if and only if it is countably incomplete. -/
theorem isRegular_aleph0_iff_isCountablyIncomplete {I : Type u} (U : Ultrafilter I) :
    IsRegular U ℵ₀ ↔ U.toFilter.IsCountablyIncomplete := by
  constructor
  · rintro ⟨α, hα, E, hmem, hfin⟩
    rw [Ultrafilter.isCountablyIncomplete_iff_exists_seq_iInter_eq_empty]
    have hcard : #(ULift.{u} ℕ) = #α := by
      rw [hα, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    let f : ℕ ≃ α := Equiv.ulift.symm.trans e
    refine ⟨fun n ↦ E (f n), fun n ↦ hmem (f n), ?_⟩
    ext i
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hi
    have hsub : range f ⊆ {a : α | i ∈ E a} := by
      rintro _ ⟨n, rfl⟩
      exact hi n
    exact (Set.infinite_range_of_injective f.injective) ((hfin i).subset hsub)
  · intro hU
    obtain ⟨D, hanti, hmem, hempty⟩ :=
      Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq.mp hU
    refine ⟨ULift.{u} ℕ, ?_, fun a ↦ D a.down, fun a ↦ hmem a.down, fun i ↦ ?_⟩
    · rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    · have hnot : ¬ ∀ n, i ∈ D n := by
        intro hall
        have hi : i ∈ ⋂ n, D n := mem_iInter.mpr hall
        rw [hempty] at hi
        exact hi
      obtain ⟨N, hN⟩ := not_forall.mp hnot
      have hsub : {a : ULift.{u} ℕ | i ∈ D a.down} ⊆ ULift.up '' Set.Iio N := by
        intro a ha
        refine ⟨a.down, ?_, rfl⟩
        by_contra hge
        exact hN (hanti (not_lt.mp hge) ha)
      exact ((Set.finite_Iio N).image ULift.up).subset hsub

/-- Every $\kappa$-regular ultrafilter with $\aleph_0 \le \kappa$ is countably incomplete. -/
theorem IsRegular.isCountablyIncomplete {I : Type u} {U : Ultrafilter I}
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h : IsRegular U κ) :
    U.toFilter.IsCountablyIncomplete :=
  (isRegular_aleph0_iff_isCountablyIncomplete U).mp (h.mono hκ)

/-- There exists an $\aleph_0$-regular ultrafilter on `ℕ` (witnessed by `Filter.hyperfilter ℕ`). -/
theorem exists_isRegular_nat_aleph0 : ∃ U : Ultrafilter ℕ, IsRegular U ℵ₀ :=
  ⟨Filter.hyperfilter ℕ, (isRegular_aleph0_iff_isCountablyIncomplete _).mpr
    (Ultrafilter.isCountablyIncomplete_of_le_cofinite Filter.hyperfilter_le_cofinite)⟩

/-- No principal ultrafilter is $\kappa$-regular for any infinite cardinal $\kappa$. -/
@[simp]
theorem not_isRegular_pure {I : Type u} (i : I) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ¬ IsRegular (pure i : Ultrafilter I) κ :=
  fun h ↦ Filter.not_isCountablyIncomplete_pure i (h.isCountablyIncomplete hκ)

/-- Regularity of ultrafilters pulls back along any map `f : I → J` at the same universe level. -/
theorem IsRegular.of_map {I J : Type u} {U : Ultrafilter I} {f : I → J} {κ : Cardinal.{u}}
    (h : IsRegular (U.map f) κ) : IsRegular U κ := by
  rcases h with ⟨α, hα, E, hmem, hfin⟩
  exact ⟨α, hα, fun a ↦ f ⁻¹' E a, fun a ↦ hmem a, fun i ↦ hfin (f i)⟩

/-- Regularity of ultrafilters pushes forward along any injective map `f : I → J` at the same
universe level. -/
theorem IsRegular.map_of_injective {I J : Type u} {U : Ultrafilter I} {f : I → J}
    (hf : Function.Injective f) {κ : Cardinal.{u}} (h : IsRegular U κ) :
    IsRegular (U.map f) κ := by
  rcases h with ⟨α, hα, E, hmem, hfin⟩
  refine ⟨α, hα, fun a ↦ f '' E a, ?_, ?_⟩
  · intro a
    change f ⁻¹' (f '' E a) ∈ (U : Filter I)
    rw [preimage_image_eq _ hf]
    exact hmem a
  · intro j
    by_cases hj : ∃ i, f i = j
    · rcases hj with ⟨i, rfl⟩
      have hset : {a : α | f i ∈ f '' E a} = {a : α | i ∈ E a} := by
        ext a
        exact hf.mem_set_image
      rw [hset]
      exact hfin i
    · have hset : {a : α | j ∈ f '' E a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨i, -, rfl⟩
        exact hj ⟨i, rfl⟩
      rw [hset]
      exact finite_empty

/-- Regularity of ultrafilters is invariant under equivalences of the index type. -/
theorem isRegular_map_equiv_iff {I J : Type u} (e : I ≃ J) (U : Ultrafilter I) (κ : Cardinal.{u}) :
    IsRegular (U.map e) κ ↔ IsRegular U κ :=
  ⟨IsRegular.of_map, IsRegular.map_of_injective e.injective⟩

end PaperLib.Ultrafilter

/-! ### Section 2: Keisler's $\aleph_1$-Saturation and Cardinality Dichotomy for Ultraproducts -/

section
open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace PaperLib.FirstOrder.Language.Ultraproduct

section AlephOneSaturation

universe u v u₁ w w' w''

/-- General countable partial-type realization over arbitrary variable index `K` in a countably
incomplete ultraproduct, proved via `Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem`
and Łoś's theorem without any countability hypothesis on `L`. -/
private lemma realize_countable_type_aux
    {L : Language.{u, v}} {I : Type u₁} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete)
    (M : I → Type w) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    {J : Type w'} {K : Type w''}
    (a : J → (U : Filter I).Product M)
    (p : Set (L.Formula (J ⊕ K)))
    (hp_count : p.Countable)
    (hp_fs : L.IsFinitelySatisfiableOver a p) :
    ∃ c : K → (U : Filter I).Product M, ∀ φ ∈ p, φ.Realize (Sum.elim a c) := by
  classical
  by_cases hpe : p = ∅
  · subst hpe
    exact ⟨fun _ ↦ ((fun i ↦ Classical.arbitrary (M i)) : (U : Filter I).Product M),
      fun _ h ↦ h.elim⟩
  · have hp_ne : p.Nonempty := Set.nonempty_iff_ne_empty.mpr hpe
    obtain ⟨f, hf_range⟩ := hp_count.exists_eq_range hp_ne
    have hrep_ex : ∀ j : J, ∃ r : ∀ i, M i, (r : (U : Filter I).Product M) = a j :=
      fun j ↦ Quotient.exists_rep (a j)
    let rep : J → ∀ i, M i := fun j ↦ Classical.choose (hrep_ex j)
    have hrep : ∀ j : J, (rep j : (U : Filter I).Product M) = a j :=
      fun j ↦ Classical.choose_spec (hrep_ex j)
    let R : ℕ → ∀ i, Set (K → M i) := fun n i ↦
      {m : K → M i | (f n).Realize (Sum.elim (fun j ↦ rep j i) m)}
    have hR : ∀ k : ℕ, ∀ᶠ i in U.toFilter, ∃ m : K → M i, ∀ n ≤ k, m ∈ R n i := by
      intro k
      let s : Finset (L.Formula (J ⊕ K)) := (Finset.range (k + 1)).image f
      have hs : (↑s : Set (L.Formula (J ⊕ K))) ⊆ p := by
        intro φ hφ
        rw [hf_range]
        rcases Finset.mem_image.mp hφ with ⟨n, -, rfl⟩
        exact mem_range_self n
      obtain ⟨c_k, hc_k⟩ := (isFinitelySatisfiableOver_iff.mp hp_fs) s hs
      have hck_ex : ∀ z : K, ∃ r : ∀ i, M i, (r : (U : Filter I).Product M) = c_k z :=
        fun z ↦ Quotient.exists_rep (c_k z)
      let g_k : K → ∀ i, M i := fun z ↦ Classical.choose (hck_ex z)
      have hg_k : ∀ z : K, (g_k z : (U : Filter I).Product M) = c_k z :=
        fun z ↦ Classical.choose_spec (hck_ex z)
      have hfn_mem : ∀ n ∈ Finset.range (k + 1),
          {i : I | (f n).Realize (Sum.elim (fun j ↦ rep j i) (fun z ↦ g_k z i))} ∈
            (U : Filter I) := by
        intro n hn
        have hreal : (f n).Realize (Sum.elim a c_k) :=
          hc_k (f n) (Finset.mem_image.mpr ⟨n, hn, rfl⟩)
        let x : J ⊕ K → ∀ i, M i := Sum.elim rep g_k
        have hx_cast : (fun w ↦ (x w : (U : Filter I).Product M)) = Sum.elim a c_k := by
          ext (j | z)
          · exact hrep j
          · exact hg_k z
        have hlos := (Ultraproduct.realize_formula_cast (u := U) (M := M) (f n) x).mp
          (hx_cast.symm ▸ hreal)
        refine Filter.mem_of_superset hlos fun i hi ↦ ?_
        have hxi : (fun w ↦ x w i) = Sum.elim (fun j ↦ rep j i) (fun z ↦ g_k z i) := by
          ext (j | z) <;> rfl
        dsimp only [Set.mem_ofPred_eq]
        rw [← hxi]
        exact hi
      have hinter : (⋂ n ∈ Finset.range (k + 1),
          {i : I | (f n).Realize (Sum.elim (fun j ↦ rep j i) (fun z ↦ g_k z i))}) ∈
            (U : Filter I) :=
        (Filter.biInter_finset_mem (Finset.range (k + 1))).mpr hfn_mem
      refine Filter.mem_of_superset hinter fun i hi ↦ ?_
      simp only [mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hi
      exact ⟨fun z ↦ g_k z i, fun n hn ↦ hi n (Nat.lt_succ_of_le hn)⟩
    have : ∀ i : I, Nonempty (K → M i) := fun i ↦ ⟨fun _ ↦ Classical.arbitrary (M i)⟩
    obtain ⟨diag, hdiag⟩ := Ultrafilter.IsCountablyIncomplete.exists_forall_eventually_mem hU R hR
    refine ⟨fun z ↦ ((fun i ↦ diag i z) : (U : Filter I).Product M), fun φ hφ ↦ ?_⟩
    rw [hf_range] at hφ
    rcases hφ with ⟨n, rfl⟩
    let x : J ⊕ K → ∀ i, M i := Sum.elim rep (fun z i ↦ diag i z)
    have hx_cast : (fun w ↦ (x w : (U : Filter I).Product M)) =
        Sum.elim a (fun z ↦ ((fun i ↦ diag i z) : (U : Filter I).Product M)) := by
      ext (j | z)
      · exact hrep j
      · rfl
    rw [← hx_cast]
    refine (Ultraproduct.realize_formula_cast (u := U) (M := M) (f n) x).mpr ?_
    refine (hdiag n).mono fun i hi ↦ ?_
    have hxi : (fun w ↦ x w i) = Sum.elim (fun j ↦ rep j i) (diag i) := by
      ext (j | z) <;> rfl
    rwa [hxi]

/-- **Keisler's $\aleph_1$-saturation theorem for arbitrary languages**: over any countably
incomplete ultrafilter `U` and any language `L` (not necessarily countable), every countable
finitely satisfiable partial $1$-type over any parameter tuple in `(U : Filter I).Product M` is
realized in `(U : Filter I).Product M`. -/
theorem exists_realize_of_countable_isFinitelySatisfiableOver
    {L : Language.{u, v}} {I : Type u₁} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete)
    (M : I → Type w) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    {J : Type w'} (a : J → (U : Filter I).Product M)
    (p : Set (L.Formula (J ⊕ Unit))) (hp_count : p.Countable)
    (hp_fs : L.IsFinitelySatisfiableOver a p) :
    ∃ c : (U : Filter I).Product M, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) := by
  obtain ⟨c, hc⟩ := realize_countable_type_aux hU M a p hp_count hp_fs
  refine ⟨c (), fun φ hφ ↦ ?_⟩
  have hceq : (fun _ : Unit ↦ c ()) = c := funext fun _ ↦ rfl
  rw [hceq]
  exact hc φ hφ

/-- **Finite-tuple Keisler saturation**: over any countably incomplete ultrafilter `U` and any
language `L`, every countable finitely satisfiable partial $n$-type over any parameter tuple in
`(U : Filter I).Product M` is realized by an $n$-tuple in `(U : Filter I).Product M`. -/
theorem exists_realize_fin_tuple_of_countable_isFinitelySatisfiableOver
    {L : Language.{u, v}} {I : Type u₁} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete)
    (M : I → Type w) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    {J : Type w'} {n : ℕ} (a : J → (U : Filter I).Product M)
    (p : Set (L.Formula (J ⊕ Fin n))) (hp_count : p.Countable)
    (hp_fs : L.IsFinitelySatisfiableOver a p) :
    ∃ c : Fin n → (U : Filter I).Product M, ∀ φ ∈ p, φ.Realize (Sum.elim a c) :=
  realize_countable_type_aux hU M a p hp_count hp_fs

/-- **Keisler's $\aleph_1$-saturation for ultrapowers over arbitrary languages**: over any countably
incomplete ultrafilter `U` and any language `L`, every countable finitely satisfiable partial
$1$-type over parameters in the ultrapower of a nonempty structure `M` is realized. -/
theorem ultrapower_exists_realize_of_countable_isFinitelySatisfiableOver
    {L : Language.{u, v}} {I : Type u₁} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete)
    (M : Type w) [L.Structure M] [Nonempty M]
    {J : Type w'} (a : J → (U : Filter I).Product (fun _ : I ↦ M))
    (p : Set (L.Formula (J ⊕ Unit))) (hp_count : p.Countable)
    (hp_fs : L.IsFinitelySatisfiableOver a p) :
    ∃ c : (U : Filter I).Product (fun _ : I ↦ M),
      ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) :=
  exists_realize_of_countable_isFinitelySatisfiableOver hU (fun _ ↦ M) a p hp_count hp_fs

end AlephOneSaturation

section CardinalityDichotomy

universe u w

/-- If `{i | Nonempty (Fin m ↪ M i)}` fails to belong to `U`, then `(U : Filter I).Product M` is
finite. -/
private lemma finite_of_notMem_fin_embedding
    {I : Type u} {U : Ultrafilter I} {M : I → Type w} [∀ i, Nonempty (M i)]
    {m : ℕ} (hnot : {i : I | Nonempty (Fin m ↪ M i)} ∉ (U : Filter I)) :
    Finite ((U : Filter I).Product M) := by
  classical
  have hcompl : ({i : I | Nonempty (Fin m ↪ M i)}ᶜ) ∈ (U : Filter I) :=
    Ultrafilter.compl_mem_iff_notMem.mpr hnot
  have hsub : ({i : I | Nonempty (Fin m ↪ M i)}ᶜ) ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin m)), {i : I | Nonempty (M i ≃ Fin k.val)} := by
    intro i hi
    simp only [mem_compl_iff, Set.mem_ofPred_eq] at hi
    have hfin : Finite (M i) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      exact hi ⟨(Fin.valEmbedding (n := m)).trans (Infinite.natEmbedding (M i))⟩
    let _ : Fintype (M i) := Fintype.ofFinite (M i)
    have hlt : Fintype.card (M i) < m := by
      by_contra hge
      have hle : m ≤ Fintype.card (M i) := not_lt.mp hge
      exact hi ⟨(Fin.castLEEmb hle).trans (Fintype.equivFin (M i)).symm.toEmbedding⟩
    refine mem_iUnion₂.mpr ⟨⟨Fintype.card (M i), hlt⟩, Finset.mem_univ _, ?_⟩
    exact ⟨Fintype.equivFin (M i)⟩
  have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin m)),
      {i : I | Nonempty (M i ≃ Fin k.val)}) ∈ (U : Filter I) :=
    Filter.mem_of_superset hcompl hsub
  obtain ⟨k, -, hS⟩ :=
    (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).mp hunion
  let S : Set I := {i : I | Nonempty (M i ≃ Fin k.val)}
  let e : ∀ i : I, i ∈ S → (M i ≃ Fin k.val) := fun i hi ↦ Classical.choice hi
  let ψ : Fin k.val → (U : Filter I).Product M := fun j ↦
    ((fun i ↦ if hi : i ∈ S then (e i hi).symm j else Classical.arbitrary (M i)) :
      (U : Filter I).Product M)
  have hψ_surj : Function.Surjective ψ := by
    intro x
    obtain ⟨rep, rfl⟩ := Quotient.exists_rep x
    have hcov : S ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin k.val)),
        {i : I | ∃ hi : i ∈ S, e i hi (rep i) = j} := by
      intro i hi
      exact mem_iUnion₂.mpr ⟨e i hi (rep i), Finset.mem_univ _, ⟨hi, rfl⟩⟩
    have hunion' : (⋃ j ∈ (Finset.univ : Finset (Fin k.val)),
        {i : I | ∃ hi : i ∈ S, e i hi (rep i) = j}) ∈ (U : Filter I) :=
      Filter.mem_of_superset hS hcov
    obtain ⟨j, -, hT⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).mp hunion'
    refine ⟨j, Quotient.sound ?_⟩
    change ∀ᶠ i in (U : Filter I),
      (if hi : i ∈ S then (e i hi).symm j else Classical.arbitrary (M i)) = rep i
    refine Filter.mem_of_superset hT fun i ⟨hi, hij⟩ ↦ ?_
    simp [hi, ← hij]
  exact Finite.of_surjective ψ hψ_surj

/-- In an infinite ultraproduct, for every `m : ℕ` almost all factors admit an embedding of
`Fin m`. -/
theorem eventually_fin_embedding_of_infinite
    {I : Type u} {U : Ultrafilter I} {M : I → Type w} [∀ i, Nonempty (M i)]
    (hinf : Infinite ((U : Filter I).Product M)) (m : ℕ) :
    {i : I | Nonempty (Fin m ↪ M i)} ∈ (U : Filter I) := by
  by_contra hnot
  exact absurd (finite_of_notMem_fin_embedding hnot)
    (not_finite_iff_infinite.mpr hinf)

/-- **Cardinality dichotomy for countably incomplete ultraproducts**: over any countably
incomplete ultrafilter `U`, every ultraproduct of nonempty types is either finite or has
cardinality at least the continuum $\mathfrak{c} = 2^{\aleph_0}$. -/
theorem finite_or_continuum_le_card
    {I : Type u} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    (M : I → Type w) [∀ i, Nonempty (M i)] :
    Finite ((U : Filter I).Product M) ∨
      (Cardinal.continuum : Cardinal.{max u w}) ≤ #((U : Filter I).Product M) := by
  classical
  rcases finite_or_infinite ((U : Filter I).Product M) with hfin | hinf
  · exact Or.inl hfin
  · right
    have hC : ∀ n : ℕ, {i : I | Nonempty ((Fin n → Bool) ↪ M i)} ∈ (U : Filter I) := by
      intro n
      have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
        simp
      let eqv : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard
      refine Filter.mem_of_superset
        (eventually_fin_embedding_of_infinite hinf (2 ^ n)) fun i ⟨emb⟩ ↦ ?_
      exact ⟨eqv.toEmbedding.trans emb⟩
    obtain ⟨D, hD_anti, hD_mem, hD_empty⟩ :=
      Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq.mp hU
    let E : ℕ → Set I := fun n ↦ D n ∩ ⋂ k ∈ Finset.range (n + 1),
      {i : I | Nonempty ((Fin k → Bool) ↪ M i)}
    have hE_mem : ∀ n : ℕ, E n ∈ (U : Filter I) := fun n ↦
      Filter.inter_mem (hD_mem n)
        ((Filter.biInter_finset_mem (Finset.range (n + 1))).mpr fun k _ ↦ hC k)
    have hE_anti : Antitone E := by
      intro m n hle i ⟨hiD, hiC⟩
      refine ⟨hD_anti hle hiD, ?_⟩
      simp only [mem_iInter, Finset.mem_range] at hiC ⊢
      intro k hk
      exact hiC k (lt_of_lt_of_le hk (Nat.add_le_add_right hle 1))
    have hE_not_all : ∀ i : I, ∃ r : ℕ, i ∉ E r := by
      intro i
      by_contra hall
      push Not at hall
      have hiD : i ∈ ⋂ n, D n := mem_iInter.mpr fun n ↦ (hall n).1
      rw [hD_empty] at hiD
      exact hiD
    let rank : I → ℕ := fun i ↦ Nat.find (hE_not_all i)
    have hrank_emb : ∀ i : I, rank i ≠ 0 → Nonempty ((Fin (rank i - 1) → Bool) ↪ M i) := by
      intro i hne0
      have hlt : rank i - 1 < rank i := Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.one_pos
      have hiE : i ∈ E (rank i - 1) := by
        by_contra hnot
        exact Nat.find_min (hE_not_all i) hlt hnot
      have hiC := hiE.2
      simp only [mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hiC
      exact hiC (rank i - 1) (Nat.lt_succ_self _)
    let Φ_rep : (ℕ → Bool) → ∀ i : I, M i := fun f i ↦
      if h : rank i = 0 then Classical.arbitrary (M i)
      else (Classical.choice (hrank_emb i h)) (fun j : Fin (rank i - 1) ↦ f j.val)
    let Φ : (ℕ → Bool) → (U : Filter I).Product M := fun f ↦ (Φ_rep f : (U : Filter I).Product M)
    have hΦ_inj : Function.Injective Φ := by
      intro f g hfg
      by_contra hne
      have hex : ∃ n : ℕ, f n ≠ g n := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨n, hn⟩ := hex
      have heq_mem : {i : I | Φ_rep f i = Φ_rep g i} ∈ (U : Filter I) := Quotient.exact hfg
      have hdisj : (E (n + 1) ∩ {i : I | Φ_rep f i = Φ_rep g i}) = ∅ := by
        ext i
        simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hiE hfeq
        have hgt : n + 1 < rank i := by
          by_contra hle
          exact Nat.find_spec (hE_not_all i) (hE_anti (not_lt.mp hle) hiE)
        have hne0 : rank i ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hgt)
        have hnlt : n < rank i - 1 := by omega
        dsimp only [Φ_rep] at hfeq
        split_ifs at hfeq with h0
        · exact absurd h0 hne0
        · have hfun := (Classical.choice (hrank_emb i h0)).injective hfeq
          exact hn (congrFun hfun ⟨n, hnlt⟩)
      have hempty_mem : (∅ : Set I) ∈ (U : Filter I) := by
        rw [← hdisj]
        exact Filter.inter_mem (hE_mem (n + 1)) heq_mem
      exact Filter.empty_notMem (U : Filter I) hempty_mem
    have hcard_fun : #(ℕ → Bool) = (Cardinal.continuum : Cardinal.{0}) := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
        Cardinal.lift_ofNat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
    have hlift : (Cardinal.continuum : Cardinal.{max u w}) =
        #(ULift.{max u w} (ℕ → Bool)) := by
      rw [Cardinal.mk_uLift, hcard_fun, Cardinal.lift_continuum]
    rw [hlift]
    exact Cardinal.mk_le_of_injective (f := Φ ∘ ULift.down)
      (hΦ_inj.comp ULift.down_injective)

/-- Every infinite countably incomplete ultraproduct has cardinality at least the continuum
$\mathfrak{c} = 2^{\aleph_0}$. -/
theorem continuum_le_card_of_infinite
    {I : Type u} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    (M : I → Type w) [∀ i, Nonempty (M i)]
    (hinf : Infinite ((U : Filter I).Product M)) :
    (Cardinal.continuum : Cardinal.{max u w}) ≤ #((U : Filter I).Product M) :=
  (finite_or_continuum_le_card hU M).resolve_left (not_finite_iff_infinite.mpr hinf)

/-- Every countably incomplete ultrapower of an infinite type has cardinality at least the
continuum $\mathfrak{c} = 2^{\aleph_0}$. -/
theorem ultrapower_continuum_le_card_of_infinite
    {I : Type u} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    (M : Type w) [Infinite M] :
    (Cardinal.continuum : Cardinal.{max u w}) ≤
      #((U : Filter I).Product (fun _ : I ↦ M)) := by
  have hinj : Function.Injective
      (fun m : M ↦ ((fun _ : I ↦ m) : (U : Filter I).Product (fun _ : I ↦ M))) := by
    intro m₁ m₂ hm
    have hmem : {_i : I | m₁ = m₂} ∈ (U : Filter I) := Quotient.exact hm
    by_contra hne
    have hset : {_i : I | m₁ = m₂} = ∅ := by ext i; simp [hne]
    rw [hset] at hmem
    exact Filter.empty_notMem (U : Filter I) hmem
  have : Infinite ((U : Filter I).Product (fun _ : I ↦ M)) := Infinite.of_injective _ hinj
  exact continuum_le_card_of_infinite hU (fun _ ↦ M) inferInstance

/-- Every countably incomplete ultrapower of an infinite type is uncountable. -/
theorem ultrapower_uncountable_of_infinite
    {I : Type u} {U : Ultrafilter I} (hU : U.toFilter.IsCountablyIncomplete)
    (M : Type w) [Infinite M] :
    ¬ Countable ((U : Filter I).Product (fun _ : I ↦ M)) := by
  intro hcount
  have hle : #((U : Filter I).Product (fun _ : I ↦ M)) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hcont : (Cardinal.continuum : Cardinal.{max u w}) ≤ ℵ₀ :=
    (ultrapower_continuum_le_card_of_infinite hU M).trans hle
  exact not_lt_of_ge hcont Cardinal.aleph0_lt_continuum

end CardinalityDichotomy

end PaperLib.FirstOrder.Language.Ultraproduct
end

/-! ### Section 3: Cantor Back-and-Forth Uniqueness, $\kappa$-Saturated Uniqueness, and Witnesses -/

section
open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace PaperLib.FirstOrder.Language

section SaturationBackAndForth

universe u v w

/-- Conjunction of a list of formulas, realized iff every formula in the list is realized. -/
private def conjList {L : Language.{u, v}} {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: l => φ ⊓ conjList l

private lemma realize_conjList {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*}
    (v : α → M) : ∀ l : List (L.Formula α), (conjList l).Realize v ↔ ∀ φ ∈ l, φ.Realize v
  | [] => by simp [conjList, Formula.realize_top]
  | φ :: l => by
      simp [conjList, Formula.realize_inf, realize_conjList v l]

/-- One-step back-and-forth extension using `L.IsLambdaSaturated N ℵ₀`: given a finite partial
elementary bijection `(a, b)` on `Fin n` and a target element `d : M`, there exists `c : N` such
that `(Fin.snoc a d, Fin.snoc b c)` is elementarily equivalent. -/
private lemma backForth_extend_snoc {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N]
    (hN : L.IsLambdaSaturated N ℵ₀)
    {n : ℕ} (a : Fin n → M) (b : Fin n → N)
    (hab : L.ElementarilyEquivalentOnTuples a b) (d : M) :
    ∃ c : N, L.ElementarilyEquivalentOnTuples (Fin.snoc a d) (Fin.snoc b c) := by
  let a' : ULift.{w} (Fin n) → M := a ∘ ULift.down
  let b' : ULift.{w} (Fin n) → N := b ∘ ULift.down
  have hab' : L.ElementarilyEquivalentOnTuples a' b' := by
    rw [elementarilyEquivalentOnTuples_iff] at hab ⊢
    intro φ
    have h1 := Formula.realize_relabel (g := ULift.down) (v := a) (φ := φ)
    have h2 := Formula.realize_relabel (g := ULift.down) (v := b) (φ := φ)
    exact h1.symm.trans ((hab (φ.relabel ULift.down)).trans h2)
  let p : Set (L.Formula (ULift.{w} (Fin n) ⊕ Unit)) :=
    {φ | φ.Realize (Sum.elim a' (fun _ : Unit ↦ d))}
  have hp_fs : L.IsFinitelySatisfiableOver b' p := by
    rw [isFinitelySatisfiableOver_iff]
    intro s hs
    let ψ : L.Formula (ULift.{w} (Fin n) ⊕ Unit) := conjList s.toList
    have hM_ex : Formula.Realize (toBoundedFormula1 ψ).ex a' := by
      rw [realize_ex_toBoundedFormula1]
      refine ⟨d, (realize_conjList _ s.toList).mpr fun φ hφ ↦ ?_⟩
      exact hs (Finset.mem_toList.mp hφ)
    have hN_ex : Formula.Realize (toBoundedFormula1 ψ).ex b' :=
      (elementarilyEquivalentOnTuples_iff.mp hab' _).mp hM_ex
    rw [realize_ex_toBoundedFormula1] at hN_ex
    obtain ⟨c, hc⟩ := hN_ex
    exact ⟨fun _ ↦ c, fun φ hφ ↦ (realize_conjList _ s.toList).mp hc φ (Finset.mem_toList.mpr hφ)⟩
  have hcard : #(ULift.{w} (Fin n)) < ℵ₀ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
    exact Cardinal.natCast_lt_aleph0
  obtain ⟨c, hc⟩ := (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hN) hcard b' p hp_fs
  refine ⟨c, ?_⟩
  rw [elementarilyEquivalentOnTuples_iff]
  intro θ
  let g : Fin (n + 1) → ULift.{w} (Fin n) ⊕ Unit :=
    Fin.lastCases (Sum.inr ()) (fun i ↦ Sum.inl (ULift.up i))
  have hgM : Sum.elim a' (fun _ : Unit ↦ d) ∘ g = Fin.snoc a d := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [g, a']
  have hgN : Sum.elim b' (fun _ : Unit ↦ c) ∘ g = Fin.snoc b c := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [g, b']
  constructor
  · intro hθ
    have hmem : θ.relabel g ∈ p := by
      change (θ.relabel g).Realize (Sum.elim a' (fun _ : Unit ↦ d))
      rw [Formula.realize_relabel, hgM]
      exact hθ
    have hNθ := hc (θ.relabel g) hmem
    rw [Formula.realize_relabel, hgN] at hNθ
    exact hNθ
  · intro hθ
    by_contra hnot
    have hmem : (θ.relabel g).not ∈ p := by
      change (θ.relabel g).not.Realize (Sum.elim a' (fun _ : Unit ↦ d))
      rw [Formula.realize_not, Formula.realize_relabel, hgM]
      exact hnot
    have hNθ := hc (θ.relabel g).not hmem
    rw [Formula.realize_not, Formula.realize_relabel, hgN] at hNθ
    exact hNθ hθ

/-- Stage `n` of the explicit Cantor back-and-forth construction: a pair of `n`-tuples
`(a : Fin n → M, b : Fin n → N)` with identical complete `n`-types. -/
private structure BFStage (L : Language.{u, v}) (M N : Type w) [L.Structure M] [L.Structure N]
    (n : ℕ) where
  fst : Fin n → M
  snd : Fin n → N
  elemEquiv : L.ElementarilyEquivalentOnTuples fst snd

/-- One alternating forth-or-back extension step of `BFStage`. -/
private noncomputable def bfStep {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N]
    (hM : L.IsLambdaSaturated M ℵ₀) (hN : L.IsLambdaSaturated N ℵ₀)
    (enumM : ℕ → M) (enumN : ℕ → N) (n : ℕ) (s : BFStage L M N n) : BFStage L M N (n + 1) :=
  if n % 2 = 0 then
    let c := Classical.choose (backForth_extend_snoc hN s.fst s.snd s.elemEquiv (enumM (n / 2)))
    ⟨Fin.snoc s.fst (enumM (n / 2)), Fin.snoc s.snd c,
      Classical.choose_spec (backForth_extend_snoc hN s.fst s.snd s.elemEquiv (enumM (n / 2)))⟩
  else
    let c := Classical.choose
      (backForth_extend_snoc hM s.snd s.fst s.elemEquiv.symm (enumN (n / 2)))
    ⟨Fin.snoc s.fst c, Fin.snoc s.snd (enumN (n / 2)),
      (Classical.choose_spec
        (backForth_extend_snoc hM s.snd s.fst s.elemEquiv.symm (enumN (n / 2)))).symm⟩

private lemma bfStep_fst_castSucc {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N]
    (hM : L.IsLambdaSaturated M ℵ₀) (hN : L.IsLambdaSaturated N ℵ₀)
    (enumM : ℕ → M) (enumN : ℕ → N) (n : ℕ) (s : BFStage L M N n) (i : Fin n) :
    (bfStep hM hN enumM enumN n s).fst i.castSucc = s.fst i := by
  unfold bfStep; split_ifs <;> simp

private lemma bfStep_snd_castSucc {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N]
    (hM : L.IsLambdaSaturated M ℵ₀) (hN : L.IsLambdaSaturated N ℵ₀)
    (enumM : ℕ → M) (enumN : ℕ → N) (n : ℕ) (s : BFStage L M N n) (i : Fin n) :
    (bfStep hM hN enumM enumN n s).snd i.castSucc = s.snd i := by
  unfold bfStep; split_ifs <;> simp

private lemma bfStep_fst_last_even {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N]
    (hM : L.IsLambdaSaturated M ℵ₀) (hN : L.IsLambdaSaturated N ℵ₀)
    (enumM : ℕ → M) (enumN : ℕ → N) (k : ℕ) (s : BFStage L M N (2 * k)) :
    (bfStep hM hN enumM enumN (2 * k) s).fst (Fin.last (2 * k)) = enumM k := by
  have hev : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  unfold bfStep; simp [hev, hdiv]

private lemma bfStep_snd_last_odd {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N]
    (hM : L.IsLambdaSaturated M ℵ₀) (hN : L.IsLambdaSaturated N ℵ₀)
    (enumM : ℕ → M) (enumN : ℕ → N) (k : ℕ) (s : BFStage L M N (2 * k + 1)) :
    (bfStep hM hN enumM enumN (2 * k + 1) s).snd (Fin.last (2 * k + 1)) = enumN k := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  unfold bfStep; simp [hdiv]

/-- The inductive Cantor back-and-forth chain starting from the empty partial bijection. -/
private noncomputable def bfChain {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N]
    (heq : M ≅[L] N) (hM : L.IsLambdaSaturated M ℵ₀) (hN : L.IsLambdaSaturated N ℵ₀)
    (enumM : ℕ → M) (enumN : ℕ → N) : ∀ n : ℕ, BFStage L M N n
  | 0 => ⟨Fin.elim0, Fin.elim0,
      (elementarilyEquivalentOnTuples_of_isEmpty_iff Fin.elim0 Fin.elim0).mpr heq⟩
  | n + 1 => bfStep hM hN enumM enumN n (bfChain heq hM hN enumM enumN n)

private lemma bfChain_fst_castLE {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N]
    (heq : M ≅[L] N) (hM : L.IsLambdaSaturated M ℵ₀) (hN : L.IsLambdaSaturated N ℵ₀)
    (enumM : ℕ → M) (enumN : ℕ → N) {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (bfChain heq hM hN enumM enumN n).fst (Fin.castLE hmn i) =
      (bfChain heq hM hN enumM enumN m).fst i := by
  induction n with
  | zero => cases Nat.le_zero.mp hmn; rfl
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hle : m ≤ n := Nat.le_of_lt_succ hlt
        have hcast : Fin.castLE hmn i = (Fin.castLE hle i).castSucc := by ext; rfl
        rw [hcast]
        exact (bfStep_fst_castSucc hM hN enumM enumN n _ _).trans (ih hle)

private lemma bfChain_snd_castLE {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N]
    (heq : M ≅[L] N) (hM : L.IsLambdaSaturated M ℵ₀) (hN : L.IsLambdaSaturated N ℵ₀)
    (enumM : ℕ → M) (enumN : ℕ → N) {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (bfChain heq hM hN enumM enumN n).snd (Fin.castLE hmn i) =
      (bfChain heq hM hN enumM enumN m).snd i := by
  induction n with
  | zero => cases Nat.le_zero.mp hmn; rfl
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hle : m ≤ n := Nat.le_of_lt_succ hlt
        have hcast : Fin.castLE hmn i = (Fin.castLE hle i).castSucc := by ext; rfl
        rw [hcast]
        exact (bfStep_snd_castSucc hM hN enumM enumN n _ _).trans (ih hle)

/-- Elementarily equivalent structures have equivalent nonemptiness. -/
private lemma elementarilyEquivalent_nonempty_iff {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (heq : M ≅[L] N) :
    Nonempty M ↔ Nonempty N := by
  let σ : L.Sentence :=
    ((Term.var (Sum.inr 0) : L.Term (Empty ⊕ Fin 1)).bdEqual (Term.var (Sum.inr 0))).ex
  have hreal : ∀ (P : Type w) [L.Structure P], P ⊨ σ ↔ Nonempty P := fun P _ ↦ by
    simp [σ, Sentence.Realize, Formula.Realize, BoundedFormula.Realize]
  rw [← hreal M, ← hreal N]
  exact heq.realize_sentence σ

/-- **Cantor back-and-forth uniqueness theorem**: any two countable, elementarily equivalent,
$\aleph_0$-saturated $L$-structures are $L$-isomorphic, constructed explicitly via an alternating
chain of finite partial elementary bijections. -/
theorem elementaryEquiv_countablySaturated_backForth
    {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N]
    [Countable M] [Countable N]
    (heq : M ≅[L] N)
    (hM : L.IsLambdaSaturated M ℵ₀)
    (hN : L.IsLambdaSaturated N ℵ₀) :
    Nonempty (M ≃[L] N) := by
  classical
  by_cases hneM : Nonempty M
  · have hneN : Nonempty N := (elementarilyEquivalent_nonempty_iff heq).mp hneM
    obtain ⟨enumM, hsurjM⟩ := exists_surjective_nat M
    obtain ⟨enumN, hsurjN⟩ := exists_surjective_nat N
    let ch := bfChain heq hM hN enumM enumN
    let A : ℕ → M := fun k ↦ (ch (k + 1)).fst (Fin.last k)
    let B : ℕ → N := fun k ↦ (ch (k + 1)).snd (Fin.last k)
    have hA_eq : ∀ {n : ℕ} (i : Fin n), (ch n).fst i = A i.val := by
      intro n i
      have hle : i.val + 1 ≤ n := i.isLt
      have hcast : Fin.castLE hle (Fin.last i.val) = i := by ext; simp
      rw [← hcast]
      exact bfChain_fst_castLE heq hM hN enumM enumN hle (Fin.last i.val)
    have hB_eq : ∀ {n : ℕ} (i : Fin n), (ch n).snd i = B i.val := by
      intro n i
      have hle : i.val + 1 ≤ n := i.isLt
      have hcast : Fin.castLE hle (Fin.last i.val) = i := by ext; simp
      rw [← hcast]
      exact bfChain_snd_castLE heq hM hN enumM enumN hle (Fin.last i.val)
    have hA_surj : Function.Surjective A := fun x ↦ by
      obtain ⟨k, rfl⟩ := hsurjM x
      exact ⟨2 * k, bfStep_fst_last_even hM hN enumM enumN k (ch (2 * k))⟩
    have hB_surj : Function.Surjective B := fun y ↦ by
      obtain ⟨k, rfl⟩ := hsurjN y
      exact ⟨2 * k + 1, bfStep_snd_last_odd hM hN enumM enumN k (ch (2 * k + 1))⟩
    have hAB_eq : ∀ i j : ℕ, A i = A j ↔ B i = B j := by
      intro i j
      let n := max i j + 1
      let fi : Fin n := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
      let fj : Fin n := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
      let φ : L.Formula (Fin n) := (Term.var fi).equal (Term.var fj)
      have hiff := (elementarilyEquivalentOnTuples_iff.mp (ch n).elemEquiv) φ
      simp only [φ, Formula.realize_equal, Term.realize_var] at hiff
      rwa [hA_eq fi, hA_eq fj, hB_eq fi, hB_eq fj] at hiff
    let toFun : M → N := fun x ↦ B (Classical.choose (hA_surj x))
    let invFun : N → M := fun y ↦ A (Classical.choose (hB_surj y))
    have hto_A : ∀ k : ℕ, toFun (A k) = B k := fun k ↦
      (hAB_eq _ k).mp (Classical.choose_spec (hA_surj (A k)))
    have hinv_B : ∀ k : ℕ, invFun (B k) = A k := fun k ↦
      (hAB_eq _ k).mpr (Classical.choose_spec (hB_surj (B k)))
    have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
      obtain ⟨k, rfl⟩ := hA_surj x
      rw [hto_A, hinv_B]
    have hright : Function.RightInverse invFun toFun := fun y ↦ by
      obtain ⟨k, rfl⟩ := hB_surj y
      rw [hinv_B, hto_A]
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_fun' := ?_
      map_rel' := ?_ }⟩
    · intro m f x
      let idx : Fin m → ℕ := fun j ↦ Classical.choose (hA_surj (x j))
      have hidx : ∀ j : Fin m, A (idx j) = x j := fun j ↦ Classical.choose_spec (hA_surj (x j))
      obtain ⟨k, hk⟩ := hA_surj (Structure.funMap f x)
      let N₀ : ℕ := max k (Finset.univ.sup idx) + 1
      let fk : Fin N₀ := ⟨k, Nat.lt_succ_of_le (le_max_left _ _)⟩
      let fidx : Fin m → Fin N₀ := fun j ↦
        ⟨idx j, Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := idx) (Finset.mem_univ j))
          (le_max_right _ _))⟩
      let φ : L.Formula (Fin N₀) :=
        (Term.func f fun j ↦ Term.var (fidx j)).equal (Term.var fk)
      have hiff := (elementarilyEquivalentOnTuples_iff.mp (ch N₀).elemEquiv) φ
      simp only [φ, Formula.realize_equal, Term.realize_func, Term.realize_var] at hiff
      have hM_eq : Structure.funMap f (fun j ↦ (ch N₀).fst (fidx j)) = (ch N₀).fst fk := by
        rw [hA_eq fk, hk]
        congr 1
        ext j
        rw [hA_eq (fidx j), hidx j]
      have hN_eq : Structure.funMap f (fun j ↦ (ch N₀).snd (fidx j)) = (ch N₀).snd fk :=
        hiff.mp hM_eq
      rw [hB_eq fk] at hN_eq
      have hto_fx : toFun (Structure.funMap f x) = B k := by rw [← hk, hto_A]
      rw [hto_fx, ← hN_eq]
      congr 1
      ext j
      change (ch N₀).snd (fidx j) = toFun (x j)
      rw [hB_eq (fidx j), ← hidx j, hto_A]
    · intro m r x
      let idx : Fin m → ℕ := fun j ↦ Classical.choose (hA_surj (x j))
      have hidx : ∀ j : Fin m, A (idx j) = x j := fun j ↦ Classical.choose_spec (hA_surj (x j))
      let N₀ : ℕ := Finset.univ.sup idx + 1
      let fidx : Fin m → Fin N₀ := fun j ↦
        ⟨idx j, Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_univ j))⟩
      let φ : L.Formula (Fin N₀) := r.formula fun j ↦ Term.var (fidx j)
      have hiff := (elementarilyEquivalentOnTuples_iff.mp (ch N₀).elemEquiv) φ
      simp only [φ, Formula.realize_rel, Term.realize_var] at hiff
      have hleft_eq : (fun j ↦ (ch N₀).fst (fidx j)) = x := by
        ext j
        rw [hA_eq (fidx j), hidx j]
      have hright_eq : (fun j ↦ (ch N₀).snd (fidx j)) = toFun ∘ x := by
        ext j
        change (ch N₀).snd (fidx j) = toFun (x j)
        rw [hB_eq (fidx j), ← hidx j, hto_A]
      rw [hleft_eq, hright_eq] at hiff
      exact hiff.symm
  · have hneN : ¬ Nonempty N := fun h ↦ hneM ((elementarilyEquivalent_nonempty_iff heq).mpr h)
    have : IsEmpty M := not_nonempty_iff.mp hneM
    have : IsEmpty N := not_nonempty_iff.mp hneN
    exact ⟨{
      toEquiv := Equiv.equivOfIsEmpty M N
      map_fun' := fun {m} f x ↦ isEmptyElim (Structure.funMap f x)
      map_rel' := fun {m} r x ↦ by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · let σ : L.Sentence := BoundedFormula.rel r Fin.elim0
          have hσ := heq.realize_sentence σ
          simp only [σ, Sentence.Realize, Formula.Realize, BoundedFormula.Realize] at hσ
          convert hσ.symm
        · exact isEmptyElim (x ⟨0, hm⟩) }⟩

/-- **Uniqueness of $\kappa$-saturated models**: for any infinite cardinal `κ`, any two
elementarily equivalent $\kappa$-saturated $L$-structures of cardinality `κ` are $L$-isomorphic. -/
theorem elementaryEquiv_kappaSaturated_nonempty_equiv
    {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (heq : M ≅[L] N)
    (hMcard : #M = κ) (hNcard : #N = κ)
    (hM : L.IsLambdaSaturated M κ)
    (hN : L.IsLambdaSaturated N κ) :
    Nonempty (M ≃[L] N) := by
  have : Infinite M := Cardinal.infinite_iff.mpr (hMcard ▸ hκ)
  have : Infinite N := Cardinal.infinite_iff.mpr (hNcard ▸ hκ)
  have hMsat : L.IsSaturated M := by
    rw [isSaturated_iff, hMcard]
    exact hM
  have hNsat : L.IsSaturated N := by
    rw [isSaturated_iff, hNcard]
    exact hN
  exact IsSpecial.nonempty_equiv_of_sentence_imp
    hMsat.isSpecial hNsat.isSpecial (hMcard.trans hNcard.symm)
    (fun σ hσ ↦ (heq.realize_sentence σ).mp hσ)

end SaturationBackAndForth

section Witnesses

universe w

/-- Every structure in `Language.empty` is $\aleph_0$-saturated. -/
theorem isLambdaSaturated_empty_aleph0 (M : Type w) [Language.empty.Structure M] :
    Language.empty.IsLambdaSaturated M ℵ₀ := by
  rcases finite_or_infinite M with hfin | hinf
  · exact IsLambdaSaturated.of_finite (lam := ℵ₀)
  · classical
    rw [isLambdaSaturated_iff]
    intro N _ e I hI a b
    have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
    by_cases hmem : ∃ i : I, b = e (a i)
    · rcases hmem with ⟨i, rfl⟩
      refine ⟨a i, ?_⟩
      have heq_tup : Sum.elim (e ∘ a) (fun _ : Unit ↦ e (a i)) =
          e ∘ Sum.elim a (fun _ : Unit ↦ a i) := by
        ext (j | _) <;> rfl
      rw [heq_tup]
      exact (ElementarilyEquivalentOnTuples.of_elementaryEmbedding e _).symm
    · push Not at hmem
      have hfin_range : (Set.range a).Finite := Set.finite_range a
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset hfin_range.toFinset
      have hc_ne : ∀ i : I, c ≠ a i := fun i hci ↦
        hc (hfin_range.mem_toFinset.mpr ⟨i, hci.symm⟩)
      let σ : N ≃[Language.empty] N :=
        { toEquiv := Equiv.swap (e c) b
          map_fun' := fun {n} f _ ↦ f.elim
          map_rel' := fun {n} r _ ↦ r.elim }
      let emb : M ↪ₑ[Language.empty] N := σ.toElementaryEmbedding.comp e
      refine ⟨c, ?_⟩
      have heq_tup : Sum.elim (e ∘ a) (fun _ : Unit ↦ b) =
          emb ∘ Sum.elim a (fun _ : Unit ↦ c) := by
        ext (i | _)
        · change e (a i) = Equiv.swap (e c) b (e (a i))
          have h1 : e (a i) ≠ e c := fun h ↦ hc_ne i (e.injective h).symm
          have h2 : e (a i) ≠ b := (hmem i).symm
          exact (Equiv.swap_apply_of_ne_of_ne h1 h2).symm
        · change b = Equiv.swap (e c) b (e c)
          exact (Equiv.swap_apply_left (e c) b).symm
      rw [heq_tup]
      exact (ElementarilyEquivalentOnTuples.of_elementaryEmbedding emb _).symm

/-- Positive witness: there exists an ultrafilter `U` on `ℕ` (witnessed by `Filter.hyperfilter ℕ`)
that is countably incomplete and $\aleph_0$-regular, whose ultrapower of $\mathbb{N}$ in
`Language.empty` is $\aleph_1$-saturated with cardinality at least the continuum $\mathfrak{c}$. -/
theorem exists_regular_nat_ultrapower_saturated_continuum :
    ∃ U : Ultrafilter ℕ,
      U.toFilter.IsCountablyIncomplete ∧
      PaperLib.Ultrafilter.IsRegular U ℵ₀ ∧
      @IsLambdaSaturated Language.empty
        ((U : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))
        (@FirstOrder.Language.Ultraproduct.structure ℕ (fun _ ↦ ℕ) U
          Language.empty (fun _ ↦ Language.emptyStructure)) ℵ₁ ∧
      (Cardinal.continuum : Cardinal.{0}) ≤
        #((U : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  have hci : (Filter.hyperfilter ℕ).toFilter.IsCountablyIncomplete :=
    Ultrafilter.isCountablyIncomplete_of_le_cofinite Filter.hyperfilter_le_cofinite
  have hreg : PaperLib.Ultrafilter.IsRegular (Filter.hyperfilter ℕ) ℵ₀ :=
    (PaperLib.Ultrafilter.isRegular_aleph0_iff_isCountablyIncomplete _).mpr hci
  have hsat : @IsLambdaSaturated Language.empty
      ((Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))
      (@FirstOrder.Language.Ultraproduct.structure ℕ (fun _ ↦ ℕ) (Filter.hyperfilter ℕ)
        Language.empty (fun _ ↦ Language.emptyStructure)) ℵ₁ :=
    FirstOrder.Language.Ultraproduct.isLambdaSaturated_aleph_one_of_isCountablyIncomplete
      hci (fun _ ↦ ℕ)
  exact ⟨Filter.hyperfilter ℕ, hci, hreg, hsat,
    PaperLib.FirstOrder.Language.Ultraproduct.ultrapower_continuum_le_card_of_infinite hci ℕ⟩

/-- Positive witness: $\mathbb{N}$ and $\mathbb{Z}$ are elementarily equivalent in
`Language.empty`. -/
theorem nat_elementarilyEquivalent_int_empty :
    @ElementarilyEquivalent Language.empty ℕ ℤ Language.emptyStructure Language.emptyStructure := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  let e : ℕ ≃[Language.empty] ℤ :=
    { toEquiv := Equiv.intEquivNat.symm
      map_fun' := fun {n} f _ ↦ f.elim
      map_rel' := fun {n} r _ ↦ r.elim }
  exact e.toElementaryEmbedding.elementarilyEquivalent

/-- Positive witness: `ℕ` and `ℤ` in `Language.empty` are isomorphic via
`elementaryEquiv_countablySaturated_backForth`. -/
private theorem witness_nat_equiv_int_empty_backForth :
    Nonempty (@Language.Equiv Language.empty ℕ ℤ
      Language.emptyStructure Language.emptyStructure) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact elementaryEquiv_countablySaturated_backForth
    nat_elementarilyEquivalent_int_empty
    (isLambdaSaturated_empty_aleph0 ℕ)
    (isLambdaSaturated_empty_aleph0 ℤ)

/-- Negative sharpness witness: the principal ultrafilter `pure 0` on `ℕ` is neither countably
incomplete nor $\aleph_0$-regular. -/
private theorem witness_pure_zero_nat_not_regular :
    ¬ (pure 0 : Ultrafilter ℕ).toFilter.IsCountablyIncomplete ∧
      ¬ PaperLib.Ultrafilter.IsRegular (pure 0 : Ultrafilter ℕ) ℵ₀ :=
  ⟨Filter.not_isCountablyIncomplete_pure 0, PaperLib.Ultrafilter.not_isRegular_pure 0 le_rfl⟩

/-- Negative sharpness witness: the principal ultrapower of `ℕ` by `pure 0` is countable and
therefore does not have cardinality at least the continuum $\mathfrak{c}$. -/
private theorem witness_pure_zero_ultrapower_nat_countable_and_lt_continuum :
    Countable (((pure 0 : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) ∧
      ¬ ((Cardinal.continuum : Cardinal.{0}) ≤
        #(((pure 0 : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))) := by
  have hsurj : Function.Surjective
      (fun n : ℕ ↦ ((fun _ : ℕ ↦ n) :
        ((pure 0 : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))) := by
    intro x
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    refine ⟨f 0, Quotient.sound ?_⟩
    change (fun _ : ℕ ↦ f 0) =ᶠ[((pure 0 : Ultrafilter ℕ) : Filter ℕ)] f
    rw [Ultrafilter.coe_pure]; exact Filter.eventually_pure.mpr rfl
  have hcount : Countable (((pure 0 : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) :=
    hsurj.countable
  refine ⟨hcount, fun hle ↦ ?_⟩
  exact not_lt_of_ge (hle.trans (@Cardinal.mk_le_aleph0 _ hcount)) Cardinal.aleph0_lt_continuum

end Witnesses

end PaperLib.FirstOrder.Language
end
