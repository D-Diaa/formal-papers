/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.Order.Filter.RudinFrolik
public import PaperLib.SetTheory.Ultrafilter.EllisIdempotentHindman

import Mathlib.Data.List.TFAE
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Katětov Rigidity, Booth–Kunen Equivalences, Ultrafilter Tensor Products, and Stone–Čech
Noncommutativity

This module develops three chapters of ultrafilter order theory and the Stone–Čech semigroup
$(\beta\mathbb{N}, +)$ on top of `PaperLib.Order.Filter.RudinKeisler`,
`PaperLib.Order.Filter.RudinFrolik`, `PaperLib.Order.Filter.RapidUltrafilter`,
`PaperLib.Order.Filter.FubiniSum`, and
`PaperLib.SetTheory.Ultrafilter.EllisIdempotentHindman`.

All declarations live in `PaperLib.SetTheory.Ultrafilter.RudinFrolik`.
All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SetTheory.Ultrafilter.RudinFrolik.IsRamseyUltrafilter`: free ultrafilters on `ℕ`
  for which every `2`-coloring of `[ℕ]^2` admits a monochromatic member `H ∈ U`.
* `PaperLib.SetTheory.Ultrafilter.RudinFrolik.IsRKMinimal`: free ultrafilters on `ℕ` minimal
  among free ultrafilters in the Rudin–Keisler preorder.
* `PaperLib.SetTheory.Ultrafilter.RudinFrolik.ultrafilterTensor`: the ultrafilter tensor product
  `U ⊗ V` on `α × β` via `Ultrafilter.fubiniProd`.
* `PaperLib.SetTheory.Ultrafilter.RudinFrolik.ultrafilterNatTensor`: the Cantor-paired tensor
  product on `ℕ` obtained by pushing `ultrafilterTensor U V` along `Nat.pair`.
* `PaperLib.SetTheory.Ultrafilter.RudinFrolik.ultrafilterTensorAdd`: the additive tensor
  pushforward `U +_β V` on an additive magma `S`.

## Main results

* `PaperLib.SetTheory.Ultrafilter.RudinFrolik.katetov_threeColoring_partition`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.rudinKeisler_selfMap_identity_rigidity`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.rudinKeisler_antisymm_equiv`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.rudinFrolik_antisymm_rudinKeislerEquiv`: Katětov's
  functional-graph $3$-coloring, self-map fixed-point rigidity, Rudin–Keisler antisymmetry up to
  filter isomorphism and $\mathbb{N}$-permutation, and Rudin–Frolík antisymmetry up to
  Rudin–Keisler equivalence.
* `PaperLib.SetTheory.Ultrafilter.RudinFrolik.boothKunen_selective_tfae`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.selectiveUltrafilter_iff_rkMinimal_ramsey`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.IsRamseyUltrafilter.exists_homogeneous_finset_card`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.exists_isRamseyUltrafilter_of_continuum_eq_aleph_one`:
  Booth–Kunen's $4$-way `List.TFAE` equivalence among selective, Ramsey, Rudin–Keisler minimal,
  and $p$-point $\wedge$ $q$-point ultrafilters on `ℕ`, finite-color $n$-subset Ramsey
  extensions, Continuum Hypothesis existence, and unconditional non-Ramsey free witnesses.
* `PaperLib.SetTheory.Ultrafilter.RudinFrolik.ultrafilterTensor_assoc`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.ultrafilterTensorAdd_eq_rightSemigroupAdd`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.hindmanStrauss_center_stoneCechAdd_iff`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.ultrafilterTensor_noncommutative_betaN`,
  `PaperLib.SetTheory.Ultrafilter.RudinFrolik.ultrafilterTensorAdd_succ_comm`: associativity and
  functoriality of `ultrafilterTensor`, agreement with right-topological addition on
  $\beta\mathbb{N}$, Hindman–Strauss's center theorem via $\lfloor \log_2 n \rfloor \bmod 4$,
  strict noncommutativity, and the successor-shift commutation boundary.

## References

* M. Katětov, *A theorem on mappings*, Comment. Math. Univ. Carolin. 8 (1967), 431–433.
* Z. Frolík, *Sums of ultrafilters*, Bull. Amer. Math. Soc. 73 (1967), 87–91,
  `doi:10.1090/s0002-9904-1967-11653-7`.
* D. Booth, *Ultrafilters on a countable set*, Ann. Math. Logic 2 (1970), no. 1, 1–24,
  `doi:10.1016/0003-4843(70)90005-7`.
* M. E. Rudin, *Partial orders on the types in $\beta\mathbb{N}$*, Trans. Amer. Math. Soc. 155
  (1971), 353–362, `doi:10.1090/s0002-9947-1971-0273581-5`.
* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Grundlehren der mathematischen
  Wissenschaften 211, Springer-Verlag, Berlin, 1974, `doi:10.1007/978-3-642-65780-1`,
  ISBN 3-540-06604-7.
* K. Kunen, *Some points in $\beta\mathbb{N}$*, Math. Proc. Cambridge Philos. Soc. 80 (1976),
  no. 3, 385–398, `doi:10.1017/s0305004100053032`.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN 978-3-540-44085-7.
* N. Hindman and D. Strauss, *Algebra in the Stone–Čech Compactification*, 2nd ed., Walter de
  Gruyter, Berlin, 2011, `doi:10.1515/9783110258356`.

## Tags

ultrafilter, Katetov rigidity, Rudin-Keisler order, Rudin-Frolik order, Ramsey ultrafilter,
Booth-Kunen theorem, ultrafilter tensor product, Stone-Cech compactification, Hindman-Strauss
-/

public section

namespace PaperLib.SetTheory.Ultrafilter.RudinFrolik

open Cardinal

private lemma isFree_map_of_injective {α β : Type*} {U : Ultrafilter α} (hU : U.IsFree)
    {f : α → β} (hf : Function.Injective f) :
    (U.map f).IsFree := by
  rw [Ultrafilter.isFree_iff_notMem_of_finite]
  intro S hS hSf
  rw [Ultrafilter.mem_map] at hSf
  exact (Ultrafilter.isFree_iff_notMem_of_finite U).mp hU _ (hS.preimage hf.injOn) hSf

/-! ### Section 1: Katětov 3-Coloring, Self-Map Rigidity, and Antisymmetry -/

section KatetovRigidity

/-- **Katětov's Functional-Graph $3$-Coloring Partition**: for every type `α` and self-map
`f : α → α`, the non-fixed-point locus `{x : α | f x ≠ x}` decomposes into three pairwise
disjoint subsets `A₀`, `A₁`, `A₂` each satisfying `Aᵢ ∩ f ⁻¹' Aᵢ = ∅`. -/
theorem katetov_threeColoring_partition {α : Type*} (f : α → α) :
    ∃ A₀ A₁ A₂ : Set α,
      A₀ ∪ A₁ ∪ A₂ = {x : α | f x ≠ x} ∧
      Disjoint A₀ A₁ ∧ Disjoint A₀ A₂ ∧ Disjoint A₁ A₂ ∧
      A₀ ∩ f ⁻¹' A₀ = ∅ ∧ A₁ ∩ f ⁻¹' A₁ = ∅ ∧ A₂ ∩ f ⁻¹' A₂ = ∅ :=
  Ultrafilter.exists_three_disjoint_preimage_cover f

/-- **Katětov–Rudin–Keisler Self-Map Identity Rigidity**: an ultrafilter `U` is fixed by a
pushforward `Ultrafilter.map f U = U` if and only if the fixed-point locus `{x : α | f x = x}`
belongs to `U`. -/
theorem rudinKeisler_selfMap_identity_rigidity {α : Type*} (f : α → α) (U : Ultrafilter α) :
    Ultrafilter.map f U = U ↔ {x : α | f x = x} ∈ U :=
  (Ultrafilter.fixedPoints_mem_iff_map_eq_self f U).symm

/-- Pushforward invariance `Ultrafilter.map f U = U` holds if and only if `f` agrees with `id`
eventually modulo `U`. -/
theorem rudinKeisler_selfMap_eventuallyEq_id {α : Type*} (f : α → α) (U : Ultrafilter α) :
    Ultrafilter.map f U = U ↔ f =ᶠ[(U : Filter α)] id :=
  rudinKeisler_selfMap_identity_rigidity f U

/-- **Rudin–Keisler Antisymmetry**: mutually Rudin–Keisler reducible ultrafilters
`U.RudinKeislerLe V` and `V.RudinKeislerLe U` are Rudin–Keisler equivalent. -/
theorem rudinKeisler_antisymm_equiv {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β}
    (hUV : U.RudinKeislerLe V) (hVU : V.RudinKeislerLe U) :
    U.RudinKeislerEquiv V :=
  Ultrafilter.rudinKeislerLe_and_symm_iff_rudinKeislerEquiv.mp ⟨hUV, hVU⟩

/-- Bidirectional characterization of Rudin–Keisler antisymmetry up to filter isomorphism. -/
theorem rudinKeislerLe_and_symm_iff_equiv {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} :
    U.RudinKeislerLe V ∧ V.RudinKeislerLe U ↔ U.RudinKeislerEquiv V :=
  Ultrafilter.rudinKeislerLe_and_symm_iff_rudinKeislerEquiv

/-- Member-bijection characterization of Rudin–Keisler equivalence between ultrafilters on
arbitrary types `α` and `β`. -/
theorem rudinKeislerEquiv_iff_member_bijection {α β : Type*}
    {U : Ultrafilter α} {V : Ultrafilter β} :
    U.RudinKeislerEquiv V ↔
      ∃ X ∈ U, ∃ Y ∈ V, ∃ e : Y ≃ X,
        ∀ S : Set α, S ∈ U ↔ {y : β | ∃ hy : y ∈ Y, (e ⟨y, hy⟩ : α) ∈ S} ∈ V :=
  Ultrafilter.rudinKeislerEquiv_iff_exists_equiv

/-- Global permutation characterization of Rudin–Keisler equivalence on `ℕ`. -/
theorem rudinKeislerEquiv_nat_iff_perm {U V : Ultrafilter ℕ} :
    U.RudinKeislerEquiv V ↔ ∃ e : ℕ ≃ ℕ, Ultrafilter.map e V = U :=
  Ultrafilter.rudinKeislerEquiv_nat_iff_exists_equiv

/-- A pushforward `Ultrafilter.map f V` is Rudin–Keisler equivalent to `V` if and only if `f` is
injective on some member of `V`. -/
theorem rudinKeislerEquiv_map_iff_isInjMod {α β : Type*} (f : β → α) (V : Ultrafilter β) :
    (Ultrafilter.map f V).RudinKeislerEquiv V ↔ (V : Filter β).IsInjMod f :=
  Ultrafilter.rudinKeislerEquiv_map_iff_isInjMod f V

/-- **Rudin–Frolík Antisymmetry up to Rudin–Keisler Equivalence**: if `U ≤_{RF} V` and
`V ≤_{RF} U`, then `U` and `V` are Rudin–Keisler equivalent. -/
theorem rudinFrolik_antisymm_rudinKeislerEquiv {α : Type*} {U V : Ultrafilter α}
    (hUV : U.RudinFrolikLe V) (hVU : V.RudinFrolikLe U) :
    U.RudinKeislerEquiv V :=
  hUV.rudinKeislerEquiv hVU

/-- Negative witness for self-map rigidity: successor `(· + 1)` has no fixed points on `ℕ`, so
it never fixes any ultrafilter on `ℕ`. -/
theorem rudinKeisler_selfMap_succ_ne (U : Ultrafilter ℕ) :
    Ultrafilter.map (· + 1) U ≠ U := by
  intro hEq
  have hmem : {x : ℕ | x + 1 = x} ∈ U :=
    (rudinKeisler_selfMap_identity_rigidity (· + 1) U).mp hEq
  have hempty : {x : ℕ | x + 1 = x} = ∅ := by
    ext x
    simp
  rw [hempty] at hmem
  exact U.empty_notMem hmem

/-- Positive non-identity witness for self-map rigidity: a free ultrafilter on `ℕ` supported on
even numbers is fixed by a self-map `f` that moves every odd number. -/
theorem rudinKeisler_selfMap_double_even_eq_self :
    ∃ (U : Ultrafilter ℕ) (f : ℕ → ℕ),
      U.IsFree ∧ (∃ x : ℕ, f x ≠ x) ∧ Ultrafilter.map f U = U := by
  let U : Ultrafilter ℕ := (Filter.hyperfilter ℕ).map (fun k : ℕ ↦ 2 * k)
  let f : ℕ → ℕ := fun n ↦ if n % 2 = 0 then n else n + 1
  have hfree : U.IsFree :=
    isFree_map_of_injective (Ultrafilter.isFree_hyperfilter ℕ) fun _ _ h ↦ by omega
  have hfix : {x : ℕ | f x = x} ∈ U := by
    rw [Ultrafilter.mem_map]
    refine Filter.mem_of_superset Filter.univ_mem fun k _ ↦ ?_
    simp [f]
  refine ⟨U, f, hfree, ⟨1, by simp [f]⟩,
    (rudinKeisler_selfMap_identity_rigidity f U).mpr hfix⟩

end KatetovRigidity

/-! ### Section 2: Ramsey Ultrafilters, RK-Minimality, and Booth–Kunen's 4-Way Equivalence -/

section BoothKunen

private lemma mem_Ioi_of_isFree {U : Ultrafilter ℕ} (hU : U.IsFree) (a : ℕ) :
    Set.Ioi a ∈ U := by
  have hc : (Set.Iic a)ᶜ ∈ U :=
    (Ultrafilter.isFree_iff_compl_mem_of_finite U).mp hU (Set.Iic a) (Set.finite_le_nat a)
  simpa only [Set.compl_Iic] using hc

private lemma exists_mem_preimage_singleton_of_finite {α κ : Type*} [Finite κ]
    (U : Ultrafilter α) (f : α → κ) :
    ∃ col : κ, f ⁻¹' {col} ∈ U := by
  obtain ⟨col, -, hpure⟩ := Ultrafilter.eq_pure_of_finite_mem Set.finite_univ
    (Filter.univ_mem : (Set.univ : Set κ) ∈ U.map f)
  exact ⟨col, Ultrafilter.mem_map.mp (hpure ▸ Ultrafilter.mem_pure.mpr rfl)⟩

private lemma exists_diagonalIntersection_of_isPPoint_and_isQPoint {U : Ultrafilter ℕ}
    (hP : U.IsPPoint) (hQ : U.IsQPoint) (G : ℕ → Set ℕ) (hGU : ∀ n : ℕ, G n ∈ U) :
    ∃ D ∈ U, ∀ a ∈ D, ∀ b ∈ D, a < b → b ∈ G a := by
  classical
  -- Step 1: Pass to nested intersections `B n` and extract a `p`-point pseudointersection `X ∈ U`.
  let B : ℕ → Set ℕ := fun n ↦ ⋂ i ≤ n, G i
  have hBU : ∀ n : ℕ, B n ∈ U := fun n ↦
    (Filter.biInter_mem (Set.finite_le_nat n)).mpr fun i _ ↦ hGU i
  have hB_anti : ∀ {a b : ℕ}, a ≤ b → B b ⊆ B a := fun hab _ hx ↦
    Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hx i (hi.trans hab)
  have hB_sub : ∀ a : ℕ, B a ⊆ G a := fun a _ hx ↦ Set.mem_iInter₂.mp hx a le_rfl
  obtain ⟨X, hXU, hXfin⟩ := (Ultrafilter.isPPoint_iff_pseudointersection.mp hP).2 B hBU
  have hex_upper : ∀ k : ℕ, ∃ N : ℕ, ∀ x ∈ X \ B k, x < N := fun k ↦ by
    obtain ⟨M, hM⟩ := (hXfin k).bddAbove
    exact ⟨M + 1, fun x hx ↦ Nat.lt_succ_of_le (hM hx)⟩
  choose upper hupper using hex_upper
  -- Step 2: Build strictly increasing cutoffs `m k` bounding `X \ B (m k)` inside `[0, m (k + 1))`.
  let m : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ max (prev + 1) (upper prev))
  have hm_zero : m 0 = 0 := rfl
  have hm_succ : ∀ k : ℕ, m k < m (k + 1) := fun k ↦ by
    change m k < max (m k + 1) (upper (m k))
    omega
  have hm_mono : Monotone m := (strictMono_nat_of_lt_succ hm_succ).monotone
  have hm_ge_id : ∀ k : ℕ, k ≤ m k := fun k ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      have hk := hm_succ k
      omega
  have hm_upper : ∀ k : ℕ, upper (m k) ≤ m (k + 1) := fun k ↦ by
    change upper (m k) ≤ max (m k + 1) (upper (m k))
    omega
  -- Step 3: Partition `ℕ` into `[m k, m (k + 1))` and apply the `q`-point selector property.
  let I : ℕ → Set ℕ := fun k ↦ Set.Ico (m k) (m (k + 1))
  have hI_part : Filter.IsFiniteNatPartition I := by
    refine Filter.isFiniteNatPartition_iff.mpr ⟨?_, ?_, ?_⟩
    · intro k
      exact (Set.finite_lt_nat (m (k + 1))).subset fun _ hx ↦ hx.2
    · intro j k hjk
      rw [Set.disjoint_left]
      intro x hxj hxk
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact not_lt_of_ge ((hm_mono hlt).trans hxk.1) hxj.2
      · exact not_lt_of_ge ((hm_mono hgt).trans hxj.1) hxk.2
    · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
      have hex : ∃ n : ℕ, x < m n := ⟨x + 1, by have := hm_ge_id (x + 1); omega⟩
      let n := @Nat.find (fun n : ℕ ↦ x < m n) (Classical.decPred _) hex
      have hn_lt : x < m n := @Nat.find_spec (fun n : ℕ ↦ x < m n) (Classical.decPred _) hex
      have hn_ne : n ≠ 0 := by
        intro h0
        rw [h0, hm_zero] at hn_lt
        omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
      refine ⟨k, ?_, ?_⟩
      · by_contra! hlt
        exact @Nat.find_min (fun n : ℕ ↦ x < m n) (Classical.decPred _) hex k (by omega) hlt
      · rw [← Nat.succ_eq_add_one, ← hk]
        exact hn_lt
  obtain ⟨Y, hYU, hYcard⟩ :=
    (Ultrafilter.isQPoint_iff_forall_finite_partition_selector.mp hQ).2 I hI_part
  -- Step 4: Split into even/odd intervals so distinct elements `a < b` of `D` are `≥ 2` apart.
  let E : Set ℕ := ⋃ k : ℕ, I (2 * k)
  let O : Set ℕ := ⋃ k : ℕ, I (2 * k + 1)
  have hI_cover : (⋃ k : ℕ, I k) = Set.univ := (Filter.isFiniteNatPartition_iff.mp hI_part).2.2
  have hI_disj : Pairwise (fun m n : ℕ ↦ Disjoint (I m) (I n)) :=
    (Filter.isFiniteNatPartition_iff.mp hI_part).2.1
  have hEO : E ∪ O = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hI_cover ▸ Set.mem_univ x)
    rcases Nat.even_or_odd' k with ⟨p, rfl | rfl⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨p, hxk⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨p, hxk⟩)
  have hEO_mem : E ∈ U ∨ O ∈ U := Ultrafilter.union_mem_iff.mp (hEO ▸ Filter.univ_mem)
  let Pset : Set ℕ := if E ∈ U then E else O
  have hPsetU : Pset ∈ U := by
    by_cases hEU : E ∈ U
    · simp only [Pset, hEU, ↓reduceIte]
    · simpa only [Pset, hEU, ↓reduceIte] using hEO_mem.resolve_left hEU
  refine ⟨X ∩ Y ∩ Pset, Filter.inter_mem (Filter.inter_mem hXU hYU) hPsetU,
    fun a ha b hb hab ↦ ?_⟩
  obtain ⟨j, haj⟩ := Set.mem_iUnion.mp (hI_cover ▸ Set.mem_univ a)
  obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp (hI_cover ▸ Set.mem_univ b)
  have hjk_le : j ≤ k := by
    by_contra! hkj
    exact not_lt_of_ge (hbk.2.le.trans ((hm_mono hkj).trans haj.1)) hab
  have hjk_ne : j ≠ k := by
    rintro rfl
    have hfin_j : (Y ∩ I j).Finite := (hI_part.1 j).subset Set.inter_subset_right
    have heq := (Set.ncard_le_one_iff hfin_j).mp (hYcard j) ⟨ha.1.2, haj⟩ ⟨hb.1.2, hbk⟩
    omega
  have idx_of_union (f : ℕ → ℕ) {x i : ℕ} (hxi : x ∈ I i) (hxU : x ∈ ⋃ p : ℕ, I (f p)) :
      ∃ p : ℕ, i = f p := by
    obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hxU
    exact ⟨p, Classical.byContradiction fun hne ↦ Set.disjoint_left.mp (hI_disj hne) hxi hxp⟩
  have hparity : j % 2 = k % 2 := by
    by_cases hEU : E ∈ U
    · obtain ⟨p, rfl⟩ :=
        idx_of_union (2 * ·) haj (by simpa only [Pset, hEU, ↓reduceIte] using ha.2)
      obtain ⟨q, rfl⟩ :=
        idx_of_union (2 * ·) hbk (by simpa only [Pset, hEU, ↓reduceIte] using hb.2)
      omega
    · obtain ⟨p, rfl⟩ :=
        idx_of_union (2 * · + 1) haj (by simpa only [Pset, hEU, ↓reduceIte] using ha.2)
      obtain ⟨q, rfl⟩ :=
        idx_of_union (2 * · + 1) hbk (by simpa only [Pset, hEU, ↓reduceIte] using hb.2)
      omega
  have hmb : m (j + 2) ≤ b := (hm_mono (by omega : j + 2 ≤ k)).trans hbk.1
  have hbB : b ∈ B (m (j + 1)) := by
    by_contra hbnot
    exact not_lt_of_ge ((hm_upper (j + 1)).trans hmb) (hupper (m (j + 1)) b ⟨hb.1.1, hbnot⟩)
  exact hB_sub a (hB_anti haj.2.le hbB)

/-- An ultrafilter `U` on `ℕ` is a *Ramsey ultrafilter* if it is free and every `2`-coloring
of unordered pairs `[ℕ]^2` admits a monochromatic member `H ∈ U`. -/
def IsRamseyUltrafilter (U : Ultrafilter ℕ) : Prop :=
  U.IsFree ∧ ∀ c : {s : Finset ℕ // s.card = 2} → Fin 2,
    ∃ H ∈ U, ∃ col : Fin 2, ∀ s : {s : Finset ℕ // s.card = 2},
      (s.1 : Set ℕ) ⊆ H → c s = col

/-- Definitional unfolding of `IsRamseyUltrafilter`. -/
theorem isRamseyUltrafilter_def (U : Ultrafilter ℕ) :
    IsRamseyUltrafilter U =
      (U.IsFree ∧ ∀ c : {s : Finset ℕ // s.card = 2} → Fin 2,
        ∃ H ∈ U, ∃ col : Fin 2, ∀ s : {s : Finset ℕ // s.card = 2},
          (s.1 : Set ℕ) ⊆ H → c s = col) := by
  rfl

/-- Logical equivalence unfolding `IsRamseyUltrafilter`. -/
theorem isRamseyUltrafilter_iff {U : Ultrafilter ℕ} :
    IsRamseyUltrafilter U ↔
      U.IsFree ∧ ∀ c : {s : Finset ℕ // s.card = 2} → Fin 2,
        ∃ H ∈ U, ∃ col : Fin 2, ∀ s : {s : Finset ℕ // s.card = 2},
          (s.1 : Set ℕ) ⊆ H → c s = col :=
  Iff.rfl

/-- Every Ramsey ultrafilter on `ℕ` is free. -/
theorem IsRamseyUltrafilter.isFree {U : Ultrafilter ℕ} (hU : IsRamseyUltrafilter U) :
    U.IsFree :=
  hU.1

/-- Extracting a homogeneous member set for a `2`-coloring of `2`-element subsets of `ℕ`. -/
theorem IsRamseyUltrafilter.homogeneous_two {U : Ultrafilter ℕ} (hU : IsRamseyUltrafilter U)
    (c : {s : Finset ℕ // s.card = 2} → Fin 2) :
    ∃ H ∈ U, ∃ col : Fin 2, ∀ s : {s : Finset ℕ // s.card = 2},
      (s.1 : Set ℕ) ⊆ H → c s = col :=
  hU.2 c

/-- Negative witness: no principal ultrafilter `pure n` on `ℕ` is Ramsey. -/
theorem not_isRamseyUltrafilter_pure (n : ℕ) :
    ¬ IsRamseyUltrafilter (pure n : Ultrafilter ℕ) :=
  fun h ↦ Ultrafilter.not_isFree_pure n h.isFree

/-- A free ultrafilter `U` on `ℕ` is *Rudin–Keisler minimal* (`IsRKMinimal`) if every free
ultrafilter `V ≤_{RK} U` satisfies `U ≤_{RK} V`. -/
def IsRKMinimal (U : Ultrafilter ℕ) : Prop :=
  U.IsFree ∧ ∀ V : Ultrafilter ℕ, V.IsFree → V.RudinKeislerLe U → U.RudinKeislerLe V

/-- Definitional unfolding of `IsRKMinimal`. -/
theorem isRKMinimal_def (U : Ultrafilter ℕ) :
    IsRKMinimal U =
      (U.IsFree ∧ ∀ V : Ultrafilter ℕ, V.IsFree → V.RudinKeislerLe U → U.RudinKeislerLe V) := by
  rfl

/-- Logical equivalence unfolding `IsRKMinimal`. -/
theorem isRKMinimal_iff {U : Ultrafilter ℕ} :
    IsRKMinimal U ↔
      U.IsFree ∧ ∀ V : Ultrafilter ℕ, V.IsFree → V.RudinKeislerLe U → U.RudinKeislerLe V :=
  Iff.rfl

/-- Every Rudin–Keisler minimal free ultrafilter on `ℕ` is free. -/
theorem IsRKMinimal.isFree {U : Ultrafilter ℕ} (hU : IsRKMinimal U) : U.IsFree :=
  hU.1

/-- Characterization of `IsRKMinimal` in terms of `RudinKeislerEquiv`. -/
theorem isRKMinimal_iff_forall_equiv {U : Ultrafilter ℕ} :
    IsRKMinimal U ↔
      U.IsFree ∧ ∀ V : Ultrafilter ℕ, V.IsFree → V.RudinKeislerLe U → V.RudinKeislerEquiv U := by
  rw [isRKMinimal_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun V _ hVU ↦ ?_
  exact ⟨fun hUV ↦ rudinKeisler_antisymm_equiv hVU hUV, fun hEq ↦ hEq.rudinKeislerLe_symm⟩

/-- Negative witness: no principal ultrafilter `pure n` on `ℕ` satisfies `IsRKMinimal`. -/
theorem not_isRKMinimal_pure (n : ℕ) : ¬ IsRKMinimal (pure n : Ultrafilter ℕ) :=
  fun h ↦ Ultrafilter.not_isFree_pure n h.isFree

/-- Every ultrafilter that is simultaneously a $p$-point and a $q$-point is a Ramsey ultrafilter. -/
theorem isRamseyUltrafilter_of_isPPoint_and_isQPoint {U : Ultrafilter ℕ}
    (hP : U.IsPPoint) (hQ : U.IsQPoint) :
    IsRamseyUltrafilter U := by
  classical
  refine ⟨hP.isFree, fun c ↦ ?_⟩
  let f : ℕ → ℕ → Fin 2 := fun a b ↦
    if h : a ≠ b then c ⟨{a, b}, Finset.card_pair h⟩ else 0
  let colOf : ℕ → Fin 2 := fun a ↦ if {b : ℕ | f a b = 0} ∈ U then 0 else 1
  have hG_mem : ∀ a : ℕ, {b : ℕ | b ≠ a ∧ f a b = colOf a} ∈ U := fun a ↦ by
    have hne : {b : ℕ | b ≠ a} ∈ U :=
      (Ultrafilter.isFree_iff_compl_mem_of_finite U).mp hP.isFree {a} (Set.finite_singleton a)
    have hcol_a : {b : ℕ | f a b = colOf a} ∈ U := by
      by_cases h0 : {b : ℕ | f a b = 0} ∈ U
      · simp only [colOf, h0, ↓reduceIte]
      · simp only [colOf, h0, ↓reduceIte]
        have hcompl : ({b : ℕ | f a b = 0}ᶜ : Set ℕ) ∈ U :=
          Ultrafilter.compl_mem_iff_notMem.mpr h0
        refine Filter.mem_of_superset hcompl fun b hb ↦ ?_
        change f a b ≠ 0 at hb
        have h1 : f a b = 1 := by omega
        exact h1
    exact Filter.mem_of_superset (Filter.inter_mem hne hcol_a) fun _ h ↦ h
  obtain ⟨col, hcol_mem⟩ := exists_mem_preimage_singleton_of_finite U colOf
  obtain ⟨D, hDU, hD_diag⟩ :=
    exists_diagonalIntersection_of_isPPoint_and_isQPoint hP hQ
      (fun a ↦ {b : ℕ | b ≠ a ∧ f a b = colOf a}) hG_mem
  refine ⟨D ∩ colOf ⁻¹' {col}, Filter.inter_mem hDU hcol_mem, col, fun s hsH ↦ ?_⟩
  rcases Finset.card_eq_two.mp s.2 with ⟨x, y, hxy, hEq⟩
  wlog hlt : x < y generalizing x y
  · have hyx : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    exact this y x hxy.symm (by simpa [Finset.pair_comm] using hEq) hyx
  have hxH : x ∈ D ∩ colOf ⁻¹' {col} := hsH (Finset.mem_coe.mpr (hEq ▸ Finset.mem_insert_self x _))
  have hyH : y ∈ D ∩ colOf ⁻¹' {col} :=
    hsH (Finset.mem_coe.mpr (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  have hfy : f x y = colOf x := (hD_diag x hxH.1 y hyH.1 hlt).2
  have hcol_x : colOf x = col := hxH.2
  have hs_pair : s = ⟨{x, y}, Finset.card_pair hxy⟩ := Subtype.ext hEq
  rw [hs_pair]
  dsimp only [f] at hfy
  split_ifs at hfy
  rw [hcol_x] at hfy
  exact hfy

private lemma pair_coe_subset {x y : ℕ} {H : Set ℕ} (hx : x ∈ H) (hy : y ∈ H) :
    (({x, y} : Finset ℕ) : Set ℕ) ⊆ H := by
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> assumption

private lemma pair_min'_eq_left {x y : ℕ} (hxy : x < y) :
    ({x, y} : Finset ℕ).min' (Finset.insert_nonempty x {y}) = x := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_insert_self x {y})
  · refine Finset.le_min' _ _ _ fun z hz ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega

private lemma pair_max'_eq_right {x y : ℕ} (hxy : x < y) :
    ({x, y} : Finset ℕ).max' (Finset.insert_nonempty x {y}) = y := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun z hz ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))

/-- Every Ramsey ultrafilter on `ℕ` is selective. -/
theorem isSelective_of_isRamseyUltrafilter {U : Ultrafilter ℕ}
    (hU : IsRamseyUltrafilter U) : U.IsSelective := by
  classical
  refine (Ultrafilter.isSelective_iff_isFree_and_forall).mpr ⟨hU.isFree, fun g ↦ ?_⟩
  let c : {s : Finset ℕ // s.card = 2} → Fin 2 := fun s ↦
    let hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    if g (s.1.min' hne) = g (s.1.max' hne) then 0 else 1
  obtain ⟨H, hHU, col, hH⟩ := hU.2 c
  fin_cases col
  · left
    have hH_inf : H.Infinite := fun hfin ↦
      (Ultrafilter.isFree_iff_notMem_of_finite U).mp hU.isFree H hfin hHU
    obtain ⟨a₀, ha₀H⟩ := hH_inf.nonempty
    refine Filter.isBoundedMod_iff.mpr ⟨g a₀, Filter.mem_of_superset hHU fun b hbH ↦ ?_⟩
    by_cases hba : b = a₀
    · simp only [Set.mem_ofPred_eq, hba, le_rfl]
    · have hc0 := fun {x y : ℕ} (hxH : x ∈ H) (hyH : y ∈ H) (hxy : x < y) ↦ by
        have hcol0 := hH ⟨{x, y}, Finset.card_pair hxy.ne⟩ (pair_coe_subset hxH hyH)
        dsimp only [c] at hcol0
        rwa [pair_min'_eq_left hxy, pair_max'_eq_right hxy] at hcol0
      rcases lt_or_gt_of_ne hba with hlt | hgt
      · have h0 := hc0 hbH ha₀H hlt
        split_ifs at h0 with hEq
        · exact le_of_eq hEq
        · exact absurd h0 (by decide)
      · have h0 := hc0 ha₀H hbH hgt
        split_ifs at h0 with hEq
        · exact le_of_eq hEq.symm
        · exact absurd h0 (by decide)
  · right
    refine Filter.isInjMod_iff.mpr ⟨H, hHU, fun a haH b hbH hgab ↦ ?_⟩
    by_contra hab
    wlog hlt : a < b generalizing a b
    · exact this b hbH a haH hgab.symm (Ne.symm hab)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
    have hc1 := hH ⟨{a, b}, Finset.card_pair hab⟩ (pair_coe_subset haH hbH)
    dsimp only [c] at hc1
    rw [pair_min'_eq_left hlt, pair_max'_eq_right hlt] at hc1
    simp only [hgab, ↓reduceIte] at hc1
    exact absurd hc1 (by decide)

/-- Every selective ultrafilter on `ℕ` is Rudin–Keisler minimal among free ultrafilters. -/
theorem isRKMinimal_of_isSelective {U : Ultrafilter ℕ} (hU : U.IsSelective) :
    IsRKMinimal U := by
  refine ⟨hU.isFree, fun V hV hVU ↦ ?_⟩
  exact (hU.rudinKeislerMinimal ((Ultrafilter.isFree_iff V).mp hV) hVU).rudinKeislerLe_symm

/-- Every Rudin–Keisler minimal free ultrafilter on `ℕ` is selective. -/
theorem isSelective_of_isRKMinimal {U : Ultrafilter ℕ} (hU : IsRKMinimal U) :
    U.IsSelective := by
  refine (Ultrafilter.isSelective_iff_isFree_and_forall).mpr ⟨hU.isFree, fun g ↦ ?_⟩
  by_cases hfree : (Ultrafilter.map g U).IsFree
  · right
    have hle : (Ultrafilter.map g U).RudinKeislerLe U := Ultrafilter.rudinKeislerLe_map g U
    have heq : (Ultrafilter.map g U).RudinKeislerEquiv U :=
      rudinKeisler_antisymm_equiv hle (hU.2 _ hfree hle)
    exact (rudinKeislerEquiv_map_iff_isInjMod g U).mp heq
  · left
    rw [Ultrafilter.isFree_iff, Filter.le_def, not_forall] at hfree
    rcases hfree with ⟨S, hnot⟩
    push Not at hnot
    rcases hnot with ⟨hScof, hSnot⟩
    have hScompl_mem : Sᶜ ∈ Ultrafilter.map g U :=
      Ultrafilter.compl_mem_iff_notMem.mpr hSnot
    have hScompl_fin : Sᶜ.Finite := Filter.mem_cofinite.mp hScof
    obtain ⟨c, hc⟩ := hScompl_fin.bddAbove
    refine Filter.isBoundedMod_iff.mpr ⟨c, ?_⟩
    have hle_mem : {y : ℕ | y ≤ c} ∈ Ultrafilter.map g U :=
      Filter.mem_of_superset hScompl_mem fun y hy ↦ hc hy
    exact Ultrafilter.mem_map.mp hle_mem

/-- **Booth–Kunen $4$-Way Equivalence (`List.TFAE`)**: for any ultrafilter `U` on `ℕ`, selectivity,
the Ramsey partition property on pairs, Rudin–Keisler minimality among free ultrafilters, and being
simultaneously a $p$-point and a $q$-point are pairwise equivalent. -/
theorem boothKunen_selective_tfae (U : Ultrafilter ℕ) :
    List.TFAE
      [U.IsSelective, IsRamseyUltrafilter U, IsRKMinimal U, U.IsPPoint ∧ U.IsQPoint] := by
  tfae_have 1 → 4 := Ultrafilter.isSelective_iff_isPPoint_and_isQPoint.mp
  tfae_have 4 → 2 := fun ⟨hP, hQ⟩ ↦ isRamseyUltrafilter_of_isPPoint_and_isQPoint hP hQ
  tfae_have 2 → 1 := isSelective_of_isRamseyUltrafilter
  tfae_have 1 → 3 := isRKMinimal_of_isSelective
  tfae_have 3 → 1 := isSelective_of_isRKMinimal
  tfae_finish

/-- **Booth–Kunen Characterization**: `U.IsSelective` holds if and only if `U` is simultaneously
Rudin–Keisler minimal, Ramsey, and both a $p$-point and a $q$-point. -/
theorem selectiveUltrafilter_iff_rkMinimal_ramsey (U : Ultrafilter ℕ) :
    U.IsSelective ↔ IsRKMinimal U ∧ IsRamseyUltrafilter U ∧ (U.IsPPoint ∧ U.IsQPoint) := by
  have h := boothKunen_selective_tfae U
  have h12 : U.IsSelective ↔ IsRamseyUltrafilter U := h.out 1 2
  have h13 : U.IsSelective ↔ IsRKMinimal U := h.out 1 3
  have h14 : U.IsSelective ↔ U.IsPPoint ∧ U.IsQPoint := h.out 1 4
  tauto

/-- Equivalence between selectivity and the Ramsey property on `ℕ`. -/
theorem isSelective_iff_isRamseyUltrafilter (U : Ultrafilter ℕ) :
    U.IsSelective ↔ IsRamseyUltrafilter U :=
  (boothKunen_selective_tfae U).out 1 2

/-- Equivalence between selectivity and Rudin–Keisler minimality on `ℕ`. -/
theorem isSelective_iff_isRKMinimal (U : Ultrafilter ℕ) :
    U.IsSelective ↔ IsRKMinimal U :=
  (boothKunen_selective_tfae U).out 1 3

/-- Equivalence between the Ramsey property and Rudin–Keisler minimality on `ℕ`. -/
theorem isRamseyUltrafilter_iff_isRKMinimal (U : Ultrafilter ℕ) :
    IsRamseyUltrafilter U ↔ IsRKMinimal U :=
  (boothKunen_selective_tfae U).out 2 3

/-- Equivalence between the Ramsey property and being both a $p$-point and a $q$-point on `ℕ`. -/
theorem isRamseyUltrafilter_iff_isPPoint_and_isQPoint (U : Ultrafilter ℕ) :
    IsRamseyUltrafilter U ↔ U.IsPPoint ∧ U.IsQPoint :=
  (boothKunen_selective_tfae U).out 2 4

/-- Equivalence between Rudin–Keisler minimality and being both a $p$-point and a $q$-point on
`ℕ`. -/
theorem isRKMinimal_iff_isPPoint_and_isQPoint (U : Ultrafilter ℕ) :
    IsRKMinimal U ↔ U.IsPPoint ∧ U.IsQPoint :=
  (boothKunen_selective_tfae U).out 3 4

/-- **Finite-Color $n$-Subset Ramsey Theorem for Selective Ultrafilters**: every coloring of
`n`-element subsets of `ℕ` with values in a finite type `κ` has a monochromatic member `H ∈ U`. -/
theorem IsSelective.exists_homogeneous_finset_card {U : Ultrafilter ℕ} (hU : U.IsSelective)
    (n : ℕ) {κ : Type*} [Finite κ] (c : {s : Finset ℕ // s.card = n} → κ) :
    ∃ H ∈ U, ∃ col : κ, ∀ s : {s : Finset ℕ // s.card = n},
      (s.1 : Set ℕ) ⊆ H → c s = col := by
  classical
  induction n with
  | zero =>
    refine ⟨Set.univ, Filter.univ_mem, c ⟨∅, Finset.card_empty⟩, fun s _ ↦ ?_⟩
    have hs : s = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp s.2)
    rw [hs]
  | succ n ih =>
    -- Step 1: Apply the inductive hypothesis to each fiber `cSub a` and pick a `U`-common color.
    let dflt : κ := c ⟨Finset.range (n + 1), Finset.card_range (n + 1)⟩
    let cSub : ℕ → {t : Finset ℕ // t.card = n} → κ := fun a t ↦
      if ht : a ∉ t.1 then
        c ⟨insert a t.1, by rw [Finset.card_insert_of_notMem ht, t.2]⟩
      else dflt
    have hstep : ∀ a : ℕ, ∃ H ∈ U, ∃ col : κ, ∀ t : {t : Finset ℕ // t.card = n},
        (t.1 : Set ℕ) ⊆ H → cSub a t = col := fun a ↦ ih (cSub a)
    choose H_fam hH_mem col_fam hH_homog using hstep
    obtain ⟨col, hcol_mem⟩ := exists_mem_preimage_singleton_of_finite U col_fam
    -- Step 2: Take a diagonal intersection `D` of `H_fam a ∩ Ioi a` and intersect with color `col`.
    let G : ℕ → Set ℕ := fun a ↦ H_fam a ∩ Set.Ioi a
    have hGU : ∀ a : ℕ, G a ∈ U := fun a ↦
      Filter.inter_mem (hH_mem a) (mem_Ioi_of_isFree hU.isFree a)
    obtain ⟨D, hDU, hD_diag⟩ :=
      exists_diagonalIntersection_of_isPPoint_and_isQPoint hU.isPPoint hU.isQPoint G hGU
    refine ⟨D ∩ col_fam ⁻¹' {col}, Filter.inter_mem hDU hcol_mem, col, fun s hsH ↦ ?_⟩
    have hsne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    let a : ℕ := s.1.min' hsne
    let t : Finset ℕ := s.1.erase a
    have ha_mem : a ∈ s.1 := Finset.min'_mem s.1 hsne
    have ht_card : t.card = n := by
      have h_er : t.card = s.1.card - 1 := Finset.card_erase_of_mem ha_mem
      rw [s.2] at h_er
      omega
    have ha_not : a ∉ t := Finset.notMem_erase a s.1
    have haH : a ∈ D ∩ col_fam ⁻¹' {col} := hsH (Finset.mem_coe.mpr ha_mem)
    have ht_sub : (t : Set ℕ) ⊆ H_fam a := by
      intro b hb
      have hbs : b ∈ s.1 := Finset.erase_subset a s.1 (Finset.mem_coe.mp hb)
      have hb_ne : b ≠ a := (Finset.mem_erase.mp (Finset.mem_coe.mp hb)).1
      have ha_le : a ≤ b := Finset.min'_le s.1 b hbs
      have hbD : b ∈ D := (hsH (Finset.mem_coe.mpr hbs)).1
      exact (hD_diag a haH.1 b hbD (lt_of_le_of_ne ha_le hb_ne.symm)).1
    have hc_eq : cSub a ⟨t, ht_card⟩ = col := (hH_homog a ⟨t, ht_card⟩ ht_sub).trans haH.2
    have hs_eq : s = ⟨insert a t, by rw [Finset.card_insert_of_notMem ha_not, ht_card]⟩ :=
      Subtype.ext (Finset.insert_erase ha_mem).symm
    dsimp only [cSub] at hc_eq
    split_ifs at hc_eq
    exact hs_eq.symm ▸ hc_eq

/-- **Finite-Color $n$-Subset Ramsey Theorem for Ramsey Ultrafilters**: every coloring of
`n`-element subsets of `ℕ` into a finite color type `κ` has a homogeneous member `H ∈ U`. -/
theorem IsRamseyUltrafilter.exists_homogeneous_finset_card {U : Ultrafilter ℕ}
    (hU : IsRamseyUltrafilter U) (n : ℕ) {κ : Type*} [Finite κ]
    (c : {s : Finset ℕ // s.card = n} → κ) :
    ∃ H ∈ U, ∃ col : κ, ∀ s : {s : Finset ℕ // s.card = n},
      (s.1 : Set ℕ) ⊆ H → c s = col :=
  IsSelective.exists_homogeneous_finset_card (isSelective_of_isRamseyUltrafilter hU) n c

/-- **$k$-Color $n$-Subset Ramsey Extension**: specialization of
`IsRamseyUltrafilter.exists_homogeneous_finset_card` to `Fin k`-valued colorings. -/
theorem IsRamseyUltrafilter.homogeneous_finset_card_fin {U : Ultrafilter ℕ}
    (hU : IsRamseyUltrafilter U) (n k : ℕ) (c : {s : Finset ℕ // s.card = n} → Fin k) :
    ∃ H ∈ U, ∃ col : Fin k, ∀ s : {s : Finset ℕ // s.card = n},
      (s.1 : Set ℕ) ⊆ H → c s = col :=
  hU.exists_homogeneous_finset_card n c

/-- Under the Continuum Hypothesis `𝔠 = ℵ₁`, there exists a Ramsey and Rudin–Keisler minimal
selective ultrafilter on `ℕ`. -/
theorem exists_isRamseyUltrafilter_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter ℕ, IsRamseyUltrafilter U ∧ IsRKMinimal U ∧ U.IsSelective := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_isSelective_of_continuum_eq_aleph_one hCH
  exact ⟨U, (isSelective_iff_isRamseyUltrafilter U).mp hU,
    (isSelective_iff_isRKMinimal U).mp hU, hU⟩

/-- No ultrafilter Rudin–Keisler equivalent to a Fubini product of two free ultrafilters on `ℕ`
is a Ramsey ultrafilter. -/
theorem not_isRamseyUltrafilter_of_equiv_fubiniProd {U V W : Ultrafilter ℕ}
    (hU : U.IsFree) (hV : V.IsFree) (hW : W.RudinKeislerEquiv (U.fubiniProd V)) :
    ¬ IsRamseyUltrafilter W :=
  fun hR ↦ Ultrafilter.not_isSelective_of_equiv_fubiniProd
    ((Ultrafilter.isFree_iff U).mp hU) ((Ultrafilter.isFree_iff V).mp hV) hW
    ((isSelective_iff_isRamseyUltrafilter W).mpr hR)

/-- No ultrafilter Rudin–Keisler equivalent to a Fubini product of two free ultrafilters on `ℕ`
is Rudin–Keisler minimal. -/
theorem not_isRKMinimal_of_equiv_fubiniProd {U V W : Ultrafilter ℕ}
    (hU : U.IsFree) (hV : V.IsFree) (hW : W.RudinKeislerEquiv (U.fubiniProd V)) :
    ¬ IsRKMinimal W :=
  fun hM ↦ Ultrafilter.not_isSelective_of_equiv_fubiniProd
    ((Ultrafilter.isFree_iff U).mp hU) ((Ultrafilter.isFree_iff V).mp hV) hW
    ((isSelective_iff_isRKMinimal W).mpr hM)

/-- Unconditional existence witness: there exists a free ultrafilter on `ℕ` that is neither Ramsey
nor Rudin–Keisler minimal. -/
theorem exists_isFree_not_isRamsey_and_not_isRKMinimal :
    ∃ U : Ultrafilter ℕ, U.IsFree ∧ ¬ IsRamseyUltrafilter U ∧ ¬ IsRKMinimal U := by
  obtain ⟨U, hfree, hnotSel⟩ := Ultrafilter.exists_isFree_and_not_isSelective
  exact ⟨U, hfree,
    fun hR ↦ hnotSel ((isSelective_iff_isRamseyUltrafilter U).mpr hR),
    fun hM ↦ hnotSel ((isSelective_iff_isRKMinimal U).mpr hM)⟩

end BoothKunen

/-! ### Section 3: Ultrafilter Tensor Product, Stone–Čech Addition, and Noncommutativity -/

section UltrafilterTensor

/-- The **ultrafilter tensor product** `U ⊗ V` on `α × β`, defined canonically via
`Ultrafilter.fubiniProd`. -/
def ultrafilterTensor {α β : Type*} (U : Ultrafilter α) (V : Ultrafilter β) :
    Ultrafilter (α × β) :=
  U.fubiniProd V

/-- Definitional unfolding of `ultrafilterTensor` as `Ultrafilter.fubiniProd`. -/
theorem ultrafilterTensor_def {α β : Type*} (U : Ultrafilter α) (V : Ultrafilter β) :
    ultrafilterTensor U V = U.fubiniProd V := by
  rfl

/-- Characterization of `ultrafilterTensor` as an ultrafilter bind. -/
theorem ultrafilterTensor_eq_bind {α β : Type*} (U : Ultrafilter α) (V : Ultrafilter β) :
    ultrafilterTensor U V = U.bind (fun a ↦ V.map (Prod.mk a)) := by
  rfl

/-- Membership characterization for `ultrafilterTensor`. -/
@[simp, grind =]
theorem mem_ultrafilterTensor_iff {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β}
    {S : Set (α × β)} :
    S ∈ ultrafilterTensor U V ↔ {a : α | {b : β | (a, b) ∈ S} ∈ V} ∈ U :=
  Ultrafilter.mem_fubiniProd_iff

/-- Eventuality characterization for `ultrafilterTensor`. -/
@[simp, grind =]
theorem eventually_ultrafilterTensor_iff {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β}
    {p : α × β → Prop} :
    (∀ᶠ x in (ultrafilterTensor U V : Filter (α × β)), p x) ↔
      ∀ᶠ a in (U : Filter α), ∀ᶠ b in (V : Filter β), p (a, b) :=
  Ultrafilter.eventually_fubiniProd

/-- Left principal factor formula for `ultrafilterTensor`. -/
@[simp, grind =]
theorem pure_ultrafilterTensor {α β : Type*} (a : α) (V : Ultrafilter β) :
    ultrafilterTensor (pure a) V = V.map (Prod.mk a) :=
  Ultrafilter.pure_fubiniProd a V

/-- Right principal factor formula for `ultrafilterTensor`. -/
@[simp, grind =]
theorem ultrafilterTensor_pure {α β : Type*} (U : Ultrafilter α) (b : β) :
    ultrafilterTensor U (pure b) = U.map (fun a ↦ (a, b)) :=
  Ultrafilter.fubiniProd_pure U b

/-- First projection of `ultrafilterTensor`. -/
@[simp, grind =]
theorem map_fst_ultrafilterTensor {α β : Type*} (U : Ultrafilter α) (V : Ultrafilter β) :
    Ultrafilter.map Prod.fst (ultrafilterTensor U V) = U :=
  Ultrafilter.map_fst_fubiniProd U V

/-- Second projection of `ultrafilterTensor`. -/
@[simp, grind =]
theorem map_snd_ultrafilterTensor {α β : Type*} (U : Ultrafilter α) (V : Ultrafilter β) :
    Ultrafilter.map Prod.snd (ultrafilterTensor U V) = V :=
  Ultrafilter.map_snd_fubiniProd U V

/-- Rectangle membership in `ultrafilterTensor`. -/
@[grind =]
theorem prod_mem_ultrafilterTensor_iff {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β}
    {A : Set α} {B : Set β} :
    A ×ˢ B ∈ ultrafilterTensor U V ↔ A ∈ U ∧ B ∈ V :=
  Ultrafilter.prod_mem_fubiniProd_iff

/-- Functoriality of `ultrafilterTensor` under product maps `Prod.map f g`. -/
theorem map_prod_ultrafilterTensor {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (U : Ultrafilter α) (V : Ultrafilter β) :
    (ultrafilterTensor U V).map (Prod.map f g) =
      ultrafilterTensor (U.map f) (V.map g) := by
  ext S
  simp only [Ultrafilter.mem_map, mem_ultrafilterTensor_iff]
  rfl

/-- **Associativity of `ultrafilterTensor`** up to the canonical associator `Equiv.prodAssoc`. -/
theorem ultrafilterTensor_assoc {α β γ : Type*}
    (U : Ultrafilter α) (V : Ultrafilter β) (W : Ultrafilter γ) :
    (ultrafilterTensor (ultrafilterTensor U V) W).map (Equiv.prodAssoc α β γ) =
      ultrafilterTensor U (ultrafilterTensor V W) := by
  ext S
  simp only [Ultrafilter.mem_map, mem_ultrafilterTensor_iff]
  rfl

/-- Freeness of the left factor implies freeness of `ultrafilterTensor U V`. -/
theorem ultrafilterTensor_isFree_left {α β : Type*} {U : Ultrafilter α} (V : Ultrafilter β)
    (hU : U.IsFree) :
    (ultrafilterTensor U V).IsFree :=
  (Ultrafilter.isFree_iff _).mpr
    (Ultrafilter.fubiniProd_le_cofinite_left ((Ultrafilter.isFree_iff U).mp hU))

/-- Freeness of the right factor implies freeness of `ultrafilterTensor U V`. -/
theorem ultrafilterTensor_isFree_right {α β : Type*} (U : Ultrafilter α) {V : Ultrafilter β}
    (hV : V.IsFree) :
    (ultrafilterTensor U V).IsFree :=
  (Ultrafilter.isFree_iff _).mpr
    (Ultrafilter.fubiniProd_le_cofinite_right ((Ultrafilter.isFree_iff V).mp hV))

/-- The Cantor-paired tensor product on `ℕ`, defined by pushing `ultrafilterTensor U V` forward
along `Nat.pair`. -/
def ultrafilterNatTensor (U V : Ultrafilter ℕ) : Ultrafilter ℕ :=
  (ultrafilterTensor U V).map (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2)

/-- Definitional unfolding of `ultrafilterNatTensor`. -/
theorem ultrafilterNatTensor_def (U V : Ultrafilter ℕ) :
    ultrafilterNatTensor U V = (ultrafilterTensor U V).map (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) := by
  rfl

/-- Membership characterization for `ultrafilterNatTensor`. -/
@[simp, grind =]
theorem mem_ultrafilterNatTensor_iff {U V : Ultrafilter ℕ} {S : Set ℕ} :
    S ∈ ultrafilterNatTensor U V ↔
      {a : ℕ | {b : ℕ | Nat.pair a b ∈ S} ∈ V} ∈ U := by
  simp [ultrafilterNatTensor_def, Ultrafilter.mem_map]

/-- `ultrafilterNatTensor U V` is Rudin–Keisler equivalent to `ultrafilterTensor U V`. -/
theorem ultrafilterNatTensor_rudinKeislerEquiv (U V : Ultrafilter ℕ) :
    (ultrafilterNatTensor U V).RudinKeislerEquiv (ultrafilterTensor U V) := by
  have hEq : (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) = (Nat.pairEquiv : ℕ × ℕ → ℕ) := by
    funext ⟨a, b⟩
    rfl
  rw [ultrafilterNatTensor_def, hEq]
  exact Ultrafilter.RudinKeislerEquiv.of_equiv Nat.pairEquiv (ultrafilterTensor U V)

/-- The additive tensor pushforward `U +_β V` on an additive magma `S`, pushing
`ultrafilterTensor U V` forward along `(p.1, p.2) ↦ p.1 + p.2`. -/
def ultrafilterTensorAdd {S : Type*} [Add S] (U V : Ultrafilter S) : Ultrafilter S :=
  (ultrafilterTensor U V).map (fun p : S × S ↦ p.1 + p.2)

/-- Definitional unfolding of `ultrafilterTensorAdd`. -/
theorem ultrafilterTensorAdd_def {S : Type*} [Add S] (U V : Ultrafilter S) :
    ultrafilterTensorAdd U V = (ultrafilterTensor U V).map (fun p : S × S ↦ p.1 + p.2) := by
  rfl

/-- **Agreement with Stone–Čech Right-Topological Ultrafilter Addition**: `ultrafilterTensorAdd`
coincides definitionally on ultrafilter membership with `ultrafilterRightSemigroupAdd`. -/
theorem ultrafilterTensorAdd_eq_rightSemigroupAdd {S : Type*} [Add S]
    (U V : Ultrafilter S) :
    ultrafilterTensorAdd U V =
      PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd U V := by
  ext A
  rw [ultrafilterTensorAdd_def, Ultrafilter.mem_map, mem_ultrafilterTensor_iff,
    PaperLib.SetTheory.Ultrafilter.mem_ultrafilterRightSemigroupAdd_iff]
  rfl

/-- Membership characterization for `ultrafilterTensorAdd`. -/
@[simp, grind =]
theorem mem_ultrafilterTensorAdd_iff {S : Type*} [Add S] {U V : Ultrafilter S} {A : Set S} :
    A ∈ ultrafilterTensorAdd U V ↔ {x : S | {y : S | x + y ∈ A} ∈ V} ∈ U := by
  rw [ultrafilterTensorAdd_eq_rightSemigroupAdd,
    PaperLib.SetTheory.Ultrafilter.mem_ultrafilterRightSemigroupAdd_iff]

/-- Associativity of `ultrafilterTensorAdd` for any additive semigroup `S`. -/
theorem ultrafilterTensorAdd_assoc {S : Type*} [AddSemigroup S] (U V W : Ultrafilter S) :
    ultrafilterTensorAdd (ultrafilterTensorAdd U V) W =
      ultrafilterTensorAdd U (ultrafilterTensorAdd V W) := by
  simp only [ultrafilterTensorAdd_eq_rightSemigroupAdd]
  exact PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd_assoc U V W

/-- Left identity law for `ultrafilterTensorAdd` on an `AddZeroClass`. -/
@[simp, grind =]
theorem ultrafilterTensorAdd_zero_left {S : Type*} [AddZeroClass S] (V : Ultrafilter S) :
    ultrafilterTensorAdd (pure 0) V = V := by
  rw [ultrafilterTensorAdd_eq_rightSemigroupAdd]
  exact PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd_zero_left V

/-- Right identity law for `ultrafilterTensorAdd` on an `AddZeroClass`. -/
@[simp, grind =]
theorem ultrafilterTensorAdd_zero_right {S : Type*} [AddZeroClass S] (U : Ultrafilter S) :
    ultrafilterTensorAdd U (pure 0) = U := by
  rw [ultrafilterTensorAdd_eq_rightSemigroupAdd]
  exact PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd_zero_right U

/-- Under `ultrafilterHomeomorphStoneCech`, `ultrafilterTensorAdd U V` transports directly to
`stoneCechRightSemigroupAdd` on `StoneCech S`. -/
theorem ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd {S : Type*}
    [TopologicalSpace S] [DiscreteTopology S] [Add S] (U V : Ultrafilter S) :
    PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech (ultrafilterTensorAdd U V) =
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech U)
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech V) := by
  rw [PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd_def,
    Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    ultrafilterTensorAdd_eq_rightSemigroupAdd]

/-- `stoneCechRightSemigroupAdd` equals the transport of `ultrafilterTensorAdd` along
`ultrafilterHomeomorphStoneCech`. -/
theorem stoneCechRightSemigroupAdd_eq_ultrafilterTensorAdd {S : Type*}
    [TopologicalSpace S] [DiscreteTopology S] [Add S] (p q : StoneCech S) :
    PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd p q =
      PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech
        (ultrafilterTensorAdd
          (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech.symm p)
          (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech.symm q)) := by
  rw [PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd_def,
    ultrafilterTensorAdd_eq_rightSemigroupAdd]

/-- **Strict Noncommutativity on `ℕ × ℕ`**: for every pair of free ultrafilters `U, V` on `ℕ`
(including `U = V`), `ultrafilterTensor U V ≠ (ultrafilterTensor V U).map Prod.swap`. -/
theorem ultrafilterTensor_ne_swap_of_isFree (U V : Ultrafilter ℕ)
    (hU : U.IsFree) (hV : V.IsFree) :
    ultrafilterTensor U V ≠ (ultrafilterTensor V U).map Prod.swap := by
  intro hEq
  have h1 : {p : ℕ × ℕ | p.1 < p.2} ∈ ultrafilterTensor U V :=
    Ultrafilter.lt_mem_fubiniProd_of_le_cofinite U ((Ultrafilter.isFree_iff V).mp hV)
  have h2 : {p : ℕ × ℕ | p.1 < p.2} ∈ ultrafilterTensor V U :=
    Ultrafilter.lt_mem_fubiniProd_of_le_cofinite V ((Ultrafilter.isFree_iff U).mp hU)
  rw [hEq, Ultrafilter.mem_map] at h1
  have hempty : (Prod.swap ⁻¹' {p : ℕ × ℕ | p.1 < p.2}) ∩ {p : ℕ × ℕ | p.1 < p.2} = ∅ := by
    ext ⟨a, b⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Prod.fst_swap, Prod.snd_swap,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  exact (ultrafilterTensor V U).empty_notMem (hempty ▸ Filter.inter_mem h1 h2)

/-- Sharpness example for `ultrafilterTensor_ne_swap_of_isFree`: principal ultrafilters
`pure 0 ⊗ pure 0` are swap-invariant. -/
example :
    ultrafilterTensor (pure 0 : Ultrafilter ℕ) (pure 0) =
      (ultrafilterTensor (pure 0 : Ultrafilter ℕ) (pure 0)).map Prod.swap := by
  simp

/-- **Strict Noncommutativity on `ℕ` via `Nat.pair`**: distinct ultrafilters on `ℕ` always have
distinct Cantor-paired tensor products. -/
theorem ultrafilterNatTensor_ne_comm {U V : Ultrafilter ℕ} (hUV : U ≠ V) :
    ultrafilterNatTensor U V ≠ ultrafilterNatTensor V U := by
  intro hEq
  apply hUV
  have hfst := congrArg (Ultrafilter.map (fun n : ℕ ↦ (Nat.unpair n).1)) hEq
  have hcomp : (fun n : ℕ ↦ (Nat.unpair n).1) ∘ (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) = Prod.fst := by
    funext ⟨a, b⟩
    simp
  simp only [ultrafilterNatTensor_def, Ultrafilter.map_map, hcomp,
    map_fst_ultrafilterTensor] at hfst
  exact hfst

/-- **Strict Noncommutativity of Swapped Cantor-Paired Tensor**: for all free `U, V` on `ℕ`,
pushing along `Nat.pair` separates `U ⊗ V` from the swapped product `(V ⊗ U).map (swap)`. -/
theorem ultrafilterNatTensor_ne_swap_of_isFree {U V : Ultrafilter ℕ}
    (hU : U.IsFree) (hV : V.IsFree) :
    ultrafilterNatTensor U V ≠
      (ultrafilterTensor V U).map (fun p : ℕ × ℕ ↦ Nat.pair p.2 p.1) := by
  intro hEq
  apply ultrafilterTensor_ne_swap_of_isFree U V hU hV
  have hunp := congrArg (Ultrafilter.map Nat.unpair) hEq
  have hL : Nat.unpair ∘ (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) = id := by
    funext ⟨a, b⟩
    simp
  have hR : Nat.unpair ∘ (fun p : ℕ × ℕ ↦ Nat.pair p.2 p.1) = Prod.swap := by
    funext ⟨a, b⟩
    simp [Prod.swap]
  simpa only [ultrafilterNatTensor_def, Ultrafilter.map_map, hL, hR, Ultrafilter.map_id] using hunp

/-- **Sharp Commutation Boundary in `(βℕ, +)`**: for every ultrafilter `U` on `ℕ`, its successor
shift `V = U.map (· + 1)` is distinct from `U` (and free when `U` is free), yet commutes with `U`
under `ultrafilterTensorAdd` and `stoneCechRightSemigroupAdd`. -/
theorem ultrafilterTensorAdd_succ_comm (U : Ultrafilter ℕ) :
    let V := U.map (· + 1)
    V ≠ U ∧ (U.IsFree → V.IsFree) ∧
      ultrafilterTensorAdd U V = ultrafilterTensorAdd V U ∧
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech U)
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech V) =
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech V)
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech U) := by
  intro V
  have hne : V ≠ U := rudinKeisler_selfMap_succ_ne U
  have hfree : U.IsFree → V.IsFree := fun hU ↦
    isFree_map_of_injective hU fun _ _ h ↦ by omega
  have hadd : ultrafilterTensorAdd U V = ultrafilterTensorAdd V U := by
    ext A
    simp only [mem_ultrafilterTensorAdd_iff, V, Ultrafilter.mem_map]
    have hsub : ∀ x : ℕ, (fun n : ℕ ↦ n + 1) ⁻¹' {y : ℕ | x + y ∈ A} =
        {y : ℕ | (x + 1) + y ∈ A} := fun x ↦ by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [show x + (y + 1) = (x + 1) + y by omega]
    have hset : {x : ℕ | (fun n : ℕ ↦ n + 1) ⁻¹' {y : ℕ | x + y ∈ A} ∈ U} =
        (fun n : ℕ ↦ n + 1) ⁻¹' {x : ℕ | {y : ℕ | x + y ∈ A} ∈ U} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hsub x]
    change {x : ℕ | (fun n : ℕ ↦ n + 1) ⁻¹' {y : ℕ | x + y ∈ A} ∈ U} ∈ U ↔
      (fun n : ℕ ↦ n + 1) ⁻¹' {x : ℕ | {y : ℕ | x + y ∈ A} ∈ U} ∈ U
    rw [hset]
  have hsc :
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech U)
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech V) =
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech V)
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech U) := by
    rw [← ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd,
      ← ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd, hadd]
  exact ⟨hne, hfree, hadd, hsc⟩

private lemma log_two_add_eq_or_succ {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) :
    Nat.log 2 (a + b) = Nat.log 2 b ∨ Nat.log 2 (a + b) = Nat.log 2 b + 1 := by
  have hlo : Nat.log 2 b ≤ Nat.log 2 (a + b) := Nat.log_mono_right (Nat.le_add_left b a)
  have hlt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) b
  have hsum_lt : a + b < 2 ^ (Nat.log 2 b + 2) := by
    rw [Nat.pow_succ]
    omega
  have hhi : Nat.log 2 (a + b) < Nat.log 2 b + 2 := by
    by_contra! hge
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
    have hle := Nat.pow_log_le_self 2 (by omega : a + b ≠ 0)
    omega
  omega

private lemma mem_ultrafilterTensorAdd_log_mod_four {U V : Ultrafilter ℕ} (hV : V.IsFree)
    {r : ℕ} (hrV : {y : ℕ | 0 < y ∧ Nat.log 2 y % 4 = r} ∈ V) :
    {z : ℕ | Nat.log 2 z % 4 = r ∨ Nat.log 2 z % 4 = (r + 1) % 4} ∈
      ultrafilterTensorAdd U V := by
  rw [mem_ultrafilterTensorAdd_iff]
  refine Filter.mem_of_superset Filter.univ_mem fun x _ ↦ ?_
  have hx_ge : {y : ℕ | x ≤ y} ∈ V := by
    have hc : (Set.Iio x)ᶜ ∈ V :=
      (Ultrafilter.isFree_iff_compl_mem_of_finite V).mp hV (Set.Iio x) (Set.finite_lt_nat x)
    refine Filter.mem_of_superset hc fun y hy ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt] at hy
    exact hy
  refine Filter.mem_of_superset (Filter.inter_mem hx_ge hrV) fun y ⟨hxy, hy_pos, hy_log⟩ ↦ ?_
  rcases log_two_add_eq_or_succ hy_pos hxy with hEq | hSucc
  · left
    rw [hEq, hy_log]
  · right
    rw [hSucc, Nat.add_mod, hy_log]

private lemma ultrafilterTensorAdd_ne_comm_of_log_mod_four {U V : Ultrafilter ℕ}
    (hU : U.IsFree) (hV : V.IsFree) {r₀ r₁ : ℕ} (hr₁ : r₁ = (r₀ + 2) % 4)
    (hUmem : {x : ℕ | 0 < x ∧ Nat.log 2 x % 4 = r₁} ∈ U)
    (hVmem : {y : ℕ | 0 < y ∧ Nat.log 2 y % 4 = r₀} ∈ V) :
    ultrafilterTensorAdd U V ≠ ultrafilterTensorAdd V U := by
  intro hEq
  have hUV_mem := mem_ultrafilterTensorAdd_log_mod_four (U := U) hV hVmem
  have hVU_mem := mem_ultrafilterTensorAdd_log_mod_four (U := V) hU hUmem
  rw [hEq] at hUV_mem
  have hempty :
      {z : ℕ | Nat.log 2 z % 4 = r₀ ∨ Nat.log 2 z % 4 = (r₀ + 1) % 4} ∩
        {z : ℕ | Nat.log 2 z % 4 = r₁ ∨ Nat.log 2 z % 4 = (r₁ + 1) % 4} = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := Nat.mod_lt (Nat.log 2 z) (by omega : 0 < 4)
    omega
  exact (ultrafilterTensorAdd V U).empty_notMem (hempty ▸ Filter.inter_mem hUV_mem hVU_mem)

private lemma pow_four_add_strictMono (r : ℕ) :
    StrictMono (fun k : ℕ ↦ 2 ^ (4 * k + r)) := by
  intro a b hab
  exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)

private lemma log_pow_four_add_mem_map {U : Ultrafilter ℕ} {r : ℕ} (hr : r < 4) :
    {x : ℕ | 0 < x ∧ Nat.log 2 x % 4 = r} ∈ U.map (fun k : ℕ ↦ 2 ^ (4 * k + r)) := by
  rw [Ultrafilter.mem_map]
  refine Filter.mem_of_superset Filter.univ_mem fun k _ ↦ ?_
  refine ⟨Nat.pow_pos (by omega), ?_⟩
  rw [Nat.log_pow (by omega : 1 < 2) (4 * k + r)]
  omega

/-- **Separated-Sequence Noncommutativity on `βℕ`**: for ANY two free ultrafilters `U, V` on `ℕ`,
pushing them forward along the separated dyadic sequences `k ↦ 2^(4k)` and `k ↦ 2^(4k+2)`
produces strictly noncommuting elements in `(βℕ, +)`. -/
theorem stoneCechRightSemigroupAdd_map_pow_four_ne_comm (U V : Ultrafilter ℕ)
    (hU : U.IsFree) (hV : V.IsFree) :
    PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
      (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech
        (U.map fun k : ℕ ↦ 2 ^ (4 * k)))
      (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech
        (V.map fun k : ℕ ↦ 2 ^ (4 * k + 2))) ≠
    PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
      (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech
        (V.map fun k : ℕ ↦ 2 ^ (4 * k + 2)))
      (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech
        (U.map fun k : ℕ ↦ 2 ^ (4 * k))) := by
  let U' := U.map (fun k : ℕ ↦ 2 ^ (4 * k))
  let V' := V.map (fun k : ℕ ↦ 2 ^ (4 * k + 2))
  have hU' : U'.IsFree := isFree_map_of_injective hU (pow_four_add_strictMono 0).injective
  have hV' : V'.IsFree := isFree_map_of_injective hV (pow_four_add_strictMono 2).injective
  have h0_mem : {x : ℕ | 0 < x ∧ Nat.log 2 x % 4 = 0} ∈ U' := by
    have h0 := log_pow_four_add_mem_map (U := U) (r := 0) (by omega)
    simpa only [Nat.add_zero] using h0
  have hne : ultrafilterTensorAdd U' V' ≠ ultrafilterTensorAdd V' U' :=
    ultrafilterTensorAdd_ne_comm_of_log_mod_four hU' hV' (r₀ := 2) (r₁ := 0)
      (by decide) h0_mem (log_pow_four_add_mem_map (U := V) (r := 2) (by omega))
  intro hEq
  rw [← ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd,
    ← ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd] at hEq
  exact hne (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech.injective hEq)

/-- **Hindman–Strauss Noncommutativity Witness**: every free ultrafilter `q` on `ℕ` fails to
commute with some free ultrafilter `u` in `(βℕ, +)`. -/
theorem hindmanStrauss_exists_noncomm_of_isFree (q : Ultrafilter ℕ) (hq : q.IsFree) :
    ∃ u : Ultrafilter ℕ, u.IsFree ∧
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech u)
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech q) ≠
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech q)
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech u) := by
  obtain ⟨r, hrq⟩ := exists_mem_preimage_singleton_of_finite q
    (fun y : ℕ ↦ (⟨Nat.log 2 y % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4))
  have hq_pos : {y : ℕ | 0 < y} ∈ q := by
    have hc : ({0} : Set ℕ)ᶜ ∈ q :=
      (Ultrafilter.isFree_iff_compl_mem_of_finite q).mp hq {0} (Set.finite_singleton 0)
    exact Filter.mem_of_superset hc fun y hy ↦
      Nat.pos_of_ne_zero fun h0 ↦ hy (Set.mem_singleton_iff.mpr h0)
  have hq_mem : {y : ℕ | 0 < y ∧ Nat.log 2 y % 4 = r.1} ∈ q := by
    refine Filter.mem_of_superset (Filter.inter_mem hq_pos hrq) fun y ⟨hy0, hyr⟩ ↦ ⟨hy0, ?_⟩
    exact congrArg Fin.val hyr
  let r₁ : ℕ := (r.1 + 2) % 4
  have hr₁_lt : r₁ < 4 := Nat.mod_lt _ (by omega)
  let u : Ultrafilter ℕ := (Filter.hyperfilter ℕ).map (fun k : ℕ ↦ 2 ^ (4 * k + r₁))
  have hu_free : u.IsFree :=
    isFree_map_of_injective (Ultrafilter.isFree_hyperfilter ℕ)
      (pow_four_add_strictMono r₁).injective
  have hu_mem : {x : ℕ | 0 < x ∧ Nat.log 2 x % 4 = r₁} ∈ u :=
    log_pow_four_add_mem_map (U := Filter.hyperfilter ℕ) hr₁_lt
  have hne : ultrafilterTensorAdd u q ≠ ultrafilterTensorAdd q u :=
    ultrafilterTensorAdd_ne_comm_of_log_mod_four hu_free hq rfl hu_mem hq_mem
  refine ⟨u, hu_free, fun hEq ↦ ?_⟩
  rw [← ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd,
    ← ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd] at hEq
  exact hne (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech.injective hEq)

private lemma isFree_nat_iff_forall_ne_pure (q : Ultrafilter ℕ) :
    q.IsFree ↔ ∀ n : ℕ, q ≠ pure n := by
  refine ⟨fun hq n hEq ↦ Ultrafilter.not_isFree_pure n (hEq ▸ hq), fun hne ↦ ?_⟩
  by_contra hnot
  rw [Ultrafilter.isFree_iff, Filter.le_def, not_forall] at hnot
  rcases hnot with ⟨S, hnot⟩
  push Not at hnot
  rcases hnot with ⟨hScof, hSnot⟩
  have hcompl : Sᶜ ∈ q := Ultrafilter.compl_mem_iff_notMem.mpr hSnot
  obtain ⟨n, -, hEq⟩ := Ultrafilter.eq_pure_of_finite_mem (Filter.mem_cofinite.mp hScof) hcompl
  exact hne n hEq

/-- **Hindman–Strauss Center Theorem on `(Ultrafilter ℕ, +)`**: an ultrafilter `q` lies in the
center of `(Ultrafilter ℕ, ultrafilterTensorAdd)` if and only if `q` is principal. -/
theorem hindmanStrauss_center_ultrafilterAdd_iff (q : Ultrafilter ℕ) :
    (∀ p : Ultrafilter ℕ, ultrafilterTensorAdd p q = ultrafilterTensorAdd q p) ↔
      ∃ n : ℕ, q = pure n := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨n, hq⟩ p ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hq_free : q.IsFree := (isFree_nat_iff_forall_ne_pure q).mpr hnot
    obtain ⟨u, _, hne⟩ := hindmanStrauss_exists_noncomm_of_isFree q hq_free
    apply hne
    rw [← ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd,
      ← ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd, hcomm u]
  · subst hq
    ext A
    simp only [mem_ultrafilterTensorAdd_iff, Ultrafilter.mem_pure, Set.mem_ofPred_eq,
      Nat.add_comm]

/-- **Hindman–Strauss Center Theorem on `(βℕ, +)`**: an element `q : StoneCech ℕ` lies in the
center of `(βℕ, stoneCechRightSemigroupAdd)` if and only if `q = stoneCechUnit n` for some
`n : ℕ`. -/
theorem hindmanStrauss_center_stoneCechAdd_iff (q : StoneCech ℕ) :
    (∀ p : StoneCech ℕ,
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd p q =
        PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd q p) ↔
      ∃ n : ℕ, q = stoneCechUnit n := by
  let e := PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech (S := ℕ)
  refine ⟨fun hcomm ↦ ?_, fun ⟨n, hq⟩ p ↦ ?_⟩
  · have hcomm_uf : ∀ p : Ultrafilter ℕ, ultrafilterTensorAdd p (e.symm q) =
        ultrafilterTensorAdd (e.symm q) p := fun p ↦ by
      apply e.injective
      rw [ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd,
        ultrafilterHomeomorphStoneCech_ultrafilterTensorAdd]
      simpa only [e, Homeomorph.apply_symm_apply] using hcomm (e p)
    obtain ⟨n, hn⟩ := (hindmanStrauss_center_ultrafilterAdd_iff (e.symm q)).mp hcomm_uf
    refine ⟨n, ?_⟩
    have hq_eq : q = e (pure n) := by
      rw [← hn]
      exact (e.apply_symm_apply q).symm
    simpa [e] using hq_eq
  · subst hq
    have hsymm : e.symm (stoneCechUnit n) = pure n :=
      PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech_symm_stoneCechUnit n
    rw [stoneCechRightSemigroupAdd_eq_ultrafilterTensorAdd,
      stoneCechRightSemigroupAdd_eq_ultrafilterTensorAdd, hsymm]
    congr 1
    exact ((hindmanStrauss_center_ultrafilterAdd_iff (pure n)).mpr ⟨n, rfl⟩) (e.symm p)

/-- **Ultrafilter Tensor Product Noncommutativity Theorem on `βℕ`**:
bundles strict noncommutativity of `ultrafilterTensor` under coordinate swap on `ℕ × ℕ`,
strict noncommutativity of `ultrafilterNatTensor` for distinct ultrafilters on `ℕ`,
strict noncommutativity of separated dyadic sequences `2^(4k)` and `2^(4k+2)` in `(βℕ, +)`, and
the exact Hindman–Strauss characterization of the center of `(βℕ, +)` as `ℕ`. -/
theorem ultrafilterTensor_noncommutative_betaN :
    (∀ U V : Ultrafilter ℕ, U.IsFree → V.IsFree →
      ultrafilterTensor U V ≠ (ultrafilterTensor V U).map Prod.swap) ∧
    (∀ U V : Ultrafilter ℕ, U ≠ V →
      ultrafilterNatTensor U V ≠ ultrafilterNatTensor V U) ∧
    (∀ U V : Ultrafilter ℕ, U.IsFree → V.IsFree →
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech
          (U.map fun k : ℕ ↦ 2 ^ (4 * k)))
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech
          (V.map fun k : ℕ ↦ 2 ^ (4 * k + 2))) ≠
      PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech
          (V.map fun k : ℕ ↦ 2 ^ (4 * k + 2)))
        (PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech
          (U.map fun k : ℕ ↦ 2 ^ (4 * k)))) ∧
    (∀ q : StoneCech ℕ,
      (∀ p : StoneCech ℕ,
        PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd p q =
          PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd q p) ↔
        ∃ n : ℕ, q = stoneCechUnit n) :=
  ⟨ultrafilterTensor_ne_swap_of_isFree,
   fun _ _ hUV ↦ ultrafilterNatTensor_ne_comm hUV,
   stoneCechRightSemigroupAdd_map_pow_four_ne_comm,
   hindmanStrauss_center_stoneCechAdd_iff⟩

end UltrafilterTensor

end PaperLib.SetTheory.Ultrafilter.RudinFrolik
