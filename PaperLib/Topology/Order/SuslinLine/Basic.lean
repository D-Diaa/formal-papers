module

public import PaperLib.Topology.Order.SuslinLine.Defs

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Order.LinearContinuum
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Cardinal Invariants, Interval Decompositions, and Kunen Reductions of Suslin Lines

Reusable structure theory for linearly ordered topological spaces (LOTS) with the Suslin property
and for Suslin lines:

1. **Bennett--Lutzer cardinal inequalities**: $\aleph_0 \le c(X)$ for infinite Hausdorff spaces,
   $d(X) \le c(X)^+$ for all LOTS (giving $d(X) \le \aleph_1$ under `HasSuslinProperty X` and
   $d(X) = \aleph_1$ for Suslin lines), and $w(X) \le \max(\aleph_0, d(X))$ with $w(X) = d(X)$ for
   densely ordered LOTS (giving $w(X) \le \aleph_1$, $w(X) = \aleph_1$, and an $\omega_1$-indexed
   topological basis of nonempty open sets for densely ordered Suslin lines).
2. **Countable open-interval decomposition**: in any densely ordered endpoint-free ccc LOTS, every
   nonempty open order-connected subset is a countable union of open intervals $(a_n, b_n)$ with
   endpoints inside the set.
3. **Kunen's Suslin-line reductions (under standard Lean axioms, formalized under standard Lean
   axioms, from
   `IsSuslinLine Y`)**: a nontrivial, densely
   ordered, endpoint-free Suslin line with no separable nonempty open intervals; a left-separated
   densely ordered endpoint-free Suslin line with no separable nonempty open intervals; and a
   nontrivial connected Suslin line via `DedekindCut`.
4. **Concrete `[Nontrivial]` non-vacuity witnesses on $\mathbb{Q}$ and $\mathbb{R}$**.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace Cardinal Ordinal OrderDual
open scoped Ordinal

/-! ### Bennett--Lutzer cardinal inequalities for LOTS -/

namespace TopologicalSpace

universe u

/-- Every infinite Hausdorff space has infinite cellularity: $\aleph_0 \le c(X)$. -/
theorem aleph0_le_cellularity (X : Type u) [TopologicalSpace X] [T2Space X] [Infinite X] :
    Cardinal.aleph0 ≤ cellularity X := by
  refine Cardinal.aleph0_le.mpr fun n ↦ ?_
  let f : Fin n ↪ X := (Fin.valEmbedding).trans (Infinite.natEmbedding X)
  classical
  choose U V hUo hVo hfU hfV hUV using fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
    t2_separation (f.injective.ne p.2.ne)
  let W : Fin n → Set X := fun i ↦
    (⋂ (j : Fin n) (h : i < j), U ⟨(i, j), h⟩) ∩ (⋂ (j : Fin n) (h : j < i), V ⟨(j, i), h⟩)
  have hWo : ∀ i, IsOpen (W i) := fun i ↦
    (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun h ↦ hUo ⟨(i, j), h⟩).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun h ↦ hVo ⟨(j, i), h⟩)
  have hfW : ∀ i, f i ∈ W i := fun i ↦
    ⟨mem_iInter₂.mpr fun j h ↦ hfU ⟨(i, j), h⟩, mem_iInter₂.mpr fun j h ↦ hfV ⟨(j, i), h⟩⟩
  have hWdisj : Pairwise fun i j ↦ Disjoint (W i) (W j) := fun i j hij ↦
    (lt_or_gt_of_ne hij).elim
      (fun h ↦ (hUV ⟨(i, j), h⟩).mono
        (inter_subset_left.trans (iInter₂_subset j h))
        (inter_subset_right.trans (iInter₂_subset i h)))
      (fun h ↦ (hUV ⟨(j, i), h⟩).symm.mono
        (inter_subset_right.trans (iInter₂_subset j h))
        (inter_subset_left.trans (iInter₂_subset i h)))
  have hWinj : Function.Injective W := fun i j heq ↦ by_contra fun hne ↦
    disjoint_left.mp (hWdisj hne) (hfW i) (heq ▸ hfW i)
  have hcell : IsCellularFamily (Set.range W) := isCellularFamily_iff.mpr ⟨by
    rintro _ ⟨i, rfl⟩; exact ⟨hWo i, f i, hfW i⟩, by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hWdisj fun h ↦ hne (congr_arg W h)⟩
  have hcard : (n : Cardinal.{u}) = #(Set.range W) := by
    simpa using Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofInjective W hWinj⟩
  exact hcard ▸ card_le_cellularity_of_isCellularFamily hcell

end TopologicalSpace

namespace OrderTopology

section CardinalInequalities

universe u

private lemma two_mul_add_two_lt_ord {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ)
    {a : Ordinal.{u}} (ha : a < μ.ord) : 2 * a + 2 < μ.ord := by
  rw [Cardinal.lt_ord] at ha ⊢
  rw [Ordinal.card_add, Ordinal.card_mul, show (2 : Ordinal.{u}).card = 2 by simp]
  have h2 : (2 : Cardinal.{u}) < μ := (Cardinal.lt_aleph0.mpr ⟨2, rfl⟩).trans_le hμ
  exact Cardinal.add_lt_of_lt hμ (Cardinal.mul_lt_of_lt hμ h2 ha) h2

private lemma ord_le_cellularity_of_strictMono {X : Type u} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ)
    {g : μ.ord.ToType → X} (hg : StrictMono g) : μ ≤ cellularity X := by
  have h12 : ∀ a : Ordinal.{u}, 2 * a + 1 < 2 * a + 2 := fun a ↦
    (add_lt_add_iff_left (2 * a)).mpr (by norm_num)
  let I : μ.ord.ToType → Set X := fun a ↦ Set.Ioo
    (g (ToType.mk ⟨2 * a.toOrd.1,
      (Order.lt_succ _).trans ((h12 _).trans (two_mul_add_two_lt_ord hμ a.toOrd.2))⟩))
    (g (ToType.mk ⟨2 * a.toOrd.1 + 2, two_mul_add_two_lt_ord hμ a.toOrd.2⟩))
  have hIne : ∀ a, (I a).Nonempty := fun a ↦
    ⟨g (ToType.mk ⟨2 * a.toOrd.1 + 1, (h12 _).trans (two_mul_add_two_lt_ord hμ a.toOrd.2)⟩),
      hg (ToType.mk.strictMono (Order.lt_succ (2 * a.toOrd.1))), hg (ToType.mk.strictMono (h12 _))⟩
  have hIlt : ∀ {a b : μ.ord.ToType}, a < b → Set.LtSet (I a) (I b) := fun {a b} hab _ hx _ hy ↦ by
    have h1 : a.toOrd.1 + 1 ≤ b.toOrd.1 := Order.succ_le_iff.mpr (ToType.mk.symm.strictMono hab)
    have hle : (⟨2 * a.toOrd.1 + 2, two_mul_add_two_lt_ord hμ a.toOrd.2⟩ : Set.Iio μ.ord) ≤
        ⟨2 * b.toOrd.1,
          (Order.lt_succ _).trans ((h12 _).trans (two_mul_add_two_lt_ord hμ b.toOrd.2))⟩ :=
      calc (2 : Ordinal.{u}) * a.toOrd.1 + 2 = 2 * (a.toOrd.1 + 1) := by rw [mul_add]; simp
        _ ≤ 2 * b.toOrd.1 := mul_le_mul_right h1 2
    exact (hx.2.trans_le (hg.monotone (ToType.mk.monotone hle))).trans hy.1
  have hIdisj : Pairwise fun a b ↦ Disjoint (I a) (I b) := fun a b hab ↦
    (lt_or_gt_of_ne hab).elim (fun h ↦ (hIlt h).disjoint) fun h ↦ (hIlt h).disjoint.symm
  have hIinj : Function.Injective I := fun a b heq ↦ by_contra fun hne ↦
    let ⟨x, hx⟩ := hIne a; disjoint_left.mp (hIdisj hne) hx (heq ▸ hx)
  have hcell : IsCellularFamily (Set.range I) := isCellularFamily_iff.mpr ⟨by
    rintro _ ⟨a, rfl⟩; exact ⟨isOpen_Ioo, hIne a⟩, by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne; exact hIdisj fun h ↦ hne (congr_arg I h)⟩
  simpa [Cardinal.mk_range_eq I hIinj, Cardinal.mk_ord_toType] using
    card_le_cellularity_of_isCellularFamily hcell

private lemma isOpen_ordConnectedComponent_of_isOpen {X : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] {U : Set X} (hU : IsOpen U) (x : X) :
    IsOpen (Set.ordConnectedComponent U x) :=
  isOpen_iff_mem_nhds.mpr fun y hy ↦ by
    rw [Set.ordConnectedComponent_eq hy]
    exact ordConnectedComponent_mem_nhds.mpr (hU.mem_nhds (Set.ordConnectedComponent_subset hy))

private lemma exists_orderIso_ord_of_card_eq {μ : Cardinal.{u}} {A : Set μ.ord.ToType}
    (hA : #↥A = μ) : Nonempty (μ.ord.ToType ≃o ↥A) := by
  have htype_eq : typeLT μ.ord.ToType = typeLT ↥A := by
    rw [Ordinal.type_toType]
    exact (le_antisymm (by simpa [Ordinal.type_toType] using Ordinal.type_set_le A)
      (Cardinal.ord_le.mpr (by rw [Ordinal.card_type, hA]))).symm
  obtain ⟨f⟩ := Ordinal.type_eq.mp htype_eq
  refine ⟨{ toEquiv := f.toEquiv, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change f a ≤ f b ↔ a ≤ b; rw [← not_lt, ← not_lt, f.map_rel_iff]

private lemma infinite_of_denselyOrdered_nontrivial {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [Nontrivial X] : Infinite X :=
  not_finite_iff_infinite.mp fun _ ↦ by
    obtain ⟨a, b, hab⟩ := exists_pair_lt X
    obtain ⟨m, hm, hmin⟩ := (Set.toFinite (Set.Ioi a)).exists_minimal ⟨b, hab⟩
    obtain ⟨z, haz, hzm⟩ := exists_between hm
    exact hzm.not_ge (hmin haz hzm.le)

/-- **Bennett--Lutzer density bound**: in every linearly ordered topological space $X$ (empty,
finite, or infinite), the topological density is bounded above by the successor cardinal of its
cellularity, $d(X) \le c(X)^+$. -/
theorem topologicalDensity_le_succ_cellularity (X : Type u) [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] : topologicalDensity X ≤ Order.succ (cellularity X) := by
  by_cases hfin : Finite X
  · have : DiscreteTopology X := inferInstance
    have hcell : IsCellularFamily (Set.range fun x : X ↦ ({x} : Set X)) :=
      isCellularFamily_iff.mpr ⟨by
        rintro _ ⟨x, rfl⟩; exact ⟨isOpen_discrete _, singleton_nonempty x⟩, by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne; exact disjoint_singleton.mpr fun h ↦ hne (congr_arg _ h)⟩
    have hX_le : #X ≤ cellularity X := by
      simpa [Cardinal.mk_range_eq _ singleton_injective] using
        card_le_cellularity_of_isCellularFamily hcell
    exact ((topologicalDensity_le_card_of_dense dense_univ).trans
      (by simp [Cardinal.mk_univ])).trans (hX_le.trans (Order.le_succ _))
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    let κ : Cardinal.{u} := cellularity X
    have hκ : Cardinal.aleph0 ≤ κ := aleph0_le_cellularity X
    let μ : Cardinal.{u} := Order.succ κ
    have hμ_inf : Cardinal.aleph0 ≤ μ := hκ.trans (Order.le_succ κ)
    classical
    let step : Set X → Set X := fun E ↦
      Set.range (fun C : ↥(Set.range (fun y : ↥(closure E)ᶜ ↦
          Set.ordConnectedComponent (closure E)ᶜ y.1)) ↦
        Classical.choose (show C.1.Nonempty from by
          rcases C.2 with ⟨y, hy⟩; exact hy ▸ ⟨y.1, Set.self_mem_ordConnectedComponent.mpr y.2⟩))
    have hstep_card : ∀ E : Set X, #(step E) ≤ κ := fun E ↦ by
      have h𝒞 : IsCellularFamily (Set.range (fun y : ↥(closure E)ᶜ ↦
          Set.ordConnectedComponent (closure E)ᶜ y.1)) :=
        isCellularFamily_iff.mpr ⟨by
          rintro _ ⟨y, rfl⟩
          exact ⟨isOpen_ordConnectedComponent_of_isOpen isClosed_closure.isOpen_compl y.1,
            y.1, Set.self_mem_ordConnectedComponent.mpr y.2⟩, by
          rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hne
          exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne <|
            (Set.ordConnectedComponent_eq hz₁).trans (Set.ordConnectedComponent_eq hz₂).symm⟩
      exact Cardinal.mk_range_le.trans (card_le_cellularity_of_isCellularFamily h𝒞)
    have hstep_hits : ∀ {E : Set X} {x : X}, x ∈ (closure E)ᶜ →
        ∃ d ∈ step E, d ∈ Set.ordConnectedComponent (closure E)ᶜ x := fun {E x} hx ↦
      let C : ↥(Set.range (fun y : ↥(closure E)ᶜ ↦ Set.ordConnectedComponent (closure E)ᶜ y.1)) :=
        ⟨Set.ordConnectedComponent (closure E)ᶜ x, ⟨⟨x, hx⟩, rfl⟩⟩
      ⟨_, Set.mem_range_self C, Classical.choose_spec
        (show C.1.Nonempty from ⟨x, Set.self_mem_ordConnectedComponent.mpr hx⟩)⟩
    let D : μ.ord.ToType → Set X :=
      WellFounded.fix (wellFounded_lt (α := μ.ord.ToType)) fun α rec ↦
        step (⋃ β : Set.Iio α, rec β.1 β.2)
    have hD_eq : ∀ α : μ.ord.ToType, D α = step (⋃ β : Set.Iio α, D β.1) :=
      WellFounded.fix_eq _ _
    let Dall : Set X := ⋃ α : μ.ord.ToType, D α
    have hDall_card : #Dall ≤ μ := by
      have h1 : #μ.ord.ToType * ⨆ α, #(D α) ≤ μ * κ := by
        rw [Cardinal.mk_ord_toType]
        exact mul_le_mul_right (ciSup_le' fun α ↦ hD_eq α ▸ hstep_card _) μ
      exact ((Cardinal.mk_iUnion_le D).trans
        (h1.trans (mul_le_mul_right (Order.le_succ κ) μ))).trans_eq (Cardinal.mul_eq_self hμ_inf)
    suffices hdense : Dense Dall from (topologicalDensity_le_card_of_dense hdense).trans hDall_card
    by_contra hnot_dense
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall] at hnot_dense; push Not at hnot_dense
    obtain ⟨x, hx⟩ := hnot_dense
    have hx_sub : ∀ α : μ.ord.ToType, x ∈ (closure (⋃ β : Set.Iio α, D β.1))ᶜ := fun α hxcl ↦
      hx (closure_mono (Set.iUnion_subset fun β : Set.Iio α ↦ Set.subset_iUnion D β.1) hxcl)
    choose d hdD hdC using fun α : μ.ord.ToType ↦ hstep_hits (hx_sub α)
    have hd_notMem : ∀ {α β : μ.ord.ToType}, α < β →
        d α ∉ Set.ordConnectedComponent (closure (⋃ γ : Set.Iio β, D γ.1))ᶜ x :=
      fun {α β} hαβ hdmem ↦ (Set.ordConnectedComponent_subset hdmem)
        (subset_closure (Set.mem_iUnion.mpr ⟨⟨α, hαβ⟩, (hD_eq α).symm ▸ hdD α⟩))
    have hd_ne : ∀ α : μ.ord.ToType, d α ≠ x := fun α heq ↦ by
      have hsucc : Order.succ α.toOrd.1 < μ.ord :=
        (Cardinal.isSuccLimit_ord hμ_inf).succ_lt α.toOrd.2
      have hαβ : α < ToType.mk ⟨Order.succ α.toOrd.1, hsucc⟩ := by
        simpa using ToType.mk.strictMono
          (show α.toOrd < ⟨Order.succ α.toOrd.1, hsucc⟩ from Order.lt_succ α.toOrd.1)
      exact hd_notMem hαβ (heq.symm ▸ Set.self_mem_ordConnectedComponent.mpr (hx_sub _))
    have hd_lt : ∀ {α β : μ.ord.ToType}, α < β → d α < x → d α < d β := fun {α β} hαβ hdx ↦
      by_contra fun hnot ↦ hd_notMem hαβ <|
        (inferInstance : (Set.ordConnectedComponent _ x).OrdConnected).out
          (hdC β) (Set.self_mem_ordConnectedComponent.mpr (hx_sub β)) ⟨le_of_not_gt hnot, hdx.le⟩
    have hd_gt : ∀ {α β : μ.ord.ToType}, α < β → x < d α → d β < d α := fun {α β} hαβ hxd ↦
      by_contra fun hnot ↦ hd_notMem hαβ <|
        (inferInstance : (Set.ordConnectedComponent _ x).OrdConnected).out
          (Set.self_mem_ordConnectedComponent.mpr (hx_sub β)) (hdC β) ⟨hxd.le, le_of_not_gt hnot⟩
    let A : Set μ.ord.ToType := {α | d α < x}; let B : Set μ.ord.ToType := {α | x < d α}
    have hsum : μ ≤ #↥A + #↥B := by
      have hAB : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun α ↦ lt_or_gt_of_ne (hd_ne α)
      simpa [hAB, Cardinal.mk_ord_toType] using Cardinal.mk_union_le A B
    have hor : #↥A = μ ∨ #↥B = μ := by
      by_contra hneither; push Not at hneither
      exact (Cardinal.add_lt_of_lt hμ_inf
        (lt_of_le_of_ne ((Cardinal.mk_set_le A).trans_eq (Cardinal.mk_ord_toType μ)) hneither.1)
        (lt_of_le_of_ne ((Cardinal.mk_set_le B).trans_eq (Cardinal.mk_ord_toType μ)) hneither.2)
        ).not_ge hsum
    exact (Order.lt_succ κ).not_ge <| hor.elim
      (fun hA ↦ let ⟨f⟩ := exists_orderIso_ord_of_card_eq hA
        ord_le_cellularity_of_strictMono hμ_inf (g := fun i ↦ d (f i).1)
          fun _ _ hij ↦ hd_lt (f.strictMono hij) (f _).2)
      (fun hB ↦ let ⟨f⟩ := exists_orderIso_ord_of_card_eq hB
        ord_le_cellularity_of_strictMono (X := Xᵒᵈ) hμ_inf (g := fun i ↦ toDual (d (f i).1))
          fun _ _ hij ↦ hd_gt (f.strictMono hij) (f _).2)

/-- Every linearly ordered topological space $X$ satisfying the Suslin property
($c(X) \le \aleph_0$) has topological density $d(X) \le \aleph_1$. -/
theorem topologicalDensity_le_aleph_one_of_hasSuslinProperty {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] (hS : HasSuslinProperty X) :
    topologicalDensity X ≤ Cardinal.aleph 1 :=
  (topologicalDensity_le_succ_cellularity X).trans <|
    (Order.succ_le_succ (TopologicalSpace.hasSuslinProperty_iff.mp hS)).trans_eq
      Cardinal.succ_aleph0

/-- Every densely ordered LOTS $X$ satisfies $w(X) \le \max(\aleph_0, d(X))$. -/
theorem topologicalWeight_le_max_aleph0_topologicalDensity (X : Type u) [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] :
    topologicalWeight X ≤ max Cardinal.aleph0 (topologicalDensity X) := by
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
  let ℬ₁ : Set (Set X) := Set.range fun p : ↥D × ↥D ↦ Set.Ioo p.1.1 p.2.1
  let ℬ₂ : Set (Set X) := Set.range fun a : ↥D ↦ Set.Ioi a.1
  let ℬ₃ : Set (Set X) := Set.range fun b : ↥D ↦ Set.Iio b.1
  let ℬ : Set (Set X) := ((ℬ₁ ∪ ℬ₂) ∪ ℬ₃) ∪ {Set.univ}
  have hℬ_basis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl)
      exacts [isOpen_Ioo, isOpen_Ioi, isOpen_Iio, isOpen_univ]
    · intro x U hxU hUo
      by_cases hl : ∃ l : X, l < x
      · by_cases hu : ∃ u : X, x < u
        · obtain ⟨l, u, ⟨hlx, hxu⟩, hsub⟩ :=
            (mem_nhds_iff_exists_Ioo_subset' hl hu).mp (hUo.mem_nhds hxU)
          obtain ⟨a, haI, haD⟩ :=
            hDdense.inter_open_nonempty (Set.Ioo l x) isOpen_Ioo (nonempty_Ioo.mpr hlx)
          obtain ⟨b, hbI, hbD⟩ :=
            hDdense.inter_open_nonempty (Set.Ioo x u) isOpen_Ioo (nonempty_Ioo.mpr hxu)
          exact ⟨Set.Ioo a b, Or.inl (Or.inl (Or.inl ⟨(⟨a, haD⟩, ⟨b, hbD⟩), rfl⟩)),
            ⟨haI.2, hbI.1⟩, (Set.Ioo_subset_Ioo haI.1.le hbI.2.le).trans hsub⟩
        · obtain ⟨l, hlx, hsub⟩ := (nhdsLE_basis_of_exists_lt hl).mem_iff.mp
            (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hxU))
          obtain ⟨a, haI, haD⟩ :=
            hDdense.inter_open_nonempty (Set.Ioo l x) isOpen_Ioo (nonempty_Ioo.mpr hlx)
          exact ⟨Set.Ioi a, Or.inl (Or.inl (Or.inr ⟨⟨a, haD⟩, rfl⟩)), haI.2, fun z hz ↦
            hsub ⟨haI.1.trans hz, le_of_not_gt fun hlt ↦ hu ⟨z, hlt⟩⟩⟩
      · by_cases hu : ∃ u : X, x < u
        · obtain ⟨u, hxu, hsub⟩ := (nhdsGE_basis_of_exists_gt hu).mem_iff.mp
            (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hxU))
          obtain ⟨b, hbI, hbD⟩ :=
            hDdense.inter_open_nonempty (Set.Ioo x u) isOpen_Ioo (nonempty_Ioo.mpr hxu)
          exact ⟨Set.Iio b, Or.inl (Or.inr ⟨⟨b, hbD⟩, rfl⟩), hbI.1, fun z hz ↦
            hsub ⟨le_of_not_gt fun hlt ↦ hl ⟨z, hlt⟩, hz.trans hbI.2⟩⟩
        · exact ⟨Set.univ, Or.inr rfl, Set.mem_univ x, fun z _ ↦
            (le_antisymm (le_of_not_gt fun h ↦ hu ⟨z, h⟩)
              (le_of_not_gt fun h ↦ hl ⟨z, h⟩)) ▸ hxU⟩
  let κ : Cardinal.{u} := max Cardinal.aleph0 #↥D
  have hκ : Cardinal.aleph0 ≤ κ := le_max_left _ _
  have hD_le : #↥D ≤ κ := le_max_right _ _
  have hunion : ∀ {S T : Set (Set X)}, #S ≤ κ → #T ≤ κ → #(S ∪ T : Set (Set X)) ≤ κ :=
    fun hS hT ↦ (Cardinal.mk_union_le _ _).trans <|
      (add_le_add hS hT).trans_eq (Cardinal.add_eq_self hκ)
  have h1 : #ℬ₁ ≤ κ := Cardinal.mk_range_le.trans <| by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hD_le hD_le).trans_eq (Cardinal.mul_eq_self hκ)
  have hℬ_card : #ℬ ≤ κ :=
    hunion (hunion (hunion h1 (Cardinal.mk_range_le.trans hD_le))
      (Cardinal.mk_range_le.trans hD_le))
      (by rw [Cardinal.mk_singleton]; exact one_le_aleph0.trans hκ)
  exact (topologicalWeight_le_card_of_isTopologicalBasis hℬ_basis).trans (hDcard ▸ hℬ_card)

/-- For every densely ordered linearly ordered topological space $X$ (empty, singleton, or
infinite), the topological weight equals the topological density: $w(X) = d(X)$. -/
theorem topologicalWeight_eq_topologicalDensity (X : Type u) [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [DenselyOrdered X] :
    topologicalWeight X = topologicalDensity X := by
  refine le_antisymm ?_
    ((topologicalDensity_le_piWeight X).trans (piWeight_le_topologicalWeight X))
  by_cases hsub : Subsingleton X
  · by_cases hemp : IsEmpty X
    · simp
    · have hℬ : IsTopologicalBasis ({Set.univ} : Set (Set X)) :=
        isTopologicalBasis_of_isOpen_of_nhds (by simp) fun x U hxU _ ↦
          ⟨Set.univ, rfl, Set.mem_univ x, fun y _ ↦ (Subsingleton.elim y x) ▸ hxU⟩
      exact ((topologicalWeight_le_card_of_isTopologicalBasis hℬ).trans_eq
        (Cardinal.mk_singleton _)).trans
        (Cardinal.one_le_iff_ne_zero.mpr (mt (topologicalDensity_eq_zero_iff X).mp hemp))
  · have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    have : Infinite X := infinite_of_denselyOrdered_nontrivial
    exact (topologicalWeight_le_max_aleph0_topologicalDensity X).trans_eq
      (max_eq_right aleph0_le_topologicalDensity)

/-- Every densely ordered LOTS $X$ satisfying the Suslin property ($c(X) \le \aleph_0$) has
topological weight $w(X) \le \aleph_1$. -/
theorem topologicalWeight_le_aleph_one_of_hasSuslinProperty {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] (hS : HasSuslinProperty X) :
    topologicalWeight X ≤ Cardinal.aleph 1 := by
  rw [topologicalWeight_eq_topologicalDensity X]
  exact topologicalDensity_le_aleph_one_of_hasSuslinProperty hS

end CardinalInequalities

/-! ### Countable open-interval decomposition of open order-connected sets -/

section OpenOrdConnectedDecomposition

universe u
variable {X : Type u} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

/-- In a densely ordered, endpoint-free LOTS $X$ satisfying the Suslin property
($c(X) \le \aleph_0$), every nonempty open order-connected subset $U \subseteq X$ is a countable
union $U = \bigcup_{n \in \mathbb{N}} (a_n, b_n)$ with $a_n, b_n \in U$ and $a_n < b_n$. -/
theorem exists_iUnion_Ioo_eq_of_isOpen_ordConnected [DenselyOrdered X] [NoMinOrder X] [NoMaxOrder X]
    (hS : HasSuslinProperty X) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hUord : U.OrdConnected) :
    ∃ a b : ℕ → X, (∀ n, a n ∈ U ∧ b n ∈ U ∧ a n < b n) ∧ U = ⋃ n, Set.Ioo (a n) (b n) := by
  open scoped DedekindCutTopology in
  have : FirstCountableTopology (DedekindCut X) :=
    firstCountableTopology_dedekindCut_of_hasSuslinProperty hS
  let e : X → DedekindCut X := DedekindCut.principal
  let p : DedekindCut X := sInf (e '' U); let q : DedekindCut X := sSup (e '' U)
  obtain ⟨x₀, hx₀U⟩ := hUne
  have hp_lt : ∀ u ∈ U, p < e u := fun u huU ↦
    lt_of_le_of_ne (sInf_le (mem_image_of_mem e huU)) fun heq ↦ by
      obtain ⟨l, hlu, hIoc⟩ := (nhdsLE_basis_of_exists_lt (exists_lt u)).mem_iff.mp
        (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds huU))
      obtain ⟨z, hlz, hzu⟩ := exists_between hlu
      have hle : e u ≤ e z := heq ▸ sInf_le (mem_image_of_mem e (hIoc ⟨hlz, hzu.le⟩))
      exact (DedekindCut.principal_le_principal.mp hle).not_gt hzu
  have hlt_q : ∀ u ∈ U, e u < q := fun u huU ↦
    lt_of_le_of_ne (le_sSup (mem_image_of_mem e huU)) fun heq ↦ by
      obtain ⟨r, hur, hIco⟩ := (nhdsGE_basis_of_exists_gt (exists_gt u)).mem_iff.mp
        (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds huU))
      obtain ⟨z, huz, hzr⟩ := exists_between hur
      have hle : e z ≤ e u := heq ▸ le_sSup (mem_image_of_mem e (hIco ⟨huz.le, hzr⟩))
      exact (DedekindCut.principal_le_principal.mp hle).not_gt huz
  have hp_cl : p ∈ closure (e '' U) :=
    (isGLB_sInf (e '' U)).mem_closure ⟨e x₀, mem_image_of_mem e hx₀U⟩
  have hq_cl : q ∈ closure (e '' U) :=
    (isLUB_sSup (e '' U)).mem_closure ⟨e x₀, mem_image_of_mem e hx₀U⟩
  obtain ⟨Bp, hBp⟩ := (𝓝 p).exists_antitone_basis
  obtain ⟨Bq, hBq⟩ := (𝓝 q).exists_antitone_basis
  classical
  choose a haU hax₀ haBp using fun n : ℕ ↦ show ∃ a ∈ U, a < x₀ ∧ e a ∈ Bp n from by
    obtain ⟨_, ⟨haBp, hax₀⟩, a, haU, rfl⟩ := mem_closure_iff_nhds.mp hp_cl _
      (Filter.inter_mem (hBp.mem n) (isOpen_Iio.mem_nhds (hp_lt x₀ hx₀U)))
    exact ⟨a, haU, DedekindCut.principal_lt_principal.mp hax₀, haBp⟩
  choose b hbU hx₀b hbBq using fun n : ℕ ↦ show ∃ b ∈ U, x₀ < b ∧ e b ∈ Bq n from by
    obtain ⟨_, ⟨hbBq, hx₀b⟩, b, hbU, rfl⟩ := mem_closure_iff_nhds.mp hq_cl _
      (Filter.inter_mem (hBq.mem n) (isOpen_Ioi.mem_nhds (hlt_q x₀ hx₀U)))
    exact ⟨b, hbU, DedekindCut.principal_lt_principal.mp hx₀b, hbBq⟩
  refine ⟨a, b, fun n ↦ ⟨haU n, hbU n, (hax₀ n).trans (hx₀b n)⟩,
    Set.Subset.antisymm (fun u huU ↦ ?_) (Set.iUnion_subset fun n z hz ↦
      hUord.out (haU n) (hbU n) ⟨hz.1.le, hz.2.le⟩)⟩
  obtain ⟨mL, -, hmL⟩ := hBp.toHasBasis.mem_iff.mp (isOpen_Iio.mem_nhds (hp_lt u huU))
  obtain ⟨mR, -, hmR⟩ := hBq.toHasBasis.mem_iff.mp (isOpen_Ioi.mem_nhds (hlt_q u huU))
  let m := max mL mR
  exact Set.mem_iUnion.mpr ⟨m,
    DedekindCut.principal_lt_principal.mp (hmL (hBp.antitone (le_max_left mL mR) (haBp m))),
    DedekindCut.principal_lt_principal.mp (hmR (hBq.antitone (le_max_right mL mR) (hbBq m)))⟩

end OpenOrdConnectedDecomposition

end OrderTopology

/-! ### Suslin-line cardinal equalities and Kunen reductions -/

namespace TopologicalSpace

section SuslinLineCardinals

universe u
variable {X : Type u} [LinearOrder X] [TopologicalSpace X]

/-- Every Suslin line $X$ has topological density $d(X) = \aleph_1$. -/
theorem IsSuslinLine.topologicalDensity_eq_aleph_one (hX : IsSuslinLine X) :
    topologicalDensity X = Cardinal.aleph 1 := by
  have : OrderTopology X := hX.orderTopology
  refine le_antisymm
    (OrderTopology.topologicalDensity_le_aleph_one_of_hasSuslinProperty hX.hasSuslinProperty) ?_
  rw [← Cardinal.succ_aleph0]
  refine Order.succ_le_of_lt (lt_of_not_ge fun hle ↦ hX.not_separableSpace ?_)
  obtain ⟨D, hDd, hDc⟩ := exists_dense_card_eq_topologicalDensity X
  exact ⟨⟨D, Cardinal.le_aleph0_iff_set_countable.mp (hDc.trans_le hle), hDd⟩⟩

/-- Every densely ordered Suslin line $X$ has topological weight $w(X) = \aleph_1$. -/
theorem IsSuslinLine.topologicalWeight_eq_aleph_one [DenselyOrdered X] (hX : IsSuslinLine X) :
    topologicalWeight X = Cardinal.aleph 1 := by
  have : OrderTopology X := hX.orderTopology
  rw [OrderTopology.topologicalWeight_eq_topologicalDensity X]
  exact hX.topologicalDensity_eq_aleph_one

/-- Every densely ordered Suslin line $X$ in universe `u` admits an injective
$\omega_1$-indexed topological basis consisting of nonempty open sets. -/
theorem IsSuslinLine.exists_isTopologicalBasis_aleph_one [DenselyOrdered X] (hX : IsSuslinLine X) :
    ∃ B : (Cardinal.aleph.{u} 1).ord.ToType → Set X,
      IsTopologicalBasis (Set.range B) ∧ Function.Injective B ∧ ∀ α, (B α).Nonempty := by
  obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  let ℬ' : Set (Set X) := ℬ \ {∅}
  have hℬ'_basis : IsTopologicalBasis ℬ' :=
    isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hℬ.isOpen hU.1) fun x U hxU hUo ↦ by
      obtain ⟨V, hVℬ, hxV, hVU⟩ := hℬ.exists_subset_of_mem_open hxU hUo
      exact ⟨V, ⟨hVℬ, Set.nonempty_iff_ne_empty.mp ⟨x, hxV⟩⟩, hxV, hVU⟩
  have hℬ'_card : #↥ℬ' = Cardinal.aleph.{u} 1 := le_antisymm
    ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq
      (hℬcard.trans hX.topologicalWeight_eq_aleph_one))
    (hX.topologicalWeight_eq_aleph_one ▸ topologicalWeight_le_card_of_isTopologicalBasis hℬ'_basis)
  obtain ⟨e⟩ := Cardinal.eq.mp
    (show #(Cardinal.aleph.{u} 1).ord.ToType = #↥ℬ' by rw [Cardinal.mk_ord_toType, hℬ'_card])
  refine ⟨fun α ↦ (e α).1, ?_, fun _ _ h ↦ e.injective (Subtype.ext h),
    fun α ↦ Set.nonempty_iff_ne_empty.mpr (e α).2.2⟩
  convert hℬ'_basis; ext U
  exact ⟨fun ⟨α, hα⟩ ↦ hα ▸ (e α).2,
    fun hU ↦ ⟨e.symm ⟨U, hU⟩, congr_arg Subtype.val (e.apply_symm_apply _)⟩⟩

end SuslinLineCardinals

section KunenReductions

universe u

private lemma isSeparable_iff_separableSpace_of_isOpen {X : Type*} [TopologicalSpace X]
    {U : Set X} (hUo : IsOpen U) : IsSeparable U ↔ SeparableSpace ↥U := by
  refine ⟨fun ⟨D, hDcnt, hDsub⟩ ↦ ⟨⟨Subtype.val ⁻¹' D, hDcnt.preimage Subtype.val_injective, ?_⟩⟩,
    fun _ ↦ IsSeparable.of_subtype U⟩
  rw [dense_iff_inter_open]; rintro W hWo ⟨z, hzW⟩
  obtain ⟨_, ⟨w, hwW, rfl⟩, hdD⟩ :=
    mem_closure_iff.mp (hDsub z.2) (Subtype.val '' W) (hUo.isOpenMap_subtype_val W hWo)
      ⟨z, hzW, rfl⟩
  exact ⟨w, hwW, hdD⟩

private lemma uIcc_subset_union {X : Type*} [LinearOrder X] (x y z : X) :
    Set.uIcc x z ⊆ Set.uIcc x y ∪ Set.uIcc y z := fun w hw ↦
  (le_total w y).elim
    (fun hwy ↦ (le_total x z).elim
      (fun hxz ↦ Or.inl (Set.Icc_subset_uIcc ⟨(Set.uIcc_of_le hxz ▸ hw).1, hwy⟩))
      (fun hzx ↦ Or.inr (Set.Icc_subset_uIcc' ⟨(Set.uIcc_of_ge hzx ▸ hw).1, hwy⟩)))
    (fun hyw ↦ (le_total x z).elim
      (fun hxz ↦ Or.inr (Set.Icc_subset_uIcc ⟨hyw, (Set.uIcc_of_le hxz ▸ hw).2⟩))
      (fun hzx ↦ Or.inl (Set.Icc_subset_uIcc' ⟨hyw, (Set.uIcc_of_ge hzx ▸ hw).2⟩)))

private lemma exists_countable_cofinal_of_hasSuslin {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] (hS : HasSuslinProperty X) {C : Set X}
    (hC : C.Nonempty) : ∃ B : Set X, B.Countable ∧ B ⊆ C ∧ ∀ y ∈ C, ∃ b ∈ B, y ≤ b := by
  open scoped DedekindCutTopology in
  have : FirstCountableTopology (DedekindCut X) :=
    OrderTopology.firstCountableTopology_dedekindCut_of_hasSuslinProperty hS
  let s : DedekindCut X := sSup (DedekindCut.principal '' C)
  by_cases hmax : ∃ m ∈ C, DedekindCut.principal m = s
  · obtain ⟨m, hmC, hms⟩ := hmax
    exact ⟨{m}, Set.countable_singleton m, Set.singleton_subset_iff.mpr hmC, fun y hyC ↦
      ⟨m, Set.mem_singleton m, DedekindCut.principal_le_principal.mp
        (hms.symm ▸ le_sSup (Set.mem_image_of_mem _ hyC))⟩⟩
  · have hlt : ∀ y ∈ C, DedekindCut.principal y < s := fun y hyC ↦
      lt_of_le_of_ne (le_sSup (Set.mem_image_of_mem _ hyC)) fun heq ↦ hmax ⟨y, hyC, heq⟩
    obtain ⟨x₀, hx₀C⟩ := hC; obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 s); classical
    have hs_cl : s ∈ closure (DedekindCut.principal '' C) :=
      (isLUB_sSup _).mem_closure ⟨_, Set.mem_image_of_mem _ hx₀C⟩
    choose b hbC hbU using fun n : ℕ ↦ show ∃ b ∈ C, DedekindCut.principal b ∈ U n from by
      obtain ⟨_, hbU, b, hbC, rfl⟩ := mem_closure_iff_nhds.mp hs_cl _ (hU.mem n)
      exact ⟨b, hbC, hbU⟩
    refine ⟨Set.range b, Set.countable_range b, Set.range_subset_iff.mpr hbC, fun y hyC ↦ ?_⟩
    obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.mp (isOpen_Ioi.mem_nhds (hlt y hyC))
    exact ⟨b n, Set.mem_range_self n, (DedekindCut.principal_lt_principal.mp (hn (hbU n))).le⟩

private def sepSetoid (Y : Type u) [LinearOrder Y] [TopologicalSpace Y] : Setoid Y where
  r x y := IsSeparable (Set.uIcc x y)
  iseqv :=
    { refl := fun x ↦ by simpa [Set.uIcc_self] using (Set.countable_singleton x).isSeparable
      symm := fun h ↦ by rwa [Set.uIcc_comm]
      trans := fun {x y z} hxy hyz ↦ (hxy.union hyz).mono (uIcc_subset_union x y z) }

private lemma sepClass_ordConnected {Y : Type u} [LinearOrder Y] [TopologicalSpace Y] (x : Y) :
    {y : Y | (sepSetoid Y).r x y}.OrdConnected := ⟨fun a ha b hb z hz ↦
  (sepSetoid Y).trans ha (((sepSetoid Y).trans ((sepSetoid Y).symm ha) hb).mono fun w hw ↦ by
    rw [Set.uIcc_of_le hz.1] at hw; exact Set.Icc_subset_uIcc ⟨hw.1, hw.2.trans hz.2⟩)⟩

private lemma sepClass_isSeparable {Y : Type u} [LinearOrder Y] [TopologicalSpace Y]
    [OrderTopology Y] (hS : HasSuslinProperty Y) (x : Y) :
    IsSeparable {y : Y | (sepSetoid Y).r x y} := by
  let E : Set Y := {y : Y | (sepSetoid Y).r x y}
  obtain ⟨B, hBcnt, hBsub, hBcof⟩ :=
    exists_countable_cofinal_of_hasSuslin hS (C := E) ⟨x, (sepSetoid Y).refl x⟩
  obtain ⟨A', hA'cnt, hA'sub, hA'cof⟩ := exists_countable_cofinal_of_hasSuslin (X := Yᵒᵈ) hS
    (C := ofDual ⁻¹' E) ⟨toDual x, (sepSetoid Y).refl x⟩
  have : Countable ↥(ofDual '' A') := (hA'cnt.image _).to_subtype
  have : Countable ↥B := hBcnt.to_subtype
  have hAsub : ofDual '' A' ⊆ E := by rintro _ ⟨a, ha, rfl⟩; exact hA'sub ha
  refine (IsSeparable.iUnion fun p : ↥(ofDual '' A') × ↥B ↦
    (sepSetoid Y).trans ((sepSetoid Y).symm (hAsub p.1.2)) (hBsub p.2.2)).mono fun y hy ↦ ?_
  obtain ⟨a, haA', hya⟩ := hA'cof (toDual y) hy; obtain ⟨b, hbB, hyb⟩ := hBcof y hy
  exact Set.mem_iUnion.mpr
    ⟨(⟨ofDual a, Set.mem_image_of_mem _ haA'⟩, ⟨b, hbB⟩), Set.Icc_subset_uIcc ⟨hya, hyb⟩⟩

private lemma sepClass_isClosed {Y : Type u} [LinearOrder Y] [TopologicalSpace Y]
    [OrderTopology Y] (hS : HasSuslinProperty Y) (x : Y) :
    IsClosed {y : Y | (sepSetoid Y).r x y} := by
  have hEord := sepClass_ordConnected x; have hEsep := sepClass_isSeparable hS x
  rw [← closure_subset_iff_isClosed]; intro z hzcl
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · refine (hEsep.union (Set.countable_singleton z).isSeparable).mono fun w hw ↦ ?_
    rw [Set.uIcc_of_le hxz.le] at hw
    exact hw.2.eq_or_lt.elim Or.inr fun hwz ↦
      let ⟨_, hygt, hyE⟩ := mem_closure_iff.mp hzcl (Set.Ioi w) isOpen_Ioi hwz
      Or.inl (hEord.out ((sepSetoid Y).refl x) hyE ⟨hw.1, hygt.le⟩)
  · exact (sepSetoid Y).refl x
  · refine (hEsep.union (Set.countable_singleton z).isSeparable).mono fun w hw ↦ ?_
    rw [Set.uIcc_of_ge hzx.le] at hw
    exact hw.1.eq_or_lt.elim (fun h ↦ Or.inr h.symm) fun hzw ↦
      let ⟨_, hylt, hyE⟩ := mem_closure_iff.mp hzcl (Set.Iio w) isOpen_Iio hzw
      Or.inl (hEord.out hyE ((sepSetoid Y).refl x) ⟨hylt.le, hw.2⟩)

private lemma sepRel_le_iff_of_not_rel {Y : Type u} [LinearOrder Y] [TopologicalSpace Y]
    {x x' y y' : Y} (hx : (sepSetoid Y).r x x') (hy : (sepSetoid Y).r y y')
    (hxy : ¬ (sepSetoid Y).r x y) : x ≤ y ↔ x' ≤ y' := by
  have hdisj : Disjoint {z : Y | (sepSetoid Y).r x z} {z : Y | (sepSetoid Y).r y z} :=
    Set.disjoint_left.mpr fun z hxz hyz ↦ hxy ((sepSetoid Y).trans hxz ((sepSetoid Y).symm hyz))
  rcases Set.OrdConnected.ltSet_or_ltSet_of_disjoint
      (sepClass_ordConnected x) (sepClass_ordConnected y) hdisj with hlt | hgt
  · exact ⟨fun _ ↦ (hlt hx hy).le, fun _ ↦ (hlt ((sepSetoid Y).refl x) ((sepSetoid Y).refl y)).le⟩
  · exact ⟨fun h ↦ False.elim (h.not_gt (hgt ((sepSetoid Y).refl y) ((sepSetoid Y).refl x))),
      fun h ↦ False.elim (h.not_gt (hgt hy hx))⟩

@[instance_reducible]
private noncomputable def sepQuotLinearOrder (Y : Type u) [LinearOrder Y] [TopologicalSpace Y] :
    LinearOrder (Quotient (sepSetoid Y)) := by
  classical
  let leQ : Quotient (sepSetoid Y) → Quotient (sepSetoid Y) → Prop :=
    Quotient.lift₂ (fun x y ↦ (sepSetoid Y).r x y ∨ x ≤ y) fun x₁ y₁ x₂ y₂ hx hy ↦ propext <| by
      by_cases h1 : (sepSetoid Y).r x₁ y₁
      · simp [h1, (sepSetoid Y).trans ((sepSetoid Y).symm hx) ((sepSetoid Y).trans h1 hy)]
      · have h2 : ¬ (sepSetoid Y).r x₂ y₂ := fun h2 ↦
          h1 ((sepSetoid Y).trans hx ((sepSetoid Y).trans h2 ((sepSetoid Y).symm hy)))
        simp only [h1, h2, false_or]; exact sepRel_le_iff_of_not_rel hx hy h1
  exact
    { le := leQ
      le_refl := Quotient.ind fun x ↦ Or.inl ((sepSetoid Y).refl x)
      le_trans := Quotient.ind fun x ↦ Quotient.ind fun y ↦ Quotient.ind fun z h12 h23 ↦ by
        by_cases hxy : (sepSetoid Y).r x y
        · exact h23.elim (fun hyz ↦ Or.inl ((sepSetoid Y).trans hxy hyz)) fun hyz ↦
            if hxz : (sepSetoid Y).r x z then Or.inl hxz
            else Or.inr ((sepRel_le_iff_of_not_rel hxy ((sepSetoid Y).refl z) hxz).mpr hyz)
        · exact if hyz : (sepSetoid Y).r y z then
            Or.inr ((sepRel_le_iff_of_not_rel ((sepSetoid Y).refl x) hyz hxy).mp
              (h12.resolve_left hxy))
            else Or.inr ((h12.resolve_left hxy).trans (h23.resolve_left hyz))
      le_antisymm := Quotient.ind fun x ↦ Quotient.ind fun y h12 h21 ↦
        if hxy : (sepSetoid Y).r x y then Quotient.sound hxy
        else congr_arg (Quotient.mk (sepSetoid Y)) (le_antisymm (h12.resolve_left hxy)
          (h21.resolve_left fun h ↦ hxy ((sepSetoid Y).symm h)))
      le_total := Quotient.ind fun x ↦ Quotient.ind fun y ↦ (le_total x y).imp Or.inr Or.inr
      toDecidableLE := Classical.decRel _, toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }

private lemma sepQuot_mk_lt_iff {Y : Type u} [LinearOrder Y] [TopologicalSpace Y] {x y : Y} :
    @LT.lt (Quotient (sepSetoid Y)) (sepQuotLinearOrder Y).toLT
      (Quotient.mk (sepSetoid Y) x) (Quotient.mk (sepSetoid Y) y) ↔
      ¬ (sepSetoid Y).r x y ∧ x < y := by
  let : LinearOrder (Quotient (sepSetoid Y)) := sepQuotLinearOrder Y
  rw [lt_iff_le_not_ge]
  change ((sepSetoid Y).r x y ∨ x ≤ y) ∧ ¬ ((sepSetoid Y).r y x ∨ y ≤ x) ↔ _
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hr ↦ h2 (Or.inl ((sepSetoid Y).symm hr)),
      lt_of_le_of_ne (h1.resolve_left fun hr ↦ h2 (Or.inl ((sepSetoid Y).symm hr)))
        fun heq ↦ h2 (Or.inr heq.ge)⟩,
    fun ⟨hnr, hlt⟩ ↦ ⟨Or.inr hlt.le, fun h ↦ h.elim (fun hr ↦ hnr ((sepSetoid Y).symm hr))
      hlt.not_ge⟩⟩

private lemma sepQuot_noSeparableIoo {Y : Type u} [LinearOrder Y] [TopologicalSpace Y]
    [OrderTopology Y] (hS : HasSuslinProperty Y) :
    let : LinearOrder (Quotient (sepSetoid Y)) := sepQuotLinearOrder Y
    let : TopologicalSpace (Quotient (sepSetoid Y)) := Preorder.topology _
    DenselyOrdered (Quotient (sepSetoid Y)) →
      ∀ q₁ q₂ : Quotient (sepSetoid Y), q₁ < q₂ → ¬ IsSeparable (Set.Ioo q₁ q₂) := by
  intro _ _ hQ_dense q₁ q₂
  have : OrderTopology (Quotient (sepSetoid Y)) := ⟨rfl⟩
  let π : Y → Quotient (sepSetoid Y) := Quotient.mk (sepSetoid Y)
  have hπ_lt : ∀ {x y : Y}, π x < π y ↔ ¬ (sepSetoid Y).r x y ∧ x < y := fun {_ _} ↦
    sepQuot_mk_lt_iff
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ h12 ⟨DQ, hDQcnt, hDQsub⟩ ↦ ?_
  classical
  obtain ⟨hnr, hx12⟩ := hπ_lt.mp h12
  let ℐ : Set (Set Y) :=
    {W : Set Y | ∃ y : Y, W = interior {z : Y | (sepSetoid Y).r y z} ∧ W.Nonempty}
  have hℐ_cell : IsCellularFamily ℐ := isCellularFamily_iff.mpr ⟨by
    rintro _ ⟨y, rfl, hne⟩; exact ⟨isOpen_interior, hne⟩, by
    rintro _ ⟨y₁, rfl, _⟩ _ ⟨y₂, rfl, _⟩ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    have hrel : (sepSetoid Y).r y₁ y₂ :=
      (sepSetoid Y).trans (interior_subset hz₁) ((sepSetoid Y).symm (interior_subset hz₂))
    congr 1; ext w
    exact ⟨fun h ↦ (sepSetoid Y).trans ((sepSetoid Y).symm hrel) h,
      fun h ↦ (sepSetoid Y).trans hrel h⟩⟩
  have hℐ_cnt : ℐ.Countable := Cardinal.le_aleph0_iff_set_countable.mp <|
    (card_le_cellularity_of_isCellularFamily hℐ_cell).trans
      (TopologicalSpace.hasSuslinProperty_iff.mp hS)
  choose repI hrepI_eq _ using fun W : ↥ℐ ↦ W.2
  choose repD hrepD using fun q : ↥DQ ↦ Quotient.mk_surjective q.1
  have : Countable ↥ℐ := hℐ_cnt.to_subtype; have : Countable ↥DQ := hDQcnt.to_subtype
  let S : Set Y := {z | (sepSetoid Y).r x₁ z} ∪ {z | (sepSetoid Y).r x₂ z} ∪
    (⋃ W : ↥ℐ, {z | (sepSetoid Y).r (repI W) z}) ∪ (⋃ q : ↥DQ, {z | (sepSetoid Y).r (repD q) z})
  have hS_sep : IsSeparable S :=
    (((sepClass_isSeparable hS x₁).union (sepClass_isSeparable hS x₂)).union
      (IsSeparable.iUnion fun W ↦ sepClass_isSeparable hS (repI W))).union
      (IsSeparable.iUnion fun q ↦ sepClass_isSeparable hS (repD q))
  have hhit : ∀ {a b : Y}, π a < π b → π x₁ ≤ π a → π b ≤ π x₂ →
      ∃ y ∈ S, a < y ∧ y < b := fun {a b} hab ha hb ↦ by
    obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := exists_between hab
    obtain ⟨d, ⟨hd_gt, hd_lt⟩, hdDQ⟩ := mem_closure_iff.mp
      (hDQsub ⟨ha.trans_lt hq₀_gt, hq₀_lt.trans_le hb⟩) (Set.Ioo (π a) (π b)) isOpen_Ioo
      ⟨hq₀_gt, hq₀_lt⟩
    let y := repD ⟨d, hdDQ⟩; have hπy : π y = d := hrepD ⟨d, hdDQ⟩
    exact ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨⟨d, hdDQ⟩, (sepSetoid Y).refl y⟩),
      (hπ_lt.mp (hπy.symm ▸ hd_gt)).2, (hπ_lt.mp (hπy.symm ▸ hd_lt)).2⟩
  have hcov : Set.uIcc x₁ x₂ ⊆ closure S := fun z hz ↦ by
    rw [Set.uIcc_of_le hx12.le] at hz
    by_cases h1 : (sepSetoid Y).r x₁ z
    · exact subset_closure (Or.inl (Or.inl (Or.inl h1)))
    · by_cases h2 : (sepSetoid Y).r x₂ z
      · exact subset_closure (Or.inl (Or.inl (Or.inr h2)))
      · have hlt1 : π x₁ < π z := hπ_lt.mpr
          ⟨h1, lt_of_le_of_ne hz.1 fun heq ↦ h1 (heq ▸ (sepSetoid Y).refl x₁)⟩
        have hlt2 : π z < π x₂ := hπ_lt.mpr ⟨fun h ↦ h2 ((sepSetoid Y).symm h),
          lt_of_le_of_ne hz.2 fun heq ↦ h2 (heq.symm ▸ (sepSetoid Y).refl x₂)⟩
        by_cases hint : (interior {w : Y | (sepSetoid Y).r z w}).Nonempty
        · let W : ↥ℐ := ⟨interior {w : Y | (sepSetoid Y).r z w}, ⟨z, rfl, hint⟩⟩
          obtain ⟨y₀, hy₀⟩ := hint
          have hy₀' : y₀ ∈ interior {w : Y | (sepSetoid Y).r (repI W) w} := by
            rw [← hrepI_eq W]; exact hy₀
          exact subset_closure (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨W, (sepSetoid Y).trans
            (interior_subset hy₀') ((sepSetoid Y).symm (interior_subset hy₀))⟩)))
        · rw [mem_closure_iff]; intro U hUo hzU
          obtain ⟨W, hWo, hWconv, hzW, hWU⟩ := exists_isOpen_ordConnected_mem_subset hUo hzU
          have hnot_sub : ¬ W ⊆ {w : Y | (sepSetoid Y).r z w} := fun hsub ↦
            hint ⟨z, mem_interior.mpr ⟨W, hsub, hWo, hzW⟩⟩
          obtain ⟨w, hwW, hwnr⟩ := Set.not_subset.mp hnot_sub
          have hzw_ne : z ≠ w := fun heq ↦ hwnr (show (sepSetoid Y).r z w from
            heq ▸ (sepSetoid Y).refl z)
          have hπ_mono : Monotone π := fun _ _ h ↦ Or.inr h
          rcases lt_or_gt_of_ne hzw_ne with hzw | hwz
          · have hπw' : π (min w x₂) = min (π w) (π x₂) := hπ_mono.map_min
            obtain ⟨y, hyS, hzy, hyw'⟩ := hhit (hπw' ▸ lt_min (hπ_lt.mpr ⟨hwnr, hzw⟩) hlt2)
              hlt1.le (hπw' ▸ min_le_right _ _)
            exact ⟨y, hWU (hWconv.out hzW hwW ⟨hzy.le, hyw'.le.trans (min_le_left w x₂)⟩), hyS⟩
          · have hπw' : π (max w x₁) = max (π w) (π x₁) := hπ_mono.map_max
            obtain ⟨y, hyS, hw'y, hyz⟩ := hhit
              (hπw' ▸ max_lt (hπ_lt.mpr ⟨fun h ↦ hwnr ((sepSetoid Y).symm h), hwz⟩) hlt1)
              (hπw' ▸ le_max_right _ _) hlt2.le
            exact ⟨y, hWU (hWconv.out hwW hzW ⟨(le_max_left w x₁).trans hw'y.le, hyz.le⟩), hyS⟩
  exact hnr (hS_sep.closure.mono hcov)

private lemma dense_not_isMin_not_isMax {Q : Type*} [LinearOrder Q] [TopologicalSpace Q]
    [OrderTopology Q] [DenselyOrdered Q] [Nontrivial Q] :
    Dense {q : Q | ¬ IsMin q ∧ ¬ IsMax q} := by
  rw [dense_iff_inter_open]; intro U hUo ⟨q, hqU⟩
  by_cases hmin : IsMin q
  · obtain ⟨r, hne⟩ := exists_ne q
    have hqr : q < r := lt_of_le_of_ne (le_of_not_gt fun h ↦ h.not_ge (hmin h.le)) hne.symm
    obtain ⟨u, hqu, hIco⟩ := (nhdsGE_basis_of_exists_gt ⟨r, hqr⟩).mem_iff.mp
      (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hqU))
    obtain ⟨z, hqz, hzu⟩ := exists_between hqu
    exact ⟨z, hIco ⟨hqz.le, hzu⟩, not_isMin_iff.mpr ⟨q, hqz⟩, not_isMax_iff.mpr ⟨u, hzu⟩⟩
  · by_cases hmax : IsMax q
    · obtain ⟨l, hlq⟩ := not_isMin_iff.mp hmin
      obtain ⟨l', hl'q, hIoc⟩ := (nhdsLE_basis_of_exists_lt ⟨l, hlq⟩).mem_iff.mp
        (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hqU))
      obtain ⟨z, hl'z, hzq⟩ := exists_between hl'q
      exact ⟨z, hIoc ⟨hl'z, hzq.le⟩, not_isMin_iff.mpr ⟨l', hl'z⟩, not_isMax_iff.mpr ⟨q, hzq⟩⟩
    · exact ⟨q, hqU, hmin, hmax⟩

/-- **Kunen's Suslin-line reduction**: from any Suslin line $Y$ in universe `u`, there exists a
nontrivial, densely ordered, endpoint-free Suslin line $X$ in universe `u` with no separable
nonempty open intervals $(a, b)$. -/
theorem IsSuslinLine.exists_denselyOrdered_noEndpoints_noSeparableIoo {Y : Type u} [LinearOrder Y]
    [TopologicalSpace Y] (hY : IsSuslinLine Y) :
    ∃ (X : Type u) (_ : LinearOrder X) (_ : TopologicalSpace X),
      IsSuslinLine X ∧ DenselyOrdered X ∧ NoMinOrder X ∧ NoMaxOrder X ∧ Nontrivial X ∧
      (∀ a b : X, a < b → ¬ IsSeparable (Set.Ioo a b)) ∧
      (∀ a b : X, a < b → ¬ SeparableSpace ↥(Set.Ioo a b)) := by
  have : OrderTopology Y := hY.orderTopology; have : Uncountable Y := hY.uncountable
  let Q := Quotient (sepSetoid Y); let : LinearOrder Q := sepQuotLinearOrder Y
  let : TopologicalSpace Q := Preorder.topology Q; have : OrderTopology Q := ⟨rfl⟩
  let π : Y → Q := Quotient.mk (sepSetoid Y)
  have hπ_lt : ∀ {x y : Y}, π x < π y ↔ ¬ (sepSetoid Y).r x y ∧ x < y :=
    fun {_ _} ↦ sepQuot_mk_lt_iff
  have hπ_cont : Continuous π := OrderTopology.continuous_iff.mpr <| Quotient.ind fun x ↦
    ⟨(show π ⁻¹' Set.Ioi (π x) = {y : Y | (sepSetoid Y).r x y}ᶜ ∩ Set.Ioi x by
        ext y; simp [hπ_lt]) ▸
        (sepClass_isClosed hY.hasSuslinProperty x).isOpen_compl.inter isOpen_Ioi,
     (show π ⁻¹' Set.Iio (π x) = {y : Y | (sepSetoid Y).r x y}ᶜ ∩ Set.Iio x by
        ext y; simp only [Set.mem_preimage, Set.mem_Iio, hπ_lt, Set.mem_inter_iff,
          Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact and_congr_left' ⟨fun h hr ↦ h ((sepSetoid Y).symm hr),
          fun h hr ↦ h ((sepSetoid Y).symm hr)⟩) ▸
        (sepClass_isClosed hY.hasSuslinProperty x).isOpen_compl.inter isOpen_Iio⟩
  have hQ_sus : HasSuslinProperty Q :=
    hY.hasSuslinProperty.of_continuous_surjective hπ_cont Quotient.mk_surjective
  have hQ_dense : DenselyOrdered Q := ⟨Quotient.ind fun x₁ ↦ Quotient.ind fun x₂ hlt ↦ by
    obtain ⟨hnr, h12⟩ := hπ_lt.mp hlt; by_contra hno; push Not at hno
    refine hnr (((sepClass_isSeparable hY.hasSuslinProperty x₁).union
      (sepClass_isSeparable hY.hasSuslinProperty x₂)).mono fun z hz ↦ ?_)
    rw [Set.uIcc_of_le h12.le] at hz
    by_cases h1 : (sepSetoid Y).r x₁ z; · exact Or.inl h1
    by_cases h2 : (sepSetoid Y).r x₂ z; · exact Or.inr h2
    exact False.elim <| (hno (π z) (hπ_lt.mpr
      ⟨h1, lt_of_le_of_ne hz.1 fun heq ↦ h1 (heq ▸ (sepSetoid Y).refl x₁)⟩)).not_gt
      (hπ_lt.mpr ⟨fun h ↦ h2 ((sepSetoid Y).symm h),
        lt_of_le_of_ne hz.2 fun heq ↦ h2 (heq.symm ▸ (sepSetoid Y).refl x₂)⟩)⟩
  have hQ_noSep := sepQuot_noSeparableIoo hY.hasSuslinProperty hQ_dense
  have hQ_nontriv : Nontrivial Q := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    exact hY.not_separableSpace <| isSeparable_univ_iff.mp
      ((sepClass_isSeparable hY.hasSuslinProperty y₀).mono fun y _ ↦
        Quotient.exact (Subsingleton.elim (π y₀) (π y)))
  have hQ_susLine : IsSuslinLine Q := ⟨inferInstance, hQ_sus, fun _ ↦
    let ⟨q₁, q₂, hne⟩ := exists_pair_ne Q
    (lt_or_gt_of_ne hne).elim (fun h ↦ hQ_noSep q₁ q₂ h (IsSeparable.of_separableSpace _))
      fun h ↦ hQ_noSep q₂ q₁ h (IsSeparable.of_separableSpace _)⟩
  let S : Set Q := {q : Q | ¬ IsMin q ∧ ¬ IsMax q}
  have hS_dense : Dense S := dense_not_isMin_not_isMax
  have hS_sus : IsSuslinLine ↥S := hS_dense.isSuslinLine_subtype hQ_susLine
  have : DenselyOrdered ↥S := hS_dense.denselyOrdered_subtype
  have : OrderTopology ↥S := hS_dense.orderTopology_subtype
  have : Uncountable ↥S := hS_sus.uncountable
  have hS_noMin : NoMinOrder ↥S := ⟨fun a ↦
    let ⟨l, hla⟩ := not_isMin_iff.mp a.2.1; let ⟨z, hlz, hza⟩ := exists_between hla
    ⟨⟨z, not_isMin_iff.mpr ⟨l, hlz⟩, not_isMax_iff.mpr ⟨a.1, hza⟩⟩, hza⟩⟩
  have hS_noMax : NoMaxOrder ↥S := ⟨fun a ↦
    let ⟨r, har⟩ := not_isMax_iff.mp a.2.2; let ⟨z, haz, hzr⟩ := exists_between har
    ⟨⟨z, not_isMin_iff.mpr ⟨a.1, haz⟩, not_isMax_iff.mpr ⟨r, hzr⟩⟩, haz⟩⟩
  have hS_noSep : ∀ a b : ↥S, a < b → ¬ IsSeparable (Set.Ioo a b) :=
    fun a b hab ⟨D, hDcnt, hDsub⟩ ↦ hQ_noSep a.1 b.1 hab ⟨Subtype.val '' D, hDcnt.image _, by
      intro q ⟨haq, hqb⟩
      have hmem : (⟨q, ⟨not_isMin_iff.mpr ⟨a.1, haq⟩, not_isMax_iff.mpr ⟨b.1, hqb⟩⟩⟩ : ↥S) ∈
          closure D := hDsub ⟨haq, hqb⟩
      rwa [closure_subtype] at hmem⟩
  exact ⟨↥S, inferInstance, inferInstance, hS_sus, inferInstance, hS_noMin, hS_noMax,
    inferInstance, hS_noSep, fun a b hab hsep ↦
      hS_noSep a b hab ((isSeparable_iff_separableSpace_of_isOpen isOpen_Ioo).mpr hsep)⟩

private lemma countable_Iio_omega1_toType {α : (Cardinal.aleph.{u} 1).ord.ToType} :
    (Set.Iio α).Countable :=
  ((Cardinal.countable_Iio_of_lt_omega_one
    (lt_of_lt_of_eq α.toOrd.2 (Cardinal.ord_aleph 1))).preimage
    (f := fun x : (Cardinal.aleph.{u} 1).ord.ToType ↦ x.toOrd.1)
    fun _ _ h ↦ ToType.mk.symm.injective (Subtype.ext h)).mono fun _ hx ↦
      ToType.mk.symm.strictMono hx

/-- From any Suslin line $Y$ in universe `u`, transfinite recursion of length $\omega_1$ over an
$\omega_1$-indexed topological basis of Kunen's reduction yields a densely ordered, endpoint-free,
left-separated Suslin line $L$ in universe `u` with no separable nonempty open intervals. -/
theorem IsSuslinLine.exists_leftSeparated_denselyOrdered_noSeparableIoo {Y : Type u}
    [LinearOrder Y] [TopologicalSpace Y] (hY : IsSuslinLine Y) :
    ∃ (L : Type u) (_ : LinearOrder L) (_ : TopologicalSpace L),
      IsSuslinLine L ∧ DenselyOrdered L ∧ NoMinOrder L ∧ NoMaxOrder L ∧
      IsLeftSeparatedSpace L ∧ ∀ a b : L, a < b → ¬ SeparableSpace ↥(Set.Ioo a b) := by
  classical
  obtain ⟨X, _, _, hX_sus, _, _, _, _, hX_noSep, _⟩ :=
    hY.exists_denselyOrdered_noEndpoints_noSeparableIoo
  have : OrderTopology X := hX_sus.orderTopology
  obtain ⟨B, hB_basis, _, hB_ne⟩ := hX_sus.exists_isTopologicalBasis_aleph_one
  have hstep : ∀ {U S : Set X}, IsOpen U → U.Nonempty → S.Countable → (U \ closure S).Nonempty :=
    fun {U S} hUo ⟨u, huU⟩ hScnt ↦ by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      obtain ⟨l, r, ⟨hlu, hur⟩, hIoo⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' (exists_lt u) (exists_gt u)).mp (hUo.mem_nhds huU)
      exact hX_noSep l r (hlu.trans hur) ⟨S, hScnt, hIoo.trans hemp⟩
  let κ := (Cardinal.aleph.{u} 1).ord.ToType
  let xSeq : κ → X := WellFounded.fix (wellFounded_lt (α := κ)) fun α rec ↦
    have : Countable ↥(Set.Iio α) := countable_Iio_omega1_toType.to_subtype
    Classical.choose (hstep (hB_basis.isOpen (Set.mem_range_self α)) (hB_ne α)
      (Set.countable_range fun β : Set.Iio α ↦ rec β.1 β.2))
  have hx_spec : ∀ α : κ, xSeq α ∈ B α \ closure (xSeq '' Set.Iio α) := fun α ↦ by
    have : Countable ↥(Set.Iio α) := countable_Iio_omega1_toType.to_subtype
    have hfix : xSeq α = Classical.choose (hstep (hB_basis.isOpen (Set.mem_range_self α)) (hB_ne α)
        (Set.countable_range fun β : Set.Iio α ↦ xSeq β.1)) := WellFounded.fix_eq _ _ α
    have hmem := Classical.choose_spec (hstep (hB_basis.isOpen (Set.mem_range_self α)) (hB_ne α)
      (Set.countable_range fun β : Set.Iio α ↦ xSeq β.1))
    rwa [← hfix, show (Set.range fun β : Set.Iio α ↦ xSeq β.1) = xSeq '' Set.Iio α by
      ext z; simp [Set.mem_Iio]] at hmem
  have hx_inj : Function.Injective xSeq := fun α₁ α₂ heq ↦
    (lt_trichotomy α₁ α₂).elim
      (fun h ↦ False.elim ((hx_spec α₂).2 (heq ▸ subset_closure ⟨α₁, h, rfl⟩)))
      fun h ↦ h.elim id fun h ↦
        False.elim ((hx_spec α₁).2 (heq.symm ▸ subset_closure ⟨α₂, h, rfl⟩))
  let Lset : Set X := Set.range xSeq
  have hL_dense : Dense Lset := dense_iff_inter_open.mpr fun W hWo ⟨w, hwW⟩ ↦
    let ⟨_, ⟨α, rfl⟩, _, hBW⟩ := hB_basis.exists_subset_of_mem_open hwW hWo
    ⟨xSeq α, hBW (hx_spec α).1, Set.mem_range_self α⟩
  have hL_sus : IsSuslinLine ↥Lset := hL_dense.isSuslinLine_subtype hX_sus
  have : DenselyOrdered ↥Lset := hL_dense.denselyOrdered_subtype
  have hL_noMin : NoMinOrder ↥Lset := ⟨fun a ↦
    let ⟨y, hyI, hyL⟩ := hL_dense.inter_open_nonempty (Set.Iio a.1) isOpen_Iio (exists_lt a.1)
    ⟨⟨y, hyL⟩, hyI⟩⟩
  have hL_noMax : NoMaxOrder ↥Lset := ⟨fun a ↦
    let ⟨y, hyI, hyL⟩ := hL_dense.inter_open_nonempty (Set.Ioi a.1) isOpen_Ioi (exists_gt a.1)
    ⟨⟨y, hyL⟩, hyI⟩⟩
  have hL_left : IsLeftSeparatedSpace ↥Lset := by
    refine ⟨Cardinal.aleph.{u} 1, Cardinal.aleph0_le_aleph 1, Equiv.ofInjective xSeq hx_inj,
      fun b ↦ isClosed_induced_iff.mpr ⟨closure (xSeq '' Set.Iio b), isClosed_closure, ?_⟩⟩
    ext ⟨z, α, rfl⟩; refine ⟨fun hzcl ↦ (lt_or_ge α b).elim (fun h ↦ ⟨α, h, Subtype.ext rfl⟩)
      fun h ↦ False.elim
        ((hx_spec α).2 (closure_mono (Set.image_mono (Set.Iio_subset_Iio h)) hzcl)),
      fun ⟨γ, hγb, hγeq⟩ ↦ ?_⟩
    have hγ : xSeq γ = xSeq α := congr_arg Subtype.val hγeq
    exact show xSeq α ∈ closure (xSeq '' Set.Iio b) from hγ ▸ subset_closure ⟨γ, hγb, rfl⟩
  have hL_noSep : ∀ a b : ↥Lset, a < b → ¬ SeparableSpace ↥(Set.Ioo a b) := fun a b hab hsep ↦ by
    obtain ⟨D, hDcnt, hDsub⟩ := (isSeparable_iff_separableSpace_of_isOpen isOpen_Ioo).mpr hsep
    refine hX_noSep a.1 b.1 hab ⟨Subtype.val '' D, hDcnt.image _, fun z hzI ↦
      mem_closure_iff.mpr fun W hWo hzW ↦ ?_⟩
    obtain ⟨y, ⟨hyW, hyI⟩, hyL⟩ :=
      hL_dense.inter_open_nonempty (W ∩ Set.Ioo a.1 b.1) (hWo.inter isOpen_Ioo) ⟨z, hzW, hzI⟩
    obtain ⟨d, hdW, hdD⟩ := mem_closure_iff.mp (hDsub hyI : (⟨y, hyL⟩ : ↥Lset) ∈ closure D)
      (Subtype.val ⁻¹' W) (hWo.preimage continuous_subtype_val) hyW
    exact ⟨d.1, hdW, Set.mem_image_of_mem _ hdD⟩
  exact ⟨↥Lset, inferInstance, inferInstance, hL_sus, inferInstance, hL_noMin, hL_noMax,
    hL_left, hL_noSep⟩

/-- From any Suslin line $Y$ in universe `u`, passing to the Dedekind completion of Kunen's
densely ordered reduction yields a nontrivial connected Suslin line $Z$ in universe `u`. -/
theorem IsSuslinLine.exists_connectedSpace {Y : Type u} [LinearOrder Y] [TopologicalSpace Y]
    (hY : IsSuslinLine Y) :
    ∃ (Z : Type u) (_ : LinearOrder Z) (_ : TopologicalSpace Z),
      IsSuslinLine Z ∧ ConnectedSpace Z ∧ Nontrivial Z := by
  obtain ⟨X, _, _, hX_sus, _, _, _, _, _, _⟩ :=
    hY.exists_denselyOrdered_noEndpoints_noSeparableIoo
  have : OrderTopology X := hX_sus.orderTopology
  open scoped DedekindCutTopology in
  exact ⟨DedekindCut X, inferInstance, inferInstance, DedekindCut.isSuslinLine_iff.mpr hX_sus,
    OrderTopology.connectedSpace_iff_nonempty_and_isLinearContinuum.mpr
      ⟨inferInstance, inferInstance⟩,
    let ⟨a, b, hab⟩ := exists_pair_ne X
    ⟨⟨DedekindCut.principal a, DedekindCut.principal b,
      DedekindCut.principalEmbedding.injective.ne hab⟩⟩⟩

end KunenReductions

end TopologicalSpace

/-! ### Concrete `[Nontrivial]` non-vacuity witnesses on `ℚ` and `ℝ` -/

namespace OrderTopology

section Witnesses

/-- Non-vacuity witness on $\mathbb{Q}$ for `OrderTopology.topologicalWeight_eq_topologicalDensity`:
$w(\mathbb{Q}) = d(\mathbb{Q})$. -/
theorem topologicalWeight_eq_topologicalDensity_rat :
    topologicalWeight ℚ = topologicalDensity ℚ :=
  topologicalWeight_eq_topologicalDensity ℚ

/-- Non-vacuity witness on $\mathbb{R}$ for `OrderTopology.topologicalWeight_eq_topologicalDensity`:
$w(\mathbb{R}) = d(\mathbb{R})$. -/
theorem topologicalWeight_eq_topologicalDensity_real :
    topologicalWeight ℝ = topologicalDensity ℝ :=
  topologicalWeight_eq_topologicalDensity ℝ

/-- Non-vacuity witness on $\mathbb{Q}$ for
`OrderTopology.exists_iUnion_Ioo_eq_of_isOpen_ordConnected`: the open ray $(0, \infty) \subseteq
\mathbb{Q}$ is a countable union of open intervals with endpoints in $(0, \infty)$. -/
theorem exists_iUnion_Ioo_eq_Ioi_zero_rat :
    ∃ a b : ℕ → ℚ,
      (∀ n, a n ∈ Set.Ioi (0 : ℚ) ∧ b n ∈ Set.Ioi (0 : ℚ) ∧ a n < b n) ∧
      Set.Ioi (0 : ℚ) = ⋃ n, Set.Ioo (a n) (b n) :=
  exists_iUnion_Ioo_eq_of_isOpen_ordConnected
    (HasSuslinProperty.of_topologicalDensity_le_aleph0 <|
      (topologicalDensity_le_card_of_dense dense_univ).trans (by simp [Cardinal.mk_univ]))
    isOpen_Ioi ⟨1, by norm_num⟩ ordConnected_Ioi

/-- Non-vacuity witness on $\mathbb{R}$ for
`OrderTopology.exists_iUnion_Ioo_eq_of_isOpen_ordConnected`: the open ray $(0, \infty) \subseteq
\mathbb{R}$ is a countable union of open intervals with endpoints in $(0, \infty)$. -/
theorem exists_iUnion_Ioo_eq_Ioi_zero_real :
    ∃ a b : ℕ → ℝ,
      (∀ n, a n ∈ Set.Ioi (0 : ℝ) ∧ b n ∈ Set.Ioi (0 : ℝ) ∧ a n < b n) ∧
      Set.Ioi (0 : ℝ) = ⋃ n, Set.Ioo (a n) (b n) :=
  exists_iUnion_Ioo_eq_of_isOpen_ordConnected
    hasSuslinProperty_real isOpen_Ioi ⟨1, by norm_num⟩ ordConnected_Ioi

end Witnesses

end OrderTopology
