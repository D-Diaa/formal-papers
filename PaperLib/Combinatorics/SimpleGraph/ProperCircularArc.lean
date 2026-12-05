/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Domination

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Proper Circular-Arc Graphs and Natural Unit-Interval Graphs

This module develops proper (containment-free) circular-arc representations and graphs on top of
`PaperLib.Combinatorics.SimpleGraph.CircularArc` and
`PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Domination`, together with natural unit-interval
graphs (NUIGs).

## Main declarations

- `SimpleGraph.IsProperCircularArcRepr`, `SimpleGraph.IsProperCircularArcGraphOn`,
  `SimpleGraph.IsProperCircularArcGraph`: containment-free circular-arc representations and graphs
  on a `CircularOrder` `S` and on `Real.Angle`, with hereditary and isomorphism closure and the
  lifted-arc characterization `SimpleGraph.isProperCircularArcGraph_iff_exists_liftedArc`.
- `SimpleGraph.IsNaturalUnitIntervalOrder`: the NUIG ordering condition on a simple graph on
  `Fin n` (whenever `i < k < j` and `G.Adj i j`, both `G.Adj i k` and `G.Adj k j` hold),
  together with `SimpleGraph.isNaturalUnitIntervalOrder_of_monotone_intervals` (closed-interval
  graphs with nondecreasing endpoints satisfy the NUIG condition) and
  `SimpleGraph.IsUnitIntervalGraph.exists_iso_naturalUnitIntervalOrder` (every finite
  unit-interval graph is isomorphic to a NUIG).
- Positive and negative witnesses: `SimpleGraph.isProperCircularArcGraph_completeGraph`,
  `SimpleGraph.isProperCircularArcGraph_cycleGraph`,
  `SimpleGraph.IsUnitIntervalGraph.isProperCircularArcGraph`, and the separation witness
  `SimpleGraph.not_isProperCircularArcGraph_starGraph_fin_four` (the claw $K_{1,3}$ is a
  circular-arc graph, even an interval graph, but not a proper circular-arc graph).
-/

public section

open Order.Circular

namespace SimpleGraph

open PaperLib.Combinatorics.IntervalGraph
  (IsUnitIntervalGraph closedIntervalGraph closedIntervalGraph_adj_iff_le
    isIntervalGraph_starGraph liftedArc liftedArc_add_one liftedArc_def mem_liftedArc
    setFamilyGraph setFamilyGraph_adj unitIntervalGraph unitIntervalGraph_adj
    unitIntervalGraph_adj_iff_le unitIntervalGraph_def)

/-! ### 1. Proper Circular-Arc Representations and Graphs -/

section ProperCircularArc

variable {V W S : Type*}

/-- A circular-arc representation `X : V → CircularArc S` of `G` is **proper** (containment-free)
if `G = circularArcGraph X` and no arc strictly contains another: for all `u, v : V`,
`(X u).carrier ⊆ (X v).carrier → (X u).carrier = (X v).carrier`. -/
def IsProperCircularArcRepr [CircularOrder S] (G : SimpleGraph V)
    (X : V → CircularArc S) : Prop :=
  G = circularArcGraph X ∧ ∀ u v : V, (X u).carrier ⊆ (X v).carrier → (X u).carrier = (X v).carrier

/-- Definitional expansion of `SimpleGraph.IsProperCircularArcRepr`. -/
theorem isProperCircularArcRepr_def [CircularOrder S] (G : SimpleGraph V)
    (X : V → CircularArc S) :
    G.IsProperCircularArcRepr X =
      (G = circularArcGraph X ∧
        ∀ u v : V, (X u).carrier ⊆ (X v).carrier → (X u).carrier = (X v).carrier) := (rfl)

@[simp, grind =]
theorem isProperCircularArcRepr_iff [CircularOrder S] {G : SimpleGraph V}
    {X : V → CircularArc S} :
    G.IsProperCircularArcRepr X ↔
      G = circularArcGraph X ∧
        ∀ u v : V, (X u).carrier ⊆ (X v).carrier → (X u).carrier = (X v).carrier := Iff.rfl

/-- A simple graph `G` is a **proper circular-arc graph on `S`** if it admits a containment-free
circular-arc representation on the `CircularOrder` `S`. -/
def IsProperCircularArcGraphOn (G : SimpleGraph V) (S : Type*) [CircularOrder S] : Prop :=
  ∃ X : V → CircularArc S, G.IsProperCircularArcRepr X

/-- Definitional expansion of `SimpleGraph.IsProperCircularArcGraphOn`. -/
theorem isProperCircularArcGraphOn_def (G : SimpleGraph V) (S : Type*) [CircularOrder S] :
    G.IsProperCircularArcGraphOn S = (∃ X : V → CircularArc S, G.IsProperCircularArcRepr X) := (rfl)

@[simp, grind =]
theorem isProperCircularArcGraphOn_iff (G : SimpleGraph V) (S : Type*) [CircularOrder S] :
    G.IsProperCircularArcGraphOn S ↔ ∃ X : V → CircularArc S, G.IsProperCircularArcRepr X := Iff.rfl

/-- A simple graph `G` is a **proper circular-arc graph** if it admits a containment-free
circular-arc representation on the canonical circle `Real.Angle = ℝ / 2πℤ`. -/
def IsProperCircularArcGraph (G : SimpleGraph V) : Prop :=
  G.IsProperCircularArcGraphOn Real.Angle

/-- Definitional expansion of `SimpleGraph.IsProperCircularArcGraph`. -/
theorem isProperCircularArcGraph_def (G : SimpleGraph V) :
    G.IsProperCircularArcGraph = G.IsProperCircularArcGraphOn Real.Angle := (rfl)

@[simp, grind =]
theorem isProperCircularArcGraph_iff (G : SimpleGraph V) :
    G.IsProperCircularArcGraph ↔ ∃ X : V → CircularArc Real.Angle, G.IsProperCircularArcRepr X :=
  Iff.rfl

/-- Every proper circular-arc graph on `S` is a circular-arc graph on `S`. -/
theorem IsProperCircularArcGraphOn.isCircularArcGraphOn [CircularOrder S] {G : SimpleGraph V}
    (hG : G.IsProperCircularArcGraphOn S) : G.IsCircularArcGraphOn S :=
  let ⟨X, hX, _⟩ := hG; ⟨X, hX⟩

/-- Every proper circular-arc graph is a circular-arc graph. -/
theorem IsProperCircularArcGraph.isCircularArcGraph {G : SimpleGraph V}
    (hG : G.IsProperCircularArcGraph) : G.IsCircularArcGraph :=
  hG.isCircularArcGraphOn

/-- Proper circular-arc graphs on `S` are hereditary under induced graph embeddings. -/
theorem IsProperCircularArcGraphOn.of_embedding [CircularOrder S] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H ↪g G) (hG : G.IsProperCircularArcGraphOn S) :
    H.IsProperCircularArcGraphOn S := by
  obtain ⟨X, rfl, hprop⟩ := hG
  refine ⟨X ∘ f, ?_, fun u v hsub ↦ hprop (f u) (f v) hsub⟩
  ext u v
  rw [← f.map_rel_iff, circularArcGraph_adj, circularArcGraph_adj, f.injective.ne_iff]
  rfl

/-- Proper circular-arc graphs are hereditary under induced graph embeddings. -/
theorem IsProperCircularArcGraph.of_embedding {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (hG : G.IsProperCircularArcGraph) : H.IsProperCircularArcGraph :=
  IsProperCircularArcGraphOn.of_embedding f hG

/-- Every induced subgraph of a proper circular-arc graph is a proper circular-arc graph. -/
theorem IsProperCircularArcGraph.induce {G : SimpleGraph V} (hG : G.IsProperCircularArcGraph)
    (U : Set V) : (G.induce U).IsProperCircularArcGraph :=
  hG.of_embedding (Embedding.induce U)

/-- Graph isomorphisms preserve and reflect `IsProperCircularArcGraphOn S`. -/
theorem Iso.isProperCircularArcGraphOn_iff [CircularOrder S] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.IsProperCircularArcGraphOn S ↔ H.IsProperCircularArcGraphOn S :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Graph isomorphisms preserve and reflect `IsProperCircularArcGraph`. -/
theorem Iso.isProperCircularArcGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsProperCircularArcGraph ↔ H.IsProperCircularArcGraph :=
  e.isProperCircularArcGraphOn_iff

private noncomputable def pcaRealToAngle : ℝ →+ Real.Angle where
  toFun x := ((2 * Real.pi * x : ℝ) : Real.Angle)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

private noncomputable def pcaRealToUnit : ℝ →+ AddCircle (1 : ℝ) where
  toFun x := ((x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by simp
  map_add' x y := by rw [add_div, AddCircle.coe_add]

private noncomputable def pcaUnitToAngle : AddCircle (1 : ℝ) ≃+ Real.Angle where
  toFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ)) pcaRealToAngle fun x hx ↦ by
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    change ((2 * Real.pi * (n • (1 : ℝ)) : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle)
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨n, by simp [zsmul_eq_mul]⟩
  invFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (2 * Real.pi)) pcaRealToUnit
    fun x hx ↦ by
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      change (((n • (2 * Real.pi)) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨n, by simp [zsmul_eq_mul, hpi]⟩
  left_inv q := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    change (((2 * Real.pi * x) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
    congr 1; field_simp
  right_inv θ := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    change ((2 * Real.pi * (x / (2 * Real.pi)) : ℝ) : Real.Angle) = (x : Real.Angle)
    congr 1; field_simp
  map_add' := map_add _

private lemma pcaAddCircle_coe_eq_iff {x y : ℝ} :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ n : ℤ, x - y = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]; simp [eq_comm]

private lemma pcaImage_unitToAngle_univ :
    pcaUnitToAngle '' (Set.univ : Set (AddCircle (1 : ℝ))) = Set.univ := by
  ext θ
  exact ⟨fun _ ↦ trivial,
    fun _ ↦ ⟨pcaUnitToAngle.symm θ, trivial, pcaUnitToAngle.apply_symm_apply θ⟩⟩

private lemma pcaImage_unitToAngle_liftedArc {a b : ℝ} (hab : a ≤ b) (hba1 : b < a + 1) :
    pcaUnitToAngle '' liftedArc a b =
      (CircularArc.interval
        (pcaUnitToAngle (a : AddCircle (1 : ℝ)))
        (pcaUnitToAngle (b : AddCircle (1 : ℝ)))).carrier := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [CircularArc.carrier_interval_self, liftedArc_def]; simp
  have hne_ab : (a : AddCircle (1 : ℝ)) ≠ (b : AddCircle (1 : ℝ)) := fun heq ↦ by
    obtain ⟨n, hn⟩ := pcaAddCircle_coe_eq_iff.mp heq
    have hn_gt : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have hn_lt : n < (0 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 0)
    omega
  rw [CircularArc.carrier_interval_of_ne (pcaUnitToAngle.injective.ne hne_ab)]
  ext θ
  obtain ⟨q, rfl⟩ := pcaUnitToAngle.surjective θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [pcaUnitToAngle.injective.mem_set_image, Set.mem_cIcc]
  have hcoe : ∀ r : ℝ,
      pcaUnitToAngle (r : AddCircle (1 : ℝ)) = ((2 * Real.pi * r : ℝ) : Real.Angle) :=
    fun _ ↦ rfl
  rw [hcoe, hcoe, hcoe]
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show btw ((2 * Real.pi * a : ℝ) : Real.Angle) ((2 * Real.pi * t : ℝ) : Real.Angle)
      ((2 * Real.pi * b : ℝ) : Real.Angle) ↔
      toIcoMod hp 0 (2 * Real.pi * t - 2 * Real.pi * a) ≤
        toIocMod hp 0 (2 * Real.pi * b - 2 * Real.pi * a) from
    QuotientAddGroup.btw_coe_iff' (hp' := ⟨hp⟩)]
  have hIoc : toIocMod hp 0 (2 * Real.pi * b - 2 * Real.pi * a) =
      2 * Real.pi * b - 2 * Real.pi * a := by
    rw [toIocMod_eq_iff]
    exact ⟨⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, 0, by simp⟩
  rw [hIoc]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, ⟨has, hsb⟩, hst⟩
    obtain ⟨n, hsn⟩ := pcaAddCircle_coe_eq_iff.mp hst
    have hIco : toIcoMod hp 0 (2 * Real.pi * t - 2 * Real.pi * a) =
        2 * Real.pi * s - 2 * Real.pi * a := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, -n, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg]
      nlinarith [Real.pi_pos]
    rw [hIco]
    nlinarith [Real.pi_pos]
  · intro hle
    set u := toIcoMod hp 0 (2 * Real.pi * t - 2 * Real.pi * a)
    obtain ⟨hu_mem, m, hm⟩ := (toIcoMod_eq_iff hp).mp (rfl : toIcoMod hp 0 _ = u)
    refine ⟨a + u / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · have : 0 ≤ u / (2 * Real.pi) := div_nonneg hu_mem.1 hp.le
      linarith
    · have : u / (2 * Real.pi) ≤ b - a := (div_le_iff₀ hp).mpr (by linarith)
      linarith
    · rw [pcaAddCircle_coe_eq_iff]
      refine ⟨-m, ?_⟩
      simp only [zsmul_eq_mul] at hm
      have hpi_ne : 2 * Real.pi ≠ 0 := hp.ne'
      push_cast; field_simp; linarith

/-- `G` is a proper circular-arc graph if and only if `G` is the intersection graph of
containment-free closed lifted arcs `liftedArc (a v) (b v)` on `AddCircle (1 : ℝ)` with
`a v ≤ b v ≤ a v + 1`. -/
theorem isProperCircularArcGraph_iff_exists_liftedArc {G : SimpleGraph V} :
    G.IsProperCircularArcGraph ↔
      ∃ a b : V → ℝ, (∀ v, a v ≤ b v ∧ b v ≤ a v + 1) ∧
        G = setFamilyGraph (fun v ↦ liftedArc (a v) (b v)) ∧
        ∀ u v : V, liftedArc (a u) (b u) ⊆ liftedArc (a v) (b v) →
          liftedArc (a u) (b u) = liftedArc (a v) (b v) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨X, rfl, hprop⟩
    have hex : ∀ v : V, ∃ ab : ℝ × ℝ, ab.1 ≤ ab.2 ∧ ab.2 ≤ ab.1 + 1 ∧
        (X v).carrier = pcaUnitToAngle '' liftedArc ab.1 ab.2 := fun v ↦ by
      cases hXv : X v with
      | full =>
        have h01 : liftedArc 0 1 = Set.univ := by simpa using liftedArc_add_one 0
        refine ⟨(0, 1), by norm_num, by norm_num, ?_⟩
        dsimp
        rw [h01, pcaImage_unitToAngle_univ]
      | closed I =>
        obtain ⟨r₁, hr₁⟩ := QuotientAddGroup.mk_surjective (pcaUnitToAngle.symm I.leftEndpoint)
        obtain ⟨r₂', hr₂'⟩ := QuotientAddGroup.mk_surjective (pcaUnitToAngle.symm I.rightEndpoint)
        have hleft : pcaUnitToAngle (r₁ : AddCircle (1 : ℝ)) = I.leftEndpoint := by
          rw [hr₁, pcaUnitToAngle.apply_symm_apply]
        rcases eq_or_ne I.leftEndpoint I.rightEndpoint with heq | hne
        · refine ⟨(r₁, r₁), le_rfl, by linarith, ?_⟩
          dsimp
          rw [pcaImage_unitToAngle_liftedArc le_rfl (by linarith), hleft]
          have hI : I = ClosedArc.singleton I.leftEndpoint := by ext <;> simp [heq]
          rw [hI]; rfl
        · set r₂ := toIcoMod one_pos r₁ r₂'
          obtain ⟨hr₂_mem, m, hm⟩ :=
            (toIcoMod_eq_iff one_pos).mp (rfl : toIcoMod one_pos r₁ r₂' = r₂)
          have hr₂_coe : (r₂ : AddCircle (1 : ℝ)) = (r₂' : AddCircle (1 : ℝ)) := by
            rw [pcaAddCircle_coe_eq_iff]
            refine ⟨-m, ?_⟩
            simp only [zsmul_eq_mul, mul_one] at hm
            push_cast; linarith
          have hright : pcaUnitToAngle (r₂ : AddCircle (1 : ℝ)) = I.rightEndpoint := by
            rw [hr₂_coe, hr₂', pcaUnitToAngle.apply_symm_apply]
          refine ⟨(r₁, r₂), hr₂_mem.1, hr₂_mem.2.le, ?_⟩
          dsimp
          rw [pcaImage_unitToAngle_liftedArc hr₂_mem.1 hr₂_mem.2, hleft, hright]; rfl
    choose ab hab using hex
    refine ⟨fun v ↦ (ab v).1, fun v ↦ (ab v).2, fun v ↦ ⟨(hab v).1, (hab v).2.1⟩, ?_, ?_⟩
    · ext u v
      simp only [circularArcGraph_adj, setFamilyGraph_adj, (hab u).2.2, (hab v).2.2,
        ← Set.image_inter pcaUnitToAngle.injective, Set.image_nonempty]
    · intro u v hsub
      have hsub' : (X u).carrier ⊆ (X v).carrier := by
        rw [(hab u).2.2, (hab v).2.2]
        exact Set.image_mono hsub
      have heq' := hprop u v hsub'
      rw [(hab u).2.2, (hab v).2.2] at heq'
      exact Set.image_injective.mpr pcaUnitToAngle.injective heq'
  · rintro ⟨a, b, hab, rfl, hprop⟩
    let X : V → CircularArc Real.Angle := fun v ↦
      if b v = a v + 1 then .full
      else .interval (pcaUnitToAngle (a v : AddCircle (1 : ℝ)))
        (pcaUnitToAngle (b v : AddCircle (1 : ℝ)))
    have hX : ∀ v, (X v).carrier = pcaUnitToAngle '' liftedArc (a v) (b v) := fun v ↦ by
      by_cases h : b v = a v + 1
      · simp only [X, h, ↓reduceIte, CircularArc.carrier_full, liftedArc_add_one,
          pcaImage_unitToAngle_univ]
      · simp only [X, h, ↓reduceIte]
        exact (pcaImage_unitToAngle_liftedArc (hab v).1 (lt_of_le_of_ne (hab v).2 h)).symm
    refine ⟨X, ?_, ?_⟩
    · ext u v
      simp only [setFamilyGraph_adj, circularArcGraph_adj, hX u, hX v,
        ← Set.image_inter pcaUnitToAngle.injective, Set.image_nonempty]
    · intro u v hsub
      rw [hX u, hX v] at hsub ⊢
      exact congrArg (pcaUnitToAngle '' ·)
        (hprop u v ((Set.image_subset_image_iff pcaUnitToAngle.injective).mp hsub))

end ProperCircularArc

/-! ### 2. Natural Unit-Interval Graphs (NUIGs) -/

section NaturalUnitInterval

/-- A simple graph `G` on `Fin n` is a **natural unit-interval graph** (NUIG) if whenever
`i < k < j` and `G.Adj i j`, both `G.Adj i k` and `G.Adj k j` hold. -/
def IsNaturalUnitIntervalOrder {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃i k j : Fin n⦄, i < k → k < j → G.Adj i j → G.Adj i k ∧ G.Adj k j

/-- Definitional expansion of `SimpleGraph.IsNaturalUnitIntervalOrder`. -/
theorem isNaturalUnitIntervalOrder_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsNaturalUnitIntervalOrder =
      ∀ ⦃i k j : Fin n⦄, i < k → k < j → G.Adj i j → G.Adj i k ∧ G.Adj k j := (rfl)

@[simp, grind =]
theorem isNaturalUnitIntervalOrder_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsNaturalUnitIntervalOrder ↔
      ∀ ⦃i k j : Fin n⦄, i < k → k < j → G.Adj i j → G.Adj i k ∧ G.Adj k j := Iff.rfl

/-- Any closed-interval graph on `Fin n` whose left and right endpoints are both nondecreasing
satisfies the NUIG ordering condition. -/
theorem isNaturalUnitIntervalOrder_of_monotone_intervals {n : ℕ} {l r : Fin n → ℝ}
    (hlr : ∀ i, l i ≤ r i) (hl : Monotone l) (hr : Monotone r) :
    (closedIntervalGraph l r).IsNaturalUnitIntervalOrder := by
  intro i k j hik hkj hij
  rw [closedIntervalGraph_adj_iff_le (hlr i) (hlr j)] at hij
  rw [closedIntervalGraph_adj_iff_le (hlr i) (hlr k),
    closedIntervalGraph_adj_iff_le (hlr k) (hlr j)]
  refine ⟨⟨hik.ne, (hl hik.le).trans (hlr k), (hl hkj.le).trans hij.2.2⟩,
    ⟨hkj.ne, (hlr k).trans (hr hkj.le), hij.2.2.trans (hr hik.le)⟩⟩

/-- Every complete graph `⊤` on `Fin n` is a NUIG. -/
theorem isNaturalUnitIntervalOrder_top (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsNaturalUnitIntervalOrder :=
  fun _ _ _ hik hkj _ ↦ ⟨hik.ne, hkj.ne⟩

/-- Every edgeless graph `⊥` on `Fin n` is a NUIG. -/
theorem isNaturalUnitIntervalOrder_bot (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).IsNaturalUnitIntervalOrder :=
  fun _ _ _ _ _ h ↦ False.elim h

/-- Every finite unit-interval graph is isomorphic to a NUIG on `Fin (Fintype.card V)`. -/
theorem IsUnitIntervalGraph.exists_iso_naturalUnitIntervalOrder {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsUnitIntervalGraph G) :
    ∃ (H : SimpleGraph (Fin (Fintype.card V))),
      H.IsNaturalUnitIntervalOrder ∧ Nonempty (G ≃g H) := by
  obtain ⟨l, rfl⟩ := hG
  let e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let σ := Tuple.sort (l ∘ e0)
  let e : V ≃ Fin (Fintype.card V) := (e0.symm).trans σ.symm
  let l' : Fin (Fintype.card V) → ℝ := fun i ↦ l (e.symm i)
  have hl'_mono : Monotone l' := by
    have hsort : Monotone (l ∘ e0 ∘ σ) := Tuple.monotone_sort (l ∘ e0)
    intro i j hij
    exact hsort hij
  refine ⟨unitIntervalGraph l', ?_, ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro u v
      simp only [unitIntervalGraph_adj, l', Equiv.symm_apply_apply, e.injective.ne_iff] }⟩⟩
  rw [unitIntervalGraph_def]
  exact isNaturalUnitIntervalOrder_of_monotone_intervals (fun _ ↦ by linarith) hl'_mono
    fun _ _ h ↦ add_le_add_left (hl'_mono h) 1

end NaturalUnitInterval

/-! ### 3. Positive and Negative Witnesses -/

section Witnesses

/-- Every complete graph `completeGraph V` is a proper circular-arc graph (all vertices assigned
the full circle `.full`). -/
theorem isProperCircularArcGraph_completeGraph (V : Type*) :
    (completeGraph V).IsProperCircularArcGraph := by
  refine ⟨fun _ ↦ .full, ?_, fun _ _ _ ↦ rfl⟩
  ext u v
  simp only [completeGraph_eq_top, top_adj, circularArcGraph_adj,
    CircularArc.carrier_full, Set.inter_univ, Set.univ_nonempty, and_true]

/-- Every finite unit-interval graph is a proper circular-arc graph. -/
theorem IsUnitIntervalGraph.isProperCircularArcGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsUnitIntervalGraph G) : G.IsProperCircularArcGraph := by
  obtain ⟨l, rfl⟩ := hG
  have : Fintype V := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hempty | hne
  · rw [isProperCircularArcGraph_iff_exists_liftedArc]
    exact ⟨fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v,
      by ext u; exact isEmptyElim u, fun u ↦ isEmptyElim u⟩
  obtain ⟨vMin, -, hvMin⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  obtain ⟨vMax, -, hvMax⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
  let L : ℝ := l vMax - l vMin + 2
  have hL : 2 ≤ L := by
    have : l vMin ≤ l vMax := hvMin vMax (Finset.mem_univ vMax)
    dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  let a : V → ℝ := fun v ↦ (l v - l vMin) / L
  let b : V → ℝ := fun v ↦ (l v - l vMin + 1) / L
  have hab_bounds : ∀ v : V, 0 ≤ a v ∧ a v ≤ b v ∧ b v < 1 := fun v ↦ by
    have h1 : 0 ≤ l v - l vMin := sub_nonneg.mpr (hvMin v (Finset.mem_univ v))
    have h2 : l v - l vMin + 1 < L := by
      have := hvMax v (Finset.mem_univ v); dsimp [L]; linarith
    exact ⟨div_nonneg h1 hLpos.le,
      div_le_div_of_nonneg_right (by linarith) hLpos.le,
      (div_lt_one hLpos).mpr h2⟩
  rw [isProperCircularArcGraph_iff_exists_liftedArc]
  refine ⟨a, b, fun v ↦ ⟨(hab_bounds v).2.1, by linarith [(hab_bounds v).1, (hab_bounds v).2.2]⟩,
    ?_, ?_⟩
  · ext u v
    rw [unitIntervalGraph_adj_iff_le, setFamilyGraph_adj]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      let x := max (a u) (a v)
      have hx_u : x ∈ Set.Icc (a u) (b u) :=
        ⟨le_max_left _ _, max_le (hab_bounds u).2.1
          (div_le_div_of_nonneg_right (by linarith) hLpos.le)⟩
      have hx_v : x ∈ Set.Icc (a v) (b v) :=
        ⟨le_max_right _ _, max_le (div_le_div_of_nonneg_right (by linarith) hLpos.le)
          (hab_bounds v).2.1⟩
      exact ⟨(x : AddCircle (1 : ℝ)), ⟨x, hx_u, rfl⟩, ⟨x, hx_v, rfl⟩⟩
    · rintro ⟨q, ⟨x, hxu, hxq⟩, ⟨y, hyv, hyq⟩⟩
      have hxIco : x ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨(hab_bounds u).1.trans hxu.1, by linarith [hxu.2, (hab_bounds u).2.2]⟩
      have hyIco : y ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨(hab_bounds v).1.trans hyv.1, by linarith [hyv.2, (hab_bounds v).2.2]⟩
      have hxy : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico hyIco hxIco).mp (hyq.trans hxq.symm)
      have haubv : a u ≤ b v := hxu.1.trans (hxy ▸ hyv.2)
      have havbu : a v ≤ b u := (hxy ▸ hyv.1).trans hxu.2
      rw [div_le_div_iff_of_pos_right hLpos] at haubv havbu
      exact ⟨by linarith, by linarith⟩
  · intro u v hsub
    have ha_mem : (a u : AddCircle (1 : ℝ)) ∈ liftedArc (a v) (b v) :=
      hsub ⟨a u, ⟨le_rfl, (hab_bounds u).2.1⟩, rfl⟩
    have hb_mem : (b u : AddCircle (1 : ℝ)) ∈ liftedArc (a v) (b v) :=
      hsub ⟨b u, ⟨(hab_bounds u).2.1, le_rfl⟩, rfl⟩
    obtain ⟨x, hx, hxa⟩ := ha_mem
    obtain ⟨y, hy, hyb⟩ := hb_mem
    have hxa_eq : x = a u :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico
        ⟨(hab_bounds v).1.trans hx.1, by linarith [hx.2, (hab_bounds v).2.2]⟩
        ⟨(hab_bounds u).1, by linarith [(hab_bounds u).2.1, (hab_bounds u).2.2]⟩).mp hxa
    have hyb_eq : y = b u :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico
        ⟨(hab_bounds v).1.trans hy.1, by linarith [hy.2, (hab_bounds v).2.2]⟩
        ⟨(hab_bounds u).1.trans (hab_bounds u).2.1, by linarith [(hab_bounds u).2.2]⟩).mp hyb
    have h1 : a v ≤ a u := hxa_eq ▸ hx.1
    have h2 : b u ≤ b v := hyb_eq ▸ hy.2
    rw [div_le_div_iff_of_pos_right hLpos] at h1 h2
    have hlu : l u = l v := by linarith
    have hau : a u = a v := by dsimp [a]; rw [hlu]
    have hbu : b u = b v := by dsimp [b]; rw [hlu]
    rw [hau, hbu]

/-- Every cycle graph `cycleGraph n` is a proper circular-arc graph. -/
theorem isProperCircularArcGraph_cycleGraph (n : ℕ) :
    (cycleGraph n).IsProperCircularArcGraph := by
  rcases le_or_gt n 2 with hn2 | hn3
  · match n with
    | 0 =>
      refine ⟨fun i ↦ Fin.elim0 i, ?_, fun u ↦ Fin.elim0 u⟩
      ext i; exact Fin.elim0 i
    | 1 =>
      refine ⟨fun _ ↦ .singleton 0, ?_, fun u v _ ↦ by rw [Subsingleton.elim u v]⟩
      ext u v; simp [Subsingleton.elim u v]
    | 2 =>
      rw [cycleGraph_two_eq_top]
      exact isProperCircularArcGraph_completeGraph (Fin 2)
  · rw [isProperCircularArcGraph_iff_exists_liftedArc]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let a : Fin n → ℝ := fun i ↦ (i.1 : ℝ) / n
    let b : Fin n → ℝ := fun i ↦ ((i.1 : ℝ) + 1) / n
    have hab : ∀ i : Fin n, a i ≤ b i ∧ b i ≤ a i + 1 := fun i ↦ by
      refine ⟨div_le_div_of_nonneg_right (by linarith) hn_pos.le, ?_⟩
      have h1 : (1 : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))
      dsimp [a, b]
      rw [add_div]
      linarith
    have hmem_iff : ∀ (i : Fin n) (x : ℝ), (x : AddCircle (1 : ℝ)) ∈ liftedArc (a i) (b i) ↔
        ∃ m : ℤ, a i ≤ x + m ∧ x + m ≤ b i := fun i x ↦ by
      simp only [mem_liftedArc, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, htx⟩
        obtain ⟨m, hm⟩ := pcaAddCircle_coe_eq_iff.mp htx
        exact ⟨m, by linarith, by linarith⟩
      · rintro ⟨m, h1, h2⟩
        refine ⟨x + m, ⟨h1, h2⟩, ?_⟩
        rw [pcaAddCircle_coe_eq_iff]
        exact ⟨m, by ring⟩
    refine ⟨a, b, hab, ?_, ?_⟩
    · ext i j
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [cycleGraph_adj, setFamilyGraph_adj]
      have hmn : 3 ≤ m + 2 := hn3
      have hne_of_sub : ∀ x y : Fin (m + 2), x - y = 1 → x ≠ y := fun x y h heq ↦ by
        subst heq; simp only [sub_self] at h
        have h1 : (1 : Fin (m + 2)).val = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        have := congrArg Fin.val h
        rw [Fin.val_zero, h1] at this; omega
      have hadj_step : ∀ u v : Fin (m + 2), u - v = 1 →
          (liftedArc (a v) (b v) ∩ liftedArc (a u) (b u)).Nonempty := fun u v hsub ↦ by
        refine ⟨(((u.1 : ℝ) / ((m + 2 : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)), ?_,
          ⟨a u, ⟨le_rfl, (hab u).1⟩, rfl⟩⟩
        rw [hmem_iff]
        have hu_eq : u = v + 1 := by rw [← hsub]; abel
        by_cases hv : v.1 + 1 < m + 2
        · have huv : u.1 = v.1 + 1 := by
            rw [hu_eq, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 2),
              Nat.mod_eq_of_lt hv]
          refine ⟨0, ?_, ?_⟩
          · dsimp only [a]; rw [huv, Int.cast_zero, add_zero]
            have hle : (v.1 : ℝ) ≤ ((v.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ v.1
            exact div_le_div_of_nonneg_right hle (by positivity)
          · dsimp only [b]; rw [huv, Int.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
        · have hv_last : v.1 + 1 = m + 2 := by omega
          have hu0 : u.1 = 0 := by
            rw [hu_eq, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 2),
              hv_last, Nat.mod_self]
          refine ⟨1, ?_, ?_⟩
          · dsimp only [a]; rw [hu0, Nat.cast_zero, zero_div, Int.cast_one, zero_add]
            exact (div_le_one hn_pos).mpr (by exact_mod_cast v.isLt.le)
          · dsimp only [b]; rw [hu0, Nat.cast_zero, zero_div, Int.cast_one, zero_add]
            have hv_r : (v.1 : ℝ) + 1 = (m + 2 : ℕ) := by exact_mod_cast hv_last
            rw [hv_r, div_self hn_pos.ne']
      constructor
      · rintro (h | h)
        · exact ⟨hne_of_sub i j h, Set.inter_comm _ _ ▸ hadj_step i j h⟩
        · exact ⟨(hne_of_sub j i h).symm, hadj_step j i h⟩
      · rintro ⟨hne, q, ⟨x, hxi, hxq⟩, ⟨y, hyj, hyq⟩⟩
        obtain ⟨k, hk⟩ := pcaAddCircle_coe_eq_iff.mp (hxq.trans hyq.symm)
        have hmul_x : (i.1 : ℝ) ≤ x * (m + 2 : ℕ) ∧ x * (m + 2 : ℕ) ≤ (i.1 : ℝ) + 1 := by
          exact ⟨(div_le_iff₀ hn_pos).mp hxi.1, (le_div_iff₀ hn_pos).mp hxi.2⟩
        have hmul_y : (j.1 : ℝ) ≤ y * (m + 2 : ℕ) ∧ y * (m + 2 : ℕ) ≤ (j.1 : ℝ) + 1 := by
          exact ⟨(div_le_iff₀ hn_pos).mp hyj.1, (le_div_iff₀ hn_pos).mp hyj.2⟩
        have hdiff_lo : (i.1 : ℝ) - (j.1 : ℝ) - 1 ≤ (k : ℝ) * (m + 2 : ℕ) := by
          have : (x - y) * (m + 2 : ℕ) = (k : ℝ) * (m + 2 : ℕ) := by rw [hk]
          linarith
        have hdiff_hi : (k : ℝ) * (m + 2 : ℕ) ≤ (i.1 : ℝ) - (j.1 : ℝ) + 1 := by
          have : (x - y) * (m + 2 : ℕ) = (k : ℝ) * (m + 2 : ℕ) := by rw [hk]
          linarith
        have hdiff_lo_z : (i.1 : ℤ) - (j.1 : ℤ) - 1 ≤ k * (m + 2 : ℤ) := by
          exact_mod_cast hdiff_lo
        have hdiff_hi_z : k * (m + 2 : ℤ) ≤ (i.1 : ℤ) - (j.1 : ℤ) + 1 := by
          exact_mod_cast hdiff_hi
        have hi_lt : (i.1 : ℤ) < m + 2 := by exact_mod_cast i.isLt
        have hj_lt : (j.1 : ℤ) < m + 2 := by exact_mod_cast j.isLt
        have hij_ne : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
        have hk_ge : -1 ≤ k := by nlinarith
        have hk_le : k ≤ 1 := by nlinarith
        have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        have h1val : (1 : Fin (m + 2)).val = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        rcases hk_cases with rfl | rfl | rfl
        · have hi0 : i.1 = 0 := by omega
          have hj_last : j.1 = m + 1 := by omega
          left
          ext
          rw [Fin.val_sub, h1val, hi0, hj_last]
          have : (m + 2 - (m + 1) + 0) % (m + 2) = 1 := by
            rw [show m + 2 - (m + 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
          exact this
        · have h1 : i.1 = j.1 + 1 ∨ j.1 = i.1 + 1 := by omega
          rcases h1 with h1 | h1
          · left; ext
            rw [Fin.val_sub, h1val, h1]
            have hlt : j.1 < m + 2 := j.isLt
            rw [show m + 2 - j.1 + (j.1 + 1) = (m + 2) + 1 by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · right; ext
            rw [Fin.val_sub, h1val, h1]
            have hlt : i.1 < m + 2 := i.isLt
            rw [show m + 2 - i.1 + (i.1 + 1) = (m + 2) + 1 by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hj0 : j.1 = 0 := by omega
          have hi_last : i.1 = m + 1 := by omega
          right
          ext
          rw [Fin.val_sub, h1val, hi_last, hj0]
          have : (m + 2 - (m + 1) + 0) % (m + 2) = 1 := by
            rw [show m + 2 - (m + 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
          exact this
    · intro i j hsub
      have hmid : ((((i.1 : ℝ) + 1 / 2) / (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) ∈
          liftedArc (a j) (b j) := by
        apply hsub
        refine ⟨((i.1 : ℝ) + 1 / 2) / (n : ℝ), ⟨?_, ?_⟩, rfl⟩
        · exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
        · exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      rw [hmem_iff] at hmid
      obtain ⟨k, h1, h2⟩ := hmid
      have h1' : (j.1 : ℝ) ≤ (i.1 : ℝ) + 1 / 2 + (k : ℝ) * n := by
        have := (div_le_iff₀ hn_pos).mp h1
        have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        have : (((i.1 : ℝ) + 1 / 2) / n + k) * n = (i.1 : ℝ) + 1 / 2 + k * n := by
          field_simp
        linarith
      have h2' : (i.1 : ℝ) + 1 / 2 + (k : ℝ) * n ≤ (j.1 : ℝ) + 1 := by
        have := (le_div_iff₀ hn_pos).mp h2
        have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        have : (((i.1 : ℝ) + 1 / 2) / n + k) * n = (i.1 : ℝ) + 1 / 2 + k * n := by
          field_simp
        linarith
      have h1z : 2 * (j.1 : ℤ) ≤ 2 * (i.1 : ℤ) + 1 + 2 * k * (n : ℤ) := by
        exact_mod_cast (by linarith : 2 * (j.1 : ℝ) ≤ 2 * (i.1 : ℝ) + 1 + 2 * (k : ℝ) * n)
      have h2z : 2 * (i.1 : ℤ) + 1 + 2 * k * (n : ℤ) ≤ 2 * (j.1 : ℤ) + 2 := by
        exact_mod_cast (by linarith : 2 * (i.1 : ℝ) + 1 + 2 * (k : ℝ) * n ≤ 2 * (j.1 : ℝ) + 2)
      have hi_lt : (i.1 : ℤ) < n := by exact_mod_cast i.isLt
      have hj_lt : (j.1 : ℤ) < n := by exact_mod_cast j.isLt
      have hk0 : k = 0 := by nlinarith
      subst hk0
      have hij : i = j := Fin.ext (by omega)
      rw [hij]

/-- The claw `starGraph (0 : Fin 4)` is a circular-arc graph (in fact an interval graph). -/
theorem isCircularArcGraph_starGraph_fin_four :
    (starGraph (0 : Fin 4)).IsCircularArcGraph :=
  (isIntervalGraph_starGraph (0 : Fin 4)).isCircularArcGraph

/-- Separation witness: the claw `starGraph (0 : Fin 4)` ($K_{1, 3}$) is not a proper
circular-arc graph. -/
theorem not_isProperCircularArcGraph_starGraph_fin_four :
    ¬ (starGraph (0 : Fin 4)).IsProperCircularArcGraph := by
  rintro ⟨X, hG, hprop⟩
  have hAdj : ∀ i : Fin 4, i ≠ 0 → ((X 0).carrier ∩ (X i).carrier).Nonempty := fun i hi ↦ by
    have hadj : (starGraph (0 : Fin 4)).Adj 0 i := by simp [starGraph_adj, hi.symm]
    rw [hG, circularArcGraph_adj] at hadj
    exact hadj.2
  have hDisj : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → Disjoint (X i).carrier (X j).carrier :=
    fun i j hi hj hij ↦ by
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro hne
      have hadj : (starGraph (0 : Fin 4)).Adj i j := by
        rw [hG, circularArcGraph_adj]
        exact ⟨hij, hne⟩
      simp [starGraph_adj, hi, hj] at hadj
  have hnot_full : ∀ v : Fin 4, X v ≠ .full := fun v hv ↦ by
    have h12 : Disjoint (X 1).carrier (X 2).carrier :=
      hDisj 1 2 (by decide) (by decide) (by decide)
    have hsub1 : (X 1).carrier ⊆ (X v).carrier := by rw [hv]; exact Set.subset_univ _
    have hsub2 : (X 2).carrier ⊆ (X v).carrier := by rw [hv]; exact Set.subset_univ _
    have heq1 := hprop 1 v hsub1
    have heq2 := hprop 2 v hsub2
    have hne1 : (X 1).carrier.Nonempty := (X 1).carrier_nonempty
    obtain ⟨x, hx⟩ := hne1
    exact h12.notMem_of_mem_left hx (heq2.symm ▸ heq1 ▸ hx)
  have hclosed : ∀ v : Fin 4, ∃ I : ClosedArc Real.Angle, X v = .closed I := fun v ↦ by
    cases hXv : X v with
    | closed I => exact ⟨I, rfl⟩
    | full => exact (hnot_full v hXv).elim
  obtain ⟨I0, hI0⟩ := hclosed 0
  have hleaf_ep : ∀ i : Fin 4, i ≠ 0 →
      I0.leftEndpoint ∈ (X i).carrier ∨ I0.rightEndpoint ∈ (X i).carrier := fun i hi ↦ by
    obtain ⟨Ii, hIi⟩ := hclosed i
    have hnot_sub_i0 : ¬ (X i).carrier ⊆ (X 0).carrier := fun hsub ↦ by
      have heq := hprop i 0 hsub
      have hj_ex : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ i := by
        fin_cases i
        · exact (hi rfl).elim
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
      obtain ⟨j, hj0, hji⟩ := hj_ex
      obtain ⟨x, hx0, hxj⟩ := hAdj j hj0
      exact (hDisj i j hi hj0 hji.symm).notMem_of_mem_left (heq.symm ▸ hx0) hxj
    obtain ⟨y, hyi, hy0⟩ := Set.not_subset.mp hnot_sub_i0
    obtain ⟨x, hx0, hxi⟩ := hAdj i hi
    have hdisj_y : Disjoint I0.carrier (ClosedArc.singleton y).carrier := by
      rw [ClosedArc.carrier_singleton, Set.disjoint_singleton_right]
      simpa [hI0] using hy0
    have hxI0 : x ∈ I0.carrier := by simpa [hI0] using hx0
    have hmeet0 : ((X i).carrier ∩ I0.carrier).Nonempty := ⟨x, hxi, hxI0⟩
    have hmeety : ((X i).carrier ∩ (ClosedArc.singleton y).carrier).Nonempty :=
      ⟨y, hyi, by simp⟩
    exact CircularArc.endpoint_mem_of_inter_disjoint hdisj_y hmeet0 hmeety
  -- By pigeonhole among the 3 leaves `{1, 2, 3}` and the 2 endpoints of `I0`, two distinct leaves
  -- share an endpoint of `I0`, contradicting pairwise disjointness.
  rcases hleaf_ep 1 (by decide) with h1 | h1 <;>
    rcases hleaf_ep 2 (by decide) with h2 | h2 <;>
    rcases hleaf_ep 3 (by decide) with h3 | h3
  · exact (hDisj 1 2 (by decide) (by decide) (by decide)).notMem_of_mem_left h1 h2
  · exact (hDisj 1 2 (by decide) (by decide) (by decide)).notMem_of_mem_left h1 h2
  · exact (hDisj 1 3 (by decide) (by decide) (by decide)).notMem_of_mem_left h1 h3
  · exact (hDisj 2 3 (by decide) (by decide) (by decide)).notMem_of_mem_left h2 h3
  · exact (hDisj 2 3 (by decide) (by decide) (by decide)).notMem_of_mem_left h2 h3
  · exact (hDisj 1 3 (by decide) (by decide) (by decide)).notMem_of_mem_left h1 h3
  · exact (hDisj 1 2 (by decide) (by decide) (by decide)).notMem_of_mem_left h1 h2
  · exact (hDisj 1 2 (by decide) (by decide) (by decide)).notMem_of_mem_left h1 h2

end Witnesses

end SimpleGraph
