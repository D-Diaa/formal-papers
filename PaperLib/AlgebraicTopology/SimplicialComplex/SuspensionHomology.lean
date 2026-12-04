/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedHomology

/-!
# Simplicial Suspension and the Simplicial Suspension Isomorphism

This module constructs the simplicial suspension `K.suspension` on `AbstractSimplicialComplex` and
establishes the simplicial suspension isomorphism in canonical reduced simplicial homology and
`ℤ`-indexed augmented simplicial homology over an arbitrary ring `R`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `AbstractSimplicialComplex.suspension`: simplicial suspension `ΣK` of an abstract simplicial
  complex `K` on `Bool ⊕ ι`.

## Main results

- `AbstractSimplicialComplex.suspension_def`,
  `AbstractSimplicialComplex.suspension_toPreAbstractSimplicialComplex`,
  `AbstractSimplicialComplex.mem_suspension_iff`: definitional equation and face membership
  characterization for `AbstractSimplicialComplex.suspension`.
- `AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_suspension_zero`: vanishing
  of degree-`0` canonical reduced simplicial homology for the suspension of a nonempty complex.
- `AbstractSimplicialComplex.reducedSimplicialHomologySuspensionSucc`: canonical simplicial
  suspension isomorphism `H̃_{k+1}(ΣK; R) ≃ₗ[R] H̃_k(K; R)` for all `k : ℕ`.
- `AbstractSimplicialComplex.augmentedSimplicialHomologySuspensionEquiv`: `ℤ`-indexed augmented
  simplicial suspension isomorphism `H̃_k(ΣK; R) ≃ₗ[R] H̃_{k-1}(K; R)` for nonempty `ι` and
  all `k : ℕ`.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2002, Section 2.2,
  `ISBN 0-521-79540-0`.
- J. R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018, Section 25,
  `doi:10.1201/9780429493911`.
- E. H. Spanier, *Algebraic Topology*, Springer-Verlag, New York, 1981,
  `doi:10.1007/978-1-4684-9322-1`.
- D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-71962-5`.
- S. Eilenberg and N. E. Steenrod, *Foundations of Algebraic Topology*, Princeton University Press,
  1952, `doi:10.1515/9781400877492`.

## Tags

simplicial complex, simplicial suspension, suspension isomorphism, reduced simplicial homology,
augmented simplicial homology
-/

public section

noncomputable section

universe u v

namespace AbstractSimplicialComplex

/-! ### 1. Simplicial suspension on `AbstractSimplicialComplex` -/

section Suspension
variable {ι : Type*}

/-- The simplicial suspension `ΣK` of an abstract simplicial complex `K` on `Bool ⊕ ι`. -/
@[expose] def suspension (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex (Bool ⊕ ι) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Bool ⊕ ι)
    K.toPreAbstractSimplicialComplex.suspension fun v ↦ by
      change ({v} : Finset (Bool ⊕ ι)) ∈ K.toPreAbstractSimplicialComplex.suspension
      rw [PreAbstractSimplicialComplex.mem_suspension_iff]
      cases v with
      | inl b =>
        refine ⟨Finset.singleton_nonempty _, fun h ↦ ?_, Or.inl (by ext x; simp)⟩
        have hm : (!b) ∈ ({false, true} : Finset Bool) := by cases b <;> simp
        rw [← h, Finset.mem_toLeft, Finset.mem_singleton] at hm
        cases b <;> simp at hm
      | inr x =>
        refine ⟨Finset.singleton_nonempty _, fun h ↦ ?_, Or.inr ?_⟩
        · have hm : false ∈ ({false, true} : Finset Bool) := by simp
          rw [← h, Finset.mem_toLeft, Finset.mem_singleton] at hm
          simp at hm
        · have hEq : ({Sum.inr (α := Bool) x} : Finset (Bool ⊕ ι)).toRight = {x} := by
            ext y; simp [Finset.mem_toRight]
          rw [hEq]
          exact K.singleton_mem x

/-- Definitional equation for `AbstractSimplicialComplex.suspension`. -/
theorem suspension_def (K : AbstractSimplicialComplex ι) :
    K.suspension.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.suspension K.toPreAbstractSimplicialComplex := by ext σ; rfl

/-- Forgetting singleton witnesses from `K.suspension` recovers the precomplex suspension. -/
@[simp] theorem suspension_toPreAbstractSimplicialComplex (K : AbstractSimplicialComplex ι) :
    K.suspension.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.suspension K.toPreAbstractSimplicialComplex := by ext σ; rfl

/-- Face membership characterization for `AbstractSimplicialComplex.suspension`. -/
@[simp, grind =] theorem mem_suspension_iff {K : AbstractSimplicialComplex ι}
    {σ : Finset (Bool ⊕ ι)} :
    σ ∈ K.suspension ↔
      σ.Nonempty ∧ σ.toLeft ≠ {false, true} ∧ (σ.toRight = ∅ ∨ σ.toRight ∈ K) := by
  rw [← mem_toPreAbstractSimplicialComplex, suspension_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.mem_suspension_iff

end Suspension

/-! ### 2. Simplicial suspension isomorphism -/

section SuspensionIsomorphism

@[instance_reducible]
private def suspensionLinearOrder {ι : Type*} (oι : LinearOrder ι) : LinearOrder (Bool ⊕ ι) :=
  @LinearOrder.lift' (Bool ⊕ ι) (Bool ⊕ₗ ι) (@Sum.Lex.linearOrder Bool ι inferInstance oι)
    (@toLex (Bool ⊕ ι)) toLex.injective

private abbrev suspBoundary {ι : Type u} (oι : LinearOrder ι)
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :=
  @TauCeti.OrderedSimplicialChain.boundary (Bool ⊕ ι) (suspensionLinearOrder oι) K.suspension R _ n

section
variable {ι : Type u} {K : AbstractSimplicialComplex ι}

private def inrCell {n : ℕ} (d : RealizationCell K n) : RealizationCell K.suspension n :=
  ⟨⟨(∅ : Finset Bool).disjSum d.1.1, by
    rw [mem_suspension_iff, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces d.1.2).1
    exact ⟨⟨Sum.inr x, Finset.inr_mem_disjSum.mpr hx⟩, by decide, Or.inr d.1.2⟩⟩,
    by rw [Finset.card_disjSum, Finset.card_empty, zero_add, d.2]⟩

private def poleConeCell (b : Bool) {n : ℕ} (d : RealizationCell K n) :
    RealizationCell K.suspension (n + 1) :=
  ⟨⟨({b} : Finset Bool).disjSum d.1.1, by
    rw [mem_suspension_iff, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    exact ⟨⟨Sum.inl b, Finset.inl_mem_disjSum.mpr (Finset.mem_singleton_self b)⟩,
      by cases b <;> decide, Or.inr d.1.2⟩⟩,
    by rw [Finset.card_disjSum, Finset.card_singleton, d.2, add_comm]⟩

private def toRightCell {n m : ℕ} (c : RealizationCell K.suspension n)
    (hcard : c.1.1.toRight.card = m + 1) : RealizationCell K m :=
  ⟨⟨c.1.1.toRight, by
    obtain ⟨-, -, hright⟩ := mem_suspension_iff.mp c.1.2
    exact hright.resolve_left fun h0 ↦ by rw [h0, Finset.card_empty] at hcard; omega⟩, hcard⟩

private def cellOfToLeftEmpty {n : ℕ} (c : RealizationCell K.suspension n)
    (h : c.1.1.toLeft = ∅) : RealizationCell K n :=
  toRightCell c <| by
    have hs := Finset.card_disjSum c.1.1.toLeft c.1.1.toRight
    rw [Finset.toLeft_disjSum_toRight, h, Finset.card_empty, zero_add, c.2] at hs
    exact hs.symm

private def cellOfToLeftEq {b : Bool} {k : ℕ} (c : RealizationCell K.suspension (k + 1))
    (h : c.1.1.toLeft = {b}) : RealizationCell K k :=
  toRightCell c <| by
    have hs := Finset.card_disjSum c.1.1.toLeft c.1.1.toRight
    rw [Finset.toLeft_disjSum_toRight, h, Finset.card_singleton, c.2] at hs
    omega

private theorem toLeft_eq_cases {n : ℕ} (c : RealizationCell K.suspension n) :
    c.1.1.toLeft = ∅ ∨ c.1.1.toLeft = {false} ∨ c.1.1.toLeft = {true} := by
  obtain ⟨-, hleft, -⟩ := mem_suspension_iff.mp c.1.2
  exact (by decide : ∀ s : Finset Bool, s ≠ {false, true} →
    s = ∅ ∨ s = {false} ∨ s = {true}) c.1.1.toLeft hleft

end

private theorem vertexEmbedding_eq_of_strictMono {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (c : RealizationCell K n)
    {g : Fin (n + 1) → ι} (hg : StrictMono g)
    (hr : ∀ y, y ∈ c.1.1 ↔ ∃ i, g i = y) :
    ⇑c.vertexEmbedding = g := by
  refine (c.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT hg).mp (Set.ext fun y ↦ ?_)
  have hmem : y ∈ Set.range c.vertexEmbedding ↔ y ∈ c.1.1 := by
    rw [← c.image_vertexEmbedding, Finset.mem_image]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  exact hmem.trans (hr y)

private theorem vertexEmbedding_inrCell {ι : Type u} [oι : LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (d : RealizationCell K n) :
    ⇑(@RealizationCell.vertexEmbedding (Bool ⊕ ι) (suspensionLinearOrder oι) K.suspension n
        (inrCell d)) = Sum.inr ∘ d.vertexEmbedding := by
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  refine vertexEmbedding_eq_of_strictMono (inrCell d) (fun i j hij ↦ by
    change @LT.lt (Bool ⊕ₗ ι) _ (toLex (Sum.inr (d.vertexEmbedding i)))
      (toLex (Sum.inr (d.vertexEmbedding j)))
    exact Sum.Lex.inr_lt_inr_iff.mpr (d.strictMono_vertexEmbedding hij)) fun y ↦ ?_
  change y ∈ (∅ : Finset Bool).disjSum d.1.1 ↔ ∃ i, Sum.inr (d.vertexEmbedding i) = y
  rcases y with b | x
  · simp
  · rw [Finset.inr_mem_disjSum, ← d.image_vertexEmbedding, Finset.mem_image]
    simp

private theorem face_inrCell {ι : Type u} [oι : LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (d : RealizationCell K (n + 1)) (j : Fin (n + 2)) :
    @RealizationCell.face (Bool ⊕ ι) (suspensionLinearOrder oι) K.suspension n (inrCell d) j =
      inrCell (d.face j) := by
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  apply RealizationCell.ext
  rw [RealizationCell.face_val, congrFun (vertexEmbedding_inrCell d) j]
  ext (b | x) <;> simp [inrCell, RealizationCell.face_val, Finset.mem_erase, Sum.inr.injEq]

private theorem vertexEmbedding_poleConeCell {ι : Type u} [oι : LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (b : Bool) {n : ℕ} (d : RealizationCell K n) :
    ⇑(@RealizationCell.vertexEmbedding (Bool ⊕ ι) (suspensionLinearOrder oι) K.suspension (n + 1)
        (poleConeCell b d)) = Fin.cons (Sum.inl b) (Sum.inr ∘ d.vertexEmbedding) := by
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  refine vertexEmbedding_eq_of_strictMono (poleConeCell b d)
    ((@Fin.strictMono_iff_lt_succ (n + 1) (Bool ⊕ ι) (suspensionLinearOrder oι).toPreorder
        (Fin.cons (Sum.inl b) (Sum.inr ∘ d.vertexEmbedding))).mpr fun i ↦ by
      induction i using Fin.cases with
      | zero =>
        change @LT.lt (Bool ⊕ₗ ι) _ (toLex (Sum.inl b)) (toLex (Sum.inr (d.vertexEmbedding 0)))
        exact Sum.Lex.inl_lt_inr b (d.vertexEmbedding 0)
      | succ i =>
        change @LT.lt (Bool ⊕ₗ ι) _ (toLex (Sum.inr (d.vertexEmbedding i.castSucc)))
          (toLex (Sum.inr (d.vertexEmbedding i.succ)))
        exact Sum.Lex.inr_lt_inr_iff.mpr (d.strictMono_vertexEmbedding i.castSucc_lt_succ))
    fun y ↦ ?_
  change y ∈ ({b} : Finset Bool).disjSum d.1.1 ↔
    ∃ i, (Fin.cons (Sum.inl b) (Sum.inr ∘ d.vertexEmbedding) : Fin (n + 2) → Bool ⊕ ι) i = y
  rcases y with c | x
  · rw [Finset.inl_mem_disjSum, Finset.mem_singleton]
    exact ⟨fun hc ↦ ⟨0, by simp [hc]⟩, fun ⟨i, hi⟩ ↦ by
      induction i using Fin.cases with
      | zero => exact (by simpa using hi : b = c).symm
      | succ _ => simp at hi⟩
  · rw [Finset.inr_mem_disjSum, ← d.image_vertexEmbedding, Finset.mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact ⟨j.succ, by simp⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero => simp at hi
      | succ j => exact ⟨j, Finset.mem_univ j, by simpa using hi⟩

private theorem face_poleConeCell_zero {ι : Type u} [oι : LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (b : Bool) {n : ℕ} (d : RealizationCell K n) :
    @RealizationCell.face (Bool ⊕ ι) (suspensionLinearOrder oι) K.suspension n
        (poleConeCell b d) 0 = inrCell d := by
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  apply RealizationCell.ext
  rw [RealizationCell.face_val, congrFun (vertexEmbedding_poleConeCell b d) 0, Fin.cons_zero]
  ext (c | x) <;> simp [poleConeCell, inrCell]

private theorem face_poleConeCell_succ_zero {ι : Type u} [oι : LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (b : Bool) (d : RealizationCell K 0) :
    @RealizationCell.face (Bool ⊕ ι) (suspensionLinearOrder oι) K.suspension 0
        (poleConeCell b d) 1 = RealizationCell.vertex K.suspension (Sum.inl b) := by
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  apply RealizationCell.ext
  rw [RealizationCell.face_val, congrFun (vertexEmbedding_poleConeCell b d) 1,
    RealizationCell.vertex_val]
  have hd : d.1.1 = {d.vertexEmbedding 0} := by
    have h := congrArg (fun c ↦ c.1.1) d.eq_vertex
    rwa [RealizationCell.vertex_val] at h
  ext (c | x) <;> simp [poleConeCell, hd]

private theorem face_poleConeCell_succ_succ {ι : Type u} [oι : LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (b : Bool) {m : ℕ} (d : RealizationCell K (m + 1))
    (j : Fin (m + 2)) :
    @RealizationCell.face (Bool ⊕ ι) (suspensionLinearOrder oι) K.suspension (m + 1)
        (poleConeCell b d) j.succ = poleConeCell b (d.face j) := by
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  apply RealizationCell.ext
  rw [RealizationCell.face_val, congrFun (vertexEmbedding_poleConeCell b d) j.succ, Fin.cons_succ]
  ext (c | x) <;> simp [poleConeCell, RealizationCell.face_val, Finset.mem_erase, Sum.inr.injEq]

section
variable {ι : Type u} {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R]

private def poleConeOp (b : Bool) (n : ℕ) :
    TauCeti.OrderedSimplicialChain K R n →ₗ[R]
      TauCeti.OrderedSimplicialChain K.suspension R (n + 1) :=
  Finsupp.linearCombination R fun d ↦ Finsupp.single (poleConeCell b d) 1

private def inrOp (n : ℕ) :
    TauCeti.OrderedSimplicialChain K R n →ₗ[R] TauCeti.OrderedSimplicialChain K.suspension R n :=
  Finsupp.linearCombination R fun d ↦ Finsupp.single (inrCell d) 1

private def projPoleOp (b : Bool) (k : ℕ) :
    TauCeti.OrderedSimplicialChain K.suspension R (k + 1) →ₗ[R]
      TauCeti.OrderedSimplicialChain K R k :=
  Finsupp.linearCombination R fun c : RealizationCell K.suspension (k + 1) ↦
    if h : c.1.1.toLeft = {b} then Finsupp.single (cellOfToLeftEq c h) 1 else 0

private def projInrOp (n : ℕ) :
    TauCeti.OrderedSimplicialChain K.suspension R n →ₗ[R] TauCeti.OrderedSimplicialChain K R n :=
  Finsupp.linearCombination R fun c : RealizationCell K.suspension n ↦
    if h : c.1.1.toLeft = ∅ then Finsupp.single (cellOfToLeftEmpty c h) 1 else 0

private theorem projPoleOp_poleConeOp (b₁ b₂ : Bool) (k : ℕ)
    (z : TauCeti.OrderedSimplicialChain K R k) :
    projPoleOp R b₁ k (poleConeOp R b₂ k z) = if b₁ = b₂ then z else 0 := by
  by_cases hb : b₁ = b₂
  · subst hb
    have hl : (projPoleOp (K := K) R b₁ k).comp (poleConeOp (K := K) R b₁ k) = LinearMap.id := by
      refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
      have ht : (poleConeCell b₁ d).1.1.toLeft = {b₁} := Finset.toLeft_disjSum
      have hc : cellOfToLeftEq (poleConeCell b₁ d) ht = d :=
        RealizationCell.ext Finset.toRight_disjSum
      simp [projPoleOp, poleConeOp, ht, hc]
    simpa using LinearMap.congr_fun hl z
  · have hl : (projPoleOp (K := K) R b₁ k).comp (poleConeOp (K := K) R b₂ k) = 0 := by
      refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
      have hn : (poleConeCell b₂ d).1.1.toLeft ≠ {b₁} := by
        change (({b₂} : Finset Bool).disjSum d.1.1).toLeft ≠ {b₁}
        rw [Finset.toLeft_disjSum]
        exact fun h ↦ hb (Finset.singleton_injective h).symm
      simp [projPoleOp, poleConeOp, hn]
    simpa [hb] using LinearMap.congr_fun hl z

private theorem projPoleOp_inrOp (b : Bool) (k : ℕ)
    (z : TauCeti.OrderedSimplicialChain K R (k + 1)) :
    projPoleOp R b k (inrOp R (k + 1) z) = 0 := by
  have hl : (projPoleOp (K := K) R b k).comp (inrOp (K := K) R (k + 1)) = 0 := by
    refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
    have hn : (inrCell d).1.1.toLeft ≠ {b} := by
      change ((∅ : Finset Bool).disjSum d.1.1).toLeft ≠ {b}
      rw [Finset.toLeft_disjSum]
      exact (Finset.singleton_ne_empty b).symm
    simp [projPoleOp, inrOp, hn]
  exact LinearMap.congr_fun hl z

private theorem projInrOp_inrOp (n : ℕ) (z : TauCeti.OrderedSimplicialChain K R n) :
    projInrOp R n (inrOp R n z) = z := by
  have hl : (projInrOp (K := K) R n).comp (inrOp (K := K) R n) = LinearMap.id := by
    refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
    have ht : (inrCell d).1.1.toLeft = ∅ := Finset.toLeft_disjSum
    have hc : cellOfToLeftEmpty (inrCell d) ht = d := RealizationCell.ext Finset.toRight_disjSum
    simp [projInrOp, inrOp, ht, hc]
  exact LinearMap.congr_fun hl z

private theorem projInrOp_poleConeOp (b : Bool) (k : ℕ)
    (z : TauCeti.OrderedSimplicialChain K R k) :
    projInrOp R (k + 1) (poleConeOp R b k z) = 0 := by
  have hl : (projInrOp (K := K) R (k + 1)).comp (poleConeOp (K := K) R b k) = 0 := by
    refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
    have hn : (poleConeCell b d).1.1.toLeft ≠ ∅ := by
      change (({b} : Finset Bool).disjSum d.1.1).toLeft ≠ ∅
      rw [Finset.toLeft_disjSum]
      exact Finset.singleton_ne_empty b
    simp [projInrOp, poleConeOp, hn]
  exact LinearMap.congr_fun hl z

private theorem chain_decomp_suspension (k : ℕ)
    (w : TauCeti.OrderedSimplicialChain K.suspension R (k + 1)) :
    w = poleConeOp R false k (projPoleOp R false k w) +
      poleConeOp R true k (projPoleOp R true k w) + inrOp R (k + 1) (projInrOp R (k + 1) w) := by
  have hl : (LinearMap.id : TauCeti.OrderedSimplicialChain K.suspension R (k + 1) →ₗ[R] _) =
      (poleConeOp R false k).comp (projPoleOp R false k) +
        (poleConeOp R true k).comp (projPoleOp R true k) +
        (inrOp R (k + 1)).comp (projInrOp R (k + 1)) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
    rcases toLeft_eq_cases c with h0 | hF | hT
    · have hc : inrCell (cellOfToLeftEmpty c h0) = c := RealizationCell.ext (by
        change (∅ : Finset Bool).disjSum c.1.1.toRight = c.1.1
        rw [← h0, Finset.toLeft_disjSum_toRight])
      simp [projPoleOp, projInrOp, h0, inrOp, hc]
    · have hc : poleConeCell false (cellOfToLeftEq c hF) = c := RealizationCell.ext (by
        change ({false} : Finset Bool).disjSum c.1.1.toRight = c.1.1
        rw [← hF, Finset.toLeft_disjSum_toRight])
      simp [projPoleOp, projInrOp, hF, poleConeOp, hc]
    · have hc : poleConeCell true (cellOfToLeftEq c hT) = c := RealizationCell.ext (by
        change ({true} : Finset Bool).disjSum c.1.1.toRight = c.1.1
        rw [← hT, Finset.toLeft_disjSum_toRight])
      simp [projPoleOp, projInrOp, hT, poleConeOp, hc]
  exact LinearMap.congr_fun hl w

private def suspChainMap (k : ℕ) : TauCeti.OrderedSimplicialChain K R k →ₗ[R]
    TauCeti.OrderedSimplicialChain K.suspension R (k + 1) :=
  poleConeOp R false k - poleConeOp R true k

end

section
variable {ι : Type u} [oι : LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (R : Type v) [Ring R]

private theorem boundary_inrOp (n : ℕ) (z : TauCeti.OrderedSimplicialChain K R (n + 1)) :
    suspBoundary oι K R n (inrOp R (n + 1) z) =
      inrOp R n (TauCeti.OrderedSimplicialChain.boundary R n z) := by
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  have hl : (suspBoundary oι K R n).comp (inrOp (K := K) R (n + 1)) =
      (inrOp (K := K) R n).comp (TauCeti.OrderedSimplicialChain.boundary (K := K) R n) := by
    refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, inrOp,
      Finsupp.linearCombination_single, one_smul, TauCeti.OrderedSimplicialChain.boundary_single,
      map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [face_inrCell, map_smul, Finsupp.linearCombination_single]
    simp [Finsupp.smul_single]
  exact LinearMap.congr_fun hl z

private theorem boundary_poleConeOp_zero (b : Bool) (z : TauCeti.OrderedSimplicialChain K R 0) :
    suspBoundary oι K R 0 (poleConeOp R b 0 z) =
      inrOp R 0 z - K.orderedAugmentation R z •
        Finsupp.single (RealizationCell.vertex K.suspension (Sum.inl b)) 1 := by
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  have hl : (suspBoundary oι K R 0).comp (poleConeOp (K := K) R b 0) = inrOp (K := K) R 0 -
      (LinearMap.toSpanSingleton R (TauCeti.OrderedSimplicialChain K.suspension R 0)
        (Finsupp.single (RealizationCell.vertex K.suspension (Sum.inl b)) 1)).comp
          (K.orderedAugmentation R) := by
    refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.lsingle_apply,
      LinearMap.toSpanSingleton_apply, orderedAugmentation_single, one_smul,
      poleConeOp, inrOp, Finsupp.linearCombination_single]
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, Fin.val_zero, pow_zero,
      one_smul, Fin.val_one, pow_one, face_poleConeCell_zero, face_poleConeCell_succ_zero]
    simp [sub_eq_add_neg]
  exact LinearMap.congr_fun hl z

private theorem boundary_poleConeOp_succ (b : Bool) (m : ℕ)
    (z : TauCeti.OrderedSimplicialChain K R (m + 1)) :
    suspBoundary oι K R (m + 1) (poleConeOp R b (m + 1) z) =
      inrOp R (m + 1) z - poleConeOp R b m (TauCeti.OrderedSimplicialChain.boundary R m z) := by
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  have hl : (suspBoundary oι K R (m + 1)).comp (poleConeOp (K := K) R b (m + 1)) =
      inrOp (K := K) R (m + 1) - (poleConeOp (K := K) R b m).comp
        (TauCeti.OrderedSimplicialChain.boundary (K := K) R m) := by
    refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.lsingle_apply,
      poleConeOp, inrOp, Finsupp.linearCombination_single, one_smul]
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
      one_smul, face_poleConeCell_zero, TauCeti.OrderedSimplicialChain.boundary_single, map_sum,
      sub_eq_add_neg, add_left_cancel_iff, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.val_succ, face_poleConeCell_succ_succ, map_smul, Finsupp.linearCombination_single,
      pow_succ', neg_one_mul, neg_smul]
    simp [Finsupp.smul_single]
  exact LinearMap.congr_fun hl z

private theorem projInrOp_boundary_zero (w : TauCeti.OrderedSimplicialChain K.suspension R 1) :
    projInrOp R 0 (suspBoundary oι K R 0 w) =
      projPoleOp R false 0 w + projPoleOp R true 0 w +
        TauCeti.OrderedSimplicialChain.boundary R 0 (projInrOp R 1 w) := by
  conv_lhs => rw [chain_decomp_suspension R 0 w]
  simp only [map_add, boundary_poleConeOp_zero K R false, boundary_poleConeOp_zero K R true,
    boundary_inrOp K R 0, map_sub, map_smul, projInrOp_inrOp]
  have hv_empty : ∀ b : Bool,
      projInrOp R 0 (Finsupp.single (RealizationCell.vertex K.suspension (Sum.inl b)) 1) = 0 :=
    fun b ↦ by
      have hnot : (RealizationCell.vertex K.suspension (Sum.inl b)).1.1.toLeft ≠ ∅ := by
        rw [RealizationCell.vertex_val]
        intro h
        have hm : b ∈ ({Sum.inl (β := ι) b} : Finset (Bool ⊕ ι)).toLeft := by
          rw [Finset.mem_toLeft, Finset.mem_singleton]
        rw [h] at hm
        simp at hm
      simp only [projInrOp, Finsupp.linearCombination_single]
      split_ifs with h
      · exact absurd h hnot
      · simp
  rw [hv_empty false, hv_empty true, smul_zero, smul_zero, sub_zero, sub_zero]

private theorem augmentation_projPoleOp_zero (b : Bool)
    (w : TauCeti.OrderedSimplicialChain K.suspension R 1) (hw : suspBoundary oι K R 0 w = 0) :
    K.orderedAugmentation R (projPoleOp R b 0 w) = 0 := by
  have hev := congrArg (fun f : TauCeti.OrderedSimplicialChain K.suspension R 0 ↦
      f (RealizationCell.vertex K.suspension (Sum.inl b))) hw
  conv_lhs at hev => rw [chain_decomp_suspension R 0 w]
  simp only [map_add, boundary_poleConeOp_zero K R false, boundary_poleConeOp_zero K R true,
    boundary_inrOp K R 0] at hev
  have hinr0 : ∀ z : TauCeti.OrderedSimplicialChain K R 0,
      inrOp R 0 z (RealizationCell.vertex K.suspension (Sum.inl b)) = 0 := fun z ↦ by
    induction z using Finsupp.induction with
    | zero => simp
    | single_add d _ z _ _ ih =>
      rw [map_add, Finsupp.add_apply, ih, add_zero]
      have hne : inrCell d ≠ RealizationCell.vertex K.suspension (Sum.inl b) := fun h ↦ by
        have ht := congrArg (fun c : RealizationCell K.suspension 0 ↦ c.1.1.toLeft) h
        change ((∅ : Finset Bool).disjSum d.1.1).toLeft = _ at ht
        rw [Finset.toLeft_disjSum, RealizationCell.vertex_val] at ht
        have hm : b ∈ (∅ : Finset Bool) := by rw [ht, Finset.mem_toLeft, Finset.mem_singleton]
        simp at hm
      simp [inrOp, hne]
  have hvne : ∀ b' : Bool, b' ≠ b →
      Finsupp.single (RealizationCell.vertex K.suspension (Sum.inl b')) (1 : R)
        (RealizationCell.vertex K.suspension (Sum.inl b)) = 0 := fun b' hne ↦ by
    have hne' : RealizationCell.vertex K.suspension (Sum.inl b') ≠
        RealizationCell.vertex K.suspension (Sum.inl b) := fun h ↦ by
      have ht := congrArg (fun c : RealizationCell K.suspension 0 ↦ c.1.1) h
      simp only [RealizationCell.vertex_val, Finset.singleton_inj, Sum.inl.injEq] at ht
      exact hne ht
    simp [hne']
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    hinr0, zero_sub, Finsupp.zero_apply] at hev
  cases b
  · simp only [hvne true (by decide), mul_zero, neg_zero, add_zero, Finsupp.single_eq_same,
      mul_one, neg_eq_zero] at hev
    exact hev
  · simp only [hvne false (by decide), mul_zero, neg_zero, zero_add, Finsupp.single_eq_same,
      mul_one, add_zero, neg_eq_zero] at hev
    exact hev

private theorem projPoleOp_boundary_succ (b : Bool) (k : ℕ)
    (y : TauCeti.OrderedSimplicialChain K.suspension R (k + 2)) :
    projPoleOp R b k (suspBoundary oι K R (k + 1) y) =
      -TauCeti.OrderedSimplicialChain.boundary R k (projPoleOp R b (k + 1) y) := by
  conv_lhs => rw [chain_decomp_suspension R (k + 1) y]
  simp only [map_add, boundary_poleConeOp_succ K R false k, boundary_poleConeOp_succ K R true k,
    boundary_inrOp K R (k + 1), map_sub, projPoleOp_inrOp, projPoleOp_poleConeOp]
  cases b <;> simp

private theorem projInrOp_boundary_succ (m : ℕ)
    (w : TauCeti.OrderedSimplicialChain K.suspension R (m + 2)) :
    projInrOp R (m + 1) (suspBoundary oι K R (m + 1) w) =
      projPoleOp R false (m + 1) w + projPoleOp R true (m + 1) w +
        TauCeti.OrderedSimplicialChain.boundary R (m + 1) (projInrOp R (m + 2) w) := by
  conv_lhs => rw [chain_decomp_suspension R (m + 1) w]
  simp only [map_add, boundary_poleConeOp_succ K R false m, boundary_poleConeOp_succ K R true m,
    boundary_inrOp K R (m + 1), map_sub, projInrOp_inrOp, projInrOp_poleConeOp, sub_zero]

private theorem boundary_suspChainMap_zero (z : TauCeti.OrderedSimplicialChain K R 0) :
    suspBoundary oι K R 0 (suspChainMap R 0 z) =
      K.orderedAugmentation R z •
        (Finsupp.single (RealizationCell.vertex K.suspension (Sum.inl true)) 1 -
          Finsupp.single (RealizationCell.vertex K.suspension (Sum.inl false)) 1) := by
  rw [suspChainMap, LinearMap.sub_apply, map_sub, boundary_poleConeOp_zero K R false,
    boundary_poleConeOp_zero K R true, smul_sub]
  abel

private theorem boundary_suspChainMap_succ (m : ℕ)
    (z : TauCeti.OrderedSimplicialChain K R (m + 1)) :
    suspBoundary oι K R (m + 1) (suspChainMap R (m + 1) z) =
      -suspChainMap R m (TauCeti.OrderedSimplicialChain.boundary R m z) := by
  rw [suspChainMap, suspChainMap, LinearMap.sub_apply, LinearMap.sub_apply, map_sub,
    boundary_poleConeOp_succ K R false m, boundary_poleConeOp_succ K R true m]
  abel

private def suspensionEquivAux (k : ℕ) {Target : Type (max u v)} [AddCommGroup Target]
    [Module R Target] (dK : TauCeti.OrderedSimplicialChain K R k →ₗ[R] Target)
    (hpk : ∀ w, suspBoundary oι K R k w = 0 → dK (projPoleOp R false k w) = 0)
    (hsk : ∀ z, dK z = 0 → suspBoundary oι K R k (suspChainMap R k z) = 0)
    (hsi : ∀ w, suspBoundary oι K R k w = 0 →
      projPoleOp R false k w + projPoleOp R true k w =
        -TauCeti.OrderedSimplicialChain.boundary R k (projInrOp R (k + 1) w)) :
    let _ : AddCommGroup (LinearMap.ker dK) := Submodule.addCommGroup dK.ker
    let _ : Module R (LinearMap.ker dK) := Submodule.module dK.ker
    @SimplicialHomology (Bool ⊕ ι) (suspensionLinearOrder oι) K.suspension R _ (k + 1) ≃ₗ[R]
      (LinearMap.ker dK ⧸
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R k)).comap
          (LinearMap.ker dK).subtype) :=
  -- Step 1: Restrict `projPoleOp` and `suspChainMap` to cycle submodules.
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  let toC : LinearMap.ker (K.suspension.orderedOutBoundary R (k + 1)) →ₗ[R] LinearMap.ker dK :=
    { toFun := fun w ↦ ⟨projPoleOp R false k w.1,
        LinearMap.mem_ker.mpr (hpk w.1 (LinearMap.mem_ker.mp w.2))⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let invC : LinearMap.ker dK →ₗ[R] LinearMap.ker (K.suspension.orderedOutBoundary R (k + 1)) :=
    { toFun := fun z ↦ ⟨suspChainMap R k z.1,
        LinearMap.mem_ker.mpr (hsk z.1 (LinearMap.mem_ker.mp z.2))⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  -- Step 2: Descend both maps to homology quotients along `projPoleOp_boundary_succ` and
  -- `boundary_suspChainMap_succ`.
  let toFun := Submodule.mapQ _ _ toC (by
    rintro ⟨w, _⟩ ⟨y, hy⟩
    refine ⟨-projPoleOp R false (k + 1) y, ?_⟩
    have hy' : suspBoundary oι K R (k + 1) y = w := hy
    change TauCeti.OrderedSimplicialChain.boundary R k (-projPoleOp R false (k + 1) y) =
      projPoleOp R false k w
    rw [map_neg, ← projPoleOp_boundary_succ K R false k y, hy'])
  let invFun := Submodule.mapQ _ _ invC (by
    rintro ⟨z, _⟩ ⟨y, hy⟩
    refine ⟨-suspChainMap R (k + 1) y, ?_⟩
    have hy' : TauCeti.OrderedSimplicialChain.boundary (K := K) R k y = z := hy
    change suspBoundary oι K R (k + 1) (-suspChainMap R (k + 1) y) = suspChainMap R k z
    rw [map_neg, boundary_suspChainMap_succ K R k y, neg_neg, hy'])
  -- Step 3: Verify left and right inverses via `projPoleOp_poleConeOp` and the cone chain
  -- homotopy on `K.suspension`.
  LinearEquiv.ofLinearMap toFun invFun
    (by
      refine LinearMap.ext fun z ↦ ?_
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change projPoleOp R false k (suspChainMap R k z.1) = z.1
      rw [suspChainMap, LinearMap.sub_apply, map_sub, projPoleOp_poleConeOp, projPoleOp_poleConeOp]
      simp)
    (by
      refine LinearMap.ext fun w ↦ ?_
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← sub_eq_zero]
      simp only [invFun, toFun, Submodule.mapQ_apply, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨-poleConeOp R true (k + 1) (projInrOp R (k + 1) w.1), ?_⟩
      change suspBoundary oι K R (k + 1) (-poleConeOp R true (k + 1) (projInrOp R (k + 1) w.1)) =
        suspChainMap R k (projPoleOp R false k w.1) - w.1
      rw [map_neg, boundary_poleConeOp_succ K R true k,
        ← neg_neg (TauCeti.OrderedSimplicialChain.boundary R k (projInrOp R (k + 1) w.1)),
        ← hsi w.1 (LinearMap.mem_ker.mp w.2), map_neg, map_add, sub_neg_eq_add]
      conv_rhs => enter [2]; rw [chain_decomp_suspension R k w.1]
      rw [suspChainMap, LinearMap.sub_apply]
      abel)

private def suspensionHomologyEquivOrdered (k : ℕ) :
    @PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology (Bool ⊕ ι)
        (suspensionLinearOrder oι) K.suspension R _ (k + 1) ≃ₗ[R]
      PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R k :=
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  (K.suspension.reducedSimplicialHomologySuccEquiv R k).trans
    (match k with
    | 0 =>
      ((suspensionEquivAux K R 0
        ((ULift.moduleEquiv (R := R) (M := R)).symm.toLinearMap.comp (K.orderedAugmentation R))
        (fun w hw ↦ by ext; exact augmentation_projPoleOp_zero K R false w hw)
        (fun z hz ↦ by
          have hz0 : K.orderedAugmentation R z = 0 := by simpa using congrArg ULift.down hz
          rw [boundary_suspChainMap_zero K R z, hz0, zero_smul])
        (fun w hw ↦ by
          have hp := projInrOp_boundary_zero K R w
          rw [hw, map_zero] at hp
          exact eq_neg_of_add_eq_zero_left hp.symm)).trans
        (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (by ext z; simp [LinearMap.mem_ker]))
          (by ext ⟨z, hz⟩; simp))).trans (K.reducedSimplicialHomologyZeroEquivAugQuot R).symm
    | m + 1 =>
      (suspensionEquivAux K R (m + 1) (K.orderedOutBoundary R (m + 1))
        (fun w hw ↦ by
          have hp := projPoleOp_boundary_succ K R false m w
          rw [hw, map_zero] at hp
          rw [orderedOutBoundary_succ]
          exact neg_eq_zero.mp hp.symm)
        (fun z hz ↦ by
          have hz' : TauCeti.OrderedSimplicialChain.boundary (K := K) R m z = 0 := hz
          rw [boundary_suspChainMap_succ K R m z, hz', map_zero, neg_zero])
        (fun w hw ↦ by
          have hp := projInrOp_boundary_succ K R m w
          rw [hw, map_zero] at hp
          exact eq_neg_of_add_eq_zero_left hp.symm)).trans
        (K.reducedSimplicialHomologySuccEquiv R m).symm)

end

/-- For a nonempty complex `K`, the degree-`0` canonical reduced simplicial homology of its
suspension `K.suspension` vanishes. -/
theorem subsingleton_reducedSimplicialHomology_suspension_zero {ι : Type u} [Nonempty ι]
    (K : AbstractSimplicialComplex ι) [inst : LinearOrder (Bool ⊕ ι)]
    (R : Type v) [Ring R] :
    Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K.suspension R 0) := by
  let oι : LinearOrder ι := @LinearOrder.lift' ι (Bool ⊕ ι) inst Sum.inr Sum.inr_injective
  let _ : LinearOrder (Bool ⊕ ι) := suspensionLinearOrder oι
  -- Step 1: Reduce to the lexicographic order `suspensionLinearOrder oι` via order invariance.
  suffices hsub : Subsingleton
      (@PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology (Bool ⊕ ι)
        (suspensionLinearOrder oι) K.suspension R _ 0) from
    (K.suspension.reducedSimplicialHomologyOrderEquiv inst (suspensionLinearOrder oι) R
      0).toEquiv.subsingleton
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  let cF : RealizationCell K.suspension 0 := RealizationCell.vertex K.suspension (Sum.inl false)
  let B := LinearMap.range (suspBoundary oι K R 0)
  -- Step 2: Show every elementary difference `[c] - [cF]` is a `1`-boundary of `K.suspension`.
  have hdiff : ∀ c : RealizationCell K.suspension 0, Finsupp.single c (1 : R) -
      Finsupp.single cF 1 ∈ B := fun c ↦ by
    rw [c.eq_vertex]
    rcases c.vertexEmbedding 0 with b | w
    · cases b
      · simp [cF]
      · refine ⟨poleConeOp R false 0 (Finsupp.single (RealizationCell.vertex K v₀) 1) -
          poleConeOp R true 0 (Finsupp.single (RealizationCell.vertex K v₀) 1), ?_⟩
        change suspBoundary oι K R 0 _ = _
        rw [map_sub, boundary_poleConeOp_zero K R false, boundary_poleConeOp_zero K R true,
          orderedAugmentation_single]
        simp only [one_smul, cF]
        abel
    · refine ⟨poleConeOp R false 0 (Finsupp.single (RealizationCell.vertex K w) 1), ?_⟩
      change suspBoundary oι K R 0 _ = _
      rw [boundary_poleConeOp_zero K R false, orderedAugmentation_single, one_smul]
      have hinr : inrOp R 0 (Finsupp.single (RealizationCell.vertex K w) (1 : R)) =
          Finsupp.single (RealizationCell.vertex K.suspension (Sum.inr w)) 1 := by
        simp only [inrOp, Finsupp.linearCombination_single, one_smul]
        congr 1
        apply RealizationCell.ext
        rw [RealizationCell.vertex_val]
        change (∅ : Finset Bool).disjSum (RealizationCell.vertex K w).1.1 = {Sum.inr w}
        rw [RealizationCell.vertex_val]
        ext (b | x) <;> simp
      rw [hinr]
  -- Step 3: Express every reduced `0`-cycle `z` as an `R`-linear combination of `[c] - [cF]`.
  let _ : AddCommGroup ↥(K.suspension.orderedAugmentation R).ker := Submodule.addCommGroup _
  let _ : Module R ↥(K.suspension.orderedAugmentation R).ker := Submodule.module _
  let Bs : Submodule R (LinearMap.ker (K.suspension.orderedAugmentation R)) :=
    (LinearMap.range (suspBoundary oι K R 0)).comap (K.suspension.orderedAugmentation R).ker.subtype
  have hsubQ : Subsingleton (LinearMap.ker (K.suspension.orderedAugmentation R) ⧸ Bs) := by
    refine ⟨fun a b ↦ ?_⟩
    suffices hzero : ∀ x : LinearMap.ker (K.suspension.orderedAugmentation R) ⧸ Bs, x = 0 from
      (hzero a).trans (hzero b).symm
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    change z.1 ∈ B
    have hdec : z.1 = K.suspension.orderedAugmentation R z.1 • Finsupp.single cF 1 +
        ∑ c ∈ z.1.support, z.1 c • (Finsupp.single c (1 : R) - Finsupp.single cF 1) := by
      have hε : K.suspension.orderedAugmentation R z.1 = ∑ c ∈ z.1.support, z.1 c := by
        simp [orderedAugmentation_def, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hε, Finset.sum_smul]
      conv_lhs => rw [← z.1.sum_single]
      simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
        smul_eq_mul, mul_one]
      abel
    rw [LinearMap.mem_ker.mp z.2, zero_smul, zero_add] at hdec
    rw [hdec]
    exact Submodule.sum_mem B fun c _ ↦ Submodule.smul_mem B _ (hdiff c)
  exact (@reducedSimplicialHomologyZeroEquivAugQuot (Bool ⊕ ι) K.suspension
    (suspensionLinearOrder oι) R _).toEquiv.subsingleton

/-- The **simplicial suspension isomorphism** on canonical `ReducedSimplicialHomology`:
`\tilde{H}_{k+1}(\Sigma K; R) ≃ₗ[R] \tilde{H}_k(K; R)` for all `k : ℕ`. -/
def reducedSimplicialHomologySuspensionSucc {ι : Type u} [oι : LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [inst : LinearOrder (Bool ⊕ ι)] (R : Type v) [Ring R]
    (k : ℕ) :
    PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K.suspension R (k + 1) ≃ₗ[R]
      PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R k :=
  (K.suspension.reducedSimplicialHomologyOrderEquiv inst (suspensionLinearOrder oι) R
    (k + 1)).trans (suspensionHomologyEquivOrdered K R k)

private def augmentedSimplicialHomologyCast {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {a b : ℤ} (h : a = b) :
    K.augmentedSimplicialHomology R a ≃ₗ[R] K.augmentedSimplicialHomology R b := by
  subst h
  exact LinearEquiv.refl R _

/-- The **augmented simplicial suspension isomorphism**: for a nonempty vertex type `ι` and any
`k : ℕ`, `\tilde{H}_k(\Sigma K; R) ≃ₗ[R] \tilde{H}_{k-1}(K; R)`. -/
def augmentedSimplicialHomologySuspensionEquiv {ι : Type u} [Nonempty ι] [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [LinearOrder (Bool ⊕ ι)] (R : Type v) [Ring R] (k : ℕ) :
    K.suspension.augmentedSimplicialHomology R k ≃ₗ[R]
      K.augmentedSimplicialHomology R ((k : ℤ) - 1) :=
  match k with
  | 0 =>
    let _ : Subsingleton (K.suspension.augmentedSimplicialHomology R 0) :=
      subsingleton_reducedSimplicialHomology_suspension_zero K R
    let _ : Subsingleton (K.augmentedSimplicialHomology R ((0 : ℕ) - 1)) := by
      have heq : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
      rw [heq]
      exact subsingleton_augmentedSimplicialHomology_neg_one K R
    LinearEquiv.ofSubsingleton (K.suspension.augmentedSimplicialHomology R 0)
      (K.augmentedSimplicialHomology R ((0 : ℕ) - 1))
  | m + 1 =>
    (reducedSimplicialHomologySuspensionSucc K R m).trans
      (augmentedSimplicialHomologyCast K R (by omega : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1))

end SuspensionIsomorphism

end AbstractSimplicialComplex
