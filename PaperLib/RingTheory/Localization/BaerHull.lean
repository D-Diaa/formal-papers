module

public import PaperLib.RingTheory.Localization.CompleteQuotient
public import PaperLib.RingTheory.Idempotents.Adjoin
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.RingTheory.Localization.Reduced

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Storrer's Theorem, Idempotent Stability, and the Baer Hull

This module develops Storrer's theorem for essential extensions into Utumi complete quotient rings,
idempotent stability and total quotient rings of commutative Baer rings, and the Baer hull
$B(A) = A[E(Q(A))] \le Q(A)$:

1. **Storrer's theorem (`CommRing.storrerHom`)**:
   every essential ring extension $A \hookrightarrow B$ of commutative rings induces a canonical
   injective ring homomorphism $Q(A) \hookrightarrow Q(B)$ compatible with $A \hookrightarrow Q(A)$
   and $A \hookrightarrow B \hookrightarrow Q(B)$ (`CommRing.storrerHom_comp_algebraMap`,
   `CommRing.storrerHom_injective`). When $B$ is rationally complete, this yields an embedding
   $Q(A) \hookrightarrow B$ over $A$ (`CommRing.storrerHomToRationallyComplete`); when
   $A \hookrightarrow B$ is a reduced rational extension, it is an isomorphism
   $Q(A) \simeq+* Q(B)$ (`CommRing.completeQuotientEquivOfIsRationalExt`).
2. **Idempotent stability and total quotient rings of Baer rings**:
   if $A$ is a commutative Baer ring, every idempotent of $Q(A)$ already belongs to $A$
   (`CommRing.IsBaer.exists_algebraMap_eq_of_isIdempotentElem_completeQuotient`), and its total
   quotient ring $T(A) = \mathrm{FractionRing}\; A$ is also a Baer ring
   (`CommRing.IsBaer.isBaer_fractionRing`). For any reduced commutative ring $A$,
   $Q(A) \simeq+* Q(T(A))$ (`CommRing.completeQuotientFractionRingEquiv`).
3. **The Baer hull (`CommRing.baerHull`)**:
   the subring $B(A) := A[E(Q(A))] \le Q(A)$ generated over $A$ by all idempotents of $Q(A)$
   is a rational, essential, and integral extension of $A$ (`CommRing.baerHull.isRationalExt`,
   `CommRing.baerHull.isEssentialExt`, `CommRing.baerHull.isIntegral`) preserving von Neumann
   regularity (`CommRing.baerHull.isVonNeumannRegular`). When $A$ is reduced, $B(A)$ is a reduced
   Baer ring with $Q(A) \simeq+* Q(B(A))$ (`CommRing.baerHull.instIsReduced`,
   `CommRing.baerHull.instIsBaer`, `CommRing.completeQuotientBaerHullEquiv`). If $A$ is already
   Baer, $A \simeq+* B(A)$ (`CommRing.baerHullEquivSelfOfIsBaer`). More generally, any rational
   Baer extension $B$ of $A$ generated over $A$ by its idempotents is canonically $A$-isomorphic
   to $B(A)$ (`CommRing.baerHullEquivOfRationalAdjoinIdempotents`), instantiated on the non-domain
   parity ring witness `Subring.intProdParity` (`CommRing.baerHullIntProdParityEquiv`).

## Main declarations

- `CommRing.storrerLiftLinearMap`, `CommRing.storrerLiftDenseHom`,
  `CommRing.storrerLiftDenseHom_ideal`, `CommRing.storrerLiftDenseHom_apply`,
  `CommRing.storrerHom`, `CommRing.storrerHom_comp_algebraMap`, `CommRing.storrerHom_injective`,
  `CommRing.storrerHomToRationallyComplete`,
  `CommRing.storrerHomToRationallyComplete_comp_algebraMap`,
  `CommRing.storrerHomToRationallyComplete_injective`,
  `CommRing.completeQuotientEquivOfIsRationalExt`,
  `CommRing.completeQuotientEquivOfIsRationalExt_apply`,
  `CommRing.completeQuotientEquivOfIsRationalExt_algebraMap`
- `CommRing.IsBaer.exists_algebraMap_eq_of_isIdempotentElem_completeQuotient`,
  `CommRing.IsBaer.isBaer_fractionRing`, `CommRing.completeQuotientFractionRingEquiv`
- `CommRing.baerHull`, `CommRing.baerHull_def`, `CommRing.toBaerHull`,
  `CommRing.baerHull.instAlgebra`, `CommRing.baerHull.coe_algebraMap`,
  `CommRing.baerHull.mem_of_isIdempotentElem`, `CommRing.baerHull.isRationalExt`,
  `CommRing.baerHull.isEssentialExt`, `CommRing.baerHull.isIntegral`,
  `CommRing.baerHull.isVonNeumannRegular`, `CommRing.baerHull.instIsReduced`,
  `CommRing.baerHull.instIsBaer`, `CommRing.completeQuotientBaerHullEquiv`,
  `CommRing.baerHullEquivSelfOfIsBaer`, `CommRing.baerHullEquivOfRationalAdjoinIdempotents`,
  `CommRing.baerHullIntProdParityEquiv`, `CommRing.baerHullSelfEquivRat`
-/

@[expose] public section

namespace CommRing
open scoped PaperLib.CommRing PaperLib.CommRing.IsBaer

section StorrerSatz

section Basic

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The range of `Finsupp.linearCombination` on an ideal $I \le A$ equals `Ideal.map` in $B$. -/
theorem range_linearCombination_ideal (I : Ideal A) :
    LinearMap.range (Finsupp.linearCombination B (fun a : I ↦ algebraMap A B a.1)) =
      Ideal.map (algebraMap A B) I := by
  rw [Finsupp.range_linearCombination, Ideal.map]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image, SetLike.mem_coe, Subtype.exists, exists_prop]

/-- Helper $B$-linear map on `Ideal.map (algebraMap A B) p.ideal` lifting `p.toLinearMap` along
an essential extension $A \hookrightarrow B$. -/
noncomputable def storrerLiftLinearMap (h : PaperLib.Algebra.IsEssentialExt A B) (p : DenseHom A) :
    Ideal.map (algebraMap A B) p.ideal →ₗ[B] B :=
  let L₁ : (p.ideal →₀ B) →ₗ[B] B :=
    Finsupp.linearCombination B (fun a : p.ideal ↦ algebraMap A B a.1)
  let L₂ : (p.ideal →₀ B) →ₗ[B] B :=
    Finsupp.linearCombination B (fun a : p.ideal ↦ algebraMap A B (p.toLinearMap a))
  have hrange : LinearMap.range L₁ = Ideal.map (algebraMap A B) p.ideal :=
    range_linearCombination_ideal (B := B) p.ideal
  have hker : LinearMap.ker L₁ ≤ LinearMap.ker L₂ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have hc0 : (∑ a ∈ c.support, c a * algebraMap A B (a : A)) = 0 := by
      simpa [L₁, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hc
    suffices hd0 : (∑ a ∈ c.support, c a * algebraMap A B (p.toLinearMap a)) = 0 by
      simpa [L₂, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hd0
    by_contra hd_ne
    let d : B := ∑ a ∈ c.support, c a * algebraMap A B (p.toLinearMap a)
    obtain ⟨b, a₀, ha₀0, hbd⟩ := h.exists_mul_mem d hd_ne
    apply ha₀0
    apply p.isDense a₀
    intro x hxI
    apply h.injective
    rw [map_mul, map_zero, ← hbd]
    have hxd : algebraMap A B x * d = 0 := by
      dsimp [d]
      rw [Finset.mul_sum]
      calc ∑ a ∈ c.support, algebraMap A B x * (c a * algebraMap A B (p.toLinearMap a))
          = ∑ a ∈ c.support, c a * algebraMap A B (x * p.toLinearMap a) := by
              apply Finset.sum_congr rfl; intro a _
              rw [map_mul]; ring
        _ = ∑ a ∈ c.support, c a * algebraMap A B ((a : A) * p.toLinearMap ⟨x, hxI⟩) := by
              apply Finset.sum_congr rfl; intro a _
              congr 2
              have h1 : p.toLinearMap (x • a) = x * p.toLinearMap a := by
                rw [map_smul, smul_eq_mul]
              have h2 : p.toLinearMap ((a : A) • ⟨x, hxI⟩) =
                  (a : A) * p.toLinearMap ⟨x, hxI⟩ := by
                rw [map_smul, smul_eq_mul]
              have h3 : x • a = (a : A) • ⟨x, hxI⟩ := by
                apply Subtype.ext; change x * (a : A) = (a : A) * x; ring
              rw [← h1, ← h2, h3]
        _ = (∑ a ∈ c.support, c a * algebraMap A B (a : A)) *
              algebraMap A B (p.toLinearMap ⟨x, hxI⟩) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro a _
              rw [map_mul]; ring
        _ = 0 := by rw [hc0, zero_mul]
    calc (b * d) * algebraMap A B x = b * (algebraMap A B x * d) := by ring
      _ = 0 := by rw [hxd, mul_zero]
  let eR : ((p.ideal →₀ B) ⧸ (LinearMap.ker L₁ : Submodule B (p.ideal →₀ B))) ≃ₗ[B]
      Ideal.map (algebraMap A B) p.ideal :=
    L₁.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)
  (Submodule.liftQ (LinearMap.ker L₁) L₂ hker).comp eR.symm.toLinearMap

/-- Pushforward of a dense homomorphism on $A$ to a dense homomorphism on an essential extension
$B$. -/
noncomputable def storrerLiftDenseHom (h : PaperLib.Algebra.IsEssentialExt A B) (p : DenseHom A) :
    DenseHom B :=
  ⟨Ideal.map (algebraMap A B) p.ideal, p.isDense.map_of_isEssentialExt h,
    storrerLiftLinearMap h p⟩

@[simp]
theorem storrerLiftDenseHom_ideal (h : PaperLib.Algebra.IsEssentialExt A B) (p : DenseHom A) :
    (storrerLiftDenseHom h p).ideal = Ideal.map (algebraMap A B) p.ideal :=
  rfl

/-- Evaluation of `storrerLiftDenseHom h p` on the image of $a \in p.\mathrm{ideal}$ recovers
`algebraMap A B (p.toLinearMap ⟨a, ha⟩)`. -/
theorem storrerLiftDenseHom_apply (h : PaperLib.Algebra.IsEssentialExt A B) (p : DenseHom A)
    {a : A} (ha : a ∈ p.ideal) :
    (storrerLiftDenseHom h p).toLinearMap
        ⟨algebraMap A B a, Ideal.mem_map_of_mem (algebraMap A B) ha⟩ =
      algebraMap A B (p.toLinearMap ⟨a, ha⟩) := by
  change storrerLiftLinearMap h p ⟨algebraMap A B a, Ideal.mem_map_of_mem (algebraMap A B) ha⟩ = _
  dsimp only [storrerLiftLinearMap]
  let L₁ : (p.ideal →₀ B) →ₗ[B] B :=
    Finsupp.linearCombination B (fun x : p.ideal ↦ algebraMap A B x.1)
  let c₀ : p.ideal →₀ B := Finsupp.single ⟨a, ha⟩ 1
  have hc₀ : L₁ c₀ = algebraMap A B a := by
    simp [L₁, c₀, Finsupp.linearCombination_single]
  have hrange : LinearMap.range L₁ = Ideal.map (algebraMap A B) p.ideal :=
    range_linearCombination_ideal (B := B) p.ideal
  have heq_q :
      ((L₁.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)).symm
        ⟨algebraMap A B a, Ideal.mem_map_of_mem (algebraMap A B) ha⟩) =
      Submodule.Quotient.mk c₀ := by
    apply (L₁.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    exact hc₀.symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, heq_q, Submodule.liftQ_apply]
  simp [c₀, Finsupp.linearCombination_single]

/-- Two dense homomorphisms on $B$ are equivalent whenever they agree on the image of a dense
ideal $K \le A$ along an essential extension $A \hookrightarrow B$. -/
theorem denseHomRel_on_map_ideal {K : Ideal A} (hK : Ideal.IsDenseIdeal K)
    (h : PaperLib.Algebra.IsEssentialExt A B) {r₁ r₂ : DenseHom B}
    (hK₁ : Ideal.map (algebraMap A B) K ≤ r₁.ideal)
    (hK₂ : Ideal.map (algebraMap A B) K ≤ r₂.ideal)
    (hgen : ∀ a (ha : a ∈ K),
      r₁.toLinearMap ⟨algebraMap A B a, hK₁ (Ideal.mem_map_of_mem (algebraMap A B) ha)⟩ =
      r₂.toLinearMap ⟨algebraMap A B a, hK₂ (Ideal.mem_map_of_mem (algebraMap A B) ha)⟩) :
    denseHomRel r₁ r₂ := by
  rw [denseHomRel_iff_exists_dense]
  let KB : Ideal B := Ideal.map (algebraMap A B) K
  refine ⟨KB, hK.map_of_isEssentialExt h, hK₁, hK₂, fun y hy ↦ ?_⟩
  let F₁ : KB →ₗ[B] B := r₁.toLinearMap.comp (Submodule.inclusion hK₁)
  let F₂ : KB →ₗ[B] B := r₂.toLinearMap.comp (Submodule.inclusion hK₂)
  change F₁ ⟨y, hy⟩ = F₂ ⟨y, hy⟩
  refine Submodule.span_induction (p := fun z hz ↦ F₁ ⟨z, hz⟩ = F₂ ⟨z, hz⟩)
    (fun w hw ↦ ?_) (by change F₁ 0 = F₂ 0; rw [map_zero, map_zero])
    (fun u v hu hv ihu ihv ↦ by
      have hsub : (⟨u + v, KB.add_mem hu hv⟩ : KB) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
      rw [hsub, map_add, map_add, ihu, ihv])
    (fun c u hu ihu ↦ by
      have hsub : (⟨c • u, KB.smul_mem c hu⟩ : KB) = c • ⟨u, hu⟩ := rfl
      rw [hsub, map_smul, map_smul, ihu]) hy
  rcases hw with ⟨a, ha, rfl⟩
  exact hgen a ha

variable (A B) in
/-- **Storrer's theorem**: any essential ring extension $A \hookrightarrow B$ of commutative rings
induces a canonical ring homomorphism $Q(A) \to+* Q(B)$ compatible with $A \hookrightarrow Q(A)$
and $A \hookrightarrow B \hookrightarrow Q(B)$. -/
noncomputable def storrerHom (h : PaperLib.Algebra.IsEssentialExt A B) :
    CompleteQuotient A →+* CompleteQuotient B := by
  have hlift_rel : ∀ (p q : DenseHom A), denseHomRel p q →
      denseHomRel (storrerLiftDenseHom h p) (storrerLiftDenseHom h q) := by
    intro p q hpq
    refine denseHomRel_on_map_ideal (p.isDense.inf q.isDense) h
      (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right) fun a ha ↦ ?_
    rw [storrerLiftDenseHom_apply h p ha.1, storrerLiftDenseHom_apply h q ha.2, hpq a ha.1 ha.2]
  refine
    { toFun := Quotient.map (storrerLiftDenseHom h) (fun _ _ hpq ↦ hlift_rel _ _ hpq)
      map_one' := by
        apply Quotient.sound
        refine denseHomRel_on_map_ideal Ideal.isDenseIdeal_top h le_rfl le_top fun a ha ↦ ?_
        rw [storrerLiftDenseHom_apply h (DenseHom.ofElem 1) ha]
        change algebraMap A B (1 * a) = 1 * algebraMap A B a
        rw [one_mul, one_mul]
      map_zero' := by
        apply Quotient.sound
        refine denseHomRel_on_map_ideal Ideal.isDenseIdeal_top h le_rfl le_top fun a ha ↦ ?_
        rw [storrerLiftDenseHom_apply h (DenseHom.ofElem 0) ha]
        change algebraMap A B (0 * a) = 0 * algebraMap A B a
        rw [zero_mul, map_zero, zero_mul]
      map_add' := fun x y ↦ by
        refine Quotient.inductionOn₂ x y fun p q ↦ ?_
        apply Quotient.sound
        refine denseHomRel_on_map_ideal (p.isDense.inf q.isDense) h le_rfl
          (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right)) fun a ha ↦ ?_
        rw [storrerLiftDenseHom_apply h (DenseHom.add p q) ha]
        change algebraMap A B (p.toLinearMap ⟨a, ha.1⟩ + q.toLinearMap ⟨a, ha.2⟩) =
          (storrerLiftDenseHom h p).toLinearMap ⟨algebraMap A B a, _⟩ +
          (storrerLiftDenseHom h q).toLinearMap ⟨algebraMap A B a, _⟩
        rw [map_add, storrerLiftDenseHom_apply h p ha.1, storrerLiftDenseHom_apply h q ha.2]
      map_mul' := fun x y ↦ by
        refine Quotient.inductionOn₂ x y fun p q ↦ ?_
        apply Quotient.sound
        have hK2 : Ideal.map (algebraMap A B) (densePreimage q p.ideal) ≤
            (DenseHom.mul (storrerLiftDenseHom h p) (storrerLiftDenseHom h q)).ideal := by
          intro z hz
          refine Submodule.span_induction (fun w hw ↦ ?_)
            ((DenseHom.mul (storrerLiftDenseHom h p)
              (storrerLiftDenseHom h q)).ideal.zero_mem)
            (fun u v _ _ ihu ihv ↦
              (DenseHom.mul (storrerLiftDenseHom h p)
                (storrerLiftDenseHom h q)).ideal.add_mem ihu ihv)
            (fun c u _ ihu ↦
              (DenseHom.mul (storrerLiftDenseHom h p)
                (storrerLiftDenseHom h q)).ideal.smul_mem c ihu) hz
          rcases hw with ⟨a, haK, rfl⟩
          refine ⟨Ideal.mem_map_of_mem (algebraMap A B) haK.1, ?_⟩
          rw [storrerLiftDenseHom_apply h q haK.1]
          exact Ideal.mem_map_of_mem (algebraMap A B) haK.2
        refine denseHomRel_on_map_ideal (isDenseIdeal_densePreimage q p.isDense) h le_rfl hK2
          fun a haK ↦ ?_
        rw [storrerLiftDenseHom_apply h (DenseHom.mul p q) haK]
        have ha_mem : algebraMap A B a ∈
            (DenseHom.mul (storrerLiftDenseHom h p) (storrerLiftDenseHom h q)).ideal :=
          hK2 (Ideal.mem_map_of_mem (algebraMap A B) haK)
        change algebraMap A B (p.toLinearMap ⟨q.toLinearMap ⟨a, haK.1⟩, haK.2⟩) =
          (storrerLiftDenseHom h p).toLinearMap
            ⟨(storrerLiftDenseHom h q).toLinearMap ⟨algebraMap A B a, ha_mem.1⟩, ha_mem.2⟩
        have hqa : (storrerLiftDenseHom h q).toLinearMap
            ⟨algebraMap A B a, Ideal.mem_map_of_mem (algebraMap A B) haK.1⟩ =
            algebraMap A B (q.toLinearMap ⟨a, haK.1⟩) :=
          storrerLiftDenseHom_apply h q haK.1
        have hsub :
            (⟨(storrerLiftDenseHom h q).toLinearMap ⟨algebraMap A B a, ha_mem.1⟩, ha_mem.2⟩ :
              (storrerLiftDenseHom h p).ideal) =
            ⟨algebraMap A B (q.toLinearMap ⟨a, haK.1⟩),
              Ideal.mem_map_of_mem (algebraMap A B) haK.2⟩ :=
          Subtype.ext hqa
        rw [hsub, storrerLiftDenseHom_apply h p haK.2] }

/-- Compatibility of `storrerHom A B h` with the canonical embeddings into $Q(A)$ and $Q(B)$. -/
theorem storrerHom_comp_algebraMap (h : PaperLib.Algebra.IsEssentialExt A B) :
    (storrerHom A B h).comp (algebraMap A (CompleteQuotient A)) =
      (algebraMap B (CompleteQuotient B)).comp (algebraMap A B) := by
  ext a
  change CompleteQuotient.mk (storrerLiftDenseHom h (DenseHom.ofElem a)) =
    CompleteQuotient.mk (DenseHom.ofElem (algebraMap A B a))
  apply Quotient.sound
  refine denseHomRel_on_map_ideal Ideal.isDenseIdeal_top h le_rfl le_top fun x hx ↦ ?_
  rw [storrerLiftDenseHom_apply h (DenseHom.ofElem a) hx]
  change algebraMap A B (a * x) = algebraMap A B a * algebraMap A B x
  exact map_mul (algebraMap A B) a x

/-- Storrer's homomorphism $Q(A) \to+* Q(B)$ is injective. -/
theorem storrerHom_injective (h : PaperLib.Algebra.IsEssentialExt A B) :
    Function.Injective (storrerHom A B h) := by
  apply CompleteQuotient.injective_of_comp_algebraMap_injective
  rw [storrerHom_comp_algebraMap h]
  exact (CompleteQuotient.isRationalExt (A := B)).injective.comp h.injective

end Basic

section ReducedB

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsReduced B]

variable (A B) in
/-- If $B$ is a rationally complete reduced essential extension of $A$, Storrer's theorem yields
a canonical injective ring homomorphism $Q(A) \hookrightarrow B$ extending $A \hookrightarrow B$.
-/
noncomputable def storrerHomToRationallyComplete [IsRationallyComplete B]
    (h : PaperLib.Algebra.IsEssentialExt A B) : CompleteQuotient A →+* B :=
  (IsRationallyComplete.equivCompleteQuotient B).symm.toRingHom.comp (storrerHom A B h)

/-- Compatibility of `storrerHomToRationallyComplete` with `algebraMap A B`. -/
theorem storrerHomToRationallyComplete_comp_algebraMap [IsRationallyComplete B]
    (h : PaperLib.Algebra.IsEssentialExt A B) :
    (storrerHomToRationallyComplete A B h).comp (algebraMap A (CompleteQuotient A)) =
      algebraMap A B := by
  ext a
  change (IsRationallyComplete.equivCompleteQuotient B).symm
      (storrerHom A B h (algebraMap A (CompleteQuotient A) a)) = algebraMap A B a
  have h1 := RingHom.congr_fun (storrerHom_comp_algebraMap h) a
  rw [RingHom.comp_apply, RingHom.comp_apply] at h1
  rw [h1]
  exact (IsRationallyComplete.equivCompleteQuotient B).symm_apply_apply (algebraMap A B a)

/-- `storrerHomToRationallyComplete` is injective. -/
theorem storrerHomToRationallyComplete_injective [IsRationallyComplete B]
    (h : PaperLib.Algebra.IsEssentialExt A B) :
    Function.Injective (storrerHomToRationallyComplete A B h) :=
  (IsRationallyComplete.equivCompleteQuotient B).symm.injective.comp (storrerHom_injective h)

/-- If $A \hookrightarrow B$ is a rational extension with $B$ reduced, then Storrer's embedding
$Q(A) \hookrightarrow Q(B)$ is a ring isomorphism $Q(A) \simeq+* Q(B)$. -/
noncomputable def completeQuotientEquivOfIsRationalExt (h : PaperLib.Algebra.IsRationalExt A B) :
    CompleteQuotient A ≃+* CompleteQuotient B := by
  let φ := storrerHom A B h.isEssentialExt
  let : Algebra A (CompleteQuotient B) :=
    ((algebraMap B (CompleteQuotient B)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B (CompleteQuotient B) := IsScalarTower.of_algebraMap_eq' rfl
  have hrat_AQB : PaperLib.Algebra.IsRationalExt A (CompleteQuotient B) :=
    h.trans (CompleteQuotient.isRationalExt (A := B))
  have hsurj : Function.Surjective φ :=
    CompleteQuotient.surjective_of_isRationalExt hrat_AQB φ
      (storrerHom_comp_algebraMap h.isEssentialExt)
  exact RingEquiv.ofBijective φ ⟨storrerHom_injective h.isEssentialExt, hsurj⟩

@[simp]
theorem completeQuotientEquivOfIsRationalExt_apply (h : PaperLib.Algebra.IsRationalExt A B)
    (q : CompleteQuotient A) :
    completeQuotientEquivOfIsRationalExt h q = storrerHom A B h.isEssentialExt q :=
  RingEquiv.ofBijective_apply _ _ q

/-- Compatibility of `completeQuotientEquivOfIsRationalExt` on the image of $A$. -/
theorem completeQuotientEquivOfIsRationalExt_algebraMap (h : PaperLib.Algebra.IsRationalExt A B)
    (a : A) :
    completeQuotientEquivOfIsRationalExt h (algebraMap A (CompleteQuotient A) a) =
      algebraMap B (CompleteQuotient B) (algebraMap A B a) := by
  rw [completeQuotientEquivOfIsRationalExt_apply]
  exact RingHom.congr_fun (storrerHom_comp_algebraMap h.isEssentialExt) a

end ReducedB

end StorrerSatz

section BaerAndFractionRing

/-- If $A$ is a commutative Baer ring, then every idempotent of $Q(A)$ already belongs to $A$
(i.e. $E(A) = E(Q(A))$). -/
theorem IsBaer.exists_algebraMap_eq_of_isIdempotentElem_completeQuotient {A : Type*} [CommRing A]
    [PaperLib.CommRing.IsBaer A] {e : CompleteQuotient A} (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ algebraMap A (CompleteQuotient A) a = e :=
  PaperLib.CommRing.IsBaer.exists_algebraMap_eq_of_isIdempotentElem_of_isEssentialExt
    (CompleteQuotient.isRationalExt (A := A)).isEssentialExt he

/-- If $A$ is a commutative Baer ring, then its total quotient ring
$T(A) = \mathrm{FractionRing}\; A$ is also a Baer ring. -/
instance IsBaer.isBaer_fractionRing {A : Type*} [CommRing A] [PaperLib.CommRing.IsBaer A] :
    PaperLib.CommRing.IsBaer (FractionRing A) := by
  let : Algebra (FractionRing A) (CompleteQuotient A) :=
    (fractionRingToCompleteQuotient A).toRingHom.toAlgebra
  refine PaperLib.CommRing.isBaer_of_idempotents_subset (fractionRingToCompleteQuotient_injective A)
    fun e he ↦ ?_
  obtain ⟨a, _, ha⟩ :=
    IsBaer.exists_algebraMap_eq_of_isIdempotentElem_completeQuotient (A := A) he
  refine ⟨algebraMap A (FractionRing A) a, ?_⟩
  change fractionRingToCompleteQuotient A (algebraMap A (FractionRing A) a) = e
  rw [AlgHom.commutes, ha]

/-- The canonical isomorphism $Q(A) \simeq+* Q(T(A))$ between the complete ring of quotients of a
reduced ring $A$ and that of its total quotient ring $T(A) = \mathrm{FractionRing}\; A$. -/
noncomputable def completeQuotientFractionRingEquiv (A : Type*) [CommRing A] [IsReduced A] :
    CompleteQuotient A ≃+* CompleteQuotient (FractionRing A) := by
  have : IsReduced (FractionRing A) := IsLocalization.isReduced (nonZeroDivisors A) (FractionRing A)
  exact completeQuotientEquivOfIsRationalExt (PaperLib.Algebra.isRationalExt_fractionRing A)

end BaerAndFractionRing

section BaerHull

section Basic

variable (A : Type*) [CommRing A]

/-- The **Baer hull** $B(A) = A[E(Q(A))] \le Q(A)$ of a commutative ring $A$: the subring
of $Q(A)$ generated over $A$ by all idempotent elements of $Q(A)$. -/
noncomputable def baerHull : Subring (CompleteQuotient A) :=
  Subring.adjoinAllIdempotents (algebraMap A (CompleteQuotient A)).range

/-- Definitional unfolding of `CommRing.baerHull`. -/
theorem baerHull_def :
    baerHull A = Subring.adjoinAllIdempotents (algebraMap A (CompleteQuotient A)).range :=
  rfl

/-- Canonical ring homomorphism $A \to+* B(A)$ into the Baer hull of $A$. -/
noncomputable def toBaerHull : A →+* baerHull A where
  toFun a := ⟨algebraMap A (CompleteQuotient A) a,
    Subring.le_adjoinAllIdempotents _ ⟨a, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

/-- Canonical $A$-algebra structure on the Baer hull `baerHull A`. -/
noncomputable instance baerHull.instAlgebra : Algebra A (baerHull A) :=
  (toBaerHull A).toAlgebra

@[simp]
theorem baerHull.coe_algebraMap (a : A) :
    ((algebraMap A (baerHull A) a : baerHull A) : CompleteQuotient A) =
      algebraMap A (CompleteQuotient A) a :=
  rfl

variable {A} in
/-- Every idempotent of $Q(A)$ belongs to the Baer hull $B(A)$. -/
theorem baerHull.mem_of_isIdempotentElem
    {e : CompleteQuotient A} (he : IsIdempotentElem e) :
    e ∈ baerHull A :=
  Subring.isIdempotentElem_mem_adjoinAllIdempotents _ he

/-- The Baer hull $B(A)$ is a rational extension of $A$. -/
theorem baerHull.isRationalExt : PaperLib.Algebra.IsRationalExt A (baerHull A) where
  injective a₁ a₂ h :=
    (CompleteQuotient.isRationalExt (A := A)).injective (congrArg Subtype.val h)
  exists_mul_mem b₁ b₂ hb₂ := by
    have hb₂_ne : (b₂ : CompleteQuotient A) ≠ 0 := fun h0 ↦ hb₂ (Subtype.ext h0)
    obtain ⟨a, ⟨a', ha'⟩, hne⟩ :=
      (CompleteQuotient.isRationalExt (A := A)).exists_mul_mem b₁.1 b₂.1 hb₂_ne
    refine ⟨a, ⟨a', Subtype.ext ha'⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩

/-- The Baer hull $B(A)$ is an essential extension of $A$. -/
theorem baerHull.isEssentialExt : PaperLib.Algebra.IsEssentialExt A (baerHull A) :=
  (baerHull.isRationalExt A).isEssentialExt

/-- The Baer hull $B(A)$ is an integral extension of $A$. -/
theorem baerHull.isIntegral : Algebra.IsIntegral A (baerHull A) := by
  refine ⟨fun b ↦ ?_⟩
  by_cases hA : Nontrivial A
  · obtain ⟨n, a, e, he, hb⟩ := (Subring.mem_adjoinAllIdempotents_iff _).mp b.2
    have hb_eq : b = ∑ i : Fin n,
        (⟨(a i : CompleteQuotient A),
          Subring.le_adjoinAllIdempotents _ (a i).2⟩ : baerHull A) *
        ⟨e i, baerHull.mem_of_isIdempotentElem (he i)⟩ := by
      apply Subtype.ext
      simpa using hb
    change b ∈ integralClosure A (baerHull A)
    rw [hb_eq]
    refine (integralClosure A (baerHull A)).sum_mem fun i _ ↦ ?_
    refine (integralClosure A (baerHull A)).mul_mem ?_ ?_
    · obtain ⟨r, hr⟩ := (a i).2
      have hreq : (⟨(a i : CompleteQuotient A),
          Subring.le_adjoinAllIdempotents _ (a i).2⟩ :
          baerHull A) = algebraMap A (baerHull A) r := Subtype.ext hr.symm
      rw [hreq]
      exact (integralClosure A (baerHull A)).algebraMap_mem r
    · refine ⟨Polynomial.X ^ 2 + (-Polynomial.X), Polynomial.monic_X_pow_add (by
        rw [Polynomial.degree_neg, Polynomial.degree_X]
        exact WithBot.coe_lt_coe.mpr (by decide)), ?_⟩
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X,
        sq]
      exact add_neg_eq_zero.mpr (Subtype.ext (he i).eq)
  · rw [not_nontrivial_iff_subsingleton] at hA
    have hb0 : b = 0 := by
      apply Subtype.ext
      have h10 : (1 : CompleteQuotient A) = 0 := by
        rw [← map_one (algebraMap A (CompleteQuotient A)), Subsingleton.elim (1 : A) 0, map_zero]
      have : Subsingleton (CompleteQuotient A) := subsingleton_of_zero_eq_one h10.symm
      exact Subsingleton.elim _ _
    rw [hb0]
    exact isIntegral_zero

variable {A} in
/-- If $A$ is von Neumann regular, then its Baer hull $B(A)$ is also von Neumann regular. -/
theorem baerHull.isVonNeumannRegular (hvnr : Ring.IsVonNeumannRegular A) :
    Ring.IsVonNeumannRegular (baerHull A) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro b
  have hb_mem : (b : CompleteQuotient A) ∈
      Subring.adjoinIdempotents (algebraMap A (CompleteQuotient A)).range
        {e : CompleteQuotient A | IsIdempotentElem e} := b.2
  obtain ⟨n, a, f₀, hf₀, horth₀, _, hb⟩ :=
    (Subring.mem_adjoinIdempotents_iff_exists_orthogonal_sum
      (algebraMap A (CompleteQuotient A)).range (fun _ he ↦ he)).mp hb_mem
  let f : Fin n → baerHull A := fun i ↦ ⟨(f₀ i : CompleteQuotient A), (f₀ i).2⟩
  have hf : ∀ i, IsIdempotentElem (f i) := fun i ↦
    Subtype.ext (congrArg Subtype.val (hf₀ i).eq)
  have horth : ∀ i j, i ≠ j → f i * f j = 0 := fun i j hij ↦
    Subtype.ext (congrArg Subtype.val (horth₀ i j hij))
  have ha_ex : ∀ i : Fin n, ∃ r : A,
      algebraMap A (CompleteQuotient A) r = (a i : CompleteQuotient A) := fun i ↦ (a i).2
  choose r hr using ha_ex
  have hqi_ex : ∀ i : Fin n, ∃ x : A, r i * x * r i = r i := fun i ↦ hvnr.exists_mul_self (r i)
  choose x hx using hqi_ex
  refine ⟨∑ i : Fin n, algebraMap A (baerHull A) (x i) * f i, ?_⟩
  have hb_eq : b = ∑ i : Fin n, algebraMap A (baerHull A) (r i) * f i := by
    apply Subtype.ext
    simpa [f, hr] using hb
  rw [hb_eq]
  have hterm : ∀ i : Fin n,
      (∑ j : Fin n, algebraMap A (baerHull A) (r j) * f j) *
      (∑ k : Fin n, algebraMap A (baerHull A) (x k) * f k) * f i =
      algebraMap A (baerHull A) (r i * x i) * f i := by
    intro i
    have h1 : (∑ k : Fin n, algebraMap A (baerHull A) (x k) * f k) * f i =
        algebraMap A (baerHull A) (x i) * f i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · rw [mul_assoc, (hf i).eq]
      · intro k _ hki
        rw [mul_assoc, horth k i hki, mul_zero]
      · intro h; simp at h
    have h2 : (∑ j : Fin n, algebraMap A (baerHull A) (r j) * f j) * f i =
        algebraMap A (baerHull A) (r i) * f i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · rw [mul_assoc, (hf i).eq]
      · intro j _ hji
        rw [mul_assoc, horth j i hji, mul_zero]
      · intro h; simp at h
    calc (∑ j : Fin n, algebraMap A (baerHull A) (r j) * f j) *
          (∑ k : Fin n, algebraMap A (baerHull A) (x k) * f k) * f i
        = (∑ j : Fin n, algebraMap A (baerHull A) (r j) * f j) *
            ((∑ k : Fin n, algebraMap A (baerHull A) (x k) * f k) * f i) := by ring
      _ = (∑ j : Fin n, algebraMap A (baerHull A) (r j) * f j) *
            (algebraMap A (baerHull A) (x i) * f i) := by rw [h1]
      _ = algebraMap A (baerHull A) (x i) *
            ((∑ j : Fin n, algebraMap A (baerHull A) (r j) * f j) * f i) := by ring
      _ = algebraMap A (baerHull A) (x i) * (algebraMap A (baerHull A) (r i) * f i) := by rw [h2]
      _ = algebraMap A (baerHull A) (r i * x i) * f i := by rw [map_mul]; ring
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc (∑ j : Fin n, algebraMap A (baerHull A) (r j) * f j) *
        (∑ k : Fin n, algebraMap A (baerHull A) (x k) * f k) *
        (algebraMap A (baerHull A) (r i) * f i)
      = ((∑ j : Fin n, algebraMap A (baerHull A) (r j) * f j) *
          (∑ k : Fin n, algebraMap A (baerHull A) (x k) * f k) * f i) *
          algebraMap A (baerHull A) (r i) := by ring
    _ = algebraMap A (baerHull A) (r i * x i) * f i * algebraMap A (baerHull A) (r i) := by
          rw [hterm i]
    _ = algebraMap A (baerHull A) (r i * x i * r i) * f i := by simp only [map_mul]; ring
    _ = algebraMap A (baerHull A) (r i) * f i := by rw [hx i]

end Basic

section Reduced

variable (A : Type*) [CommRing A] [IsReduced A]

/-- If $A$ is reduced, then its Baer hull $B(A)$ is reduced. -/
instance baerHull.instIsReduced : IsReduced (baerHull A) := by
  rw [isReduced_iff]
  intro x ⟨n, hn⟩
  apply Subtype.ext
  exact IsReduced.eq_zero (x : CompleteQuotient A) ⟨n, by simpa using congrArg Subtype.val hn⟩

/-- If $A$ is reduced, its Baer hull $B(A)$ is a commutative Baer ring. -/
instance baerHull.instIsBaer : PaperLib.CommRing.IsBaer (baerHull A) :=
  PaperLib.CommRing.isBaer_of_idempotents_subset (B := CompleteQuotient A) Subtype.val_injective
    fun e he ↦ ⟨⟨e, baerHull.mem_of_isIdempotentElem he⟩, rfl⟩

/-- Canonical isomorphism $Q(A) \simeq+* Q(B(A))$ for any reduced commutative ring $A$. -/
noncomputable def completeQuotientBaerHullEquiv :
    CompleteQuotient A ≃+* CompleteQuotient (baerHull A) :=
  completeQuotientEquivOfIsRationalExt (baerHull.isRationalExt A)

end Reduced

end BaerHull

section RecognitionAndWitnesses

/-- If $A$ is already a Baer ring, then $A \to+* B(A)$ is a ring isomorphism $A \simeq+* B(A)$. -/
noncomputable def baerHullEquivSelfOfIsBaer (A : Type*) [CommRing A]
    [PaperLib.CommRing.IsBaer A] :
    A ≃+* baerHull A := by
  refine RingEquiv.ofBijective (toBaerHull A) ⟨(baerHull.isRationalExt A).injective, fun b ↦ ?_⟩
  obtain ⟨n, a, e, he, hb⟩ := (Subring.mem_adjoinAllIdempotents_iff _).mp b.2
  have ha_ex : ∀ i : Fin n, ∃ r : A,
      algebraMap A (CompleteQuotient A) r = (a i : CompleteQuotient A) := fun i ↦ (a i).2
  have he_ex : ∀ i : Fin n, ∃ f : A, algebraMap A (CompleteQuotient A) f = e i := fun i ↦ by
    obtain ⟨f, _, hf⟩ := IsBaer.exists_algebraMap_eq_of_isIdempotentElem_completeQuotient (he i)
    exact ⟨f, hf⟩
  choose r hr using ha_ex
  choose f hf using he_ex
  refine ⟨∑ i : Fin n, r i * f i, Subtype.ext ?_⟩
  change algebraMap A (CompleteQuotient A) (∑ i : Fin n, r i * f i) = b.1
  rw [hb, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, hr i, hf i]

/-- **Recognition of the Baer hull**: if $B$ is a commutative Baer ring that is a rational
extension of $A$ and generated as a subring over $A$ by its idempotents
($A[E(B)] = B$), then $B(A) \simeqₐ[A] B$. -/
noncomputable def baerHullEquivOfRationalAdjoinIdempotents {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [PaperLib.CommRing.IsBaer B]
    (h : PaperLib.Algebra.IsRationalExt A B)
    (hgen : Subring.adjoinAllIdempotents (algebraMap A B).range = ⊤) :
    baerHull A ≃ₐ[A] B := by
  let φ : CompleteQuotient A ≃+* CompleteQuotient B :=
    completeQuotientEquivOfIsRationalExt h
  let ιB : B →+* CompleteQuotient B := algebraMap B (CompleteQuotient B)
  have hιB_inj : Function.Injective ιB := (CompleteQuotient.isRationalExt (A := B)).injective
  have htarget : ∀ x : baerHull A, ∃ b : B, ιB b = φ x.1 := by
    intro x
    obtain ⟨n, a, e, he, hx⟩ := (Subring.mem_adjoinAllIdempotents_iff _).mp x.2
    have ha_ex : ∀ i : Fin n, ∃ r : A,
        algebraMap A (CompleteQuotient A) r = (a i : CompleteQuotient A) := fun i ↦ (a i).2
    choose r hr using ha_ex
    have he_ex : ∀ i : Fin n, ∃ f : B, ιB f = φ (e i) := fun i ↦ by
      have hφe : IsIdempotentElem (φ (e i)) := (he i).map φ
      obtain ⟨f, _, hf⟩ :=
        IsBaer.exists_algebraMap_eq_of_isIdempotentElem_completeQuotient (A := B) hφe
      exact ⟨f, hf⟩
    choose f hf using he_ex
    refine ⟨∑ i : Fin n, algebraMap A B (r i) * f i, ?_⟩
    rw [hx, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_mul, ← hr i, completeQuotientEquivOfIsRationalExt_algebraMap, hf i]
  let toFun : baerHull A → B := fun x ↦ Classical.choose (htarget x)
  have htoFun : ∀ x : baerHull A, ιB (toFun x) = φ x.1 :=
    fun x ↦ Classical.choose_spec (htarget x)
  have hinv_mem : ∀ b : B, φ.symm (ιB b) ∈ baerHull A := by
    intro b
    have hb_mem : b ∈ Subring.adjoinAllIdempotents (algebraMap A B).range := by
      rw [hgen]; exact Subring.mem_top b
    obtain ⟨n, a, e, he, hb⟩ := (Subring.mem_adjoinAllIdempotents_iff _).mp hb_mem
    have ha_ex : ∀ i : Fin n, ∃ r : A, algebraMap A B r = (a i : B) := fun i ↦ (a i).2
    choose r hr using ha_ex
    have heq : φ.symm (ιB b) =
        ∑ i : Fin n, algebraMap A (CompleteQuotient A) (r i) * φ.symm (ιB (e i)) := by
      conv_lhs => rw [hb, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_mul, ← hr i]
      congr 1
      apply φ.injective
      rw [φ.apply_symm_apply, completeQuotientEquivOfIsRationalExt_algebraMap]
    rw [heq, baerHull_def]
    refine (Subring.mem_adjoinAllIdempotents_iff _).mpr
      ⟨n, fun i ↦ ⟨algebraMap A (CompleteQuotient A) (r i), ⟨r i, rfl⟩⟩,
        fun i ↦ φ.symm (ιB (e i)), fun i ↦ (he i).map (φ.symm.toRingHom.comp ιB), rfl⟩
  let invFun : B → baerHull A := fun b ↦ ⟨φ.symm (ιB b), hinv_mem b⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ Subtype.ext <| φ.injective <| by
        change φ (φ.symm (ιB (toFun x))) = φ x.1
        rw [φ.apply_symm_apply, htoFun x]
      right_inv := fun b ↦ hιB_inj <| by
        rw [htoFun]
        exact φ.apply_symm_apply (ιB b)
      map_mul' := fun x y ↦ hιB_inj <| by
        rw [map_mul, htoFun, htoFun, htoFun, Subring.coe_mul, map_mul]
      map_add' := fun x y ↦ hιB_inj <| by
        rw [map_add, htoFun, htoFun, htoFun, Subring.coe_add, map_add]
      commutes' := fun a ↦ hιB_inj <| by
        rw [htoFun, baerHull.coe_algebraMap, completeQuotientEquivOfIsRationalExt_algebraMap] }

/-- Concrete non-domain witness: the Baer hull of the parity subring `Subring.intProdParity`
($\{(m, n) \in \mathbb{Z} \times \mathbb{Z} \mid 2 \mid m - n\}$, which is neither a domain nor
Baer) is canonically isomorphic over `Subring.intProdParity` to $\mathbb{Z} \times \mathbb{Z}$. -/
noncomputable def baerHullIntProdParityEquiv :
    baerHull Subring.intProdParity ≃ₐ[Subring.intProdParity] (ℤ × ℤ) := by
  have : PaperLib.CommRing.IsBaer (ℤ × ℤ) := PaperLib.CommRing.isBaer_prod_int
  have hrat : PaperLib.Algebra.IsRationalExt Subring.intProdParity (ℤ × ℤ) :=
    { injective := Subtype.val_injective
      exists_mul_mem := fun b₁ b₂ hb₂ ↦ by
        let a : Subring.intProdParity := ⟨(2, 2), by simp⟩
        have ha1 : (2 * b₁.1, 2 * b₁.2) ∈ Subring.intProdParity := by
          rw [Subring.mem_intProdParity_iff]
          exact ⟨b₁.1 - b₁.2, by ring⟩
        refine ⟨a, ⟨⟨(2 * b₁.1, 2 * b₁.2), ha1⟩, ?_⟩, ?_⟩
        · ext <;> rfl
        · intro h0
          apply hb₂
          have h1 : 2 * b₂.1 = 0 := congrArg Prod.fst h0
          have h2 : 2 * b₂.2 = 0 := congrArg Prod.snd h0
          change b₂ = (0, 0)
          exact Prod.ext (by omega) (by omega) }
  have hrange : (algebraMap Subring.intProdParity (ℤ × ℤ)).range = Subring.intProdParity := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hgen :
      Subring.adjoinAllIdempotents (algebraMap Subring.intProdParity (ℤ × ℤ)).range = ⊤ := by
    rw [hrange]
    exact Subring.adjoinAllIdempotents_intProdParity
  exact baerHullEquivOfRationalAdjoinIdempotents hrat hgen

/-- Concrete Baer-ring witness: for $\mathbb{Q}$, $\mathbb{Q} \simeq+* B(\mathbb{Q})$. -/
noncomputable def baerHullSelfEquivRat : ℚ ≃+* baerHull ℚ :=
  have : PaperLib.CommRing.IsBaer ℚ := PaperLib.CommRing.isBaer_of_isDomain
  baerHullEquivSelfOfIsBaer ℚ

end RecognitionAndWitnesses

end CommRing
