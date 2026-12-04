module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Three-Term Progression Counting, Odd-Order Doubling, and Roth--Meshulam Fourier Extraction

This module develops the combinatorial and Fourier-analytic foundation for Roth's theorem and
Meshulam's finite-field cap-set bound on finite abelian groups of odd order.

## Mathematical overview

1. **Odd-order doubling automorphism**: On a finite additive commutative group `G` of odd
   cardinality `|G| = 2k + 1`, Lagrange's theorem `(Fintype.card G) • x = 0` implies that the
   doubling map `x ↦ x + x` has trivial kernel and is therefore bijective on `G`
   (`bijective_add_self_of_odd_card`, bundled as `doubleAddEquiv`). By Pontryagin
   cardinality `Fintype.card (AddChar G ℂ) = Fintype.card G`, character doubling `ψ ↦ ψ + ψ` is
   likewise a bijection on the dual group `AddChar G ℂ`.
2. **Trilinear 3-AP counting and affine pullbacks**: We define the finset `threeProgTriples A B C`
   of solutions `(a, b, c) ∈ A × B × C` to `a + c = b + b` and its count `threeProgCount A B C`,
   prove diagonal lower bounds, translation invariance, injective homomorphism invariance, affine
   coset pullback preservation of `ThreeAPFree`, and the exact counting characterization
   `ThreeAPFree (A : Set G) ↔ threeProgCount A A A = A.card`, together with the odd-order outer
   equality equivalence `ThreeAPFree S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = b + b → a = c`.
3. **Normalized Fourier coefficients, Parseval, and trilinear 3-AP identity**: Using character
   orthogonality on `AddChar G ℂ`, we prove Plancherel's and Parseval's identities for
   `progFourierCoeff` and establish the trilinear Fourier representation of `trilinearProgForm`
   and `threeProgCount A B C`.
4. **Roth--Meshulam large nonzero Fourier coefficient extraction**: Separating `ψ = 0` from
   `ψ ≠ 0`, applying `ψ ≠ 0 → ψ + ψ ≠ 0`, and bounding the `L²` mass via Parseval yields a
   nontrivial character `ψ ≠ 0` satisfying
   `setDensity A ^ 2 - (Fintype.card G : ℝ)⁻¹ ≤ ‖progFourierCoeff (setInd A) ψ‖` whenever `A`
   is nonempty and `ThreeAPFree`.
5. **Concrete ternary witnesses and characteristic-2 sharpness**: We construct the binary cube
   family `{0, 1}^n` in `Fin n → ZMod 3` (including the 4-point cap in `Fin 2 → ZMod 3` and the
   8-point witness in `Fin 3 → ZMod 3`) and establish characteristic-2 counterexamples on `ZMod 2`
   and `Fin n → ZMod 2` demonstrating the necessity of odd group order.

All declarations in this module rely solely on standard Lean axioms.

## References

* K. F. Roth, *On certain sets of integers*, J. London Math. Soc. **28** (1953), 104--109.
* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A **71** (1995), 168--170.
* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. **9** (1999), 968--984.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics
  **105**, Cambridge University Press, 2006, Chapter 10.
-/

@[expose] public section

namespace MeshulamCapSet.ThreeProgDensity

open scoped BigOperators

/-! ### Odd-order doubling automorphism on `G` and `AddChar G ℂ` -/

section OddOrderDoubling

/-- In a finite additive group of odd cardinality, the only `2`-torsion element satisfying
`x + x = 0` is `0`. -/
theorem eq_zero_of_add_self_eq_zero_of_odd_card {G : Type*} [AddGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) {x : G} (hx : x + x = 0) :
    x = 0 := by
  obtain ⟨k, hk⟩ := hOdd
  have hcard : Fintype.card G • x = 0 := card_nsmul_eq_zero
  rw [hk, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, hx, nsmul_zero, zero_add] at hcard
  exact hcard

/-- In a finite additive group of odd cardinality, any nonzero element `x` satisfies
`x + x ≠ 0`. -/
theorem add_self_ne_zero_of_odd_card {G : Type*} [AddGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) {x : G} (hx : x ≠ 0) :
    x + x ≠ 0 := by
  intro hzero
  exact hx (eq_zero_of_add_self_eq_zero_of_odd_card hOdd hzero)

/-- On a finite additive commutative group of odd cardinality, the doubling map `x ↦ x + x`
is injective. -/
theorem injective_add_self_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) :
    Function.Injective (fun x : G ↦ x + x) := by
  intro x y hxy
  have hsub : (x - y) + (x - y) = 0 := by
    calc
      (x - y) + (x - y) = (x + x) - (y + y) := by abel
      _ = 0 := sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp (eq_zero_of_add_self_eq_zero_of_odd_card hOdd hsub)

/-- On a finite additive commutative group of odd cardinality, the doubling map `x ↦ x + x`
is bijective. -/
theorem bijective_add_self_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) :
    Function.Bijective (fun x : G ↦ x + x) :=
  Finite.injective_iff_bijective.mp (injective_add_self_of_odd_card hOdd)

/-- The doubling automorphism `x ↦ x + x` bundled as an additive equivalence `G ≃+ G` when
`Fintype.card G` is odd. -/
noncomputable def doubleAddEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) : G ≃+ G :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ x + x
       map_zero' := add_zero 0
       map_add' := fun x y ↦ add_add_add_comm x y x y } : G →+ G)
    (bijective_add_self_of_odd_card hOdd)

/-- Evaluation of `doubleAddEquiv` on an element `x : G`. -/
@[scoped simp]
lemma doubleAddEquiv_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) (x : G) :
    doubleAddEquiv hOdd x = x + x :=
  rfl

/-- The dual group `AddChar G ℂ` of a finite additive commutative group `G` of odd order also has
odd cardinality. -/
theorem odd_card_addChar {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) :
    Odd (Fintype.card (AddChar G ℂ)) := by
  rw [AddChar.card_eq]
  exact hOdd

/-- Character doubling `ψ ↦ ψ + ψ` is injective on `AddChar G ℂ` whenever `Fintype.card G` is
odd. -/
theorem injective_addChar_double_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) :
    Function.Injective (fun ψ : AddChar G ℂ ↦ ψ + ψ) :=
  injective_add_self_of_odd_card (odd_card_addChar hOdd)

/-- Character doubling `ψ ↦ ψ + ψ` is bijective on `AddChar G ℂ` whenever `Fintype.card G` is
odd. -/
theorem bijective_addChar_double_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) :
    Function.Bijective (fun ψ : AddChar G ℂ ↦ ψ + ψ) :=
  bijective_add_self_of_odd_card (odd_card_addChar hOdd)

/-- On a finite additive commutative group `G` of odd order, doubling a nontrivial character
`ψ ≠ 0` yields a nontrivial character `ψ + ψ ≠ 0`. -/
theorem addChar_add_self_ne_zero_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    ψ + ψ ≠ 0 :=
  add_self_ne_zero_of_odd_card (odd_card_addChar hOdd) hψ

end OddOrderDoubling

/-! ### Trilinear 3-AP counting, affine pullbacks, and exact `ThreeAPFree` characterizations -/

section ThreeProgCounting

/-- The finset of ordered triples `(a, b, c) ∈ A ×ˢ (B ×ˢ C)` satisfying the three-term
arithmetic progression relation `a + c = b + b`. -/
noncomputable def threeProgTriples {G : Type*} [Add G] (A B C : Finset G) :
    Finset (G × G × G) :=
  @Finset.filter (G × G × G) (fun t ↦ t.1 + t.2.2 = t.2.1 + t.2.1)
    (fun _ ↦ Classical.propDecidable _) (A ×ˢ (B ×ˢ C))

/-- Membership criterion for `threeProgTriples A B C`. -/
@[scoped simp]
lemma mem_threeProgTriples {G : Type*} [Add G] {A B C : Finset G} {t : G × G × G} :
    t ∈ threeProgTriples A B C ↔
      t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C ∧ t.1 + t.2.2 = t.2.1 + t.2.1 := by
  unfold threeProgTriples
  rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _), Finset.mem_product,
    Finset.mem_product]
  tauto

/-- Explicit tuple membership criterion for `threeProgTriples A B C`. -/
@[scoped simp]
lemma mk_mem_threeProgTriples {G : Type*} [Add G] {A B C : Finset G} {a b c : G} :
    (a, b, c) ∈ threeProgTriples A B C ↔ a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ a + c = b + b :=
  mem_threeProgTriples

/-- When `G` has decidable equality, `threeProgTriples A B C` agrees with the decidable filter on
`A ×ˢ (B ×ˢ C)`. -/
lemma threeProgTriples_eq_filter {G : Type*} [Add G] [DecidableEq G] (A B C : Finset G) :
    threeProgTriples A B C =
      (A ×ˢ (B ×ˢ C)).filter (fun t ↦ t.1 + t.2.2 = t.2.1 + t.2.1) := by
  ext t
  rw [mem_threeProgTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  tauto

/-- The number of ordered solutions `(a, b, c) ∈ A × B × C` to the three-term progression equation
`a + c = b + b`. -/
noncomputable def threeProgCount {G : Type*} [Add G] (A B C : Finset G) : ℕ :=
  (threeProgTriples A B C).card

/-- Unfolding equation for `threeProgCount`. -/
theorem threeProgCount_def {G : Type*} [Add G] (A B C : Finset G) :
    threeProgCount A B C = (threeProgTriples A B C).card :=
  rfl

/-- Monotonicity of `threeProgCount` in all three finset arguments. -/
theorem threeProgCount_mono {G : Type*} [Add G] {A₁ A₂ B₁ B₂ C₁ C₂ : Finset G}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    threeProgCount A₁ B₁ C₁ ≤ threeProgCount A₂ B₂ C₂ := by
  refine Finset.card_le_card ?_
  intro t ht
  rw [mem_threeProgTriples] at ht ⊢
  exact ⟨hA ht.1, hB ht.2.1, hC ht.2.2.1, ht.2.2.2⟩

/-- Diagonal injection lower bound: every `a ∈ A` contributes `(a, a, a)` to
`threeProgTriples A A A`, so `A.card ≤ threeProgCount A A A`. -/
theorem card_le_threeProgCount {G : Type*} [Add G] (A : Finset G) :
    A.card ≤ threeProgCount A A A := by
  refine Finset.card_le_card_of_injOn (fun a ↦ (a, a, a)) ?_ ?_
  · intro a ha
    rw [Finset.mem_coe] at ha ⊢
    exact mk_mem_threeProgTriples.mpr ⟨ha, ha, ha, rfl⟩
  · intro _ _ _ _ heq
    exact congrArg Prod.fst heq

/-- Injective additive homomorphisms preserve `threeProgCount` on finset images. -/
theorem threeProgCount_image_injective {G H : Type*} [AddMonoid G] [AddMonoid H]
    [DecidableEq H] {F : Type*} [FunLike F G H] [AddHomClass F G H]
    (φ : F) (hφ : Function.Injective φ) (A B C : Finset G) :
    threeProgCount (A.image φ) (B.image φ) (C.image φ) = threeProgCount A B C := by
  symm
  refine Finset.card_bij (fun t _ ↦ (φ t.1, φ t.2.1, φ t.2.2)) ?_ ?_ ?_
  · intro t ht
    rw [mem_threeProgTriples] at ht
    rw [mk_mem_threeProgTriples]
    refine ⟨Finset.mem_image_of_mem φ ht.1, Finset.mem_image_of_mem φ ht.2.1,
      Finset.mem_image_of_mem φ ht.2.2.1, ?_⟩
    rw [← map_add φ, ← map_add φ, ht.2.2.2]
  · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hφ heq.1) (Prod.ext (hφ heq.2.1) (hφ heq.2.2))
  · intro ⟨a', b', c'⟩ ht
    rw [mk_mem_threeProgTriples] at ht
    rcases Finset.mem_image.mp ht.1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp ht.2.1 with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp ht.2.2.1 with ⟨c, hc, rfl⟩
    refine ⟨(a, b, c), ?_, rfl⟩
    rw [mk_mem_threeProgTriples]
    refine ⟨ha, hb, hc, hφ ?_⟩
    rw [map_add φ, map_add φ]
    exact ht.2.2.2

/-- Right-translation invariance of `threeProgCount` under `x ↦ x + t`. -/
theorem threeProgCount_image_add_right {G : Type*} [AddCommMonoid G] [IsCancelAdd G]
    [DecidableEq G] (A B C : Finset G) (t : G) :
    threeProgCount (A.image (· + t)) (B.image (· + t)) (C.image (· + t)) =
      threeProgCount A B C := by
  symm
  refine Finset.card_bij (fun u _ ↦ (u.1 + t, u.2.1 + t, u.2.2 + t)) ?_ ?_ ?_
  · intro u hu
    rw [mem_threeProgTriples] at hu
    rw [mk_mem_threeProgTriples]
    refine ⟨Finset.mem_image_of_mem (· + t) hu.1, Finset.mem_image_of_mem (· + t) hu.2.1,
      Finset.mem_image_of_mem (· + t) hu.2.2.1, ?_⟩
    calc
      (u.1 + t) + (u.2.2 + t) = (u.1 + u.2.2) + (t + t) := add_add_add_comm u.1 t u.2.2 t
      _ = (u.2.1 + u.2.1) + (t + t) := by rw [hu.2.2.2]
      _ = (u.2.1 + t) + (u.2.1 + t) := add_add_add_comm u.2.1 u.2.1 t t
  · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (add_right_cancel heq.1)
      (Prod.ext (add_right_cancel heq.2.1) (add_right_cancel heq.2.2))
  · intro ⟨a', b', c'⟩ hv
    rw [mk_mem_threeProgTriples] at hv
    rcases Finset.mem_image.mp hv.1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv.2.1 with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hv.2.2.1 with ⟨c, hc, rfl⟩
    refine ⟨(a, b, c), ?_, rfl⟩
    rw [mk_mem_threeProgTriples]
    refine ⟨ha, hb, hc, ?_⟩
    have hsum : (a + c) + (t + t) = (b + b) + (t + t) := by
      calc
        (a + c) + (t + t) = (a + t) + (c + t) := add_add_add_comm a c t t
        _ = (b + t) + (b + t) := hv.2.2.2
        _ = (b + b) + (t + t) := add_add_add_comm b t b t
    exact add_right_cancel hsum

/-- Pulling back a `ThreeAPFree` set along an injective additive homomorphism preserves
`ThreeAPFree`. -/
theorem threeAPFree_preimage_of_injective {G H : Type*} [AddMonoid G] [AddMonoid H]
    {F : Type*} [FunLike F H G] [AddHomClass F H G]
    (φ : F) (hφ : Function.Injective φ) {S : Set G} (hS : ThreeAPFree S) :
    ThreeAPFree (φ ⁻¹' S) := by
  intro y₁ hy₁ y₂ hy₂ y₃ hy₃ hy
  apply hφ
  refine hS hy₁ hy₂ hy₃ ?_
  rw [← map_add φ, ← map_add φ, hy]

/-- Affine pullback preservation of `ThreeAPFree`: if `S ⊆ G` is `ThreeAPFree` and `φ : H → G` is
an injective additive homomorphism into a cancellative additive commutative monoid `G`, then for
every shift `x₀ : G` the affine preimage `{y : H | x₀ + φ y ∈ S}` is `ThreeAPFree`. -/
theorem threeAPFree_affine_preimage {G H : Type*} [AddCommMonoid G] [IsCancelAdd G] [AddMonoid H]
    {F : Type*} [FunLike F H G] [AddHomClass F H G]
    (φ : F) (hφ : Function.Injective φ) (x₀ : G) {S : Set G} (hS : ThreeAPFree S) :
    ThreeAPFree {y : H | x₀ + φ y ∈ S} := by
  intro y₁ hy₁ y₂ hy₂ y₃ hy₃ hy
  apply hφ
  apply add_left_cancel (a := x₀)
  refine hS hy₁ hy₂ hy₃ ?_
  calc
    (x₀ + φ y₁) + (x₀ + φ y₃) = (x₀ + x₀) + (φ y₁ + φ y₃) :=
      add_add_add_comm x₀ (φ y₁) x₀ (φ y₃)
    _ = (x₀ + x₀) + φ (y₁ + y₃) := by rw [← map_add φ]
    _ = (x₀ + x₀) + φ (y₂ + y₂) := by rw [hy]
    _ = (x₀ + x₀) + (φ y₂ + φ y₂) := by rw [map_add φ]
    _ = (x₀ + φ y₂) + (x₀ + φ y₂) := add_add_add_comm x₀ x₀ (φ y₂) (φ y₂)

/-- Finset preimage preservation of `ThreeAPFree` along an injective additive homomorphism. -/
theorem threeAPFree_finset_preimage {G H : Type*} [AddMonoid G] [AddMonoid H]
    {F : Type*} [FunLike F H G] [AddHomClass F H G]
    (φ : F) (hφ : Function.Injective φ) {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    ThreeAPFree ((A.preimage φ hφ.injOn : Finset H) : Set H) := by
  rw [Finset.coe_preimage]
  exact threeAPFree_preimage_of_injective φ hφ hA

/-- Finset filter preservation of `ThreeAPFree` along an affine coset map `y ↦ x₀ + φ y`. -/
theorem threeAPFree_filter_affine_preimage {G H : Type*} [AddCommMonoid G] [IsCancelAdd G]
    [DecidableEq G] [AddMonoid H] {F : Type*} [FunLike F H G] [AddHomClass F H G]
    (φ : F) (hφ : Function.Injective φ) (x₀ : G) (U : Finset H)
    {A : Finset G} (hA : ThreeAPFree (A : Set G)) :
    ThreeAPFree ((U.filter (fun y ↦ x₀ + φ y ∈ A) : Finset H) : Set H) := by
  refine (threeAPFree_affine_preimage φ hφ x₀ hA).mono ?_
  intro y hy
  rw [Finset.mem_coe, Finset.mem_filter] at hy
  exact Finset.mem_coe.mpr hy.2

/-- Subgroup coset pullback of `ThreeAPFree`: for any additive subgroup `W ≤ G` and shift `x₀ : G`,
`{w : W | x₀ + (w : G) ∈ S}` is `ThreeAPFree` whenever `S` is `ThreeAPFree`. -/
theorem threeAPFree_subgroup_coset_preimage {G : Type*} [AddCommGroup G]
    (W : AddSubgroup G) (x₀ : G) {S : Set G} (hS : ThreeAPFree S) :
    ThreeAPFree {w : W | x₀ + (w : G) ∈ S} :=
  threeAPFree_affine_preimage W.subtype Subtype.val_injective x₀ hS

/-- Exact trilinear counting characterization of `ThreeAPFree`: in any cancellative additive
commutative monoid `G`, a finset `A` is `ThreeAPFree` if and only if `threeProgCount A A A`
attains its diagonal minimum `A.card`. -/
theorem threeAPFree_iff_threeProgCount_eq_card {G : Type*} [AddCommMonoid G] [IsCancelAdd G]
    (A : Finset G) :
    ThreeAPFree (A : Set G) ↔ threeProgCount A A A = A.card := by
  let diagEmb : G ↪ G × G × G :=
    ⟨fun a ↦ (a, a, a), fun _ _ h ↦ congrArg Prod.fst h⟩
  have hdiag_sub : A.map diagEmb ⊆ threeProgTriples A A A := by
    intro t ht
    rcases Finset.mem_map.mp ht with ⟨a, ha, rfl⟩
    exact mk_mem_threeProgTriples.mpr ⟨ha, ha, ha, rfl⟩
  constructor
  · intro hFree
    apply le_antisymm
    · rw [threeProgCount, ← Finset.card_map diagEmb]
      refine Finset.card_le_card ?_
      intro ⟨a, b, c⟩ ht
      rw [mk_mem_threeProgTriples] at ht
      have hab : a = b := hFree ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
      have hbc : b = c := hFree.eq_right ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
      subst hab
      subst hbc
      exact Finset.mem_map_of_mem diagEmb ht.1
    · exact card_le_threeProgCount A
  · intro hcard
    have heq : A.map diagEmb = threeProgTriples A A A := by
      refine Finset.eq_of_subset_of_card_le hdiag_sub ?_
      rw [Finset.card_map, ← threeProgCount]
      exact hcard.le
    intro a ha b hb c hc habc
    have hmem : (a, b, c) ∈ threeProgTriples A A A :=
      mk_mem_threeProgTriples.mpr ⟨ha, hb, hc, habc⟩
    rw [← heq] at hmem
    rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
    have hxa : x = a := congrArg Prod.fst hx
    have hxb : x = b := congrArg (fun u ↦ u.2.1) hx
    exact hxa.symm.trans hxb

/-- On a finite additive commutative group `G` of odd cardinality, `ThreeAPFree S` is equivalent
to the outer-endpoint condition `a + c = b + b → a = c` (extending `threeAPFree_iff_eq_right`
from `ℕ` to odd-order finite abelian groups). -/
theorem threeAPFree_iff_eq_outer_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) (S : Set G) :
    ThreeAPFree S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → a + c = b + b → a = c := by
  constructor
  · intro hS a ha b hb c hc habc
    exact (hS ha hb hc habc).trans (hS.eq_right ha hb hc habc)
  · intro hOuter a ha b hb c hc habc
    have hac : a = c := hOuter ha hb hc habc
    subst hac
    exact injective_add_self_of_odd_card hOdd habc

/-- In any nontrivial finite additive group (`1 < Fintype.card G`), the full group `Set.univ` is
never `ThreeAPFree`, witnessed by `(0, x, x + x)` for `x ≠ 0`. -/
theorem not_threeAPFree_univ_of_one_lt_card {G : Type*} [AddGroup G] [Fintype G]
    (hCard : 1 < Fintype.card G) :
    ¬ ThreeAPFree (Set.univ : Set G) := by
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hCard (0 : G)
  intro hUniv
  exact hx (hUniv (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ (x + x)) (zero_add (x + x))).symm

/-- Every `ThreeAPFree` finset `A` in a nontrivial finite additive group satisfies
`A.card < Fintype.card G`. -/
theorem card_lt_of_threeAPFree_of_one_lt_card {G : Type*} [AddGroup G] [Fintype G]
    (hCard : 1 < Fintype.card G) {A : Finset G} (hFree : ThreeAPFree (A : Set G)) :
    A.card < Fintype.card G := by
  classical
  apply lt_of_le_of_ne (Finset.card_le_univ A)
  intro heq
  have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A heq
  rw [hAuniv, Finset.coe_univ] at hFree
  exact not_threeAPFree_univ_of_one_lt_card hCard hFree

end ThreeProgCounting

/-! ### Normalized Fourier transform, Parseval's identity, and trilinear 3-AP representation -/

section TrilinearFourier

/-- Complex indicator function `1_A : G → ℂ` of a finset `A ⊆ G`. -/
noncomputable def setInd {G : Type*} (A : Finset G) (x : G) : ℂ :=
  Set.indicator (A : Set G) (fun _ ↦ 1) x

/-- `setInd A x = 1` when `x ∈ A`. -/
@[scoped simp]
lemma setInd_of_mem {G : Type*} {A : Finset G} {x : G} (hx : x ∈ A) :
    setInd A x = 1 :=
  Set.indicator_of_mem (Finset.mem_coe.mpr hx) (fun _ ↦ 1)

/-- `setInd A x = 0` when `x ∉ A`. -/
@[scoped simp]
lemma setInd_of_notMem {G : Type*} {A : Finset G} {x : G} (hx : x ∉ A) :
    setInd A x = 0 :=
  Set.indicator_of_notMem (fun h ↦ hx (Finset.mem_coe.mp h)) (fun _ ↦ 1)

/-- Since `setInd A` takes values in `{0, 1} ⊆ ℝ`, it is invariant under complex conjugation. -/
@[scoped simp]
lemma conj_setInd {G : Type*} (A : Finset G) (x : G) :
    starRingEnd ℂ (setInd A x) = setInd A x := by
  by_cases hx : x ∈ A
  · rw [setInd_of_mem hx, map_one]
  · rw [setInd_of_notMem hx, map_zero]

/-- Summing `setInd A` over a finite ambient type `G` recovers `(A.card : ℂ)`. -/
theorem sum_setInd {G : Type*} [Fintype G] (A : Finset G) :
    (∑ x : G, setInd A x) = (A.card : ℂ) := by
  have hsub : (∑ x : G, setInd A x) = ∑ x ∈ A, setInd A x := by
    symm
    exact Finset.sum_subset (Finset.subset_univ A) (fun _ _ hx ↦ setInd_of_notMem hx)
  rw [hsub]
  have hones : (∑ x ∈ A, setInd A x) = ∑ _x ∈ A, (1 : ℂ) :=
    Finset.sum_congr rfl (fun _ hx ↦ setInd_of_mem hx)
  rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Summing `‖setInd A x‖` over `G` recovers `(A.card : ℝ)`. -/
theorem sum_norm_setInd {G : Type*} [Fintype G] (A : Finset G) :
    (∑ x : G, ‖setInd A x‖) = (A.card : ℝ) := by
  have hsub : (∑ x : G, ‖setInd A x‖) = ∑ x ∈ A, ‖setInd A x‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ A) (fun x _ hx ↦ ?_)
    rw [setInd_of_notMem hx, norm_zero]
  have hones : (∑ x ∈ A, ‖setInd A x‖) = ∑ _x ∈ A, (1 : ℝ) := by
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    rw [setInd_of_mem hx, norm_one]
  rw [hsub, hones, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Summing `‖setInd A x‖ ^ 2` over `G` recovers `(A.card : ℝ)`. -/
theorem sum_norm_setInd_sq {G : Type*} [Fintype G] (A : Finset G) :
    (∑ x : G, ‖setInd A x‖ ^ 2) = (A.card : ℝ) := by
  rw [← sum_norm_setInd A]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases hx : x ∈ A
  · rw [setInd_of_mem hx, norm_one, one_pow]
  · rw [setInd_of_notMem hx, norm_zero, sq, mul_zero]

/-- Normalized counting density `|A| / |G|` of a finset `A ⊆ G` in a finite type `G`. -/
noncomputable def setDensity {G : Type*} [Fintype G] (A : Finset G) : ℝ :=
  (A.card : ℝ) / (Fintype.card G : ℝ)

/-- Density of the empty finset is `0`. -/
@[scoped simp]
lemma setDensity_empty {G : Type*} [Fintype G] :
    setDensity (∅ : Finset G) = 0 := by
  rw [setDensity, Finset.card_empty, Nat.cast_zero, zero_div]

/-- `setDensity A` is always nonnegative. -/
theorem setDensity_nonneg {G : Type*} [Fintype G] (A : Finset G) :
    0 ≤ setDensity A :=
  div_nonneg (Nat.cast_nonneg A.card) (Nat.cast_nonneg (Fintype.card G))

/-- `setDensity A` is at most `1`. -/
theorem setDensity_le_one {G : Type*} [Fintype G] (A : Finset G) :
    setDensity A ≤ 1 := by
  rw [setDensity]
  by_cases hG : Fintype.card G = 0
  · rw [hG, Nat.cast_zero, div_zero]
    exact zero_le_one
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hG))]
    exact Nat.cast_le.mpr (Finset.card_le_univ A)

/-- On a nonempty finite type `G`, `setDensity A` is strictly positive whenever `A` is
nonempty. -/
theorem setDensity_pos {G : Type*} [Fintype G] [Nonempty G] {A : Finset G} (hA : A.Nonempty) :
    0 < setDensity A :=
  div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA)) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Every `ThreeAPFree` finset `A` in a nontrivial finite additive group satisfies
`setDensity A < 1`. -/
theorem setDensity_lt_one_of_threeAPFree {G : Type*} [AddGroup G] [Fintype G]
    (hCard : 1 < Fintype.card G) {A : Finset G} (hFree : ThreeAPFree (A : Set G)) :
    setDensity A < 1 := by
  rw [setDensity, div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hCard))]
  exact Nat.cast_lt.mpr (card_lt_of_threeAPFree_of_one_lt_card hCard hFree)

/-- Normalized Fourier coefficient
`f̂(ψ) = |G|⁻¹ ∑_{x ∈ G} f(x) conj(ψ(x))` of `f : G → ℂ` at an additive character
`ψ : AddChar G ℂ`. -/
noncomputable def progFourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * starRingEnd ℂ (ψ x)

/-- At the trivial character `ψ = 0`, `progFourierCoeff f 0` equals the normalized expectation of
`f` over `G`. -/
theorem progFourierCoeff_zero_char {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    progFourierCoeff f 0 = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x := by
  simp only [progFourierCoeff, AddChar.zero_apply, map_one, mul_one]

/-- At the trivial character `ψ = 0`, the Fourier coefficient of `setInd A` equals the complex
cast of `setDensity A`. -/
theorem progFourierCoeff_setInd_zero {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    progFourierCoeff (setInd A) 0 = (setDensity A : ℂ) := by
  rw [progFourierCoeff_zero_char, sum_setInd, setDensity]
  push_cast
  ring

/-- Uniform `L¹` bound on `progFourierCoeff`: `‖progFourierCoeff f ψ‖ ≤ |G|⁻¹ ∑ x, ‖f x‖`. -/
theorem norm_progFourierCoeff_le {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (ψ : AddChar G ℂ) :
    ‖progFourierCoeff f ψ‖ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ := by
  rw [progFourierCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card G)))
  refine (norm_sum_le Finset.univ _).trans_eq ?_
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [norm_mul, RCLike.norm_conj, ψ.norm_apply x, mul_one]

/-- Every Fourier coefficient of `setInd A` is bounded in norm by `setDensity A`. -/
theorem norm_progFourierCoeff_setInd_le {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    ‖progFourierCoeff (setInd A) ψ‖ ≤ setDensity A := by
  refine (norm_progFourierCoeff_le (setInd A) ψ).trans_eq ?_
  rw [sum_norm_setInd, setDensity, div_eq_inv_mul]

/-- Character orthogonality identity for `conj (ψ x) * ψ y` summed over `ψ : AddChar G ℂ`. -/
private lemma sum_conj_mul_apply_eq_ite {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x y : G) :
    (∑ ψ : AddChar G ℂ, starRingEnd ℂ (ψ x) * ψ y) =
      if y = x then (Fintype.card G : ℂ) else 0 := by
  have hterm :
      (∑ ψ : AddChar G ℂ, starRingEnd ℂ (ψ x) * ψ y) =
        ∑ ψ : AddChar G ℂ, ψ (y - x) := by
    refine Finset.sum_congr rfl ?_
    intro ψ _
    rw [← ψ.map_neg_eq_conj x, ← ψ.map_add_eq_mul (-x) y, neg_add_eq_sub]
  rw [hterm, AddChar.sum_apply_eq_ite (y - x)]
  simp only [sub_eq_zero]

/-- Plancherel's identity on a finite additive commutative group `G`:
`∑_ψ f̂(ψ) conj(ĝ(ψ)) = |G|⁻¹ ∑_x f(x) conj(g(x))`. -/
theorem sum_progFourierCoeff_mul_conj {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) :
    (∑ ψ : AddChar G ℂ, progFourierCoeff f ψ * starRingEnd ℂ (progFourierCoeff g ψ)) =
      (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * starRingEnd ℂ (g x) := by
  classical
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexpand :
      (∑ ψ : AddChar G ℂ, progFourierCoeff f ψ * starRingEnd ℂ (progFourierCoeff g ψ)) =
        (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
          ∑ ψ : AddChar G ℂ, ∑ x : G, ∑ y : G,
            f x * starRingEnd ℂ (g y) * (starRingEnd ℂ (ψ x) * ψ y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ψ _ ↦ ?_)
    simp only [progFourierCoeff, map_mul, map_inv₀, Complex.conj_natCast, map_sum,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hprod :
        ((∑ x : G, f x * (starRingEnd ℂ) (ψ x)) * ∑ y : G, (starRingEnd ℂ) (g y) * ψ y) =
          ∑ x : G, ∑ y : G, f x * starRingEnd ℂ (g y) * (starRingEnd ℂ (ψ x) * ψ y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [← hprod]
    ring
  rw [hexpand, Finset.sum_comm]
  have hinner :
      (∑ x : G, ∑ ψ : AddChar G ℂ, ∑ y : G,
          f x * starRingEnd ℂ (g y) * (starRingEnd ℂ (ψ x) * ψ y)) =
        (Fintype.card G : ℂ) * ∑ x : G, f x * starRingEnd ℂ (g x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.sum_comm]
    have hy :
        (∑ y : G, ∑ ψ : AddChar G ℂ,
            f x * starRingEnd ℂ (g y) * (starRingEnd ℂ (ψ x) * ψ y)) =
          ∑ y : G, if y = x then f x * starRingEnd ℂ (g y) * (Fintype.card G : ℂ) else 0 := by
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      rw [← Finset.mul_sum, sum_conj_mul_apply_eq_ite x y]
      split_ifs
      · rfl
      · exact mul_zero _
    rw [hy, Finset.sum_ite_eq' Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [hinner]
  field_simp [hcard_ne]

/-- Parseval's identity on a finite additive commutative group `G`:
`∑_ψ ‖f̂(ψ)‖² = |G|⁻¹ ∑_x ‖f(x)‖²`. -/
theorem sum_norm_progFourierCoeff_sq {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (∑ ψ : AddChar G ℂ, ‖progFourierCoeff f ψ‖ ^ 2) =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ ^ 2 := by
  have hplan := sum_progFourierCoeff_mul_conj f f
  have hlhs :
      (∑ ψ : AddChar G ℂ, progFourierCoeff f ψ * starRingEnd ℂ (progFourierCoeff f ψ)) =
        ((∑ ψ : AddChar G ℂ, ‖progFourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl (fun ψ _ ↦ Complex.mul_conj' (progFourierCoeff f ψ))
  have hrhs :
      (Fintype.card G : ℂ)⁻¹ * (∑ x : G, f x * starRingEnd ℂ (f x)) =
        (((Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 1
    exact Finset.sum_congr rfl (fun x _ ↦ Complex.mul_conj' (f x))
  rw [hlhs, hrhs] at hplan
  exact Complex.ofReal_injective hplan

/-- Parseval's identity specialized to a set indicator `setInd A`:
`∑_ψ ‖(setInd A)^(ψ)‖² = setDensity A`. -/
theorem sum_norm_progFourierCoeff_setInd_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    (∑ ψ : AddChar G ℂ, ‖progFourierCoeff (setInd A) ψ‖ ^ 2) = setDensity A := by
  rw [sum_norm_progFourierCoeff_sq (setInd A), sum_norm_setInd_sq A, setDensity, div_eq_inv_mul]

/-- Exact `L²` Fourier mass on nontrivial characters:
`∑_{ψ ≠ 0} ‖(setInd A)^(ψ)‖² = setDensity A - setDensity A ^ 2`. -/
theorem sum_nonzero_norm_progFourierCoeff_setInd_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    (∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖progFourierCoeff (setInd A) ψ‖ ^ 2) =
      setDensity A - setDensity A ^ 2 := by
  have hsplit :=
    Finset.add_sum_erase Finset.univ
      (fun ψ : AddChar G ℂ ↦ ‖progFourierCoeff (setInd A) ψ‖ ^ 2)
      (Finset.mem_univ (0 : AddChar G ℂ))
  rw [sum_norm_progFourierCoeff_setInd_sq A] at hsplit
  rw [progFourierCoeff_setInd_zero A, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsplit
  linarith

/-- Upper bound `∑_{ψ ≠ 0} ‖(setInd A)^(ψ)‖² ≤ setDensity A` on nontrivial Fourier mass. -/
theorem sum_nonzero_norm_progFourierCoeff_setInd_sq_le {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    (∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖progFourierCoeff (setInd A) ψ‖ ^ 2) ≤
      setDensity A := by
  rw [sum_nonzero_norm_progFourierCoeff_setInd_sq A]
  linarith [sq_nonneg (setDensity A)]

/-- Normalized trilinear progression form
`|G|⁻² ∑_{x, y, z : x + z = y + y} f₁(x) conj(f₂(y)) f₃(z)` counting weighted 3-term arithmetic
progressions on a finite additive commutative group `G`. -/
noncomputable def trilinearProgForm {G : Type*} [AddCommGroup G] [Fintype G]
    (f₁ f₂ f₃ : G → ℂ) : ℂ :=
  ((Fintype.card G : ℂ) ^ 2)⁻¹ *
    ∑ x : G, ∑ y : G, ∑ z : G,
      @ite ℂ (x + z = y + y) (Classical.propDecidable _)
        (f₁ x * starRingEnd ℂ (f₂ y) * f₃ z) 0

/-- Character orthogonality detection of the progression relation `x + z = y + y`:
`∑_ψ conj(ψ(x)) * (ψ + ψ)(y) * conj(ψ(z)) = |G| · [x + z = y + y]`. -/
private lemma sum_addChar_three_prog_eq_ite {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (x y z : G) :
    (∑ ψ : AddChar G ℂ, starRingEnd ℂ (ψ x) * (ψ + ψ) y * starRingEnd ℂ (ψ z)) =
      if x + z = y + y then (Fintype.card G : ℂ) else 0 := by
  have hterm :
      (∑ ψ : AddChar G ℂ, starRingEnd ℂ (ψ x) * (ψ + ψ) y * starRingEnd ℂ (ψ z)) =
        ∑ ψ : AddChar G ℂ, ψ ((y + y) - (x + z)) := by
    refine Finset.sum_congr rfl ?_
    intro ψ _
    rw [← ψ.map_neg_eq_conj x, ← ψ.map_neg_eq_conj z]
    rw [AddChar.add_apply, ← ψ.map_add_eq_mul y y]
    rw [← ψ.map_add_eq_mul (-x) (y + y), ← ψ.map_add_eq_mul (-x + (y + y)) (-z)]
    have harg : -x + (y + y) + -z = (y + y) - (x + z) := by abel
    rw [harg]
  rw [hterm, AddChar.sum_apply_eq_ite ((y + y) - (x + z))]
  simp only [sub_eq_zero, eq_comm]

/-- Trilinear Fourier identity for three-term arithmetic progressions:
`trilinearProgForm f₁ f₂ f₃ = ∑_ψ f̂₁(ψ) conj(f̂₂(ψ + ψ)) f̂₃(ψ)`. -/
theorem trilinearProgForm_eq_fourier_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (f₁ f₂ f₃ : G → ℂ) :
    trilinearProgForm f₁ f₂ f₃ =
      ∑ ψ : AddChar G ℂ,
        progFourierCoeff f₁ ψ * starRingEnd ℂ (progFourierCoeff f₂ (ψ + ψ)) *
          progFourierCoeff f₃ ψ := by
  classical
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrhs :
      (∑ ψ : AddChar G ℂ,
          progFourierCoeff f₁ ψ * starRingEnd ℂ (progFourierCoeff f₂ (ψ + ψ)) *
            progFourierCoeff f₃ ψ) =
        (Fintype.card G : ℂ)⁻¹ ^ 3 *
          ∑ ψ : AddChar G ℂ, ∑ x : G, ∑ y : G, ∑ z : G,
            f₁ x * starRingEnd ℂ (f₂ y) * f₃ z *
              (starRingEnd ℂ (ψ x) * (ψ + ψ) y * starRingEnd ℂ (ψ z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ψ _
    simp only [progFourierCoeff, map_mul, map_inv₀, Complex.conj_natCast, map_sum,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have htriple :
        (∑ x : G, f₁ x * (starRingEnd ℂ) (ψ x)) *
            (∑ y : G, (starRingEnd ℂ) (f₂ y) * (ψ + ψ) y) *
            (∑ z : G, f₃ z * (starRingEnd ℂ) (ψ z)) =
          ∑ x : G, ∑ y : G, ∑ z : G,
            f₁ x * starRingEnd ℂ (f₂ y) * f₃ z *
              (starRingEnd ℂ (ψ x) * (ψ + ψ) y * starRingEnd ℂ (ψ z)) := by
      rw [Finset.sum_mul]
      have hxy :
          (∑ x : G, (f₁ x * (starRingEnd ℂ) (ψ x)) *
              ∑ y : G, (starRingEnd ℂ) (f₂ y) * (ψ + ψ) y) =
            ∑ x : G, ∑ y : G,
              f₁ x * (starRingEnd ℂ) (ψ x) * (starRingEnd ℂ (f₂ y) * (ψ + ψ) y) :=
        Finset.sum_congr rfl (fun _ _ ↦ Finset.mul_sum Finset.univ _ _)
      rw [hxy, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [← htriple]
    ring
  rw [hrhs]
  have hswap :
      (∑ ψ : AddChar G ℂ, ∑ x : G, ∑ y : G, ∑ z : G,
          f₁ x * starRingEnd ℂ (f₂ y) * f₃ z *
            (starRingEnd ℂ (ψ x) * (ψ + ψ) y * starRingEnd ℂ (ψ z))) =
        (Fintype.card G : ℂ) *
          ∑ x : G, ∑ y : G, ∑ z : G,
            @ite ℂ (x + z = y + y) (Classical.propDecidable _)
              (f₁ x * starRingEnd ℂ (f₂ y) * f₃ z) 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ ↦ ?_)
    rw [← Finset.mul_sum, sum_addChar_three_prog_eq_ite x y z]
    by_cases hprog : x + z = y + y
    · simp only [hprog, ↓reduceIte]
      ring
    · simp only [hprog, ↓reduceIte, mul_zero]
  rw [hswap, trilinearProgForm]
  field_simp [hcard_ne]

/-- Evaluating `trilinearProgForm` on three finset indicators `setInd A`, `setInd B`, `setInd C`
recovers `(threeProgCount A B C : ℂ) / |G|²`. -/
theorem trilinearProgForm_setInd {G : Type*} [AddCommGroup G] [Fintype G]
    (A B C : Finset G) :
    trilinearProgForm (setInd A) (setInd B) (setInd C) =
      (threeProgCount A B C : ℂ) / (Fintype.card G : ℂ) ^ 2 := by
  rw [trilinearProgForm, div_eq_inv_mul]
  congr 1
  have htriple :
      (∑ x : G, ∑ y : G, ∑ z : G,
          @ite ℂ (x + z = y + y) (Classical.propDecidable _)
            (setInd A x * starRingEnd ℂ (setInd B y) * setInd C z) 0) =
        ∑ t ∈ Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ),
          @ite ℂ (t ∈ threeProgTriples A B C) (Classical.propDecidable _) (1 : ℂ) 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro y _
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [conj_setInd]
    by_cases hmem : x ∈ A ∧ y ∈ B ∧ z ∈ C
    · by_cases hp : x + z = y + y
      · have hm : (x, y, z) ∈ threeProgTriples A B C :=
          mk_mem_threeProgTriples.mpr ⟨hmem.1, hmem.2.1, hmem.2.2, hp⟩
        simp only [hp, hm, ↓reduceIte, setInd_of_mem hmem.1, setInd_of_mem hmem.2.1,
          setInd_of_mem hmem.2.2, mul_one]
      · have hm : (x, y, z) ∉ threeProgTriples A B C := by
          rw [mk_mem_threeProgTriples]
          tauto
        simp only [hp, hm, ↓reduceIte]
    · have hm : (x, y, z) ∉ threeProgTriples A B C := by
        rw [mk_mem_threeProgTriples]
        tauto
      have hzero : setInd A x * setInd B y * setInd C z = 0 := by
        by_cases hx : x ∈ A
        · by_cases hy : y ∈ B
          · have hz : z ∉ C := fun hz ↦ hmem ⟨hx, hy, hz⟩
            rw [setInd_of_notMem hz, mul_zero]
          · rw [setInd_of_notMem hy, mul_zero, zero_mul]
        · rw [setInd_of_notMem hx, zero_mul, zero_mul]
      simp only [hm, hzero, ite_self, ↓reduceIte]
  rw [htriple]
  have hsub :
      (∑ t ∈ Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ),
          @ite ℂ (t ∈ threeProgTriples A B C) (Classical.propDecidable _) (1 : ℂ) 0) =
        ∑ t ∈ threeProgTriples A B C,
          @ite ℂ (t ∈ threeProgTriples A B C) (Classical.propDecidable _) (1 : ℂ) 0 := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro t _
      rw [Finset.mem_product, Finset.mem_product]
      exact ⟨Finset.mem_univ t.1, Finset.mem_univ t.2.1, Finset.mem_univ t.2.2⟩
    · intro t _ ht
      simp only [ht, ↓reduceIte]
  rw [hsub]
  have hones :
      (∑ t ∈ threeProgTriples A B C,
          @ite ℂ (t ∈ threeProgTriples A B C) (Classical.propDecidable _) (1 : ℂ) 0) =
        ∑ _t ∈ threeProgTriples A B C, (1 : ℂ) :=
    Finset.sum_congr rfl (fun _ ht ↦ by simp only [ht, ↓reduceIte])
  rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one, ← threeProgCount]

/-- General trilinear Fourier representation of `threeProgCount A B C` for three subsets
`A, B, C ⊆ G`. -/
theorem threeProgCount_fourier_identity_general {G : Type*} [AddCommGroup G] [Fintype G]
    (A B C : Finset G) :
    ((threeProgCount A B C : ℂ) / (Fintype.card G : ℂ) ^ 2) =
      ∑ ψ : AddChar G ℂ,
        progFourierCoeff (setInd A) ψ *
          starRingEnd ℂ (progFourierCoeff (setInd B) (ψ + ψ)) *
          progFourierCoeff (setInd C) ψ := by
  rw [← trilinearProgForm_setInd A B C]
  exact trilinearProgForm_eq_fourier_sum (setInd A) (setInd B) (setInd C)

/-- Diagonal trilinear Fourier identity for three-term progressions in `A ⊆ G`:
`(threeProgCount A A A : ℂ) / |G|² = ∑_ψ f̂_A(ψ)² conj(f̂_A(ψ + ψ))`. -/
theorem threeProgCount_fourier_identity {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    ((threeProgCount A A A : ℂ) / (Fintype.card G : ℂ) ^ 2) =
      ∑ ψ : AddChar G ℂ,
        progFourierCoeff (setInd A) ψ ^ 2 *
          starRingEnd ℂ (progFourierCoeff (setInd A) (ψ + ψ)) := by
  rw [threeProgCount_fourier_identity_general A A A]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

end TrilinearFourier

/-! ### Uniformity control and Roth--Meshulam nonzero Fourier coefficient extraction -/

section RothMeshulamExtraction

/-- Exact isolation of the main density term `setDensity A ^ 3` (`ψ = 0`) from the nontrivial
character sum (`ψ ≠ 0`) in `threeProgCount A A A`. -/
theorem threeProgCount_sub_density_cube_eq_nonzero_fourier
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    (((setDensity A ^ 3 - (threeProgCount A A A : ℝ) / (Fintype.card G : ℝ) ^ 2 : ℝ) : ℂ)) =
      - ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
          progFourierCoeff (setInd A) ψ ^ 2 *
            starRingEnd ℂ (progFourierCoeff (setInd A) (ψ + ψ)) := by
  have hsplit :=
    Finset.add_sum_erase Finset.univ
      (fun ψ : AddChar G ℂ ↦
        progFourierCoeff (setInd A) ψ ^ 2 *
          starRingEnd ℂ (progFourierCoeff (setInd A) (ψ + ψ)))
      (Finset.mem_univ (0 : AddChar G ℂ))
  rw [← threeProgCount_fourier_identity A] at hsplit
  rw [add_zero, progFourierCoeff_setInd_zero A, Complex.conj_ofReal] at hsplit
  push_cast
  rw [← hsplit]
  ring

/-- Fourier uniformity bound for three-term progressions in an arbitrary subset `A ⊆ G`:
`|setDensity A ^ 3 - threeProgCount A A A / |G|²| ≤ ∑_{ψ ≠ 0} ‖f̂_A(ψ)‖² ‖f̂_A(ψ + ψ)‖`. -/
theorem abs_setDensity_cube_sub_threeProgCount_le {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    |setDensity A ^ 3 - (threeProgCount A A A : ℝ) / (Fintype.card G : ℝ) ^ 2| ≤
      ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖progFourierCoeff (setInd A) ψ‖ ^ 2 *
          ‖progFourierCoeff (setInd A) (ψ + ψ)‖ := by
  have hid := congrArg norm (threeProgCount_sub_density_cube_eq_nonzero_fourier A)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_neg] at hid
  rw [hid]
  refine (norm_sum_le (Finset.univ.erase (0 : AddChar G ℂ)) _).trans_eq ?_
  refine Finset.sum_congr rfl ?_
  intro ψ _
  rw [norm_mul, norm_pow, RCLike.norm_conj]

/-- For a `ThreeAPFree` subset `A ⊆ G`, `threeProgCount A A A = A.card` forces the nontrivial
Fourier sum to be bounded below by `setDensity A ^ 3 - setDensity A * |G|⁻¹`. -/
theorem setDensity_cube_sub_inv_card_le_nonzero_fourier {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hFree : ThreeAPFree (A : Set G)) :
    setDensity A ^ 3 - setDensity A * (Fintype.card G : ℝ)⁻¹ ≤
      ∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖progFourierCoeff (setInd A) ψ‖ ^ 2 *
          ‖progFourierCoeff (setInd A) (ψ + ψ)‖ := by
  have hcard : threeProgCount A A A = A.card :=
    (threeAPFree_iff_threeProgCount_eq_card A).mp hFree
  have hterm :
      (threeProgCount A A A : ℝ) / (Fintype.card G : ℝ) ^ 2 =
        setDensity A * (Fintype.card G : ℝ)⁻¹ := by
    rw [hcard, setDensity, sq, div_mul_eq_div_div, div_eq_mul_inv]
  have habs := abs_setDensity_cube_sub_threeProgCount_le A
  rw [hterm] at habs
  exact (le_abs_self _).trans habs

/-- Refined Roth--Meshulam Fourier extraction retaining the full Parseval factor
`1 - setDensity A` on the right-hand side. -/
theorem exists_nonzero_addChar_large_fourier_refined {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) (hCard : 1 < Fintype.card G)
    {A : Finset G} (hA : A.Nonempty) (hFree : ThreeAPFree (A : Set G)) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧
      setDensity A ^ 2 - (Fintype.card G : ℝ)⁻¹ ≤
        (1 - setDensity A) * ‖progFourierCoeff (setInd A) ψ‖ := by
  have hEraseCard : 0 < (Finset.univ.erase (0 : AddChar G ℂ)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : AddChar G ℂ)), Finset.card_univ,
      AddChar.card_eq]
    omega
  obtain ⟨ψ₀, hψ₀_mem, hψ₀_max⟩ :=
    Finset.exists_max_image (Finset.univ.erase (0 : AddChar G ℂ))
      (fun γ ↦ ‖progFourierCoeff (setInd A) γ‖) (Finset.card_pos.mp hEraseCard)
  refine ⟨ψ₀, Finset.ne_of_mem_erase hψ₀_mem, ?_⟩
  have hsum_le :
      (∑ ψ ∈ Finset.univ.erase (0 : AddChar G ℂ),
          ‖progFourierCoeff (setInd A) ψ‖ ^ 2 *
            ‖progFourierCoeff (setInd A) (ψ + ψ)‖) ≤
        (setDensity A - setDensity A ^ 2) * ‖progFourierCoeff (setInd A) ψ₀‖ := by
    rw [← sum_nonzero_norm_progFourierCoeff_setInd_sq A, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro ψ hψ
    have h2ψ_ne : ψ + ψ ≠ 0 :=
      addChar_add_self_ne_zero_of_odd_card hOdd (Finset.ne_of_mem_erase hψ)
    have h2ψ_mem : ψ + ψ ∈ Finset.univ.erase (0 : AddChar G ℂ) :=
      Finset.mem_erase.mpr ⟨h2ψ_ne, Finset.mem_univ (ψ + ψ)⟩
    exact mul_le_mul_of_nonneg_left (hψ₀_max (ψ + ψ) h2ψ_mem)
      (sq_nonneg ‖progFourierCoeff (setInd A) ψ‖)
  have hpos_α : 0 < setDensity A := setDensity_pos hA
  have hmul :
      setDensity A * (setDensity A ^ 2 - (Fintype.card G : ℝ)⁻¹) ≤
        setDensity A * ((1 - setDensity A) * ‖progFourierCoeff (setInd A) ψ₀‖) := by
    calc
      setDensity A * (setDensity A ^ 2 - (Fintype.card G : ℝ)⁻¹)
        = setDensity A ^ 3 - setDensity A * (Fintype.card G : ℝ)⁻¹ := by ring
      _ ≤ (setDensity A - setDensity A ^ 2) * ‖progFourierCoeff (setInd A) ψ₀‖ :=
          (setDensity_cube_sub_inv_card_le_nonzero_fourier hFree).trans hsum_le
      _ = setDensity A * ((1 - setDensity A) * ‖progFourierCoeff (setInd A) ψ₀‖) := by ring
  exact le_of_mul_le_mul_left hmul hpos_α

/-- **Meshulam's Nonzero Fourier Coefficient Theorem**: on a nontrivial finite additive
commutative group `G` of odd cardinality, every nonempty `ThreeAPFree` finset `A ⊆ G` possesses a
nonzero character `ψ : AddChar G ℂ` such that
`setDensity A ^ 2 - (Fintype.card G : ℝ)⁻¹ ≤ ‖progFourierCoeff (setInd A) ψ‖`. -/
theorem exists_nonzero_addChar_large_fourier {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) (hCard : 1 < Fintype.card G)
    {A : Finset G} (hA : A.Nonempty) (hFree : ThreeAPFree (A : Set G)) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧
      setDensity A ^ 2 - (Fintype.card G : ℝ)⁻¹ ≤ ‖progFourierCoeff (setInd A) ψ‖ := by
  obtain ⟨ψ, hψ_ne, hRef⟩ :=
    exists_nonzero_addChar_large_fourier_refined hOdd hCard hA hFree
  refine ⟨ψ, hψ_ne, ?_⟩
  nlinarith [setDensity_nonneg A, norm_nonneg (progFourierCoeff (setInd A) ψ)]

/-- Strict half-square Fourier bias bound: when `Odd (Fintype.card G)`, `ThreeAPFree A`, and
`2 < setDensity A ^ 2 * Fintype.card G`, there exists `ψ ≠ 0` satisfying
`setDensity A ^ 2 / 2 < ‖progFourierCoeff (setInd A) ψ‖`. -/
theorem exists_nonzero_addChar_gt_half_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) {A : Finset G} (hFree : ThreeAPFree (A : Set G))
    (hDense : 2 < setDensity A ^ 2 * (Fintype.card G : ℝ)) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧
      setDensity A ^ 2 / 2 < ‖progFourierCoeff (setInd A) ψ‖ := by
  have hA : A.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, setDensity_empty] at hDense
    norm_num at hDense
  have hCard : 1 < Fintype.card G := by
    by_contra hle
    push Not at hle
    have hcard_le : (Fintype.card G : ℝ) ≤ 1 := Nat.cast_le_one.mpr hle
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg (Fintype.card G)
    have hα_le : setDensity A ^ 2 ≤ 1 := by
      nlinarith [setDensity_nonneg A, setDensity_le_one A]
    have hprod_le : setDensity A ^ 2 * (Fintype.card G : ℝ) ≤ 1 := by
      nlinarith [sq_nonneg (setDensity A)]
    linarith
  obtain ⟨ψ, hψ_ne, hψ_bound⟩ := exists_nonzero_addChar_large_fourier hOdd hCard hA hFree
  refine ⟨ψ, hψ_ne, ?_⟩
  have hposG : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt hCard)
  have hinv_lt : (Fintype.card G : ℝ)⁻¹ < setDensity A ^ 2 / 2 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hposG two_pos]
    linarith
  linarith

/-- Contrapositive Fourier uniformity upper bound on `setDensity A`: if `Odd (Fintype.card G)`,
`1 < Fintype.card G`, `ThreeAPFree A`, and every nonzero character satisfies
`‖progFourierCoeff (setInd A) ψ‖ ≤ η`, then `setDensity A ^ 2 ≤ η + (Fintype.card G : ℝ)⁻¹`. -/
theorem density_sq_le_of_fourier_uniform_of_threeAPFree {G : Type*} [AddCommGroup G] [Fintype G]
    (hOdd : Odd (Fintype.card G)) (hCard : 1 < Fintype.card G)
    {A : Finset G} (hFree : ThreeAPFree (A : Set G)) {η : ℝ} (hη : 0 ≤ η)
    (hUnif : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖progFourierCoeff (setInd A) ψ‖ ≤ η) :
    setDensity A ^ 2 ≤ η + (Fintype.card G : ℝ)⁻¹ := by
  by_cases hA : A.Nonempty
  · obtain ⟨ψ, hψ_ne, hψ_large⟩ := exists_nonzero_addChar_large_fourier hOdd hCard hA hFree
    have hψ_ub : ‖progFourierCoeff (setInd A) ψ‖ ≤ η := hUnif ψ hψ_ne
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, setDensity_empty]
    have hinv : 0 ≤ (Fintype.card G : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card G))
    nlinarith

end RothMeshulamExtraction

/-! ### Concrete ternary cap witnesses and characteristic-2 sharpness counterexamples -/

section ConcreteWitnessesAndSharpness

/-- The two-element subset `{0, 1}` of `ZMod 3` is `ThreeAPFree`. -/
theorem threeAPFree_pair_zmod3 :
    ThreeAPFree (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)) := by
  intro a ha b hb c hc habc
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · rfl
    · rcases hc with rfl | rfl
      · exact absurd habc (by decide)
      · exact absurd habc (by decide)
  · rcases hb with rfl | rfl
    · rcases hc with rfl | rfl
      · exact absurd habc (by decide)
      · exact absurd habc (by decide)
    · rfl

/-- The binary cube `{0, 1}^n ⊆ Fin n → ZMod 3` of `{0, 1}`-valued vectors in `(ℤ/3ℤ)^n`. -/
def binaryCubeZMod3 (n : ℕ) : Finset (Fin n → ZMod 3) :=
  Fintype.piFinset (fun _ : Fin n ↦ ({0, 1} : Finset (ZMod 3)))

/-- The binary cube `binaryCubeZMod3 n` has cardinality `2 ^ n`. -/
theorem binaryCubeZMod3_card (n : ℕ) :
    (binaryCubeZMod3 n).card = 2 ^ n := by
  rw [binaryCubeZMod3, Fintype.card_piFinset]
  have hpair : ({0, 1} : Finset (ZMod 3)).card = 2 := by decide
  rw [hpair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For every dimension `n : ℕ`, `binaryCubeZMod3 n` in `Fin n → ZMod 3` is `ThreeAPFree`. -/
theorem threeAPFree_binaryCubeZMod3 (n : ℕ) :
    ThreeAPFree ((binaryCubeZMod3 n : Finset (Fin n → ZMod 3)) : Set (Fin n → ZMod 3)) := by
  rw [binaryCubeZMod3, Fintype.coe_piFinset]
  exact threeAPFree_pi (fun _ ↦ threeAPFree_pair_zmod3)

/-- The canonical 4-point cap `{(0, 0), (1, 0), (0, 1), (1, 1)}` in `Fin 2 → ZMod 3`. -/
def capFourZMod3 : Finset (Fin 2 → ZMod 3) :=
  binaryCubeZMod3 2

/-- Explicit 4-element roster of `capFourZMod3` in `Fin 2 → ZMod 3`. -/
theorem capFourZMod3_eq_explicit :
    capFourZMod3 = {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
  ext v
  rw [capFourZMod3, binaryCubeZMod3, Fintype.mem_piFinset]
  simp only [Fin.forall_fin_two, Finset.mem_insert, Finset.mem_singleton]
  have hv_eta : v = ![v 0, v 1] := by
    ext i
    fin_cases i
    · rfl
    · rfl
  constructor
  · rintro ⟨h0 | h0, h1 | h1⟩
    · exact Or.inl (by rw [hv_eta, h0, h1])
    · exact Or.inr (Or.inr (Or.inl (by rw [hv_eta, h0, h1])))
    · exact Or.inr (Or.inl (by rw [hv_eta, h0, h1]))
    · exact Or.inr (Or.inr (Or.inr (by rw [hv_eta, h0, h1])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩

/-- `capFourZMod3` has cardinality `4`. -/
theorem capFourZMod3_card :
    capFourZMod3.card = 4 := by
  rw [capFourZMod3, binaryCubeZMod3_card]
  norm_num

/-- `capFourZMod3` is `ThreeAPFree` in `Fin 2 → ZMod 3`. -/
theorem threeAPFree_capFourZMod3 :
    ThreeAPFree (capFourZMod3 : Set (Fin 2 → ZMod 3)) :=
  threeAPFree_binaryCubeZMod3 2

/-- `capFourZMod3` has exactly `4` three-term progressions (the `4` diagonal triples). -/
theorem threeProgCount_capFourZMod3 :
    threeProgCount capFourZMod3 capFourZMod3 capFourZMod3 = 4 := by
  rw [(threeAPFree_iff_threeProgCount_eq_card capFourZMod3).mp threeAPFree_capFourZMod3]
  exact capFourZMod3_card

/-- Lower bound `4 ≤ addRothNumber univ` on the additive Roth number of `Fin 2 → ZMod 3`. -/
theorem four_le_addRothNumber_fin2_zmod3 :
    4 ≤ addRothNumber (Finset.univ : Finset (Fin 2 → ZMod 3)) := by
  rw [← capFourZMod3_card]
  exact threeAPFree_capFourZMod3.le_addRothNumber (Finset.subset_univ capFourZMod3)

/-- Evaluation of `doubleAddEquiv` on `1 : ZMod 3`. -/
theorem doubleAddEquiv_zmod3_one :
    doubleAddEquiv (by decide : Odd (Fintype.card (ZMod 3))) (1 : ZMod 3) = 2 := by
  rw [doubleAddEquiv_apply]
  decide

/-- Inverse evaluation `(doubleAddEquiv _).symm 1 = 2` in `ZMod 3` (`2 + 2 = 1`). -/
theorem doubleAddEquiv_zmod3_symm_one :
    (doubleAddEquiv (by decide : Odd (Fintype.card (ZMod 3)))).symm (1 : ZMod 3) = 2 := by
  apply (doubleAddEquiv (by decide : Odd (Fintype.card (ZMod 3)))).injective
  rw [AddEquiv.apply_symm_apply, doubleAddEquiv_apply]
  decide

/-- Concrete evaluation of `threeProgTriples` on `{1} ⊆ ZMod 3`. -/
theorem threeProgTriples_singleton_zmod3 :
    threeProgTriples ({(1 : ZMod 3)} : Finset (ZMod 3)) {1} {1} = {(1, 1, 1)} := by
  ext ⟨a, b, c⟩
  rw [mk_mem_threeProgTriples]
  simp only [Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl, _⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `threeProgTriples` on `capFourZMod3` is nonempty. -/
theorem threeProgTriples_capFourZMod3_nonempty :
    (threeProgTriples capFourZMod3 capFourZMod3 capFourZMod3).Nonempty := by
  rw [← Finset.card_pos, ← threeProgCount, threeProgCount_capFourZMod3]
  decide

/-- Concrete evaluation `setInd capFourZMod3 0 = 1`. -/
theorem setInd_capFourZMod3_zero :
    setInd capFourZMod3 (0 : Fin 2 → ZMod 3) = 1 := by
  apply setInd_of_mem
  rw [capFourZMod3, binaryCubeZMod3, Fintype.mem_piFinset]
  intro _
  simp only [Pi.zero_apply, Finset.mem_insert, Finset.mem_singleton, true_or]

/-- Sum of `setInd capFourZMod3` over `Fin 2 → ZMod 3` equals `4`. -/
theorem sum_setInd_capFourZMod3 :
    (∑ x : Fin 2 → ZMod 3, setInd capFourZMod3 x) = 4 := by
  rw [sum_setInd, capFourZMod3_card]
  norm_num

/-- Density of `capFourZMod3 ⊆ Fin 2 → ZMod 3` equals `4 / 9`. -/
theorem setDensity_capFourZMod3 :
    setDensity capFourZMod3 = 4 / 9 := by
  rw [setDensity, capFourZMod3_card]
  have hG : Fintype.card (Fin 2 → ZMod 3) = 9 := by decide
  rw [hG]
  norm_num

/-- Cardinality of `binaryCubeZMod3 3` equals `8`. -/
theorem binaryCubeZMod3_three_card :
    (binaryCubeZMod3 3).card = 8 :=
  binaryCubeZMod3_card 3

/-- Density of the 8-point cap `binaryCubeZMod3 3 ⊆ Fin 3 → ZMod 3` equals `8 / 27`. -/
theorem setDensity_cubeEightZMod3 :
    setDensity (binaryCubeZMod3 3) = 8 / 27 := by
  rw [setDensity, binaryCubeZMod3_three_card]
  have hG : Fintype.card (Fin 3 → ZMod 3) = 27 := by decide
  rw [hG]
  norm_num

/-- Zero-frequency Fourier coefficient of `setInd capFourZMod3` equals `4 / 9`. -/
theorem progFourierCoeff_capFourZMod3_zero :
    progFourierCoeff (setInd capFourZMod3) 0 = 4 / 9 := by
  rw [progFourierCoeff_setInd_zero, setDensity_capFourZMod3]
  norm_num

/-- Unconditional Fourier bias witness on `capFourZMod3 ⊆ Fin 2 → ZMod 3`: there exists a
nonzero character `ψ` with `‖f̂(ψ)‖ ≥ 7 / 81`. -/
theorem exists_nonzero_fourier_capFourZMod3 :
    ∃ ψ : AddChar (Fin 2 → ZMod 3) ℂ, ψ ≠ 0 ∧
      (7 / 81 : ℝ) ≤ ‖progFourierCoeff (setInd capFourZMod3) ψ‖ := by
  have hne : capFourZMod3.Nonempty := by
    rw [← Finset.card_pos, capFourZMod3_card]
    decide
  obtain ⟨ψ, hψ_ne, hψ_bound⟩ :=
    exists_nonzero_addChar_large_fourier
      (by decide : Odd (Fintype.card (Fin 2 → ZMod 3)))
      (by decide : 1 < Fintype.card (Fin 2 → ZMod 3))
      hne threeAPFree_capFourZMod3
  refine ⟨ψ, hψ_ne, ?_⟩
  have hG : Fintype.card (Fin 2 → ZMod 3) = 9 := by decide
  rw [setDensity_capFourZMod3, hG] at hψ_bound
  linarith

/-- Unconditional strict half-square Fourier bias witness on `binaryCubeZMod3 3 ⊆ Fin 3 → ZMod 3`
(`(8 / 27)² · 27 = 64 / 27 > 2`). -/
theorem exists_nonzero_fourier_cubeEightZMod3 :
    ∃ ψ : AddChar (Fin 3 → ZMod 3) ℂ, ψ ≠ 0 ∧
      (32 / 729 : ℝ) < ‖progFourierCoeff (setInd (binaryCubeZMod3 3)) ψ‖ := by
  have hG : Fintype.card (Fin 3 → ZMod 3) = 27 := by decide
  have hDense : 2 < setDensity (binaryCubeZMod3 3) ^ 2 * (Fintype.card (Fin 3 → ZMod 3) : ℝ) := by
    rw [setDensity_cubeEightZMod3, hG]
    norm_num
  obtain ⟨ψ, hψ_ne, hψ_gt⟩ :=
    exists_nonzero_addChar_gt_half_sq
      (by decide : Odd (Fintype.card (Fin 3 → ZMod 3)))
      (threeAPFree_binaryCubeZMod3 3) hDense
  refine ⟨ψ, hψ_ne, ?_⟩
  rw [setDensity_cubeEightZMod3] at hψ_gt
  linarith

/-- Concrete evaluation of `trilinearProgForm` on `{0, 1} ⊆ ZMod 3`. -/
theorem trilinearProgForm_pair_zmod3 :
    trilinearProgForm (setInd ({0, 1} : Finset (ZMod 3)))
        (setInd ({0, 1} : Finset (ZMod 3)))
        (setInd ({0, 1} : Finset (ZMod 3))) = 2 / 9 := by
  rw [trilinearProgForm_setInd,
    (threeAPFree_iff_threeProgCount_eq_card ({0, 1} : Finset (ZMod 3))).mp threeAPFree_pair_zmod3,
    ZMod.card 3]
  have hc : ({0, 1} : Finset (ZMod 3)).card = 2 := by decide
  rw [hc]
  norm_num

/-- Concrete evaluation of `trilinearProgForm` on `capFourZMod3 ⊆ Fin 2 → ZMod 3`. -/
theorem trilinearProgForm_capFourZMod3 :
    trilinearProgForm (setInd capFourZMod3) (setInd capFourZMod3) (setInd capFourZMod3) =
      4 / 81 := by
  rw [trilinearProgForm_setInd, threeProgCount_capFourZMod3]
  have hG : Fintype.card (Fin 2 → ZMod 3) = 9 := by decide
  rw [hG]
  norm_num

/-- `ZMod 2` fails the odd-cardinality hypothesis. -/
private theorem not_odd_card_zmod2 :
    ¬ Odd (Fintype.card (ZMod 2)) := by
  decide

/-- For every `1 ≤ n`, `Fin n → ZMod 2` fails the odd-cardinality hypothesis. -/
theorem not_odd_card_pi_zmod2 {n : ℕ} (hn : 1 ≤ n) :
    ¬ Odd (Fintype.card (Fin n → ZMod 2)) := by
  rw [Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k, pow_succ, mul_comm, Nat.not_odd_iff_even]
  exact even_two_mul (2 ^ k)

/-- Every element of `ZMod 2` has `x + x = 0`. -/
theorem zmod2_add_self_eq_zero (x : ZMod 2) :
    x + x = 0 := by
  fin_cases x
  · rfl
  · decide

/-- Every vector in `Fin n → ZMod 2` has `v + v = 0`. -/
theorem pi_zmod2_add_self_eq_zero {n : ℕ} (v : Fin n → ZMod 2) :
    v + v = 0 := by
  ext i
  exact zmod2_add_self_eq_zero (v i)

/-- Every complex additive character `ψ` on `ZMod 2` satisfies `ψ + ψ = 0`. -/
theorem addChar_zmod2_add_self_eq_zero (ψ : AddChar (ZMod 2) ℂ) :
    ψ + ψ = 0 := by
  ext x
  rw [AddChar.add_apply, AddChar.zero_apply, ← ψ.map_add_eq_mul, zmod2_add_self_eq_zero]
  exact ψ.map_zero_eq_one

/-- Every complex additive character `ψ` on `Fin n → ZMod 2` satisfies `ψ + ψ = 0`. -/
theorem addChar_pi_zmod2_add_self_eq_zero {n : ℕ} (ψ : AddChar (Fin n → ZMod 2) ℂ) :
    ψ + ψ = 0 := by
  ext v
  rw [AddChar.add_apply, AddChar.zero_apply, ← ψ.map_add_eq_mul, pi_zmod2_add_self_eq_zero]
  exact ψ.map_zero_eq_one

/-- Character doubling `ψ ↦ ψ + ψ` on `AddChar (ZMod 2) ℂ` is not bijective. -/
theorem not_bijective_addChar_double_zmod2 :
    ¬ Function.Bijective (fun ψ : AddChar (ZMod 2) ℂ ↦ ψ + ψ) := by
  intro hbij
  have hcard : 1 < Fintype.card (AddChar (ZMod 2) ℂ) := by
    rw [AddChar.card_eq]
    decide
  obtain ⟨ψ, hψ_ne⟩ := Fintype.exists_ne_of_one_lt_card hcard (0 : AddChar (ZMod 2) ℂ)
  have heq : ψ + ψ = (0 : AddChar (ZMod 2) ℂ) + 0 := by
    rw [addChar_zmod2_add_self_eq_zero ψ, add_zero]
  exact hψ_ne (hbij.injective heq)

/-- Characteristic-2 counterexample: `{0, 1} ⊆ ZMod 2` fails `ThreeAPFree` because
`0 + 0 = 1 + 1` with `0 ≠ 1`. -/
theorem not_threeAPFree_pair_zmod2 :
    ¬ ThreeAPFree (({0, 1} : Finset (ZMod 2)) : Set (ZMod 2)) := by
  intro hFree
  have h0 : (0 : ZMod 2) ∈ (({0, 1} : Finset (ZMod 2)) : Set (ZMod 2)) := by simp
  have h1 : (1 : ZMod 2) ∈ (({0, 1} : Finset (ZMod 2)) : Set (ZMod 2)) := by simp
  have hsum : (0 : ZMod 2) + 0 = 1 + 1 := by decide
  exact absurd (hFree h0 h1 h0 hsum) (by decide)

/-- In `ZMod 2`, `threeProgCount {0, 1} {0, 1} {0, 1} = 4` (strictly exceeding `|{0, 1}| = 2`
because of the degenerate progressions `(0, 1, 0)` and `(1, 0, 1)`). -/
theorem threeProgCount_pair_zmod2 :
    threeProgCount ({0, 1} : Finset (ZMod 2)) {0, 1} {0, 1} = 4 := by
  rw [threeProgCount, threeProgTriples_eq_filter]
  decide

/-- In `ZMod 2`, `threeProgCount {0, 1} {0, 1} {0, 1}` does not equal `({0, 1}).card`. -/
theorem threeProgCount_pair_zmod2_ne_card :
    threeProgCount ({0, 1} : Finset (ZMod 2)) {0, 1} {0, 1} ≠
      ({0, 1} : Finset (ZMod 2)).card := by
  rw [threeProgCount_pair_zmod2]
  decide

/-- Sharpness of `threeAPFree_iff_eq_outer_of_odd_card` in characteristic `2`: on `ZMod 2`,
`{0, 1}` satisfies `∀ a b c, a + c = b + b → a = c` yet fails `ThreeAPFree`. -/
theorem pair_zmod2_eq_outer_not_threeAPFree :
    (∀ a ∈ ({0, 1} : Finset (ZMod 2)), ∀ b ∈ ({0, 1} : Finset (ZMod 2)),
      ∀ c ∈ ({0, 1} : Finset (ZMod 2)), a + c = b + b → a = c) ∧
      ¬ ThreeAPFree (({0, 1} : Finset (ZMod 2)) : Set (ZMod 2)) := by
  refine ⟨?_, not_threeAPFree_pair_zmod2⟩
  intro a _ b _ c _ habc
  rw [zmod2_add_self_eq_zero b] at habc
  fin_cases a
  · fin_cases c
    · rfl
    · exact absurd habc (by decide)
  · fin_cases c
    · exact absurd habc (by decide)
    · rfl

/-- Every `ThreeAPFree` subset of `Fin n → ZMod 2` has at most one element (`Set.Subsingleton`),
since any `a, b ∈ S` satisfy `a + a = 0 = b + b`. -/
theorem threeAPFree_subsingleton_pi_zmod2 {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hS : ThreeAPFree S) :
    S.Subsingleton := by
  intro a ha b hb
  refine hS ha hb ha ?_
  rw [pi_zmod2_add_self_eq_zero a, pi_zmod2_add_self_eq_zero b]

end ConcreteWitnessesAndSharpness

end MeshulamCapSet.ThreeProgDensity
