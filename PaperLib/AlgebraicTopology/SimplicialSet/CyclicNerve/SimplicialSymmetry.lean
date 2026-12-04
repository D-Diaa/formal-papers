module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.AlgebraicTopology.SimplicialSet.CyclicNerve.ConjugacyTrace
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import TauCeti.Algebra.Group.Conj

import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# Simplicial Bridges, Unit Conjugation Prism Homotopy, and Outer Automorphism Descent

For a monoid `M` and group `G`, this module connects the degreewise holonomy, character trace, and
automorphism invariants of `PaperLib.Monoid.cyclicNerve M` to Mathlib's simplicial homotopy,
simplicial homology, and connected-component APIs (`SSet.π₀`, `SimplicialObject.Homotopy`,
`SSet.chainComplexMap`, `SSet.homologyMap`), and establishes outer automorphism descent along
`MulAut.OutAut G`.

It establishes the canonical bijection `SSet.π₀ (PaperLib.Monoid.cyclicNerve G) ≃ ConjClasses G`,
constant simplicial morphisms for commutative holonomy and representation character traces, the
unit conjugation prism homotopy to `𝟙 (PaperLib.Monoid.cyclicNerve M)` (yielding chain homotopy and
trivial action on homology and `SSet.π₀`), outer-automorphism homotopy invariance and `SSet.π₀` /
`ConjClasses` descent along `MulAut.OutAut G`, and concrete separation witnesses on
`Equiv.Perm (Fin 3)` and `Multiplicative ℤ`.

## Main definitions

* `PaperLib.Monoid.cyclicNervePiZeroEquivConjClasses`, `PaperLib.Monoid.cyclicHolonomySSetHom`,
  `PaperLib.Representation.cyclicTraceSSetHom`: `SSet.π₀` conjugacy bijection and constant
  simplicial morphisms.
* `PaperLib.MulAut.conjUnits`, `PaperLib.Monoid.cyclicConjPrism`,
  `PaperLib.Monoid.cyclicNerveConjHomotopy`, `PaperLib.Monoid.cyclicNerveConjChainHomotopy`,
  `PaperLib.Monoid.cyclicNerveGroupConjHomotopy`: unit conjugation prism homotopy and chain
  homotopy.
* `PaperLib.MulAut.cyclicNerveAutHom`, `PaperLib.MulAut.cyclicNervePiZeroPermHom`,
  `PaperLib.Monoid.cyclicNerveHomotopyOfOutAutMkEq`,
  `PaperLib.Monoid.cyclicNerveChainHomotopyOfOutAutMkEq`: automorphism actions and outer homotopy
  bridges.
* `PaperLib.MulAut.OutAut.cyclicNervePiZeroHom`, `PaperLib.MulAut.OutAut.conjClassesHom`:
  descended outer automorphism actions on `SSet.π₀` and `ConjClasses G`.

## Main results

* `PaperLib.SSet.mapπ₀_eq_of_simplicialObjectHomotopy`,
  `PaperLib.Monoid.homologyMap_cyclicNerveMap_conjUnits`,
  `PaperLib.Monoid.mapπ₀_cyclicNerveMap_conjUnits`,
  `PaperLib.Monoid.homologyMap_cyclicNerveMap_conj`,
  `PaperLib.Monoid.mapπ₀_cyclicNerveMap_conj`: homological and `SSet.π₀` triviality of inner
  conjugation.
* `PaperLib.Monoid.outAutMk_eq_iff_inv_mul_mem_innerAut`,
  `PaperLib.Monoid.homologyMap_cyclicNerveMap_eq_of_outAutMk_eq`,
  `PaperLib.Monoid.mapπ₀_cyclicNerveMap_eq_of_outAutMk_eq`,
  `PaperLib.MulAut.OutAut.cyclicNervePiZeroEquivConjClasses_apply_cyclicNervePiZeroHom`:
  outer-automorphism homotopy invariance and equivariance of the conjugacy bijection.
* `PaperLib.Monoid.cyclicNerveMap_conj_swap_perm_fin_three_ne_id`,
  `PaperLib.MulAut.OutAut.cyclicNervePiZeroHom_inv_multiplicativeInt_ne_one`,
  `PaperLib.MulAut.OutAut.orderOf_cyclicNervePiZeroHom_inv_multiplicativeInt`: separation
  witnesses on `Equiv.Perm (Fin 3)` and `Multiplicative ℤ`.

## References

* D. Burghelea, *The cyclic homology of the group rings*, Comment. Math. Helv. 60 (1985), 354–365.
  DOI: 10.1007/bf02567420.
* J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen Wissenschaften, vol. 301,
  Springer-Verlag, Berlin, 1992. DOI: 10.1007/978-3-662-21739-9.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics, vol. 38, Cambridge University Press, 1994. DOI: 10.1017/cbo9781139644136.
-/

public section

universe w v u

open CategoryTheory Limits Opposite
open scoped Simplicial

private theorem map_eq_of_δ_σ {X : SSet.{u}} {α : Type*} (F : ∀ n : ℕ, X _⦋n⦌ → α)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)) (a : X _⦋n + 1⦌), F n (X.δ i a) = F (n + 1) a)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)) (a : X _⦋n⦌), F (n + 1) (X.σ i a) = F n a) :
    ∀ ⦃m k : SimplexCategory⦄ (θ : m ⟶ k) (a : X.obj (op k)),
      F m.len (X.map θ.op a) = F k.len a := by
  let W : MorphismProperty SimplexCategory := fun m k θ ↦
    ∀ a : X.obj (op k), F m.len (X.map θ.op a) = F k.len a
  have : W.IsMultiplicative := {
    id_mem m a := by simp
    comp_mem θ₁ θ₂ h₁ h₂ a := by rw [op_comp, Functor.map_comp_apply, h₁, h₂] }
  have hW : W = ⊤ :=
    SimplexCategory.morphismProperty_eq_top W (fun i a ↦ hδ i a) (fun i a ↦ hσ i a)
  intro m k θ a
  exact (hW ▸ trivial : W θ) a

/-! ### 1. Simplicial `π₀` conjugacy bijection and constant simplicial morphisms -/

namespace PaperLib.SSet

/-- Any combinatorial simplicial homotopy `H : SimplicialObject.Homotopy f g` between morphisms of
simplicial sets induces equal maps on simplicial connected components `SSet.π₀`. -/
theorem mapπ₀_eq_of_simplicialObjectHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) :
    SSet.mapπ₀ f = SSet.mapπ₀ g := by
  funext c
  induction c using SSet.π₀.rec with
  | mk x => exact SSet.π₀.sound (SSet.Edge.ofSimplicialObjectHomotopy H x)

end PaperLib.SSet

namespace PaperLib.Monoid

section SimplicialBridges

/-- Canonical bijection between the simplicial connected components
`SSet.π₀ (Monoid.cyclicNerve G)` of the cyclic nerve of a group `G` and the set of conjugacy
classes `ConjClasses G`, sending `SSet.π₀.mk a` to `ConjClasses.mk (a 0)` with inverse
`ConjClasses.mk g ↦ SSet.π₀.mk (fun _ ↦ g)`. -/
noncomputable def cyclicNervePiZeroEquivConjClasses (G : Type u) [Group G] :
    SSet.π₀ (cyclicNerve G) ≃ ConjClasses G where
  toFun := SSet.π₀.lift (fun a ↦ ConjClasses.mk (a 0)) fun x₀ x₁ e ↦ by
    have hsrc : TauCeti.hochschildFace 1 e.edge 0 = x₀ 0 := by
      rw [← cyclicNerve_δ G 1 e.edge]
      exact congrFun e.src_eq 0
    have htgt : TauCeti.hochschildFace 0 e.edge 0 = x₁ 0 := by
      rw [← cyclicNerve_δ G 0 e.edge]
      exact congrFun e.tgt_eq 0
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr
      (exists_hochschildFace_eq_iff_isConj.mp ⟨e.edge, htgt, hsrc⟩)).symm
  invFun :=
    Quotient.lift (fun g ↦ SSet.π₀.mk (X := cyclicNerve G) (fun _ ↦ g)) fun g h hgh ↦ by
      obtain ⟨e, he0, he1⟩ := exists_hochschildFace_eq_iff_isConj.mpr hgh
      have hsrc : (cyclicNerve G).δ 1 e = fun _ ↦ h := by
        rw [cyclicNerve_δ G 1 e]
        exact funext fun k ↦ Fin.fin_one_eq_zero k ▸ he1
      have htgt : (cyclicNerve G).δ 0 e = fun _ ↦ g := by
        rw [cyclicNerve_δ G 0 e]
        exact funext fun k ↦ Fin.fin_one_eq_zero k ▸ he0
      exact (SSet.π₀.sound (SSet.Edge.mk e hsrc htgt)).symm
  left_inv c := by
    induction c using SSet.π₀.rec with
    | mk a =>
      have ha : (fun _ : Fin 1 ↦ a 0) = a := funext fun k ↦ by
        obtain rfl : k = 0 := Fin.fin_one_eq_zero k
        rfl
      change SSet.π₀.mk (fun _ ↦ a 0) = SSet.π₀.mk a
      exact congrArg SSet.π₀.mk ha
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

/-- `Monoid.cyclicNervePiZeroEquivConjClasses G` sends `SSet.π₀.mk a` to `ConjClasses.mk (a 0)`. -/
@[simp, grind =] theorem cyclicNervePiZeroEquivConjClasses_mk {G : Type u} [Group G]
    (a : (cyclicNerve G) _⦋0⦌) :
    cyclicNervePiZeroEquivConjClasses G (SSet.π₀.mk a) = ConjClasses.mk (a 0) := by rfl

/-- `(Monoid.cyclicNervePiZeroEquivConjClasses G).symm` sends `ConjClasses.mk g` to the component
of the constant `0`-simplex `fun _ ↦ g`. -/
@[simp, grind =] theorem cyclicNervePiZeroEquivConjClasses_symm_mk {G : Type u} [Group G] (g : G) :
    (cyclicNervePiZeroEquivConjClasses G).symm (ConjClasses.mk g) =
      SSet.π₀.mk (fun _ ↦ g) := by rfl

/-- Compatibility of `cyclicNervePiZeroEquivConjClasses` with `cyclicEdgeQuotEquivConjClasses`. -/
theorem cyclicEdgeQuotEquivConjClasses_symm_comp_piZeroEquiv_mk
    {G : Type u} [Group G] (a : (cyclicNerve G) _⦋0⦌) :
    (cyclicEdgeQuotEquivConjClasses G).symm
        (cyclicNervePiZeroEquivConjClasses G (SSet.π₀.mk a)) =
      Quot.mk _ (a 0) := by
  simp

/-- For a commutative monoid `M`, the ordered holonomy `Monoid.cyclicHolonomy` is invariant under
all simplicial face and degeneracy maps and assembles into a morphism of simplicial sets from
`Monoid.cyclicNerve M` to the discrete constant simplicial set
`(Functor.const SimplexCategoryᵒᵖ).obj M`. -/
noncomputable def cyclicHolonomySSetHom (M : Type u) [CommMonoid M] :
    cyclicNerve M ⟶ (Functor.const SimplexCategoryᵒᵖ).obj M where
  app Δ := TypeCat.ofHom (Y := M) (fun a : Fin (Δ.unop.len + 1) → M ↦ cyclicHolonomy a)
  naturality := by
    rintro ⟨k⟩ ⟨m⟩ ⟨θ : m ⟶ k⟩
    ext a
    exact map_eq_of_δ_σ (X := cyclicNerve M)
      (fun (n : ℕ) (b : Fin (n + 1) → M) ↦ cyclicHolonomy b)
      (fun i b ↦ by
        rw [cyclicNerve_δ M i b]
        exact cyclicHolonomy_hochschildFace i b)
      (fun i b ↦ by
        rw [cyclicNerve_σ M i b]
        exact (cyclicDegeneracy_def i b).symm ▸ cyclicHolonomy_insertNth_one i.succ b) θ a

/-- Definitional component formula for `Monoid.cyclicHolonomySSetHom M` at any `Δ`. -/
theorem cyclicHolonomySSetHom_def (M : Type u) [CommMonoid M] (Δ : SimplexCategoryᵒᵖ)
    (a : (cyclicNerve M).obj Δ) :
    (cyclicHolonomySSetHom M).app Δ a = cyclicHolonomy a := by rfl

/-- On degree-`n` simplices `a`, `Monoid.cyclicHolonomySSetHom M` evaluates `cyclicHolonomy a`. -/
@[grind =] theorem cyclicHolonomySSetHom_app_mk (M : Type u) [CommMonoid M] (n : ℕ)
    (a : Fin (n + 1) → M) :
    (cyclicHolonomySSetHom M).app (op ⦋n⦌) a = cyclicHolonomy a := by rfl

end SimplicialBridges

end PaperLib.Monoid

namespace PaperLib.Representation

/-- For a representation `ρ : Representation k M V` of a monoid `M` on a `k`-module `V` over a
commutative ring `k`, the cyclic character trace functional `PaperLib.Representation.cyclicTrace`
assembles into a morphism of simplicial sets from `PaperLib.Monoid.cyclicNerve M` to the discrete
constant simplicial set `(Functor.const SimplexCategoryᵒᵖ).obj k`. -/
noncomputable def cyclicTraceSSetHom {k : Type u} {M : Type u} {V : Type v}
    [CommRing k] [AddCommGroup V] [Module k V] [Monoid M]
    (ρ : Representation k M V) :
    Monoid.cyclicNerve M ⟶ (Functor.const SimplexCategoryᵒᵖ).obj k where
  app Δ := TypeCat.ofHom (Y := k) fun a : Fin (Δ.unop.len + 1) → M ↦
    cyclicTrace ρ Δ.unop.len a
  naturality := by
    rintro ⟨d₁⟩ ⟨d₂⟩ ⟨θ : d₂ ⟶ d₁⟩
    ext a
    exact map_eq_of_δ_σ (X := Monoid.cyclicNerve M)
      (fun (n : ℕ) (b : Fin (n + 1) → M) ↦ cyclicTrace ρ n b)
      (fun i b ↦ by
        rw [Monoid.cyclicNerve_δ M i b]
        exact cyclicTrace_hochschildFace ρ _ i b)
      (fun i b ↦ by
        rw [Monoid.cyclicNerve_σ M i b]
        exact (Monoid.cyclicDegeneracy_def i b).symm ▸
          cyclicTrace_insertNth_one ρ _ i.succ b) θ a

/-- Definitional component formula for `PaperLib.Representation.cyclicTraceSSetHom ρ` at any `Δ`. -/
theorem cyclicTraceSSetHom_def {k : Type u} {M : Type u} {V : Type v}
    [CommRing k] [AddCommGroup V] [Module k V] [Monoid M]
    (ρ : Representation k M V) (Δ : SimplexCategoryᵒᵖ) (a : (Monoid.cyclicNerve M).obj Δ) :
    (cyclicTraceSSetHom ρ).app Δ a = cyclicTrace ρ Δ.unop.len a := by rfl

/-- On degree-`n` simplices `a`, `PaperLib.Representation.cyclicTraceSSetHom ρ` evaluates
`cyclicTrace ρ n a`. -/
@[grind =] theorem cyclicTraceSSetHom_app_mk {k : Type u} {M : Type u} {V : Type v}
    [CommRing k] [AddCommGroup V] [Module k V] [Monoid M]
    (ρ : Representation k M V) (n : ℕ) (a : Fin (n + 1) → M) :
    (cyclicTraceSSetHom ρ).app (op ⦋n⦌) a = cyclicTrace ρ n a := by rfl

end PaperLib.Representation

/-! ### 2. Unit conjugation prism operators and combinatorial simplicial homotopy -/

namespace PaperLib.MulAut

/-- Group homomorphism `Mˣ →* MulAut M` sending each unit `u` of a monoid `M` to the inner unit
conjugation automorphism `x ↦ u * x * u⁻¹`. -/
def conjUnits {M : Type*} [Monoid M] : Mˣ →* MulAut M :=
  (MulDistribMulAction.toMulAut (ConjAct Mˣ) M).comp ConjAct.toConjAct.toMonoidHom

/-- Definitional equation for `PaperLib.MulAut.conjUnits`. -/
theorem conjUnits_def {M : Type*} [Monoid M] :
    conjUnits (M := M) =
      (MulDistribMulAction.toMulAut (ConjAct Mˣ) M).comp ConjAct.toConjAct.toMonoidHom := by rfl

/-- Evaluating `PaperLib.MulAut.conjUnits u` at `x` conjugates `x` by `u`:
`(u : M) * x * ↑u⁻¹`. -/
@[simp, grind =] theorem conjUnits_apply {M : Type*} [Monoid M] (u : Mˣ) (x : M) :
    conjUnits u x = (u : M) * x * ↑u⁻¹ := by rfl

/-- Evaluating `(PaperLib.MulAut.conjUnits u).symm` at `x` conjugates `x` by `u⁻¹`:
`↑u⁻¹ * x * (u : M)`. -/
@[simp, grind =] theorem conjUnits_symm_apply {M : Type*} [Monoid M] (u : Mˣ) (x : M) :
    (conjUnits u).symm x = ↑u⁻¹ * x * (u : M) := by
  change (conjUnits u)⁻¹ x = _
  rw [← map_inv, conjUnits_apply, inv_inv]

/-- On a group `G`, `PaperLib.MulAut.conjUnits (toUnits g)` agrees with `MulAut.conj g`. -/
@[simp] theorem conjUnits_toUnits {G : Type*} [Group G] (g : G) :
    conjUnits (toUnits g) = MulAut.conj g := by
  ext x
  simp [conjUnits_apply, MulAut.conj_apply]

end PaperLib.MulAut

namespace PaperLib.Monoid

section PrismHomotopy

/-- The `j`-th unit conjugation prism operator on `(n + 1)`-tuples in `M` for a unit `u : Mˣ`,
sending `a` to `(a 0 * u⁻¹, u * a 1 * u⁻¹, …, u * a j * u⁻¹, u, a (j + 1), …, a n)`. -/
def cyclicConjPrism {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ} (j : Fin (n + 1))
    (a : Fin (n + 1) → M) : Fin (n + 2) → M :=
  fun m ↦
    if m.val = 0 then a 0 * ↑u⁻¹
    else if hmj : m.val ≤ j.val then
      (u : M) * a ⟨m.val, lt_of_le_of_lt hmj j.isLt⟩ * ↑u⁻¹
    else if m.val = j.val + 1 then (u : M)
    else a ⟨m.val - 1, Nat.sub_lt_right_of_lt_add (by omega) m.isLt⟩

/-- Definitional coordinate formula for `Monoid.cyclicConjPrism u j a m`. -/
theorem cyclicConjPrism_def {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ} (j : Fin (n + 1))
    (a : Fin (n + 1) → M) (m : Fin (n + 2)) :
    cyclicConjPrism u j a m =
      if m.val = 0 then a 0 * ↑u⁻¹
      else if hmj : m.val ≤ j.val then
        (u : M) * a ⟨m.val, lt_of_le_of_lt hmj j.isLt⟩ * ↑u⁻¹
      else if m.val = j.val + 1 then (u : M)
      else a ⟨m.val - 1, Nat.sub_lt_right_of_lt_add (by omega) m.isLt⟩ := by rfl

/-- Coordinate `0` of `Monoid.cyclicConjPrism u j a` is `a 0 * ↑u⁻¹`. -/
@[simp, grind =] theorem cyclicConjPrism_zero {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    (j : Fin (n + 1))
    (a : Fin (n + 1) → M) :
    cyclicConjPrism u j a 0 = a 0 * ↑u⁻¹ := by
  simp [cyclicConjPrism_def]

/-- For `0 < k ≤ j`, coordinate `k.castSucc` of `Monoid.cyclicConjPrism u j a` is
`(u : M) * a k * ↑u⁻¹`. -/
@[simp, grind =] theorem cyclicConjPrism_of_pos_of_le {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    (j : Fin (n + 1))
    (a : Fin (n + 1) → M) {k : Fin (n + 1)} (hk0 : 0 < k.val) (hkj : k ≤ j) :
    cyclicConjPrism u j a k.castSucc = (u : M) * a k * ↑u⁻¹ := by
  have hk0' : k ≠ 0 := Fin.ne_of_gt hk0
  simp [cyclicConjPrism_def, hk0', hkj]

/-- Coordinate `j.succ` of `Monoid.cyclicConjPrism u j a` is `(u : M)`. -/
@[simp, grind =] theorem cyclicConjPrism_succ_self {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    (j : Fin (n + 1))
    (a : Fin (n + 1) → M) :
    cyclicConjPrism u j a j.succ = (u : M) := by
  simp [cyclicConjPrism_def]

/-- For `j < k`, coordinate `k.succ` of `Monoid.cyclicConjPrism u j a` is `a k`. -/
@[simp, grind =] theorem cyclicConjPrism_of_gt {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    (j : Fin (n + 1))
    (a : Fin (n + 1) → M) {k : Fin (n + 1)} (hjk : j < k) :
    cyclicConjPrism u j a k.succ = a k := by
  have h1 : ¬ k < j := not_lt_of_gt hjk
  have h2 : (k : ℕ) ≠ j := ne_of_gt hjk
  simp [cyclicConjPrism_def, h1, h2]

private def natPrism {M : Type u} [Monoid M] (u : Mˣ) (j : ℕ) (b : ℕ → M) (m : ℕ) : M :=
  if m = 0 then b 0 * ↑u⁻¹
  else if m ≤ j then (u : M) * b m * ↑u⁻¹
  else if m = j + 1 then (u : M)
  else b (m - 1)

private theorem cyclicConjPrism_comp_val {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    (j : Fin (n + 1)) (b : ℕ → M) :
    cyclicConjPrism u j (fun k : Fin (n + 1) ↦ b k) =
      fun m : Fin (n + 2) ↦ natPrism u j b m := by
  funext m
  simp only [cyclicConjPrism_def, natPrism]
  split_ifs <;> rfl

private def natLastFace {M : Type u} [Mul M] (n : ℕ) (b : ℕ → M) (k : ℕ) : M :=
  if k = 0 then b (n + 1) * b 0 else b k

private theorem hochschildFace_last_comp_val {M : Type u} [Mul M] {n : ℕ} (b : ℕ → M) :
    TauCeti.hochschildFace (Fin.last (n + 1)) (fun k : Fin (n + 2) ↦ b k) =
      fun k : Fin (n + 1) ↦ natLastFace n b k := by
  rw [TauCeti.hochschildFace_last]
  funext k
  cases k using Fin.cases <;> simp [natLastFace]

/-- Bottom boundary identity `d₀(h_{u, 0}(a)) = a` for the unit conjugation prism operator. -/
@[simp]
theorem hochschildFace_zero_cyclicConjPrism_zero {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    (a : Fin (n + 1) → M) :
    TauCeti.hochschildFace 0 (cyclicConjPrism u 0 a) = a := by
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin _ ↦ b k := hb.symm
  rw [← Fin.castSucc_zero, cyclicConjPrism_comp_val, hochschildFace_castSucc_comp_val]
  funext k
  cases k using Fin.cases <;> simp [natPrism, mul_assoc]

/-- Top boundary identity `d_{n+1}(h_{u, n}(a)) = conj_u ∘ a` for `cyclicConjPrism`. -/
theorem hochschildFace_last_cyclicConjPrism_last {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    (a : Fin (n + 1) → M) :
    TauCeti.hochschildFace (Fin.last (n + 1)) (cyclicConjPrism u (Fin.last n) a) =
      fun k ↦ (u : M) * a k * ↑u⁻¹ := by
  rw [TauCeti.hochschildFace_last]
  funext k
  cases k using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, ← Fin.succ_last, cyclicConjPrism_succ_self, cyclicConjPrism_zero,
      mul_assoc]
  | succ k =>
    rw [Fin.cons_succ]
    exact cyclicConjPrism_of_pos_of_le u (Fin.last n) a (Fin.succ_pos k) (Fin.le_last k.succ)

private theorem natContract_natPrism_succ_of_le {M : Type u} [Monoid M] (u : Mˣ) {i j : ℕ}
    (hij : i ≤ j) (b : ℕ → M) (m : ℕ) :
    (if m < i then natPrism u (j + 1) b m
      else if m = i then natPrism u (j + 1) b m * natPrism u (j + 1) b (m + 1)
      else natPrism u (j + 1) b (m + 1)) =
      natPrism u j
        (fun t ↦ if t < i then b t else if t = i then b t * b (t + 1) else b (t + 1)) m := by
  rcases m with _ | m
  · rcases i with _ | i <;> simp [natPrism, mul_assoc]
  · rcases lt_trichotomy (m + 1) i with hlt | heq | hgt
    · have ⟨h1, h2⟩ : m + 1 ≤ j + 1 ∧ m + 1 ≤ j := by omega
      simp [natPrism, hlt, h1, h2]
    · subst heq
      have ⟨h1, h2⟩ : m + 1 ≤ j + 1 ∧ m + 2 ≤ j + 1 := by omega
      simp [natPrism, hij, h1, h2, mul_assoc]
    · have ⟨h1, h2⟩ : ¬ m + 1 < i ∧ m + 1 ≠ i := by omega
      rcases lt_trichotomy m j with hmj | rfl | hmj
      · have ⟨h3, h4⟩ : m + 2 ≤ j + 1 ∧ m + 1 ≤ j := by omega
        simp [natPrism, h1, h2, h3, h4]
      · have ⟨h3, h4⟩ : ¬ m + 2 ≤ m + 1 ∧ ¬ m + 1 ≤ m := by omega
        simp [natPrism, h1, h2, h3, h4]
      · have ⟨h3, h5, h6, h7, h8⟩ :
            ¬ m + 2 ≤ j + 1 ∧ ¬ m + 1 ≤ j ∧ m ≠ j ∧ ¬ m < i ∧ m ≠ i := by omega
        simp [natPrism, h1, h2, h3, h5, h6, h7, h8]

/-- Lower face-prism identity `dᵢ(h_{u, j+1}(x)) = h_{u, j}(dᵢ(x))` for `0 ≤ i ≤ j`. -/
theorem hochschildFace_castSucc_cyclicConjPrism_succ {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    {i : Fin (n + 2)} {j : Fin (n + 1)} (hij : i ≤ j.castSucc) (x : Fin (n + 2) → M) :
    TauCeti.hochschildFace i.castSucc (cyclicConjPrism u j.succ x) =
      cyclicConjPrism u j (TauCeti.hochschildFace i x) := by
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ x 0) x
  obtain rfl : x = fun k : Fin _ ↦ b k := hb.symm
  obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last
    (ne_of_lt (lt_of_le_of_lt hij (Fin.castSucc_lt_last j)))
  rw [cyclicConjPrism_comp_val, hochschildFace_castSucc_comp_val,
    hochschildFace_castSucc_comp_val,
    cyclicConjPrism_comp_val (b := fun t ↦
      if t < i' then b t else if t = i' then b t * b (t + 1) else b (t + 1))]
  funext k
  exact natContract_natPrism_succ_of_le u (Fin.castSucc_le_castSucc_iff.mp hij) b k

private theorem natContract_succ_natPrism_eq {M : Type u} [Monoid M] (u : Mˣ) (j : ℕ)
    (b : ℕ → M) (m : ℕ) :
    (if m < j + 1 then natPrism u (j + 1) b m
      else if m = j + 1 then natPrism u (j + 1) b m * natPrism u (j + 1) b (m + 1)
      else natPrism u (j + 1) b (m + 1)) =
      (if m < j + 1 then natPrism u j b m
        else if m = j + 1 then natPrism u j b m * natPrism u j b (m + 1)
        else natPrism u j b (m + 1)) := by
  rcases m with _ | m
  · simp [natPrism]
  · rcases lt_trichotomy m j with hlt | rfl | hgt
    · have ⟨h1, h2⟩ : m + 1 ≤ j + 1 ∧ m + 1 ≤ j := by omega
      simp [natPrism, h1, h2]
    · simp [natPrism, mul_assoc]
    · have ⟨h1, h2, h3, h5, h6⟩ :
          ¬ m < j ∧ m ≠ j ∧ ¬ m + 2 ≤ j + 1 ∧ ¬ m + 2 ≤ j ∧ m + 1 ≠ j := by omega
      simp [natPrism, h1, h2, h3, h5, h6]

/-- Diagonal face-prism cancellation identity `d_{j+1}(h_{u, j+1}(x)) = d_{j+1}(h_{u, j}(x))`. -/
theorem hochschildFace_succ_castSucc_cyclicConjPrism {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    (j : Fin (n + 1)) (x : Fin (n + 2) → M) :
    TauCeti.hochschildFace j.castSucc.succ (cyclicConjPrism u j.succ x) =
      TauCeti.hochschildFace j.castSucc.succ (cyclicConjPrism u j.castSucc x) := by
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ x 0) x
  obtain rfl : x = fun k : Fin _ ↦ b k := hb.symm
  rw [Fin.succ_castSucc, cyclicConjPrism_comp_val, cyclicConjPrism_comp_val,
    hochschildFace_castSucc_comp_val, hochschildFace_castSucc_comp_val]
  funext k
  exact natContract_succ_natPrism_eq u j b k

private theorem natLastFace_natPrism_of_le {M : Type u} [Monoid M] (u : Mˣ) {j n : ℕ}
    (hjn : j ≤ n) (b : ℕ → M) (m : ℕ) :
    natLastFace (n + 1) (natPrism u j b) m = natPrism u j (natLastFace n b) m := by
  rcases m with _ | m
  · have ⟨h1, h2⟩ : ¬ n + 2 ≤ j ∧ n + 1 ≠ j := by omega
    simp [natLastFace, natPrism, h1, h2, mul_assoc]
  · rcases lt_trichotomy m j with hmj | rfl | hmj
    · have h1 : m + 1 ≤ j := by omega
      simp [natLastFace, natPrism, h1]
    · simp [natLastFace, natPrism]
    · have ⟨h1, h2, h3⟩ : ¬ m + 1 ≤ j ∧ m ≠ j ∧ m ≠ 0 := by omega
      simp [natLastFace, natPrism, h1, h2, h3]

private theorem natContract_succ_natPrism_of_lt {M : Type u} [Monoid M] (u : Mˣ) {i j : ℕ}
    (hji : j < i) (b : ℕ → M) (m : ℕ) :
    (if m < i + 1 then natPrism u j b m
      else if m = i + 1 then natPrism u j b m * natPrism u j b (m + 1)
      else natPrism u j b (m + 1)) =
      natPrism u j
        (fun t ↦ if t < i then b t else if t = i then b t * b (t + 1) else b (t + 1)) m := by
  rcases m with _ | m
  · have h0 : 0 < i := by omega
    simp [natPrism, h0]
  · rcases lt_trichotomy m i with hmi | rfl | hmi
    · rcases lt_trichotomy m j with hmj | rfl | hmj
      · have ⟨h1, h2⟩ : m + 1 ≤ j ∧ m + 1 < i := by omega
        simp [natPrism, hmi, h1, h2]
      · simp [natPrism, hmi]
      · have ⟨h1, h2⟩ : ¬ m + 1 ≤ j ∧ m ≠ j := by omega
        simp [natPrism, hmi, h1, h2]
    · have ⟨h1, h2, h3, h4⟩ :
          ¬ m + 1 ≤ j ∧ m ≠ j ∧ ¬ m + 2 ≤ j ∧ m + 1 ≠ j := by omega
      simp [natPrism, h1, h2, h3, h4]
    · have ⟨h1, h2, h3, h4, h5, h6⟩ :
          ¬ m < i ∧ m ≠ i ∧ ¬ m + 2 ≤ j ∧ m + 1 ≠ j ∧
            ¬ m + 1 ≤ j ∧ m ≠ j := by omega
      simp [natPrism, h1, h2, h3, h4, h5, h6]

/-- Upper face-prism identity `d_{i+1}(h_{u, j}(x)) = h_{u, j}(dᵢ(x))` for `j < i ≤ n + 1`. -/
theorem hochschildFace_succ_cyclicConjPrism_castSucc {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    {i : Fin (n + 2)} {j : Fin (n + 1)} (hji : j.castSucc < i) (x : Fin (n + 2) → M) :
    TauCeti.hochschildFace i.succ (cyclicConjPrism u j.castSucc x) =
      cyclicConjPrism u j (TauCeti.hochschildFace i x) := by
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ x 0) x
  obtain rfl : x = fun k : Fin _ ↦ b k := hb.symm
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, cyclicConjPrism_comp_val, hochschildFace_last_comp_val,
      hochschildFace_last_comp_val, cyclicConjPrism_comp_val]
    funext k
    exact natLastFace_natPrism_of_le u (Nat.lt_succ_iff.mp j.isLt) b k
  | cast i' =>
    rw [Fin.succ_castSucc, cyclicConjPrism_comp_val, hochschildFace_castSucc_comp_val,
      hochschildFace_castSucc_comp_val,
      cyclicConjPrism_comp_val (b := fun t ↦
        if t < i' then b t else if t = i' then b t * b (t + 1) else b (t + 1))]
    funext k
    exact natContract_succ_natPrism_of_lt u (Fin.castSucc_lt_castSucc_iff.mp hji) b k

private theorem natInsert_succ_natPrism_of_le {M : Type u} [Monoid M] (u : Mˣ) {i j : ℕ}
    (hij : i ≤ j) (b : ℕ → M) (m : ℕ) :
    (if m < i + 1 then natPrism u j b m
      else if m = i + 1 then 1 else natPrism u j b (m - 1)) =
      natPrism u (j + 1)
        (fun t ↦ if t < i + 1 then b t else if t = i + 1 then 1 else b (t - 1)) m := by
  rcases m with _ | m
  · simp [natPrism]
  · rcases lt_trichotomy m i with hmi | rfl | hmi
    · have ⟨h1, h2⟩ : m + 1 ≤ j ∧ m + 1 ≤ j + 1 := by omega
      simp [natPrism, hmi, h1, h2]
    · simp [natPrism, hij]
    · have ⟨h1, h2, hm0⟩ : ¬ m < i ∧ m ≠ i ∧ m ≠ 0 := by omega
      rcases lt_trichotomy m (j + 1) with hmj | rfl | hmj
      · have ⟨h3, h4⟩ : m ≤ j ∧ m + 1 ≤ j + 1 := by omega
        simp [natPrism, h1, h2, hm0, h3, h4]
      · simp [natPrism, h1, h2]
      · have ⟨h3, h4, h5, h7, h8⟩ :
            ¬ m ≤ j ∧ m ≠ j + 1 ∧ ¬ m + 1 ≤ j + 1 ∧ ¬ m < i + 1 ∧ m ≠ i + 1 := by
          omega
        simp [natPrism, h1, h2, hm0, h3, h4, h5, h7, h8]

/-- Lower degeneracy-prism identity `sᵢ(h_{u, j}(a)) = h_{u, j+1}(sᵢ(a))` (`i ≤ j`). -/
theorem cyclicDegeneracy_castSucc_cyclicConjPrism {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    {i j : Fin (n + 1)} (hij : i ≤ j) (a : Fin (n + 1) → M) :
    cyclicDegeneracy i.castSucc (cyclicConjPrism u j a) =
      cyclicConjPrism u j.succ (cyclicDegeneracy i a) := by
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin _ ↦ b k := hb.symm
  rw [cyclicConjPrism_comp_val, cyclicDegeneracy_comp_val, cyclicDegeneracy_comp_val,
    cyclicConjPrism_comp_val (b := fun t ↦
      if t < (i : ℕ) + 1 then b t else if t = (i : ℕ) + 1 then 1 else b (t - 1))]
  funext k
  exact natInsert_succ_natPrism_of_le u hij b k

private theorem natInsert_succ_succ_natPrism_of_ge {M : Type u} [Monoid M] (u : Mˣ) {i j : ℕ}
    (hji : j ≤ i) (b : ℕ → M) (m : ℕ) :
    (if m < i + 2 then natPrism u j b m
      else if m = i + 2 then 1 else natPrism u j b (m - 1)) =
      natPrism u j
        (fun t ↦ if t < i + 1 then b t else if t = i + 1 then 1 else b (t - 1)) m := by
  rcases m with _ | m
  · simp [natPrism]
  · rcases lt_trichotomy m (i + 1) with hmi | rfl | hmi
    · rcases lt_trichotomy m j with hmj | rfl | hmj
      · have ⟨h1, h2⟩ : m + 1 ≤ j ∧ m + 1 < i + 1 := by omega
        simp [natPrism, hmi, h1, h2]
      · simp [natPrism, hmi]
      · have ⟨h1, h2⟩ : ¬ m + 1 ≤ j ∧ m ≠ j := by omega
        simp [natPrism, hmi, h1, h2]
    · have ⟨h1, h2⟩ : ¬ i + 2 ≤ j ∧ i + 1 ≠ j := by omega
      simp [natPrism, h1, h2]
    · have ⟨h1, h2, hm0, h3, h4, h5, h6⟩ :
          ¬ m < i + 1 ∧ m ≠ i + 1 ∧ m ≠ 0 ∧ ¬ m ≤ j ∧ m ≠ j + 1 ∧
            ¬ m + 1 ≤ j ∧ m ≠ j := by
        omega
      simp [natPrism, h1, h2, hm0, h3, h4, h5, h6]

/-- Upper degeneracy-prism identity `s_{i+1}(h_{u, j}(a)) = h_{u, j}(sᵢ(a))` for `j ≤ i`. -/
theorem cyclicDegeneracy_succ_cyclicConjPrism {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    {i j : Fin (n + 1)} (hji : j ≤ i) (a : Fin (n + 1) → M) :
    cyclicDegeneracy i.succ (cyclicConjPrism u j a) =
      cyclicConjPrism u j.castSucc (cyclicDegeneracy i a) := by
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin _ ↦ b k := hb.symm
  rw [cyclicConjPrism_comp_val, cyclicDegeneracy_comp_val, cyclicDegeneracy_comp_val,
    cyclicConjPrism_comp_val (b := fun t ↦
      if t < (i : ℕ) + 1 then b t else if t = (i : ℕ) + 1 then 1 else b (t - 1))]
  funext k
  exact natInsert_succ_succ_natPrism_of_ge u hji b k

/-- Explicit combinatorial simplicial homotopy on `Monoid.cyclicNerve M` connecting the simplicial
automorphism induced by unit conjugation `MulAut.conjUnits u` to `𝟙 (Monoid.cyclicNerve M)`. -/
noncomputable def cyclicNerveConjHomotopy {M : Type u} [Monoid M] (u : Mˣ) :
    SimplicialObject.Homotopy
      (cyclicNerveMap (MulAut.conjUnits u).toMonoidHom) (𝟙 (Monoid.cyclicNerve M)) where
  h {n} j := TypeCat.ofHom (X := Fin (n + 1) → M) (Y := Fin (n + 2) → M) (cyclicConjPrism u j)
  h_zero_comp_δ_zero n := by
    ext a
    change (cyclicNerve M).δ 0 (cyclicConjPrism u 0 a) = a
    rw [cyclicNerve_δ M 0]
    exact hochschildFace_zero_cyclicConjPrism_zero u a
  h_last_comp_δ_last n := by
    ext a
    change (cyclicNerve M).δ (Fin.last (n + 1)) (cyclicConjPrism u (Fin.last n) a) =
      (MulAut.conjUnits u).toMonoidHom ∘ a
    rw [cyclicNerve_δ M (Fin.last (n + 1))]
    exact hochschildFace_last_cyclicConjPrism_last u a
  h_succ_comp_δ_castSucc_of_lt {n} i j hij := by
    ext x
    change (cyclicNerve M).δ i.castSucc (cyclicConjPrism u j.succ x) =
      cyclicConjPrism u j ((cyclicNerve M).δ i x)
    rw [cyclicNerve_δ M i.castSucc, cyclicNerve_δ M i x]
    exact hochschildFace_castSucc_cyclicConjPrism_succ u hij x
  h_succ_comp_δ_castSucc_succ {n} j := by
    ext x
    change (cyclicNerve M).δ j.castSucc.succ (cyclicConjPrism u j.succ x) =
      (cyclicNerve M).δ j.castSucc.succ (cyclicConjPrism u j.castSucc x)
    rw [cyclicNerve_δ M j.castSucc.succ, cyclicNerve_δ M j.castSucc.succ]
    exact hochschildFace_succ_castSucc_cyclicConjPrism u j x
  h_castSucc_comp_δ_succ_of_lt {n} i j hji := by
    ext x
    change (cyclicNerve M).δ i.succ (cyclicConjPrism u j.castSucc x) =
      cyclicConjPrism u j ((cyclicNerve M).δ i x)
    rw [cyclicNerve_δ M i.succ, cyclicNerve_δ M i x]
    exact hochschildFace_succ_cyclicConjPrism_castSucc u hji x
  h_comp_σ_castSucc_of_le {n} i j hij := by
    ext a
    change (cyclicNerve M).σ i.castSucc (cyclicConjPrism u j a) =
      cyclicConjPrism u j.succ ((cyclicNerve M).σ i a)
    rw [cyclicNerve_σ M i.castSucc, cyclicNerve_σ M i a]
    exact cyclicDegeneracy_castSucc_cyclicConjPrism u hij a
  h_comp_σ_succ_of_lt {n} i j hji := by
    ext a
    change (cyclicNerve M).σ i.succ (cyclicConjPrism u j a) =
      cyclicConjPrism u j.castSucc ((cyclicNerve M).σ i a)
    rw [cyclicNerve_σ M i.succ, cyclicNerve_σ M i a]
    exact cyclicDegeneracy_succ_cyclicConjPrism u hji a

/-- The `j`-th homotopy operator of `Monoid.cyclicNerveConjHomotopy u` is
`Monoid.cyclicConjPrism u j`. -/
@[simp] theorem cyclicNerveConjHomotopy_h_apply {M : Type u} [Monoid M] (u : Mˣ) {n : ℕ}
    (j : Fin (n + 1)) (a : Fin (n + 1) → M) :
    (cyclicNerveConjHomotopy u).h j a = cyclicConjPrism u j a := by rfl

/-- For any coefficient object `R : C` in a preadditive category `C` with coproducts, unit
conjugation `MulAut.conjUnits u` on `Monoid.cyclicNerve M` induces a chain map chain-homotopic to
the identity on `(Monoid.cyclicNerve M).chainComplex R`. -/
noncomputable def cyclicNerveConjChainHomotopy {C : Type w} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{u} C] {M : Type u} [Monoid M] (u : Mˣ) (R : C) :
    _root_.Homotopy
      (SSet.chainComplexMap (cyclicNerveMap (MulAut.conjUnits u).toMonoidHom) R)
      (𝟙 ((cyclicNerve M).chainComplex R)) :=
  ((cyclicNerveConjHomotopy u).sSetChainComplexMap R).trans
    (Homotopy.ofEq (CategoryTheory.Functor.map_id ((SSet.chainComplexFunctor C).obj R)
      (cyclicNerve M)))

/-- Unit conjugation `MulAut.conjUnits u` on `Monoid.cyclicNerve M` induces the identity morphism
on simplicial homology in every degree `n : ℕ` for any coefficient object `R : C`. -/
@[simp] theorem homologyMap_cyclicNerveMap_conjUnits {C : Type w} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{u} C] [CategoryWithHomology C] {M : Type u} [Monoid M] (u : Mˣ) (R : C)
    (n : ℕ) :
    SSet.homologyMap (cyclicNerveMap (MulAut.conjUnits u : M →* M)) R n =
      𝟙 ((cyclicNerve M).homology R n) := by
  rw [← MulEquiv.toMonoidHom_eq_coe, (cyclicNerveConjHomotopy u).congr_sSetHomologyMap R n,
    SSet.homologyMap_id]

/-- Unit conjugation `MulAut.conjUnits u` on `Monoid.cyclicNerve M` induces the identity map on
simplicial connected components `SSet.π₀ (Monoid.cyclicNerve M)`. -/
@[simp] theorem mapπ₀_cyclicNerveMap_conjUnits {M : Type u} [Monoid M] (u : Mˣ) :
    SSet.mapπ₀ (cyclicNerveMap (MulAut.conjUnits u : M →* M)) = id := by
  rw [← MulEquiv.toMonoidHom_eq_coe,
    SSet.mapπ₀_eq_of_simplicialObjectHomotopy (cyclicNerveConjHomotopy u)]
  funext c
  exact SSet.mapπ₀_id_apply c

/-- On any group `G`, inner conjugation `MulAut.conj g` induces a combinatorial simplicial homotopy
to `𝟙 (Monoid.cyclicNerve G)`. -/
noncomputable def cyclicNerveGroupConjHomotopy {G : Type u} [Group G] (g : G) :
    SimplicialObject.Homotopy
      (cyclicNerveMap (MulAut.conj g).toMonoidHom) (𝟙 (cyclicNerve G)) :=
  MulAut.conjUnits_toUnits g ▸ cyclicNerveConjHomotopy (toUnits g)

/-- On any group `G`, inner conjugation `MulAut.conj g` induces the identity morphism on simplicial
homology of `Monoid.cyclicNerve G` in every degree `n : ℕ`. -/
@[simp] theorem homologyMap_cyclicNerveMap_conj {C : Type w} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{u} C] [CategoryWithHomology C] {G : Type u} [Group G] (g : G) (R : C)
    (n : ℕ) :
    SSet.homologyMap (cyclicNerveMap (MulAut.conj g : G →* G)) R n =
      𝟙 ((cyclicNerve G).homology R n) := by
  rw [← MulAut.conjUnits_toUnits g, homologyMap_cyclicNerveMap_conjUnits]

/-- On any group `G`, inner conjugation `MulAut.conj g` induces the identity map on
`SSet.π₀ (Monoid.cyclicNerve G)`. -/
@[simp] theorem mapπ₀_cyclicNerveMap_conj {G : Type u} [Group G] (g : G) :
    SSet.mapπ₀ (cyclicNerveMap (MulAut.conj g : G →* G)) = id := by
  rw [← MulAut.conjUnits_toUnits g, mapπ₀_cyclicNerveMap_conjUnits]

end PrismHomotopy

end PaperLib.Monoid

/-! ### 3. Outer automorphism descent and concrete separation witnesses -/

namespace PaperLib.MulAut

/-- Group homomorphism `MulAut M →* Aut (Monoid.cyclicNerve M)` sending each monoid automorphism
`φ` to the simplicial automorphism `Aut.of (Monoid.cyclicNerveIso φ)`. -/
noncomputable def cyclicNerveAutHom (M : Type u) [Monoid M] :
    MulAut M →* Aut (Monoid.cyclicNerve M) where
  toFun φ := Aut.of (Monoid.cyclicNerveIso φ)
  map_one' := by
    apply Aut.ext
    ext : 1
    change (Monoid.cyclicNerveIso (1 : MulAut M)).hom = 𝟙 (Monoid.cyclicNerve M)
    rw [Monoid.cyclicNerveIso_hom]
    exact Monoid.cyclicNerveMap_id M
  map_mul' φ ψ := by
    apply Aut.ext
    ext : 1
    change (Monoid.cyclicNerveIso (φ * ψ)).hom =
      (Monoid.cyclicNerveIso ψ).hom ≫ (Monoid.cyclicNerveIso φ).hom
    rw [Monoid.cyclicNerveIso_hom, Monoid.cyclicNerveIso_hom, Monoid.cyclicNerveIso_hom]
    exact Monoid.cyclicNerveMap_comp ψ.toMonoidHom φ.toMonoidHom

/-- Definitional formula for `MulAut.cyclicNerveAutHom M φ`. -/
theorem cyclicNerveAutHom_def (M : Type u) [Monoid M] (φ : MulAut M) :
    cyclicNerveAutHom M φ = Aut.of (Monoid.cyclicNerveIso φ) := by rfl

/-- The underlying simplicial isomorphism of `MulAut.cyclicNerveAutHom M φ` is
`Monoid.cyclicNerveIso φ`. -/
@[simp] theorem cyclicNerveAutHom_asIso {M : Type u} [Monoid M] (φ : MulAut M) :
    (cyclicNerveAutHom M φ).asIso = Monoid.cyclicNerveIso φ := by rfl

/-- Group homomorphism `MulAut M →* Equiv.Perm (SSet.π₀ (Monoid.cyclicNerve M))` induced by the
functorial action of `MulAut M` on `Monoid.cyclicNerve M`. -/
noncomputable def cyclicNervePiZeroPermHom (M : Type u) [Monoid M] :
    MulAut M →* Equiv.Perm (SSet.π₀ (Monoid.cyclicNerve M)) where
  toFun φ :=
    { toFun := SSet.mapπ₀ (Monoid.cyclicNerveMap φ.toMonoidHom)
      invFun := SSet.mapπ₀ (Monoid.cyclicNerveMap φ.symm.toMonoidHom)
      left_inv c := by
        rw [← SSet.mapπ₀_comp_apply, ← Monoid.cyclicNerveMap_comp]
        have hcomp : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id M := by ext; simp
        rw [hcomp, Monoid.cyclicNerveMap_id, SSet.mapπ₀_id_apply]
      right_inv c := by
        rw [← SSet.mapπ₀_comp_apply, ← Monoid.cyclicNerveMap_comp]
        have hcomp : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id M := by ext; simp
        rw [hcomp, Monoid.cyclicNerveMap_id, SSet.mapπ₀_id_apply] }
  map_one' := by
    ext c
    change SSet.mapπ₀ (Monoid.cyclicNerveMap (MonoidHom.id M)) c = c
    rw [Monoid.cyclicNerveMap_id, SSet.mapπ₀_id_apply]
  map_mul' φ ψ := by
    ext c
    change SSet.mapπ₀ (Monoid.cyclicNerveMap (φ * ψ).toMonoidHom) c =
      SSet.mapπ₀ (Monoid.cyclicNerveMap φ.toMonoidHom)
        (SSet.mapπ₀ (Monoid.cyclicNerveMap ψ.toMonoidHom) c)
    have hmul : (φ * ψ).toMonoidHom = φ.toMonoidHom.comp ψ.toMonoidHom := rfl
    rw [hmul, Monoid.cyclicNerveMap_comp, SSet.mapπ₀_comp_apply]

/-- Evaluating `MulAut.cyclicNervePiZeroPermHom M φ` on `c` applies
`SSet.mapπ₀ (Monoid.cyclicNerveMap φ.toMonoidHom)`. -/
@[simp, grind =]
theorem cyclicNervePiZeroPermHom_apply {M : Type u} [Monoid M] (φ : MulAut M)
    (c : SSet.π₀ (Monoid.cyclicNerve M)) :
    cyclicNervePiZeroPermHom M φ c =
      SSet.mapπ₀ (Monoid.cyclicNerveMap φ.toMonoidHom) c := by rfl

/-- Evaluating `(MulAut.cyclicNervePiZeroPermHom M φ).symm` on `c` applies
`SSet.mapπ₀ (Monoid.cyclicNerveMap φ.symm.toMonoidHom)`. -/
@[simp, grind =]
theorem cyclicNervePiZeroPermHom_symm_apply {M : Type u} [Monoid M] (φ : MulAut M)
    (c : SSet.π₀ (Monoid.cyclicNerve M)) :
    (cyclicNervePiZeroPermHom M φ).symm c =
      SSet.mapπ₀ (Monoid.cyclicNerveMap φ.symm.toMonoidHom) c := by rfl

end PaperLib.MulAut

namespace PaperLib.Monoid

section OuterHomotopyDescent

/-- Two automorphisms `φ, ψ : MulAut G` of a group `G` have equal images under `MulAut.outAutMk G`
if and only if `ψ⁻¹ * φ ∈ MulAut.innerAut G`. -/
theorem outAutMk_eq_iff_inv_mul_mem_innerAut {G : Type u} [Group G] (φ ψ : MulAut G) :
    MulAut.outAutMk G φ = MulAut.outAutMk G ψ ↔ ψ⁻¹ * φ ∈ MulAut.innerAut G := by
  rw [MulAut.outAutMk_apply, MulAut.outAutMk_apply, eq_comm, QuotientGroup.eq]

/-- Whenever `φ, ψ : MulAut G` represent the same class in `MulAut.OutAut G`, their induced
simplicial morphisms `Monoid.cyclicNerveMap φ.toMonoidHom` and
`Monoid.cyclicNerveMap ψ.toMonoidHom` are connected by a combinatorial simplicial homotopy. -/
noncomputable def cyclicNerveHomotopyOfOutAutMkEq {G : Type u} [Group G] {φ ψ : MulAut G}
    (h : MulAut.outAutMk G φ = MulAut.outAutMk G ψ) :
    SimplicialObject.Homotopy
      (cyclicNerveMap φ.toMonoidHom) (cyclicNerveMap ψ.toMonoidHom) := by
  have hmem : ψ⁻¹ * φ ∈ MulAut.innerAut G :=
    (outAutMk_eq_iff_inv_mul_mem_innerAut φ ψ).mp h
  let g : G := (MulAut.mem_innerAut_iff.mp hmem).choose
  have hg : MulAut.conj g = ψ⁻¹ * φ := (MulAut.mem_innerAut_iff.mp hmem).choose_spec
  have hφ : φ.toMonoidHom = ψ.toMonoidHom.comp (MulAut.conj g).toMonoidHom := by
    have hmul : ψ * MulAut.conj g = φ := by rw [hg, mul_inv_cancel_left]
    rw [← hmul]
    rfl
  have hpost := (cyclicNerveGroupConjHomotopy g).postcomp (cyclicNerveMap ψ.toMonoidHom)
  rw [← cyclicNerveMap_comp, ← hφ, Category.id_comp] at hpost
  exact hpost

/-- Whenever `φ, ψ : MulAut G` represent the same class in `MulAut.OutAut G`, their induced
simplicial chain maps on `(Monoid.cyclicNerve G).chainComplex R` are chain-homotopic. -/
noncomputable def cyclicNerveChainHomotopyOfOutAutMkEq {C : Type w} [Category.{v} C]
    [Preadditive C] [HasCoproducts.{u} C] {G : Type u} [Group G] {φ ψ : MulAut G}
    (h : MulAut.outAutMk G φ = MulAut.outAutMk G ψ) (R : C) :
    _root_.Homotopy
      (SSet.chainComplexMap (cyclicNerveMap φ.toMonoidHom) R)
      (SSet.chainComplexMap (cyclicNerveMap ψ.toMonoidHom) R) :=
  (cyclicNerveHomotopyOfOutAutMkEq h).sSetChainComplexMap R

/-- Automorphisms `φ, ψ : MulAut G` in the same `MulAut.OutAut G` class induce identical morphisms
on simplicial homology of `Monoid.cyclicNerve G` in all degrees `n : ℕ`. -/
theorem homologyMap_cyclicNerveMap_eq_of_outAutMk_eq {C : Type w} [Category.{v} C]
    [Preadditive C] [HasCoproducts.{u} C] [CategoryWithHomology C] {G : Type u} [Group G]
    {φ ψ : MulAut G} (h : MulAut.outAutMk G φ = MulAut.outAutMk G ψ) (R : C) (n : ℕ) :
    SSet.homologyMap (cyclicNerveMap φ.toMonoidHom) R n =
      SSet.homologyMap (cyclicNerveMap ψ.toMonoidHom) R n :=
  (cyclicNerveHomotopyOfOutAutMkEq h).congr_sSetHomologyMap R n

/-- Automorphisms `φ, ψ : MulAut G` in the same `MulAut.OutAut G` class induce identical maps on
`SSet.π₀ (Monoid.cyclicNerve G)`. -/
theorem mapπ₀_cyclicNerveMap_eq_of_outAutMk_eq {G : Type u} [Group G] {φ ψ : MulAut G}
    (h : MulAut.outAutMk G φ = MulAut.outAutMk G ψ) :
    SSet.mapπ₀ (cyclicNerveMap φ.toMonoidHom) =
      SSet.mapπ₀ (cyclicNerveMap ψ.toMonoidHom) :=
  SSet.mapπ₀_eq_of_simplicialObjectHomotopy (cyclicNerveHomotopyOfOutAutMkEq h)

end OuterHomotopyDescent

end PaperLib.Monoid

namespace PaperLib.MulAut.OutAut

section Descent

/-- Every inner automorphism of `G` lies in `(MulAut.cyclicNervePiZeroPermHom G).ker`. -/
theorem innerAut_le_ker_cyclicNervePiZeroPermHom (G : Type u) [Group G] :
    MulAut.innerAut G ≤ (MulAut.cyclicNervePiZeroPermHom G).ker := by
  rintro _ ⟨g, rfl⟩
  rw [MonoidHom.mem_ker]
  ext c
  rw [MulAut.cyclicNervePiZeroPermHom_apply, MulEquiv.toMonoidHom_eq_coe,
    Monoid.mapπ₀_cyclicNerveMap_conj, id_eq, Equiv.Perm.one_apply]

/-- Canonical descended group homomorphism
`MulAut.OutAut G →* Equiv.Perm (SSet.π₀ (Monoid.cyclicNerve G))` giving the outer automorphism
action on connected components of the cyclic nerve. -/
noncomputable def cyclicNervePiZeroHom (G : Type u) [Group G] :
    MulAut.OutAut G →* Equiv.Perm (SSet.π₀ (Monoid.cyclicNerve G)) :=
  QuotientGroup.lift (MulAut.innerAut G) (MulAut.cyclicNervePiZeroPermHom G)
    (innerAut_le_ker_cyclicNervePiZeroPermHom G)

/-- Definitional formula for `MulAut.OutAut.cyclicNervePiZeroHom G` via `QuotientGroup.lift`. -/
theorem cyclicNervePiZeroHom_def (G : Type u) [Group G] :
    cyclicNervePiZeroHom G =
      QuotientGroup.lift (MulAut.innerAut G) (MulAut.cyclicNervePiZeroPermHom G)
        (innerAut_le_ker_cyclicNervePiZeroPermHom G) := by rfl

/-- Evaluating `MulAut.OutAut.cyclicNervePiZeroHom G` on `QuotientGroup.mk φ` recovers
`MulAut.cyclicNervePiZeroPermHom G φ`. -/
@[simp, grind =] theorem cyclicNervePiZeroHom_mk {G : Type u} [Group G] (φ : MulAut G) :
    cyclicNervePiZeroHom G (QuotientGroup.mk φ) = MulAut.cyclicNervePiZeroPermHom G φ := by rfl

/-- Evaluating `MulAut.OutAut.cyclicNervePiZeroHom G` on `MulAut.outAutMk G φ` recovers
`MulAut.cyclicNervePiZeroPermHom G φ`. -/
@[grind =] theorem cyclicNervePiZeroHom_outAutMk {G : Type u} [Group G] (φ : MulAut G) :
    cyclicNervePiZeroHom G (MulAut.outAutMk G φ) = MulAut.cyclicNervePiZeroPermHom G φ := by rfl

/-- Canonical descended group homomorphism `MulAut.OutAut G →* Equiv.Perm (ConjClasses G)` giving
the outer automorphism action `[g] ↦ [φ g]` on conjugacy classes of `G`. -/
noncomputable def conjClassesHom (G : Type u) [Group G] :
    MulAut.OutAut G →* Equiv.Perm (ConjClasses G) :=
  QuotientGroup.lift (MulAut.innerAut G)
    { toFun := fun φ ↦ φ.conjClassesEquiv
      map_one' := MulEquiv.conjClassesEquiv_refl
      map_mul' := fun φ ψ ↦ MulEquiv.conjClassesEquiv_trans ψ φ }
    (by
      rintro _ ⟨g, rfl⟩
      rw [MonoidHom.mem_ker]
      ext c
      change (MulAut.conj g).conjClassesEquiv c = c
      rw [MulAut.conjClassesEquiv_apply, TauCeti.mulAut_conj_smul_conjClasses])

/-- Evaluating `MulAut.OutAut.conjClassesHom G` on `QuotientGroup.mk φ` gives
`φ.conjClassesEquiv`. -/
@[simp, grind =] theorem conjClassesHom_mk {G : Type u} [Group G] (φ : MulAut G) :
    conjClassesHom G (QuotientGroup.mk φ) = φ.conjClassesEquiv := by rfl

/-- Evaluating `MulAut.OutAut.conjClassesHom G` on `MulAut.outAutMk G φ` gives
`φ.conjClassesEquiv`. -/
@[grind =] theorem conjClassesHom_outAutMk {G : Type u} [Group G] (φ : MulAut G) :
    conjClassesHom G (MulAut.outAutMk G φ) = φ.conjClassesEquiv := by rfl

/-- Evaluating `MulAut.OutAut.conjClassesHom G` at `MulAut.outAutMk G φ` acts by
`ConjClasses.map φ.toMonoidHom`. -/
theorem conjClassesHom_outAutMk_apply {G : Type u} [Group G] (φ : MulAut G) (c : ConjClasses G) :
    conjClassesHom G (MulAut.outAutMk G φ) c = ConjClasses.map φ.toMonoidHom c :=
  MulEquiv.conjClassesEquiv_apply φ c

/-- The bijection `Monoid.cyclicNervePiZeroEquivConjClasses G` intertwines the outer automorphism
action `MulAut.OutAut.cyclicNervePiZeroHom G α` on `SSet.π₀ (Monoid.cyclicNerve G)` with the
canonical outer action `MulAut.OutAut.conjClassesHom G α` on `ConjClasses G` for every
`α : MulAut.OutAut G`. -/
theorem cyclicNervePiZeroEquivConjClasses_apply_cyclicNervePiZeroHom {G : Type u} [Group G]
    (α : MulAut.OutAut G) (c : SSet.π₀ (Monoid.cyclicNerve G)) :
    Monoid.cyclicNervePiZeroEquivConjClasses G (cyclicNervePiZeroHom G α c) =
      conjClassesHom G α (Monoid.cyclicNervePiZeroEquivConjClasses G c) := by
  obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective G α
  induction c using SSet.π₀.rec with
  | mk a =>
    rw [MulAut.outAutMk_apply, cyclicNervePiZeroHom_mk, conjClassesHom_mk,
      MulAut.cyclicNervePiZeroPermHom_apply, SSet.mapπ₀_mk,
      Monoid.cyclicNervePiZeroEquivConjClasses_mk,
      Monoid.cyclicNervePiZeroEquivConjClasses_mk,
      MulEquiv.conjClassesEquiv_mk (M := G) (N := G) φ]
    rfl

end Descent

end PaperLib.MulAut.OutAut

/-! ### 4. Concrete separation witnesses on `Equiv.Perm (Fin 3)` and `Multiplicative ℤ` -/

namespace PaperLib.Monoid

/-- Inner conjugation by `Equiv.swap (0 : Fin 3) 1` on `Equiv.Perm (Fin 3)` induces a genuinely
non-identity morphism of simplicial sets on `PaperLib.Monoid.cyclicNerve (Equiv.Perm (Fin 3))`,
moving the `0`-simplex `fun _ ↦ Equiv.swap 1 2` to `fun _ ↦ Equiv.swap 0 2`. -/
theorem cyclicNerveMap_conj_swap_perm_fin_three_ne_id :
    cyclicNerveMap (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom ≠
      𝟙 (cyclicNerve (Equiv.Perm (Fin 3))) := by
  intro h
  let a : Fin 1 → Equiv.Perm (Fin 3) := fun _ ↦ Equiv.swap 1 2
  have ha := congrArg
    (fun f : cyclicNerve (Equiv.Perm (Fin 3)) ⟶ cyclicNerve (Equiv.Perm (Fin 3)) ↦
      (f.app (op ⦋0⦌) a : Fin 1 → Equiv.Perm (Fin 3)) 0) h
  rw [cyclicNerveMap_app_mk] at ha
  have ha' : MulAut.conj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) = Equiv.swap 1 2 := ha
  have h0 := Equiv.Perm.ext_iff.mp ha' 0
  revert h0
  decide

/-- Although `PaperLib.Monoid.cyclicNerveMap (MulAut.conj (Equiv.swap 0 1)).toMonoidHom` is
non-identity at the simplicial level, it induces the identity map on `SSet.π₀` of
`PaperLib.Monoid.cyclicNerve (Equiv.Perm (Fin 3))`. -/
theorem mapπ₀_cyclicNerveMap_conj_swap_perm_fin_three :
    SSet.mapπ₀ (cyclicNerveMap (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom) = id := by
  rw [MulEquiv.toMonoidHom_eq_coe, mapπ₀_cyclicNerveMap_conj]

/-- Although `PaperLib.Monoid.cyclicNerveMap (MulAut.conj (Equiv.swap 0 1)).toMonoidHom` is
non-identity at the simplicial level, it induces the identity on simplicial homology in all degrees
`n : ℕ`. -/
theorem homologyMap_cyclicNerveMap_conj_swap_perm_fin_three {C : Type w} [Category.{v} C]
    [Preadditive C] [HasCoproducts.{0} C] [CategoryWithHomology C] (R : C) (n : ℕ) :
    SSet.homologyMap (cyclicNerveMap (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom) R n =
      𝟙 ((cyclicNerve (Equiv.Perm (Fin 3))).homology R n) := by
  rw [MulEquiv.toMonoidHom_eq_coe, homologyMap_cyclicNerveMap_conj]

end PaperLib.Monoid

namespace PaperLib.MulAut.OutAut

/-- Group inversion `MulEquiv.inv (Multiplicative ℤ)` defines a non-trivial outer automorphism in
`MulAut.OutAut (Multiplicative ℤ)`. -/
theorem outAutMk_inv_multiplicativeInt_ne_one :
    MulAut.outAutMk (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ)) ≠ 1 := by
  intro h
  have hker : (MulEquiv.inv (Multiplicative ℤ) : MulAut (Multiplicative ℤ)) ∈
      (MulAut.outAutMk (Multiplicative ℤ)).ker := MonoidHom.mem_ker.mpr h
  rw [MulAut.ker_outAutMk, MulAut.innerAut_eq_bot_of_commGroup, Subgroup.mem_bot] at hker
  exact CategoryTheory.SingleObj.mulAut_inv_multiplicative_int_ne_one hker

/-- The outer automorphism class of group inversion on `Multiplicative ℤ` has exact order `2` in
`MulAut.OutAut (Multiplicative ℤ)`. -/
theorem orderOf_outAutMk_inv_multiplicativeInt :
    orderOf (MulAut.outAutMk (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ))) = 2 := by
  refine orderOf_eq_prime ?_ outAutMk_inv_multiplicativeInt_ne_one
  rw [← map_pow]
  have hsq : (MulEquiv.inv (Multiplicative ℤ) : MulAut (Multiplicative ℤ)) ^ 2 = 1 := by
    ext x
    rw [sq, MulAut.mul_apply, MulEquiv.inv_apply, MulEquiv.inv_apply, inv_inv, MulAut.one_apply]
  rw [hsq, map_one]

/-- On `Multiplicative ℤ`, the descended outer automorphism action
`MulAut.OutAut.cyclicNervePiZeroHom (Multiplicative ℤ)` of group inversion is non-identity
(`≠ 1`), witnessing that `MulAut.OutAut G` acts non-trivially on connected components of
`Monoid.cyclicNerve G` in general. -/
theorem cyclicNervePiZeroHom_inv_multiplicativeInt_ne_one :
    cyclicNervePiZeroHom (Multiplicative ℤ)
      (MulAut.outAutMk (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ))) ≠ 1 := by
  intro h
  let a : (Monoid.cyclicNerve (Multiplicative ℤ)) _⦋0⦌ :=
    fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have heq := congrArg
    (fun σ : Equiv.Perm (SSet.π₀ (Monoid.cyclicNerve (Multiplicative ℤ))) ↦
      Monoid.cyclicNervePiZeroEquivConjClasses (Multiplicative ℤ) (σ (SSet.π₀.mk a))) h
  rw [cyclicNervePiZeroEquivConjClasses_apply_cyclicNervePiZeroHom,
    Monoid.cyclicNervePiZeroEquivConjClasses_mk, Equiv.Perm.one_apply,
    Monoid.cyclicNervePiZeroEquivConjClasses_mk, MulAut.outAutMk_apply, conjClassesHom_mk,
    MulEquiv.conjClassesEquiv_mk (M := Multiplicative ℤ) (N := Multiplicative ℤ)
      (MulEquiv.inv (Multiplicative ℤ))] at heq
  have hconj : IsConj ((MulEquiv.inv (Multiplicative ℤ)) (a 0)) (a 0) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp heq
  rw [isConj_iff_eq] at hconj
  have h1 : (-1 : ℤ) = 1 := Multiplicative.ofAdd.injective hconj
  omega

/-- On `Multiplicative ℤ`, the permutation on connected components of
`Monoid.cyclicNerve (Multiplicative ℤ)` induced by the outer automorphism class of group inversion
has exact order `2`. -/
theorem orderOf_cyclicNervePiZeroHom_inv_multiplicativeInt :
    orderOf (cyclicNervePiZeroHom (Multiplicative ℤ)
      (MulAut.outAutMk (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ)))) = 2 := by
  refine orderOf_eq_prime ?_ cyclicNervePiZeroHom_inv_multiplicativeInt_ne_one
  rw [← map_pow]
  have hsq : MulAut.outAutMk (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ)) ^ 2 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, orderOf_outAutMk_inv_multiplicativeInt]
  rw [hsq, map_one]

end PaperLib.MulAut.OutAut
