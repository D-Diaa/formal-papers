module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MarkedIdeal
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Map
public import TauCeti.RingTheory.Derivation.FormallyEtale

import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.RingTheory.Derivation.Ideal

/-!
# Derivation Ideals, Stalk-Étale Base Change, and Étale Invariance of Marked Ideals

This module develops the algebraic and scheme-theoretic étale invariance pillars underlying
maximal-contact hypersurfaces and canonical characteristic-zero desingularization (Bierstone–Milman
1997; Włodarczyk 2005, §3.4; Kollár 2007, Ch. 3):

1. **First-order and iterated derivation ideals and formally étale commutation**: defines
   `firstDerivIdeal R I`, `iterDerivIdeal R k I`, and `liftDerivOfFormallyEtale B D`, establishes
   monotonicity, additivity, Leibniz product and power-drop bounds (`iterDerivIdeal_pow_le`), local
   and prime vanishing-order drop (`orderAt_le_iterDerivIdeal_add`), and exact commutation
   `(iterDerivIdeal R k I).map (algebraMap A B) = iterDerivIdeal R k (I.map (algebraMap A B))`
   along formally étale extensions of smooth algebras (`map_iterDerivIdeal_eq_of_smooth`).
2. **Faithfully flat unramified local order laws and `IsStalkEtaleLike` scheme base change**: proves
   vanishing-order non-decrease under local homomorphisms and exact preservation under faithfully
   flat unramified extensions, defines `IsStalkEtaleLike f` (with instances for flat formally
   unramified locally finite-type morphisms, étale morphisms, open immersions, and isomorphisms),
   and proves functorial pullback, exact singular-locus preimage commutation, and cover descent of
   `MarkedIdeal.IsResolved` and `MarkedIdeal.IsPermissibleCenter`.
3. **Étale normal crossings charts, concrete witnesses, and ramified sharpness**: proves derivation
   exhaustion and exact vanishing-order bounds on `TauCeti.SmoothPair.AlgebraicChart`, constructs
   Zariski-localization and affine-plane open-immersion witnesses, and formalizes Kollár's ramified
   quadratic counterexample `t ↦ u²` showing strict order jump and failure of derivation
   commutation without the unramified hypothesis.

## Main declarations

* `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.firstDerivIdeal`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.iterDerivIdeal`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.liftDerivOfFormallyEtale`: first-order and
  iterated `R`-derivation ideals and unique derivation lifts along formally étale extensions.
* `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.iterDerivIdeal_pow_le`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.orderAt_le_iterDerivIdeal_add`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.map_iterDerivIdeal_eq`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.map_iterDerivIdeal_eq_of_smooth`:
  Leibniz power drop, prime vanishing-order drop, and formally étale commutation.
* `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.localOrder_le_map_of_isLocalHom`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.localOrder_map_eq_of_faithfullyFlat`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.orderAt_map_eq_of_etale`: local and
  prime vanishing-order laws under local and faithfully flat unramified homomorphisms.
* `IsStalkEtaleLike`, `preimage_singularLocus_subset_comap`,
  `singularLocus_comap_eq_of_isStalkEtaleLike`,
  `isResolved_iff_forall_comap_of_iUnion_range_eq_univ`,
  `isPermissibleCenter_iff_forall_comap_of_iUnion_range_eq_univ`:
  stalk-étale-like scheme morphisms, singular-locus commutation, and cover descent.
* `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.algebraicChart_iterDerivIdeal_eq_top`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.algebraicChart_orderAt_le_r`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.modelChart_orderAt_origin_eq_r`:
  derivation exhaustion and order bounds on `TauCeti.SmoothPair.AlgebraicChart`.
* `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.iterDerivIdeal_span_X_cube_rat`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.quadRamifiedMarkedIdeal_sharpness`,
  `AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange.map_firstDerivIdeal_ne_quadRamifiedHom`:
  concrete Zariski/open-immersion witnesses and Kollár's ramified quadratic counterexample.
-/

@[expose] public section

universe u

open CategoryTheory IsLocalRing Polynomial TopologicalSpace

namespace AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange

/-! ### 1. First-Order and Iterated Derivation Ideals and Formally Étale Lifts -/

section DerivationIdeals

variable (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
/-- The *first-order `R`-derivation ideal* `𝒟_R(I)` of `I : Ideal A`, generated over `A` by `I`
together with `{D f | D : Derivation R A A, f ∈ I}`. -/
noncomputable def firstDerivIdeal (I : Ideal A) : Ideal A :=
  I ⊔ Ideal.span {x : A | ∃ (D : Derivation R A A) (f : A), f ∈ I ∧ D f = x}

/-- Definitional unfolding of `firstDerivIdeal R I`. -/
theorem firstDerivIdeal_def (I : Ideal A) :
    firstDerivIdeal R I =
      I ⊔ Ideal.span {x : A | ∃ (D : Derivation R A A) (f : A), f ∈ I ∧ D f = x} := rfl

/-- `firstDerivIdeal R I` equals the ideal spanned by `I ∪ {D f | D : Derivation R A A, f ∈ I}`. -/
theorem firstDerivIdeal_eq_span (I : Ideal A) :
    firstDerivIdeal R I =
      Ideal.span ((I : Set A) ∪ {x : A | ∃ (D : Derivation R A A) (f : A), f ∈ I ∧ D f = x}) := by
  rw [Ideal.span_union, Ideal.span_eq]
  rfl

/-- The *`k`-th iterated `R`-derivation ideal* `𝒟_R^k(I)`, defined by `k`-fold application of
`firstDerivIdeal R`. -/
noncomputable def iterDerivIdeal : ℕ → Ideal A → Ideal A
  | 0, I => I
  | k + 1, I => firstDerivIdeal R (iterDerivIdeal k I)

/-- At order `0`, `iterDerivIdeal R 0 I` equals `I`. -/
@[simp, grind =] theorem iterDerivIdeal_zero (I : Ideal A) : iterDerivIdeal R 0 I = I :=
  rfl

/-- At order `k + 1`, `iterDerivIdeal R (k + 1) I` applies `firstDerivIdeal R` to
`iterDerivIdeal R k I`. -/
@[simp, grind =] theorem iterDerivIdeal_succ (k : ℕ) (I : Ideal A) :
    iterDerivIdeal R (k + 1) I = firstDerivIdeal R (iterDerivIdeal R k I) := rfl

/-- At order `1`, `iterDerivIdeal R 1 I` equals `firstDerivIdeal R I`. -/
theorem iterDerivIdeal_one (I : Ideal A) : iterDerivIdeal R 1 I = firstDerivIdeal R I := rfl

/-- Every ideal is contained in its first-order derivation ideal. -/
theorem le_firstDerivIdeal (I : Ideal A) : I ≤ firstDerivIdeal R I := le_sup_left

variable {R} in
/-- For every `D : Derivation R A A` and `f ∈ I`, `D f` belongs to `firstDerivIdeal R I`. -/
theorem derivation_apply_mem_firstDerivIdeal (D : Derivation R A A) {I : Ideal A} {f : A}
    (hf : f ∈ I) : D f ∈ firstDerivIdeal R I :=
  Submodule.mem_sup_right (Ideal.subset_span ⟨D, f, hf, rfl⟩)

/-- Universal containment criterion for `firstDerivIdeal R I`. -/
theorem firstDerivIdeal_le_iff {I J : Ideal A} :
    firstDerivIdeal R I ≤ J ↔ I ≤ J ∧ ∀ (D : Derivation R A A), ∀ f ∈ I, D f ∈ J := by
  rw [firstDerivIdeal_def, sup_le_iff, Ideal.span_le]
  refine and_congr_right fun _ ↦ ⟨fun h D f hf ↦ h ⟨D, f, hf, rfl⟩, ?_⟩
  rintro h _ ⟨D, f, hf, rfl⟩
  exact h D f hf

/-- The first-order derivation ideal of `⊥` is `⊥`. -/
@[simp, grind =] theorem firstDerivIdeal_bot : firstDerivIdeal R (⊥ : Ideal A) = ⊥ := by
  rw [← le_bot_iff, firstDerivIdeal_le_iff]
  refine ⟨le_rfl, fun D f hf ↦ ?_⟩
  rw [Ideal.mem_bot.mp hf, map_zero]
  exact Ideal.zero_mem ⊥

/-- The first-order derivation ideal of `⊤` is `⊤`. -/
@[simp, grind =] theorem firstDerivIdeal_top : firstDerivIdeal R (⊤ : Ideal A) = ⊤ :=
  top_unique (le_firstDerivIdeal R ⊤)

variable {R} in
/-- `firstDerivIdeal R` is monotone with respect to ideal inclusion. -/
theorem firstDerivIdeal_mono {I J : Ideal A} (h : I ≤ J) :
    firstDerivIdeal R I ≤ firstDerivIdeal R J :=
  (firstDerivIdeal_le_iff R).mpr ⟨h.trans (le_firstDerivIdeal R J),
    fun D _ hf ↦ derivation_apply_mem_firstDerivIdeal D (h hf)⟩

/-- `firstDerivIdeal R` preserves binary suprema (sums) of ideals. -/
@[simp, grind =] theorem firstDerivIdeal_sup (I J : Ideal A) :
    firstDerivIdeal R (I ⊔ J) = firstDerivIdeal R I ⊔ firstDerivIdeal R J := by
  refine le_antisymm ?_ (sup_le (firstDerivIdeal_mono le_sup_left)
    (firstDerivIdeal_mono le_sup_right))
  rw [firstDerivIdeal_le_iff]
  refine ⟨sup_le_sup (le_firstDerivIdeal R I) (le_firstDerivIdeal R J), fun D f hf ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨D a, derivation_apply_mem_firstDerivIdeal D ha,
    D b, derivation_apply_mem_firstDerivIdeal D hb, rfl⟩

/-- **Leibniz product law**: `𝒟_R(I * J) ≤ 𝒟_R(I) * J ⊔ I * 𝒟_R(J)`. -/
theorem firstDerivIdeal_mul_le_sup (I J : Ideal A) :
    firstDerivIdeal R (I * J) ≤ firstDerivIdeal R I * J ⊔ I * firstDerivIdeal R J := by
  rw [firstDerivIdeal_le_iff]
  refine ⟨(Ideal.mul_mono_left (le_firstDerivIdeal R I)).trans le_sup_left, fun D x hx ↦ ?_⟩
  refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    have h₁ : a * D b ∈ I * firstDerivIdeal R J :=
      Ideal.mul_mem_mul ha (derivation_apply_mem_firstDerivIdeal D hb)
    have h₂ : b * D a ∈ firstDerivIdeal R I * J := by
      rw [mul_comm b (D a)]
      exact Ideal.mul_mem_mul (derivation_apply_mem_firstDerivIdeal D ha) hb
    exact add_mem (Submodule.mem_sup_right h₁) (Submodule.mem_sup_left h₂)
  · rw [map_add]
    exact add_mem hu hv

/-- Coarse multiplicative bound `𝒟_R(I * J) ≤ 𝒟_R(I) * 𝒟_R(J)`. -/
theorem firstDerivIdeal_mul_le (I J : Ideal A) :
    firstDerivIdeal R (I * J) ≤ firstDerivIdeal R I * firstDerivIdeal R J :=
  (firstDerivIdeal_mul_le_sup R I J).trans <|
    sup_le (Ideal.mul_mono_right (le_firstDerivIdeal R J))
      (Ideal.mul_mono_left (le_firstDerivIdeal R I))

/-- **First-order Leibniz power drop**: `𝒟_R(I ^ (m + 1)) ≤ I ^ m` for every `m : ℕ`. -/
theorem firstDerivIdeal_pow_succ_le (I : Ideal A) (m : ℕ) :
    firstDerivIdeal R (I ^ (m + 1)) ≤ I ^ m := by
  rw [firstDerivIdeal_le_iff]
  refine ⟨Ideal.pow_le_pow_right (Nat.le_succ m), fun D x hx ↦ ?_⟩
  simpa only [Ideal.smul_top_eq_map, Algebra.algebraMap_self, RingHom.id_apply, Ideal.map_id,
    Submodule.restrictScalars_mem] using D.apply_mem_pow_smul_top_of_mem_pow_succ hx

/-- `iterDerivIdeal R k ⊥ = ⊥` for every `k : ℕ`. -/
@[simp, grind =] theorem iterDerivIdeal_bot (k : ℕ) : iterDerivIdeal R k (⊥ : Ideal A) = ⊥ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterDerivIdeal_succ, ih, firstDerivIdeal_bot]

/-- `iterDerivIdeal R k ⊤ = ⊤` for every `k : ℕ`. -/
@[simp, grind =] theorem iterDerivIdeal_top (k : ℕ) : iterDerivIdeal R k (⊤ : Ideal A) = ⊤ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterDerivIdeal_succ, ih, firstDerivIdeal_top]

/-- Every ideal is contained in all of its iterated derivation ideals. -/
theorem le_iterDerivIdeal (k : ℕ) (I : Ideal A) : I ≤ iterDerivIdeal R k I := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_firstDerivIdeal R (iterDerivIdeal R k I))

variable {R} in
/-- `iterDerivIdeal R k` is monotone in the ideal `I`. -/
theorem iterDerivIdeal_mono {k : ℕ} {I J : Ideal A} (h : I ≤ J) :
    iterDerivIdeal R k I ≤ iterDerivIdeal R k J := by
  induction k with
  | zero => exact h
  | succ k ih => exact firstDerivIdeal_mono ih

variable {R} in
/-- `iterDerivIdeal R k I` is monotone in the iteration order `k : ℕ`. -/
theorem iterDerivIdeal_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (I : Ideal A) :
    iterDerivIdeal R k₁ I ≤ iterDerivIdeal R k₂ I := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_firstDerivIdeal R _)

/-- `iterDerivIdeal R k` preserves binary suprema (sums) of ideals. -/
@[simp, grind =] theorem iterDerivIdeal_sup (k : ℕ) (I J : Ideal A) :
    iterDerivIdeal R k (I ⊔ J) = iterDerivIdeal R k I ⊔ iterDerivIdeal R k J := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterDerivIdeal_succ, ih, firstDerivIdeal_sup]
    rfl

/-- **Semigroup law for iterated derivation ideals**:
`iterDerivIdeal R (j + k) I = iterDerivIdeal R j (iterDerivIdeal R k I)`. -/
theorem iterDerivIdeal_add (j k : ℕ) (I : Ideal A) :
    iterDerivIdeal R (j + k) I = iterDerivIdeal R j (iterDerivIdeal R k I) := by
  induction j with
  | zero =>
    rw [Nat.zero_add, iterDerivIdeal_zero]
  | succ j ih =>
    rw [Nat.succ_add, iterDerivIdeal_succ, ih, iterDerivIdeal_succ]

/-- Right-nested unfolding `iterDerivIdeal R (k + 1) I = iterDerivIdeal R k (firstDerivIdeal R I)`.
-/
theorem iterDerivIdeal_succ_right (k : ℕ) (I : Ideal A) :
    iterDerivIdeal R (k + 1) I = iterDerivIdeal R k (firstDerivIdeal R I) :=
  iterDerivIdeal_add R k 1 I

/-- Subtraction-free Leibniz power drop: `iterDerivIdeal R k (I ^ (n + k)) ≤ I ^ n`. -/
theorem iterDerivIdeal_pow_add_le (k n : ℕ) (I : Ideal A) :
    iterDerivIdeal R k (I ^ (n + k)) ≤ I ^ n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.add_zero, iterDerivIdeal_zero]
  | succ k ih =>
    have hexp : n + (k + 1) = (n + 1) + k := by omega
    rw [hexp, iterDerivIdeal_succ]
    exact (firstDerivIdeal_mono (ih (n + 1))).trans (firstDerivIdeal_pow_succ_le R I n)

/-- **Iterated Leibniz power drop**: `iterDerivIdeal R k (I ^ m) ≤ I ^ (m - k)`. -/
theorem iterDerivIdeal_pow_le (k m : ℕ) (I : Ideal A) :
    iterDerivIdeal R k (I ^ m) ≤ I ^ (m - k) := by
  by_cases hkm : k ≤ m
  · have h := iterDerivIdeal_pow_add_le R k (m - k) I
    rwa [Nat.sub_add_cancel hkm] at h
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hkm), pow_zero, Ideal.one_eq_top]
    exact le_top

/-- On a local `R`-algebra `A`, passing to `firstDerivIdeal R I` drops `localOrder` by at most `1`:
`I.localOrder ≤ (firstDerivIdeal R I).localOrder + 1`. -/
theorem localOrder_le_firstDerivIdeal_add_one [IsLocalRing A] (I : Ideal A) :
    I.localOrder ≤ (firstDerivIdeal R I).localOrder + 1 := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro r hr
  cases r with
  | zero => exact bot_le
  | succ n =>
    have hle : I ≤ maximalIdeal A ^ (n + 1) := (Ideal.natCast_le_localOrder_iff I (n + 1)).mp hr
    have hd : firstDerivIdeal R I ≤ maximalIdeal A ^ n :=
      (firstDerivIdeal_mono hle).trans (firstDerivIdeal_pow_succ_le R (maximalIdeal A) n)
    have hn : (n : ℕ∞) ≤ (firstDerivIdeal R I).localOrder :=
      (Ideal.natCast_le_localOrder_iff _ n).mpr hd
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add hn le_rfl

/-- On a local `R`-algebra `A`, `I.localOrder ≤ (iterDerivIdeal R k I).localOrder + k`. -/
theorem localOrder_le_iterDerivIdeal_add [IsLocalRing A] (k : ℕ) (I : Ideal A) :
    I.localOrder ≤ (iterDerivIdeal R k I).localOrder + k := by
  induction k with
  | zero =>
    rw [iterDerivIdeal_zero, Nat.cast_zero, add_zero]
  | succ k ih =>
    refine ih.trans ?_
    have hstep := localOrder_le_firstDerivIdeal_add_one R (iterDerivIdeal R k I)
    rw [iterDerivIdeal_succ, Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm]
    exact add_le_add hstep le_rfl

end DerivationIdeals

/-! ### 2. Formally Étale Extension and Smooth-Étale Commutation of Derivation Ideals -/

section FormallyEtaleCommutation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section Lift

variable (B : Type*) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Algebra.FormallyEtale A B]
/-- The unique `R`-derivation `Derivation R B B` extending `D : Derivation R A A` along a formally
étale `A`-algebra `B`. -/
noncomputable def liftDerivOfFormallyEtale (D : Derivation R A A) : Derivation R B B :=
  Derivation.extendOfFormallyEtale B ((Algebra.linearMap A B).compDer D)

/-- `liftDerivOfFormallyEtale B D` commutes with `algebraMap A B` on every element of `A`. -/
@[simp, grind =] theorem liftDerivOfFormallyEtale_algebraMap (D : Derivation R A A) (a : A) :
    liftDerivOfFormallyEtale B D (algebraMap A B a) = algebraMap A B (D a) := by
  rw [liftDerivOfFormallyEtale, Derivation.extendOfFormallyEtale_algebraMap]
  rfl

variable {B} in
/-- Uniqueness of `liftDerivOfFormallyEtale`: any `δ : Derivation R B B` extending `D` along
`algebraMap A B` equals `liftDerivOfFormallyEtale B D`. -/
theorem eq_liftDerivOfFormallyEtale (D : Derivation R A A) {δ : Derivation R B B}
    (h : ∀ a : A, δ (algebraMap A B a) = algebraMap A B (D a)) :
    δ = liftDerivOfFormallyEtale B D :=
  Derivation.eq_extendOfFormallyEtale ((Algebra.linearMap A B).compDer D) h

end Lift

section Commutation

variable {B : Type*} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
/-- **Formally étale pushforward inclusion**: when `B` is formally étale over `A`,
`(firstDerivIdeal R I).map (algebraMap A B) ≤ firstDerivIdeal R (I.map (algebraMap A B))`. -/
theorem map_firstDerivIdeal_le [Algebra.FormallyEtale A B] (I : Ideal A) :
    (firstDerivIdeal R I).map (algebraMap A B) ≤ firstDerivIdeal R (I.map (algebraMap A B)) := by
  rw [Ideal.map_le_iff_le_comap, firstDerivIdeal_le_iff]
  refine ⟨fun a ha ↦ le_firstDerivIdeal R _ (Ideal.mem_map_of_mem _ ha), fun D f hf ↦ ?_⟩
  rw [Ideal.mem_comap, ← liftDerivOfFormallyEtale_algebraMap B D f]
  exact derivation_apply_mem_firstDerivIdeal (liftDerivOfFormallyEtale B D)
    (Ideal.mem_map_of_mem (algebraMap A B) hf)

/-- Iterated formally étale pushforward inclusion: when `B` is formally étale over `A`,
`(iterDerivIdeal R k I).map (algebraMap A B) ≤ iterDerivIdeal R k (I.map (algebraMap A B))`. -/
theorem map_iterDerivIdeal_le [Algebra.FormallyEtale A B] (k : ℕ) (I : Ideal A) :
    (iterDerivIdeal R k I).map (algebraMap A B) ≤
      iterDerivIdeal R k (I.map (algebraMap A B)) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterDerivIdeal_succ, iterDerivIdeal_succ]
    exact (map_firstDerivIdeal_le (iterDerivIdeal R k I)).trans (firstDerivIdeal_mono ih)

/-- **Finite projective Kähler pullback inclusion**: if `Ω[A⁄R]` is finitely generated and
projective over `A`, then `firstDerivIdeal R (I.map (algebraMap A B)) ≤
(firstDerivIdeal R I).map (algebraMap A B)` for *every* commutative `A`-algebra `B`. -/
theorem firstDerivIdeal_map_le [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (I : Ideal A) :
    firstDerivIdeal R (I.map (algebraMap A B)) ≤
      (firstDerivIdeal R I).map (algebraMap A B) := by
  classical
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' A Ω[A⁄R]
  obtain ⟨s, hgs⟩ := Module.projective_lifting_property g LinearMap.id hg
  rw [firstDerivIdeal_le_iff]
  refine ⟨Ideal.map_mono (le_firstDerivIdeal R I), fun δ x hx ↦ ?_⟩
  have hgen : ∀ a ∈ I, δ (algebraMap A B a) ∈ (firstDerivIdeal R I).map (algebraMap A B) := by
    intro a ha
    let δA : Derivation R A B := δ.compAlgebraMap A
    let φ : Ω[A⁄R] →ₗ[A] B := δA.liftKaehlerDifferential
    have hφ : δ (algebraMap A B a) = φ (KaehlerDifferential.D R A a) := by
      change δA a = (φ.compDer (KaehlerDifferential.D R A)) a
      rw [Derivation.liftKaehlerDifferential_comp]
    let v : Fin m → A := s (KaehlerDifferential.D R A a)
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : A) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hgs_a : g v = KaehlerDifferential.D R A a := LinearMap.congr_fun hgs _
    rw [hφ, ← hgs_a, hv, map_sum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    let Di : Derivation R A A := ((LinearMap.proj i).comp s).compDer (KaehlerDifferential.D R A)
    have hDi : v i = Di a := rfl
    rw [map_smul, map_smul, hDi, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _
      (Ideal.mem_map_of_mem _ (derivation_apply_mem_firstDerivIdeal Di ha))
  refine Submodule.span_induction (p := fun y _ ↦
      δ y ∈ (firstDerivIdeal R I).map (algebraMap A B)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    exact hgen a ha
  · rw [map_zero]
    exact zero_mem _
  · intro u w _ _ hu hw
    rw [map_add]
    exact add_mem hu hw
  · intro b y hy ih
    rw [smul_eq_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
    have hy' : y ∈ (firstDerivIdeal R I).map (algebraMap A B) :=
      Ideal.map_mono (le_firstDerivIdeal R I) hy
    exact add_mem (Ideal.mul_mem_left _ b ih) (Ideal.mul_mem_right (δ b) _ hy')

/-- Iterated Kähler pullback inclusion when `Ω[A⁄R]` is finitely generated and projective over `A`.
-/
theorem iterDerivIdeal_map_le [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    (k : ℕ) (I : Ideal A) :
    iterDerivIdeal R k (I.map (algebraMap A B)) ≤
      (iterDerivIdeal R k I).map (algebraMap A B) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterDerivIdeal_succ, iterDerivIdeal_succ]
    exact (firstDerivIdeal_mono ih).trans (firstDerivIdeal_map_le (iterDerivIdeal R k I))

/-- **Exact commutation of `firstDerivIdeal` (Włodarczyk 2005 Lemma 3.4.1 / Kollár 2007
Prop. 3.51)**: when `Ω[A⁄R]` is finitely generated projective over `A` and `B` is formally étale
over `A`, `(firstDerivIdeal R I).map (algebraMap A B) = firstDerivIdeal R (I.map (algebraMap A B))`.
-/
theorem map_firstDerivIdeal_eq [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    [Algebra.FormallyEtale A B] (I : Ideal A) :
    (firstDerivIdeal R I).map (algebraMap A B) = firstDerivIdeal R (I.map (algebraMap A B)) :=
  le_antisymm (map_firstDerivIdeal_le I) (firstDerivIdeal_map_le I)

/-- **Exact commutation of `iterDerivIdeal`** when `Ω[A⁄R]` is finitely generated projective over
`A` and `B` is formally étale over `A`. -/
theorem map_iterDerivIdeal_eq [Module.Finite A Ω[A⁄R]] [Module.Projective A Ω[A⁄R]]
    [Algebra.FormallyEtale A B] (k : ℕ) (I : Ideal A) :
    (iterDerivIdeal R k I).map (algebraMap A B) =
      iterDerivIdeal R k (I.map (algebraMap A B)) :=
  le_antisymm (map_iterDerivIdeal_le k I) (iterDerivIdeal_map_le k I)

/-- Specialization of `map_firstDerivIdeal_eq` to a smooth `R`-algebra `A` and a formally étale
`A`-algebra `B`. -/
theorem map_firstDerivIdeal_eq_of_smooth [Algebra.Smooth R A] [Algebra.FormallyEtale A B]
    (I : Ideal A) :
    (firstDerivIdeal R I).map (algebraMap A B) = firstDerivIdeal R (I.map (algebraMap A B)) :=
  map_firstDerivIdeal_eq I

/-- Specialization of `map_iterDerivIdeal_eq` to a smooth `R`-algebra `A` and a formally étale
`A`-algebra `B`. -/
theorem map_iterDerivIdeal_eq_of_smooth [Algebra.Smooth R A] [Algebra.FormallyEtale A B]
    (k : ℕ) (I : Ideal A) :
    (iterDerivIdeal R k I).map (algebraMap A B) =
      iterDerivIdeal R k (I.map (algebraMap A B)) :=
  map_iterDerivIdeal_eq k I

end Commutation

variable (R) in
/-- **Prime-ideal vanishing-order drop**: for every commutative `R`-algebra `A`, every ideal
`I : Ideal A`, and every `p : PrimeSpectrum A`,
`I.orderAt p ≤ (firstDerivIdeal R I).orderAt p + 1`. -/
theorem orderAt_le_firstDerivIdeal_add_one (I : Ideal A) (p : PrimeSpectrum A) :
    I.orderAt p ≤ (firstDerivIdeal R I).orderAt p + 1 := by
  let Ap := Localization.AtPrime p.asIdeal
  have het : Algebra.FormallyEtale A Ap :=
    Algebra.FormallyEtale.of_isLocalization p.asIdeal.primeCompl
  have hloc := localOrder_le_firstDerivIdeal_add_one R (I.map (algebraMap A Ap))
  have hanti : (firstDerivIdeal R (I.map (algebraMap A Ap))).localOrder ≤
      ((firstDerivIdeal R I).map (algebraMap A Ap)).localOrder :=
    Ideal.localOrder_anti (map_firstDerivIdeal_le (R := R) (B := Ap) I)
  rw [Ideal.orderAt_def, Ideal.orderAt_def]
  exact hloc.trans (add_le_add hanti le_rfl)

variable (R) in
/-- **Iterated prime-ideal vanishing-order drop**: for every `k : ℕ`, `I : Ideal A`, and
`p : PrimeSpectrum A`, `I.orderAt p ≤ (iterDerivIdeal R k I).orderAt p + k`. -/
theorem orderAt_le_iterDerivIdeal_add (k : ℕ) (I : Ideal A) (p : PrimeSpectrum A) :
    I.orderAt p ≤ (iterDerivIdeal R k I).orderAt p + k := by
  induction k with
  | zero =>
    rw [iterDerivIdeal_zero, Nat.cast_zero, add_zero]
  | succ k ih =>
    refine ih.trans ?_
    have hstep := orderAt_le_firstDerivIdeal_add_one R (iterDerivIdeal R k I) p
    rw [iterDerivIdeal_succ, Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm]
    exact add_le_add hstep le_rfl

/-- Along a Zariski localization `Localization.Away s` of a smooth `R`-algebra `A`, all iterated
`R`-derivation ideals commute with extension. -/
theorem map_iterDerivIdeal_localizationAway [Algebra.Smooth R A] (s : A) (k : ℕ) (I : Ideal A) :
    (iterDerivIdeal R k I).map (algebraMap A (Localization.Away s)) =
      iterDerivIdeal R k (I.map (algebraMap A (Localization.Away s))) :=
  have : Algebra.FormallyEtale A (Localization.Away s) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  map_iterDerivIdeal_eq_of_smooth k I

/-- When `A` is formally unramified over `R`, every `R`-derivation of `A` vanishes and
`firstDerivIdeal R I = I`. -/
theorem firstDerivIdeal_eq_self_of_formallyUnramified [Algebra.FormallyUnramified R A]
    (I : Ideal A) : firstDerivIdeal R I = I := by
  refine le_antisymm ?_ (le_firstDerivIdeal R I)
  rw [firstDerivIdeal_le_iff]
  refine ⟨le_rfl, fun D f _ ↦ ?_⟩
  have hD : D = 0 := Derivation.eq_of_formallyUnramified (S := R) fun r ↦ D.map_algebraMap r
  rw [hD, zero_apply]
  exact zero_mem I

end FormallyEtaleCommutation

/-! ### 3. Local-Ring and Prime-Spectrum Vanishing Orders under Faithfully Flat Unramified Maps -/

section LocalOrderLaws

/-- Under any local homomorphism `f : R →+* S` of local commutative rings, local vanishing order is
non-decreasing: `I.localOrder ≤ (I.map f).localOrder`. -/
theorem localOrder_le_map_of_isLocalHom {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (I : Ideal R) :
    I.localOrder ≤ (I.map f).localOrder := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  rw [Ideal.natCast_le_localOrder_iff] at hn ⊢
  calc
    I.map f ≤ (maximalIdeal R ^ n).map f := Ideal.map_mono hn
    _ = ((maximalIdeal R).map f) ^ n := Ideal.map_pow f (maximalIdeal R) n
    _ ≤ maximalIdeal S ^ n := Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le f) n

/-- Along a faithfully flat algebra map `A → B`, ideal extension reflects and preserves inclusion:
`I.map (algebraMap A B) ≤ K.map (algebraMap A B) ↔ I ≤ K`. -/
@[scoped simp, grind =]
theorem map_le_map_iff_of_faithfullyFlat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {I K : Ideal A} :
    I.map (algebraMap A B) ≤ K.map (algebraMap A B) ↔ I ≤ K := by
  refine ⟨fun h ↦ ?_, Ideal.map_mono⟩
  have hc := Ideal.comap_mono (f := algebraMap A B) h
  rwa [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.comap_map_eq_self_of_faithfullyFlat] at hc

/-- **Faithfully flat unramified local-order preservation**: if `S` is a faithfully flat local
`R`-algebra with `(maximalIdeal R).map (algebraMap R S) = maximalIdeal S`, then
`(I.map (algebraMap R S)).localOrder = I.localOrder` for every `I : Ideal R`. -/
theorem localOrder_map_eq_of_faithfullyFlat {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) (I : Ideal R) :
    (I.map (algebraMap R S)).localOrder = I.localOrder := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [Ideal.natCast_le_localOrder_iff, Ideal.natCast_le_localOrder_iff, ← hmax,
    ← Ideal.map_pow, map_le_map_iff_of_faithfullyFlat]

/-- Ring-homomorphism form of `localOrder_map_eq_of_faithfullyFlat` for `f : R →+* S` satisfying
`f.FaithfullyFlat` and `(maximalIdeal R).map f = maximalIdeal S`. -/
theorem localOrder_map_eq_of_ringHom_faithfullyFlat {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (hf : f.FaithfullyFlat)
    (hmax : (maximalIdeal R).map f = maximalIdeal S) (I : Ideal R) :
    (I.map f).localOrder = I.localOrder := by
  let _ : Algebra R S := f.toAlgebra
  have hff : Module.FaithfullyFlat R S := hf
  exact localOrder_map_eq_of_faithfullyFlat hmax I

/-- Along any flat, local, essentially finite-type, formally unramified algebra map `R → S` between
local rings, `(I.map (algebraMap R S)).localOrder = I.localOrder`. -/
theorem localOrder_map_eq_of_flat_of_formallyUnramified {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] (I : Ideal R) :
    (I.map (algebraMap R S)).localOrder = I.localOrder := by
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact localOrder_map_eq_of_faithfullyFlat Algebra.FormallyUnramified.map_maximalIdeal I

/-- Along any ring homomorphism `f : A →+* B`, prime vanishing order is non-decreasing:
`I.orderAt (PrimeSpectrum.comap f q) ≤ (I.map f).orderAt q`. -/
theorem orderAt_comap_le {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A)
    (q : PrimeSpectrum B) :
    I.orderAt (PrimeSpectrum.comap f q) ≤ (I.map f).orderAt q := by
  let p := PrimeSpectrum.comap f q
  let fLoc := Localization.localRingHom p.asIdeal q.asIdeal f rfl
  have : IsLocalHom fLoc := Localization.isLocalHom_localRingHom p.asIdeal q.asIdeal f rfl
  have hcomp : fLoc.comp (algebraMap A (Localization.AtPrime p.asIdeal)) =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp f :=
    RingHom.ext (Localization.localRingHom_to_map p.asIdeal q.asIdeal f rfl)
  have hmap : (I.map (algebraMap A (Localization.AtPrime p.asIdeal))).map fLoc =
      (I.map f).map (algebraMap B (Localization.AtPrime q.asIdeal)) := by
    rw [Ideal.map_map, hcomp, ← Ideal.map_map]
  rw [Ideal.orderAt_def, Ideal.orderAt_def, ← hmap]
  exact localOrder_le_map_of_isLocalHom fLoc _

end LocalOrderLaws

/-! ### 4. Stalk-Étale-Like Scheme Morphisms and Marked-Ideal Base Change -/

section StalkEtaleLike

variable {Z Y X : Scheme.{u}}
/-- A morphism of schemes `f : Y ⟶ X` is *stalk-étale-like* if at every point `y : Y` the induced
stalk map `(f.stalkMap y).hom : 𝒪_{X, f y} →+* 𝒪_{Y, y}` is faithfully flat and extends the
maximal ideal of `𝒪_{X, f y}` to the maximal ideal of `𝒪_{Y, y}` (`𝔪_{X, f y} · 𝒪_{Y, y} =
𝔪_{Y, y}`). -/
class IsStalkEtaleLike (f : Y ⟶ X) : Prop where
  /-- Every stalk map `(f.stalkMap y).hom` is faithfully flat. -/
  faithfullyFlat_stalkMap : ∀ y : Y, (f.stalkMap y).hom.FaithfullyFlat
  /-- Every stalk map extends `maximalIdeal (X.presheaf.stalk (f y))` onto
  `maximalIdeal (Y.presheaf.stalk y)`. -/
  map_maximalIdeal_stalkMap :
    ∀ y : Y, (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom =
      maximalIdeal (Y.presheaf.stalk y)

/-- Explicit characterization of `IsStalkEtaleLike f`. -/
@[simp, grind =] theorem isStalkEtaleLike_iff (f : Y ⟶ X) :
    IsStalkEtaleLike f ↔
      (∀ y : Y, (f.stalkMap y).hom.FaithfullyFlat) ∧
        ∀ y : Y, (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom =
          maximalIdeal (Y.presheaf.stalk y) :=
  ⟨fun h ↦ ⟨h.faithfullyFlat_stalkMap, h.map_maximalIdeal_stalkMap⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every flat, formally unramified, locally finite-type scheme morphism is stalk-étale-like. -/
instance instIsStalkEtaleLikeOfFlatOfFormallyUnramified (f : Y ⟶ X) [Flat f]
    [FormallyUnramified f] [LocallyOfFiniteType f] : IsStalkEtaleLike f where
  faithfullyFlat_stalkMap y := by
    let _ : Algebra (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
    have hflat : Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
    have hloc : IsLocalHom (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  map_maximalIdeal_stalkMap y := by
    let _ : Algebra (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
    have hloc : IsLocalHom (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
    have hess : Algebra.EssFiniteType (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := by
      rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
      exact LocallyOfFiniteType.stalkMap f y
    have hunr : Algebra.FormallyUnramified (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := by
      rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
      exact FormallyUnramified.stalkMap f y
    exact Algebra.FormallyUnramified.map_maximalIdeal

/-- Every étale morphism of schemes is stalk-étale-like. -/
instance instIsStalkEtaleLikeOfEtale (f : Y ⟶ X) [Etale f] : IsStalkEtaleLike f :=
  have : Flat f := (Etale.iff_flat_and_formallyUnramified.mp ‹_›).1
  inferInstance

/-- Every open immersion of schemes is stalk-étale-like. -/
instance instIsStalkEtaleLikeOfIsOpenImmersion (f : Y ⟶ X) [IsOpenImmersion f] :
    IsStalkEtaleLike f := inferInstance

/-- Every isomorphism of schemes is stalk-étale-like. -/
instance instIsStalkEtaleLikeOfIsIso (f : Y ⟶ X) [IsIso f] : IsStalkEtaleLike f := inferInstance

/-- The identity morphism of any scheme is stalk-étale-like. -/
instance instIsStalkEtaleLikeId (X : Scheme.{u}) : IsStalkEtaleLike (𝟙 X) := inferInstance

/-- Stalk-étale-like morphisms are closed under composition. -/
theorem IsStalkEtaleLike.comp (g : Z ⟶ Y) (f : Y ⟶ X) [hg : IsStalkEtaleLike g]
    [hf : IsStalkEtaleLike f] : IsStalkEtaleLike (g ≫ f) where
  faithfullyFlat_stalkMap z := by
    have hhom : ((g ≫ f).stalkMap z).hom = (g.stalkMap z).hom.comp (f.stalkMap (g z)).hom :=
      congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp g f z)
    have hff : ((g.stalkMap z).hom.comp (f.stalkMap (g z)).hom).FaithfullyFlat :=
      RingHom.FaithfullyFlat.stableUnderComposition _ _
        (hf.faithfullyFlat_stalkMap (g z)) (hg.faithfullyFlat_stalkMap z)
    exact hhom ▸ hff
  map_maximalIdeal_stalkMap z := by
    have hhom : ((g ≫ f).stalkMap z).hom = (g.stalkMap z).hom.comp (f.stalkMap (g z)).hom :=
      congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp g f z)
    have hmax : (maximalIdeal (X.presheaf.stalk (f (g z)))).map
        ((g.stalkMap z).hom.comp (f.stalkMap (g z)).hom) = maximalIdeal (Z.presheaf.stalk z) := by
      rw [← Ideal.map_map, hf.map_maximalIdeal_stalkMap (g z), hg.map_maximalIdeal_stalkMap z]
    exact hhom ▸ hmax

/-- **Functorial order non-decrease**: for *every* morphism of schemes `f : Y ⟶ X`, ideal sheaf
`I : X.IdealSheafData`, and point `y : Y`, `I.orderAt (f y) ≤ (I.comap f).orderAt y`. -/
theorem orderAt_le_orderAt_comap (I : X.IdealSheafData) (f : Y ⟶ X) (y : Y) :
    I.orderAt (f y) ≤ (I.comap f).orderAt y := by
  rw [Scheme.IdealSheafData.orderAt_def, Scheme.IdealSheafData.orderAt_def,
    Scheme.IdealSheafData.stalkIdeal_comap]
  exact localOrder_le_map_of_isLocalHom (f.stalkMap y).hom (I.stalkIdeal (f y))

/-- **Functorial singular-locus containment**: for *every* morphism of schemes `f : Y ⟶ X` and
marked ideal `M : MarkedIdeal X`, `f ⁻¹' M.singularLocus ⊆ (M.comap f).singularLocus`. -/
theorem preimage_singularLocus_subset_comap (M : MarkedIdeal X) (f : Y ⟶ X) :
    f ⁻¹' M.singularLocus ⊆ (M.comap f).singularLocus := fun y hy ↦ by
  rw [MarkedIdeal.mem_singularLocus_iff, MarkedIdeal.comap_mult, MarkedIdeal.comap_ideal]
  exact (MarkedIdeal.mem_singularLocus_iff.mp hy).trans (orderAt_le_orderAt_comap M.ideal f y)

/-- **Functorial permissibility preservation**: for *every* morphism of schemes `f : Y ⟶ X`, if
`C` is algebraically permissible for `M`, then `C.comap f` is algebraically permissible for
`M.comap f`. -/
theorem isPermissibleCenter_comap {M : MarkedIdeal X} {C : X.IdealSheafData}
    (hC : M.IsPermissibleCenter C) (f : Y ⟶ X) :
    (M.comap f).IsPermissibleCenter (C.comap f) := by
  rw [MarkedIdeal.isPermissibleCenter_iff, MarkedIdeal.comap_ideal, MarkedIdeal.comap_mult,
    ← Scheme.IdealSheafData.comap_pow]
  exact Scheme.IdealSheafData.comap_mono f hC

/-- **Stalk-étale-like order preservation**: when `IsStalkEtaleLike f`, pulling back `I` along `f`
preserves local vanishing orders at every point `y : Y`. -/
theorem orderAt_comap_eq_of_isStalkEtaleLike (I : X.IdealSheafData) (f : Y ⟶ X)
    [hf : IsStalkEtaleLike f] (y : Y) :
    (I.comap f).orderAt y = I.orderAt (f y) := by
  rw [Scheme.IdealSheafData.orderAt_def, Scheme.IdealSheafData.orderAt_def,
    Scheme.IdealSheafData.stalkIdeal_comap]
  exact localOrder_map_eq_of_ringHom_faithfullyFlat (f.stalkMap y).hom
    (hf.faithfullyFlat_stalkMap y) (hf.map_maximalIdeal_stalkMap y) (I.stalkIdeal (f y))

/-- Along an étale ring homomorphism `f : A →+* B`, prime vanishing order is preserved:
`(I.map f).orderAt q = I.orderAt (PrimeSpectrum.comap f q)`. -/
theorem orderAt_map_eq_of_etale {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Etale) (I : Ideal A) (q : PrimeSpectrum B) :
    (I.map f).orderAt q = I.orderAt (PrimeSpectrum.comap f q) := by
  let p := PrimeSpectrum.comap f q
  let _ : Algebra A B := f.toAlgebra
  have het : Algebra.Etale A B := hf
  have hover : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let fLoc := Localization.localRingHom p.asIdeal q.asIdeal f rfl
  let _ : Algebra (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) :=
    fLoc.toAlgebra
  have : IsScalarTower A (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) :=
    IsScalarTower.of_algebraMap_smul fun a x ↦ by
      rw [Algebra.smul_def, Algebra.smul_def,
        IsScalarTower.algebraMap_apply A B (Localization.AtPrime q.asIdeal)]
      change fLoc (algebraMap A _ a) * x = algebraMap B _ (f a) * x
      rw [show fLoc (algebraMap A _ a) = algebraMap B _ (f a) from
        Localization.localRingHom_to_map p.asIdeal q.asIdeal f rfl a]
  have : IsLocalHom (algebraMap (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal)) :=
    Localization.isLocalHom_localRingHom p.asIdeal q.asIdeal f rfl
  have : Algebra.EssFiniteType (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal) :=
    Algebra.EssFiniteType.of_comp A (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal)
  have : Algebra.FormallyUnramified B (Localization.AtPrime q.asIdeal) :=
    Algebra.FormallyUnramified.of_isLocalization q.asIdeal.primeCompl
  have : Algebra.FormallyUnramified A (Localization.AtPrime q.asIdeal) :=
    Algebra.FormallyUnramified.comp A B (Localization.AtPrime q.asIdeal)
  have : Algebra.FormallyUnramified (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal) :=
    Algebra.FormallyUnramified.of_restrictScalars A (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal)
  have hcomp : (algebraMap (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime q.asIdeal)).comp (algebraMap A (Localization.AtPrime p.asIdeal)) =
      (algebraMap B (Localization.AtPrime q.asIdeal)).comp f :=
    RingHom.ext (Localization.localRingHom_to_map p.asIdeal q.asIdeal f rfl)
  have hmap : (I.map (algebraMap A (Localization.AtPrime p.asIdeal))).map
      (algebraMap (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal)) =
      (I.map f).map (algebraMap B (Localization.AtPrime q.asIdeal)) := by
    rw [Ideal.map_map, hcomp, ← Ideal.map_map]
  rw [Ideal.orderAt_def, Ideal.orderAt_def, ← hmap]
  exact localOrder_map_eq_of_faithfullyFlat Algebra.FormallyUnramified.map_maximalIdeal _

/-- Zariski localization away from `s : A` preserves prime vanishing orders. -/
theorem orderAt_map_localizationAway {A : Type*} [CommRing A] (s : A) (I : Ideal A)
    (q : PrimeSpectrum (Localization.Away s)) :
    (I.map (algebraMap A (Localization.Away s))).orderAt q =
      I.orderAt (PrimeSpectrum.comap (algebraMap A (Localization.Away s)) q) :=
  have : Algebra.Etale A (Localization.Away s) := Algebra.Etale.of_isLocalizationAway s
  orderAt_map_eq_of_etale (algebraMap A (Localization.Away s))
    (RingHom.etale_algebraMap.mpr inferInstance) I q

/-- **Stalk-étale-like singular-locus commutation**: when `IsStalkEtaleLike f`,
`(M.comap f).singularLocus = f ⁻¹' M.singularLocus`. -/
theorem singularLocus_comap_eq_of_isStalkEtaleLike (M : MarkedIdeal X) (f : Y ⟶ X)
    [IsStalkEtaleLike f] :
    (M.comap f).singularLocus = f ⁻¹' M.singularLocus := by
  ext y
  rw [MarkedIdeal.mem_singularLocus_iff, Set.mem_preimage, MarkedIdeal.mem_singularLocus_iff,
    MarkedIdeal.comap_mult, MarkedIdeal.comap_ideal, orderAt_comap_eq_of_isStalkEtaleLike]

/-- Pulling back a resolved marked ideal along a stalk-étale-like morphism yields a resolved marked
ideal. -/
theorem isResolved_comap_of_isStalkEtaleLike {M : MarkedIdeal X} (hM : M.IsResolved) (f : Y ⟶ X)
    [IsStalkEtaleLike f] : (M.comap f).IsResolved := by
  rw [MarkedIdeal.isResolved_iff, singularLocus_comap_eq_of_isStalkEtaleLike,
    MarkedIdeal.isResolved_iff.mp hM, Set.preimage_empty]

/-- Along a surjective stalk-étale-like morphism `f : Y ⟶ X`, `(M.comap f).IsResolved ↔
M.IsResolved`. -/
theorem isResolved_comap_iff_of_surjective (M : MarkedIdeal X) (f : Y ⟶ X) [IsStalkEtaleLike f]
    (hsurj : Function.Surjective f) :
    (M.comap f).IsResolved ↔ M.IsResolved := by
  rw [MarkedIdeal.isResolved_iff, MarkedIdeal.isResolved_iff,
    singularLocus_comap_eq_of_isStalkEtaleLike]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_,
    fun h ↦ by rw [h, Set.preimage_empty]⟩
  obtain ⟨y, rfl⟩ := hsurj x
  exact Set.eq_empty_iff_forall_notMem.mp h y hx

/-- **Cover descent of `MarkedIdeal.IsResolved`**: for any jointly surjective family of
stalk-étale-like morphisms `{f i : Y i ⟶ X}`, `M` is resolved iff every `M.comap (f i)` is
resolved. -/
theorem isResolved_iff_forall_comap_of_iUnion_range_eq_univ {ι : Type*} {Y : ι → Scheme.{u}}
    (M : MarkedIdeal X) (f : ∀ i, Y i ⟶ X) [∀ i, IsStalkEtaleLike (f i)]
    (hcov : (⋃ i, Set.range (f i)) = Set.univ) :
    M.IsResolved ↔ ∀ i, (M.comap (f i)).IsResolved := by
  refine ⟨fun hM i ↦ isResolved_comap_of_isStalkEtaleLike hM (f i), fun hall ↦ ?_⟩
  rw [MarkedIdeal.isResolved_iff, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxmem : x ∈ ⋃ i, Set.range (f i) := hcov.symm ▸ Set.mem_univ x
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hxmem
  have hy : y ∈ (M.comap (f i)).singularLocus := by
    rwa [singularLocus_comap_eq_of_isStalkEtaleLike]
  exact Set.eq_empty_iff_forall_notMem.mp (MarkedIdeal.isResolved_iff.mp (hall i)) y hy

private lemma ideal_le_of_forall_localization_atPrime {R : Type*} [CommRing R] {I J : Ideal R}
    (h : ∀ p : PrimeSpectrum R,
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) ≤
        J.map (algebraMap R (Localization.AtPrime p.asIdeal))) :
    I ≤ J := by
  intro a ha
  by_contra haJ
  have hne : J.colon {a} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, smul_eq_mul, one_mul]
    exact haJ
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (J.colon {a}) hne
  let p : PrimeSpectrum R := ⟨m, hm.isPrime⟩
  have hloc := h p (Ideal.mem_map_of_mem _ ha)
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl] at hloc
  obtain ⟨s, hs, hsa⟩ := hloc
  exact hs (hle (Submodule.mem_colon_singleton.mpr hsa))

/-- **Stalk-local inclusion criterion**: for quasi-coherent ideal sheaves `I, J : X.IdealSheafData`,
`I ≤ J` holds on `X` if and only if `I.stalkIdeal x ≤ J.stalkIdeal x` at every point `x : X`. -/
theorem idealSheaf_le_iff_forall_stalkIdeal_le (I J : X.IdealSheafData) :
    I ≤ J ↔ ∀ x : X, I.stalkIdeal x ≤ J.stalkIdeal x := by
  refine ⟨fun h x ↦ Scheme.IdealSheafData.stalkIdeal_mono h x, fun h U ↦ ?_⟩
  refine ideal_le_of_forall_localization_atPrime fun p ↦ ?_
  let hU : IsAffineOpen U.1 := U.2
  let x : U.1 := ⟨hU.fromSpec p, hU.range_fromSpec.le ⟨p, rfl⟩⟩
  have hp : hU.primeIdealOf x = p :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf x)
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x.1) := (X.presheaf.germ U.1 x.1 x.2).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x.1) (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  let ae := IsLocalization.algEquiv (hU.primeIdealOf x).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf x).asIdeal) (X.presheaf.stalk x.1)
  have he : ae.toRingEquiv.toRingHom.comp
      (algebraMap Γ(X, U) (Localization.AtPrime (hU.primeIdealOf x).asIdeal)) =
      (X.presheaf.germ U.1 x.1 x.2).hom := RingHom.ext ae.commutes
  have hst := h x.1
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ I U x.1 x.2,
    Scheme.IdealSheafData.stalkIdeal_eq_map_germ J U x.1 x.2, ← he, ← Ideal.map_map,
    ← Ideal.map_map] at hst
  have hst' := Ideal.map_mono (f := ae.symm.toRingEquiv.toRingHom) hst
  have hid : ae.symm.toRingEquiv.toRingHom.comp ae.toRingEquiv.toRingHom = RingHom.id _ :=
    RingHom.ext ae.symm_apply_apply
  have hcancel (K : Ideal (Localization.AtPrime (hU.primeIdealOf x).asIdeal)) :
      (K.map ae.toRingEquiv.toRingHom).map ae.symm.toRingEquiv.toRingHom = K := by
    rw [Ideal.map_map, hid, Ideal.map_id]
  rw [hcancel, hcancel] at hst'
  exact hp ▸ hst'

/-- Along a surjective stalk-étale-like morphism `f : Y ⟶ X`, pullback reflects and preserves
inclusion of quasi-coherent ideal sheaves: `I.comap f ≤ J.comap f ↔ I ≤ J`. -/
theorem comap_le_comap_iff_of_surjective (I J : X.IdealSheafData) (f : Y ⟶ X)
    [hf : IsStalkEtaleLike f] (hsurj : Function.Surjective f) :
    I.comap f ≤ J.comap f ↔ I ≤ J := by
  refine ⟨fun h ↦ (idealSheaf_le_iff_forall_stalkIdeal_le I J).mpr fun x ↦ ?_,
    fun h ↦ Scheme.IdealSheafData.comap_mono f h⟩
  obtain ⟨y, rfl⟩ := hsurj x
  have hy := (idealSheaf_le_iff_forall_stalkIdeal_le (I.comap f) (J.comap f)).mp h y
  rw [Scheme.IdealSheafData.stalkIdeal_comap, Scheme.IdealSheafData.stalkIdeal_comap] at hy
  let _ : Algebra (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
  have : Module.FaithfullyFlat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    hf.faithfullyFlat_stalkMap y
  exact map_le_map_iff_of_faithfullyFlat.mp hy

/-- Along a surjective stalk-étale-like morphism `f : Y ⟶ X`, algebraic permissibility of a blowup
center is preserved and reflected: `(M.comap f).IsPermissibleCenter (C.comap f) ↔
M.IsPermissibleCenter C`. -/
theorem isPermissibleCenter_comap_iff_of_surjective (M : MarkedIdeal X) (C : X.IdealSheafData)
    (f : Y ⟶ X) [IsStalkEtaleLike f] (hsurj : Function.Surjective f) :
    (M.comap f).IsPermissibleCenter (C.comap f) ↔ M.IsPermissibleCenter C := by
  rw [MarkedIdeal.isPermissibleCenter_iff, MarkedIdeal.isPermissibleCenter_iff,
    MarkedIdeal.comap_ideal, MarkedIdeal.comap_mult, ← Scheme.IdealSheafData.comap_pow,
    comap_le_comap_iff_of_surjective M.ideal (C ^ M.mult) f hsurj]

/-- **Cover descent of `MarkedIdeal.IsPermissibleCenter`**: for any jointly surjective family of
stalk-étale-like morphisms `{f i : Y i ⟶ X}`, a center `C` is algebraically permissible for `M` iff
`C.comap (f i)` is algebraically permissible for `M.comap (f i)` for every `i`. -/
theorem isPermissibleCenter_iff_forall_comap_of_iUnion_range_eq_univ {ι : Type*}
    {Y : ι → Scheme.{u}} (M : MarkedIdeal X) (C : X.IdealSheafData) (f : ∀ i, Y i ⟶ X)
    [hf : ∀ i, IsStalkEtaleLike (f i)] (hcov : (⋃ i, Set.range (f i)) = Set.univ) :
    M.IsPermissibleCenter C ↔ ∀ i, (M.comap (f i)).IsPermissibleCenter (C.comap (f i)) := by
  refine ⟨fun hC i ↦ isPermissibleCenter_comap hC (f i), fun hall ↦ ?_⟩
  rw [MarkedIdeal.isPermissibleCenter_iff, idealSheaf_le_iff_forall_stalkIdeal_le]
  intro x
  have hxmem : x ∈ ⋃ i, Set.range (f i) := hcov.symm ▸ Set.mem_univ x
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hxmem
  have hy := (idealSheaf_le_iff_forall_stalkIdeal_le _ _).mp
    (MarkedIdeal.isPermissibleCenter_iff.mp (hall i)) y
  rw [MarkedIdeal.comap_ideal, MarkedIdeal.comap_mult, ← Scheme.IdealSheafData.comap_pow,
    Scheme.IdealSheafData.stalkIdeal_comap, Scheme.IdealSheafData.stalkIdeal_comap] at hy
  let _ : Algebra (X.presheaf.stalk (f i y)) ((Y i).presheaf.stalk y) :=
    ((f i).stalkMap y).hom.toAlgebra
  have : Module.FaithfullyFlat (X.presheaf.stalk (f i y)) ((Y i).presheaf.stalk y) :=
    (hf i).faithfullyFlat_stalkMap y
  exact map_le_map_iff_of_faithfullyFlat.mp hy

end StalkEtaleLike

/-! ### 5. Derivation Exhaustion and Order Bounds on `TauCeti.SmoothPair.AlgebraicChart` -/

section AlgebraicChart

private lemma pderiv_prod_castLE_eq_zero {K : Type*} [CommRing K] {n m : ℕ} (hm : m ≤ n)
    (j : Fin n) (hj : m ≤ j.1) :
    MvPolynomial.pderiv j
      (∏ i : Fin m, MvPolynomial.X (R := K) (Fin.castLE hm i)) = 0 := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, Derivation.map_one_eq_zero]
  | succ k ih =>
    let hk : k ≤ n := Nat.le_of_succ_le hm
    have hprod : (∏ i : Fin (k + 1), MvPolynomial.X (R := K) (Fin.castLE hm i)) =
        (∏ i : Fin k, MvPolynomial.X (R := K) (Fin.castLE hk i)) *
          MvPolynomial.X (Fin.castLE hm (Fin.last k)) :=
      Fin.prod_univ_castSucc _
    have hne : Fin.castLE hm (Fin.last k) ≠ j := by
      intro heq
      have hval : k = j.1 := congrArg Fin.val heq
      omega
    rw [hprod, Derivation.leibniz, ih hk (Nat.le_of_succ_le hj),
      MvPolynomial.pderiv_X_of_ne hne, smul_zero, smul_zero, add_zero]

/-- On the polynomial model `MvPolynomial (Fin n) K`, differentiating the coordinate boundary ideal
`⟨X_0 ⋯ X_{r-1}⟩` `r` times exhausts the entire coordinate ring (`⊤`). -/
theorem iterDerivIdeal_modelChart_eq_top (K : Type*) [Field K] (n r : ℕ) (hr : r ≤ n) :
    iterDerivIdeal K r
      (Ideal.span {∏ i : Fin r, MvPolynomial.X (R := K) (Fin.castLE hr i)}) = ⊤ := by
  induction r with
  | zero =>
    rw [iterDerivIdeal_zero, Finset.univ_eq_empty, Finset.prod_empty, Ideal.span_singleton_one]
  | succ m ih =>
    let hm : m ≤ n := Nat.le_of_succ_le hr
    let j : Fin n := Fin.castLE hr (Fin.last m)
    let pm : MvPolynomial (Fin n) K := ∏ i : Fin m, MvPolynomial.X (Fin.castLE hm i)
    have hprod : (∏ i : Fin (m + 1), MvPolynomial.X (R := K) (Fin.castLE hr i)) =
        pm * MvPolynomial.X j :=
      Fin.prod_univ_castSucc _
    have hpderiv : MvPolynomial.pderiv j (pm * MvPolynomial.X j) = pm := by
      rw [Derivation.leibniz, pderiv_prod_castLE_eq_zero hm j le_rfl, MvPolynomial.pderiv_X_self,
        smul_eq_mul, mul_one, smul_zero, add_zero]
    have hmem : pm ∈ firstDerivIdeal K
        (Ideal.span {∏ i : Fin (m + 1), MvPolynomial.X (R := K) (Fin.castLE hr i)}) := by
      rw [← hpderiv]
      exact derivation_apply_mem_firstDerivIdeal (MvPolynomial.pderiv j)
        (hprod ▸ Ideal.mem_span_singleton_self _)
    have hspan : Ideal.span {pm} ≤ firstDerivIdeal K
        (Ideal.span {∏ i : Fin (m + 1), MvPolynomial.X (R := K) (Fin.castLE hr i)}) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    rw [iterDerivIdeal_succ_right]
    exact top_unique ((ih hm).symm.trans_le (iterDerivIdeal_mono hspan))

/-- For any relative normal crossings chart `c : TauCeti.SmoothPair.AlgebraicChart K σ I`,
differentiating `I` `c.r` times over `K` (via `σ.toAlgebra`) produces the unit ideal `⊤`. -/
theorem algebraicChart_iterDerivIdeal_eq_top {K R : Type*} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : TauCeti.SmoothPair.AlgebraicChart K σ I) :
    let _ : Algebra K R := σ.toAlgebra
    iterDerivIdeal K c.r I = ⊤ := by
  intro
  let _ : Algebra (MvPolynomial (Fin c.n) K) R := c.coord.toAlgebra
  have hsc : IsScalarTower K (MvPolynomial (Fin c.n) K) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (c.coord_C a).symm
  have het : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  let Jmod : Ideal (MvPolynomial (Fin c.n) K) :=
    Ideal.span {∏ i : Fin c.r, MvPolynomial.X (Fin.castLE c.le i)}
  have hmap : Jmod.map (algebraMap (MvPolynomial (Fin c.n) K) R) = I := by
    rw [c.coord.algebraMap_toAlgebra, Ideal.map_span, Set.image_singleton]
    exact c.ideal_eq.symm
  have htop : iterDerivIdeal K c.r (Jmod.map (algebraMap (MvPolynomial (Fin c.n) K) R)) = ⊤ := by
    rw [← map_iterDerivIdeal_eq_of_smooth (R := K) c.r Jmod,
      iterDerivIdeal_modelChart_eq_top K c.n c.r c.le, Ideal.map_top]
  rwa [hmap] at htop

/-- The boundary ideal `I` of any `c : TauCeti.SmoothPair.AlgebraicChart K σ I` has prime vanishing
order bounded above by `c.r` at every prime `p : PrimeSpectrum R`. -/
theorem algebraicChart_orderAt_le_r {K R : Type*} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : TauCeti.SmoothPair.AlgebraicChart K σ I) (p : PrimeSpectrum R) :
    I.orderAt p ≤ c.r := by
  let _ : Algebra K R := σ.toAlgebra
  have hdrop := orderAt_le_iterDerivIdeal_add K c.r I p
  rw [algebraicChart_iterDerivIdeal_eq_top c, Ideal.orderAt_top, zero_add] at hdrop
  exact hdrop

/-- Étale pullback `c.map f hf hJ` of an algebraic normal crossings chart preserves prime vanishing
orders at every `q : PrimeSpectrum S`. -/
theorem algebraicChart_orderAt_map {K R S : Type u} [Field K] [CommRing R] [CommRing S]
    {σ : K →+* R} {I : Ideal R} {J : Ideal S} (c : TauCeti.SmoothPair.AlgebraicChart K σ I)
    (f : R →+* S) (hf : f.Etale) (hJ : I.map f = J) (q : PrimeSpectrum S) :
    J.orderAt q = I.orderAt (PrimeSpectrum.comap f q) := by
  have := c.r
  rw [← hJ]
  exact orderAt_map_eq_of_etale f hf I q

/-- Principal-open localization `c.localize s` of an algebraic normal crossings chart preserves
prime vanishing orders. -/
theorem algebraicChart_orderAt_localize {K R : Type u} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : TauCeti.SmoothPair.AlgebraicChart K σ I) (s : R)
    (q : PrimeSpectrum (Localization.Away s)) :
    (I.map (algebraMap R (Localization.Away s))).orderAt q =
      I.orderAt (PrimeSpectrum.comap (algebraMap R (Localization.Away s)) q) := by
  have := c.r
  exact orderAt_map_localizationAway s I q

/-- At the origin prime `ker(constantCoeff)` of `MvPolynomial (Fin n) K`, the boundary ideal of
`TauCeti.SmoothPair.modelAlgebraicChart K n r hr` has *exact* vanishing order `r`. -/
theorem modelChart_orderAt_origin_eq_r (K : Type*) [Field K] (n r : ℕ) (hr : r ≤ n) :
    let p₀ : PrimeSpectrum (MvPolynomial (Fin n) K) :=
      PrimeSpectrum.comap MvPolynomial.constantCoeff (⊥ : PrimeSpectrum K)
    (Ideal.span {∏ i : Fin r, MvPolynomial.X (R := K) (Fin.castLE hr i)}).orderAt p₀ = r := by
  intro p₀
  refine le_antisymm
    (algebraicChart_orderAt_le_r (TauCeti.SmoothPair.modelAlgebraicChart K n r hr) p₀) ?_
  rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  refine Ideal.map_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  have hmem : ∀ m : ℕ, ∀ hm : m ≤ n,
      (∏ i : Fin m, MvPolynomial.X (R := K) (Fin.castLE hm i)) ∈ p₀.asIdeal ^ m := by
    intro m hm
    induction m with
    | zero =>
      rw [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      rw [Fin.prod_univ_castSucc, pow_succ]
      refine Ideal.mul_mem_mul (ih (Nat.le_of_succ_le hm)) ?_
      change MvPolynomial.constantCoeff
          (MvPolynomial.X (Fin.castLE hm (Fin.last k))) ∈ (⊥ : Ideal K)
      rw [MvPolynomial.constantCoeff_X, Ideal.mem_bot]
  exact hmem r hr

end AlgebraicChart

/-! ### 6. Concrete Non-Vacuity Witnesses and Kollár's Ramified Quadratic Counterexample -/

section WitnessesAndSharpness

/-- Over any field `K` of characteristic zero, `firstDerivIdeal K ⟨X ^ (n + 1)⟩ = ⟨X ^ n⟩` in
`K[X]`. -/
theorem firstDerivIdeal_span_X_pow_succ (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    firstDerivIdeal K (Ideal.span {(X : K[X]) ^ (n + 1)}) = Ideal.span {(X : K[X]) ^ n} := by
  refine le_antisymm ?_ ?_
  · rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact firstDerivIdeal_pow_succ_le K (Ideal.span {(X : K[X])}) n
  · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have hmem : Polynomial.derivative' ((X : K[X]) ^ (n + 1)) ∈
        firstDerivIdeal K (Ideal.span {(X : K[X]) ^ (n + 1)}) :=
      derivation_apply_mem_firstDerivIdeal Polynomial.derivative'
        (Ideal.mem_span_singleton_self _)
    have hderiv : Polynomial.derivative' ((X : K[X]) ^ (n + 1)) =
        Polynomial.C ((n + 1 : ℕ) : K) * (X : K[X]) ^ n := by
      change Polynomial.derivative ((X : K[X]) ^ (n + 1)) = _
      rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    rw [hderiv, Nat.cast_add, Nat.cast_one] at hmem
    have hne : (n + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hmul := Ideal.mul_mem_left _ (Polynomial.C ((n + 1 : K)⁻¹)) hmem
    rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hmul

/-- The origin prime ideal `⟨X⟩ ∈ PrimeSpectrum ℚ[X]`. -/
noncomputable def ratPolyOriginPrime : PrimeSpectrum ℚ[X] :=
  PrimeSpectrum.comap (Polynomial.evalRingHom 0) (⊥ : PrimeSpectrum ℚ)

private lemma ratPolyOriginPrime_asIdeal :
    ratPolyOriginPrime.asIdeal = Ideal.span {(X : ℚ[X])} := by
  ext p
  change p.eval 0 = 0 ↔ p ∈ Ideal.span {(X : ℚ[X])}
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]

private lemma orderAt_span_X_pow_ratPolyOriginPrime (m : ℕ) :
    (Ideal.span {(X : ℚ[X]) ^ m}).orderAt ratPolyOriginPrime = m := by
  have hiter : iterDerivIdeal ℚ m (Ideal.span {(X : ℚ[X]) ^ m}) = ⊤ := by
    induction m with
    | zero =>
      rw [iterDerivIdeal_zero, pow_zero, Ideal.span_singleton_one]
    | succ k ih =>
      rw [iterDerivIdeal_succ_right, firstDerivIdeal_span_X_pow_succ, ih]
  refine le_antisymm ?_ ?_
  · have hdrop := orderAt_le_iterDerivIdeal_add ℚ m (Ideal.span {(X : ℚ[X]) ^ m}) ratPolyOriginPrime
    rwa [hiter, Ideal.orderAt_top, zero_add] at hdrop
  · rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    refine Ideal.map_mono ?_
    rw [ratPolyOriginPrime_asIdeal, Ideal.span_singleton_pow]

/-- **Concrete Zariski-localization derivation and order witness**: on `ℚ[X]`, the iterated
derivation ideals of `⟨X³⟩` equal `⟨X²⟩`, `⟨X⟩`, and `⊤` for `k = 1, 2, 3`, commute with extension
to `Localization.Away (X - 1 : ℚ[X])`, and preserve exact order `3` at the prime over `⟨X⟩`. -/
theorem iterDerivIdeal_span_X_cube_rat :
    let I : Ideal ℚ[X] := Ideal.span {(X : ℚ[X]) ^ 3}
    let φ := algebraMap ℚ[X] (Localization.Away (X - 1 : ℚ[X]))
    iterDerivIdeal ℚ 1 I = Ideal.span {(X : ℚ[X]) ^ 2} ∧
      iterDerivIdeal ℚ 2 I = Ideal.span {(X : ℚ[X])} ∧
      iterDerivIdeal ℚ 3 I = ⊤ ∧
      (∀ k : ℕ, (iterDerivIdeal ℚ k I).map φ = iterDerivIdeal ℚ k (I.map φ)) ∧
      ∃ q : PrimeSpectrum (Localization.Away (X - 1 : ℚ[X])),
        PrimeSpectrum.comap φ q = ratPolyOriginPrime ∧ (I.map φ).orderAt q = 3 := by
  let I : Ideal ℚ[X] := Ideal.span {(X : ℚ[X]) ^ 3}
  let φ := algebraMap ℚ[X] (Localization.Away (X - 1 : ℚ[X]))
  have h1 : iterDerivIdeal ℚ 1 I = Ideal.span {(X : ℚ[X]) ^ 2} :=
    firstDerivIdeal_span_X_pow_succ ℚ 2
  have h2 : iterDerivIdeal ℚ 2 I = Ideal.span {(X : ℚ[X])} := by
    rw [iterDerivIdeal_succ, h1, firstDerivIdeal_span_X_pow_succ, pow_one]
  have h3 : iterDerivIdeal ℚ 3 I = ⊤ := by
    rw [iterDerivIdeal_succ, h2, ← pow_one (X : ℚ[X]), firstDerivIdeal_span_X_pow_succ, pow_zero,
      Ideal.span_singleton_one]
  have hdisj : Disjoint (Submonoid.powers (X - 1 : ℚ[X]) : Set ℚ[X])
      (ratPolyOriginPrime.asIdeal : Set ℚ[X]) := by
    refine Set.disjoint_left.mpr fun f hf hp ↦ ?_
    obtain ⟨n, rfl⟩ := hf
    have hev : ((X - 1 : ℚ[X]) ^ n).eval 0 = 0 := hp
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      zero_sub] at hev
    exact pow_ne_zero n (by norm_num : (-1 : ℚ) ≠ 0) hev
  let qIdeal : Ideal (Localization.Away (X - 1 : ℚ[X])) := ratPolyOriginPrime.asIdeal.map φ
  have hqPrime : qIdeal.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X - 1 : ℚ[X])) _
      ratPolyOriginPrime.asIdeal ratPolyOriginPrime.isPrime hdisj
  let q : PrimeSpectrum (Localization.Away (X - 1 : ℚ[X])) := ⟨qIdeal, hqPrime⟩
  have hqcomap : PrimeSpectrum.comap φ q = ratPolyOriginPrime :=
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers (X - 1 : ℚ[X])) _ ratPolyOriginPrime.isPrime hdisj)
  have hqord : (I.map φ).orderAt q = 3 := by
    rw [orderAt_map_localizationAway (X - 1 : ℚ[X]) I q, hqcomap]
    exact orderAt_span_X_pow_ratPolyOriginPrime 3
  have hfree : Module.Free ℚ[X] Ω[ℚ[X]⁄ℚ] :=
    Module.Free.of_equiv (KaehlerDifferential.polynomialEquiv ℚ).symm
  have hfin : Module.Finite ℚ[X] Ω[ℚ[X]⁄ℚ] :=
    Module.Finite.equiv (KaehlerDifferential.polynomialEquiv ℚ).symm
  have het : Algebra.FormallyEtale ℚ[X] (Localization.Away (X - 1 : ℚ[X])) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X - 1 : ℚ[X]))
  exact ⟨h1, h2, h3, fun k ↦ map_iterDerivIdeal_eq (R := ℚ) k I, ⟨q, hqcomap, hqord⟩⟩

/-- **Concrete `IsStalkEtaleLike` witness 1**: the Zariski localization scheme morphism
`Spec ℚ[X][1/(X - 1)] ⟶ Spec ℚ[X]`. -/
noncomputable def specRatPolyLocAwayMap :
    Spec (.of (Localization.Away (X - 1 : ℚ[X]))) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] (Localization.Away (X - 1 : ℚ[X]))))

/-- `specRatPolyLocAwayMap` is stalk-étale-like. -/
instance instIsStalkEtaleLikeSpecRatPolyLocAwayMap : IsStalkEtaleLike specRatPolyLocAwayMap := by
  have : Algebra.Etale ℚ[X] (Localization.Away (X - 1 : ℚ[X])) :=
    Algebra.Etale.of_isLocalizationAway (X - 1 : ℚ[X])
  have het : Etale specRatPolyLocAwayMap :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  infer_instance

/-- `specRatPolyLocAwayMap` is *not* surjective (omitting the point `⟨X - 1⟩`), witnessing a
genuine non-isomorphic stalk-étale-like morphism. -/
theorem not_surjective_specRatPolyLocAwayMap : ¬ Function.Surjective specRatPolyLocAwayMap := by
  intro hsurj
  let p1 : PrimeSpectrum ℚ[X] :=
    PrimeSpectrum.comap (Polynomial.evalRingHom 1) (⊥ : PrimeSpectrum ℚ)
  obtain ⟨q, hq⟩ := hsurj (p1 : Spec (.of ℚ[X]))
  let q' : PrimeSpectrum (Localization.Away (X - 1 : ℚ[X])) := q
  have hmem : (X - 1 : ℚ[X]) ∈ p1.asIdeal := by
    change (X - 1 : ℚ[X]).eval 1 = 0
    simp
  have hqmem : algebraMap ℚ[X] (Localization.Away (X - 1 : ℚ[X])) (X - 1) ∈ q'.asIdeal := by
    have hp1 : (PrimeSpectrum.comap (algebraMap ℚ[X] _) q').asIdeal = p1.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hq
    rwa [← Ideal.mem_comap, ← PrimeSpectrum.comap_asIdeal, hp1]
  exact q'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q'.asIdeal hqmem
    (IsLocalization.Away.algebraMap_isUnit (X - 1 : ℚ[X])))

/-- The basic open `D(X₀)` inside the rational affine plane `Spec (.of (MvPolynomial (Fin 2) ℚ))`.
-/
noncomputable def affinePlaneBasicOpenX0 :
    (Spec (.of (MvPolynomial (Fin 2) ℚ))).Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)

/-- **Concrete `IsStalkEtaleLike` witness 2**: the basic open immersion
`D(X₀) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ))` on the rational affine plane. -/
noncomputable def affinePlaneBasicOpenX0ι :
    (affinePlaneBasicOpenX0 : Scheme.{0}) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
  affinePlaneBasicOpenX0.ι

/-- `affinePlaneBasicOpenX0ι` is stalk-étale-like. -/
instance instIsStalkEtaleLikeAffinePlaneBasicOpenX0ι : IsStalkEtaleLike affinePlaneBasicOpenX0ι :=
  instIsStalkEtaleLikeOfIsOpenImmersion affinePlaneBasicOpenX0.ι

/-- `D(X₀) ⊆ 𝔸²_ℚ` is a nontrivial scheme, witnessed by the distinct rational points `(1, 0)` and
`(1, 1)`. -/
theorem nontrivial_affinePlaneBasicOpenX0 : Nontrivial (affinePlaneBasicOpenX0 : Scheme.{0}) := by
  let ev (c : ℚ) : MvPolynomial (Fin 2) ℚ →+* ℚ := MvPolynomial.eval (Fin.cons 1 (fun _ ↦ c))
  let pt (c : ℚ) : PrimeSpectrum (MvPolynomial (Fin 2) ℚ) :=
    PrimeSpectrum.comap (ev c) (⊥ : PrimeSpectrum ℚ)
  have hmem (c : ℚ) : (pt c : Spec (.of (MvPolynomial (Fin 2) ℚ))) ∈ affinePlaneBasicOpenX0 := by
    change pt c ∈ PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)
    rw [PrimeSpectrum.mem_basicOpen]
    change ev c (MvPolynomial.X 0) ≠ 0
    simp [ev]
  refine ⟨⟨⟨(pt 0 : Spec (.of (MvPolynomial (Fin 2) ℚ))), hmem 0⟩,
    ⟨(pt 1 : Spec (.of (MvPolynomial (Fin 2) ℚ))), hmem 1⟩, fun h ↦ ?_⟩⟩
  have hval : (pt 0 : Spec (.of (MvPolynomial (Fin 2) ℚ))) =
      (pt 1 : Spec (.of (MvPolynomial (Fin 2) ℚ))) := congrArg Subtype.val h
  have hpt : (pt 0).asIdeal = (pt 1).asIdeal := congrArg PrimeSpectrum.asIdeal hval
  have hx1 : MvPolynomial.X (1 : Fin 2) ∈ (pt 0).asIdeal := by
    change ev 0 (MvPolynomial.X 1) = 0
    simp [ev]
  rw [hpt] at hx1
  have hx1' : ev 1 (MvPolynomial.X 1) = 0 := hx1
  simp [ev] at hx1'

/-- Along `affinePlaneBasicOpenX0ι`, the singular locus of any marked ideal on `𝔸²_ℚ` pulls back to
its exact preimage. -/
theorem singularLocus_comap_affinePlaneBasicOpenX0ι
    (M : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ)))) :
    (M.comap affinePlaneBasicOpenX0ι).singularLocus =
      affinePlaneBasicOpenX0ι ⁻¹' M.singularLocus :=
  singularLocus_comap_eq_of_isStalkEtaleLike M affinePlaneBasicOpenX0ι

/-- **Ramified quadratic ring endomorphism** `φ : ℚ[X] →+* ℚ[X]` sending `X ↦ X²` (Kollár 2007,
Remark 3.51.1). -/
noncomputable def quadRamifiedHom : ℚ[X] →+* ℚ[X] :=
  (Polynomial.aeval ((X : ℚ[X]) ^ 2)).toRingHom

/-- Scheme morphism `Spec ℚ[X] ⟶ Spec ℚ[X]` induced by `quadRamifiedHom` (`t ↦ u²`). -/
noncomputable def quadRamifiedSpecMap : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom quadRamifiedHom)

private lemma map_span_X_quadRamifiedHom :
    (Ideal.span {(X : ℚ[X])}).map quadRamifiedHom = Ideal.span {(X : ℚ[X]) ^ 2} := by
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {Polynomial.aeval ((X : ℚ[X]) ^ 2) X} = _
  rw [Polynomial.aeval_X]

private lemma comap_quadRamifiedHom_origin :
    PrimeSpectrum.comap quadRamifiedHom ratPolyOriginPrime = ratPolyOriginPrime := by
  ext p
  change (Polynomial.aeval ((X : ℚ[X]) ^ 2) p).eval 0 = 0 ↔ p.eval 0 = 0
  have hev : (Polynomial.aeval ((X : ℚ[X]) ^ 2) p).eval 0 = p.eval 0 := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_monomial]
      rcases k with _ | k
      · simp
      · simp
  rw [hev]

/-- **Ramified order jump**: along `quadRamifiedHom` (`X ↦ X²`), `I = ⟨X⟩` has vanishing order `1`
at `ratPolyOriginPrime`, whereas `I.map quadRamifiedHom = ⟨X²⟩` has vanishing order `2 > 1`. -/
theorem orderAt_span_X_lt_map_quadRamifiedHom :
    (Ideal.span {(X : ℚ[X])}).orderAt (PrimeSpectrum.comap quadRamifiedHom ratPolyOriginPrime) = 1 ∧
      ((Ideal.span {(X : ℚ[X])}).map quadRamifiedHom).orderAt ratPolyOriginPrime = 2 ∧
      (Ideal.span {(X : ℚ[X])}).orderAt (PrimeSpectrum.comap quadRamifiedHom ratPolyOriginPrime) <
        ((Ideal.span {(X : ℚ[X])}).map quadRamifiedHom).orderAt ratPolyOriginPrime := by
  have h1 : (Ideal.span {(X : ℚ[X])}).orderAt
      (PrimeSpectrum.comap quadRamifiedHom ratPolyOriginPrime) = 1 := by
    rw [comap_quadRamifiedHom_origin, ← pow_one (X : ℚ[X])]
    exact orderAt_span_X_pow_ratPolyOriginPrime 1
  have h2 : ((Ideal.span {(X : ℚ[X])}).map quadRamifiedHom).orderAt ratPolyOriginPrime = 2 := by
    rw [map_span_X_quadRamifiedHom]
    exact orderAt_span_X_pow_ratPolyOriginPrime 2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  decide

private lemma firstDerivIdeal_span_X_rat :
    firstDerivIdeal ℚ (Ideal.span {(X : ℚ[X])}) = ⊤ := by
  simpa only [zero_add, pow_one, pow_zero, Ideal.span_singleton_one] using
    firstDerivIdeal_span_X_pow_succ ℚ 0

/-- **Marked-ideal sharpness on the ramified quadratic cover**: the marked ideal `M = (⟨X⟩, 2)` on
`Spec ℚ[X]` is resolved (`M.singularLocus = ∅`), whereas `M.comap quadRamifiedSpecMap` is *not*
resolved and satisfies the strict singular-locus enlargement
`quadRamifiedSpecMap ⁻¹' M.singularLocus ⊂ (M.comap quadRamifiedSpecMap).singularLocus`. -/
theorem quadRamifiedMarkedIdeal_sharpness :
    let I₀ := Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span {(X : ℚ[X])}).map (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom)
    let M : MarkedIdeal (Spec (.of ℚ[X])) := ⟨I₀, 2⟩
    M.IsResolved ∧ ¬ (M.comap quadRamifiedSpecMap).IsResolved ∧
      quadRamifiedSpecMap ⁻¹' M.singularLocus ⊂
        (M.comap quadRamifiedSpecMap).singularLocus := by
  let I₀ := Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span {(X : ℚ[X])}).map (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom)
  let M : MarkedIdeal (Spec (.of ℚ[X])) := ⟨I₀, 2⟩
  have hres : M.IsResolved := by
    rw [MarkedIdeal.isResolved_iff_forall_lt]
    intro p
    let p' : PrimeSpectrum ℚ[X] := p
    change (Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span {(X : ℚ[X])}).map (Scheme.ΓSpecIso (.of ℚ[X])).inv.hom)).orderAt
        (p' : Spec (.of ℚ[X])) < (2 : ℕ∞)
    rw [Scheme.IdealSheafData.orderAt_ofIdealTop_map_ΓSpecIso_inv (R := .of ℚ[X])
      (Ideal.span {(X : ℚ[X])}) p']
    have hle := orderAt_le_firstDerivIdeal_add_one ℚ (Ideal.span {(X : ℚ[X])}) p'
    rw [firstDerivIdeal_span_X_rat, Ideal.orderAt_top, zero_add] at hle
    exact lt_of_le_of_lt hle (by decide : (1 : ℕ∞) < 2)
  let x₀ : Spec (.of ℚ[X]) := (ratPolyOriginPrime : PrimeSpectrum ℚ[X])
  have hmem : x₀ ∈ (M.comap quadRamifiedSpecMap).singularLocus := by
    rw [MarkedIdeal.mem_singularLocus_iff, MarkedIdeal.comap_mult, MarkedIdeal.comap_ideal]
    have hcomap := Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv
      (CommRingCat.ofHom quadRamifiedHom) (Ideal.span {(X : ℚ[X])})
    have hord := Scheme.IdealSheafData.orderAt_ofIdealTop_map_ΓSpecIso_inv (R := .of ℚ[X])
      ((Ideal.span {(X : ℚ[X])}).map quadRamifiedHom) ratPolyOriginPrime
    have heq : (I₀.comap quadRamifiedSpecMap).orderAt x₀ =
        ((Ideal.span {(X : ℚ[X])}).map quadRamifiedHom).orderAt ratPolyOriginPrime :=
      hcomap.symm ▸ hord
    rw [heq, orderAt_span_X_lt_map_quadRamifiedHom.2.1]
    exact le_rfl
  have hnotres : ¬ (M.comap quadRamifiedSpecMap).IsResolved := fun hc ↦
    Set.eq_empty_iff_forall_notMem.mp (MarkedIdeal.isResolved_iff.mp hc) x₀ hmem
  have hssub : quadRamifiedSpecMap ⁻¹' M.singularLocus ⊂
      (M.comap quadRamifiedSpecMap).singularLocus := by
    refine Set.ssubset_iff_subset_ne.mpr
      ⟨preimage_singularLocus_subset_comap M quadRamifiedSpecMap, fun heq ↦ ?_⟩
    rw [MarkedIdeal.isResolved_iff.mp hres, Set.preimage_empty] at heq
    exact Set.notMem_empty x₀ (heq ▸ hmem)
  exact ⟨hres, hnotres, hssub⟩

/-- Negative witness: `quadRamifiedSpecMap` is *not* stalk-étale-like. -/
theorem not_isStalkEtaleLike_quadRamifiedSpecMap : ¬ IsStalkEtaleLike quadRamifiedSpecMap :=
  fun h ↦
    have : IsStalkEtaleLike quadRamifiedSpecMap := h
    quadRamifiedMarkedIdeal_sharpness.2.1
      (isResolved_comap_of_isStalkEtaleLike quadRamifiedMarkedIdeal_sharpness.1 quadRamifiedSpecMap)

/-- **Failure of derivation-ideal commutation along the ramified quadratic map** (Kollár 2007,
Remark 3.51.1): `(firstDerivIdeal ℚ ⟨X⟩).map quadRamifiedHom = ⊤`, whereas
`firstDerivIdeal ℚ (⟨X⟩.map quadRamifiedHom) = ⟨X⟩ ≠ ⊤`. -/
theorem map_firstDerivIdeal_ne_quadRamifiedHom :
    (firstDerivIdeal ℚ (Ideal.span {(X : ℚ[X])})).map quadRamifiedHom = ⊤ ∧
      firstDerivIdeal ℚ ((Ideal.span {(X : ℚ[X])}).map quadRamifiedHom) =
        Ideal.span {(X : ℚ[X])} ∧
      (firstDerivIdeal ℚ (Ideal.span {(X : ℚ[X])})).map quadRamifiedHom ≠
        firstDerivIdeal ℚ ((Ideal.span {(X : ℚ[X])}).map quadRamifiedHom) := by
  have hlhs : (firstDerivIdeal ℚ (Ideal.span {(X : ℚ[X])})).map quadRamifiedHom = ⊤ := by
    rw [firstDerivIdeal_span_X_rat, Ideal.map_top]
  have hrhs : firstDerivIdeal ℚ ((Ideal.span {(X : ℚ[X])}).map quadRamifiedHom) =
      Ideal.span {(X : ℚ[X])} := by
    rw [map_span_X_quadRamifiedHom, firstDerivIdeal_span_X_pow_succ, pow_one]
  have hne_top : Ideal.span {(X : ℚ[X])} ≠ ⊤ := by
    rw [← ratPolyOriginPrime_asIdeal]
    exact ratPolyOriginPrime.isPrime.ne_top
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact hne_top.symm

end WitnessesAndSharpness

end AlgebraicGeometry.MaximalContactBlowup.EtaleBaseChange
