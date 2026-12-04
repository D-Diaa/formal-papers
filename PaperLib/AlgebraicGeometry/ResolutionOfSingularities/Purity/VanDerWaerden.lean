module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Boundary

import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.RingTheory.KrullDimension.Polynomial

/-!
# Locally Factorial Schemes and Van der Waerden Purity

This module establishes two unconditional (under standard Lean axioms) foundations for resolution
of singularities:

1. **Locally factorial schemes** (`AlgebraicGeometry.IsLocallyFactorial`): schemes whose stalks
   $\mathcal{O}_{X, x}$ are UFDs, including `IsLocallyFactorial.of_isRegular` (via the general
   Auslander–Buchsbaum theorem), open-immersion stability, and positive/negative witnesses.
2. **Pure codimension-one subsets and Van der Waerden purity**
   (`AlgebraicGeometry.HasPureCodimensionOne`,
   `AlgebraicGeometry.hasPureCodimensionOne_exceptionalLocus`):
   the exceptional locus of a separated birational morphism locally of finite type from an integral
   locally Noetherian scheme to an integral locally factorial (in particular, regular) scheme has
   pure codimension one.

## Main declarations

* `AlgebraicGeometry.IsLocallyFactorial`, `AlgebraicGeometry.isLocallyFactorial_iff`,
  `AlgebraicGeometry.IsLocallyFactorial.isDomain_stalk`,
  `AlgebraicGeometry.IsLocallyFactorial.of_isRegular`,
  `AlgebraicGeometry.IsLocallyFactorial.of_isOpenImmersion`.
* `AlgebraicGeometry.HasPureCodimensionOne`, `AlgebraicGeometry.hasPureCodimensionOne_def`,
  `AlgebraicGeometry.hasPureCodimensionOne_iff`,
  `AlgebraicGeometry.hasPureCodimensionOne_empty`,
  `AlgebraicGeometry.HasPureCodimensionOne.union`,
  `AlgebraicGeometry.hasPureCodimensionOne_iff_irreducibleComponents`.
* `AlgebraicGeometry.Scheme.Hom.mem_exceptionalLocus_iff_not_isIso_stalkMap`,
  `AlgebraicGeometry.hasPureCodimensionOne_exceptionalLocus`,
  `AlgebraicGeometry.hasPureCodimensionOne_exceptionalLocus_of_isRegular`.
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace IsLocalRing
open scoped Polynomial

namespace AlgebraicGeometry

/-! ### 1. Locally Factorial Schemes -/

section LocallyFactorial

/-- A scheme `X` is **locally factorial** if every local ring $\mathcal{O}_{X, x}$ is a unique
factorization domain. -/
class IsLocallyFactorial (X : Scheme.{u}) : Prop where
  /-- Every stalk $\mathcal{O}_{X, x}$ is a unique factorization monoid. -/
  uniqueFactorizationMonoid_stalk : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)

attribute [instance] IsLocallyFactorial.uniqueFactorizationMonoid_stalk

/-- Unfolding equivalence for `AlgebraicGeometry.IsLocallyFactorial`. -/
@[grind =]
theorem isLocallyFactorial_iff (X : Scheme.{u}) :
    IsLocallyFactorial X ↔ ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
  ⟨fun h ↦ h.uniqueFactorizationMonoid_stalk, fun h ↦ ⟨h⟩⟩

/-- Every stalk of a locally factorial scheme is an integral domain. -/
theorem IsLocallyFactorial.isDomain_stalk {X : Scheme.{u}} [IsLocallyFactorial X] (x : X) :
    IsDomain (X.presheaf.stalk x) :=
  { toIsCancelMulZero :=
      (IsLocallyFactorial.uniqueFactorizationMonoid_stalk x).toIsCancelMulZero
    toNontrivial := inferInstance }

namespace IsLocallyFactorial

/-- Every regular scheme is locally factorial (by the Auslander–Buchsbaum theorem). -/
instance of_isRegular (X : Scheme.{u}) [TauCeti.AlgebraicGeometry.IsRegular X] :
    IsLocallyFactorial X :=
  ⟨fun x ↦ IsRegularLocalRing.uniqueFactorizationMonoid (X.presheaf.stalk x)⟩

end IsLocallyFactorial

/-- Open subschemes of locally factorial schemes are locally factorial. -/
theorem IsLocallyFactorial.of_isOpenImmersion {U X : Scheme.{u}} (f : U ⟶ X)
    [IsOpenImmersion f] [IsLocallyFactorial X] : IsLocallyFactorial U :=
  ⟨fun x ↦ (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
    (IsLocallyFactorial.uniqueFactorizationMonoid_stalk (f x))⟩

/-- Positive witness: `Spec ℚ` is locally factorial. -/
theorem isLocallyFactorial_spec_rat : IsLocallyFactorial (Spec (.of ℚ)) :=
  IsLocallyFactorial.of_isRegular (Spec (.of ℚ))

/-- Positive witness: the affine line `𝔸¹_ℚ = Spec ℚ[X]` is locally factorial. -/
theorem isLocallyFactorial_spec_polynomial_rat : IsLocallyFactorial (Spec (.of ℚ[X])) :=
  IsLocallyFactorial.of_isRegular (Spec (.of ℚ[X]))

private lemma not_isLocallyFactorial_spec_of_sq_zero {R : Type u} [CommRing R] [Nontrivial R]
    (a : R) (ha : a ^ 2 = 0)
    (hkill : ∀ c : R, c * a = 0 → c ^ 2 = 0) :
    ¬ IsLocallyFactorial (Spec (.of R)) := by
  intro hfac
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  let x : Spec (.of R) := ⟨M, hM.isPrime⟩
  have hufd : UniqueFactorizationMonoid (Localization.AtPrime M) :=
    (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
      (hfac.uniqueFactorizationMonoid_stalk x)
  have : IsDomain (Localization.AtPrime M) :=
    { toIsCancelMulZero := hufd.toIsCancelMulZero, toNontrivial := inferInstance }
  have h0 : algebraMap R (Localization.AtPrime M) a = 0 :=
    sq_eq_zero_iff.mp (by rw [← map_pow, ha, map_zero])
  obtain ⟨⟨c, hcM⟩, hc0⟩ :=
    (IsLocalization.map_eq_zero_iff M.primeCompl (Localization.AtPrime M) a).mp h0
  exact hcM (hM.isPrime.mem_of_pow_mem 2 (hkill c hc0 ▸ M.zero_mem))

/-- Negative witness: `Spec (TrivSqZeroExt ℚ ℚ)` is not locally factorial. -/
theorem not_isLocallyFactorial_spec_trivSqZeroExt :
    ¬ IsLocallyFactorial (Spec (.of (TrivSqZeroExt ℚ ℚ))) :=
  not_isLocallyFactorial_spec_of_sq_zero (TrivSqZeroExt.inr 1)
    (by rw [sq]; exact TrivSqZeroExt.inr_mul_inr _ 1 1) fun c hc0 ↦ by
      have hcf : c.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd hc0
      ext <;> simp [sq, hcf]

/-- Negative `[Nontrivial]` witness: `Spec ((ℤ/4ℤ)[X])` is not locally factorial. -/
theorem not_isLocallyFactorial_spec_polynomial_zmod_four :
    ¬ IsLocallyFactorial (Spec (.of (Polynomial (ZMod 4)))) := by
  have : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  refine not_isLocallyFactorial_spec_of_sq_zero (Polynomial.C (2 : ZMod 4))
    (by rw [sq, ← Polynomial.C_mul, (by decide : (2 : ZMod 4) * 2 = 0), Polynomial.C_0])
    fun c hc0 ↦ ?_
  have h4 : ∀ a b : ZMod 4, a * 2 = 0 → b * 2 = 0 → a * b = 0 := by decide
  have hc2 (k : ℕ) : c.coeff k * 2 = 0 := by
    simpa [Polynomial.coeff_mul_C] using congrArg (fun p : Polynomial (ZMod 4) ↦ p.coeff k) hc0
  ext k
  rw [sq, Polynomial.coeff_mul, Polynomial.coeff_zero]
  exact Finset.sum_eq_zero fun p _ ↦ h4 _ _ (hc2 p.1) (hc2 p.2)

end LocallyFactorial

/-! ### 2. Pure Codimension One Subsets and Van der Waerden Purity -/

section PureCodimensionOne

/-- A subset `Z ⊆ X` has **pure codimension one** if every point `x ∈ Z` is a specialization of a
point `z ∈ Z` whose local ring has Krull dimension `1`. -/
def HasPureCodimensionOne {X : Scheme.{u}} (Z : Set X) : Prop :=
  ∀ x ∈ Z, ∃ z ∈ Z, z ⤳ x ∧ ringKrullDim (X.presheaf.stalk z) = 1

/-- Definitional unfolding of `AlgebraicGeometry.HasPureCodimensionOne`. -/
theorem hasPureCodimensionOne_def {X : Scheme.{u}} (Z : Set X) :
    HasPureCodimensionOne Z =
      ∀ x ∈ Z, ∃ z ∈ Z, z ⤳ x ∧ ringKrullDim (X.presheaf.stalk z) = 1 :=
  rfl

/-- Characterization of `AlgebraicGeometry.HasPureCodimensionOne`. -/
@[grind =]
theorem hasPureCodimensionOne_iff {X : Scheme.{u}} (Z : Set X) :
    HasPureCodimensionOne Z ↔
      ∀ x ∈ Z, ∃ z ∈ Z, z ⤳ x ∧ ringKrullDim (X.presheaf.stalk z) = 1 :=
  Iff.rfl

/-- The empty subset vacuously has pure codimension one. -/
@[simp, grind .]
theorem hasPureCodimensionOne_empty (X : Scheme.{u}) :
    HasPureCodimensionOne (∅ : Set X) :=
  fun _ hx ↦ hx.elim

/-- Pure codimension one is preserved under binary unions. -/
theorem HasPureCodimensionOne.union {X : Scheme.{u}} {Z₁ Z₂ : Set X}
    (h₁ : HasPureCodimensionOne Z₁) (h₂ : HasPureCodimensionOne Z₂) :
    HasPureCodimensionOne (Z₁ ∪ Z₂) := fun x hx ↦ by
  rcases hx with hx₁ | hx₂
  · obtain ⟨z, hz, hzx, hdim⟩ := h₁ x hx₁; exact ⟨z, Or.inl hz, hzx, hdim⟩
  · obtain ⟨z, hz, hzx, hdim⟩ := h₂ x hx₂; exact ⟨z, Or.inr hz, hzx, hdim⟩

/-- For a closed subset `Z` of a scheme `X`, `HasPureCodimensionOne Z` holds if and only if every
irreducible component of `Z` has a generic point `η ∈ Z` with `ringKrullDim (𝒪_{X, η}) = 1`. -/
theorem hasPureCodimensionOne_iff_irreducibleComponents {X : Scheme.{u}} {Z : Set X}
    (hZ : IsClosed Z) :
    HasPureCodimensionOne Z ↔
      ∀ C ∈ irreducibleComponents Z,
        ∃ η ∈ Z, closure {η} = Subtype.val '' C ∧ ringKrullDim (X.presheaf.stalk η) = 1 := by
  constructor
  · intro hpure C hC
    have hC_irred : IsIrreducible (Subtype.val '' C) :=
      hC.1.image Subtype.val continuous_subtype_val.continuousOn
    have hC_cl : IsClosed (Subtype.val '' C) :=
      hZ.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
        (isClosed_of_mem_irreducibleComponents C hC)
    let η : X := hC_irred.genericPoint
    have hη : IsGenericPoint η (Subtype.val '' C) := hC_irred.isGenericPoint_genericPoint hC_cl
    have hηC : η ∈ Subtype.val '' C := hη.mem
    obtain ⟨⟨_, hηZ⟩, hηC', rfl⟩ := hηC
    obtain ⟨z, hzZ, hzη, hdim⟩ := hpure η hηZ
    let C' : Set Z := Subtype.val ⁻¹' closure {z}
    have hcl_sub : closure {z} ⊆ Z := hZ.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hzZ)
    have hC'_irred : IsIrreducible C' := by
      refine ⟨⟨⟨z, hzZ⟩, subset_closure rfl⟩, ?_⟩
      intro U V hU hV hCU hCV
      obtain ⟨U', hU'o, rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.mp hV
      obtain ⟨u, huC', huU'⟩ := hCU; obtain ⟨v, hvC', hvV'⟩ := hCV
      obtain ⟨w, hwcl, hwU', hwV'⟩ := isIrreducible_singleton.closure.isPreirreducible U' V'
        hU'o hV'o ⟨u.1, huC', huU'⟩ ⟨v.1, hvC', hvV'⟩
      exact ⟨⟨w, hcl_sub hwcl⟩, hwcl, hwU', hwV'⟩
    have hCC' : C ⊆ C' := fun y hy ↦ by
      have hy_cl : y.1 ∈ closure {η} := by rw [hη]; exact ⟨y, hy, rfl⟩
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hzη))
        isClosed_closure hy_cl
    have hC'C : C' = C := le_antisymm (hC.eq_of_le hC'_irred hCC' ▸ le_rfl) hCC'
    refine ⟨z, hzZ, ?_, hdim⟩
    calc closure {z} = Subtype.val '' C' := by
          ext y; simp only [C', Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
            exists_eq_right]; exact ⟨fun hy ↦ ⟨hcl_sub hy, hy⟩, fun ⟨_, hy⟩ ↦ hy⟩
      _ = Subtype.val '' C := by rw [hC'C]
  · intro hcomp x hx
    obtain ⟨C, hC_mem, hC_sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (isIrreducible_singleton (x := (⟨x, hx⟩ : Z)))
    obtain ⟨η, hηZ, hcl, hdim⟩ := hcomp C hC_mem
    exact ⟨η, hηZ, specializes_iff_mem_closure.mpr (hcl.symm ▸ ⟨⟨x, hx⟩, hC_sub rfl, rfl⟩), hdim⟩

/-! #### Local UFD Ring-Theoretic Van der Waerden Purity -/

private lemma exists_irreducible_dvd_mem_of_isPrime {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {q : Ideal R} (hq : q.IsPrime) {b : R} (hb0 : b ≠ 0)
    (hbq : b ∈ q) : ∃ r : R, Irreducible r ∧ r ∣ b ∧ r ∈ q := by
  have hprod : (UniqueFactorizationMonoid.factors b).prod ∈ q :=
    q.mem_of_dvd (UniqueFactorizationMonoid.factors_prod hb0).symm.dvd hbq
  obtain ⟨r, hr_fac, hr_mem⟩ := (hq.multiset_prod_mem_iff_exists_mem _).mp hprod
  exact ⟨r, UniqueFactorizationMonoid.irreducible_of_factor r hr_fac,
    UniqueFactorizationMonoid.dvd_of_mem_factors hr_fac, hr_mem⟩

private lemma one_le_height_of_ne_bot {R : Type*} [CommRing R] [IsDomain R] {P : Ideal R}
    [P.IsPrime] (hP : P ≠ ⊥) : 1 ≤ P.height := by
  rw [Order.one_le_iff_ne_zero]
  exact fun h0 ↦ hP (le_bot_iff.mp
    ((Ideal.height_eq_zero_iff.mp h0).2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le))

private lemma exists_height_one_prime_of_ufd_not_surjective
    {R S : Type*} [CommRing R] [IsLocalRing R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] [IsLocalRing S] [IsNoetherianRing S]
    (φ : R →+* S) [IsLocalHom φ] (hφ_inj : Function.Injective φ)
    (hfrac : ∀ s : S, ∃ a b : R, b ≠ 0 ∧ φ b * s = φ a)
    (hnot_surj : ¬ Function.Surjective φ) :
    ∃ (P : Ideal S) (_ : P.IsPrime), P.height = 1 ∧
      ¬ Function.Surjective (Localization.localRingHom (Ideal.comap φ P) P φ rfl) := by
  have : IsDomain R :=
    { toIsCancelMulZero := UniqueFactorizationMonoid.toIsCancelMulZero
      toNontrivial := inferInstance }
  obtain ⟨x, hx⟩ : ∃ x : S, x ∉ Set.range φ := by by_contra! h; exact hnot_surj h
  obtain ⟨a₀, b₀, hb₀, hbx₀⟩ := hfrac x
  obtain ⟨b, ⟨hb0, a, hbx⟩, hb_min⟩ := UniqueFactorizationMonoid.toWellFounded.has_min
    {b : R | b ≠ 0 ∧ ∃ a : R, φ b * x = φ a} ⟨b₀, hb₀, a₀, hbx₀⟩
  have hcop : ∀ p : R, Irreducible p → p ∣ b → ¬ (p ∣ a) := by
    rintro p hp ⟨b', rfl⟩ ⟨a', rfl⟩
    have hb'0 : b' ≠ 0 := right_ne_zero_of_mul hb0
    have hp0 : φ p ≠ 0 := fun h0 ↦ hp.ne_zero (hφ_inj (h0.trans (map_zero φ).symm))
    have hb'x : φ b' * x = φ a' := mul_left_cancel₀ hp0 <| by
      rw [← mul_assoc, ← map_mul, hbx, map_mul]
    exact hb_min b' ⟨hb'0, a', hb'x⟩ ⟨hb'0, p, hp.not_isUnit, mul_comm p b'⟩
  have hb_nonunit : ¬ IsUnit b := by
    rintro ⟨u, rfl⟩
    refine hx ⟨↑u⁻¹ * a, mul_left_cancel₀
      (fun h0 ↦ u.ne_zero (hφ_inj (h0.trans (map_zero φ).symm))) ?_⟩
    rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul, hbx]
  have hφb_mem : φ b ∈ maximalIdeal S :=
    (mem_maximalIdeal (φ b)).mpr fun hu ↦ hb_nonunit (isUnit_of_map_unit φ b hu)
  obtain ⟨P, hP_min, -⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {φ b})
    (J := maximalIdeal S) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hφb_mem))
  have hP_prime : P.IsPrime := hP_min.1.1
  have hφb0 : φ b ≠ 0 := fun h0 ↦ hb0 (hφ_inj (h0.trans (map_zero φ).symm))
  have hφbP : φ b ∈ P := hP_min.1.2 (Ideal.mem_span_singleton_self (φ b))
  have hPh : P.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {φ b}) P hP_min)
    (one_le_height_of_ne_bot fun hbot ↦ hφb0 (Ideal.mem_bot.mp (hbot ▸ hφbP)))
  let q : Ideal R := Ideal.comap φ P
  obtain ⟨p, hp_irr, hp_dvd, hp_q⟩ :=
    exists_irreducible_dvd_mem_of_isPrime (Ideal.comap_isPrime φ P) hb0 hφbP
  refine ⟨P, hP_prime, hPh, fun hsurj ↦ ?_⟩
  obtain ⟨z, hz⟩ := hsurj (algebraMap S (Localization.AtPrime P) x)
  obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
  have htx : φ t.1 * x = φ c := by
    apply IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
    rw [map_mul, ← hz, Localization.localRingHom_mk']
    exact IsLocalization.mk'_spec' (Localization.AtPrime P) (φ c) ⟨φ t.1, t.2⟩
  have hta_bc : t.1 * a = b * c := hφ_inj <| by
    rw [map_mul, ← hbx, mul_left_comm, htx, map_mul]
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr).dvd_or_dvd
      (hta_bc ▸ dvd_mul_of_dvd_left hp_dvd c) with hpt | hpa
  · exact t.2 (q.mem_of_dvd hpt hp_q)
  · exact hcop p hp_irr hp_dvd hpa

/-! #### Stalk Characterization of the Exceptional Locus -/

private lemma stalkSpecializes_comp_functionFieldMap {W Y : Scheme.{u}} [IrreducibleSpace W]
    [IrreducibleSpace Y] (g : W ⟶ Y) [IsDominant g] (w : W) :
    Y.presheaf.stalkSpecializes (genericPoint_specializes (g w)) ≫ g.functionFieldMap =
      g.stalkMap w ≫ W.presheaf.stalkSpecializes (genericPoint_specializes w) := by
  apply Y.presheaf.stalk_hom_ext
  intro V hyV
  have : Nonempty V := ⟨⟨g w, hyV⟩⟩
  have : Nonempty (g ⁻¹ᵁ V : W.Opens) := ⟨⟨w, hyV⟩⟩
  have hY : Y.presheaf.germ V (g w) hyV ≫
      Y.presheaf.stalkSpecializes (genericPoint_specializes (g w)) = Y.germToFunctionField V :=
    TopCat.Presheaf.germ_stalkSpecializes _ _ _
  have hW : W.presheaf.germ (g ⁻¹ᵁ V) w hyV ≫
      W.presheaf.stalkSpecializes (genericPoint_specializes w) = W.germToFunctionField (g ⁻¹ᵁ V) :=
    TopCat.Presheaf.germ_stalkSpecializes _ _ _
  rw [← Category.assoc, hY, g.germToFunctionField_functionFieldMap V,
    ← Category.assoc, g.germ_stalkMap V w hyV, Category.assoc, hW]

private lemma injective_stalkMap_of_isBirational {W Y : Scheme.{u}} [IsIntegral W]
    [IsIntegral Y] (g : W ⟶ Y) [IsBirational g] (w : W) :
    Function.Injective (g.stalkMap w).hom := fun a b hab ↦ by
  apply IsFractionRing.injective (Y.presheaf.stalk (g w)) Y.functionField
  apply (ConcreteCategory.bijective_of_isIso g.functionFieldMap).1
  have ha := ConcreteCategory.congr_hom (stalkSpecializes_comp_functionFieldMap g w) a
  have hb := ConcreteCategory.congr_hom (stalkSpecializes_comp_functionFieldMap g w) b
  exact ha.trans ((congrArg _ hab).trans hb.symm)

private lemma exists_stalkMap_mul_eq_of_isBirational {W Y : Scheme.{u}} [IsIntegral W]
    [IsIntegral Y] (g : W ⟶ Y) [IsBirational g] (w : W) (s : W.presheaf.stalk w) :
    ∃ a b : Y.presheaf.stalk (g w),
      b ≠ 0 ∧ (g.stalkMap w).hom b * s = (g.stalkMap w).hom a := by
  let z : Y.functionField :=
    (inv g.functionFieldMap).hom (algebraMap (W.presheaf.stalk w) W.functionField s)
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hbz⟩ :=
    IsLocalization.surj (nonZeroDivisors (Y.presheaf.stalk (g w))) z
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  apply IsFractionRing.injective (W.presheaf.stalk w) W.functionField
  have hmap (r : Y.presheaf.stalk (g w)) :
      algebraMap (W.presheaf.stalk w) W.functionField ((g.stalkMap w).hom r) =
        g.functionFieldMap.hom (algebraMap (Y.presheaf.stalk (g w)) Y.functionField r) :=
    (ConcreteCategory.congr_hom (stalkSpecializes_comp_functionFieldMap g w) r).symm
  have hgz : g.functionFieldMap.hom z = algebraMap (W.presheaf.stalk w) W.functionField s := by
    change (inv g.functionFieldMap ≫ g.functionFieldMap) _ = _; simp
  rw [map_mul, hmap b, hmap a, ← hgz, ← map_mul, mul_comm, hbz]

private lemma stalkMap_germ_apply {W Y : Scheme.{u}} (g : W ⟶ Y) {V : Y.Opens} {U : W.Opens}
    (hUV : U ≤ g ⁻¹ᵁ V) (x : W) (hxU : x ∈ U) (hyV : g x ∈ V) (s : Γ(Y, V)) :
    (g.stalkMap x).hom ((Y.presheaf.germ V (g x) hyV).hom s) =
      (W.presheaf.germ U x hxU).hom ((g.appLE V U hUV).hom s) := by
  have h : Y.presheaf.germ V (g x) hyV ≫ g.stalkMap x =
      g.appLE V U hUV ≫ W.presheaf.germ U x hxU := by
    dsimp only [Scheme.Hom.appLE]
    rw [Category.assoc, TopCat.Presheaf.germ_res, g.germ_stalkMap V x hyV]
  exact ConcreteCategory.congr_hom h s

private lemma isIso_appLE_basicOpen_of_dvd_mul_eq {W Y : Scheme.{u}} [IsIntegral W]
    [IsIntegral Y] (g : W ⟶ Y) [IsBirational g] {V₀ : Y.Opens} (hV₀ : IsAffineOpen V₀)
    {U₀ : W.Opens} (hU₀ : IsAffineOpen U₀) (hU₀V₀ : U₀ ≤ g ⁻¹ᵁ V₀) (S : Finset Γ(W, U₀))
    (hS : @Algebra.adjoin Γ(Y, V₀) Γ(W, U₀) _ _ (g.appLE V₀ U₀ hU₀V₀).hom.toAlgebra
      (S : Set Γ(W, U₀)) = ⊤)
    (s : Γ(Y, V₀)) (hUsVs : W.basicOpen ((g.appLE V₀ U₀ hU₀V₀).hom s) ≤ g ⁻¹ᵁ Y.basicOpen s)
    {w : W} (hwUs : w ∈ W.basicOpen ((g.appLE V₀ U₀ hU₀V₀).hom s))
    (hmul : ∀ b : S, ∃ a t : Γ(Y, V₀), t ∣ s ∧
      (g.appLE V₀ U₀ hU₀V₀).hom t * b.1 = (g.appLE V₀ U₀ hU₀V₀).hom a) :
    IsIso (g.appLE (Y.basicOpen s) (W.basicOpen ((g.appLE V₀ U₀ hU₀V₀).hom s)) hUsVs) := by
  let φ := (g.appLE V₀ U₀ hU₀V₀).hom; let _ : Algebra Γ(Y, V₀) Γ(W, U₀) := φ.toAlgebra
  let Vs := Y.basicOpen s; let Us := W.basicOpen (φ s)
  have : Nonempty Us := ⟨⟨w, hwUs⟩⟩; have : Nonempty Vs := ⟨⟨g w, hUsVs hwUs⟩⟩
  have : Nonempty (g ⁻¹ᵁ Vs : W.Opens) := ⟨⟨w, hUsVs hwUs⟩⟩
  let _ : Algebra Γ(Y, V₀) Γ(Y, Vs) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom.toAlgebra
  let _ : Algebra Γ(W, U₀) Γ(W, Us) :=
    (W.presheaf.map (homOfLE (W.basicOpen_le (φ s))).op).hom.toAlgebra
  have : IsLocalization.Away s Γ(Y, Vs) := hV₀.isLocalization_basicOpen s
  have : IsLocalization.Away (φ s) Γ(W, Us) := hU₀.isLocalization_basicOpen (φ s)
  let φs := (g.appLE Vs Us hUsVs).hom
  have hcomm_s (a : Γ(Y, V₀)) :
      φs (algebraMap Γ(Y, V₀) Γ(Y, Vs) a) = algebraMap Γ(W, U₀) Γ(W, Us) (φ a) :=
    ConcreteCategory.congr_hom (by rw [g.map_appLE, g.appLE_map] :
      Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op ≫ g.appLE Vs Us hUsVs =
        g.appLE V₀ U₀ hU₀V₀ ≫ W.presheaf.map (homOfLE (W.basicOpen_le (φ s))).op) a
  have hφs_inj : Function.Injective φs := fun a b hab ↦ by
    apply Scheme.germToFunctionField_injective Y Vs
    apply (ConcreteCategory.bijective_of_isIso g.functionFieldMap).1
    have hres : g.appLE Vs Us hUsVs ≫ W.germToFunctionField Us =
        Y.germToFunctionField Vs ≫ g.functionFieldMap := by
      rw [g.germToFunctionField_functionFieldMap Vs]
      dsimp only [Scheme.Hom.appLE, Scheme.germToFunctionField]
      rw [Category.assoc, TopCat.Presheaf.germ_res]
    exact (ConcreteCategory.congr_hom hres a).symm.trans
      ((congrArg (W.germToFunctionField Us).hom hab).trans (ConcreteCategory.congr_hom hres b))
  have hφs_surj : Function.Surjective φs := by
    have hgen : ∀ b : Γ(W, U₀), algebraMap Γ(W, U₀) Γ(W, Us) b ∈ φs.range := by
      let Rsub : Subalgebra Γ(Y, V₀) Γ(W, U₀) :=
        { (φs.range.comap (algebraMap Γ(W, U₀) Γ(W, Us))) with
          algebraMap_mem' := fun a ↦ ⟨algebraMap Γ(Y, V₀) Γ(Y, Vs) a, hcomm_s a⟩ }
      have hle : (⊤ : Subalgebra Γ(Y, V₀) Γ(W, U₀)) ≤ Rsub := by
        rw [← hS, Algebra.adjoin_le_iff]
        intro b hb
        obtain ⟨fa, ft, ⟨c, hc⟩, hmul_b⟩ := hmul ⟨b, hb⟩
        obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, Vs)) s
        refine ⟨↑u⁻¹ * algebraMap Γ(Y, V₀) Γ(Y, Vs) (fa * c),
          (IsUnit.map φs ⟨u, hu⟩).mul_left_cancel ?_⟩
        calc φs (algebraMap Γ(Y, V₀) Γ(Y, Vs) s) *
              φs (↑u⁻¹ * algebraMap Γ(Y, V₀) Γ(Y, Vs) (fa * c))
            = φs ((↑u * ↑u⁻¹) * algebraMap Γ(Y, V₀) Γ(Y, Vs) (fa * c)) := by
              rw [← map_mul, ← mul_assoc, hu]
          _ = algebraMap Γ(W, U₀) Γ(W, Us) (φ fa * φ c) := by simp [hcomm_s, map_mul]
          _ = algebraMap Γ(W, U₀) Γ(W, Us) (φ (ft * c) * b) := by
              congr 1; rw [← hmul_b, map_mul]; ring
          _ = φs (algebraMap Γ(Y, V₀) Γ(Y, Vs) s) * algebraMap Γ(W, U₀) Γ(W, Us) b := by
              rw [← hc, map_mul, ← hcomm_s s]
      exact fun b ↦ hle Algebra.mem_top
    intro z
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hbz⟩ := IsLocalization.surj (Submonoid.powers (φ s)) z
    obtain ⟨x, hx⟩ := hgen b
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, Vs)) s).pow n
    refine ⟨x * ↑u⁻¹,
      ((IsLocalization.Away.algebraMap_isUnit (S := Γ(W, Us)) (φ s)).pow n).mul_right_cancel ?_⟩
    calc φs (x * ↑u⁻¹) * algebraMap Γ(W, U₀) Γ(W, Us) (φ s) ^ n
        = φs (x * (↑u⁻¹ * algebraMap Γ(Y, V₀) Γ(Y, Vs) (s ^ n))) := by
          rw [← map_pow, ← map_pow, ← hcomm_s (s ^ n), ← map_mul, mul_assoc]
      _ = algebraMap Γ(W, U₀) Γ(W, Us) b := by rw [map_pow, ← hu, Units.inv_mul, mul_one, hx]
      _ = z * algebraMap Γ(W, U₀) Γ(W, Us) (φ s) ^ n := by rw [← map_pow, hbz]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hφs_inj, hφs_surj⟩

private lemma isIso_morphismRestrict_of_isIso_appLE {W Y : Scheme.{u}} [IsIntegral W]
    (g : W ⟶ Y) [IsSeparated g] {Vs : Y.Opens} (hVs : IsAffineOpen Vs) {Us : W.Opens}
    (hUs : IsAffineOpen Us) (hUsVs : Us ≤ g ⁻¹ᵁ Vs) {w : W} (hwUs : w ∈ Us)
    [IsIso (g.appLE Vs Us hUsVs)] : IsIso (g ∣_ Vs) := by
  have : Nonempty (g ⁻¹ᵁ Vs : W.Opens) := ⟨⟨w, hUsVs hwUs⟩⟩
  let ψSpec : Vs.toScheme ⟶ W :=
    hVs.isoSpec.hom ≫ inv (Spec.map (g.appLE Vs Us hUsVs)) ≫ hUs.fromSpec
  have hψg : ψSpec ≫ g = Vs.ι := by
    simp only [ψSpec, Category.assoc]
    rw [← hVs.SpecMap_appLE_fromSpec g hUs hUsVs, IsIso.inv_hom_id_assoc,
      ← hVs.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have hrng : Set.range ψSpec ⊆ Set.range (g ⁻¹ᵁ Vs).ι := by
    rintro _ ⟨x, rfl⟩
    have hx : g (ψSpec x) ∈ Vs := by
      have h : (ψSpec ≫ g) x = Vs.ι x := congrArg (fun f : Vs.toScheme ⟶ Y ↦ f x) hψg
      change (ψSpec ≫ g) x ∈ Vs; rw [h]; exact x.2
    exact ⟨⟨ψSpec x, hx⟩, rfl⟩
  let σ : Vs.toScheme ⟶ (g ⁻¹ᵁ Vs).toScheme := IsOpenImmersion.lift (g ⁻¹ᵁ Vs).ι ψSpec hrng
  have hσ_fac : σ ≫ (g ⁻¹ᵁ Vs).ι = ψSpec := IsOpenImmersion.lift_fac (g ⁻¹ᵁ Vs).ι ψSpec hrng
  have hright : σ ≫ (g ∣_ Vs) = 𝟙 Vs.toScheme := by
    rw [← cancel_mono Vs.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hσ_fac,
      hψg, Category.id_comp]
  have hleft : (g ∣_ Vs) ≫ σ = 𝟙 (g ⁻¹ᵁ Vs).toScheme := by
    have : IsIntegral (g ⁻¹ᵁ Vs).toScheme := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ Vs).ι
    let ιU : Us.toScheme ⟶ (g ⁻¹ᵁ Vs).toScheme := W.homOfLE hUsVs
    have : IsDominant ιU := ⟨by
      rw [denseRange_iff_closure_range, ← Set.univ_subset_iff,
        ← genericPoint_spec (g ⁻¹ᵁ Vs).toScheme]
      refine closure_mono fun _ h ↦ ?_
      rw [Set.mem_singleton_iff] at h; subst h
      exact ((genericPoint_spec (g ⁻¹ᵁ Vs).toScheme).mem_open_set_iff ιU.opensRange.isOpen).mpr
        ⟨ιU ⟨w, hwUs⟩, Set.mem_univ _, ⟨⟨w, hwUs⟩, rfl⟩⟩⟩
    refine ext_of_isDominant_of_isSeparated (g ∣_ Vs) (by simp [Category.assoc, hright]) ιU ?_
    rw [Category.comp_id, ← cancel_mono (g ⁻¹ᵁ Vs).ι, Category.assoc, Category.assoc, hσ_fac]
    have hUg : ιU ≫ (g ∣_ Vs) =
        hUs.isoSpec.hom ≫ Spec.map (g.appLE Vs Us hUsVs) ≫ hVs.isoSpec.inv := by
      rw [← cancel_mono Vs.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        W.homOfLE_ι hUsVs, Category.assoc, Category.assoc, hVs.isoSpec_inv_ι,
        hVs.SpecMap_appLE_fromSpec g hUs hUsVs, ← Category.assoc, ← hUs.isoSpec_inv_ι,
        Iso.hom_inv_id_assoc]
    rw [← Category.assoc, hUg]
    simp only [ψSpec, Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
    rw [← hUs.isoSpec_inv_ι, Iso.hom_inv_id_assoc, W.homOfLE_ι hUsVs]
  exact ⟨⟨σ, hleft, hright⟩⟩

private lemma notMem_exceptionalLocus_of_surjective_stalkMap {W Y : Scheme.{u}} [IsIntegral W]
    [IsIntegral Y] (g : W ⟶ Y) [LocallyOfFiniteType g] [IsSeparated g] [IsBirational g] {w : W}
    (hsurj : Function.Surjective (g.stalkMap w).hom) : w ∉ g.exceptionalLocus := by
  rw [Scheme.Hom.mem_exceptionalLocus_iff, not_not]
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hyV₀, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g w)) isOpen_univ
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hwU₀, hU₀V₀⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hyV₀ (g ⁻¹ᵁ V₀).isOpen
  let φ := (g.appLE V₀ U₀ hU₀V₀).hom
  have hft : φ.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType g inferInstance ⟨V₀, hV₀⟩ ⟨U₀, hU₀⟩ hU₀V₀
  let py := hV₀.primeIdealOf ⟨g w, hyV₀⟩
  let _ : Algebra Γ(Y, V₀) (Y.presheaf.stalk (g w)) := Y.presheaf.algebra_section_stalk ⟨g w, hyV₀⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk (g w)) py.asIdeal :=
    hV₀.isLocalization_stalk ⟨g w, hyV₀⟩
  have hstalk : ∀ b : Γ(W, U₀), ∃ a : Γ(Y, V₀), ∃ t ∉ py.asIdeal, φ t * b = φ a := fun b ↦ by
    obtain ⟨z, hz⟩ := hsurj ((W.presheaf.germ U₀ w hwU₀).hom b)
    obtain ⟨⟨a, ⟨t, ht⟩⟩, htz⟩ := IsLocalization.surj py.asIdeal.primeCompl z
    refine ⟨a, t, ht, germ_injective_of_isIntegral (X := W) w hwU₀ ?_⟩
    rw [map_mul, ← stalkMap_germ_apply g hU₀V₀ w hwU₀ hyV₀ t, ← hz, ← map_mul, mul_comm]
    change (g.stalkMap w).hom (z * algebraMap Γ(Y, V₀) (Y.presheaf.stalk (g w)) t) = _
    rw [htz]
    exact stalkMap_germ_apply g hU₀V₀ w hwU₀ hyV₀ a
  let _ : Algebra Γ(Y, V₀) Γ(W, U₀) := φ.toAlgebra
  obtain ⟨S, hS⟩ := (@Algebra.FiniteType.out Γ(Y, V₀) Γ(W, U₀) _ _ φ.toAlgebra hft)
  choose fa ft htp hmul using fun b : S ↦ hstalk b.1
  let s : Γ(Y, V₀) := ∏ b : S, ft b
  have hyVs : g w ∈ Y.basicOpen s := (Y.mem_basicOpen s (g w) hyV₀).mpr <|
    (IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk (g w)) py.asIdeal s).mpr
      (py.asIdeal.primeCompl.prod_mem fun b _ ↦ htp b)
  have hUs_eq : W.basicOpen (φ s) = U₀ ⊓ (g ⁻¹ᵁ Y.basicOpen s) := by
    ext x
    refine ⟨fun hx ↦ ⟨W.basicOpen_le (φ s) hx, ?_⟩, fun ⟨hxU₀, hxgVs⟩ ↦ ?_⟩
    · have hxU₀ := W.basicOpen_le (φ s) hx
      exact (Y.mem_basicOpen s (g x) (hU₀V₀ hxU₀)).mpr ((isUnit_map_iff (g.stalkMap x).hom _).mp
        (stalkMap_germ_apply g hU₀V₀ x hxU₀ (hU₀V₀ hxU₀) s ▸ (W.mem_basicOpen (φ s) x hxU₀).mp hx))
    · exact (W.mem_basicOpen (φ s) x hxU₀).mpr (stalkMap_germ_apply g hU₀V₀ x hxU₀ (hU₀V₀ hxU₀) s ▸
        ((Y.mem_basicOpen s (g x) (hU₀V₀ hxU₀)).mp hxgVs).map (g.stalkMap x).hom)
  have hUsVs : W.basicOpen (φ s) ≤ g ⁻¹ᵁ Y.basicOpen s := hUs_eq.le.trans inf_le_right
  have hwUs : w ∈ W.basicOpen (φ s) := hUs_eq.symm ▸ ⟨hwU₀, hyVs⟩
  have : IsIso (g.appLE (Y.basicOpen s) (W.basicOpen (φ s)) hUsVs) :=
    isIso_appLE_basicOpen_of_dvd_mul_eq g hV₀ hU₀ hU₀V₀ S hS s hUsVs hwUs
      fun b ↦ ⟨fa b, ft b, Finset.dvd_prod_of_mem ft (Finset.mem_univ b), hmul b⟩
  exact g.le_maxIsoOpen_iff.mpr
    (isIso_morphismRestrict_of_isIso_appLE g (hV₀.basicOpen s) (hU₀.basicOpen (φ s)) hUsVs hwUs)
    hyVs

/-- For a separated birational morphism `g : W ⟶ Y` locally of finite type between integral
schemes, `w ∈ g.exceptionalLocus` if and only if `g.stalkMap w` is not an isomorphism. -/
theorem Scheme.Hom.mem_exceptionalLocus_iff_not_isIso_stalkMap {W Y : Scheme.{u}} [IsIntegral W]
    [IsIntegral Y] (g : W ⟶ Y) [LocallyOfFiniteType g] [IsSeparated g] [IsBirational g] (w : W) :
    w ∈ g.exceptionalLocus ↔ ¬ IsIso (g.stalkMap w) := by
  refine ⟨fun hw hiso ↦ notMem_exceptionalLocus_of_surjective_stalkMap g
      (ConcreteCategory.bijective_of_isIso (g.stalkMap w)).2 hw, fun hnot_iso ↦ ?_⟩
  rw [Scheme.Hom.mem_exceptionalLocus_iff]
  intro hy_iso
  apply hnot_iso
  have hm : MorphismProperty.isomorphisms Scheme (g ∣_ g.maxIsoOpen) :=
    g.isIso_morphismRestrict_maxIsoOpen
  rw [isomorphisms_eq_stalkwise] at hm
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap g g.maxIsoOpen ⟨w, hy_iso⟩)).mp
    ((ConcreteCategory.isIso_iff_bijective _).mpr (hm.2 ⟨w, hy_iso⟩))

private lemma mem_exceptionalLocus_iff_not_surjective_stalkMap {W Y : Scheme.{u}}
    [IsIntegral W] [IsIntegral Y] (g : W ⟶ Y) [LocallyOfFiniteType g] [IsSeparated g]
    [IsBirational g] (w : W) :
    w ∈ g.exceptionalLocus ↔ ¬ Function.Surjective (g.stalkMap w).hom := by
  rw [g.mem_exceptionalLocus_iff_not_isIso_stalkMap w]
  exact not_congr ⟨fun hiso ↦ (ConcreteCategory.bijective_of_isIso (g.stalkMap w)).2,
    fun hsurj ↦ (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨injective_stalkMap_of_isBirational g w, hsurj⟩⟩

private lemma primeIdealOf_isoSpec_inv {W : Scheme.{u}} {U : W.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(W, U)) : hU.primeIdealOf (hU.isoSpec.inv q) = q := by
  change (hU.isoSpec.inv ≫ hU.isoSpec.hom) q = q; rw [Iso.inv_hom_id]; rfl

private lemma surjective_localRingHom_stalkMap_of_surjective_stalkMap {W Y : Scheme.{u}} {g : W ⟶ Y}
    {V : Y.Opens} (hV : IsAffineOpen V) {U : W.Opens} (hU : IsAffineOpen U) (hUV : U ≤ g ⁻¹ᵁ V)
    {w : W} (hwU : w ∈ U) {P : Ideal (W.presheaf.stalk w)} [P.IsPrime]
    (hsurj_η : Function.Surjective
      (g.stalkMap (hU.isoSpec.inv ⟨P.comap (W.presheaf.germ U w hwU).hom,
        P.comap_isPrime _⟩).1).hom) :
    Function.Surjective
      (Localization.localRingHom (Ideal.comap (g.stalkMap w).hom P) P (g.stalkMap w).hom rfl) := by
  let hyV : g w ∈ V := hUV hwU
  let pw := hU.primeIdealOf ⟨w, hwU⟩; let py := hV.primeIdealOf ⟨g w, hyV⟩
  let _ : Algebra Γ(W, U) (W.presheaf.stalk w) := W.presheaf.algebra_section_stalk ⟨w, hwU⟩
  let _ : Algebra Γ(Y, V) (Y.presheaf.stalk (g w)) := Y.presheaf.algebra_section_stalk ⟨g w, hyV⟩
  have : IsLocalization.AtPrime (W.presheaf.stalk w) pw.asIdeal := hU.isLocalization_stalk ⟨w, hwU⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk (g w)) py.asIdeal :=
    hV.isLocalization_stalk ⟨g w, hyV⟩
  let qB : Ideal Γ(W, U) := P.comap (algebraMap Γ(W, U) (W.presheaf.stalk w))
  let u : U := hU.isoSpec.inv ⟨qB, P.comap_isPrime _⟩
  let η : W := u.1
  have hu_prime : hU.primeIdealOf u = ⟨qB, P.comap_isPrime _⟩ := primeIdealOf_isoSpec_inv hU _
  let _ : Algebra Γ(W, U) (W.presheaf.stalk η) := W.presheaf.algebra_section_stalk u
  have : IsLocalization.AtPrime (W.presheaf.stalk η) qB := by
    have h := hU.isLocalization_stalk u; rwa [hu_prime] at h
  let ψ := (g.appLE V U hUV).hom
  let PR : Ideal (Y.presheaf.stalk (g w)) := Ideal.comap (g.stalkMap w).hom P
  have : PR.IsPrime := P.comap_isPrime (g.stalkMap w).hom
  let vη : V := ⟨g η, hUV u.2⟩
  let qA := hV.primeIdealOf vη
  have hqA_eq : qA.asIdeal = qB.comap ψ := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV u.2
    exact (congrArg PrimeSpectrum.asIdeal h).symm.trans
      (by change Ideal.comap ψ (hU.primeIdealOf u).asIdeal = Ideal.comap ψ qB; rw [hu_prime])
  have hPR_comap : PR.comap (algebraMap Γ(Y, V) (Y.presheaf.stalk (g w))) = qA.asIdeal := by
    ext a
    simp only [PR, qB, hqA_eq, Ideal.mem_comap]
    exact stalkMap_germ_apply g hUV w hwU hyV a ▸ Iff.rfl
  let _ : Algebra Γ(Y, V) (Y.presheaf.stalk (g η)) := Y.presheaf.algebra_section_stalk vη
  have : IsLocalization.AtPrime (Y.presheaf.stalk (g η)) qA.asIdeal := hV.isLocalization_stalk vη
  have : IsLocalization.AtPrime (Localization.AtPrime PR) qA.asIdeal := by
    change IsLocalization qA.asIdeal.primeCompl (Localization.AtPrime PR)
    have hpc : (PR.comap (algebraMap Γ(Y, V) (Y.presheaf.stalk (g w)))).primeCompl =
        qA.asIdeal.primeCompl := Submonoid.ext fun x ↦ by simp [Ideal.mem_primeCompl_iff, hPR_comap]
    exact hpc ▸ IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      py.asIdeal.primeCompl (Localization.AtPrime PR) PR
  have : IsLocalization.AtPrime (Localization.AtPrime P) qB :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      pw.asIdeal.primeCompl (Localization.AtPrime P) P
  let eY := IsLocalization.algEquiv qA.asIdeal.primeCompl
    (Localization.AtPrime PR) (Y.presheaf.stalk (g η))
  let eW := IsLocalization.algEquiv qB.primeCompl (W.presheaf.stalk η) (Localization.AtPrime P)
  have heq : Localization.localRingHom PR P (g.stalkMap w).hom rfl =
      eW.toRingEquiv.toRingHom.comp ((g.stalkMap η).hom.comp eY.toRingEquiv.toRingHom) := by
    apply IsLocalization.ringHom_ext qA.asIdeal.primeCompl
    ext a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have h1 : eY.toRingEquiv (algebraMap Γ(Y, V) (Localization.AtPrime PR) a) =
        algebraMap Γ(Y, V) (Y.presheaf.stalk (g η)) a := eY.commutes a
    have hη_germ : (g.stalkMap η).hom (algebraMap Γ(Y, V) (Y.presheaf.stalk (g η)) a) =
        algebraMap Γ(W, U) (W.presheaf.stalk η) (ψ a) :=
      stalkMap_germ_apply g hUV η u.2 vη.2 a
    have h2 : eW.toRingEquiv (algebraMap Γ(W, U) (W.presheaf.stalk η) (ψ a)) =
        algebraMap Γ(W, U) (Localization.AtPrime P) (ψ a) := eW.commutes (ψ a)
    have hw_germ : (g.stalkMap w).hom (algebraMap Γ(Y, V) (Y.presheaf.stalk (g w)) a) =
        algebraMap Γ(W, U) (W.presheaf.stalk w) (ψ a) :=
      stalkMap_germ_apply g hUV w hwU hyV a
    rw [h1, hη_germ, h2]
    change Localization.localRingHom PR P (g.stalkMap w).hom rfl
      (algebraMap (Y.presheaf.stalk (g w)) (Localization.AtPrime PR)
        (algebraMap Γ(Y, V) (Y.presheaf.stalk (g w)) a)) = _
    rw [Localization.localRingHom_to_map, hw_germ]; rfl
  rw [heq]
  exact eW.toRingEquiv.surjective.comp (hsurj_η.comp eY.toRingEquiv.surjective)

/-- **Van der Waerden Purity Theorem (Locally Factorial Target)**: for any separated birational
morphism `g : W ⟶ Y` locally of finite type from an integral locally Noetherian scheme `W` to an
integral locally factorial scheme `Y`, the exceptional locus `g.exceptionalLocus` has pure
codimension one in `W`. -/
theorem hasPureCodimensionOne_exceptionalLocus {W Y : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [IsIntegral Y] [IsLocallyFactorial Y]
    (g : W ⟶ Y) [LocallyOfFiniteType g] [IsSeparated g] [IsBirational g] :
    HasPureCodimensionOne g.exceptionalLocus := by
  intro w hw
  have hnot_surj : ¬ Function.Surjective (g.stalkMap w).hom :=
    (mem_exceptionalLocus_iff_not_surjective_stalkMap g w).mp hw
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g w)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, hUV⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hyV (g ⁻¹ᵁ V).isOpen
  have : IsNoetherianRing Γ(W, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let pw := hU.primeIdealOf ⟨w, hwU⟩
  let _ : Algebra Γ(W, U) (W.presheaf.stalk w) := W.presheaf.algebra_section_stalk ⟨w, hwU⟩
  have : IsLocalization.AtPrime (W.presheaf.stalk w) pw.asIdeal := hU.isLocalization_stalk ⟨w, hwU⟩
  have : IsNoetherianRing (W.presheaf.stalk w) :=
    IsLocalization.isNoetherianRing pw.asIdeal.primeCompl (W.presheaf.stalk w) inferInstance
  obtain ⟨P, hP_prime, hPh, hloc_not_surj⟩ :=
    exists_height_one_prime_of_ufd_not_surjective (g.stalkMap w).hom
      (injective_stalkMap_of_isBirational g w)
      (exists_stalkMap_mul_eq_of_isBirational g w) hnot_surj
  let qB : Ideal Γ(W, U) := P.comap (algebraMap Γ(W, U) (W.presheaf.stalk w))
  have hqB_le : qB ≤ pw.asIdeal := fun b hb ↦ by
    by_contra hbpw
    exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hb
      (IsLocalization.map_units (W.presheaf.stalk w) (⟨b, hbpw⟩ : pw.asIdeal.primeCompl)))
  have hdisj : Disjoint (pw.asIdeal.primeCompl : Set Γ(W, U)) qB :=
    Set.disjoint_left.mpr fun _ ha hq ↦ ha (hqB_le hq)
  have hqB_h : qB.height = 1 := by
    rw [← IsLocalization.height_map_of_disjoint (S := W.presheaf.stalk w)
      pw.asIdeal.primeCompl qB hdisj,
      IsLocalization.map_under pw.asIdeal.primeCompl (W.presheaf.stalk w) P, hPh]
  let u : U := hU.isoSpec.inv ⟨qB, P.comap_isPrime _⟩
  let η : W := u.1
  have hu_prime : hU.primeIdealOf u = ⟨qB, P.comap_isPrime _⟩ := primeIdealOf_isoSpec_inv hU _
  have hη_spec : η ⤳ w := by
    have hmap := ((PrimeSpectrum.le_iff_specializes ⟨qB, P.comap_isPrime _⟩ pw).mp hqB_le).map
      hU.fromSpec.base.hom.continuous
    rwa [hU.fromSpec_primeIdealOf ⟨w, hwU⟩] at hmap
  let _ : Algebra Γ(W, U) (W.presheaf.stalk η) := W.presheaf.algebra_section_stalk u
  have : IsLocalization.AtPrime (W.presheaf.stalk η) qB := by
    have h := hU.isLocalization_stalk u; rwa [hu_prime] at h
  have hdim_η : ringKrullDim (W.presheaf.stalk η) = 1 := by
    let e := (IsLocalization.algEquiv qB.primeCompl
      (W.presheaf.stalk η) (Localization.AtPrime qB)).toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e, IsLocalization.AtPrime.ringKrullDim_eq_height qB, hqB_h]
    rfl
  refine ⟨η, ?_, hη_spec, hdim_η⟩
  rw [mem_exceptionalLocus_iff_not_surjective_stalkMap g η]
  exact fun hsurj_η ↦ hloc_not_surj
    (surjective_localRingHom_stalkMap_of_surjective_stalkMap hV hU hUV hwU hsurj_η)

/-- **Van der Waerden Purity Theorem (Regular Target)**: specialization of
`hasPureCodimensionOne_exceptionalLocus` when `Y` is regular. -/
theorem hasPureCodimensionOne_exceptionalLocus_of_isRegular {W Y : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [IsIntegral Y] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (g : W ⟶ Y) [LocallyOfFiniteType g] [IsSeparated g] [IsBirational g] :
    HasPureCodimensionOne g.exceptionalLocus :=
  hasPureCodimensionOne_exceptionalLocus g

/-- Positive witness: the closed origin `{(X)}` in `𝔸¹_ℚ = Spec ℚ[X]` has pure codimension one. -/
theorem hasPureCodimensionOne_singleton_origin_affineLineRat :
    HasPureCodimensionOne
      ({(⟨Ideal.span {Polynomial.X},
        (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩ :
        Spec (.of ℚ[X]))} : Set (Spec (.of ℚ[X]))) := by
  let x₀ : Spec (.of ℚ[X]) :=
    ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  rintro x rfl
  refine ⟨x₀, Set.mem_singleton x₀, specializes_rfl, ?_⟩
  have : x₀.asIdeal.IsPrime := x₀.isPrime
  rw [ringKrullDim_eq_of_ringEquiv (Spec.stalkIso (.of ℚ[X]) x₀).commRingCatIsoToRingEquiv,
    IsLocalization.AtPrime.ringKrullDim_eq_height x₀.asIdeal]
  have h1 : x₀.asIdeal.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes x₀.asIdeal x₀.asIdeal
      ⟨⟨x₀.isPrime, le_rfl⟩, fun _ h _ ↦ h.2⟩)
    (one_le_height_of_ne_bot fun hbot ↦ Polynomial.X_ne_zero (Ideal.mem_bot.mp <| by
      rw [← hbot]; exact Ideal.mem_span_singleton_self Polynomial.X))
  rw [h1]; rfl

/-- Negative witness: the origin `{(X₀, X₁)}` in `𝔸²_ℚ` has stalk dimension `2 ≠ 1`. -/
theorem not_hasPureCodimensionOne_singleton_origin_affinePlaneRat :
    let origin : Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
      ⟨(maximalIdeal ℚ).comap (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ),
        Ideal.comap_isPrime _ _⟩
    ¬ HasPureCodimensionOne ({origin} : Set (Spec (.of (MvPolynomial (Fin 2) ℚ)))) := by
  intro origin hpure
  obtain ⟨z, hz, -, hdim⟩ := hpure origin (Set.mem_singleton origin)
  obtain rfl : z = origin := Set.mem_singleton_iff.mp hz
  have hdim2 : ringKrullDim ((Spec (.of (MvPolynomial (Fin 2) ℚ))).presheaf.stalk origin) = 2 := by
    rw [ringKrullDim_eq_of_ringEquiv
      (Spec.stalkIso (.of (MvPolynomial (Fin 2) ℚ)) origin).commRingCatIsoToRingEquiv,
      TauCeti.ringKrullDim_localization_comap_mvPolynomial_constantCoeff,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
    rfl
  rw [hdim2] at hdim
  exact absurd (WithBot.coe_inj.mp hdim) (by decide)

end PureCodimensionOne

end AlgebraicGeometry
