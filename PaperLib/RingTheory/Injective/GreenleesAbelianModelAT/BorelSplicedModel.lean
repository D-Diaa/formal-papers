module

public import PaperLib.AlgebraicTopology.ToricTopology.RationalTorusEulerLoc.BorelTateLocalization
public import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.EulerSplicedCategory
public import PaperLib.CategoryTheory.Abelian.GlobalDimension
import PaperLib.AlgebraicTopology.ToricTopology.RationalTorusEulerLoc.BorelRingDimension
import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.CircleTorsionSplicing
import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.EulerSplicedDimension
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Two-Stratum Polynomial Borel Euler-Spliced Category, Global Dimension, and Rank-`2` Collapse

This module specializes `EulerSplicedModule` to the ungraded two-stratum `{⊥, ⊤}` polynomial Borel
Euler-spliced category `BorelEulerSplicedModule r` over `(R_⊥, ℰ_⊤)`, where
`R_⊥ = H^*(BT^r; ℚ) ≃ ℚ[c₀, …, c_{r-1}]` is the polynomial Borel cohomology ring of `T^r` and
`ℰ_⊤` is the multiplicative submonoid of nonzero-character Euler classes. It proves the global
injective-dimension bound `inj.dim ≤ r` (yielding `(r + 1)`-line vanishing `Ext^s = 0` for
`s > r`) and evaluates the exact rank-`2` sphere invariant (`inj.dim(S⁰) = 2`,
`globalHomologicalDim = 2`, `Ext⁰(S⁰, S⁰) ≃+ ℚ`, nontrivial `Ext¹(S⁰, S⁰)` and `Ext²(ℚ, S⁰)`,
and `3`-line collapse `Ext^s = 0` for `s ≥ 3`).

Note on scope: `BorelEulerSplicedModule r` is the ungraded two-stratum free-vs-fixed polynomial
model over `(R_⊥, ℰ_⊤)`, not the full `ℤ`-graded connected-subgroup sheaf model `𝒜(T^r)` of
Greenlees (1999, 2008, 2012). For rank `1` with all finite cyclic isotropy subgroups, see
`CircleGreenleesModule` in `CircleTorsionInjectives` and `CircleTorsionSplicing`; for the
higher-rank `𝒞(T^r)` structure sheaf, dimension-flag Borel rings, and flag Tate cocycle, see
`GradedBorelSheaf`, `GradedBorelTorsion`, `DimFlagBorel`, and `FlagTateCocycle`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.BorelEulerSplicedModule`: the ungraded
  two-stratum `{⊥, ⊤}` polynomial Euler-spliced category over `(R_⊥, ℰ_⊤)`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.borelEulerSplicedSphere`: the sphere unit
  object `S⁰` in `BorelEulerSplicedModule r`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.rankTwoSkyscraper`: the torsion skyscraper
  `ℚ` at the augmentation ideal of `R_⊥(T²) ≃ ℚ[c₀, c₁]`.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.borelEulerSpliced_abelianSymmetricMonoidal`:
  `BorelEulerSplicedModule r` is an abelian symmetric monoidal category.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.borelEulerSpliced_injectiveDim_le_rank`:
  `inj.dim (BorelEulerSplicedModule r) ≤ r` for every `r : ℕ`, yielding `(r + 1)`-line vanishing
  `Ext^s(X, Y) = 0` for all `s > r`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.rankTwoBorelEulerSplicedSphere_adamsCollapse`:
  in rank `2`, `inj.dim(S⁰) = 2`, `globalHomologicalDim (BorelEulerSplicedModule 2) = 2`,
  `Ext⁰(S⁰, S⁰) ≃+ ℚ`, nontrivial `Ext¹(S⁰, S⁰)` and `Ext²(ℚ, S⁰)`, and `3`-line collapse
  `Ext^s = 0` for `s ≥ 3`.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
- J. P. C. Greenlees, *Rational torus-equivariant stable homotopy I: Calculating groups of
  `G`-equivariant homotopy classes*, J. Pure Appl. Algebra 212 (2008), 72–98.
- J. P. C. Greenlees, *Rational torus-equivariant stable homotopy II: the algebra of the standard
  model*, J. Pure Appl. Algebra 216 (2012), 2541–2582.
-/

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open scoped TensorProduct

public section

/-! ### Section 1: Two-Stratum Polynomial Borel Euler-Spliced Category over `(R_⊥, ℰ_⊤)` -/

/-- The ungraded two-stratum `{⊥, ⊤}` polynomial Borel Euler-spliced category for a compact torus
of rank `r`, realized as Euler-spliced modules over `(R_⊥, ℰ_⊤)` where `R_⊥ = H^*(BT^r; ℚ)` and
`ℰ_⊤` is the multiplicative submonoid of nonzero-character Euler classes. -/
abbrev BorelEulerSplicedModule (r : ℕ) : Type 1 :=
  EulerSplicedModule (RationalBorelRing (⊥ : ClosedTorusSubgroup r))
    (essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup r))

/-- The sphere unit object `S⁰` in `BorelEulerSplicedModule r`. -/
noncomputable abbrev borelEulerSplicedSphere (r : ℕ) : BorelEulerSplicedModule r :=
  eulerSplicedSphere (RationalBorelRing (⊥ : ClosedTorusSubgroup r))
    (essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup r))

/-- **Abelian symmetric monoidal structure**: for every rank `r : ℕ`, the two-stratum polynomial
Borel Euler-spliced category `BorelEulerSplicedModule r` is an abelian symmetric monoidal
category. -/
theorem borelEulerSpliced_abelianSymmetricMonoidal (r : ℕ) :
    Nonempty (Abelian (BorelEulerSplicedModule r)) ∧
    Nonempty (SymmetricCategory (BorelEulerSplicedModule r)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- **Global Injective-Dimension Bound (`inj.dim ≤ r`)**:
For every torus rank `r : ℕ`, the two-stratum polynomial Borel Euler-spliced category
`BorelEulerSplicedModule r` has global injective dimension at most `r`, yielding finite
`(r + 1)`-line `Ext`-vanishing (`Ext^s(X, Y) = 0` for all `s > r`). -/
theorem borelEulerSpliced_injectiveDim_le_rank (r : ℕ) :
    HasGlobalHomologicalDimLE (BorelEulerSplicedModule r) r ∧
    globalHomologicalDim (BorelEulerSplicedModule r) ≤ (r : WithBot ℕ∞) ∧
    (∀ (s : ℕ), r < s → ∀ (X Y : BorelEulerSplicedModule r),
      Subsingleton (Abelian.Ext.{1} X Y s)) := by
  have _ : IsNoetherianRing (RationalBorelRing (⊥ : ClosedTorusSubgroup r)) :=
    (rationalBorelRing_quotientTorus_polyRing ⊥).2.2
  have hgl : HasGlobalHomologicalDimLE (BorelEulerSplicedModule r) r := by
    refine eulerSpliced_hasGlobalHomologicalDimLE
      (essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup r)) r
      (globalDimension_rationalBorelRing_bot_le r) fun hr0 ↦ ?_
    subst hr0
    rw [eq_bot_iff]
    intro x hx
    rw [essentialEulerSubmonoid_def] at hx
    refine Submonoid.closure_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [Submonoid.mem_bot] at ha hb ⊢; simp [ha, hb]) hx
    rintro _ ⟨χ, hχ, rfl⟩
    exfalso
    exact isEssentialCharacter_ne_zero hχ (Subsingleton.elim χ 0)
  refine ⟨hgl, (globalHomologicalDim_le_natCast_iff (C := BorelEulerSplicedModule r)).mpr hgl,
    fun s hs X Y ↦ ?_⟩
  have hlt : HasGlobalHomologicalDimLT (BorelEulerSplicedModule r) (r + 1) := hgl
  exact (hasGlobalHomologicalDimLT_iff_subsingleton_ext (C := BorelEulerSplicedModule r)).mp
    hlt s hs X Y

/-! ### Section 2: Rank-`2` Sphere Exact Injective Dimension and `3`-Line Collapse -/

private noncomputable def rankTwoCharBasis :
    Module.Basis (Fin 2) ℚ (quotientCharacterSpace (⊥ : ClosedTorusSubgroup 2)) :=
  Module.Basis.map (Pi.basisFun ℚ (Fin 2))
    { toFun := fun v ↦ ⟨v, by rw [quotientCharacterSpace_bot]; trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def rankTwoPolyEquiv :
    RationalBorelRing (⊥ : ClosedTorusSubgroup 2) ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  SymmetricAlgebra.equivMvPolynomial rankTwoCharBasis

private theorem rankTwoPolyEquiv_euler_single (i : Fin 2) :
    rankTwoPolyEquiv (borelEulerClassBot (Pi.single i (1 : ℤ))) = MvPolynomial.X i := by
  have hv : (⟨characterToRatVec (Pi.single i (1 : ℤ)),
      mem_quotientCharacterSpace_of_mem (by simp)⟩ :
      quotientCharacterSpace (⊥ : ClosedTorusSubgroup 2)) = rankTwoCharBasis i := by
    apply Subtype.ext
    funext j
    simp only [characterToRatVec_def, rankTwoCharBasis, Module.Basis.map_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [borelEulerClassBot_def, borelEulerClass_def, hv]
  exact SymmetricAlgebra.equivMvPolynomial_ι_apply rankTwoCharBasis i

private noncomputable def rankTwoAugmentation :
    RationalBorelRing (⊥ : ClosedTorusSubgroup 2) →ₐ[ℚ] ℚ :=
  (MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : ℚ))).comp rankTwoPolyEquiv.toAlgHom

private theorem rankTwoAugmentation_euler_single (i : Fin 2) :
    rankTwoAugmentation (borelEulerClassBot (Pi.single i (1 : ℤ))) = 0 := by
  change MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : ℚ))
      (rankTwoPolyEquiv (borelEulerClassBot (Pi.single i 1))) = 0
  rw [rankTwoPolyEquiv_euler_single, MvPolynomial.aeval_X]

@[instance_reducible] private noncomputable def rankTwoSkyscraperMod :
    Module (RationalBorelRing (⊥ : ClosedTorusSubgroup 2)) ℚ :=
  Module.compHom ℚ rankTwoAugmentation.toRingHom

private theorem rankTwoSkyscraperTower :
    let _ := rankTwoSkyscraperMod
    IsScalarTower ℚ (RationalBorelRing (⊥ : ClosedTorusSubgroup 2)) ℚ :=
  let _ := rankTwoSkyscraperMod
  IsScalarTower.of_algebraMap_smul fun q x ↦ by
    change rankTwoAugmentation (algebraMap ℚ _ q) * x = q * x
    rw [AlgHom.commutes]; rfl

/-- The torsion skyscraper object `(ℚ, 0, 0)` at the origin of `R_⊥(T²) ≃ ℚ[c₀, c₁]`. -/
noncomputable def rankTwoSkyscraper : BorelEulerSplicedModule 2 :=
  let _ := rankTwoSkyscraperMod
  have _ := rankTwoSkyscraperTower
  eulerSplicedTorsion (RationalBorelRing (⊥ : ClosedTorusSubgroup 2))
    (essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)) ℚ fun q ↦ by
      let e₀ : CharacterLattice 2 := Pi.single 0 1
      have he₀ : IsEssentialCharacter (⊤ : ClosedTorusSubgroup 2) e₀ := by
        rw [isEssentialCharacter_def, ClosedTorusSubgroup.top_subgroup, characterAnnihilator_top]
        intro h0
        have := congr_fun h0 0
        simp [e₀] at this
      refine ⟨borelEulerClassBot e₀, borelEulerClassBot_mem_essentialEulerSubmonoid he₀, ?_⟩
      change rankTwoAugmentation (borelEulerClassBot e₀) * q = 0
      rw [rankTwoAugmentation_euler_single 0, zero_mul]

@[simp] theorem rankTwoSkyscraper_splicing (x : rankTwoSkyscraper.borelMod) :
    rankTwoSkyscraper.splicing x = 0 := by rfl

private theorem rankTwo_euler_mem_S₂ (i : Fin 2) :
    borelEulerClassBot (Pi.single i (1 : ℤ)) ∈
      essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2) :=
  borelEulerClassBot_mem_essentialEulerSubmonoid (by
    rw [isEssentialCharacter_def, ClosedTorusSubgroup.top_subgroup, characterAnnihilator_top]
    intro h0; have := congr_fun h0 i; simp at this)

private theorem rankTwo_algebraMap_injective :
    Function.Injective (algebraMap (RationalBorelRing (⊥ : ClosedTorusSubgroup 2))
      (Localization (essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)))) := by
  let R₂ := RationalBorelRing (⊥ : ClosedTorusSubgroup 2)
  let S₂ := essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)
  have hS₂_nzd : S₂ ≤ nonZeroDivisors R₂ := fun s hs ↦
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦
      (multiplicativeEulerSet_essentialForK (⊤ : ClosedTorusSubgroup 2)).1
        (by rw [← h0]; exact hs))
  exact IsLocalization.injective (Localization S₂) hS₂_nzd

private theorem rankTwo_quot_torsion :
    let R₂ := RationalBorelRing (⊥ : ClosedTorusSubgroup 2)
    let S₂ := essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)
    ∀ q : Localization S₂ ⧸ LinearMap.range (Algebra.linearMap R₂ (Localization S₂)),
      ∃ s ∈ S₂, s • q = 0 := by
  intro R₂ S₂ q
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  induction y using Localization.induction_on with
  | H a =>
    rcases a with ⟨r, s⟩
    refine ⟨s.1, s.2, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨r, ?_⟩
    change algebraMap R₂ (Localization S₂) r = s.1 • Localization.mk r s
    rw [← algebraMap_smul (Localization S₂) s.1, smul_eq_mul, Localization.mk_eq_mk'_apply,
      IsLocalization.mk'_spec' (Localization S₂) r s]

private noncomputable def rankTwoIdealMap :
    let R₂ := RationalBorelRing (⊥ : ClosedTorusSubgroup 2)
    let S₂ := essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)
    let Q₂ := Localization S₂ ⧸ LinearMap.range (Algebra.linearMap R₂ (Localization S₂))
    RingHom.ker rankTwoAugmentation.toRingHom →ₗ[R₂] Q₂ := by
  let R₂ := RationalBorelRing (⊥ : ClosedTorusSubgroup 2)
  let S₂ := essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)
  let Q₂ := Localization S₂ ⧸ LinearMap.range (Algebra.linearMap R₂ (Localization S₂))
  let c₁ : R₂ := borelEulerClassBot (Pi.single 1 1)
  have hc₁_S : c₁ ∈ S₂ := rankTwo_euler_mem_S₂ 1
  let I₂ : Ideal R₂ := RingHom.ker rankTwoAugmentation.toRingHom
  let toPolyX : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then (Polynomial.X : Polynomial ℚ) else 0)
  let fromPolyX : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
  have hpoly_sub_dvd : ∀ p : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.X 1 ∣ (p - fromPolyX (toPolyX p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [toPolyX, fromPolyX]
    | add p q hp hq =>
      have heq : p + q - fromPolyX (toPolyX (p + q)) =
          (p - fromPolyX (toPolyX p)) + (q - fromPolyX (toPolyX q)) := by
        simp only [map_add]; ring
      rw [heq]; exact dvd_add hp hq
    | mul_X p i hp =>
      fin_cases i
      · change MvPolynomial.X 1 ∣
          p * MvPolynomial.X 0 - fromPolyX (toPolyX (p * MvPolynomial.X 0))
        have heq : p * MvPolynomial.X 0 - fromPolyX (toPolyX (p * MvPolynomial.X 0)) =
            (p - fromPolyX (toPolyX p)) * MvPolynomial.X 0 := by
          simp only [map_mul, toPolyX, fromPolyX, MvPolynomial.aeval_X, ↓reduceIte,
            Polynomial.aeval_X]; ring
        rw [heq]; exact dvd_mul_of_dvd_left hp _
      · change MvPolynomial.X 1 ∣
          p * MvPolynomial.X 1 - fromPolyX (toPolyX (p * MvPolynomial.X 1))
        have heq : p * MvPolynomial.X 1 - fromPolyX (toPolyX (p * MvPolynomial.X 1)) =
            p * MvPolynomial.X 1 := by
          simp [toPolyX, fromPolyX]
        rw [heq]; exact dvd_mul_left _ _
  have htoPolyX_eval0 : ∀ p : MvPolynomial (Fin 2) ℚ,
      (toPolyX p).eval 0 = MvPolynomial.eval₂ (algebraMap ℚ ℚ) (fun _ : Fin 2 ↦ (0 : ℚ)) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [toPolyX]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [toPolyX, hp]
  have hdivX_mul_X : ∀ p : Polynomial ℚ, (p * Polynomial.X).divX = p := fun p ↦ by
    ext n; rw [Polynomial.coeff_divX, Polynomial.coeff_mul_X]
  exact
    { toFun := fun f ↦ Submodule.mkQ _
        (Localization.mk (rankTwoPolyEquiv.symm (fromPolyX (toPolyX (rankTwoPolyEquiv f.1)).divX))
          ⟨c₁, hc₁_S⟩)
      map_add' := fun f g ↦ by
        rw [← map_add]
        congr 1
        simp only [Submodule.coe_add, map_add, Polynomial.divX_add, Localization.add_mk_self]
      map_smul' := fun r f ↦ by
        change Submodule.mkQ _ (Localization.mk
            (rankTwoPolyEquiv.symm (fromPolyX (toPolyX (rankTwoPolyEquiv (r * f.1))).divX))
            ⟨c₁, hc₁_S⟩) =
          r • Submodule.mkQ _ (Localization.mk
            (rankTwoPolyEquiv.symm (fromPolyX (toPolyX (rankTwoPolyEquiv f.1)).divX))
            ⟨c₁, hc₁_S⟩)
        rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        have hf0 : (toPolyX (rankTwoPolyEquiv f.1)).eval 0 = 0 := by
          rw [htoPolyX_eval0]; exact f.2
        have hf_eq : toPolyX (rankTwoPolyEquiv f.1) =
            Polynomial.X * (toPolyX (rankTwoPolyEquiv f.1)).divX := by
          have h := Polynomial.X_mul_divX_add (toPolyX (rankTwoPolyEquiv f.1))
          rw [Polynomial.coeff_zero_eq_eval_zero, hf0, map_zero, add_zero] at h
          exact h.symm
        have hdiv_mul : (toPolyX (rankTwoPolyEquiv (r * f.1))).divX =
            toPolyX (rankTwoPolyEquiv r) * (toPolyX (rankTwoPolyEquiv f.1)).divX := by
          conv_lhs =>
            rw [map_mul, map_mul, hf_eq, ← mul_assoc, mul_comm (toPolyX (rankTwoPolyEquiv r)),
              mul_assoc, mul_comm Polynomial.X, hdivX_mul_X]
        obtain ⟨h', hh'⟩ := hpoly_sub_dvd (rankTwoPolyEquiv r)
        have hr_diff : fromPolyX (toPolyX (rankTwoPolyEquiv r)) - rankTwoPolyEquiv r =
            -(MvPolynomial.X 1 * h') := by
          rw [← hh']; ring
        refine ⟨rankTwoPolyEquiv.symm (-h' * fromPolyX (toPolyX (rankTwoPolyEquiv f.1)).divX), ?_⟩
        set a := rankTwoPolyEquiv.symm (fromPolyX (toPolyX (rankTwoPolyEquiv r)))
        set b := rankTwoPolyEquiv.symm (fromPolyX (toPolyX (rankTwoPolyEquiv f.1)).divX)
        have hdiff_ab : a - r = c₁ * rankTwoPolyEquiv.symm (-h') := by
          apply rankTwoPolyEquiv.injective
          rw [map_sub, map_mul, rankTwoPolyEquiv_euler_single 1, AlgEquiv.apply_symm_apply,
            AlgEquiv.apply_symm_apply, hr_diff, mul_neg]
        change algebraMap R₂ (Localization S₂)
            (rankTwoPolyEquiv.symm (-h' * fromPolyX (toPolyX (rankTwoPolyEquiv f.1)).divX)) =
          Localization.mk
            (rankTwoPolyEquiv.symm (fromPolyX (toPolyX (rankTwoPolyEquiv (r * f.1))).divX))
            ⟨c₁, hc₁_S⟩ - r • Localization.mk b ⟨c₁, hc₁_S⟩
        have hlhs_eq : rankTwoPolyEquiv.symm (-h' * fromPolyX (toPolyX (rankTwoPolyEquiv f.1)).divX)
            = rankTwoPolyEquiv.symm (-h') * b := map_mul rankTwoPolyEquiv.symm _ _
        have hrhs_eq : rankTwoPolyEquiv.symm (fromPolyX (toPolyX (rankTwoPolyEquiv (r * f.1))).divX)
            = a * b := by
          rw [hdiv_mul, map_mul, map_mul]
        rw [hlhs_eq, hrhs_eq]
        have hsm : r • Localization.mk b ⟨c₁, hc₁_S⟩ = Localization.mk (r * b) ⟨c₁, hc₁_S⟩ := by
          rw [← algebraMap_smul (Localization S₂) r, smul_eq_mul,
            Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply,
            IsLocalization.mul_mk'_eq_mk'_of_mul]
        have hsub_mk : Localization.mk (a * b) ⟨c₁, hc₁_S⟩ - Localization.mk (r * b) ⟨c₁, hc₁_S⟩ =
            Localization.mk (a * b - r * b) ⟨c₁, hc₁_S⟩ := by
          rw [sub_eq_iff_eq_add, Localization.add_mk_self, sub_add_cancel]
        rw [hsm, hsub_mk, ← sub_mul, hdiff_ab, mul_assoc]
        symm
        rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_iff_eq_mul, map_mul,
          mul_comm (algebraMap R₂ (Localization S₂) c₁)] }

private theorem rankTwoIdealMap_c0 :
    rankTwoIdealMap ⟨borelEulerClassBot (Pi.single 0 1), rankTwoAugmentation_euler_single 0⟩ =
      Submodule.mkQ _
        (Localization.mk (1 : RationalBorelRing (⊥ : ClosedTorusSubgroup 2))
          ⟨borelEulerClassBot (Pi.single 1 1), rankTwo_euler_mem_S₂ 1⟩) := by
  have hXdiv : (Polynomial.X : Polynomial ℚ).divX = 1 := by
    ext n; rw [Polynomial.coeff_divX, Polynomial.coeff_X, Polynomial.coeff_one]; cases n <;> simp
  unfold rankTwoIdealMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, rankTwoPolyEquiv_euler_single 0,
    MvPolynomial.aeval_X, ↓reduceIte, hXdiv, map_one]

private theorem rankTwoIdealMap_c1 :
    rankTwoIdealMap
      ⟨borelEulerClassBot (Pi.single 1 1), rankTwoAugmentation_euler_single 1⟩ = 0 := by
  unfold rankTwoIdealMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, rankTwoPolyEquiv_euler_single 1,
    MvPolynomial.aeval_X, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, map_zero,
    Polynomial.divX_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨0, by simp [Localization.mk_zero]⟩

private theorem rankTwo_no_torsion_lift
    (q₀ : Localization (essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)) ⧸
      LinearMap.range (Algebra.linearMap (RationalBorelRing (⊥ : ClosedTorusSubgroup 2))
        (Localization (essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)))))
    (hc1_q0 : borelEulerClassBot (Pi.single (1 : Fin 2) (1 : ℤ)) • q₀ = 0)
    (hc0_q0 : borelEulerClassBot (Pi.single (0 : Fin 2) (1 : ℤ)) • q₀ =
      Submodule.mkQ _ (Localization.mk (1 : RationalBorelRing (⊥ : ClosedTorusSubgroup 2))
        ⟨borelEulerClassBot (Pi.single (1 : Fin 2) (1 : ℤ)), rankTwo_euler_mem_S₂ 1⟩)) :
    False := by
  let R₂ := RationalBorelRing (⊥ : ClosedTorusSubgroup 2)
  let S₂ := essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)
  let c₀ : R₂ := borelEulerClassBot (Pi.single 0 1)
  let c₁ : R₂ := borelEulerClassBot (Pi.single 1 1)
  have hc₁_S : c₁ ∈ S₂ := rankTwo_euler_mem_S₂ 1
  have hinj₂ : Function.Injective (algebraMap R₂ (Localization S₂)) := rankTwo_algebraMap_injective
  obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _ q₀
  induction u using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, s⟩
    have hmk : Localization.mk a s * algebraMap R₂ (Localization S₂) s.1 =
        algebraMap R₂ (Localization S₂) a := by
      rw [mul_comm, Localization.mk_eq_mk'_apply, IsLocalization.mk'_spec' (Localization S₂) a s]
    obtain ⟨b, hb⟩ : c₁ • Localization.mk a s ∈
        LinearMap.range (Algebra.linearMap R₂ (Localization S₂)) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul, hu, hc1_q0]
    have hba : c₁ * a = b * s.1 := by
      apply hinj₂
      have hb' : algebraMap R₂ (Localization S₂) b =
          algebraMap R₂ (Localization S₂) c₁ * Localization.mk a s := by
        simpa [← algebraMap_smul (Localization S₂) c₁] using hb
      have h1 := congrArg (· * algebraMap R₂ (Localization S₂) s.1) hb'
      rw [mul_assoc, hmk] at h1
      simpa [map_mul] using h1.symm
    obtain ⟨r, hr⟩ : c₀ • Localization.mk a s - Localization.mk 1 ⟨c₁, hc₁_S⟩ ∈
        LinearMap.range (Algebra.linearMap R₂ (Localization S₂)) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, hu,
        hc0_q0, sub_self]
    have hra : c₀ * c₁ * a - s.1 = r * (c₁ * s.1) := by
      apply hinj₂
      have hr' : algebraMap R₂ (Localization S₂) r =
          algebraMap R₂ (Localization S₂) c₀ * Localization.mk a s -
            Localization.mk 1 ⟨c₁, hc₁_S⟩ := by
        simpa [← algebraMap_smul (Localization S₂) c₀] using hr
      have hmul := congrArg (· * (algebraMap R₂ (Localization S₂) c₁ *
        algebraMap R₂ (Localization S₂) s.1)) hr'
      have hmk2 : Localization.mk 1 ⟨c₁, hc₁_S⟩ * algebraMap R₂ (Localization S₂) c₁ = 1 := by
        rw [mul_comm, Localization.mk_eq_mk'_apply,
          IsLocalization.mk'_spec' (Localization S₂) 1 ⟨c₁, hc₁_S⟩, map_one]
      have hlhs : (algebraMap R₂ (Localization S₂) c₀ * Localization.mk a s -
            Localization.mk 1 ⟨c₁, hc₁_S⟩) *
          (algebraMap R₂ (Localization S₂) c₁ * algebraMap R₂ (Localization S₂) s.1) =
          algebraMap R₂ (Localization S₂) (c₀ * c₁ * a - s.1) := by
        rw [sub_mul, mul_assoc, mul_left_comm (Localization.mk a s), hmk,
          ← mul_assoc (Localization.mk 1 ⟨c₁, hc₁_S⟩), hmk2, one_mul]
        simp [map_sub, map_mul]; ring
      rw [hlhs] at hmul
      simpa [map_mul] using hmul.symm
    have hs_ne : s.1 ≠ 0 := fun h0 ↦
      (multiplicativeEulerSet_essentialForK (⊤ : ClosedTorusSubgroup 2)).1 (h0 ▸ s.2)
    have hunit_eq : (c₀ * b - 1 - r * c₁) * s.1 = 0 := by
      calc (c₀ * b - 1 - r * c₁) * s.1
          = c₀ * (b * s.1) - s.1 - r * (c₁ * s.1) := by ring
        _ = c₀ * (c₁ * a) - s.1 - r * (c₁ * s.1) := by rw [hba]
        _ = (c₀ * c₁ * a - s.1) - r * (c₁ * s.1) := by ring
        _ = 0 := sub_eq_zero.mpr hra
    have hdomain : IsDomain R₂ := (rationalBorelRing_quotientTorus_polyRing ⊥).2.1
    have h1 : c₀ * b - 1 - r * c₁ = 0 := (mul_eq_zero.mp hunit_eq).resolve_right hs_ne
    have haug := congrArg rankTwoAugmentation h1
    simp only [map_sub, map_mul, map_one, map_zero, c₀, c₁, rankTwoAugmentation_euler_single 0,
      rankTwoAugmentation_euler_single 1, zero_mul, mul_zero, sub_zero, zero_sub, neg_eq_zero]
      at haug
    exact one_ne_zero haug

private abbrev RankTwoR := RationalBorelRing (⊥ : ClosedTorusSubgroup 2)

private abbrev RankTwoS := essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)

private abbrev RankTwoQ :=
  Localization RankTwoS ⧸ LinearMap.range (Algebra.linearMap RankTwoR (Localization RankTwoS))

private noncomputable def rankTwoRelMap :
    RingHom.ker rankTwoAugmentation.toRingHom →ₗ[RankTwoR] (RankTwoQ × RankTwoR) where
  toFun f := (rankTwoIdealMap f, -f.1)
  map_add' f g := Prod.ext (map_add rankTwoIdealMap f g) (by
    change -(f.1 + g.1) = -f.1 + -g.1; ring)
  map_smul' r f := Prod.ext (map_smul rankTwoIdealMap r f) (by
    change -(r * f.1) = r * -f.1; ring)

private noncomputable abbrev rankTwoRelSub : Submodule RankTwoR (RankTwoQ × RankTwoR) :=
  LinearMap.range rankTwoRelMap

private abbrev RankTwoExtMod := (RankTwoQ × RankTwoR) ⧸ rankTwoRelSub

private theorem rankTwoExtMod_torsion :
    ∀ e : RankTwoExtMod, ∃ s ∈ RankTwoS, s • e = 0 := by
  let c₀ : RankTwoR := borelEulerClassBot (Pi.single 0 1)
  have hc₀_S : c₀ ∈ RankTwoS := rankTwo_euler_mem_S₂ 0
  intro e
  obtain ⟨⟨q, r⟩, rfl⟩ := Submodule.mkQ_surjective rankTwoRelSub e
  have hcr : c₀ * r ∈ RingHom.ker rankTwoAugmentation.toRingHom := by
    change rankTwoAugmentation (c₀ * r) = 0
    rw [map_mul, rankTwoAugmentation_euler_single 0, zero_mul]
  obtain ⟨s, hsS, hsq⟩ := rankTwo_quot_torsion (c₀ • q + rankTwoIdealMap ⟨c₀ * r, hcr⟩)
  refine ⟨s * c₀, RankTwoS.mul_mem hsS hc₀_S, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨(-s) • ⟨c₀ * r, hcr⟩, Prod.ext ?_ ?_⟩
  · change rankTwoIdealMap ((-s) • ⟨c₀ * r, hcr⟩) = (s * c₀) • q
    rw [map_smul, neg_smul, mul_smul]
    have h1 : s • (c₀ • q) + s • rankTwoIdealMap ⟨c₀ * r, hcr⟩ = 0 := by
      simpa [smul_add] using hsq
    exact (eq_neg_of_add_eq_zero_left h1).symm
  · change -((-s) * (c₀ * r)) = (s * c₀) * r
    ring

private noncomputable def rankTwoExtInl : RankTwoQ →ₗ[RankTwoR] RankTwoExtMod :=
  (Submodule.mkQ rankTwoRelSub).comp (LinearMap.inl RankTwoR RankTwoQ RankTwoR)

private noncomputable def rankTwoExtProj :
    RankTwoExtMod →ₗ[RankTwoR] rankTwoSkyscraper.borelMod :=
  Submodule.liftQ rankTwoRelSub
    { toFun := fun qr ↦ rankTwoAugmentation qr.2
      map_add' := fun _ _ ↦ map_add rankTwoAugmentation _ _
      map_smul' := fun r qr ↦ by
        change rankTwoAugmentation (r * qr.2) = rankTwoAugmentation r * rankTwoAugmentation qr.2
        exact map_mul rankTwoAugmentation r qr.2 }
    (by
      rintro _ ⟨f, rfl⟩
      change rankTwoAugmentation (-f.1) = 0
      have hf : rankTwoAugmentation f.1 = 0 := f.2
      rw [map_neg, hf, neg_zero])

private theorem rankTwoExtInl_injective : Function.Injective rankTwoExtInl := by
  intro q₁ q₂ h
  have h0 : Submodule.mkQ rankTwoRelSub (q₁ - q₂, (0 : RankTwoR)) = 0 := by
    rw [show (q₁ - q₂, (0 : RankTwoR)) = (q₁, 0) - (q₂, 0) from Prod.ext rfl (sub_self 0).symm,
      map_sub, sub_eq_zero]
    exact h
  obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
  have hf2 : f.1 = 0 := neg_eq_zero.mp (congrArg Prod.snd hf)
  have hfsub : f = 0 := Subtype.ext hf2
  have hf1 : q₁ - q₂ = 0 := by
    have := congrArg Prod.fst hf
    rw [hfsub, map_zero] at this
    exact this.symm
  exact sub_eq_zero.mp hf1

private theorem rankTwoExtProj_surjective :
    Function.Surjective rankTwoExtProj := fun q ↦
  ⟨Submodule.mkQ rankTwoRelSub (0, algebraMap ℚ RankTwoR q), by
    change rankTwoAugmentation (algebraMap ℚ RankTwoR q) = q
    exact AlgHom.commutes rankTwoAugmentation q⟩

private theorem rankTwoExt_exact :
    ∀ e : RankTwoExtMod, rankTwoExtProj e = 0 → e ∈ LinearMap.range rankTwoExtInl := by
  intro e he
  obtain ⟨⟨q, r⟩, rfl⟩ := Submodule.mkQ_surjective rankTwoRelSub e
  have hr : r ∈ RingHom.ker rankTwoAugmentation.toRingHom := he
  refine ⟨q + rankTwoIdealMap ⟨r, hr⟩, ?_⟩
  change Submodule.mkQ rankTwoRelSub (q + rankTwoIdealMap ⟨r, hr⟩, 0) =
    Submodule.mkQ rankTwoRelSub (q, r)
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨⟨r, hr⟩, Prod.ext ?_ ?_⟩
  · change rankTwoIdealMap ⟨r, hr⟩ = q + rankTwoIdealMap ⟨r, hr⟩ - q; abel
  · change -r = 0 - r; abel

private theorem rankTwoExt_eGen_c1 :
    borelEulerClassBot (Pi.single (1 : Fin 2) (1 : ℤ)) •
      Submodule.mkQ rankTwoRelSub ((0 : RankTwoQ), (1 : RankTwoR)) = 0 := by
  let c₁ : RankTwoR := borelEulerClassBot (Pi.single 1 1)
  have hsm : c₁ • Submodule.mkQ rankTwoRelSub ((0 : RankTwoQ), (1 : RankTwoR)) =
      Submodule.mkQ rankTwoRelSub ((0 : RankTwoQ), c₁) := by
    rw [← map_smul]; congr 1; exact Prod.ext (smul_zero c₁) (mul_one c₁)
  rw [hsm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨-⟨c₁, rankTwoAugmentation_euler_single 1⟩, Prod.ext ?_ ?_⟩
  · change rankTwoIdealMap (-⟨c₁, rankTwoAugmentation_euler_single 1⟩) = (0 : RankTwoQ)
    rw [map_neg, rankTwoIdealMap_c1, neg_zero]
  · change -(-c₁) = c₁; exact neg_neg c₁

private theorem rankTwoExt_eGen_c0 :
    borelEulerClassBot (Pi.single (0 : Fin 2) (1 : ℤ)) •
      Submodule.mkQ rankTwoRelSub ((0 : RankTwoQ), (1 : RankTwoR)) =
      rankTwoExtInl (Submodule.mkQ _ (Localization.mk (1 : RankTwoR)
        ⟨borelEulerClassBot (Pi.single 1 1), rankTwo_euler_mem_S₂ 1⟩)) := by
  let c₀ : RankTwoR := borelEulerClassBot (Pi.single 0 1)
  have hsm : c₀ • Submodule.mkQ rankTwoRelSub ((0 : RankTwoQ), (1 : RankTwoR)) =
      Submodule.mkQ rankTwoRelSub ((0 : RankTwoQ), c₀) := by
    rw [← map_smul]; congr 1; exact Prod.ext (smul_zero c₀) (mul_one c₀)
  rw [hsm]
  change Submodule.mkQ rankTwoRelSub ((0 : RankTwoQ), c₀) =
    Submodule.mkQ rankTwoRelSub (Submodule.mkQ _ (Localization.mk 1
      ⟨borelEulerClassBot (Pi.single 1 1), rankTwo_euler_mem_S₂ 1⟩), (0 : RankTwoR))
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨-⟨c₀, rankTwoAugmentation_euler_single 0⟩, Prod.ext ?_ ?_⟩
  · change rankTwoIdealMap (-⟨c₀, rankTwoAugmentation_euler_single 0⟩) =
      (0 : RankTwoQ) - Submodule.mkQ _ (Localization.mk 1
        ⟨borelEulerClassBot (Pi.single 1 1), rankTwo_euler_mem_S₂ 1⟩)
    rw [map_neg, rankTwoIdealMap_c0, zero_sub]
  · change -(-c₀) = c₀ - 0; rw [neg_neg, sub_zero]

private theorem rankTwo_ext1_skyscraper_nontrivial :
    Nontrivial (Abelian.Ext.{1} rankTwoSkyscraper
      (eulerSplicedTorsion RankTwoR RankTwoS RankTwoQ rankTwo_quot_torsion) 1) := by
  let tQ₂ : BorelEulerSplicedModule 2 :=
    eulerSplicedTorsion RankTwoR RankTwoS RankTwoQ rankTwo_quot_torsion
  let tE₂ : BorelEulerSplicedModule 2 :=
    eulerSplicedTorsion RankTwoR RankTwoS RankTwoExtMod rankTwoExtMod_torsion
  let SC_ext : ShortComplex (BorelEulerSplicedModule 2) :=
    ShortComplex.mk (X₁ := tQ₂) (X₂ := tE₂) (X₃ := rankTwoSkyscraper)
      { borelHom := rankTwoExtInl, geomHom := 0, comm := fun _ ↦ rfl }
      { borelHom := rankTwoExtProj, geomHom := 0, comm := fun _ ↦ rfl }
      (eulerSplicedHom_ext
        (LinearMap.ext fun q ↦ by change rankTwoAugmentation 0 = 0; exact map_zero _)
        (LinearMap.ext fun _ ↦ rfl))
  have hSC_ext : SC_ext.ShortExact :=
    eulerSpliced_shortExact SC_ext rankTwoExtInl_injective
      (fun a b _ ↦ Subsingleton.elim (α := PUnit) a b)
      rankTwoExtProj_surjective (fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩)
      rankTwoExt_exact (fun v _ ↦ ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩)
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  have hzero : ∀ x : Abelian.Ext.{1} rankTwoSkyscraper tQ₂ 1, x = 0 := fun x ↦
    Subsingleton.elim x 0
  obtain ⟨ρ, hρ⟩ := hSC_ext.exists_f_comp_eq_of_ext_eq_zero hzero (𝟙 tQ₂)
  let ρB : RankTwoExtMod →ₗ[RankTwoR] RankTwoQ := ρ.borelHom
  have hρ_ι : ∀ q : RankTwoQ, ρB (rankTwoExtInl q) = q := fun q ↦
    LinearMap.congr_fun (congrArg EulerSplicedHom.borelHom hρ) q
  let eGen : RankTwoExtMod := Submodule.mkQ rankTwoRelSub ((0 : RankTwoQ), (1 : RankTwoR))
  have h1 : borelEulerClassBot (Pi.single (1 : Fin 2) (1 : ℤ)) • ρB eGen = 0 :=
    (map_smul ρB _ eGen).symm.trans ((congrArg ρB rankTwoExt_eGen_c1).trans (map_zero ρB))
  have h0 : borelEulerClassBot (Pi.single (0 : Fin 2) (1 : ℤ)) • ρB eGen =
      Submodule.mkQ _ (Localization.mk (1 : RankTwoR)
        ⟨borelEulerClassBot (Pi.single 1 1), rankTwo_euler_mem_S₂ 1⟩) :=
    (map_smul ρB _ eGen).symm.trans ((congrArg ρB rankTwoExt_eGen_c0).trans (hρ_ι _))
  exact rankTwo_no_torsion_lift (ρB eGen) h1 h0

/-- **Rank-`2` polynomial Borel Euler-spliced sphere collapse**:
For `T²`, the two-stratum polynomial Borel Euler-spliced category `BorelEulerSplicedModule 2` has
exact global injective dimension `2` realized by the sphere object `S⁰`:
1. `injectiveDimension S⁰ = 2` and `globalHomologicalDim (BorelEulerSplicedModule 2) = 2`;
2. `Ext⁰(S⁰, S⁰) ≃+ ℚ`, `Ext¹(S⁰, S⁰)` is nontrivial, and `Ext²(ℚ, S⁰)` is nontrivial;
3. all higher `Ext^s(X, Y)` vanish for `s ≥ 3` (`3`-line `Ext`-vanishing collapse). -/
theorem rankTwoBorelEulerSplicedSphere_adamsCollapse :
    injectiveDimension (borelEulerSplicedSphere 2) = 2 ∧
    globalHomologicalDim (BorelEulerSplicedModule 2) = 2 ∧
    Nonempty (Abelian.Ext.{1} (borelEulerSplicedSphere 2) (borelEulerSplicedSphere 2) 0 ≃+ ℚ) ∧
    Nontrivial (Abelian.Ext.{1} (borelEulerSplicedSphere 2) (borelEulerSplicedSphere 2) 1) ∧
    Nontrivial (Abelian.Ext.{1} rankTwoSkyscraper (borelEulerSplicedSphere 2) 2) ∧
    (∀ (s : ℕ), 3 ≤ s → ∀ (X Y : BorelEulerSplicedModule 2),
      Subsingleton (Abelian.Ext.{1} X Y s)) := by
  let R₂ := RationalBorelRing (⊥ : ClosedTorusSubgroup 2)
  let S₂ := essentialEulerSubmonoid (⊤ : ClosedTorusSubgroup 2)
  have hinj₂ : Function.Injective (algebraMap R₂ (Localization S₂)) := rankTwo_algebraMap_injective
  have e0 : Abelian.Ext.{1} (borelEulerSplicedSphere 2) (borelEulerSplicedSphere 2) 0 ≃+ ℚ :=
    Abelian.Ext.addEquiv₀.trans (eulerSplicedSphereEndEquiv R₂ S₂ hinj₂)
  let Q₂ := Localization S₂ ⧸ LinearMap.range (Algebra.linearMap R₂ (Localization S₂))
  have e1 : Abelian.Ext.{1} (borelEulerSplicedSphere 2) (borelEulerSplicedSphere 2) 1 ≃+ Q₂ :=
    eulerSplicedSphereExt1Equiv R₂ S₂ hinj₂
  let c₀ : R₂ := borelEulerClassBot (Pi.single 0 1)
  have hc₀_S : c₀ ∈ S₂ := rankTwo_euler_mem_S₂ 0
  have hQ₂_nt : Nontrivial Q₂ := by
    let u : Localization S₂ := Localization.mk 1 ⟨c₀, hc₀_S⟩
    have hu : u ∉ LinearMap.range (Algebra.linearMap R₂ (Localization S₂)) := by
      rintro ⟨r, hr⟩
      have h1 : algebraMap R₂ (Localization S₂) (c₀ * r) = 1 := by
        rw [map_mul, show algebraMap R₂ (Localization S₂) r = u from hr,
          show u = IsLocalization.mk' (Localization S₂) 1 ⟨c₀, hc₀_S⟩ from
            Localization.mk_eq_mk'_apply 1 ⟨c₀, hc₀_S⟩,
          IsLocalization.mk'_spec' (Localization S₂) 1 ⟨c₀, hc₀_S⟩, map_one]
      have h2 : c₀ * r = 1 := hinj₂ (by simpa [map_one] using h1)
      have h3 := congrArg rankTwoAugmentation h2
      rw [map_mul, map_one, rankTwoAugmentation_euler_single 0, zero_mul] at h3
      exact zero_ne_one h3
    exact ⟨⟨Submodule.Quotient.mk u, 0, fun h0 ↦ hu ((Submodule.Quotient.mk_eq_zero _).mp h0)⟩⟩
  have hnt1 :
      Nontrivial (Abelian.Ext.{1} (borelEulerSplicedSphere 2) (borelEulerSplicedSphere 2) 1) :=
    e1.symm.injective.nontrivial
  let tQ₂ : BorelEulerSplicedModule 2 := eulerSplicedTorsion R₂ S₂ Q₂ rankTwo_quot_torsion
  have hExt1_nt : Nontrivial (Abelian.Ext.{1} rankTwoSkyscraper tQ₂ 1) :=
    rankTwo_ext1_skyscraper_nontrivial
  -- Transport `Ext¹(rankTwoSkyscraper, tQ₂) ≃ Ext²(rankTwoSkyscraper, S⁰)` via
  -- `0 → S⁰ → f(ℚ) → tQ₂ → 0`.
  let fQ₂ := eulerSplicedFreeInj R₂ S₂ (ULift.{0} ℚ)
  let ridR₂ : (Localization S₂ ⊗[ℚ] ULift.{0} ℚ) →ₗ[R₂] Localization S₂ :=
    { toFun := sphereRidEquiv R₂ S₂
      map_add' := map_add (sphereRidEquiv R₂ S₂)
      map_smul' := fun r x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul t q =>
          change sphereRidEquiv R₂ S₂ ((r • t) ⊗ₜ[ℚ] q) =
            r • sphereRidEquiv R₂ S₂ (t ⊗ₜ[ℚ] q)
          rw [sphereRidEquiv_tmul, sphereRidEquiv_tmul, smul_comm]
        | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb] }
  let SC_sph : ShortComplex (BorelEulerSplicedModule 2) :=
    ShortComplex.mk (X₁ := borelEulerSplicedSphere 2) (X₂ := fQ₂) (X₃ := tQ₂)
      { borelHom := sphereSplicingMap R₂ S₂, geomHom := LinearMap.id
        comm := fun _ ↦ by
          change sphereSplicingMap R₂ S₂ _ =
            LinearMap.lTensor (Localization S₂) LinearMap.id (sphereSplicingMap R₂ S₂ _)
          simp }
      { borelHom := (Submodule.mkQ _).comp ridR₂
        geomHom := 0
        comm := fun y ↦ by
          change (0 : Localization S₂ ⊗[ℚ] PUnit.{1}) =
            LinearMap.lTensor (Localization S₂) (0 : ULift.{0} ℚ →ₗ[ℚ] PUnit.{1}) y
          induction y using TensorProduct.inductionOn with
          | tmul _ _ => simp
          | add _ _ _ _ => simp }
      (eulerSplicedHom_ext
        (LinearMap.ext fun (r : R₂) ↦ by
          change Submodule.mkQ _ (sphereRidEquiv R₂ S₂
            (algebraMap R₂ (Localization S₂) r ⊗ₜ[ℚ] ULift.up (1 : ℚ))) = 0
          rw [sphereRidEquiv_tmul, one_smul, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨r, rfl⟩)
        (LinearMap.ext fun _ ↦ rfl))
  have hSC_sph : SC_sph.ShortExact := by
    refine eulerSpliced_shortExact SC_sph ?_ Function.injective_id ?_
      (fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit.{1}) _ _⟩) ?_ (fun v _ ↦ ⟨v, rfl⟩)
    · intro (r₁ : R₂) (r₂ : R₂) h
      change sphereSplicingMap R₂ S₂ r₁ = sphereSplicingMap R₂ S₂ r₂ at h
      have := congrArg (sphereRidEquiv R₂ S₂) h
      simp only [sphereSplicingMap_apply, sphereRidEquiv_tmul, one_smul] at this
      exact hinj₂ this
    · exact (Submodule.mkQ_surjective _).comp (sphereRidEquiv R₂ S₂).surjective
    · intro y hy
      obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
      have hr' : algebraMap R₂ (Localization S₂) r = sphereRidEquiv R₂ S₂ y := hr
      refine ⟨r, (sphereRidEquiv R₂ S₂).injective ?_⟩
      change sphereRidEquiv R₂ S₂ (sphereSplicingMap R₂ S₂ r) = sphereRidEquiv R₂ S₂ y
      simpa [sphereSplicingMap_apply, sphereRidEquiv_tmul] using hr'
  have hfQ₂_inj : Injective fQ₂ := eulerSplicedFreeInj_injective R₂ S₂ (ULift.{0} ℚ)
  have hbij2 : Function.Bijective
      (hSC_sph.extClass.postcomp rankTwoSkyscraper (rfl : 0 + 1 + 1 = 2)) :=
    hSC_sph.extClass_postcomp_bijective rankTwoSkyscraper (rfl : 0 + 1 + 1 = 2)
      (HasInjectiveDimensionLT.subsingleton (X := fQ₂) (n := 1) 1 le_rfl rankTwoSkyscraper)
      (HasInjectiveDimensionLT.subsingleton (X := fQ₂) (n := 1) 2 (by omega) rankTwoSkyscraper)
  have hnt2 : Nontrivial (Abelian.Ext.{1} rankTwoSkyscraper (borelEulerSplicedSphere 2) 2) :=
    hbij2.1.nontrivial
  have hle2 := borelEulerSpliced_injectiveDim_le_rank 2
  have hnotLT2 : ¬ HasInjectiveDimensionLT (borelEulerSplicedSphere 2) 2 := fun h ↦
    not_subsingleton_iff_nontrivial.mpr hnt2
      (HasInjectiveDimensionLT.subsingleton (X := borelEulerSplicedSphere 2) (n := 2) 2 le_rfl
        rankTwoSkyscraper)
  have hnotGlLT2 : ¬ HasGlobalHomologicalDimLT (BorelEulerSplicedModule 2) 2 := fun h ↦
    hnotLT2 ((hasGlobalHomologicalDimLT_iff_forall_hasInjectiveDimensionLT).mp h
      (borelEulerSplicedSphere 2))
  have hS0Eq2 : injectiveDimension (borelEulerSplicedSphere 2) = 2 :=
    le_antisymm
      ((injectiveDimension_le_iff _ 2).mpr
        ((hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE).mp hle2.1 _))
      ((injectiveDimension_ge_iff (borelEulerSplicedSphere 2) 2).mpr hnotLT2)
  have hglEq2 : globalHomologicalDim (BorelEulerSplicedModule 2) = 2 :=
    (globalHomologicalDim_eq_natCast_iff (C := BorelEulerSplicedModule 2)).mpr ⟨hle2.1, hnotGlLT2⟩
  exact ⟨hS0Eq2, hglEq2, ⟨e0⟩, hnt1, hnt2, fun s hs X Y ↦ hle2.2.2 s hs X Y⟩

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus

