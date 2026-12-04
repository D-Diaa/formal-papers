module

public import PaperLib.NumberTheory.AlgebraicKTheory.CorestrictionNormTransfer
public import PaperLib.NumberTheory.AlgebraicKTheory.LodayTwistPairing
public import PaperLib.NumberTheory.AlgebraicKTheory.SubgroupRestrictionMap

import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Galois Descent, Shapiro Degree-Two Corestriction, and Cup-Product Projection Formulas

This module unifies subgroup restriction, normal-subgroup Galois conjugation, and coset-transversal
corestriction on graded Tate-twisted group cohomology, and constructs degree-two Shapiro
corestriction $\mathrm{cor}^2_T : H^2(H, R(k)) \to_R H^2(G, R(k))$ together with both
Soulé--Dwyer--Friedlander Frobenius reciprocity projection formulas for $H^1 \times H^1 \to H^2$,
following C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
Invent. Math. **55** (1979), 251--295, and W. G. Dwyer and E. M. Friedlander, *Algebraic and étale
$K$-theory*, Trans. Amer. Math. Soc. **292** (1985), 247--280.

## Main declarations

1. **Character Congruence, Restriction Tower Functoriality, and Prime-to-$p$ Galois Descent**:
   * `twistAct_congr_char`, `congrCharH1`, `congrCharH2`, and `congrCharH2_cupH1H1`: canonical
     $R$-linear cohomology equivalences along pointwise character equalities, intertwining the
     graded cup product `cupH1H1`.
   * `twistedModuleOfTate`, `twistH1EquivFirstCohomology`, `resH1_tower_comp`,
     `conjActH1_resH1_eq`, `galoisInvariantTwistH1`, and `twistH1GaloisDescentEquiv`: contravariant
     subgroup-tower composition for $K \le H \le G$, conjugation invariance, and Soulé's
     prime-to-$p$ Galois descent isomorphism onto $G/H$-invariant classes.
2. **Coset-Transversal Corestriction, Mackey Galois Norm, and Prime-to-$p$ Splitting**:
   * `toFiniteCosetTransversal`, `linearActionOfTate`, and `twistH1EquivCohomologyH1`: canonical
     equivalence intertwining coset-transversal corestriction.
   * `corH1_indep_transversal`, `resH1_corH1_eq_sum_conjActH1`, `twistH1SplittingEquivZModPow`, and
     `twistH1GaloisFixedEquivOfTransversal`: universal transversal independence, normal-subgroup
     Mackey conjugation sum, and prime-to-$p$ direct-sum splitting.
3. **Degree-Two Restriction, Shapiro Corestriction, and Cup Projection Formulas**:
   * `resTwoCocycle`, `resH2`, `resH2_cupH1H1`, `corTwoCocycle`, `corTwoCocycle_coboundaryOne`,
     `corH2`, and `corH2_resH2`: restriction and Shapiro coset-transversal corestriction on $H^2$
     satisfying the index degree identity $\mathrm{cor}^2_T \circ \mathrm{res}^2 = |\iota| \cdot 1$.
   * `corH2_cupH1H1_resH1_left` and `corH2_cupH1H1_resH1_right`: left and right
     Soulé--Dwyer--Friedlander projection formulas in $H^2(G, R(i + j))$.
4. **Concrete $p = 3$ and $p = 5$ Cyclotomic Evaluations and Sharpness Counterexamples**:
   * `concrete_projection_and_descent_mod9_mod25`, `normalBasis_not_mem_range_resH1`,
     `sharpness_corH2_cup_not_multiplicative_without_res`, and
     `sharpness_wild_index_resH1_not_injective`: explicit non-trivial $3$-adic and $5$-adic
     descent and projection witnesses, refutation of naive corestriction multiplicativity
     $\mathrm{cor}^2(x \cup y) \neq \mathrm{cor}^1(x) \cup \mathrm{cor}^1(y)$ outside
     $\mathrm{im}(\mathrm{res}^1)$, and failure of restriction injectivity when $p \mid [G : H]$.
-/

@[expose] public section

namespace NumberTheory.AlgebraicKTheory.TransferCupFormula

open scoped BigOperators CorestrictionNormTransfer LodayTwistPairing SubgroupRestrictionMap
open NumberTheory.AlgebraicKTheory

/-! ### Section 1: Character Congruence, Restriction Functoriality, and Prime-to-$p$ Descent -/

section RestrictionAndGaloisDescent

/-- Pointwise equality of character values implies identical Tate-twisted actions at every integer
weight `k : ℤ`. -/
theorem twistAct_congr_char {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (k : ℤ) (g : G) (x : R) :
    LodayTwistPairing.twistAct χ₁ k g x = LodayTwistPairing.twistAct χ₂ k g x := by
  have hu : χ₁.unitHom g = χ₂.unitHom g := Units.ext (h g)
  change ((χ₁.unitHom g ^ k : Rˣ) : R) * x = ((χ₂.unitHom g ^ k : Rˣ) : R) * x
  rw [hu]

/-- Canonical `R`-linear equivalence of `1`-cocycles along a pointwise character equality `h`. -/
def congrCharOneCocycle {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (i : ℤ) :
    LodayTwistPairing.TwistOneCocycle χ₁ i ≃ₗ[R] LodayTwistPairing.TwistOneCocycle χ₂ i where
  toFun c := ⟨c.1, fun g₁ g₂ ↦ by rw [c.2 g₁ g₂, twistAct_congr_char h]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨c.1, fun g₁ g₂ ↦ by rw [c.2 g₁ g₂, ← twistAct_congr_char h]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[scoped simp]
theorem congrCharOneCocycle_val_apply {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (i : ℤ)
    (c : LodayTwistPairing.TwistOneCocycle χ₁ i) (g : G) :
    (congrCharOneCocycle h i c).1 g = c.1 g := rfl

/-- Canonical `R`-linear isomorphism on `TwistH1` induced by a pointwise character equality `h`. -/
def congrCharH1 {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (i : ℤ) :
    LodayTwistPairing.TwistH1 χ₁ i ≃ₗ[R] LodayTwistPairing.TwistH1 χ₂ i :=
  Submodule.Quotient.equiv
    (LodayTwistPairing.twistOneCoboundarySubmodule χ₁ i)
    (LodayTwistPairing.twistOneCoboundarySubmodule χ₂ i)
    (congrCharOneCocycle h i)
    (by
      ext c
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨c₀, ⟨a, rfl⟩, rfl⟩
        refine ⟨a, Subtype.ext (funext fun g ↦ ?_)⟩
        change LodayTwistPairing.twistAct χ₂ i g a - a = LodayTwistPairing.twistAct χ₁ i g a - a
        rw [twistAct_congr_char h]
      · rintro ⟨a, ha⟩
        refine ⟨LodayTwistPairing.coboundaryZero χ₁ i a, ⟨a, rfl⟩, ?_⟩
        rw [← ha]
        ext g
        change LodayTwistPairing.twistAct χ₁ i g a - a = LodayTwistPairing.twistAct χ₂ i g a - a
        rw [twistAct_congr_char h])

@[scoped simp]
theorem congrCharH1_mk {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (i : ℤ)
    (c : LodayTwistPairing.TwistOneCocycle χ₁ i) :
    congrCharH1 h i (LodayTwistPairing.mkTwistH1 χ₁ i c) =
      LodayTwistPairing.mkTwistH1 χ₂ i (congrCharOneCocycle h i c) := rfl

@[scoped simp]
theorem congrCharH1_congrCharH1 {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ χ₃ : LodayTwistPairing.TateTwistCharacter G R}
    (h₁₂ : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R))
    (h₂₃ : ∀ g : G, (χ₂.unitHom g : R) = (χ₃.unitHom g : R)) (i : ℤ)
    (x : LodayTwistPairing.TwistH1 χ₁ i) :
    congrCharH1 h₂₃ i (congrCharH1 h₁₂ i x) =
      congrCharH1 (fun g ↦ (h₁₂ g).trans (h₂₃ g)) i x :=
  Submodule.Quotient.induction_on _ x fun _ ↦ rfl

@[scoped simp]
theorem congrCharH1_refl {G R : Type*} [Group G] [CommRing R]
    {χ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ.unitHom g : R) = (χ.unitHom g : R)) (i : ℤ)
    (x : LodayTwistPairing.TwistH1 χ i) :
    congrCharH1 h i x = x :=
  Submodule.Quotient.induction_on _ x fun _ ↦ rfl

/-- Canonical `R`-linear equivalence of `2`-cocycles along a pointwise character equality `h`. -/
def congrCharTwoCocycle {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (k : ℤ) :
    LodayTwistPairing.TwistTwoCocycle χ₁ k ≃ₗ[R] LodayTwistPairing.TwistTwoCocycle χ₂ k where
  toFun f :=
    ⟨f.1, fun g₁ g₂ g₃ ↦ by
      rw [← twistAct_congr_char h k g₁]
      exact f.2 g₁ g₂ g₃⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨f.1, fun g₁ g₂ g₃ ↦ by
      rw [twistAct_congr_char h k g₁]
      exact f.2 g₁ g₂ g₃⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[scoped simp]
theorem congrCharTwoCocycle_val_apply {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (k : ℤ)
    (f : LodayTwistPairing.TwistTwoCocycle χ₁ k) (p : G × G) :
    (congrCharTwoCocycle h k f).1 p = f.1 p := rfl

/-- Canonical `R`-linear isomorphism on `TwistH2` induced by a pointwise character equality `h`. -/
def congrCharH2 {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (k : ℤ) :
    LodayTwistPairing.TwistH2 χ₁ k ≃ₗ[R] LodayTwistPairing.TwistH2 χ₂ k :=
  Submodule.Quotient.equiv
    (LodayTwistPairing.twistTwoCoboundarySubmodule χ₁ k)
    (LodayTwistPairing.twistTwoCoboundarySubmodule χ₂ k)
    (congrCharTwoCocycle h k)
    (by
      ext f
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨f₀, ⟨b, rfl⟩, rfl⟩
        refine ⟨b, Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_)⟩
        change LodayTwistPairing.twistAct χ₂ k g₁ (b g₂) - b (g₁ * g₂) + b g₁ =
          LodayTwistPairing.twistAct χ₁ k g₁ (b g₂) - b (g₁ * g₂) + b g₁
        rw [twistAct_congr_char h]
      · rintro ⟨b, hb⟩
        refine ⟨LodayTwistPairing.coboundaryOne χ₁ k b, ⟨b, rfl⟩, ?_⟩
        rw [← hb]
        ext ⟨g₁, g₂⟩
        change LodayTwistPairing.twistAct χ₁ k g₁ (b g₂) - b (g₁ * g₂) + b g₁ =
          LodayTwistPairing.twistAct χ₂ k g₁ (b g₂) - b (g₁ * g₂) + b g₁
        rw [twistAct_congr_char h])

@[scoped simp]
theorem congrCharH2_mk {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (k : ℤ)
    (f : LodayTwistPairing.TwistTwoCocycle χ₁ k) :
    congrCharH2 h k (LodayTwistPairing.mkTwistH2 χ₁ k f) =
      LodayTwistPairing.mkTwistH2 χ₂ k (congrCharTwoCocycle h k f) := rfl

/-- `congrCharH1` and `congrCharH2` intertwine the cup product `LodayTwistPairing.cupH1H1`. -/
theorem congrCharH2_cupH1H1 {G R : Type*} [Group G] [CommRing R]
    {χ₁ χ₂ : LodayTwistPairing.TateTwistCharacter G R}
    (h : ∀ g : G, (χ₁.unitHom g : R) = (χ₂.unitHom g : R)) (i j : ℤ)
    (x : LodayTwistPairing.TwistH1 χ₁ i) (y : LodayTwistPairing.TwistH1 χ₁ j) :
    congrCharH2 h (i + j) (LodayTwistPairing.cupH1H1 χ₁ i j x y) =
      LodayTwistPairing.cupH1H1 χ₂ i j (congrCharH1 h i x) (congrCharH1 h j y) := by
  refine Submodule.Quotient.induction_on _ x fun c₁ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun c₂ ↦ ?_
  change congrCharH2 h (i + j)
      (LodayTwistPairing.cupH1H1 χ₁ i j (LodayTwistPairing.mkTwistH1 χ₁ i c₁)
        (LodayTwistPairing.mkTwistH1 χ₁ j c₂)) =
    LodayTwistPairing.cupH1H1 χ₂ i j
      (congrCharH1 h i (LodayTwistPairing.mkTwistH1 χ₁ i c₁))
      (congrCharH1 h j (LodayTwistPairing.mkTwistH1 χ₁ j c₂))
  rw [LodayTwistPairing.cupH1H1_mk, congrCharH2_mk, congrCharH1_mk, congrCharH1_mk,
    LodayTwistPairing.cupH1H1_mk]
  refine congrArg (LodayTwistPairing.mkTwistH2 χ₂ (i + j))
    (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
  rw [congrCharTwoCocycle_val_apply, LodayTwistPairing.cupOneOne_val_apply,
    LodayTwistPairing.cupOneOne_val_apply, congrCharOneCocycle_val_apply,
    congrCharOneCocycle_val_apply, twistAct_congr_char h]

/-- Canonical `SubgroupRestrictionMap.TwistedGroupModule` attached to a `TateTwistCharacter` `χ`
and integer Tate weight `i : ℤ`. -/
def twistedModuleOfTate {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (i : ℤ) :
    SubgroupRestrictionMap.TwistedGroupModule R G R where
  act :=
    { toFun := fun g ↦
        { toFun := fun x ↦ LodayTwistPairing.twistAct χ i g x
          map_add' := fun x y ↦ LodayTwistPairing.twistAct_add χ i g x y
          map_smul' := fun r x ↦ LodayTwistPairing.twistAct_smul χ i g r x }
      map_one' := LinearMap.ext fun x ↦ LodayTwistPairing.twistAct_one_group χ i x
      map_mul' := fun g₁ g₂ ↦
        LinearMap.ext fun x ↦ LodayTwistPairing.twistAct_mul_group χ i g₁ g₂ x }

@[scoped simp]
theorem twistedModuleOfTate_act {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (i : ℤ) (g : G) (x : R) :
    (twistedModuleOfTate χ i).act g x = LodayTwistPairing.twistAct χ i g x := rfl

/-- Canonical `R`-linear isomorphism between `LodayTwistPairing.TwistH1 χ i` and
`SubgroupRestrictionMap.FirstCohomology (twistedModuleOfTate χ i)`. -/
def twistH1EquivFirstCohomology {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (i : ℤ) :
    LodayTwistPairing.TwistH1 χ i ≃ₗ[R]
      SubgroupRestrictionMap.FirstCohomology (twistedModuleOfTate χ i) :=
  Submodule.Quotient.equiv
    (LodayTwistPairing.twistOneCoboundarySubmodule χ i)
    (SubgroupRestrictionMap.coboundaryInCocycle (twistedModuleOfTate χ i))
    { toFun := fun c ↦ ⟨c.1, c.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨c.1, c.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (by
      ext c
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨c₀, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, ha⟩
        refine ⟨LodayTwistPairing.coboundaryZero χ i a, ⟨a, rfl⟩, ?_⟩
        ext g
        exact congrFun ha g)

/-- Restricted-subgroup `R`-linear isomorphism between `TwistH1 (χ.restrict H) i` and
`FirstCohomology (SubgroupRestrictionMap.restrict H (twistedModuleOfTate χ i))`. -/
def twistRestrictEquivFirstCohomology {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) (i : ℤ) :
    LodayTwistPairing.TwistH1 (χ.restrict H) i ≃ₗ[R]
      SubgroupRestrictionMap.FirstCohomology
        (SubgroupRestrictionMap.restrict H (twistedModuleOfTate χ i)) :=
  twistH1EquivFirstCohomology (χ.restrict H) i

/-- `twistH1EquivFirstCohomology` intertwines `LodayTwistPairing.resH1` with
`SubgroupRestrictionMap.resH1`. -/
theorem twistH1EquivFirstCohomology_resH1 {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) (i : ℤ)
    (x : LodayTwistPairing.TwistH1 χ i) :
    twistRestrictEquivFirstCohomology χ H i (LodayTwistPairing.resH1 χ H i x) =
      SubgroupRestrictionMap.resH1 H.subtype (twistedModuleOfTate χ i)
        (twistH1EquivFirstCohomology χ i x) :=
  Submodule.Quotient.induction_on _ x fun _ ↦ rfl

/-- `twistRestrictEquivFirstCohomology` intertwines `LodayTwistPairing.conjActH1` with
`SubgroupRestrictionMap.conjH1` on any normal subgroup `H ◁ G`. -/
theorem twistH1EquivFirstCohomology_conjActH1 {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) [H.Normal] (i : ℤ) (g : G)
    (y : LodayTwistPairing.TwistH1 (χ.restrict H) i) :
    twistRestrictEquivFirstCohomology χ H i (LodayTwistPairing.conjActH1 χ H i g y) =
      SubgroupRestrictionMap.conjH1 H (twistedModuleOfTate χ i) g
        (twistRestrictEquivFirstCohomology χ H i y) :=
  Submodule.Quotient.induction_on _ y fun _ ↦ rfl

/-- Contravariant subgroup-tower functoriality for `LodayTwistPairing.resH1` across nested
subgroups `K ≤ H ≤ G`. -/
theorem resH1_tower_comp {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) {K H : Subgroup G} (hKH : K ≤ H) (i : ℤ)
    (x : LodayTwistPairing.TwistH1 χ i) :
    LodayTwistPairing.resH1 χ K i x =
      (twistRestrictEquivFirstCohomology χ K i).symm
        (SubgroupRestrictionMap.resH1 (Subgroup.inclusion hKH)
          (SubgroupRestrictionMap.restrict H (twistedModuleOfTate χ i))
          (twistRestrictEquivFirstCohomology χ H i (LodayTwistPairing.resH1 χ H i x))) := by
  have h1 := twistH1EquivFirstCohomology_resH1 χ K i x
  have h2 := LinearMap.congr_fun
    (SubgroupRestrictionMap.resH1_subgroup_inclusion hKH (twistedModuleOfTate χ i))
    (twistH1EquivFirstCohomology χ i x)
  have h3 := twistH1EquivFirstCohomology_resH1 χ H i x
  exact ((twistRestrictEquivFirstCohomology χ K i).eq_symm_apply).mpr
    (h1.trans (h2.trans (congrArg _ h3.symm)))

/-- Galois conjugation invariance of restricted Tate-twisted cohomology classes: for any normal
subgroup `H ◁ G`, `conjActH1` fixes every class in the image of `resH1`. -/
@[scoped simp]
theorem conjActH1_resH1_eq {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) [H.Normal] (i : ℤ) (g : G)
    (x : LodayTwistPairing.TwistH1 χ i) :
    LodayTwistPairing.conjActH1 χ H i g (LodayTwistPairing.resH1 χ H i x) =
      LodayTwistPairing.resH1 χ H i x := by
  apply (twistRestrictEquivFirstCohomology χ H i).injective
  rw [twistH1EquivFirstCohomology_conjActH1, twistH1EquivFirstCohomology_resH1]
  exact SubgroupRestrictionMap.conjH1_resH1_eq H (twistedModuleOfTate χ i) g
    (twistH1EquivFirstCohomology χ i x)

/-- The `R`-submodule `H¹(H, R(i))^{G/H}` of `G`-conjugation invariant classes in
`TwistH1 (χ.restrict H) i` for `H ◁ G`. -/
def galoisInvariantTwistH1 {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) [H.Normal] (i : ℤ) :
    Submodule R (LodayTwistPairing.TwistH1 (χ.restrict H) i) :=
  ⟨⟨⟨{y | ∀ g : G, LodayTwistPairing.conjActH1 χ H i g y = y},
    fun {y₁ y₂} hy₁ hy₂ g ↦ by rw [map_add, hy₁ g, hy₂ g]⟩,
    fun g ↦ map_zero (LodayTwistPairing.conjActH1 χ H i g)⟩,
    fun r {y} hy g ↦ by rw [map_smul, hy g]⟩

@[scoped simp]
theorem mem_galoisInvariantTwistH1_iff {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) [H.Normal] (i : ℤ)
    {y : LodayTwistPairing.TwistH1 (χ.restrict H) i} :
    y ∈ galoisInvariantTwistH1 χ H i ↔
      ∀ g : G, LodayTwistPairing.conjActH1 χ H i g y = y := Iff.rfl

/-- Linear equivalence between `galoisInvariantTwistH1 χ H i` and
`SubgroupRestrictionMap.galoisInvariantH1 H (twistedModuleOfTate χ i)`. -/
def galoisInvariantTwistH1Equiv {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) [H.Normal] (i : ℤ) :
    galoisInvariantTwistH1 χ H i ≃ₗ[R]
      SubgroupRestrictionMap.galoisInvariantH1 H (twistedModuleOfTate χ i) where
  toFun y :=
    ⟨twistRestrictEquivFirstCohomology χ H i y.1, fun σ ↦ by
      induction σ using QuotientGroup.induction_on with
      | H g =>
        rw [SubgroupRestrictionMap.quotientGaloisAction_mk,
          ← twistH1EquivFirstCohomology_conjActH1, y.2 g]⟩
  map_add' y₁ y₂ := Subtype.ext (map_add _ y₁.1 y₂.1)
  map_smul' r y := Subtype.ext (map_smul _ r y.1)
  invFun z :=
    ⟨(twistRestrictEquivFirstCohomology χ H i).symm z.1, fun g ↦ by
      apply (twistRestrictEquivFirstCohomology χ H i).injective
      rw [twistH1EquivFirstCohomology_conjActH1, LinearEquiv.apply_symm_apply]
      exact z.2 (QuotientGroup.mk g)⟩
  left_inv y := Subtype.ext ((twistRestrictEquivFirstCohomology χ H i).symm_apply_apply y.1)
  right_inv z := Subtype.ext ((twistRestrictEquivFirstCohomology χ H i).apply_symm_apply z.1)

/-- Soulé's prime-to-$p$ Galois descent isomorphism on `LodayTwistPairing.TwistH1`: when `H ◁ G`
has finite index coprime to `p`, restriction identifies `TwistH1 χ i` with the `G`-invariant
submodule `galoisInvariantTwistH1 χ H i` over `ZMod (p ^ m)`. -/
noncomputable def twistH1GaloisDescentEquiv {G : Type*} [Group G] {p m : ℕ}
    (χ : LodayTwistPairing.TateTwistCharacter G (ZMod (p ^ m)))
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (i : ℤ)
    (hcop : Nat.Coprime (Fintype.card (G ⧸ H)) p) :
    LodayTwistPairing.TwistH1 χ i ≃ₗ[ZMod (p ^ m)] galoisInvariantTwistH1 χ H i :=
  have hu : IsUnit ((Fintype.card (G ⧸ H) : ℕ) : ZMod (p ^ m)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right m)
  ((twistH1EquivFirstCohomology χ i).trans
    (SubgroupRestrictionMap.resH1GaloisDescentEquiv H (twistedModuleOfTate χ i) hu)).trans
    (galoisInvariantTwistH1Equiv χ H i).symm

@[scoped simp]
theorem twistH1GaloisDescentEquiv_coe {G : Type*} [Group G] {p m : ℕ}
    (χ : LodayTwistPairing.TateTwistCharacter G (ZMod (p ^ m)))
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (i : ℤ)
    (hcop : Nat.Coprime (Fintype.card (G ⧸ H)) p) (x : LodayTwistPairing.TwistH1 χ i) :
    (twistH1GaloisDescentEquiv χ H i hcop x : LodayTwistPairing.TwistH1 (χ.restrict H) i) =
      LodayTwistPairing.resH1 χ H i x := by
  have hval :
      (twistH1GaloisDescentEquiv χ H i hcop x : LodayTwistPairing.TwistH1 (χ.restrict H) i) =
        (twistRestrictEquivFirstCohomology χ H i).symm
          (SubgroupRestrictionMap.resH1 H.subtype (twistedModuleOfTate χ i)
            (twistH1EquivFirstCohomology χ i x)) := rfl
  rw [hval, ← twistH1EquivFirstCohomology_resH1, LinearEquiv.symm_apply_apply]

end RestrictionAndGaloisDescent

/-! ### Section 2: Coset-Transversal Corestriction, Mackey Galois Norm, and Splitting -/

section CorestrictionAndSplitting

/-- Converts a `LodayTwistPairing.CosetTransversal G H ι` into a
`CorestrictionNormTransfer.FiniteCosetTransversal G H ι`. -/
def toFiniteCosetTransversal {G : Type*} [Group G] {H : Subgroup G} {ι : Type*} [Fintype ι]
    (T : LodayTwistPairing.CosetTransversal G H ι) :
    CorestrictionNormTransfer.FiniteCosetTransversal G H ι where
  rep := T.rep
  perm := T.perm
  factor := T.factor
  mul_rep := T.mul_rep
  rep_disjoint _ _ h := T.disjoint _ _ h
  nonempty_index :=
    let ⟨s₀, _⟩ := T.covers 1
    ⟨s₀⟩

/-- Canonical `CorestrictionNormTransfer.LinearGroupAction` attached to a `TateTwistCharacter` `χ`
and integer Tate weight `i : ℤ`. -/
def linearActionOfTate {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (i : ℤ) :
    CorestrictionNormTransfer.LinearGroupAction R G R where
  act g :=
    { toFun := fun x ↦ LodayTwistPairing.twistAct χ i g x
      map_add' := fun x y ↦ LodayTwistPairing.twistAct_add χ i g x y
      map_smul' := fun r x ↦ LodayTwistPairing.twistAct_smul χ i g r x }
  act_one' x := LodayTwistPairing.twistAct_one_group χ i x
  act_mul' g₁ g₂ x := LodayTwistPairing.twistAct_mul_group χ i g₁ g₂ x

@[scoped simp]
theorem linearActionOfTate_act {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (i : ℤ) (g : G) (x : R) :
    (linearActionOfTate χ i).act g x = LodayTwistPairing.twistAct χ i g x := rfl

/-- Canonical `R`-linear isomorphism between `LodayTwistPairing.TwistH1 χ i` and
`CorestrictionNormTransfer.CohomologyH1 (linearActionOfTate χ i)`. -/
def twistH1EquivCohomologyH1 {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (i : ℤ) :
    LodayTwistPairing.TwistH1 χ i ≃ₗ[R]
      CorestrictionNormTransfer.CohomologyH1 (linearActionOfTate χ i) :=
  Submodule.Quotient.equiv
    (LodayTwistPairing.twistOneCoboundarySubmodule χ i)
    (CorestrictionNormTransfer.oneCoboundarySubmodule (linearActionOfTate χ i))
    { toFun := fun c ↦ ⟨c.1, c.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨c.1, c.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (by
      ext c
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨c₀, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨LodayTwistPairing.coboundaryZero χ i a, ⟨a, rfl⟩, rfl⟩)

/-- Restricted-subgroup `R`-linear isomorphism between `TwistH1 (χ.restrict H) i` and
`CorestrictionNormTransfer.CohomologyH1 ((linearActionOfTate χ i).restrict H)`. -/
def twistRestrictEquivCohomologyH1 {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) (i : ℤ) :
    LodayTwistPairing.TwistH1 (χ.restrict H) i ≃ₗ[R]
      CorestrictionNormTransfer.CohomologyH1 ((linearActionOfTate χ i).restrict H) :=
  twistH1EquivCohomologyH1 (χ.restrict H) i

/-- `twistH1EquivCohomologyH1` intertwines `LodayTwistPairing.resH1` with
`CorestrictionNormTransfer.resH1`. -/
theorem twistH1EquivCohomologyH1_resH1 {G R : Type*} [Group G] [CommRing R]
    (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) (i : ℤ)
    (x : LodayTwistPairing.TwistH1 χ i) :
    twistRestrictEquivCohomologyH1 χ H i (LodayTwistPairing.resH1 χ H i x) =
      CorestrictionNormTransfer.resH1 (linearActionOfTate χ i) H
        (twistH1EquivCohomologyH1 χ i x) :=
  Submodule.Quotient.induction_on _ x fun _ ↦ rfl

/-- `twistH1EquivCohomologyH1` intertwines `LodayTwistPairing.corH1` with
`CorestrictionNormTransfer.corH1`. -/
theorem twistH1EquivCohomologyH1_corH1 {G R : Type*} [Group G] [CommRing R] {H : Subgroup G}
    {ι : Type*} [Fintype ι] (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (i : ℤ)
    (y : LodayTwistPairing.TwistH1 (χ.restrict H) i) :
    twistH1EquivCohomologyH1 χ i (LodayTwistPairing.corH1 χ T i y) =
      CorestrictionNormTransfer.corH1 (linearActionOfTate χ i) (toFiniteCosetTransversal T)
        (twistRestrictEquivCohomologyH1 χ H i y) :=
  Submodule.Quotient.induction_on _ y fun _ ↦ rfl

/-- Universal coset-transversal independence of `LodayTwistPairing.corH1` across arbitrary finite
index types `ι` and `ι'`. -/
theorem corH1_indep_transversal {G R : Type*} [Group G] [CommRing R] {H : Subgroup G}
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι)
    (T' : LodayTwistPairing.CosetTransversal G H ι') (i : ℤ) :
    LodayTwistPairing.corH1 χ T' i = LodayTwistPairing.corH1 χ T i := by
  apply LinearMap.ext
  intro y
  apply (twistH1EquivCohomologyH1 χ i).injective
  rw [twistH1EquivCohomologyH1_corH1, twistH1EquivCohomologyH1_corH1,
    CorestrictionNormTransfer.corH1_indep_transversal (linearActionOfTate χ i)
      (toFiniteCosetTransversal T) (toFiniteCosetTransversal T')]

/-- Normal-subgroup Mackey / Galois norm decomposition on `LodayTwistPairing.TwistH1`: for `H ◁ G`
and any transversal `T`, `resH1 (corH1 y) = ∑_{s : ι} conjActH1 (T.rep s) y`. -/
theorem resH1_corH1_eq_sum_conjActH1 {G R : Type*} [Group G] [CommRing R] {H : Subgroup G}
    [H.Normal] {ι : Type*} [Fintype ι] (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (i : ℤ)
    (y : LodayTwistPairing.TwistH1 (χ.restrict H) i) :
    LodayTwistPairing.resH1 χ H i (LodayTwistPairing.corH1 χ T i y) =
      ∑ s : ι, LodayTwistPairing.conjActH1 χ H i (T.rep s) y := by
  apply (twistRestrictEquivCohomologyH1 χ H i).injective
  rw [twistH1EquivCohomologyH1_resH1, twistH1EquivCohomologyH1_corH1, map_sum,
    CorestrictionNormTransfer.resH1_corH1_eq_sum_conjH1]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact Submodule.Quotient.induction_on _ y fun _ ↦ rfl

/-- Prime-to-$p$ direct-sum splitting of `LodayTwistPairing.TwistH1` over `ZMod (p ^ m)`: when
`gcd(|ι|, p) = 1`, `H¹(H, (ZMod (p^m))(i)) ≃ H¹(G, (ZMod (p^m))(i)) × ker(cor¹_T)`. -/
noncomputable def twistH1SplittingEquivZModPow {G : Type*} [Group G] {H : Subgroup G} {ι : Type*}
    [Fintype ι] {p m : ℕ} (χ : LodayTwistPairing.TateTwistCharacter G (ZMod (p ^ m)))
    (T : LodayTwistPairing.CosetTransversal G H ι) (i : ℤ)
    (hcop : (Fintype.card ι).Coprime p) :
    LodayTwistPairing.TwistH1 (χ.restrict H) i ≃ₗ[ZMod (p ^ m)]
      LodayTwistPairing.TwistH1 χ i × LinearMap.ker (LodayTwistPairing.corH1 χ T i) :=
  let kerEquiv :
      LinearMap.ker (CorestrictionNormTransfer.corH1 (linearActionOfTate χ i)
        (toFiniteCosetTransversal T)) ≃ₗ[ZMod (p ^ m)]
        LinearMap.ker (LodayTwistPairing.corH1 χ T i) :=
    { toFun := fun z ↦
        ⟨(twistRestrictEquivCohomologyH1 χ H i).symm z.1, by
          rw [LinearMap.mem_ker]
          apply (twistH1EquivCohomologyH1 χ i).injective
          rw [map_zero, twistH1EquivCohomologyH1_corH1, LinearEquiv.apply_symm_apply]
          exact z.2⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add _ z₁.1 z₂.1)
      map_smul' := fun r z ↦ Subtype.ext (map_smul _ r z.1)
      invFun := fun w ↦
        ⟨twistRestrictEquivCohomologyH1 χ H i w.1, by
          change CorestrictionNormTransfer.corH1 (linearActionOfTate χ i)
              (toFiniteCosetTransversal T) (twistRestrictEquivCohomologyH1 χ H i w.1) = 0
          rw [← twistH1EquivCohomologyH1_corH1, LinearMap.mem_ker.mp w.2, map_zero]⟩
      left_inv := fun z ↦
        Subtype.ext ((twistRestrictEquivCohomologyH1 χ H i).apply_symm_apply z.1)
      right_inv := fun w ↦
        Subtype.ext ((twistRestrictEquivCohomologyH1 χ H i).symm_apply_apply w.1) }
  ((twistRestrictEquivCohomologyH1 χ H i).trans
    (CorestrictionNormTransfer.splittingEquivH1ZModPow (linearActionOfTate χ i)
      (toFiniteCosetTransversal T) hcop)).trans
    (LinearEquiv.prodCongr (twistH1EquivCohomologyH1 χ i).symm kerEquiv)

/-- Prime-to-$p$ Galois fixed-point isomorphism via coset-transversal corestriction from
`CorestrictionNormTransfer.galoisFixedIsoH1ZModPow` when `H ◁ G` and `gcd(|ι|, p) = 1`. -/
noncomputable def twistH1GaloisFixedEquivOfTransversal {G : Type*} [Group G] {H : Subgroup G}
    [H.Normal] {ι : Type*} [Fintype ι] {p m : ℕ}
    (χ : LodayTwistPairing.TateTwistCharacter G (ZMod (p ^ m)))
    (T : LodayTwistPairing.CosetTransversal G H ι) (i : ℤ)
    (hcop : (Fintype.card ι).Coprime p) :
    LodayTwistPairing.TwistH1 χ i ≃ₗ[ZMod (p ^ m)]
      (CorestrictionNormTransfer.galoisActionH1 (linearActionOfTate χ i) H).fixedSubmodule :=
  (twistH1EquivCohomologyH1 χ i).trans
    (CorestrictionNormTransfer.galoisFixedIsoH1ZModPow (linearActionOfTate χ i)
      (toFiniteCosetTransversal T) hcop)

end CorestrictionAndSplitting

/-! ### Section 3: Degree-Two Restriction, Shapiro Corestriction, and Cup Projection Formulas -/

section DegreeTwoResCorAndProjection
variable {G R : Type*} [Group G] [CommRing R]

/-- Cocycle-level subgroup restriction `Z²(G, R(k)) →ₗ[R] Z²(H, R(k))` for `H ≤ G`. -/
def resTwoCocycle (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) (k : ℤ) :
    LodayTwistPairing.TwistTwoCocycle χ k →ₗ[R]
      LodayTwistPairing.TwistTwoCocycle (χ.restrict H) k where
  toFun f := ⟨fun p ↦ f.1 (p.1, p.2), fun h₁ h₂ h₃ ↦ f.2 (h₁ : G) (h₂ : G) (h₃ : G)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
theorem resTwoCocycle_val_apply (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G)
    (k : ℤ) (f : LodayTwistPairing.TwistTwoCocycle χ k) (h₁ h₂ : H) :
    (resTwoCocycle χ H k f).1 (h₁, h₂) = f.1 (h₁, h₂) := rfl

/-- Cohomological restriction `res² : H²(G, R(k)) →ₗ[R] H²(H, R(k))` on second Tate-twisted
cohomology. -/
def resH2 (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) (k : ℤ) :
    LodayTwistPairing.TwistH2 χ k →ₗ[R] LodayTwistPairing.TwistH2 (χ.restrict H) k :=
  Submodule.mapQ
    (LodayTwistPairing.twistTwoCoboundarySubmodule χ k)
    (LodayTwistPairing.twistTwoCoboundarySubmodule (χ.restrict H) k)
    (resTwoCocycle χ H k)
    (by
      rintro _ ⟨b, rfl⟩
      exact ⟨fun h ↦ b (h : G), rfl⟩)

@[scoped simp]
theorem resH2_mk (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) (k : ℤ)
    (f : LodayTwistPairing.TwistTwoCocycle χ k) :
    resH2 χ H k (LodayTwistPairing.mkTwistH2 χ k f) =
      LodayTwistPairing.mkTwistH2 (χ.restrict H) k (resTwoCocycle χ H k f) := rfl

/-- Multiplicativity of restriction on `cupH1H1`:
`res²(x ∪ y) = res¹(x) ∪ res¹(y)` in `H²(H, R(i + j))`. -/
theorem resH2_cupH1H1 (χ : LodayTwistPairing.TateTwistCharacter G R) (H : Subgroup G) (i j : ℤ)
    (x : LodayTwistPairing.TwistH1 χ i) (y : LodayTwistPairing.TwistH1 χ j) :
    resH2 χ H (i + j) (LodayTwistPairing.cupH1H1 χ i j x y) =
      LodayTwistPairing.cupH1H1 (χ.restrict H) i j
        (LodayTwistPairing.resH1 χ H i x) (LodayTwistPairing.resH1 χ H j y) := by
  refine Submodule.Quotient.induction_on _ x fun _ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun _ ↦ ?_
  rfl

/-- Shapiro coset-transversal corestriction on inhomogeneous `2`-cocycles
`Z²(H, R(k)) →ₗ[R] Z²(G, R(k))`:
`(cor²_T f)(g₁, g₂) := ∑_{s : ι} t_{σ_{g₁ g₂}(s)} •_k f(h_{g₁, σ_{g₂}(s)}, h_{g₂, s})`. -/
def corTwoCocycle {H : Subgroup G} {ι : Type*} [Fintype ι]
    (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (k : ℤ) :
    LodayTwistPairing.TwistTwoCocycle (χ.restrict H) k →ₗ[R]
      LodayTwistPairing.TwistTwoCocycle χ k where
  toFun f :=
    ⟨fun p ↦ ∑ s : ι,
        LodayTwistPairing.twistAct χ k (T.rep (T.perm (p.1 * p.2) s))
          (f.1 (T.factor p.1 (T.perm p.2 s), T.factor p.2 s)),
      fun g₁ g₂ g₃ ↦ by
        dsimp only
        have htw :
            LodayTwistPairing.twistAct χ k g₁
                (∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₂ * g₃) s))
                  (f.1 (T.factor g₂ (T.perm g₃ s), T.factor g₃ s))) =
              ∑ s : ι, LodayTwistPairing.twistAct χ k g₁
                (LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₂ * g₃) s))
                  (f.1 (T.factor g₂ (T.perm g₃ s), T.factor g₃ s))) := by
          change ((χ.unitHom g₁ ^ k : Rˣ) : R) * _ = _
          rw [Finset.mul_sum]
          rfl
        rw [htw]
        have hreidx :
            (∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) s))
                (f.1 (T.factor g₁ (T.perm g₂ s), T.factor g₂ s))) =
              ∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) (T.perm g₃ s)))
                (f.1 (T.factor g₁ (T.perm g₂ (T.perm g₃ s)), T.factor g₂ (T.perm g₃ s))) :=
          (Equiv.sum_comp (T.perm g₃) fun u ↦
            LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) u))
              (f.1 (T.factor g₁ (T.perm g₂ u), T.factor g₂ u))).symm
        rw [hreidx]
        have hstep : ∀ s : ι,
            LodayTwistPairing.twistAct χ k g₁
                (LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₂ * g₃) s))
                  (f.1 (T.factor g₂ (T.perm g₃ s), T.factor g₃ s))) -
              LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂ * g₃) s))
                (f.1 (T.factor (g₁ * g₂) (T.perm g₃ s), T.factor g₃ s)) +
              LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * (g₂ * g₃)) s))
                (f.1 (T.factor g₁ (T.perm (g₂ * g₃) s), T.factor (g₂ * g₃) s)) -
              LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) (T.perm g₃ s)))
                (f.1 (T.factor g₁ (T.perm g₂ (T.perm g₃ s)), T.factor g₂ (T.perm g₃ s))) = 0 := by
          intro s
          set s₃ := T.perm g₃ s
          set s₂ := T.perm g₂ s₃
          set s₁ := T.perm g₁ s₂
          have hp23 : T.perm (g₂ * g₃) s = s₂ := T.perm_mul g₂ g₃ s
          have hp12_3 : T.perm (g₁ * g₂) s₃ = s₁ := T.perm_mul g₁ g₂ s₃
          have hp123a : T.perm (g₁ * g₂ * g₃) s = s₁ := (T.perm_mul (g₁ * g₂) g₃ s).trans hp12_3
          have hp123b : T.perm (g₁ * (g₂ * g₃)) s = s₁ := by rw [← mul_assoc, hp123a]
          have hf12 : T.factor (g₁ * g₂) s₃ = T.factor g₁ s₂ * T.factor g₂ s₃ :=
            T.factor_mul g₁ g₂ s₃
          have hf23 : T.factor (g₂ * g₃) s = T.factor g₂ s₃ * T.factor g₃ s :=
            T.factor_mul g₂ g₃ s
          have hmul_s₂ : T.rep s₁ * (T.factor g₁ s₂ : G) = g₁ * T.rep s₂ :=
            (T.mul_rep g₁ s₂).symm
          rw [hp23, hp12_3, hp123a, hp123b, hf12, hf23]
          have hcoc := congrArg (LodayTwistPairing.twistAct χ k (T.rep s₁))
            (f.2 (T.factor g₁ s₂) (T.factor g₂ s₃) (T.factor g₃ s))
          rw [LodayTwistPairing.twistAct_zero, LodayTwistPairing.twistAct_sub,
            LodayTwistPairing.twistAct_add, LodayTwistPairing.twistAct_sub,
            LodayTwistPairing.twistAct_restrict,
            ← LodayTwistPairing.twistAct_mul_group χ k (T.rep s₁) (T.factor g₁ s₂),
            hmul_s₂, LodayTwistPairing.twistAct_mul_group χ k g₁ (T.rep s₂)] at hcoc
          exact hcoc
        calc
          _ = ∑ s : ι,
              (LodayTwistPairing.twistAct χ k g₁
                  (LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₂ * g₃) s))
                    (f.1 (T.factor g₂ (T.perm g₃ s), T.factor g₃ s))) -
                LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂ * g₃) s))
                  (f.1 (T.factor (g₁ * g₂) (T.perm g₃ s), T.factor g₃ s)) +
                LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * (g₂ * g₃)) s))
                  (f.1 (T.factor g₁ (T.perm (g₂ * g₃) s), T.factor (g₂ * g₃) s)) -
                LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) (T.perm g₃ s)))
                  (f.1 (T.factor g₁ (T.perm g₂ (T.perm g₃ s)), T.factor g₂ (T.perm g₃ s)))) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = 0 := Finset.sum_eq_zero fun s _ ↦ hstep s⟩
  map_add' f₁ f₂ := Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ by
    change (∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) s))
      (f₁.1 _ + f₂.1 _)) = _
    simp_rw [LodayTwistPairing.twistAct_add]
    exact Finset.sum_add_distrib)
  map_smul' r f := Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ by
    change (∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) s))
      (r * f.1 _)) = r * ∑ s : ι, _
    simp_rw [LodayTwistPairing.twistAct_mul_scalar]
    rw [Finset.mul_sum])

@[scoped simp]
theorem corTwoCocycle_val_apply {H : Subgroup G} {ι : Type*} [Fintype ι]
    (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (k : ℤ)
    (f : LodayTwistPairing.TwistTwoCocycle (χ.restrict H) k) (g₁ g₂ : G) :
    (corTwoCocycle χ T k f).1 (g₁, g₂) =
      ∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) s))
        (f.1 (T.factor g₁ (T.perm g₂ s), T.factor g₂ s)) := rfl

/-- Exact cochain-level commutation of `corTwoCocycle` with `coboundaryOne`. -/
theorem corTwoCocycle_coboundaryOne {H : Subgroup G} {ι : Type*} [Fintype ι]
    (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (k : ℤ) (b : H → R) :
    corTwoCocycle χ T k (LodayTwistPairing.coboundaryOne (χ.restrict H) k b) =
      LodayTwistPairing.coboundaryOne χ k
        (fun g ↦ ∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm g s))
          (b (T.factor g s))) := by
  ext ⟨g₁, g₂⟩
  rw [corTwoCocycle_val_apply, LodayTwistPairing.coboundaryOne_val_apply]
  have htw :
      LodayTwistPairing.twistAct χ k g₁
          (∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm g₂ s)) (b (T.factor g₂ s))) =
        ∑ s : ι, LodayTwistPairing.twistAct χ k g₁
          (LodayTwistPairing.twistAct χ k (T.rep (T.perm g₂ s)) (b (T.factor g₂ s))) := by
    change ((χ.unitHom g₁ ^ k : Rˣ) : R) * _ = _
    rw [Finset.mul_sum]
    rfl
  have hreidx :
      (∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm g₁ s)) (b (T.factor g₁ s))) =
        ∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm g₁ (T.perm g₂ s)))
          (b (T.factor g₁ (T.perm g₂ s))) :=
    (Equiv.sum_comp (T.perm g₂) fun u ↦
      LodayTwistPairing.twistAct χ k (T.rep (T.perm g₁ u)) (b (T.factor g₁ u))).symm
  rw [htw, hreidx]
  have hterm : ∀ s : ι,
      LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) s))
          ((LodayTwistPairing.coboundaryOne (χ.restrict H) k b).1
            (T.factor g₁ (T.perm g₂ s), T.factor g₂ s)) =
        LodayTwistPairing.twistAct χ k g₁
            (LodayTwistPairing.twistAct χ k (T.rep (T.perm g₂ s)) (b (T.factor g₂ s))) -
          LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) s))
            (b (T.factor (g₁ * g₂) s)) +
          LodayTwistPairing.twistAct χ k (T.rep (T.perm g₁ (T.perm g₂ s)))
            (b (T.factor g₁ (T.perm g₂ s))) := fun s ↦ by
    have hmul_s :
        T.rep (T.perm g₁ (T.perm g₂ s)) * (T.factor g₁ (T.perm g₂ s) : G) =
          g₁ * T.rep (T.perm g₂ s) :=
      (T.mul_rep g₁ (T.perm g₂ s)).symm
    rw [LodayTwistPairing.coboundaryOne_val_apply, LodayTwistPairing.twistAct_add,
      LodayTwistPairing.twistAct_sub, LodayTwistPairing.twistAct_restrict,
      T.perm_mul g₁ g₂ s,
      ← LodayTwistPairing.twistAct_mul_group χ k (T.rep (T.perm g₁ (T.perm g₂ s)))
        (T.factor g₁ (T.perm g₂ s)),
      hmul_s, LodayTwistPairing.twistAct_mul_group χ k g₁ (T.rep (T.perm g₂ s)),
      T.factor_mul g₁ g₂ s]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Coset-transversal corestriction `cor²_T : H²(H, R(k)) →ₗ[R] H²(G, R(k))` on second
Tate-twisted cohomology. -/
def corH2 {H : Subgroup G} {ι : Type*} [Fintype ι]
    (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (k : ℤ) :
    LodayTwistPairing.TwistH2 (χ.restrict H) k →ₗ[R] LodayTwistPairing.TwistH2 χ k :=
  Submodule.mapQ
    (LodayTwistPairing.twistTwoCoboundarySubmodule (χ.restrict H) k)
    (LodayTwistPairing.twistTwoCoboundarySubmodule χ k)
    (corTwoCocycle χ T k)
    (by
      rintro _ ⟨b, rfl⟩
      exact ⟨fun g ↦ ∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm g s))
        (b (T.factor g s)), (corTwoCocycle_coboundaryOne χ T k b).symm⟩)

@[scoped simp]
theorem corH2_mk {H : Subgroup G} {ι : Type*} [Fintype ι]
    (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (k : ℤ)
    (f : LodayTwistPairing.TwistTwoCocycle (χ.restrict H) k) :
    corH2 χ T k (LodayTwistPairing.mkTwistH2 (χ.restrict H) k f) =
      LodayTwistPairing.mkTwistH2 χ k (corTwoCocycle χ T k f) := rfl

/-- Restriction--corestriction degree law on `H²`: `cor²_T(res²(w)) = |ι| • w`. -/
theorem corH2_resH2 {H : Subgroup G} {ι : Type*} [Fintype ι]
    (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (k : ℤ)
    (w : LodayTwistPairing.TwistH2 χ k) :
    corH2 χ T k (resH2 χ H k w) = Fintype.card ι • w := by
  refine Submodule.Quotient.induction_on _ w fun f ↦ ?_
  change corH2 χ T k (resH2 χ H k (LodayTwistPairing.mkTwistH2 χ k f)) =
    Fintype.card ι • LodayTwistPairing.mkTwistH2 χ k f
  rw [resH2_mk, corH2_mk, ← map_nsmul]
  apply sub_eq_zero.mp
  rw [← map_sub]
  let γ : G → R := fun g ↦
    ∑ s : ι, (f.1 (T.rep (T.perm g s), (T.factor g s : G)) - f.1 (g, T.rep s))
  have hcob : corTwoCocycle χ T k (resTwoCocycle χ H k f) - Fintype.card ι • f =
      LodayTwistPairing.coboundaryOne χ k γ := by
    ext ⟨g₁, g₂⟩
    change (corTwoCocycle χ T k (resTwoCocycle χ H k f)).1 (g₁, g₂) -
        Fintype.card ι • f.1 (g₁, g₂) =
      (LodayTwistPairing.coboundaryOne χ k γ).1 (g₁, g₂)
    rw [corTwoCocycle_val_apply, LodayTwistPairing.coboundaryOne_val_apply]
    have htw : LodayTwistPairing.twistAct χ k g₁ (γ g₂) =
        ∑ s : ι, (LodayTwistPairing.twistAct χ k g₁
            (f.1 (T.rep (T.perm g₂ s), (T.factor g₂ s : G))) -
          LodayTwistPairing.twistAct χ k g₁ (f.1 (g₂, T.rep s))) := by
      dsimp only [γ]
      change ((χ.unitHom g₁ ^ k : Rˣ) : R) * _ = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change LodayTwistPairing.twistAct χ k g₁ _ = _
      exact LodayTwistPairing.twistAct_sub χ k g₁ _ _
    have hreidx : γ g₁ = ∑ s : ι,
        (f.1 (T.rep (T.perm g₁ (T.perm g₂ s)), (T.factor g₁ (T.perm g₂ s) : G)) -
          f.1 (g₁, T.rep (T.perm g₂ s))) :=
      (Equiv.sum_comp (T.perm g₂) fun u ↦
        f.1 (T.rep (T.perm g₁ u), (T.factor g₁ u : G)) - f.1 (g₁, T.rep u)).symm
    rw [htw, hreidx]
    have hconst : Fintype.card ι • f.1 (g₁, g₂) = ∑ _s : ι, f.1 (g₁, g₂) := by
      rw [Finset.sum_const, Finset.card_univ]
    rw [hconst]
    have hterm : ∀ s : ι,
        LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) s))
            (f.1 ((T.factor g₁ (T.perm g₂ s) : G), (T.factor g₂ s : G))) - f.1 (g₁, g₂) =
          (LodayTwistPairing.twistAct χ k g₁
              (f.1 (T.rep (T.perm g₂ s), (T.factor g₂ s : G))) -
            LodayTwistPairing.twistAct χ k g₁ (f.1 (g₂, T.rep s))) -
          (f.1 (T.rep (T.perm (g₁ * g₂) s), (T.factor (g₁ * g₂) s : G)) -
            f.1 (g₁ * g₂, T.rep s)) +
          (f.1 (T.rep (T.perm g₁ (T.perm g₂ s)), (T.factor g₁ (T.perm g₂ s) : G)) -
            f.1 (g₁, T.rep (T.perm g₂ s))) := fun s ↦ by
      set u := T.perm g₂ s
      set v := T.perm g₁ u
      have hp12 : T.perm (g₁ * g₂) s = v := T.perm_mul g₁ g₂ s
      have hf12 : (T.factor (g₁ * g₂) s : G) = (T.factor g₁ u : G) * (T.factor g₂ s : G) := by
        rw [T.factor_mul g₁ g₂ s, Subgroup.coe_mul]
      have h1 := f.2 g₁ g₂ (T.rep s)
      have h2 := f.2 g₁ (T.rep u) (T.factor g₂ s : G)
      have h3 := f.2 (T.rep v) (T.factor g₁ u : G) (T.factor g₂ s : G)
      rw [← T.mul_rep g₂ s] at h2
      rw [T.mul_rep g₁ u] at h2
      rw [hp12, hf12]
      linear_combination h3 - h2 + h1
    calc
      (∑ s : ι, LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) s))
          ((resTwoCocycle χ H k f).1 (T.factor g₁ (T.perm g₂ s), T.factor g₂ s))) -
        (∑ _s : ι, f.1 (g₁, g₂))
        = ∑ s : ι, (LodayTwistPairing.twistAct χ k (T.rep (T.perm (g₁ * g₂) s))
            (f.1 ((T.factor g₁ (T.perm g₂ s) : G), (T.factor g₂ s : G))) - f.1 (g₁, g₂)) := by
          rw [← Finset.sum_sub_distrib]
          rfl
      _ = _ := by
          simp_rw [hterm]
          dsimp only [γ]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcob, LodayTwistPairing.mkTwistH2_coboundaryOne]

/-- **Soulé--Dwyer--Friedlander Left Projection Formula in $H^2$**:
`cor²_T(res¹(x) ∪ y) = x ∪ cor¹_T(y)` in `H²(G, R(i + j))`. -/
theorem corH2_cupH1H1_resH1_left {H : Subgroup G} {ι : Type*} [Fintype ι]
    (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (i j : ℤ)
    (x : LodayTwistPairing.TwistH1 χ i)
    (y : LodayTwistPairing.TwistH1 (χ.restrict H) j) :
    corH2 χ T (i + j)
        (LodayTwistPairing.cupH1H1 (χ.restrict H) i j (LodayTwistPairing.resH1 χ H i x) y) =
      LodayTwistPairing.cupH1H1 χ i j x (LodayTwistPairing.corH1 χ T j y) := by
  refine Submodule.Quotient.induction_on _ x fun c₁ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun c₂ ↦ ?_
  change corH2 χ T (i + j)
      (LodayTwistPairing.cupH1H1 (χ.restrict H) i j
        (LodayTwistPairing.resH1 χ H i (LodayTwistPairing.mkTwistH1 χ i c₁))
        (LodayTwistPairing.mkTwistH1 (χ.restrict H) j c₂)) =
    LodayTwistPairing.cupH1H1 χ i j (LodayTwistPairing.mkTwistH1 χ i c₁)
      (LodayTwistPairing.corH1 χ T j (LodayTwistPairing.mkTwistH1 (χ.restrict H) j c₂))
  rw [LodayTwistPairing.resH1_mk, LodayTwistPairing.cupH1H1_mk, corH2_mk,
    LodayTwistPairing.corH1_mk, LodayTwistPairing.cupH1H1_mk]
  apply sub_eq_zero.mp
  rw [← map_sub]
  let α : G → R := fun g ↦
    ∑ s : ι, c₁.1 (T.rep (T.perm g s)) *
      LodayTwistPairing.twistAct χ j (T.rep (T.perm g s)) (c₂.1 (T.factor g s))
  have hcob :
      corTwoCocycle χ T (i + j)
          (LodayTwistPairing.cupOneOne (χ.restrict H) i j
            (LodayTwistPairing.resOneCocycle χ H i c₁) c₂) -
        LodayTwistPairing.cupOneOne χ i j c₁ (LodayTwistPairing.corOneCocycle χ T j c₂) =
      LodayTwistPairing.coboundaryOne χ (i + j) α := by
    ext ⟨g₁, g₂⟩
    change (corTwoCocycle χ T (i + j) _).1 (g₁, g₂) -
        (LodayTwistPairing.cupOneOne χ i j c₁ _).1 (g₁, g₂) =
      (LodayTwistPairing.coboundaryOne χ (i + j) α).1 (g₁, g₂)
    rw [corTwoCocycle_val_apply, LodayTwistPairing.cupOneOne_val_apply,
      LodayTwistPairing.corOneCocycle_val_apply, LodayTwistPairing.coboundaryOne_val_apply]
    have htw_cup :
        c₁.1 g₁ * LodayTwistPairing.twistAct χ j g₁
            (∑ s : ι, LodayTwistPairing.twistAct χ j (T.rep (T.perm g₂ s))
              (c₂.1 (T.factor g₂ s))) =
          ∑ s : ι, c₁.1 g₁ * LodayTwistPairing.twistAct χ j g₁
            (LodayTwistPairing.twistAct χ j (T.rep (T.perm g₂ s)) (c₂.1 (T.factor g₂ s))) := by
      have h1 : LodayTwistPairing.twistAct χ j g₁
          (∑ s : ι, LodayTwistPairing.twistAct χ j (T.rep (T.perm g₂ s))
            (c₂.1 (T.factor g₂ s))) =
        ∑ s : ι, LodayTwistPairing.twistAct χ j g₁
          (LodayTwistPairing.twistAct χ j (T.rep (T.perm g₂ s)) (c₂.1 (T.factor g₂ s))) := by
        change ((χ.unitHom g₁ ^ j : Rˣ) : R) * _ = _
        rw [Finset.mul_sum]
        rfl
      rw [h1, Finset.mul_sum]
    have htw_α : LodayTwistPairing.twistAct χ (i + j) g₁ (α g₂) =
        ∑ s : ι, LodayTwistPairing.twistAct χ i g₁ (c₁.1 (T.rep (T.perm g₂ s))) *
          LodayTwistPairing.twistAct χ j g₁
            (LodayTwistPairing.twistAct χ j (T.rep (T.perm g₂ s)) (c₂.1 (T.factor g₂ s))) := by
      dsimp only [α]
      change ((χ.unitHom g₁ ^ (i + j) : Rˣ) : R) * _ = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change LodayTwistPairing.twistAct χ (i + j) g₁ _ = _
      exact LodayTwistPairing.twistAct_mul_weights χ i j g₁ _ _
    have hreidx_α : α g₁ = ∑ s : ι,
        c₁.1 (T.rep (T.perm g₁ (T.perm g₂ s))) *
          LodayTwistPairing.twistAct χ j (T.rep (T.perm g₁ (T.perm g₂ s)))
            (c₂.1 (T.factor g₁ (T.perm g₂ s))) :=
      (Equiv.sum_comp (T.perm g₂) fun u ↦
        c₁.1 (T.rep (T.perm g₁ u)) *
          LodayTwistPairing.twistAct χ j (T.rep (T.perm g₁ u)) (c₂.1 (T.factor g₁ u))).symm
    rw [htw_cup, htw_α, hreidx_α]
    have hterm : ∀ s : ι,
        LodayTwistPairing.twistAct χ (i + j) (T.rep (T.perm (g₁ * g₂) s))
            ((LodayTwistPairing.cupOneOne (χ.restrict H) i j
              (LodayTwistPairing.resOneCocycle χ H i c₁) c₂).1
              (T.factor g₁ (T.perm g₂ s), T.factor g₂ s)) -
          c₁.1 g₁ * LodayTwistPairing.twistAct χ j g₁
            (LodayTwistPairing.twistAct χ j (T.rep (T.perm g₂ s)) (c₂.1 (T.factor g₂ s))) =
          LodayTwistPairing.twistAct χ i g₁ (c₁.1 (T.rep (T.perm g₂ s))) *
              LodayTwistPairing.twistAct χ j g₁
                (LodayTwistPairing.twistAct χ j (T.rep (T.perm g₂ s)) (c₂.1 (T.factor g₂ s))) -
            c₁.1 (T.rep (T.perm (g₁ * g₂) s)) *
              LodayTwistPairing.twistAct χ j (T.rep (T.perm (g₁ * g₂) s))
                (c₂.1 (T.factor (g₁ * g₂) s)) +
            c₁.1 (T.rep (T.perm g₁ (T.perm g₂ s))) *
              LodayTwistPairing.twistAct χ j (T.rep (T.perm g₁ (T.perm g₂ s)))
                (c₂.1 (T.factor g₁ (T.perm g₂ s))) := fun s ↦ by
      set u := T.perm g₂ s
      set v := T.perm g₁ u
      have hp12 : T.perm (g₁ * g₂) s = v := T.perm_mul g₁ g₂ s
      have hf12 : T.factor (g₁ * g₂) s = T.factor g₁ u * T.factor g₂ s := T.factor_mul g₁ g₂ s
      have hmul_u : T.rep v * (T.factor g₁ u : G) = g₁ * T.rep u := (T.mul_rep g₁ u).symm
      rw [LodayTwistPairing.cupOneOne_val_apply, LodayTwistPairing.resOneCocycle_val_apply,
        LodayTwistPairing.twistAct_restrict, hp12, hf12,
        LodayTwistPairing.twistAct_mul_weights,
        ← LodayTwistPairing.twistAct_mul_group χ j (T.rep v) (T.factor g₁ u),
        hmul_u, LodayTwistPairing.twistAct_mul_group χ j g₁ (T.rep u),
        c₂.2 (T.factor g₁ u) (T.factor g₂ s), LodayTwistPairing.twistAct_add,
        LodayTwistPairing.twistAct_restrict,
        ← LodayTwistPairing.twistAct_mul_group χ j (T.rep v) (T.factor g₁ u),
        hmul_u, LodayTwistPairing.twistAct_mul_group χ j g₁ (T.rep u)]
      have hc1_a := c₁.2 g₁ (T.rep u)
      have hc1_b := c₁.2 (T.rep v) (T.factor g₁ u : G)
      rw [T.mul_rep g₁ u] at hc1_a
      have hc1_fac : LodayTwistPairing.twistAct χ i (T.rep v) (c₁.1 (T.factor g₁ u : G)) =
          c₁.1 g₁ + LodayTwistPairing.twistAct χ i g₁ (c₁.1 (T.rep u)) - c₁.1 (T.rep v) := by
        linear_combination hc1_a - hc1_b
      rw [hc1_fac]
      ring
    calc
      _ = ∑ s : ι,
          (LodayTwistPairing.twistAct χ (i + j) (T.rep (T.perm (g₁ * g₂) s))
              ((LodayTwistPairing.cupOneOne (χ.restrict H) i j
                (LodayTwistPairing.resOneCocycle χ H i c₁) c₂).1
                (T.factor g₁ (T.perm g₂ s), T.factor g₂ s)) -
            c₁.1 g₁ * LodayTwistPairing.twistAct χ j g₁
              (LodayTwistPairing.twistAct χ j (T.rep (T.perm g₂ s)) (c₂.1 (T.factor g₂ s)))) := by
        rw [← Finset.sum_sub_distrib]
      _ = _ := by
        simp_rw [hterm]
        dsimp only [α]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcob, LodayTwistPairing.mkTwistH2_coboundaryOne]

/-- **Soulé--Dwyer--Friedlander Right Projection Formula in $H^2$**:
`cor²_T(x ∪ res¹(y)) = cor¹_T(x) ∪ y` in `H²(G, R(i + j))`. -/
theorem corH2_cupH1H1_resH1_right {H : Subgroup G} {ι : Type*} [Fintype ι]
    (χ : LodayTwistPairing.TateTwistCharacter G R)
    (T : LodayTwistPairing.CosetTransversal G H ι) (i j : ℤ)
    (x : LodayTwistPairing.TwistH1 (χ.restrict H) i)
    (y : LodayTwistPairing.TwistH1 χ j) :
    corH2 χ T (i + j)
        (LodayTwistPairing.cupH1H1 (χ.restrict H) i j x (LodayTwistPairing.resH1 χ H j y)) =
      LodayTwistPairing.cupH1H1 χ i j (LodayTwistPairing.corH1 χ T i x) y := by
  refine Submodule.Quotient.induction_on _ x fun c₁ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun c₂ ↦ ?_
  change corH2 χ T (i + j)
      (LodayTwistPairing.cupH1H1 (χ.restrict H) i j
        (LodayTwistPairing.mkTwistH1 (χ.restrict H) i c₁)
        (LodayTwistPairing.resH1 χ H j (LodayTwistPairing.mkTwistH1 χ j c₂))) =
    LodayTwistPairing.cupH1H1 χ i j
      (LodayTwistPairing.corH1 χ T i (LodayTwistPairing.mkTwistH1 (χ.restrict H) i c₁))
      (LodayTwistPairing.mkTwistH1 χ j c₂)
  rw [LodayTwistPairing.resH1_mk, LodayTwistPairing.cupH1H1_mk, corH2_mk,
    LodayTwistPairing.corH1_mk, LodayTwistPairing.cupH1H1_mk]
  apply sub_eq_zero.mp
  rw [← map_sub]
  let β : G → R := fun g ↦
    ∑ s : ι, -(LodayTwistPairing.twistAct χ i (T.rep (T.perm g s)) (c₁.1 (T.factor g s)) *
      LodayTwistPairing.twistAct χ j g (c₂.1 (T.rep s)))
  have hcob :
      corTwoCocycle χ T (i + j)
          (LodayTwistPairing.cupOneOne (χ.restrict H) i j c₁
            (LodayTwistPairing.resOneCocycle χ H j c₂)) -
        LodayTwistPairing.cupOneOne χ i j (LodayTwistPairing.corOneCocycle χ T i c₁) c₂ =
      LodayTwistPairing.coboundaryOne χ (i + j) β := by
    ext ⟨g₁, g₂⟩
    change (corTwoCocycle χ T (i + j) _).1 (g₁, g₂) -
        (LodayTwistPairing.cupOneOne χ i j _ c₂).1 (g₁, g₂) =
      (LodayTwistPairing.coboundaryOne χ (i + j) β).1 (g₁, g₂)
    rw [corTwoCocycle_val_apply, LodayTwistPairing.cupOneOne_val_apply,
      LodayTwistPairing.corOneCocycle_val_apply, LodayTwistPairing.coboundaryOne_val_apply]
    have hreidx_cup :
        (∑ s : ι, LodayTwistPairing.twistAct χ i (T.rep (T.perm g₁ s)) (c₁.1 (T.factor g₁ s))) *
            LodayTwistPairing.twistAct χ j g₁ (c₂.1 g₂) =
          ∑ s : ι, LodayTwistPairing.twistAct χ i (T.rep (T.perm g₁ (T.perm g₂ s)))
              (c₁.1 (T.factor g₁ (T.perm g₂ s))) *
            LodayTwistPairing.twistAct χ j g₁ (c₂.1 g₂) := by
      rw [← Equiv.sum_comp (T.perm g₂) fun u ↦
        LodayTwistPairing.twistAct χ i (T.rep (T.perm g₁ u)) (c₁.1 (T.factor g₁ u)),
        Finset.sum_mul]
    have htw_β : LodayTwistPairing.twistAct χ (i + j) g₁ (β g₂) =
        ∑ s : ι, -(LodayTwistPairing.twistAct χ i g₁
            (LodayTwistPairing.twistAct χ i (T.rep (T.perm g₂ s)) (c₁.1 (T.factor g₂ s))) *
          LodayTwistPairing.twistAct χ j g₁
            (LodayTwistPairing.twistAct χ j g₂ (c₂.1 (T.rep s)))) := by
      dsimp only [β]
      change ((χ.unitHom g₁ ^ (i + j) : Rˣ) : R) * _ = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change LodayTwistPairing.twistAct χ (i + j) g₁ _ = _
      rw [LodayTwistPairing.twistAct_neg, LodayTwistPairing.twistAct_mul_weights]
    have hreidx_β : β g₁ = ∑ s : ι,
        -(LodayTwistPairing.twistAct χ i (T.rep (T.perm g₁ (T.perm g₂ s)))
            (c₁.1 (T.factor g₁ (T.perm g₂ s))) *
          LodayTwistPairing.twistAct χ j g₁ (c₂.1 (T.rep (T.perm g₂ s)))) :=
      (Equiv.sum_comp (T.perm g₂) fun u ↦
        -(LodayTwistPairing.twistAct χ i (T.rep (T.perm g₁ u)) (c₁.1 (T.factor g₁ u)) *
          LodayTwistPairing.twistAct χ j g₁ (c₂.1 (T.rep u)))).symm
    rw [hreidx_cup, htw_β, hreidx_β]
    have hterm : ∀ s : ι,
        LodayTwistPairing.twistAct χ (i + j) (T.rep (T.perm (g₁ * g₂) s))
            ((LodayTwistPairing.cupOneOne (χ.restrict H) i j c₁
              (LodayTwistPairing.resOneCocycle χ H j c₂)).1
              (T.factor g₁ (T.perm g₂ s), T.factor g₂ s)) -
          LodayTwistPairing.twistAct χ i (T.rep (T.perm g₁ (T.perm g₂ s)))
              (c₁.1 (T.factor g₁ (T.perm g₂ s))) *
            LodayTwistPairing.twistAct χ j g₁ (c₂.1 g₂) =
          -(LodayTwistPairing.twistAct χ i g₁
              (LodayTwistPairing.twistAct χ i (T.rep (T.perm g₂ s)) (c₁.1 (T.factor g₂ s))) *
            LodayTwistPairing.twistAct χ j g₁
              (LodayTwistPairing.twistAct χ j g₂ (c₂.1 (T.rep s)))) -
          (-(LodayTwistPairing.twistAct χ i (T.rep (T.perm (g₁ * g₂) s))
              (c₁.1 (T.factor (g₁ * g₂) s)) *
            LodayTwistPairing.twistAct χ j (g₁ * g₂) (c₂.1 (T.rep s)))) +
          (-(LodayTwistPairing.twistAct χ i (T.rep (T.perm g₁ (T.perm g₂ s)))
              (c₁.1 (T.factor g₁ (T.perm g₂ s))) *
            LodayTwistPairing.twistAct χ j g₁ (c₂.1 (T.rep (T.perm g₂ s))))) := fun s ↦ by
      set u := T.perm g₂ s
      set v := T.perm g₁ u
      have hp12 : T.perm (g₁ * g₂) s = v := T.perm_mul g₁ g₂ s
      have hf12 : T.factor (g₁ * g₂) s = T.factor g₁ u * T.factor g₂ s := T.factor_mul g₁ g₂ s
      have hmul_u : T.rep v * (T.factor g₁ u : G) = g₁ * T.rep u := (T.mul_rep g₁ u).symm
      rw [LodayTwistPairing.cupOneOne_val_apply, LodayTwistPairing.resOneCocycle_val_apply,
        LodayTwistPairing.twistAct_restrict, hp12, hf12,
        LodayTwistPairing.twistAct_mul_weights,
        ← LodayTwistPairing.twistAct_mul_group χ j (T.rep v) (T.factor g₁ u),
        hmul_u, LodayTwistPairing.twistAct_mul_group χ j g₁ (T.rep u),
        c₁.2 (T.factor g₁ u) (T.factor g₂ s), LodayTwistPairing.twistAct_add,
        LodayTwistPairing.twistAct_restrict,
        ← LodayTwistPairing.twistAct_mul_group χ i (T.rep v) (T.factor g₁ u),
        hmul_u, LodayTwistPairing.twistAct_mul_group χ i g₁ (T.rep u),
        LodayTwistPairing.twistAct_mul_group χ j g₁ g₂]
      have hc2_a := c₂.2 g₂ (T.rep s)
      have hc2_b := c₂.2 (T.rep u) (T.factor g₂ s : G)
      rw [T.mul_rep g₂ s] at hc2_a
      have hc2_fac : LodayTwistPairing.twistAct χ j (T.rep u) (c₂.1 (T.factor g₂ s : G)) =
          c₂.1 g₂ + LodayTwistPairing.twistAct χ j g₂ (c₂.1 (T.rep s)) - c₂.1 (T.rep u) := by
        linear_combination hc2_a - hc2_b
      rw [hc2_fac, LodayTwistPairing.twistAct_sub, LodayTwistPairing.twistAct_add]
      ring
    calc
      _ = ∑ s : ι,
          (LodayTwistPairing.twistAct χ (i + j) (T.rep (T.perm (g₁ * g₂) s))
              ((LodayTwistPairing.cupOneOne (χ.restrict H) i j c₁
                (LodayTwistPairing.resOneCocycle χ H j c₂)).1
                (T.factor g₁ (T.perm g₂ s), T.factor g₂ s)) -
            LodayTwistPairing.twistAct χ i (T.rep (T.perm g₁ (T.perm g₂ s)))
                (c₁.1 (T.factor g₁ (T.perm g₂ s))) *
              LodayTwistPairing.twistAct χ j g₁ (c₂.1 g₂)) := by
        rw [← Finset.sum_sub_distrib]
      _ = _ := by
        simp_rw [hterm]
        dsimp only [β]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcob, LodayTwistPairing.mkTwistH2_coboundaryOne]

end DegreeTwoResCorAndProjection

/-! ### Section 4: Concrete $p = 3$ and $p = 5$ Cyclotomic Evaluations and Sharpness Witnesses -/

section ConcreteEvaluationsAndSharpness

/-- Untwisted cohomology class `[quadUntwistedCocycle] ∈ H¹(G₃, (ZMod 9)(0))` at $p = 3$. -/
def quadUntwistedClass : LodayTwistPairing.TwistH1 LodayTwistPairing.quadCharMod9 0 :=
  LodayTwistPairing.mkTwistH1 LodayTwistPairing.quadCharMod9 0
    LodayTwistPairing.quadUntwistedCocycle

/-- Concrete $p = 3$ and $p = 5$ verification of prime-to-$p$ Galois descent, kernel-of-transfer
projection, and non-zero evaluation of the Soulé--Dwyer--Friedlander left projection formula on
`quarticSouleW2` and `quarticSouleW3`. -/
theorem concrete_projection_and_descent_mod9_mod25 :
    quadUntwistedClass ≠ 0 ∧
      LodayTwistPairing.resH1 LodayTwistPairing.quadCharMod9 LodayTwistPairing.quadCharMod9.ker 0
        quadUntwistedClass ≠ 0 ∧
      LodayTwistPairing.quadKummerClass ∈
        LinearMap.ker (LodayTwistPairing.corH1 LodayTwistPairing.quadCharMod9
          LodayTwistPairing.quadTransversal 1) ∧
      corH2 LodayTwistPairing.quarticCharMod25 (LodayTwistPairing.semidirectTransversal 4) (2 + 3)
        (LodayTwistPairing.cupH1H1
          (LodayTwistPairing.quarticCharMod25.restrict (LodayTwistPairing.latticeSubgroup 4)) 2 3
          (LodayTwistPairing.resH1 LodayTwistPairing.quarticCharMod25
            (LodayTwistPairing.latticeSubgroup 4) 2 LodayTwistPairing.quarticSouleW2)
          (LodayTwistPairing.souleTwistMap LodayTwistPairing.quarticCharMod25
            LodayTwistPairing.lattice_le_quarticKer 3
            (LodayTwistPairing.normalBasisClass 4 LodayTwistPairing.quarticCharMod25
              LodayTwistPairing.lattice_le_quarticKer))) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hker : ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ℤ)) ∈
        LodayTwistPairing.quadCharMod9.ker :=
      (LodayTwistPairing.mem_quadCharMod9_ker_iff _).mpr rfl
    refine LodayTwistPairing.mkTwistH1_ne_zero_of_mem_ker LodayTwistPairing.quadCharMod9 0
      LodayTwistPairing.quadUntwistedCocycle hker ?_
    change (1 : ZMod 9) ≠ 0
    decide
  · change LodayTwistPairing.resH1 LodayTwistPairing.quadCharMod9
        LodayTwistPairing.quadCharMod9.ker 0
        (LodayTwistPairing.mkTwistH1 LodayTwistPairing.quadCharMod9 0
          LodayTwistPairing.quadUntwistedCocycle) ≠ 0
    rw [LodayTwistPairing.resH1_mk]
    let hgen : LodayTwistPairing.quadCharMod9.ker :=
      ⟨(1, Multiplicative.ofAdd (1 : ℤ)), (LodayTwistPairing.mem_quadCharMod9_ker_iff _).mpr rfl⟩
    have hgen_ker : hgen ∈
        (LodayTwistPairing.quadCharMod9.restrict LodayTwistPairing.quadCharMod9.ker).ker := hgen.2
    refine LodayTwistPairing.mkTwistH1_ne_zero_of_mem_ker
      (LodayTwistPairing.quadCharMod9.restrict LodayTwistPairing.quadCharMod9.ker) 0 _ hgen_ker ?_
    change (1 : ZMod 9) ≠ 0
    decide
  · rw [LinearMap.mem_ker]
    change LodayTwistPairing.corH1 LodayTwistPairing.quadCharMod9
      LodayTwistPairing.quadTransversal 1
      (LodayTwistPairing.mkTwistH1
        (LodayTwistPairing.quadCharMod9.restrict LodayTwistPairing.quadCharMod9.ker) 1
        LodayTwistPairing.quadKummerCocycle) = 0
    rw [LodayTwistPairing.corH1_mk]
    have hzero_coc : LodayTwistPairing.corOneCocycle LodayTwistPairing.quadCharMod9
        LodayTwistPairing.quadTransversal 1 LodayTwistPairing.quadKummerCocycle = 0 := by
      ext g
      rw [LodayTwistPairing.corOneCocycle_val_apply]
      change (∑ s : ZMod 2, LodayTwistPairing.twistAct LodayTwistPairing.quadCharMod9 1
        (LodayTwistPairing.quadTransversal.rep (Multiplicative.toAdd g.1 + s))
        ((Multiplicative.toAdd g.2 : ℤ) : ZMod 9)) = 0
      have hfac : ∀ s : ZMod 2,
          LodayTwistPairing.twistAct LodayTwistPairing.quadCharMod9 1
              (LodayTwistPairing.quadTransversal.rep (Multiplicative.toAdd g.1 + s))
              ((Multiplicative.toAdd g.2 : ℤ) : ZMod 9) =
            LodayTwistPairing.twistAct LodayTwistPairing.quadCharMod9 1
              (LodayTwistPairing.quadTransversal.rep (Multiplicative.toAdd g.1 + s)) 1 *
              ((Multiplicative.toAdd g.2 : ℤ) : ZMod 9) := fun s ↦ by
        change _ * _ = (_ * 1) * _
        ring
      simp_rw [hfac]
      rw [← Finset.sum_mul]
      have hsum : ∀ a : ZMod 2,
          (∑ s : ZMod 2, LodayTwistPairing.twistAct LodayTwistPairing.quadCharMod9 1
            (LodayTwistPairing.quadTransversal.rep (a + s)) 1) = 0 := by decide
      rw [hsum (Multiplicative.toAdd g.1), zero_mul]
    rw [hzero_coc, map_zero]
  · rw [corH2_cupH1H1_resH1_left]
    exact LodayTwistPairing.quarticCupW2W3_ne_zero_and_mod5_tower.1

/-- Twisted normal-basis classes on `CyclotomicSemidirect n` ($1 \neq 0$ in `ZMod n`) never lie in
the image of subgroup restriction `resH1` from the ambient semidirect group. -/
theorem normalBasis_not_mem_range_resH1 (n : ℕ) [NeZero n] (hn1 : (1 : ZMod n) ≠ 0) {R : Type*}
    [CommRing R] (h10 : (1 : R) ≠ 0) (χ : LodayTwistPairing.TateTwistCharacter
      (LodayTwistPairing.CyclotomicSemidirect n) R)
    (hker : LodayTwistPairing.latticeSubgroup n ≤ χ.ker) (i : ℤ) :
    LodayTwistPairing.souleTwistMap χ hker i
        (LodayTwistPairing.normalBasisClass n χ hker) ∉
      Set.range (LodayTwistPairing.resH1 χ (LodayTwistPairing.latticeSubgroup n) i) := by
  rintro ⟨z, hz⟩
  have hnorm : (LodayTwistPairing.latticeSubgroup n).Normal :=
    (LodayTwistPairing.semidirectCosetHom n).normal_ker
  let t₁ : LodayTwistPairing.CyclotomicSemidirect n :=
    (LodayTwistPairing.semidirectTransversal n).rep 1
  have hfix := @conjActH1_resH1_eq _ _ _ _ χ (LodayTwistPairing.latticeSubgroup n) hnorm i t₁ z
  rw [hz] at hfix
  let c := LodayTwistPairing.souleTwistCocycle χ hker i
    (LodayTwistPairing.normalBasisCocycle n χ hker)
  have hmk : LodayTwistPairing.souleTwistMap χ hker i
      (LodayTwistPairing.normalBasisClass n χ hker) =
      LodayTwistPairing.mkTwistH1 (χ.restrict (LodayTwistPairing.latticeSubgroup n)) i c :=
    LodayTwistPairing.souleTwistMap_mk χ hker i _
  rw [hmk, @LodayTwistPairing.conjActH1_mk _ _ _ _ χ (LodayTwistPairing.latticeSubgroup n) hnorm]
    at hfix
  have hsub : LodayTwistPairing.mkTwistH1 (χ.restrict (LodayTwistPairing.latticeSubgroup n)) i
      (@LodayTwistPairing.conjActOneCocycle _ _ _ _ χ (LodayTwistPairing.latticeSubgroup n) hnorm
        i t₁ c - c) = 0 := by
    rw [map_sub, hfix, sub_self]
  let e₀ : LodayTwistPairing.latticeSubgroup n :=
    ⟨LodayTwistPairing.basisLattice n 0, LodayTwistPairing.basisLattice_mem n 0⟩
  have he₀_ker : e₀ ∈ (χ.restrict (LodayTwistPairing.latticeSubgroup n)).ker := hker e₀.2
  refine LodayTwistPairing.mkTwistH1_ne_zero_of_mem_ker
    (χ.restrict (LodayTwistPairing.latticeSubgroup n)) i _ he₀_ker ?_ hsub
  change LodayTwistPairing.twistAct χ i t₁
      (((LodayTwistPairing.conjSubgroupElem (LodayTwistPairing.latticeSubgroup n) (hN := hnorm)
        t₁ e₀).1.lattice 0 : ℤ) : R) - ((e₀.1.lattice 0 : ℤ) : R) ≠ 0
  have hlat_conj :
      (LodayTwistPairing.conjSubgroupElem (LodayTwistPairing.latticeSubgroup n) (hN := hnorm)
        t₁ e₀).1.lattice 0 = 0 := by
    change (-(0 : ℤ) + if (0 : ZMod n) - (-1) = 0 then (1 : ℤ) else 0) + 0 = 0
    simp [sub_neg_eq_add, hn1]
  have hlat_e0 : e₀.1.lattice 0 = 1 := by
    change (if (0 : ZMod n) = 0 then (1 : ℤ) else 0) = 1
    simp
  rw [hlat_conj, Int.cast_zero, LodayTwistPairing.twistAct_zero, hlat_e0, Int.cast_one, zero_sub,
    neg_ne_zero]
  exact h10

/-- **Sharpness I (Failure of Naive Multiplicativity of Corestriction Without `res` at $p = 3$ and
$p = 5$)**: On `CyclotomicSemidirect 2` over `ZMod 9` ($p = 3$, weights `(1, 2)`) and on
`CyclotomicSemidirect 4` over `ZMod 25` ($p = 5$, weights `(2, 3)`), explicit classes `x, y`
outside `Set.range res¹` satisfy `cor²(x ∪ y) ≠ cor¹(x) ∪ cor¹(y)`. -/
theorem sharpness_corH2_cup_not_multiplicative_without_res :
    let χ₃ := LodayTwistPairing.semidirectCharMod9
    let H₃ := LodayTwistPairing.latticeSubgroup 2
    let T₃ := LodayTwistPairing.semidirectTransversal 2
    let x₃ := LodayTwistPairing.souleTwistMap χ₃ LodayTwistPairing.lattice_le_semidirectKer9 1
      (LodayTwistPairing.normalBasisClass 2 χ₃ LodayTwistPairing.lattice_le_semidirectKer9)
    let y₃ := LodayTwistPairing.souleTwistMap χ₃ LodayTwistPairing.lattice_le_semidirectKer9 2
      (LodayTwistPairing.normalBasisClass 2 χ₃ LodayTwistPairing.lattice_le_semidirectKer9)
    let χ₅ := LodayTwistPairing.quarticCharMod25
    let H₅ := LodayTwistPairing.latticeSubgroup 4
    let T₅ := LodayTwistPairing.semidirectTransversal 4
    let x₅ := LodayTwistPairing.souleTwistMap χ₅ LodayTwistPairing.lattice_le_quarticKer 2
      (LodayTwistPairing.normalBasisClass 4 χ₅ LodayTwistPairing.lattice_le_quarticKer)
    let y₅ := LodayTwistPairing.souleTwistMap χ₅ LodayTwistPairing.lattice_le_quarticKer 3
      (LodayTwistPairing.normalBasisClass 4 χ₅ LodayTwistPairing.lattice_le_quarticKer)
    (x₃ ∉ Set.range (LodayTwistPairing.resH1 χ₃ H₃ 1) ∧
      y₃ ∉ Set.range (LodayTwistPairing.resH1 χ₃ H₃ 2)) ∧
      corH2 χ₃ T₃ (1 + 2) (LodayTwistPairing.cupH1H1 (χ₃.restrict H₃) 1 2 x₃ y₃) ≠
        LodayTwistPairing.cupH1H1 χ₃ 1 2 (LodayTwistPairing.corH1 χ₃ T₃ 1 x₃)
          (LodayTwistPairing.corH1 χ₃ T₃ 2 y₃) ∧
      (x₅ ∉ Set.range (LodayTwistPairing.resH1 χ₅ H₅ 2) ∧
        y₅ ∉ Set.range (LodayTwistPairing.resH1 χ₅ H₅ 3)) ∧
      corH2 χ₅ T₅ (2 + 3) (LodayTwistPairing.cupH1H1 (χ₅.restrict H₅) 2 3 x₅ y₅) ≠
        LodayTwistPairing.cupH1H1 χ₅ 2 3 (LodayTwistPairing.corH1 χ₅ T₅ 2 x₅)
          (LodayTwistPairing.corH1 χ₅ T₅ 3 y₅) := by
  refine ⟨⟨normalBasis_not_mem_range_resH1 2 (by decide) (by decide)
      LodayTwistPairing.semidirectCharMod9 LodayTwistPairing.lattice_le_semidirectKer9 1,
    normalBasis_not_mem_range_resH1 2 (by decide) (by decide)
      LodayTwistPairing.semidirectCharMod9 LodayTwistPairing.lattice_le_semidirectKer9 2⟩, ?_,
    ⟨normalBasis_not_mem_range_resH1 4 (by decide) (by decide)
      LodayTwistPairing.quarticCharMod25 LodayTwistPairing.lattice_le_quarticKer 2,
    normalBasis_not_mem_range_resH1 4 (by decide) (by decide)
      LodayTwistPairing.quarticCharMod25 LodayTwistPairing.lattice_le_quarticKer 3⟩, ?_⟩
  · intro heq3
    have hu3 : LodayTwistPairing.basisLattice 2 0 ∈ LodayTwistPairing.semidirectCharMod9.ker :=
      LodayTwistPairing.lattice_le_semidirectKer9 (LodayTwistPairing.basisLattice_mem 2 0)
    have hv3 : LodayTwistPairing.basisLattice 2 1 ∈ LodayTwistPairing.semidirectCharMod9.ker :=
      LodayTwistPairing.lattice_le_semidirectKer9 (LodayTwistPairing.basisLattice_mem 2 1)
    have hcomm3 := LodayTwistPairing.basisLattice_comm 2 0 1
    have hnb2 :
        LodayTwistPairing.normalBasisClass 2 LodayTwistPairing.semidirectCharMod9
          LodayTwistPairing.lattice_le_semidirectKer9 =
        LodayTwistPairing.mkTwistH1
          (LodayTwistPairing.semidirectCharMod9.restrict (LodayTwistPairing.latticeSubgroup 2)) 1
          (LodayTwistPairing.normalBasisCocycle 2 LodayTwistPairing.semidirectCharMod9
            LodayTwistPairing.lattice_le_semidirectKer9) := rfl
    have hskew := congrArg
      (LodayTwistPairing.twoCocycleSkewFunctional LodayTwistPairing.semidirectCharMod9 (1 + 2)
        hu3 hv3 hcomm3) heq3
    have hlhs0 :
        LodayTwistPairing.twoCocycleSkewFunctional LodayTwistPairing.semidirectCharMod9 (1 + 2)
          hu3 hv3 hcomm3
          (corH2 LodayTwistPairing.semidirectCharMod9 (LodayTwistPairing.semidirectTransversal 2)
            (1 + 2)
            (LodayTwistPairing.cupH1H1
              (LodayTwistPairing.semidirectCharMod9.restrict (LodayTwistPairing.latticeSubgroup 2))
              1 2
              (LodayTwistPairing.souleTwistMap LodayTwistPairing.semidirectCharMod9
                LodayTwistPairing.lattice_le_semidirectKer9 1
                (LodayTwistPairing.normalBasisClass 2 LodayTwistPairing.semidirectCharMod9
                  LodayTwistPairing.lattice_le_semidirectKer9))
              (LodayTwistPairing.souleTwistMap LodayTwistPairing.semidirectCharMod9
                LodayTwistPairing.lattice_le_semidirectKer9 2
                (LodayTwistPairing.normalBasisClass 2 LodayTwistPairing.semidirectCharMod9
                  LodayTwistPairing.lattice_le_semidirectKer9)))) = 0 := by
      rw [hnb2]
      simp only [LodayTwistPairing.souleTwistMap_mk, LodayTwistPairing.cupH1H1_mk, corH2_mk,
        LodayTwistPairing.twoCocycleSkewFunctional_mk, corTwoCocycle_val_apply,
        LodayTwistPairing.cupOneOne_val_apply]
      decide
    rw [hlhs0, hnb2] at hskew
    simp only [LodayTwistPairing.souleTwistMap_mk, LodayTwistPairing.corH1_mk,
      LodayTwistPairing.cupH1H1_mk, LodayTwistPairing.twoCocycleSkewFunctional_mk,
      LodayTwistPairing.cupOneOne_val_apply,
      LodayTwistPairing.twistAct_of_mem_ker _ hu3,
      LodayTwistPairing.twistAct_of_mem_ker _ hv3,
      LodayTwistPairing.souleCocycle_apply_basisLattice] at hskew
    exact absurd hskew (by decide)
  · intro heq5
    have hu5 : LodayTwistPairing.basisLattice 4 0 ∈ LodayTwistPairing.quarticCharMod25.ker :=
      LodayTwistPairing.lattice_le_quarticKer (LodayTwistPairing.basisLattice_mem 4 0)
    have hv5 : LodayTwistPairing.basisLattice 4 1 ∈ LodayTwistPairing.quarticCharMod25.ker :=
      LodayTwistPairing.lattice_le_quarticKer (LodayTwistPairing.basisLattice_mem 4 1)
    have hcomm5 := LodayTwistPairing.basisLattice_comm 4 0 1
    have hnb4 :
        LodayTwistPairing.normalBasisClass 4 LodayTwistPairing.quarticCharMod25
          LodayTwistPairing.lattice_le_quarticKer =
        LodayTwistPairing.mkTwistH1
          (LodayTwistPairing.quarticCharMod25.restrict (LodayTwistPairing.latticeSubgroup 4)) 1
          (LodayTwistPairing.normalBasisCocycle 4 LodayTwistPairing.quarticCharMod25
            LodayTwistPairing.lattice_le_quarticKer) := rfl
    have hskew := congrArg
      (LodayTwistPairing.twoCocycleSkewFunctional LodayTwistPairing.quarticCharMod25 (2 + 3)
        hu5 hv5 hcomm5) heq5
    have hlhs0 :
        LodayTwistPairing.twoCocycleSkewFunctional LodayTwistPairing.quarticCharMod25 (2 + 3)
          hu5 hv5 hcomm5
          (corH2 LodayTwistPairing.quarticCharMod25 (LodayTwistPairing.semidirectTransversal 4)
            (2 + 3)
            (LodayTwistPairing.cupH1H1
              (LodayTwistPairing.quarticCharMod25.restrict (LodayTwistPairing.latticeSubgroup 4))
              2 3
              (LodayTwistPairing.souleTwistMap LodayTwistPairing.quarticCharMod25
                LodayTwistPairing.lattice_le_quarticKer 2
                (LodayTwistPairing.normalBasisClass 4 LodayTwistPairing.quarticCharMod25
                  LodayTwistPairing.lattice_le_quarticKer))
              (LodayTwistPairing.souleTwistMap LodayTwistPairing.quarticCharMod25
                LodayTwistPairing.lattice_le_quarticKer 3
                (LodayTwistPairing.normalBasisClass 4 LodayTwistPairing.quarticCharMod25
                  LodayTwistPairing.lattice_le_quarticKer)))) = 0 := by
      rw [hnb4]
      simp only [LodayTwistPairing.souleTwistMap_mk, LodayTwistPairing.cupH1H1_mk, corH2_mk,
        LodayTwistPairing.twoCocycleSkewFunctional_mk, corTwoCocycle_val_apply,
        LodayTwistPairing.cupOneOne_val_apply]
      decide
    rw [hlhs0] at hskew
    have hrhs19 :
        LodayTwistPairing.twoCocycleSkewFunctional LodayTwistPairing.quarticCharMod25 (2 + 3)
          hu5 hv5 hcomm5
          (LodayTwistPairing.cupH1H1 LodayTwistPairing.quarticCharMod25 2 3
            LodayTwistPairing.quarticSouleW2 LodayTwistPairing.quarticSouleW3) = 19 :=
      LodayTwistPairing.quarticCupW2W3_skew_eq
    change 0 = LodayTwistPairing.twoCocycleSkewFunctional LodayTwistPairing.quarticCharMod25
        (2 + 3) hu5 hv5 hcomm5
        (LodayTwistPairing.cupH1H1 LodayTwistPairing.quarticCharMod25 2 3
          LodayTwistPairing.quarticSouleW2 LodayTwistPairing.quarticSouleW3) at hskew
    rw [hrhs19] at hskew
    exact absurd hskew (by decide)

/-- Trivial mod-$p$ Tate twist character on the cyclic group `Multiplicative (ZMod p)`. -/
def cyclicTrivChar (p : ℕ) :
    LodayTwistPairing.TateTwistCharacter (Multiplicative (ZMod p)) (ZMod p) :=
  ⟨1⟩

/-- Additive homomorphism `1`-cocycle `g ↦ toAdd g` in `Z¹(Multiplicative (ZMod p), (ZMod p)(0))`.
-/
def cyclicHomCocycle (p : ℕ) : LodayTwistPairing.TwistOneCocycle (cyclicTrivChar p) 0 :=
  ⟨fun g ↦ Multiplicative.toAdd g, fun g₁ g₂ ↦ by
    dsimp only
    rw [LodayTwistPairing.twistAct_zero_weight, toAdd_mul]⟩

/-- **Sharpness II (Failure of Prime-to-$p$ Galois Descent Injectivity when $p \mid [G : H]$)**:
For $G = \mathbb{Z}/p\mathbb{Z}$ and $H = \bot$ ($[G : H] = p$ at $p = 3$ and $p = 5$), `resH1`
annihilates the non-zero class `[cyclicHomCocycle p]`, demonstrating sharpness of the coprimality
hypothesis `Nat.Coprime (Fintype.card (G ⧸ H)) p` in `twistH1GaloisDescentEquiv`. -/
theorem sharpness_wild_index_resH1_not_injective :
    LodayTwistPairing.mkTwistH1 (cyclicTrivChar 3) 0 (cyclicHomCocycle 3) ≠ 0 ∧
      LodayTwistPairing.resH1 (cyclicTrivChar 3) ⊥ 0
        (LodayTwistPairing.mkTwistH1 (cyclicTrivChar 3) 0 (cyclicHomCocycle 3)) = 0 ∧
      ¬ Function.Injective (LodayTwistPairing.resH1 (cyclicTrivChar 3) ⊥ 0) ∧
      LodayTwistPairing.mkTwistH1 (cyclicTrivChar 5) 0 (cyclicHomCocycle 5) ≠ 0 ∧
      LodayTwistPairing.resH1 (cyclicTrivChar 5) ⊥ 0
        (LodayTwistPairing.mkTwistH1 (cyclicTrivChar 5) 0 (cyclicHomCocycle 5)) = 0 ∧
      ¬ Function.Injective (LodayTwistPairing.resH1 (cyclicTrivChar 5) ⊥ 0) := by
  have hne3 : LodayTwistPairing.mkTwistH1 (cyclicTrivChar 3) 0 (cyclicHomCocycle 3) ≠ 0 := by
    have hker3 : Multiplicative.ofAdd (1 : ZMod 3) ∈ (cyclicTrivChar 3).ker := rfl
    refine LodayTwistPairing.mkTwistH1_ne_zero_of_mem_ker (cyclicTrivChar 3) 0
      (cyclicHomCocycle 3) hker3 ?_
    change (1 : ZMod 3) ≠ 0
    decide
  have hres3 : LodayTwistPairing.resH1 (cyclicTrivChar 3) ⊥ 0
      (LodayTwistPairing.mkTwistH1 (cyclicTrivChar 3) 0 (cyclicHomCocycle 3)) = 0 := by
    rw [LodayTwistPairing.resH1_mk, LodayTwistPairing.mkTwistH1_eq_zero_iff]
    refine ⟨0, fun h ↦ ?_⟩
    rw [Subsingleton.elim h 1]
    change (0 : ZMod 3) = LodayTwistPairing.twistAct ((cyclicTrivChar 3).restrict ⊥) 0 1 0 - 0
    rw [LodayTwistPairing.twistAct_zero, sub_self]
  have hne5 : LodayTwistPairing.mkTwistH1 (cyclicTrivChar 5) 0 (cyclicHomCocycle 5) ≠ 0 := by
    have hker5 : Multiplicative.ofAdd (1 : ZMod 5) ∈ (cyclicTrivChar 5).ker := rfl
    refine LodayTwistPairing.mkTwistH1_ne_zero_of_mem_ker (cyclicTrivChar 5) 0
      (cyclicHomCocycle 5) hker5 ?_
    change (1 : ZMod 5) ≠ 0
    decide
  have hres5 : LodayTwistPairing.resH1 (cyclicTrivChar 5) ⊥ 0
      (LodayTwistPairing.mkTwistH1 (cyclicTrivChar 5) 0 (cyclicHomCocycle 5)) = 0 := by
    rw [LodayTwistPairing.resH1_mk, LodayTwistPairing.mkTwistH1_eq_zero_iff]
    refine ⟨0, fun h ↦ ?_⟩
    rw [Subsingleton.elim h 1]
    change (0 : ZMod 5) = LodayTwistPairing.twistAct ((cyclicTrivChar 5).restrict ⊥) 0 1 0 - 0
    rw [LodayTwistPairing.twistAct_zero, sub_self]
  refine ⟨hne3, hres3, fun hinj3 ↦ hne3 (hinj3 (hres3.trans (map_zero _).symm)),
    hne5, hres5, fun hinj5 ↦ hne5 (hinj5 (hres5.trans (map_zero _).symm))⟩

end ConcreteEvaluationsAndSharpness

end NumberTheory.AlgebraicKTheory.TransferCupFormula
