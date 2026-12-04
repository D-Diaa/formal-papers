module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
import TauCeti.Algebra.Homology.Homotopy

/-!
# Small Chains for Affinely Stable Subcomplexes

Let `X` be a topological space, `U` an open cover of `X`, and `S` an affinely stable subcomplex
(`SSet.Subcomplex.IsAffineStable`) of the singular simplicial set `TopCat.toSSet.obj X`. This
module constructs the small-chain deformation retraction and homology/cohomology
quasi-isomorphisms from the chain complex of `S` onto the chain complex of the subcomplex
`S ⊓ X.smallSingularSubcomplex U` of simplices of `S` subordinate to `U`.

First, `SSet.Subcomplex.IsAffineStable` is shown to be closed under binary intersections
(`SSet.Subcomplex.IsAffineStable.inf`), yielding affine stability of
`S ⊓ X.smallSingularSubcomplex U` (`SSet.Subcomplex.IsAffineStable.inf_smallSingularSubcomplex`).
Using the restricted barycentric subdivision `TauCeti.subcomplexSubdivisionChainMap R S` and
prism homotopy `TauCeti.subcomplexSubdivisionHomotopy R S`, a simplex-dependent subdivision depth
produces the chain endomorphism `SSet.Subcomplex.subcomplexSmallApprox` homotopic to the identity
and factoring through `homOfLE inf_le_left`. The resulting retraction
`SSet.Subcomplex.subcomplexSmallRetraction` exhibits
`SSet.chainComplexMap (homOfLE inf_le_left) R` as a chain homotopy equivalence
(`SSet.Subcomplex.subcomplexSmallChainHomotopyEquiv`), inducing
isomorphisms on homology (`SSet.Subcomplex.subcomplexSmallHomologyIso`) and cohomology
(`SSet.Subcomplex.subcomplexSmallCohomologyIso`) and making the restricted cochain inclusion a
quasi-isomorphism
(`SSet.Subcomplex.quasiIso_cochainComplexMap_inf_smallSingularSubcomplex_homOfLE`).

All results are proved under standard Lean axioms.

## Main declarations

* `SSet.Subcomplex.IsAffineStable.inf`, `SSet.Subcomplex.instIsAffineStableInf`,
  `SSet.Subcomplex.IsAffineStable.inf_smallSingularSubcomplex`
* `SSet.Subcomplex.subcomplexSmallApprox`, `SSet.Subcomplex.subcomplexSmallApproxHomotopy`
* `SSet.Subcomplex.homOfLE_comp_subcomplexSmallApprox`
* `SSet.Subcomplex.subcomplexSmallRetraction`,
  `SSet.Subcomplex.subcomplexSmallRetraction_comp_homOfLE`,
  `SSet.Subcomplex.homOfLE_comp_subcomplexSmallRetraction`
* `SSet.Subcomplex.subcomplexSmallChainHomotopyEquiv`,
  `SSet.Subcomplex.subcomplexSmallChainHomotopyEquiv_hom`,
  `SSet.Subcomplex.subcomplexSmallChainHomotopyEquiv_inv`
* `SSet.Subcomplex.subcomplexSmallHomologyIso`, `SSet.Subcomplex.subcomplexSmallHomologyIso_hom`,
  `SSet.Subcomplex.subcomplexSmallHomologyIso_inv`,
  `SSet.Subcomplex.isIso_homologyMap_inf_smallSingularSubcomplex_homOfLE`,
  `SSet.Subcomplex.quasiIso_chainComplexMap_inf_smallSingularSubcomplex_homOfLE`
* `SSet.Subcomplex.subcomplexSmallCohomologyIso`,
  `SSet.Subcomplex.subcomplexSmallCohomologyIso_hom`,
  `SSet.Subcomplex.quasiIso_cochainComplexMap_inf_smallSingularSubcomplex_homOfLE`

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Proposition 2.21.
-/

public section

noncomputable section

open CategoryTheory Limits Convexity Simplicial AlgebraicTopology Opposite

universe w v u

namespace SSet.Subcomplex

section AffineStability

variable {X : TopCat.{w}}

/-- The intersection of two affinely stable subcomplexes of the singular simplicial set of a space
is affinely stable. -/
theorem IsAffineStable.inf (S T : (TopCat.toSSet.obj X).Subcomplex) [S.IsAffineStable]
    [T.IsAffineStable] : (S ⊓ T).IsAffineStable where
  comp_affineMapMk_mem hσ v :=
    ⟨IsAffineStable.comp_affineMapMk_mem hσ.1 v,
      IsAffineStable.comp_affineMapMk_mem hσ.2 v⟩

/-- Scoped instance witnessing affine stability of the intersection of two affinely stable
subcomplexes. -/
scoped instance instIsAffineStableInf
    (S T : (TopCat.toSSet.obj X).Subcomplex) [S.IsAffineStable] [T.IsAffineStable] :
    (S ⊓ T).IsAffineStable :=
  IsAffineStable.inf S T

/-- The intersection of an affinely stable subcomplex with the subcomplex of singular simplices
subordinate to a family of subsets is affinely stable. -/
theorem IsAffineStable.inf_smallSingularSubcomplex {ι : Type*}
    (S : (TopCat.toSSet.obj X).Subcomplex) [S.IsAffineStable] (U : ι → Set X) :
    (S ⊓ X.smallSingularSubcomplex U).IsAffineStable :=
  IsAffineStable.inf S (X.smallSingularSubcomplex U)

end AffineStability

section SmallChains

open scoped SSet.Subcomplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X : TopCat.{w}} (S : (TopCat.toSSet.obj X).Subcomplex) {ι : Type*} (U : ι → Set X)

private lemma mono_chainComplexMap_f_ι (T : (TopCat.toSSet.obj X).Subcomplex) (n : ℕ) :
    Mono ((SSet.chainComplexMap T.ι R).f n) :=
  inferInstanceAs (Mono ((sigmaConst.obj R).map (T.ι.app (op ⦋n⦌))))

private lemma mono_chainComplexMap_f_homOfLE {S₁ S₂ : (TopCat.toSSet.obj X).Subcomplex}
    (h : S₁ ≤ S₂) (n : ℕ) :
    Mono ((SSet.chainComplexMap (homOfLE h) R).f n) := by
  have := mono_chainComplexMap_f_ι R S₁ n
  have hw : (SSet.chainComplexMap (homOfLE h) R).f n ≫
      (SSet.chainComplexMap S₂.ι R).f n =
      (SSet.chainComplexMap S₁.ι R).f n := by
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp, homOfLE_ι]
  exact mono_of_mono_fac hw

private def subcomplexSmallChains (n : ℕ) :
    AddSubgroup (R ⟶ ((S : SSet).chainComplex R).X n) :=
  (Preadditive.rightComp R
    ((SSet.chainComplexMap
      (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f n)).range

private lemma mem_subcomplexSmallChains_iff {R : C} {S : (TopCat.toSSet.obj X).Subcomplex}
    {U : ι → Set X} {n : ℕ} (f : R ⟶ ((S : SSet).chainComplex R).X n) :
    f ∈ subcomplexSmallChains R S U n ↔
      ∃ g : R ⟶ ((↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R).X n,
        g ≫ (SSet.chainComplexMap
          (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f n = f :=
  AddMonoidHom.mem_range

private lemma ιChainComplex_mem_subcomplexSmallChains {R : C}
    {S : (TopCat.toSSet.obj X).Subcomplex} {U : ι → Set X} {n : ℕ}
    (σ : (↑(S ⊓ X.smallSingularSubcomplex U) : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex
        ((homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)).app (op ⦋n⦌) σ) ∈
      subcomplexSmallChains R S U n :=
  (mem_subcomplexSmallChains_iff _).2
    ⟨(↑(S ⊓ X.smallSingularSubcomplex U) : SSet).ιChainComplex σ, by simp⟩

variable [S.IsAffineStable]

private lemma subcomplexSubdivisionChainMap_pow_f_comp_ι (n k : ℕ) :
    ((CategoryTheory.End.of (TauCeti.subcomplexSubdivisionChainMap R S)) ^ n).asHom.f k ≫
        (SSet.chainComplexMap S.ι R).f k =
      (SSet.chainComplexMap S.ι R).f k ≫
        ((CategoryTheory.End.of (TauCeti.singularSubdivisionChainMap R X)) ^ n).asHom.f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [HomologicalComplex.pow_f_succ, HomologicalComplex.pow_f_succ,
      TauCeti.subcomplexSubdivisionChainMap_f, TauCeti.singularSubdivisionChainMap_f,
      Category.assoc, TauCeti.subcomplexSubdivisionX_ι, ← Category.assoc, ih, Category.assoc]

private lemma ιChainComplex_comp_subcomplexSubdivisionChainMap_pow {R : C}
    {S : (TopCat.toSSet.obj X).Subcomplex} [S.IsAffineStable] {k n : ℕ} (σ : (S : SSet) _⦋k⦌) :
    (S : SSet).ιChainComplex σ ≫
        ((CategoryTheory.End.of (TauCeti.subcomplexSubdivisionChainMap R S)) ^ n).asHom.f k =
      TauCeti.AffineChain.subcomplexChain R S σ k
        ((TauCeti.AffineChain.subdivision _ k)^[n] (TauCeti.AffineChain.simplex k)) := by
  have := mono_chainComplexMap_f_ι R S k
  apply (cancel_mono ((SSet.chainComplexMap S.ι R).f k)).1
  rw [Category.assoc, subcomplexSubdivisionChainMap_pow_f_comp_ι, ← Category.assoc,
    SSet.ι_chainComplexMap_f, TauCeti.AffineChain.subcomplexChain_ι,
    TauCeti.AffineChain.singularChain_subdivision_iterate,
    TauCeti.AffineChain.singularChain_simplex]
  rfl

private theorem exists_subcomplexChain_small_factor {m k : ℕ}
    (σ : (S : SSet) _⦋m⦌)
    (c : (Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ ℤ)
    (hc : ∀ v ∈ c.support, ∃ i,
      Set.range ((X.toSSetObjEquiv _ σ.val).comp (StdSimplex.continuousAffineMapMk v)) ⊆
        U i) :
    ∃ f : R ⟶ ((↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R).X k,
      f ≫ (SSet.chainComplexMap
          (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f k =
        TauCeti.AffineChain.subcomplexChain R S σ k c := by
  classical
  have hsub : TauCeti.AffineChain.subcomplexChain R S σ k c =
      ∑ v : {v // v ∈ c.support}, c v.1 • (S : SSet).ιChainComplex
        ⟨(X.toSSetObjEquiv _).symm
            ((X.toSSetObjEquiv _ σ.val).comp (StdSimplex.continuousAffineMapMk v.1)),
          IsAffineStable.comp_affineMapMk_mem σ.property v.1⟩ := by
    have hsum : TauCeti.AffineChain.subcomplexChain R S σ k c =
        TauCeti.AffineChain.subcomplexChain R S σ k (c.sum fun v a ↦ Finsupp.single v a) :=
      congrArg (TauCeti.AffineChain.subcomplexChain R S σ k) c.sum_single.symm
    rw [hsum, map_finsuppSum]
    simp only [TauCeti.AffineChain.subcomplexChain_single]
    rw [Finsupp.sum, ← Finset.sum_attach, Finset.attach_eq_univ]
  let smallSimplex (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) (hv : v ∈ c.support) :
      (↑(S ⊓ X.smallSingularSubcomplex U) : SSet) _⦋k⦌ :=
    ⟨(X.toSSetObjEquiv _).symm
        ((X.toSSetObjEquiv _ σ.val).comp (StdSimplex.continuousAffineMapMk v)),
      ⟨IsAffineStable.comp_affineMapMk_mem σ.property v, by
        rw [TopCat.mem_smallSingularSubcomplex_iff, Equiv.apply_symm_apply]
        exact hc v hv⟩⟩
  let f : R ⟶ ((↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R).X k :=
    ∑ v : {v // v ∈ c.support}, c v.1 •
      (↑(S ⊓ X.smallSingularSubcomplex U) : SSet).ιChainComplex (smallSimplex v.1 v.property)
  refine ⟨f, ?_⟩
  rw [hsub]
  simp only [f, Preadditive.sum_comp, Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f]
  rfl

private theorem exists_iterate_subcomplexSubdivision_factor_small (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) {k : ℕ} (σ : (S : SSet) _⦋k⦌) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ f : R ⟶ ((↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R).X k,
        f ≫ (SSet.chainComplexMap
            (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f k =
          (S : SSet).ιChainComplex σ ≫
            ((CategoryTheory.End.of
              (TauCeti.subcomplexSubdivisionChainMap R S)) ^ n).asHom.f k := by
  obtain ⟨n₀, hn₀⟩ := ContinuousMap.exists_forall_mem_support_subdivision_iterate_range_subset
    (X.toSSetObjEquiv _ σ.val) hU hcov k
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_subcomplexChain_small_factor R S U σ
    ((TauCeti.AffineChain.subdivision _ k)^[n] (TauCeti.AffineChain.simplex k))
    (hn₀ n hn (TauCeti.AffineChain.simplex k))
  exact ⟨f, hf.trans (ιChainComplex_comp_subcomplexSubdivisionChainMap_pow σ).symm⟩

variable {R S U}

private lemma subcomplexSmallChains_comp_subcomplexPrismX {n : ℕ}
    {f : R ⟶ ((S : SSet).chainComplex R).X n}
    (hf : f ∈ subcomplexSmallChains R S U n) :
    f ≫ TauCeti.subcomplexPrismX R S n ∈ subcomplexSmallChains R S U (n + 1) := by
  obtain ⟨g, rfl⟩ := (mem_subcomplexSmallChains_iff _).1 hf
  refine (mem_subcomplexSmallChains_iff _).2
    ⟨g ≫ TauCeti.subcomplexPrismX R (S ⊓ X.smallSingularSubcomplex U) n, ?_⟩
  rw [Category.assoc, Category.assoc,
    TauCeti.subcomplexPrismX_naturality R (S ⊓ X.smallSingularSubcomplex U) S
      (𝟙 X) (homOfLE inf_le_left) (by simp) n]

private lemma subcomplexSmallChains_comp_subcomplexSubdivisionX {n : ℕ}
    {f : R ⟶ ((S : SSet).chainComplex R).X n}
    (hf : f ∈ subcomplexSmallChains R S U n) :
    f ≫ TauCeti.subcomplexSubdivisionX R S n ∈ subcomplexSmallChains R S U n := by
  obtain ⟨g, rfl⟩ := (mem_subcomplexSmallChains_iff _).1 hf
  refine (mem_subcomplexSmallChains_iff _).2
    ⟨g ≫ TauCeti.subcomplexSubdivisionX R (S ⊓ X.smallSingularSubcomplex U) n, ?_⟩
  have hnat := congrArg (·.f n) (TauCeti.subcomplexSubdivisionChainMap_naturality
    R (S ⊓ X.smallSingularSubcomplex U) S (𝟙 X) (homOfLE inf_le_left) (by simp))
  simp only [HomologicalComplex.comp_f, TauCeti.subcomplexSubdivisionChainMap_f] at hnat
  rw [Category.assoc, Category.assoc, hnat]

private lemma subcomplexSmallChains_comp_subcomplexSubdivisionChainMap_pow_of_le
    {n m m' : ℕ} (hm : m ≤ m') {f : R ⟶ ((S : SSet).chainComplex R).X n}
    (hf : f ≫
        ((CategoryTheory.End.of (TauCeti.subcomplexSubdivisionChainMap R S)) ^ m).asHom.f n ∈
      subcomplexSmallChains R S U n) :
    f ≫ ((CategoryTheory.End.of
        (TauCeti.subcomplexSubdivisionChainMap R S)) ^ m').asHom.f n ∈
      subcomplexSmallChains R S U n := by
  induction m', hm using Nat.le_induction with
  | base => exact hf
  | succ m' _ ih =>
    rw [HomologicalComplex.pow_f_succ, TauCeti.subcomplexSubdivisionChainMap_f,
      ← Category.assoc]
    exact subcomplexSmallChains_comp_subcomplexSubdivisionX ih

variable (R S U)

private def subcomplexSubdivisionOrder {n : ℕ} (σ : (S : SSet) _⦋n⦌) : ℕ :=
  sInf {m | (S : SSet).ιChainComplex σ ≫
    ((CategoryTheory.End.of (TauCeti.subcomplexSubdivisionChainMap R S)) ^ m).asHom.f n ∈
      subcomplexSmallChains R S U n}

private lemma mem_subcomplexSmallChains_ιChainComplex_comp_pow (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) {n : ℕ} (σ : (S : SSet) _⦋n⦌) {m : ℕ}
    (hm : subcomplexSubdivisionOrder R S U σ ≤ m) :
    (S : SSet).ιChainComplex σ ≫
        ((CategoryTheory.End.of (TauCeti.subcomplexSubdivisionChainMap R S)) ^ m).asHom.f n ∈
      subcomplexSmallChains R S U n := by
  obtain ⟨n₀, hn₀⟩ := exists_iterate_subcomplexSubdivision_factor_small R S U hU hcov σ
  exact subcomplexSmallChains_comp_subcomplexSubdivisionChainMap_pow_of_le hm
    (Nat.sInf_mem (s := {m | (S : SSet).ιChainComplex σ ≫
        ((CategoryTheory.End.of (TauCeti.subcomplexSubdivisionChainMap R S)) ^ m).asHom.f n ∈
          subcomplexSmallChains R S U n})
      ⟨n₀, (mem_subcomplexSmallChains_iff _).2 (hn₀ n₀ le_rfl)⟩)

private lemma subcomplexSubdivisionOrder_eq_zero {n : ℕ} {σ : (S : SSet) _⦋n⦌}
    (hσ : σ.val ∈ (S ⊓ X.smallSingularSubcomplex U).obj (op ⦋n⦌)) :
    subcomplexSubdivisionOrder R S U σ = 0 :=
  Nat.le_zero.1 (Nat.sInf_le (by
    let τ : (↑(S ⊓ X.smallSingularSubcomplex U) : SSet) _⦋n⦌ := ⟨σ.val, hσ⟩
    have hτ : (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)).app (op ⦋n⦌) τ =
        σ :=
      Subtype.ext rfl
    simp only [Set.mem_ofPred_eq, pow_zero, CategoryTheory.End.one_asHom,
      HomologicalComplex.id_f, Category.comp_id]
    rw [← hτ]
    exact ιChainComplex_mem_subcomplexSmallChains (R := R) (U := U) τ))

private def subcomplexSubdivisionDepth (n : ℕ) (σ : (S : SSet) _⦋n⦌) : ℕ :=
  match n, σ with
  | 0, σ => subcomplexSubdivisionOrder R S U σ
  | n + 1, σ => max (subcomplexSubdivisionOrder R S U σ)
      (Finset.univ.sup fun j : Fin (n + 2) ↦
        subcomplexSubdivisionDepth n ((S : SSet).δ j σ))

private lemma subcomplexSubdivisionOrder_le_subcomplexSubdivisionDepth (n : ℕ)
    (σ : (S : SSet) _⦋n⦌) :
    subcomplexSubdivisionOrder R S U σ ≤ subcomplexSubdivisionDepth R S U n σ := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

private lemma subcomplexSubdivisionDepth_δ_le (n : ℕ) (σ : (S : SSet) _⦋n + 1⦌)
    (j : Fin (n + 2)) :
    subcomplexSubdivisionDepth R S U n ((S : SSet).δ j σ) ≤
      subcomplexSubdivisionDepth R S U (n + 1) σ := by
  rw [subcomplexSubdivisionDepth]
  exact le_max_of_le_right (Finset.le_sup (f := fun j : Fin (n + 2) ↦
    subcomplexSubdivisionDepth R S U n ((S : SSet).δ j σ)) (Finset.mem_univ j))

private lemma subcomplexSubdivisionDepth_eq_zero : ∀ (n : ℕ) (σ : (S : SSet) _⦋n⦌),
    σ.val ∈ (S ⊓ X.smallSingularSubcomplex U).obj (op ⦋n⦌) →
      subcomplexSubdivisionDepth R S U n σ = 0 := by
  intro n
  induction n with
  | zero => exact fun σ hσ ↦ subcomplexSubdivisionOrder_eq_zero R S U hσ
  | succ n ih =>
    intro σ hσ
    rw [subcomplexSubdivisionDepth, subcomplexSubdivisionOrder_eq_zero R S U hσ,
      Nat.max_eq_right (Nat.zero_le _)]
    exact Nat.le_zero.1 (Finset.sup_le fun j _ ↦
      (ih ((S : SSet).δ j σ)
        ((S ⊓ X.smallSingularSubcomplex U).map (SimplexCategory.δ j).op hσ)).le)

private def subcomplexSmallApproxHom (i j : ℕ) :
    ((S : SSet).chainComplex R).X i ⟶ ((S : SSet).chainComplex R).X j :=
  Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R i) fun σ ↦
    (S : SSet).ιChainComplex σ ≫
      ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow
        (subcomplexSubdivisionDepth R S U i σ)).hom i j

private lemma ιChainComplex_subcomplexSmallApproxHom {i j : ℕ} (σ : (S : SSet) _⦋i⦌) :
    (S : SSet).ιChainComplex σ ≫ subcomplexSmallApproxHom R S U i j =
      (S : SSet).ιChainComplex σ ≫
        ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow
          (subcomplexSubdivisionDepth R S U i σ)).hom i j :=
  Cofan.IsColimit.fac _ _ σ

private lemma subcomplexSmallApproxHom_eq_zero (i j : ℕ)
    (hij : ¬ (ComplexShape.down ℕ).Rel j i) :
    subcomplexSmallApproxHom R S U i j = 0 := by
  ext σ
  rw [ιChainComplex_subcomplexSmallApproxHom,
    ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow
      (subcomplexSubdivisionDepth R S U i σ)).zero i j hij]

/-- The small-chain approximation endomorphism on the chain complex of an affinely stable
subcomplex `S`: the chain map `1 - ∂D - D∂` built from the simplex-dependent iterated prism
operator `D` making every simplex and its faces subordinate to `U`. -/
def subcomplexSmallApprox :
    (S : SSet).chainComplex R ⟶ (S : SSet).chainComplex R :=
  𝟙 _ - Homotopy.nullHomotopicMap (subcomplexSmallApproxHom R S U)

private lemma subcomplexSmallApprox_f (n : ℕ) :
    (subcomplexSmallApprox R S U).f n = 𝟙 _ -
      (dNext n (subcomplexSmallApproxHom R S U) +
        prevD n (subcomplexSmallApproxHom R S U)) := by
  rw [subcomplexSmallApprox, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    (Homotopy.nullHomotopy _ (subcomplexSmallApproxHom_eq_zero R S U)).comm n]
  simp [Homotopy.nullHomotopy]

/-- The small-chain approximation on `(S : SSet).chainComplex R` is chain homotopic to the
identity. -/
def subcomplexSmallApproxHomotopy : Homotopy (𝟙 _) (subcomplexSmallApprox R S U) where
  hom := subcomplexSmallApproxHom R S U
  zero := subcomplexSmallApproxHom_eq_zero R S U
  comm n := by
    rw [subcomplexSmallApprox_f]
    abel

private lemma homOfLE_comp_subcomplexSmallApproxHom (i j : ℕ) :
    (SSet.chainComplexMap
        (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f i ≫
      subcomplexSmallApproxHom R S U i j = 0 := by
  ext τ
  simp only [← Category.assoc, SSet.ι_chainComplexMap_f, ιChainComplex_subcomplexSmallApproxHom,
    Homotopy.idPow_hom,
    subcomplexSubdivisionDepth_eq_zero R S U i
      ((homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)).app (op ⦋i⦌) τ)
      τ.property,
    Finset.range_zero, Finset.sum_empty, comp_zero]

/-- The small-chain approximation restricts to the identity on the subcomplex of chains
subordinate to `U`. -/
@[reassoc (attr := simp)]
lemma homOfLE_comp_subcomplexSmallApprox :
    SSet.chainComplexMap
        (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R ≫
      subcomplexSmallApprox R S U =
      SSet.chainComplexMap
        (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R := by
  ext n : 1
  have hd : (SSet.chainComplexMap
        (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f n ≫
      dNext n (subcomplexSmallApproxHom R S U) = 0 := by
    rw [dNext, AddMonoidHom.mk'_apply, ← Category.assoc, HomologicalComplex.Hom.comm,
      Category.assoc, homOfLE_comp_subcomplexSmallApproxHom, comp_zero]
  have hp : (SSet.chainComplexMap
        (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f n ≫
      prevD n (subcomplexSmallApproxHom R S U) = 0 := by
    rw [prevD, AddMonoidHom.mk'_apply, ← Category.assoc,
      homOfLE_comp_subcomplexSmallApproxHom, zero_comp]
  rw [HomologicalComplex.comp_f, subcomplexSmallApprox_f, Preadditive.comp_sub, Category.comp_id,
    Preadditive.comp_add, hd, hp, add_zero, sub_zero]

section Retraction

variable (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
include hU hcov

private lemma mem_subcomplexSmallChains_ιChainComplex_comp_idPow_hom_sub {n : ℕ}
    (σ : (S : SSet) _⦋n⦌) {m m' : ℕ} (hm' : subcomplexSubdivisionOrder R S U σ ≤ m')
    (hmm : m' ≤ m) :
    (S : SSet).ιChainComplex σ ≫
        (((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m).hom n (n + 1) -
          ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m').hom n (n + 1)) ∈
      subcomplexSmallChains R S U (n + 1) := by
  have hsum : ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m).hom n (n + 1) -
      ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m').hom n (n + 1) =
      ∑ k ∈ Finset.Ico m' m,
        ((CategoryTheory.End.of (TauCeti.subcomplexSubdivisionChainMap R S)) ^ k).asHom.f n ≫
          TauCeti.subcomplexPrismX R S n := by
    rw [Finset.sum_Ico_eq_sub _ hmm]
    simp
  rw [hsum, Preadditive.comp_sum]
  refine AddSubgroup.sum_mem _ fun k hk ↦ ?_
  rw [← Category.assoc]
  exact subcomplexSmallChains_comp_subcomplexPrismX
    (mem_subcomplexSmallChains_ιChainComplex_comp_pow R S U hU hcov σ
      (hm'.trans (Finset.mem_Ico.1 hk).1))

private theorem mem_subcomplexSmallChains_ιChainComplex_comp_subcomplexSmallApprox {n : ℕ}
    (σ : (S : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex σ ≫ (subcomplexSmallApprox R S U).f n ∈
      subcomplexSmallChains R S U n := by
  set m := subcomplexSubdivisionDepth R S U n σ
  have hprev : (S : SSet).ιChainComplex σ ≫
      (prevD n ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m).hom -
        prevD n (subcomplexSmallApproxHom R S U)) = 0 := by
    rw [Preadditive.comp_sub, Homotopy.prevD_chainComplex, Homotopy.prevD_chainComplex,
      ← Category.assoc, ← Category.assoc, ιChainComplex_subcomplexSmallApproxHom, sub_self]
  have hdnext : (S : SSet).ιChainComplex σ ≫
      (dNext n ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m).hom -
        dNext n (subcomplexSmallApproxHom R S U)) ∈ subcomplexSmallChains R S U n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Preadditive.comp_sub, Homotopy.dNext_succ_chainComplex,
        Homotopy.dNext_succ_chainComplex, ← Category.assoc, ← Category.assoc,
        SSet.ιChainComplex_d, Preadditive.sum_comp, Preadditive.sum_comp,
        ← Finset.sum_sub_distrib]
      refine AddSubgroup.sum_mem _ fun j _ ↦ ?_
      rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, ← smul_sub, ← Preadditive.comp_sub,
        Preadditive.comp_sub, ιChainComplex_subcomplexSmallApproxHom, ← Preadditive.comp_sub]
      exact AddSubgroup.zsmul_mem _
        (mem_subcomplexSmallChains_ιChainComplex_comp_idPow_hom_sub R S U hU hcov _
          (subcomplexSubdivisionOrder_le_subcomplexSubdivisionDepth R S U k _)
          (subcomplexSubdivisionDepth_δ_le R S U k σ j)) _
  have hf : (S : SSet).ιChainComplex σ ≫ (subcomplexSmallApprox R S U).f n =
      (S : SSet).ιChainComplex σ ≫
          ((CategoryTheory.End.of (TauCeti.subcomplexSubdivisionChainMap R S)) ^ m).asHom.f n +
        (S : SSet).ιChainComplex σ ≫
          (dNext n ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m).hom -
            dNext n (subcomplexSmallApproxHom R S U)) := by
    have hsplit : (subcomplexSmallApprox R S U).f n =
        ((CategoryTheory.End.of (TauCeti.subcomplexSubdivisionChainMap R S)) ^ m).asHom.f n +
          (dNext n ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m).hom -
            dNext n (subcomplexSmallApproxHom R S U)) +
          (prevD n ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m).hom -
            prevD n (subcomplexSmallApproxHom R S U)) := by
      rw [subcomplexSmallApprox_f, ← HomologicalComplex.id_f,
        ((TauCeti.subcomplexSubdivisionHomotopy R S).idPow m).comm n]
      abel
    rw [hsplit, Preadditive.comp_add, Preadditive.comp_add, hprev, add_zero]
  rw [hf]
  exact AddSubgroup.add_mem _ (mem_subcomplexSmallChains_ιChainComplex_comp_pow R S U hU hcov σ
    (subcomplexSubdivisionOrder_le_subcomplexSubdivisionDepth R S U n σ)) hdnext

private theorem exists_comp_eq_ιChainComplex_comp_subcomplexSmallApprox {n : ℕ}
    (σ : (S : SSet) _⦋n⦌) :
    ∃ g : R ⟶ ((↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R).X n,
      g ≫ (SSet.chainComplexMap
          (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f n =
        (S : SSet).ιChainComplex σ ≫ (subcomplexSmallApprox R S U).f n :=
  (mem_subcomplexSmallChains_iff _).1
    (mem_subcomplexSmallChains_ιChainComplex_comp_subcomplexSmallApprox R S U hU hcov σ)

private def subcomplexSmallRetractionX (n : ℕ) :
    ((S : SSet).chainComplex R).X n ⟶
      ((↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R).X n :=
  Cofan.IsColimit.desc ((S : SSet).isColimitChainComplexXCofan R n) fun σ ↦
    (exists_comp_eq_ιChainComplex_comp_subcomplexSmallApprox R S U hU hcov σ).choose

private lemma ιChainComplex_subcomplexSmallRetractionX {n : ℕ} (σ : (S : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex σ ≫ subcomplexSmallRetractionX R S U hU hcov n =
      (exists_comp_eq_ιChainComplex_comp_subcomplexSmallApprox R S U hU hcov σ).choose :=
  Cofan.IsColimit.fac _ _ σ

private lemma subcomplexSmallRetractionX_comp_homOfLE (n : ℕ) :
    subcomplexSmallRetractionX R S U hU hcov n ≫
        (SSet.chainComplexMap
          (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f n =
      (subcomplexSmallApprox R S U).f n := by
  ext σ
  rw [← Category.assoc, ιChainComplex_subcomplexSmallRetractionX]
  exact (exists_comp_eq_ιChainComplex_comp_subcomplexSmallApprox R S U hU hcov σ).choose_spec

/-- The retraction of the chain complex of an affinely stable subcomplex `S` onto the chains of
the subcomplex `S ⊓ X.smallSingularSubcomplex U` subordinate to an open cover `U`. -/
def subcomplexSmallRetraction :
    (S : SSet).chainComplex R ⟶
      (↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R where
  f := subcomplexSmallRetractionX R S U hU hcov
  comm' i j _ := by
    have := mono_chainComplexMap_f_homOfLE R
      (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S) j
    apply (cancel_mono ((SSet.chainComplexMap
      (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f j)).1
    rw [Category.assoc, ← HomologicalComplex.Hom.comm, ← Category.assoc,
      subcomplexSmallRetractionX_comp_homOfLE, Category.assoc,
      subcomplexSmallRetractionX_comp_homOfLE, HomologicalComplex.Hom.comm]

/-- Postcomposing the small-chain retraction with the inclusion yields the small-chain
approximation endomorphism. -/
@[reassoc (attr := simp)]
lemma subcomplexSmallRetraction_comp_homOfLE :
    subcomplexSmallRetraction R S U hU hcov ≫
        SSet.chainComplexMap (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R =
      subcomplexSmallApprox R S U := by
  ext n : 1
  exact subcomplexSmallRetractionX_comp_homOfLE R S U hU hcov n

/-- Precomposing the small-chain retraction with the inclusion yields the identity. -/
@[reassoc (attr := simp)]
lemma homOfLE_comp_subcomplexSmallRetraction :
    SSet.chainComplexMap (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R ≫
        subcomplexSmallRetraction R S U hU hcov =
      𝟙 _ := by
  have : ∀ n, Mono ((SSet.chainComplexMap
      (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R).f n) :=
    fun n ↦ mono_chainComplexMap_f_homOfLE R inf_le_left n
  have : Mono (SSet.chainComplexMap
      (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R) :=
    HomologicalComplex.mono_of_mono_f _ inferInstance
  apply (cancel_mono (SSet.chainComplexMap
    (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R)).1
  rw [Category.assoc, subcomplexSmallRetraction_comp_homOfLE,
    homOfLE_comp_subcomplexSmallApprox, Category.id_comp]

/-- **The small-chain deformation retraction on an affinely stable subcomplex.** For an open
cover `U` of `X` and an affinely stable subcomplex `S`, the inclusion of the `U`-small simplices
`S ⊓ X.smallSingularSubcomplex U ≤ S` induces a chain homotopy equivalence whose inverse is the
strict retraction `SSet.Subcomplex.subcomplexSmallRetraction`. -/
def subcomplexSmallChainHomotopyEquiv :
    HomotopyEquiv ((↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R)
      ((S : SSet).chainComplex R) where
  hom := SSet.chainComplexMap (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R
  inv := subcomplexSmallRetraction R S U hU hcov
  homotopyHomInvId := Homotopy.ofEq (homOfLE_comp_subcomplexSmallRetraction R S U hU hcov)
  homotopyInvHomId := (Homotopy.ofEq (subcomplexSmallRetraction_comp_homOfLE R S U hU hcov)).trans
    (subcomplexSmallApproxHomotopy R S U).symm

/-- The forward morphism of `subcomplexSmallChainHomotopyEquiv` is the chain map induced by the
subcomplex inclusion. -/
@[simp]
lemma subcomplexSmallChainHomotopyEquiv_hom :
    (subcomplexSmallChainHomotopyEquiv R S U hU hcov).hom =
      SSet.chainComplexMap (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R := by
  simp [subcomplexSmallChainHomotopyEquiv]

/-- The homotopy inverse of `subcomplexSmallChainHomotopyEquiv` is the small-chain retraction. -/
@[simp]
lemma subcomplexSmallChainHomotopyEquiv_inv :
    (subcomplexSmallChainHomotopyEquiv R S U hU hcov).inv =
      subcomplexSmallRetraction R S U hU hcov := by
  simp [subcomplexSmallChainHomotopyEquiv]

/-- The isomorphism on homology induced by restricting an affinely stable subcomplex `S` to its
simplices subordinate to an open cover `U`. -/
def subcomplexSmallHomologyIso [CategoryWithHomology C] (n : ℕ) :
    ((↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R).homology n ≅
      ((S : SSet).chainComplex R).homology n :=
  (subcomplexSmallChainHomotopyEquiv R S U hU hcov).toHomologyIso n

/-- The forward morphism of `subcomplexSmallHomologyIso` is the homology map of the inclusion. -/
@[simp]
lemma subcomplexSmallHomologyIso_hom [CategoryWithHomology C] (n : ℕ) :
    (subcomplexSmallHomologyIso R S U hU hcov n).hom =
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap
          (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R) n := by
  simp [subcomplexSmallHomologyIso, HomotopyEquiv.toHomologyIso]

/-- The inverse morphism of `subcomplexSmallHomologyIso` is the homology map of the small-chain
retraction. -/
@[simp]
lemma subcomplexSmallHomologyIso_inv [CategoryWithHomology C] (n : ℕ) :
    (subcomplexSmallHomologyIso R S U hU hcov n).inv =
      HomologicalComplex.homologyMap (subcomplexSmallRetraction R S U hU hcov) n := by
  simp [subcomplexSmallHomologyIso, HomotopyEquiv.toHomologyIso]

/-- Restricting the chains of an affinely stable subcomplex to the simplices subordinate to an
open cover induces an isomorphism on homology in every degree. -/
theorem isIso_homologyMap_inf_smallSingularSubcomplex_homOfLE [CategoryWithHomology C] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap
        (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R) n) := by
  rw [← subcomplexSmallHomologyIso_hom R S U hU hcov n]
  infer_instance

/-- The inclusion of the `U`-small simplices of an affinely stable subcomplex induces a
quasi-isomorphism of chain complexes. -/
theorem quasiIso_chainComplexMap_inf_smallSingularSubcomplex_homOfLE [CategoryWithHomology C] :
    QuasiIso (SSet.chainComplexMap
      (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S)) R) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_homologyMap_inf_smallSingularSubcomplex_homOfLE R S U hU hcov n

end Retraction

end SmallChains

section Cohomology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{w}} (S : (TopCat.toSSet.obj X).Subcomplex) [S.IsAffineStable]
  {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)

/-- The isomorphism on cohomology induced by restricting cochains on an affinely stable subcomplex
`S` to the simplices subordinate to an open cover `U`. -/
def subcomplexSmallCohomologyIso (n : ℕ) :
    (((S : SSet).chainComplex R).linearYonedaObj k M).homology n ≅
      (((↑(S ⊓ X.smallSingularSubcomplex U) : SSet).chainComplex R).linearYonedaObj k M).homology
        n :=
  ((subcomplexSmallChainHomotopyEquiv R S U hU hcov).linearYonedaFunctorMap k M).toHomologyIso n

/-- The forward morphism of `subcomplexSmallCohomologyIso` is the cohomology map induced by the
inclusion of the `U`-small simplices of `S`. -/
@[simp]
lemma subcomplexSmallCohomologyIso_hom (n : ℕ) :
    (subcomplexSmallCohomologyIso R k M S U hU hcov n).hom =
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R) (k := k) (M := M)
          (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S))) n := by
  simp only [subcomplexSmallCohomologyIso, HomotopyEquiv.toHomologyIso,
    HomotopyEquiv.linearYonedaFunctorMap_hom, subcomplexSmallChainHomotopyEquiv_hom]
  rfl

include hU hcov in
/-- Restricting cochains on an affinely stable subcomplex `S` to the simplices subordinate to an
open cover `U` is a quasi-isomorphism. -/
theorem quasiIso_cochainComplexMap_inf_smallSingularSubcomplex_homOfLE :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M)
      (homOfLE (inf_le_left : S ⊓ X.smallSingularSubcomplex U ≤ S))) := by
  have := ((subcomplexSmallChainHomotopyEquiv R S U hU hcov).linearYonedaFunctorMap
    k M).quasiIso_hom
  rwa [HomotopyEquiv.linearYonedaFunctorMap_hom, subcomplexSmallChainHomotopyEquiv_hom] at this

end Cohomology

end SSet.Subcomplex
