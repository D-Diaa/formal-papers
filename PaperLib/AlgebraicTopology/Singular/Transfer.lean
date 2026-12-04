module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.Transfer.Composition
public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic

import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.Singular.Coinvariants
import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
import TauCeti.Geometry.Sphere.Circle

/-!
# Singular Homology Transfer, Maschke Splitting, and Quotient Covering Invariants

Building on `TauCeti.AlgebraicTopology.Singular.Transfer`, `Coinvariants`, and `Invariants`, this
module develops degree-wise singular homology transfer `H_n(B; R) ⟶ H_n(E; R)` for finite-fiber
covering maps `p : E ⟶ B`, normalized transfer sections when `d • 𝟙 R` is invertible, identity and
tower functoriality, Cartesian pullback base change on chains and homology, deck invariance and
torsion/norm annihilation, Maschke kernel-sequence splittings and binary biproducts
`H_n(E; R) ≅ H_n(B; R) ⊞ kernel p_*`, division-ring Betti monotonicity `b_n(B; K) ≤ b_n(E; K)`,
explicit `G`-invariant submodule equivalences `H_n(B; M) ≃ₗ[k] H_n(E; M)^G` with idempotent
Reynolds projections, and two-sheeted sphere/circle quotient covering witnesses.

## Main declarations

- `IsCoveringMap.singularHomologyTransfer`, `IsCoveringMap.normalizedSingularHomologyTransfer`
- `IsCoveringMap.singularTransfer_id`, `IsCoveringMap.singularHomologyTransfer_id`,
  `IsCoveringMap.singularHomologyTransfer_comp`, `IsCoveringMap.singularTransfer_pullback`,
  `IsCoveringMap.singularHomologyTransfer_pullback`
- `IsCoveringMap.singularHomologyTransfer_comp_map_of_comp_eq`,
  `IsCoveringMap.singularHomologyTransfer_comp_map`,
  `IsCoveringMap.nsmul_eq_zero_of_mem_ker_singularHomologyTransfer`,
  `IsQuotientCoveringMap.map_comp_singularHomologyTransfer`,
  `IsQuotientCoveringMap.sum_deck_eq_zero_of_mem_ker_singularHomologyMap`
- `IsCoveringMap.normalizedSingularHomologyTransfer_comp_map`,
  `IsCoveringMap.isSplitMono_singularHomologyTransfer`,
  `IsCoveringMap.isSplitEpi_singularHomologyMap`, `IsCoveringMap.singularHomologyKernelSplitting`,
  `IsCoveringMap.singularHomologySplittingIso`, `IsCoveringMap.bettiNumber_le_of_ne_zero`
- `IsQuotientCoveringMap.singularHomologyInvariantSubmodule`,
  `IsQuotientCoveringMap.singularHomologyInvariantLinearEquiv`,
  `IsQuotientCoveringMap.reynoldsHomologyProj`, `IsQuotientCoveringMap.range_reynoldsHomologyProj`,
  `IsQuotientCoveringMap.ker_reynoldsHomologyProj`
- `TauCeti.RealProjectiveSpace.bettiNumber_rat_two_lt_sphere`,
  `TauCeti.bettiNumber_rat_circle_one`, `TauCeti.not_surjective_singularHomologyMap_circle_sq_int`
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial TauCeti TauCeti.TopCat

universe w v u

namespace IsCoveringMap

/-! ### Singular homology transfer and normalized splitting section -/

section Defs

variable {E B : TopCat.{w}} {p : E ⟶ B}
  {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C]

/-- **Singular homology transfer** `H_n(B; R) ⟶ H_n(E; R)` of a covering map `p : E ⟶ B` with
finite fibers, induced in degree `n` by `hp.singularTransfer hfin R`. -/
def singularHomologyTransfer (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (R : C) (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).obj B ⟶ ((singularHomologyFunctor C n).obj R).obj E :=
  HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n

/-- Definitional unfolding of `IsCoveringMap.singularHomologyTransfer`. -/
theorem singularHomologyTransfer_def (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (R : C) (n : ℕ) :
    hp.singularHomologyTransfer hfin R n =
      HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n := by rfl

/-- Rewriting `HomologicalComplex.homologyMap` of `singularTransfer` as
`singularHomologyTransfer`. -/
@[simp, grind =] theorem homologyMap_singularTransfer (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (R : C) (n : ℕ) :
    HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n =
      hp.singularHomologyTransfer hfin R n := by rfl

/-- Additivity of singular chains and homology transports invertibility of `d • 𝟙 R` to
invertibility of `d • 𝟙 H_n(X; R)` for every space `X : TopCat.{w}` and degree `n : ℕ`. -/
instance isIso_nsmul_id_singularHomology (X : TopCat.{w}) (R : C) (d n : ℕ) [IsIso (d • 𝟙 R)] :
    IsIso (d • 𝟙 (((singularHomologyFunctor C n).obj R).obj X)) :=
  (singularChainComplexFunctor C ⋙ (evaluation _ _).obj X ⋙
    HomologicalComplex.homologyFunctor C _ n).isIso_smul_id_obj d R

/-- **Normalized singular homology transfer** `H_n(B; R) ⟶ H_n(E; R)` when `[IsIso (d • 𝟙 R)]`,
defined by scaling `H_n(B; R)` by `(d • 𝟙 H_n(B; R))⁻¹` followed by `singularHomologyTransfer`. -/
def normalizedSingularHomologyTransfer (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (R : C) (d n : ℕ) [IsIso (d • 𝟙 R)] :
    ((singularHomologyFunctor C n).obj R).obj B ⟶ ((singularHomologyFunctor C n).obj R).obj E :=
  inv (d • 𝟙 (((singularHomologyFunctor C n).obj R).obj B)) ≫ hp.singularHomologyTransfer hfin R n

/-- Definitional unfolding of `IsCoveringMap.normalizedSingularHomologyTransfer`. -/
theorem normalizedSingularHomologyTransfer_def (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) (d n : ℕ) [IsIso (d • 𝟙 R)] :
    hp.normalizedSingularHomologyTransfer hfin R d n =
      inv (d • 𝟙 (((singularHomologyFunctor C n).obj R).obj B)) ≫
        hp.singularHomologyTransfer hfin R n := by rfl

/-- Pre-composing `singularHomologyTransfer` with `(d • 𝟙 H_n(B; R))⁻¹` equals post-composing with
`(d • 𝟙 H_n(E; R))⁻¹`. -/
theorem normalizedSingularHomologyTransfer_eq_comp_inv (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) (d n : ℕ) [IsIso (d • 𝟙 R)] :
    hp.normalizedSingularHomologyTransfer hfin R d n =
      hp.singularHomologyTransfer hfin R n ≫
        inv (d • 𝟙 (((singularHomologyFunctor C n).obj R).obj E)) :=
  (Linear.comp_inv_smul_id (hp.singularHomologyTransfer hfin R n) d).symm

/-- Multiplying `normalizedSingularHomologyTransfer` by `d` recovers `singularHomologyTransfer`. -/
@[simp, grind =] theorem nsmul_normalizedSingularHomologyTransfer (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) (d n : ℕ) [IsIso (d • 𝟙 R)] :
    d • hp.normalizedSingularHomologyTransfer hfin R d n =
      hp.singularHomologyTransfer hfin R n := by
  have hid : d • inv (d • 𝟙 (((singularHomologyFunctor C n).obj R).obj B)) =
      𝟙 (((singularHomologyFunctor C n).obj R).obj B) := by
    rw [← Category.id_comp (inv (d • 𝟙 _)), ← Preadditive.nsmul_comp, IsIso.hom_inv_id]
  rw [normalizedSingularHomologyTransfer_def, ← Preadditive.nsmul_comp, hid, Category.id_comp]

end Defs

/-! ### Identity, tower composition, and Cartesian pullback base change -/

section Functoriality

/-- Every fiber of `𝟙 B` in `TopCat` is finite. -/
theorem finite_fiber_id (B : TopCat.{w}) (b : B) : Finite ↥((𝟙 B : B ⟶ B) ⁻¹' {b}) :=
  Set.finite_singleton b

section Chains

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- **Identity law for chain-level singular transfer**: the transfer of `𝟙 B : B ⟶ B` is `𝟙`. -/
@[simp, grind =]
theorem singularTransfer_id {B : TopCat.{w}} (hp : IsCoveringMap (𝟙 B : B ⟶ B))
    (hfin : ∀ b, Finite ↥((𝟙 B : B ⟶ B) ⁻¹' {b})) (R : C) :
    hp.singularTransfer hfin R = 𝟙 ((TopCat.toSSet.obj B).chainComplex R) := by
  ext n σ
  rw [ιChainComplex_singularTransfer_f, HomologicalComplex.id_f, Category.comp_id]
  have hset : (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset = {σ} := by
    ext τ
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_singleton, TopCat.toSSet.map_id, NatTrans.id_app]
    rfl
  rw [hset, Finset.sum_singleton]

/-- **Pullback bijection on singular simplex lifts**: in a commutative square `p' ≫ f = g ≫ p` of
covering maps where `g` restricts to a bijection `p' ⁻¹' {b'} → p ⁻¹' {f b'}` on every fiber,
postcomposition with `g` maps the lifts of `σ` along `p'` bijectively onto those of `f ∘ σ` along
`p`. -/
theorem bijOn_toSSet_map_app_of_pullback {E' B' E B : TopCat.{w}}
    {p' : E' ⟶ B'} {p : E ⟶ B} {f : B' ⟶ B} {g : E' ⟶ E}
    (hp' : IsCoveringMap p') (hp : IsCoveringMap p) (hcomm : p' ≫ f = g ≫ p)
    (hbij : ∀ b' : B', Set.BijOn g (p' ⁻¹' {b'}) (p ⁻¹' {f b'}))
    {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj B').obj n) :
    Set.BijOn ((TopCat.toSSet.map g).app n)
      ((TopCat.toSSet.map p').app n ⁻¹' {σ})
      ((TopCat.toSSet.map p).app n ⁻¹' {(TopCat.toSSet.map f).app n σ}) := by
  let x : SimplexCategory.toTop.{w}.obj n.unop := SimplexCategory.toTopInitialVertex _
  have hx' := hp'.bijOn_simplexMap_apply σ x
  have hfx : simplexMap ((TopCat.toSSet.map f).app n σ) x = f (simplexMap σ x) := by
    simp [simplexMap_app]
  have hx : Set.BijOn (fun τ ↦ simplexMap τ x)
      ((TopCat.toSSet.map p).app n ⁻¹' {(TopCat.toSSet.map f).app n σ})
      (p ⁻¹' {f (simplexMap σ x)}) := by
    simpa only [hfx] using hp.bijOn_simplexMap_apply ((TopCat.toSSet.map f).app n σ) x
  have hfib := hbij (simplexMap σ x)
  have eval_g (τ' : (TopCat.toSSet.obj E').obj n) :
      simplexMap ((TopCat.toSSet.map g).app n τ') x = g (simplexMap τ' x) := by
    simp [simplexMap_app]
  have hmaps : Set.MapsTo ((TopCat.toSSet.map g).app n)
      ((TopCat.toSSet.map p').app n ⁻¹' {σ})
      ((TopCat.toSSet.map p).app n ⁻¹' {(TopCat.toSSet.map f).app n σ}) := by
    intro τ' hτ'
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hτ' ⊢
    rw [← hτ', ← NatTrans.comp_app_apply, ← Functor.map_comp, ← hcomm,
      Functor.map_comp, NatTrans.comp_app_apply]
  refine ⟨hmaps, fun τ₁ hτ₁ τ₂ hτ₂ h ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hev : g (simplexMap τ₁ x) = g (simplexMap τ₂ x) := by
      simpa only [eval_g] using congrArg (fun ρ ↦ simplexMap ρ x) h
    exact hx'.injOn hτ₁ hτ₂ (hfib.injOn (hx'.mapsTo hτ₁) (hx'.mapsTo hτ₂) hev)
  · obtain ⟨e', he', hge'⟩ := hfib.surjOn (hx.mapsTo hτ)
    obtain ⟨τ', hτ', hτ'x⟩ := hx'.surjOn he'
    have hτ'x' : simplexMap τ' x = e' := hτ'x
    refine ⟨τ', hτ', hx.injOn (hmaps hτ') hτ ?_⟩
    rw [eval_g, hτ'x', hge']

/-- **Cartesian pullback base change on singular chains**: for a commutative square
`p' ≫ f = g ≫ p` of finite-fiber covering maps whose top map `g` restricts to a bijection between
corresponding fibers over every `b' : B'`, `τ_{p'} ≫ g_# = f_# ≫ τ_p` on singular chains. -/
@[reassoc]
theorem singularTransfer_pullback {E' B' E B : TopCat.{w}}
    {p' : E' ⟶ B'} {p : E ⟶ B} {f : B' ⟶ B} {g : E' ⟶ E}
    (hp' : IsCoveringMap p') (hp : IsCoveringMap p)
    (hfin' : ∀ b', Finite ↥(p' ⁻¹' {b'})) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (hcomm : p' ≫ f = g ≫ p)
    (hbij : ∀ b' : B', Set.BijOn g (p' ⁻¹' {b'}) (p ⁻¹' {f b'})) (R : C) :
    hp'.singularTransfer hfin' R ≫ SSet.chainComplexMap (TopCat.toSSet.map g) R =
      SSet.chainComplexMap (TopCat.toSSet.map f) R ≫ hp.singularTransfer hfin R := by
  ext n σ
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ιChainComplex_singularTransfer_f_assoc, Preadditive.sum_comp,
    SSet.ι_chainComplexMap_f_assoc, ιChainComplex_singularTransfer_f]
  simp only [SSet.ι_chainComplexMap_f]
  have hb := bijOn_toSSet_map_app_of_pullback hp' hp hcomm hbij σ
  refine Finset.sum_nbij ((TopCat.toSSet.map g).app _)
    (fun τ' hτ' ↦ (Set.Finite.mem_toFinset _).mpr (hb.mapsTo ((Set.Finite.mem_toFinset _).mp hτ')))
    (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ hb.injOn ((Set.Finite.mem_toFinset _).mp hτ₁)
      ((Set.Finite.mem_toFinset _).mp hτ₂) h)
    (fun τ hτ ↦ ?_) fun _ _ ↦ rfl
  obtain ⟨τ', hτ', rfl⟩ := hb.surjOn ((Set.Finite.mem_toFinset _).mp hτ)
  exact ⟨τ', (Set.Finite.mem_toFinset _).mpr hτ', rfl⟩

end Chains

section Homology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C]

/-- **Identity law for singular homology transfer**: the homology transfer of `𝟙 B : B ⟶ B` is `𝟙`
on `H_n(B; R)`. -/
@[simp, grind =]
theorem singularHomologyTransfer_id {B : TopCat.{w}} (hp : IsCoveringMap (𝟙 B : B ⟶ B))
    (hfin : ∀ b, Finite ↥((𝟙 B : B ⟶ B) ⁻¹' {b})) (R : C) (n : ℕ) :
    hp.singularHomologyTransfer hfin R n = 𝟙 (((singularHomologyFunctor C n).obj R).obj B) := by
  rw [singularHomologyTransfer_def, singularTransfer_id, HomologicalComplex.homologyMap_id]
  rfl

/-- **Tower composition of singular homology transfer**: for composable finite-fiber covering maps
`E ⟶ B ⟶ X`, the homology transfer of `p ≫ q` factors as `τ_{q, n} ≫ τ_{p, n}`. -/
theorem singularHomologyTransfer_comp {E B X : TopCat.{w}} {p : E ⟶ B} {q : B ⟶ X}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hfinp : ∀ b, Finite ↥(p ⁻¹' {b})) (hfinq : ∀ x, Finite ↥(q ⁻¹' {x}))
    (R : C) (n : ℕ) :
    (hq.comp hp fun _ ↦ Set.toFinite _).singularHomologyTransfer
        (TopCat.Hom.finite_fibers_comp p q hfinp hfinq) R n =
      hq.singularHomologyTransfer hfinq R n ≫ hp.singularHomologyTransfer hfinp R n :=
  hp.homologyMap_singularTransfer_comp hq hfinp hfinq R n

/-- **Cartesian pullback base change on singular homology**: for a commutative square
`p' ≫ f = g ≫ p` of finite-fiber covering maps whose top map `g` restricts to a bijection between
fibers over every `b' : B'`, `τ_{p', n} ≫ g_* = f_* ≫ τ_{p, n}` in `H_n(-; R)`. -/
@[reassoc]
theorem singularHomologyTransfer_pullback {E' B' E B : TopCat.{w}}
    {p' : E' ⟶ B'} {p : E ⟶ B} {f : B' ⟶ B} {g : E' ⟶ E}
    (hp' : IsCoveringMap p') (hp : IsCoveringMap p)
    (hfin' : ∀ b', Finite ↥(p' ⁻¹' {b'})) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (hcomm : p' ≫ f = g ≫ p)
    (hbij : ∀ b' : B', Set.BijOn g (p' ⁻¹' {b'}) (p ⁻¹' {f b'})) (R : C) (n : ℕ) :
    hp'.singularHomologyTransfer hfin' R n ≫ ((singularHomologyFunctor C n).obj R).map g =
      ((singularHomologyFunctor C n).obj R).map f ≫ hp.singularHomologyTransfer hfin R n := by
  change HomologicalComplex.homologyMap (hp'.singularTransfer hfin' R) n ≫
      HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map g) R) n =
    HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) R) n ≫
      HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    singularTransfer_pullback hp' hp hfin' hfin hcomm hbij R]

/-- **Deck-transformation invariance of singular homology transfer**: for every bijective
continuous self-map `γ : E ⟶ E` over `B` (`γ ≫ p = p`), `τ_{p, n} ≫ γ_* = τ_{p, n}`. -/
@[reassoc]
theorem singularHomologyTransfer_comp_map_of_comp_eq {E B : TopCat.{w}} {p : E ⟶ B}
    (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C)
    {γ : E ⟶ E} (hγ : Function.Bijective γ) (hγp : γ ≫ p = p) (n : ℕ) :
    hp.singularHomologyTransfer hfin R n ≫ ((singularHomologyFunctor C n).obj R).map γ =
      hp.singularHomologyTransfer hfin R n :=
  hp.homologyMap_singularTransfer_comp_homologyMap_of_comp_eq hfin R hγ hγp n

/-- **Variable-degree projection-transfer formula** packaged via `singularHomologyTransfer`:
`τ_{p, n} ≫ p_*` equals the homology map of `singularChainLocallyConstantNsmul R hp.degree`. -/
@[reassoc]
theorem singularHomologyTransfer_comp_map_eq_locallyConstantNsmul {E B : TopCat.{w}} {p : E ⟶ B}
    (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) (n : ℕ) :
    hp.singularHomologyTransfer hfin R n ≫ ((singularHomologyFunctor C n).obj R).map p =
      HomologicalComplex.homologyMap (singularChainLocallyConstantNsmul R hp.degree) n :=
  hp.homologyMap_singularTransfer_comp_homologyMap_eq_locallyConstantNsmul hfin R n

/-- **Constant-degree projection-transfer identity**: when every fiber of `p : E ⟶ B` has
cardinality `d`, `τ_{p, n} ≫ p_* = d • 𝟙 H_n(B; R)`. -/
@[reassoc]
theorem singularHomologyTransfer_comp_map {E B : TopCat.{w}} {p : E ⟶ B}
    (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ}
    (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) (n : ℕ) :
    hp.singularHomologyTransfer hfin R n ≫ ((singularHomologyFunctor C n).obj R).map p =
      d • 𝟙 (((singularHomologyFunctor C n).obj R).obj B) :=
  hp.homologyMap_singularTransfer_comp_homologyMap hfin R hd n

end Homology

section TorsionAnnihilation

/-- **`d`-torsion annihilation on the kernel of transfer**: for a `d`-sheeted covering `p : E ⟶ B`,
any ring `k`, any `k`-module `M`, and any `β ∈ ker (τ_{p, n})`, one has `d • β = 0`. -/
theorem nsmul_eq_zero_of_mem_ker_singularHomologyTransfer {E B : TopCat.{w}} {p : E ⟶ B}
    (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    {k : Type u} [Ring k] (M : ModuleCat.{w} k) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) {β : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B}
    (hβ : β ∈ LinearMap.ker (hp.singularHomologyTransfer hfin M n).hom) :
    d • β = 0 := by
  have hcomp := congrArg (fun f ↦ f.hom β) (hp.singularHomologyTransfer_comp_map hfin M hd n)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.mem_ker.mp hβ, map_zero,
    ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
  exact hcomp.symm

end TorsionAnnihilation

end Functoriality

end IsCoveringMap

namespace IsQuotientCoveringMap

open IsCoveringMap

/-! ### Finite quotient covering deck-sum formula and norm annihilation -/

section QuotientFormulas

variable {E B : TopCat.{w}} {p : E ⟶ B} {G : Type*} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G)

/-- Continuous deck-transformation morphism `g • · : E ⟶ E` in `TopCat` associated to `g : G`. -/
def deckHom (g : G) : E ⟶ E :=
  TopCat.ofHom ⟨(g • ·), hG.continuous_const_smul g⟩

/-- Evaluation of the deck morphism `hG.deckHom g` at `e : E`. -/
@[simp, grind =] theorem deckHom_apply (g : G) (e : E) : hG.deckHom g e = g • e := by rfl

/-- Every deck morphism commutes with the covering projection `p`. -/
@[reassoc (attr := simp)]
theorem deckHom_comp (g : G) : hG.deckHom g ≫ p = p := TopCat.ext fun _ ↦ hG.map_smul g

/-- Every deck morphism `hG.deckHom g` is bijective on the underlying space `E`. -/
theorem bijective_deckHom (g : G) : Function.Bijective (hG.deckHom g) := MulAction.bijective g

/-- The deck morphism of the identity element `1 : G` is the identity morphism `𝟙 E`. -/
@[simp] theorem deckHom_one : hG.deckHom 1 = 𝟙 E := TopCat.ext fun e ↦ one_smul G e

/-- Composition law for deck morphisms: `hG.deckHom (g₁ * g₂) = hG.deckHom g₂ ≫ hG.deckHom g₁`. -/
@[simp] theorem deckHom_mul (g₁ g₂ : G) : hG.deckHom (g₁ * g₂) = hG.deckHom g₂ ≫ hG.deckHom g₁ :=
  TopCat.ext fun e ↦ mul_smul g₁ g₂ e

include hG in
/-- Every fiber of a finite quotient covering `p : E ⟶ B` with group `G` has cardinality
`Fintype.card G`. -/
theorem natCard_fiber_eq_card [Fintype G] (b : B) :
    Nat.card ↥(p ⁻¹' {b}) = Fintype.card G := by
  obtain ⟨e, he⟩ := hG.toIsQuotientMap.surjective b
  rw [Nat.card_congr (hG.fiberEquivGroup ⟨e, he⟩), Nat.card_eq_fintype_card]

/-- **Quotient-covering transfer-projection norm identity on homology**: for a finite group `G`
acting via a quotient covering `p : E ⟶ B`, `p_* ≫ τ_{p, n} = ∑ g : G, g_*` on `H_n(E; R)`. -/
@[reassoc]
theorem map_comp_singularHomologyTransfer [Fintype G]
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).map p ≫
        hG.isCoveringMap.singularHomologyTransfer hG.finite_fiber R n =
      ∑ g : G, ((singularHomologyFunctor C n).obj R).map (hG.deckHom g) := by
  have hchain : SSet.chainComplexMap (TopCat.toSSet.map p) R ≫
      hG.isCoveringMap.singularTransfer hG.finite_fiber R =
        ∑ g : G, SSet.chainComplexMap (TopCat.toSSet.map (hG.deckHom g)) R :=
    hG.chainComplexMap_comp_singularTransfer R
  change (HomologicalComplex.homologyFunctor C _ n).map
        (SSet.chainComplexMap (TopCat.toSSet.map p) R) ≫
      (HomologicalComplex.homologyFunctor C _ n).map
        (hG.isCoveringMap.singularTransfer hG.finite_fiber R) =
    ∑ g : G, (HomologicalComplex.homologyFunctor C _ n).map
      (SSet.chainComplexMap (TopCat.toSSet.map (hG.deckHom g)) R)
  rw [← Functor.map_comp, hchain, Functor.map_sum]

/-- **Norm annihilation on `ker p_*`**: for a finite quotient covering `p : E ⟶ B` with group `G`,
every homology class `α ∈ ker (p_* : H_n(E; M) → H_n(B; M))` satisfies `∑ g : G, g_* α = 0`. -/
theorem sum_deck_eq_zero_of_mem_ker_singularHomologyMap [Fintype G]
    {k : Type u} [Ring k] (M : ModuleCat.{w} k) (n : ℕ)
    {α : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E}
    (hα : α ∈ LinearMap.ker (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom) :
    ∑ g : G, (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map (hG.deckHom g)).hom α =
      0 := by
  have h := congrArg (fun f ↦ f.hom α) (hG.map_comp_singularHomologyTransfer M n)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.mem_ker.mp hα, map_zero,
    ModuleCat.hom_sum, LinearMap.sum_apply] at h
  exact h.symm

end QuotientFormulas

end IsQuotientCoveringMap

namespace IsCoveringMap

/-! ### Maschke biproduct splitting and Betti-number monotonicity -/

section MaschkeSplitting

variable {E B : TopCat.{w}} {p : E ⟶ B}
  {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- **Section identity for normalized transfer**: on a `d`-sheeted covering with
`[IsIso (d • 𝟙 R)]`, `normalizedSingularHomologyTransfer` is a section of `p_*` in degree `n`. -/
@[reassoc (attr := simp)]
theorem normalizedSingularHomologyTransfer_comp_map (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    hp.normalizedSingularHomologyTransfer hfin R d n ≫
        ((singularHomologyFunctor C n).obj R).map p =
      𝟙 (((singularHomologyFunctor C n).obj R).obj B) := by
  rw [normalizedSingularHomologyTransfer_def, Category.assoc,
    hp.singularHomologyTransfer_comp_map hfin R hd n, IsIso.inv_hom_id]

/-- Explicit `SplitMono` structure on `normalizedSingularHomologyTransfer`, retracted by `p_*`. -/
def singularHomologyNormalizedTransferSplitMono (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    SplitMono (hp.normalizedSingularHomologyTransfer hfin R d n) where
  retraction := ((singularHomologyFunctor C n).obj R).map p
  id := hp.normalizedSingularHomologyTransfer_comp_map hfin R hd n

/-- When `[IsIso (d • 𝟙 R)]`, `normalizedSingularHomologyTransfer` is a split monomorphism. -/
theorem isSplitMono_normalizedSingularHomologyTransfer (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    IsSplitMono (hp.normalizedSingularHomologyTransfer hfin R d n) :=
  ⟨⟨hp.singularHomologyNormalizedTransferSplitMono hfin R hd n⟩⟩

/-- Explicit `SplitMono` structure on `singularHomologyTransfer` with retraction
`p_* ≫ (d • 𝟙 H_n(B; R))⁻¹`. -/
def singularHomologyTransferSplitMono (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    SplitMono (hp.singularHomologyTransfer hfin R n) where
  retraction := ((singularHomologyFunctor C n).obj R).map p ≫
    inv (d • 𝟙 (((singularHomologyFunctor C n).obj R).obj B))
  id := by rw [← Category.assoc, hp.singularHomologyTransfer_comp_map hfin R hd n, IsIso.hom_inv_id]

/-- When `[IsIso (d • 𝟙 R)]`, `singularHomologyTransfer` is a split monomorphism in `C`. -/
theorem isSplitMono_singularHomologyTransfer (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    IsSplitMono (hp.singularHomologyTransfer hfin R n) :=
  ⟨⟨hp.singularHomologyTransferSplitMono hfin R hd n⟩⟩

/-- Explicit `SplitEpi` structure on `p_* : H_n(E; R) ⟶ H_n(B; R)` with section
`normalizedSingularHomologyTransfer`. -/
def singularHomologyMapSplitEpi (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    SplitEpi (((singularHomologyFunctor C n).obj R).map p) where
  section_ := hp.normalizedSingularHomologyTransfer hfin R d n
  id := hp.normalizedSingularHomologyTransfer_comp_map hfin R hd n

/-- When `[IsIso (d • 𝟙 R)]`, `p_* : H_n(E; R) ⟶ H_n(B; R)` is a split epimorphism in `C`. -/
theorem isSplitEpi_singularHomologyMap (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    IsSplitEpi (((singularHomologyFunctor C n).obj R).map p) :=
  ⟨⟨hp.singularHomologyMapSplitEpi hfin R hd n⟩⟩

/-- **Maschke splitting of the singular homology kernel sequence**: in any abelian category `C`
with coproducts where `[IsIso (d • 𝟙 R)]`, `ShortComplex.kernelSequence p_*` splits via the
normalized transfer section. -/
def singularHomologyKernelSplitting (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    (ShortComplex.kernelSequence (((singularHomologyFunctor C n).obj R).map p)).Splitting :=
  ShortComplex.Splitting.ofExactOfSection
    (ShortComplex.kernelSequence (((singularHomologyFunctor C n).obj R).map p))
    (ShortComplex.kernelSequence_exact (((singularHomologyFunctor C n).obj R).map p))
    (hp.normalizedSingularHomologyTransfer hfin R d n)
    (hp.normalizedSingularHomologyTransfer_comp_map hfin R hd n) inferInstance

/-- **Maschke biproduct decomposition of covering-space singular homology**: for a `d`-sheeted
covering `p : E ⟶ B` in an abelian category `C` with `[IsIso (d • 𝟙 R)]`, `H_n(E; R)` decomposes
canonically as the binary biproduct `H_n(B; R) ⊞ kernel p_*`. -/
def singularHomologySplittingIso (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    ((singularHomologyFunctor C n).obj R).obj E ≅
      (((singularHomologyFunctor C n).obj R).obj B) ⊞
        kernel (((singularHomologyFunctor C n).obj R).map p) where
  hom := biprod.lift (((singularHomologyFunctor C n).obj R).map p)
    (kernel.lift (((singularHomologyFunctor C n).obj R).map p)
      (𝟙 _ - ((singularHomologyFunctor C n).obj R).map p ≫
        hp.normalizedSingularHomologyTransfer hfin R d n)
      (by simp [hp.normalizedSingularHomologyTransfer_comp_map hfin R hd n]))
  inv := biprod.desc (hp.normalizedSingularHomologyTransfer hfin R d n)
    (kernel.ι (((singularHomologyFunctor C n).obj R).map p))
  hom_inv_id := by rw [biprod.lift_desc, kernel.lift_ι, add_sub_cancel]
  inv_hom_id := by
    have hs := hp.normalizedSingularHomologyTransfer_comp_map hfin R hd n
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp [hs]
    · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, Category.id_comp,
        biprod.inl_snd]
      rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, Preadditive.comp_sub,
        Category.comp_id, ← Category.assoc, hs, Category.id_comp, sub_self, zero_comp]
    · simp
    · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, Category.id_comp,
        biprod.inr_snd]
      rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, Preadditive.comp_sub,
        Category.comp_id, kernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]

/-- Composing the forward Maschke splitting isomorphism with `biprod.fst` recovers `p_*`. -/
@[reassoc (attr := simp)] theorem singularHomologySplittingIso_hom_fst (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    (hp.singularHomologySplittingIso hfin R hd n).hom ≫ biprod.fst =
      ((singularHomologyFunctor C n).obj R).map p := biprod.lift_fst _ _

/-- Composing `biprod.inl` with the inverse Maschke splitting isomorphism recovers
`normalizedSingularHomologyTransfer`. -/
@[reassoc (attr := simp)] theorem biprod_inl_singularHomologySplittingIso_inv (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    biprod.inl ≫ (hp.singularHomologySplittingIso hfin R hd n).inv =
      hp.normalizedSingularHomologyTransfer hfin R d n := biprod.inl_desc _ _

/-- Composing `biprod.inr` with the inverse Maschke splitting isomorphism recovers
`kernel.ι p_*`. -/
@[reassoc (attr := simp)] theorem biprod_inr_singularHomologySplittingIso_inv (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (R : C) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (n : ℕ) [IsIso (d • 𝟙 R)] :
    biprod.inr ≫ (hp.singularHomologySplittingIso hfin R hd n).inv =
      kernel.ι (((singularHomologyFunctor C n).obj R).map p) := biprod.inr_desc _ _

end MaschkeSplitting

end IsCoveringMap

namespace IsQuotientCoveringMap

/-- Whenever `(d : k)` is a unit in a ring `k`, multiplication by `d` is an automorphism of every
`M : ModuleCat.{w} k`. -/
theorem isIso_nsmul_id_moduleCat_of_isUnit {k : Type u} [Ring k] (M : ModuleCat.{w} k)
    {d : ℕ} (hu : IsUnit (d : k)) : IsIso (d • 𝟙 M) := by
  obtain ⟨u, hu'⟩ := hu
  let invMap : M →ₗ[k] M :=
    { toFun := fun m ↦ (↑u⁻¹ : k) • m
      map_add' := smul_add _
      map_smul' := fun c m ↦ by
        simp [smul_smul, (Commute.units_inv_left (hu' ▸ Nat.cast_commute d c)).eq] }
  refine ⟨ModuleCat.ofHom invMap, ?_, ?_⟩ <;>
    exact ModuleCat.hom_ext (LinearMap.ext fun m ↦ by
      simp [invMap, ← Nat.cast_smul_eq_nsmul k, ← hu', smul_smul])

end IsQuotientCoveringMap

namespace IsCoveringMap

section DivisionRingBetti

variable {K : Type u} [DivisionRing K] {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
  {p : E → B}

/-- Over a division ring `K`, if `p : E → B` is a `d`-sheeted covering map with `(d : K) ≠ 0`,
then `p_* : H_n(E; K) → H_n(B; K)` is surjective in every degree `n`. -/
theorem surjective_singularHomologyMap_of_ne_zero (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (hd0 : (d : K) ≠ 0) (n : ℕ) :
    Function.Surjective
      ((((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom ⟨p, hp.continuous⟩)).hom) := by
  have := IsQuotientCoveringMap.isIso_nsmul_id_moduleCat_of_isUnit (ModuleCat.of K K)
    (isUnit_iff_ne_zero.mpr hd0)
  have := IsCoveringMap.isSplitEpi_singularHomologyMap (p := TopCat.ofHom ⟨p, hp.continuous⟩) hp
    hfin (ModuleCat.of K K) hd n
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- Over a division ring `K`, if `p : E → B` is a `d`-sheeted covering map with `(d : K) ≠ 0`,
then `τ_{p, n} : H_n(B; K) → H_n(E; K)` is injective in every degree `n`. -/
theorem injective_singularHomologyTransfer_of_ne_zero (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (hd0 : (d : K) ≠ 0) (n : ℕ) :
    Function.Injective
      ((hp.singularHomologyTransfer (p := TopCat.ofHom ⟨p, hp.continuous⟩) hfin
        (ModuleCat.of K K) n).hom) := by
  have := IsQuotientCoveringMap.isIso_nsmul_id_moduleCat_of_isUnit (ModuleCat.of K K)
    (isUnit_iff_ne_zero.mpr hd0)
  have := IsCoveringMap.isSplitMono_singularHomologyTransfer
    (p := TopCat.ofHom ⟨p, hp.continuous⟩) hp hfin (ModuleCat.of K K) hd n
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- Over a division ring `K`, if `p : E → B` is a `d`-sheeted covering map with `(d : K) ≠ 0` and
`H_n(E; K)` is finite-dimensional, then `H_n(B; K)` is also finite-dimensional. -/
theorem finite_singularHomology_base_of_ne_zero (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (hd0 : (d : K) ≠ 0) (n : ℕ)
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).obj
      (TopCat.of E))] :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).obj
      (TopCat.of B)) :=
  Module.Finite.of_surjective _ (hp.surjective_singularHomologyMap_of_ne_zero hfin hd hd0 n)

/-- **Betti-number monotonicity under finite coverings of coprime degree**: over a division ring `K`
in which `(d : K) ≠ 0`, a `d`-sheeted covering `p : E → B` whose total space has finite-dimensional
degree-`n` singular homology satisfies `b_n(B; K) ≤ b_n(E; K)`. -/
theorem bettiNumber_le_of_ne_zero (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d)
    (hd0 : (d : K) ≠ 0) (n : ℕ)
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).obj
      (TopCat.of E))] :
    TauCeti.bettiNumber K B n ≤ TauCeti.bettiNumber K E n := by
  rw [TauCeti.bettiNumber_def, TauCeti.bettiNumber_def]
  exact LinearMap.finrank_le_finrank_of_surjective
    (hp.surjective_singularHomologyMap_of_ne_zero hfin hd hd0 n)

end DivisionRingBetti

end IsCoveringMap

namespace IsQuotientCoveringMap

open IsCoveringMap

/-! ### Quotient covering homology as `G`-invariants and Reynolds projection -/

section InvariantSubmodule

variable {E B : TopCat.{w}} {p : E ⟶ B} {G : Type*} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G)
  {k : Type u} [CommRing k] (M : ModuleCat.{w} k) (n : ℕ)

/-- **`G`-invariant singular homology submodule** `H_n(E; M)^G = {α ∈ H_n(E; M) | ∀ g, g_* α = α}`
of the total space of a quotient covering `p : E ⟶ B`. -/
def singularHomologyInvariantSubmodule :
    Submodule k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E) where
  carrier := {α | ∀ g : G,
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map (hG.deckHom g)).hom α = α}
  zero_mem' _ := map_zero _
  add_mem' {α β} hα hβ g := by rw [map_add, hα g, hβ g]
  smul_mem' c {α} hα g := by rw [map_smul, hα g]

/-- Membership characterization for `singularHomologyInvariantSubmodule`. -/
@[simp, grind =]
theorem mem_singularHomologyInvariantSubmodule
    {α : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E} :
    α ∈ hG.singularHomologyInvariantSubmodule M n ↔
      ∀ g : G,
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map (hG.deckHom g)).hom α = α := by
  rfl

/-- Every homology class transferred from the base of a finite quotient covering lies in
`H_n(E; M)^G`. -/
theorem singularHomologyTransfer_mem_invariantSubmodule [Finite G]
    (β : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B) :
    (hG.isCoveringMap.singularHomologyTransfer hG.finite_fiber M n).hom β ∈
      hG.singularHomologyInvariantSubmodule M n := fun g ↦ by
  have h := congrArg (fun f ↦ f.hom β)
    (hG.isCoveringMap.singularHomologyTransfer_comp_map_of_comp_eq hG.finite_fiber M
      (hG.bijective_deckHom g) (hG.deckHom_comp g) n)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h

section FiniteGroup

variable [Fintype G]

/-- **Transfer isomorphism onto `G`-invariant homology**: for a finite quotient covering
`p : E ⟶ B` with group `G` and a `k`-module `M` with `[IsIso (Fintype.card G • 𝟙 M)]`, the transfer
restricts to `H_n(B; M) ≃ₗ[k] H_n(E; M)^G` with inverse `α ↦ |G|⁻¹ • p_*(α)`. -/
def singularHomologyInvariantLinearEquiv [IsIso (Fintype.card G • 𝟙 M)] :
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B) ≃ₗ[k]
      hG.singularHomologyInvariantSubmodule M n where
  toLinearMap :=
    (hG.isCoveringMap.singularHomologyTransfer hG.finite_fiber M n).hom.codRestrict
      (hG.singularHomologyInvariantSubmodule M n)
      (hG.singularHomologyTransfer_mem_invariantSubmodule M n)
  invFun α :=
    (inv (Fintype.card G • 𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B))).hom
      ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom α.1)
  left_inv β := by
    have h := congrArg (fun f ↦ f.hom β) <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (hG.isCoveringMap.singularHomologyTransfer_comp_map hG.finite_fiber M
          hG.natCard_fiber_eq_card n)).trans (IsIso.hom_inv_id _)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at h
    exact h
  right_inv α := Subtype.ext <| by
    have hnorm : (hG.isCoveringMap.singularHomologyTransfer hG.finite_fiber M n).hom
        ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom α.1) =
          Fintype.card G • α.1 := by
      have h1 := congrArg (fun f ↦ f.hom α.1) (hG.map_comp_singularHomologyTransfer M n)
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply] at h1
      rw [h1, Finset.sum_congr rfl fun g _ ↦ α.2 g, Finset.sum_const, Finset.card_univ]
    have hcomm := congrArg (fun f ↦ f.hom
        ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom α.1))
      (Linear.comp_inv_smul_id
        (hG.isCoveringMap.singularHomologyTransfer hG.finite_fiber M n) (Fintype.card G)).symm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    change (hG.isCoveringMap.singularHomologyTransfer hG.finite_fiber M n).hom
      ((inv (Fintype.card G • 𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B))).hom
        ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom α.1)) = α.1
    rw [hcomm, hnorm]
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul, ModuleCat.hom_id,
      LinearMap.smul_apply, LinearMap.id_apply] using congrArg (fun f ↦ f.hom α.1)
        (IsIso.hom_inv_id (Fintype.card G •
          𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E)))

/-- Forward evaluation of `singularHomologyInvariantLinearEquiv` equals singular homology
transfer. -/
@[simp, grind =] theorem singularHomologyInvariantLinearEquiv_apply [IsIso (Fintype.card G • 𝟙 M)]
    (β : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B) :
    (hG.singularHomologyInvariantLinearEquiv M n β :
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E) =
      (hG.isCoveringMap.singularHomologyTransfer hG.finite_fiber M n).hom β := by rfl

/-- Inverse evaluation of `singularHomologyInvariantLinearEquiv` scales `p_*` by `|G|⁻¹`. -/
@[simp, grind =] theorem singularHomologyInvariantLinearEquiv_symm_apply
    [IsIso (Fintype.card G • 𝟙 M)]
    (α : hG.singularHomologyInvariantSubmodule M n) :
    (hG.singularHomologyInvariantLinearEquiv M n).symm α =
      (inv (Fintype.card G • 𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B))).hom
        ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom α.1) := by rfl

/-- Specialization of `singularHomologyInvariantLinearEquiv` when `(Fintype.card G : k)` is a unit
in `k`. -/
def singularHomologyInvariantLinearEquivOfIsUnit (hu : IsUnit (Fintype.card G : k)) :
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B) ≃ₗ[k]
      hG.singularHomologyInvariantSubmodule M n :=
  have := isIso_nsmul_id_moduleCat_of_isUnit M hu
  hG.singularHomologyInvariantLinearEquiv M n

/-- Forward evaluation of `singularHomologyInvariantLinearEquivOfIsUnit` equals singular homology
transfer. -/
@[simp] theorem singularHomologyInvariantLinearEquivOfIsUnit_apply
    (hu : IsUnit (Fintype.card G : k))
    (β : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B) :
    (hG.singularHomologyInvariantLinearEquivOfIsUnit M n hu β :
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E) =
      (hG.isCoveringMap.singularHomologyTransfer hG.finite_fiber M n).hom β := by
  let _ := isIso_nsmul_id_moduleCat_of_isUnit M hu
  exact hG.singularHomologyInvariantLinearEquiv_apply M n β

/-- **Reynolds averaging `k`-linear endomorphism** `ℛ_G(α) = |G|⁻¹ • ∑ g ∈ G, g_* α` on `H_n(E; M)`,
factored as `p_* ≫ τ̃_{p, n}`. -/
def reynoldsHomologyProj [IsIso (Fintype.card G • 𝟙 M)] :
    Module.End k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E) :=
  ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p) ≫
    hG.isCoveringMap.normalizedSingularHomologyTransfer hG.finite_fiber M (Fintype.card G) n).hom

/-- Evaluation formula for `reynoldsHomologyProj` as `|G|⁻¹ • ∑ g : G, g_* α`. -/
@[simp, grind =] theorem reynoldsHomologyProj_apply [IsIso (Fintype.card G • 𝟙 M)]
    (α : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E) :
    hG.reynoldsHomologyProj M n α =
      (inv (Fintype.card G • 𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E))).hom
        (∑ g : G,
          (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map (hG.deckHom g)).hom α) := by
  have h : (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p) ≫
      hG.isCoveringMap.normalizedSingularHomologyTransfer hG.finite_fiber M (Fintype.card G) n =
        (∑ g : G, ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map (hG.deckHom g)) ≫
          inv (Fintype.card G •
            𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E)) := by
    rw [normalizedSingularHomologyTransfer_eq_comp_inv, ← Category.assoc,
      hG.map_comp_singularHomologyTransfer M n]
  simpa only [reynoldsHomologyProj, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply] using congrArg (fun f ↦ f.hom α) h

/-- `reynoldsHomologyProj` fixes every `G`-invariant class in `H_n(E; M)^G`. -/
theorem reynoldsHomologyProj_eq_self_of_mem [IsIso (Fintype.card G • 𝟙 M)]
    {α : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj E}
    (hα : α ∈ hG.singularHomologyInvariantSubmodule M n) :
    hG.reynoldsHomologyProj M n α = α := by
  have h := congrArg Subtype.val
    ((hG.singularHomologyInvariantLinearEquiv M n).apply_symm_apply ⟨α, hα⟩)
  simpa only [singularHomologyInvariantLinearEquiv_apply,
    singularHomologyInvariantLinearEquiv_symm_apply, reynoldsHomologyProj,
    IsCoveringMap.normalizedSingularHomologyTransfer_def, ModuleCat.hom_comp,
    LinearMap.comp_apply] using h

/-- `reynoldsHomologyProj` is an idempotent `k`-linear endomorphism (`ℛ_G ∘ ℛ_G = ℛ_G`). -/
theorem isIdempotentElem_reynoldsHomologyProj [IsIso (Fintype.card G • 𝟙 M)] :
    IsIdempotentElem (hG.reynoldsHomologyProj M n) := by
  ext α
  exact hG.reynoldsHomologyProj_eq_self_of_mem M n
    (by
      let β := (inv (Fintype.card G •
          𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B))).hom
        ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom α)
      exact hG.singularHomologyTransfer_mem_invariantSubmodule M n β)

/-- The image (`LinearMap.range`) of `reynoldsHomologyProj` is `H_n(E; M)^G`. -/
@[simp] theorem range_reynoldsHomologyProj [IsIso (Fintype.card G • 𝟙 M)] :
    LinearMap.range (hG.reynoldsHomologyProj M n) =
      hG.singularHomologyInvariantSubmodule M n := by
  refine le_antisymm (fun _ ⟨α, hα⟩ ↦ hα ▸ ?_)
    (fun α hα ↦ ⟨α, hG.reynoldsHomologyProj_eq_self_of_mem M n hα⟩)
  exact hG.singularHomologyTransfer_mem_invariantSubmodule M n
    ((inv (Fintype.card G • 𝟙 (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).obj B))).hom
      ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom α))

/-- The kernel (`LinearMap.ker`) of `reynoldsHomologyProj` is `ker p_*`. -/
@[simp] theorem ker_reynoldsHomologyProj [IsIso (Fintype.card G • 𝟙 M)] :
    LinearMap.ker (hG.reynoldsHomologyProj M n) =
      LinearMap.ker (((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom := by
  ext α
  simp only [LinearMap.mem_ker]
  refine ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩
  · have h1 := congrArg ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom) hα
    rw [map_zero] at h1
    have hsec := congrArg (fun f ↦ f.hom
        ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom α))
      (hG.isCoveringMap.normalizedSingularHomologyTransfer_comp_map hG.finite_fiber M
        hG.natCard_fiber_eq_card n)
    simpa only [reynoldsHomologyProj, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using hsec.symm.trans h1
  · change (hG.isCoveringMap.normalizedSingularHomologyTransfer hG.finite_fiber M
      (Fintype.card G) n).hom
        ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj M).map p).hom α) = 0
    rw [hα, map_zero]

end FiniteGroup

end InvariantSubmodule

end IsQuotientCoveringMap

/-! ### Non-vacuity and sharpness witnesses on two-sheeted sphere and circle coverings -/

namespace TauCeti.RealProjectiveSpace

open Metric

/-- Rational degree-`2` Betti number of `ℝP²` vanishes: `b₂(ℝP²; ℚ) = 0`. -/
theorem bettiNumber_rat_two_eq_zero : TauCeti.bettiNumber ℚ (RealProjectiveSpace 2) 2 = 0 := by
  rw [TauCeti.bettiNumber_def,
    finrank_singularHomology_of_two_ne_zero (N := 2) (F := ℚ) (by norm_num) 2]
  decide

/-- Rational degree-`2` Betti number of `S² ⊆ ℝ³` equals `1`: `b₂(S²; ℚ) = 1`. -/
theorem bettiNumber_rat_sphere_two_eq_one :
    TauCeti.bettiNumber ℚ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 = 1 := by
  rw [TauCeti.bettiNumber_def,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of ℚ ℚ) (d := 2)
      (by simp) 2]
  simp

/-- **Strict Betti-number inequality witness (`S² → ℝP²`)**: `b₂(ℝP²; ℚ) = 0 < 1 = b₂(S²; ℚ)`. -/
theorem bettiNumber_rat_two_lt_sphere :
    TauCeti.bettiNumber ℚ (RealProjectiveSpace 2) 2 <
      TauCeti.bettiNumber ℚ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 := by
  rw [bettiNumber_rat_two_eq_zero, bettiNumber_rat_sphere_two_eq_one]
  exact zero_lt_one

/-- Over `ℚ`, the antipodal `ℤˣ`-invariant subspace of `H₂(S²; ℚ)` is `Subsingleton`. -/
theorem subsingleton_singularHomologyInvariantSubmodule_rat_two :
    Subsingleton
      ((isQuotientCoveringMap_mk 2).singularHomologyInvariantSubmodule
        (p := TopCat.ofHom ⟨mk 2, continuous_mk 2⟩) (ModuleCat.of ℚ ℚ) 2) := by
  have hu : IsUnit (Fintype.card ℤˣ : ℚ) := by
    rw [show Fintype.card ℤˣ = 2 by decide]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hzero : IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (RealProjectiveSpace 2))) :=
    isZero_singularHomology_of_even ℚ (isRegular_iff_ne_zero.mpr (by norm_num)).right
      ⟨1, rfl⟩ (by decide)
  have := ModuleCat.subsingleton_of_isZero hzero
  exact ((isQuotientCoveringMap_mk 2).singularHomologyInvariantLinearEquivOfIsUnit
    (p := TopCat.ofHom ⟨mk 2, continuous_mk 2⟩) (ModuleCat.of ℚ ℚ) 2 hu).symm.injective.subsingleton

end TauCeti.RealProjectiveSpace

namespace TauCeti

open Matrix

/-- **Connected circle squaring double cover** `z ↦ z ^ 2` in `TopCat`. -/
def circleDoubleCoverHom : TopCat.of Circle ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun z : Circle ↦ z ^ 2, continuous_pow 2⟩

/-- Evaluation of `circleDoubleCoverHom` at `z : Circle`. -/
@[simp, grind =] theorem circleDoubleCoverHom_apply (z : Circle) :
    circleDoubleCoverHom z = z ^ 2 := by rfl

/-- `circleDoubleCoverHom` is a quotient covering map for `(powMonoidHom 2).ker` on `Circle`. -/
theorem isQuotientCoveringMap_circleDoubleCoverHom :
    IsQuotientCoveringMap circleDoubleCoverHom (powMonoidHom (α := Circle) 2).ker :=
  Circle.isQuotientCoveringMap_npow 2

/-- Rational degree-`1` Betti number of `Circle` equals `1`. -/
theorem bettiNumber_rat_circle_one : TauCeti.bettiNumber ℚ Circle 1 = 1 := by
  rw [TauCeti.bettiNumber_def, ← (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).mapIso (TopCat.isoOfHomeo (X := TopCat.of Sphere1)
      EuclideanSpace.sphereHomeomorphCircle)).toLinearEquiv.finrank_eq]
  rw [ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of ℚ ℚ) (d := 1)
    (by simp)]
  simp

private lemma natCard_fiber_circleDoubleCoverHom (z : Circle) :
    Nat.card ↥(circleDoubleCoverHom ⁻¹' {z}) = 2 := by
  obtain ⟨e, he⟩ := isQuotientCoveringMap_circleDoubleCoverHom.toIsQuotientMap.surjective z
  have hneg : circleDoubleCoverHom (-e) = z := (neg_sq e).trans he
  let φ : Bool → circleDoubleCoverHom ⁻¹' {z} := fun b ↦ cond b ⟨e, he⟩ ⟨-e, hneg⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun b₁ b₂ h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (Circle.neg_ne_self e (congrArg Subtype.val h))
      · exact False.elim (Circle.neg_ne_self e (congrArg Subtype.val h).symm)
      · rfl
    · have hcoe : (w : ℂ) ^ 2 = (e : ℂ) ^ 2 := by
        have hsq : w ^ 2 = e ^ 2 := hw.trans he.symm
        simpa only [Circle.coe_pow] using congrArg Subtype.val hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcoe with heq | hne
      · exact ⟨true, Subtype.ext (Circle.ext heq).symm⟩
      · exact ⟨false, Subtype.ext (Circle.ext hne).symm⟩
  simpa using (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

private lemma finite_fiber_circleDoubleCoverHom (z : Circle) :
    Finite ↥(circleDoubleCoverHom ⁻¹' {z}) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_fiber_circleDoubleCoverHom]; decide)

/-- **Positive rational witness on `Circle → Circle`**: over `ℚ`, `circleDoubleCoverHom` induces a
surjective map on `H₁(Circle; ℚ)`. -/
theorem surjective_singularHomologyMap_circle_sq_rat :
    Function.Surjective
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
        circleDoubleCoverHom).hom) :=
  isQuotientCoveringMap_circleDoubleCoverHom.isCoveringMap.surjective_singularHomologyMap_of_ne_zero
    finite_fiber_circleDoubleCoverHom natCard_fiber_circleDoubleCoverHom (by norm_num) 1

/-- **Sharpness of sheet-count invertibility (`Circle → Circle` over `ℤ`)**: on the nontrivial
two-sheeted circle covering `z ↦ z ^ 2`, `q_* : H₁(Circle; ℤ) → H₁(Circle; ℤ)` is multiplication by
`2` and is **not** surjective, showing that invertibility of `d = 2` cannot be omitted. -/
theorem not_surjective_singularHomologyMap_circle_sq_int :
    ¬ Function.Surjective
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        circleDoubleCoverHom).hom) := by
  let h1 : ∀ _ : Unit, (1 : ℝ) ≠ 0 := fun _ ↦ one_ne_zero
  let e : TopCat.of (Unit → AddCircle (1 : ℝ)) ≅ TopCat.of Circle :=
    TopCat.isoOfHomeo ((Homeomorph.funUnique Unit (AddCircle (1 : ℝ))).trans
      (AddCircle.homeomorphCircle one_ne_zero))
  let A : Matrix Unit Unit ℤ := Matrix.of fun _ _ ↦ 2
  let m2 : TopCat.of (Unit → AddCircle (1 : ℝ)) ⟶ TopCat.of (Unit → AddCircle (1 : ℝ)) :=
    TopCat.ofHom
      (A.smulVecHom (AddCircle (1 : ℝ)) : C(Unit → AddCircle (1 : ℝ), Unit → AddCircle (1 : ℝ)))
  have hcomm : e.hom ≫ circleDoubleCoverHom = m2 ≫ e.hom := by
    refine TopCat.ext fun x ↦ ?_
    have hsmul : (A.smulVecHom (AddCircle (1 : ℝ)) x) () = (2 : ℤ) • x () := by
      rw [Matrix.smulVecHom_apply, Fintype.univ_punit, Finset.sum_singleton]
      rfl
    change (AddCircle.homeomorphCircle one_ne_zero (x ())) ^ 2 =
      AddCircle.homeomorphCircle one_ne_zero ((A.smulVecHom (AddCircle (1 : ℝ)) x) ())
    rw [hsmul, AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_zsmul, zpow_two, sq]
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  intro hsurj
  have hsurj_m2 : Function.Surjective (F.map m2).hom := by
    have hcomp : Function.Surjective (F.map e.hom ≫ F.map circleDoubleCoverHom).hom :=
      hsurj.comp (ConcreteCategory.bijective_of_isIso (F.map e.hom)).2
    rw [← F.map_comp, hcomm, F.map_comp] at hcomp
    exact Function.Surjective.of_comp_left hcomp
      (ConcreteCategory.bijective_of_isIso (F.map e.hom)).1
  let eqv := TauCeti.torusFirstHomologyEquiv (fun _ : Unit ↦ (1 : ℝ)) h1
  obtain ⟨x, hx⟩ := hsurj_m2 (eqv.symm (fun _ ↦ 1))
  have hx' := congrArg (fun z ↦ eqv z ()) hx
  have hm2 : eqv ((F.map m2).hom x) = A *ᵥ eqv x :=
    TauCeti.torusFirstHomologyEquiv_homologyMap_smulVecHom A one_ne_zero x
  rw [hm2, LinearEquiv.apply_symm_apply] at hx'
  simp only [A, Matrix.mulVec, dotProduct, Fintype.univ_punit, Finset.sum_singleton,
    Matrix.of_apply] at hx'
  omega

end TauCeti

end
