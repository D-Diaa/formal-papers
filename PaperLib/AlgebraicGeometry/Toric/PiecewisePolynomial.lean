module

public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

/-!
# Piecewise Polynomial Rings on Toric Fans, Courant Extensions, and Split Modification Colimits

For an integral lattice `i : N →+ V` and a finite fan `Φ : Fan i`, every multivariate integer
polynomial `P : MvPolynomial (N →+ ℤ) ℤ` in the dual characters evaluates to a real-valued function
`evalCharacterPoly Φ.lattice P : V → ℝ` sending `MvPolynomial.X m` to `Φ.lattice.realCharacter m`.
Payne's *strict piecewise polynomial ring* `StrictPiecewisePolynomial Φ` (`PP*(Φ)`) consists of
functions `Φ.support → ℝ` agreeing on each cone `σ ∈ Φ.cones` with `evalCharacterPoly Φ.lattice P`
for some `P : MvPolynomial (N →+ ℤ) ℤ`.

We endow `StrictPiecewisePolynomial Φ` with its pointwise `CommRing` structure, global polynomial
homomorphism `ofGlobalPoly`, injective additive embedding
`SupportFunction.toStrictPiecewisePolynomial` of integral support functions, and contravariant
pullback `StrictPiecewisePolynomial.comap` along `FanHom Ψ Φ`, proving injectivity whenever
`Φ.support ⊆ f.realMap '' Ψ.support` (in particular along subdivisions `Ψ.IsSubdivision Φ`). On
regular fans (`Φ.IsRegular`), we construct the Courant ray-indicator generators
`courantSupportFunction` and `courantPiecewisePoly` and prove the ray-subset polynomial extension
theorem for `S : Set Φ.Ray`. We also establish the split-modification colimit-into-limit injection
`colimitToInverseLimit` and its stabilization criterion, plus nontriviality and strictness
separation on `projectiveLineFan`.

## Main declarations

- `TauCeti.Toric.evalCharacterPoly`, `TauCeti.Toric.Fan.StrictPiecewisePolynomial`,
  `TauCeti.Toric.Fan.ofGlobalPoly`, `TauCeti.Toric.Fan.SupportFunction.toStrictPiecewisePolynomial`:
  character-polynomial evaluation, strict piecewise polynomial ring `PP*(Φ)`, global polynomial map,
  and support-function embedding.
- `TauCeti.Toric.Fan.StrictPiecewisePolynomial.comap`,
  `TauCeti.Toric.Fan.StrictPiecewisePolynomial.comap_injective_of_support_subset_image`,
  `TauCeti.Toric.Fan.IsSubdivision.comap_strictPiecewisePolynomial_injective`: contravariant
  pullback along `FanHom` and injectivity along support-surjective morphisms and subdivisions.
- `TauCeti.Toric.Fan.courantSupportFunction`, `TauCeti.Toric.Fan.courantPiecewisePoly`,
  `TauCeti.Toric.Fan.raySubsetPiecewisePoly`,
  `TauCeti.Toric.Fan.raySubsetPiecewisePoly_eq_zero_of_disjoint`,
  `TauCeti.Toric.Fan.raySubsetPiecewisePoly_apply_rayGenerator`: Courant ray-indicator generators
  and ray-subset polynomial extension on regular fans.
- `TauCeti.Toric.Fan.DirectedRingColimit`, `TauCeti.Toric.Fan.InverseGroupLimit`,
  `TauCeti.Toric.Fan.DirectedRingColimit.of_injective`, `TauCeti.Toric.Fan.colimitToInverseLimit`,
  `TauCeti.Toric.Fan.colimitToInverseLimit_injective`,
  `TauCeti.Toric.Fan.mem_range_colimitToInverseLimit_iff`: directed colimit ring, inverse limit
  group, stage and comparison injectivity, and eventual stabilization criterion.
- `TauCeti.Toric.nontrivial_projectiveLineStrictPiecewisePolynomial`,
  `TauCeti.Toric.courantPiecewisePoly_projectiveLinePosRay_notMem_range_ofGlobalPoly`: concrete
  nontriviality and strictness separation on `ℙ¹`.
-/

public section

namespace TauCeti.Toric

section CharacterPolynomialEval

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Evaluation of integer multivariate polynomials in dual characters `m : N →+ ℤ` as real-valued
functions on `V`, sending each variable `MvPolynomial.X m` to `hL.realCharacter m`. -/
noncomputable def evalCharacterPoly (hL : IsIntegralLattice i) :
    MvPolynomial (N →+ ℤ) ℤ →+* (V → ℝ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom (V → ℝ)) (fun m x ↦ hL.realCharacter m x)

theorem evalCharacterPoly_def (hL : IsIntegralLattice i) :
    evalCharacterPoly hL =
      MvPolynomial.eval₂Hom (Int.castRingHom (V → ℝ)) (fun m x ↦ hL.realCharacter m x) := (rfl)

@[simp, grind =] theorem evalCharacterPoly_X (hL : IsIntegralLattice i) (m : N →+ ℤ) (x : V) :
    evalCharacterPoly hL (MvPolynomial.X m) x = hL.realCharacter m x := by
  rw [evalCharacterPoly_def, MvPolynomial.eval₂Hom_X']

@[grind =] theorem evalCharacterPoly_C (hL : IsIntegralLattice i) (k : ℤ) (x : V) :
    evalCharacterPoly hL (MvPolynomial.C k) x = (k : ℝ) := by
  rw [evalCharacterPoly_def, MvPolynomial.eval₂Hom_C, eq_intCast, Pi.intCast_apply]

theorem evalCharacterPoly_apply (hL : IsIntegralLattice i) (P : MvPolynomial (N →+ ℤ) ℤ) (x : V) :
    evalCharacterPoly hL P x =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun m ↦ hL.realCharacter m x) P := by
  induction P using MvPolynomial.induction_on with
  | C k => rw [evalCharacterPoly_C, MvPolynomial.eval₂_C, eq_intCast]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p m hp => simp [map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

theorem evalCharacterPoly_rename_comp {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V']
    [Module ℝ V'] {i' : N' →+ V'} (hL' : IsIntegralLattice i') (hL : IsIntegralLattice i)
    (f : N' →+ N) (g : V' →ₗ[ℝ] V) (hfg : ∀ n, g (i' n) = i (f n))
    (P : MvPolynomial (N →+ ℤ) ℤ) (x : V') :
    evalCharacterPoly hL' (MvPolynomial.rename (fun m : N →+ ℤ ↦ m.comp f) P) x =
      evalCharacterPoly hL P (g x) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p m hp => simp [map_mul, hp, hL'.realCharacter_comp hL f g hfg m]

/-- Compatibility of `evalCharacterPoly` along a morphism of fans `f : FanHom Ψ Φ`. -/
theorem FanHom.evalCharacterPoly_rename {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V']
    [Module ℝ V'] {i' : N' →+ V'} {Ψ : Fan i'} {Φ : Fan i} (f : FanHom Ψ Φ)
    (P : MvPolynomial (N →+ ℤ) ℤ) (x : V') :
    evalCharacterPoly Ψ.lattice (MvPolynomial.rename (fun m : N →+ ℤ ↦ m.comp f.latticeMap) P) x =
      evalCharacterPoly Φ.lattice P (f.realMap x) :=
  evalCharacterPoly_rename_comp Ψ.lattice Φ.lattice f.latticeMap f.realMap f.map_lattice P x

end CharacterPolynomialEval

namespace Fan

section StrictPiecewisePolynomialRing

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Payne's ring `PP*(Φ)` of *strict piecewise polynomial functions* on a finite fan `Φ`: functions
`Φ.support → ℝ` that agree on every cone `σ ∈ Φ.cones` with the evaluation of some integer
polynomial in the dual characters `N →+ ℤ`. -/
structure StrictPiecewisePolynomial (Φ : Fan i) where
  /-- Pointwise real values on the support `|Φ|` of the fan. -/
  toFun : Φ.support → ℝ
  /-- On every cone of `Φ`, `toFun` agrees with some integer character polynomial. -/
  exists_poly : ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones),
    ∃ P : MvPolynomial (N →+ ℤ) ℤ, ∀ (x : V) (hx : x ∈ σ),
      toFun ⟨x, Φ.subset_support hσ hx⟩ = evalCharacterPoly Φ.lattice P x

namespace StrictPiecewisePolynomial

variable {Φ : Fan i}

instance instFunLike : FunLike (StrictPiecewisePolynomial Φ) Φ.support ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : StrictPiecewisePolynomial Φ) : f.toFun = ⇑f := (rfl)

@[simp] theorem coe_mk (f : Φ.support → ℝ)
    (hf : ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ P : MvPolynomial (N →+ ℤ) ℤ,
      ∀ (x : V) (hx : x ∈ σ), f ⟨x, Φ.subset_support hσ hx⟩ = evalCharacterPoly Φ.lattice P x) :
    ⇑(⟨f, hf⟩ : StrictPiecewisePolynomial Φ) = f := (rfl)

@[ext] theorem ext {f g : StrictPiecewisePolynomial Φ} (h : ∀ x : Φ.support, f x = g x) : f = g :=
  DFunLike.ext f g h

instance instZero : Zero (StrictPiecewisePolynomial Φ) := ⟨⟨0, fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩⟩

instance instOne : One (StrictPiecewisePolynomial Φ) := ⟨⟨1, fun _ _ ↦ ⟨1, fun _ _ ↦ by simp⟩⟩⟩

instance instAdd : Add (StrictPiecewisePolynomial Φ) :=
  ⟨fun f g ↦ ⟨⇑f + ⇑g, fun σ hσ ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly σ hσ; obtain ⟨Q, hQ⟩ := g.exists_poly σ hσ
    exact ⟨P + Q, fun x hx ↦ by simp [← hP x hx, ← hQ x hx]⟩⟩⟩

instance instMul : Mul (StrictPiecewisePolynomial Φ) :=
  ⟨fun f g ↦ ⟨⇑f * ⇑g, fun σ hσ ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly σ hσ; obtain ⟨Q, hQ⟩ := g.exists_poly σ hσ
    exact ⟨P * Q, fun x hx ↦ by simp [← hP x hx, ← hQ x hx]⟩⟩⟩

instance instNeg : Neg (StrictPiecewisePolynomial Φ) :=
  ⟨fun f ↦ ⟨-⇑f, fun σ hσ ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly σ hσ; exact ⟨-P, fun x hx ↦ by simp [← hP x hx]⟩⟩⟩

instance instSub : Sub (StrictPiecewisePolynomial Φ) :=
  ⟨fun f g ↦ ⟨⇑f - ⇑g, fun σ hσ ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly σ hσ; obtain ⟨Q, hQ⟩ := g.exists_poly σ hσ
    exact ⟨P - Q, fun x hx ↦ by simp [← hP x hx, ← hQ x hx]⟩⟩⟩

instance instSMulNat : SMul ℕ (StrictPiecewisePolynomial Φ) :=
  ⟨fun n f ↦ ⟨n • ⇑f, fun σ hσ ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly σ hσ; exact ⟨n • P, fun x hx ↦ by simp [← hP x hx]⟩⟩⟩

instance instSMulInt : SMul ℤ (StrictPiecewisePolynomial Φ) :=
  ⟨fun z f ↦ ⟨z • ⇑f, fun σ hσ ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly σ hσ; exact ⟨z • P, fun x hx ↦ by simp [← hP x hx]⟩⟩⟩

instance instPowNat : Pow (StrictPiecewisePolynomial Φ) ℕ :=
  ⟨fun f n ↦ ⟨⇑f ^ n, fun σ hσ ↦ by
    obtain ⟨P, hP⟩ := f.exists_poly σ hσ; exact ⟨P ^ n, fun x hx ↦ by simp [← hP x hx]⟩⟩⟩

instance instNatCast : NatCast (StrictPiecewisePolynomial Φ) :=
  ⟨fun n ↦ ⟨fun _ ↦ (n : ℝ), fun _ _ ↦ ⟨(n : MvPolynomial (N →+ ℤ) ℤ), fun _ _ ↦ by simp⟩⟩⟩

instance instIntCast : IntCast (StrictPiecewisePolynomial Φ) :=
  ⟨fun z ↦ ⟨fun _ ↦ (z : ℝ), fun _ _ ↦ ⟨(z : MvPolynomial (N →+ ℤ) ℤ), fun _ _ ↦ by simp⟩⟩⟩

@[simp, grind =] theorem zero_apply (x : Φ.support) : (0 : StrictPiecewisePolynomial Φ) x = 0 := rfl

@[simp, grind =] theorem one_apply (x : Φ.support) : (1 : StrictPiecewisePolynomial Φ) x = 1 := rfl

@[simp, grind =] theorem add_apply (f g : StrictPiecewisePolynomial Φ) (x : Φ.support) :
    (f + g) x = f x + g x := rfl

@[simp, grind =] theorem mul_apply (f g : StrictPiecewisePolynomial Φ) (x : Φ.support) :
    (f * g) x = f x * g x := rfl

@[simp, grind =] theorem neg_apply (f : StrictPiecewisePolynomial Φ) (x : Φ.support) :
    (-f) x = -f x := rfl

@[simp, grind =] theorem sub_apply (f g : StrictPiecewisePolynomial Φ) (x : Φ.support) :
    (f - g) x = f x - g x := rfl

@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : StrictPiecewisePolynomial Φ) (x : Φ.support) :
    (n • f) x = n • f x := rfl

@[simp, grind =] theorem zsmul_apply (z : ℤ) (f : StrictPiecewisePolynomial Φ) (x : Φ.support) :
    (z • f) x = z • f x := rfl

@[simp, grind =] theorem pow_apply (f : StrictPiecewisePolynomial Φ) (n : ℕ) (x : Φ.support) :
    (f ^ n) x = f x ^ n := rfl

@[simp, grind =] theorem natCast_apply (n : ℕ) (x : Φ.support) :
    (n : StrictPiecewisePolynomial Φ) x = (n : ℝ) := rfl

@[simp, grind =] theorem intCast_apply (z : ℤ) (x : Φ.support) :
    (z : StrictPiecewisePolynomial Φ) x = (z : ℝ) := rfl

/-- `StrictPiecewisePolynomial Φ` is a commutative ring under pointwise operations. -/
instance instCommRing : CommRing (StrictPiecewisePolynomial Φ) :=
  DFunLike.coe_injective.commRing _
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

end StrictPiecewisePolynomial

/-- Canonical ring homomorphism sending a global character polynomial `P : MvPolynomial (N →+ ℤ) ℤ`
to its restriction on `Φ.support` in `StrictPiecewisePolynomial Φ`. -/
noncomputable def ofGlobalPoly (Φ : Fan i) :
    MvPolynomial (N →+ ℤ) ℤ →+* StrictPiecewisePolynomial Φ where
  toFun P := ⟨fun x ↦ evalCharacterPoly Φ.lattice P x.1, fun _ _ ↦ ⟨P, fun _ _ ↦ rfl⟩⟩
  map_one' := StrictPiecewisePolynomial.ext fun _ ↦ by simp
  map_mul' _ _ := StrictPiecewisePolynomial.ext fun _ ↦ by simp
  map_zero' := StrictPiecewisePolynomial.ext fun _ ↦ by simp
  map_add' _ _ := StrictPiecewisePolynomial.ext fun _ ↦ by simp

theorem ofGlobalPoly_def (Φ : Fan i) (P : MvPolynomial (N →+ ℤ) ℤ) :
    ⇑(Φ.ofGlobalPoly P) = fun x : Φ.support ↦ evalCharacterPoly Φ.lattice P x.1 := (rfl)

@[simp, grind =] theorem ofGlobalPoly_apply (Φ : Fan i) (P : MvPolynomial (N →+ ℤ) ℤ)
    (x : Φ.support) : Φ.ofGlobalPoly P x = evalCharacterPoly Φ.lattice P x.1 := (rfl)

/-- Injective additive group homomorphism embedding integral support functions `SupportFunction Φ`
into `StrictPiecewisePolynomial Φ`. -/
noncomputable def SupportFunction.toStrictPiecewisePolynomial {Φ : Fan i} :
    SupportFunction Φ →+ StrictPiecewisePolynomial Φ where
  toFun ψ :=
    { toFun := ⇑ψ
      exists_poly := fun σ hσ ↦ by
        obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
        exact ⟨MvPolynomial.X m, fun x hx ↦ by
          rw [evalCharacterPoly_X, ← SupportFunction.toFun_eq_coe]; exact hm x hx⟩ }
  map_zero' := StrictPiecewisePolynomial.ext fun _ ↦ rfl
  map_add' _ _ := StrictPiecewisePolynomial.ext fun _ ↦ rfl

@[simp, grind =]
theorem SupportFunction.toStrictPiecewisePolynomial_apply {Φ : Fan i} (ψ : SupportFunction Φ)
    (x : Φ.support) : ψ.toStrictPiecewisePolynomial x = ψ x := (rfl)

/-- `SupportFunction.toStrictPiecewisePolynomial` is injective. -/
theorem SupportFunction.toStrictPiecewisePolynomial_injective (Φ : Fan i) :
    Function.Injective (SupportFunction.toStrictPiecewisePolynomial (Φ := Φ)) :=
  fun _ _ h ↦ SupportFunction.ext fun x ↦ DFunLike.congr_fun h x

/-- On global character support functions `Φ.ofCharacter m` (`x ↦ -m_ℝ(x)`),
`toStrictPiecewisePolynomial` agrees with `-Φ.ofGlobalPoly (MvPolynomial.X m)`. -/
@[simp, grind =]
theorem SupportFunction.toStrictPiecewisePolynomial_ofCharacter (Φ : Fan i) (m : N →+ ℤ) :
    (Φ.ofCharacter m).toStrictPiecewisePolynomial = -Φ.ofGlobalPoly (MvPolynomial.X m) := by
  ext x; simp

/-- Sending `-Φ.ofCharacter m` to `StrictPiecewisePolynomial Φ` recovers the coordinate generator
`Φ.ofGlobalPoly (MvPolynomial.X m)`. -/
@[simp]
theorem SupportFunction.toStrictPiecewisePolynomial_neg_ofCharacter (Φ : Fan i) (m : N →+ ℤ) :
    (-Φ.ofCharacter m).toStrictPiecewisePolynomial = Φ.ofGlobalPoly (MvPolynomial.X m) := by
  rw [map_neg, toStrictPiecewisePolynomial_ofCharacter, neg_neg]

namespace StrictPiecewisePolynomial

section Comap

variable {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V'] {i' : N' →+ V'}
  {Ψ : Fan i'} {Φ : Fan i}

/-- Contravariant ring homomorphism pulling back strict piecewise polynomials along `FanHom Ψ Φ`. -/
noncomputable def comap (f : FanHom Ψ Φ) :
    StrictPiecewisePolynomial Φ →+* StrictPiecewisePolynomial Ψ where
  toFun g :=
    { toFun := fun x ↦ g ⟨f.realMap x.1, f.mapsTo_support x.2⟩
      exists_poly := fun σ hσ ↦ by
        obtain ⟨τ, hτ, hστ⟩ := f.map_cone hσ; obtain ⟨P, hP⟩ := g.exists_poly τ hτ
        refine ⟨MvPolynomial.rename (fun m : N →+ ℤ ↦ m.comp f.latticeMap) P, fun x hx ↦ ?_⟩
        rw [f.evalCharacterPoly_rename P x]; exact hP (f.realMap x) (hστ ⟨x, hx, rfl⟩) }
  map_one' := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl

@[simp, grind =]
theorem comap_apply (f : FanHom Ψ Φ) (g : StrictPiecewisePolynomial Φ) (x : Ψ.support) :
    comap f g x = g ⟨f.realMap x.1, f.mapsTo_support x.2⟩ := (rfl)

@[simp] theorem comap_id (Φ : Fan i) :
    comap (FanHom.id Φ) = RingHom.id (StrictPiecewisePolynomial Φ) := by ext g x; simp

@[simp] theorem comap_comp {N'' V'' : Type*} [AddCommGroup N''] [AddCommGroup V''] [Module ℝ V'']
    {i'' : N'' →+ V''} {Ω : Fan i''} (g : FanHom Ψ Φ) (f : FanHom Ω Ψ) :
    comap (g.comp f) = (comap f).comp (comap g) := by ext h x; simp

@[simp] theorem comap_ofGlobalPoly (f : FanHom Ψ Φ) (P : MvPolynomial (N →+ ℤ) ℤ) :
    comap f (Φ.ofGlobalPoly P) =
      Ψ.ofGlobalPoly (MvPolynomial.rename (fun m : N →+ ℤ ↦ m.comp f.latticeMap) P) := by
  ext x; simp [f.evalCharacterPoly_rename P x.1]

/-- Compatibility of `StrictPiecewisePolynomial.comap` with `SupportFunction.comap`. -/
@[simp] theorem comap_toStrictPiecewisePolynomial (f : FanHom Ψ Φ) (ψ : SupportFunction Φ) :
    comap f ψ.toStrictPiecewisePolynomial =
      (SupportFunction.comap f ψ).toStrictPiecewisePolynomial :=
  ext fun x ↦ by simp

/-- If `f : FanHom Ψ Φ` is surjective onto `Φ.support` (`Φ.support ⊆ f.realMap '' Ψ.support`), then
pullback `StrictPiecewisePolynomial.comap f` is injective. -/
theorem comap_injective_of_support_subset_image (f : FanHom Ψ Φ)
    (hsurj : Φ.support ⊆ f.realMap '' Ψ.support) :
    Function.Injective (comap f) := by
  intro g₁ g₂ h; ext ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := hsurj hy; exact DFunLike.congr_fun h ⟨x, hx⟩

end Comap

end StrictPiecewisePolynomial

/-- Pullback of strict piecewise polynomials along any subdivision `Ψ.IsSubdivision Φ` is
injective. -/
theorem IsSubdivision.comap_strictPiecewisePolynomial_injective {Ψ Φ : Fan i}
    (h : Ψ.IsSubdivision Φ) :
    Function.Injective (StrictPiecewisePolynomial.comap h.toFanHom) := by
  refine StrictPiecewisePolynomial.comap_injective_of_support_subset_image h.toFanHom ?_
  rw [h.toFanHom_realMap, LinearMap.id_coe, Set.image_id, h.support_eq]

end StrictPiecewisePolynomialRing

section CourantRayExtension

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The *Courant ray-indicator support function* on a regular fan `Φ` attached to `ρ : Φ.Ray`: the
unique integral support function taking value `1` at `i (Φ.rayGenerator ρ)` and `0` at
`i (Φ.rayGenerator ν)` for `ν ≠ ρ` (corresponding to `-Φ.primeDivisor ρ`). -/
noncomputable def courantSupportFunction (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    SupportFunction Φ :=
  (Φ.supportFunctionEquivDivisor hΦ).symm (-Φ.primeDivisor ρ)

theorem courantSupportFunction_def (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    Φ.courantSupportFunction hΦ ρ =
      (Φ.supportFunctionEquivDivisor hΦ).symm (-Φ.primeDivisor ρ) := (rfl)

@[simp, grind =] theorem divisorOfSupportFunction_courantSupportFunction (Φ : Fan i)
    (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    Φ.divisorOfSupportFunction (Φ.courantSupportFunction hΦ ρ) = -Φ.primeDivisor ρ := by
  rw [courantSupportFunction_def, divisorOfSupportFunction_supportFunctionEquivDivisor_symm]

@[simp, grind =] theorem courantSupportFunction_apply_self (Φ : Fan i) (hΦ : Φ.IsRegular)
    (ρ : Φ.Ray) :
    Φ.courantSupportFunction hΦ ρ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ = 1 := by
  rw [courantSupportFunction_def, supportFunctionEquivDivisor_symm_apply_rayGenerator]; simp

theorem courantSupportFunction_apply_of_ne (Φ : Fan i) (hΦ : Φ.IsRegular) {ρ ν : Φ.Ray}
    (hne : ν ≠ ρ) :
    Φ.courantSupportFunction hΦ ρ ⟨i (Φ.rayGenerator ν), Φ.rayGenerator_mem_support ν⟩ = 0 := by
  rw [courantSupportFunction_def, supportFunctionEquivDivisor_symm_apply_rayGenerator]
  simp [Φ.primeDivisor_apply_of_ne hne]

theorem eq_courantSupportFunction_iff {Φ : Fan i} (hΦ : Φ.IsRegular) {ψ : SupportFunction Φ}
    {ρ : Φ.Ray} :
    ψ = Φ.courantSupportFunction hΦ ρ ↔
      ψ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ = 1 ∧
        ∀ ν : Φ.Ray, ν ≠ ρ →
          ψ ⟨i (Φ.rayGenerator ν), Φ.rayGenerator_mem_support ν⟩ = 0 := by
  rw [supportFunction_eq_iff_forall_rayGenerator]
  refine ⟨fun h ↦ ⟨(h ρ).trans (Φ.courantSupportFunction_apply_self hΦ ρ), fun ν hne ↦
    (h ν).trans (Φ.courantSupportFunction_apply_of_ne hΦ hne)⟩, fun ⟨hself, hne⟩ ν ↦ ?_⟩
  by_cases hν : ν = ρ
  · subst hν; exact hself.trans (Φ.courantSupportFunction_apply_self hΦ ν).symm
  · exact (hne ν hν).trans (Φ.courantSupportFunction_apply_of_ne hΦ hν).symm

theorem courantSupportFunction_apply_eq_zero_of_not_le (Φ : Fan i) (hΦ : Φ.IsRegular) {ρ : Φ.Ray}
    {σ : Φ.cones} (hρσ : ¬ ρ.toCone ≤ σ) {x : V} (hx : x ∈ σ.1) :
    Φ.courantSupportFunction hΦ ρ ⟨x, Φ.subset_support σ.2 hx⟩ = 0 := by
  obtain ⟨m, hm⟩ := (Φ.courantSupportFunction hΦ ρ).exists_character σ.1 σ.2
  have hx_hull : x ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ν : Φ.Ray | ν.toCone ≤ σ}) := by
    rwa [Φ.hull_rayGenerator_eq_cone σ]
  have hker : ((i ∘ Φ.rayGenerator) '' {ν : Φ.Ray | ν.toCone ≤ σ}) ⊆
      LinearMap.ker (Φ.lattice.realCharacter m) := by
    rintro _ ⟨ν, hν, rfl⟩
    exact (hm (i (Φ.rayGenerator ν)) (Φ.rayGenerator_mem_of_le hν)).symm.trans
      (Φ.courantSupportFunction_apply_of_ne hΦ (fun h ↦ hρσ (h ▸ hν)))
  exact (hm x hx).trans (Submodule.span_le.2 hker (PointedCone.hull_le_span ℝ _ hx_hull))

/-- The Courant ray-indicator generator in `StrictPiecewisePolynomial Φ` for a regular fan `Φ`. -/
noncomputable def courantPiecewisePoly (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    StrictPiecewisePolynomial Φ :=
  (Φ.courantSupportFunction hΦ ρ).toStrictPiecewisePolynomial

theorem courantPiecewisePoly_def (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    Φ.courantPiecewisePoly hΦ ρ =
      (Φ.courantSupportFunction hΦ ρ).toStrictPiecewisePolynomial := (rfl)

@[simp, grind =] theorem courantPiecewisePoly_apply (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray)
    (x : Φ.support) : Φ.courantPiecewisePoly hΦ ρ x = Φ.courantSupportFunction hΦ ρ x := (rfl)

theorem courantPiecewisePoly_apply_self (Φ : Fan i) (hΦ : Φ.IsRegular) (ρ : Φ.Ray) :
    Φ.courantPiecewisePoly hΦ ρ ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ = 1 :=
  Φ.courantSupportFunction_apply_self hΦ ρ

theorem courantPiecewisePoly_apply_of_ne (Φ : Fan i) (hΦ : Φ.IsRegular) {ρ ν : Φ.Ray}
    (hne : ν ≠ ρ) :
    Φ.courantPiecewisePoly hΦ ρ ⟨i (Φ.rayGenerator ν), Φ.rayGenerator_mem_support ν⟩ = 0 :=
  Φ.courantSupportFunction_apply_of_ne hΦ hne

theorem courantPiecewisePoly_apply_eq_zero_of_not_le (Φ : Fan i) (hΦ : Φ.IsRegular) {ρ : Φ.Ray}
    {σ : Φ.cones} (hρσ : ¬ ρ.toCone ≤ σ) {x : V} (hx : x ∈ σ.1) :
    Φ.courantPiecewisePoly hΦ ρ ⟨x, Φ.subset_support σ.2 hx⟩ = 0 :=
  Φ.courantSupportFunction_apply_eq_zero_of_not_le hΦ hρσ hx

/-- **Ray-subset polynomial extension** on a regular fan `Φ`: evaluating any integer polynomial
`Q : MvPolynomial S ℤ` in a subset of rays `S : Set Φ.Ray` at the Courant generators
`fun ρ : S ↦ Φ.courantPiecewisePoly hΦ ρ.1` defines a global `StrictPiecewisePolynomial Φ`. -/
noncomputable def raySubsetPiecewisePoly (Φ : Fan i) (hΦ : Φ.IsRegular) (S : Set Φ.Ray) :
    MvPolynomial S ℤ →+* StrictPiecewisePolynomial Φ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (StrictPiecewisePolynomial Φ))
    (fun ρ : S ↦ Φ.courantPiecewisePoly hΦ ρ.1)

theorem raySubsetPiecewisePoly_def (Φ : Fan i) (hΦ : Φ.IsRegular) (S : Set Φ.Ray) :
    Φ.raySubsetPiecewisePoly hΦ S =
      MvPolynomial.eval₂Hom (Int.castRingHom (StrictPiecewisePolynomial Φ))
        (fun ρ : S ↦ Φ.courantPiecewisePoly hΦ ρ.1) := (rfl)

@[simp, grind =] theorem raySubsetPiecewisePoly_X (Φ : Fan i) (hΦ : Φ.IsRegular) (S : Set Φ.Ray)
    (ρ : S) : Φ.raySubsetPiecewisePoly hΦ S (MvPolynomial.X ρ) = Φ.courantPiecewisePoly hΦ ρ.1 := by
  rw [raySubsetPiecewisePoly_def, MvPolynomial.eval₂Hom_X']

theorem raySubsetPiecewisePoly_apply (Φ : Fan i) (hΦ : Φ.IsRegular) (S : Set Φ.Ray)
    (Q : MvPolynomial S ℤ) (x : Φ.support) :
    Φ.raySubsetPiecewisePoly hΦ S Q x =
      MvPolynomial.eval₂ (Int.castRingHom ℝ)
        (fun ρ : S ↦ Φ.courantPiecewisePoly hΦ ρ.1 x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C k =>
    rw [raySubsetPiecewisePoly_def, MvPolynomial.eval₂Hom_C, eq_intCast,
      StrictPiecewisePolynomial.intCast_apply, MvPolynomial.eval₂_C, eq_intCast]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p ρ hp => simp [map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

theorem raySubsetPiecewisePoly_apply_of_disjoint (Φ : Fan i) (hΦ : Φ.IsRegular) {S : Set Φ.Ray}
    (Q : MvPolynomial S ℤ) {σ : Φ.cones} (hdisj : ∀ ρ ∈ S, ¬ ρ.toCone ≤ σ) {x : V}
    (hx : x ∈ σ.1) :
    Φ.raySubsetPiecewisePoly hΦ S Q ⟨x, Φ.subset_support σ.2 hx⟩ = (Q.constantCoeff : ℝ) := by
  rw [raySubsetPiecewisePoly_apply]
  have hzero : (fun ρ : S ↦ Φ.courantPiecewisePoly hΦ ρ.1 ⟨x, Φ.subset_support σ.2 hx⟩) = 0 :=
    funext fun ρ ↦ Φ.courantPiecewisePoly_apply_eq_zero_of_not_le hΦ (hdisj ρ.1 ρ.2) hx
  rw [hzero, MvPolynomial.eval₂_zero_apply, eq_intCast]

/-- If `Q : MvPolynomial S ℤ` has zero constant term (`Q.constantCoeff = 0`), then its global
extension `Φ.raySubsetPiecewisePoly hΦ S Q` vanishes identically on every cone `σ ∈ Φ.cones` whose
rays are disjoint from `S`. -/
theorem raySubsetPiecewisePoly_eq_zero_of_disjoint (Φ : Fan i) (hΦ : Φ.IsRegular) {S : Set Φ.Ray}
    {Q : MvPolynomial S ℤ} (hQ : Q.constantCoeff = 0) {σ : Φ.cones}
    (hdisj : ∀ ρ ∈ S, ¬ ρ.toCone ≤ σ) {x : V} (hx : x ∈ σ.1) :
    Φ.raySubsetPiecewisePoly hΦ S Q ⟨x, Φ.subset_support σ.2 hx⟩ = 0 := by
  rw [Φ.raySubsetPiecewisePoly_apply_of_disjoint hΦ Q hdisj hx, hQ, Int.cast_zero]

/-- Evaluating `Φ.raySubsetPiecewisePoly hΦ S Q` at the primitive ray generator of any ray `ρ₀ : S`
recovers the value of `Q` at the Kronecker indicator `ν ↦ if ν = ρ₀ then 1 else 0` on `S`. -/
theorem raySubsetPiecewisePoly_apply_rayGenerator (Φ : Fan i) (hΦ : Φ.IsRegular) (S : Set Φ.Ray)
    [DecidableEq S] (Q : MvPolynomial S ℤ) (ρ₀ : S) :
    Φ.raySubsetPiecewisePoly hΦ S Q ⟨i (Φ.rayGenerator ρ₀.1), Φ.rayGenerator_mem_support ρ₀.1⟩ =
      (MvPolynomial.eval (fun ν : S ↦ if ν = ρ₀ then (1 : ℤ) else 0) Q : ℝ) := by
  rw [raySubsetPiecewisePoly_apply]
  let f : S → ℤ := fun ν ↦ if ν = ρ₀ then 1 else 0
  have hind : (fun ν : S ↦
      Φ.courantPiecewisePoly hΦ ν.1 ⟨i (Φ.rayGenerator ρ₀.1), Φ.rayGenerator_mem_support ρ₀.1⟩) =
      fun ν : S ↦ (f ν : ℝ) := by
    ext ν; by_cases h : ν = ρ₀
    · subst h; simp only [f, ↓reduceIte, Int.cast_one]
      exact Φ.courantPiecewisePoly_apply_self hΦ ν.1
    · simp only [f, h, ↓reduceIte, Int.cast_zero]
      exact Φ.courantPiecewisePoly_apply_of_ne hΦ (fun hval ↦ h (Subtype.ext hval.symm))
  rw [hind]
  change MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun ν : S ↦ (f ν : ℝ)) Q =
    (MvPolynomial.eval f Q : ℝ)
  induction Q using MvPolynomial.induction_on with
  | C k => rw [MvPolynomial.eval₂_C, eq_intCast, MvPolynomial.eval_C]
  | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, Int.cast_add, hp, hq]
  | mul_X p ν hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X, Int.cast_mul,
      hp]

end CourantRayExtension

section SplitModificationColimitLimit

variable {I : Type*} [Preorder I] (R : I → Type*) [∀ α, CommRing (R α)]

/-- Bundled `DirectedSystem` witness from explicit identity and composition laws for `φ`. -/
theorem directedSystem_of_ringHom (φ : ∀ α β, α ≤ β → (R α →+* R β))
    (hφ_id : ∀ α x, φ α α le_rfl x = x)
    (hφ_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) x,
      φ β γ hβγ (φ α β hαβ x) = φ α γ (hαβ.trans hβγ) x) :
    DirectedSystem R (fun α β h x ↦ φ α β h x) :=
  ⟨hφ_id, fun {_ _ _} hαβ hβγ x ↦ hφ_comp _ _ _ hαβ hβγ x⟩

/-- The directed colimit commutative ring `varinjlim_{α ∈ I} R_α` of a directed system of
commutative rings `R` with transition ring homomorphisms `φ`, realized as `DirectLimit R φ`. -/
abbrev DirectedRingColimit [IsDirected I (· ≤ ·)] (φ : ∀ α β, α ≤ β → (R α →+* R β))
    [DirectedSystem R (fun α β h x ↦ φ α β h x)] : Type _ := DirectLimit R φ

namespace DirectedRingColimit

variable {R} [IsDirected I (· ≤ ·)] [Nonempty I]
  (φ : ∀ α β, α ≤ β → (R α →+* R β)) [DirectedSystem R (fun α β h x ↦ φ α β h x)]

/-- Canonical stage ring homomorphism `R α →+* DirectedRingColimit R φ`. -/
noncomputable def of (α : I) : R α →+* DirectedRingColimit R φ := DirectLimit.Ring.of R φ α

theorem of_def (α : I) : of φ α = DirectLimit.Ring.of R φ α := (rfl)

@[simp, grind =] theorem of_map {α β : I} (h : α ≤ β) (x : R α) :
    of φ β (φ α β h x) = of φ α x := DirectLimit.Ring.of_f h x

theorem of_eq_of_iff {α β : I} {x : R α} {y : R β} :
    of φ α x = of φ β y ↔
      ∃ (γ : I) (hαγ : α ≤ γ) (hβγ : β ≤ γ), φ α γ hαγ x = φ β γ hβγ y := Quotient.eq

theorem of_injective_of_transition_injective
    (hinj : ∀ α β (h : α ≤ β), Function.Injective (φ α β h)) (α : I) :
    Function.Injective (of φ α) := DirectLimit.mk_injective φ hinj α

/-- When the transition maps `φ α β h` admit left-inverse additive pushforwards `π α β h`
(`π α β h (φ α β h x) = x`), every canonical stage map `of φ α` is injective. -/
theorem of_injective (π : ∀ α β, α ≤ β → (R β →+ R α))
    (hsec : ∀ α β (h : α ≤ β) x, π α β h (φ α β h x) = x) (α : I) :
    Function.Injective (of φ α) :=
  of_injective_of_transition_injective φ
    (fun α β h ↦ Function.LeftInverse.injective (hsec α β h)) α

end DirectedRingColimit

/-- The inverse limit additive commutative group `varprojlim_{α ∈ I} R_α` consisting of families
`(y α)_{α : I}` compatible under additive pushforward maps `π α β h : R β →+ R α` (`α ≤ β`). -/
abbrev InverseGroupLimit (π : ∀ α β, α ≤ β → (R β →+ R α)) : Type _ :=
  { y : ∀ α : I, R α // ∀ α β (h : α ≤ β), π α β h (y β) = y α }

namespace InverseGroupLimit

variable {R} {π : ∀ α β, α ≤ β → (R β →+ R α)}

theorem ext {y₁ y₂ : InverseGroupLimit R π} (h : ∀ α : I, y₁.1 α = y₂.1 α) : y₁ = y₂ :=
  Subtype.ext (funext h)

instance instZero : Zero (InverseGroupLimit R π) := ⟨⟨0, fun _ _ _ ↦ map_zero _⟩⟩

instance instAdd : Add (InverseGroupLimit R π) :=
  ⟨fun y₁ y₂ ↦ ⟨y₁.1 + y₂.1, fun α β h ↦ by simp [map_add, y₁.2 α β h, y₂.2 α β h]⟩⟩

instance instNeg : Neg (InverseGroupLimit R π) :=
  ⟨fun y ↦ ⟨-y.1, fun α β h ↦ by simp [map_neg, y.2 α β h]⟩⟩

instance instSub : Sub (InverseGroupLimit R π) :=
  ⟨fun y₁ y₂ ↦ ⟨y₁.1 - y₂.1, fun α β h ↦ by simp [map_sub, y₁.2 α β h, y₂.2 α β h]⟩⟩

instance instSMulNat : SMul ℕ (InverseGroupLimit R π) :=
  ⟨fun n y ↦ ⟨n • y.1, fun α β h ↦ by
    change π α β h (n • y.1 β) = n • y.1 α; rw [map_nsmul, y.2 α β h]⟩⟩

instance instSMulInt : SMul ℤ (InverseGroupLimit R π) :=
  ⟨fun z y ↦ ⟨z • y.1, fun α β h ↦ by
    change π α β h (z • y.1 β) = z • y.1 α; rw [map_zsmul, y.2 α β h]⟩⟩

instance instAddCommGroup : AddCommGroup (InverseGroupLimit R π) :=
  Subtype.coe_injective.addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end InverseGroupLimit

section OverlapAndComparison

variable {R}

private lemma pushforward_pullback_eq_of_le
    (φ : ∀ α β, α ≤ β → (R α →+* R β)) [DirectedSystem R (fun α β h x ↦ φ α β h x)]
    (π : ∀ α β, α ≤ β → (R β →+ R α))
    (hπ_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) x,
      π α β hαβ (π β γ hβγ x) = π α γ (hαβ.trans hβγ) x)
    (hsec : ∀ α β (h : α ≤ β) x, π α β h (φ α β h x) = x)
    {α β γ δ : I} (hαγ : α ≤ γ) (hβγ : β ≤ γ) (hγδ : γ ≤ δ) (x : R α) :
    π β δ (hβγ.trans hγδ) (φ α δ (hαγ.trans hγδ) x) = π β γ hβγ (φ α γ hαγ x) := by
  rw [← hπ_comp β γ δ hβγ hγδ, ← DirectedSystem.map_map' φ hαγ hγδ, hsec γ δ hγδ]

variable [IsDirected I (· ≤ ·)]
  (φ : ∀ α β, α ≤ β → (R α →+* R β)) [DirectedSystem R (fun α β h x ↦ φ α β h x)]
  (π : ∀ α β, α ≤ β → (R β →+ R α))

private lemma pushforward_pullback_indep
    (hπ_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) x,
      π α β hαβ (π β γ hβγ x) = π α γ (hαβ.trans hβγ) x)
    (hsec : ∀ α β (h : α ≤ β) x, π α β h (φ α β h x) = x)
    {α β γ₁ γ₂ : I} (hα₁ : α ≤ γ₁) (hβ₁ : β ≤ γ₁) (hα₂ : α ≤ γ₂) (hβ₂ : β ≤ γ₂) (x : R α) :
    π β γ₁ hβ₁ (φ α γ₁ hα₁ x) = π β γ₂ hβ₂ (φ α γ₂ hα₂ x) := by
  obtain ⟨δ, h₁δ, h₂δ⟩ := directed_of (· ≤ ·) γ₁ γ₂
  rw [← pushforward_pullback_eq_of_le φ π hπ_comp hsec hα₁ hβ₁ h₁δ x,
    ← pushforward_pullback_eq_of_le φ π hπ_comp hsec hα₂ hβ₂ h₂δ x]

private noncomputable def stageToInverseLimit
    (hπ_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) x,
      π α β hαβ (π β γ hβγ x) = π α γ (hαβ.trans hβγ) x)
    (hsec : ∀ α β (h : α ≤ β) x, π α β h (φ α β h x) = x)
    (α : I) : R α →+ InverseGroupLimit R π where
  toFun x :=
    { val := fun β ↦
        let d := directed_of (· ≤ ·) α β
        π β d.choose d.choose_spec.2 (φ α d.choose d.choose_spec.1 x)
      property := fun β₁ β₂ h₁₂ ↦ by
        dsimp only; set d₁ := directed_of (· ≤ ·) α β₁; set d₂ := directed_of (· ≤ ·) α β₂
        rw [hπ_comp β₁ β₂ d₂.choose h₁₂ d₂.choose_spec.2]
        exact pushforward_pullback_indep φ π hπ_comp hsec
          d₂.choose_spec.1 (h₁₂.trans d₂.choose_spec.2) d₁.choose_spec.1 d₁.choose_spec.2 x }
  map_zero' := InverseGroupLimit.ext fun _ ↦ by change π _ _ _ (φ _ _ _ 0) = 0; simp
  map_add' x y := InverseGroupLimit.ext fun _ ↦ by
    change π _ _ _ (φ _ _ _ (x + y)) = π _ _ _ (φ _ _ _ x) + π _ _ _ (φ _ _ _ y)
    rw [map_add, map_add]

variable [Nonempty I]

/-- Canonical additive group homomorphism from the directed ring colimit `DirectedRingColimit R φ`
into the inverse group limit `InverseGroupLimit R π` of a split modification system. -/
noncomputable def colimitToInverseLimit
    (hπ_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) x,
      π α β hαβ (π β γ hβγ x) = π α γ (hαβ.trans hβγ) x)
    (hsec : ∀ α β (h : α ≤ β) x, π α β h (φ α β h x) = x) :
    DirectedRingColimit R φ →+ InverseGroupLimit R π where
  toFun := DirectLimit.lift φ (fun α ↦ stageToInverseLimit φ π hπ_comp hsec α) fun α α' h x ↦
    InverseGroupLimit.ext fun β ↦ by
      change π _ _ _ (φ _ _ _ x) = π _ _ _ (φ _ _ _ (φ α α' h x))
      set d₁ := directed_of (· ≤ ·) α β; set d₂ := directed_of (· ≤ ·) α' β
      rw [DirectedSystem.map_map' φ h d₂.choose_spec.1]
      exact pushforward_pullback_indep φ π hπ_comp hsec
        d₁.choose_spec.1 d₁.choose_spec.2 (h.trans d₂.choose_spec.1) d₂.choose_spec.2 x
  map_zero' := DirectLimit.lift_zero _ _
  map_add' := DirectLimit.lift_add _ _

theorem colimitToInverseLimit_of_apply
    (hπ_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) x,
      π α β hαβ (π β γ hβγ x) = π α γ (hαβ.trans hβγ) x)
    (hsec : ∀ α β (h : α ≤ β) x, π α β h (φ α β h x) = x)
    {α β γ : I} (hαγ : α ≤ γ) (hβγ : β ≤ γ) (x : R α) :
    (colimitToInverseLimit φ π hπ_comp hsec (DirectedRingColimit.of φ α x)).1 β =
      π β γ hβγ (φ α γ hαγ x) :=
  pushforward_pullback_indep φ π hπ_comp hsec _ _ hαγ hβγ x

@[simp, grind =] theorem colimitToInverseLimit_of_apply_of_le
    (hπ_id : ∀ α x, π α α le_rfl x = x)
    (hπ_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) x,
      π α β hαβ (π β γ hβγ x) = π α γ (hαβ.trans hβγ) x)
    (hsec : ∀ α β (h : α ≤ β) x, π α β h (φ α β h x) = x)
    {α β : I} (h : α ≤ β) (x : R α) :
    (colimitToInverseLimit φ π hπ_comp hsec (DirectedRingColimit.of φ α x)).1 β = φ α β h x := by
  rw [colimitToInverseLimit_of_apply φ π hπ_comp hsec h le_rfl x, hπ_id]

/-- The comparison homomorphism `colimitToInverseLimit` from the directed colimit ring into the
inverse limit group is injective. -/
theorem colimitToInverseLimit_injective
    (hπ_id : ∀ α x, π α α le_rfl x = x)
    (hπ_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) x,
      π α β hαβ (π β γ hβγ x) = π α γ (hαβ.trans hβγ) x)
    (hsec : ∀ α β (h : α ≤ β) x, π α β h (φ α β h x) = x) :
    Function.Injective (colimitToInverseLimit φ π hπ_comp hsec) := by
  rw [injective_iff_map_eq_zero]; refine DirectLimit.induction φ fun α x hx ↦ ?_
  have hval := congrArg (fun y : InverseGroupLimit R π ↦ y.1 α) hx
  change (colimitToInverseLimit φ π hπ_comp hsec (DirectedRingColimit.of φ α x)).1 α = 0 at hval
  rw [colimitToInverseLimit_of_apply_of_le φ π hπ_id hπ_comp hsec le_rfl,
    DirectedSystem.map_self' φ] at hval
  change DirectedRingColimit.of φ α x = 0; rw [hval, map_zero]

/-- **Stabilization criterion**: an inverse-limit family `y : InverseGroupLimit R π` lies in the
image of `colimitToInverseLimit` if and only if there exists a stage `α₀ : I` above which `y`
stabilizes under pullback (`∀ β (h : α₀ ≤ β), y.1 β = φ α₀ β h (y.1 α₀)`). -/
theorem mem_range_colimitToInverseLimit_iff
    (hπ_id : ∀ α x, π α α le_rfl x = x)
    (hπ_comp : ∀ α β γ (hαβ : α ≤ β) (hβγ : β ≤ γ) x,
      π α β hαβ (π β γ hβγ x) = π α γ (hαβ.trans hβγ) x)
    (hsec : ∀ α β (h : α ≤ β) x, π α β h (φ α β h x) = x)
    (y : InverseGroupLimit R π) :
    y ∈ Set.range (colimitToInverseLimit φ π hπ_comp hsec) ↔
      ∃ α₀ : I, ∀ β (h : α₀ ≤ β), y.1 β = φ α₀ β h (y.1 α₀) := by
  refine ⟨?_, fun ⟨α₀, hstab⟩ ↦
    ⟨DirectedRingColimit.of φ α₀ (y.1 α₀), InverseGroupLimit.ext fun β ↦ ?_⟩⟩
  · rintro ⟨u, rfl⟩; refine DirectLimit.induction φ (fun α₀ x ↦ ⟨α₀, fun β h ↦ ?_⟩) u
    change (colimitToInverseLimit φ π hπ_comp hsec (DirectedRingColimit.of φ α₀ x)).1 β =
      φ α₀ β h ((colimitToInverseLimit φ π hπ_comp hsec (DirectedRingColimit.of φ α₀ x)).1 α₀)
    rw [colimitToInverseLimit_of_apply_of_le φ π hπ_id hπ_comp hsec h,
      colimitToInverseLimit_of_apply_of_le φ π hπ_id hπ_comp hsec le_rfl,
      DirectedSystem.map_self' φ]
  · obtain ⟨γ, hαγ, hβγ⟩ := directed_of (· ≤ ·) α₀ β
    rw [colimitToInverseLimit_of_apply φ π hπ_comp hsec hαγ hβγ, ← hstab γ hαγ]; exact y.2 β γ hβγ

end OverlapAndComparison

end SplitModificationColimitLimit

end Fan

section ProjectiveLineWitnesses

/-- The ring `StrictPiecewisePolynomial projectiveLineFan` on `ℙ¹` is nontrivial. -/
theorem nontrivial_projectiveLineStrictPiecewisePolynomial :
    Nontrivial (Fan.StrictPiecewisePolynomial projectiveLineFan) := by
  have hx : (0 : Fin 1 → ℝ) ∈ projectiveLineFan.support :=
    projectiveLineFan.zero_mem_support affineRayCone_mem_projectiveLineFan
  exact ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using DFunLike.congr_fun h ⟨0, hx⟩)⟩⟩

noncomputable instance instNontrivialProjectiveLineStrictPiecewisePolynomial :
    Nontrivial (Fan.StrictPiecewisePolynomial projectiveLineFan) :=
  nontrivial_projectiveLineStrictPiecewisePolynomial

/-- The Courant piecewise-linear generator `projectiveLineFan.courantPiecewisePoly
isRegular_projectiveLineFan projectiveLinePosRay` (`x ↦ max(x₀, 0)` on `ℝ`) is strictly piecewise
polynomial on `ℙ¹` and does **not** lie in `Set.range projectiveLineFan.ofGlobalPoly`. -/
theorem courantPiecewisePoly_projectiveLinePosRay_notMem_range_ofGlobalPoly :
    projectiveLineFan.courantPiecewisePoly isRegular_projectiveLineFan projectiveLinePosRay ∉
      Set.range projectiveLineFan.ofGlobalPoly := by
  rintro ⟨P, hP⟩
  let i₁ := (Int.castAddHom ℝ).compLeft (Fin 1)
  let toPoly : MvPolynomial ((Fin 1 → ℤ) →+ ℤ) ℤ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℝ))
      (fun m : (Fin 1 → ℤ) →+ ℤ ↦ Polynomial.C (m 1 : ℝ) * Polynomial.X)
  have hQ_eval (p : MvPolynomial ((Fin 1 → ℤ) →+ ℤ) ℤ) (t : ℝ) :
      (toPoly p).eval t = evalCharacterPoly projectiveLineFan.lattice p (t • (1 : Fin 1 → ℝ)) := by
    induction p using MvPolynomial.induction_on with
    | C k =>
      change (MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℝ)) _ (MvPolynomial.C k)).eval t =
        evalCharacterPoly projectiveLineFan.lattice (MvPolynomial.C k) (t • (1 : Fin 1 → ℝ))
      rw [MvPolynomial.eval₂Hom_C, eq_intCast, Polynomial.eval_intCast, evalCharacterPoly_C]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, Pi.add_apply, hp, hq]
    | mul_X p m hp =>
      have hX : toPoly (MvPolynomial.X m) = Polynomial.C (m 1 : ℝ) * Polynomial.X :=
        MvPolynomial.eval₂Hom_X' _ _ m
      have hm1 : projectiveLineFan.lattice.realCharacter m (1 : Fin 1 → ℝ) = (m 1 : ℝ) := by
        rw [← intCast_finOne_one]; exact projectiveLineFan.lattice.realCharacter_apply m 1
      rw [map_mul, hX, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, map_mul, Pi.mul_apply, evalCharacterPoly_X, map_smul, smul_eq_mul,
        hp, hm1]; ring
  have hQ_neg (n : ℕ) : (toPoly P).eval (-(n : ℝ) - 1) = 0 := by
    let t : ℝ := -(n : ℝ) - 1
    have ht_neg : t ≤ 0 := by have := Nat.cast_nonneg (α := ℝ) n; dsimp [t]; linarith
    have hx_neg : t • (1 : Fin 1 → ℝ) ∈ negativeRayCone := by
      rw [mem_negativeRayCone_iff]; simpa using ht_neg
    have hnot_le : ¬ projectiveLinePosRay.toCone ≤
        (⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan⟩ : projectiveLineFan.cones) := by
      intro hle; have hmem := hle (projectiveLineFan.rayGenerator_mem projectiveLinePosRay)
      rw [rayGenerator_projectiveLinePosRay, intCast_finOne_one, mem_negativeRayCone_iff] at hmem
      norm_num at hmem
    rw [hQ_eval P t]
    have hval := DFunLike.congr_fun hP ⟨t • (1 : Fin 1 → ℝ),
      projectiveLineFan.subset_support negativeRayCone_mem_projectiveLineFan hx_neg⟩
    rw [Fan.ofGlobalPoly_apply] at hval; rw [hval]
    exact projectiveLineFan.courantPiecewisePoly_apply_eq_zero_of_not_le
      isRegular_projectiveLineFan hnot_le hx_neg
  have hQ_zero : toPoly P = 0 := Polynomial.eq_zero_of_infinite_isRoot (toPoly P) <|
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ -(n : ℝ) - 1)
      (fun a b hab ↦ Nat.cast_injective (R := ℝ) (by dsimp at hab; linarith)) hQ_neg
  have h1 := hQ_eval P 1; rw [hQ_zero, Polynomial.eval_zero, one_smul] at h1
  have hpos := DFunLike.congr_fun hP ⟨i₁ (projectiveLineFan.rayGenerator projectiveLinePosRay),
    projectiveLineFan.rayGenerator_mem_support projectiveLinePosRay⟩
  rw [Fan.ofGlobalPoly_apply, Fan.courantPiecewisePoly_apply_self] at hpos
  change evalCharacterPoly projectiveLineFan.lattice P
    (i₁ (projectiveLineFan.rayGenerator projectiveLinePosRay)) = 1 at hpos
  have hgen : i₁ (projectiveLineFan.rayGenerator projectiveLinePosRay) = (1 : Fin 1 → ℝ) := by
    rw [rayGenerator_projectiveLinePosRay]; exact intCast_finOne_one
  rw [hgen, ← h1] at hpos; exact zero_ne_one hpos

end ProjectiveLineWitnesses

end TauCeti.Toric
