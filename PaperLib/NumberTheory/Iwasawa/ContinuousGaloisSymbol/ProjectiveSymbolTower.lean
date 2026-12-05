/-
Tate's ℓ-adic projective symbol tower, ℤ_ℓ-module structure on inverse-limit degree-two
continuous cohomology, Kummer cup-product coherence, and the corestriction projection formula.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.CupNorm
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.LocalSymbol
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Real
public import TauCeti.FieldTheory.GaloisCohomology.Steinberg
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ProjectionFormula
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist

/-!
# Tate's $\ell$-Adic Projective Symbol Tower and Projection Formula

For a field $F$ and a prime $\ell$ invertible in $F$, Tate's continuous Galois symbol passes from
finite-level Kummer cup products in $H^2(G_F, P_n)$ across an inverse system of discrete
$\ell^n$-torsion $G_F$-modules $(P_n, \pi_n)$ to $\varprojlim_n H^2(G_F, P_n)$. This module
constructs the projective-limit carrier, equips it with its $\mathbb{Z}_\ell$-module structure via
residue truncations, proves coherence and Steinberg relations for the $\ell$-adic Kummer symbol,
establishes restriction compatibility and Tate's projection formula along finite separable
extensions, and gives concrete $2$-adic witnesses over $\mathbb{Q}$ and $\mathbb{R}$ together with
characteristic-$\ell$ collapse over $\mathbb{Z}/\ell\mathbb{Z}$.

## Main declarations

* `EtaleCohomology.ContinuousGaloisSymbol.explicitCup11_naturality_discrete`,
  `EtaleCohomology.ContinuousGaloisSymbol.kummerCupTowerLevelHom`,
  `EtaleCohomology.ContinuousGaloisSymbol.explicitCoeff2_kummerCupTowerLevelHom_of_dvd`, and
  invertibility helpers `isUnit_natCast_pow_of_isUnit` and `isUnit_natCast_map`.
* `EtaleCohomology.ContinuousGaloisSymbol.ProjectiveH2Tower`, `ProjectiveH2Tower.eval`, and
  `EtaleCohomology.ContinuousGaloisSymbol.instModulePadicIntProjectiveH2Tower`.
* `EtaleCohomology.ContinuousGaloisSymbol.padicKummerSymbolHom` and
  `EtaleCohomology.ContinuousGaloisSymbol.padicKummerBaseChangeHom`.
* `EtaleCohomology.ContinuousGaloisSymbol.galoisResLinearMap_padicKummerSymbolHom` and
  `EtaleCohomology.ContinuousGaloisSymbol.galoisCorLinearMap_padicKummerSymbolHom`.
* `EtaleCohomology.ContinuousGaloisSymbol.KummerTensorSquare`,
  `EtaleCohomology.ContinuousGaloisSymbol.tatePadicSymbolHom`,
  `EtaleCohomology.ContinuousGaloisSymbol.eval_one_tatePadicSymbolHom_rat_neg_one_ne_zero`,
  `EtaleCohomology.ContinuousGaloisSymbol.eval_one_tatePadicSymbolHom_real_neg_one_ne_zero`, and
  `EtaleCohomology.ContinuousGaloisSymbol.tateTwistedH2Tower_zmod_eq_zero`.

## Source correspondence

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Invent.
  Math. 55 (1979), 251–295, §II.1.
-/

public section
noncomputable section
namespace PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol

open TauCeti TauCeti.ContCohomology _root_.ContinuousCohomology CategoryTheory

universe u v w

/-! ### Bilinear naturality of `explicitCup11` and finite-level Kummer cup coherence -/

section CupNaturalityAndLevelSymbol

/-- **Bilinear naturality of `explicitCup11` for discrete $G$-modules**. -/
theorem explicitCup11_naturality_discrete (G : Type u) [Group G] [TopologicalSpace G]
    [ContinuousMul G] (A₁ A₂ P B₁ B₂ Q : Type*) [AddCommGroup A₁] [TopologicalSpace A₁]
    [DiscreteTopology A₁] [DistribMulAction G A₁] [ContinuousSMul G A₁] [AddCommGroup A₂]
    [TopologicalSpace A₂] [DiscreteTopology A₂] [DistribMulAction G A₂] [ContinuousSMul G A₂]
    [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P] [DistribMulAction G P]
    [ContinuousSMul G P] [AddCommGroup B₁] [TopologicalSpace B₁] [DiscreteTopology B₁]
    [DistribMulAction G B₁] [ContinuousSMul G B₁] [AddCommGroup B₂] [TopologicalSpace B₂]
    [DiscreteTopology B₂] [DistribMulAction G B₂] [ContinuousSMul G B₂] [AddCommGroup Q]
    [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction G Q] [ContinuousSMul G Q]
    (μA : A₁ →+ A₂ →+ P) (hμA : ∀ (γ : G) (x : A₁) (y : A₂), μA (γ • x) (γ • y) = γ • μA x y)
    (μB : B₁ →+ B₂ →+ Q) (hμB : ∀ (γ : G) (x : B₁) (y : B₂), μB (γ • x) (γ • y) = γ • μB x y)
    (f₁ : A₁ →+[G] B₁) (f₂ : A₂ →+[G] B₂) (g : P →+[G] Q)
    (hpair : ∀ x y, g (μA x y) = μB (f₁ x) (f₂ y)) (u : H1 G A₁) (v : H1 G A₂) :
    explicitCoeff2 G P g continuous_of_discreteTopology
        (explicitCup11 G A₁ A₂ P μA continuous_of_discreteTopology hμA u v) =
      explicitCup11 G B₁ B₂ Q μB continuous_of_discreteTopology hμB
        (explicitCoeff1 G A₁ f₁ continuous_of_discreteTopology u)
        (explicitCoeff1 G A₂ f₂ continuous_of_discreteTopology v) :=
  explicitCoeff2_explicitCup11 G A₁ A₂ P B₁ B₂ Q μA continuous_of_discreteTopology hμA
    μB continuous_of_discreteTopology hμB f₁ f₂ g continuous_of_discreteTopology
    continuous_of_discreteTopology continuous_of_discreteTopology hpair u v

/-- Additive presentation of `TauCeti.kummerMap` on `Additive Fˣ`. -/
@[expose]
def kummerAdditiveHom (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Additive Fˣ →+ H1 (AbsoluteGaloisGroup F) (KummerCoeff F m) where
  toFun x := (kummerMap F m hm x.toMul).toAdd
  map_zero' := by simp
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]

section FixedLevel
variable (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
  (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction (AbsoluteGaloisGroup F) P] [ContinuousSMul (AbsoluteGaloisGroup F) P]
  (μ : KummerCoeff F m →+ KummerCoeff F m →+ P)
  (hμ : ∀ (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F m), μ (g • x) (g • y) = g • μ x y)

/-- **The finite-level Kummer cup symbol** `Additive Fˣ →+ Additive Fˣ →+ H²(G_F, P)`. -/
@[expose]
def kummerCupTowerLevelHom : Additive Fˣ →+ Additive Fˣ →+ H2 (AbsoluteGaloisGroup F) P :=
  ((explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m) P μ
    continuous_of_discreteTopology hμ).compl₂ (kummerAdditiveHom F m hm)).comp
    (kummerAdditiveHom F m hm)

@[simp]
theorem kummerCupTowerLevelHom_apply (x y : Additive Fˣ) :
    kummerCupTowerLevelHom F m hm P μ hμ x y =
      explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m) P μ
        continuous_of_discreteTopology hμ
        (kummerMap F m hm x.toMul).toAdd (kummerMap F m hm y.toMul).toAdd := rfl
end FixedLevel

/-- **Tate's divisibility level-transition coherence**: for `d ∣ m` with `IsUnit (m : F)`, pushing
the level-`m` Kummer cup symbol along `π` compatible with `kummerCoeffPow` yields level `d`. -/
theorem explicitCoeff2_kummerCupTowerLevelHom_of_dvd
    {F : Type u} [Field F] {d m : ℕ} (hd : d ∣ m) (hm : IsUnit (m : F))
    (Pm : Type v) [AddCommGroup Pm] [TopologicalSpace Pm] [DiscreteTopology Pm]
      [DistribMulAction (AbsoluteGaloisGroup F) Pm] [ContinuousSMul (AbsoluteGaloisGroup F) Pm]
    (Pd : Type w) [AddCommGroup Pd] [TopologicalSpace Pd] [DiscreteTopology Pd]
      [DistribMulAction (AbsoluteGaloisGroup F) Pd] [ContinuousSMul (AbsoluteGaloisGroup F) Pd]
    (μm : KummerCoeff F m →+ KummerCoeff F m →+ Pm)
    (hμm : ∀ (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F m), μm (g • x) (g • y) = g • μm x y)
    (μd : KummerCoeff F d →+ KummerCoeff F d →+ Pd)
    (hμd : ∀ (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F d), μd (g • x) (g • y) = g • μd x y)
    (π : Pm →+[AbsoluteGaloisGroup F] Pd)
    (hπ : ∀ x y, π (μm x y) = μd (kummerCoeffPow F hd x) (kummerCoeffPow F hd y))
    (x y : Additive Fˣ) :
    explicitCoeff2 (AbsoluteGaloisGroup F) Pm π continuous_of_discreteTopology
        (kummerCupTowerLevelHom F m hm Pm μm hμm x y) =
      kummerCupTowerLevelHom F d (isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hm) Pd μd hμd x y := by
  rw [kummerCupTowerLevelHom_apply, kummerCupTowerLevelHom_apply,
    explicitCup11_naturality_discrete (AbsoluteGaloisGroup F)
      (KummerCoeff F m) (KummerCoeff F m) Pm (KummerCoeff F d) (KummerCoeff F d) Pd
      μm hμm μd hμd (kummerCoeffPow F hd) (kummerCoeffPow F hd) π hπ,
    explicitCoeff1_kummerCoeffPow_kummerMap hm hd x.toMul,
    explicitCoeff1_kummerCoeffPow_kummerMap hm hd y.toMul]

/-- Invertibility of `ℓ` in `F` implies invertibility of `ℓ ^ n` in `F` for all `n : ℕ`. -/
theorem isUnit_natCast_pow_of_isUnit {F : Type u} [Field F] {ℓ : ℕ} (hℓ : IsUnit (ℓ : F))
    (n : ℕ) : IsUnit ((ℓ ^ n : ℕ) : F) := Nat.cast_pow (α := F) ℓ n ▸ hℓ.pow n

/-- Invertibility of `(m : F)` transfers along `algebraMap F E`. -/
theorem isUnit_natCast_map {F : Type u} [Field F] (E : Type v) [Field E] [Algebra F E] {m : ℕ}
    (hm : IsUnit (m : F)) : IsUnit (m : E) := by
  simpa only [map_natCast] using hm.map (algebraMap F E)

/-- **Tate's $\ell$-power transition coherence** at $d = \ell^n \mid \ell^{n+1} = m$. -/
theorem explicitCoeff2_kummerCupTowerLevelHom_prime_pow
    {F : Type u} [Field F] {ℓ : ℕ} (hℓ : IsUnit (ℓ : F)) (n : ℕ)
    (Psucc : Type v) [AddCommGroup Psucc] [TopologicalSpace Psucc] [DiscreteTopology Psucc]
      [DistribMulAction (AbsoluteGaloisGroup F) Psucc]
      [ContinuousSMul (AbsoluteGaloisGroup F) Psucc]
    (Pn : Type w) [AddCommGroup Pn] [TopologicalSpace Pn] [DiscreteTopology Pn]
      [DistribMulAction (AbsoluteGaloisGroup F) Pn] [ContinuousSMul (AbsoluteGaloisGroup F) Pn]
    (μsucc : KummerCoeff F (ℓ ^ (n + 1)) →+ KummerCoeff F (ℓ ^ (n + 1)) →+ Psucc)
    (hμsucc : ∀ (g : AbsoluteGaloisGroup F) x y, μsucc (g • x) (g • y) = g • μsucc x y)
    (μn : KummerCoeff F (ℓ ^ n) →+ KummerCoeff F (ℓ ^ n) →+ Pn)
    (hμn : ∀ (g : AbsoluteGaloisGroup F) x y, μn (g • x) (g • y) = g • μn x y)
    (π : Psucc →+[AbsoluteGaloisGroup F] Pn)
    (hπ : ∀ x y, π (μsucc x y) =
      μn (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) x)
        (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) y)) (x y : Additive Fˣ) :
    explicitCoeff2 (AbsoluteGaloisGroup F) Psucc π continuous_of_discreteTopology
        (kummerCupTowerLevelHom F (ℓ ^ (n + 1)) (isUnit_natCast_pow_of_isUnit hℓ (n + 1))
          Psucc μsucc hμsucc x y) =
      kummerCupTowerLevelHom F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) Pn μn hμn x y :=
  explicitCoeff2_kummerCupTowerLevelHom_of_dvd (pow_dvd_pow ℓ n.le_succ)
    (isUnit_natCast_pow_of_isUnit hℓ (n + 1)) Psucc Pn μsucc hμsucc μn hμn π hπ x y

private theorem projTower_neg_self_of_steinberg {F : Type u} [Field F] {A : Type v}
    [AddCommGroup A] (S : Additive Fˣ →+ Additive Fˣ →+ A)
    (hstein : ∀ {a b : Fˣ}, (a : F) + b = 1 → S (.ofMul a) (.ofMul b) = 0) (a : Fˣ) :
    S (.ofMul a) (.ofMul (-a)) = 0 := by
  by_cases ha1 : (a : F) = 1
  · have ha : a = 1 := Units.ext ha1
    rw [ha, ofMul_one, map_zero, AddMonoidHom.zero_apply]
  · let u : Fˣ := Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr (Ne.symm ha1))
    have hainv1 : ((a⁻¹ : Fˣ) : F) ≠ 1 := by
      rw [Units.val_inv_eq_inv_val, ne_eq, inv_eq_one]
      exact ha1
    let v : Fˣ := Units.mk0 (1 - ((a⁻¹ : Fˣ) : F)) (sub_ne_zero.mpr (Ne.symm hainv1))
    have hrel : -a = u * v⁻¹ := by
      refine eq_mul_inv_iff_mul_eq.2 (Units.ext ?_)
      simp only [u, v, Units.val_mul, Units.val_neg, Units.val_mk0, Units.val_inv_eq_inv_val]
      rw [mul_sub, mul_one, neg_mul, mul_inv_cancel₀ a.ne_zero]
      ring
    have hSu : S (.ofMul a) (.ofMul u) = 0 := hstein (add_sub_cancel (a : F) 1)
    have hSv : S (.ofMul a⁻¹) (.ofMul v) = 0 := hstein (add_sub_cancel ((a⁻¹ : Fˣ) : F) 1)
    rw [ofMul_inv, map_neg, AddMonoidHom.neg_apply, neg_eq_zero] at hSv
    rw [hrel, ofMul_mul, ofMul_inv, map_add, map_neg, hSu, hSv, neg_zero, add_zero]

private theorem projTower_skew_symm_of_steinberg {F : Type u} [Field F] {A : Type v}
    [AddCommGroup A] (S : Additive Fˣ →+ Additive Fˣ →+ A)
    (hstein : ∀ {a b : Fˣ}, (a : F) + b = 1 → S (.ofMul a) (.ofMul b) = 0) (a b : Fˣ) :
    S (.ofMul a) (.ofMul b) + S (.ofMul b) (.ofMul a) = 0 := by
  let e : Additive Fˣ := .ofMul (-1 : Fˣ)
  let x : Additive Fˣ := .ofMul a
  let y : Additive Fˣ := .ofMul b
  have hneg (c : Fˣ) : Additive.ofMul (-c) = e + .ofMul c := by rw [← neg_one_mul c, ofMul_mul]
  have ha : S x (e + x) = 0 := hneg a ▸ projTower_neg_self_of_steinberg S hstein a
  have hb : S y (e + y) = 0 := hneg b ▸ projTower_neg_self_of_steinberg S hstein b
  have hab : S (x + y) (e + (x + y)) = 0 := by
    have hxy : x + y = .ofMul (a * b) := (ofMul_mul a b).symm
    rw [hxy, ← hneg (a * b)]
    exact projTower_neg_self_of_steinberg S hstein (a * b)
  have key : S x y + S y x = S (x + y) (e + (x + y)) - S x (e + x) - S y (e + y) := by
    simp only [map_add, AddMonoidHom.add_apply]
    abel
  rw [key, hab, ha, hb, sub_zero, sub_zero]

/-- **The Steinberg relation for `kummerCupTowerLevelHom`**: `(a, b)_m = 0` when `a + b = 1`. -/
theorem kummerCupTowerLevelHom_eq_zero_of_add_eq_one {F : Type u} [Field F] {m : ℕ}
    (hm : IsUnit (m : F)) (P : Type v) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup F) P] [ContinuousSMul (AbsoluteGaloisGroup F) P]
    (μ : KummerCoeff F m →+ KummerCoeff F m →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F m), μ (g • x) (g • y) = g • μ x y)
    {a b : Fˣ} (hab : (a : F) + b = 1) :
    kummerCupTowerLevelHom F m hm P μ hμ (.ofMul a) (.ofMul b) = 0 :=
  explicitCup11_kummerMap_eq_zero_of_add_eq_one μ hμ hm hab

end CupNaturalityAndLevelSymbol

/-! ### Projective-limit $\mathbb{Z}_\ell$-module `ProjectiveH2Tower` -/

section ProjectiveTower

/-- **The projective limit $\varprojlim_n H^2(G, P_n)$** of degree-two continuous cohomology groups
along $G$-equivariant transitions `π : ∀ n, P (n + 1) →+[G] P n` of discrete $G$-modules. -/
@[expose]
def ProjectiveH2Tower (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (_ℓ : ℕ) (P : ℕ → Type v) [∀ n, AddCommGroup (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, DiscreteTopology (P n)] [∀ n, DistribMulAction G (P n)] [∀ n, ContinuousSMul G (P n)]
    (π : ∀ n : ℕ, P (n + 1) →+[G] P n) : Type (max u v) :=
  { s : ∀ n : ℕ, H2 G (P n) //
    ∀ n : ℕ, explicitCoeff2 G (P (n + 1)) (π n) continuous_of_discreteTopology (s (n + 1)) = s n }

/-- Coordinatewise additive commutative group structure on `ProjectiveH2Tower`. -/
scoped instance instAddCommGroupProjectiveH2Tower
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] {ℓ : ℕ}
    {P : ℕ → Type v} [∀ n, AddCommGroup (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, DiscreteTopology (P n)] [∀ n, DistribMulAction G (P n)] [∀ n, ContinuousSMul G (P n)]
    {π : ∀ n : ℕ, P (n + 1) →+[G] P n} : AddCommGroup (ProjectiveH2Tower G ℓ P π) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ map_zero _⟩
  add s t := ⟨fun n ↦ s.1 n + t.1 n, fun n ↦ by rw [map_add, s.2 n, t.2 n]⟩
  neg s := ⟨fun n ↦ -s.1 n, fun n ↦ by rw [map_neg, s.2 n]⟩
  sub s t := ⟨fun n ↦ s.1 n - t.1 n, fun n ↦ by rw [map_sub, s.2 n, t.2 n]⟩
  nsmul k s := ⟨fun n ↦ k • s.1 n, fun n ↦ by rw [map_nsmul, s.2 n]⟩
  zsmul k s := ⟨fun n ↦ k • s.1 n, fun n ↦ by rw [map_zsmul, s.2 n]⟩
  add_assoc a b c := Subtype.ext <| funext fun n ↦ add_assoc (a.1 n) (b.1 n) (c.1 n)
  zero_add a := Subtype.ext <| funext fun n ↦ zero_add (a.1 n)
  add_zero a := Subtype.ext <| funext fun n ↦ add_zero (a.1 n)
  nsmul_zero a := Subtype.ext <| funext fun n ↦ zero_nsmul (a.1 n)
  nsmul_succ k a := Subtype.ext <| funext fun n ↦ succ_nsmul (a.1 n) k
  zsmul_zero' a := Subtype.ext <| funext fun n ↦ SubNegMonoid.zsmul_zero' (a.1 n)
  zsmul_succ' k a := Subtype.ext <| funext fun n ↦ SubNegMonoid.zsmul_succ' k (a.1 n)
  zsmul_neg' k a := Subtype.ext <| funext fun n ↦ SubNegMonoid.zsmul_neg' k (a.1 n)
  neg_add_cancel a := Subtype.ext <| funext fun n ↦ neg_add_cancel (a.1 n)
  sub_eq_add_neg a b := Subtype.ext <| funext fun n ↦ sub_eq_add_neg (a.1 n) (b.1 n)
  add_comm a b := Subtype.ext <| funext fun n ↦ add_comm (a.1 n) (b.1 n)

private theorem projTower_nsmul_eq_mod_nsmul {A : Type*} [AddCommGroup A] {N : ℕ} {x : A}
    (hx : N • x = 0) (k : ℕ) : k • x = (k % N) • x := by
  conv_lhs => rw [← Nat.div_add_mod k N]
  rw [add_nsmul, mul_nsmul, hx, nsmul_zero, zero_add]

namespace ProjectiveH2Tower
section GroupStructure
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] {ℓ : ℕ}
  {P : ℕ → Type v} [∀ n, AddCommGroup (P n)] [∀ n, TopologicalSpace (P n)]
  [∀ n, DiscreteTopology (P n)] [∀ n, DistribMulAction G (P n)] [∀ n, ContinuousSMul G (P n)]
  {π : ∀ n : ℕ, P (n + 1) →+[G] P n}

@[ext]
theorem ext {s t : ProjectiveH2Tower G ℓ P π} (h : ∀ n : ℕ, s.1 n = t.1 n) : s = t :=
  Subtype.ext (funext h)

/-- **Evaluation projection at level `n`**: `ProjectiveH2Tower G ℓ P π →+ H²(G, P n)`. -/
@[expose]
def eval (n : ℕ) : ProjectiveH2Tower G ℓ P π →+ H2 G (P n) where
  toFun s := s.1 n
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem eval_mk (s : ∀ n : ℕ, H2 G (P n))
    (hs : ∀ n, explicitCoeff2 G (P (n + 1)) (π n) continuous_of_discreteTopology (s (n + 1)) = s n)
    (n : ℕ) : eval (G := G) (ℓ := ℓ) (P := P) (π := π) n ⟨s, hs⟩ = s n := rfl

@[simp]
theorem explicitCoeff2_eval_succ (s : ProjectiveH2Tower G ℓ P π) (n : ℕ) :
    explicitCoeff2 G (P (n + 1)) (π n) continuous_of_discreteTopology (eval (n + 1) s) =
      eval n s := s.2 n

theorem ext_eval {s t : ProjectiveH2Tower G ℓ P π} (h : ∀ n : ℕ, eval n s = eval n t) : s = t :=
  ext h

theorem eq_zero_iff_forall_eval_eq_zero {s : ProjectiveH2Tower G ℓ P π} :
    s = 0 ↔ ∀ n : ℕ, eval n s = 0 := ⟨fun hs n ↦ by rw [hs, map_zero], fun h ↦ ext_eval h⟩

/-- The intersection of the kernels of all evaluation maps is trivial (`⊥`). -/
theorem iInf_ker_eval_eq_bot :
    (⨅ n : ℕ, (eval (G := G) (ℓ := ℓ) (P := P) (π := π) n).ker) = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  exact fun s hs ↦ eq_zero_iff_forall_eval_eq_zero.2 fun n ↦ AddSubgroup.mem_iInf.1 hs n
end GroupStructure

section PadicModule
variable (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] (ℓ : ℕ)
  (P : ℕ → Type v) [∀ n, AddCommGroup (P n)] [∀ n, TopologicalSpace (P n)]
  [∀ n, DiscreteTopology (P n)] [∀ n, DistribMulAction G (P n)] [∀ n, ContinuousSMul G (P n)]
  (π : ∀ n : ℕ, P (n + 1) →+[G] P n)

theorem nsmul_eval_eq_zero_of_pow_torsion (htors : ∀ (n : ℕ) (x : P n), (ℓ ^ n) • x = 0)
    (n : ℕ) (s : ProjectiveH2Tower G ℓ P π) : (ℓ ^ n) • eval n s = 0 :=
  nsmul_H2_eq_zero (htors n) (eval n s)

variable [Fact (Nat.Prime ℓ)]

/-- Coherence of `(PadicInt.toZModPow n a).val • s n` across `π n`, from `ℓ ^ n`-torsion. -/
theorem smul_level_coherent_of_pow_torsion (htors : ∀ (n : ℕ) (x : P n), (ℓ ^ n) • x = 0)
    (a : ℤ_[ℓ]) (s : ProjectiveH2Tower G ℓ P π) (n : ℕ) :
    explicitCoeff2 G (P (n + 1)) (π n) continuous_of_discreteTopology
        ((PadicInt.toZModPow (n + 1) a).val • eval (n + 1) s) =
      (PadicInt.toZModPow n a).val • eval n s := by
  rw [map_nsmul, explicitCoeff2_eval_succ, PadicInt.val_toZModPow_eq_appr,
    PadicInt.val_toZModPow_eq_appr,
    projTower_nsmul_eq_mod_nsmul (nsmul_eval_eq_zero_of_pow_torsion G ℓ P π htors n s)
      (a.appr (n + 1)), PadicInt.appr_mod_pow a n.le_succ]

/-- Explicit $\mathbb{Z}_\ell$-module constructor from pointwise `ℓ ^ n`-torsion hypotheses. -/
@[instance_reducible, expose]
def moduleOfPowTorsion (htors : ∀ (n : ℕ) (x : P n), (ℓ ^ n) • x = 0) :
    Module ℤ_[ℓ] (ProjectiveH2Tower G ℓ P π) where
  smul a s := ⟨fun n ↦ (PadicInt.toZModPow n a).val • eval n s,
    smul_level_coherent_of_pow_torsion G ℓ P π htors a s⟩
  one_smul s := ext_eval fun n ↦ by
    have _hn : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : Nat.Prime ℓ).ne_zero⟩
    change (PadicInt.toZModPow n (1 : ℤ_[ℓ])).val • eval n s = eval n s
    rw [map_one, ← Nat.cast_one, ZMod.val_natCast,
      ← projTower_nsmul_eq_mod_nsmul (nsmul_eval_eq_zero_of_pow_torsion G ℓ P π htors n s) 1,
      one_nsmul]
  mul_smul a b s := ext_eval fun n ↦ by
    have _hn : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : Nat.Prime ℓ).ne_zero⟩
    change (PadicInt.toZModPow n (a * b)).val • eval n s =
      (PadicInt.toZModPow n a).val • ((PadicInt.toZModPow n b).val • eval n s)
    rw [map_mul, ZMod.val_mul,
      ← projTower_nsmul_eq_mod_nsmul (nsmul_eval_eq_zero_of_pow_torsion G ℓ P π htors n s),
      mul_nsmul']
  smul_zero a := ext_eval fun n ↦ nsmul_zero (PadicInt.toZModPow n a).val
  smul_add a s t := ext_eval fun n ↦ nsmul_add (eval n s) (eval n t) (PadicInt.toZModPow n a).val
  add_smul a b s := ext_eval fun n ↦ by
    have _hn : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : Nat.Prime ℓ).ne_zero⟩
    change (PadicInt.toZModPow n (a + b)).val • eval n s =
      (PadicInt.toZModPow n a).val • eval n s + (PadicInt.toZModPow n b).val • eval n s
    rw [map_add, ZMod.val_add,
      ← projTower_nsmul_eq_mod_nsmul (nsmul_eval_eq_zero_of_pow_torsion G ℓ P π htors n s),
      add_nsmul]
  zero_smul s := ext_eval fun n ↦ by
    change (PadicInt.toZModPow n (0 : ℤ_[ℓ])).val • eval n s = 0
    rw [map_zero, ZMod.val_zero, zero_nsmul]
end PadicModule
end ProjectiveH2Tower

/-- **Canonical $\mathbb{Z}_\ell$-module structure on `ProjectiveH2Tower`**, acting at level `n`
via residue truncation `PadicInt.toZModPow n a`. -/
scoped instance instModulePadicIntProjectiveH2Tower
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {P : ℕ → Type v} [∀ n, AddCommGroup (P n)] [∀ n, TopologicalSpace (P n)]
    [∀ n, DiscreteTopology (P n)] [∀ n, DistribMulAction G (P n)] [∀ n, ContinuousSMul G (P n)]
    [∀ n, Module (ZMod (ℓ ^ n)) (P n)] {π : ∀ n : ℕ, P (n + 1) →+[G] P n} :
    Module ℤ_[ℓ] (ProjectiveH2Tower G ℓ P π) :=
  ProjectiveH2Tower.moduleOfPowTorsion G ℓ P π fun n x ↦ by
    rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), ZMod.natCast_self, zero_smul]

namespace ProjectiveH2Tower
section PadicProperties
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
  {P : ℕ → Type v} [∀ n, AddCommGroup (P n)] [∀ n, TopologicalSpace (P n)]
  [∀ n, DiscreteTopology (P n)] [∀ n, DistribMulAction G (P n)] [∀ n, ContinuousSMul G (P n)]
  [∀ n, Module (ZMod (ℓ ^ n)) (P n)] {π : ∀ n : ℕ, P (n + 1) →+[G] P n}

@[simp]
theorem eval_smul (n : ℕ) (a : ℤ_[ℓ]) (s : ProjectiveH2Tower G ℓ P π) :
    eval n (a • s) = (PadicInt.toZModPow n a).val • eval n s := rfl

omit [Fact (Nat.Prime ℓ)] in
theorem nsmul_eval_eq_zero (n : ℕ) (s : ProjectiveH2Tower G ℓ P π) : (ℓ ^ n) • eval n s = 0 :=
  nsmul_eval_eq_zero_of_pow_torsion G ℓ P π
    (fun m x ↦ by rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ m)), ZMod.natCast_self, zero_smul]) n s

theorem eval_natCast_smul (n k : ℕ) (s : ProjectiveH2Tower G ℓ P π) :
    eval n ((k : ℤ_[ℓ]) • s) = k • eval n s := by
  have _hn : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : Nat.Prime ℓ).ne_zero⟩
  rw [eval_smul, map_natCast, ZMod.val_natCast,
    ← projTower_nsmul_eq_mod_nsmul (nsmul_eval_eq_zero n s) k]

/-- **Evaluation at level `n` kills $\ell^n$-multiples in `ProjectiveH2Tower`**. -/
theorem eval_prime_pow_smul_eq_zero (n : ℕ) (s : ProjectiveH2Tower G ℓ P π) :
    eval n (((ℓ : ℤ_[ℓ]) ^ n) • s) = 0 := by
  have hcast : ((ℓ : ℤ_[ℓ]) ^ n) = ((ℓ ^ n : ℕ) : ℤ_[ℓ]) := (Nat.cast_pow ℓ n).symm
  rw [hcast, eval_natCast_smul, nsmul_eval_eq_zero]

theorem eval_smul_eq_zero_of_dvd {n : ℕ} {a : ℤ_[ℓ]} (ha : (ℓ : ℤ_[ℓ]) ^ n ∣ a)
    (s : ProjectiveH2Tower G ℓ P π) : eval n (a • s) = 0 := by
  obtain ⟨b, rfl⟩ := ha
  rw [mul_comm, mul_smul, eval_smul, eval_prime_pow_smul_eq_zero, nsmul_zero]

/-- **Functorial $\mathbb{Z}_\ell$-linear map between projective $H^2$ towers**. -/
@[expose]
def mapLinearMap {H : Type w} [Group H] [TopologicalSpace H] [ContinuousMul H]
    {Q : ℕ → Type*} [∀ n, AddCommGroup (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, DiscreteTopology (Q n)] [∀ n, DistribMulAction H (Q n)] [∀ n, ContinuousSMul H (Q n)]
    [∀ n, Module (ZMod (ℓ ^ n)) (Q n)] {ρ : ∀ n : ℕ, Q (n + 1) →+[H] Q n}
    (Φ : ∀ n : ℕ, H2 G (P n) →+ H2 H (Q n))
    (hΦ : ∀ n x, explicitCoeff2 H (Q (n + 1)) (ρ n) continuous_of_discreteTopology (Φ (n + 1) x) =
      Φ n (explicitCoeff2 G (P (n + 1)) (π n) continuous_of_discreteTopology x)) :
    ProjectiveH2Tower G ℓ P π →ₗ[ℤ_[ℓ]] ProjectiveH2Tower H ℓ Q ρ where
  toFun s := ⟨fun n ↦ Φ n (eval n s), fun n ↦ by
    rw [hΦ n (eval (n + 1) s), explicitCoeff2_eval_succ]⟩
  map_add' s t := ext_eval fun n ↦ map_add (Φ n) (eval n s) (eval n t)
  map_smul' a s := Subtype.ext <| funext fun n ↦
    map_nsmul (Φ n) (PadicInt.toZModPow n a).val (eval n s)

@[simp]
theorem eval_mapLinearMap {H : Type w} [Group H] [TopologicalSpace H] [ContinuousMul H]
    {Q : ℕ → Type*} [∀ n, AddCommGroup (Q n)] [∀ n, TopologicalSpace (Q n)]
    [∀ n, DiscreteTopology (Q n)] [∀ n, DistribMulAction H (Q n)] [∀ n, ContinuousSMul H (Q n)]
    [∀ n, Module (ZMod (ℓ ^ n)) (Q n)] {ρ : ∀ n : ℕ, Q (n + 1) →+[H] Q n}
    (Φ : ∀ n : ℕ, H2 G (P n) →+ H2 H (Q n))
    (hΦ : ∀ n x, explicitCoeff2 H (Q (n + 1)) (ρ n) continuous_of_discreteTopology (Φ (n + 1) x) =
      Φ n (explicitCoeff2 G (P (n + 1)) (π n) continuous_of_discreteTopology x))
    (s : ProjectiveH2Tower G ℓ P π) (n : ℕ) : eval n (mapLinearMap Φ hΦ s) = Φ n (eval n s) := rfl

/-- **Universal $\mathbb{Z}_\ell$-linear base-change extension** from `ℤ_[ℓ] ⊗[ℤ] M`. -/
@[expose]
def liftPadicTensor {M : Type*} [AddCommGroup M] (φ : M →+ ProjectiveH2Tower G ℓ P π) :
    TensorProduct ℤ ℤ_[ℓ] M →ₗ[ℤ_[ℓ]] ProjectiveH2Tower G ℓ P π :=
  LinearMap.liftBaseChange ℤ_[ℓ] φ.toIntLinearMap

@[simp]
theorem liftPadicTensor_tmul {M : Type*} [AddCommGroup M]
    (φ : M →+ ProjectiveH2Tower G ℓ P π) (a : ℤ_[ℓ]) (m : M) :
    liftPadicTensor φ (a ⊗ₜ[ℤ] m) = a • φ m :=
  LinearMap.liftBaseChange_tmul ℤ_[ℓ] φ.toIntLinearMap a m
end PadicProperties
end ProjectiveH2Tower
end ProjectiveTower

/-! ### Coherent $\ell$-adic Kummer symbol and Steinberg tensor extension -/

section PadicKummerSymbol
/-- Steinberg relation subgroup of `Additive Fˣ ⊗[ℤ] Additive Fˣ`. -/
@[expose]
def projectiveSteinbergSubgroup (F : Type u) [Field F] :
    AddSubgroup (TensorProduct ℤ (Additive Fˣ) (Additive Fˣ)) :=
  AddSubgroup.closure
    { z | ∃ a b : Fˣ, (a : F) + b = 1 ∧ z = Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b }

/-- Quotient of `Additive Fˣ ⊗[ℤ] Additive Fˣ` by the Steinberg relation subgroup. -/
@[expose]
def ProjectiveSteinbergQuotient (F : Type u) [Field F] : Type u :=
  TensorProduct ℤ (Additive Fˣ) (Additive Fˣ) ⧸ projectiveSteinbergSubgroup F

/-- Quotient additive commutative group structure on `ProjectiveSteinbergQuotient F`. -/
scoped instance instAddCommGroupProjectiveSteinbergQuotient {F : Type u} [Field F] :
    AddCommGroup (ProjectiveSteinbergQuotient F) :=
  QuotientAddGroup.Quotient.addCommGroup (projectiveSteinbergSubgroup F)

/-- Universal biadditive Steinberg symbol into `ProjectiveSteinbergQuotient F`. -/
@[expose]
def projectiveSteinbergSym (F : Type u) [Field F] :
    Additive Fˣ →+ Additive Fˣ →+ ProjectiveSteinbergQuotient F where
  toFun x :=
    { toFun := fun y ↦ QuotientAddGroup.mk (s := projectiveSteinbergSubgroup F) (x ⊗ₜ[ℤ] y)
      map_zero' := by
        change QuotientAddGroup.mk (s := projectiveSteinbergSubgroup F) (x ⊗ₜ[ℤ] 0) = 0
        rw [TensorProduct.tmul_zero, QuotientAddGroup.mk_zero]
      map_add' := fun y₁ y₂ ↦ by
        change QuotientAddGroup.mk (s := projectiveSteinbergSubgroup F) (x ⊗ₜ[ℤ] (y₁ + y₂)) =
          QuotientAddGroup.mk (s := projectiveSteinbergSubgroup F) (x ⊗ₜ[ℤ] y₁) +
            QuotientAddGroup.mk (s := projectiveSteinbergSubgroup F) (x ⊗ₜ[ℤ] y₂)
        rw [TensorProduct.tmul_add, QuotientAddGroup.mk_add] }
  map_zero' := AddMonoidHom.ext fun y ↦ by
    change QuotientAddGroup.mk (s := projectiveSteinbergSubgroup F) (0 ⊗ₜ[ℤ] y) = 0
    rw [TensorProduct.zero_tmul, QuotientAddGroup.mk_zero]
  map_add' x₁ x₂ := AddMonoidHom.ext fun y ↦ by
    change QuotientAddGroup.mk (s := projectiveSteinbergSubgroup F) ((x₁ + x₂) ⊗ₜ[ℤ] y) =
      QuotientAddGroup.mk (s := projectiveSteinbergSubgroup F) (x₁ ⊗ₜ[ℤ] y) +
        QuotientAddGroup.mk (s := projectiveSteinbergSubgroup F) (x₂ ⊗ₜ[ℤ] y)
    rw [TensorProduct.add_tmul, QuotientAddGroup.mk_add]

variable (F : Type u) [Field F] (ℓ : ℕ)
  (P : ℕ → Type v) [∀ n, AddCommGroup (P n)] [∀ n, TopologicalSpace (P n)]
  [∀ n, DiscreteTopology (P n)] [∀ n, DistribMulAction (AbsoluteGaloisGroup F) (P n)]
  [∀ n, ContinuousSMul (AbsoluteGaloisGroup F) (P n)]
  (π : ∀ n : ℕ, P (n + 1) →+[AbsoluteGaloisGroup F] P n)

/-- **Tate's coherent $\ell$-adic Kummer symbol homomorphism** into `ProjectiveH2Tower`. -/
@[expose]
def padicKummerSymbolHom (hℓ : IsUnit (ℓ : F))
    (μ : ∀ n : ℕ, KummerCoeff F (ℓ ^ n) →+ KummerCoeff F (ℓ ^ n) →+ P n)
    (hμ : ∀ n (g : AbsoluteGaloisGroup F) x y, μ n (g • x) (g • y) = g • μ n x y)
    (hcompat : ∀ n x y, π n (μ (n + 1) x y) =
      μ n (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) x)
        (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) y)) :
    Additive Fˣ →+ Additive Fˣ →+ ProjectiveH2Tower (AbsoluteGaloisGroup F) ℓ P π :=
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk'
    (fun y ↦ ⟨fun n ↦ kummerCupTowerLevelHom F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n)
        (P n) (μ n) (hμ n) x y,
      fun n ↦ explicitCoeff2_kummerCupTowerLevelHom_prime_pow hℓ n (P (n + 1)) (P n)
        (μ (n + 1)) (hμ (n + 1)) (μ n) (hμ n) (π n) (hcompat n) x y⟩)
    fun y₁ y₂ ↦ Subtype.ext <| funext fun _ ↦ map_add _ y₁ y₂)
    fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ ProjectiveH2Tower.ext_eval fun n ↦ by
      rw [AddMonoidHom.add_apply, map_add]
      exact (congrArg (fun f : Additive Fˣ →+ H2 (AbsoluteGaloisGroup F) (P n) ↦ f y)
        (map_add (kummerCupTowerLevelHom F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n)
          (P n) (μ n) (hμ n)) x₁ x₂)).trans (AddMonoidHom.add_apply _ _ y)

section PadicKummerTheorems
variable (hℓ : IsUnit (ℓ : F))
  (μ : ∀ n : ℕ, KummerCoeff F (ℓ ^ n) →+ KummerCoeff F (ℓ ^ n) →+ P n)
  (hμ : ∀ n (g : AbsoluteGaloisGroup F) x y, μ n (g • x) (g • y) = g • μ n x y)
  (hcompat : ∀ n x y, π n (μ (n + 1) x y) =
    μ n (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) x)
      (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) y))

@[simp]
theorem eval_padicKummerSymbolHom (n : ℕ) (x y : Additive Fˣ) :
    ProjectiveH2Tower.eval n (padicKummerSymbolHom F ℓ P π hℓ μ hμ hcompat x y) =
      kummerCupTowerLevelHom F (ℓ ^ n) (isUnit_natCast_pow_of_isUnit hℓ n) (P n) (μ n) (hμ n) x y :=
  rfl

/-- **The Steinberg relation for `padicKummerSymbolHom`**: `(a, b)_ℓ = 0` when `(a : F) + b = 1`. -/
theorem padicKummerSymbolHom_eq_zero_of_add_eq_one {a b : Fˣ} (hab : (a : F) + b = 1) :
    padicKummerSymbolHom F ℓ P π hℓ μ hμ hcompat (.ofMul a) (.ofMul b) = 0 :=
  ProjectiveH2Tower.eq_zero_iff_forall_eval_eq_zero.2 fun n ↦
    kummerCupTowerLevelHom_eq_zero_of_add_eq_one (isUnit_natCast_pow_of_isUnit hℓ n)
      (P n) (μ n) (hμ n) hab

/-- **Anti-self-annihilation in `ProjectiveH2Tower`**: `(a, -a)_ℓ = 0` for every `a : Fˣ`. -/
theorem padicKummerSymbolHom_neg_self (a : Fˣ) :
    padicKummerSymbolHom F ℓ P π hℓ μ hμ hcompat (.ofMul a) (.ofMul (-a)) = 0 :=
  projTower_neg_self_of_steinberg (padicKummerSymbolHom F ℓ P π hℓ μ hμ hcompat)
    (fun hab ↦ padicKummerSymbolHom_eq_zero_of_add_eq_one F ℓ P π hℓ μ hμ hcompat hab) a

/-- **Skew-symmetry in `ProjectiveH2Tower`**: `(a, b)_ℓ + (b, a)_ℓ = 0` for all `a, b : Fˣ`. -/
theorem padicKummerSymbolHom_skew_symm (a b : Fˣ) :
    padicKummerSymbolHom F ℓ P π hℓ μ hμ hcompat (.ofMul a) (.ofMul b) +
      padicKummerSymbolHom F ℓ P π hℓ μ hμ hcompat (.ofMul b) (.ofMul a) = 0 :=
  projTower_skew_symm_of_steinberg (padicKummerSymbolHom F ℓ P π hℓ μ hμ hcompat)
    (fun hab ↦ padicKummerSymbolHom_eq_zero_of_add_eq_one F ℓ P π hℓ μ hμ hcompat hab) a b

include hℓ μ hμ hcompat

/-- Descent of `padicKummerSymbolHom` to `ProjectiveSteinbergQuotient F`. -/
@[expose]
def padicKummerSteinbergHom :
    ProjectiveSteinbergQuotient F →+ ProjectiveH2Tower (AbsoluteGaloisGroup F) ℓ P π :=
  QuotientAddGroup.lift (projectiveSteinbergSubgroup F)
    (TensorProduct.lift (LinearMap.mk₂ ℤ (padicKummerSymbolHom F ℓ P π hℓ μ hμ hcompat · ·)
      (fun x₁ x₂ y ↦ by rw [map_add, AddMonoidHom.add_apply])
      (fun c x y ↦ by rw [map_zsmul, AddMonoidHom.zsmul_apply])
      (fun x y₁ y₂ ↦ map_add _ y₁ y₂) (fun c x y ↦ map_zsmul _ c y))).toAddMonoidHom <| by
    rw [projectiveSteinbergSubgroup, AddSubgroup.closure_le]
    rintro z ⟨a, b, hab, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe,
      TensorProduct.lift.tmul]
    exact padicKummerSymbolHom_eq_zero_of_add_eq_one F ℓ P π hℓ μ hμ hcompat hab

/-- **Tate's $\mathbb{Z}_\ell$-linear symbol extension** from
`ℤ_[ℓ] ⊗[ℤ] ProjectiveSteinbergQuotient F` into `ProjectiveH2Tower`. -/
@[expose]
def padicKummerBaseChangeHom [Fact (Nat.Prime ℓ)] [∀ n, Module (ZMod (ℓ ^ n)) (P n)] :
    TensorProduct ℤ ℤ_[ℓ] (ProjectiveSteinbergQuotient F) →ₗ[ℤ_[ℓ]]
      ProjectiveH2Tower (AbsoluteGaloisGroup F) ℓ P π :=
  ProjectiveH2Tower.liftPadicTensor (padicKummerSteinbergHom F ℓ P π hℓ μ hμ hcompat)

@[simp]
theorem padicKummerBaseChangeHom_tmul_sym [Fact (Nat.Prime ℓ)] [∀ n, Module (ZMod (ℓ ^ n)) (P n)]
    (c : ℤ_[ℓ]) (x y : Additive Fˣ) :
    padicKummerBaseChangeHom F ℓ P π hℓ μ hμ hcompat (c ⊗ₜ[ℤ] projectiveSteinbergSym F x y) =
      c • padicKummerSymbolHom F ℓ P π hℓ μ hμ hcompat x y := by
  rw [padicKummerBaseChangeHom, ProjectiveH2Tower.liftPadicTensor_tmul]
  exact congrArg (c • ·) (TensorProduct.lift.tmul x y)
end PadicKummerTheorems
end PadicKummerSymbol

/-! ### Galois restriction and Tate's corestriction projection formula -/

section RestrictionAndProjectionFormula

variable (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E]
  (σ : E →ₐ[F] SeparableClosure F)

section FiniteLevelRes
variable (PF : Type*) [AddCommGroup PF] [TopologicalSpace PF] [DiscreteTopology PF]
  [DistribMulAction (AbsoluteGaloisGroup F) PF] [ContinuousSMul (AbsoluteGaloisGroup F) PF]
  (PE : Type*) [AddCommGroup PE] [TopologicalSpace PE] [DiscreteTopology PE]
  [DistribMulAction (AbsoluteGaloisGroup E) PE] [ContinuousSMul (AbsoluteGaloisGroup E) PE]

theorem explicitRes2_kummerCupTowerLevelHom {m : ℕ} (hm : IsUnit (m : F))
    (μF : KummerCoeff F m →+ KummerCoeff F m →+ PF)
    (hμF : ∀ (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F m), μF (g • x) (g • y) = g • μF x y)
    (x y : Additive Fˣ) :
    explicitRes2 (AbsoluteGaloisGroup F) PF σ.fieldRange.fixingSubgroup
        (kummerCupTowerLevelHom F m hm PF μF hμF x y) =
      explicitCup11 (↥σ.fieldRange.fixingSubgroup) (KummerCoeff F m) (KummerCoeff F m) PF μF
        continuous_of_discreteTopology (fun u a b ↦ hμF (u : AbsoluteGaloisGroup F) a b)
        (explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F m) σ.fieldRange.fixingSubgroup
          (kummerMap F m hm x.toMul).toAdd)
        (explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F m) σ.fieldRange.fixingSubgroup
          (kummerMap F m hm y.toMul).toAdd) :=
  explicitRes2_explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m) PF
    σ.fieldRange.fixingSubgroup μF continuous_of_discreteTopology hμF _ _

/-- **Degree-two Galois restriction** `H²(G_F, P_F) →+ H²(G_E, P_E)` along `σ : E →ₐ[F] Fˢ`. -/
@[expose]
def galoisH2Res (fP : PF →+ PE)
    (hfP : ∀ (g : AbsoluteGaloisGroup E) (z : PF),
      fP ((absoluteGaloisGroupEquivFixingSubgroup F E σ :
        AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) = g • fP z) :
    H2 (AbsoluteGaloisGroup F) PF →+ H2 (AbsoluteGaloisGroup E) PE :=
  (explicitMap2 (↥σ.fieldRange.fixingSubgroup) PF (AbsoluteGaloisGroup E) PE
    (absoluteGaloisGroupEquivFixingSubgroup F E σ :
      AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup)
    fP continuous_of_discreteTopology hfP).comp
    (explicitRes2 (AbsoluteGaloisGroup F) PF σ.fieldRange.fixingSubgroup)

/-- **Compatibility of the Kummer cup symbol with Galois restriction**:
$\mathrm{res}_{E/F}((a, b)_F) = (i(a), i(b))_E$. -/
theorem galoisH2Res_kummerCupTowerLevelHom {m : ℕ} (hm : IsUnit (m : F))
    (μF : KummerCoeff F m →+ KummerCoeff F m →+ PF)
    (hμF : ∀ (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F m), μF (g • x) (g • y) = g • μF x y)
    (μE : KummerCoeff E m →+ KummerCoeff E m →+ PE)
    (hμE : ∀ (g : AbsoluteGaloisGroup E) (x y : KummerCoeff E m), μE (g • x) (g • y) = g • μE x y)
    (fP : PF →+ PE)
    (hfP : ∀ (g : AbsoluteGaloisGroup E) (z : PF),
      fP ((absoluteGaloisGroupEquivFixingSubgroup F E σ :
        AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) = g • fP z)
    (hpair : ∀ x y, fP (μF x y) = μE (kummerCoeffMap F m E σ x) (kummerCoeffMap F m E σ y))
    (a b : Fˣ) :
    galoisH2Res F E σ PF PE fP hfP
        (kummerCupTowerLevelHom F m hm PF μF hμF (.ofMul a) (.ofMul b)) =
      kummerCupTowerLevelHom E m (isUnit_natCast_map E hm) PE μE hμE
        (.ofMul (Units.map (algebraMap F E).toMonoidHom a))
        (.ofMul (Units.map (algebraMap F E).toMonoidHom b)) := by
  let hmE : IsUnit (m : E) := isUnit_natCast_map E hm
  have hleg (u : Fˣ) :
      explicitMap1 (↥σ.fieldRange.fixingSubgroup) (KummerCoeff F m)
        (AbsoluteGaloisGroup E) (KummerCoeff E m)
        (absoluteGaloisGroupEquivFixingSubgroup F E σ :
          AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup)
        (kummerCoeffMap F m E σ) continuous_of_discreteTopology (kummerCoeffMap_smul F m E σ)
        (explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F m)
          σ.fieldRange.fixingSubgroup (kummerMap F m hm u).toAdd) =
      (kummerMap E m hmE (Units.map (algebraMap F E).toMonoidHom u)).toAdd := by
    rw [← toAdd_kummerRes F m E σ (kummerMap F m hm u), kummerRes_kummerMap F m E σ hm u]
  refine (congrArg (explicitMap2 (↥σ.fieldRange.fixingSubgroup) PF (AbsoluteGaloisGroup E) PE
      (absoluteGaloisGroupEquivFixingSubgroup F E σ :
        AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup)
      fP continuous_of_discreteTopology hfP)
    (explicitRes2_kummerCupTowerLevelHom F E σ PF hm μF hμF (.ofMul a) (.ofMul b))).trans ?_
  refine (explicitMap2_explicitCup11 (↥σ.fieldRange.fixingSubgroup)
    (KummerCoeff F m) (KummerCoeff F m) PF μF continuous_of_discreteTopology
    (fun u x y ↦ hμF (u : AbsoluteGaloisGroup F) x y)
    (AbsoluteGaloisGroup E) (KummerCoeff E m) (KummerCoeff E m) PE
    μE continuous_of_discreteTopology hμE
    (absoluteGaloisGroupEquivFixingSubgroup F E σ :
      AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup)
    (kummerCoeffMap F m E σ) (kummerCoeffMap F m E σ) fP
    continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
    (kummerCoeffMap_smul F m E σ) (kummerCoeffMap_smul F m E σ) hfP hpair _ _).trans ?_
  exact congrArg₂ (fun x y ↦ explicitCup11 (AbsoluteGaloisGroup E) (KummerCoeff E m)
    (KummerCoeff E m) PE μE continuous_of_discreteTopology hμE x y) (hleg a) (hleg b)
end FiniteLevelRes

/-- Naturality of `galoisH2Res` with respect to equivariant coefficient transitions. -/
theorem explicitCoeff2_galoisH2Res (PF₁ PF₀ PE₁ PE₀ : Type*) [AddCommGroup PF₁]
    [TopologicalSpace PF₁] [DiscreteTopology PF₁] [DistribMulAction (AbsoluteGaloisGroup F) PF₁]
    [ContinuousSMul (AbsoluteGaloisGroup F) PF₁] [AddCommGroup PF₀] [TopologicalSpace PF₀]
    [DiscreteTopology PF₀] [DistribMulAction (AbsoluteGaloisGroup F) PF₀]
    [ContinuousSMul (AbsoluteGaloisGroup F) PF₀] [AddCommGroup PE₁] [TopologicalSpace PE₁]
    [DiscreteTopology PE₁] [DistribMulAction (AbsoluteGaloisGroup E) PE₁]
    [ContinuousSMul (AbsoluteGaloisGroup E) PE₁] [AddCommGroup PE₀] [TopologicalSpace PE₀]
    [DiscreteTopology PE₀] [DistribMulAction (AbsoluteGaloisGroup E) PE₀]
    [ContinuousSMul (AbsoluteGaloisGroup E) PE₀]
    (πF : PF₁ →+[AbsoluteGaloisGroup F] PF₀) (πE : PE₁ →+[AbsoluteGaloisGroup E] PE₀)
    (f₁ : PF₁ →+ PE₁) (hf₁ : ∀ (g : AbsoluteGaloisGroup E) (z : PF₁),
      f₁ ((absoluteGaloisGroupEquivFixingSubgroup F E σ :
        AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) = g • f₁ z)
    (f₀ : PF₀ →+ PE₀) (hf₀ : ∀ (g : AbsoluteGaloisGroup E) (z : PF₀),
      f₀ ((absoluteGaloisGroupEquivFixingSubgroup F E σ :
        AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) = g • f₀ z)
    (hcomm : ∀ z : PF₁, πE (f₁ z) = f₀ (πF z)) (c : H2 (AbsoluteGaloisGroup F) PF₁) :
    explicitCoeff2 (AbsoluteGaloisGroup E) PE₁ πE continuous_of_discreteTopology
        (galoisH2Res F E σ PF₁ PE₁ f₁ hf₁ c) =
      galoisH2Res F E σ PF₀ PE₀ f₀ hf₀
        (explicitCoeff2 (AbsoluteGaloisGroup F) PF₁ πF continuous_of_discreteTopology c) := by
  induction c using QuotientAddGroup.induction_on with | _ z =>
    rw [galoisH2Res, galoisH2Res, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      explicitRes2_mk, explicitMap2_mk, explicitCoeff2_mk, explicitCoeff2_mk,
      explicitRes2_mk, explicitMap2_mk]
    refine congrArg (fun w : Z2 (AbsoluteGaloisGroup E) PE₀ ↦
      (w : H2 (AbsoluteGaloisGroup E) PE₀)) (Subtype.ext (funext fun ⟨g, k⟩ ↦ ?_))
    refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g k).trans
      ((congrArg πE ((cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g k).trans
        (congrArg f₁ (cocyclesMap2_apply _ _ _ _ _ _ _ _ z _ _)))).trans ((hcomm _).trans ?_))
    exact ((cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g k).trans
      (congrArg f₀ ((cocyclesMap2_apply _ _ _ _ _ _ _ _ _ _ _).trans
        (cocyclesMap2_apply _ _ _ _ _ _ _ _ z _ _)))).symm

private theorem projTower_explicitMap1_symm_kummerRes {m : ℕ}
    (x : H1 (AbsoluteGaloisGroup F) (KummerCoeff F m)) :
    explicitMap1 (AbsoluteGaloisGroup E) (KummerCoeff E m) (↥σ.fieldRange.fixingSubgroup)
        (KummerCoeff F m)
        ((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
          ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E)
        (kummerCoeffMapSymm F m E σ) continuous_of_discreteTopology
        (kummerCoeffMapSymm_smul F m E σ)
        (kummerRes F m E σ (Multiplicative.ofAdd x)).toAdd =
      explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F m) σ.fieldRange.fixingSubgroup x := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [toAdd_kummerRes, toAdd_ofAdd]
    change explicitMap1 _ _ _ _ _ _ _ _
        (explicitMap1 _ _ _ _ _ _ _ _
          (explicitRes1 _ _ _ (z : H1 (AbsoluteGaloisGroup F) (KummerCoeff F m)))) =
      explicitRes1 _ _ _ (z : H1 (AbsoluteGaloisGroup F) (KummerCoeff F m))
    rw [explicitRes1_mk, explicitMap1_mk, explicitMap1_mk]
    refine congrArg (fun w : Z1 (↥σ.fieldRange.fixingSubgroup) (KummerCoeff F m) ↦
      (w : H1 (↥σ.fieldRange.fixingSubgroup) (KummerCoeff F m)))
      (Subtype.ext (funext fun u ↦ ?_))
    simp [cocyclesMap1_apply]

section Corestriction
variable [FiniteDimensional F E]

section FiniteLevelCor
variable (PE : Type*) [AddCommGroup PE] [TopologicalSpace PE] [DiscreteTopology PE]
  [DistribMulAction (AbsoluteGaloisGroup E) PE] [ContinuousSMul (AbsoluteGaloisGroup E) PE]
  (PF : Type*) [AddCommGroup PF] [TopologicalSpace PF] [DiscreteTopology PF]
  [DistribMulAction (AbsoluteGaloisGroup F) PF] [ContinuousSMul (AbsoluteGaloisGroup F) PF]

/-- **Degree-two Galois corestriction** `H²(G_E, P_E) →+ H²(G_F, P_F)` along `σ : E →ₐ[F] Fˢ`. -/
@[expose]
def galoisH2Cor (gP : PE →+ PF)
    (hgP : ∀ (h : ↥σ.fieldRange.fixingSubgroup) (z : PE),
      gP (((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
        ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E) h • z) = h • gP z) :
    H2 (AbsoluteGaloisGroup E) PE →+ H2 (AbsoluteGaloisGroup F) PF :=
  (explicitCor2 (AbsoluteGaloisGroup F) PF σ.fieldRange.fixingSubgroup
    (isOpen_fixingSubgroup_fieldRange F E σ)).comp
    (explicitMap2 (AbsoluteGaloisGroup E) PE (↥σ.fieldRange.fixingSubgroup) PF
      ((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
        ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E)
      gP continuous_of_discreteTopology hgP)

/-- **Tate's Projection Formula at finite level** (Tate 1976, §2):
$\mathrm{cor}_{E/F}((i(a), c)_E) = (a, N_{E/F}(c))_F$. -/
theorem galoisH2Cor_kummerCupTowerLevelHom {m : ℕ} (hmF : IsUnit (m : F))
    (μE : KummerCoeff E m →+ KummerCoeff E m →+ PE)
    (hμE : ∀ (g : AbsoluteGaloisGroup E) (x y : KummerCoeff E m), μE (g • x) (g • y) = g • μE x y)
    (μF : KummerCoeff F m →+ KummerCoeff F m →+ PF)
    (hμF : ∀ (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F m), μF (g • x) (g • y) = g • μF x y)
    (gP : PE →+ PF)
    (hgP : ∀ (h : ↥σ.fieldRange.fixingSubgroup) (z : PE),
      gP (((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
        ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E) h • z) = h • gP z)
    (hpair : ∀ x y, gP (μE x y) = μF (kummerCoeffMapSymm F m E σ x) (kummerCoeffMapSymm F m E σ y))
    (a : Fˣ) (c : Eˣ) :
    galoisH2Cor F E σ PE PF gP hgP
        (kummerCupTowerLevelHom E m (isUnit_natCast_map E hmF) PE μE hμE
          (.ofMul (Units.map (algebraMap F E).toMonoidHom a)) (.ofMul c)) =
      kummerCupTowerLevelHom F m hmF PF μF hμF (.ofMul a) (.ofMul (Algebra.normUnits F c)) := by
  let hmE : IsUnit (m : E) := isUnit_natCast_map E hmF
  let ψ : ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E :=
    (absoluteGaloisGroupEquivFixingSubgroup F E σ).symm
  have hlegA : explicitMap1 (AbsoluteGaloisGroup E) (KummerCoeff E m) (↥σ.fieldRange.fixingSubgroup)
        (KummerCoeff F m) ψ (kummerCoeffMapSymm F m E σ) continuous_of_discreteTopology
        (kummerCoeffMapSymm_smul F m E σ)
        (kummerMap E m hmE (Units.map (algebraMap F E).toMonoidHom a)).toAdd =
      explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F m) σ.fieldRange.fixingSubgroup
        (kummerMap F m hmF a).toAdd := by
    have hr : (kummerMap E m hmE (Units.map (algebraMap F E).toMonoidHom a)).toAdd =
        (kummerRes F m E σ (Multiplicative.ofAdd (kummerMap F m hmF a).toAdd)).toAdd := by
      rw [ofAdd_toAdd, kummerRes_kummerMap F m E σ hmF a]
    rw [hr]
    exact projTower_explicitMap1_symm_kummerRes F E σ (kummerMap F m hmF a).toAdd
  have hlegC : explicitCor1 (AbsoluteGaloisGroup F) (KummerCoeff F m) σ.fieldRange.fixingSubgroup
        (isOpen_fixingSubgroup_fieldRange F E σ)
        (explicitMap1 (AbsoluteGaloisGroup E) (KummerCoeff E m) (↥σ.fieldRange.fixingSubgroup)
          (KummerCoeff F m) ψ (kummerCoeffMapSymm F m E σ) continuous_of_discreteTopology
          (kummerCoeffMapSymm_smul F m E σ) (kummerMap E m hmE c).toAdd) =
      (kummerMap F m hmF (Algebra.normUnits F c)).toAdd := by
    rw [← toAdd_kummerCor F m E σ (kummerMap E m hmE c), kummerCor_kummerMap F m E σ hmE c]
  refine (congrArg (explicitCor2 (AbsoluteGaloisGroup F) PF σ.fieldRange.fixingSubgroup
        (isOpen_fixingSubgroup_fieldRange F E σ))
      ((explicitMap2_explicitCup11 (AbsoluteGaloisGroup E)
        (KummerCoeff E m) (KummerCoeff E m) PE μE continuous_of_discreteTopology hμE
        (↥σ.fieldRange.fixingSubgroup) (KummerCoeff F m) (KummerCoeff F m) PF
        μF continuous_of_discreteTopology (fun u x y ↦ hμF (u : AbsoluteGaloisGroup F) x y) ψ
        (kummerCoeffMapSymm F m E σ) (kummerCoeffMapSymm F m E σ) gP
        continuous_of_discreteTopology continuous_of_discreteTopology
        continuous_of_discreteTopology (kummerCoeffMapSymm_smul F m E σ)
        (kummerCoeffMapSymm_smul F m E σ) hgP hpair
        (kummerMap E m hmE (Units.map (algebraMap F E).toMonoidHom a)).toAdd
        (kummerMap E m hmE c).toAdd).trans
      (congrArg₂ (fun x y ↦ explicitCup11 (↥σ.fieldRange.fixingSubgroup)
        (KummerCoeff F m) (KummerCoeff F m) PF μF continuous_of_discreteTopology
        (fun u p q ↦ hμF (u : AbsoluteGaloisGroup F) p q) x y) hlegA rfl))).trans ?_
  exact (explicitCup_projection11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m) PF
    σ.fieldRange.fixingSubgroup (isOpen_fixingSubgroup_fieldRange F E σ)
    μF continuous_of_discreteTopology hμF _ _).trans
    (congrArg (fun y ↦ explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m) PF
      μF continuous_of_discreteTopology hμF (kummerMap F m hmF a).toAdd y) hlegC)
end FiniteLevelCor

/-- Naturality of `galoisH2Cor` with respect to equivariant coefficient transitions. -/
theorem explicitCoeff2_galoisH2Cor (PE₁ PE₀ PF₁ PF₀ : Type*) [AddCommGroup PE₁]
    [TopologicalSpace PE₁] [DiscreteTopology PE₁] [DistribMulAction (AbsoluteGaloisGroup E) PE₁]
    [ContinuousSMul (AbsoluteGaloisGroup E) PE₁] [AddCommGroup PE₀] [TopologicalSpace PE₀]
    [DiscreteTopology PE₀] [DistribMulAction (AbsoluteGaloisGroup E) PE₀]
    [ContinuousSMul (AbsoluteGaloisGroup E) PE₀] [AddCommGroup PF₁] [TopologicalSpace PF₁]
    [DiscreteTopology PF₁] [DistribMulAction (AbsoluteGaloisGroup F) PF₁]
    [ContinuousSMul (AbsoluteGaloisGroup F) PF₁] [AddCommGroup PF₀] [TopologicalSpace PF₀]
    [DiscreteTopology PF₀] [DistribMulAction (AbsoluteGaloisGroup F) PF₀]
    [ContinuousSMul (AbsoluteGaloisGroup F) PF₀]
    (πE : PE₁ →+[AbsoluteGaloisGroup E] PE₀) (πF : PF₁ →+[AbsoluteGaloisGroup F] PF₀)
    (g₁ : PE₁ →+ PF₁) (hg₁ : ∀ (h : ↥σ.fieldRange.fixingSubgroup) (z : PE₁),
      g₁ (((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
        ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E) h • z) = h • g₁ z)
    (g₀ : PE₀ →+ PF₀) (hg₀ : ∀ (h : ↥σ.fieldRange.fixingSubgroup) (z : PE₀),
      g₀ (((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
        ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E) h • z) = h • g₀ z)
    (hcomm : ∀ z : PE₁, πF (g₁ z) = g₀ (πE z)) (c : H2 (AbsoluteGaloisGroup E) PE₁) :
    explicitCoeff2 (AbsoluteGaloisGroup F) PF₁ πF continuous_of_discreteTopology
        (galoisH2Cor F E σ PE₁ PF₁ g₁ hg₁ c) =
      galoisH2Cor F E σ PE₀ PF₀ g₀ hg₀
        (explicitCoeff2 (AbsoluteGaloisGroup E) PE₁ πE continuous_of_discreteTopology c) := by
  let U := σ.fieldRange.fixingSubgroup
  let ψ : ↥U →ₜ* AbsoluteGaloisGroup E := (absoluteGaloisGroupEquivFixingSubgroup F E σ).symm
  have hcor := (explicitCor2_explicitMap2_id (AbsoluteGaloisGroup F) PF₁ U
    (isOpen_fixingSubgroup_fieldRange F E σ) (πF : PF₁ →+ PF₀) continuous_of_discreteTopology
    (fun g m ↦ πF.map_smul g m)
    (explicitMap2 (AbsoluteGaloisGroup E) PE₁ (↥U) PF₁ ψ g₁ continuous_of_discreteTopology hg₁
      c)).symm
  rw [galoisH2Cor, galoisH2Cor, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    explicitCoeff2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2]
  refine hcor.trans (congrArg
    (explicitCor2 (AbsoluteGaloisGroup F) PF₀ U (isOpen_fixingSubgroup_fieldRange F E σ)) ?_)
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← explicitMap2_comp (AbsoluteGaloisGroup E) PE₁ (↥U) PF₁ ψ g₁ continuous_of_discreteTopology
      hg₁ (↥U) PF₀ (ContinuousMonoidHom.id (↥U)) (πF : PF₁ →+ PF₀) continuous_of_discreteTopology
      (fun g m ↦ πF.map_smul g m),
    ← explicitMap2_comp (AbsoluteGaloisGroup E) PE₁ (AbsoluteGaloisGroup E) PE₀
      (ContinuousMonoidHom.id (AbsoluteGaloisGroup E)) (πE : PE₁ →+ PE₀)
      continuous_of_discreteTopology (fun g m ↦ πE.map_smul g m) (↥U) PF₀ ψ g₀
      continuous_of_discreteTopology hg₀]
  exact DFunLike.congr_fun (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
    (ContinuousMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext hcomm)) c
end Corestriction

section TowerProjectionFormula
variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
  (PF : ℕ → Type*) [∀ n, AddCommGroup (PF n)] [∀ n, TopologicalSpace (PF n)]
    [∀ n, DiscreteTopology (PF n)] [∀ n, DistribMulAction (AbsoluteGaloisGroup F) (PF n)]
    [∀ n, ContinuousSMul (AbsoluteGaloisGroup F) (PF n)] [∀ n, Module (ZMod (ℓ ^ n)) (PF n)]
  (πF : ∀ n : ℕ, PF (n + 1) →+[AbsoluteGaloisGroup F] PF n)
  (PE : ℕ → Type*) [∀ n, AddCommGroup (PE n)] [∀ n, TopologicalSpace (PE n)]
    [∀ n, DiscreteTopology (PE n)] [∀ n, DistribMulAction (AbsoluteGaloisGroup E) (PE n)]
    [∀ n, ContinuousSMul (AbsoluteGaloisGroup E) (PE n)] [∀ n, Module (ZMod (ℓ ^ n)) (PE n)]
  (πE : ∀ n : ℕ, PE (n + 1) →+[AbsoluteGaloisGroup E] PE n)

/-- **$\mathbb{Z}_\ell$-linear Galois restriction on `ProjectiveH2Tower`**. -/
@[expose]
def galoisResLinearMap (fP : ∀ n : ℕ, PF n →+ PE n)
    (hfP : ∀ (n : ℕ) (g : AbsoluteGaloisGroup E) (z : PF n),
      fP n ((absoluteGaloisGroupEquivFixingSubgroup F E σ :
        AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) = g • fP n z)
    (hcomm : ∀ n z, πE n (fP (n + 1) z) = fP n (πF n z)) :
    ProjectiveH2Tower (AbsoluteGaloisGroup F) ℓ PF πF →ₗ[ℤ_[ℓ]]
      ProjectiveH2Tower (AbsoluteGaloisGroup E) ℓ PE πE :=
  ProjectiveH2Tower.mapLinearMap (fun n ↦ galoisH2Res F E σ (PF n) (PE n) (fP n) (hfP n))
    (fun n x ↦ explicitCoeff2_galoisH2Res F E σ (PF (n + 1)) (PF n) (PE (n + 1)) (PE n)
      (πF n) (πE n) (fP (n + 1)) (hfP (n + 1)) (fP n) (hfP n) (hcomm n) x)

/-- **Tower restriction**: $\mathrm{res}_{E/F}((a, b)_{F,\ell}) = (i a, i b)_{E,\ell}$. -/
theorem galoisResLinearMap_padicKummerSymbolHom (hℓF : IsUnit (ℓ : F))
    (μF : ∀ n : ℕ, KummerCoeff F (ℓ ^ n) →+ KummerCoeff F (ℓ ^ n) →+ PF n)
    (hμF : ∀ n (g : AbsoluteGaloisGroup F) x y, μF n (g • x) (g • y) = g • μF n x y)
    (hcF : ∀ n x y, πF n (μF (n + 1) x y) = μF n (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) x)
      (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) y))
    (μE : ∀ n : ℕ, KummerCoeff E (ℓ ^ n) →+ KummerCoeff E (ℓ ^ n) →+ PE n)
    (hμE : ∀ n (g : AbsoluteGaloisGroup E) x y, μE n (g • x) (g • y) = g • μE n x y)
    (hcE : ∀ n x y, πE n (μE (n + 1) x y) = μE n (kummerCoeffPow E (pow_dvd_pow ℓ n.le_succ) x)
      (kummerCoeffPow E (pow_dvd_pow ℓ n.le_succ) y))
    (fP : ∀ n : ℕ, PF n →+ PE n) (hfP : ∀ (n : ℕ) (g : AbsoluteGaloisGroup E) (z : PF n),
      fP n ((absoluteGaloisGroupEquivFixingSubgroup F E σ :
        AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) = g • fP n z)
    (hcomm : ∀ n z, πE n (fP (n + 1) z) = fP n (πF n z)) (hpair : ∀ n x y,
      fP n (μF n x y) = μE n (kummerCoeffMap F (ℓ ^ n) E σ x) (kummerCoeffMap F (ℓ ^ n) E σ y))
    (a b : Fˣ) :
    galoisResLinearMap F E σ PF πF PE πE fP hfP hcomm
        (padicKummerSymbolHom F ℓ PF πF hℓF μF hμF hcF (.ofMul a) (.ofMul b)) =
      padicKummerSymbolHom E ℓ PE πE (isUnit_natCast_map E hℓF) μE hμE hcE
        (.ofMul (Units.map (algebraMap F E).toMonoidHom a))
        (.ofMul (Units.map (algebraMap F E).toMonoidHom b)) :=
  ProjectiveH2Tower.ext_eval fun n ↦
    galoisH2Res_kummerCupTowerLevelHom F E σ (PF n) (PE n) (isUnit_natCast_pow_of_isUnit hℓF n)
      (μF n) (hμF n) (μE n) (hμE n) (fP n) (hfP n) (hpair n) a b

/-- **$\mathbb{Z}_\ell$-linear Galois corestriction on `ProjectiveH2Tower`**. -/
@[expose]
def galoisCorLinearMap [FiniteDimensional F E] (gP : ∀ n : ℕ, PE n →+ PF n)
    (hgP : ∀ (n : ℕ) (h : ↥σ.fieldRange.fixingSubgroup) (z : PE n),
      gP n (((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
        ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E) h • z) = h • gP n z)
    (hcomm : ∀ n z, πF n (gP (n + 1) z) = gP n (πE n z)) :
    ProjectiveH2Tower (AbsoluteGaloisGroup E) ℓ PE πE →ₗ[ℤ_[ℓ]]
      ProjectiveH2Tower (AbsoluteGaloisGroup F) ℓ PF πF :=
  ProjectiveH2Tower.mapLinearMap (fun n ↦ galoisH2Cor F E σ (PE n) (PF n) (gP n) (hgP n))
    (fun n x ↦ explicitCoeff2_galoisH2Cor F E σ (PE (n + 1)) (PE n) (PF (n + 1)) (PF n)
      (πE n) (πF n) (gP (n + 1)) (hgP (n + 1)) (gP n) (hgP n) (hcomm n) x)

/-- **Tate's $\ell$-Adic Projection Formula in `ProjectiveH2Tower`** (Tate 1976, §2):
$\mathrm{cor}_{E/F}((i(a), c)_{E,\ell}) = (a, N_{E/F}(c))_{F,\ell}$. -/
theorem galoisCorLinearMap_padicKummerSymbolHom [FiniteDimensional F E] (hℓF : IsUnit (ℓ : F))
    (μE : ∀ n : ℕ, KummerCoeff E (ℓ ^ n) →+ KummerCoeff E (ℓ ^ n) →+ PE n)
    (hμE : ∀ n (g : AbsoluteGaloisGroup E) x y, μE n (g • x) (g • y) = g • μE n x y)
    (hcE : ∀ n x y, πE n (μE (n + 1) x y) = μE n (kummerCoeffPow E (pow_dvd_pow ℓ n.le_succ) x)
      (kummerCoeffPow E (pow_dvd_pow ℓ n.le_succ) y))
    (μF : ∀ n : ℕ, KummerCoeff F (ℓ ^ n) →+ KummerCoeff F (ℓ ^ n) →+ PF n)
    (hμF : ∀ n (g : AbsoluteGaloisGroup F) x y, μF n (g • x) (g • y) = g • μF n x y)
    (hcF : ∀ n x y, πF n (μF (n + 1) x y) = μF n (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) x)
      (kummerCoeffPow F (pow_dvd_pow ℓ n.le_succ) y))
    (gP : ∀ n : ℕ, PE n →+ PF n) (hgP : ∀ (n : ℕ) (h : ↥σ.fieldRange.fixingSubgroup) (z : PE n),
      gP n (((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
        ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E) h • z) = h • gP n z)
    (hcomm : ∀ n z, πF n (gP (n + 1) z) = gP n (πE n z))
    (hpair : ∀ n x y, gP n (μE n x y) =
      μF n (kummerCoeffMapSymm F (ℓ ^ n) E σ x) (kummerCoeffMapSymm F (ℓ ^ n) E σ y))
    (a : Fˣ) (c : Eˣ) :
    galoisCorLinearMap F E σ PF πF PE πE gP hgP hcomm
        (padicKummerSymbolHom E ℓ PE πE (isUnit_natCast_map E hℓF) μE hμE hcE
          (.ofMul (Units.map (algebraMap F E).toMonoidHom a)) (.ofMul c)) =
      padicKummerSymbolHom F ℓ PF πF hℓF μF hμF hcF (.ofMul a) (.ofMul (Algebra.normUnits F c)) :=
  ProjectiveH2Tower.ext_eval fun n ↦
    galoisH2Cor_kummerCupTowerLevelHom F E σ (PE n) (PF n) (isUnit_natCast_pow_of_isUnit hℓF n)
      (μE n) (hμE n) (μF n) (hμF n) (gP n) (hgP n) (hpair n) a c
end TowerProjectionFormula
end RestrictionAndProjectionFormula

/-! ### Tate's canonical twisted roots-of-unity tensor-square tower $\mu_{\ell^n}^{\otimes 2}$,
concrete $2$-adic witnesses over $\mathbb{Q}$ and $\mathbb{R}$, and characteristic-$\ell$
sharpness -/

section CanonicalTwistedTowerAndWitnesses
/-- **Tate's twisted roots-of-unity tensor square** $\mu_m \otimes_{\mathbb{Z}/m\mathbb{Z}} \mu_m$
over a field `F`, equipped with the diagonal continuous action of `AbsoluteGaloisGroup F`. -/
structure KummerTensorSquare (F : Type u) [Field F] (m : ℕ) : Type u where
  /-- Underlying element of `KummerCoeff F m ⊗[ZMod m] KummerCoeff F m`. -/
  raw : TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m)

@[ext]
theorem KummerTensorSquare.ext {F : Type u} [Field F] {m : ℕ}
    {z w : KummerTensorSquare F m} (h : z.raw = w.raw) : z = w := by
  rcases z with ⟨z⟩
  rcases w with ⟨w⟩
  exact congrArg mk h

/-- Additive commutative group structure on `KummerTensorSquare F m`. -/
scoped instance instAddCommGroupKummerTensorSquare {F : Type u} [Field F] {m : ℕ} :
    AddCommGroup (KummerTensorSquare F m) where
  zero := ⟨0⟩
  add a b := ⟨a.raw + b.raw⟩
  neg a := ⟨-a.raw⟩
  sub a b := ⟨a.raw - b.raw⟩
  nsmul k a := ⟨k • a.raw⟩
  zsmul k a := ⟨k • a.raw⟩
  add_assoc a b c := KummerTensorSquare.ext (add_assoc a.raw b.raw c.raw)
  zero_add a := KummerTensorSquare.ext (zero_add a.raw)
  add_zero a := KummerTensorSquare.ext (add_zero a.raw)
  nsmul_zero a := KummerTensorSquare.ext (zero_nsmul a.raw)
  nsmul_succ k a := KummerTensorSquare.ext (succ_nsmul a.raw k)
  zsmul_zero' a := KummerTensorSquare.ext (SubNegMonoid.zsmul_zero' a.raw)
  zsmul_succ' k a := KummerTensorSquare.ext (SubNegMonoid.zsmul_succ' k a.raw)
  zsmul_neg' k a := KummerTensorSquare.ext (SubNegMonoid.zsmul_neg' k a.raw)
  neg_add_cancel a := KummerTensorSquare.ext (neg_add_cancel a.raw)
  sub_eq_add_neg a b := KummerTensorSquare.ext (sub_eq_add_neg a.raw b.raw)
  add_comm a b := KummerTensorSquare.ext (add_comm a.raw b.raw)

/-- `(ZMod m)`-module structure on `KummerTensorSquare F m`. -/
scoped instance instModuleZModKummerTensorSquare {F : Type u} [Field F] {m : ℕ} :
    Module (ZMod m) (KummerTensorSquare F m) where
  smul c a := ⟨c • a.raw⟩
  one_smul a := KummerTensorSquare.ext (one_smul (ZMod m) a.raw)
  mul_smul c d a := KummerTensorSquare.ext (mul_smul c d a.raw)
  smul_zero c := KummerTensorSquare.ext (smul_zero c)
  smul_add c a b := KummerTensorSquare.ext (smul_add c a.raw b.raw)
  add_smul c d a := KummerTensorSquare.ext (add_smul c d a.raw)
  zero_smul a := KummerTensorSquare.ext (zero_smul (ZMod m) a.raw)

/-- Discrete topological space on `KummerTensorSquare F m`. -/
scoped instance instTopologicalSpaceKummerTensorSquare {F : Type u} [Field F] {m : ℕ} :
    TopologicalSpace (KummerTensorSquare F m) := ⊥

scoped instance instDiscreteTopologyKummerTensorSquare {F : Type u} [Field F] {m : ℕ} :
    DiscreteTopology (KummerTensorSquare F m) := ⟨rfl⟩
namespace KummerTensorSquare
/-- Additive equivalence between `KummerTensorSquare F m` and its underlying tensor product. -/
@[expose]
def rawAddEquiv (F : Type u) [Field F] (m : ℕ) :
    KummerTensorSquare F m ≃+ TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m) :=
  { toFun := raw, invFun := mk, left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl }

/-- Additive action of `g : AbsoluteGaloisGroup F` on `KummerCoeff F m`. -/
@[expose]
def coeffSmulHom (F : Type u) [Field F] (m : ℕ) (g : AbsoluteGaloisGroup F) :
    KummerCoeff F m →+ KummerCoeff F m :=
  { toFun := (g • ·), map_zero' := smul_zero g, map_add' := smul_add g }

/-- Diagonal `ZMod m`-linear Galois map on `KummerCoeff F m ⊗[ZMod m] KummerCoeff F m`. -/
abbrev rawGaloisMap (F : Type u) [Field F] (m : ℕ) (g : AbsoluteGaloisGroup F) :
    TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m) →ₗ[ZMod m]
      TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m) :=
  TensorProduct.map ((coeffSmulHom F m g).toZModLinearMap m)
    ((coeffSmulHom F m g).toZModLinearMap m)

/-- **Canonical biadditive tensor-square pairing** `μₘ × μₘ → μₘ^{\otimes 2}`. -/
@[expose]
def pairing (F : Type u) [Field F] (m : ℕ) :
    KummerCoeff F m →+ KummerCoeff F m →+ KummerTensorSquare F m where
  toFun x :=
    { toFun := fun y ↦ ⟨x ⊗ₜ[ZMod m] y⟩
      map_zero' := ext (TensorProduct.tmul_zero (KummerCoeff F m) x)
      map_add' := fun y₁ y₂ ↦ ext (TensorProduct.tmul_add x y₁ y₂) }
  map_zero' := AddMonoidHom.ext fun y ↦ ext (TensorProduct.zero_tmul (KummerCoeff F m) y)
  map_add' x₁ x₂ := AddMonoidHom.ext fun y ↦ ext (TensorProduct.add_tmul x₁ x₂ y)
end KummerTensorSquare
/-- Diagonal distributive Galois action on `KummerTensorSquare F m`. -/
scoped instance instDistribMulActionKummerTensorSquare {F : Type u} [Field F] {m : ℕ} :
    DistribMulAction (AbsoluteGaloisGroup F) (KummerTensorSquare F m) where
  smul g a := ⟨KummerTensorSquare.rawGaloisMap F m g a.raw⟩
  one_smul a := KummerTensorSquare.ext <| by
    have h1 : (KummerTensorSquare.coeffSmulHom F m 1).toZModLinearMap m = LinearMap.id := by
      ext x
      simp [KummerTensorSquare.coeffSmulHom]
    change TensorProduct.map ((KummerTensorSquare.coeffSmulHom F m 1).toZModLinearMap m)
      ((KummerTensorSquare.coeffSmulHom F m 1).toZModLinearMap m) a.raw = a.raw
    rw [h1, TensorProduct.map_id, LinearMap.id_apply]
  mul_smul g h a := KummerTensorSquare.ext <| by
    have hm : (KummerTensorSquare.coeffSmulHom F m (g * h)).toZModLinearMap m =
        ((KummerTensorSquare.coeffSmulHom F m g).toZModLinearMap m).comp
          ((KummerTensorSquare.coeffSmulHom F m h).toZModLinearMap m) := by
      ext x
      simp [KummerTensorSquare.coeffSmulHom, mul_smul]
    change TensorProduct.map ((KummerTensorSquare.coeffSmulHom F m (g * h)).toZModLinearMap m)
      ((KummerTensorSquare.coeffSmulHom F m (g * h)).toZModLinearMap m) a.raw = _
    rw [hm, TensorProduct.map_comp, LinearMap.comp_apply]
    rfl
  smul_zero g := KummerTensorSquare.ext (map_zero (KummerTensorSquare.rawGaloisMap F m g))
  smul_add g a b :=
    KummerTensorSquare.ext (map_add (KummerTensorSquare.rawGaloisMap F m g) a.raw b.raw)

@[simp]
theorem KummerTensorSquare.pairing_smul {F : Type u} [Field F] {m : ℕ}
    (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F m) :
    KummerTensorSquare.pairing F m (g • x) (g • y) = g • KummerTensorSquare.pairing F m x y :=
  KummerTensorSquare.ext
    (TensorProduct.map_tmul ((KummerTensorSquare.coeffSmulHom F m g).toZModLinearMap m)
      ((KummerTensorSquare.coeffSmulHom F m g).toZModLinearMap m) x y).symm

scoped instance instContinuousSMulKummerTensorSquare {F : Type u} [Field F] {m : ℕ} :
    ContinuousSMul (AbsoluteGaloisGroup F) (KummerTensorSquare F m) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun ⟨w⟩ ↦ TensorProduct.inductionOn
    (motive := fun t ↦
      IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup F) (⟨t⟩ : KummerTensorSquare F m) :
        Set (AbsoluteGaloisGroup F)))
    w (fun x y ↦ Subgroup.isOpen_mono
      (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup F) x ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) y)
      (fun g hg ↦ by
        rw [MulAction.mem_stabilizer_iff]
        change g • KummerTensorSquare.pairing F m x y = KummerTensorSquare.pairing F m x y
        rw [← KummerTensorSquare.pairing_smul, MulAction.mem_stabilizer_iff.1 hg.1,
          MulAction.mem_stabilizer_iff.1 hg.2])
      (Subgroup.coe_inf (G := AbsoluteGaloisGroup F) _ _ ▸ IsOpen.inter
        (continuousSMul_iff_stabilizer_isOpen.1 inferInstance x)
        (continuousSMul_iff_stabilizer_isOpen.1 inferInstance y)))
    (fun t₁ t₂ ih₁ ih₂ ↦ Subgroup.isOpen_mono
      (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup F) (⟨t₁⟩ : KummerTensorSquare F m) ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) (⟨t₂⟩ : KummerTensorSquare F m))
      (fun g hg ↦ by
        rw [MulAction.mem_stabilizer_iff]
        have hadd : (⟨t₁ + t₂⟩ : KummerTensorSquare F m) = ⟨t₁⟩ + ⟨t₂⟩ := rfl
        rw [hadd, smul_add, MulAction.mem_stabilizer_iff.1 hg.1,
          MulAction.mem_stabilizer_iff.1 hg.2])
      (Subgroup.coe_inf (G := AbsoluteGaloisGroup F) _ _ ▸ IsOpen.inter ih₁ ih₂))

namespace KummerTensorSquare
/-- `(ZMod m)`-bilinear map underlying `KummerTensorSquare.mapOfDvd` for `d ∣ m`. -/
@[expose]
def mapOfDvdBil {F : Type u} [Field F] {E : Type v} [Field E] {d m : ℕ} (hd : d ∣ m)
    (f : KummerCoeff F m →+ KummerCoeff E d) :
    let _alg : Algebra (ZMod m) (ZMod d) := (ZMod.castHom hd (ZMod d)).toAlgebra
    KummerCoeff F m →ₗ[ZMod m] KummerCoeff F m →ₗ[ZMod m]
      RestrictScalars (ZMod m) (ZMod d) (KummerTensorSquare E d) :=
  let _alg : Algebra (ZMod m) (ZMod d) := (ZMod.castHom hd (ZMod d)).toAlgebra
  LinearMap.mk₂ (ZMod m)
    (fun x y ↦ (pairing E d (f x) (f y) :
      RestrictScalars (ZMod m) (ZMod d) (KummerTensorSquare E d)))
    (fun x₁ x₂ y ↦ by
      change pairing E d (f (x₁ + x₂)) (f y) = pairing E d (f x₁) (f y) + pairing E d (f x₂) (f y)
      rw [map_add, map_add, AddMonoidHom.add_apply])
    (fun c x y ↦ by
      change pairing E d (f (c • x)) (f y) = (ZMod.castHom hd (ZMod d) c) • pairing E d (f x) (f y)
      rw [← c.intCast_zmod_cast, Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul,
        AddMonoidHom.zsmul_apply, map_intCast, Int.cast_smul_eq_zsmul])
    (fun x y₁ y₂ ↦ by
      change pairing E d (f x) (f (y₁ + y₂)) = pairing E d (f x) (f y₁) + pairing E d (f x) (f y₂)
      rw [map_add, map_add])
    (fun c x y ↦ by
      change pairing E d (f x) (f (c • y)) = (ZMod.castHom hd (ZMod d) c) • pairing E d (f x) (f y)
      rw [← c.intCast_zmod_cast, Int.cast_smul_eq_zsmul, map_zsmul,
        AddMonoidHom.map_zsmul (pairing E d (f x)), map_intCast, Int.cast_smul_eq_zsmul])

/-- Induced homomorphism `KummerTensorSquare F m →+ KummerTensorSquare E d` for `d ∣ m`. -/
@[expose]
def mapOfDvd {F : Type u} [Field F] {E : Type v} [Field E] {d m : ℕ} (hd : d ∣ m)
    (f : KummerCoeff F m →+ KummerCoeff E d) :
    KummerTensorSquare F m →+ KummerTensorSquare E d :=
  let _alg : Algebra (ZMod m) (ZMod d) := (ZMod.castHom hd (ZMod d)).toAlgebra
  { toFun := fun z ↦ TensorProduct.lift (mapOfDvdBil hd f) z.raw
    map_zero' := map_zero (TensorProduct.lift (mapOfDvdBil hd f))
    map_add' := fun a b ↦ map_add (TensorProduct.lift (mapOfDvdBil hd f)) a.raw b.raw }

@[simp]
theorem mapOfDvd_pairing {F : Type u} [Field F] {E : Type v} [Field E] {d m : ℕ} (hd : d ∣ m)
    (f : KummerCoeff F m →+ KummerCoeff E d) (x y : KummerCoeff F m) :
    mapOfDvd hd f (pairing F m x y) = pairing E d (f x) (f y) := by
  let _alg : Algebra (ZMod m) (ZMod d) := (ZMod.castHom hd (ZMod d)).toAlgebra
  exact TensorProduct.lift.tmul (f' := mapOfDvdBil hd f) x y

/-- **Equivariant power transition** $\mu_m^{\otimes 2} \to \mu_d^{\otimes 2}$ for `d ∣ m`. -/
@[expose]
def powTransition (F : Type u) [Field F] {d m : ℕ} (hd : d ∣ m) :
    KummerTensorSquare F m →+[AbsoluteGaloisGroup F] KummerTensorSquare F d where
  toAddMonoidHom := mapOfDvd hd (kummerCoeffPow F hd : KummerCoeff F m →+ KummerCoeff F d)
  map_smul' g := fun ⟨w⟩ ↦ TensorProduct.inductionOn
    (motive := fun t ↦
      mapOfDvd hd (kummerCoeffPow F hd : KummerCoeff F m →+ KummerCoeff F d)
          (g • (⟨t⟩ : KummerTensorSquare F m)) =
        g • mapOfDvd hd (kummerCoeffPow F hd : KummerCoeff F m →+ KummerCoeff F d) ⟨t⟩)
    w (fun x y ↦ by
      change mapOfDvd hd (kummerCoeffPow F hd : KummerCoeff F m →+ KummerCoeff F d)
          (g • pairing F m x y) =
        g • mapOfDvd hd (kummerCoeffPow F hd : KummerCoeff F m →+ KummerCoeff F d) (pairing F m x y)
      rw [← pairing_smul, mapOfDvd_pairing, mapOfDvd_pairing, ← pairing_smul]
      exact congrArg₂ (fun u v ↦ pairing F d u v) ((kummerCoeffPow F hd).map_smul g x)
        ((kummerCoeffPow F hd).map_smul g y))
    (fun t₁ t₂ ih₁ ih₂ ↦ by
      have hadd : (⟨t₁ + t₂⟩ : KummerTensorSquare F m) = ⟨t₁⟩ + ⟨t₂⟩ := rfl
      rw [hadd, smul_add, map_add, map_add, smul_add, ih₁, ih₂])

@[simp]
theorem powTransition_pairing {F : Type u} [Field F] {d m : ℕ} (hd : d ∣ m)
    (x y : KummerCoeff F m) :
    powTransition F hd (pairing F m x y) =
      pairing F d (kummerCoeffPow F hd x) (kummerCoeffPow F hd y) :=
  mapOfDvd_pairing hd (kummerCoeffPow F hd : KummerCoeff F m →+ KummerCoeff F d) x y
end KummerTensorSquare

/-- **Tate's twisted $\ell$-adic $H^2$ tower**
$\varprojlim_n H^2(G_F, \mu_{\ell^n}^{\otimes 2})$. -/
abbrev TateTwistedH2Tower (F : Type u) [Field F] (ℓ : ℕ) : Type u :=
  ProjectiveH2Tower (AbsoluteGaloisGroup F) ℓ (fun n ↦ KummerTensorSquare F (ℓ ^ n))
    (fun n ↦ KummerTensorSquare.powTransition F (pow_dvd_pow ℓ n.le_succ))

/-- **Tate's canonical $\ell$-adic continuous Galois symbol** into `TateTwistedH2Tower F ℓ`. -/
@[expose]
def tatePadicSymbolHom (F : Type u) [Field F] (ℓ : ℕ) (hℓ : IsUnit (ℓ : F)) :
    Additive Fˣ →+ Additive Fˣ →+ TateTwistedH2Tower F ℓ :=
  padicKummerSymbolHom F ℓ (fun n ↦ KummerTensorSquare F (ℓ ^ n))
    (fun n ↦ KummerTensorSquare.powTransition F (pow_dvd_pow ℓ n.le_succ)) hℓ
    (fun n ↦ KummerTensorSquare.pairing F (ℓ ^ n))
    (fun _ g x y ↦ KummerTensorSquare.pairing_smul g x y)
    (fun _ x y ↦ KummerTensorSquare.powTransition_pairing _ x y)

/-! ### Mod-$2$ dictionary and concrete $2$-adic witnesses over $\mathbb{Q}$ and $\mathbb{R}$ -/

section DyadicWitnesses
attribute [local instance] TopRep.distribMulAction
local instance instContinuousSMulTrivialF2 (F : Type u) [Field F] :
    ContinuousSMul (AbsoluteGaloisGroup F) (trivialF2 (AbsoluteGaloisGroup F)).V :=
  (isSmoothDiscrete_trivialF2 (AbsoluteGaloisGroup F)).continuousSMul

local instance instLocallyCompactSpaceAbsoluteGaloisGroup (F : Type u) [Field F] :
    LocallyCompactSpace (AbsoluteGaloisGroup F) :=
  have : R1Space (AbsoluteGaloisGroup F) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup F) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

private theorem projTower_eq_zero_iff_of_eq {X : Type*} [Zero X] {x y : X} (h : x = y) :
    x = 0 ↔ y = 0 := ⟨h.symm.trans, h.trans⟩

private theorem projTower_continuousCohomology2_eqToHom_eq_zero
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M N : TopRep ℤ G}
    (h : M = N) (z : continuousCohomology 2 M) :
    (eqToHom (congrArg (continuousCohomology 2) h)).hom z = 0 ↔ z = 0 := by
  subst h
  rfl

/-- Additive equivalence `KummerTensorSquare F 2 ≃+ ZMod 2` when `2` is invertible in `F`. -/
@[expose]
def kummerTensorSquareTwoEquivZMod2 (F : Type u) [Field F] [Invertible (2 : F)] :
    KummerTensorSquare F 2 ≃+ ZMod 2 :=
  (KummerTensorSquare.rawAddEquiv F 2).trans
    (((TensorProduct.congr ((mu2EquivZMod2 F).toLinearEquiv (ZMod.map_smul _))
      ((mu2EquivZMod2 F).toLinearEquiv (ZMod.map_smul _))).trans
        (TensorProduct.lid (ZMod 2) (ZMod 2))).toAddEquiv)

/-- Additive equivalence between `KummerTensorSquare F 2` and `(trivialF2 G_F).V`. -/
@[expose]
def kummerTensorSquareTwoEquivTrivialF2 (F : Type u) [Field F] [Invertible (2 : F)] :
    KummerTensorSquare F 2 ≃+ (trivialF2 (AbsoluteGaloisGroup F)).V :=
  (kummerTensorSquareTwoEquivZMod2 F).trans (trivialF2Equiv (AbsoluteGaloisGroup F)).symm

private theorem projTower_ktsTwoEquivTrivialF2_smul (F : Type u) [Field F] [Invertible (2 : F)]
    (g : AbsoluteGaloisGroup F) (z : KummerTensorSquare F 2) :
    kummerTensorSquareTwoEquivTrivialF2 F (g • z) =
      g • kummerTensorSquareTwoEquivTrivialF2 F z := by
  have htriv : g • z = z := by
    rcases z with ⟨w⟩
    refine TensorProduct.inductionOn (motive := fun t ↦ g • (⟨t⟩ : KummerTensorSquare F 2) = ⟨t⟩)
      w (fun x y ↦ ?_) (fun t₁ t₂ ih₁ ih₂ ↦ ?_)
    · change g • KummerTensorSquare.pairing F 2 x y = KummerTensorSquare.pairing F 2 x y
      rw [← KummerTensorSquare.pairing_smul, mu2_smul_eq_self, mu2_smul_eq_self]
    · have hadd : (⟨t₁ + t₂⟩ : KummerTensorSquare F 2) = ⟨t₁⟩ + ⟨t₂⟩ := rfl
      rw [hadd, smul_add, ih₁, ih₂]
  rw [htriv, TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply]

private theorem projTower_ktsTwoEquivTrivialF2_pairing (F : Type u) [Field F] [Invertible (2 : F)]
    (x y : KummerCoeff F 2) :
    kummerTensorSquareTwoEquivTrivialF2 F (KummerTensorSquare.pairing F 2 x y) =
      trivialF2Pairing (AbsoluteGaloisGroup F) (kummerCoeffEquiv F x) (kummerCoeffEquiv F y) := by
  apply (trivialF2Equiv (AbsoluteGaloisGroup F)).injective
  simp only [kummerTensorSquareTwoEquivTrivialF2, kummerTensorSquareTwoEquivZMod2,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply, kummerCoeffEquiv_apply, trivialF2Pairing_apply]
  change (TensorProduct.lid (ZMod 2) (ZMod 2))
    ((TensorProduct.congr ((mu2EquivZMod2 F).toLinearEquiv (ZMod.map_smul _))
      ((mu2EquivZMod2 F).toLinearEquiv (ZMod.map_smul _))) (x ⊗ₜ[ZMod 2] y)) =
    mu2EquivZMod2 F x * mu2EquivZMod2 F y
  simp [smul_eq_mul]

private abbrev projTowerModTwoLeg (F : Type u) [Field F] [Invertible (2 : F)] (u : Fˣ) :
    H1 (AbsoluteGaloisGroup F) (trivialF2 (AbsoluteGaloisGroup F)).V :=
  explicitCoeff1Equiv (AbsoluteGaloisGroup F) (KummerCoeff F 2) (kummerCoeffEquiv F)
    continuous_of_discreteTopology continuous_of_discreteTopology (kummerCoeffEquiv_equivariant F)
    (kummerMap F 2 (isUnit_of_invertible (2 : F)) u).toAdd

private theorem projTower_kummerClass_explicitH1 (F : Type u) [Field F] [Invertible (2 : F)]
    (u : Fˣ) : kummerClass u =
      (eqToHom (congrArg (continuousCohomology 1)
          (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)))).hom
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (trivialF2 (AbsoluteGaloisGroup F)).V (projTowerModTwoLeg F u)) :=
  (kummerClass_def u).trans ((congrArg (kummerCohomMap F).hom
    (explicitIso_kummerMap F 2 (isUnit_of_invertible (2 : F)) u)).trans
    (kummerCohomMap_explicitH1 F (kummerMap F 2 (isUnit_of_invertible (2 : F)) u).toAdd))

private theorem projTower_cup_explicitH1_eq_zero_iff (F : Type u) [Field F] [Invertible (2 : F)]
    (a b : Fˣ) (x y : H1 (AbsoluteGaloisGroup F) (trivialF2 (AbsoluteGaloisGroup F)).V)
    (hx : kummerClass a = (eqToHom (congrArg (continuousCohomology 1)
      (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)))).hom
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (trivialF2 (AbsoluteGaloisGroup F)).V x))
    (hy : kummerClass b = (eqToHom (congrArg (continuousCohomology 1)
      (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)))).hom
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (trivialF2 (AbsoluteGaloisGroup F)).V y)) :
    explicitCup11 (AbsoluteGaloisGroup F) (trivialF2 (AbsoluteGaloisGroup F)).V
        (trivialF2 (AbsoluteGaloisGroup F)).V (trivialF2 (AbsoluteGaloisGroup F)).V
        (trivialF2Pairing (AbsoluteGaloisGroup F)) continuous_of_discreteTopology
        (trivialF2Pairing_smul_smul (AbsoluteGaloisGroup F)) x y = 0 ↔
      ∃ u v : F, (b : F) = u ^ 2 - a * v ^ 2 := by
  have hc := cup_kummerClass_eq_zero_iff a b
  rw [hx, hy, trivialF2TopPairing_cup_one_one_explicitH1,
    projTower_continuousCohomology2_eqToHom_eq_zero
      (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)),
    AddEquiv.map_eq_zero_iff] at hc
  exact hc

/-- **Norm-equation criterion for level $1$ of Tate's $2$-adic symbol tower**: for any field `F`
with `Invertible (2 : F)` and units `a, b : Fˣ`, `eval 1 (tatePadicSymbolHom F 2 h2 a b) = 0` iff
`(b : F) = x ^ 2 - a * y ^ 2` is solvable in `F`. -/
theorem eval_one_tatePadicSymbolHom_eq_zero_iff (F : Type u) [Field F] [Invertible (2 : F)]
    (a b : Fˣ) :
    ProjectiveH2Tower.eval 1
        (tatePadicSymbolHom F 2 (isUnit_of_invertible (2 : F)) (.ofMul a) (.ofMul b)) = 0 ↔
      ∃ x y : F, (b : F) = x ^ 2 - a * y ^ 2 := by
  have heval1 : ProjectiveH2Tower.eval 1
        (tatePadicSymbolHom F 2 (isUnit_of_invertible (2 : F)) (.ofMul a) (.ofMul b)) =
      explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F 2) (KummerCoeff F 2)
        (KummerTensorSquare F 2) (KummerTensorSquare.pairing F 2) continuous_of_discreteTopology
        (fun g x y ↦ KummerTensorSquare.pairing_smul g x y)
        (kummerMap F 2 (isUnit_of_invertible (2 : F)) a).toAdd
        (kummerMap F 2 (isUnit_of_invertible (2 : F)) b).toAdd := by
    rw [tatePadicSymbolHom, eval_padicKummerSymbolHom]
    exact kummerCupTowerLevelHom_apply F 2 (isUnit_of_invertible (2 : F)) (KummerTensorSquare F 2)
      (KummerTensorSquare.pairing F 2) (fun g x y ↦ KummerTensorSquare.pairing_smul g x y)
      (.ofMul a) (.ofMul b)
  have hcupEq : explicitCoeff2Equiv (AbsoluteGaloisGroup F) (KummerTensorSquare F 2)
        (kummerTensorSquareTwoEquivTrivialF2 F) continuous_of_discreteTopology
        continuous_of_discreteTopology (projTower_ktsTwoEquivTrivialF2_smul F)
        (ProjectiveH2Tower.eval 1
          (tatePadicSymbolHom F 2 (isUnit_of_invertible (2 : F)) (.ofMul a) (.ofMul b))) =
      explicitCup11 (AbsoluteGaloisGroup F) (trivialF2 (AbsoluteGaloisGroup F)).V
        (trivialF2 (AbsoluteGaloisGroup F)).V (trivialF2 (AbsoluteGaloisGroup F)).V
        (trivialF2Pairing (AbsoluteGaloisGroup F)) continuous_of_discreteTopology
        (trivialF2Pairing_smul_smul (AbsoluteGaloisGroup F))
        (projTowerModTwoLeg F a) (projTowerModTwoLeg F b) :=
    (congrArg _ heval1).trans ((explicitCoeff2Equiv_apply (AbsoluteGaloisGroup F)
      (KummerTensorSquare F 2) (kummerTensorSquareTwoEquivTrivialF2 F)
      continuous_of_discreteTopology continuous_of_discreteTopology
      (projTower_ktsTwoEquivTrivialF2_smul F) _).trans
      ((explicitCup11_naturality_discrete (AbsoluteGaloisGroup F) (KummerCoeff F 2)
        (KummerCoeff F 2) (KummerTensorSquare F 2) (trivialF2 (AbsoluteGaloisGroup F)).V
        (trivialF2 (AbsoluteGaloisGroup F)).V (trivialF2 (AbsoluteGaloisGroup F)).V
        (KummerTensorSquare.pairing F 2) (fun g x y ↦ KummerTensorSquare.pairing_smul g x y)
        (trivialF2Pairing (AbsoluteGaloisGroup F))
        (trivialF2Pairing_smul_smul (AbsoluteGaloisGroup F))
        { (kummerCoeffEquiv F).toAddMonoidHom with map_smul' := kummerCoeffEquiv_equivariant F }
        { (kummerCoeffEquiv F).toAddMonoidHom with map_smul' := kummerCoeffEquiv_equivariant F }
        { (kummerTensorSquareTwoEquivTrivialF2 F).toAddMonoidHom with
          map_smul' := projTower_ktsTwoEquivTrivialF2_smul F }
        (projTower_ktsTwoEquivTrivialF2_pairing F) _ _).trans
      (congrArg₂ (fun x y ↦ explicitCup11 (AbsoluteGaloisGroup F)
          (trivialF2 (AbsoluteGaloisGroup F)).V (trivialF2 (AbsoluteGaloisGroup F)).V
          (trivialF2 (AbsoluteGaloisGroup F)).V (trivialF2Pairing (AbsoluteGaloisGroup F))
          continuous_of_discreteTopology (trivialF2Pairing_smul_smul (AbsoluteGaloisGroup F)) x y)
        (explicitCoeff1Equiv_apply (AbsoluteGaloisGroup F) (KummerCoeff F 2) (kummerCoeffEquiv F)
          continuous_of_discreteTopology continuous_of_discreteTopology
          (kummerCoeffEquiv_equivariant F) _).symm
        (explicitCoeff1Equiv_apply (AbsoluteGaloisGroup F) (KummerCoeff F 2) (kummerCoeffEquiv F)
          continuous_of_discreteTopology continuous_of_discreteTopology
          (kummerCoeffEquiv_equivariant F) _).symm)))
  exact (AddEquiv.map_eq_zero_iff _).symm.trans ((projTower_eq_zero_iff_of_eq hcupEq).trans
    (projTower_cup_explicitH1_eq_zero_iff F a b (projTowerModTwoLeg F a) (projTowerModTwoLeg F b)
      (projTower_kummerClass_explicitH1 F a) (projTower_kummerClass_explicitH1 F b)))

private theorem projTower_eval_one_neg_one_ne_zero_of_ordered (F : Type u) [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] :
    ProjectiveH2Tower.eval 1
      (tatePadicSymbolHom F 2 two_ne_zero.isUnit (.ofMul (-1 : Fˣ)) (.ofMul (-1 : Fˣ))) ≠ 0 := by
  let _inv2 : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  intro hzero
  obtain ⟨x, y, hxy⟩ := (eval_one_tatePadicSymbolHom_eq_zero_iff F (-1 : Fˣ) (-1 : Fˣ)).1 hzero
  simp only [Units.val_neg, Units.val_one] at hxy
  linarith [sq_nonneg x, sq_nonneg y]

/-- **Concrete $0$-axiom witness over $\mathbb{Q}$**: `ProjectiveH2Tower.eval 1` at `(-1, -1)` is
nonzero in `H²(G_ℚ, KummerTensorSquare ℚ 2)`. -/
theorem eval_one_tatePadicSymbolHom_rat_neg_one_ne_zero :
    ProjectiveH2Tower.eval 1
      (tatePadicSymbolHom ℚ 2 two_ne_zero.isUnit (.ofMul (-1 : ℚˣ)) (.ofMul (-1 : ℚˣ))) ≠ 0 :=
  projTower_eval_one_neg_one_ne_zero_of_ordered ℚ

/-- **Non-triviality of `TateTwistedH2Tower ℚ 2`**: `(-1, -1)_{ℚ,2} ≠ 0`. -/
theorem tatePadicSymbolHom_rat_neg_one_ne_zero :
    tatePadicSymbolHom ℚ 2 two_ne_zero.isUnit (.ofMul (-1 : ℚˣ)) (.ofMul (-1 : ℚˣ)) ≠ 0 :=
  fun h0 ↦ eval_one_tatePadicSymbolHom_rat_neg_one_ne_zero (h0 ▸ map_zero _)

/-- **Concrete $0$-axiom witness over $\mathbb{R}$**: `ProjectiveH2Tower.eval 1` at `(-1, -1)` is
nonzero in `H²(G_ℝ, KummerTensorSquare ℝ 2)`. -/
theorem eval_one_tatePadicSymbolHom_real_neg_one_ne_zero :
    ProjectiveH2Tower.eval 1
      (tatePadicSymbolHom ℝ 2 two_ne_zero.isUnit (.ofMul (-1 : ℝˣ)) (.ofMul (-1 : ℝˣ))) ≠ 0 :=
  projTower_eval_one_neg_one_ne_zero_of_ordered ℝ

/-- **Non-triviality of `TateTwistedH2Tower ℝ 2`**: `(-1, -1)_{ℝ,2} ≠ 0`. -/
theorem tatePadicSymbolHom_real_neg_one_ne_zero :
    tatePadicSymbolHom ℝ 2 two_ne_zero.isUnit (.ofMul (-1 : ℝˣ)) (.ofMul (-1 : ℝˣ)) ≠ 0 :=
  fun h0 ↦ eval_one_tatePadicSymbolHom_real_neg_one_ne_zero (h0 ▸ map_zero _)
end DyadicWitnesses

/-! ### Characteristic-$\ell$ collapse: indispensability of $\mathrm{char}(F) \neq \ell$ -/

section CharacteristicPCollapse

/-- **Characteristic-$\ell$ collapse of $\mu_{\ell^n}$**: over any field `F` of prime
characteristic `ℓ`, `KummerCoeff F (ℓ ^ n)` is `Subsingleton` at every level `n : ℕ`. -/
theorem subsingleton_kummerCoeff_prime_pow_of_charP (F : Type u) [Field F] (ℓ : ℕ)
    [Fact (Nat.Prime ℓ)] [CharP F ℓ] (n : ℕ) : Subsingleton (KummerCoeff F (ℓ ^ n)) := by
  have _hchar : CharP (SeparableClosure F) ℓ :=
    charP_of_injective_algebraMap (algebraMap F (SeparableClosure F)).injective ℓ
  have _hexp : ExpChar (SeparableClosure F) ℓ := ExpChar.prime Fact.out
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  have hz : (z.toMul : (SeparableClosure F)ˣ) ∈
      rootsOfUnity (ℓ ^ n * 1) (SeparableClosure F) := by simp
  rw [mem_rootsOfUnity_prime_pow_mul_iff (SeparableClosure F) ℓ n 1, rootsOfUnity_one,
    Subgroup.mem_bot] at hz
  exact Additive.toMul.injective (Subtype.ext hz)

/-- In characteristic `ℓ`, `KummerTensorSquare F (ℓ ^ n)` is `Subsingleton` at every level `n`. -/
theorem subsingleton_kummerTensorSquare_prime_pow_of_charP (F : Type u) [Field F] (ℓ : ℕ)
    [Fact (Nat.Prime ℓ)] [CharP F ℓ] (n : ℕ) : Subsingleton (KummerTensorSquare F (ℓ ^ n)) := by
  have hsub := subsingleton_kummerCoeff_prime_pow_of_charP F ℓ n
  refine subsingleton_of_forall_eq 0 fun ⟨w⟩ ↦ KummerTensorSquare.ext ?_
  exact TensorProduct.inductionOn (motive := fun t ↦ t = 0) w
    (fun x _ ↦ by rw [hsub.elim x 0, TensorProduct.zero_tmul])
    (fun _ _ ih₁ ih₂ ↦ by rw [ih₁, ih₂, add_zero])

/-- **Characteristic-$\ell$ collapse of `ProjectiveH2Tower`** when every level is `Subsingleton`. -/
theorem subsingleton_projectiveH2Tower_of_subsingleton_levels
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] {ℓ : ℕ} {P : ℕ → Type v}
    [∀ n, AddCommGroup (P n)] [∀ n, TopologicalSpace (P n)] [∀ n, DiscreteTopology (P n)]
    [∀ n, DistribMulAction G (P n)] [∀ n, ContinuousSMul G (P n)]
    (π : ∀ n : ℕ, P (n + 1) →+[G] P n) (hsub : ∀ n : ℕ, Subsingleton (P n)) :
    Subsingleton (ProjectiveH2Tower G ℓ P π) := by
  refine subsingleton_of_forall_eq 0 fun s ↦ ProjectiveH2Tower.eq_zero_iff_forall_eval_eq_zero.2
    fun n ↦ ?_
  have _hP : Subsingleton (P n) := hsub n
  exact Subsingleton.elim _ _

/-- Over `ZMod ℓ`, Tate's twisted `H²` tower collapses identically to `0`, proving that Tate's
invertibility hypothesis `IsUnit (ℓ : F)` is indispensable. -/
theorem tateTwistedH2Tower_zmod_eq_zero (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (s : TateTwistedH2Tower (ZMod ℓ) ℓ) : s = 0 :=
  (subsingleton_projectiveH2Tower_of_subsingleton_levels _
    (subsingleton_kummerTensorSquare_prime_pow_of_charP (ZMod ℓ) ℓ)).elim s 0
end CharacteristicPCollapse
end CanonicalTwistedTowerAndWitnesses
end PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol
