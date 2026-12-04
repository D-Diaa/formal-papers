/-
Prime-to-ℓ Galois Restriction-Corestriction Descent and Tate–Soulé Transfer Squares.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Real
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.CoprimeDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Finiteness

/-!
# Prime-to-$\ell$ Galois Restriction-Corestriction Descent and Tate–Soulé Transfer Squares

Let $G$ be a topological or profinite group, $U \le G$ an open subgroup of finite index
$d = [G : U]$, and $M$ a continuous or discrete $G$-module annihilated by an integer $e$ coprime
to $d$. In Tate's continuous $K_2$ Galois symbol theorem and Soulé's étale $K$-theory Chern
character surjectivity at odd primes $\ell \ne 2$, passing from a base field $F$ to the cyclotomic
extension $E = F(\mu_\ell)$ trivializes the Galois action on $\mu_\ell$ at the cost of an extension
of degree $d = [F(\mu_\ell) : F] \mid \ell - 1$, which is coprime to $\ell^n$ for all $n \ge 0$ and
invertible in $\mathbb{Z}_\ell$. Descending cohomological vanishing, finiteness, injectivity,
finite-kernel bounds, and Chern-map surjectivity from $E$ back to $F$ rests on the
restriction-corestriction identity $\mathrm{cor} \circ \mathrm{res} = [G : U] \cdot \mathrm{id}$.

This module develops four interconnected pillars inside
`EtaleCohomology.SouleChernSurjectivity`:

1. **Degree-2 (`H2`) and all-degree (`continuousCohomology q`) coprime splitting and finiteness**:
   we establish naturality of `explicitH2AddEquivContinuousCohomology` with respect to subgroup
   restriction (`explicitH2AddEquivContinuousCohomology_res`), deduce the profinite degree-$2$
   relation `explicitCor2_explicitRes2_eq_index_nsmul` from `AllDegrees.corestriction_res`, build
   the explicit modular retraction `explicitCor2Retraction` via `ZMod.unitOfCoprime`, and prove
   injectivity of `explicitRes2` (`explicitRes2_injective_of_coprime`), surjectivity of
   `explicitCor2` (`explicitCor2_surjective_of_coprime`), the direct-sum decomposition
   `explicitH2CoprimeDecomposition` ($H^2(U, M) \simeq_+ H^2(G, M) \times \ker(\mathrm{cor})$),
   and finiteness and cardinality divisibility transfer (`finite_H2_of_coprime_open`,
   `natCard_H2_dvd_of_coprime_open`, `natCard_H2_le_of_coprime_open`), alongside all-degree
   counterparts (`continuousCohomologyCorRetraction`,
   `continuousCohomology_res_injective_of_coprime`,
   `continuousCohomology_cor_surjective_of_coprime`,
   `continuousCohomologyCoprimeDecomposition`, and
   `finite_continuousCohomology_of_coprime_open`).
2. **Tate–Soulé commutative transfer squares**: we formalize covariant (`TateSouleTransferSquare`)
   and bivariant (`BivariantTateSouleTransferSquare`) transfer diagrams between comparison maps
   $h_F : A_F \to_+ B_F$ and $h_E : A_E \to_+ B_E$, establishing **Soulé surjectivity descent**
   both for $e$-torsion targets with $\gcd(d, e) = 1$ and for $\mathbb{Z}_\ell$-module targets with
   $d \in \mathbb{Z}_\ell^\times$ (requiring no torsion structure on $A_F, A_E$), together with
   **Tate injectivity, retraction, bijectivity, and finite-kernel descent**
   ($|\ker h_F| \mid |\ker h_E|$ and $|\ker h_F| \le |\ker h_E|$).
3. **Odd-prime cyclotomic degree coprimality**: for any prime $\ell$ and $d \mid \ell - 1$ (and for
   quadratic extensions $d = 2$ at odd primes $\ell \ne 2$), we prove `Nat.Coprime d (ℓ ^ n)` for
   all $n \in \mathbb{N}$ and `IsUnit (d : ℤ_[ℓ])`. For any cyclotomic field extension
   `IsCyclotomicExtension {ℓ} F E`, we prove `Module.finrank F E ∣ ℓ - 1`, coprimality to $\ell^n$,
   invertibility in $\mathbb{Z}_\ell$, and coprime Galois cohomology descent along
   `TauCeti.galoisSubgroup F E σ`.
4. **Unconditional concrete witnesses and the $\ell = 2$ sharpness counterexample**: we prove
   `H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 3)` and
   `H2 (Multiplicative (ZMod 6)) (ZMod (5 ^ n))` are subsingletons via coprime descent from `⊥`,
   instantiate a non-vanishing `BivariantTateSouleTransferSquare` over `ZMod 3`, and prove at
   $\ell = 2$ that `H2 (⊥ : Subgroup (AbsoluteGaloisGroup ℝ)) (KummerCoeff ℝ 2)` vanishes while
   `H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)` is nontrivial via $(-1) \smile (-1) \ne 0$, so
   `explicitRes2` is not injective and `explicitCor2` is not surjective when coprimality fails.

## Main declarations

- `EtaleCohomology.SouleChernSurjectivity.coprimeModularInverse`,
  `EtaleCohomology.SouleChernSurjectivity.coprimeSplittingEquiv`: canonical modular inverse via
  `ZMod.unitOfCoprime` and abstract additive retraction direct-sum decomposition.
- `EtaleCohomology.SouleChernSurjectivity.explicitH2AddEquivContinuousCohomology_res`,
  `EtaleCohomology.SouleChernSurjectivity.explicitCor2_explicitRes2_eq_index_nsmul`: comparison of
  explicit and derived degree-$2$ restriction and corestriction.
- `EtaleCohomology.SouleChernSurjectivity.explicitCor2Retraction`,
  `EtaleCohomology.SouleChernSurjectivity.explicitRes2_injective_of_coprime`,
  `EtaleCohomology.SouleChernSurjectivity.explicitCor2_surjective_of_coprime`,
  `EtaleCohomology.SouleChernSurjectivity.explicitH2CoprimeDecomposition`,
  `EtaleCohomology.SouleChernSurjectivity.finite_H2_of_coprime_open`: degree-$2$ coprime retraction,
  injectivity, surjectivity, direct-sum splitting, and finiteness transfer.
- `EtaleCohomology.SouleChernSurjectivity.continuousCohomologyCorRetraction`,
  `EtaleCohomology.SouleChernSurjectivity.continuousCohomology_res_injective_of_coprime`,
  `EtaleCohomology.SouleChernSurjectivity.continuousCohomology_cor_surjective_of_coprime`,
  `EtaleCohomology.SouleChernSurjectivity.continuousCohomologyCoprimeDecomposition`,
  `EtaleCohomology.SouleChernSurjectivity.finite_continuousCohomology_of_coprime_open`: arbitrary
  degree-$q$ coprime retraction, splitting, and finiteness transfer.
- `EtaleCohomology.SouleChernSurjectivity.TateSouleTransferSquare`,
  `EtaleCohomology.SouleChernSurjectivity.BivariantTateSouleTransferSquare`: covariant and bivariant
  Tate–Soulé transfer squares with surjectivity, injectivity, retraction, and finite-kernel descent.
- `EtaleCohomology.SouleChernSurjectivity.coprime_pow_of_dvd_pred_prime`,
  `EtaleCohomology.SouleChernSurjectivity.isUnit_padicInt_of_dvd_pred_prime`,
  `EtaleCohomology.SouleChernSurjectivity.cyclotomic_finrank_dvd_sub_one`,
  `EtaleCohomology.SouleChernSurjectivity.cyclotomic_finrank_coprime_pow`,
  `EtaleCohomology.SouleChernSurjectivity.cyclotomic_explicitRes2_injective`: odd-prime and
  cyclotomic degree coprimality and Galois descent.
- `EtaleCohomology.SouleChernSurjectivity.subsingleton_H2_real_kummerCoeff_three`,
  `EtaleCohomology.SouleChernSurjectivity.not_injective_explicitRes2_real_kummerCoeff_two`,
  `EtaleCohomology.SouleChernSurjectivity.not_surjective_explicitCor2_real_kummerCoeff_two`:
  unconditional odd-prime real Galois vanishing and $\ell = 2$ sharpness counterexample.

## Source correspondence

- Literature: J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36**
  (1976), 257–274, C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie
  étale*, Invent. Math. **55** (1979), 251–295, and J. Neukirch, A. Schmidt, K. Wingberg,
  *Cohomology of Number Fields*, 2nd ed., Springer (2008), Ch. I, §5–§6.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity

open CategoryTheory TauCeti TauCeti.ContCohomology

universe u v u₁ u₂ u₃ u₄

/-! ### 1. Coprime Modular Inversion and Abstract Retraction Splitting -/

section ModularRetraction

/-- Canonical natural-number lift of the multiplicative inverse of `d` modulo `e` for coprime
natural numbers `d` and `e`, extracted from `(ZMod.unitOfCoprime d hcop)⁻¹`. -/
@[expose]
def coprimeModularInverse (d e : ℕ) (hcop : Nat.Coprime d e) : ℕ :=
  (((ZMod.unitOfCoprime d hcop)⁻¹ : (ZMod e)ˣ) : ZMod e).val

/-- Unfolding formula for `coprimeModularInverse` in terms of `ZMod.unitOfCoprime`. -/
theorem coprimeModularInverse_eq (d e : ℕ) (hcop : Nat.Coprime d e) :
    coprimeModularInverse d e hcop =
      (((ZMod.unitOfCoprime d hcop)⁻¹ : (ZMod e)ˣ) : ZMod e).val :=
  rfl

/-- At exponent `e = 0`, coprimality forces `d = 1` and `coprimeModularInverse` evaluates to `1`. -/
@[simp]
theorem coprimeModularInverse_zero_right (d : ℕ) (hcop : Nat.Coprime d 0) :
    coprimeModularInverse d 0 hcop = 1 := by
  obtain rfl : d = 1 := (Nat.coprime_zero_right d).mp hcop
  rfl

/-- Left modular inverse congruence `(coprimeModularInverse d e hcop) * d ≡ 1 [MOD e]`, valid for
every `e : ℕ` including `e = 0` and `e = 1`. -/
theorem coprimeModularInverse_mul_modEq_one (d e : ℕ) (hcop : Nat.Coprime d e) :
    coprimeModularInverse d e hcop * d ≡ 1 [MOD e] := by
  by_cases he0 : e = 0
  · subst he0
    obtain rfl : d = 1 := (Nat.coprime_zero_right d).mp hcop
    rfl
  · have : NeZero e := ⟨he0⟩
    rw [← ZMod.natCast_eq_natCast_iff, coprimeModularInverse_eq, Nat.cast_mul,
      ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime d hcop, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Nat.cast_one]

/-- Right modular inverse congruence `d * (coprimeModularInverse d e hcop) ≡ 1 [MOD e]`. -/
theorem mul_coprimeModularInverse_modEq_one (d e : ℕ) (hcop : Nat.Coprime d e) :
    d * coprimeModularInverse d e hcop ≡ 1 [MOD e] := by
  rw [mul_comm]
  exact coprimeModularInverse_mul_modEq_one d e hcop

private lemma coprimeDescent_mod_nsmul_eq {A : Type*} [AddMonoid A] {e : ℕ}
    (he : ∀ x : A, e • x = 0) (a : ℕ) (x : A) :
    (a % e) • x = a • x := by
  conv_rhs => rw [← Nat.div_add_mod a e]
  rw [add_nsmul, mul_nsmul, he x, smul_zero, zero_add]

/-- On any additive monoid killed by `e`, scalar multiplication by `coprimeModularInverse d e hcop`
cancels scalar multiplication by `d` on the left. -/
theorem coprimeModularInverse_nsmul_cancel {A : Type*} [AddMonoid A] {d e : ℕ}
    (he : ∀ x : A, e • x = 0) (hcop : Nat.Coprime d e) (x : A) :
    coprimeModularInverse d e hcop • (d • x) = x := by
  rw [← mul_nsmul, ← coprimeDescent_mod_nsmul_eq he]
  have hmod : (d * coprimeModularInverse d e hcop) % e = 1 % e :=
    mul_coprimeModularInverse_modEq_one d e hcop
  rw [hmod, coprimeDescent_mod_nsmul_eq he, one_nsmul]

/-- On any additive monoid killed by `e`, scalar multiplication by `d` cancels scalar
multiplication by `coprimeModularInverse d e hcop`. -/
theorem nsmul_coprimeModularInverse_cancel {A : Type*} [AddMonoid A] {d e : ℕ}
    (he : ∀ x : A, e • x = 0) (hcop : Nat.Coprime d e) (x : A) :
    d • (coprimeModularInverse d e hcop • x) = x := by
  rw [← mul_nsmul, mul_comm, mul_nsmul]
  exact coprimeModularInverse_nsmul_cancel he hcop x

/-- Direct-sum decomposition `B ≃+ A × ker p` induced by homomorphisms `i : A →+ B` and `p : B →+ A`
satisfying `p (i x) = d • x` on an `e`-torsion group `A` with `Nat.Coprime d e`. -/
@[expose]
def coprimeSplittingEquiv {A : Type*} {B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (p : B →+ A) {d e : ℕ} (hp : ∀ x : A, p (i x) = d • x)
    (he : ∀ x : A, e • x = 0) (hcop : Nat.Coprime d e) :
    B ≃+ A × AddMonoidHom.ker p where
  toFun y :=
    (coprimeModularInverse d e hcop • p y,
      ⟨y - i (coprimeModularInverse d e hcop • p y), by
        rw [AddMonoidHom.mem_ker, map_sub, hp,
          nsmul_coprimeModularInverse_cancel he hcop (p y), sub_self]⟩)
  invFun q := i q.1 + q.2.1
  left_inv y := by
    simp only [add_sub_cancel]
  right_inv := by
    rintro ⟨x, z, hz⟩
    have hfst : coprimeModularInverse d e hcop • p (i x + z) = x := by
      rw [map_add, hp x, AddMonoidHom.mem_ker.mp hz, add_zero]
      exact coprimeModularInverse_nsmul_cancel he hcop x
    refine Prod.ext hfst (Subtype.ext ?_)
    dsimp only
    rw [hfst, add_sub_cancel_left]
  map_add' y₁ y₂ := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [Prod.fst_add, map_add, smul_add]
    · simp only [Prod.snd_add, AddSubgroup.coe_add, map_add, smul_add]
      abel

@[simp]
theorem coprimeSplittingEquiv_fst {A : Type*} {B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (p : B →+ A) {d e : ℕ} (hp : ∀ x : A, p (i x) = d • x)
    (he : ∀ x : A, e • x = 0) (hcop : Nat.Coprime d e) (y : B) :
    (coprimeSplittingEquiv i p hp he hcop y).1 = coprimeModularInverse d e hcop • p y :=
  rfl

@[simp]
theorem coe_coprimeSplittingEquiv_snd {A : Type*} {B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (p : B →+ A) {d e : ℕ} (hp : ∀ x : A, p (i x) = d • x)
    (he : ∀ x : A, e • x = 0) (hcop : Nat.Coprime d e) (y : B) :
    ((coprimeSplittingEquiv i p hp he hcop y).2 : B) =
      y - i (coprimeModularInverse d e hcop • p y) :=
  rfl

@[simp]
theorem coprimeSplittingEquiv_symm_apply {A : Type*} {B : Type*}
    [AddCommGroup A] [AddCommGroup B] (i : A →+ B) (p : B →+ A) {d e : ℕ}
    (hp : ∀ x : A, p (i x) = d • x) (he : ∀ x : A, e • x = 0)
    (hcop : Nat.Coprime d e) (q : A × AddMonoidHom.ker p) :
    (coprimeSplittingEquiv i p hp he hcop).symm q = i q.1 + q.2.1 :=
  rfl

private lemma coprimeDescent_natCard_dvd_of_splitting {A : Type*} {B : Type*}
    [AddCommGroup A] [AddCommGroup B] (i : A →+ B) (p : B →+ A) {d e : ℕ}
    (hp : ∀ x : A, p (i x) = d • x) (he : ∀ x : A, e • x = 0)
    (hcop : Nat.Coprime d e) :
    Nat.card A ∣ Nat.card B := by
  rw [Nat.card_congr (coprimeSplittingEquiv i p hp he hcop).toEquiv, Nat.card_prod]
  exact dvd_mul_right (Nat.card A) _

end ModularRetraction

/-! ### 2. Degree-2 (`H2`) & All-Degree (`continuousCohomology q`) Coprime Galois Descent -/

section ComparisonBridge

/-- The degree-two explicit-to-canonical cohomology comparison commutes with subgroup restriction
to any open subgroup `U` of a locally compact topological group `G`. -/
theorem explicitH2AddEquivContinuousCohomology_res
    {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (x : H2 G M) :
    have : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
    TauCeti.ContinuousCohomology.res U (ofDiscreteModule ℤ G M) 2
        (explicitH2AddEquivContinuousCohomology G M x) =
      explicitH2AddEquivContinuousCohomology U M (explicitRes2 G M U x) := by
  have : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
  have hpair : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype U : U →* G)
      (AddMonoidHom.id M).toIntLinearMap (fun _ _ ↦ rfl) =
      𝟙 (TopRep.res (U.subtype : U →* G) (ofDiscreteModule ℤ G M)) :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  rw [TauCeti.ContinuousCohomology.res_def, explicitRes2_eq_explicitMap2, ← hpair]
  exact explicitH2AddEquivContinuousCohomology_map G M U M
    (ContinuousMonoidHom.subgroupSubtype U) (AddMonoidHom.id M) (fun _ _ ↦ rfl) x

/-- **Profinite degree-two restriction-corestriction formula via derived corestriction**: for a
profinite group `G`, an open finite-index subgroup `U`, and a discrete continuous `G`-module `M`,
`explicitCor2 G M U hU (explicitRes2 G M U x) = U.index • x`, deduced by transporting
`TauCeti.ContinuousCohomology.corestriction_res` across `explicitH2AddEquivContinuousCohomology`. -/
theorem explicitCor2_explicitRes2_eq_index_nsmul
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G)) (x : H2 G M) :
    explicitCor2 G M U hU (explicitRes2 G M U x) = U.index • x := by
  have : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
  apply (explicitH2AddEquivContinuousCohomology G M).injective
  rw [← TauCeti.ContinuousCohomology.explicitH2AddEquivContinuousCohomology_corestriction U M hU,
    ← explicitH2AddEquivContinuousCohomology_res U hU x,
    TauCeti.ContinuousCohomology.corestriction_res U M hU 2, map_nsmul]

end ComparisonBridge

section ExplicitDegreeTwo

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (U : Subgroup G) {e : ℕ}

variable (G M) in
/-- Explicit left-inverse retraction `H2 U M →+ H2 G M` for an open finite-index subgroup `U`
whose index `[G : U]` is coprime to `e`, defined by scaling `explicitCor2 G M U hU` by
`((ZMod.unitOfCoprime U.index hcop)⁻¹ : (ZMod e)ˣ).val`. -/
@[expose]
noncomputable def explicitCor2Retraction [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (hcop : Nat.Coprime U.index e) :
    H2 U M →+ H2 G M :=
  coprimeModularInverse U.index e hcop • explicitCor2 G M U hU

@[simp]
theorem explicitCor2Retraction_apply [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (hcop : Nat.Coprime U.index e) (y : H2 U M) :
    explicitCor2Retraction G M U hU hcop y =
      (((ZMod.unitOfCoprime U.index hcop)⁻¹ : (ZMod e)ˣ) : ZMod e).val •
        explicitCor2 G M U hU y :=
  rfl

/-- **`explicitCor2Retraction` is a left inverse to `explicitRes2`** when `e` annihilates `M` and
`Nat.Coprime U.index e`. -/
theorem explicitCor2Retraction_explicitRes2 [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) (x : H2 G M) :
    explicitCor2Retraction G M U hU hcop (explicitRes2 G M U x) = x := by
  rw [explicitCor2Retraction_apply, explicitCor2_comp_res2, ← coprimeModularInverse_eq]
  exact coprimeModularInverse_nsmul_cancel (nsmul_H2_eq_zero he) hcop x

/-- Homomorphism-level retraction identity `explicitCor2Retraction ∘ explicitRes2 = id`. -/
theorem explicitCor2Retraction_comp_explicitRes2 [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    (explicitCor2Retraction G M U hU hcop).comp (explicitRes2 G M U) =
      AddMonoidHom.id (H2 G M) := by
  ext x
  exact explicitCor2Retraction_explicitRes2 U hU he hcop x

/-- Scaling `explicitCor2` by the coprime modular inverse preserves its kernel. -/
theorem ker_explicitCor2Retraction_eq_ker_explicitCor2 [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    AddMonoidHom.ker (explicitCor2Retraction G M U hU hcop) =
      AddMonoidHom.ker (explicitCor2 G M U hU) := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  constructor
  · intro hy
    have hmul : U.index • explicitCor2Retraction G M U hU hcop y = 0 := by
      rw [hy, smul_zero]
    have hcan : U.index • explicitCor2Retraction G M U hU hcop y = explicitCor2 G M U hU y :=
      nsmul_coprimeModularInverse_cancel (nsmul_H2_eq_zero he) hcop (explicitCor2 G M U hU y)
    exact hcan.symm.trans hmul
  · intro hy
    rw [explicitCor2Retraction_apply, hy, smul_zero]

/-- The composite `explicitRes2 ∘ explicitCor2Retraction` is an idempotent endomorphism of
`H2 U M`. -/
theorem explicitRes2_explicitCor2Retraction_idempotent [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) (y : H2 U M) :
    explicitRes2 G M U
        (explicitCor2Retraction G M U hU hcop
          (explicitRes2 G M U (explicitCor2Retraction G M U hU hcop y))) =
      explicitRes2 G M U (explicitCor2Retraction G M U hU hcop y) := by
  rw [explicitCor2Retraction_explicitRes2 U hU he hcop]

/-- **Degree-two coprime restriction injectivity**: if `U` is an open finite-index subgroup of `G`
and `M` is killed by an integer `e` coprime to `[G : U]`, then `explicitRes2 G M U` is injective. -/
theorem explicitRes2_injective_of_coprime [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    Function.Injective (explicitRes2 G M U) :=
  Function.LeftInverse.injective (explicitCor2Retraction_explicitRes2 U hU he hcop)

/-- **Degree-two coprime corestriction surjectivity**: if `U` is an open finite-index subgroup of
`G` and `M` is killed by an integer `e` coprime to `[G : U]`, then `explicitCor2 G M U hU` is
surjective. -/
theorem explicitCor2_surjective_of_coprime [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    Function.Surjective (explicitCor2 G M U hU) := by
  intro x
  refine ⟨explicitRes2 G M U (coprimeModularInverse U.index e hcop • x), ?_⟩
  rw [explicitCor2_comp_res2]
  exact nsmul_coprimeModularInverse_cancel (nsmul_H2_eq_zero he) hcop x

/-- **Direct-sum splitting of `H2 U M` under coprime index**: via the idempotent projection
`explicitRes2 ∘ explicitCor2Retraction`, `H2 U M` decomposes as the internal direct sum of
`H2 G M` and `ker (explicitCor2 G M U hU)`. -/
@[expose]
noncomputable def explicitH2CoprimeDecomposition [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    H2 U M ≃+ H2 G M × AddMonoidHom.ker (explicitCor2 G M U hU) :=
  coprimeSplittingEquiv (explicitRes2 G M U) (explicitCor2 G M U hU)
    (explicitCor2_comp_res2 G M U hU) (nsmul_H2_eq_zero he) hcop

@[simp]
theorem explicitH2CoprimeDecomposition_fst [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) (y : H2 U M) :
    (explicitH2CoprimeDecomposition U hU he hcop y).1 =
      explicitCor2Retraction G M U hU hcop y := by
  rw [explicitH2CoprimeDecomposition, coprimeSplittingEquiv_fst]
  rfl

@[simp]
theorem coe_explicitH2CoprimeDecomposition_snd [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) (y : H2 U M) :
    ((explicitH2CoprimeDecomposition U hU he hcop y).2 : H2 U M) =
      y - explicitRes2 G M U (explicitCor2Retraction G M U hU hcop y) := by
  rw [explicitH2CoprimeDecomposition, coe_coprimeSplittingEquiv_snd]
  rfl

@[simp]
theorem explicitH2CoprimeDecomposition_symm_apply [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e)
    (q : H2 G M × AddMonoidHom.ker (explicitCor2 G M U hU)) :
    (explicitH2CoprimeDecomposition U hU he hcop).symm q =
      explicitRes2 G M U q.1 + q.2.1 := by
  rw [explicitH2CoprimeDecomposition, coprimeSplittingEquiv_symm_apply]

/-- **Finiteness descent for `H2`**: if `U` is open of finite index coprime to an exponent `e` of
`M` and `H2 U M` is finite, then `H2 G M` is finite. -/
theorem finite_H2_of_coprime_open [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) [Finite (H2 U M)] :
    Finite (H2 G M) :=
  Finite.of_injective (explicitRes2 G M U) (explicitRes2_injective_of_coprime U hU he hcop)

/-- **Cardinality divisibility for `H2`** under coprime open restriction: `#H²(G, M) ∣ #H²(U, M)`.
-/
theorem natCard_H2_dvd_of_coprime_open [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    Nat.card (H2 G M) ∣ Nat.card (H2 U M) :=
  coprimeDescent_natCard_dvd_of_splitting (explicitRes2 G M U) (explicitCor2 G M U hU)
    (explicitCor2_comp_res2 G M U hU) (nsmul_H2_eq_zero he) hcop

/-- **Cardinality bound for `H2`** under coprime open restriction when `H2 U M` is finite:
`Nat.card (H2 G M) ≤ Nat.card (H2 U M)`. -/
theorem natCard_H2_le_of_coprime_open [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) [Finite (H2 U M)] :
    Nat.card (H2 G M) ≤ Nat.card (H2 U M) :=
  Nat.le_of_dvd Nat.card_pos (natCard_H2_dvd_of_coprime_open U hU he hcop)

end ExplicitDegreeTwo

section AllDegreesCohomology

/-- **Exponent inheritance in every degree `q`**: if `e` kills a discrete `G`-module `M`, then `e`
kills `continuousCohomology q (ofDiscreteModule ℤ G M)` for every `q : ℕ`. -/
theorem nsmul_continuousCohomology_eq_zero
    {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] {e : ℕ}
    (he : ∀ y : M, e • y = 0) (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ G M)) :
    e • x = 0 := by
  have hmod : e • 𝟙 (ofDiscreteModule ℤ G M) = 0 :=
    TopRep.hom_ext (DFunLike.ext _ _ fun (m : M) ↦ he m)
  have hcohom : e • 𝟙 (continuousCohomology q (ofDiscreteModule ℤ G M)) = 0 := by
    have hmap :=
      (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ G q).map_nsmul
        (f := 𝟙 (ofDiscreteModule ℤ G M)) (n := e)
    have hzero :=
      (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ G q).map_zero
        (ofDiscreteModule ℤ G M) (ofDiscreteModule ℤ G M)
    rw [hmod, hzero, TauCeti.ContinuousCohomology.continuousCohomologyFunctor_map,
      TauCeti.ContinuousCohomology.coeffMap_id] at hmap
    exact hmap.symm
  exact ConcreteCategory.congr_hom hcohom x

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U : Subgroup G) (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Canonical restriction in degree `q` viewed as an additive homomorphism into
`continuousCohomology q (ofDiscreteModule ℤ U M)`. -/
@[expose]
noncomputable def continuousCohomologyResHom (q : ℕ) :
    continuousCohomology q (ofDiscreteModule ℤ G M) →+
      continuousCohomology q (ofDiscreteModule ℤ U M) :=
  (TauCeti.ContinuousCohomology.res U (ofDiscreteModule ℤ G M) q).hom.toLinearMap.toAddMonoidHom

/-- Canonical corestriction in degree `q` viewed as an additive homomorphism out of
`continuousCohomology q (ofDiscreteModule ℤ U M)`. -/
@[expose]
noncomputable def continuousCohomologyCorHom [U.FiniteIndex] (hU : IsOpen (U : Set G)) (q : ℕ) :
    continuousCohomology q (ofDiscreteModule ℤ U M) →+
      continuousCohomology q (ofDiscreteModule ℤ G M) :=
  (TauCeti.ContinuousCohomology.corestriction U M hU q).hom.toLinearMap.toAddMonoidHom

/-- Restriction-corestriction formula written in terms of `continuousCohomologyResHom` and
`continuousCohomologyCorHom`. -/
theorem continuousCohomologyCorHom_resHom [U.FiniteIndex] (hU : IsOpen (U : Set G)) (q : ℕ)
    (x : continuousCohomology q (ofDiscreteModule ℤ G M)) :
    continuousCohomologyCorHom U M hU q (continuousCohomologyResHom U M q x) = U.index • x :=
  TauCeti.ContinuousCohomology.corestriction_res U M hU q x

/-- Explicit all-degree left-inverse retraction homomorphism on canonical continuous cohomology,
scaling `TauCeti.ContinuousCohomology.corestriction U M hU q` by the modular inverse of `[G : U]`
modulo `e`. -/
@[expose]
noncomputable def continuousCohomologyCorRetraction [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (q : ℕ) {e : ℕ} (hcop : Nat.Coprime U.index e) :
    continuousCohomology q (ofDiscreteModule ℤ U M) →+
      continuousCohomology q (ofDiscreteModule ℤ G M) :=
  coprimeModularInverse U.index e hcop • continuousCohomologyCorHom U M hU q

@[simp]
theorem continuousCohomologyCorRetraction_apply [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (q : ℕ) {e : ℕ} (hcop : Nat.Coprime U.index e)
    (y : continuousCohomology q (ofDiscreteModule ℤ U M)) :
    continuousCohomologyCorRetraction U M hU q hcop y =
      (((ZMod.unitOfCoprime U.index hcop)⁻¹ : (ZMod e)ˣ) : ZMod e).val •
        TauCeti.ContinuousCohomology.corestriction U M hU q y :=
  rfl

/-- All-degree left-inverse retraction identity `continuousCohomologyCorRetraction ∘ res = id`. -/
theorem continuousCohomologyCorRetraction_res [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (q : ℕ) {e : ℕ} (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e)
    (x : continuousCohomology q (ofDiscreteModule ℤ G M)) :
    continuousCohomologyCorRetraction U M hU q hcop
      (TauCeti.ContinuousCohomology.res U (ofDiscreteModule ℤ G M) q x) = x := by
  change coprimeModularInverse U.index e hcop •
    TauCeti.ContinuousCohomology.corestriction U M hU q
      (TauCeti.ContinuousCohomology.res U (ofDiscreteModule ℤ G M) q x) = x
  rw [TauCeti.ContinuousCohomology.corestriction_res U M hU q x]
  exact coprimeModularInverse_nsmul_cancel (nsmul_continuousCohomology_eq_zero he q) hcop x

/-- **All-degree coprime restriction injectivity**: for an open finite-index subgroup `U` of a
profinite group `G` and a discrete `G`-module `M` killed by `e` with `Nat.Coprime U.index e`,
restriction on `continuousCohomology q` is injective in every degree `q : ℕ`. -/
theorem continuousCohomology_res_injective_of_coprime [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (q : ℕ) {e : ℕ} (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    Function.Injective (TauCeti.ContinuousCohomology.res U (ofDiscreteModule ℤ G M) q) :=
  Function.LeftInverse.injective (continuousCohomologyCorRetraction_res U M hU q he hcop)

/-- **All-degree coprime corestriction surjectivity**: for an open finite-index subgroup `U` of a
profinite group `G` and a discrete `G`-module `M` killed by `e` with `Nat.Coprime U.index e`,
corestriction on `continuousCohomology q` is surjective in every degree `q : ℕ`. -/
theorem continuousCohomology_cor_surjective_of_coprime [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (q : ℕ) {e : ℕ} (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    Function.Surjective (TauCeti.ContinuousCohomology.corestriction U M hU q) := by
  intro x
  refine ⟨TauCeti.ContinuousCohomology.res U (ofDiscreteModule ℤ G M) q
    (coprimeModularInverse U.index e hcop • x), ?_⟩
  rw [TauCeti.ContinuousCohomology.corestriction_res U M hU q]
  exact nsmul_coprimeModularInverse_cancel (nsmul_continuousCohomology_eq_zero he q) hcop x

/-- **All-degree direct-sum splitting of `continuousCohomology q`** along an open subgroup of
index coprime to an exponent `e` of `M`. -/
@[expose]
noncomputable def continuousCohomologyCoprimeDecomposition [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (q : ℕ) {e : ℕ}
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    continuousCohomology q (ofDiscreteModule ℤ U M) ≃+
      continuousCohomology q (ofDiscreteModule ℤ G M) ×
        AddMonoidHom.ker (continuousCohomologyCorHom U M hU q) :=
  coprimeSplittingEquiv (continuousCohomologyResHom U M q) (continuousCohomologyCorHom U M hU q)
    (continuousCohomologyCorHom_resHom U M hU q)
    (nsmul_continuousCohomology_eq_zero he q) hcop

@[simp]
theorem continuousCohomologyCoprimeDecomposition_fst [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (q : ℕ) {e : ℕ}
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e)
    (y : continuousCohomology q (ofDiscreteModule ℤ U M)) :
    (continuousCohomologyCoprimeDecomposition U M hU q he hcop y).1 =
      continuousCohomologyCorRetraction U M hU q hcop y := by
  rw [continuousCohomologyCoprimeDecomposition, coprimeSplittingEquiv_fst]
  rfl

@[simp]
theorem continuousCohomologyCoprimeDecomposition_symm_apply [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (q : ℕ) {e : ℕ}
    (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e)
    (z : continuousCohomology q (ofDiscreteModule ℤ G M) ×
      AddMonoidHom.ker (continuousCohomologyCorHom U M hU q)) :
    (continuousCohomologyCoprimeDecomposition U M hU q he hcop).symm z =
      continuousCohomologyResHom U M q z.1 + z.2.1 := by
  rw [continuousCohomologyCoprimeDecomposition, coprimeSplittingEquiv_symm_apply]

/-- **All-degree finiteness descent along a coprime open subgroup**: if `U` is an open subgroup of
`G` with `Nat.Coprime U.index e` and `H^q(U, M)` is finite, then `H^q(G, M)` is finite (without
requiring `U` to be normal or to act trivially on `M`). -/
theorem finite_continuousCohomology_of_coprime_open (hU : IsOpen (U : Set G))
    (q : ℕ) {e : ℕ} (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e)
    [Finite (continuousCohomology q (ofDiscreteModule ℤ U M))] :
    Finite (continuousCohomology q (ofDiscreteModule ℤ G M)) := by
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Finite.of_injective (continuousCohomologyResHom U M q)
    (continuousCohomology_res_injective_of_coprime U M hU q he hcop)

/-- **All-degree cardinality divisibility** `#H^q(G, M) ∣ #H^q(U, M)` for an open subgroup of index
coprime to an exponent `e` of `M`. -/
theorem natCard_continuousCohomology_dvd_of_coprime_open (hU : IsOpen (U : Set G))
    (q : ℕ) {e : ℕ} (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e) :
    Nat.card (continuousCohomology q (ofDiscreteModule ℤ G M)) ∣
      Nat.card (continuousCohomology q (ofDiscreteModule ℤ U M)) := by
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact coprimeDescent_natCard_dvd_of_splitting (continuousCohomologyResHom U M q)
    (continuousCohomologyCorHom U M hU q)
    (continuousCohomologyCorHom_resHom U M hU q)
    (nsmul_continuousCohomology_eq_zero he q) hcop

/-- **All-degree cardinality bound** `#H^q(G, M) ≤ #H^q(U, M)` when `H^q(U, M)` is finite and
`Nat.Coprime U.index e`. -/
theorem natCard_continuousCohomology_le_of_coprime_open (hU : IsOpen (U : Set G))
    (q : ℕ) {e : ℕ} (he : ∀ y : M, e • y = 0) (hcop : Nat.Coprime U.index e)
    [Finite (continuousCohomology q (ofDiscreteModule ℤ U M))] :
    Nat.card (continuousCohomology q (ofDiscreteModule ℤ G M)) ≤
      Nat.card (continuousCohomology q (ofDiscreteModule ℤ U M)) :=
  Nat.le_of_dvd Nat.card_pos (natCard_continuousCohomology_dvd_of_coprime_open U M hU q he hcop)

end AllDegreesCohomology

/-! ### 3. Tate–Soulé Commutative Transfer Square & Surjectivity/Injectivity Descent -/

section TransferSquare

/-- **Covariant Tate–Soulé transfer square**: abelian groups `A_F, A_E, B_F, B_E` equipped with
base and extension comparison maps `baseMap : A_F →+ B_F` and `extMap : A_E →+ B_E`, a norm or
transfer map `transfer : A_E →+ A_F`, and cohomological corestriction/restriction maps
`cor : B_E →+ B_F`, `res : B_F →+ B_E` of degree `degree` satisfying
`baseMap ∘ transfer = cor ∘ extMap` and `cor ∘ res = degree • id`. -/
structure TateSouleTransferSquare (A_F : Type u₁) (A_E : Type u₂)
    (B_F : Type u₃) (B_E : Type u₄)
    [AddCommGroup A_F] [AddCommGroup A_E] [AddCommGroup B_F] [AddCommGroup B_E] where
  /-- Base comparison or Chern homomorphism `h_F : A_F →+ B_F`. -/
  baseMap : A_F →+ B_F
  /-- Extension comparison or Chern homomorphism `h_E : A_E →+ B_E`. -/
  extMap : A_E →+ B_E
  /-- Norm or transfer homomorphism `N : A_E →+ A_F`. -/
  transfer : A_E →+ A_F
  /-- Cohomological corestriction homomorphism `cor : B_E →+ B_F`. -/
  cor : B_E →+ B_F
  /-- Cohomological restriction homomorphism `res : B_F →+ B_E`. -/
  res : B_F →+ B_E
  /-- Extension degree or subgroup index `d`. -/
  degree : ℕ
  /-- Covariant transfer commutativity `h_F (N y) = cor (h_E y)`. -/
  baseMap_transfer : ∀ y : A_E, baseMap (transfer y) = cor (extMap y)
  /-- Restriction-corestriction normalization `cor (res z) = d • z`. -/
  cor_res : ∀ z : B_F, cor (res z) = degree • z

/-- **Bivariant Tate–Soulé transfer square**: extends `TateSouleTransferSquare` with a source
restriction or base-change homomorphism `resSource : A_F →+ A_E` satisfying the projection formula
`transfer (resSource x) = degree • x` and functoriality `extMap (resSource x) = res (baseMap x)`. -/
structure BivariantTateSouleTransferSquare (A_F : Type u₁) (A_E : Type u₂)
    (B_F : Type u₃) (B_E : Type u₄)
    [AddCommGroup A_F] [AddCommGroup A_E] [AddCommGroup B_F] [AddCommGroup B_E]
    extends TateSouleTransferSquare A_F A_E B_F B_E where
  /-- Source restriction or base-change homomorphism `res_A : A_F →+ A_E`. -/
  resSource : A_F →+ A_E
  /-- Source transfer-restriction identity `N (res_A x) = d • x`. -/
  transfer_resSource : ∀ x : A_F, transfer (resSource x) = degree • x
  /-- Contravariant restriction compatibility `h_E (res_A x) = res (h_F x)`. -/
  extMap_resSource : ∀ x : A_F, extMap (resSource x) = res (baseMap x)

namespace TateSouleTransferSquare

variable {A_F : Type u₁} {A_E : Type u₂} {B_F : Type u₃} {B_E : Type u₄}
  [AddCommGroup A_F] [AddCommGroup A_E] [AddCommGroup B_F] [AddCommGroup B_E]
  (S : TateSouleTransferSquare A_F A_E B_F B_E)

/-- In any `TateSouleTransferSquare` whose target `B_F` is killed by `e` coprime to `S.degree`,
corestriction `S.cor` is surjective. -/
theorem surjective_cor_of_coprime {e : ℕ} (he : ∀ z : B_F, e • z = 0)
    (hcop : Nat.Coprime S.degree e) :
    Function.Surjective S.cor := by
  intro z
  refine ⟨S.res (coprimeModularInverse S.degree e hcop • z), ?_⟩
  rw [S.cor_res]
  exact nsmul_coprimeModularInverse_cancel he hcop z

/-- **Soulé Surjectivity Descent (bounded-exponent target)**: if `B_F` is killed by `e` with
`Nat.Coprime S.degree e` and the extension map `S.extMap` is surjective, then `S.baseMap` is
surjective. No torsion hypothesis on `A_F` or `A_E` is needed. -/
theorem surjective_baseMap_of_coprime {e : ℕ} (he : ∀ z : B_F, e • z = 0)
    (hcop : Nat.Coprime S.degree e) (hsurj : Function.Surjective S.extMap) :
    Function.Surjective S.baseMap := by
  intro z
  obtain ⟨w, hw⟩ := S.surjective_cor_of_coprime he hcop z
  obtain ⟨y, rfl⟩ := hsurj w
  exact ⟨S.transfer y, (S.baseMap_transfer y).trans hw⟩

/-- **Soulé Surjectivity Descent over a scalar ring `R`**: if `B_F` is an `R`-module in which
`(S.degree : R)` is a unit and `S.extMap` is surjective, then `S.baseMap` is surjective. -/
theorem surjective_baseMap_of_isUnit_scalar (R : Type*) [Ring R] [Module R B_F]
    (hu : IsUnit (S.degree : R)) (hsurj : Function.Surjective S.extMap) :
    Function.Surjective S.baseMap := by
  intro z
  obtain ⟨u, hu_eq⟩ := hu
  obtain ⟨y, hy⟩ := hsurj (S.res ((↑u⁻¹ : R) • z))
  refine ⟨S.transfer y, ?_⟩
  rw [S.baseMap_transfer, hy, S.cor_res, ← Nat.cast_smul_eq_nsmul R, ← hu_eq, smul_smul,
    Units.mul_inv, one_smul]

/-- **Soulé Surjectivity Descent for `ℤ_[ℓ]`-module targets**: if `B_F` is a `ℤ_[ℓ]`-module,
`IsUnit (S.degree : ℤ_[ℓ])`, and `S.extMap` is surjective, then `S.baseMap` is surjective. -/
theorem surjective_baseMap_of_padicInt_unit {ℓ : ℕ} [Fact ℓ.Prime] [Module ℤ_[ℓ] B_F]
    (hu : IsUnit (S.degree : ℤ_[ℓ])) (hsurj : Function.Surjective S.extMap) :
    Function.Surjective S.baseMap :=
  S.surjective_baseMap_of_isUnit_scalar ℤ_[ℓ] hu hsurj

/-- Explicit additive right-inverse section `B_F →+ A_F` induced by an additive equivalence
`e_E : A_E ≃+ B_E` when `Nat.Coprime S.degree m`. -/
@[expose]
def baseSectionOfEquiv (e_E : A_E ≃+ B_E) {m : ℕ} (hcop : Nat.Coprime S.degree m) :
    B_F →+ A_F :=
  coprimeModularInverse S.degree m hcop •
    S.transfer.comp (e_E.symm.toAddMonoidHom.comp S.res)

@[simp]
theorem baseSectionOfEquiv_apply (e_E : A_E ≃+ B_E) {m : ℕ} (hcop : Nat.Coprime S.degree m)
    (z : B_F) :
    S.baseSectionOfEquiv e_E hcop z =
      coprimeModularInverse S.degree m hcop • S.transfer (e_E.symm (S.res z)) :=
  rfl

/-- `S.baseSectionOfEquiv e_E hcop` is a right inverse to `S.baseMap` whenever `e_E` represents
`S.extMap` (`∀ y, e_E y = S.extMap y`) and `m` annihilates `B_F`. -/
theorem baseMap_baseSectionOfEquiv (e_E : A_E ≃+ B_E)
    (he_E : ∀ y : A_E, e_E y = S.extMap y) {m : ℕ} (hm : ∀ z : B_F, m • z = 0)
    (hcop : Nat.Coprime S.degree m) (z : B_F) :
    S.baseMap (S.baseSectionOfEquiv e_E hcop z) = z := by
  rw [baseSectionOfEquiv_apply, map_nsmul, S.baseMap_transfer, ← he_E,
    e_E.apply_symm_apply, S.cor_res]
  exact coprimeModularInverse_nsmul_cancel hm hcop z

end TateSouleTransferSquare

/-- Unbundled **Soulé Surjectivity Descent**: for homomorphisms `h_F : A_F →+ B_F`,
`h_E : A_E →+ B_E`, `N : A_E →+ A_F`, `cor : B_E →+ B_F`, and `res : B_F →+ B_E` satisfying
`h_F ∘ N = cor ∘ h_E` and `cor ∘ res = d • id`, coprimality `Nat.Coprime d e` with an exponent `e`
of `B_F` descends surjectivity from `h_E` to `h_F`. -/
theorem soule_surjective_of_transfer_square_of_coprime
    {A_F : Type u₁} {A_E : Type u₂} {B_F : Type u₃} {B_E : Type u₄}
    [AddCommGroup A_F] [AddCommGroup A_E] [AddCommGroup B_F] [AddCommGroup B_E]
    (h_F : A_F →+ B_F) (h_E : A_E →+ B_E) (N : A_E →+ A_F)
    (cor : B_E →+ B_F) (res : B_F →+ B_E) {d e : ℕ}
    (hcomm : ∀ y : A_E, h_F (N y) = cor (h_E y))
    (hcor_res : ∀ z : B_F, cor (res z) = d • z)
    (he : ∀ z : B_F, e • z = 0) (hcop : Nat.Coprime d e)
    (hsurj : Function.Surjective h_E) :
    Function.Surjective h_F :=
  (TateSouleTransferSquare.mk h_F h_E N cor res d hcomm hcor_res).surjective_baseMap_of_coprime
    he hcop hsurj

namespace BivariantTateSouleTransferSquare

variable {A_F : Type u₁} {A_E : Type u₂} {B_F : Type u₃} {B_E : Type u₄}
  [AddCommGroup A_F] [AddCommGroup A_E] [AddCommGroup B_F] [AddCommGroup B_E]
  (S : BivariantTateSouleTransferSquare A_F A_E B_F B_E)

/-- Induced restriction homomorphism `ker S.baseMap →+ ker S.extMap` on kernels. -/
@[expose]
def kerRes : AddMonoidHom.ker S.baseMap →+ AddMonoidHom.ker S.extMap where
  toFun x := ⟨S.resSource x.1, by
    rw [AddMonoidHom.mem_ker, S.extMap_resSource, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero S.resSource)
  map_add' x y := Subtype.ext (map_add S.resSource x.1 y.1)

@[simp]
theorem coe_kerRes (x : AddMonoidHom.ker S.baseMap) :
    (S.kerRes x : A_E) = S.resSource x.1 :=
  rfl

/-- Induced transfer homomorphism `ker S.extMap →+ ker S.baseMap` on kernels. -/
@[expose]
def kerTransfer : AddMonoidHom.ker S.extMap →+ AddMonoidHom.ker S.baseMap where
  toFun y := ⟨S.transfer y.1, by
    rw [AddMonoidHom.mem_ker, S.baseMap_transfer, AddMonoidHom.mem_ker.mp y.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero S.transfer)
  map_add' x y := Subtype.ext (map_add S.transfer x.1 y.1)

@[simp]
theorem coe_kerTransfer (y : AddMonoidHom.ker S.extMap) :
    (S.kerTransfer y : A_F) = S.transfer y.1 :=
  rfl

/-- On `ker S.baseMap`, `kerTransfer ∘ kerRes` is scalar multiplication by `S.degree`. -/
@[simp]
theorem kerTransfer_kerRes (x : AddMonoidHom.ker S.baseMap) :
    S.kerTransfer (S.kerRes x) = S.degree • x :=
  Subtype.ext (S.transfer_resSource x.1)

/-- **Kernel direct-sum splitting**: when `ker S.baseMap` is killed by an integer `e` coprime to
`S.degree`, `ker S.extMap` splits as `ker S.baseMap × ker S.kerTransfer`. -/
@[expose]
def kerDecomposition {e : ℕ}
    (he_ker : ∀ x : AddMonoidHom.ker S.baseMap, e • x = 0)
    (hcop : Nat.Coprime S.degree e) :
    AddMonoidHom.ker S.extMap ≃+ AddMonoidHom.ker S.baseMap × AddMonoidHom.ker S.kerTransfer :=
  coprimeSplittingEquiv S.kerRes S.kerTransfer S.kerTransfer_kerRes he_ker hcop

/-- **Kernel restriction injectivity**: when `ker S.baseMap` is killed by `e` coprime to
`S.degree`, `S.kerRes : ker S.baseMap →+ ker S.extMap` is injective. -/
theorem kerRes_injective_of_coprime {e : ℕ}
    (he_ker : ∀ x : AddMonoidHom.ker S.baseMap, e • x = 0)
    (hcop : Nat.Coprime S.degree e) :
    Function.Injective S.kerRes := by
  refine Function.LeftInverse.injective (g := fun y ↦
    coprimeModularInverse S.degree e hcop • S.kerTransfer y) fun x ↦ ?_
  dsimp only
  rw [S.kerTransfer_kerRes]
  exact coprimeModularInverse_nsmul_cancel he_ker hcop x

/-- **Tate Injectivity Descent (bounded-exponent kernel)**: if `A_F` is killed by `e` coprime to
`S.degree` and `S.extMap` is injective, then `S.baseMap` is injective. -/
theorem injective_baseMap_of_coprime {e : ℕ}
    (he : ∀ x : A_F, e • x = 0) (hcop : Nat.Coprime S.degree e)
    (hinj : Function.Injective S.extMap) :
    Function.Injective S.baseMap := by
  rw [← AddMonoidHom.ker_eq_bot_iff] at hinj ⊢
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have hker : ∀ z : AddMonoidHom.ker S.baseMap, e • z = 0 := fun z ↦ Subtype.ext (he z.1)
  have hzero : S.kerRes ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    have hmem : S.resSource x ∈ AddMonoidHom.ker S.extMap := (S.kerRes ⟨x, hx⟩).2
    rw [hinj, AddSubgroup.mem_bot] at hmem
    exact hmem
  have hx0 : (⟨x, hx⟩ : AddMonoidHom.ker S.baseMap) = 0 :=
    S.kerRes_injective_of_coprime hker hcop (hzero.trans (map_zero S.kerRes).symm)
  exact congrArg Subtype.val hx0

/-- **Tate Injectivity Descent for `ℤ_[ℓ]`-module sources**: if `A_F` is a `ℤ_[ℓ]`-module,
`IsUnit (S.degree : ℤ_[ℓ])`, and `S.extMap` is injective, then `S.baseMap` is injective. -/
theorem injective_baseMap_of_padicInt_unit {ℓ : ℕ} [Fact ℓ.Prime] [Module ℤ_[ℓ] A_F]
    (hu : IsUnit (S.degree : ℤ_[ℓ])) (hinj : Function.Injective S.extMap) :
    Function.Injective S.baseMap := by
  refine (injective_iff_map_eq_zero S.baseMap).2 fun x hx ↦ ?_
  have hres0 : S.resSource x = 0 :=
    (injective_iff_map_eq_zero S.extMap).1 hinj _ <| by
      rw [S.extMap_resSource, hx, map_zero]
  have hdeg0 : (S.degree : ℤ_[ℓ]) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← S.transfer_resSource, hres0, map_zero]
  obtain ⟨u, hu_eq⟩ := hu
  calc
    x = ((↑u⁻¹ : ℤ_[ℓ]) * (u : ℤ_[ℓ])) • x := by rw [Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : ℤ_[ℓ]) • ((S.degree : ℤ_[ℓ]) • x) := by rw [mul_smul, hu_eq]
    _ = 0 := by rw [hdeg0, smul_zero]

/-- **Tate–Soulé Bijectivity Descent**: when both `A_F` and `B_F` are killed by `e` coprime to
`S.degree`, bijectivity of `S.extMap` descends to bijectivity of `S.baseMap`. -/
theorem bijective_baseMap_of_coprime {e : ℕ}
    (heA : ∀ x : A_F, e • x = 0) (heB : ∀ z : B_F, e • z = 0)
    (hcop : Nat.Coprime S.degree e) (hbij : Function.Bijective S.extMap) :
    Function.Bijective S.baseMap :=
  ⟨S.injective_baseMap_of_coprime heA hcop hbij.1,
    S.toTateSouleTransferSquare.surjective_baseMap_of_coprime heB hcop hbij.2⟩

/-- In a `BivariantTateSouleTransferSquare` with `A_F` killed by `m` coprime to `S.degree`, the
explicit section `baseSectionOfEquiv` is also a **left-inverse retraction** to `S.baseMap`. -/
theorem baseSectionOfEquiv_baseMap (e_E : A_E ≃+ B_E)
    (he_E : ∀ y : A_E, e_E y = S.extMap y) {m : ℕ} (hmA : ∀ x : A_F, m • x = 0)
    (hcop : Nat.Coprime S.degree m) (x : A_F) :
    S.toTateSouleTransferSquare.baseSectionOfEquiv e_E hcop (S.baseMap x) = x := by
  rw [TateSouleTransferSquare.baseSectionOfEquiv_apply, ← S.extMap_resSource,
    ← he_E, e_E.symm_apply_apply, S.transfer_resSource]
  exact coprimeModularInverse_nsmul_cancel hmA hcop x

/-- Explicit additive equivalence `A_F ≃+ B_F` descended from `hbij : Function.Bijective S.extMap`
in a `BivariantTateSouleTransferSquare` killed by `e` coprime to `S.degree`. -/
@[expose]
noncomputable def baseAddEquivOfBijective {e : ℕ}
    (heA : ∀ x : A_F, e • x = 0) (heB : ∀ z : B_F, e • z = 0)
    (hcop : Nat.Coprime S.degree e) (hbij : Function.Bijective S.extMap) :
    A_F ≃+ B_F :=
  let e_E : A_E ≃+ B_E := AddEquiv.ofBijective S.extMap hbij
  { toFun := S.baseMap
    invFun := S.toTateSouleTransferSquare.baseSectionOfEquiv e_E hcop
    left_inv := S.baseSectionOfEquiv_baseMap e_E (fun _ ↦ rfl) heA hcop
    right_inv := S.toTateSouleTransferSquare.baseMap_baseSectionOfEquiv e_E (fun _ ↦ rfl) heB hcop
    map_add' := map_add S.baseMap }

@[simp]
theorem baseAddEquivOfBijective_apply {e : ℕ}
    (heA : ∀ x : A_F, e • x = 0) (heB : ∀ z : B_F, e • z = 0)
    (hcop : Nat.Coprime S.degree e) (hbij : Function.Bijective S.extMap) (x : A_F) :
    S.baseAddEquivOfBijective heA heB hcop hbij x = S.baseMap x :=
  rfl

/-- **Tate Finite-Kernel Descent**: if `ker S.baseMap` is killed by `e` coprime to `S.degree` and
`ker S.extMap` is finite, then `ker S.baseMap` is finite. -/
theorem finite_ker_baseMap_of_coprime {e : ℕ}
    (he_ker : ∀ x : AddMonoidHom.ker S.baseMap, e • x = 0)
    (hcop : Nat.Coprime S.degree e) [Finite (AddMonoidHom.ker S.extMap)] :
    Finite (AddMonoidHom.ker S.baseMap) :=
  Finite.of_injective S.kerRes (S.kerRes_injective_of_coprime he_ker hcop)

/-- **Kernel cardinality divisibility**: `#(ker h_F) ∣ #(ker h_E)` whenever `ker h_F` is killed by
`e` coprime to `S.degree`. -/
theorem natCard_ker_baseMap_dvd_of_coprime {e : ℕ}
    (he_ker : ∀ x : AddMonoidHom.ker S.baseMap, e • x = 0)
    (hcop : Nat.Coprime S.degree e) :
    Nat.card (AddMonoidHom.ker S.baseMap) ∣ Nat.card (AddMonoidHom.ker S.extMap) :=
  coprimeDescent_natCard_dvd_of_splitting S.kerRes S.kerTransfer S.kerTransfer_kerRes he_ker hcop

/-- **Tate Finite-Kernel Bound**: `#(ker h_F) ≤ #(ker h_E)` when `ker h_E` is finite and `ker h_F`
is killed by `e` coprime to `S.degree`. -/
theorem natCard_ker_baseMap_le_of_coprime {e : ℕ}
    (he_ker : ∀ x : AddMonoidHom.ker S.baseMap, e • x = 0)
    (hcop : Nat.Coprime S.degree e) [Finite (AddMonoidHom.ker S.extMap)] :
    Nat.card (AddMonoidHom.ker S.baseMap) ≤ Nat.card (AddMonoidHom.ker S.extMap) :=
  Nat.le_of_dvd Nat.card_pos (S.natCard_ker_baseMap_dvd_of_coprime he_ker hcop)

end BivariantTateSouleTransferSquare

end TransferSquare

/-! ### 4. Odd-Prime Cyclotomic Degree Coprimality ($\ell \ne 2$) & Galois Descent -/

section CyclotomicCoprimality

/-- **Divisors of `ℓ - 1` are coprime to every power `ℓ ^ n`**: for any prime `ℓ` and any divisor
`d ∣ ℓ - 1`, `Nat.Coprime d (ℓ ^ n)` holds for all `n : ℕ`. -/
theorem coprime_pow_of_dvd_pred_prime {ℓ d : ℕ} (hℓ : Nat.Prime ℓ) (hd : d ∣ ℓ - 1) (n : ℕ) :
    Nat.Coprime d (ℓ ^ n) := by
  have hnotdvd : ¬ ℓ ∣ d := by
    intro hld
    have hlt : 1 < ℓ := hℓ.one_lt
    have hle : ℓ ≤ ℓ - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (dvd_trans hld hd)
    omega
  exact (hℓ.coprime_iff_not_dvd.mpr hnotdvd).symm.pow_right n

/-- **Divisors of `ℓ - 1` are units in `ℤ_[ℓ]`**: for a prime `ℓ` and `d ∣ ℓ - 1`, `(d : ℤ_[ℓ])`
is an `ℓ`-adic unit. -/
theorem isUnit_padicInt_of_dvd_pred_prime {ℓ d : ℕ} [Fact ℓ.Prime] (hd : d ∣ ℓ - 1) :
    IsUnit (d : ℤ_[ℓ]) := by
  have hcop : ℓ.Coprime d := by
    simpa only [pow_one] using (coprime_pow_of_dvd_pred_prime (Fact.out : ℓ.Prime) hd 1).symm
  exact PadicInt.isUnit_natCast_of_coprime hcop

/-- For every odd prime `ℓ ≠ 2`, `2` divides `ℓ - 1` (modeling quadratic/real-closure extensions
such as `[ℂ : ℝ] = 2`). -/
theorem two_dvd_pred_of_prime_ne_two {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hodd : ℓ ≠ 2) :
    2 ∣ ℓ - 1 := by
  obtain ⟨k, hk⟩ := hℓ.odd_of_ne_two hodd
  refine ⟨k, ?_⟩
  rw [hk]
  omega

/-- For every odd prime `ℓ ≠ 2` and every `n : ℕ`, `2` is coprime to `ℓ ^ n`. -/
theorem coprime_two_pow_of_prime_ne_two {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hodd : ℓ ≠ 2) (n : ℕ) :
    Nat.Coprime 2 (ℓ ^ n) :=
  coprime_pow_of_dvd_pred_prime hℓ (two_dvd_pred_of_prime_ne_two hℓ hodd) n

/-- Prime-to-`ℓ` factor in a cyclotomic tower factorization `m = d * ℓ ^ k`: when `d ∣ ℓ - 1`, the
tame base factor `d` satisfies `Nat.Coprime d (ℓ ^ n)` for all `n` and `IsUnit (d : ℤ_[ℓ])`. -/
theorem coprime_and_isUnit_of_tower_factor {ℓ m d k : ℕ} [Fact ℓ.Prime]
    (_hm : m = d * ℓ ^ k) (hd : d ∣ ℓ - 1) (n : ℕ) :
    Nat.Coprime d (ℓ ^ n) ∧ IsUnit (d : ℤ_[ℓ]) :=
  ⟨coprime_pow_of_dvd_pred_prime (Fact.out : ℓ.Prime) hd n,
    isUnit_padicInt_of_dvd_pred_prime hd⟩

/-- For any cyclotomic field extension `IsCyclotomicExtension {m} F E` (`m ≠ 0`), `[E : F]`
divides Euler's totient `m.totient` via `Gal(E/F) ↪ (ZMod m)ˣ`. -/
theorem cyclotomic_finrank_dvd_totient (F : Type*) (E : Type*)
    [Field F] [Field E] [Algebra F E] {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} F E] :
    Module.finrank F E ∣ m.totient := by
  have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {m} F E
  have : IsGalois F E := IsCyclotomicExtension.isGalois {m} F E
  let hζ := IsCyclotomicExtension.zeta_spec m F E
  rw [← IsGalois.card_aut_eq_finrank, ← ZMod.card_units_eq_totient m, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_dvd_of_injective (hζ.autToPow F) (hζ.autToPow_injective F)

/-- **Cyclotomic degree divides `ℓ - 1`**: for any prime `ℓ` and any cyclotomic field extension
`IsCyclotomicExtension {ℓ} F E`, `Module.finrank F E ∣ ℓ - 1`. -/
theorem cyclotomic_finrank_dvd_sub_one (F : Type*) (E : Type*)
    [Field F] [Field E] [Algebra F E] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    [IsCyclotomicExtension {ℓ} F E] :
    Module.finrank F E ∣ ℓ - 1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [← Nat.totient_prime hℓ]
  exact cyclotomic_finrank_dvd_totient F E

/-- **Cyclotomic degree is coprime to `ℓ ^ n`**: for any prime `ℓ`, any cyclotomic field extension
`IsCyclotomicExtension {ℓ} F E`, and every `n : ℕ`, `Nat.Coprime (Module.finrank F E) (ℓ ^ n)`. -/
theorem cyclotomic_finrank_coprime_pow (F : Type*) (E : Type*)
    [Field F] [Field E] [Algebra F E] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    [IsCyclotomicExtension {ℓ} F E] (n : ℕ) :
    Nat.Coprime (Module.finrank F E) (ℓ ^ n) :=
  coprime_pow_of_dvd_pred_prime hℓ (cyclotomic_finrank_dvd_sub_one F E hℓ) n

/-- **Cyclotomic degree is a `ℤ_[ℓ]`-unit**: for any prime `ℓ` and any cyclotomic field extension
`IsCyclotomicExtension {ℓ} F E`, `(Module.finrank F E : ℤ_[ℓ])` is a unit in `ℤ_[ℓ]`. -/
theorem cyclotomic_finrank_isUnit_padicInt (F : Type*) (E : Type*)
    [Field F] [Field E] [Algebra F E] {ℓ : ℕ} [Fact ℓ.Prime]
    [IsCyclotomicExtension {ℓ} F E] :
    IsUnit (Module.finrank F E : ℤ_[ℓ]) :=
  isUnit_padicInt_of_dvd_pred_prime
    (cyclotomic_finrank_dvd_sub_one F E (Fact.out : ℓ.Prime))

/-- Prime-power cyclotomic degree bound: for `IsCyclotomicExtension {ℓ ^ (k + 1)} F E` with `ℓ`
prime, `[E : F]` divides `ℓ ^ k * (ℓ - 1)`. -/
theorem cyclotomic_prime_pow_finrank_dvd (F : Type*) (E : Type*)
    [Field F] [Field E] [Algebra F E] {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (k : ℕ)
    [IsCyclotomicExtension {ℓ ^ (k + 1)} F E] :
    Module.finrank F E ∣ ℓ ^ k * (ℓ - 1) := by
  have : NeZero (ℓ ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hℓ.ne_zero⟩
  rw [← Nat.totient_prime_pow_succ hℓ k]
  exact cyclotomic_finrank_dvd_totient F E

/-- Every element of `KummerCoeff K m` (`μ_m(Kˢ)` written additively) is annihilated by `m`. -/
theorem nsmul_kummerCoeff_eq_zero (K : Type*) [Field K] (m : ℕ) (y : KummerCoeff K m) :
    m • y = 0 := by
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_zero]
  exact Subtype.ext ((mem_rootsOfUnity m _).mp y.toMul.2)

section GaloisSubgroupDescent

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  {ℓ : ℕ} (hℓ : Nat.Prime ℓ) [IsCyclotomicExtension {ℓ} F E]
  (σ : E →ₐ[F] SeparableClosure F)

private lemma coprimeDescent_galoisSubgroup_index_coprime (n : ℕ) :
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
    Nat.Coprime (galoisSubgroup F E σ).toSubgroup.index (ℓ ^ n) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  dsimp only
  rw [galoisSubgroup_index F E σ]
  exact cyclotomic_finrank_coprime_pow F E hℓ n

/-- **Cyclotomic Galois `H2` restriction injectivity**: for a prime `ℓ`, a cyclotomic extension
`IsCyclotomicExtension {ℓ} F E`, an `F`-embedding `σ : E →ₐ[F] SeparableClosure F`, and any
continuous `AbsoluteGaloisGroup F`-module `M` killed by `ℓ ^ n`, degree-two restriction to the open
Galois subgroup `(galoisSubgroup F E σ).toSubgroup` is injective. -/
theorem cyclotomic_explicitRes2_injective
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup F) M]
    [ContinuousSMul (AbsoluteGaloisGroup F) M] {n : ℕ}
    (he : ∀ y : M, (ℓ ^ n) • y = 0) :
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
    Function.Injective
      (explicitRes2 (AbsoluteGaloisGroup F) M (galoisSubgroup F E σ).toSubgroup) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  exact explicitRes2_injective_of_coprime (galoisSubgroup F E σ).toSubgroup
    (galoisSubgroup F E σ).isOpen he (coprimeDescent_galoisSubgroup_index_coprime hℓ σ n)

/-- **Cyclotomic Galois `H2` corestriction surjectivity** along `(galoisSubgroup F E σ).toSubgroup`
for any `ℓ ^ n`-torsion continuous `AbsoluteGaloisGroup F`-module `M`. -/
theorem cyclotomic_explicitCor2_surjective
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup F) M]
    [ContinuousSMul (AbsoluteGaloisGroup F) M] {n : ℕ}
    (he : ∀ y : M, (ℓ ^ n) • y = 0) :
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
    Function.Surjective
      (explicitCor2 (AbsoluteGaloisGroup F) M (galoisSubgroup F E σ).toSubgroup
        (galoisSubgroup F E σ).isOpen) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  exact explicitCor2_surjective_of_coprime (galoisSubgroup F E σ).toSubgroup
    (galoisSubgroup F E σ).isOpen he (coprimeDescent_galoisSubgroup_index_coprime hℓ σ n)

/-- **Cyclotomic Galois `H2` restriction injectivity for `μ_{ℓ^n}` coefficients**: specialization
of `cyclotomic_explicitRes2_injective` to `KummerCoeff F (ℓ ^ n)`. -/
theorem cyclotomic_explicitRes2_kummerCoeff_injective (n : ℕ) :
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
    Function.Injective
      (explicitRes2 (AbsoluteGaloisGroup F) (KummerCoeff F (ℓ ^ n))
        (galoisSubgroup F E σ).toSubgroup) :=
  cyclotomic_explicitRes2_injective hℓ σ (KummerCoeff F (ℓ ^ n))
    (nsmul_kummerCoeff_eq_zero F (ℓ ^ n))

/-- **All-degree cyclotomic Galois restriction injectivity**: in every degree `q : ℕ`, canonical
continuous cohomology restriction from `AbsoluteGaloisGroup F` to
`(galoisSubgroup F E σ).toSubgroup` is injective on any discrete `ℓ ^ n`-torsion module `M`. -/
theorem cyclotomic_continuousCohomology_res_injective
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup F) M]
    [ContinuousSMul (AbsoluteGaloisGroup F) M] (q : ℕ) {n : ℕ}
    (he : ∀ y : M, (ℓ ^ n) • y = 0) :
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
    Function.Injective
      (TauCeti.ContinuousCohomology.res (galoisSubgroup F E σ).toSubgroup
        (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) M) q) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  exact continuousCohomology_res_injective_of_coprime (galoisSubgroup F E σ).toSubgroup M
    (galoisSubgroup F E σ).isOpen q he (coprimeDescent_galoisSubgroup_index_coprime hℓ σ n)

end GaloisSubgroupDescent

end CyclotomicCoprimality

/-! ### 5. Unconditional Concrete Witnesses and the $\ell = 2$ Sharpness Counterexample -/

section ConcreteWitnessesAndSharpness

/-- Local compactness of `AbsoluteGaloisGroup K` (compact and Hausdorff in its Krull topology). -/
local instance instLocallyCompactSpaceAbsoluteGalois {K : Type u} [Field K] :
    LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- **The real absolute Galois group has order two**: `Nat.card (AbsoluteGaloisGroup ℝ) = 2`. -/
theorem natCard_absoluteGaloisGroup_real : Nat.card (AbsoluteGaloisGroup ℝ) = 2 := by
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let eC := IsSepClosure.equiv ℝ (SeparableClosure ℝ) ℂ
  rw [Nat.card_congr eC.autCongr.toEquiv, IsGalois.card_aut_eq_finrank,
    Complex.finrank_real_complex]

/-- Finiteness of `AbsoluteGaloisGroup ℝ`. -/
local instance instFiniteAbsoluteGaloisReal : Finite (AbsoluteGaloisGroup ℝ) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_absoluteGaloisGroup_real]
    decide

/-- Discrete topology on `AbsoluteGaloisGroup ℝ` (being finite and `T2Space`). -/
local instance instDiscreteTopologyAbsoluteGaloisReal :
    DiscreteTopology (AbsoluteGaloisGroup ℝ) :=
  have : T2Space (AbsoluteGaloisGroup ℝ) := krullTopology_t2
  Finite.instDiscreteTopology

/-- Finite index of `(⊥ : Subgroup (AbsoluteGaloisGroup ℝ))`. -/
local instance instFiniteIndexBotRealGalois :
    (⊥ : Subgroup (AbsoluteGaloisGroup ℝ)).FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient

/-- The trivial subgroup `⊥` of `AbsoluteGaloisGroup ℝ` is open. -/
theorem isOpen_bot_absoluteGaloisGroup_real :
    IsOpen ((⊥ : Subgroup (AbsoluteGaloisGroup ℝ)) : Set (AbsoluteGaloisGroup ℝ)) :=
  isOpen_discrete _

/-- The trivial subgroup `⊥` has index `2` in `AbsoluteGaloisGroup ℝ`. -/
theorem index_bot_absoluteGaloisGroup_real :
    (⊥ : Subgroup (AbsoluteGaloisGroup ℝ)).index = 2 := by
  rw [Subgroup.index_bot, natCard_absoluteGaloisGroup_real]

/-- **Witness 1 (Odd-prime real Galois cohomology vanishing)**: for every odd prime `ℓ ≠ 2` and
every `n : ℕ`, `H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ (ℓ ^ n))` is trivial, proved directly via
coprime restriction `explicitRes2_injective_of_coprime` to the trivial open subgroup `⊥` of index
`2`. -/
theorem subsingleton_H2_real_kummerCoeff_of_prime_ne_two
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hodd : ℓ ≠ 2) (n : ℕ) :
    Subsingleton (H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ (ℓ ^ n))) := by
  have hcop : Nat.Coprime (⊥ : Subgroup (AbsoluteGaloisGroup ℝ)).index (ℓ ^ n) := by
    rw [index_bot_absoluteGaloisGroup_real]
    exact coprime_two_pow_of_prime_ne_two hℓ hodd n
  have hinj := explicitRes2_injective_of_coprime (⊥ : Subgroup (AbsoluteGaloisGroup ℝ))
    isOpen_bot_absoluteGaloisGroup_real (nsmul_kummerCoeff_eq_zero ℝ (ℓ ^ n)) hcop
  exact hinj.subsingleton

/-- Concrete specialization at `ℓ = 3`: `H²(G_ℝ, μ_3) = 0` (`Subsingleton`) via coprime Galois
descent from `⊥` (`Nat.Coprime 2 3`). -/
theorem subsingleton_H2_real_kummerCoeff_three :
    Subsingleton (H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 3)) := by
  have h := subsingleton_H2_real_kummerCoeff_of_prime_ne_two Nat.prime_three (by decide) 1
  rw [pow_one] at h
  exact h

/-- Cardinality form of `subsingleton_H2_real_kummerCoeff_three`:
`Nat.card (H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 3)) = 1`. -/
theorem natCard_H2_real_kummerCoeff_three :
    Nat.card (H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 3)) = 1 := by
  have : Subsingleton (H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 3)) :=
    subsingleton_H2_real_kummerCoeff_three
  exact Nat.card_unique

/-- Discrete topology on the finite cyclic group `Multiplicative (ZMod 6)`. -/
local instance instTopologicalSpaceMultZModSix :
    TopologicalSpace (Multiplicative (ZMod 6)) := ⊥

local instance instDiscreteTopologyMultZModSix :
    DiscreteTopology (Multiplicative (ZMod 6)) := ⟨rfl⟩

/-- Discrete topology on `ZMod m` for finite-group cohomology witnesses. -/
local instance instTopologicalSpaceZModCoeff (m : ℕ) : TopologicalSpace (ZMod m) := ⊥

local instance instDiscreteTopologyZModCoeff (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩

/-- Trivial distributive action of `Multiplicative (ZMod 6)` on `ZMod m`. -/
local instance instDistribMulActionMultZModSix (m : ℕ) :
    DistribMulAction (Multiplicative (ZMod 6)) (ZMod m) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

local instance instContinuousSMulMultZModSix (m : ℕ) :
    ContinuousSMul (Multiplicative (ZMod 6)) (ZMod m) :=
  ⟨continuous_of_discreteTopology⟩

/-- **Witness 2 (Finite group `Multiplicative (ZMod 6)` acting on `ZMod (5 ^ n)`)**: since
`[(Multiplicative (ZMod 6)) : ⊥] = 6` is coprime to `5 ^ n`, `H2 (Multiplicative (ZMod 6))` with
coefficients in `ZMod (5 ^ n)` vanishes for all `n : ℕ`. -/
theorem subsingleton_H2_zmod6_zmod5_pow (n : ℕ) :
    Subsingleton (H2 (Multiplicative (ZMod 6)) (ZMod (5 ^ n))) := by
  have : (⊥ : Subgroup (Multiplicative (ZMod 6))).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have hidx : (⊥ : Subgroup (Multiplicative (ZMod 6))).index = 6 := by
    rw [Subgroup.index_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcop : Nat.Coprime (⊥ : Subgroup (Multiplicative (ZMod 6))).index (5 ^ n) := by
    rw [hidx]
    exact (by decide : Nat.Coprime 6 5).pow_right n
  have hinj := explicitRes2_injective_of_coprime (⊥ : Subgroup (Multiplicative (ZMod 6)))
    (isOpen_discrete _) (fun y : ZMod (5 ^ n) ↦ ZModModule.char_nsmul_eq_zero (5 ^ n) y) hcop
  exact hinj.subsingleton

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete cyclotomic field witness `CyclotomicField 5 ℚ`: `[ℚ(μ_5) : ℚ] = 4 ∣ 5 - 1`, hence
coprime to `5 ^ n` for all `n : ℕ` and invertible in `ℤ_[5]`. -/
theorem cyclotomicField_five_rat_coprime_pow (n : ℕ) :
    Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 ∧
      Nat.Coprime (Module.finrank ℚ (CyclotomicField 5 ℚ)) (5 ^ n) ∧
      IsUnit (Module.finrank ℚ (CyclotomicField 5 ℚ) : ℤ_[5]) := by
  have : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩
  have halg : (inferInstance : Algebra ℚ (CyclotomicField 5 ℚ)) = CyclotomicField.algebra 5 ℚ :=
    Algebra.algebra_ext _ _ fun q ↦ (map_ratCast _ q).trans (map_ratCast _ q).symm
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    @Eq.ndrec _ (CyclotomicField.algebra 5 ℚ)
      (fun a ↦ @IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) _ _ a)
      (CyclotomicField.isCyclotomicExtension 5 ℚ) _ halg.symm
  have hdeg : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 := by
    rw [IsCyclotomicExtension.Rat.finrank (k := 5) (K := CyclotomicField 5 ℚ)]
    decide
  exact ⟨hdeg, cyclotomic_finrank_coprime_pow ℚ (CyclotomicField 5 ℚ) (by decide) n,
    cyclotomic_finrank_isUnit_padicInt ℚ (CyclotomicField 5 ℚ)⟩

/-- **Witness 3 (Non-vanishing `BivariantTateSouleTransferSquare` over `ZMod 3`)**: diagonal
restriction `x ↦ (x, x)` and coordinate addition `(u, v) ↦ u + v` on `ZMod 3` have degree `2`
coprime to `3`, witnessing non-vanishing base and kernel summands of orders `3` and `3` inside a
group of order `9`. -/
@[expose]
def zmodThreeBivariantSquare :
    BivariantTateSouleTransferSquare (ZMod 3) (ZMod 3 × ZMod 3)
      (ZMod 3) (ZMod 3 × ZMod 3) where
  baseMap := AddMonoidHom.id (ZMod 3)
  extMap := AddMonoidHom.id (ZMod 3 × ZMod 3)
  transfer := AddMonoidHom.fst (ZMod 3) (ZMod 3) + AddMonoidHom.snd (ZMod 3) (ZMod 3)
  cor := AddMonoidHom.fst (ZMod 3) (ZMod 3) + AddMonoidHom.snd (ZMod 3) (ZMod 3)
  res := (AddMonoidHom.id (ZMod 3)).prod (AddMonoidHom.id (ZMod 3))
  degree := 2
  baseMap_transfer _ := rfl
  cor_res z := (two_nsmul z).symm
  resSource := (AddMonoidHom.id (ZMod 3)).prod (AddMonoidHom.id (ZMod 3))
  transfer_resSource x := (two_nsmul x).symm
  extMap_resSource _ := rfl

/-- Both summands in the coprime splitting of `zmodThreeBivariantSquare` are nontrivial (`3 * 3 = 9`
elements), confirming non-vacuity of `BivariantTateSouleTransferSquare` when neither base nor
corestriction kernel vanishes. -/
theorem nontrivial_zmodThreeBivariantSquare_summands :
    Nontrivial (ZMod 3) ∧
      Nontrivial (AddMonoidHom.ker zmodThreeBivariantSquare.cor) ∧
      Function.Bijective zmodThreeBivariantSquare.baseMap := by
  refine ⟨inferInstance, ⟨⟨⟨(1, -1), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩⟩, Function.bijective_id⟩
  · change (1 : ZMod 3) + (-1 : ZMod 3) = 0
    exact add_neg_cancel 1
  · change (0 : ZMod 3) + (0 : ZMod 3) = 0
    exact add_zero 0
  · intro h
    have h1 : (1 : ZMod 3) = 0 := congrArg (fun x ↦ x.1.1) h
    exact one_ne_zero h1

/-- **Sharpness at `ℓ = 2` (Failure of index-exponent coprimality)**: for
`G = AbsoluteGaloisGroup ℝ` and `U = ⊥`, `[G : U] = 2` is not coprime to the exponent `2` of
`KummerCoeff ℝ 2`, and `(2 : ℤ_[2])` is not a unit in `ℤ_[2]`. -/
theorem not_coprime_index_bot_real_two :
    ¬ Nat.Coprime (⊥ : Subgroup (AbsoluteGaloisGroup ℝ)).index 2 ∧ ¬ IsUnit (2 : ℤ_[2]) := by
  rw [index_bot_absoluteGaloisGroup_real]
  exact ⟨by decide, PadicInt.not_isUnit_two⟩

/-- At the trivial open subgroup `⊥` of `AbsoluteGaloisGroup ℝ`, `H²(⊥, μ₂)` is trivial. -/
theorem subsingleton_H2_bot_real_kummerCoeff_two :
    Subsingleton (H2 (⊥ : Subgroup (AbsoluteGaloisGroup ℝ)) (KummerCoeff ℝ 2)) :=
  inferInstance

/-- **Nontriviality of `H²(G_ℝ, μ₂)`**: transporting `(-1) ⌣ (-1) ≠ 0` from
`TauCeti.cup_kummerClass_neg_one_neg_one_ne_zero_real` across `kummerCoeffIsoTrivialF2 ℝ` and
`explicitH2AddEquivContinuousCohomology` produces an explicit nonzero class in
`H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)`. -/
theorem nontrivial_H2_real_kummerCoeff_two :
    Nontrivial (H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)) := by
  let coeffEquiv :
      continuousCohomology 2 (ofDiscreteModule ℤ (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)) ≃+
        continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup ℝ)) :=
    ((TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ (AbsoluteGaloisGroup ℝ) 2).mapIso
      (kummerCoeffIsoTrivialF2 ℝ)).toContinuousLinearEquiv.toAddEquiv
  let totalEquiv :
      H2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2) ≃+
        continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup ℝ)) :=
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)).trans
      coeffEquiv
  let c := (trivialF2TopPairing (AbsoluteGaloisGroup ℝ)).cup 1 1
    (kummerClass (-1 : ℝˣ)) (kummerClass (-1 : ℝˣ))
  have hc : c ≠ 0 := cup_kummerClass_neg_one_neg_one_ne_zero_real
  refine ⟨⟨totalEquiv.symm c, 0, fun h ↦ hc ?_⟩⟩
  exact totalEquiv.symm.injective (h.trans totalEquiv.symm.toAddMonoidHom.map_zero'.symm)

/-- **`ℓ = 2` Sharpness Counterexample (Failure of `explicitRes2` injectivity)**: when
`Nat.Coprime U.index e` is dropped at `ℓ = 2` (`G = AbsoluteGaloisGroup ℝ`, `U = ⊥` of index `2`,
`M = KummerCoeff ℝ 2` of exponent `2`), `explicitRes2` maps the nontrivial group `H²(G_ℝ, μ₂)` into
the trivial group `H²(⊥, μ₂)` and is therefore **not injective**. -/
theorem not_injective_explicitRes2_real_kummerCoeff_two :
    ¬ Function.Injective
      (explicitRes2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)
        (⊥ : Subgroup (AbsoluteGaloisGroup ℝ))) := by
  intro hinj
  obtain ⟨x, y, hxy⟩ := nontrivial_H2_real_kummerCoeff_two
  exact hxy (hinj (Subsingleton.elim _ _))

/-- **`ℓ = 2` Sharpness Counterexample (Failure of `explicitCor2` surjectivity)**: for
`G = AbsoluteGaloisGroup ℝ`, `U = ⊥` of index `2`, and `M = KummerCoeff ℝ 2`, `explicitCor2`
vanishes identically on the subsingleton `H²(⊥, μ₂)` and is therefore **not surjective** onto the
nontrivial group `H²(G_ℝ, μ₂)`. -/
theorem not_surjective_explicitCor2_real_kummerCoeff_two :
    ¬ Function.Surjective
      (explicitCor2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)
        (⊥ : Subgroup (AbsoluteGaloisGroup ℝ)) isOpen_bot_absoluteGaloisGroup_real) := by
  intro hsurj
  obtain ⟨x, y, hxy⟩ := nontrivial_H2_real_kummerCoeff_two
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  exact hxy (congrArg _ (Subsingleton.elim a b))

/-- Canonical continuous cohomology form of the `ℓ = 2` sharpness counterexample: degree-two
restriction on `continuousCohomology 2` from `AbsoluteGaloisGroup ℝ` to `⊥` with `KummerCoeff ℝ 2`
coefficients is **not injective**. -/
theorem not_injective_continuousCohomology_res_real_kummerCoeff_two :
    ¬ Function.Injective
      (TauCeti.ContinuousCohomology.res (⊥ : Subgroup (AbsoluteGaloisGroup ℝ))
        (ofDiscreteModule ℤ (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)) 2) := by
  intro hinj
  apply not_injective_explicitRes2_real_kummerCoeff_two
  intro x y hxy
  apply (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)).injective
  apply hinj
  rw [explicitH2AddEquivContinuousCohomology_res (⊥ : Subgroup (AbsoluteGaloisGroup ℝ))
      isOpen_bot_absoluteGaloisGroup_real x,
    explicitH2AddEquivContinuousCohomology_res (⊥ : Subgroup (AbsoluteGaloisGroup ℝ))
      isOpen_bot_absoluteGaloisGroup_real y, hxy]

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
