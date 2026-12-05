module

public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import PaperLib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Multiplicative Norm-Compatible Chains and Circular Cyclotomic Units

This module develops the projective norm-compatibility theory of circular cyclotomic units and
Kummer cohomology classes underlying Soulé's étale Chern kernel analysis (C. Soulé, *K-théorie des
anneaux d'entiers de corps de nombres et cohomologie étale*, Invent. Math. 55 (1979), 251--295) and
Quillen's finite-generation framework for higher algebraic $K$-groups of rings of integers
(D. Quillen, *Finite generation of the groups $K_i$ of rings of integers of number fields*,
Springer Lecture Notes in Math. 341 (1973), 179--198).

We introduce `AlgebraicKTheory.NormCompatibleChain` for any projective norm tower of commutative
groups `(U n)_{n : ℕ}`, equip it with `instCommGroupNormCompatibleChain`, composite multi-step
norms `cyclotomicNormTransition`, equivariant functoriality, integer-power endomorphisms, shifts,
and Galois actions. Connecting `Iwasawa.omegaPoly` and `Iwasawa.nuPoly` with `IsPrimitiveRoot`, we
prove multi-step cyclotomic norm identities and Soulé's prime-power `p`-unit inversion dichotomy in
`(Localization.Away (p : A))ˣ` versus global invertibility at composite conductors. We then link
`NormCompatibleChain` to `TauCeti.powerClassQuotient`, `TauCeti.kummerMap`, `TauCeti.kummerIso`,
`TauCeti.kummerCor`, and `TauCeti.kummerCoeffPow`, establishing projective Kummer isomorphisms and
constructing five concrete zero-axiom ground producers and sharpness counterexamples under standard
Lean axioms.

## Main declarations

* `AlgebraicKTheory.NormCompatibleChain`,
  `AlgebraicKTheory.NormCompatibleChain.instCommGroupNormCompatibleChain`,
  `AlgebraicKTheory.NormCompatibleChain.evalHom`, `AlgebraicKTheory.cyclotomicNormTransition`:
  projective-limit group of norm-compatible chains and multi-step transition homomorphisms.
* `AlgebraicKTheory.NormCompatibleChain.transition_term`,
  `AlgebraicKTheory.NormCompatibleChain.forall_transition_eq_iff`,
  `AlgebraicKTheory.NormCompatibleChain.mapHom`,
  `AlgebraicKTheory.NormCompatibleChain.mapMulEquiv`,
  `AlgebraicKTheory.NormCompatibleChain.zpowHom`,
  `AlgebraicKTheory.NormCompatibleChain.shiftHom`,
  `AlgebraicKTheory.NormCompatibleChain.galoisActHom`: multi-step invariance, functoriality,
  integer-power endomorphisms, shifts, and Galois actions.
* `AlgebraicKTheory.cyclotomicNormProdCyclotomic_mul_pow_sub_one`,
  `AlgebraicKTheory.cyclotomicNormProdPrimitiveRoots_Ico_prime_pow`,
  `AlgebraicKTheory.cyclotomicNormMultiStep_one_sub_pow`,
  `AlgebraicKTheory.cyclotomicNormIsUnit_one_sub_pow_prime_pow_iff`,
  `AlgebraicKTheory.circularChainPrimePowPUnit`,
  `AlgebraicKTheory.circularChainPrimePowPUnit_multiStep_prod`,
  `AlgebraicKTheory.cyclotomicNormIsUnit_one_sub_pow_of_two_prime_dvd`: cyclotomic norm identities,
  circular `p`-units in `(Localization.Away (p : A))ˣ`, and composite-conductor global units.
* `AlgebraicKTheory.cyclotomicNormPowerClassReduce`,
  `AlgebraicKTheory.cyclotomicNormPowerClassStep`,
  `AlgebraicKTheory.circularChainToPowerClassChain`,
  `AlgebraicKTheory.cyclotomicNormKummerLevelChange`,
  `AlgebraicKTheory.cyclotomicNormKummerCorStep`,
  `AlgebraicKTheory.circularChainToKummerChain`,
  `AlgebraicKTheory.circularChainKummerMulEquiv`: Kummer and power-quotient tower compatibility
  and projective Kummer isomorphism along finite field extensions.
* `AlgebraicKTheory.circularChainConstRatTwo`,
  `AlgebraicKTheory.circularChainComplexRootOfUnity`,
  `AlgebraicKTheory.circularChainComplexExpReal`,
  `AlgebraicKTheory.circularChainLocalizationAwayIntPrime`,
  `AlgebraicKTheory.circularChainRatPrimeNorm`,
  `AlgebraicKTheory.cyclotomicNormRat_pow_chain_eq_one_or_neg_one`,
  `AlgebraicKTheory.cyclotomicNormNot_isUnit_one_sub_zeta_prime_pow`,
  `AlgebraicKTheory.cyclotomicNormContrast_zeta_four_vs_six`: concrete ground producers and
  sharpness counterexamples.
-/

@[expose] public section

namespace AlgebraicKTheory

/-! ## 1. Multiplicative norm-compatible chains and equivariant functoriality -/

/-- A multiplicative norm-compatible sequence in a projective tower `(U n)_{n : ℕ}` linked by
`normMap n : U (n + 1) →* U n` (`\label{def:norm_compatible_chain}`). -/
@[ext]
structure NormCompatibleChain {U : ℕ → Type*} [∀ n, CommGroup (U n)]
    (normMap : ∀ n, U (n + 1) →* U n) where
  /-- Level-`n` component of the norm-compatible chain. -/
  term : ∀ n, U n
  /-- Single-step norm compatibility `normMap n (term (n + 1)) = term n` at every level `n`. -/
  map_term_succ : ∀ n, normMap n (term (n + 1)) = term n

/-- Multi-step transition `U n →* U m` for `m ≤ n` (`\label{def:norm_compatible_chain}`). -/
def cyclotomicNormTransition {U : ℕ → Type*} [∀ n, CommGroup (U n)]
    (normMap : ∀ n, U (n + 1) →* U n) : ∀ {m n : ℕ}, m ≤ n → (U n →* U m)
  | m, n, h =>
    if hmn : m = n then hmn ▸ MonoidHom.id (U m)
    else match n with
      | 0 => absurd (Nat.le_zero.mp h) hmn
      | k + 1 => (cyclotomicNormTransition normMap
          (Nat.le_of_lt_succ (lt_of_le_of_ne h hmn))).comp (normMap k)

section TransitionAPI
variable {U : ℕ → Type*} [∀ n, CommGroup (U n)] (normMap : ∀ n, U (n + 1) →* U n)

/-- Reflexivity `T_{m, m} = id` (`\label{prop:norm_compatible_chain_multistep}`). -/
theorem cyclotomicNormTransition_self (m : ℕ) (h : m ≤ m := le_rfl) :
    cyclotomicNormTransition normMap h = MonoidHom.id (U m) := by
  unfold cyclotomicNormTransition
  exact dite_eq_left rfl

/-- Right-step recursion (`\label{prop:norm_compatible_chain_multistep}`). -/
theorem cyclotomicNormTransition_succ {m n : ℕ} (h : m ≤ n) :
    cyclotomicNormTransition normMap (Nat.le_succ_of_le h) =
      (cyclotomicNormTransition normMap h).comp (normMap n) := by
  conv_lhs => unfold cyclotomicNormTransition
  exact dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le h))

/-- Single-step identity (`\label{prop:norm_compatible_chain_multistep}`). -/
theorem cyclotomicNormTransition_step (n : ℕ) :
    cyclotomicNormTransition normMap (Nat.le_succ n) = normMap n := by
  rw [cyclotomicNormTransition_succ normMap le_rfl, cyclotomicNormTransition_self,
    MonoidHom.id_comp]

/-- Cocycle composition law (`\label{prop:norm_compatible_chain_multistep}`). -/
theorem cyclotomicNormTransition_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (cyclotomicNormTransition normMap hkm).comp (cyclotomicNormTransition normMap hmn) =
      cyclotomicNormTransition normMap (hkm.trans hmn) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    rw [cyclotomicNormTransition_self, MonoidHom.comp_id]
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [cyclotomicNormTransition_self, MonoidHom.comp_id]
    · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
      have h1 : hmn = Nat.le_succ_of_le hmn' := Subsingleton.elim _ _
      have h2 : hkm.trans hmn = Nat.le_succ_of_le (hkm.trans hmn') := Subsingleton.elim _ _
      rw [h1, h2, cyclotomicNormTransition_succ normMap hmn',
        cyclotomicNormTransition_succ normMap (hkm.trans hmn'), ← MonoidHom.comp_assoc, ih hmn']
end TransitionAPI

namespace NormCompatibleChain

section GroupStructure
variable {U : ℕ → Type*} [∀ n, CommGroup (U n)] {normMap : ∀ n, U (n + 1) →* U n}

/-- Pointwise extensionality for norm-compatible chains. -/
theorem ext_term {x y : NormCompatibleChain normMap} (h : ∀ n, x.term n = y.term n) : x = y :=
  NormCompatibleChain.ext (funext h)

/-- Identity norm-compatible chain (`\label{def:norm_compatible_chain}`). -/
scoped instance instOneNormCompatibleChain :
    One (NormCompatibleChain normMap) :=
  ⟨⟨fun _ ↦ 1, fun n ↦ map_one (normMap n)⟩⟩

/-- Pointwise multiplication of chains (`\label{def:norm_compatible_chain}`). -/
scoped instance instMulNormCompatibleChain :
    Mul (NormCompatibleChain normMap) :=
  ⟨fun x y ↦ ⟨fun n ↦ x.term n * y.term n, fun n ↦ by
    rw [map_mul, x.map_term_succ n, y.map_term_succ n]⟩⟩

/-- Pointwise inversion of chains (`\label{def:norm_compatible_chain}`). -/
scoped instance instInvNormCompatibleChain :
    Inv (NormCompatibleChain normMap) :=
  ⟨fun x ↦ ⟨fun n ↦ (x.term n)⁻¹, fun n ↦ by rw [map_inv, x.map_term_succ n]⟩⟩

/-- Pointwise division of chains (`\label{def:norm_compatible_chain}`). -/
scoped instance instDivNormCompatibleChain :
    Div (NormCompatibleChain normMap) :=
  ⟨fun x y ↦ ⟨fun n ↦ x.term n / y.term n, fun n ↦ by
    rw [map_div, x.map_term_succ n, y.map_term_succ n]⟩⟩

/-- Commutative group structure (`\label{def:norm_compatible_chain}`). -/
scoped instance instCommGroupNormCompatibleChain :
    CommGroup (NormCompatibleChain normMap) where
  mul_assoc x y z := ext_term fun n ↦ mul_assoc (x.term n) (y.term n) (z.term n)
  one_mul x := ext_term fun n ↦ one_mul (x.term n)
  mul_one x := ext_term fun n ↦ mul_one (x.term n)
  inv_mul_cancel x := ext_term fun n ↦ inv_mul_cancel (x.term n)
  mul_comm x y := ext_term fun n ↦ mul_comm (x.term n) (y.term n)
  div_eq_mul_inv x y := ext_term fun n ↦ div_eq_mul_inv (x.term n) (y.term n)
  npow k x := ⟨fun n ↦ x.term n ^ k, fun n ↦ by rw [map_pow, x.map_term_succ n]⟩
  npow_zero x := ext_term fun n ↦ pow_zero (x.term n)
  npow_succ k x := ext_term fun n ↦ pow_succ (x.term n) k
  zpow z x := ⟨fun n ↦ x.term n ^ z, fun n ↦ by rw [map_zpow, x.map_term_succ n]⟩
  zpow_zero' x := ext_term fun n ↦ zpow_zero (x.term n)
  zpow_succ' k x := ext_term fun n ↦ by
    change x.term n ^ Int.ofNat (k + 1) = x.term n ^ Int.ofNat k * x.term n
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, zpow_add_one]
  zpow_neg' k x := ext_term fun n ↦ by
    change x.term n ^ Int.negSucc k = (x.term n ^ Int.ofNat (k + 1))⁻¹
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc]

/-- Canonical `Inhabited` instance (`\label{def:norm_compatible_chain}`). -/
scoped instance instInhabitedNormCompatibleChain :
    Inhabited (NormCompatibleChain normMap) := ⟨1⟩

@[scoped simp] theorem term_one (n : ℕ) : (1 : NormCompatibleChain normMap).term n = 1 := rfl

@[scoped simp] theorem term_mul (x y : NormCompatibleChain normMap) (n : ℕ) :
    (x * y).term n = x.term n * y.term n := rfl

@[scoped simp] theorem term_inv (x : NormCompatibleChain normMap) (n : ℕ) :
    x⁻¹.term n = (x.term n)⁻¹ := rfl

@[scoped simp] theorem term_div (x y : NormCompatibleChain normMap) (n : ℕ) :
    (x / y).term n = x.term n / y.term n := rfl

@[scoped simp] theorem term_pow (x : NormCompatibleChain normMap) (k n : ℕ) :
    (x ^ k).term n = x.term n ^ k := rfl

@[scoped simp] theorem term_zpow (x : NormCompatibleChain normMap) (z : ℤ) (n : ℕ) :
    (x ^ z).term n = x.term n ^ z := rfl

variable (normMap) in
/-- Level-`n` evaluation homomorphism (`\label{def:norm_compatible_chain}`). -/
def evalHom (n : ℕ) : NormCompatibleChain normMap →* U n :=
  ⟨⟨fun x ↦ x.term n, rfl⟩, fun _ _ ↦ rfl⟩

/-- Evaluation formula for `evalHom` (`\label{prop:norm_compatible_chain_multistep}`). -/
theorem evalHom_apply (n : ℕ) (x : NormCompatibleChain normMap) :
    evalHom normMap n x = x.term n := rfl

/-- Level-`n` component of a finite product of norm-compatible chains. -/
theorem term_prod {ι : Type*} (s : Finset ι) (f : ι → NormCompatibleChain normMap) (n : ℕ) :
    (∏ i ∈ s, f i).term n = ∏ i ∈ s, (f i).term n := map_prod (evalHom normMap n) f s

/-- Compatibility `normMap n ∘ evalHom (n + 1) = evalHom n`
(`\label{prop:norm_compatible_chain_multistep}`). -/
theorem normMap_comp_evalHom (n : ℕ) :
    (normMap n).comp (evalHom normMap (n + 1)) = evalHom normMap n :=
  MonoidHom.ext fun x ↦ x.map_term_succ n

/-- Multi-step norm invariance `T_{m, n} (c.term n) = c.term m` for `m ≤ n`
(`\label{prop:norm_compatible_chain_multistep}`). -/
theorem transition_term (c : NormCompatibleChain normMap) {m n : ℕ} (h : m ≤ n) :
    cyclotomicNormTransition normMap h (c.term n) = c.term m := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h
    rw [cyclotomicNormTransition_self, MonoidHom.id_apply]
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [cyclotomicNormTransition_self, MonoidHom.id_apply]
    · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
      have heq : h = Nat.le_succ_of_le hmn := Subsingleton.elim _ _
      rw [heq, cyclotomicNormTransition_succ normMap hmn, MonoidHom.comp_apply,
        c.map_term_succ n, ih hmn]

/-- Composing `cyclotomicNormTransition` with `evalHom n` yields `evalHom m`
(`\label{prop:norm_compatible_chain_multistep}`). -/
theorem transition_comp_evalHom {m n : ℕ} (h : m ≤ n) :
    (cyclotomicNormTransition normMap h).comp (evalHom normMap n) = evalHom normMap m :=
  MonoidHom.ext fun c ↦ c.transition_term h

/-- Equivalence between all-pairs `m ≤ n` compatibility and single-step compatibility
(`\label{prop:norm_compatible_chain_multistep}`). -/
theorem forall_transition_eq_iff (u : ∀ n, U n) :
    (∀ ⦃m n : ℕ⦄ (h : m ≤ n), cyclotomicNormTransition normMap h (u n) = u m) ↔
      ∀ n, normMap n (u (n + 1)) = u n := by
  refine ⟨fun h n ↦ ?_, fun h m n hmn ↦ (NormCompatibleChain.mk u h).transition_term hmn⟩
  rw [← cyclotomicNormTransition_step normMap n]
  exact h (Nat.le_succ n)
end GroupStructure

section FunctorialityAndActions
variable {U V W : ℕ → Type*} [∀ n, CommGroup (U n)] [∀ n, CommGroup (V n)] [∀ n, CommGroup (W n)]
  {normU : ∀ n, U (n + 1) →* U n} {normV : ∀ n, V (n + 1) →* V n}
  {normW : ∀ n, W (n + 1) →* W n}

/-- Pushforward homomorphism along norm-equivariant maps `φ : ∀ n, U n →* V n`
(`\label{prop:norm_compatible_chain_functoriality}`). -/
def mapHom (φ : ∀ n, U n →* V n) (hφ : ∀ n x, φ n (normU n x) = normV n (φ (n + 1) x)) :
    NormCompatibleChain normU →* NormCompatibleChain normV where
  toFun c := ⟨fun n ↦ φ n (c.term n), fun n ↦ by rw [← hφ n (c.term (n + 1)), c.map_term_succ n]⟩
  map_one' := ext_term fun n ↦ map_one (φ n)
  map_mul' x y := ext_term fun n ↦ map_mul (φ n) (x.term n) (y.term n)

/-- Level-`n` component of `mapHom φ hφ c` (`\label{prop:norm_compatible_chain_functoriality}`). -/
@[scoped simp] theorem mapHom_apply_term (φ : ∀ n, U n →* V n)
    (hφ : ∀ n x, φ n (normU n x) = normV n (φ (n + 1) x))
    (c : NormCompatibleChain normU) (n : ℕ) : (mapHom φ hφ c).term n = φ n (c.term n) := rfl

/-- Identity law for `mapHom` (`\label{prop:norm_compatible_chain_functoriality}`). -/
theorem mapHom_id :
    mapHom (normU := normU) (normV := normU) (fun n ↦ MonoidHom.id (U n)) (fun _ _ ↦ rfl) =
      MonoidHom.id (NormCompatibleChain normU) := by
  ext c n
  rfl

/-- Composition law for `mapHom` (`\label{prop:norm_compatible_chain_functoriality}`). -/
theorem mapHom_comp (φ : ∀ n, U n →* V n) (hφ : ∀ n x, φ n (normU n x) = normV n (φ (n + 1) x))
    (ψ : ∀ n, V n →* W n) (hψ : ∀ n y, ψ n (normV n y) = normW n (ψ (n + 1) y)) :
    (mapHom ψ hψ).comp (mapHom φ hφ) = mapHom (fun n ↦ (ψ n).comp (φ n))
      (fun n x ↦ by simp only [MonoidHom.comp_apply, hφ, hψ]) := by
  ext c n
  rfl

/-- Evaluation commutes with `mapHom` (`\label{prop:norm_compatible_chain_functoriality}`). -/
theorem evalHom_comp_mapHom (φ : ∀ n, U n →* V n)
    (hφ : ∀ n x, φ n (normU n x) = normV n (φ (n + 1) x)) (n : ℕ) :
    (evalHom normV n).comp (mapHom φ hφ) = (φ n).comp (evalHom normU n) := by
  ext c
  simp only [MonoidHom.comp_apply, evalHom_apply, mapHom_apply_term]

/-- Multiplicative equivalence induced by norm-equivariant `e : ∀ n, U n ≃* V n`
(`\label{prop:norm_compatible_chain_functoriality}`). -/
def mapMulEquiv (e : ∀ n, U n ≃* V n) (he : ∀ n x, e n (normU n x) = normV n (e (n + 1) x)) :
    NormCompatibleChain normU ≃* NormCompatibleChain normV where
  toFun := mapHom (fun n ↦ (e n).toMonoidHom) he
  invFun := mapHom (fun n ↦ (e n).symm.toMonoidHom) fun n y ↦
    (e n).injective (by simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, he])
  left_inv c := ext_term fun n ↦ (e n).symm_apply_apply (c.term n)
  right_inv c := ext_term fun n ↦ (e n).apply_symm_apply (c.term n)
  map_mul' x y := map_mul (mapHom (fun n ↦ (e n).toMonoidHom) he) x y

@[scoped simp] theorem mapMulEquiv_apply_term (e : ∀ n, U n ≃* V n)
    (he : ∀ n x, e n (normU n x) = normV n (e (n + 1) x))
    (c : NormCompatibleChain normU) (n : ℕ) : (mapMulEquiv e he c).term n = e n (c.term n) := rfl

@[scoped simp] theorem mapMulEquiv_symm_apply_term (e : ∀ n, U n ≃* V n)
    (he : ∀ n x, e n (normU n x) = normV n (e (n + 1) x))
    (c : NormCompatibleChain normV) (n : ℕ) :
    ((mapMulEquiv e he).symm c).term n = (e n).symm (c.term n) := rfl

variable (normU) in
/-- Integer-power endomorphism `c ↦ c ^ k` (`\label{prop:norm_compatible_chain_functoriality}`). -/
def zpowHom (k : ℤ) : NormCompatibleChain normU →* NormCompatibleChain normU :=
  ⟨⟨fun c ↦ c ^ k, one_zpow k⟩, fun x y ↦ mul_zpow x y k⟩

/-- Exponent addition law for `zpowHom` (`\label{prop:norm_compatible_chain_functoriality}`). -/
theorem zpowHom_add (k l : ℤ) (c : NormCompatibleChain normU) :
    zpowHom normU (k + l) c = zpowHom normU k c * zpowHom normU l c := zpow_add c k l

/-- Exponent multiplication law for `zpowHom`
(`\label{prop:norm_compatible_chain_functoriality}`). -/
theorem zpowHom_mul (k l : ℤ) :
    zpowHom normU (k * l) = (zpowHom normU l).comp (zpowHom normU k) := by
  ext c n
  exact zpow_mul (c.term n) k l

variable (normU) in
/-- Upward `k`-step shift homomorphism (`\label{prop:norm_compatible_chain_functoriality}`). -/
def shiftHom (k : ℕ) : NormCompatibleChain normU →*
    NormCompatibleChain (U := fun n ↦ U (k + n)) (fun n ↦ normU (k + n)) :=
  ⟨⟨fun c ↦ ⟨fun n ↦ c.term (k + n), fun n ↦ c.map_term_succ (k + n)⟩, rfl⟩, fun _ _ ↦ rfl⟩

@[scoped simp] theorem shiftHom_apply_term (k : ℕ) (c : NormCompatibleChain normU) (n : ℕ) :
    (shiftHom normU k c).term n = c.term (k + n) := rfl

/-- Group action homomorphism `G →* MulAut (NormCompatibleChain normU)`
(`\label{prop:norm_compatible_chain_functoriality}`). -/
def galoisActHom (G : Type*) [Group G] [∀ n, MulDistribMulAction G (U n)]
    (hsmul : ∀ (g : G) (n : ℕ) (x : U (n + 1)), normU n (g • x) = g • normU n x) :
    G →* MulAut (NormCompatibleChain normU) where
  toFun g := mapMulEquiv (fun n ↦ MulDistribMulAction.toMulAut G (U n) g)
    (fun n x ↦ (hsmul g n x).symm)
  map_one' := by
    ext c n
    exact one_smul G (c.term n)
  map_mul' g₁ g₂ := by
    ext c n
    exact mul_smul g₁ g₂ (c.term n)

/-- Level-`n` evaluation of `galoisActHom` (`\label{prop:norm_compatible_chain_functoriality}`). -/
@[scoped simp] theorem galoisActHom_apply_term {G : Type*} [Group G]
    [∀ n, MulDistribMulAction G (U n)]
    (hsmul : ∀ (g : G) (n : ℕ) (x : U (n + 1)), normU n (g • x) = g • normU n x)
    (g : G) (c : NormCompatibleChain normU) (n : ℕ) :
    (galoisActHom G hsmul g c).term n = g • c.term n := rfl
end FunctorialityAndActions

end NormCompatibleChain

open scoped NormCompatibleChain

/-! ## 2. Cyclotomic root-product norms and prime-power vs composite unit dichotomy -/

section CyclotomicNormIdentities

/-- Evaluating `Iwasawa.omegaPoly p R n` at `t - 1` yields `t ^ (p ^ n) - 1`
(`\label{thm:cyclotomic_norm_transition_identities}`). -/
theorem cyclotomicNormEvalSubOne_omegaPoly (p : ℕ) {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (Iwasawa.omegaPoly p R n).eval (t - 1) = t ^ (p ^ n) - 1 := by
  rw [Iwasawa.omegaPoly_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, add_sub_cancel]

/-- Evaluating `Iwasawa.nuPoly p R m n` at `t - 1` yields `∏ k ∈ Ico m n, Φ_{p ^ (k + 1)}(t)`
(`\label{thm:cyclotomic_norm_transition_identities}`). -/
theorem cyclotomicNormEvalSubOne_nuPoly (p : ℕ) {R : Type*} [CommRing R] (m n : ℕ) (t : R) :
    (Iwasawa.nuPoly p R m n).eval (t - 1) =
      ∏ k ∈ Finset.Ico m n, (Polynomial.cyclotomic (p ^ (k + 1)) R).eval t := by
  rw [Iwasawa.nuPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, sub_add_cancel]

/-- Multi-step cyclotomic factorization `(∏ k ∈ Ico m n, Φ_{p ^ (k + 1)}(t)) * (t ^ p ^ m - 1) =
t ^ p ^ n - 1` for `m ≤ n` (`\label{thm:cyclotomic_norm_transition_identities}`). -/
theorem cyclotomicNormProdCyclotomic_mul_pow_sub_one (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] {m n : ℕ} (h : m ≤ n) (t : R) :
    (∏ k ∈ Finset.Ico m n, (Polynomial.cyclotomic (p ^ (k + 1)) R).eval t) *
        (t ^ (p ^ m) - 1) = t ^ (p ^ n) - 1 := by
  rw [← cyclotomicNormEvalSubOne_nuPoly, ← cyclotomicNormEvalSubOne_omegaPoly,
    ← cyclotomicNormEvalSubOne_omegaPoly, ← Polynomial.eval_mul,
    Iwasawa.nuPoly_mul_omegaPoly p R h]

/-- Evaluating the multi-layer prime-power cyclotomic product at `t = 1` yields `(p : R) ^ (n - m)`
(`\label{thm:cyclotomic_norm_transition_identities}`). -/
theorem cyclotomicNormProdCyclotomic_eval_one (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] (m n : ℕ) :
    ∏ k ∈ Finset.Ico m n, (Polynomial.cyclotomic (p ^ (k + 1)) R).eval 1 =
      (p : R) ^ (n - m) := by
  have hev := cyclotomicNormEvalSubOne_nuPoly p m n (1 : R)
  rw [sub_self, Iwasawa.eval_zero_nuPoly] at hev
  exact hev.symm

/-- For `m < n` and primitive `(p ^ n)`-th root `ζ`, `(Iwasawa.nuPoly p A m n).eval (ζ - 1) = 0`
(`\label{thm:cyclotomic_norm_transition_identities}`). -/
theorem cyclotomicNormNuPoly_eval_primitiveRoot_sub_one {A : Type*} [CommRing A] [IsDomain A]
    {p m n : ℕ} [hp : Fact p.Prime] {ζ : A} (hmn : m < n) (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    (Iwasawa.nuPoly p A m n).eval (ζ - 1) = 0 := by
  have hmul := congrArg (Polynomial.eval (ζ - 1)) (Iwasawa.nuPoly_mul_omegaPoly p A hmn.le)
  rw [Polynomial.eval_mul, cyclotomicNormEvalSubOne_omegaPoly,
    cyclotomicNormEvalSubOne_omegaPoly, hζ.pow_eq_one, sub_self] at hmul
  have hlt : p ^ m < p ^ n := Nat.pow_lt_pow_right hp.out.one_lt hmn
  have hne : ζ ^ (p ^ m) - 1 ≠ 0 :=
    sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (pow_ne_zero m hp.out.ne_zero) hlt)
  exact (mul_eq_zero.mp hmul).resolve_right hne

/-- Iterated product of primitive-root differences `1 - η` across `k ∈ Ico m n` equals
`(p : A) ^ (n - m)` (`\label{thm:cyclotomic_norm_transition_identities}`). -/
theorem cyclotomicNormProdPrimitiveRoots_Ico_prime_pow {A : Type*} [CommRing A] [IsDomain A]
    {p m n : ℕ} [Fact p.Prime] {ζ : ℕ → A}
    (hζ : ∀ k ∈ Finset.Ico m n, IsPrimitiveRoot (ζ k) (p ^ (k + 1))) :
    (∏ k ∈ Finset.Ico m n, ∏ η ∈ primitiveRoots (p ^ (k + 1)) A, (1 - η)) =
      (p : A) ^ (n - m) := by
  calc
    (∏ k ∈ Finset.Ico m n, ∏ η ∈ primitiveRoots (p ^ (k + 1)) A, (1 - η))
      = ∏ _k ∈ Finset.Ico m n, (p : A) :=
          Finset.prod_congr rfl fun k hk ↦ (hζ k hk).prod_one_sub_primitiveRoots_prime_pow
    _ = (p : A) ^ (n - m) := by rw [Finset.prod_const, Nat.card_Ico]

/-- Single-step relative Galois norm identity `∏ j < p, (1 - ζ ^ (a + j * p ^ (n + 1))) =
1 - (ζ ^ p) ^ a` (`\label{thm:cyclotomic_norm_transition_identities}`). -/
theorem cyclotomicNormStep_one_sub_pow {A : Type*} [CommRing A] [IsDomain A]
    {p n : ℕ} [hp : Fact p.Prime] {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2))) (a : ℕ) :
    ∏ j ∈ Finset.range p, (1 - ζ ^ (a + j * p ^ (n + 1))) = 1 - (ζ ^ p) ^ a := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.out.ne_zero⟩
  have hζ' : IsPrimitiveRoot ζ (p ^ (n + 1) * p) := by rwa [← pow_succ]
  rw [hζ'.prod_one_sub_pow_add_mul_eq a, mul_comm a p, pow_mul]

/-- Multi-step relative Galois norm identity across prime-power cyclotomic layers `m ≤ n`
(`\label{thm:cyclotomic_norm_transition_identities}`). -/
theorem cyclotomicNormMultiStep_one_sub_pow {A : Type*} [CommRing A] [IsDomain A]
    {p m n : ℕ} [hp : Fact p.Prime] (hmn : m ≤ n) {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) (a : ℕ) :
    IsPrimitiveRoot (ζ ^ (p ^ (n - m))) (p ^ (m + 1)) ∧
      ∏ j ∈ Finset.range (p ^ (n - m)), (1 - ζ ^ (a + j * p ^ (m + 1))) =
        1 - (ζ ^ (p ^ (n - m))) ^ a := by
  have _ : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hpnm0 : NeZero (p ^ (n - m)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hexp : p ^ (m + 1) * p ^ (n - m) = p ^ (n + 1) := by
    rw [← pow_add, show m + 1 + (n - m) = n + 1 by omega]
  have hζ_prod : IsPrimitiveRoot ζ (p ^ (m + 1) * p ^ (n - m)) := hexp.symm ▸ hζ
  have hprim : IsPrimitiveRoot (ζ ^ (p ^ (n - m))) (p ^ (m + 1)) := by
    have hdvd : p ^ (n - m) ∣ p ^ (n + 1) := ⟨p ^ (m + 1), by rw [← hexp, mul_comm]⟩
    have hpow := hζ.pow_of_dvd hpnm0.out hdvd
    have hdiv : p ^ (n + 1) / p ^ (n - m) = p ^ (m + 1) := by
      rw [← hexp, Nat.mul_div_cancel _ (pow_pos hp.out.pos (n - m))]
    rwa [hdiv] at hpow
  refine ⟨hprim, ?_⟩
  rw [hζ_prod.prod_one_sub_pow_add_mul_eq a, mul_comm a (p ^ (n - m)), pow_mul]

end CyclotomicNormIdentities

section PrimePowerDichotomy
variable {A : Type*} [CommRing A] [IsDomain A]

/-- At prime-power conductor `p ^ (k + 1)`, `(1 - ζ ^ j) ^ φ(p ^ (k + 1))` is associated to
`(p : A)` for `j` coprime to `p ^ (k + 1)` (`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem cyclotomicNormAssociated_one_sub_pow_totient_prime_pow {p k : ℕ} [Fact p.Prime]
    {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) {j : ℕ} (hj : j.Coprime (p ^ (k + 1))) :
    Associated ((1 - ζ ^ j) ^ (p ^ (k + 1)).totient) (p : A) := by
  have hprim : IsPrimitiveRoot (ζ ^ j) (p ^ (k + 1)) := hζ.pow_of_coprime j hj
  have hpow : Associated ((1 - ζ ^ j) ^ (p ^ (k + 1)).totient)
      ((ζ ^ j - 1) ^ (p ^ (k + 1)).totient) :=
    ⟨(-1 : Aˣ) ^ (p ^ (k + 1)).totient, by
      rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_pow]
      congr 1
      ring⟩
  exact hpow.trans hprim.associated_sub_one_pow_totient_prime_pow

/-- An integral domain containing a primitive `p ^ (k + 1)`-th root of unity satisfies `(p : A) ≠ 0`
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem cyclotomicNormNatCast_prime_ne_zero_of_isPrimitiveRoot {p k : ℕ} [hp : Fact p.Prime]
    {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) : (p : A) ≠ 0 := by
  intro hp0
  have hassoc :=
    cyclotomicNormAssociated_one_sub_pow_totient_prime_pow hζ (Nat.coprime_one_left _)
  rw [pow_one, hp0, associated_zero_iff_eq_zero,
    pow_eq_zero_iff (Nat.totient_pos.mpr (pow_pos hp.out.pos (k + 1))).ne'] at hassoc
  have h1lt : 1 < p ^ (k + 1) :=
    lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  exact hζ.ne_one h1lt (sub_eq_zero.mp hassoc).symm

/-- **Soulé's prime-power `p`-unit criterion**: `1 - ζ ^ j` is a unit in `A` iff `(p : A)` is a unit
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem cyclotomicNormIsUnit_one_sub_pow_prime_pow_iff {p k : ℕ} [hp : Fact p.Prime]
    {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) {j : ℕ} (hj : j.Coprime (p ^ (k + 1))) :
    IsUnit (1 - ζ ^ j) ↔ IsUnit (p : A) := by
  rw [← isUnit_pow_iff (Nat.totient_pos.mpr (pow_pos hp.out.pos (k + 1))).ne']
  exact (cyclotomicNormAssociated_one_sub_pow_totient_prime_pow hζ hj).isUnit_iff

/-- Sign-reversed criterion: `ζ ^ j - 1` is a unit iff `(p : A)` is a unit
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem cyclotomicNormIsUnit_pow_sub_one_prime_pow_iff {p k : ℕ} [Fact p.Prime]
    {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) {j : ℕ} (hj : j.Coprime (p ^ (k + 1))) :
    IsUnit (ζ ^ j - 1) ↔ IsUnit (p : A) := by
  rw [show ζ ^ j - 1 = -(1 - ζ ^ j) by ring, IsUnit.neg_iff]
  exact cyclotomicNormIsUnit_one_sub_pow_prime_pow_iff hζ hj

/-- When `(p : A)` is not a unit, `1 - ζ ^ j` is not a unit
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem cyclotomicNormNot_isUnit_one_sub_pow_of_not_isUnit_prime {p k : ℕ} [Fact p.Prime]
    {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (hp : ¬ IsUnit (p : A))
    {j : ℕ} (hj : j.Coprime (p ^ (k + 1))) : ¬ IsUnit (1 - ζ ^ j) :=
  mt (cyclotomicNormIsUnit_one_sub_pow_prime_pow_iff hζ hj).mp hp

/-- **Soulé's circular `p`-unit** in `(Localization.Away (p : A))ˣ` attached to `1 - ζ ^ j`
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
noncomputable def circularChainPrimePowPUnit {p k : ℕ} [Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) {j : ℕ} (hj : j.Coprime (p ^ (k + 1))) :
    (Localization.Away (p : A))ˣ := by
  have hp0 : (p : A) ≠ 0 := cyclotomicNormNatCast_prime_ne_zero_of_isPrimitiveRoot hζ
  let _ : IsDomain (Localization.Away (p : A)) := Localization.Away.isDomain hp0
  have hinj : Function.Injective (algebraMap A (Localization.Away (p : A))) :=
    IsLocalization.injective (Localization.Away (p : A))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hp0)
  have hζLoc : IsPrimitiveRoot (algebraMap A (Localization.Away (p : A)) ζ) (p ^ (k + 1)) :=
    hζ.map_of_injective hinj
  have hpUnit : IsUnit (p : Localization.Away (p : A)) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A)) (p : A))
  exact ((cyclotomicNormIsUnit_one_sub_pow_prime_pow_iff hζLoc hj).mpr hpUnit).unit

/-- Underlying localization element of `circularChainPrimePowPUnit hζ hj`
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem circularChainPrimePowPUnit_coe {p k : ℕ} [Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) {j : ℕ} (hj : j.Coprime (p ^ (k + 1))) :
    ((circularChainPrimePowPUnit hζ hj : (Localization.Away (p : A))ˣ) :
      Localization.Away (p : A)) = 1 - (algebraMap A (Localization.Away (p : A)) ζ) ^ j :=
  IsUnit.unit_spec _

/-- Every circular `p`-unit satisfies `≠ 1` (`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem circularChainPrimePowPUnit_ne_one {p k : ℕ} [hp : Fact p.Prime] {ζ : A}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) {j : ℕ} (hj : j.Coprime (p ^ (k + 1))) :
    circularChainPrimePowPUnit hζ hj ≠ 1 := by
  intro h1
  have hp0 : (p : A) ≠ 0 := cyclotomicNormNatCast_prime_ne_zero_of_isPrimitiveRoot hζ
  have hinj : Function.Injective (algebraMap A (Localization.Away (p : A))) :=
    IsLocalization.injective (Localization.Away (p : A))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hp0)
  have hval : ((circularChainPrimePowPUnit hζ hj : (Localization.Away (p : A))ˣ) :
      Localization.Away (p : A)) = 1 := congrArg Units.val h1
  rw [circularChainPrimePowPUnit_coe, ← map_pow, ← map_one (algebraMap A _), ← map_sub] at hval
  have hsub : 1 - ζ ^ j = 1 := hinj (by simpa only [map_one] using hval)
  exact (hζ.pow_of_coprime j hj).ne_zero (pow_ne_zero (k + 1) hp.out.ne_zero)
    (by linear_combination -hsub)

/-- Translating `a` coprime to `p` by `j * p ^ (m + 1)` preserves coprimality to `p ^ (n + 1)`
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem cyclotomicNormCoprime_add_mul_prime_pow {p a : ℕ} (m n : ℕ) (hp : p.Prime)
    (ha : a.Coprime p) (j : ℕ) : (a + j * p ^ (m + 1)).Coprime (p ^ (n + 1)) := by
  apply Nat.Coprime.pow_right (n + 1)
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have hmul : p ∣ j * p ^ (m + 1) := dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero m)) j
  exact (hp.coprime_iff_not_dvd.mp ha.symm) ((Nat.dvd_add_left hmul).mp hdvd)

/-- Multi-step norm-product identity in `(Localization.Away (p : A))ˣ` across layers `m ≤ n`
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem circularChainPrimePowPUnit_multiStep_prod {p m n : ℕ} [hp : Fact p.Prime] (hmn : m ≤ n)
    {ζ : A} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) {a : ℕ} (ha : a.Coprime p) :
    (∏ j ∈ Finset.range (p ^ (n - m)),
      circularChainPrimePowPUnit hζ (j := a + j * p ^ (m + 1))
        (cyclotomicNormCoprime_add_mul_prime_pow m n hp.out ha j)) =
      circularChainPrimePowPUnit (cyclotomicNormMultiStep_one_sub_pow hmn hζ a).1
        (j := a) (ha.pow_right (m + 1)) := by
  apply Units.ext
  rw [Units.coe_prod, circularChainPrimePowPUnit_coe, map_pow]
  have hmap := congrArg (algebraMap A (Localization.Away (p : A)))
    (cyclotomicNormMultiStep_one_sub_pow hmn hζ a).2
  rw [map_prod, map_sub, map_one, map_pow, map_pow] at hmap
  refine Eq.trans (Finset.prod_congr rfl fun j _ ↦ ?_) hmap
  rw [circularChainPrimePowPUnit_coe, map_sub, map_one, map_pow]

/-- Any natural number divisible by two distinct primes `p ≠ q` is not a prime power
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem cyclotomicNormNotPrimePow_of_two_prime_dvd {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    ∀ ⦃r : ℕ⦄, r.Prime → ∀ k : ℕ, r ^ k ≠ n := by
  intro r hr k hrk
  subst hrk
  exact hpq (((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)).trans
    ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hqn)).symm)

/-- **Composite-conductor global cyclotomic unit theorem**: if `n ≠ 0` has two distinct prime
divisors `p ≠ q`, then `1 - ζ ^ j` (`j` coprime to `n`) is already a unit in `A`
(`\label{thm:cyclotomic_p_unit_dichotomy}`). -/
theorem cyclotomicNormIsUnit_one_sub_pow_of_two_prime_dvd {n p q : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n)
    {ζ : A} (hζ : IsPrimitiveRoot ζ n) {j : ℕ} (hj : j.Coprime n) : IsUnit (1 - ζ ^ j) := by
  let _ : NeZero n := ⟨hn⟩
  exact hζ.isUnit_one_sub_pow_of_not_prime_pow
    (cyclotomicNormNotPrimePow_of_two_prime_dvd hp hq hpq hpn hqn) hj
end PrimePowerDichotomy

/-! ## 3. Kummer and power-quotient compatibility under corestriction -/

section PowerClassAndKummerChains
open TauCeti TauCeti.ContCohomology

/-- Inclusion `G ^ k ≤ G ^ m` for `m ∣ k` (`\label{def:kummer_power_class_tower}`). -/
theorem cyclotomicNormPowerSubgroup_le_of_dvd {G : Type*} [CommGroup G] {m k : ℕ} (h : m ∣ k) :
    powerSubgroup G k ≤ powerSubgroup G m := by
  rintro g hg
  rw [mem_powerSubgroup_iff] at hg ⊢
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨q, rfl⟩ := h
  exact ⟨x ^ q, by rw [← pow_mul, mul_comm]⟩

/-- Exponent-reduction map `G ⧸ G ^ k →* G ⧸ G ^ m` (`\label{def:kummer_power_class_tower}`). -/
def cyclotomicNormPowerClassReduce {G : Type*} [CommGroup G] {m k : ℕ} (h : m ∣ k) :
    powerClassQuotient G k →* powerClassQuotient G m :=
  QuotientGroup.map (powerSubgroup G k) (powerSubgroup G m) (MonoidHom.id G)
    (by simpa only [Subgroup.comap_id] using cyclotomicNormPowerSubgroup_le_of_dvd h)

theorem cyclotomicNormPowerClassReduce_mk {G : Type*} [CommGroup G] {m k : ℕ} (h : m ∣ k)
    (g : G) : cyclotomicNormPowerClassReduce h (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

/-- Transitivity of `cyclotomicNormPowerClassReduce`
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem cyclotomicNormPowerClassReduce_comp {G : Type*} [CommGroup G] {l m k : ℕ}
    (hlm : l ∣ m) (hmk : m ∣ k) :
    (cyclotomicNormPowerClassReduce (G := G) hlm).comp (cyclotomicNormPowerClassReduce hmk) =
      cyclotomicNormPowerClassReduce (hlm.trans hmk) := by
  ext g
  rfl

/-- Naturality of `cyclotomicNormPowerClassReduce` with `TauCeti.powerClassMap`
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem cyclotomicNormPowerClassReduce_naturality {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) {m k : ℕ} (h : m ∣ k) :
    (powerClassMap m f).comp (cyclotomicNormPowerClassReduce h) =
      (cyclotomicNormPowerClassReduce h).comp (powerClassMap k f) := by
  ext g
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, cyclotomicNormPowerClassReduce_mk,
    powerClassMap_mk]

/-- Power-class transition along `e n ∣ e (n + 1)` (`\label{def:kummer_power_class_tower}`). -/
def cyclotomicNormPowerClassStepOfDvd {U : ℕ → Type*} [∀ n, CommGroup (U n)]
    (e : ℕ → ℕ) (he : ∀ n, e n ∣ e (n + 1)) (normMap : ∀ n, U (n + 1) →* U n) (n : ℕ) :
    powerClassQuotient (U (n + 1)) (e (n + 1)) →* powerClassQuotient (U n) (e n) :=
  (cyclotomicNormPowerClassReduce (he n)).comp (powerClassMap (e (n + 1)) (normMap n))

/-- Prime-power transition on `U n ⧸ (U n) ^ (p ^ n)` (`\label{def:kummer_power_class_tower}`). -/
def cyclotomicNormPowerClassStep {U : ℕ → Type*} [∀ n, CommGroup (U n)] (p : ℕ)
    (normMap : ∀ n, U (n + 1) →* U n) (n : ℕ) :
    powerClassQuotient (U (n + 1)) (p ^ (n + 1)) →* powerClassQuotient (U n) (p ^ n) :=
  cyclotomicNormPowerClassStepOfDvd (fun k ↦ p ^ k) (fun k ↦ pow_dvd_pow p (Nat.le_succ k))
    normMap n

/-- Shifted prime-power transition on `U n ⧸ (U n) ^ (p ^ (n + 1))`
(`\label{def:kummer_power_class_tower}`). -/
def cyclotomicNormPowerClassStepSucc {U : ℕ → Type*} [∀ n, CommGroup (U n)] (p : ℕ)
    (normMap : ∀ n, U (n + 1) →* U n) (n : ℕ) :
    powerClassQuotient (U (n + 1)) (p ^ (n + 2)) →* powerClassQuotient (U n) (p ^ (n + 1)) :=
  cyclotomicNormPowerClassStepOfDvd (fun k ↦ p ^ (k + 1))
    (fun k ↦ pow_dvd_pow p (Nat.le_succ (k + 1))) normMap n

/-- Norm-then-reduce equals reduce-then-norm on power classes
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem cyclotomicNormPowerClassStep_eq_map_comp_reduce {U : ℕ → Type*} [∀ n, CommGroup (U n)]
    (p : ℕ) (normMap : ∀ n, U (n + 1) →* U n) (n : ℕ) :
    cyclotomicNormPowerClassStep p normMap n = (powerClassMap (p ^ n) (normMap n)).comp
      (cyclotomicNormPowerClassReduce (pow_dvd_pow p (Nat.le_succ n))) :=
  (cyclotomicNormPowerClassReduce_naturality (normMap n) (pow_dvd_pow p (Nat.le_succ n))).symm

/-- Homomorphism to compatible power-quotient chains along `e n ∣ e (n + 1)`
(`\label{def:kummer_power_class_tower}`). -/
def circularChainToPowerClassOfDvd {U : ℕ → Type*} [∀ n, CommGroup (U n)]
    (e : ℕ → ℕ) (he : ∀ n, e n ∣ e (n + 1)) (normMap : ∀ n, U (n + 1) →* U n) :
    NormCompatibleChain normMap →*
      NormCompatibleChain (U := fun n ↦ powerClassQuotient (U n) (e n))
        (cyclotomicNormPowerClassStepOfDvd e he normMap) :=
  NormCompatibleChain.mapHom (V := fun n ↦ powerClassQuotient (U n) (e n))
    (fun n ↦ powerClassHom (U n) (e n)) fun n x ↦ by
      rw [cyclotomicNormPowerClassStepOfDvd, MonoidHom.comp_apply, powerClassHom_apply,
        powerClassHom_apply, powerClassMap_mk, cyclotomicNormPowerClassReduce_mk]

/-- Homomorphism to compatible power classes in `U n ⧸ (U n) ^ (p ^ n)`
(`\label{def:kummer_power_class_tower}`). -/
def circularChainToPowerClassChain {U : ℕ → Type*} [∀ n, CommGroup (U n)] (p : ℕ)
    (normMap : ∀ n, U (n + 1) →* U n) : NormCompatibleChain normMap →*
      NormCompatibleChain (U := fun n ↦ powerClassQuotient (U n) (p ^ n))
        (cyclotomicNormPowerClassStep p normMap) :=
  circularChainToPowerClassOfDvd (fun n ↦ p ^ n) (fun n ↦ pow_dvd_pow p (Nat.le_succ n)) normMap

/-- Homomorphism to compatible power classes in `U n ⧸ (U n) ^ (p ^ (n + 1))`
(`\label{def:kummer_power_class_tower}`). -/
def circularChainToPowerClassChainSucc {U : ℕ → Type*} [∀ n, CommGroup (U n)] (p : ℕ)
    (normMap : ∀ n, U (n + 1) →* U n) : NormCompatibleChain normMap →*
      NormCompatibleChain (U := fun n ↦ powerClassQuotient (U n) (p ^ (n + 1)))
        (cyclotomicNormPowerClassStepSucc p normMap) :=
  circularChainToPowerClassOfDvd (fun n ↦ p ^ (n + 1))
    (fun n ↦ pow_dvd_pow p (Nat.le_succ (n + 1))) normMap

/-- Kernel characterization of `circularChainToPowerClassChain`
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem mem_ker_circularChainToPowerClassChain_iff {U : ℕ → Type*} [∀ n, CommGroup (U n)]
    (p : ℕ) (normMap : ∀ n, U (n + 1) →* U n) (c : NormCompatibleChain normMap) :
    c ∈ (circularChainToPowerClassChain p normMap).ker ↔
      ∀ n : ℕ, ∃ y : U n, y ^ (p ^ n) = c.term n := by
  rw [MonoidHom.mem_ker, NormCompatibleChain.ext_iff, funext_iff]
  refine forall_congr' fun n ↦ ?_
  change powerClassHom (U n) (p ^ n) (c.term n) = 1 ↔ ∃ y : U n, y ^ (p ^ n) = c.term n
  rw [← MonoidHom.mem_ker, ker_powerClassHom, mem_powerSubgroup_iff]

/-- Multiplicative Kummer level-change map `H¹(G_K, μ_k) →* H¹(G_K, μ_m)` for `m ∣ k`
(`\label{def:kummer_power_class_tower}`). -/
noncomputable def cyclotomicNormKummerLevelChange (K : Type*) [Field K] {m k : ℕ} (h : m ∣ k) :
    Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K k)) →*
      Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K m)) :=
  AddMonoidHom.toMultiplicative (explicitCoeff1 (AbsoluteGaloisGroup K) (KummerCoeff K k)
    (kummerCoeffPow K h) continuous_of_discreteTopology)

/-- Level reduction maps `kummerMap K k hk a` to `kummerMap K m hm a`
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem cyclotomicNormKummerLevelChange_kummerMap {K : Type*} [Field K] {m k : ℕ} (h : m ∣ k)
    (hk : IsUnit (k : K)) (a : Kˣ) :
    cyclotomicNormKummerLevelChange K h (kummerMap K k hk a) =
      kummerMap K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hk) a :=
  Multiplicative.toAdd.injective (explicitCoeff1_kummerCoeffPow_kummerMap hk h a)

/-- Compatibility of `cyclotomicNormKummerLevelChange` with `TauCeti.kummerIso`
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem cyclotomicNormKummerLevelChange_kummerIso {K : Type*} [Field K] {m k : ℕ} (h : m ∣ k)
    (hk : IsUnit (k : K)) (x : powerClassQuotient Kˣ k) :
    cyclotomicNormKummerLevelChange K h (kummerIso K k hk x) =
      kummerIso K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hk)
        (cyclotomicNormPowerClassReduce h x) := by
  induction x using QuotientGroup.induction_on with
  | H a => rw [kummerIso_mk, cyclotomicNormPowerClassReduce_mk, kummerIso_mk,
      cyclotomicNormKummerLevelChange_kummerMap]

/-- Composite transition `H¹(G_L, μ_k) →* H¹(G_K, μ_m)` combining `kummerCor` and level reduction
(`\label{def:kummer_power_class_tower}`). -/
noncomputable def cyclotomicNormKummerCorStep (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K) {m k : ℕ} (h : m ∣ k) :
    Multiplicative (H1 (AbsoluteGaloisGroup L) (KummerCoeff L k)) →*
      Multiplicative (H1 (AbsoluteGaloisGroup K) (KummerCoeff K m)) :=
  (cyclotomicNormKummerLevelChange K h).comp (kummerCor K k L σ)

/-- **Kummer–corestriction–level-change compatibility** on units `b ∈ Lˣ`
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem cyclotomicNormKummerCorStep_kummerMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K) {m k : ℕ} (h : m ∣ k)
    (hk : IsUnit (k : L)) (b : Lˣ) :
    cyclotomicNormKummerCorStep K L σ h (kummerMap L k hk b) =
      kummerMap K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h)
        (isUnit_natCast_of_isUnit_natCast (algebraMap K L) hk)) (Algebra.normUnits K b) := by
  rw [cyclotomicNormKummerCorStep, MonoidHom.comp_apply, kummerCor_kummerMap,
    cyclotomicNormKummerLevelChange_kummerMap]

/-- Compatibility of `cyclotomicNormKummerCorStep` with `TauCeti.kummerIso`
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem cyclotomicNormKummerCorStep_kummerIso {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K) {m k : ℕ} (h : m ∣ k)
    (hk : IsUnit (k : L)) (x : powerClassQuotient Lˣ k) :
    cyclotomicNormKummerCorStep K L σ h (kummerIso L k hk x) =
      kummerIso K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h)
        (isUnit_natCast_of_isUnit_natCast (algebraMap K L) hk))
        (cyclotomicNormPowerClassReduce h (powerClassMap k (Algebra.normUnits K) x)) := by
  rw [cyclotomicNormKummerCorStep, MonoidHom.comp_apply, kummerIso_norm,
    cyclotomicNormKummerLevelChange_kummerIso]

/-- Propagation of `IsUnit (p : F 0)` to `IsUnit ((p ^ m : ℕ) : F n)` up an algebra tower
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem cyclotomicNormIsUnit_pow_tower_of_base {F : ℕ → Type*} [∀ n, CommRing (F n)]
    [∀ n, Algebra (F n) (F (n + 1))] {p : ℕ} (hp0 : IsUnit (p : F 0)) (n m : ℕ) :
    IsUnit ((p ^ m : ℕ) : F n) := by
  have hp_level : ∀ k : ℕ, IsUnit (p : F k) := fun k ↦ by
    induction k with
    | zero => exact hp0
    | succ k ih => simpa only [map_natCast] using ih.map (algebraMap (F k) (F (k + 1)))
  rw [Nat.cast_pow]
  exact (hp_level n).pow m

/-- Homomorphism from norm-compatible unit chains to Kummer cohomology chains in
`H¹(G_{F_n}, μ_{p ^ n})` (`\label{thm:kummer_corestriction_chain_compatibility}`). -/
noncomputable def circularChainToKummerChain {F : ℕ → Type*} [∀ n, Field (F n)]
    [∀ n, Algebra (F n) (F (n + 1))] [∀ n, FiniteDimensional (F n) (F (n + 1))]
    (σ : ∀ n, F (n + 1) →ₐ[F n] SeparableClosure (F n)) {p : ℕ} (hp0 : IsUnit (p : F 0)) :
    NormCompatibleChain (U := fun n ↦ (F n)ˣ) (fun n ↦ Algebra.normUnits (F n)) →*
      NormCompatibleChain
        (U := fun n ↦ Multiplicative (H1 (AbsoluteGaloisGroup (F n)) (KummerCoeff (F n) (p ^ n))))
        (fun n ↦ cyclotomicNormKummerCorStep (F n) (F (n + 1)) (σ n)
          (pow_dvd_pow p (Nat.le_succ n))) :=
  NormCompatibleChain.mapHom (U := fun n ↦ (F n)ˣ)
    (V := fun n ↦ Multiplicative (H1 (AbsoluteGaloisGroup (F n)) (KummerCoeff (F n) (p ^ n))))
    (fun n ↦ kummerMap (F n) (p ^ n) (cyclotomicNormIsUnit_pow_tower_of_base hp0 n n))
    fun n x ↦ (cyclotomicNormKummerCorStep_kummerMap (σ n) (pow_dvd_pow p (Nat.le_succ n))
      (cyclotomicNormIsUnit_pow_tower_of_base hp0 (n + 1) (n + 1)) x).symm

/-- Shifted Kummer chain homomorphism landing in `H¹(G_{F_n}, μ_{p ^ (n + 1)})`
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
noncomputable def circularChainToKummerChainSucc {F : ℕ → Type*} [∀ n, Field (F n)]
    [∀ n, Algebra (F n) (F (n + 1))] [∀ n, FiniteDimensional (F n) (F (n + 1))]
    (σ : ∀ n, F (n + 1) →ₐ[F n] SeparableClosure (F n)) {p : ℕ} (hp0 : IsUnit (p : F 0)) :
    NormCompatibleChain (U := fun n ↦ (F n)ˣ) (fun n ↦ Algebra.normUnits (F n)) →*
      NormCompatibleChain (U := fun n ↦ Multiplicative
          (H1 (AbsoluteGaloisGroup (F n)) (KummerCoeff (F n) (p ^ (n + 1)))))
        (fun n ↦ cyclotomicNormKummerCorStep (F n) (F (n + 1)) (σ n)
          (pow_dvd_pow p (Nat.le_succ (n + 1)))) :=
  NormCompatibleChain.mapHom (U := fun n ↦ (F n)ˣ)
    (V := fun n ↦ Multiplicative
      (H1 (AbsoluteGaloisGroup (F n)) (KummerCoeff (F n) (p ^ (n + 1)))))
    (fun n ↦ kummerMap (F n) (p ^ (n + 1))
      (cyclotomicNormIsUnit_pow_tower_of_base hp0 n (n + 1)))
    fun n x ↦ (cyclotomicNormKummerCorStep_kummerMap (σ n)
      (pow_dvd_pow p (Nat.le_succ (n + 1)))
      (cyclotomicNormIsUnit_pow_tower_of_base hp0 (n + 1) (n + 2)) x).symm

/-- **Projective Kummer isomorphism** between compatible power-quotient chains and Galois
cohomology chains (`\label{thm:kummer_corestriction_chain_compatibility}`). -/
noncomputable def circularChainKummerMulEquiv {F : ℕ → Type*} [∀ n, Field (F n)]
    [∀ n, Algebra (F n) (F (n + 1))] [∀ n, FiniteDimensional (F n) (F (n + 1))]
    (σ : ∀ n, F (n + 1) →ₐ[F n] SeparableClosure (F n)) {p : ℕ} (hp0 : IsUnit (p : F 0)) :
    NormCompatibleChain (U := fun n ↦ powerClassQuotient (F n)ˣ (p ^ n))
        (cyclotomicNormPowerClassStep (U := fun n ↦ (F n)ˣ) p (fun n ↦ Algebra.normUnits (F n))) ≃*
      NormCompatibleChain
        (U := fun n ↦ Multiplicative (H1 (AbsoluteGaloisGroup (F n)) (KummerCoeff (F n) (p ^ n))))
        (fun n ↦ cyclotomicNormKummerCorStep (F n) (F (n + 1)) (σ n)
          (pow_dvd_pow p (Nat.le_succ n))) :=
  NormCompatibleChain.mapMulEquiv (U := fun n ↦ powerClassQuotient (F n)ˣ (p ^ n))
    (V := fun n ↦ Multiplicative (H1 (AbsoluteGaloisGroup (F n)) (KummerCoeff (F n) (p ^ n))))
    (fun n ↦ kummerIso (F n) (p ^ n) (cyclotomicNormIsUnit_pow_tower_of_base hp0 n n))
    fun n x ↦ (cyclotomicNormKummerCorStep_kummerIso (σ n) (pow_dvd_pow p (Nat.le_succ n))
      (cyclotomicNormIsUnit_pow_tower_of_base hp0 (n + 1) (n + 1)) x).symm

/-- Shifted projective Kummer isomorphism for exponent `p ^ (n + 1)` at level `n`
(`\label{thm:kummer_corestriction_chain_compatibility}`). -/
noncomputable def circularChainKummerMulEquivSucc {F : ℕ → Type*} [∀ n, Field (F n)]
    [∀ n, Algebra (F n) (F (n + 1))] [∀ n, FiniteDimensional (F n) (F (n + 1))]
    (σ : ∀ n, F (n + 1) →ₐ[F n] SeparableClosure (F n)) {p : ℕ} (hp0 : IsUnit (p : F 0)) :
    NormCompatibleChain (U := fun n ↦ powerClassQuotient (F n)ˣ (p ^ (n + 1)))
        (cyclotomicNormPowerClassStepSucc (U := fun n ↦ (F n)ˣ) p
          (fun n ↦ Algebra.normUnits (F n))) ≃*
      NormCompatibleChain (U := fun n ↦ Multiplicative
          (H1 (AbsoluteGaloisGroup (F n)) (KummerCoeff (F n) (p ^ (n + 1)))))
        (fun n ↦ cyclotomicNormKummerCorStep (F n) (F (n + 1)) (σ n)
          (pow_dvd_pow p (Nat.le_succ (n + 1)))) :=
  NormCompatibleChain.mapMulEquiv (U := fun n ↦ powerClassQuotient (F n)ˣ (p ^ (n + 1)))
    (V := fun n ↦ Multiplicative
      (H1 (AbsoluteGaloisGroup (F n)) (KummerCoeff (F n) (p ^ (n + 1)))))
    (fun n ↦ kummerIso (F n) (p ^ (n + 1))
      (cyclotomicNormIsUnit_pow_tower_of_base hp0 n (n + 1)))
    fun n x ↦ (cyclotomicNormKummerCorStep_kummerIso (σ n)
      (pow_dvd_pow p (Nat.le_succ (n + 1)))
      (cyclotomicNormIsUnit_pow_tower_of_base hp0 (n + 1) (n + 2)) x).symm

/-- Factorization of `circularChainToKummerChain` through `circularChainToPowerClassChain` and
`circularChainKummerMulEquiv` (`\label{thm:kummer_corestriction_chain_compatibility}`). -/
theorem circularChainKummerMulEquiv_comp_powerClass {F : ℕ → Type*} [∀ n, Field (F n)]
    [∀ n, Algebra (F n) (F (n + 1))] [∀ n, FiniteDimensional (F n) (F (n + 1))]
    (σ : ∀ n, F (n + 1) →ₐ[F n] SeparableClosure (F n)) {p : ℕ} (hp0 : IsUnit (p : F 0)) :
    (circularChainKummerMulEquiv σ hp0).toMonoidHom.comp
        (circularChainToPowerClassChain (U := fun n ↦ (F n)ˣ) p
          (fun n ↦ Algebra.normUnits (F n))) =
      circularChainToKummerChain σ hp0 := by
  apply MonoidHom.ext
  intro c
  apply NormCompatibleChain.ext_term
  intro n
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change kummerIso (F n) (p ^ n) (cyclotomicNormIsUnit_pow_tower_of_base hp0 n n)
      (powerClassHom (F n)ˣ (p ^ n) (c.term n)) =
    kummerMap (F n) (p ^ n) (cyclotomicNormIsUnit_pow_tower_of_base hp0 n n) (c.term n)
  rw [powerClassHom_apply, kummerIso_mk]
end PowerClassAndKummerChains

/-! ## 4. Concrete zero-axiom ground producers and arithmetic sharpness -/

section GroundProducers
open TauCeti TauCeti.ContCohomology

/-- Equivalence between `G` and constant chains under `id`
(`\label{prop:norm_chain_ground_producers}`). -/
def NormCompatibleChain.constMulEquiv (G : Type*) [CommGroup G] :
    G ≃* NormCompatibleChain (U := fun _ ↦ G) (fun _ : ℕ ↦ MonoidHom.id G) where
  toFun g := ⟨fun _ ↦ g, fun _ ↦ rfl⟩
  invFun c := c.term 0
  left_inv _ := rfl
  right_inv c := NormCompatibleChain.ext_term fun n ↦
    (c.transition_term (Nat.zero_le n)).symm.trans (by
      have htriv : ∀ k, cyclotomicNormTransition (U := fun _ ↦ G)
          (fun _ : ℕ ↦ MonoidHom.id G) (Nat.zero_le k) = MonoidHom.id G := fun k ↦ by
        induction k with
        | zero => exact cyclotomicNormTransition_self _ 0
        | succ k ih =>
          rw [show Nat.zero_le (k + 1) = Nat.le_succ_of_le (Nat.zero_le k) from rfl,
            cyclotomicNormTransition_succ _ (Nat.zero_le k), ih, MonoidHom.comp_id]
      rw [htriv n, MonoidHom.id_apply])
  map_mul' _ _ := rfl

/-- **Ground Producer 1**: constant rational unit chain `(2, 2, ...)` in `ℚˣ`
(`\label{prop:norm_chain_ground_producers}`). -/
def circularChainConstRatTwo :
    NormCompatibleChain (U := fun _ ↦ ℚˣ) (fun _ : ℕ ↦ MonoidHom.id ℚˣ) :=
  NormCompatibleChain.constMulEquiv ℚˣ (Units.mk0 (2 : ℚ) (by norm_num))

/-- `circularChainConstRatTwo` is nontrivial (`\label{prop:norm_chain_ground_producers}`). -/
theorem circularChainConstRatTwo_ne_one : circularChainConstRatTwo ≠ 1 := by
  intro h
  have h0 : ((circularChainConstRatTwo.term 0 : ℚˣ) : ℚ) = 1 :=
    congrArg (fun c : NormCompatibleChain (U := fun _ ↦ ℚˣ) _ ↦ ((c.term 0 : ℚˣ) : ℚ)) h
  change (2 : ℚ) = 1 at h0
  norm_num at h0

/-- `circularChainConstRatTwo` has infinite multiplicative order
(`\label{prop:norm_chain_ground_producers}`). -/
theorem circularChainConstRatTwo_pow_ne_one {k : ℕ} (hk : k ≠ 0) :
    circularChainConstRatTwo ^ k ≠ 1 := by
  intro h
  have h0 : (((circularChainConstRatTwo ^ k).term 0 : ℚˣ) : ℚ) = 1 :=
    congrArg (fun c : NormCompatibleChain (U := fun _ ↦ ℚˣ) _ ↦ ((c.term 0 : ℚˣ) : ℚ)) h
  rw [NormCompatibleChain.term_pow, Units.val_pow_eq_pow_val] at h0
  change (2 : ℚ) ^ k = 1 at h0
  linarith [one_lt_pow₀ (show (1 : ℚ) < 2 by norm_num) hk]

/-- Transition `μ_{p ^ (n + 2)}(R) →* μ_{p ^ (n + 1)}(R)` raising roots of unity to `p`
(`\label{prop:norm_chain_ground_producers}`). -/
def cyclotomicNormRootsOfUnityPow (p : ℕ) {R : Type*} [CommMonoid R] (n : ℕ) :
    rootsOfUnity (p ^ (n + 2)) R →* rootsOfUnity (p ^ (n + 1)) R where
  toFun ζ := ⟨(ζ : Rˣ) ^ p, by
    rw [mem_rootsOfUnity, ← pow_mul, mul_comm p, ← pow_succ]
    exact (mem_rootsOfUnity _ _).mp ζ.2⟩
  map_one' := Subtype.ext (one_pow p)
  map_mul' x y := Subtype.ext (mul_pow (x : Rˣ) (y : Rˣ) p)

/-- Distinguished complex `e`-th root of unity `exp(2πi / e)`
(`\label{prop:norm_chain_ground_producers}`). -/
noncomputable def cyclotomicNormComplexExpRoot (e : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / e)

/-- Canonical `p`-power compatibility `(exp(2πi / p ^ (n + 2))) ^ p = exp(2πi / p ^ (n + 1))`
(`\label{prop:norm_chain_ground_producers}`). -/
theorem cyclotomicNormComplexExpRoot_pow_prime (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    cyclotomicNormComplexExpRoot (p ^ (n + 2)) ^ p =
      cyclotomicNormComplexExpRoot (p ^ (n + 1)) := by
  rw [cyclotomicNormComplexExpRoot, cyclotomicNormComplexExpRoot, ← Complex.exp_nat_mul]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpn0 : ((p : ℂ) ^ (n + 1)) ≠ 0 := pow_ne_zero (n + 1) hp0
  rw [Nat.cast_pow, Nat.cast_pow, pow_succ _ (n + 1)]
  field_simp [hp0, hpn0]

/-- **Ground Producer 2**: canonical choice-free `p`-power root-of-unity chain in
`rootsOfUnity (p ^ (n + 1)) ℂ` (`\label{prop:norm_chain_ground_producers}`). -/
noncomputable def circularChainComplexRootOfUnity (p : ℕ) [hp : Fact p.Prime] :
    NormCompatibleChain (U := fun n ↦ rootsOfUnity (p ^ (n + 1)) ℂ)
      (cyclotomicNormRootsOfUnityPow p (R := ℂ)) where
  term n :=
    (Complex.isPrimitiveRoot_exp (p ^ (n + 1)) (pow_ne_zero (n + 1) hp.out.ne_zero)).toRootsOfUnity
  map_term_succ n := Subtype.ext (Units.ext (cyclotomicNormComplexExpRoot_pow_prime p n))

/-- `circularChainComplexRootOfUnity p` is nontrivial
(`\label{prop:norm_chain_ground_producers}`). -/
theorem circularChainComplexRootOfUnity_ne_one (p : ℕ) [hp : Fact p.Prime] :
    circularChainComplexRootOfUnity p ≠ 1 := by
  intro h
  have h0 : ((((circularChainComplexRootOfUnity p).term 0 : rootsOfUnity (p ^ 1) ℂ) : ℂˣ) : ℂ) =
      1 := congrArg (fun c : NormCompatibleChain
        (U := fun n ↦ rootsOfUnity (p ^ (n + 1)) ℂ) _ ↦
        (((c.term 0 : rootsOfUnity (p ^ 1) ℂ) : ℂˣ) : ℂ)) h
  change Complex.exp (2 * Real.pi * Complex.I / ((p ^ 1 : ℕ) : ℂ)) = 1 at h0
  exact (Complex.isPrimitiveRoot_exp (p ^ 1) (pow_ne_zero 1 hp.out.ne_zero)).ne_one
    (by simpa only [pow_one] using hp.out.one_lt) h0

/-- `circularChainComplexRootOfUnity p` is torsion-free in the projective limit
(`\label{prop:norm_chain_ground_producers}`). -/
theorem circularChainComplexRootOfUnity_pow_ne_one (p : ℕ) [hp : Fact p.Prime]
    {k : ℕ} (hk : k ≠ 0) : circularChainComplexRootOfUnity p ^ k ≠ 1 := by
  intro h
  have hk_val : ((((circularChainComplexRootOfUnity p ^ k).term k :
      rootsOfUnity (p ^ (k + 1)) ℂ) : ℂˣ) : ℂ) = 1 :=
    congrArg (fun c : NormCompatibleChain
      (U := fun n ↦ rootsOfUnity (p ^ (n + 1)) ℂ) _ ↦
      (((c.term k : rootsOfUnity (p ^ (k + 1)) ℂ) : ℂˣ) : ℂ)) h
  rw [NormCompatibleChain.term_pow] at hk_val
  change Complex.exp (2 * Real.pi * Complex.I / ((p ^ (k + 1) : ℕ) : ℂ)) ^ k = 1 at hk_val
  have hlt : k < p ^ (k + 1) := lt_trans (Nat.lt_pow_self hp.out.one_lt)
    (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self k))
  exact (Complex.isPrimitiveRoot_exp (p ^ (k + 1))
    (pow_ne_zero (k + 1) hp.out.ne_zero)).pow_ne_one_of_pos_of_lt hk hlt hk_val

/-- **Ground Producer 3**: non-constant radical chain `n ↦ exp(1 / p ^ n)` in `ℂˣ`
(`\label{prop:norm_chain_ground_producers}`). -/
noncomputable def circularChainComplexExpReal (p : ℕ) [hp : Fact p.Prime] :
    NormCompatibleChain (U := fun _ ↦ ℂˣ) (fun _ : ℕ ↦ (powMonoidHom p : ℂˣ →* ℂˣ)) where
  term n := Units.mk0 (Complex.exp (1 / (p : ℂ) ^ n)) (Complex.exp_ne_zero _)
  map_term_succ n := by
    apply Units.ext
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0,
      ← Complex.exp_nat_mul]
    congr 1
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hpn0 : ((p : ℂ) ^ n) ≠ 0 := pow_ne_zero n hp0
    rw [pow_succ]
    field_simp [hp0, hpn0]

/-- `circularChainComplexExpReal p` is nontrivial (`\label{prop:norm_chain_ground_producers}`). -/
theorem circularChainComplexExpReal_ne_one (p : ℕ) [Fact p.Prime] :
    circularChainComplexExpReal p ≠ 1 := by
  intro h
  have h0 : (((circularChainComplexExpReal p).term 0 : ℂˣ) : ℂ) = 1 :=
    congrArg (fun c : NormCompatibleChain (U := fun _ ↦ ℂˣ) _ ↦ ((c.term 0 : ℂˣ) : ℂ)) h
  change Complex.exp (1 / (p : ℂ) ^ 0) = 1 at h0
  rw [pow_zero, div_one, ← Complex.ofReal_one, ← Complex.ofReal_exp] at h0
  linarith [Complex.ofReal_injective h0, Real.one_lt_exp_iff.mpr zero_lt_one]

/-- `circularChainComplexExpReal p` is non-constant (`term 1 ≠ term 0`)
(`\label{prop:norm_chain_ground_producers}`). -/
theorem circularChainComplexExpReal_nonconstant (p : ℕ) [hp : Fact p.Prime] :
    (circularChainComplexExpReal p).term 1 ≠ (circularChainComplexExpReal p).term 0 := by
  intro h
  have hval : Complex.exp (1 / (p : ℂ) ^ 1) = Complex.exp (1 / (p : ℂ) ^ 0) :=
    congrArg Units.val h
  rw [show (1 / (p : ℂ) ^ 1) = ((1 / (p : ℝ) : ℝ) : ℂ) by simp,
    show (1 / (p : ℂ) ^ 0) = ((1 : ℝ) : ℂ) by simp, ← Complex.ofReal_exp,
    ← Complex.ofReal_exp] at hval
  have hinj : (1 : ℝ) / (p : ℝ) = 1 := Real.exp_injective (Complex.ofReal_injective hval)
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hmul := congrArg (· * (p : ℝ)) hinj
  rw [div_mul_cancel₀ 1 (by linarith), one_mul] at hmul
  linarith

/-- **Ground Producer 4**: canonical inverted-prime unit chain in `(Localization.Away (p : ℤ))ˣ`
(`\label{prop:norm_chain_ground_producers}`). -/
noncomputable def circularChainLocalizationAwayIntPrime (p : ℕ) :
    NormCompatibleChain (U := fun _ ↦ (Localization.Away (p : ℤ))ˣ)
      (fun _ : ℕ ↦ MonoidHom.id (Localization.Away (p : ℤ))ˣ) :=
  NormCompatibleChain.constMulEquiv _
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : ℤ)) (p : ℤ)).unit

/-- `circularChainLocalizationAwayIntPrime p` is nontrivial in `(ℤ[1/p])ˣ`
(`\label{prop:norm_chain_ground_producers}`). -/
theorem circularChainLocalizationAwayIntPrime_ne_one (p : ℕ) [hp : Fact p.Prime] :
    circularChainLocalizationAwayIntPrime p ≠ 1 := by
  intro h
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away (p : ℤ))) :=
    IsLocalization.injective (Localization.Away (p : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hp0)
  have h0 : (((circularChainLocalizationAwayIntPrime p).term 0 :
      (Localization.Away (p : ℤ))ˣ) : Localization.Away (p : ℤ)) = 1 :=
    congrArg (fun c : NormCompatibleChain (U := fun _ ↦ (Localization.Away (p : ℤ))ˣ) _ ↦
      ((c.term 0 : (Localization.Away (p : ℤ))ˣ) : Localization.Away (p : ℤ))) h
  change (((IsLocalization.Away.algebraMap_isUnit (p : ℤ)).unit :
      (Localization.Away (p : ℤ))ˣ) : Localization.Away (p : ℤ)) = 1 at h0
  rw [IsUnit.unit_spec, ← map_one (algebraMap ℤ _)] at h0
  have hp1 : (p : ℤ) = 1 := hinj h0
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := Nat.ofNat_le_cast.mpr hp.out.two_le
  omega

/-- **Ground Producer 5**: rational prime chain in `ℚˣ` along `Algebra.normUnits ℚ`
(`\label{prop:norm_chain_ground_producers}`). -/
noncomputable def circularChainRatPrimeNorm (p : ℕ) [hp : Fact p.Prime] :
    NormCompatibleChain (U := fun _ ↦ ℚˣ) (fun _ : ℕ ↦ Algebra.normUnits ℚ (S := ℚ)) where
  term _ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  map_term_succ _ := Units.ext (by
    rw [Algebra.coe_normUnits, Algebra.norm_self (R := ℚ), MonoidHom.id_apply])

private lemma not_exists_rat_pow_eq_prime {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ b : ℚˣ, (b : ℚ) ^ k = (p : ℚ) := by
  rintro ⟨b, hb⟩
  have hden_ne : (b : ℚ).den ≠ 0 := (b : ℚ).den_nz
  have hq : (((b : ℚ).num : ℚ) / ((b : ℚ).den : ℚ)) ^ k = (p : ℚ) := by rwa [Rat.num_div_den]
  rw [div_pow, div_eq_iff (pow_ne_zero k (Nat.cast_ne_zero.mpr hden_ne))] at hq
  have hnat := congrArg Int.natAbs (show (b : ℚ).num ^ k = (p : ℤ) * ((b : ℚ).den : ℤ) ^ k by
    exact_mod_cast hq)
  rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    Int.natAbs_natCast] at hnat
  have hfac := congrArg (fun m : ℕ ↦ m.factorization p) hnat
  rw [Nat.factorization_pow, Nat.factorization_mul hp.ne_zero (pow_ne_zero k hden_ne),
    Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hp.factorization_self, smul_eq_mul,
    smul_eq_mul] at hfac
  have hdvd : k ∣ 1 := ⟨(b : ℚ).num.natAbs.factorization p - (b : ℚ).den.factorization p, by
    have hle : (b : ℚ).den.factorization p ≤ (b : ℚ).num.natAbs.factorization p := by nlinarith
    rw [Nat.mul_sub_left_distrib]
    omega⟩
  exact absurd (Nat.le_of_dvd one_pos hdvd) (by omega)

/-- Applying `circularChainToKummerChainSucc` to `circularChainRatPrimeNorm p` yields a nontrivial
compatible Galois cohomology chain (`\label{prop:norm_chain_ground_producers}`). -/
theorem circularChainRatPrimeKummerSucc_ne_one (p : ℕ) [hp : Fact p.Prime] :
    circularChainToKummerChainSucc (F := fun _ ↦ ℚ)
      (fun _ ↦ Algebra.ofId ℚ (SeparableClosure ℚ))
      (IsUnit.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      (circularChainRatPrimeNorm p) ≠ 1 := by
  intro h
  have h0 := congrArg (fun c : NormCompatibleChain
    (U := fun n ↦ Multiplicative
      (H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ (p ^ (n + 1))))) _ ↦ c.term 0) h
  simp only [circularChainToKummerChainSucc, NormCompatibleChain.mapHom_apply_term,
    NormCompatibleChain.term_one] at h0
  obtain ⟨b, hb⟩ := (kummerMap_eq_one_iff _ _).mp h0
  have hb_val : (b : ℚ) ^ p = (p : ℚ) := by
    simpa only [zero_add, pow_one, Units.val_pow_eq_pow_val, circularChainRatPrimeNorm,
      Units.val_mk0] using congrArg Units.val hb
  exact not_exists_rat_pow_eq_prime hp.out hp.out.two_le ⟨b, hb_val⟩
end GroundProducers

section SharpnessCounterexamples
open TauCeti

/-- A constant sequence `n ↦ u` is compatible under `x ↦ x ^ p` (`p ≥ 1`) iff `u ^ (p - 1) = 1`
(`\label{thm:norm_chain_sharpness_counterexamples}`). -/
theorem cyclotomicNormConstChain_pow_iff {G : Type*} [CommGroup G] {p : ℕ} (hp : 1 ≤ p) (u : G) :
    (∀ n : ℕ, (powMonoidHom p : G →* G) ((fun _ : ℕ ↦ u) (n + 1)) = (fun _ : ℕ ↦ u) n) ↔
      u ^ (p - 1) = 1 := by
  simp only [powMonoidHom_apply, forall_const]
  refine ⟨fun h ↦ mul_right_cancel (b := u)
    (by rw [← pow_succ, Nat.sub_add_cancel hp, one_mul, h]), fun h ↦ ?_⟩
  rw [← Nat.sub_add_cancel hp, pow_succ, h, one_mul]

/-- In a degree-`p` field extension `L / K` (`p ≥ 1`), `u ^ (p - 1) ≠ 1` implies
`Algebra.normUnits K (map u) ≠ u` (`\label{thm:norm_chain_sharpness_counterexamples}`). -/
theorem cyclotomicNormNot_constChain_fieldNorm_of_pow_ne {K L : Type*} [Field K] [Field L]
    [Algebra K L] {p : ℕ} (hp : 1 ≤ p) (hdeg : Module.finrank K L = p) {u : Kˣ}
    (hu : u ^ (p - 1) ≠ 1) :
    Algebra.normUnits K (Units.map (algebraMap K L : K →* L) u) ≠ u := by
  rw [Algebra.normUnits_unitsMap_algebraMap, hdeg]
  exact fun hpow ↦ hu ((cyclotomicNormConstChain_pow_iff hp u).mp fun _ ↦ hpow)

/-- Concrete sharpness counterexample in `ℚˣ`: `2` never forms a constant chain under `x ↦ x ^ p`
(`\label{thm:norm_chain_sharpness_counterexamples}`). -/
theorem cyclotomicNormNot_constChain_ratTwo_pow (p : ℕ) [hp : Fact p.Prime] :
    ¬ ∃ c : NormCompatibleChain (U := fun _ ↦ ℚˣ) (fun _ : ℕ ↦ (powMonoidHom p : ℚˣ →* ℚˣ)),
      c.term 0 = Units.mk0 (2 : ℚ) (by norm_num) ∧
        c.term 1 = Units.mk0 (2 : ℚ) (by norm_num) := by
  rintro ⟨c, h0, h1⟩
  have hstep := c.map_term_succ 0
  rw [h0, h1, powMonoidHom_apply] at hstep
  have hval : (2 : ℚ) ^ p = (2 : ℚ) := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hstep
  linarith [pow_lt_pow_right₀ (show (1 : ℚ) < 2 by norm_num) hp.out.one_lt, pow_one (2 : ℚ)]

private lemma nat_eq_one_of_forall_prime_pow_eq {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hroot : ∀ n : ℕ, ∃ a b : ℕ, b ≠ 0 ∧ a.Coprime b ∧ a ^ (p ^ n) = m * b ^ (p ^ n)) :
    m = 1 := by
  by_contra hm1
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hm1
  let v := m.factorization q
  have hv1 : 1 ≤ v := (hq_prime.dvd_iff_one_le_factorization hm0).mp hq_dvd
  obtain ⟨a, b, hb0, _, heq⟩ := hroot v
  have hfac := congrArg (fun x : ℕ ↦ x.factorization q) heq
  rw [Nat.factorization_pow, Nat.factorization_mul hm0 (pow_ne_zero _ hb0),
    Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hfac
  have hdvd_v : p ^ v ∣ v := ⟨a.factorization q - b.factorization q, by
    change m.factorization q = _
    have hle : b.factorization q ≤ a.factorization q := by nlinarith [pow_pos hp.pos v]
    rw [Nat.mul_sub_left_distrib]
    omega⟩
  exact Nat.not_le_of_gt (Nat.lt_pow_self hp.one_lt)
    (Nat.le_of_dvd (Nat.lt_of_lt_of_le zero_lt_one hv1) hdvd_v)

private lemma rat_pow_cross_natAbs {r s : ℚ} {e : ℕ} (h : r ^ e = s) :
    r.num.natAbs ^ e * s.den = s.num.natAbs * r.den ^ e := by
  have hrat : ((r.num : ℚ) / (r.den : ℚ)) ^ e = (s.num : ℚ) / (s.den : ℚ) := by
    rwa [Rat.num_div_den, Rat.num_div_den]
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr r.den_nz))
    (Nat.cast_ne_zero.mpr s.den_nz)] at hrat
  have hnat := congrArg Int.natAbs
    (show r.num ^ e * (s.den : ℤ) = s.num * (r.den : ℤ) ^ e by exact_mod_cast hrat)
  simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using hnat

/-- **Universal `p`-power norm rigidity in `ℚˣ`**: every chain `c` in `ℚˣ` under `x ↦ x ^ p`
satisfies `(c.term 0 : ℚ) = 1` or `(c.term 0 : ℚ) = -1`
(`\label{thm:norm_chain_sharpness_counterexamples}`). -/
theorem cyclotomicNormRat_pow_chain_eq_one_or_neg_one (p : ℕ) [hp : Fact p.Prime]
    (c : NormCompatibleChain (U := fun _ ↦ ℚˣ) (fun _ : ℕ ↦ (powMonoidHom p : ℚˣ →* ℚˣ))) :
    ((c.term 0 : ℚˣ) : ℚ) = 1 ∨ ((c.term 0 : ℚˣ) : ℚ) = -1 := by
  have hiter : ∀ n : ℕ, ((c.term n : ℚˣ) : ℚ) ^ (p ^ n) = ((c.term 0 : ℚˣ) : ℚ) := fun n ↦ by
    have htr := c.transition_term (Nat.zero_le n)
    suffices hhom : ∀ k : ℕ, cyclotomicNormTransition (U := fun _ ↦ ℚˣ)
        (fun _ : ℕ ↦ (powMonoidHom p : ℚˣ →* ℚˣ)) (Nat.zero_le k) = powMonoidHom (p ^ k) by
      rw [hhom n, powMonoidHom_apply] at htr
      simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val htr
    intro k
    induction k with
    | zero =>
      ext x
      rw [cyclotomicNormTransition_self, MonoidHom.id_apply, pow_zero, powMonoidHom_apply, pow_one]
    | succ k ih =>
      ext x
      rw [show Nat.zero_le (k + 1) = Nat.le_succ_of_le (Nat.zero_le k) from rfl,
        cyclotomicNormTransition_succ _ (Nat.zero_le k), MonoidHom.comp_apply, ih,
        powMonoidHom_apply, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul, mul_comm, pow_succ]
  set q0 : ℚ := ((c.term 0 : ℚˣ) : ℚ)
  have hnum_abs_ne : q0.num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (c.term 0).ne_zero)
  have hden_eq_one : q0.den = 1 := by
    refine nat_eq_one_of_forall_prime_pow_eq q0.den_nz hp.out fun n ↦ ?_
    let qn : ℚ := ((c.term n : ℚˣ) : ℚ)
    have hnat := rat_pow_cross_natAbs (hiter n)
    have hdvd_den : qn.den ^ (p ^ n) ∣ q0.den :=
      ((qn.reduced.pow_left (p ^ n)).pow_right (p ^ n)).symm.dvd_of_dvd_mul_left
        ⟨q0.num.natAbs, hnat.trans (mul_comm _ _)⟩
    have hq0_den_eq : q0.den = qn.den ^ (p ^ n) :=
      Nat.dvd_antisymm (q0.reduced.symm.dvd_of_dvd_mul_left
        ⟨qn.num.natAbs ^ (p ^ n), by linarith⟩) hdvd_den
    exact ⟨qn.den, 1, one_ne_zero, Nat.coprime_one_right _, by rw [one_pow, mul_one, hq0_den_eq]⟩
  have hnum_eq_one : q0.num.natAbs = 1 := by
    refine nat_eq_one_of_forall_prime_pow_eq hnum_abs_ne hp.out fun n ↦ ?_
    let qn : ℚ := ((c.term n : ℚˣ) : ℚ)
    have hnat := rat_pow_cross_natAbs (hiter n)
    rw [hden_eq_one, mul_one] at hnat
    exact ⟨qn.num.natAbs, qn.den, qn.den_nz, qn.reduced, hnat⟩
  have hq0_int : q0 = (q0.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q0, hden_eq_one, Nat.cast_one, div_one]
  rcases Int.natAbs_eq q0.num with hpos | hneg
  · exact Or.inl (by rw [hq0_int, hpos, hnum_eq_one, Nat.cast_one, Int.cast_one])
  · exact Or.inr (by rw [hq0_int, hneg, hnum_eq_one, Nat.cast_one, Int.cast_neg, Int.cast_one])

/-- At `p = 2`, every chain in `ℚˣ` under `x ↦ x ^ 2` equals `1`
(`\label{thm:norm_chain_sharpness_counterexamples}`). -/
theorem cyclotomicNormRat_two_pow_chain_eq_one
    (c : NormCompatibleChain (U := fun _ ↦ ℚˣ) (fun _ : ℕ ↦ (powMonoidHom 2 : ℚˣ →* ℚˣ))) :
    c = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ext n
  let c_shift := NormCompatibleChain.shiftHom (U := fun _ ↦ ℚˣ)
    (fun _ : ℕ ↦ (powMonoidHom 2 : ℚˣ →* ℚˣ)) n c
  have hor := cyclotomicNormRat_pow_chain_eq_one_or_neg_one 2 c_shift
  change ((c.term n : ℚˣ) : ℚ) = 1 ∨ ((c.term n : ℚˣ) : ℚ) = -1 at hor
  rcases hor with h1 | hneg1
  · exact h1
  · exfalso
    have hsq : ((c.term n : ℚˣ) : ℚ) = ((c.term (n + 1) : ℚˣ) : ℚ) ^ 2 := by
      simpa only [powMonoidHom_apply, Units.val_pow_eq_pow_val] using
        congrArg Units.val (c.map_term_succ n).symm
    rw [hneg1] at hsq
    linarith [sq_nonneg ((c.term (n + 1) : ℚˣ) : ℚ)]

/-- **Universal prime-power non-invertibility in cyclotomic integers**: `1 - zeta (p ^ (k + 1)) ^ j`
is never a unit in `TauCeti.Cyclotomic (p ^ (k + 1))`
(`\label{thm:norm_chain_sharpness_counterexamples}`). -/
theorem cyclotomicNormNot_isUnit_one_sub_zeta_prime_pow (p : ℕ) [Fact p.Prime] (k j : ℕ) :
    ¬ IsUnit (1 - TauCeti.Cyclotomic.zeta (p ^ (k + 1)) ^ j) := by
  intro hu
  have hr : (Polynomial.cyclotomic (p ^ (k + 1)) ℤ).eval₂
      (Int.castRingHom (ZMod p)) (1 : ZMod p) = 0 := by
    rw [← Polynomial.eval_map, Polynomial.map_cyclotomic,
      Polynomial.eval_one_cyclotomic_prime_pow, CharP.cast_eq_zero]
  let φ : TauCeti.Cyclotomic (p ^ (k + 1)) →+* ZMod p :=
    TauCeti.Cyclotomic.evalRingHom (Int.castRingHom (ZMod p)) (1 : ZMod p) hr
  have hφ : φ (1 - TauCeti.Cyclotomic.zeta (p ^ (k + 1)) ^ j) = 0 := by
    rw [map_sub, map_one, map_pow, TauCeti.Cyclotomic.evalRingHom_zeta, one_pow, sub_self]
  exact not_isUnit_zero (hφ ▸ hu.map φ)

/-- Explicit sharpness contrast between prime-power conductor `4` and composite conductor `6`
(`\label{thm:norm_chain_sharpness_counterexamples}`). -/
theorem cyclotomicNormContrast_zeta_four_vs_six :
    ¬ IsUnit (1 - TauCeti.Cyclotomic.zeta 4) ∧ IsUnit (1 - TauCeti.Cyclotomic.zeta 6) := by
  refine ⟨?_, ?_⟩
  · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h4 := cyclotomicNormNot_isUnit_one_sub_zeta_prime_pow 2 1 1
    rwa [pow_one] at h4
  · rw [show 1 - TauCeti.Cyclotomic.zeta 6 = -(TauCeti.Cyclotomic.zeta 6 - 1) by ring,
      IsUnit.neg_iff]
    exact TauCeti.Cyclotomic.isUnit_zeta_six_sub_one

/-- Sharpness of `m ∣ k` in `cyclotomicNormPowerSubgroup_le_of_dvd`: `(ℤˣ) ^ 3` is not contained
in `(ℤˣ) ^ 2` (`\label{thm:norm_chain_sharpness_counterexamples}`). -/
theorem cyclotomicNormNot_powerSubgroup_intUnits_three_le_two :
    ¬ (powerSubgroup ℤˣ 3 ≤ powerSubgroup ℤˣ 2) := by
  intro hle
  have hmem3 : (-1 : ℤˣ) ∈ powerSubgroup ℤˣ 3 :=
    (mem_powerSubgroup_iff (G := ℤˣ) 3).mpr ⟨-1, by decide⟩
  obtain ⟨u, hu⟩ := (mem_powerSubgroup_iff (G := ℤˣ) 2).mp (hle hmem3)
  have hval : ((u : ℤˣ) : ℤ) ^ 2 = -1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using congrArg Units.val hu
  linarith [sq_nonneg ((u : ℤˣ) : ℤ)]
end SharpnessCounterexamples

end AlgebraicKTheory
