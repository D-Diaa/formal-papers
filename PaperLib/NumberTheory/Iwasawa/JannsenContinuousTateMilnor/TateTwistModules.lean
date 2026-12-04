/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.DiscreteTowerMilnor
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.KummerSequences
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Tate-Twist Galois Modules, Higher Cyclotomic Weight Moduli, and Bockstein Sequences

Constructs `(ℤ / p^n ℤ)(i)`, `ℤ_p(i)`, `ℚ_p(i)`, and `(ℚ_p / ℤ_p)(i)` for every prime `p`,
integer twist `i : ℤ`, and continuous character `χ : G →ₜ* ℤ_[p]ˣ` under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.JannsenCohomology.TateTwistModPow`, `TateTwistPadicInt`,
  `TateTwistPadic`, `TateTwistPadicDiv`, `tateTwistTower`: the Tate-twist `G`-modules
  `(ℤ / p^n ℤ)(i)`, `ℤ_p(i)`, `ℚ_p(i)`, `(ℚ_p / ℤ_p)(i)`, and the discrete tower `((ℤ/p^n)(i))`.
* `PaperLib.NumberTheory.JannsenCohomology.cyclotomicWeightModulus`, `cyclotomicWeightExp`:
  the higher cyclotomic weight modulus `w_i^{(p)}(χ)`.

## Main results

* Identification `ℤ_p(i) ≃+ lim ((ℤ / p^n ℤ)(i))`, vanishing `H⁰_cont(G, ℤ_p(i)) = 0` for
  nontrivial `χ^i`, and `H⁰(G, (ℚ_p / ℤ_p)(i)) ≃+ ZMod (w_i^{(p)}(χ))`.
* Bockstein / universal-coefficient exact sequence
  `0 → H^k_cont(G, ℤ_p(i)) / p^n → H^k(G, (ℤ/p^n)(i)) → H^{k+1}_cont(G, ℤ_p(i))[p^n] → 0` and
  `H¹_cont(G, ℤ_p(i))_tors ≃+ H⁰(G, (ℚ_p / ℤ_p)(i))`.
* Exact evaluation of `w_i^{(p)}(ℚ)` for odd primes `p` and for `p = 2`.

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapter VII.
-/

public section
noncomputable section
namespace PaperLib.NumberTheory.JannsenCohomology
open CategoryTheory Opposite TauCeti
universe u v w
/-! ## Section 1: Tate-Twist Modules for All `i : ℤ` -/
section PadicHelpers
private lemma castHom_toZModPow {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤ n) (x : ℤ_[p]) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (PadicInt.toZModPow n x) =
      PadicInt.toZModPow m x := by
  rw [PadicInt.toZModPow_eq_natCast_appr, PadicInt.toZModPow_eq_natCast_appr, map_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (PadicInt.appr_modEq x h)
private lemma continuous_charZPow {p : ℕ} [Fact p.Prime] {G : Type v} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) :
    Continuous fun g : G ↦ ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) :=
  Units.continuous_val.comp ((continuous_zpow i).comp χ.continuous)
private lemma mul_charZPow_eq {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (g h : G) : ((χ (g * h) ^ i : ℤ_[p]ˣ) : ℤ_[p]) =
      ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * ((χ h ^ i : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [map_mul, mul_zpow, Units.val_mul]
private lemma isometry_padicInt_coe {p : ℕ} [Fact p.Prime] :
    Isometry (fun x : ℤ_[p] ↦ (x : ℚ_[p])) := Isometry.of_dist_eq fun _ _ ↦ rfl
private lemma padicInt_exists_eq_pow_valuation_mul_unit {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : x ≠ 0) : ∃ u : ℤ_[p]ˣ, x = (p : ℤ_[p]) ^ x.valuation * (u : ℤ_[p]) := by
  obtain ⟨u, hu⟩ := Padic.exists_eq_zpow_valuation_mul (PadicInt.coe_ne_zero.2 hx)
  refine ⟨u, PadicInt.coe_inj.1 ?_⟩
  rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, ← zpow_natCast,
    ← PadicInt.valuation_coe]; exact hu
private lemma padicInt_pow_dvd_iff_le_valuation {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0)
    (k : ℕ) : (p : ℤ_[p]) ^ k ∣ x ↔ k ≤ x.valuation := by
  obtain ⟨u, hu⟩ := padicInt_exists_eq_pow_valuation_mul_unit hx
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hk ↦ ⟨(p : ℤ_[p]) ^ (x.valuation - k) * (u : ℤ_[p]), ?_⟩⟩
  · have hq0 : q ≠ 0 := fun h0 ↦ hx (by rw [hq, h0, mul_zero])
    have hv := congrArg (·.valuation) hq; rw [PadicInt.valuation_p_pow_mul k q hq0] at hv; omega
  · rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]; exact hu
private def zmodPowMulHom (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    ZMod (p ^ m) →+ ZMod (p ^ n) := ZMod.lift (p ^ m)
  ⟨{ toFun := fun k ↦ ((p ^ (n - m) : ℕ) : ZMod (p ^ n)) * (k : ZMod (p ^ n)),
     map_zero' := by simp, map_add' := fun _ _ ↦ by push_cast; ring }, by
    change ((p ^ (n - m) : ℕ) : ZMod (p ^ n)) * (((p ^ m : ℕ) : ℤ) : ZMod (p ^ n)) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel h, ZMod.natCast_self]⟩
private lemma zmodPowMulHom_natCast (p : ℕ) {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    zmodPowMulHom p h (k : ZMod (p ^ m)) = ((p ^ (n - m) * k : ℕ) : ZMod (p ^ n)) := by
  rw [show (k : ZMod (p ^ m)) = ((k : ℤ) : ZMod (p ^ m)) by norm_cast, zmodPowMulHom,
    ZMod.lift_coe]; simp [Nat.cast_mul]
private lemma zmodPowMulHom_injective (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    Function.Injective (zmodPowMulHom p h) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  rw [injective_iff_map_eq_zero]; intro a ha
  rw [← ZMod.natCast_zmod_val a, zmodPowMulHom_natCast, ZMod.natCast_eq_zero_iff,
    show p ^ n = p ^ (n - m) * p ^ m by rw [← pow_add, Nat.sub_add_cancel h]] at ha
  rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos _)).1 ha
private lemma mem_range_zmodPowMulHom_iff (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    (y : ZMod (p ^ n)) : y ∈ Set.range (zmodPowMulHom p h) ↔ p ^ (n - m) ∣ y.val := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨q, hq⟩ ↦
    ⟨(q : ZMod (p ^ m)), by rw [zmodPowMulHom_natCast, ← hq, ZMod.natCast_zmod_val]⟩⟩
  rw [← ha, ← ZMod.natCast_zmod_val a, zmodPowMulHom_natCast, ZMod.val_natCast]
  exact (Nat.dvd_mod_iff (pow_dvd_pow p (Nat.sub_le n m))).2 (dvd_mul_right _ _)
private lemma zmodPowMulHom_mul_toZModPow (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    (a : ℤ_[p]) (x : ZMod (p ^ m)) : zmodPowMulHom p h (PadicInt.toZModPow m a * x) =
      PadicInt.toZModPow n a * zmodPowMulHom p h x := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ← castHom_toZModPow h a, PadicInt.toZModPow_eq_natCast_appr,
    map_natCast, ← Nat.cast_mul, zmodPowMulHom_natCast, zmodPowMulHom_natCast]; push_cast; ring
private lemma zmodPowMulHom_castHom (p : ℕ) [Fact p.Prime] (m n : ℕ) (x : ZMod (p ^ (m + 1))) :
    zmodPowMulHom p (Nat.le_add_left m n)
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) x) =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n + m))) (ZMod (p ^ (n + m)))
        (zmodPowMulHom p (Nat.le_add_left (m + 1) n) x) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, zmodPowMulHom_natCast, zmodPowMulHom_natCast,
    map_natCast, Nat.add_sub_cancel, Nat.add_sub_cancel]
private def intLinearOfAddHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {mA : Module ℤ A} {mB : Module ℤ B} (f : A →+ B) :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A B _ _ mA mB := by
  obtain rfl : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _; exact f.toIntLinearMap
private lemma intLinearOfAddHom_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {mA : Module ℤ A} {mB : Module ℤ B} (f : A →+ B) (x : A) :
    intLinearOfAddHom (mA := mA) (mB := mB) f x = f x := by
  obtain rfl : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _; rfl
end PadicHelpers
section CohomologyFunctoriality
variable {R : Type u} [Ring R] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]
  {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N] [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul G N]
  {P : Type w} [AddCommGroup P] [Module R P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [ContinuousConstSMul R P] [DistribMulAction G P] [SMulCommClass G R P] [ContinuousSMul G P]
private lemma contCochainComplexCoeffMap_f_apply (f : M →ₗ[R] N) (hf : Continuous f)
    (hef : ∀ g m, f (g • m) = g • f m) (k : ℕ) (c : ContCochain G M k) (g : Fin k → G) :
    (show ContCochain G N k from ((contCochainComplexCoeffMap R G f hf hef).f k).hom c) g =
      f (c g) := (congrArg (fun φ : ContCochain G M k →ₗ[R] ContCochain G N k ↦ φ c g)
    (contCochainComplexMap_f_hom R (ContinuousMonoidHom.id G) f hf hef k)).trans
    (contCochainMap_apply _ _ _ _ _ _)
private lemma contCochainComplex_hom_ext
    {φ ψ : contCochainComplex R G M ⟶ contCochainComplex R G N}
    (h : ∀ (j : ℕ) (c : ContCochain G M j) (g : Fin j → G),
      (show ContCochain G N j from (φ.f j).hom c) g =
        (show ContCochain G N j from (ψ.f j).hom c) g) : φ = ψ := by
  ext j : 1; apply ModuleCat.hom_ext; exact LinearMap.ext fun c ↦ ContinuousMap.ext fun g ↦ h j c g
private theorem contCohomologyCoeffMap_id (k : ℕ) :
    contCohomologyCoeffMap R G (LinearMap.id : M →ₗ[R] M) continuous_id (fun _ _ ↦ rfl) k =
      𝟙 (contCohomology R G M k) := by
  have hc : contCochainComplexCoeffMap R G (LinearMap.id : M →ₗ[R] M) continuous_id
      (fun _ _ ↦ rfl) = 𝟙 (contCochainComplex R G M) := contCochainComplex_hom_ext fun j c g ↦
    contCochainComplexCoeffMap_f_apply LinearMap.id continuous_id (fun _ _ ↦ rfl) j c g
  change HomologicalComplex.homologyMap (contCochainComplexCoeffMap R G _ _ _) k = _
  rw [hc, HomologicalComplex.homologyMap_id]; rfl
private theorem contCohomologyCoeffMap_comp (f : M →ₗ[R] N) (hf : Continuous f)
    (hef : ∀ g m, f (g • m) = g • f m) (h : N →ₗ[R] P) (hh : Continuous h)
    (heh : ∀ g n, h (g • n) = g • h n) (k : ℕ) :
    contCohomologyCoeffMap R G (h.comp f) (hh.comp hf)
        (fun g m ↦ by simp only [LinearMap.comp_apply, hef, heh]) k =
      contCohomologyCoeffMap R G f hf hef k ≫ contCohomologyCoeffMap R G h hh heh k := by
  have hc : contCochainComplexCoeffMap R G (h.comp f) (hh.comp hf)
      (fun g m ↦ by simp only [LinearMap.comp_apply, hef, heh]) =
      contCochainComplexCoeffMap R G f hf hef ≫ contCochainComplexCoeffMap R G h hh heh :=
    contCochainComplex_hom_ext fun j c g ↦
      (contCochainComplexCoeffMap_f_apply (h.comp f) (hh.comp hf) _ j c g).trans <|
        (congrArg h (contCochainComplexCoeffMap_f_apply f hf hef j c g).symm).trans
        (contCochainComplexCoeffMap_f_apply h hh heh j (show ContCochain G N j from
          ((contCochainComplexCoeffMap R G f hf hef).f j).hom c) g).symm
  change HomologicalComplex.homologyMap (contCochainComplexCoeffMap R G _ _ _) k = _
  rw [hc, HomologicalComplex.homologyMap_comp]; rfl
private theorem contCohomologyCoeffMap_zero (k : ℕ) :
    contCohomologyCoeffMap R G (0 : M →ₗ[R] N) continuous_const
        (fun g _ ↦ (smul_zero g).symm) k = 0 := by
  have hc : contCochainComplexCoeffMap R G (0 : M →ₗ[R] N) continuous_const
      (fun g _ ↦ (smul_zero g).symm) = 0 := contCochainComplex_hom_ext fun j c g ↦
    contCochainComplexCoeffMap_f_apply (0 : M →ₗ[R] N) continuous_const _ j c g
  change HomologicalComplex.homologyMap (contCochainComplexCoeffMap R G _ _ _) k = 0
  rw [hc, HomologicalComplex.homologyMap_zero]
private theorem contCohomologyCoeffMap_add (f₁ f₂ : M →ₗ[R] N) (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (he₁ : ∀ g m, f₁ (g • m) = g • f₁ m)
    (he₂ : ∀ g m, f₂ (g • m) = g • f₂ m) (k : ℕ) :
    contCohomologyCoeffMap R G (f₁ + f₂) (hf₁.add hf₂)
        (fun g m ↦ by simp only [LinearMap.add_apply, he₁, he₂, smul_add]) k =
      contCohomologyCoeffMap R G f₁ hf₁ he₁ k + contCohomologyCoeffMap R G f₂ hf₂ he₂ k := by
  have hc : contCochainComplexCoeffMap R G (f₁ + f₂) (hf₁.add hf₂)
      (fun g m ↦ by simp only [LinearMap.add_apply, he₁, he₂, smul_add]) =
      contCochainComplexCoeffMap R G f₁ hf₁ he₁ + contCochainComplexCoeffMap R G f₂ hf₂ he₂ :=
    contCochainComplex_hom_ext fun j c g ↦
      (contCochainComplexCoeffMap_f_apply (f₁ + f₂) (hf₁.add hf₂) _ j c g).trans
        (congrArg₂ (· + ·) (contCochainComplexCoeffMap_f_apply f₁ hf₁ he₁ j c g).symm
          (contCochainComplexCoeffMap_f_apply f₂ hf₂ he₂ j c g).symm)
  change (HomologicalComplex.homologyFunctor (ModuleCat.{max v w} R) (ComplexShape.up ℕ) k).map
    (contCochainComplexCoeffMap R G _ _ _) = _
  rw [hc, Functor.map_add]; rfl
private theorem contCohomologyCoeffMap_congr {f₁ f₂ : M →ₗ[R] N} (h : f₁ = f₂)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (he₁ : ∀ g m, f₁ (g • m) = g • f₁ m)
    (he₂ : ∀ g m, f₂ (g • m) = g • f₂ m) (k : ℕ) :
    contCohomologyCoeffMap R G f₁ hf₁ he₁ k = contCohomologyCoeffMap R G f₂ hf₂ he₂ k := by
  subst h; rfl
private theorem contCohomologyCoeffMap_nsmul_id (n k : ℕ) :
    (contCohomologyCoeffMap ℤ G (n • (LinearMap.id : M →ₗ[ℤ] M)) (continuous_const_smul n)
        (fun g m ↦ by change n • (g • m) = g • (n • m); exact (smul_comm g n m).symm) k).hom =
      n • (LinearMap.id : contCohomology ℤ G M k →ₗ[ℤ] contCohomology ℤ G M k) := by
  induction n with
  | zero =>
    rw [contCohomologyCoeffMap_congr (R := ℤ) (G := G) (zero_nsmul _) _ continuous_const _
      (fun g _ ↦ (smul_zero g).symm) k, contCohomologyCoeffMap_zero, zero_nsmul]; rfl
  | succ n ih =>
    have hsm : ∀ (g : G) (m : M), (n • (LinearMap.id : M →ₗ[ℤ] M)) (g • m) =
        g • (n • (LinearMap.id : M →ₗ[ℤ] M)) m := fun g m ↦ (smul_comm g n m).symm
    have hadd := contCohomologyCoeffMap_add (R := ℤ) (G := G) (n • (LinearMap.id : M →ₗ[ℤ] M))
      LinearMap.id (continuous_const_smul n) continuous_id hsm (fun _ _ ↦ rfl) k
    rw [contCohomologyCoeffMap_congr (R := ℤ) (G := G) (succ_nsmul _ n) _
        ((continuous_const_smul n).add continuous_id) _
        (fun g m ↦ by simp only [LinearMap.add_apply, hsm, LinearMap.id_apply, smul_add]) k,
      hadd, contCohomologyCoeffMap_id]
    change (contCohomologyCoeffMap ℤ G (n • LinearMap.id) _ _ k).hom + LinearMap.id = _
    rw [ih, succ_nsmul]
end CohomologyFunctoriality
/-- A `G`-equivariant linear homeomorphism induces an `R`-linear isomorphism on `H^k_cont`. -/
def contCohomologyCoeffEquiv (R : Type u) [Ring R]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M]
    {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [ContinuousConstSMul R N] [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul G N]
    (e : M ≃ₗ[R] N) (he : Continuous e) (he_symm : Continuous e.symm)
    (hsmul : ∀ (g : G) (m : M), e (g • m) = g • e m) (k : ℕ) :
    contCohomology R G M k ≃ₗ[R] contCohomology R G N k :=
  have hs : ∀ (g : G) (n : N), e.symm (g • n) = g • e.symm n := fun g n ↦
    e.injective (by rw [LinearEquiv.apply_symm_apply, hsmul, LinearEquiv.apply_symm_apply])
  LinearEquiv.ofLinearMap (contCohomologyCoeffMap R G e.toLinearMap he hsmul k).hom
    (contCohomologyCoeffMap R G e.symm.toLinearMap he_symm hs k).hom
    (congrArg ModuleCat.Hom.hom <|
      (contCohomologyCoeffMap_comp e.symm.toLinearMap he_symm hs e.toLinearMap he hsmul k).symm
      |>.trans <| (contCohomologyCoeffMap_congr e.comp_symm (he.comp he_symm) continuous_id
        (fun g n ↦ by change e (e.symm (g • n)) = g • e (e.symm n); rw [hs, hsmul])
        (fun _ _ ↦ rfl) k).trans (contCohomologyCoeffMap_id (R := R) (G := G) (M := N) k))
    (congrArg ModuleCat.Hom.hom <|
      (contCohomologyCoeffMap_comp e.toLinearMap he hsmul e.symm.toLinearMap he_symm hs k).symm
      |>.trans <| (contCohomologyCoeffMap_congr e.symm_comp (he_symm.comp he) continuous_id
        (fun g m ↦ by change e.symm (e (g • m)) = g • e.symm (e m); rw [hsmul, hs])
        (fun _ _ ↦ rfl) k).trans (contCohomologyCoeffMap_id (R := R) (G := G) (M := M) k))
/-! ### Finite-Level Tate Twist `(ℤ / p^n ℤ)(i)` -/
/-- The finite-level Tate-twist `G`-module `(ℤ / p^n ℤ)(i)` associated to `χ : G →ₜ* ℤ_[p]ˣ`. -/
def TateTwistModPow (p : ℕ) [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
    (_χ : G →ₜ* ℤ_[p]ˣ) (_i : ℤ) (n : ℕ) : Type := ZMod (p ^ n)
namespace TateTwistModPow
variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
  {χ : G →ₜ* ℤ_[p]ˣ} {i : ℤ} {n : ℕ}
instance instAddCommGroup : AddCommGroup (TateTwistModPow p χ i n) :=
  inferInstanceAs (AddCommGroup (ZMod (p ^ n)))
instance instModuleZMod : Module (ZMod (p ^ n)) (TateTwistModPow p χ i n) :=
  inferInstanceAs (Module (ZMod (p ^ n)) (ZMod (p ^ n)))
/-- Underlying additive equivalence `TateTwistModPow p χ i n ≃+ ZMod (p ^ n)`. -/
def toZMod : TateTwistModPow p χ i n ≃+ ZMod (p ^ n) := AddEquiv.refl _
instance instFinite : Finite (TateTwistModPow p χ i n) :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  Finite.of_equiv (ZMod (p ^ n)) toZMod.symm.toEquiv
instance instTopologicalSpace : TopologicalSpace (TateTwistModPow p χ i n) := ⊥
instance instDiscreteTopology : DiscreteTopology (TateTwistModPow p χ i n) := ⟨rfl⟩
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TateTwistModPow p χ i n) where
  continuous_add := continuous_of_discreteTopology; continuous_neg := continuous_of_discreteTopology
instance instSMulG : SMul G (TateTwistModPow p χ i n) :=
  ⟨fun g x ↦ toZMod.symm (PadicInt.toZModPow n ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * toZMod x)⟩
@[simp] theorem toZMod_smul (g : G) (x : TateTwistModPow p χ i n) :
    toZMod (g • x) = PadicInt.toZModPow n ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * toZMod x := by rfl
instance instDistribMulAction : DistribMulAction G (TateTwistModPow p χ i n) where
  one_smul x := toZMod.injective (by simp)
  mul_smul g h x := toZMod.injective (by
    rw [toZMod_smul, toZMod_smul, toZMod_smul, mul_charZPow_eq, map_mul, mul_assoc])
  smul_zero g := toZMod.injective (by simp); smul_add g x y := toZMod.injective (by simp [mul_add])
instance instSMulCommClassZMod : SMulCommClass G (ZMod (p ^ n)) (TateTwistModPow p χ i n) :=
  ⟨fun g r x ↦ toZMod.injective (by
    change PadicInt.toZModPow n ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * (r * toZMod x) =
      r * (PadicInt.toZModPow n ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * toZMod x); ring)⟩
instance instSMulCommClassInt : SMulCommClass G ℤ (TateTwistModPow p χ i n) :=
  ⟨fun g m x ↦ toZMod.injective (by simp [zsmul_eq_mul, mul_left_comm])⟩
instance instContinuousSMul : ContinuousSMul G (TateTwistModPow p χ i n) where
  continuous_smul :=
    (continuous_of_discreteTopology (α := ZMod (p ^ n))
      (f := (toZMod (p := p) (χ := χ) (i := i) (n := n)).symm)).comp
      ((((PadicInt.continuous_toZModPow n).comp (continuous_charZPow χ i)).comp continuous_fst).mul
        ((continuous_of_discreteTopology (α := TateTwistModPow p χ i n)).comp continuous_snd))
end TateTwistModPow
section ModPowTower
variable (p : ℕ) [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
  (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
/-- The canonical transition map `(ℤ / p^(n+1) ℤ)(i) →ₗ[ℤ] (ℤ / p^n ℤ)(i)`. -/
def tateTwistModPowTransition (n : ℕ) :
    TateTwistModPow p χ i (n + 1) →ₗ[ℤ] TateTwistModPow p χ i n :=
  ((TateTwistModPow.toZMod.symm.toAddMonoidHom.comp
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom).comp
      TateTwistModPow.toZMod.toAddMonoidHom).toIntLinearMap
@[simp] theorem toZMod_tateTwistModPowTransition (n : ℕ) (x : TateTwistModPow p χ i (n + 1)) :
    TateTwistModPow.toZMod (tateTwistModPowTransition p χ i n x) =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        (TateTwistModPow.toZMod x) := by rfl
theorem tateTwistModPowTransition_smul (n : ℕ) (g : G) (x : TateTwistModPow p χ i (n + 1)) :
    tateTwistModPowTransition p χ i n (g • x) = g • tateTwistModPowTransition p χ i n x :=
  TateTwistModPow.toZMod.injective (by simp [map_mul, castHom_toZModPow (Nat.le_succ n)])
theorem tateTwistModPowTransition_surjective (n : ℕ) :
    Function.Surjective (tateTwistModPowTransition p χ i n) := fun y ↦ by
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n))
    (TateTwistModPow.toZMod y)
  exact ⟨TateTwistModPow.toZMod.symm x, TateTwistModPow.toZMod.injective (by simpa using hx)⟩
/-- The surjective Mittag-Leffler discrete `G`-module tower `((ℤ / p^n ℤ)(i))_{n ∈ ℕ}`. -/
@[expose] def tateTwistTower : DiscreteGModuleTower.{0, v, 0} ℤ G where
  obj n := TateTwistModPow p χ i n
  addCommGroup _ := inferInstance; module _ := inferInstance; topologicalSpace _ := inferInstance
  discreteTopology _ := inferInstance; distribMulAction _ := inferInstance
  smulCommClass _ := inferInstance; continuousSMul _ := inferInstance
  transition n := tateTwistModPowTransition p χ i n
  transition_smul n := tateTwistModPowTransition_smul p χ i n
theorem tateTwistTower_isMittagLeffler : (tateTwistTower p χ i).toModuleTower.IsMittagLeffler :=
  have : ∀ n, Finite ((tateTwistTower p χ i).toModuleTower.obj (op n)) := fun n ↦
    show Finite (TateTwistModPow p χ i n) from inferInstance
  isMittagLeffler_of_finite _
end ModPowTower
/-! ### `p`-Adic Integer Tate Twist `ℤ_p(i)` -/
/-- The `p`-adic integer Tate-twist topological `G`-module `ℤ_p(i)` associated to `χ`. -/
def TateTwistPadicInt (p : ℕ) [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
    (_χ : G →ₜ* ℤ_[p]ˣ) (_i : ℤ) : Type := ℤ_[p]
namespace TateTwistPadicInt
variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
  {χ : G →ₜ* ℤ_[p]ˣ} {i : ℤ}
instance instAddCommGroup : AddCommGroup (TateTwistPadicInt p χ i) :=
  inferInstanceAs (AddCommGroup ℤ_[p])
instance instModulePadicInt : Module ℤ_[p] (TateTwistPadicInt p χ i) :=
  inferInstanceAs (Module ℤ_[p] ℤ_[p])
instance instTopologicalSpace : TopologicalSpace (TateTwistPadicInt p χ i) :=
  inferInstanceAs (TopologicalSpace ℤ_[p])
instance instCompactSpace : CompactSpace (TateTwistPadicInt p χ i) :=
  inferInstanceAs (CompactSpace ℤ_[p])
instance instT2Space : T2Space (TateTwistPadicInt p χ i) := inferInstanceAs (T2Space ℤ_[p])
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (TateTwistPadicInt p χ i) :=
  inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TateTwistPadicInt p χ i) :=
  inferInstanceAs (IsTopologicalAddGroup ℤ_[p])
instance instContinuousSMulPadicInt : ContinuousSMul ℤ_[p] (TateTwistPadicInt p χ i) :=
  inferInstanceAs (ContinuousSMul ℤ_[p] ℤ_[p])
/-- Underlying `ℤ_[p]`-linear equivalence `TateTwistPadicInt p χ i ≃ₗ[ℤ_[p]] ℤ_[p]`. -/
def toPadicInt : TateTwistPadicInt p χ i ≃ₗ[ℤ_[p]] ℤ_[p] := LinearEquiv.refl _ _
@[fun_prop] theorem continuous_toPadicInt :
    Continuous (toPadicInt (p := p) (χ := χ) (i := i)) := continuous_id
@[fun_prop] theorem continuous_toPadicInt_symm :
    Continuous (toPadicInt (p := p) (χ := χ) (i := i)).symm := continuous_id
instance instSMulG : SMul G (TateTwistPadicInt p χ i) :=
  ⟨fun g x ↦ ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x⟩
@[simp] theorem toPadicInt_smul (g : G) (x : TateTwistPadicInt p χ i) :
    toPadicInt (g • x) = ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * toPadicInt x := by rfl
instance instDistribMulAction : DistribMulAction G (TateTwistPadicInt p χ i) where
  one_smul x := toPadicInt.injective (by simp)
  mul_smul g h x := toPadicInt.injective (by
    rw [toPadicInt_smul, toPadicInt_smul, toPadicInt_smul, mul_charZPow_eq, mul_assoc])
  smul_zero g := toPadicInt.injective (by simp)
  smul_add g x y := toPadicInt.injective (by simp [mul_add])
instance instSMulCommClassPadicInt : SMulCommClass G ℤ_[p] (TateTwistPadicInt p χ i) :=
  ⟨fun g a x ↦ toPadicInt.injective (by simp [mul_left_comm])⟩
instance instSMulCommClassInt : SMulCommClass G ℤ (TateTwistPadicInt p χ i) :=
  ⟨fun g m x ↦ toPadicInt.injective (by simp [zsmul_eq_mul, mul_left_comm])⟩
instance instContinuousSMul : ContinuousSMul G (TateTwistPadicInt p χ i) where
  continuous_smul := ((continuous_charZPow χ i).comp continuous_fst).smul continuous_snd
/-- Canonical reduction map `ℤ_p(i) →ₗ[ℤ] (ℤ / p^n ℤ)(i)`. -/
def toModPow (n : ℕ) : TateTwistPadicInt p χ i →ₗ[ℤ] TateTwistModPow p χ i n :=
  ((TateTwistModPow.toZMod.symm.toAddMonoidHom.comp (PadicInt.toZModPow n).toAddMonoidHom).comp
    toPadicInt.toAddEquiv.toAddMonoidHom).toIntLinearMap
@[simp] theorem toZMod_toModPow (n : ℕ) (x : TateTwistPadicInt p χ i) :
    TateTwistModPow.toZMod (toModPow n x) = PadicInt.toZModPow n (toPadicInt x) := by rfl
@[fun_prop] theorem continuous_toModPow (n : ℕ) :
    Continuous (toModPow (p := p) (χ := χ) (i := i) n) :=
  (continuous_of_discreteTopology (α := ZMod (p ^ n))
    (f := (TateTwistModPow.toZMod (p := p) (χ := χ) (i := i) (n := n)).symm)).comp
    (PadicInt.continuous_toZModPow n)
theorem toModPow_smul (n : ℕ) (g : G) (x : TateTwistPadicInt p χ i) :
    toModPow n (g • x) = g • toModPow n x := TateTwistModPow.toZMod.injective (by simp [map_mul])
private lemma toModPow_transition (x : TateTwistPadicInt p χ i) (n : ℕ) :
    (tateTwistTower p χ i).transition n (toModPow (n + 1) x) = toModPow n x :=
  TateTwistModPow.toZMod.injective (castHom_toZModPow (Nat.le_succ n) (toPadicInt x))
private def mkLimModPow (x : TateTwistPadicInt p χ i) : (tateTwistTower p χ i).LimModule :=
  (tateTwistTower p χ i).mkLim
    (fun n : ℕ ↦ (toModPow n x : (tateTwistTower p χ i).obj n)) (toModPow_transition x)
private lemma limToPi_mkLimModPow (x : TateTwistPadicInt p χ i) (n : ℕ) :
    (tateTwistTower p χ i).limToPi (mkLimModPow x) n = toModPow n x :=
  (tateTwistTower p χ i).limToPi_mkLim _ (toModPow_transition x) n
private def toLimAddHom : TateTwistPadicInt p χ i →+ (tateTwistTower p χ i).LimModule where
  toFun := mkLimModPow
  map_zero' := DiscreteGModuleTower.limModule_ext _ fun n ↦ by
    rw [limToPi_mkLimModPow, ← DiscreteGModuleTower.limProj_apply, map_zero, map_zero]; rfl
  map_add' x y := DiscreteGModuleTower.limModule_ext _ fun n ↦ by
    rw [DiscreteGModuleTower.limToPi_add, limToPi_mkLimModPow, limToPi_mkLimModPow,
      limToPi_mkLimModPow]; exact map_add (toModPow (p := p) (χ := χ) (i := i) n) x y
open TateTwistModPow in
private lemma toLimAddHom_bijective :
    Function.Bijective (toLimAddHom (p := p) (χ := χ) (i := i)) := by
  refine ⟨fun x y hxy ↦ toPadicInt.injective ?_, fun a ↦ ?_⟩
  · have hdvd (n : ℕ) : (p : ℤ_[p]) ^ n ∣ toPadicInt y - toPadicInt x :=
      (PadicInt.toZModPow_eq_iff_dvd_sub n).1 (by
        have h := congrArg (fun z : (tateTwistTower p χ i).LimModule ↦
          toZMod (p := p) (χ := χ) (i := i) (n := n) ((tateTwistTower p χ i).limToPi z n)) hxy
        change toZMod ((tateTwistTower p χ i).limToPi (mkLimModPow x) n) =
          toZMod ((tateTwistTower p χ i).limToPi (mkLimModPow y) n) at h
        rwa [limToPi_mkLimModPow, limToPi_mkLimModPow] at h)
    by_contra hne
    have hle := (padicInt_pow_dvd_iff_le_valuation (sub_ne_zero.2 (Ne.symm hne))
      ((toPadicInt y - toPadicInt x).valuation + 1)).1 (hdvd _); omega
  · have (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    let b : ∀ n, ZMod (p ^ n) := fun n ↦
      toZMod (p := p) (χ := χ) (i := i) (n := n) ((tateTwistTower p χ i).limToPi a n)
    let c : ℕ → ℕ := fun n ↦ (b n).val
    have hc_mod (n : ℕ) : c (n + 1) % p ^ n = c n := by
      have htr : ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) (b (n + 1)) = b n :=
        congrArg (toZMod (p := p) (χ := χ) (i := i) (n := n))
          ((tateTwistTower p χ i).transition_limToPi_succ a n)
      have hcast : ((c (n + 1) : ℕ) : ZMod (p ^ n)) = b n := by
        rw [← htr, ← map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)))]
        exact congrArg _ (ZMod.natCast_zmod_val (b (n + 1)))
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
    have hc_le (n : ℕ) : c n ≤ c (n + 1) := hc_mod n ▸ Nat.mod_le _ _
    have hc_dvd (n : ℕ) : p ^ n ∣ c (n + 1) - c n := by
      have h := Nat.mod_add_div (c (n + 1)) (p ^ n); rw [hc_mod n] at h
      exact ⟨c (n + 1) / p ^ n, by omega⟩
    have hc0 : c 0 = 0 := by have hlt : c 0 < p ^ 0 := ZMod.val_lt _; simp at hlt; omega
    let d : ℕ → ℤ_[p] := fun n ↦ (((c (n + 1) - c n) / p ^ n : ℕ) : ℤ_[p])
    let x : ℤ_[p] := ∑' n, (p : ℤ_[p]) ^ n * d n
    have hpartial (N : ℕ) : ∑ n ∈ Finset.range N, (p : ℤ_[p]) ^ n * d n = (c N : ℤ_[p]) := by
      induction N with
      | zero => simp [hc0]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]; simp only [d]; norm_cast
        rw [Nat.mul_div_cancel' (hc_dvd N), Nat.add_sub_cancel' (hc_le N)]
    refine ⟨toPadicInt.symm x, DiscreteGModuleTower.limModule_ext _ fun N ↦
      (toZMod (p := p) (χ := χ) (i := i) (n := N)).injective ?_⟩
    change toZMod ((tateTwistTower p χ i).limToPi (mkLimModPow (toPadicInt.symm x)) N) = b N
    rw [limToPi_mkLimModPow, toZMod_toModPow, LinearEquiv.apply_symm_apply]
    have hdecomp : x = (c N : ℤ_[p]) + (p : ℤ_[p]) ^ N * ∑' n, (p : ℤ_[p]) ^ n * d (n + N) := by
      have hsum := (PadicInt.summable_pow_mul d).sum_add_tsum_nat_add N
      rw [hpartial N] at hsum; change ∑' n, (p : ℤ_[p]) ^ n * d n = _; rw [← hsum]; congr 1
      rw [← (PadicInt.summable_pow_mul fun n ↦ d (n + N)).tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [pow_add]; ring
    rw [hdecomp, map_add, map_natCast,
      (PadicInt.toZModPow_eq_zero_iff_dvd N _).2 (dvd_mul_right _ _), add_zero]
    exact ZMod.natCast_zmod_val (b N)
/-- `ℤ`-linear equivalence identifying `ℤ_p(i)` with `lim ((ℤ / p^n ℤ)(i))`. -/
def equivLim : TateTwistPadicInt p χ i ≃ₗ[ℤ] (tateTwistTower p χ i).LimModule :=
  (AddEquiv.ofBijective toLimAddHom toLimAddHom_bijective).toIntLinearEquiv
@[simp] theorem limToPi_equivLim (x : TateTwistPadicInt p χ i) (n : ℕ) :
    (tateTwistTower p χ i).limToPi (equivLim x) n = toModPow n x := limToPi_mkLimModPow x n
/-- Homeomorphism identifying `ℤ_p(i)` with `lim ((ℤ / p^n ℤ)(i))`. -/
def homeomorphLim : TateTwistPadicInt p χ i ≃ₜ (tateTwistTower p χ i).LimModule :=
  Continuous.homeoOfEquivCompactToT2 (f := equivLim.toEquiv)
    ((tateTwistTower p χ i).continuous_iff_coord.2 fun n ↦ by
      rw [show (fun x : TateTwistPadicInt p χ i ↦
          (tateTwistTower p χ i).limToPi (equivLim.toEquiv x) n) = fun x ↦ toModPow n x from
        funext fun x ↦ limToPi_equivLim x n]; exact continuous_toModPow n)
theorem equivLim_smul (g : G) (x : TateTwistPadicInt p χ i) : equivLim (g • x) = g • equivLim x :=
  DiscreteGModuleTower.limModule_ext _ fun n ↦ by
    rw [DiscreteGModuleTower.limToPi_smul, limToPi_equivLim, limToPi_equivLim]
    exact toModPow_smul n g x
/-- Induced `ℤ`-linear isomorphism `H^k_cont(G, ℤ_p(i)) ≃ₗ[ℤ] H^k_cont(G, lim ((ℤ/p^n)(i)))`. -/
def contCohomologyEquivLim [IsTopologicalGroup G] (k : ℕ) :
    contCohomology ℤ G (TateTwistPadicInt p χ i) k ≃ₗ[ℤ]
      contCohomology ℤ G (tateTwistTower p χ i).LimModule k :=
  contCohomologyCoeffEquiv ℤ G equivLim homeomorphLim.continuous homeomorphLim.symm.continuous
    equivLim_smul k
/-- Scalar multiplication by `a : ℤ_[p]` as a continuous `G`-equivariant endomorphism. -/
def scalarEnd (a : ℤ_[p]) : TateTwistPadicInt p χ i →ₗ[ℤ] TateTwistPadicInt p χ i where
  toFun x := a • x; map_add' _ _ := smul_add _ _ _
  map_smul' m x := by change a • (m • x) = m • (a • x); exact (smul_comm m a x).symm
private lemma scalarEnd_smul (a : ℤ_[p]) (g : G) (y : TateTwistPadicInt p χ i) :
    scalarEnd a (g • y) = g • scalarEnd a y := (smul_comm g a y).symm
/-- Functorial `ℤ_[p]`-scalar action on `H^k_cont(G, ℤ_p(i))`. -/
def padicIntAction [IsTopologicalGroup G] (k : ℕ) (a : ℤ_[p])
    (x : contCohomology ℤ G (TateTwistPadicInt p χ i) k) :
    contCohomology ℤ G (TateTwistPadicInt p χ i) k :=
  (contCohomologyCoeffMap ℤ G (scalarEnd a) (continuous_const_smul a) (scalarEnd_smul a) k).hom x
private lemma padicIntAction_eq_of_eq [IsTopologicalGroup G] {k : ℕ} {a : ℤ_[p]}
    {f : TateTwistPadicInt p χ i →ₗ[ℤ] TateTwistPadicInt p χ i} (hf : Continuous f)
    (hef : ∀ g y, f (g • y) = g • f y) (h : scalarEnd a = f)
    (x : contCohomology ℤ G (TateTwistPadicInt p χ i) k) :
    padicIntAction k a x = (contCohomologyCoeffMap ℤ G f hf hef k).hom x :=
  congrArg (fun φ : contCohomology ℤ G (TateTwistPadicInt p χ i) k ⟶ _ ↦ φ.hom x)
    (contCohomologyCoeffMap_congr (R := ℤ) (G := G) h (continuous_const_smul a) hf _ hef k)
/-- `ℤ_[p]`-module structure on `H^k_cont(G, ℤ_p(i))` induced by functoriality. -/
@[instance_reducible] def modulePadicIntCohomology [IsTopologicalGroup G] (k : ℕ) :
    Module ℤ_[p] (contCohomology ℤ G (TateTwistPadicInt p χ i) k) where
  smul := padicIntAction k
  one_smul x := (padicIntAction_eq_of_eq (f := LinearMap.id) continuous_id (fun _ _ ↦ rfl)
    (LinearMap.ext fun y ↦ one_smul ℤ_[p] y) x).trans (by rw [contCohomologyCoeffMap_id]; rfl)
  mul_smul a b x := (padicIntAction_eq_of_eq (f := (scalarEnd a).comp (scalarEnd b))
    ((continuous_const_smul a).comp (continuous_const_smul b))
    (fun g y ↦ by simp only [LinearMap.comp_apply, scalarEnd_smul])
    (LinearMap.ext fun y ↦ mul_smul a b y) x).trans (by
      rw [contCohomologyCoeffMap_comp (scalarEnd b) (continuous_const_smul b) (scalarEnd_smul b)
        (scalarEnd a) (continuous_const_smul a) (scalarEnd_smul a) k]; rfl)
  smul_zero a := map_zero
    (contCohomologyCoeffMap ℤ G (scalarEnd a) (continuous_const_smul a) (scalarEnd_smul a) k).hom
  smul_add a x y := map_add (contCohomologyCoeffMap ℤ G (scalarEnd a)
    (continuous_const_smul a) (scalarEnd_smul a) k).hom x y
  add_smul a b x := (padicIntAction_eq_of_eq (f := scalarEnd a + scalarEnd b)
    ((continuous_const_smul a).add (continuous_const_smul b))
    (fun g y ↦ by simp only [LinearMap.add_apply, scalarEnd_smul, smul_add])
    (LinearMap.ext fun y ↦ add_smul a b y) x).trans (by
      rw [contCohomologyCoeffMap_add (scalarEnd a) (scalarEnd b) (continuous_const_smul a)
        (continuous_const_smul b) (scalarEnd_smul a) (scalarEnd_smul b) k]; rfl)
  zero_smul x := (padicIntAction_eq_of_eq (f := 0) continuous_const (fun g _ ↦ (smul_zero g).symm)
    (LinearMap.ext fun y ↦ zero_smul ℤ_[p] y) x).trans (by rw [contCohomologyCoeffMap_zero]; rfl)
theorem natCast_padicIntAction_cohomology [IsTopologicalGroup G] (k m : ℕ)
    (x : contCohomology ℤ G (TateTwistPadicInt p χ i) k) :
    padicIntAction k (m : ℤ_[p]) x = m • x := by
  have h1 : scalarEnd (p := p) (χ := χ) (i := i) (m : ℤ_[p]) = m • LinearMap.id :=
    LinearMap.ext fun y ↦ toPadicInt.injective (by
      change (m : ℤ_[p]) * toPadicInt y = toPadicInt (m • y); rw [map_nsmul, nsmul_eq_mul])
  rw [padicIntAction_eq_of_eq (continuous_const_smul m) (fun g y ↦ (smul_comm g m y).symm) h1,
    contCohomologyCoeffMap_nsmul_id]; rfl
/-- Every integer coprime to `p` acts bijectively on `H^k_cont(G, ℤ_p(i))`. -/
theorem nsmul_bijective_cohomology_of_coprime [IsTopologicalGroup G] (k : ℕ) {m : ℕ}
    (hm : p.Coprime m) :
    Function.Bijective fun x : contCohomology ℤ G (TateTwistPadicInt p χ i) k ↦ m • x := by
  let _ : Module ℤ_[p] (contCohomology ℤ G (TateTwistPadicInt p χ i) k) :=
    modulePadicIntCohomology k
  obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_of_coprime (p := p) hm
  have hL : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hR : (u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y, ?_⟩⟩
  · have h1 : (u : ℤ_[p]) • x = (u : ℤ_[p]) • y := by
      change padicIntAction k (u : ℤ_[p]) x = padicIntAction k (u : ℤ_[p]) y
      rwa [hu, natCast_padicIntAction_cohomology, natCast_padicIntAction_cohomology]
    simpa only [← mul_smul, hL, one_smul] using
      congrArg (fun z ↦ ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • z) h1
  · dsimp only; rw [← natCast_padicIntAction_cohomology, ← hu]
    change (u : ℤ_[p]) • (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y) = y; rw [← mul_smul, hR, one_smul]
end TateTwistPadicInt
/-! ### `p`-Adic Rational Tate Twist `ℚ_p(i)` -/
/-- The `p`-adic rational Tate-twist topological `G`-module `ℚ_p(i)` associated to `χ`. -/
def TateTwistPadic (p : ℕ) [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
    (_χ : G →ₜ* ℤ_[p]ˣ) (_i : ℤ) : Type := ℚ_[p]
namespace TateTwistPadic
variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
  {χ : G →ₜ* ℤ_[p]ˣ} {i : ℤ}
instance instAddCommGroup : AddCommGroup (TateTwistPadic p χ i) :=
  inferInstanceAs (AddCommGroup ℚ_[p])
instance instModulePadic : Module ℚ_[p] (TateTwistPadic p χ i) :=
  inferInstanceAs (Module ℚ_[p] ℚ_[p])
instance instTopologicalSpace : TopologicalSpace (TateTwistPadic p χ i) :=
  inferInstanceAs (TopologicalSpace ℚ_[p])
instance instT2Space : T2Space (TateTwistPadic p χ i) := inferInstanceAs (T2Space ℚ_[p])
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TateTwistPadic p χ i) :=
  inferInstanceAs (IsTopologicalAddGroup ℚ_[p])
instance instContinuousSMulPadic : ContinuousSMul ℚ_[p] (TateTwistPadic p χ i) :=
  inferInstanceAs (ContinuousSMul ℚ_[p] ℚ_[p])
/-- Underlying `ℚ_[p]`-linear equivalence `TateTwistPadic p χ i ≃ₗ[ℚ_[p]] ℚ_[p]`. -/
def toPadic : TateTwistPadic p χ i ≃ₗ[ℚ_[p]] ℚ_[p] := LinearEquiv.refl _ _
instance instSMulG : SMul G (TateTwistPadic p χ i) :=
  ⟨fun g x ↦ ((((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) • x⟩
@[simp] theorem toPadic_smul (g : G) (x : TateTwistPadic p χ i) :
    toPadic (g • x) = (((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * toPadic x := by rfl
instance instDistribMulAction : DistribMulAction G (TateTwistPadic p χ i) where
  one_smul x := toPadic.injective (by simp)
  mul_smul g h x := toPadic.injective (by
    rw [toPadic_smul, toPadic_smul, toPadic_smul, mul_charZPow_eq, PadicInt.coe_mul, mul_assoc])
  smul_zero g := toPadic.injective (by simp)
  smul_add g x y := toPadic.injective (by simp [mul_add])
instance instSMulCommClassPadic : SMulCommClass G ℚ_[p] (TateTwistPadic p χ i) :=
  ⟨fun g a x ↦ toPadic.injective (by simp [mul_left_comm])⟩
instance instSMulCommClassInt : SMulCommClass G ℤ (TateTwistPadic p χ i) :=
  ⟨fun g m x ↦ toPadic.injective (by simp [zsmul_eq_mul, mul_left_comm])⟩
instance instContinuousSMul : ContinuousSMul G (TateTwistPadic p χ i) where
  continuous_smul := ((isometry_padicInt_coe.continuous.comp
    (continuous_charZPow χ i)).comp continuous_fst).smul continuous_snd
/-- Canonical continuous `G`-equivariant inclusion `ℤ_p(i) →ₗ[ℤ] ℚ_p(i)`. -/
def ofPadicInt : TateTwistPadicInt p χ i →ₗ[ℤ] TateTwistPadic p χ i :=
  ((toPadic.symm.toAddEquiv.toAddMonoidHom.comp (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom).comp
    TateTwistPadicInt.toPadicInt.toAddEquiv.toAddMonoidHom).toIntLinearMap
theorem ofPadicInt_injective : Function.Injective (ofPadicInt (p := p) (χ := χ) (i := i)) :=
  fun _ _ h ↦ TateTwistPadicInt.toPadicInt.injective (PadicInt.coe_inj.1 (congrArg toPadic h))
theorem ofPadicInt_smul (g : G) (x : TateTwistPadicInt p χ i) :
    ofPadicInt (g • x) = g • ofPadicInt x := toPadic.injective (by simp [ofPadicInt])
end TateTwistPadic
/-! ### Divisible Discrete Tate Twist `(ℚ_p / ℤ_p)(i)` -/
/-- The discrete smooth divisible Tate-twist `G`-module `(ℚ_p / ℤ_p)(i)`. -/
def TateTwistPadicDiv (p : ℕ) [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
    (_χ : G →ₜ* ℤ_[p]ˣ) (_i : ℤ) : Type := PadicDiv p
namespace TateTwistPadicDiv
variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
  {χ : G →ₜ* ℤ_[p]ˣ} {i : ℤ}
instance instAddCommGroup : AddCommGroup (TateTwistPadicDiv p χ i) :=
  inferInstanceAs (AddCommGroup (PadicDiv p))
/-- Underlying additive equivalence `TateTwistPadicDiv p χ i ≃+ ℚ_p / ℤ_p`. -/
def toPadicDiv : TateTwistPadicDiv p χ i ≃+ PadicDiv p := AddEquiv.refl _
/-- Quotient constructor `ℚ_[p] → TateTwistPadicDiv p χ i`. -/
def mk (q : ℚ_[p]) : TateTwistPadicDiv p χ i := toPadicDiv.symm (QuotientAddGroup.mk q)
theorem mk_add (q₁ q₂ : ℚ_[p]) : mk (p := p) (χ := χ) (i := i) (q₁ + q₂) = mk q₁ + mk q₂ := by rfl
theorem mk_eq_zero_iff (q : ℚ_[p]) :
    mk (p := p) (χ := χ) (i := i) q = 0 ↔ ∃ z : ℤ_[p], (z : ℚ_[p]) = q := by
  change QuotientAddGroup.mk q = (0 : PadicDiv p) ↔ _; rw [QuotientAddGroup.eq_zero_iff]; rfl
theorem mk_eq_iff (q₁ q₂ : ℚ_[p]) :
    mk (p := p) (χ := χ) (i := i) q₁ = mk q₂ ↔ ∃ z : ℤ_[p], (z : ℚ_[p]) = q₂ - q₁ := by
  have hsub : mk (p := p) (χ := χ) (i := i) (q₂ - q₁) = mk q₂ - mk q₁ :=
    map_sub ((toPadicDiv (p := p) (χ := χ) (i := i)).symm.toAddMonoidHom.comp
      (QuotientAddGroup.mk' (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range)) q₂ q₁
  rw [← mk_eq_zero_iff (p := p) (χ := χ) (i := i), hsub, sub_eq_zero, eq_comm]
/-- Scalar multiplication endomorphism on `(ℚ_p / ℤ_p)(i)` induced by `a : ℤ_[p]`. -/
def smulHom (a : ℤ_[p]) : TateTwistPadicDiv p χ i →+ TateTwistPadicDiv p χ i :=
  (toPadicDiv (p := p) (χ := χ) (i := i)).symm.toAddMonoidHom.comp <|
    (QuotientAddGroup.lift (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range
      ((QuotientAddGroup.mk' _).comp
        { toFun := fun x ↦ (a : ℚ_[p]) * x, map_zero' := mul_zero _, map_add' := mul_add _ })
      fun _ ⟨y, hy⟩ ↦ by
        rw [← hy]; change QuotientAddGroup.mk ((a : ℚ_[p]) * (y : ℚ_[p])) = 0
        rw [QuotientAddGroup.eq_zero_iff]; exact ⟨a * y, PadicInt.coe_mul a y⟩).comp
      (toPadicDiv (p := p) (χ := χ) (i := i)).toAddMonoidHom
instance instModulePadicInt : Module ℤ_[p] (TateTwistPadicDiv p χ i) where
  smul a x := smulHom a x
  one_smul x := by induction x using QuotientAddGroup.induction_on with | H q =>
    change mk (((1 : ℤ_[p]) : ℚ_[p]) * q) = mk q; simp
  mul_smul a b x := by induction x using QuotientAddGroup.induction_on with | H q =>
    change mk (((a * b : ℤ_[p]) : ℚ_[p]) * q) = mk ((a : ℚ_[p]) * ((b : ℚ_[p]) * q))
    rw [PadicInt.coe_mul, mul_assoc]
  smul_zero a := map_zero (smulHom a); smul_add a x y := map_add (smulHom a) x y
  add_smul a b x := by induction x using QuotientAddGroup.induction_on with | H q =>
    change mk (((a + b : ℤ_[p]) : ℚ_[p]) * q) = mk ((a : ℚ_[p]) * q) + mk ((b : ℚ_[p]) * q)
    rw [← mk_add, PadicInt.coe_add, add_mul]
  zero_smul x := by induction x using QuotientAddGroup.induction_on with | H q =>
    change mk (((0 : ℤ_[p]) : ℚ_[p]) * q) = 0
    rw [PadicInt.coe_zero, zero_mul, mk_eq_zero_iff]; exact ⟨0, PadicInt.coe_zero⟩
@[simp] theorem smul_padicInt_mk (a : ℤ_[p]) (q : ℚ_[p]) :
    a • mk (p := p) (χ := χ) (i := i) q = mk ((a : ℚ_[p]) * q) := by rfl
instance instTopologicalSpace : TopologicalSpace (TateTwistPadicDiv p χ i) := ⊥
instance instDiscreteTopology : DiscreteTopology (TateTwistPadicDiv p χ i) := ⟨rfl⟩
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TateTwistPadicDiv p χ i) where
  continuous_add := continuous_of_discreteTopology; continuous_neg := continuous_of_discreteTopology
instance instSMulG : SMul G (TateTwistPadicDiv p χ i) :=
  ⟨fun g x ↦ ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x⟩
theorem smul_def (g : G) (x : TateTwistPadicDiv p χ i) :
    g • x = ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x := by rfl
@[simp] theorem smul_mk (g : G) (q : ℚ_[p]) :
    g • mk (p := p) (χ := χ) (i := i) q = mk ((((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * q) := by rfl
instance instDistribMulAction : DistribMulAction G (TateTwistPadicDiv p χ i) where
  one_smul x := by rw [smul_def, map_one, one_zpow, Units.val_one, one_smul]
  mul_smul g h x := by rw [smul_def, smul_def, smul_def, mul_charZPow_eq, mul_smul]
  smul_zero g := by rw [smul_def, smul_zero]
  smul_add g x y := by rw [smul_def, smul_def, smul_def, smul_add]
instance instSMulCommClassPadicInt : SMulCommClass G ℤ_[p] (TateTwistPadicDiv p χ i) :=
  ⟨fun g a x ↦ by rw [smul_def, smul_def, ← mul_smul, ← mul_smul, mul_comm]⟩
instance instSMulCommClassInt : SMulCommClass G ℤ (TateTwistPadicDiv p χ i) :=
  ⟨fun g m x ↦ by rw [smul_def, smul_def]; exact (smul_comm m ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) x).symm⟩
private lemma exists_pow_mul_mem_padicInt (q : ℚ_[p]) :
    ∃ n : ℕ, ∃ z : ℤ_[p], (z : ℚ_[p]) = (p : ℚ_[p]) ^ n * q := by
  by_cases hq : q = 0
  · exact ⟨0, 0, by simp [hq]⟩
  · have hnorm : ‖(p : ℚ_[p]) ^ (-q.valuation).toNat * q‖ ≤ 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation
        (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hq),
        show ((p : ℚ_[p]) ^ (-q.valuation).toNat * q).valuation =
          ((-q.valuation).toNat : ℤ) + q.valuation by
          rw [← zpow_natCast]; exact Padic.valuation_p_zpow_mul _ hq]
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)
    exact ⟨(-q.valuation).toNat, ⟨_, (PadicInt.mem_subring_iff p).2 hnorm⟩, rfl⟩
instance instContinuousSMul [IsTopologicalGroup G] :
    ContinuousSMul G (TateTwistPadicDiv p χ i) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]; rintro ⟨g₀, x⟩
    induction x using QuotientAddGroup.induction_on with | H q =>
      change ContinuousAt (fun pair : G × TateTwistPadicDiv p χ i ↦ pair.1 • pair.2) (g₀, mk q)
      obtain ⟨n, z, hz⟩ := exists_pow_mul_mem_padicInt (p := p) q
      let U : Set G := (fun g : G ↦ χ (g₀⁻¹ * g) ^ i) ⁻¹' (unitsPrincipal p n : Set ℤ_[p]ˣ)
      have hU : IsOpen U := (isOpen_unitsPrincipal (p := p) n).preimage
        ((continuous_zpow i).comp (χ.continuous.comp (continuous_const.mul continuous_id)))
      have hg₀ : g₀ ∈ U := by change χ (g₀⁻¹ * g₀) ^ i ∈ unitsPrincipal p n; simp
      rw [ContinuousAt, congrFun (nhds_discrete (TateTwistPadicDiv p χ i)) (g₀ • mk q),
        Filter.tendsto_pure]
      refine Filter.mem_of_superset
        (IsOpen.mem_nhds (hU.prod (isOpen_discrete ({mk q} : Set (TateTwistPadicDiv p χ i))))
          ⟨hg₀, rfl⟩) fun ⟨g, y⟩ ⟨hg, hy⟩ ↦ ?_
      obtain rfl : y = mk q := hy
      have hstab : (g₀⁻¹ * g) • (mk q : TateTwistPadicDiv p χ i) = mk q := by
        rw [smul_mk, mk_eq_iff]; obtain ⟨c, hc⟩ := (mem_unitsPrincipal_iff (p := p)).1 hg
        refine ⟨-(c * z), ?_⟩
        have hc' : ((((χ (g₀⁻¹ * g) ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1) =
            (p : ℚ_[p]) ^ n * (c : ℚ_[p]) := by
          simpa using congrArg (PadicInt.Coe.ringHom (p := p)) hc
        rw [PadicInt.coe_neg, PadicInt.coe_mul, hz]; linear_combination q * hc'
      change g • (mk q : TateTwistPadicDiv p χ i) = g₀ • mk q
      rw [show g • (mk q : TateTwistPadicDiv p χ i) = (g₀ * (g₀⁻¹ * g)) • mk q by
        rw [mul_inv_cancel_left], mul_smul, hstab]
end TateTwistPadicDiv
/-! ### Cyclotomic Character Specializations -/
section CyclotomicSpecializations
variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharZero K] (i : ℤ)
/-- `(ℤ / p^n ℤ)(i)` for `G_K` via `continuousLocalCyclotomicCharacter`. -/
abbrev cyclotomicTateTwistModPow (n : ℕ) : Type :=
  TateTwistModPow p (continuousLocalCyclotomicCharacter p K) i n
/-- The tower `((ℤ / p^n ℤ)(i))_{n ∈ ℕ}` for `G_K`. -/
abbrev cyclotomicTateTwistTower : DiscreteGModuleTower ℤ (Field.absoluteGaloisGroup K) :=
  tateTwistTower p (continuousLocalCyclotomicCharacter p K) i
/-- `ℤ_p(i)` for `G_K`. -/
abbrev cyclotomicTateTwistPadicInt : Type :=
  TateTwistPadicInt p (continuousLocalCyclotomicCharacter p K) i
/-- `ℚ_p(i)` for `G_K`. -/
abbrev cyclotomicTateTwistPadic : Type :=
  TateTwistPadic p (continuousLocalCyclotomicCharacter p K) i
/-- `(ℚ_p / ℤ_p)(i)` for `G_K`. -/
abbrev cyclotomicTateTwistPadicDiv : Type :=
  TateTwistPadicDiv p (continuousLocalCyclotomicCharacter p K) i
end CyclotomicSpecializations
/-! ## Section 2: Higher Cyclotomic Weight Modulus `w_i^{(p)}(χ)` and `H⁰` Computations -/
private lemma exists_notMem_up {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (hχ : ∃ g : G, χ g ^ i ≠ 1) :
    ∃ k : ℕ, ∃ g : G, χ g ^ i ∉ unitsPrincipal p k := by
  obtain ⟨g, hg⟩ := hχ
  obtain ⟨f, _, hf'⟩ := exists_mem_unitsPrincipal_and_notMem_succ (p := p) hg; exact ⟨f + 1, g, hf'⟩
/-- The `p`-adic exponent of `w_i^{(p)}(χ)`: largest `k` with `∀ g, χ g ^ i ∈ U_k` (if `χ^i≠1`). -/
def cyclotomicWeightExp (p : ℕ) [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) : ℕ := by
  classical
  exact if hχ : ∃ g : G, χ g ^ i ≠ 1 then Nat.find (exists_notMem_up χ i hχ) - 1 else 0
/-- The higher cyclotomic weight modulus `w_i^{(p)}(χ) = p ^ cyclotomicWeightExp p χ i`. -/
def cyclotomicWeightModulus (p : ℕ) [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) : ℕ := p ^ cyclotomicWeightExp p χ i
section WeightModulus
open TateTwistModPow (toZMod)
open TateTwistPadicDiv (mk)
variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G]
theorem cyclotomicWeightModulus_def (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) :
    cyclotomicWeightModulus p χ i = p ^ cyclotomicWeightExp p χ i := by rfl
theorem cyclotomicWeightModulus_pos (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) :
    0 < cyclotomicWeightModulus p χ i := pow_pos (Fact.out : p.Prime).pos _
private lemma find_pos_of_exists_ne_one (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (hχ : ∃ g : G, χ g ^ i ≠ 1) :
    0 < @Nat.find (fun k ↦ ∃ g : G, χ g ^ i ∉ unitsPrincipal p k)
      (Classical.decPred _) (exists_notMem_up χ i hχ) := by
  classical
  by_contra h0; obtain ⟨g, hg⟩ := Nat.find_spec (exists_notMem_up χ i hχ)
  rw [show Nat.find (exists_notMem_up χ i hχ) = 0 by omega, unitsPrincipal_zero] at hg
  exact hg trivial
private lemma cyclotomicWeightExp_eq_find_sub_one (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) : cyclotomicWeightExp p χ i =
      @Nat.find (fun k ↦ ∃ g : G, χ g ^ i ∉ unitsPrincipal p k)
        (Classical.decPred _) (exists_notMem_up χ i hχ) - 1 := by
  classical
  unfold cyclotomicWeightExp; split_ifs; rfl
theorem exists_notMem_unitsPrincipal_succ_cyclotomicWeightExp (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) :
    ∃ g : G, χ g ^ i ∉ unitsPrincipal p (cyclotomicWeightExp p χ i + 1) := by
  classical
  have hpos := find_pos_of_exists_ne_one χ i hχ
  rw [show cyclotomicWeightExp p χ i + 1 = Nat.find (exists_notMem_up χ i hχ) by
    rw [cyclotomicWeightExp_eq_find_sub_one χ i hχ]; omega]
  exact Nat.find_spec (exists_notMem_up χ i hχ)
theorem mem_unitsPrincipal_iff_le_cyclotomicWeightExp (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) (k : ℕ) :
    (∀ g : G, χ g ^ i ∈ unitsPrincipal p k) ↔ k ≤ cyclotomicWeightExp p χ i := by
  classical
  have hpos := find_pos_of_exists_ne_one χ i hχ
  have heq := cyclotomicWeightExp_eq_find_sub_one χ i hχ
  refine ⟨fun hk ↦ ?_, fun hk g ↦ ?_⟩
  · by_contra hlt; obtain ⟨g, hg⟩ := Nat.find_spec (exists_notMem_up χ i hχ)
    exact hg (unitsPrincipal_antitone (p := p) (by omega) (hk g))
  · have hmin := Nat.find_min (exists_notMem_up χ i hχ) (m := k) (by omega)
    push Not at hmin; exact hmin g
theorem pow_dvd_sub_one_iff_le_cyclotomicWeightExp (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) (k : ℕ) :
    (∀ g : G, (p : ℤ_[p]) ^ k ∣ ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1) ↔
      k ≤ cyclotomicWeightExp p χ i := by
  simp_rw [← mem_unitsPrincipal_iff]; exact mem_unitsPrincipal_iff_le_cyclotomicWeightExp χ i hχ k
theorem toZModPow_eq_one_iff_le_cyclotomicWeightExp (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) (k : ℕ) :
    (∀ g : G, PadicInt.toZModPow k ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) = 1) ↔
      k ≤ cyclotomicWeightExp p χ i := by
  simp_rw [← mem_unitsPrincipal_iff_toZModPow]
  exact mem_unitsPrincipal_iff_le_cyclotomicWeightExp χ i hχ k
theorem cyclotomicWeightExp_eq_of_mem_of_exists_notMem (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) {e : ℕ}
    (hmem : ∀ g : G, χ g ^ i ∈ unitsPrincipal p e)
    (hnot : ∃ g : G, χ g ^ i ∉ unitsPrincipal p (e + 1)) : cyclotomicWeightExp p χ i = e := by
  have hχ : ∃ g : G, χ g ^ i ≠ 1 :=
    let ⟨g, hg⟩ := hnot; ⟨g, fun h1 ↦ hg (h1.symm ▸ (unitsPrincipal p (e + 1)).one_mem)⟩
  refine le_antisymm ?_ ((mem_unitsPrincipal_iff_le_cyclotomicWeightExp χ i hχ e).1 hmem)
  by_contra hlt; obtain ⟨g, hg⟩ := hnot
  exact hg ((mem_unitsPrincipal_iff_le_cyclotomicWeightExp χ i hχ (e + 1)).2 (by omega) g)
private lemma exists_witness_sub_one_eq_pow_mul_unit (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) : ∃ (g₀ : G) (u : ℤ_[p]ˣ),
    ((χ g₀ ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ cyclotomicWeightExp p χ i * (u : ℤ_[p]) := by
  let e := cyclotomicWeightExp p χ i
  obtain ⟨g₀, hg₀⟩ := exists_notMem_unitsPrincipal_succ_cyclotomicWeightExp χ i hχ
  set δ : ℤ_[p] := ((χ g₀ ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1; have hδ0 : δ ≠ 0 := fun h0 ↦ hg₀ (by
    rw [mem_unitsPrincipal_iff]; change (p : ℤ_[p]) ^ (e + 1) ∣ δ; rw [h0]; exact dvd_zero _)
  have hge := (padicInt_pow_dvd_iff_le_valuation hδ0 e).1
    ((pow_dvd_sub_one_iff_le_cyclotomicWeightExp χ i hχ e).2 le_rfl g₀)
  have hlt : ¬ (e + 1 ≤ δ.valuation) := fun h ↦
    hg₀ ((mem_unitsPrincipal_iff (p := p)).2 ((padicInt_pow_dvd_iff_le_valuation hδ0 (e + 1)).2 h))
  obtain ⟨u, hu⟩ := padicInt_exists_eq_pow_valuation_mul_unit hδ0
  rw [show δ.valuation = e by omega] at hu; exact ⟨g₀, u, hu⟩
/-! ### `H⁰` Computations for `ℤ_p(i)`, `(ℤ / p^n ℤ)(i)`, and `(ℚ_p / ℤ_p)(i)` -/
variable [IsTopologicalGroup G]
/-- Vanishing of `H⁰_cont(G, ℤ_p(i))` whenever `χ ^ i ≠ 1`. -/
theorem subsingleton_contCohomologyZero_tateTwistPadicInt (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) :
    Subsingleton (contCohomology ℤ G (TateTwistPadicInt p χ i) 0) := by
  obtain ⟨g, hg⟩ := hχ
  have hsub : Subsingleton (ContCohomology.H0 G (TateTwistPadicInt p χ i)) := ⟨fun x y ↦ by
    have hval0 (z : TateTwistPadicInt p χ i) (hz : g • z = z) : z = 0 := by
      have hmul : (((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1) * TateTwistPadicInt.toPadicInt z = 0 := by
        have hv := congrArg TateTwistPadicInt.toPadicInt hz
        rw [TateTwistPadicInt.toPadicInt_smul] at hv; rw [sub_mul, one_mul, sub_eq_zero]; exact hv
      exact TateTwistPadicInt.toPadicInt.injective
        ((mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 fun h1 ↦ hg (Units.ext h1)))
    exact Subtype.ext (by
      rw [hval0 x.1 ((FixedPoints.mem_addSubgroup G _ _).1 x.2 g),
        hval0 y.1 ((FixedPoints.mem_addSubgroup G _ _).1 y.2 g)])⟩
  exact (contCohomologyZeroEquiv G (TateTwistPadicInt p χ i)).toEquiv.subsingleton
theorem contCohomologyZero_tateTwistPadicInt_eq_zero (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) (x : contCohomology ℤ G (TateTwistPadicInt p χ i) 0) : x = 0 :=
  have := subsingleton_contCohomologyZero_tateTwistPadicInt χ i hχ; Subsingleton.elim x 0
/-- Computation of `H⁰_cont(G, (ℤ / p^n ℤ)(i)) ≃+ ZMod (p ^ min n (cyclotomicWeightExp p χ i))`. -/
def contCohomologyZeroTateTwistModPowEquiv (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) : contCohomology ℤ G (TateTwistModPow p χ i n) 0 ≃+
      ZMod (p ^ min n (cyclotomicWeightExp p χ i)) := by
  let e := cyclotomicWeightExp p χ i; let m := min n e
  have hmn : m ≤ n := Nat.min_le_left n e; have hme : m ≤ e := Nat.min_le_right n e
  let φ : ZMod (p ^ m) →+ ContCohomology.H0 G (TateTwistModPow p χ i n) :=
    { toFun := fun a ↦ ⟨toZMod.symm (zmodPowMulHom p hmn a),
        (FixedPoints.mem_addSubgroup G _ _).2 fun g ↦ toZMod.injective (by
          rw [TateTwistModPow.toZMod_smul]
          change PadicInt.toZModPow n ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * zmodPowMulHom p hmn a =
            zmodPowMulHom p hmn a
          obtain ⟨c, hc⟩ := (pow_dvd_sub_one_iff_le_cyclotomicWeightExp χ i hχ m).2 hme g
          have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
          apply sub_eq_zero.1
          rw [← sub_one_mul, ← map_one (PadicInt.toZModPow n), ← map_sub, hc, map_mul, map_pow,
            map_natCast, ← ZMod.natCast_zmod_val a, zmodPowMulHom_natCast]; push_cast
          have hpn : (p : ZMod (p ^ n)) ^ m * (p : ZMod (p ^ n)) ^ (n - m) = 0 := by
            rw [← pow_add, Nat.add_sub_of_le hmn]; norm_cast; exact ZMod.natCast_self (p ^ n)
          linear_combination PadicInt.toZModPow n c * (a.val : ZMod (p ^ n)) * hpn)⟩,
      map_zero' := Subtype.ext (toZMod.injective (map_zero (zmodPowMulHom p hmn))),
      map_add' := fun a b ↦ Subtype.ext (toZMod.injective (map_add (zmodPowMulHom p hmn) a b)) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h ↦ zmodPowMulHom_injective p hmn (congrArg (fun z ↦ toZMod z.1) h),
      fun ⟨y, hy⟩ ↦ ?_⟩
    have hmem : toZMod y ∈ Set.range (zmodPowMulHom p hmn) := by
      rw [mem_range_zmodPowMulHom_iff]; by_cases hne : n ≤ e
      · simp [m, Nat.min_eq_left hne]
      · have hen : e ≤ n := by omega
        obtain ⟨g₀, u, hu⟩ := exists_witness_sub_one_eq_pow_mul_unit χ i hχ
        have hzero : PadicInt.toZModPow n (((χ g₀ ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1) * toZMod y = 0 := by
          have hv := congrArg toZMod ((FixedPoints.mem_addSubgroup G _ _).1 hy g₀)
          rw [TateTwistModPow.toZMod_smul] at hv
          rw [map_sub, map_one, sub_mul, one_mul, sub_eq_zero]; exact hv
        rw [hu, map_mul, map_pow, map_natCast] at hzero
        obtain ⟨v, hv⟩ := u.isUnit.map (PadicInt.toZModPow n)
        have hpe : (p : ZMod (p ^ n)) ^ e * toZMod y = 0 := by
          have hinv : ((v⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (v : ZMod (p ^ n)) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rw [← hv] at hzero
          linear_combination ((v⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * hzero -
            (p : ZMod (p ^ n)) ^ e * toZMod y * hinv
        have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
        set k := (toZMod y).val; have hdvd : p ^ n ∣ p ^ e * k := by
          rw [← ZMod.natCast_eq_zero_iff]; push_cast; simpa [k, ZMod.natCast_zmod_val] using hpe
        rw [show p ^ n = p ^ e * p ^ (n - e) by rw [← pow_add, Nat.add_sub_of_le hen]] at hdvd
        rw [show m = e from Nat.min_eq_right hen]
        exact (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos _)).1 hdvd
    rcases hmem with ⟨a, ha⟩; exact ⟨a, Subtype.ext (toZMod.injective ha)⟩
  exact (contCohomologyZeroEquiv G (TateTwistModPow p χ i n)).trans
    (AddEquiv.ofBijective φ hbij).symm
/-- For all `n ≥ cyclotomicWeightExp p χ i`, `H⁰_cont(G, (ℤ / p^n ℤ)(i)) ≃+ ZMod (w_i^{(p)}(χ))`. -/
def contCohomologyZeroTateTwistModPowEquivOfLe (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) {n : ℕ}
    (hχ : ∃ g : G, χ g ^ i ≠ 1) (hn : cyclotomicWeightExp p χ i ≤ n) :
    contCohomology ℤ G (TateTwistModPow p χ i n) 0 ≃+ ZMod (cyclotomicWeightModulus p χ i) :=
  (contCohomologyZeroTateTwistModPowEquiv χ i n hχ).trans
    (AddEquiv.cast (by rw [cyclotomicWeightModulus_def, Nat.min_eq_right hn]))
/-- Computation of `H⁰_cont(G, (ℚ_p / ℤ_p)(i)) ≃+ ZMod (w_i^{(p)}(χ))` whenever `χ ^ i ≠ 1`. -/
def contCohomologyZeroTateTwistPadicDivEquiv (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) :
    contCohomology ℤ G (TateTwistPadicDiv p χ i) 0 ≃+ ZMod (cyclotomicWeightModulus p χ i) := by
  let e := cyclotomicWeightExp p χ i; have hpne : (p : ℚ_[p]) ^ e ≠ 0 :=
    pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  let liftHom : ZMod (p ^ e) →+ TateTwistPadicDiv p χ i := ZMod.lift (p ^ e)
    ⟨{ toFun := fun k ↦ mk ((k : ℚ_[p]) / (p : ℚ_[p]) ^ e),
       map_zero' := by rw [Int.cast_zero, zero_div, TateTwistPadicDiv.mk_eq_zero_iff]; exact ⟨0,
         rfl⟩,
       map_add' := fun _ _ ↦ by rw [← TateTwistPadicDiv.mk_add]; congr 1; push_cast; ring }, by
      change mk (((p ^ e : ℕ) : ℚ_[p]) / (p : ℚ_[p]) ^ e) = 0
      rw [Nat.cast_pow, div_self hpne, TateTwistPadicDiv.mk_eq_zero_iff]; exact ⟨1, rfl⟩⟩
  have hlift_nat (k : ℕ) : liftHom (k : ZMod (p ^ e)) = mk ((k : ℚ_[p]) / (p : ℚ_[p]) ^ e) := by
    rw [show (k : ZMod (p ^ e)) = ((k : ℤ) : ZMod (p ^ e)) by norm_cast, ZMod.lift_coe]; simp
  let φ : ZMod (p ^ e) →+ ContCohomology.H0 G (TateTwistPadicDiv p χ i) :=
    { toFun := fun a ↦ ⟨liftHom a, (FixedPoints.mem_addSubgroup G _ _).2 fun g ↦ by
        have : NeZero (p ^ e) := ⟨pow_ne_zero e (Fact.out : p.Prime).ne_zero⟩
        rw [← ZMod.natCast_zmod_val a, hlift_nat, TateTwistPadicDiv.smul_mk,
          TateTwistPadicDiv.mk_eq_iff]
        obtain ⟨c, hc⟩ := (pow_dvd_sub_one_iff_le_cyclotomicWeightExp χ i hχ e).2 le_rfl g
        refine ⟨-(c * (a.val : ℤ_[p])), ?_⟩
        have hc' : (((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1 = (p : ℚ_[p]) ^ e * (c : ℚ_[p]) := by
          simpa using congrArg (PadicInt.Coe.ringHom (p := p)) hc
        rw [PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_natCast]
        have hpe : (p : ℚ_[p]) ^ e * ((a.val : ℚ_[p]) / (p : ℚ_[p]) ^ e) = (a.val : ℚ_[p]) :=
          mul_div_cancel₀ _ hpne
        linear_combination ((a.val : ℚ_[p]) / (p : ℚ_[p]) ^ e) * hc' + (c : ℚ_[p]) * hpe⟩,
      map_zero' := Subtype.ext (map_zero _), map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  have hbij : Function.Bijective φ := by
    have : NeZero (p ^ e) := ⟨pow_ne_zero e (Fact.out : p.Prime).ne_zero⟩
    constructor
    · rw [injective_iff_map_eq_zero]; intro a ha
      have h0 : liftHom a = 0 := congrArg Subtype.val ha
      rw [← ZMod.natCast_zmod_val a, hlift_nat, TateTwistPadicDiv.mk_eq_zero_iff] at h0
      rcases h0 with ⟨z, hz⟩
      have hmul : ((a.val : ℤ_[p]) : ℚ_[p]) = (((p : ℤ_[p]) ^ e * z : ℤ_[p]) : ℚ_[p]) := by
        rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_natCast]
        simpa [mul_div_cancel₀ _ hpne] using congrArg (fun t : ℚ_[p] ↦ (p : ℚ_[p]) ^ e * t) hz.symm
      rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
      exact (PadicInt.pow_p_dvd_natCast_iff e a.val).1 ⟨z, PadicInt.coe_inj.1 hmul⟩
    · rintro ⟨x, hx⟩
      induction x using QuotientAddGroup.induction_on with | H q =>
        obtain ⟨g₀, u, hu⟩ := exists_witness_sub_one_eq_pow_mul_unit χ i hχ
        have hfix : g₀ • (mk q : TateTwistPadicDiv p χ i) = mk q :=
          (FixedPoints.mem_addSubgroup G _ _).1 hx g₀
        rw [TateTwistPadicDiv.smul_mk, TateTwistPadicDiv.mk_eq_iff] at hfix
        rcases hfix with ⟨z, hz⟩; let w : ℤ_[p] := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (-z)
        have hpeq : (p : ℚ_[p]) ^ e * q = (w : ℚ_[p]) := by
          have hu' : ((((χ g₀ ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1) =
              (p : ℚ_[p]) ^ e * ((u : ℤ_[p]) : ℚ_[p]) := by
            simpa using congrArg (PadicInt.Coe.ringHom (p := p)) hu
          have hu_inv : (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * ((u : ℤ_[p]) : ℚ_[p]) = 1 := by
            rw [← PadicInt.coe_mul, ← Units.val_mul]; simp
          rw [PadicInt.coe_mul, PadicInt.coe_neg]
          linear_combination -((p : ℚ_[p]) ^ e * q) * hu_inv +
            (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (hz - q * hu')
        obtain ⟨t, ht⟩ := PadicInt.dvd_sub_appr w e
        refine ⟨(w.appr e : ZMod (p ^ e)), Subtype.ext ?_⟩
        change liftHom (w.appr e : ZMod (p ^ e)) = mk q
        rw [hlift_nat, TateTwistPadicDiv.mk_eq_iff]; refine ⟨t, ?_⟩
        have ht' : (w : ℚ_[p]) - (w.appr e : ℚ_[p]) = (p : ℚ_[p]) ^ e * (t : ℚ_[p]) := by
          simpa using congrArg (PadicInt.Coe.ringHom (p := p)) ht
        rw [show q = (w : ℚ_[p]) / (p : ℚ_[p]) ^ e by rw [← hpeq, mul_div_cancel_left₀ _ hpne],
          ← sub_div, ht', mul_div_cancel_left₀ _ hpne]
  exact (contCohomologyZeroEquiv G (TateTwistPadicDiv p χ i)).trans
    ((AddEquiv.ofBijective φ hbij).symm.trans (AddEquiv.cast (by rw [cyclotomicWeightModulus_def])))
theorem finite_contCohomologyZero_tateTwistPadicDiv (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) : Finite (contCohomology ℤ G (TateTwistPadicDiv p χ i) 0) :=
  have : NeZero (cyclotomicWeightModulus p χ i) := ⟨(cyclotomicWeightModulus_pos χ i).ne'⟩
  Finite.of_equiv _ (contCohomologyZeroTateTwistPadicDivEquiv χ i hχ).symm.toEquiv
theorem natCard_contCohomologyZero_tateTwistPadicDiv (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) :
    Nat.card (contCohomology ℤ G (TateTwistPadicDiv p χ i) 0) = cyclotomicWeightModulus p χ i := by
  rw [Nat.card_congr (contCohomologyZeroTateTwistPadicDivEquiv χ i hχ).toEquiv, Nat.card_zmod]
end WeightModulus
/-! ## Section 3: Bockstein Universal-Coefficient Sequence and `H¹` Torsion -/
section Bockstein
open TateTwistModPow (toZMod)
open TateTwistPadicInt (toPadicInt toModPow)
variable {G : Type v} [Group G] [TopologicalSpace G]
/-- The shifted tower `m ↦ (ℤ / p^(n + m) ℤ)(i)`. -/
@[expose] def tateTwistShiftedTower (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ) :
    DiscreteGModuleTower.{0, v, 0} ℤ G where
  obj m := TateTwistModPow p χ i (n + m)
  addCommGroup _ := inferInstance; module _ := inferInstance; topologicalSpace _ := inferInstance
  discreteTopology _ := inferInstance; distribMulAction _ := inferInstance
  smulCommClass _ := inferInstance; continuousSMul _ := inferInstance
  transition m := tateTwistModPowTransition p χ i (n + m)
  transition_smul m := tateTwistModPowTransition_smul p χ i (n + m)
/-- The constant tower `m ↦ (ℤ / p^n ℤ)(i)`. -/
@[expose] def tateTwistConstTower (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ) :
    DiscreteGModuleTower.{0, v, 0} ℤ G where
  obj _ := TateTwistModPow p χ i n
  addCommGroup _ := inferInstance; module _ := inferInstance; topologicalSpace _ := inferInstance
  discreteTopology _ := inferInstance; distribMulAction _ := inferInstance
  smulCommClass _ := inferInstance; continuousSMul _ := inferInstance
  transition _ := LinearMap.id; transition_smul _ _ _ := rfl
private def tateTwistMulMap (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (m n : ℕ) :
    TateTwistModPow p χ i m →ₗ[ℤ] TateTwistModPow p χ i (n + m) :=
  ((toZMod.symm.toAddMonoidHom.comp (zmodPowMulHom p (Nat.le_add_left m n))).comp
    toZMod.toAddMonoidHom).toIntLinearMap
private def tateTwistProjMap (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (m n : ℕ) :
    TateTwistModPow p χ i (n + m) →ₗ[ℤ] TateTwistModPow p χ i n :=
  ((toZMod.symm.toAddMonoidHom.comp
    (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right n m)) (ZMod (p ^ n))).toAddMonoidHom).comp
      toZMod.toAddMonoidHom).toIntLinearMap
/-- Bockstein short exact sequence of towers `((ℤ/p^m)(i)) → ((ℤ/p^(n+m))(i)) → ((ℤ/p^n)(i))`. -/
def tateTwistBocksteinShortExact (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ) :
    ShortExactDiscreteGModuleTower ℤ G
      (tateTwistTower p χ i) (tateTwistShiftedTower p χ i n) (tateTwistConstTower p χ i n) where
  f m := tateTwistMulMap p χ i m n; g m := tateTwistProjMap p χ i m n
  f_smul m g x := (toZMod (p := p) (χ := χ) (i := i) (n := n + m)).injective
    (zmodPowMulHom_mul_toZModPow p (Nat.le_add_left m n) _ _)
  g_smul m g x := (toZMod (p := p) (χ := χ) (i := i) (n := n)).injective (by
    change ZMod.castHom (pow_dvd_pow p (Nat.le_add_right n m)) (ZMod (p ^ n))
        (PadicInt.toZModPow (n + m) ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * toZMod x) = _
    rw [map_mul, castHom_toZModPow (Nat.le_add_right n m)]; rfl)
  f_comm m := LinearMap.ext fun x ↦ (toZMod (p := p) (χ := χ) (i := i) (n := n + m)).injective
    (zmodPowMulHom_castHom p m n (toZMod x))
  g_comm m := LinearMap.ext fun x ↦ (toZMod (p := p) (χ := χ) (i := i) (n := n)).injective
    (RingHom.congr_fun (ZMod.castHom_comp (pow_dvd_pow p (Nat.le_add_right n m))
      (pow_dvd_pow p (Nat.le_succ (n + m)))) (toZMod x))
  hf m _ _ h := (toZMod (p := p) (χ := χ) (i := i) (n := m)).injective
    (zmodPowMulHom_injective p (Nat.le_add_left m n)
      (congrArg (toZMod (p := p) (χ := χ) (i := i) (n := n + m)) h))
  hfg m y := by
    have : NeZero (p ^ (n + m)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let y' : TateTwistModPow p χ i (n + m) := y
    have h1 : tateTwistProjMap p χ i m n y' = 0 ↔ p ^ n ∣ (toZMod y').val := by
      rw [← (toZMod (p := p) (χ := χ) (i := i) (n := n)).map_eq_zero_iff]
      change ZMod.castHom (pow_dvd_pow p (Nat.le_add_right n m)) (ZMod (p ^ n)) (toZMod y') = 0 ↔ _
      conv_lhs => rw [← ZMod.natCast_zmod_val (toZMod y')]
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
    change tateTwistProjMap p χ i m n y' = 0 ↔ y' ∈ Set.range (tateTwistMulMap p χ i m n)
    rw [h1, show (p ^ n ∣ (toZMod y').val) ↔
        toZMod y' ∈ Set.range (zmodPowMulHom p (Nat.le_add_left m n)) by
      rw [mem_range_zmodPowMulHom_iff, Nat.add_sub_cancel]]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨toZMod.symm a, toZMod.injective ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨toZMod a, congrArg toZMod ha⟩⟩
  hg m y := by
    let y' : TateTwistModPow p χ i n := y
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_add_right n m)) (toZMod y')
    exact ⟨(toZMod (p := p) (χ := χ) (i := i) (n := n + m)).symm x,
      (toZMod (p := p) (χ := χ) (i := i) (n := n)).injective hx⟩
variable [IsTopologicalGroup G]
/-- Bockstein short complex `C^•(G, ℤ_p(i)) --(× p^n)--> C^•(G, ℤ_p(i)) → C^•(G, (ℤ/p^n)(i))`. -/
@[expose] def tateTwistBocksteinShortComplex (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (n : ℕ) : ShortComplex (CochainComplex (ModuleCat.{v} ℤ) ℕ) where
  X₁ := contCochainComplex ℤ G (TateTwistPadicInt p χ i)
  X₂ := contCochainComplex ℤ G (TateTwistPadicInt p χ i)
  X₃ := contCochainComplex ℤ G (TateTwistModPow p χ i n)
  f := contCochainComplexCoeffMap ℤ G
    ((p ^ n : ℕ) • (LinearMap.id : TateTwistPadicInt p χ i →ₗ[ℤ] _))
    (continuous_const_smul (p ^ n)) (fun g m ↦ (smul_comm g (p ^ n) m).symm)
  g := contCochainComplexCoeffMap ℤ G (toModPow n)
    (TateTwistPadicInt.continuous_toModPow n) (TateTwistPadicInt.toModPow_smul n)
  zero := by
    refine contCochainComplex_hom_ext fun k c γ ↦ toZMod.injective ?_
    let fm : TateTwistPadicInt p χ i →ₗ[ℤ] TateTwistPadicInt p χ i := (p ^ n : ℕ) • LinearMap.id
    have hf := contCochainComplexCoeffMap_f_apply (R := ℤ) (G := G) fm
      (continuous_const_smul (p ^ n)) (fun g m ↦ (smul_comm g (p ^ n) m).symm) k c γ
    have hg := contCochainComplexCoeffMap_f_apply (R := ℤ) (G := G) (toModPow n)
      (TateTwistPadicInt.continuous_toModPow n) (TateTwistPadicInt.toModPow_smul n) k
      (show ContCochain G (TateTwistPadicInt p χ i) k from
        ((contCochainComplexCoeffMap ℤ G fm (continuous_const_smul (p ^ n))
          (fun g m ↦ (smul_comm g (p ^ n) m).symm)).f k).hom c) γ
    refine (congrArg toZMod (hg.trans (congrArg (toModPow n) hf))).trans ?_
    rw [TateTwistPadicInt.toZMod_toModPow]
    change PadicInt.toZModPow n (toPadicInt ((p ^ n : ℕ) • c γ)) = toZMod 0
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow,
      (PadicInt.toZModPow_eq_zero_iff_dvd n _).2 (dvd_mul_right _ _), map_zero]
/-- Short exactness of `tateTwistBocksteinShortComplex` in every degree `k`. -/
theorem tateTwistBocksteinShortComplex_shortExact {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (n : ℕ) : (tateTwistBocksteinShortComplex p χ i n).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k ↦ ?_
  have hf_ap (c : ContCochain G (TateTwistPadicInt p χ i) k) (γ : Fin k → G) :
      (show ContCochain G (TateTwistPadicInt p χ i) k from
        ((tateTwistBocksteinShortComplex p χ i n).f.f k).hom c) γ = (p ^ n : ℕ) • c γ :=
    contCochainComplexCoeffMap_f_apply (R := ℤ) (G := G) ((p ^ n : ℕ) • LinearMap.id)
      (continuous_const_smul (p ^ n)) (fun g m ↦ (smul_comm g (p ^ n) m).symm) k c γ
  have hg_ap (c : ContCochain G (TateTwistPadicInt p χ i) k) (γ : Fin k → G) :
      (show ContCochain G (TateTwistModPow p χ i n) k from
        ((tateTwistBocksteinShortComplex p χ i n).g.f k).hom c) γ = toModPow n (c γ) :=
    contCochainComplexCoeffMap_f_apply (R := ℤ) (G := G) (toModPow n)
      (TateTwistPadicInt.continuous_toModPow n) (TateTwistPadicInt.toModPow_smul n) k c γ
  have hpne : (p : ℚ_[p]) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro c; let c' : ContCochain G (TateTwistPadicInt p χ i) k := c
    change ((tateTwistBocksteinShortComplex p χ i n).g.f k).hom c' = 0 ↔
      c' ∈ Set.range ((tateTwistBocksteinShortComplex p χ i n).f.f k).hom
    refine ⟨fun h0 ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have hdvd (γ : Fin k → G) : (p : ℤ_[p]) ^ n ∣ toPadicInt (c' γ) := by
        rw [← PadicInt.toZModPow_eq_zero_iff_dvd, ← TateTwistPadicInt.toZMod_toModPow, ← hg_ap c' γ,
          congrArg (fun d : ContCochain G (TateTwistModPow p χ i n) k ↦ d γ) h0]; exact map_zero _
      have hnorm (γ : Fin k → G) : ‖(toPadicInt (c' γ) : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1 := by
        obtain ⟨q, hq⟩ := hdvd γ
        rw [show (toPadicInt (c' γ) : ℚ_[p]) / (p : ℚ_[p]) ^ n = (q : ℚ_[p]) by
          rw [hq, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
            mul_div_cancel_left₀ _ hpne]]; exact PadicInt.norm_le_one q
      let liftFun : (Fin k → G) → TateTwistPadicInt p χ i := fun γ ↦
        toPadicInt.symm ⟨(toPadicInt (c' γ) : ℚ_[p]) / (p : ℚ_[p]) ^ n,
          (PadicInt.mem_subring_iff p).2 (hnorm γ)⟩
      have hind : Topology.IsInducing (fun x : TateTwistPadicInt p χ i ↦ (toPadicInt x : ℚ_[p])) :=
        (isometry_padicInt_coe (p := p)).isUniformInducing.isInducing
      refine ⟨⟨liftFun, hind.continuous_iff.2
          ((isometry_padicInt_coe.continuous.comp c'.continuous).div_const _)⟩,
        ContinuousMap.ext fun γ ↦ toPadicInt.injective (PadicInt.coe_inj.1 ?_)⟩
      rw [hf_ap, map_nsmul, nsmul_eq_mul, Nat.cast_pow, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_natCast]; exact mul_div_cancel₀ _ hpne
    · let a' : ContCochain G (TateTwistPadicInt p χ i) k := a
      have ha' : ((tateTwistBocksteinShortComplex p χ i n).f.f k).hom a' = c' := ha
      refine ContinuousMap.ext fun γ ↦ toZMod.injective ?_
      rw [hg_ap c' γ, ← ha', hf_ap a' γ, TateTwistPadicInt.toZMod_toModPow, map_nsmul, nsmul_eq_mul,
        Nat.cast_pow, (PadicInt.toZModPow_eq_zero_iff_dvd n _).2 (dvd_mul_right _ _)]
      exact (map_zero _).symm
  · intro c₁ c₂ h; let c₁' : ContCochain G (TateTwistPadicInt p χ i) k := c₁
    let c₂' : ContCochain G (TateTwistPadicInt p χ i) k := c₂
    have h' : ((tateTwistBocksteinShortComplex p χ i n).f.f k).hom c₁' =
        ((tateTwistBocksteinShortComplex p χ i n).f.f k).hom c₂' := h
    refine ContinuousMap.ext fun γ ↦ toPadicInt.injective ?_
    have hγ := congrArg (fun d : ContCochain G (TateTwistPadicInt p χ i) k ↦ toPadicInt (d γ)) h'
    rw [hf_ap c₁' γ, hf_ap c₂' γ, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_pow] at hγ
    exact mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hγ
  · intro c; let c' : ContCochain G (TateTwistModPow p χ i n) k := c
    have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
    let liftVal : TateTwistModPow p χ i n → TateTwistPadicInt p χ i :=
      fun z ↦ toPadicInt.symm ((toZMod z).val : ℤ_[p])
    let b : ContCochain G (TateTwistPadicInt p χ i) k := ⟨fun γ ↦ liftVal (c' γ),
      (continuous_of_discreteTopology (α := TateTwistModPow p χ i n) (f := liftVal)).comp
        c'.continuous⟩
    refine ⟨b, ContinuousMap.ext fun γ ↦ toZMod.injective ?_⟩
    change toZMod ((show ContCochain G (TateTwistModPow p χ i n) k from
      ((tateTwistBocksteinShortComplex p χ i n).g.f k).hom b) γ) = toZMod (c' γ)
    rw [hg_ap b γ, TateTwistPadicInt.toZMod_toModPow]
    change PadicInt.toZModPow n ((toZMod (c' γ)).val : ℤ_[p]) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
/-- Reduction homomorphism `H^k_cont(G, ℤ_p(i)) →ₗ[ℤ] H^k_cont(G, (ℤ / p^n ℤ)(i))`. -/
def tateTwistReductionMap (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n k : ℕ) :
    contCohomology ℤ G (TateTwistPadicInt p χ i) k →ₗ[ℤ]
      contCohomology ℤ G (TateTwistModPow p χ i n) k :=
  (contCohomologyCoeffMap ℤ G (toModPow n)
    (TateTwistPadicInt.continuous_toModPow n) (TateTwistPadicInt.toModPow_smul n) k).hom
/-- Bockstein homomorphism `H^k_cont(G, (ℤ / p^n ℤ)(i)) →ₗ[ℤ] H^{k+1}_cont(G, ℤ_p(i))`. -/
def tateTwistBocksteinConnecting (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n k : ℕ) :
    contCohomology ℤ G (TateTwistModPow p χ i n) k →ₗ[ℤ]
      contCohomology ℤ G (TateTwistPadicInt p χ i) (k + 1) :=
  ((tateTwistBocksteinShortComplex_shortExact χ i n).δ k (k + 1) rfl).hom
private lemma bockstein_f_homology_eq {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n k : ℕ) :
    (HomologicalComplex.homologyMap (tateTwistBocksteinShortComplex p χ i n).f k).hom =
      (p ^ n : ℤ) • (LinearMap.id : contCohomology ℤ G (TateTwistPadicInt p χ i) k →ₗ[ℤ] _) := by
  refine (contCohomologyCoeffMap_nsmul_id (G := G) (M := TateTwistPadicInt p χ i) (p ^ n) k).trans
    (LinearMap.ext fun x ↦ ?_)
  change (p ^ n : ℕ) • x = (p ^ n : ℤ) • x; rw [← natCast_zsmul, Nat.cast_pow]
/-- Long exactness at `H^k_cont(G, ℤ_p(i))`: `× p^n` followed by reduction mod `p^n` is exact. -/
theorem tateTwistBockstein_exact_at_padicInt {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (n k : ℕ) : Function.Exact
      ((p ^ n : ℤ) • (LinearMap.id : contCohomology ℤ G (TateTwistPadicInt p χ i) k →ₗ[ℤ] _))
      (tateTwistReductionMap p χ i n k) := by
  rw [← bockstein_f_homology_eq χ i n k]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((tateTwistBocksteinShortComplex_shortExact χ i n).homology_exact₂ k)
/-- Long exactness at `H^k_cont(G, (ℤ / p^n ℤ)(i))`: reduction followed by Bockstein is exact. -/
theorem tateTwistBockstein_exact_at_modPow {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (n k : ℕ) :
    Function.Exact (tateTwistReductionMap p χ i n k) (tateTwistBocksteinConnecting p χ i n k) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((tateTwistBocksteinShortComplex_shortExact χ i n).homology_exact₃ k (k + 1) rfl)
/-- Long exactness at `H^{k+1}_cont(G, ℤ_p(i))`: Bockstein followed by `× p^n` is exact. -/
theorem tateTwistBockstein_exact_at_padicInt_succ {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ)
    (i : ℤ) (n k : ℕ) : Function.Exact (tateTwistBocksteinConnecting p χ i n k)
      ((p ^ n : ℤ) • (LinearMap.id :
        contCohomology ℤ G (TateTwistPadicInt p χ i) (k + 1) →ₗ[ℤ] _)) := by
  rw [← bockstein_f_homology_eq χ i n (k + 1)]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((tateTwistBocksteinShortComplex_shortExact χ i n).homology_exact₁ k (k + 1) rfl)
/-- Quotient map `H^k_cont(G, ℤ_p(i)) ⧸ (p^n • H^k) →ₗ[ℤ] H^k_cont(G, (ℤ / p^n ℤ)(i))`. -/
def tateTwistUniversalCoeffQuotMap (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n k : ℕ) :
    (contCohomology ℤ G (TateTwistPadicInt p χ i) k ⧸
        LinearMap.range (((p ^ n : ℤ) • LinearMap.id) :
          contCohomology ℤ G (TateTwistPadicInt p χ i) k →ₗ[ℤ] _)) →ₗ[ℤ]
      contCohomology ℤ G (TateTwistModPow p χ i n) k :=
  intLinearOfAddHom (Submodule.liftQ (LinearMap.range (((p ^ n : ℤ) • LinearMap.id) :
      contCohomology ℤ G (TateTwistPadicInt p χ i) k →ₗ[ℤ] _)) (tateTwistReductionMap p χ i n k)
    (fun _ ⟨x, hx⟩ ↦ hx ▸ (tateTwistBockstein_exact_at_padicInt χ i n k _).2 ⟨x, rfl⟩)
  ).toAddMonoidHom
/-- Bockstein map into `p^n`-torsion: `H^k(G, (ℤ / p^n ℤ)(i)) →ₗ[ℤ] H^{k+1}(G, ℤ_p(i))[p^n]`. -/
def tateTwistUniversalCoeffToTorsion (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n k : ℕ) :
    contCohomology ℤ G (TateTwistModPow p χ i n) k →ₗ[ℤ]
      LinearMap.ker (((p ^ n : ℤ) • LinearMap.id) :
        contCohomology ℤ G (TateTwistPadicInt p χ i) (k + 1) →ₗ[ℤ] _) :=
  intLinearOfAddHom (LinearMap.codRestrict _ (tateTwistBocksteinConnecting p χ i n k) fun c ↦
    (tateTwistBockstein_exact_at_padicInt_succ χ i n k _).2 ⟨c, rfl⟩).toAddMonoidHom
variable {p : ℕ} [Fact p.Prime]
private lemma tateTwistUniversalCoeffQuotMap_mk (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n k : ℕ)
    (x : contCohomology ℤ G (TateTwistPadicInt p χ i) k) :
    tateTwistUniversalCoeffQuotMap p χ i n k (Submodule.Quotient.mk x) =
      tateTwistReductionMap p χ i n k x := by
  unfold tateTwistUniversalCoeffQuotMap; rw [intLinearOfAddHom_apply]; rfl
private lemma tateTwistUniversalCoeffToTorsion_val (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n k : ℕ)
    (c : contCohomology ℤ G (TateTwistModPow p χ i n) k) :
    (tateTwistUniversalCoeffToTorsion p χ i n k c :
        contCohomology ℤ G (TateTwistPadicInt p χ i) (k + 1)) =
      tateTwistBocksteinConnecting p χ i n k c := congrArg Subtype.val (intLinearOfAddHom_apply _ c)
/-- **Bockstein / Universal-Coefficient Short Exact Sequence** in every degree `k` and level `n`:
`0 → H^k(G, ℤ_p(i)) ⧸ p^n → H^k(G, (ℤ/p^n)(i)) → H^{k+1}(G, ℤ_p(i))[p^n] → 0`. -/
theorem tateTwistUniversalCoeff_shortExact (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n k : ℕ) :
    Function.Injective (tateTwistUniversalCoeffQuotMap p χ i n k) ∧
      Function.Exact (tateTwistUniversalCoeffQuotMap p χ i n k)
        (tateTwistUniversalCoeffToTorsion p χ i n k) ∧
      Function.Surjective (tateTwistUniversalCoeffToTorsion p χ i n k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    induction q using Submodule.Quotient.induction_on with | H x =>
      rw [tateTwistUniversalCoeffQuotMap_mk] at hq; rw [Submodule.Quotient.mk_eq_zero]
      exact (tateTwistBockstein_exact_at_padicInt χ i n k x).1 hq
  · intro c; rw [Subtype.ext_iff, tateTwistUniversalCoeffToTorsion_val]
    change tateTwistBocksteinConnecting p χ i n k c = 0 ↔ _
    rw [tateTwistBockstein_exact_at_modPow χ i n k c]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨Submodule.Quotient.mk x, by rwa [tateTwistUniversalCoeffQuotMap_mk]⟩,
      fun ⟨q, hq⟩ ↦ by
        induction q using Submodule.Quotient.induction_on with | H x =>
          rw [tateTwistUniversalCoeffQuotMap_mk] at hq; exact ⟨x, hq⟩⟩
  · rintro ⟨y, hy⟩; obtain ⟨c, hc⟩ := (tateTwistBockstein_exact_at_padicInt_succ χ i n k y).1 hy
    exact ⟨c, Subtype.ext ((tateTwistUniversalCoeffToTorsion_val χ i n k c).trans hc)⟩
/-- For `k = 0` with `χ ^ i ≠ 1`, `H⁰_cont(G, (ℤ / p^n ℤ)(i)) ≃+ H¹_cont(G, ℤ_p(i))[p^n]`. -/
def tateTwistH0ModPowEquivH1PowTorsion (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ)
    (hχ : ∃ g : G, χ g ^ i ≠ 1) : contCohomology ℤ G (TateTwistModPow p χ i n) 0 ≃+
      LinearMap.ker (((p ^ n : ℤ) • LinearMap.id) :
        contCohomology ℤ G (TateTwistPadicInt p χ i) 1 →ₗ[ℤ] _) := by
  obtain ⟨_, hex, hsurj⟩ := tateTwistUniversalCoeff_shortExact χ i n 0
  have hinj : Function.Injective (tateTwistUniversalCoeffToTorsion p χ i n 0) := by
    rw [injective_iff_map_eq_zero]; intro c hc; obtain ⟨q, rfl⟩ := (hex c).1 hc
    induction q using Submodule.Quotient.induction_on with | H x =>
      rw [contCohomologyZero_tateTwistPadicInt_eq_zero χ i hχ x]; exact map_zero _
  exact (LinearEquiv.ofBijective (tateTwistUniversalCoeffToTorsion p χ i n 0)
    ⟨hinj, hsurj⟩).toAddEquiv
/-- Every torsion element of `H¹_cont(G, ℤ_p(i))` is `p`-power torsion. -/
theorem tateTwistH1_torsion_isPPowerTorsion (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    {x : contCohomology ℤ G (TateTwistPadicInt p χ i) 1}
    (hx : x ∈ AddCommGroup.torsion (contCohomology ℤ G (TateTwistPadicInt p χ i) 1)) :
    ∃ r : ℕ, p ^ r • x = 0 := by
  have hNne : addOrderOf x ≠ 0 := (addOrderOf_pos_iff.2 ((AddCommGroup.mem_torsion _).1 hx)).ne'
  set r := (addOrderOf x).factorization p; set m := ordCompl[p] (addOrderOf x)
  have hcop : p.Coprime m :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.2 (Nat.not_dvd_ordCompl Fact.out hNne)
  refine ⟨r, (TateTwistPadicInt.nsmul_bijective_cohomology_of_coprime (p := p) (χ := χ) (i := i)
    1 hcop).1 ?_⟩; dsimp only
  rw [smul_zero, ← mul_smul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self, addOrderOf_nsmul_eq_zero]
/-- Whenever `χ ^ i ≠ 1`, `H¹_cont(G, ℤ_p(i))_tors ≃+ ZMod (w_i^{(p)}(χ))`. -/
def tateTwistH1TorsionEquivZMod (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (hχ : ∃ g : G, χ g ^ i ≠ 1) :
    AddCommGroup.torsion (contCohomology ℤ G (TateTwistPadicInt p χ i) 1) ≃+
      ZMod (cyclotomicWeightModulus p χ i) := by
  let e := cyclotomicWeightExp p χ i; let H1 := contCohomology ℤ G (TateTwistPadicInt p χ i) 1
  let K (n : ℕ) := LinearMap.ker (((p ^ n : ℤ) • LinearMap.id) : H1 →ₗ[ℤ] H1)
  have hK_equiv (n : ℕ) (hn : e ≤ n) : K n ≃+ ZMod (cyclotomicWeightModulus p χ i) :=
    (tateTwistH0ModPowEquivH1PowTorsion χ i n hχ).symm.trans
      (contCohomologyZeroTateTwistModPowEquivOfLe χ i hχ hn)
  have hK_le {m n : ℕ} (hmn : m ≤ n) : K m ≤ K n := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢; change (p ^ n : ℤ) • x = 0
    rw [show (p ^ n : ℤ) = (p ^ (n - m) : ℤ) * (p ^ m : ℤ) by
      rw [← pow_add, Nat.sub_add_cancel hmn], mul_smul, show (p ^ m : ℤ) • x =
        0 from hx, zsmul_zero]
  have hK_eq (n : ℕ) (hn : e ≤ n) : K n = K e := le_antisymm (by
    have : NeZero (cyclotomicWeightModulus p χ i) := ⟨(cyclotomicWeightModulus_pos χ i).ne'⟩
    have : Finite (K n) := Finite.of_equiv _ (hK_equiv n hn).symm.toEquiv
    let ι : K e → K n := fun x ↦ ⟨x.1, hK_le hn x.2⟩
    have hsurj := ((Nat.bijective_iff_injective_and_card ι).2
      ⟨fun a b h ↦ Subtype.ext (by simpa [ι] using congrArg Subtype.val h), by
        rw [Nat.card_congr (hK_equiv e le_rfl).toEquiv, Nat.card_congr (hK_equiv n hn).toEquiv]⟩).2
    intro x hx; obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
    have hxy : y.1 = x := congrArg Subtype.val hy; rw [← hxy]; exact y.2) (hK_le hn)
  have htors_eq : AddCommGroup.torsion H1 = (K e).toAddSubgroup := by
    ext x; constructor
    · intro hx; obtain ⟨r, hr⟩ := tateTwistH1_torsion_isPPowerTorsion χ i hx
      have hmem : x ∈ K (max r e) := by
        rw [LinearMap.mem_ker]; change (p ^ max r e : ℤ) • x = 0
        rw [← Nat.cast_pow, natCast_zsmul, show p ^ max r e = p ^ (max r e - r) * p ^ r by
          rw [← pow_add, Nat.sub_add_cancel (le_max_left r e)], mul_smul, hr, smul_zero]
      rwa [hK_eq (max r e) (le_max_right r e)] at hmem
    · intro hx; rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
      exact ⟨p ^ e, pow_pos (Fact.out : p.Prime).pos e,
        by rw [← natCast_zsmul, Nat.cast_pow]; exact hx⟩
  exact ({ toFun := fun x ↦ ⟨x.1, by rw [← Submodule.mem_toAddSubgroup, ← htors_eq]; exact x.2⟩,
           invFun := fun x ↦ ⟨x.1, by rw [htors_eq]; exact x.2⟩,
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
      AddCommGroup.torsion H1 ≃+ K e).trans (hK_equiv e le_rfl)
/-- **Torsion of `H¹_cont(G, ℤ_p(i))` equals `H⁰_cont(G, (ℚ_p / ℤ_p)(i))`** whenever `χ ^ i ≠ 1`. -/
def tateTwistH1TorsionEquivH0PadicDiv (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (hχ : ∃ g : G, χ g ^ i ≠ 1) :
    AddCommGroup.torsion (contCohomology ℤ G (TateTwistPadicInt p χ i) 1) ≃+
      contCohomology ℤ G (TateTwistPadicDiv p χ i) 0 :=
  (tateTwistH1TorsionEquivZMod χ i hχ).trans (contCohomologyZeroTateTwistPadicDivEquiv χ i hχ).symm
end Bockstein
/-! ## Section 4: Exact Higher Cyclotomic Weight Modulus `w_i^{(p)}(ℚ)` and Sanity Witnesses -/
section RationalWeightModulus
private lemma zpow_mem_up_iff_natAbs {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (i : ℤ) (k : ℕ) :
    u ^ i ∈ unitsPrincipal p k ↔ u ^ i.natAbs ∈ unitsPrincipal p k := by
  rcases Int.natAbs_eq i with hi | hi
  · conv_lhs => rw [hi]; rw [zpow_natCast]
  · conv_lhs => rw [hi]; rw [zpow_neg, zpow_natCast, Subgroup.inv_mem_iff]
private lemma rat_forall_mem_up_iff (p : ℕ) [Fact p.Prime] (i : ℤ) (k : ℕ) :
    (∀ g : Field.absoluteGaloisGroup ℚ,
        continuousLocalCyclotomicCharacter p ℚ g ^ i ∈ unitsPrincipal p k) ↔
      ∀ u : ℤ_[p]ˣ, u ^ i.natAbs ∈ unitsPrincipal p k := by
  refine ⟨fun h u ↦ ?_, fun h g ↦ (zpow_mem_up_iff_natAbs _ i k).2 (h _)⟩
  obtain ⟨g, hg⟩ := surjective_localCyclotomicCharacter_rat p u
  rw [← zpow_mem_up_iff_natAbs, ← hg, ← continuousLocalCyclotomicCharacter_apply]; exact h g
private lemma rat_exists_notMem_up_iff (p : ℕ) [Fact p.Prime] (i : ℤ) (k : ℕ) :
    (∃ g : Field.absoluteGaloisGroup ℚ,
        continuousLocalCyclotomicCharacter p ℚ g ^ i ∉ unitsPrincipal p k) ↔
      ∃ u : ℤ_[p]ˣ, u ^ i.natAbs ∉ unitsPrincipal p k := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨_, by rwa [← zpow_mem_up_iff_natAbs]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨g, hg⟩ := surjective_localCyclotomicCharacter_rat p u
  exact ⟨g, by rwa [continuousLocalCyclotomicCharacter_apply, hg, zpow_mem_up_iff_natAbs]⟩
private lemma pow_coprime_notMem_up_succ {p : ℕ} [Fact p.Prime] {f : ℕ} (hf : 0 < f)
    {u : ℤ_[p]ˣ} (hu : u ∈ unitsPrincipal p f) (hu' : u ∉ unitsPrincipal p (f + 1))
    {q : ℕ} (hq : p.Coprime q) : u ^ q ∉ unitsPrincipal p (f + 1) := by
  intro huq; have hup : u ^ p ∈ unitsPrincipal p (f + 1) := by
    simpa [pow_one] using pow_pow_mem_unitsPrincipal hf hu 1
  have hbez := Nat.gcd_eq_gcd_ab p q; rw [hq.gcd_eq_one, Nat.cast_one] at hbez
  have hu1 : u = (u ^ p) ^ Nat.gcdA p q * (u ^ q) ^ Nat.gcdB p q := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]
  exact hu' (hu1 ▸ (unitsPrincipal p (f + 1)).mul_mem
    ((unitsPrincipal p (f + 1)).zpow_mem hup _) ((unitsPrincipal p (f + 1)).zpow_mem huq _))
private lemma pow_padicValNat_mul_ordCompl (p : ℕ) [Fact p.Prime] (m : ℕ) :
    p ^ padicValNat p m * ordCompl[p] m = m := by
  have hv : m.factorization p = padicValNat p m := by
    rw [Nat.factorization_def m Fact.out, Nat.padicValNat_def]
  simpa only [hv] using Nat.ordProj_mul_ordCompl_eq_self m p
/-- For a prime `p` and `i` with `¬ (p - 1 ∣ i.natAbs)`, `cyclotomicWeightExp = 0` for `ℚ`. -/
theorem cyclotomicWeightExp_rat_odd_of_not_dvd (p : ℕ) [Fact p.Prime] {i : ℤ}
    (hdvd : ¬ (p - 1 ∣ i.natAbs)) :
    cyclotomicWeightExp p (continuousLocalCyclotomicCharacter p ℚ) i = 0 := by
  refine cyclotomicWeightExp_eq_of_mem_of_exists_notMem _ _
    (fun _ ↦ by rw [unitsPrincipal_zero]; trivial) ?_
  rw [rat_exists_notMem_up_iff]; obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let e1 : (ZMod (p ^ 1))ˣ ≃* (ZMod p)ˣ := Units.mapEquiv (ZMod.ringEquivCongr (pow_one p))
  obtain ⟨u, hu⟩ := PadicInt.unitsToZModPow_surjective (p := p) 1 (e1.symm ζ)
  refine ⟨u, fun hmem ↦ hdvd ?_⟩
  have h1 : PadicInt.unitsToZModPow (p := p) 1 (u ^ i.natAbs) = 1 :=
    (unitsToZModPow_eq_one_iff (p := p)).2 hmem; rw [map_pow, hu] at h1
  have hord : orderOf ζ ∣ i.natAbs :=
    orderOf_dvd_of_pow_eq_one (by simpa [map_pow] using congrArg e1 h1)
  rwa [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)] at hord
/-- For an odd prime `p` and `i` with `¬ (p - 1 ∣ i.natAbs)`, `w_i^{(p)}(ℚ) = 1`. -/
theorem cyclotomicWeightModulus_rat_odd_of_not_dvd (p : ℕ) [Fact p.Prime] {i : ℤ}
    (hdvd : ¬ (p - 1 ∣ i.natAbs)) :
    cyclotomicWeightModulus p (continuousLocalCyclotomicCharacter p ℚ) i = 1 := by
  rw [cyclotomicWeightModulus_def, cyclotomicWeightExp_rat_odd_of_not_dvd p hdvd, pow_zero]
/-- For odd `p` and `i ≠ 0` with `p - 1 ∣ i.natAbs`, `cyclotomicWeightExp = 1 + v_p(|i|)`. -/
theorem cyclotomicWeightExp_rat_odd_of_dvd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {i : ℤ}
    (hi : i ≠ 0) (hdvd : p - 1 ∣ i.natAbs) :
    cyclotomicWeightExp p (continuousLocalCyclotomicCharacter p ℚ) i =
      1 + padicValNat p i.natAbs := by
  set m := i.natAbs; have hm : m ≠ 0 := Int.natAbs_ne_zero.2 hi
  set v := padicValNat p m; set q := ordCompl[p] m
  have hfac : p ^ v * q = m := pow_padicValNat_mul_ordCompl p m
  have hcop : p.Coprime q :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.2 (Nat.not_dvd_ordCompl Fact.out hm)
  refine cyclotomicWeightExp_eq_of_mem_of_exists_notMem _ _ ?_ ?_
  · rw [rat_forall_mem_up_iff]; intro u
    have hcop_pm : (p ^ v).Coprime (p - 1) := Nat.Coprime.pow_left v <|
      (Fact.out : p.Prime).coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt
        (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
        (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos))
    obtain ⟨r, hr⟩ := hcop_pm.symm.dvd_of_dvd_mul_left (hfac.symm ▸ hdvd)
    have hu1 : u ^ (p - 1) ∈ unitsPrincipal p 1 := by
      rw [← unitsToZModPow_eq_one_iff, map_pow, ← show Fintype.card (ZMod (p ^ 1))ˣ = p - 1 by
        rw [ZMod.card_units_eq_totient, pow_one, Nat.totient_prime (Fact.out : p.Prime)]]
      exact pow_card_eq_one
    have hpow := pow_pow_mem_unitsPrincipal (p := p) Nat.one_pos
      (hr ▸ pow_mul u (p - 1) r ▸ (unitsPrincipal p 1).pow_mem hu1 r) v
    rwa [← pow_mul, mul_comm q (p ^ v), hfac] at hpow
  · rw [rat_exists_notMem_up_iff]; obtain ⟨u, hu, hu'⟩ :=
      exists_mem_unitsPrincipal_and_notMem_succ_of_pos (p := p) (f := 1) Nat.one_pos
    have hpow := pow_pow_notMem_unitsPrincipal (p := p) (f := 1) Nat.one_pos (fun h ↦ absurd h hp2)
      ((unitsPrincipal p 1).pow_mem hu q) (pow_coprime_notMem_up_succ Nat.one_pos hu hu' hcop) v
    exact ⟨u, by rwa [← pow_mul, mul_comm q (p ^ v), hfac] at hpow⟩
/-- For odd `p` and `i ≠ 0` with `p - 1 ∣ i.natAbs`, `w_i^{(p)}(ℚ) = p ^ (1 + v_p(|i|))`. -/
theorem cyclotomicWeightModulus_rat_odd_of_dvd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {i : ℤ}
    (hi : i ≠ 0) (hdvd : p - 1 ∣ i.natAbs) :
    cyclotomicWeightModulus p (continuousLocalCyclotomicCharacter p ℚ) i =
      p ^ (1 + padicValNat p i.natAbs) := by
  rw [cyclotomicWeightModulus_def, cyclotomicWeightExp_rat_odd_of_dvd p hp2 hi hdvd]
/-- For `p = 2` and odd `i : ℤ`, the cyclotomic weight exponent for `ℚ` is `1`. -/
theorem cyclotomicWeightExp_rat_two_of_odd {i : ℤ} (hi : Odd i) :
    cyclotomicWeightExp 2 (continuousLocalCyclotomicCharacter 2 ℚ) i = 1 := by
  have hm_odd : Odd i.natAbs := by rcases hi with ⟨k, rfl⟩; rw [Nat.odd_iff]; omega
  refine cyclotomicWeightExp_eq_of_mem_of_exists_notMem _ _
    (fun _ ↦ by rw [unitsPrincipal_two_one]; trivial) ?_
  rw [rat_exists_notMem_up_iff]; refine ⟨(-1 : ℤ_[2]ˣ), ?_⟩
  rw [show (-1 : ℤ_[2]ˣ) ^ i.natAbs = -1 from Units.ext (by simpa using Odd.neg_one_pow hm_odd),
    neg_one_mem_unitsPrincipal_two_iff]; omega
/-- For `p = 2` and odd `i : ℤ`, `w_i^{(2)}(ℚ) = 2`. -/
theorem cyclotomicWeightModulus_rat_two_of_odd {i : ℤ} (hi : Odd i) :
    cyclotomicWeightModulus 2 (continuousLocalCyclotomicCharacter 2 ℚ) i = 2 := by
  rw [cyclotomicWeightModulus_def, cyclotomicWeightExp_rat_two_of_odd hi, pow_one]
/-- For `p = 2` and even `i ≠ 0`, `cyclotomicWeightExp = 2 + padicValNat 2 i.natAbs` for `ℚ`. -/
theorem cyclotomicWeightExp_rat_two_of_even {i : ℤ} (hi : i ≠ 0) (heven : Even i) :
    cyclotomicWeightExp 2 (continuousLocalCyclotomicCharacter 2 ℚ) i =
      2 + padicValNat 2 i.natAbs := by
  set m := i.natAbs; have hm : m ≠ 0 := Int.natAbs_ne_zero.2 hi
  set v := padicValNat 2 m; set q := ordCompl[2] m
  have hfac : 2 ^ v * q = m := pow_padicValNat_mul_ordCompl 2 m
  have hcop : (2 : ℕ).Coprime q :=
    (Fact.out : Nat.Prime 2).coprime_iff_not_dvd.2 (Nat.not_dvd_ordCompl Fact.out hm)
  have hv_pos : 1 ≤ v := by
    rw [show v = multiplicity 2 m from Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd hm (by rcases heven with ⟨k, rfl⟩; exact ⟨k.natAbs, by omega⟩)
  refine cyclotomicWeightExp_eq_of_mem_of_exists_notMem _ _ ?_ ?_
  · rw [rat_forall_mem_up_iff]; intro u
    have hu2 : u ^ 2 ∈ unitsPrincipal 2 3 := by
      rw [mem_unitsPrincipal_iff]; simpa [show (2 : ℤ_[2]) ^ 3 = 8 by norm_num] using
        PadicInt.eight_dvd_sq_sub_one_of_isUnit u.isUnit
    have hpow := pow_pow_mem_unitsPrincipal (p := 2) (f := 3) (by decide)
      ((unitsPrincipal 2 3).pow_mem hu2 q) (v - 1)
    have hmul : 2 * (q * 2 ^ (v - 1)) = m := by
      calc 2 * (q * 2 ^ (v - 1)) = 2 ^ (1 + (v - 1)) * q := by rw [pow_add, pow_one]; ring
        _ = m := by rw [Nat.add_sub_of_le hv_pos, hfac]
    rwa [show 3 + (v - 1) = 2 + v by omega, ← pow_mul, ← pow_mul, hmul] at hpow
  · rw [rat_exists_notMem_up_iff]; obtain ⟨u, hu, hu'⟩ :=
      exists_mem_unitsPrincipal_and_notMem_succ_of_pos (p := 2) (f := 2) (by decide)
    have hpow := pow_pow_notMem_unitsPrincipal (p := 2) (f := 2) (by decide) (fun _ ↦ le_rfl)
      ((unitsPrincipal 2 2).pow_mem hu q) (pow_coprime_notMem_up_succ (by decide) hu hu' hcop) v
    exact ⟨u, by rwa [← pow_mul, mul_comm q (2 ^ v), hfac] at hpow⟩
/-- For `p = 2` and even `i ≠ 0`, `w_i^{(2)}(ℚ) = 2 ^ (2 + padicValNat 2 i.natAbs)`. -/
theorem cyclotomicWeightModulus_rat_two_of_even {i : ℤ} (hi : i ≠ 0) (heven : Even i) :
    cyclotomicWeightModulus 2 (continuousLocalCyclotomicCharacter 2 ℚ) i =
      2 ^ (2 + padicValNat 2 i.natAbs) := by
  rw [cyclotomicWeightModulus_def, cyclotomicWeightExp_rat_two_of_even hi heven]
/-- For every prime `p` and `i ≠ 0`, the `i`-th power of the cyclotomic character is nontrivial. -/
theorem exists_localCyclotomicCharacter_rat_zpow_ne_one (p : ℕ) [Fact p.Prime] {i : ℤ}
    (hi : i ≠ 0) :
    ∃ g : Field.absoluteGaloisGroup ℚ, continuousLocalCyclotomicCharacter p ℚ g ^ i ≠ 1 := by
  obtain ⟨u, hu, hu'⟩ :=
    exists_mem_unitsPrincipal_and_notMem_succ_of_pos (p := p) (f := 2) (by decide)
  have hnotfin := not_isOfFinOrder_of_mem_unitsPrincipal (p := p) (f := 2) (by decide)
    (fun _ ↦ le_rfl) hu (fun h1 ↦ hu' (h1.symm ▸ (unitsPrincipal p 3).one_mem))
  obtain ⟨g, hg⟩ := surjective_localCyclotomicCharacter_rat p u
  refine ⟨g, fun h1 ↦ hnotfin ?_⟩; rw [continuousLocalCyclotomicCharacter_apply, hg] at h1
  rw [isOfFinOrder_iff_pow_eq_one]; refine ⟨i.natAbs, Int.natAbs_pos.2 hi, ?_⟩
  rcases Int.natAbs_eq i with h | h
  · rwa [h, zpow_natCast] at h1
  · rwa [h, zpow_neg, zpow_natCast, inv_eq_one] at h1
/-- Vanishing of `H⁰_cont(G_ℚ, ℤ_p(i))` for every prime `p` and every nonzero integer `i`. -/
theorem subsingleton_contCohomologyZero_cyclotomicTateTwistPadicInt_rat (p : ℕ) [Fact p.Prime]
    {i : ℤ} (hi : i ≠ 0) : Subsingleton (contCohomology ℤ (Field.absoluteGaloisGroup ℚ)
      (cyclotomicTateTwistPadicInt p ℚ i) 0) :=
  subsingleton_contCohomologyZero_tateTwistPadicInt _ i
    (exists_localCyclotomicCharacter_rat_zpow_ne_one p hi)
/-! ### Concrete Evaluations over `ℚ` -/
theorem cyclotomicWeightModulus_rat_three_one :
    cyclotomicWeightModulus 3 (continuousLocalCyclotomicCharacter 3 ℚ) 1 = 1 :=
  cyclotomicWeightModulus_rat_odd_of_not_dvd 3 (by decide)
theorem cyclotomicWeightModulus_rat_three_two :
    cyclotomicWeightModulus 3 (continuousLocalCyclotomicCharacter 3 ℚ) 2 = 3 := by
  have h := cyclotomicWeightModulus_rat_odd_of_dvd 3 (by decide) (i := 2) (by decide) (by decide)
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide)] at h; simpa using h
theorem cyclotomicWeightModulus_rat_three_six :
    cyclotomicWeightModulus 3 (continuousLocalCyclotomicCharacter 3 ℚ) 6 = 9 := by
  have h := cyclotomicWeightModulus_rat_odd_of_dvd 3 (by decide) (i := 6) (by decide) (by decide)
  have hv : padicValNat 3 (6 : ℤ).natAbs = 1 := by
    rw [Nat.padicValNat_def]; change multiplicity 3 (3 * 2) = 1
    rw [Nat.multiplicity_mul (by decide) (by decide), Nat.multiplicity_self (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide)]
  rw [hv] at h; simpa using h
theorem cyclotomicWeightModulus_rat_two_one :
    cyclotomicWeightModulus 2 (continuousLocalCyclotomicCharacter 2 ℚ) 1 = 2 :=
  cyclotomicWeightModulus_rat_two_of_odd ⟨0, by decide⟩
theorem cyclotomicWeightModulus_rat_two_two :
    cyclotomicWeightModulus 2 (continuousLocalCyclotomicCharacter 2 ℚ) 2 = 8 := by
  have h := cyclotomicWeightModulus_rat_two_of_even (i := 2) (by decide) ⟨1, by decide⟩
  rw [Nat.padicValNat_def, show multiplicity 2 (2 : ℤ).natAbs = 1 from
    Nat.multiplicity_self (by decide)] at h; simpa using h
theorem cyclotomicWeightModulus_rat_two_four :
    cyclotomicWeightModulus 2 (continuousLocalCyclotomicCharacter 2 ℚ) 4 = 16 := by
  have h := cyclotomicWeightModulus_rat_two_of_even (i := 4) (by decide) ⟨2, by decide⟩
  have hv : padicValNat 2 (4 : ℤ).natAbs = 2 := by
    rw [Nat.padicValNat_def]; change multiplicity 2 (2 ^ 2) = 2; rw [Nat.multiplicity_prime_pow]
  rw [hv] at h; simpa using h
end RationalWeightModulus
end PaperLib.NumberTheory.JannsenCohomology
