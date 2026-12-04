/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.DiscreteTowerMilnor
public import PaperLib.NumberTheory.Iwasawa.JannsenContinuousTateMilnor.PadicCompletion
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# General Finite-Level, Inverse-Limit, and Direct-Limit Kummer Cohomology Sequences

This module develops general finite-level, inverse-limit, and direct-limit Kummer cohomology
exact sequences for discrete continuous `G`-modules on which multiplication by a prime `p` is
surjective, all under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.JannsenCohomology.limContCohomology`: continuous cohomology
  `H^m_cont(G, lim_k T_k)` of the inverse-limit `G`-module of a tower.
* `PaperLib.NumberTheory.JannsenCohomology.kummerTorsionTower`, `kummerShortExactTower`:
  the `p^k`-torsion discrete `G`-module tower `(U[p^k])_k` and its Kummer short exact sequence.

## Main results

* `PaperLib.NumberTheory.JannsenCohomology.jannsenMilnorAddEquivOfIsML`:
  additive Jannsen–Milnor isomorphism `H^{k+1}_cont(G, lim T) ≃+ lim_n H^{k+1}_cont(G, T_n)`.
* Finite-level short exact sequence
  `0 → H^m(G, U) / p^k → H^{m+1}(G, U[p^k]) → H^{m+1}(G, U)[p^k] → 0`.
* Inverse-limit degree-2 exact sequence
  `0 → H¹(G, U)[p^∞] → H²_cont(G, T_p(U)) → T_p(H²(G, U)) → 0` when `H¹(G, U)` is finite.
* Direct-limit identification `colim_k (M / p^k M, × p) ≃+ M ⊗[ℤ] (ℚ_[p] ⧸ ℤ_[p])`, degree-1
  exact sequence `0 → U^G ⊗[ℤ] (ℚ_[p] ⧸ ℤ_[p]) → colim_k H¹(G, U[p^k]) → H¹(G, U)[p^∞] → 0`,
  and degree-2 isomorphism `colim_k H²(G, U[p^k]) ≃+ H²(G, U)[p^∞]`.

## References

* J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257–274.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Chapter II.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti
open scoped TensorProduct

universe u v

private lemma neZero_prime_pow_seq (p : ℕ) [Fact p.Prime] (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩

private lemma up_rel_succ (m : ℕ) : (ComplexShape.up ℕ).Rel m (m + 1) := rfl

private lemma nsmul_smul_eq {G : Type*} [Group G] {U : Type*} [AddCommGroup U]
    [DistribMulAction G U] (n : ℕ) (g : G) (u : U) : n • (g • u) = g • (n • u) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, smul_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, ih, smul_add]

private def addHomToModuleCatLinear {A B : ModuleCat.{u} ℤ} (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add'
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    induction r using Int.induction_on with
    | zero =>
      rw [@zero_smul ℤ A _ _ A.isModule.toMulActionWithZero.toSMulWithZero,
        @zero_smul ℤ B _ _ B.isModule.toMulActionWithZero.toSMulWithZero, map_zero]
    | succ k ih =>
      rw [@add_smul ℤ A _ _ A.isModule, @add_smul ℤ B _ _ B.isModule,
        @one_smul ℤ A _ A.isModule.toMulAction, @one_smul ℤ B _ B.isModule.toMulAction,
        map_add, ih]
    | pred k ih =>
      rw [@sub_smul ℤ A _ _ A.isModule, @sub_smul ℤ B _ _ B.isModule,
        @one_smul ℤ A _ A.isModule.toMulAction, @one_smul ℤ B _ B.isModule.toMulAction,
        map_sub, ih]

private lemma mem_torsionBy_nat_iff {A : Type*} [AddCommGroup A] (n : ℕ) (x : A) :
    x ∈ AddSubgroup.torsionBy A (n : ℤ) ↔ n • x = 0 := by
  change (n : ℤ) • x = 0 ↔ n • x = 0; rw [natCast_zsmul]

private def addEquivRTensor {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (e : A ≃+ B) : A ⊗[ℤ] C ≃+ B ⊗[ℤ] C :=
  (LinearEquiv.rTensor C e.toIntLinearEquiv).toAddEquiv

private def pPowerTorsionIntEquiv (p : ℕ) (A : ModuleCat.{u} ℤ) :
    @pPowerTorsion p ℤ _ A _ A.isModule ≃+
      @pPowerTorsion p ℤ _ A _ (AddCommGroup.toIntModule A) where
  toFun x := ⟨x.1, (@mem_pPowerTorsion_iff p ℤ _ A _ (AddCommGroup.toIntModule A) _).2
    ((@mem_pPowerTorsion_iff p ℤ _ A _ A.isModule _).1 x.2)⟩
  invFun x := ⟨x.1, (@mem_pPowerTorsion_iff p ℤ _ A _ A.isModule _).2
    ((@mem_pPowerTorsion_iff p ℤ _ A _ (AddCommGroup.toIntModule A) _).1 x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def modPowMk (p : ℕ) {M : Type u} [AddCommGroup M] (k : ℕ) :
    M →+ (modPowTower p M).obj (op k) :=
  (pPowSubmodule p M k).mkQ.toAddMonoidHom

private def modPowLift {p : ℕ} {M N : Type u} [AddCommGroup M] [AddCommGroup N] (k : ℕ)
    (f : M →+ N) (hf : ∀ m : M, f (p ^ k • m) = 0) :
    (modPowTower p M).obj (op k) →+ N :=
  (Submodule.liftQ (pPowSubmodule p M k) f.toIntLinearMap fun x hx ↦ by
    rw [LinearMap.mem_ker]; obtain ⟨y, rfl⟩ := (mem_pPowSubmodule_iff p k x).1 hx; exact hf y
  ).toAddMonoidHom

@[elab_as_elim]
private lemma modPow_ind {p : ℕ} {M : Type u} [AddCommGroup M] {k : ℕ}
    {P : (modPowTower p M).obj (op k) → Prop} (h : ∀ m : M, P (modPowMk p k m))
    (x : (modPowTower p M).obj (op k)) : P x :=
  Submodule.Quotient.induction_on _ x h

private lemma modPowMk_eq_iff {p : ℕ} {M : Type u} [AddCommGroup M] (k : ℕ) (a b : M) :
    modPowMk p k a = modPowMk p k b ↔ ∃ y : M, p ^ k • y = a - b :=
  (Submodule.Quotient.eq _).trans (mem_pPowSubmodule_iff p k (a - b))

/-- Continuous cohomology `H^m_cont(G, lim_k T_k)` of the inverse-limit `G`-module of a tower. -/
abbrev limContCohomology {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : DiscreteGModuleTower ℤ G) (m : ℕ) : Type _ :=
  @contCohomology ℤ _ G _ _ _ T.LimModule _ T.instModuleLimModule
    _ _ T.instContinuousConstSMulLimModule _ T.instSMulCommClassLimModule _ m

private def linearEquivToAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {mA : Module ℤ A} {mB : Module ℤ B}
    (e : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ A B _ _ mA mB) : A ≃+ B :=
  { toFun := e.toFun, invFun := e.invFun, left_inv := e.left_inv, right_inv := e.right_inv
    map_add' := e.map_add' }

/-- Additive Jannsen–Milnor isomorphism `H^{k+1}_cont(G, lim T) ≃+ lim_n H^{k+1}_cont(G, T_n)`. -/
def jannsenMilnorAddEquivOfIsML {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (T : DiscreteGModuleTower ℤ G) (hML : T.toModuleTower.IsMittagLeffler)
    (k : ℕ) (hH : (T.cochainComplexTower.homology k).IsMittagLeffler) :
    limContCohomology T (k + 1) ≃+ (T.cochainComplexTower.homology (k + 1)).lim :=
  linearEquivToAddEquiv (T.jannsenMilnorIsoOfIsMittagLeffler hML k hH)

/-- Transition map on degree-`m` cohomology of a `DiscreteGModuleTower` equals the induced map. -/
theorem cochainComplexTower_homology_transition_eq {R : Type*} [Ring R]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : DiscreteGModuleTower R G) (m k : ℕ) :
    (T.cochainComplexTower.homology m).transition k =
      (contCohomologyCoeffMap R G (T.transition k) continuous_of_discreteTopology
        (T.transition_smul k) m).hom :=
  ((T.cochainComplexTower.homology m).transition_def k).trans
    (congrArg (fun ψ : T.cochainComplexTower.obj (op (k + 1)) ⟶
        T.cochainComplexTower.obj (op k) ↦ (HomologicalComplex.homologyMap ψ m).hom)
      (Functor.ofOpSequence_map_homOfLE_succ _ k))

/-! ## Section 1: Discrete Torsion Tower `U[p^k]` and Finite-Level Kummer Exact Sequences -/

/-- The `n`-torsion discrete `G`-submodule `U[n] = { u : U // n • u = 0 }`. -/
@[ext]
structure KummerTorsion (G : Type*) (U : Type u) [AddCommGroup U] (n : ℕ) where
  /-- The underlying element of `U`. -/
  val : U
  /-- Proof that `val` is killed by `n`. -/
  nsmul_eq_zero : n • val = 0

instance instAddCommGroupKummerTorsion (G : Type*) (U : Type u) [AddCommGroup U] (n : ℕ) :
    AddCommGroup (KummerTorsion G U n) where
  zero := ⟨0, smul_zero n⟩
  add x y := ⟨x.val + y.val, by rw [smul_add, x.2, y.2, add_zero]⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.2, neg_zero]⟩
  sub x y := ⟨x.val - y.val, by rw [smul_sub, x.2, y.2, sub_zero]⟩
  nsmul k x := ⟨k • x.val, by rw [smul_comm, x.2, smul_zero]⟩
  zsmul k x := ⟨k • x.val, by rw [smul_comm, x.2, smul_zero]⟩
  add_assoc _ _ _ := KummerTorsion.ext (add_assoc _ _ _)
  zero_add _ := KummerTorsion.ext (zero_add _)
  add_zero _ := KummerTorsion.ext (add_zero _)
  nsmul_zero _ := KummerTorsion.ext (zero_nsmul _)
  nsmul_succ _ _ := KummerTorsion.ext (succ_nsmul _ _)
  zsmul_zero' _ := KummerTorsion.ext (zero_zsmul _)
  zsmul_succ' k x := KummerTorsion.ext (by
    change ((k + 1 : ℕ) : ℤ) • x.val = (k : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' k x := KummerTorsion.ext (by
    change (Int.negSucc k) • x.val = -(((k + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  sub_eq_add_neg _ _ := KummerTorsion.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := KummerTorsion.ext (neg_add_cancel _)
  add_comm _ _ := KummerTorsion.ext (add_comm _ _)

instance instTopologicalSpaceKummerTorsion (G : Type*) (U : Type u) [AddCommGroup U] (n : ℕ) :
    TopologicalSpace (KummerTorsion G U n) := ⊥

instance instDiscreteTopologyKummerTorsion (G : Type*) (U : Type u) [AddCommGroup U] (n : ℕ) :
    DiscreteTopology (KummerTorsion G U n) := ⟨rfl⟩

instance instDistribMulActionKummerTorsion (G : Type*) [Group G] (U : Type u) [AddCommGroup U]
    [DistribMulAction G U] (n : ℕ) : DistribMulAction G (KummerTorsion G U n) where
  smul g x := ⟨g • x.val, by rw [nsmul_smul_eq, x.2, smul_zero]⟩
  one_smul _ := KummerTorsion.ext (one_smul _ _)
  mul_smul _ _ _ := KummerTorsion.ext (mul_smul _ _ _)
  smul_zero _ := KummerTorsion.ext (smul_zero _)
  smul_add _ _ _ := KummerTorsion.ext (smul_add _ _ _)

instance instContinuousSMulKummerTorsion (G : Type*) [Group G] [TopologicalSpace G] (U : Type u)
    [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U] [DistribMulAction G U]
    [ContinuousSMul G U] (n : ℕ) : ContinuousSMul G (KummerTorsion G U n) :=
  ⟨continuous_discrete_rng.2 fun x ↦ by
    rw [show (fun p : G × KummerTorsion G U n ↦ p.1 • p.2) ⁻¹' {x} =
        (fun p : G × KummerTorsion G U n ↦ (p.1, p.2.val)) ⁻¹'
          ((fun q : G × U ↦ q.1 • q.2) ⁻¹' {x.val}) from
      Set.ext fun ⟨_, _⟩ ↦ ⟨fun h ↦ congrArg KummerTorsion.val h, fun h ↦ KummerTorsion.ext h⟩]
    exact (isOpen_discrete {x.val}).preimage continuous_smul |>.preimage
      (continuous_fst.prodMk (continuous_of_discreteTopology.comp continuous_snd))⟩

/-- Inclusion `U[n] →ₗ[ℤ] U`. -/
def kummerTorsionIncl (G : Type*) (U : Type u) [AddCommGroup U] (n : ℕ) :
    KummerTorsion G U n →ₗ[ℤ] U where
  toFun := KummerTorsion.val; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
theorem kummerTorsionIncl_apply (G : Type*) (U : Type u) [AddCommGroup U] (n : ℕ)
    (x : KummerTorsion G U n) : kummerTorsionIncl G U n x = x.val := by rfl

private lemma kummerTorsionIncl_smul (G : Type*) [Group G] (U : Type u) [AddCommGroup U]
    [DistribMulAction G U] (n : ℕ) (g : G) (x : KummerTorsion G U n) :
    kummerTorsionIncl G U n (g • x) = g • kummerTorsionIncl G U n x := rfl

/-- Transition `U[p^{k+1}] →ₗ[ℤ] U[p^k]` given by multiplication by `p`. -/
def kummerTorsionTransition (G : Type*) (p : ℕ) (U : Type u) [AddCommGroup U] (k : ℕ) :
    KummerTorsion G U (p ^ (k + 1)) →ₗ[ℤ] KummerTorsion G U (p ^ k) where
  toFun x := ⟨p • x.val, by rw [← mul_smul, ← pow_succ, x.2]⟩
  map_add' _ _ := KummerTorsion.ext (smul_add _ _ _)
  map_smul' _ _ := KummerTorsion.ext (smul_comm _ _ _)

@[simp]
theorem kummerTorsionTransition_apply (G : Type*) (p : ℕ) (U : Type u) [AddCommGroup U] (k : ℕ)
    (x : KummerTorsion G U (p ^ (k + 1))) :
    (kummerTorsionTransition G p U k x).val = p • x.val := by rfl

/-- Inclusion `U[p^i] →ₗ[ℤ] U[p^j]` for `i ≤ j`. -/
def kummerTorsionInclLE (G : Type*) (p : ℕ) (U : Type u) [AddCommGroup U] {i j : ℕ} (h : i ≤ j) :
    KummerTorsion G U (p ^ i) →ₗ[ℤ] KummerTorsion G U (p ^ j) where
  toFun x := ⟨x.val, by rw [← Nat.add_sub_of_le h, pow_add, mul_comm, mul_smul, x.2, smul_zero]⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp]
theorem kummerTorsionInclLE_apply (G : Type*) (p : ℕ) (U : Type u) [AddCommGroup U] {i j : ℕ}
    (h : i ≤ j) (x : KummerTorsion G U (p ^ i)) :
    (kummerTorsionInclLE G p U h x).val = x.val := by rfl

private lemma kummerTorsionInclLE_smul (G : Type*) [Group G] (p : ℕ) (U : Type u) [AddCommGroup U]
    [DistribMulAction G U] {i j : ℕ} (h : i ≤ j) (g : G) (x : KummerTorsion G U (p ^ i)) :
    kummerTorsionInclLE G p U h (g • x) = g • kummerTorsionInclLE G p U h x := rfl

/-- The discrete `G`-module tower `(U[p^k])_{k ∈ ℕ}` with multiplication-by-`p` transitions. -/
@[expose]
def kummerTorsionTower (G : Type*) [Group G] [TopologicalSpace G] (p : ℕ) (U : Type u)
    [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U] [DistribMulAction G U]
    [ContinuousSMul G U] : DiscreteGModuleTower ℤ G where
  obj k := KummerTorsion G U (p ^ k)
  addCommGroup _ := inferInstance; module _ := inferInstance; topologicalSpace _ := inferInstance
  discreteTopology _ := inferInstance; distribMulAction _ := inferInstance
  smulCommClass _ := inferInstance; continuousSMul _ := inferInstance
  transition k := kummerTorsionTransition G p U k
  transition_smul _ g x := KummerTorsion.ext (by
    have h : ∀ (n : ℕ) (u : U), n • (g • u) = g • (n • u) := fun n u ↦ by
      induction n with
      | zero => rw [zero_nsmul, zero_nsmul, smul_zero]
      | succ m ih => rw [succ_nsmul, succ_nsmul, ih, smul_add]
    exact h p x.val)

/-- The inverse-limit `G`-module `T_p(U) = lim_k U[p^k]`. -/
abbrev KummerTorsionLim (G : Type*) [Group G] [TopologicalSpace G] (p : ℕ) (U : Type u)
    [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U] [DistribMulAction G U]
    [ContinuousSMul G U] : Type _ := (kummerTorsionTower G p U).LimModule

private def evalCochain {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {d : ℕ}
    (c : (contCochainComplex ℤ G M).X d) (γ : Fin d → G) : M :=
  let f : ContCochain G M d := c; f γ

private lemma evalCochain_zero {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {d : ℕ} (γ : Fin d → G) :
    evalCochain (0 : (contCochainComplex ℤ G M).X d) γ = 0 := rfl

private lemma evalCochain_add {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {d : ℕ}
    (c₁ c₂ : (contCochainComplex ℤ G M).X d) (γ : Fin d → G) :
    evalCochain (c₁ + c₂) γ = evalCochain c₁ γ + evalCochain c₂ γ := rfl

private lemma evalCochain_ext {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {d : ℕ}
    {c₁ c₂ : (contCochainComplex ℤ G M).X d}
    (h : ∀ γ, evalCochain c₁ γ = evalCochain c₂ γ) : c₁ = c₂ :=
  ContinuousMap.ext h

private lemma contCochainComplexCoeffMap_apply {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M N : Type u} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →ₗ[ℤ] N) (hf : Continuous f) (hsmul : ∀ g m, f (g • m) = g • f m)
    (d : ℕ) (c : (contCochainComplex ℤ G M).X d) (γ : Fin d → G) :
    evalCochain (((contCochainComplexCoeffMap ℤ G f hf hsmul).f d).hom c) γ =
      f (evalCochain c γ) :=
  (congrArg (fun φ : ContCochain G M d →ₗ[ℤ] ContCochain G N d ↦ φ c γ)
    (contCochainComplexMap_f_hom ℤ (ContinuousMonoidHom.id G) f hf hsmul d)).trans
    (contCochainMap_apply _ _ _ _ _ _)

private lemma nsmul_id_cochain_apply {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Type u} [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U] (n d : ℕ) (c : (contCochainComplex ℤ G U).X d)
    (γ : Fin d → G) :
    evalCochain (((n • 𝟙 (contCochainComplex ℤ G U)).f d).hom c) γ = n • evalCochain c γ := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul, HomologicalComplex.zero_f_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, evalCochain_zero]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, HomologicalComplex.add_f_apply, ModuleCat.hom_add,
      LinearMap.add_apply, evalCochain_add, ih]; rfl

private lemma pow_nsmul_surjective {U : Type*} [AddCommGroup U] {p : ℕ}
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) (k : ℕ) :
    Function.Surjective (fun u : U ↦ p ^ k • u) := by
  induction k with
  | zero => intro u; exact ⟨u, by dsimp only; rw [pow_zero, one_smul]⟩
  | succ k ih =>
    intro u; obtain ⟨v, rfl⟩ := hsurj u; obtain ⟨w, rfl⟩ := ih v
    exact ⟨w, by dsimp only; rw [pow_succ', mul_smul]⟩

private lemma homologyMap_nsmul_id {C : CochainComplex (ModuleCat.{u} ℤ) ℕ} (n m : ℕ) :
    HomologicalComplex.homologyMap (n • 𝟙 C) m = n • 𝟙 (C.homology m) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, HomologicalComplex.homologyMap_zero]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, HomologicalComplex.homologyMap_add, ih,
      HomologicalComplex.homologyMap_id]

private lemma nsmul_id_moduleCat_apply {M : ModuleCat.{u} ℤ} (n : ℕ) (x : M) :
    (n • 𝟙 M).hom x = n • x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; rfl
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact congrArg (· + x) ih

private lemma homologyMap_nsmul_id_apply {C : CochainComplex (ModuleCat.{u} ℤ) ℕ} (n m : ℕ)
    (x : C.homology m) :
    (HomologicalComplex.homologyMap (n • 𝟙 C) m).hom x = n • x := by
  rw [homologyMap_nsmul_id, nsmul_id_moduleCat_apply]

private lemma homologyMap_comp_apply {C D E : CochainComplex (ModuleCat.{u} ℤ) ℕ}
    (f : C ⟶ D) (g : D ⟶ E) (m : ℕ) (x : C.homology m) :
    (HomologicalComplex.homologyMap (f ≫ g) m).hom x =
      (HomologicalComplex.homologyMap g m).hom ((HomologicalComplex.homologyMap f m).hom x) := by
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

private abbrev kummerShortComplex (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U] (k : ℕ) :
    ShortComplex (CochainComplex (ModuleCat ℤ) ℕ) where
  X₁ := contCochainComplex ℤ G (KummerTorsion G U (p ^ k))
  X₂ := contCochainComplex ℤ G U
  X₃ := contCochainComplex ℤ G U
  f := contCochainComplexCoeffMap ℤ G (kummerTorsionIncl G U (p ^ k))
    continuous_of_discreteTopology (kummerTorsionIncl_smul G U (p ^ k))
  g := p ^ k • 𝟙 (contCochainComplex ℤ G U)
  zero := by
    ext d : 1; apply ModuleCat.hom_ext; refine LinearMap.ext fun c ↦ evalCochain_ext fun γ ↦ ?_
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.zero_f_apply, ModuleCat.hom_zero, LinearMap.zero_apply, evalCochain_zero,
      nsmul_id_cochain_apply, contCochainComplexCoeffMap_apply]
    exact (evalCochain c γ).2

private lemma kummerShortComplex_shortExact (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U]
    [DiscreteTopology U] [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) (k : ℕ) :
    (kummerShortComplex G p U k).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun d ↦
    ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro (c : (contCochainComplex ℤ G U).X d)
    refine ⟨fun hc ↦ ?_, fun ⟨(a : (contCochainComplex ℤ G (KummerTorsion G U (p ^ k))).X d), ha⟩
      ↦ ?_⟩
    · have hpt (γ : Fin d → G) : p ^ k • evalCochain c γ = 0 := by
        have hγ : evalCochain (((p ^ k • 𝟙 (contCochainComplex ℤ G U)).f d).hom c) γ = 0 :=
          (congrArg (fun f : (contCochainComplex ℤ G U).X d ↦ evalCochain f γ) hc).trans
            (evalCochain_zero γ)
        rwa [nsmul_id_cochain_apply] at hγ
      let cf : ContCochain G U d := c
      refine ⟨⟨fun γ ↦ ⟨cf γ, hpt γ⟩, continuous_discrete_rng.2 fun x ↦ by
        rw [show (fun γ ↦ (⟨cf γ, hpt γ⟩ : KummerTorsion G U (p ^ k))) ⁻¹' {x} =
            cf ⁻¹' {x.val} from
          Set.ext fun _ ↦ ⟨fun h ↦ congrArg KummerTorsion.val h, fun h ↦ KummerTorsion.ext h⟩]
        exact (isOpen_discrete {x.val}).preimage cf.continuous⟩,
        evalCochain_ext fun γ ↦ contCochainComplexCoeffMap_apply (kummerTorsionIncl G U (p ^ k))
          continuous_of_discreteTopology (kummerTorsionIncl_smul G U (p ^ k)) d _ γ⟩
    · subst ha; refine evalCochain_ext fun γ ↦ ?_
      have h1 : evalCochain (((kummerShortComplex G p U k).f.f d).hom a) γ =
          (evalCochain a γ).val :=
        contCochainComplexCoeffMap_apply (kummerTorsionIncl G U (p ^ k))
          continuous_of_discreteTopology (kummerTorsionIncl_smul G U (p ^ k)) d a γ
      exact (nsmul_id_cochain_apply (p ^ k) d _ γ).trans
        ((congrArg (p ^ k • ·) h1).trans ((evalCochain a γ).2.trans (evalCochain_zero γ).symm))
  · intro (a : (contCochainComplex ℤ G _).X d) (b : (contCochainComplex ℤ G _).X d) h
    refine evalCochain_ext fun γ ↦ KummerTorsion.ext ?_
    have hγ : evalCochain (((contCochainComplexCoeffMap ℤ G (kummerTorsionIncl G U (p ^ k))
        continuous_of_discreteTopology (kummerTorsionIncl_smul G U (p ^ k))).f d).hom a) γ =
      evalCochain (((contCochainComplexCoeffMap ℤ G (kummerTorsionIncl G U (p ^ k))
        continuous_of_discreteTopology (kummerTorsionIncl_smul G U (p ^ k))).f d).hom b) γ :=
      congrArg (fun f : (contCochainComplex ℤ G U).X d ↦ evalCochain f γ) h
    rwa [contCochainComplexCoeffMap_apply, contCochainComplexCoeffMap_apply] at hγ
  · intro (c : (contCochainComplex ℤ G U).X d); choose s hs using pow_nsmul_surjective hsurj k
    let cf : ContCochain G U d := c
    exact ⟨⟨fun γ ↦ s (cf γ), continuous_of_discreteTopology.comp cf.continuous⟩,
      evalCochain_ext fun γ ↦ (nsmul_id_cochain_apply (p ^ k) d _ γ).trans (hs (cf γ))⟩

/-- Connecting map `H^m(G, U) / p^k H^m(G, U) →+ H^{m+1}(G, U[p^k])`. -/
def kummerDeltaLift (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) (m k : ℕ) :
    (modPowTower p (contCohomology ℤ G U m)).obj (op k) →+
      contCohomology ℤ G (KummerTorsion G U (p ^ k)) (m + 1) :=
  modPowLift k
    (((kummerShortComplex_shortExact G p U hsurj k).δ m (m + 1) (up_rel_succ m)).hom.toAddMonoidHom)
    fun y ↦ by
      have hex : Function.Exact
          (HomologicalComplex.homologyMap (kummerShortComplex G p U k).g m).hom
          ((kummerShortComplex_shortExact G p U hsurj k).δ m (m + 1) (up_rel_succ m)).hom :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
          ((kummerShortComplex_shortExact G p U hsurj k).homology_exact₃ m (m + 1) (up_rel_succ m))
      exact (hex (p ^ k • y)).2
        ⟨y, homologyMap_nsmul_id_apply (C := contCochainComplex ℤ G U) (p ^ k) m y⟩

/-- Corestricted inclusion map `H^{m+1}(G, U[p^k]) →+ H^{m+1}(G, U)[p^k]`. -/
def kummerInclToTorsion (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) (m k : ℕ) :
    contCohomology ℤ G (KummerTorsion G U (p ^ k)) (m + 1) →+
      TateModuleLevel p (contCohomology ℤ G U (m + 1)) k where
  toFun x := ⟨(HomologicalComplex.homologyMap (kummerShortComplex G p U k).f (m + 1)).hom x, by
    have hex : Function.Exact
        (HomologicalComplex.homologyMap (kummerShortComplex G p U k).f (m + 1)).hom
        (HomologicalComplex.homologyMap (kummerShortComplex G p U k).g (m + 1)).hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        ((kummerShortComplex_shortExact G p U hsurj k).homology_exact₂ (m + 1))
    have h0 := (hex _).2 ⟨x, rfl⟩
    exact (mem_torsionBy_nat_iff (p ^ k) _).2
      ((homologyMap_nsmul_id_apply (C := contCochainComplex ℤ G U) (p ^ k) (m + 1) _).symm.trans
        h0)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- **Finite-level Kummer short exact sequence** for any discrete `G`-module `U` with `p • ·`
surjective: `0 → H^m(G, U) / p^k → H^{m+1}(G, U[p^k]) → H^{m+1}(G, U)[p^k] → 0`. -/
theorem contCohomology_kummer_shortExact (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U]
    [DiscreteTopology U] [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) (m k : ℕ) :
    Function.Injective (kummerDeltaLift G p U hsurj m k) ∧
      Function.Exact (kummerDeltaLift G p U hsurj m k) (kummerInclToTorsion G p U hsurj m k) ∧
      Function.Surjective (kummerInclToTorsion G p U hsurj m k) := by
  have hS := kummerShortComplex_shortExact G p U hsurj k
  have hex₁ : Function.Exact (hS.δ m (m + 1) (up_rel_succ m)).hom
      (HomologicalComplex.homologyMap (kummerShortComplex G p U k).f (m + 1)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hS.homology_exact₁ m (m + 1) (up_rel_succ m))
  have hex₂ : Function.Exact
      (HomologicalComplex.homologyMap (kummerShortComplex G p U k).f (m + 1)).hom
      (HomologicalComplex.homologyMap (kummerShortComplex G p U k).g (m + 1)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS.homology_exact₂ (m + 1))
  have hex₃ : Function.Exact (HomologicalComplex.homologyMap (kummerShortComplex G p U k).g m).hom
      (hS.δ m (m + 1) (up_rel_succ m)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hS.homology_exact₃ m (m + 1) (up_rel_succ m))
  refine ⟨fun x y h ↦ ?_, fun x ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · induction x using modPow_ind with
    | h a =>
      induction y using modPow_ind with
      | h b =>
        rw [modPowMk_eq_iff]
        have hsub : (hS.δ m (m + 1) (up_rel_succ m)).hom (a - b) = 0 := by
          have hab : ((hS.δ m (m + 1) (up_rel_succ m)).hom a) =
              ((hS.δ m (m + 1) (up_rel_succ m)).hom b) := h
          exact (map_sub (hS.δ m (m + 1) (up_rel_succ m)).hom a b).trans (sub_eq_zero.2 hab)
        obtain ⟨c, hc⟩ := (hex₃ (a - b)).1 hsub
        exact ⟨c, (homologyMap_nsmul_id_apply (C := contCochainComplex ℤ G U)
          (p ^ k) m c).symm.trans hc⟩
  · refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · obtain ⟨u, hu⟩ := (hex₁ x).1 (congrArg Subtype.val hx)
      exact ⟨modPowMk p k u, hu⟩
    · subst ha
      induction a using modPow_ind with
      | h u => exact Subtype.ext ((hex₁ _).2 ⟨u, rfl⟩)
  · obtain ⟨x, hx⟩ := (hex₂ y).1 (by
      exact (homologyMap_nsmul_id_apply (C := contCochainComplex ℤ G U)
        (p ^ k) (m + 1) y).trans ((mem_torsionBy_nat_iff (p ^ k) y).1 hy))
    exact ⟨x, Subtype.ext hx⟩

/-! ## Section 2: Inverse-Limit Degree-2 Kummer Sequence -/

private lemma kummerTorsionTransition_smul (G : Type v) [Group G] (p : ℕ) (U : Type u)
    [AddCommGroup U] [DistribMulAction G U] (k : ℕ) (g : G) (x : KummerTorsion G U (p ^ (k + 1))) :
    kummerTorsionTransition G p U k (g • x) = g • kummerTorsionTransition G p U k x :=
  KummerTorsion.ext (nsmul_smul_eq p g x.val)

private def kummerShortComplexTransition (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U]
    [DiscreteTopology U] [DistribMulAction G U] [ContinuousSMul G U] (k : ℕ) :
    kummerShortComplex G p U (k + 1) ⟶ kummerShortComplex G p U k where
  τ₁ := contCochainComplexCoeffMap ℤ G (kummerTorsionTransition G p U k)
    continuous_of_discreteTopology (kummerTorsionTransition_smul G p U k)
  τ₂ := p • 𝟙 (contCochainComplex ℤ G U); τ₃ := 𝟙 (contCochainComplex ℤ G U)
  comm₁₂ := by
    ext d : 1; apply ModuleCat.hom_ext; refine LinearMap.ext fun c ↦ evalCochain_ext fun γ ↦ ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      nsmul_id_cochain_apply, contCochainComplexCoeffMap_apply, contCochainComplexCoeffMap_apply,
      contCochainComplexCoeffMap_apply]; rfl
  comm₂₃ := by
    change (p • 𝟙 (contCochainComplex ℤ G U)) ≫ (p ^ k • 𝟙 (contCochainComplex ℤ G U)) =
      (p ^ (k + 1) • 𝟙 (contCochainComplex ℤ G U)) ≫ 𝟙 (contCochainComplex ℤ G U)
    rw [Category.comp_id, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp,
      ← mul_nsmul, pow_succ']

private def kummerTowerF (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) (m : ℕ) :
    modPowTower p (contCohomology ℤ G U m) ⟶
      (kummerTorsionTower G p U).cochainComplexTower.homology (m + 1) :=
  mkModuleTowerHom (F := modPowTower p (contCohomology ℤ G U m))
    (G := (kummerTorsionTower G p U).cochainComplexTower.homology (m + 1))
    (fun k ↦ addHomToModuleCatLinear (kummerDeltaLift G p U hsurj m k)) fun k ↦ by
      rw [modPowTower_transition, cochainComplexTower_homology_transition_eq]
      refine LinearMap.ext fun x ↦ ?_
      induction x using modPow_ind with
      | h u =>
        have hnat := HomologicalComplex.HomologySequence.δ_naturality
          (kummerShortComplexTransition G p U k)
          (kummerShortComplex_shortExact G p U hsurj (k + 1))
          (kummerShortComplex_shortExact G p U hsurj k) m (m + 1) (up_rel_succ m)
        rw [show (kummerShortComplexTransition G p U k).τ₃ = 𝟙 (contCochainComplex ℤ G U) from rfl,
          HomologicalComplex.homologyMap_id, Category.id_comp] at hnat
        exact (congrArg (fun φ ↦ φ.hom u) hnat).symm

private def kummerTowerG (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) (m : ℕ) :
    (kummerTorsionTower G p U).cochainComplexTower.homology (m + 1) ⟶
      tateModuleTower p (contCohomology ℤ G U (m + 1)) :=
  mkModuleTowerHom (F := (kummerTorsionTower G p U).cochainComplexTower.homology (m + 1))
    (G := tateModuleTower p (contCohomology ℤ G U (m + 1)))
    (fun k ↦ addHomToModuleCatLinear (kummerInclToTorsion G p U hsurj m k)) fun k ↦ by
      rw [tateModuleTower_transition, cochainComplexTower_homology_transition_eq]
      refine LinearMap.ext fun x ↦ Subtype.ext ?_
      have hcomm : (HomologicalComplex.homologyMap
            ((kummerShortComplexTransition G p U k).τ₁ ≫ (kummerShortComplex G p U k).f)
            (m + 1)).hom x =
          (HomologicalComplex.homologyMap
            ((kummerShortComplex G p U (k + 1)).f ≫ (kummerShortComplexTransition G p U k).τ₂)
            (m + 1)).hom x :=
        congrArg (fun φ : (kummerShortComplex G p U (k + 1)).X₁ ⟶ (kummerShortComplex G p U k).X₂ ↦
          (HomologicalComplex.homologyMap φ (m + 1)).hom x)
          (kummerShortComplexTransition G p U k).comm₁₂
      have hl := homologyMap_comp_apply (kummerShortComplexTransition G p U k).τ₁
        (kummerShortComplex G p U k).f (m + 1) x
      have hr := homologyMap_comp_apply (kummerShortComplex G p U (k + 1)).f
        (kummerShortComplexTransition G p U k).τ₂ (m + 1) x
      have hr2 : (HomologicalComplex.homologyMap
            (kummerShortComplexTransition G p U k).τ₂ (m + 1)).hom
          ((HomologicalComplex.homologyMap (kummerShortComplex G p U (k + 1)).f (m + 1)).hom x) =
          p • (HomologicalComplex.homologyMap (kummerShortComplex G p U (k + 1)).f (m + 1)).hom x :=
        homologyMap_nsmul_id_apply (C := contCochainComplex ℤ G U) p (m + 1) _
      have hr3 : p • (HomologicalComplex.homologyMap
            (kummerShortComplex G p U (k + 1)).f (m + 1)).hom x =
          ((tateModuleTransition p (contCohomology ℤ G U (m + 1)) k
            (kummerInclToTorsion G p U hsurj m (k + 1) x) :
              TateModuleLevel p (contCohomology ℤ G U (m + 1)) k) :
            contCohomology ℤ G U (m + 1)) :=
        (TauCeti.tateModuleTransition_apply p (contCohomology ℤ G U (m + 1)) k
          (kummerInclToTorsion G p U hsurj m (k + 1) x)).symm
      exact hl.symm.trans (hcomm.trans (hr.trans (hr2.trans hr3)))

/-- The levelwise short exact sequence of towers
`0 → (H^m(G, U) / p^k) → H^{m+1}(G, U[p^k]) → H^{m+1}(G, U)[p^k] → 0`. -/
def kummerShortExactTower (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) (m : ℕ) :
    ShortExactTower (modPowTower p (contCohomology ℤ G U m))
      ((kummerTorsionTower G p U).cochainComplexTower.homology (m + 1))
      (tateModuleTower p (contCohomology ℤ G U (m + 1))) where
  f := kummerTowerF G p U hsurj m
  g := kummerTowerG G p U hsurj m
  hf k := by
    have hfApp : ((kummerTowerF G p U hsurj m).app (op k)).hom =
        addHomToModuleCatLinear (kummerDeltaLift G p U hsurj m k) :=
      mkModuleTowerHom_app_hom (F := modPowTower p (contCohomology ℤ G U m))
        (G := (kummerTorsionTower G p U).cochainComplexTower.homology (m + 1)) _ _ k
    rw [hfApp]; exact (contCohomology_kummer_shortExact G p U hsurj m k).1
  hfg k := by
    have hfApp : ((kummerTowerF G p U hsurj m).app (op k)).hom =
        addHomToModuleCatLinear (kummerDeltaLift G p U hsurj m k) :=
      mkModuleTowerHom_app_hom (F := modPowTower p (contCohomology ℤ G U m))
        (G := (kummerTorsionTower G p U).cochainComplexTower.homology (m + 1)) _ _ k
    have hgApp : ((kummerTowerG G p U hsurj m).app (op k)).hom =
        addHomToModuleCatLinear (kummerInclToTorsion G p U hsurj m k) :=
      mkModuleTowerHom_app_hom
        (F := (kummerTorsionTower G p U).cochainComplexTower.homology (m + 1))
        (G := tateModuleTower p (contCohomology ℤ G U (m + 1))) _ _ k
    rw [hfApp, hgApp]; exact (contCohomology_kummer_shortExact G p U hsurj m k).2.1
  hg k := by
    have hgApp : ((kummerTowerG G p U hsurj m).app (op k)).hom =
        addHomToModuleCatLinear (kummerInclToTorsion G p U hsurj m k) :=
      mkModuleTowerHom_app_hom
        (F := (kummerTorsionTower G p U).cochainComplexTower.homology (m + 1))
        (G := tateModuleTower p (contCohomology ℤ G U (m + 1))) _ _ k
    rw [hgApp]; exact (contCohomology_kummer_shortExact G p U hsurj m k).2.2

private lemma isMittagLeffler_mid_of_surjective_left {A B C : AbTower.{u}}
    (S : ShortExactTower A B C) (hAsurj : ∀ k, Function.Surjective (A.transition k))
    (hC : C.IsMittagLeffler) : B.IsMittagLeffler :=
  (ModuleTower.isMittagLeffler_iff_ranges B).2 fun n ↦ by
    obtain ⟨N, hnN, hCN⟩ := (ModuleTower.isMittagLeffler_iff_ranges C).1 hC n
    refine ⟨N, hnN, fun k hNk ↦ le_antisymm (B.range_transitionOfLE_le hnN hNk) ?_⟩
    rintro x ⟨y, rfl⟩
    have hgy : (S.g.app (op n)).hom (B.transitionOfLE hnN y) ∈
        LinearMap.range (C.transitionOfLE hnN) :=
      ⟨(S.g.app (op N)).hom y,
        (LinearMap.congr_fun (ModuleTower.app_comp_transitionOfLE S.g hnN) y).symm⟩
    rw [← hCN k hNk] at hgy; obtain ⟨c, hc⟩ := hgy; obtain ⟨b, rfl⟩ := S.hg k c
    have hgb := LinearMap.congr_fun (ModuleTower.app_comp_transitionOfLE S.g (hnN.trans hNk)) b
    dsimp only [LinearMap.comp_apply] at hgb
    have hdiff : (S.g.app (op n)).hom
        (B.transitionOfLE hnN y - B.transitionOfLE (hnN.trans hNk) b) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hc.symm.trans hgb.symm
    obtain ⟨a, ha⟩ := (S.hfg n _).1 hdiff
    obtain ⟨a', rfl⟩ := A.transitionOfLE_surjective (fun m _ ↦ hAsurj m) (hnN.trans hNk) a
    refine ⟨b + (S.f.app (op k)).hom a', ?_⟩
    have hf := LinearMap.congr_fun (ModuleTower.app_comp_transitionOfLE S.f (hnN.trans hNk)) a'
    dsimp only [LinearMap.comp_apply] at hf
    rw [map_add, ← hf, ha, add_sub_cancel]

private lemma modPowTower_transition_surjective (p : ℕ) (M : Type u) [AddCommGroup M] (k : ℕ) :
    Function.Surjective ((modPowTower p M).transition k) := fun x ↦ by
  rw [modPowTower_transition]
  induction x using modPow_ind with
  | h m => exact ⟨modPowMk p (k + 1) m, rfl⟩

/-- **Inverse-limit degree-2 Kummer exact sequence**: when `H¹_cont(G, U)` is finite and `p • ·` is
surjective on `U`, `0 → H¹(G, U)[p^∞] → H²_cont(G, T_p(U)) → T_p(H²(G, U)) → 0`. -/
theorem contCohomologyTwo_kummer_limShortExact (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : ℕ) [Fact p.Prime] (U : Type u) [AddCommGroup U]
    [TopologicalSpace U] [DiscreteTopology U] [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) [Finite (contCohomology ℤ G U 1)] :
    ∃ (ι : pPowerTorsion p ℤ (contCohomology ℤ G U 1) →+
        limContCohomology (kummerTorsionTower G p U) 2)
      (π : limContCohomology (kummerTorsionTower G p U) 2 →+
        TauCeti.TateModule p (contCohomology ℤ G U 2)),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π := by
  have hTml : (kummerTorsionTower G p U).toModuleTower.IsMittagLeffler :=
    ModuleTower.isMittagLeffler_of_surjective _ fun k (y : KummerTorsion G U (p ^ k)) ↦ by
      rw [DiscreteGModuleTower.toModuleTower_transition]
      obtain ⟨x, hx⟩ := hsurj y.val; dsimp only at hx
      refine ⟨⟨x, by rw [pow_succ, mul_smul, hx]; exact y.2⟩, KummerTorsion.ext hx⟩
  have _ (k : ℕ) : Finite ((tateModuleTower p (contCohomology ℤ G U 1)).obj (op k)) :=
    Subtype.finite
  have hH1ml := isMittagLeffler_mid_of_surjective_left (kummerShortExactTower G p U hsurj 0)
    (modPowTower_transition_surjective p (contCohomology ℤ G U 0)) (isMittagLeffler_of_finite _)
  exact shortExact_transport
    (f := (ModuleTower.limMap (kummerShortExactTower G p U hsurj 1).f).toAddMonoidHom)
    (g := (ModuleTower.limMap (kummerShortExactTower G p U hsurj 1).g).toAddMonoidHom)
    ((kummerShortExactTower G p U hsurj 1).limShortExact_of_isMittagLeffler
      (ModuleTower.isMittagLeffler_of_surjective _
        (modPowTower_transition_surjective p (contCohomology ℤ G U 1))))
    ((pPowerTorsionIntEquiv p (contCohomology ℤ G U 1)).trans
      (modPowLimEquivPPowerTorsionOfFinite p (contCohomology ℤ G U 1)).symm)
    (jannsenMilnorAddEquivOfIsML (kummerTorsionTower G p U) hTml 1 hH1ml)
    (tateModuleTowerLimEquiv p (contCohomology ℤ G U 2))

/-! ## Section 3: Direct-Limit Degree-1 and Degree-2 Kummer Sequences -/

/-- Direct system transition `M ⧸ p^i M →+ M ⧸ p^j M` given by multiplication by `p^{j - i}`. -/
def modPowDirectMap (p : ℕ) (M : Type u) [AddCommGroup M] (i j : ℕ) (h : i ≤ j) :
    (modPowTower p M).obj (op i) →+ (modPowTower p M).obj (op j) :=
  modPowLift i
    ⟨⟨fun m ↦ modPowMk p j (p ^ (j - i) • m), by rw [smul_zero, map_zero]⟩,
      fun _ _ ↦ by dsimp only; rw [smul_add, map_add]⟩
    fun y ↦ (modPowMk_eq_iff j _ 0).2 ⟨y, by rw [sub_zero, ← mul_smul, ← pow_add,
      Nat.sub_add_cancel h]⟩

private local instance instDirectedSystemModPowDirectMap (p : ℕ) (M : Type u) [AddCommGroup M] :
    DirectedSystem (fun k ↦ (modPowTower p M).obj (op k)) (fun i j h ↦ modPowDirectMap p M i j h)
    where
  map_self i x := by
    induction x using modPow_ind with
    | h m =>
      change modPowMk p i (p ^ (i - i) • m) = modPowMk p i m
      rw [Nat.sub_self, pow_zero, one_smul]
  map_map i j k hkj hji x := by
    induction x using modPow_ind with
    | h m =>
      change modPowMk p i (p ^ (i - j) • (p ^ (j - k) • m)) = modPowMk p i (p ^ (i - k) • m)
      rw [← mul_smul, ← pow_add, Nat.sub_add_sub_cancel hji hkj]

/-- For any finite abelian group `A`, `colim_k (A ⧸ p^k A, × p) = 0`. -/
theorem subsingleton_directLimit_modPow_of_finite (p : ℕ) [Fact p.Prime] (A : Type u)
    [AddCommGroup A] [Finite A] :
    Subsingleton (AddCommGroup.DirectLimit (fun k ↦ (modPowTower p A).obj (op k))
      (modPowDirectMap p A)) := by
  let _ : Fintype A := Fintype.ofFinite A; refine ⟨fun x y ↦ ?_⟩; rw [← sub_eq_zero]
  induction x - y using AddCommGroup.DirectLimit.induction_on with
  | ih k q =>
    induction q using modPow_ind with
    | h a =>
      set e := (Fintype.card A).factorization p
      rw [← AddCommGroup.DirectLimit.of_f (hij := Nat.le_add_right k e)]
      have h0 : modPowDirectMap p A k (k + e) (Nat.le_add_right k e) (modPowMk p k a) = 0 := by
        change modPowMk p (k + e) (p ^ (k + e - k) • a) = 0
        rw [Nat.add_sub_cancel_left]
        exact (modPowMk_eq_iff (k + e) _ 0).2 (by
          rw [sub_zero]; exact (mem_pPowSubmodule_iff p (k + e) _).1
            (pPowSubmodule_le_of_finite p A (k + e) ((mem_pPowSubmodule_iff p e _).2 ⟨a, rfl⟩)))
      rw [h0, map_zero]

/-- The divisible `p`-adic quotient `ℚ_[p] ⧸ ℤ_[p]`. -/
abbrev PadicDiv (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range

private lemma mem_padicIntRange_iff (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    x ∈ (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

private lemma padic_mul_pow_norm_le_one (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) {k : ℕ}
    (hk : (-x.valuation).toNat ≤ k) : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, mul_zero, norm_zero]; exact zero_le_one
  · rw [Padic.norm_le_one_iff_val_nonneg,
      Padic.valuation_mul (pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hx,
      Padic.valuation_pow, Padic.valuation_p, mul_one]; omega

/-- Natural isomorphism `colim_k (M ⧸ p^k M, × p) ≃+ M ⊗[ℤ] (ℚ_[p] ⧸ ℤ_[p])`. -/
def directLimitModPowEquivTensorPadicDiv (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] :
    AddCommGroup.DirectLimit (fun k ↦ (modPowTower p M).obj (op k)) (modPowDirectMap p M) ≃+
      M ⊗[ℤ] PadicDiv p := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let qMk (x : ℚ_[p]) : PadicDiv p := QuotientAddGroup.mk x
  let φ : AddCommGroup.DirectLimit (fun k ↦ (modPowTower p M).obj (op k)) (modPowDirectMap p M) →+
      M ⊗[ℤ] PadicDiv p :=
    AddCommGroup.DirectLimit.lift _ _ _ (fun k ↦ modPowLift k
      ⟨⟨fun m ↦ m ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(k : ℤ))), TensorProduct.zero_tmul _ _⟩,
        fun _ _ ↦ TensorProduct.add_tmul _ _ _⟩ fun y ↦ by
        change (p ^ k • y) ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(k : ℤ))) = 0
        rw [← natCast_zsmul, TensorProduct.smul_tmul]
        have h0 : ((p ^ k : ℕ) : ℤ) • qMk ((p : ℚ_[p]) ^ (-(k : ℤ))) = 0 := by
          change QuotientAddGroup.mk (((p ^ k : ℕ) : ℤ) • (p : ℚ_[p]) ^ (-(k : ℤ))) =
            (0 : PadicDiv p)
          rw [QuotientAddGroup.eq_zero_iff, mem_padicIntRange_iff, zsmul_eq_mul,
            Int.cast_natCast, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel,
            zpow_zero, norm_one]
        rw [h0, TensorProduct.tmul_zero]) fun i j hij x ↦ by
      induction x using modPow_ind with
      | h m =>
        change (p ^ (j - i) • m) ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(j : ℤ))) =
          m ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(i : ℤ)))
        rw [← natCast_zsmul, TensorProduct.smul_tmul]; congr 1
        change QuotientAddGroup.mk (((p ^ (j - i) : ℕ) : ℤ) • (p : ℚ_[p]) ^ (-(j : ℤ))) = _
        congr 1; rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ hp0]
        congr 1; omega
  let step (m : M) (k : ℕ) (x : ℚ_[p]) (hx : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1) :=
    AddCommGroup.DirectLimit.of (fun k ↦ (modPowTower p M).obj (op k)) (modPowDirectMap p M) k
      (((PadicInt.toZModPow k (Padic.lift ((p : ℚ_[p]) ^ k * x) hx)).val : ℤ) •
        modPowMk p k m)
  have hstep_eq (m : M) (x : ℚ_[p]) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
      (h₁ : ‖(p : ℚ_[p]) ^ k₁ * x‖ ≤ 1) (h₂ : ‖(p : ℚ_[p]) ^ k₂ * x‖ ≤ 1) :
      step m k₁ x h₁ = step m k₂ x h₂ := by
    have := neZero_prime_pow_seq p k₁; have := neZero_prime_pow_seq p k₂
    let z₁ := Padic.lift ((p : ℚ_[p]) ^ k₁ * x) h₁; let z₂ := Padic.lift ((p : ℚ_[p]) ^ k₂ * x) h₂
    have hz : z₂ = (p : ℤ_[p]) ^ (k₂ - k₁) * z₁ := PadicInt.ext (by
      rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_lift,
        PadicInt.coe_lift, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk])
    obtain ⟨r, hr⟩ := padicInt_eq_toZModPow_add p k₁ z₁
    have hdiff_z : z₂ - (((p ^ (k₂ - k₁) * (PadicInt.toZModPow k₁ z₁).val : ℕ) : ℤ_[p])) =
        (p : ℤ_[p]) ^ k₂ * r := by
      calc z₂ - (((p ^ (k₂ - k₁) * (PadicInt.toZModPow k₁ z₁).val : ℕ) : ℤ_[p]))
          = (p : ℤ_[p]) ^ (k₂ - k₁) * (((PadicInt.toZModPow k₁ z₁).val : ℤ_[p]) +
              (p : ℤ_[p]) ^ k₁ * r) -
            (p : ℤ_[p]) ^ (k₂ - k₁) * ((PadicInt.toZModPow k₁ z₁).val : ℤ_[p]) := by
              rw [hz, ← hr, Nat.cast_mul, Nat.cast_pow]
        _ = (p : ℤ_[p]) ^ (k₂ - k₁) * ((p : ℤ_[p]) ^ k₁ * r) := by
              rw [mul_add, add_sub_cancel_left]
        _ = (p : ℤ_[p]) ^ k₂ * r := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    have hz2 : PadicInt.toZModPow k₂ z₂ =
        PadicInt.toZModPow k₂ (((p ^ (k₂ - k₁) * (PadicInt.toZModPow k₁ z₁).val : ℕ) : ℤ_[p])) :=
      ((PadicInt.toZModPow_eq_iff_dvd_sub k₂).2 ⟨r, hdiff_z⟩).symm
    dsimp only [step]
    rw [← AddCommGroup.DirectLimit.of_f (hij := hk)]; congr 1
    rw [map_zsmul]; change ((PadicInt.toZModPow k₁ z₁).val : ℤ) •
        modPowMk p k₂ (p ^ (k₂ - k₁) • m) =
      ((PadicInt.toZModPow k₂ z₂).val : ℤ) • modPowMk p k₂ m
    rw [← natCast_zsmul, map_zsmul, smul_smul, mul_comm]
    exact zsmul_mk_modPow_eq_of_zmod_eq p k₂ (by
      rw [hz2, map_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, Nat.cast_mul]) m
  let ψMap (m : M) : PadicDiv p →ₗ[ℤ]
      AddCommGroup.DirectLimit (fun k ↦ (modPowTower p M).obj (op k)) (modPowDirectMap p M) :=
    (QuotientAddGroup.lift (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range
      { toFun := fun x ↦ step m (-x.valuation).toNat x (padic_mul_pow_norm_le_one p x le_rfl)
        map_zero' := by
          have h0 : ‖(p : ℚ_[p]) ^ 0 * (0 : ℚ_[p])‖ ≤ 1 := by simp
          rw [← hstep_eq m 0 (Nat.zero_le _) h0 (padic_mul_pow_norm_le_one p 0 le_rfl)]
          have hmk0 : modPowMk p 0 m = 0 :=
            (modPowMk_eq_iff 0 m 0).2 ⟨m, by rw [sub_zero, pow_zero, one_smul]⟩
          dsimp only [step]; rw [hmk0, zsmul_zero, map_zero]
        map_add' := fun x y ↦ by
          let k := max ((-x.valuation).toNat)
            (max ((-y.valuation).toNat) ((-(x + y).valuation).toNat))
          have hkx : (-x.valuation).toNat ≤ k := le_max_left _ _
          have hky : (-y.valuation).toNat ≤ k := (le_max_left _ _).trans (le_max_right _ _)
          have hkxy : (-(x + y).valuation).toNat ≤ k := (le_max_right _ _).trans (le_max_right _ _)
          have hx := padic_mul_pow_norm_le_one p x hkx
          have hy := padic_mul_pow_norm_le_one p y hky
          have hxy := padic_mul_pow_norm_le_one p (x + y) hkxy
          rw [hstep_eq m (x + y) hkxy _ hxy, hstep_eq m x hkx _ hx, hstep_eq m y hky _ hy]
          dsimp only [step]; rw [← map_add]; congr 1
          have := neZero_prime_pow_seq p k; rw [← add_zsmul]
          have hlift : Padic.lift ((p : ℚ_[p]) ^ k * (x + y)) hxy =
              Padic.lift ((p : ℚ_[p]) ^ k * x) hx + Padic.lift ((p : ℚ_[p]) ^ k * y) hy :=
            PadicInt.ext (by rw [PadicInt.coe_add, PadicInt.coe_lift, PadicInt.coe_lift,
              PadicInt.coe_lift, mul_add])
          exact zsmul_mk_modPow_eq_of_zmod_eq p k (by
            rw [hlift, map_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]) m }
      fun x hx ↦ by
        have h0 : ‖(p : ℚ_[p]) ^ 0 * x‖ ≤ 1 := by
          rw [pow_zero, one_mul]; exact (mem_padicIntRange_iff p x).1 hx
        change step m (-x.valuation).toNat x (padic_mul_pow_norm_le_one p x le_rfl) = 0
        rw [← hstep_eq m x (Nat.zero_le _) h0 (padic_mul_pow_norm_le_one p x le_rfl)]
        have hmk0 : modPowMk p 0 m = 0 :=
          (modPowMk_eq_iff 0 m 0).2 ⟨m, by rw [sub_zero, pow_zero, one_smul]⟩
        dsimp only [step]; rw [hmk0, zsmul_zero, map_zero]).toIntLinearMap
  let ψ : M ⊗[ℤ] PadicDiv p →ₗ[ℤ]
      AddCommGroup.DirectLimit (fun k ↦ (modPowTower p M).obj (op k)) (modPowDirectMap p M) :=
    TensorProduct.lift
      { toFun := ψMap
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun y ↦ by
          induction y using QuotientAddGroup.induction_on with
          | H x => change step (m₁ + m₂) _ x _ = step m₁ _ x _ + step m₂ _ x _
                   dsimp only [step]; rw [← map_add]; congr 1; rw [map_add, zsmul_add]
        map_smul' := fun r m ↦ LinearMap.ext fun y ↦ by
          induction y using QuotientAddGroup.induction_on with
          | H x =>
            change step (r • m) _ x _ = r • step m _ x _
            dsimp only [step]
            rw [map_zsmul (modPowMk p _), zsmul_comm,
              map_zsmul (AddCommGroup.DirectLimit.of
                (fun k ↦ (modPowTower p M).obj (op k)) (modPowDirectMap p M) _)] }
  refine AddEquiv.ofBijective φ (Function.bijective_iff_has_inverse.2 ⟨ψ, fun z ↦ ?_, fun t ↦ ?_⟩)
  · induction z using AddCommGroup.DirectLimit.induction_on with
    | ih k q =>
      induction q using modPow_ind with
      | h m =>
        rw [AddCommGroup.DirectLimit.lift_of]
        change step m _ ((p : ℚ_[p]) ^ (-(k : ℤ))) _ =
          AddCommGroup.DirectLimit.of _ _ k (modPowMk p k m)
        have h1 : ‖(p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-(k : ℤ))‖ ≤ 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, norm_one]
        have hk : (-((p : ℚ_[p]) ^ (-(k : ℤ))).valuation).toNat ≤ k := by
          rw [Padic.valuation_zpow, Padic.valuation_p, mul_one, neg_neg, Int.toNat_natCast]
        rw [hstep_eq m ((p : ℚ_[p]) ^ (-(k : ℤ))) hk _ h1]
        have hlift : Padic.lift ((p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-(k : ℤ))) h1 = 1 :=
          PadicInt.ext (by rw [PadicInt.coe_lift, PadicInt.coe_one, ← zpow_natCast,
            ← zpow_add₀ hp0, add_neg_cancel, zpow_zero])
        dsimp only [step]; rw [hlift]; congr 1; have := neZero_prime_pow_seq p k
        exact (zsmul_mk_modPow_eq_of_zmod_eq p k
          (by rw [Int.cast_natCast, ZMod.natCast_zmod_val, map_one, Int.cast_one]) m).trans
          (one_smul _ _)
  · induction t using TensorProduct.inductionOn with
    | tmul m y =>
      induction y using QuotientAddGroup.induction_on with
      | H x =>
        set k := (-x.valuation).toNat; have hx := padic_mul_pow_norm_le_one p x le_rfl
        let z := Padic.lift ((p : ℚ_[p]) ^ k * x) hx
        obtain ⟨r, hr⟩ := padicInt_eq_toZModPow_add p k z
        have hxr : x - ((PadicInt.toZModPow k z).val : ℤ) • (p : ℚ_[p]) ^ (-(k : ℤ)) =
            (r : ℚ_[p]) := by
          have hz : (p : ℚ_[p]) ^ k * x =
              ((PadicInt.toZModPow k z).val : ℚ_[p]) + (p : ℚ_[p]) ^ k * (r : ℚ_[p]) := by
            have hzc := congrArg (fun a : ℤ_[p] ↦ (a : ℚ_[p])) hr
            rwa [PadicInt.coe_add, PadicInt.coe_natCast, PadicInt.coe_lift, PadicInt.coe_mul,
              PadicInt.coe_pow, PadicInt.coe_natCast] at hzc
          have hinv : (p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-(k : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero]
          apply mul_left_cancel₀ (pow_ne_zero k hp0)
          calc (p : ℚ_[p]) ^ k *
                (x - ((PadicInt.toZModPow k z).val : ℤ) • (p : ℚ_[p]) ^ (-(k : ℤ)))
              = (p : ℚ_[p]) ^ k * x -
                  ((PadicInt.toZModPow k z).val : ℚ_[p]) *
                    ((p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ (-(k : ℤ))) := by
                rw [mul_sub, zsmul_eq_mul, Int.cast_natCast]; ring
            _ = (p : ℚ_[p]) ^ k * (r : ℚ_[p]) := by
                rw [hinv, mul_one, hz, add_sub_cancel_left]
        change φ (step m k x hx) = m ⊗ₜ[ℤ] qMk x
        dsimp only [step]; rw [AddCommGroup.DirectLimit.lift_of, map_zsmul]
        change ((PadicInt.toZModPow k z).val : ℤ) • (m ⊗ₜ[ℤ] qMk ((p : ℚ_[p]) ^ (-(k : ℤ)))) =
          m ⊗ₜ[ℤ] qMk x
        rw [← TensorProduct.tmul_smul]; congr 1
        change QuotientAddGroup.mk
          (((PadicInt.toZModPow k z).val : ℤ) • (p : ℚ_[p]) ^ (-(k : ℤ))) = QuotientAddGroup.mk x
        rw [QuotientAddGroup.eq, neg_add_eq_sub, mem_padicIntRange_iff, hxr]
        exact PadicInt.norm_le_one r
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- Direct-system transition map on cohomology `H^m(G, U[p^i]) →+ H^m(G, U[p^j])` for `i ≤ j`. -/
def kummerCohomologyDirectMap (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U] [DiscreteTopology U]
    [DistribMulAction G U] [ContinuousSMul G U] (m i j : ℕ) (h : i ≤ j) :
    contCohomology ℤ G (KummerTorsion G U (p ^ i)) m →+
      contCohomology ℤ G (KummerTorsion G U (p ^ j)) m :=
  (contCohomologyCoeffMap ℤ G (kummerTorsionInclLE G p U h) continuous_of_discreteTopology
    (kummerTorsionInclLE_smul G p U h) m).hom.toAddMonoidHom

private lemma directLimit_kummer_shortExact (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : ℕ) (U : Type u) [AddCommGroup U] [TopologicalSpace U]
    [DiscreteTopology U] [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) (m : ℕ) :
    ∃ (ι : AddCommGroup.DirectLimit (fun k ↦ (modPowTower p (contCohomology ℤ G U m)).obj (op k))
          (modPowDirectMap p _) →+
        AddCommGroup.DirectLimit (fun k ↦ contCohomology ℤ G (KummerTorsion G U (p ^ k)) (m + 1))
          (kummerCohomologyDirectMap G p U (m + 1)))
      (π : AddCommGroup.DirectLimit (fun k ↦ contCohomology ℤ G (KummerTorsion G U (p ^ k)) (m + 1))
          (kummerCohomologyDirectMap G p U (m + 1)) →+
        pPowerTorsion p ℤ (contCohomology ℤ G U (m + 1))),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π := by
  have hDirM : DirectedSystem (fun k ↦ contCohomology ℤ G (KummerTorsion G U (p ^ k)) (m + 1))
      (fun i j h ↦ kummerCohomologyDirectMap G p U (m + 1) i j h) :=
    { map_self := fun i x ↦ by
        have hid : contCochainComplexCoeffMap ℤ G (kummerTorsionInclLE G p U (le_refl i))
            continuous_of_discreteTopology (kummerTorsionInclLE_smul G p U (le_refl i)) = 𝟙 _ := by
          ext d : 1; apply ModuleCat.hom_ext
          refine LinearMap.ext fun c ↦ evalCochain_ext fun γ ↦
            contCochainComplexCoeffMap_apply (kummerTorsionInclLE G p U (le_refl i))
              continuous_of_discreteTopology (kummerTorsionInclLE_smul G p U (le_refl i)) d c γ
        have h1 : (HomologicalComplex.homologyMap
            (contCochainComplexCoeffMap ℤ G (kummerTorsionInclLE G p U (le_refl i))
              continuous_of_discreteTopology (kummerTorsionInclLE_smul G p U (le_refl i)))
            (m + 1)).hom x = x := by
          rw [hid, HomologicalComplex.homologyMap_id]; rfl
        exact h1
      map_map := fun i j k hkj hji x ↦ by
        have hcomp : contCochainComplexCoeffMap ℤ G (kummerTorsionInclLE G p U hkj)
              continuous_of_discreteTopology (kummerTorsionInclLE_smul G p U hkj) ≫
            contCochainComplexCoeffMap ℤ G (kummerTorsionInclLE G p U hji)
              continuous_of_discreteTopology (kummerTorsionInclLE_smul G p U hji) =
            contCochainComplexCoeffMap ℤ G (kummerTorsionInclLE G p U (hkj.trans hji))
              continuous_of_discreteTopology (kummerTorsionInclLE_smul G p U (hkj.trans hji)) := by
          ext d : 1; apply ModuleCat.hom_ext
          refine LinearMap.ext fun c ↦ evalCochain_ext fun γ ↦ ?_
          rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
            contCochainComplexCoeffMap_apply, contCochainComplexCoeffMap_apply,
            contCochainComplexCoeffMap_apply]; rfl
        exact (homologyMap_comp_apply _ _ (m + 1) x).symm.trans
          (congrArg (fun ψ : contCochainComplex ℤ G (KummerTorsion G U (p ^ k)) ⟶
              contCochainComplex ℤ G (KummerTorsion G U (p ^ i)) ↦
            (HomologicalComplex.homologyMap ψ (m + 1)).hom x) hcomp) }
  let φ (i j : ℕ) (h : i ≤ j) : kummerShortComplex G p U i ⟶ kummerShortComplex G p U j :=
    { τ₁ := contCochainComplexCoeffMap ℤ G (kummerTorsionInclLE G p U h)
        continuous_of_discreteTopology (kummerTorsionInclLE_smul G p U h)
      τ₂ := 𝟙 _, τ₃ := p ^ (j - i) • 𝟙 _
      comm₁₂ := by
        ext d : 1; apply ModuleCat.hom_ext
        refine LinearMap.ext fun c ↦ evalCochain_ext fun γ ↦ ?_
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.id_f,
          ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.id_apply, contCochainComplexCoeffMap_apply,
          contCochainComplexCoeffMap_apply, contCochainComplexCoeffMap_apply]; rfl
      comm₂₃ := by
        change 𝟙 (contCochainComplex ℤ G U) ≫ (p ^ j • 𝟙 (contCochainComplex ℤ G U)) =
          (p ^ i • 𝟙 (contCochainComplex ℤ G U)) ≫ (p ^ (j - i) • 𝟙 (contCochainComplex ℤ G U))
        rw [Category.id_comp, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp,
          ← mul_nsmul, mul_comm, ← pow_add, Nat.sub_add_cancel h] }
  have hcomm_ι (i j : ℕ) (h : i ≤ j) :
      (kummerDeltaLift G p U hsurj m j).comp (modPowDirectMap p _ i j h) =
        (kummerCohomologyDirectMap G p U (m + 1) i j h).comp (kummerDeltaLift G p U hsurj m i) := by
    refine AddMonoidHom.ext fun x ↦ ?_
    induction x using modPow_ind with
    | h u =>
      have hnat := congrArg (fun ψ ↦ ψ.hom u) (HomologicalComplex.HomologySequence.δ_naturality
        (φ i j h) (kummerShortComplex_shortExact G p U hsurj i)
        (kummerShortComplex_shortExact G p U hsurj j) m (m + 1) (up_rel_succ m))
      have hτ3 : (HomologicalComplex.homologyMap (φ i j h).τ₃ m).hom u = p ^ (j - i) • u :=
        homologyMap_nsmul_id_apply (C := contCochainComplex ℤ G U) (p ^ (j - i)) m u
      have hl : (HomologicalComplex.homologyMap (φ i j h).τ₁ (m + 1)).hom
          (((kummerShortComplex_shortExact G p U hsurj i).δ m (m + 1) (up_rel_succ m)).hom u) =
          (((kummerShortComplex_shortExact G p U hsurj i).δ m (m + 1) (up_rel_succ m) ≫
            HomologicalComplex.homologyMap (φ i j h).τ₁ (m + 1)).hom u) := rfl
      have hr : (((HomologicalComplex.homologyMap (φ i j h).τ₃ m ≫
            (kummerShortComplex_shortExact G p U hsurj j).δ m (m + 1) (up_rel_succ m)).hom) u) =
          ((kummerShortComplex_shortExact G p U hsurj j).δ m (m + 1) (up_rel_succ m)).hom
            (p ^ (j - i) • u) :=
        congrArg ((kummerShortComplex_shortExact G p U hsurj j).δ m (m + 1) (up_rel_succ m)).hom
          hτ3
      exact (hl.trans (hnat.trans hr)).symm
  let πL (k : ℕ) : contCohomology ℤ G (KummerTorsion G U (p ^ k)) (m + 1) →+
      pPowerTorsion p ℤ (contCohomology ℤ G U (m + 1)) :=
    ⟨⟨fun x ↦ ⟨(kummerInclToTorsion G p U hsurj m k x).1, mem_pPowerTorsion_iff.2
        ⟨k, (mem_torsionBy_nat_iff (p ^ k) _).1 (kummerInclToTorsion G p U hsurj m k x).2⟩⟩,
      Subtype.ext (by dsimp only; rw [map_zero]; rfl)⟩,
      fun _ _ ↦ Subtype.ext (by dsimp only; rw [map_add]; rfl)⟩
  have hcomm_π (i j : ℕ) (h : i ≤ j) (x) :
      πL j (kummerCohomologyDirectMap G p U (m + 1) i j h x) = πL i x := by
    apply Subtype.ext
    have hc : (HomologicalComplex.homologyMap
          ((φ i j h).τ₁ ≫ (kummerShortComplex G p U j).f) (m + 1)).hom x =
        (HomologicalComplex.homologyMap
          ((kummerShortComplex G p U i).f ≫ (φ i j h).τ₂) (m + 1)).hom x :=
      congrArg (fun ψ : (kummerShortComplex G p U i).X₁ ⟶ (kummerShortComplex G p U j).X₂ ↦
        (HomologicalComplex.homologyMap ψ (m + 1)).hom x) (φ i j h).comm₁₂
    have hl := homologyMap_comp_apply (φ i j h).τ₁ (kummerShortComplex G p U j).f (m + 1) x
    have hr := homologyMap_comp_apply (kummerShortComplex G p U i).f (φ i j h).τ₂ (m + 1) x
    have hid : (HomologicalComplex.homologyMap (φ i j h).τ₂ (m + 1)).hom
        ((HomologicalComplex.homologyMap (kummerShortComplex G p U i).f (m + 1)).hom x) =
        (HomologicalComplex.homologyMap (kummerShortComplex G p U i).f (m + 1)).hom x := by
      change (HomologicalComplex.homologyMap (𝟙 (contCochainComplex ℤ G U)) (m + 1)).hom _ = _
      rw [HomologicalComplex.homologyMap_id]; rfl
    exact hl.symm.trans (hc.trans (hr.trans hid))
  let ι := AddCommGroup.DirectLimit.map (fun k ↦ kummerDeltaLift G p U hsurj m k) hcomm_ι
  let π := AddCommGroup.DirectLimit.lift _ _ _ πL hcomm_π
  refine ⟨ι, π, fun x y hxy ↦ ?_, fun z ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · rw [← sub_eq_zero]; have h0 : ι (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    induction hxy' : x - y using AddCommGroup.DirectLimit.induction_on with
    | ih k a =>
      rw [hxy', AddCommGroup.DirectLimit.map_apply_of] at h0
      obtain ⟨j, hkj, hj⟩ := AddCommGroup.DirectLimit.of.zero_exact k _ h0
      have hc := DFunLike.congr_fun (hcomm_ι k j hkj) a
      dsimp only [AddMonoidHom.comp_apply] at hc
      rw [← hc] at hj
      rw [← AddCommGroup.DirectLimit.of_f (hij := hkj),
        (contCohomology_kummer_shortExact G p U hsurj m j).1 (hj.trans (map_zero _).symm), map_zero]
  · refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · induction z using AddCommGroup.DirectLimit.induction_on with
      | ih k x =>
        rw [AddCommGroup.DirectLimit.lift_of] at hz
        have hx0 : kummerInclToTorsion G p U hsurj m k x = 0 :=
          Subtype.ext (congrArg (fun v : pPowerTorsion p ℤ (contCohomology ℤ G U (m + 1)) ↦
            (v : contCohomology ℤ G U (m + 1))) hz)
        obtain ⟨a, ha⟩ := ((contCohomology_kummer_shortExact G p U hsurj m k).2.1 x).1 hx0
        exact ⟨AddCommGroup.DirectLimit.of _ _ k a,
          by rw [AddCommGroup.DirectLimit.map_apply_of, ha]⟩
    · subst hw; induction w using AddCommGroup.DirectLimit.induction_on with
      | ih k a =>
        rw [AddCommGroup.DirectLimit.map_apply_of, AddCommGroup.DirectLimit.lift_of]
        have h0 : kummerInclToTorsion G p U hsurj m k (kummerDeltaLift G p U hsurj m k a) = 0 :=
          ((contCohomology_kummer_shortExact G p U hsurj m k).2.1 _).2 ⟨a, rfl⟩
        exact Subtype.ext (congrArg (fun v : TateModuleLevel p (contCohomology ℤ G U (m + 1)) k ↦
          (v : contCohomology ℤ G U (m + 1))) h0)
  · obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.1 hy
    obtain ⟨x, hx⟩ := (contCohomology_kummer_shortExact G p U hsurj m k).2.2
      ⟨y, by change ((p ^ k : ℕ) : ℤ) • y = 0; rwa [natCast_zsmul]⟩
    exact ⟨AddCommGroup.DirectLimit.of _ _ k x, by
      rw [AddCommGroup.DirectLimit.lift_of]
      exact Subtype.ext (congrArg (fun v : TateModuleLevel p (contCohomology ℤ G U (m + 1)) k ↦
        (v : contCohomology ℤ G U (m + 1))) hx)⟩

/-- **Direct-limit degree-2 Kummer isomorphism**: when `H¹(G, U)` is finite and `p • ·` is
surjective on `U`, `colim_k H²(G, U[p^k]) ≃+ H²(G, U)[p^∞]`. -/
def directLimitH2KummerEquivPPowerTorsion (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : ℕ) [Fact p.Prime] (U : Type u) [AddCommGroup U]
    [TopologicalSpace U] [DiscreteTopology U] [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) [Finite (contCohomology ℤ G U 1)] :
    AddCommGroup.DirectLimit (fun k ↦ contCohomology ℤ G (KummerTorsion G U (p ^ k)) 2)
        (kummerCohomologyDirectMap G p U 2) ≃+
      pPowerTorsion p ℤ (contCohomology ℤ G U 2) :=
  let h := directLimit_kummer_shortExact G p U hsurj 1
  let ι := Classical.choose h; let π := Classical.choose (Classical.choose_spec h)
  have ⟨_, hex, hsurjπ⟩ := Classical.choose_spec (Classical.choose_spec h)
  have : Subsingleton (AddCommGroup.DirectLimit
      (fun k ↦ (modPowTower p (contCohomology ℤ G U 1)).obj (op k)) (modPowDirectMap p _)) :=
    subsingleton_directLimit_modPow_of_finite p (contCohomology ℤ G U 1)
  AddEquiv.ofBijective π ⟨fun x y hxy ↦ by
    rw [← sub_eq_zero]; obtain ⟨a, ha⟩ := (hex (x - y)).1 (by rw [map_sub, hxy, sub_self])
    rw [← ha, Subsingleton.elim a 0, map_zero], hsurjπ⟩

/-- **Direct-limit degree-1 Kummer exact sequence**:
`0 → U^G ⊗[ℤ] (ℚ_[p] ⧸ ℤ_[p]) → colim_k H¹(G, U[p^k]) → H¹(G, U)[p^∞] → 0`. -/
theorem directLimitH1KummerShortExact (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : ℕ) [Fact p.Prime] (U : Type u) [AddCommGroup U]
    [TopologicalSpace U] [DiscreteTopology U] [DistribMulAction G U] [ContinuousSMul G U]
    (hsurj : Function.Surjective (fun u : U ↦ p • u)) :
    ∃ (ι : ContCohomology.H0 G U ⊗[ℤ] PadicDiv p →+
        AddCommGroup.DirectLimit (fun k ↦ contCohomology ℤ G (KummerTorsion G U (p ^ k)) 1)
          (kummerCohomologyDirectMap G p U 1))
      (π : AddCommGroup.DirectLimit (fun k ↦ contCohomology ℤ G (KummerTorsion G U (p ^ k)) 1)
          (kummerCohomologyDirectMap G p U 1) →+
        pPowerTorsion p ℤ (contCohomology ℤ G U 1)),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π := by
  obtain ⟨ι₀, π₀, h⟩ := directLimit_kummer_shortExact G p U hsurj 0
  exact shortExact_transport h
    ((addEquivRTensor (contCohomologyZeroEquiv G U).symm).trans
      (directLimitModPowEquivTensorPadicDiv p (contCohomology ℤ G U 0)).symm)
    (AddEquiv.refl _) (AddEquiv.refl _)

end PaperLib.NumberTheory.JannsenCohomology

end
