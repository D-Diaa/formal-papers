module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.NormResidue

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKMod.Operations
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Module.ZMod.SMulCommClass
import TauCeti.LinearAlgebra.Exact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup

/-!
# Prime-Power Bockstein Lifting, Direct-Limit Vanishing, and Tate-Twist Helpers

Under standard Lean axioms, algebraic and cohomological infrastructure supporting the norm residue
cohomological
dimension theorems in `BrauerCohomology.CohomologicalDimension`:

1. **Milnor $K$-theory Bockstein and direct-limit vanishing**: prime-power vanishing
   $K_n^{\mathrm{M}}(R)/\ell = 0 \implies K_n^{\mathrm{M}}(R)/\ell^r = 0$
   (`subsingleton_milnorKGroupMod_pow_of_subsingleton`) and direct-limit vanishing across
   intermediate fields of $F^{\mathrm{s}}/F$
   (`subsingleton_milnorKGroupMod_of_forall_finiteDimensional`).
2. **Tate-twist cardinality and $\ell$-primary structure**: abstract $\mathbb{Z}/m\mathbb{Z}$-linear
   identification $\mu_m^{\otimes j} \simeq \mathbb{Z}/m\mathbb{Z}$ (`tateTwistLinearEquivZMod`),
   cardinality $|\mu_m^{\otimes j}| = m$ (`natCard_tateTwist`), and $\ell$-primary additive group
   structure (`isAddPGroup_tateTwist_pow`).
3. **Prime-power Tate-twist cohomology Bockstein lifting**: downward $\ell$-adic filtration
   induction via long exact sequences proving
   $H_{\mathrm{cont}}^q(G_F, \mu_\ell^{\otimes j}) = 0 \implies
   H_{\mathrm{cont}}^q(G_F, \mu_{\ell^r}^{\otimes j}) = 0$ for every $r \in \mathbb{N}$
   (`subsingleton_continuousCohomology_tateTwist_pow_of_subsingleton_prime`).

## Main definitions

All public declarations live in `namespace PaperLib.MilnorKTheory`:

- `tateTwistLinearEquivZMod`: underlying $\mathbb{Z}/m\mathbb{Z}$-linear isomorphism
  $\mu_m^{\otimes j} \simeq \mathbb{Z}/m\mathbb{Z}$ when $m$ is invertible in $F$.

## Main results

- `subsingleton_milnorKGroupMod_pow_of_subsingleton`: prime-power Bockstein vanishing
  $K_n^{\mathrm{M}}(R)/\ell = 0 \implies K_n^{\mathrm{M}}(R)/\ell^r = 0$.
- `subsingleton_milnorKGroupMod_of_forall_finiteDimensional`: direct-limit vanishing across
  finite separable subextensions.
- `natCard_tateTwist`, `natCard_tateTwist_of_ne_zero`, `isAddPGroup_tateTwist_pow`:
  cardinality and $\ell$-primary torsion structure of Tate twists.
- `subsingleton_continuousCohomology_tateTwist_pow_of_subsingleton_prime`: prime-power
  Bockstein lifting for continuous Galois cohomology of Tate twists.

## References

- P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*,
  Cambridge University Press, 2006 (DOI: `10.1017/cbo9780511607219`).
- J.-P. Serre, *Galois Cohomology*, Springer, 1997 (DOI: `10.1007/978-3-642-59141-9`).
- J. Milnor, *Algebraic $K$-theory and quadratic forms*, Inventiones Mathematicae 9 (1970),
  318–344 (DOI: `10.1007/bf01425486`).
-/

public section

open TauCeti (AbsoluteGaloisGroup)
open MilnorKTheory
open scoped TensorProduct

universe u

namespace PaperLib.MilnorKTheory

section StandardAxiomsHelpers

/-- **Under standard Lean axioms, prime-power Bockstein vanishing**: if $K_n^{\mathrm{M}}(R)/\ell
= 0$, then
$K_n^{\mathrm{M}}(R)/\ell^r = 0$ for every $r \in \mathbb{N}$. -/
theorem subsingleton_milnorKGroupMod_pow_of_subsingleton {R : Type*} [CommRing R] {ℓ n : ℕ}
    [Subsingleton (MilnorKGroupMod R n ℓ)] :
    ∀ r : ℕ, Subsingleton (MilnorKGroupMod R n (ℓ ^ r))
  | 0 => by
      rw [pow_zero]
      exact (subsingleton_iff_forall_eq 0).mpr fun q ↦ by
        have h := nsmul_milnorKGroupMod_eq_zero R n 1 q
        rwa [one_nsmul] at h
  | r + 1 => by
      have ih : Subsingleton (MilnorKGroupMod R n (ℓ ^ r)) :=
        subsingleton_milnorKGroupMod_pow_of_subsingleton r
      refine (subsingleton_iff_forall_eq 0).mpr fun q ↦ ?_
      have h0 : bocksteinOut R n ℓ r q = 0 := Subsingleton.elim _ 0
      obtain ⟨z, hz⟩ := (exact_bocksteinIn_bocksteinOut R n ℓ r q).mp h0
      rw [← hz, Subsingleton.elim z 0, map_zero]

/-- **Under standard Lean axioms, direct-limit vanishing**: if $K_n^{\mathrm{M}}(L)/m = 0$ for
every finite
subextension $L/F$ inside $F^{\mathrm{s}}$, then $K_n^{\mathrm{M}}(E)/m = 0$ for every intermediate
field $E$ of $F^{\mathrm{s}}/F$. -/
theorem subsingleton_milnorKGroupMod_of_forall_finiteDimensional {F : Type u} [Field F] {n m : ℕ}
    (h : ∀ L : IntermediateField F (SeparableClosure F),
      FiniteDimensional F L → Subsingleton (MilnorKGroupMod L n m))
    (E : IntermediateField F (SeparableClosure F)) :
    Subsingleton (MilnorKGroupMod E n m) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun q ↦ ?_
  obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective E n m q
  refine DFunLike.congr_fun
    (hom_ext_symbol (f := toMilnorKGroupMod E n m) (g := 0) fun u ↦ ?_) x
  let S : Set (SeparableClosure F) := Set.range fun i : Fin n ↦ ((u i : E) : SeparableClosure F)
  let L : IntermediateField F (SeparableClosure F) := IntermediateField.adjoin F S
  have hSfin : S.Finite := Set.finite_range _
  have hLfin : FiniteDimensional F L := by
    have : Finite S := hSfin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  have hLE : L ≤ E := IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
    obtain ⟨i, rfl⟩ := hy
    exact (u i : E).2
  let ι : L →+* E := (IntermediateField.inclusion hLE).toRingHom
  let uL : Fin n → Lˣ := fun i ↦
    Units.mk0 ⟨((u i : E) : SeparableClosure F),
      IntermediateField.subset_adjoin F S ⟨i, rfl⟩⟩ fun h0 ↦
        (u i).ne_zero (Subtype.ext (congrArg (Subtype.val : L → SeparableClosure F) h0))
  have hsym : MilnorKGroup.map n ι (symbol uL) = symbol u := by
    rw [MilnorKGroup.map_symbol]
    congr 1
    exact funext fun i ↦ Units.ext (Subtype.ext rfl)
  have : Subsingleton (MilnorKGroupMod L n m) := h L hLfin
  rw [AddMonoidHom.zero_apply, ← hsym, ← MilnorKGroupMod.map_mk,
    Subsingleton.elim (toMilnorKGroupMod L n m (symbol uL)) 0, map_zero]

/-- Underlying $\mathbb{Z}/m\mathbb{Z}$-linear equivalence
$\mu_m^{\otimes j} \simeq \mathbb{Z}/m\mathbb{Z}$ (forgetting the $G_F$-action) whenever $m$ is
invertible in $F$. -/
noncomputable def tateTwistLinearEquivZMod {F : Type u} [Field F] {m : ℕ}
    (hm : IsUnit (m : F)) : ∀ j : ℕ, TateTwist F m j ≃ₗ[ZMod m] ZMod m
  | 0 => PiTensorProduct.isEmptyEquiv (Fin 0)
  | j + 1 =>
    let eK : TauCeti.KummerCoeff F m ≃ₗ[ZMod m] ZMod m :=
      (TauCeti.kummerCoeffAddEquivZMod hm).toLinearEquiv (ZMod.map_smul _)
    (TensorPower.mulEquiv (R := ZMod m) (M := TauCeti.KummerCoeff F m) (n := j) (m := 1)).symm.trans
      ((TensorProduct.congr (tateTwistLinearEquivZMod hm j)
        ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).trans eK)).trans
        (TensorProduct.rid (ZMod m) (ZMod m)))

/-- For $m$ invertible in $F$ and any weight $j \in \mathbb{N}$, the Tate-twisted module
$\mu_m^{\otimes j}$ has cardinality $m$. -/
theorem natCard_tateTwist {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F)) (j : ℕ) :
    Nat.card (TateTwist F m j) = m :=
  (Nat.card_congr (tateTwistLinearEquivZMod hm j).toEquiv).trans (Nat.card_zmod m)

/-- Simp-normal-form version of `natCard_tateTwist` with hypothesis `(m : F) ≠ 0`. -/
@[simp] theorem natCard_tateTwist_of_ne_zero {F : Type u} [Field F] {m : ℕ} (hm : (m : F) ≠ 0)
    (j : ℕ) : Nat.card (TateTwist F m j) = m :=
  natCard_tateTwist hm.isUnit j

/-- Every prime-power Tate twist $\mu_{\ell^r}^{\otimes j}$ is an $\ell$-primary additive group. -/
theorem isAddPGroup_tateTwist_pow {F : Type u} [Field F] (ℓ r j : ℕ) :
    IsAddPGroup ℓ (TateTwist F (ℓ ^ r) j) :=
  fun x ↦ ⟨r, nsmul_tateTwist_eq_zero F (ℓ ^ r) j x⟩

private theorem locallyCompact_absoluteGaloisGroup' {F : Type u} [Field F] :
    LocallyCompactSpace (AbsoluteGaloisGroup F) :=
  have : R1Space (AbsoluteGaloisGroup F) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup F) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

private noncomputable def tateTwistZModEquivOfRoot {F : Type u} [Field F] {m : ℕ} [NeZero m]
    {ζ : (SeparableClosure F)ˣ} (hζ : IsPrimitiveRoot ζ m) :
    ∀ j : ℕ, TateTwist F m j ≃ₗ[ZMod m] ZMod m
  | 0 => PiTensorProduct.isEmptyEquiv (Fin 0)
  | j + 1 =>
    let eK : TauCeti.KummerCoeff F m ≃ₗ[ZMod m] ZMod m :=
      hζ.zmodEquivRootsOfUnity.symm.toLinearEquiv (ZMod.map_smul _)
    (TensorPower.mulEquiv (R := ZMod m) (M := TauCeti.KummerCoeff F m) (n := j) (m := 1)).symm.trans
      ((TensorProduct.congr (tateTwistZModEquivOfRoot hζ j)
        ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).trans eK)).trans
        (TensorProduct.rid (ZMod m) (ZMod m)))

private theorem tateTwistZModEquivOfRoot_smul {F : Type u} [Field F] {m : ℕ} [NeZero m]
    {ζ : (SeparableClosure F)ˣ} (hζ : IsPrimitiveRoot ζ m) (j : ℕ) (g : AbsoluteGaloisGroup F)
    (x : TateTwist F m j) :
    tateTwistZModEquivOfRoot (F := F) hζ j (g • x) =
      (hζ.zmodEquivRootsOfUnity.symm (g • hζ.zmodEquivRootsOfUnity 1)) ^ j *
        tateTwistZModEquivOfRoot (F := F) hζ j x := by
  let f : ZMod m ≃ₗ[ZMod m] TauCeti.KummerCoeff F m :=
    hζ.zmodEquivRootsOfUnity.toLinearEquiv (ZMod.map_smul _)
  let c : ZMod m := f.symm (g • f 1)
  have hact (w : TauCeti.KummerCoeff F m) : g • w = c • w := by
    set r : ZMod m := f.symm w
    have hw : w = r • f 1 := by
      have h1 : f (r • 1) = r • f 1 := f.map_smul r 1
      rw [smul_eq_mul, mul_one] at h1
      rw [← h1]
      exact (f.apply_symm_apply w).symm
    have hg1 : g • f 1 = c • f 1 := by
      have h1 : f (c • 1) = c • f 1 := f.map_smul c 1
      rw [smul_eq_mul, mul_one] at h1
      rw [← h1]
      exact (f.apply_symm_apply (g • f 1)).symm
    rw [hw, smul_comm g r, hg1, smul_comm r c]
  have hactT (z : TateTwist F m j) : g • z = c ^ j • z := by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r u =>
      rw [smul_comm g r, tateTwist_smul_tprod]
      have hu : (fun i : Fin j ↦ g • u i) = fun i : Fin j ↦ c • u i := funext fun i ↦ hact (u i)
      rw [hu, MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        RingHom.id_apply, smul_comm r (c ^ j)]
    | add a b ha hb => rw [smul_add, ha, hb, smul_add]
  rw [hactT, LinearEquiv.map_smul, smul_eq_mul]
  rfl

private def powMultipleSubgroup {M : Type u} [AddCommGroup M] (ℓ k : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom (ℓ ^ k) : M →+ M).range

private theorem powMultipleSubgroup_smul_mem {G M : Type u} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (ℓ k : ℕ) (g : G) :
    ∀ x ∈ powMultipleSubgroup (M := M) ℓ k, g • x ∈ powMultipleSubgroup (M := M) ℓ k := by
  rintro _ ⟨x, rfl⟩
  exact ⟨g • x, (smul_comm g (ℓ ^ k) x).symm⟩

private noncomputable def powFiltRep {F : Type u} [Field F] (ℓ r j k : ℕ) :
    TopRep ℤ (AbsoluteGaloisGroup F) :=
  let := (powMultipleSubgroup (M := TateTwist F (ℓ ^ r) j) ℓ k).restrictDistribMulAction
    (powMultipleSubgroup_smul_mem (G := AbsoluteGaloisGroup F) ℓ k)
  TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F)
    (powMultipleSubgroup (M := TateTwist F (ℓ ^ r) j) ℓ k)

private theorem subsingleton_cohom_powFilt_quotient
    {F : Type u} [Field F] {ℓ r q j k : ℕ} [Fact ℓ.Prime] [NeZero ℓ] [NeZero (ℓ ^ r)]
    (hkr : k < r) {ζ : (SeparableClosure F)ˣ} (hζ : IsPrimitiveRoot ζ (ℓ ^ r))
    {ζ₁ : (SeparableClosure F)ˣ} (hζ1 : IsPrimitiveRoot ζ₁ ℓ)
    (hc_cast : ∀ g : AbsoluteGaloisGroup F,
      ZMod.castHom (dvd_pow_self ℓ (by omega : r ≠ 0)) (ZMod ℓ)
          (hζ.zmodEquivRootsOfUnity.symm (g • hζ.zmodEquivRootsOfUnity 1)) =
        hζ1.zmodEquivRootsOfUnity.symm (g • hζ1.zmodEquivRootsOfUnity 1))
    [Subsingleton (continuousCohomology q (tateTwistRep F ℓ j))] :
    let M := TateTwist F (ℓ ^ r) j
    let Pk := powMultipleSubgroup (M := M) ℓ k
    let Pk1 := powMultipleSubgroup (M := M) ℓ (k + 1)
    let Q : AddSubgroup Pk := Pk1.addSubgroupOf Pk
    let _ := Pk.restrictDistribMulAction
      (powMultipleSubgroup_smul_mem (G := AbsoluteGaloisGroup F) ℓ k)
    let hQinv : ∀ (g : AbsoluteGaloisGroup F), ∀ x ∈ Q, g • x ∈ Q := fun g x hx ↦
      powMultipleSubgroup_smul_mem (G := AbsoluteGaloisGroup F) ℓ (k + 1) g x.1 hx
    let _ := Q.quotientDistribMulAction hQinv
    Subsingleton (continuousCohomology q
      (TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (Pk ⧸ Q))) := by
  intro M Pk Pk1 Q _ hQinv _
  have hℓprime : ℓ.Prime := Fact.out
  let eM : M ≃ₗ[ZMod (ℓ ^ r)] ZMod (ℓ ^ r) := tateTwistZModEquivOfRoot (F := F) hζ j
  let e1 : TateTwist F ℓ j ≃ₗ[ZMod ℓ] ZMod ℓ := tateTwistZModEquivOfRoot (F := F) hζ1 j
  have hdiv_well (x₁ x₂ : M) (h : ℓ ^ k • x₁ = ℓ ^ k • x₂) :
      ZMod.castHom (dvd_pow_self ℓ (by omega : r ≠ 0)) (ZMod ℓ) (eM x₁) =
        ZMod.castHom (dvd_pow_self ℓ (by omega : r ≠ 0)) (ZMod ℓ) (eM x₂) := by
    have hsub : ℓ ^ k • (eM x₁ - eM x₂) = 0 := by
      rw [smul_sub, ← map_nsmul, ← map_nsmul, h, sub_self]
    let v : ℕ := (eM x₁ - eM x₂).val
    have hdvd_nat : ℓ ^ r ∣ ℓ ^ k * v := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
      simpa [nsmul_eq_mul] using hsub
    have hrk : ℓ ^ r = ℓ ^ k * ℓ ^ (r - k) := by rw [← pow_add, Nat.add_sub_of_le hkr.le]
    rw [hrk] at hdvd_nat
    have hdvd2 : ℓ ^ (r - k) ∣ v :=
      (mul_dvd_mul_iff_left (pow_ne_zero k hℓprime.ne_zero)).mp hdvd_nat
    have hldvd : ℓ ∣ v :=
      (dvd_pow_self ℓ (by omega : r - k ≠ 0)).trans hdvd2
    rw [← sub_eq_zero, ← map_sub, ← ZMod.natCast_zmod_val (eM x₁ - eM x₂), map_natCast,
      ZMod.natCast_eq_zero_iff]
    exact hldvd
  have hmem (y : Pk) : ∃ x : M, ℓ ^ k • x = y.1 := y.2
  let toZMod : Pk →+ ZMod ℓ :=
    { toFun := fun y ↦ ZMod.castHom (dvd_pow_self ℓ (by omega : r ≠ 0)) (ZMod ℓ)
        (eM (Classical.choose (hmem y)))
      map_zero' := by
        have h0 : ℓ ^ k • Classical.choose (hmem 0) = ℓ ^ k • (0 : M) := by
          rw [nsmul_zero]; exact Classical.choose_spec (hmem 0)
        rw [hdiv_well _ 0 h0, map_zero, map_zero]
      map_add' := fun y₁ y₂ ↦ by
        have hadd : ℓ ^ k • Classical.choose (hmem (y₁ + y₂)) =
            ℓ ^ k • (Classical.choose (hmem y₁) + Classical.choose (hmem y₂)) := by
          rw [nsmul_add]
          exact (Classical.choose_spec (hmem (y₁ + y₂))).trans
            (congrArg₂ (· + ·) (Classical.choose_spec (hmem y₁)).symm
              (Classical.choose_spec (hmem y₂)).symm)
        rw [hdiv_well _ _ hadd, map_add, map_add] }
  have htoZMod_apply (x : M) :
      toZMod ⟨ℓ ^ k • x, ⟨x, rfl⟩⟩ =
        ZMod.castHom (dvd_pow_self ℓ (by omega : r ≠ 0)) (ZMod ℓ) (eM x) :=
    hdiv_well _ x (Classical.choose_spec (hmem ⟨ℓ ^ k • x, ⟨x, rfl⟩⟩))
  have htoZMod_surj : Function.Surjective toZMod := fun a ↦ by
    refine ⟨⟨ℓ ^ k • eM.symm (a.val : ZMod (ℓ ^ r)), ⟨_, rfl⟩⟩, ?_⟩
    rw [htoZMod_apply, LinearEquiv.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]
  have htoZMod_ker : toZMod.ker = Q := by
    ext y
    obtain ⟨x, hx⟩ := y.2
    have hy : y = ⟨ℓ ^ k • x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    subst hy
    rw [AddMonoidHom.mem_ker, htoZMod_apply]
    constructor
    · intro h0
      rw [← ZMod.natCast_zmod_val (eM x), map_natCast, ZMod.natCast_eq_zero_iff] at h0
      obtain ⟨t, ht⟩ := h0
      have heq : eM x = ℓ • (t : ZMod (ℓ ^ r)) := by
        rw [← ZMod.natCast_zmod_val (eM x), ht, Nat.cast_mul, nsmul_eq_mul]
      have hx' : x = ℓ • eM.symm (t : ZMod (ℓ ^ r)) := by
        apply eM.injective
        rw [map_nsmul, LinearEquiv.apply_symm_apply, heq]
      refine ⟨eM.symm (t : ZMod (ℓ ^ r)), ?_⟩
      change ℓ ^ (k + 1) • eM.symm (t : ZMod (ℓ ^ r)) = ℓ ^ k • x
      rw [hx']
      exact (congrArg (· • eM.symm (t : ZMod (ℓ ^ r))) (pow_succ' ℓ k)).trans
        (mul_nsmul _ ℓ (ℓ ^ k))
    · rintro ⟨w, hw⟩
      have hw' : ℓ ^ k • x = ℓ ^ k • (ℓ • w) :=
        hw.symm.trans ((congrArg (· • w) (pow_succ' ℓ k)).trans (mul_nsmul w ℓ (ℓ ^ k)))
      rw [hdiv_well x (ℓ • w) hw', map_nsmul, map_nsmul, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul]
  let qEquiv : Pk ⧸ Q ≃+ TateTwist F ℓ j :=
    (QuotientAddGroup.liftEquiv Q htoZMod_surj htoZMod_ker.symm).trans e1.symm.toAddEquiv
  have hqEquiv_smul (g : AbsoluteGaloisGroup F) (z : Pk ⧸ Q) :
      qEquiv (g • z) = g • qEquiv z := by
    induction z using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨x, hx⟩ := y.2
      have hy : y = ⟨ℓ ^ k • x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
      subst hy
      apply e1.injective
      have hgy : g • (⟨ℓ ^ k • x, ⟨x, rfl⟩⟩ : Pk) =
          ⟨ℓ ^ k • (g • x), ⟨g • x, rfl⟩⟩ := Subtype.ext (smul_comm g (ℓ ^ k) x)
      change e1 (e1.symm (toZMod (g • ⟨ℓ ^ k • x, ⟨x, rfl⟩⟩))) =
        e1 (g • e1.symm (toZMod ⟨ℓ ^ k • x, ⟨x, rfl⟩⟩))
      rw [hgy, htoZMod_apply, htoZMod_apply, LinearEquiv.apply_symm_apply,
        tateTwistZModEquivOfRoot_smul (F := F) hζ1 j g, LinearEquiv.apply_symm_apply,
        tateTwistZModEquivOfRoot_smul (F := F) hζ j g, map_mul, map_pow, hc_cast g]
  exact TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso
    (TauCeti.ofDiscreteModuleIso qEquiv.toIntLinearEquiv hqEquiv_smul) q

/-- **Under standard Lean axioms, prime-power Tate-twist cohomology vanishing**: for a prime
$\ell$ invertible in $F$
and any degree $q$ and weight $j$, if $H_{\mathrm{cont}}^q(G_F, \mu_\ell^{\otimes j}) = 0$, then
$H_{\mathrm{cont}}^q(G_F, \mu_{\ell^r}^{\otimes j}) = 0$ for every $r \in \mathbb{N}$. -/
theorem subsingleton_continuousCohomology_tateTwist_pow_of_subsingleton_prime
    {F : Type u} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F)) {q j : ℕ}
    [Subsingleton (continuousCohomology q (tateTwistRep F ℓ j))] (r : ℕ) :
    Subsingleton (continuousCohomology q (tateTwistRep F (ℓ ^ r) j)) := by
  have hℓprime : ℓ.Prime := Fact.out
  rcases r with _ | r'
  · have h1 : IsUnit ((1 : ℕ) : F) := by rw [Nat.cast_one]; exact isUnit_one
    have : Subsingleton (tateTwistRep F 1 j).V :=
      (tateTwistLinearEquivZMod (F := F) h1 j).toEquiv.subsingleton
    rw [pow_zero]
    exact TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_subsingleton
      (tateTwistRep F 1 j) q
  set r := r' + 1
  have hpowUnit : IsUnit ((ℓ ^ r : ℕ) : F) := by
    rw [Nat.cast_pow]; exact hℓ.pow r
  have : NeZero ℓ := ⟨hℓprime.ne_zero⟩
  have : NeZero (ℓ ^ r) := ⟨pow_ne_zero r hℓprime.ne_zero⟩
  have : NeZero ((ℓ ^ r : ℕ) : F) := ⟨hpowUnit.ne_zero⟩
  have : LocallyCompactSpace (AbsoluteGaloisGroup F) := locallyCompact_absoluteGaloisGroup'
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure F) (ℓ ^ r)
  let ζ : (SeparableClosure F)ˣ := (hζ₀.isUnit (NeZero.ne (ℓ ^ r))).unit
  have hζ : IsPrimitiveRoot ζ (ℓ ^ r) := hζ₀.isUnit_unit (NeZero.ne (ℓ ^ r))
  have hζ1 : IsPrimitiveRoot (ζ ^ ℓ ^ r') ℓ := by
    have h := hζ.pow_of_dvd (pow_ne_zero r' hℓprime.ne_zero) (pow_dvd_pow ℓ (Nat.le_succ r'))
    have hdiv : ℓ ^ r / ℓ ^ r' = ℓ := by
      change ℓ ^ (r' + 1) / ℓ ^ r' = ℓ
      rw [pow_succ]
      exact Nat.mul_div_cancel_left ℓ (pow_pos hℓprime.pos r')
    rwa [hdiv] at h
  let M := TateTwist F (ℓ ^ r) j
  let f1 : ZMod ℓ ≃ₗ[ZMod ℓ] TauCeti.KummerCoeff F ℓ :=
    hζ1.zmodEquivRootsOfUnity.toLinearEquiv (ZMod.map_smul _)
  have hc_cast (g : AbsoluteGaloisGroup F) :
      ZMod.castHom (dvd_pow_self ℓ (by omega : r ≠ 0)) (ZMod ℓ)
          (hζ.zmodEquivRootsOfUnity.symm (g • hζ.zmodEquivRootsOfUnity 1)) =
        hζ1.zmodEquivRootsOfUnity.symm (g • hζ1.zmodEquivRootsOfUnity 1) := by
    set c : ZMod (ℓ ^ r) := hζ.zmodEquivRootsOfUnity.symm (g • hζ.zmodEquivRootsOfUnity 1)
    have hgc : g • hζ.zmodEquivRootsOfUnity 1 = hζ.zmodEquivRootsOfUnity c :=
      (hζ.zmodEquivRootsOfUnity.apply_symm_apply _).symm
    have hpow_g : g • f1 1 = (c.val : ZMod ℓ) • f1 1 := by
      have hval1 : (hζ.zmodEquivRootsOfUnity 1).toMul.val = ζ := by
        have h := hζ.coe_zmodEquivRootsOfUnity_apply_natCast 1
        simpa using h
      have hvalc : (hζ.zmodEquivRootsOfUnity c).toMul.val = ζ ^ c.val := by
        have h := hζ.coe_zmodEquivRootsOfUnity_apply_natCast c.val
        rwa [ZMod.natCast_zmod_val] at h
      have hval_ζ1 : (f1 1).toMul.val = ζ ^ ℓ ^ r' := by
        have h := hζ1.coe_zmodEquivRootsOfUnity_apply_natCast 1
        simpa [f1] using h
      have hval_cζ1 : ((c.val : ZMod ℓ) • f1 1).toMul.val = (ζ ^ ℓ ^ r') ^ c.val := by
        have h1 : (c.val : ZMod ℓ) • f1 1 = f1 (c.val : ZMod ℓ) := by
          rw [← f1.map_smul, smul_eq_mul, mul_one]
        rw [h1]
        exact hζ1.coe_zmodEquivRootsOfUnity_apply_natCast c.val
      apply Additive.toMul.injective
      apply Subtype.ext
      rw [hval_cζ1, Additive.toMul_smul, TauCeti.rootsOfUnity.coe_smul, hval_ζ1,
        AlgEquiv.smul_units_def, map_pow]
      have hgz : Units.map (g : SeparableClosure F →* SeparableClosure F) ζ = ζ ^ c.val := by
        have h := congrArg (fun u : TauCeti.KummerCoeff F (ℓ ^ r) ↦ u.toMul.val) hgc
        simpa [Additive.toMul_smul, TauCeti.rootsOfUnity.coe_smul, AlgEquiv.smul_units_def,
          hval1, hvalc] using h
      rw [hgz, ← pow_mul, ← pow_mul, mul_comm]
    change ZMod.castHom (dvd_pow_self ℓ (by omega : r ≠ 0)) (ZMod ℓ) c = f1.symm (g • f1 1)
    rw [hpow_g, f1.symm.map_smul, f1.symm_apply_apply, smul_eq_mul, mul_one,
      ← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_zmod_val]
  -- Downward induction via `k + d = r` on the filtration `powFiltRep (F := F) ℓ r j k`.
  suffices H : ∀ d k : ℕ, k + d = r →
      Subsingleton (continuousCohomology q (powFiltRep (F := F) ℓ r j k)) by
    let := (powMultipleSubgroup (M := M) ℓ 0).restrictDistribMulAction
      (powMultipleSubgroup_smul_mem (G := AbsoluteGaloisGroup F) ℓ 0)
    have : Subsingleton (continuousCohomology q
        (TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F)
          (powMultipleSubgroup (M := M) ℓ 0))) := H r 0 (zero_add r)
    let eTop : M ≃ₗ[ℤ] powMultipleSubgroup (M := M) ℓ 0 :=
      ({ toFun := fun x ↦ ⟨x, ⟨x, by simp⟩⟩
         invFun := fun x ↦ x.1
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ Subtype.ext rfl
         map_add' := fun _ _ ↦ Subtype.ext rfl } :
        M ≃+ powMultipleSubgroup (M := M) ℓ 0).toIntLinearEquiv
    exact TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso
      (TauCeti.ofDiscreteModuleIso eTop fun _ _ ↦ Subtype.ext rfl) q
  intro d
  induction d with
  | zero =>
    intro k hk
    have hkr : k = r := by omega
    let := (powMultipleSubgroup (M := M) ℓ k).restrictDistribMulAction
      (powMultipleSubgroup_smul_mem (G := AbsoluteGaloisGroup F) ℓ k)
    have : Subsingleton (powMultipleSubgroup (M := M) ℓ k) :=
      (subsingleton_iff_forall_eq 0).mpr fun ⟨y, x, hx⟩ ↦ by
        apply Subtype.ext
        change y = 0
        rw [← hx, hkr, nsmulAddMonoidHom_apply, nsmul_tateTwist_eq_zero]
    open TauCeti.ContinuousCohomology in
    exact subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton
      (powMultipleSubgroup (M := M) ℓ k) q
  | succ d ih =>
    intro k hk
    have hkr : k < r := by omega
    let Pk := powMultipleSubgroup (M := M) ℓ k
    let Pk1 := powMultipleSubgroup (M := M) ℓ (k + 1)
    let := Pk.restrictDistribMulAction
      (powMultipleSubgroup_smul_mem (G := AbsoluteGaloisGroup F) ℓ k)
    have hPsub : Pk1 ≤ Pk := by
      rintro _ ⟨x, rfl⟩
      exact ⟨ℓ • x, (mul_nsmul x ℓ (ℓ ^ k)).symm.trans (congrArg (· • x) (pow_succ' ℓ k).symm)⟩
    let Q : AddSubgroup Pk := Pk1.addSubgroupOf Pk
    have hQinv : ∀ (g : AbsoluteGaloisGroup F), ∀ x ∈ Q, g • x ∈ Q := fun g x hx ↦
      powMultipleSubgroup_smul_mem (G := AbsoluteGaloisGroup F) ℓ (k + 1) g x.1 hx
    let := Q.restrictDistribMulAction hQinv
    let := Q.quotientDistribMulAction hQinv
    have : ContinuousSMul (AbsoluteGaloisGroup F) Pk :=
      Pk.restrictDistribMulAction_continuousSMul
        (powMultipleSubgroup_smul_mem (G := AbsoluteGaloisGroup F) ℓ k)
    have : ContinuousSMul (AbsoluteGaloisGroup F) Q :=
      Q.restrictDistribMulAction_continuousSMul hQinv
    have : ContinuousSMul (AbsoluteGaloisGroup F) (Pk ⧸ Q) :=
      Q.quotientDistribMulAction_continuousSMul hQinv
    have hQsub : Subsingleton (continuousCohomology q
        (TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) Q)) := by
      let := Pk1.restrictDistribMulAction
        (powMultipleSubgroup_smul_mem (G := AbsoluteGaloisGroup F) ℓ (k + 1))
      have : Subsingleton (continuousCohomology q
          (TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) Pk1)) := ih (k + 1) (by omega)
      let eQ : Q ≃ₗ[ℤ] Pk1 :=
        ({ toFun := fun x ↦ ⟨x.1.1, x.2⟩
           invFun := fun x ↦ ⟨⟨x.1, hPsub x.2⟩, x.2⟩
           left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
           right_inv := fun _ ↦ Subtype.ext rfl
           map_add' := fun _ _ ↦ Subtype.ext rfl } : Q ≃+ Pk1).toIntLinearEquiv
      exact TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso
        (TauCeti.ofDiscreteModuleIso eQ fun _ _ ↦ Subtype.ext rfl) q
    have hQuotSub : Subsingleton (continuousCohomology q
        (TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (Pk ⧸ Q))) :=
      subsingleton_cohom_powFilt_quotient hkr hζ hζ1 hc_cast
    exact TauCeti.subsingleton_of_exact
      ((TauCeti.ContCohomology.DiscreteShortExact.ofAddSubgroup Q hQinv).longExact_exact₂ q)

end StandardAxiomsHelpers

end PaperLib.MilnorKTheory
