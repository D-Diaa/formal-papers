module

public import PaperLib.NumberTheory.Iwasawa.SouleChern.EtaleFiniteness
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwist
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension

import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Group.Exponent
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.QuotSMulTop

/-!
# Topological Cocycle Nakayama, Bockstein Induction, and Coprime Descent on $H^2$

This module equips integral degree-$2$ continuous Tate-twist cohomology
$H^2(G, \mathbb{Z}_\ell(\chi^r))$ with its canonical $\mathbb{Z}_\ell$-module structure and
establishes:

1. **Exact mod-$\ell^n$ reduction kernel (`mem_ker_cohomModProj_iff`)**: a class in
   $H^2(G, \mathbb{Z}_\ell(\chi^r))$ maps to $0$ in $H^2(G, (\mathbb{Z}/\ell^n)(\chi^r))$ if and
   only if it lies in $\ell^n \cdot H^2(G, \mathbb{Z}_\ell(\chi^r))$.
2. **Topological cocycle Nakayama theorem (`moduleFinite_h2_of_finite_mod`)**:
   finiteness of mod-$\ell$ cohomology $H^2(G, (\mathbb{Z}/\ell)(\chi^r))$ forces
   $H^2(G, \mathbb{Z}_\ell(\chi^r))$ to be a finitely generated $\mathbb{Z}_\ell$-module, and
   vanishing mod $\ell$ forces vanishing over $\mathbb{Z}_\ell$ (`subsingleton_h2_of_modPrime`).
3. **Degree-$2$ Bockstein induction and uniform mod-$\ell^n$ finiteness criterion**: finiteness at
   level $1$ propagates to all levels $n \in \mathbb{N}$ (`finite_h2_modPow_of_modPrime`), and
   uniform boundedness of mod-$\ell^n$ $H^2$ forces finiteness of integral
   $H^2(G, \mathbb{Z}_\ell(\chi^r))$ (`finite_h2_padic_of_bdd_modPow`), with an exact equivalence
   on the image of mod-$\ell^n$ reduction (`finite_h2_padic_iff_bdd_proj`).
4. **Coprime-index restriction injectivity (`injective_res2_modPow_coprime`,
   `injective_res2_padic_coprime`)** and unconditional ground instantiation on profinite integers
   (`subsingleton_h2_zHat_padicTwist`).
-/

public section

noncomputable section

open PaperLib.NumberTheory.Iwasawa TauCeti
open scoped Pointwise Topology

namespace PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama

attribute [local instance]
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSubsingletonZero
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instModulePadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG
  Iwasawa.CyclotomicTwist.PadicTateLine.instAddCommGroup
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instModulePadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instTopologicalSpace
  Iwasawa.CyclotomicTwist.PadicTateLine.instT2Space
  Iwasawa.CyclotomicTwist.PadicTateLine.instCompactSpace
  Iwasawa.CyclotomicTwist.PadicTateLine.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.PadicTateLine.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulG
  Iwasawa.CyclotomicTwist.PadicTateLine.instDistribMulActionG
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instContinuousSMulG

universe u v

/-! ### 1. $\mathbb{Z}_\ell$-Module Structure and Exact Mod-$\ell^n$ Kernel on $H^2$ -/

section PadicTwistModule

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]

/-- Scalar multiplication of `ℤ_[ℓ]` on `Iwasawa.PadicTateTwist χ r`. -/
scoped instance instSMulPadicTateTwist (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    SMul ℤ_[ℓ] (PadicTateTwist χ r) where
  smul a x := ⟨a * x.val⟩

@[scoped simp]
theorem val_padicInt_smul_twist (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ]) (x : PadicTateTwist χ r) :
    (a • x).val = a * x.val :=
  (rfl)

/-- Canonical `ℤ_[ℓ]`-module structure on `Iwasawa.PadicTateTwist χ r`. -/
scoped instance instModulePadicIntTwist (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Module ℤ_[ℓ] (PadicTateTwist χ r) where
  one_smul x := PadicTateTwist.ext (one_mul x.val)
  mul_smul a b x := PadicTateTwist.ext (mul_assoc a b x.val)
  smul_zero a := PadicTateTwist.ext (mul_zero a)
  smul_add a x y := PadicTateTwist.ext (mul_add a x.val y.val)
  add_smul a b x := PadicTateTwist.ext (add_mul a b x.val)
  zero_smul x := PadicTateTwist.ext (zero_mul x.val)

/-- Commutativity of `G` and `ℤ_[ℓ]` actions on `Iwasawa.PadicTateTwist χ r`. -/
scoped instance instSMulCommPadicTwist (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    SMulCommClass G ℤ_[ℓ] (PadicTateTwist χ r) where
  smul_comm g a x := PadicTateTwist.ext (mul_left_comm ((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) a x.val)

/-- Symmetric commutativity of `ℤ_[ℓ]` and `G` actions on `Iwasawa.PadicTateTwist χ r`. -/
scoped instance instSMulCommSymmPadicTwist (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    SMulCommClass ℤ_[ℓ] G (PadicTateTwist χ r) :=
  SMulCommClass.symm G ℤ_[ℓ] (PadicTateTwist χ r)

/-- Continuity of `ℤ_[ℓ]`-multiplication on `Iwasawa.PadicTateTwist χ r`. -/
scoped instance instContSMulPadicTateTwist (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    ContinuousSMul ℤ_[ℓ] (PadicTateTwist χ r) where
  continuous_smul := continuous_induced_rng.mpr
    (continuous_fst.mul (continuous_induced_dom.comp continuous_snd))

private def padicSmulHom (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ]) :
    PadicTateTwist χ r →+[G] PadicTateTwist χ r where
  toFun x := a • x
  map_zero' := smul_zero a
  map_add' x y := smul_add a x y
  map_smul' g x := smul_comm a g x

private lemma continuous_padicSmulHom (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ]) :
    Continuous (padicSmulHom χ r a) :=
  continuous_const_smul a

/-- Continuous `G`-equivariant reduction homomorphism
`PadicTateTwist χ r →+[G] ModPowTateTwist χ r n`. -/
@[expose]
def padicTwistProj (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    PadicTateTwist χ r →+[G] CyclotomicTwist.ModPowTateTwist χ r n where
  toFun x := ⟨x.val.toZModPow n⟩
  map_zero' := CyclotomicTwist.ModPowTateTwist.ext (map_zero (PadicInt.toZModPow n))
  map_add' x y := CyclotomicTwist.ModPowTateTwist.ext (map_add (PadicInt.toZModPow n) x.val y.val)
  map_smul' g x := by
    ext1
    change (((χ g ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x.val).toZModPow n =
      ((CyclotomicTwist.charPow χ r g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n * x.val.toZModPow n
    rw [map_mul, CyclotomicTwist.charPow_apply]

@[scoped simp]
theorem val_padicTwistProj (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) (x : PadicTateTwist χ r) :
    (padicTwistProj χ r n x).val = x.val.toZModPow n :=
  (rfl)

/-- Continuity of `padicTwistProj χ r n`. -/
theorem continuous_padicTwistProj (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    Continuous (padicTwistProj χ r n) := by
  have h1 : Continuous (fun y : ℤ_[ℓ] ↦
      (⟨y.toZModPow n⟩ : CyclotomicTwist.ModPowTateTwist χ r n)) :=
    (continuous_of_discreteTopology (f := CyclotomicTwist.ModPowTateTwist.mk)).comp
      (PadicInt.continuous_toZModPow n)
  exact h1.comp continuous_induced_dom

end PadicTwistModule

section CohomologyNakayama

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Scalar action of `ℤ_[ℓ]` on `H2 G (PadicTateTwist χ r)`. -/
scoped instance instSMulCohomPadicTwist (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    SMul ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)) where
  smul a c := ContCohomology.explicitCoeff2 G (PadicTateTwist χ r)
    { toFun := fun x ↦ a • x
      map_zero' := smul_zero a
      map_add' := fun x y ↦ smul_add a x y
      map_smul' := fun g x ↦ smul_comm a g x }
    (continuous_const_smul a) c

private def cohomSmulHom (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ]) :
    ContCohomology.H2 G (PadicTateTwist χ r) →+ ContCohomology.H2 G (PadicTateTwist χ r) :=
  ContCohomology.explicitCoeff2 G (PadicTateTwist χ r)
    (padicSmulHom χ r a)
    (continuous_padicSmulHom χ r a)

private def smulCocycle2 (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ]) :
    ContCohomology.Z2 G (PadicTateTwist χ r) →+ ContCohomology.Z2 G (PadicTateTwist χ r) :=
  ContCohomology.cocyclesMap2 G (PadicTateTwist χ r) G (PadicTateTwist χ r)
    (ContinuousMonoidHom.id G)
    (padicSmulHom χ r a)
    (continuous_padicSmulHom χ r a)
    (fun g m ↦ (padicSmulHom χ r a).map_smul g m)

omit [IsTopologicalGroup G] in
private lemma smulCocycle2_apply (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ])
    (z : ContCohomology.Z2 G (PadicTateTwist χ r)) (q : G × G) :
    (smulCocycle2 χ r a z : G × G → PadicTateTwist χ r) q = a • z.1 q :=
  ContCohomology.cocyclesMap2_apply _ _ _ _ _ _ _ _ z q.1 q.2

private lemma cohomSmul_mk (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ])
    (z : ContCohomology.Z2 G (PadicTateTwist χ r)) :
    a • (z : ContCohomology.H2 G (PadicTateTwist χ r)) =
      ContCohomology.explicitCoeff2 G (PadicTateTwist χ r)
        (padicSmulHom χ r a)
        (continuous_padicSmulHom χ r a) z :=
  (rfl)

private lemma padicTateTwistH2_smul_mk_eq (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (a : ℤ_[ℓ])
    (z : ContCohomology.Z2 G (PadicTateTwist χ r)) :
    a • (z : ContCohomology.H2 G (PadicTateTwist χ r)) =
      (smulCocycle2 χ r a z : ContCohomology.H2 G (PadicTateTwist χ r)) := by
  rw [cohomSmul_mk, ContCohomology.explicitCoeff2_mk]
  rfl

/-- Canonical `ℤ_[ℓ]`-module structure on `H2 G (PadicTateTwist χ r)`. -/
scoped instance instModuleCohomPadicTwist (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Module ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)) where
  one_smul c := by
    induction c using QuotientAddGroup.induction_on with
    | H z =>
      rw [padicTateTwistH2_smul_mk_eq]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun q ↦ ?_))
      rw [smulCocycle2_apply, one_smul]
  mul_smul a b c := by
    induction c using QuotientAddGroup.induction_on with
    | H z =>
      rw [padicTateTwistH2_smul_mk_eq, padicTateTwistH2_smul_mk_eq, padicTateTwistH2_smul_mk_eq]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun q ↦ ?_))
      rw [smulCocycle2_apply, smulCocycle2_apply, smulCocycle2_apply, mul_smul]
  smul_zero a := by exact map_zero (cohomSmulHom χ r a)
  smul_add a x y := by exact map_add (cohomSmulHom χ r a) x y
  add_smul a b c := by
    induction c using QuotientAddGroup.induction_on with
    | H z =>
      rw [padicTateTwistH2_smul_mk_eq, padicTateTwistH2_smul_mk_eq, padicTateTwistH2_smul_mk_eq,
        ← QuotientAddGroup.mk_add]
      refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun q ↦ ?_))
      rw [smulCocycle2_apply, AddSubgroup.coe_add, Pi.add_apply, smulCocycle2_apply,
        smulCocycle2_apply, add_smul]
  zero_smul c := by
    induction c using QuotientAddGroup.induction_on with
    | H z =>
      rw [padicTateTwistH2_smul_mk_eq]
      have hz0 : smulCocycle2 χ r 0 z = 0 := by
        refine Subtype.ext (funext fun q ↦ ?_)
        rw [smulCocycle2_apply, zero_smul, AddSubgroup.coe_zero, Pi.zero_apply]
      rw [hz0, QuotientAddGroup.mk_zero]

/-- Induced degree-`2` reduction map
`H2 G (PadicTateTwist χ r) →+ H2 G (ModPowTateTwist χ r n)`. -/
@[expose]
def cohomModProj (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    ContCohomology.H2 G (PadicTateTwist χ r) →+
      ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r n) :=
  ContCohomology.explicitCoeff2 G (PadicTateTwist χ r)
    (padicTwistProj χ r n)
    (continuous_padicTwistProj χ r n)

private def projCocycle2 (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ) :
    ContCohomology.Z2 G (PadicTateTwist χ r) →+
      ContCohomology.Z2 G (CyclotomicTwist.ModPowTateTwist χ r n) :=
  ContCohomology.cocyclesMap2 G (PadicTateTwist χ r) G
    (CyclotomicTwist.ModPowTateTwist χ r n) (ContinuousMonoidHom.id G)
    (padicTwistProj χ r n)
    (continuous_padicTwistProj χ r n)
    (fun g m ↦ (padicTwistProj χ r n).map_smul g m)

omit [IsTopologicalGroup G] in
private lemma projCocycle2_apply (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (z : ContCohomology.Z2 G (PadicTateTwist χ r)) (q : G × G) :
    (projCocycle2 χ r n z : G × G → CyclotomicTwist.ModPowTateTwist χ r n) q =
      padicTwistProj χ r n (z.1 q) :=
  ContCohomology.cocyclesMap2_apply _ _ _ _ _ _ _ _ z q.1 q.2

private lemma cohomModProj_mk (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (z : ContCohomology.Z2 G (PadicTateTwist χ r)) :
    cohomModProj χ r n (z : ContCohomology.H2 G (PadicTateTwist χ r)) =
      (projCocycle2 χ r n z : ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r n)) := by
  rw [cohomModProj, ContCohomology.explicitCoeff2_mk]
  rfl

private lemma toZModPow_pow_ell_eq_zero (n : ℕ) :
    (((ℓ : ℤ_[ℓ]) ^ n).toZModPow n) = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact Ideal.mem_span_singleton_self ((ℓ : ℤ_[ℓ]) ^ n)

private lemma padicInt_div_pow_of_toZModPow_eq_zero (n : ℕ) {x : ℤ_[ℓ]}
    (hx : x.toZModPow n = 0) :
    ∃ y : ℤ_[ℓ], (ℓ : ℤ_[ℓ]) ^ n * y = x := by
  have hmem : x ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
    rwa [← PadicInt.ker_toZModPow n, RingHom.mem_ker]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨y, hy.symm⟩

private lemma padicInt_continuous_div_pow (n : ℕ) {X : Type*} [TopologicalSpace X]
    {f : X → ℤ_[ℓ]} (hf : Continuous f) (g : X → ℤ_[ℓ])
    (hg : ∀ x : X, (ℓ : ℤ_[ℓ]) ^ n * g x = f x) :
    Continuous g := by
  have hmul_cont : Continuous (fun y : ℤ_[ℓ] ↦ (ℓ : ℤ_[ℓ]) ^ n * y) :=
    continuous_const.mul continuous_id
  have hpn0 : (ℓ : ℤ_[ℓ]) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  have hmul_inj : Function.Injective (fun y : ℤ_[ℓ] ↦ (ℓ : ℤ_[ℓ]) ^ n * y) :=
    fun y₁ y₂ h ↦ mul_left_cancel₀ hpn0 h
  have hemb : Topology.IsClosedEmbedding (fun y : ℤ_[ℓ] ↦ (ℓ : ℤ_[ℓ]) ^ n * y) :=
    hmul_cont.isClosedEmbedding hmul_inj
  have hcomp : Continuous ((fun y : ℤ_[ℓ] ↦ (ℓ : ℤ_[ℓ]) ^ n * y) ∘ g) := by
    have heq : ((fun y : ℤ_[ℓ] ↦ (ℓ : ℤ_[ℓ]) ^ n * y) ∘ g) = f := funext hg
    rwa [heq]
  exact hemb.isInducing.continuous_iff.mpr hcomp

private lemma z2_div_pow_of_proj_mem_B2 (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (z : ContCohomology.Z2 G (PadicTateTwist χ r))
    (hc : (projCocycle2 χ r n z : G × G → CyclotomicTwist.ModPowTateTwist χ r n) ∈
      ContCohomology.B2 G (CyclotomicTwist.ModPowTateTwist χ r n)) :
    ∃ (f : G → PadicTateTwist χ r) (w : ContCohomology.Z2 G (PadicTateTwist χ r)),
      Continuous f ∧
        ∀ q : G × G,
          z.1 q - ContCohomology.d1 G (PadicTateTwist χ r) f q = ((ℓ : ℤ_[ℓ]) ^ n) • w.1 q := by
  obtain ⟨fbar, hfbar_cont, hfbar_d1⟩ := ContCohomology.mem_B2_iff.mp hc
  let liftMod : CyclotomicTwist.ModPowTateTwist χ r n → PadicTateTwist χ r :=
    fun y ↦ ⟨(y.val.val : ℤ_[ℓ])⟩
  let f : G → PadicTateTwist χ r := liftMod ∘ fbar
  have hf_cont : Continuous f :=
    (continuous_of_discreteTopology (f := liftMod)).comp hfbar_cont
  have hf_proj : ∀ g : G, padicTwistProj χ r n (f g) = fbar g := fun g ↦ by
    ext1
    change ((fbar g).val.val : ℤ_[ℓ]).toZModPow n = (fbar g).val
    rw [map_natCast, ZMod.natCast_zmod_val]
  let rem : G × G → PadicTateTwist χ r := z.1 - ContCohomology.d1 G (PadicTateTwist χ r) f
  have hrem_cont : Continuous rem := by
    have hz_cont : Continuous z.1 := (ContCohomology.mem_Z2_iff.mp z.2).1
    have hd1_cont : Continuous (ContCohomology.d1 G (PadicTateTwist χ r) f) :=
      ContCohomology.mem_C2_iff.mp
        (ContCohomology.B2_le_C2 G (PadicTateTwist χ r)
          (ContCohomology.mem_B2_iff.mpr ⟨f, hf_cont, rfl⟩))
    exact hz_cont.sub hd1_cont
  have hrem_mod : ∀ q : G × G, (rem q).val.toZModPow n = 0 := fun q ↦ by
    have h1 := congrArg (fun u ↦ (u q).val) hfbar_d1
    rw [projCocycle2_apply] at h1
    have hd1_proj : padicTwistProj χ r n
        (ContCohomology.d1 G (PadicTateTwist χ r) f q) =
        ContCohomology.d1 G (CyclotomicTwist.ModPowTateTwist χ r n) fbar q := by
      rw [← Prod.mk.eta (p := q), ContCohomology.d1_apply, ContCohomology.d1_apply,
        map_add, map_sub, map_smul, hf_proj, hf_proj, hf_proj]
    have h2 : (padicTwistProj χ r n (rem q)).val = 0 := by
      change (padicTwistProj χ r n
        (z.1 q - ContCohomology.d1 G (PadicTateTwist χ r) f q)).val = 0
      rw [map_sub, hd1_proj, CyclotomicTwist.ModPowTateTwist.val_sub, h1, sub_self]
    exact h2
  have hex_div : ∀ q : G × G, ∃ y : ℤ_[ℓ], (ℓ : ℤ_[ℓ]) ^ n * y = (rem q).val :=
    fun q ↦ padicInt_div_pow_of_toZModPow_eq_zero n (hrem_mod q)
  choose wVal hwVal using hex_div
  have hwVal_cont : Continuous wVal :=
    padicInt_continuous_div_pow n (continuous_induced_dom.comp hrem_cont) wVal hwVal
  let wFun : G × G → PadicTateTwist χ r := fun q ↦ ⟨wVal q⟩
  have hw_cont : Continuous wFun := continuous_induced_rng.mpr hwVal_cont
  have hw_eq : ∀ q : G × G, ((ℓ : ℤ_[ℓ]) ^ n) • wFun q = rem q :=
    fun q ↦ PadicTateTwist.ext (hwVal q)
  have hpn0 : (ℓ : ℤ_[ℓ]) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  have hw_d2 : ContCohomology.d2 G (PadicTateTwist χ r) wFun = 0 := by
    funext q
    apply PadicTateTwist.ext
    apply mul_left_cancel₀ hpn0
    have hrem_d2 : ContCohomology.d2 G (PadicTateTwist χ r) rem q = 0 := by
      have hz_d2 : ContCohomology.d2 G (PadicTateTwist χ r) z.1 = 0 :=
        ContCohomology.d2_apply_eq_zero_iff.mpr (ContCohomology.mem_Z2_iff.mp z.2).2
      have hsub_d2 : ContCohomology.d2 G (PadicTateTwist χ r) rem =
          ContCohomology.d2 G (PadicTateTwist χ r) z.1 -
            ContCohomology.d2 G (PadicTateTwist χ r)
              (ContCohomology.d1 G (PadicTateTwist χ r) f) :=
        map_sub (ContCohomology.d2 G (PadicTateTwist χ r)) z.1
          (ContCohomology.d1 G (PadicTateTwist χ r) f)
      rw [hsub_d2, hz_d2, ContCohomology.d2_comp_d1_apply, sub_zero, Pi.zero_apply]
    have hsmul_d2 : (((ℓ : ℤ_[ℓ]) ^ n) • ContCohomology.d2 G (PadicTateTwist χ r) wFun q).val =
        (ContCohomology.d2 G (PadicTateTwist χ r) rem q).val := by
      have hmap := ContCohomology.d2_apply wFun q.1 q.2.1 q.2.2
      have hmap_rem := ContCohomology.d2_apply rem q.1 q.2.1 q.2.2
      rw [hmap, hmap_rem, smul_sub, smul_add, smul_sub, smul_comm ((ℓ : ℤ_[ℓ]) ^ n) q.1,
        hw_eq, hw_eq, hw_eq, hw_eq]
    rw [val_padicInt_smul_twist] at hsmul_d2
    rw [hsmul_d2, hrem_d2, PadicTateTwist.val_zero, Pi.zero_apply, PadicTateTwist.val_zero,
      mul_zero]
  let w : ContCohomology.Z2 G (PadicTateTwist χ r) :=
    ⟨wFun, ContCohomology.mem_Z2_iff.mpr ⟨hw_cont, ContCohomology.d2_apply_eq_zero_iff.mp hw_d2⟩⟩
  exact ⟨f, w, hf_cont, fun q ↦ (hw_eq q).symm⟩

/-- Exact kernel of `cohomModProj χ r n`: a class in `H2 G (PadicTateTwist χ r)` vanishes modulo
`ℓ^n` if and only if it is an `ℓ^n`-multiple in `H2 G (PadicTateTwist χ r)`. -/
theorem mem_ker_cohomModProj_iff (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (c : ContCohomology.H2 G (PadicTateTwist χ r)) :
    c ∈ (cohomModProj χ r n).ker ↔
      ∃ d : ContCohomology.H2 G (PadicTateTwist χ r), ((ℓ : ℤ_[ℓ]) ^ n) • d = c := by
  constructor
  · intro hc
    induction c using QuotientAddGroup.induction_on with
    | H z =>
      rw [AddMonoidHom.mem_ker, cohomModProj_mk, ContCohomology.H2pi_eq_zero_iff] at hc
      obtain ⟨f, w, hf_cont, hfw⟩ := z2_div_pow_of_proj_mem_B2 χ r n z hc
      refine ⟨(w : ContCohomology.H2 G (PadicTateTwist χ r)), ?_⟩
      symm
      rw [padicTateTwistH2_smul_mk_eq, ContCohomology.H2pi_eq_iff, ContCohomology.mem_B2_iff]
      refine ⟨f, hf_cont, funext fun q ↦ ?_⟩
      have hq := hfw q
      change ContCohomology.d1 G (PadicTateTwist χ r) f q =
        z.1 q - (smulCocycle2 χ r ((ℓ : ℤ_[ℓ]) ^ n) w : G × G → PadicTateTwist χ r) q
      rw [smulCocycle2_apply]
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hq).symm
  · rintro ⟨d, rfl⟩
    induction d using QuotientAddGroup.induction_on with
    | H z =>
      rw [AddMonoidHom.mem_ker, padicTateTwistH2_smul_mk_eq, cohomModProj_mk]
      have hz0 : projCocycle2 χ r n (smulCocycle2 χ r ((ℓ : ℤ_[ℓ]) ^ n) z) = 0 := by
        refine Subtype.ext (funext fun q ↦ CyclotomicTwist.ModPowTateTwist.ext ?_)
        rw [projCocycle2_apply, smulCocycle2_apply, val_padicTwistProj, val_padicInt_smul_twist,
          map_mul, toZModPow_pow_ell_eq_zero n, zero_mul]
        rfl
      rw [hz0, QuotientAddGroup.mk_zero]

/-! ### 2. Topological Cocycle Nakayama and Bockstein Induction -/

private def seriesLimitLift {X : Type*} (f : ℕ → X → ℤ_[ℓ]) (x : X) :
    CyclotomicTwist.modPowInverseLimitSubmodule (1 : G →ₜ* ℤ_[ℓ]ˣ) 0 where
  val N := ⟨(∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * f k x).toZModPow N⟩
  property := by
    intro j k hjk
    ext1
    change ZMod.castHom (pow_dvd_pow ℓ hjk) (ZMod (ℓ ^ j))
        ((∑ m ∈ Finset.range k, (ℓ : ℤ_[ℓ]) ^ m * f m x).toZModPow k) =
      (∑ m ∈ Finset.range j, (ℓ : ℤ_[ℓ]) ^ m * f m x).toZModPow j
    rw [ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ hjk, map_sum, map_sum]
    have hsplit : Finset.range k = Finset.range j ∪ Finset.Ico j k :=
      ((Finset.range_eq_Ico k).trans
        (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le j) hjk).symm).trans
        (congrArg (· ∪ Finset.Ico j k) (Finset.range_eq_Ico j).symm)
    have hdisj : Disjoint (Finset.range j) (Finset.Ico j k) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦
        not_lt_of_ge (Finset.mem_Ico.mp hm2).1 (Finset.mem_range.mp hm1)
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ m ∈ Finset.Ico j k,
        ((ℓ : ℤ_[ℓ]) ^ m * f m x).toZModPow j = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hjm : j ≤ m := (Finset.mem_Ico.mp hm).1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
      rw [pow_add, mul_assoc, map_mul, toZModPow_pow_ell_eq_zero j, zero_mul]
    rw [htail, add_zero]

private def padicSeriesLine {X : Type*} (f : ℕ → X → ℤ_[ℓ]) (x : X) :
    CyclotomicTwist.PadicTateLine (1 : G →ₜ* ℤ_[ℓ]ˣ) 0 :=
  (CyclotomicTwist.padicToInverseLimitEquiv (1 : G →ₜ* ℤ_[ℓ]ˣ) 0).symm
    (seriesLimitLift (G := G) f x)

private def padicSeriesSum {X : Type*} (f : ℕ → X → ℤ_[ℓ]) (x : X) : ℤ_[ℓ] :=
  (padicSeriesLine (G := G) f x).val

omit [IsTopologicalGroup G] in
private lemma toZModPow_padicSeriesSum {X : Type*} (f : ℕ → X → ℤ_[ℓ]) (x : X) (N : ℕ) :
    (padicSeriesSum (G := G) f x).toZModPow N =
      (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * f k x).toZModPow N :=
  congrArg (fun u ↦ (u.1 N).val)
    ((CyclotomicTwist.padicToInverseLimitEquiv (1 : G →ₜ* ℤ_[ℓ]ˣ) 0).apply_symm_apply
      (seriesLimitLift (G := G) f x))

omit [IsTopologicalGroup G] in
private lemma continuous_padicSeriesSum {X : Type*} [TopologicalSpace X]
    (f : ℕ → X → ℤ_[ℓ]) (hf : ∀ k : ℕ, Continuous (f k)) :
    Continuous (padicSeriesSum (G := G) f) := by
  have hind := CyclotomicTwist.isInducing_pi_padicProjModPow (1 : G →ₜ* ℤ_[ℓ]ˣ) 0
  have hline_cont : Continuous (padicSeriesLine (G := G) f) := by
    rw [hind.continuous_iff, continuous_pi_iff]
    intro N
    have hcomp : (fun a : X ↦
        ((fun a' n ↦ (CyclotomicTwist.padicProjModPow (1 : G →ₜ* ℤ_[ℓ]ˣ) 0 n) a') ∘
          padicSeriesLine (G := G) f) a N) =
        fun x : X ↦ (seriesLimitLift (G := G) f x).1 N := by
      funext x
      exact congrArg (fun u ↦ u.1 N)
        ((CyclotomicTwist.padicToInverseLimitEquiv (1 : G →ₜ* ℤ_[ℓ]ˣ) 0).apply_symm_apply
          (seriesLimitLift (G := G) f x))
    rw [hcomp]
    have hsum_cont : Continuous (fun x : X ↦ ∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * f k x) := by
      clear hcomp
      induction N with
      | zero =>
        simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℤ_[ℓ]))
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (continuous_const.mul (hf n))
    exact (continuous_of_discreteTopology (f := CyclotomicTwist.ModPowTateTwist.mk)).comp
      ((PadicInt.continuous_toZModPow N).comp hsum_cont)
  exact continuous_induced_dom.comp hline_cont

private def chooseTelescopingStep (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) {m : ℕ}
    (zGen : Fin m → ContCohomology.Z2 G (PadicTateTwist χ r))
    (hsurj : ∀ w : ContCohomology.Z2 G (PadicTateTwist χ r),
      ∃ j : Fin m,
        cohomModProj χ r 1 (w : ContCohomology.H2 G (PadicTateTwist χ r)) =
          cohomModProj χ r 1 (zGen j : ContCohomology.H2 G (PadicTateTwist χ r)))
    (w : ContCohomology.Z2 G (PadicTateTwist χ r)) :
    (Fin m → ℤ_[ℓ]) × (G → PadicTateTwist χ r) × ContCohomology.Z2 G (PadicTateTwist χ r) := by
  let j : Fin m := Classical.choose (hsurj w)
  have hj : cohomModProj χ r 1 ((w - zGen j : ContCohomology.Z2 G (PadicTateTwist χ r)) :
      ContCohomology.H2 G (PadicTateTwist χ r)) = 0 := by
    rw [QuotientAddGroup.mk_sub, map_sub, sub_eq_zero]
    exact Classical.choose_spec (hsurj w)
  have hmem : (projCocycle2 χ r 1 (w - zGen j) : G × G → CyclotomicTwist.ModPowTateTwist χ r 1) ∈
      ContCohomology.B2 G (CyclotomicTwist.ModPowTateTwist χ r 1) := by
    rwa [cohomModProj_mk, ContCohomology.H2pi_eq_zero_iff] at hj
  let ex := z2_div_pow_of_proj_mem_B2 χ r 1 (w - zGen j) hmem
  exact (fun i ↦ if i = j then 1 else 0,
    Classical.choose ex,
    Classical.choose (Classical.choose_spec ex))

private lemma chooseTelescopingStep_spec (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) {m : ℕ}
    (zGen : Fin m → ContCohomology.Z2 G (PadicTateTwist χ r))
    (hsurj : ∀ w : ContCohomology.Z2 G (PadicTateTwist χ r),
      ∃ j : Fin m,
        cohomModProj χ r 1 (w : ContCohomology.H2 G (PadicTateTwist χ r)) =
          cohomModProj χ r 1 (zGen j : ContCohomology.H2 G (PadicTateTwist χ r)))
    (w : ContCohomology.Z2 G (PadicTateTwist χ r)) :
    Continuous (chooseTelescopingStep χ r zGen hsurj w).2.1 ∧
      ∀ q : G × G,
        w.1 q - ∑ i : Fin m, (chooseTelescopingStep χ r zGen hsurj w).1 i • (zGen i).1 q -
            ContCohomology.d1 G (PadicTateTwist χ r)
              (chooseTelescopingStep χ r zGen hsurj w).2.1 q =
          (ℓ : ℤ_[ℓ]) • (chooseTelescopingStep χ r zGen hsurj w).2.2.1 q := by
  let j : Fin m := Classical.choose (hsurj w)
  have hj : cohomModProj χ r 1 ((w - zGen j : ContCohomology.Z2 G (PadicTateTwist χ r)) :
      ContCohomology.H2 G (PadicTateTwist χ r)) = 0 := by
    rw [QuotientAddGroup.mk_sub, map_sub, sub_eq_zero]
    exact Classical.choose_spec (hsurj w)
  have hmem : (projCocycle2 χ r 1 (w - zGen j) : G × G → CyclotomicTwist.ModPowTateTwist χ r 1) ∈
      ContCohomology.B2 G (CyclotomicTwist.ModPowTateTwist χ r 1) := by
    rwa [cohomModProj_mk, ContCohomology.H2pi_eq_zero_iff] at hj
  have hspec := Classical.choose_spec (Classical.choose_spec
    (z2_div_pow_of_proj_mem_B2 χ r 1 (w - zGen j) hmem))
  refine ⟨hspec.1, fun q ↦ ?_⟩
  have hsum : ∑ i : Fin m, (if i = j then (1 : ℤ_[ℓ]) else 0) • (zGen i).1 q = (zGen j).1 q := by
    simp
  change w.1 q - ∑ i : Fin m, (if i = j then (1 : ℤ_[ℓ]) else 0) • (zGen i).1 q - _ = _
  rw [hsum, ← pow_one (ℓ : ℤ_[ℓ])]
  exact hspec.2 q

/-- **Topological cocycle Nakayama theorem for `PadicTateTwist` in degree `2`**: for every
topological group `G`, continuous character `χ : G →ₜ* ℤ_[ℓ]ˣ`, and weight `r : ℤ`, if the mod-`ℓ`
cohomology `H2 G (ModPowTateTwist χ r 1)` is finite, then `H2 G (PadicTateTwist χ r)` is a
finitely generated `ℤ_[ℓ]`-module (`Module.Finite ℤ_[ℓ]`). -/
theorem moduleFinite_h2_of_finite_mod (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin : Finite (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r 1))) :
    Module.Finite ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)) := by
  let imgSub : AddSubgroup (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r 1)) :=
    (cohomModProj χ r 1).range
  have hfin_img : Finite imgSub := Subtype.finite
  cases nonempty_fintype imgSub
  let m : ℕ := Fintype.card imgSub
  let eFin : Fin m ≃ imgSub := (Fintype.equivFin imgSub).symm
  have hex_lift : ∀ i : Fin m, ∃ z : ContCohomology.Z2 G (PadicTateTwist χ r),
      cohomModProj χ r 1 (z : ContCohomology.H2 G (PadicTateTwist χ r)) = (eFin i).1 := by
    intro i
    obtain ⟨c, hc⟩ := (eFin i).2
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact ⟨z, hc⟩
  choose zGen hzGen using hex_lift
  have hsurj : ∀ w : ContCohomology.Z2 G (PadicTateTwist χ r),
      ∃ j : Fin m,
        cohomModProj χ r 1 (w : ContCohomology.H2 G (PadicTateTwist χ r)) =
          cohomModProj χ r 1 (zGen j : ContCohomology.H2 G (PadicTateTwist χ r)) := by
    intro w
    let imgW : imgSub := ⟨cohomModProj χ r 1 w, ⟨w, rfl⟩⟩
    refine ⟨eFin.symm imgW, ?_⟩
    rw [hzGen (eFin.symm imgW), eFin.apply_symm_apply]
  refine ⟨Submodule.fg_def.mpr
    ⟨Set.range fun i : Fin m ↦ (zGen i : ContCohomology.H2 G (PadicTateTwist χ r)),
      Set.finite_range _, eq_top_iff.mpr fun c _ ↦ ?_⟩⟩
  induction c using QuotientAddGroup.induction_on with
  | H z₀ =>
    let wSeq : ℕ → ContCohomology.Z2 G (PadicTateTwist χ r) :=
      Nat.rec z₀ fun _ wk ↦ (chooseTelescopingStep χ r zGen hsurj wk).2.2
    let coeffSeq : ℕ → Fin m → ℤ_[ℓ] :=
      fun k i ↦ (chooseTelescopingStep χ r zGen hsurj (wSeq k)).1 i
    let fSeq : ℕ → G → ℤ_[ℓ] :=
      fun k g ↦ ((chooseTelescopingStep χ r zGen hsurj (wSeq k)).2.1 g).val
    have hfSeq_cont : ∀ k : ℕ, Continuous (fSeq k) := fun k ↦
      continuous_induced_dom.comp (chooseTelescopingStep_spec χ r zGen hsurj (wSeq k)).1
    let aCoeff : Fin m → ℤ_[ℓ] := padicSeriesSum (G := G) coeffSeq
    let F : G → PadicTateTwist χ r := fun g ↦ ⟨padicSeriesSum (G := G) fSeq g⟩
    have hF_cont : Continuous F :=
      continuous_induced_rng.mpr (continuous_padicSeriesSum (G := G) fSeq hfSeq_cont)
    have hsum_val : ∀ (u : Fin m → ℤ_[ℓ]) (q : G × G),
        (∑ i : Fin m, u i • (zGen i).1 q).val = ∑ i : Fin m, u i * ((zGen i).1 q).val := fun u q ↦
      map_sum (⟨⟨PadicTateTwist.val, rfl⟩, fun _ _ ↦ rfl⟩ : PadicTateTwist χ r →+ ℤ_[ℓ]) _ _
    have hd1_val : ∀ (fn : G → PadicTateTwist χ r) (q : G × G),
        (ContCohomology.d1 G (PadicTateTwist χ r) fn q).val =
          ((χ q.1 ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (fn q.2).val - (fn (q.1 * q.2)).val + (fn q.1).val := by
      intro fn q
      rw [← Prod.mk.eta (p := q), ContCohomology.d1_apply]
      rfl
    have htel : ∀ (N : ℕ) (q : G × G),
        z₀.1 q -
            ∑ i : Fin m,
              (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * coeffSeq k i) • (zGen i).1 q -
            ContCohomology.d1 G (PadicTateTwist χ r)
              (fun g ↦ (⟨∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * fSeq k g⟩ :
                PadicTateTwist χ r)) q =
          ((ℓ : ℤ_[ℓ]) ^ N) • (wSeq N).1 q := by
      intro N
      induction N with
      | zero =>
        intro q
        apply PadicTateTwist.ext
        rw [PadicTateTwist.val_sub, PadicTateTwist.val_sub, hsum_val, hd1_val,
          val_padicInt_smul_twist]
        simp [wSeq]
      | succ N ih =>
        intro q
        have hstep := (chooseTelescopingStep_spec χ r zGen hsurj (wSeq N)).2 q
        have h1 := ih q
        apply PadicTateTwist.ext
        have hv1 := congrArg PadicTateTwist.val h1
        have hv2 := congrArg PadicTateTwist.val hstep
        rw [PadicTateTwist.val_sub, PadicTateTwist.val_sub, hsum_val, hd1_val,
          val_padicInt_smul_twist] at hv1 hv2 ⊢
        simp only [Finset.sum_range_succ]
        have hw_next : wSeq (N + 1) = (chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.2 := rfl
        have hf_cur : ∀ g : G, fSeq N g =
            ((chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.1 g).val := fun _ ↦ rfl
        have hc_cur : ∀ i : Fin m, coeffSeq N i =
            (chooseTelescopingStep χ r zGen hsurj (wSeq N)).1 i := fun _ ↦ rfl
        rw [hw_next]
        have hlin : (z₀.1 q).val -
            (∑ i : Fin m, (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * coeffSeq k i +
                (ℓ : ℤ_[ℓ]) ^ N * coeffSeq N i) * ((zGen i).1 q).val) -
            (((χ q.1 ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
                (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * fSeq k q.2 +
                  (ℓ : ℤ_[ℓ]) ^ N * fSeq N q.2) -
              (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * fSeq k (q.1 * q.2) +
                (ℓ : ℤ_[ℓ]) ^ N * fSeq N (q.1 * q.2)) +
              (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * fSeq k q.1 +
                (ℓ : ℤ_[ℓ]) ^ N * fSeq N q.1)) =
            ((z₀.1 q).val -
              (∑ i : Fin m, (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * coeffSeq k i) *
                ((zGen i).1 q).val) -
              (((χ q.1 ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
                  (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * fSeq k q.2) -
                (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * fSeq k (q.1 * q.2)) +
                (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * fSeq k q.1))) -
            (ℓ : ℤ_[ℓ]) ^ N *
              ((∑ i : Fin m, coeffSeq N i * ((zGen i).1 q).val) +
                (((χ q.1 ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * fSeq N q.2 -
                  fSeq N (q.1 * q.2) + fSeq N q.1)) := by
          have hsum_split :
              ∑ i : Fin m, (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * coeffSeq k i +
                (ℓ : ℤ_[ℓ]) ^ N * coeffSeq N i) * ((zGen i).1 q).val =
              ∑ i : Fin m, (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * coeffSeq k i) *
                ((zGen i).1 q).val +
              (ℓ : ℤ_[ℓ]) ^ N * ∑ i : Fin m, coeffSeq N i * ((zGen i).1 q).val := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [hsum_split]
          ring
        rw [hlin, hv1]
        simp only [hc_cur, hf_cur]
        calc (ℓ : ℤ_[ℓ]) ^ N * ((wSeq N).1 q).val -
            (ℓ : ℤ_[ℓ]) ^ N *
              ((∑ i : Fin m, (chooseTelescopingStep χ r zGen hsurj (wSeq N)).1 i *
                  ((zGen i).1 q).val) +
                (((χ q.1 ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
                    ((chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.1 q.2).val -
                  ((chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.1 (q.1 * q.2)).val +
                  ((chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.1 q.1).val))
            = (ℓ : ℤ_[ℓ]) ^ N *
                (((wSeq N).1 q).val -
                  (∑ i : Fin m, (chooseTelescopingStep χ r zGen hsurj (wSeq N)).1 i *
                    ((zGen i).1 q).val) -
                  (((χ q.1 ^ r : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
                      ((chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.1 q.2).val -
                    ((chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.1 (q.1 * q.2)).val +
                    ((chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.1 q.1).val)) := by ring
          _ = (ℓ : ℤ_[ℓ]) ^ N *
                ((ℓ : ℤ_[ℓ]) * ((chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.2.1 q).val) := by
                rw [hv2]
          _ = (ℓ : ℤ_[ℓ]) ^ (N + 1) *
                ((chooseTelescopingStep χ r zGen hsurj (wSeq N)).2.2.1 q).val := by
                rw [pow_succ, mul_assoc]
    have hlim_eq : ∀ q : G × G,
        z₀.1 q - ∑ i : Fin m, aCoeff i • (zGen i).1 q =
          ContCohomology.d1 G (PadicTateTwist χ r) F q := by
      intro q
      apply PadicTateTwist.ext
      apply PadicInt.ext_of_toZModPow.mp
      intro N
      have ht := congrArg (fun x : PadicTateTwist χ r ↦ x.val.toZModPow N) (htel N q)
      have hrhs : (((ℓ : ℤ_[ℓ]) ^ N) • (wSeq N).1 q).val.toZModPow N = 0 := by
        rw [val_padicInt_smul_twist, map_mul, toZModPow_pow_ell_eq_zero N, zero_mul]
      rw [hrhs, PadicTateTwist.val_sub, PadicTateTwist.val_sub, hsum_val, hd1_val,
        map_sub, map_sub, map_sum, map_add, map_sub, map_mul] at ht
      simp only [map_mul] at ht
      rw [PadicTateTwist.val_sub, hsum_val, hd1_val, map_sub, map_sum, map_add, map_sub, map_mul]
      simp only [map_mul]
      have ha_mod : ∀ i : Fin m,
          (aCoeff i).toZModPow N =
            (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * coeffSeq k i).toZModPow N :=
        fun i ↦ toZModPow_padicSeriesSum (G := G) coeffSeq i N
      have hF_mod : ∀ g : G,
          (F g).val.toZModPow N =
            (∑ k ∈ Finset.range N, (ℓ : ℤ_[ℓ]) ^ k * fSeq k g).toZModPow N :=
        fun g ↦ toZModPow_padicSeriesSum (G := G) fSeq g N
      simp only [ha_mod, hF_mod]
      exact sub_eq_zero.mp ht
    have hclass_eq : (z₀ : ContCohomology.H2 G (PadicTateTwist χ r)) =
        ∑ i : Fin m, aCoeff i • (zGen i : ContCohomology.H2 G (PadicTateTwist χ r)) := by
      rw [← sub_eq_zero]
      let qHom := QuotientAddGroup.mk'
        ((ContCohomology.B2 G (PadicTateTwist χ r)).addSubgroupOf
          (ContCohomology.Z2 G (PadicTateTwist χ r)))
      have hsum_mk : ∑ i : Fin m, aCoeff i • (zGen i : ContCohomology.H2 G (PadicTateTwist χ r)) =
          qHom (∑ i : Fin m, smulCocycle2 χ r (aCoeff i) (zGen i)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦
          (padicTateTwistH2_smul_mk_eq χ r (aCoeff i) (zGen i)).trans
            (QuotientAddGroup.mk'_apply _ _).symm
      have hz₀_mk : (z₀ : ContCohomology.H2 G (PadicTateTwist χ r)) = qHom z₀ :=
        (QuotientAddGroup.mk'_apply _ z₀).symm
      rw [hsum_mk, hz₀_mk, ← map_sub, QuotientAddGroup.mk'_apply, ContCohomology.H2pi_eq_zero_iff,
        ContCohomology.mem_B2_iff]
      refine ⟨F, hF_cont, funext fun q ↦ ?_⟩
      symm
      have hc_sum :
          ((∑ i : Fin m, smulCocycle2 χ r (aCoeff i) (zGen i) :
              ContCohomology.Z2 G (PadicTateTwist χ r)).1 q) =
            ∑ i : Fin m, aCoeff i • (zGen i).1 q := by
        rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ smulCocycle2_apply χ r (aCoeff i) (zGen i) q
      change z₀.1 q - ((∑ i : Fin m, smulCocycle2 χ r (aCoeff i) (zGen i) :
        ContCohomology.Z2 G (PadicTateTwist χ r)).1 q) =
        ContCohomology.d1 G (PadicTateTwist χ r) F q
      rw [hc_sum]
      exact hlim_eq q
    rw [hclass_eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (aCoeff i) (Submodule.subset_span ⟨i, rfl⟩)

private lemma eq_bot_of_fg_of_le_span_ell_smul {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (N : Submodule ℤ_[ℓ] M) (hfg : N.FG) (hle : N ≤ Ideal.span {(ℓ : ℤ_[ℓ])} • N) :
    N = ⊥ := by
  obtain ⟨r, hr_mem, hr_kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {(ℓ : ℤ_[ℓ])}) N hfg hle
  have hmax : r - 1 ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
    rwa [PadicInt.maximalIdeal_eq_span_p]
  have hu : IsUnit r := by
    by_contra hnu
    have hr_max : r ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] :=
      not_not.mp (IsLocalRing.notMem_maximalIdeal.mp.mt hnu)
    have hone_mem : (1 : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      have h1 : (1 : ℤ_[ℓ]) = r - (r - 1) := by ring
      rw [h1]
      exact (IsLocalRing.maximalIdeal ℤ_[ℓ]).sub_mem hr_max hmax
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsMaximal.ne_top inferInstance) hone_mem
  rw [eq_bot_iff]
  intro x hx
  exact hu.smul_eq_zero.mp (hr_kill x hx)

/-- If mod-`ℓ` cohomology `H2 G (ModPowTateTwist χ r 1)` is a subsingleton, then integral `ℓ`-adic
cohomology `H2 G (PadicTateTwist χ r)` is a subsingleton. -/
theorem subsingleton_h2_of_modPrime (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hsub : Subsingleton (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r 1))) :
    Subsingleton (ContCohomology.H2 G (PadicTateTwist χ r)) := by
  have hfin : Module.Finite ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)) :=
    moduleFinite_h2_of_finite_mod χ r Finite.of_subsingleton
  have htop_le : (⊤ : Submodule ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r))) ≤
      Ideal.span {(ℓ : ℤ_[ℓ])} • ⊤ := by
    intro c _
    have hker : c ∈ (cohomModProj χ r 1).ker :=
      AddMonoidHom.mem_ker.mpr (Subsingleton.elim _ 0)
    obtain ⟨d, rfl⟩ := (mem_ker_cohomModProj_iff χ r 1 c).mp hker
    rw [pow_one]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (ℓ : ℤ_[ℓ])) Submodule.mem_top
  have hbot : (⊤ : Submodule ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r))) = ⊥ :=
    eq_bot_of_fg_of_le_span_ell_smul ⊤ (IsNoetherian.noetherian ⊤) htop_le
  refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩
  exact (Submodule.eq_bot_iff _).mp hbot (x - y) Submodule.mem_top

private lemma exact_explicitCoeff2_of_discreteShortExact {A : Type v} {B : Type v} {C : Type v}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C]
    (ι : A →+[G] B) (π : B →+[G] C)
    (hι_inj : Function.Injective ι)
    (hex : Function.Exact ι π)
    (hπ_surj : Function.Surjective π) :
    Function.Exact
      (ContCohomology.explicitCoeff2 G A ι continuous_of_discreteTopology)
      (ContCohomology.explicitCoeff2 G B π continuous_of_discreteTopology) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H b =>
    constructor
    · intro hb0
      rw [ContCohomology.explicitCoeff2_mk, ContCohomology.H2pi_eq_zero_iff,
        ContCohomology.mem_B2_iff] at hb0
      obtain ⟨cbar, hcbar_cont, hcbar_d1⟩ := hb0
      let sec : C → B := Function.surjInv hπ_surj
      let cLift : G → B := sec ∘ cbar
      have hcLift_cont : Continuous cLift :=
        (continuous_of_discreteTopology (f := sec)).comp hcbar_cont
      have hπ_cLift : ∀ g : G, π (cLift g) = cbar g :=
        fun g ↦ Function.surjInv_eq hπ_surj (cbar g)
      let b' : G × G → B := b.1 - ContCohomology.d1 G B cLift
      have hb'_cont : Continuous b' := by
        have hb_cont : Continuous b.1 := (ContCohomology.mem_Z2_iff.mp b.2).1
        have hd1_cont : Continuous (ContCohomology.d1 G B cLift) :=
          ContCohomology.mem_C2_iff.mp
            (ContCohomology.B2_le_C2 G B (ContCohomology.mem_B2_iff.mpr ⟨cLift, hcLift_cont, rfl⟩))
        exact hb_cont.sub hd1_cont
      have hb'_ker : ∀ q : G × G, π (b' q) = 0 := fun q ↦ by
        have h1 : ContCohomology.d1 G C cbar (q.1, q.2) = π (b.1 (q.1, q.2)) :=
          (congrFun hcbar_d1 (q.1, q.2)).trans
            (ContCohomology.cocyclesMap2_apply _ _ _ _ _ _ _ _ b q.1 q.2)
        have hd1_π : π (ContCohomology.d1 G B cLift q) = ContCohomology.d1 G C cbar q := by
          rw [← Prod.mk.eta (p := q), ContCohomology.d1_apply, ContCohomology.d1_apply,
            map_add, map_sub, map_smul, hπ_cLift, hπ_cLift, hπ_cLift]
        change π (b.1 q - ContCohomology.d1 G B cLift q) = 0
        rw [map_sub, hd1_π, ← Prod.mk.eta (p := q), h1]
        exact sub_self _
      have hex_a : ∀ q : G × G, ∃ a : A, ι a = b' q := fun q ↦ (hex (b' q)).mp (hb'_ker q)
      choose aFun haFun using hex_a
      have ha_cont : Continuous aFun := by
        refine continuous_def.mpr fun s _ ↦ ?_
        have hpre : aFun ⁻¹' s = b' ⁻¹' (ι '' s) := by
          have heq : ι ∘ aFun = b' := funext haFun
          rw [← heq, Set.preimage_comp, Set.preimage_image_eq s hι_inj]
        rw [hpre]
        exact (isOpen_discrete (ι '' s)).preimage hb'_cont
      have ha_d2 : ContCohomology.d2 G A aFun = 0 := by
        funext q
        apply hι_inj
        rw [Pi.zero_apply, map_zero]
        have hb'_d2 : ContCohomology.d2 G B b' q = 0 := by
          have hb_d2 : ContCohomology.d2 G B b.1 = 0 :=
            ContCohomology.d2_apply_eq_zero_iff.mpr (ContCohomology.mem_Z2_iff.mp b.2).2
          have hsub_d2 : ContCohomology.d2 G B b' =
              ContCohomology.d2 G B b.1 - ContCohomology.d2 G B (ContCohomology.d1 G B cLift) :=
            map_sub (ContCohomology.d2 G B) b.1 (ContCohomology.d1 G B cLift)
          rw [hsub_d2, hb_d2, ContCohomology.d2_comp_d1_apply, sub_zero, Pi.zero_apply]
        have hmap_d2 : ι (ContCohomology.d2 G A aFun q) = ContCohomology.d2 G B b' q := by
          rw [ContCohomology.d2_apply, ContCohomology.d2_apply, map_sub, map_add, map_sub,
            map_smul, haFun, haFun, haFun, haFun]
        rw [hmap_d2, hb'_d2]
      let aCoc : ContCohomology.Z2 G A :=
        ⟨aFun, ContCohomology.mem_Z2_iff.mpr
          ⟨ha_cont, ContCohomology.d2_apply_eq_zero_iff.mp ha_d2⟩⟩
      refine ⟨(aCoc : ContCohomology.H2 G A), ?_⟩
      rw [ContCohomology.explicitCoeff2_mk, ContCohomology.H2pi_eq_iff, ContCohomology.mem_B2_iff]
      refine ⟨-cLift, hcLift_cont.neg, funext fun q ↦ ?_⟩
      have hq := haFun q
      have hc_apply :
          ((ContCohomology.cocyclesMap2 G A G B (ContinuousMonoidHom.id G) ι
            continuous_of_discreteTopology (fun g m ↦ ι.map_smul g m) aCoc : G × G → B) q) =
            ι (aFun q) :=
        ContCohomology.cocyclesMap2_apply _ _ _ _ _ _ _ _ aCoc q.1 q.2
      change ContCohomology.d1 G B (-cLift) q =
        ((ContCohomology.cocyclesMap2 G A G B (ContinuousMonoidHom.id G) ι
          continuous_of_discreteTopology (fun g m ↦ ι.map_smul g m) aCoc : G × G → B) q) - b.1 q
      rw [hc_apply, map_neg, Pi.neg_apply, hq]
      change -(ContCohomology.d1 G B cLift q) = b.1 q - ContCohomology.d1 G B cLift q - b.1 q
      abel
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using QuotientAddGroup.induction_on with
      | H a =>
        rw [ContCohomology.explicitCoeff2_mk, ContCohomology.explicitCoeff2_mk,
          ← QuotientAddGroup.mk_zero]
        exact congrArg (fun z : ContCohomology.Z2 G C ↦ (z : ContCohomology.H2 G C))
          (Subtype.ext (funext fun ⟨g, h⟩ ↦
            (ContCohomology.cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g h).trans
              ((congrArg π (ContCohomology.cocyclesMap2_apply _ _ _ _ _ _ _ _ a g h)).trans
                ((hex (ι (a.1 (g, h)))).mpr ⟨a.1 (g, h), rfl⟩))))

private lemma finite_of_addSubgroup_and_quotient {H : Type*} [AddCommGroup H]
    (K : AddSubgroup H) [Finite K] [Finite (H ⧸ K)] : Finite H := by
  apply Nat.finite_of_card_ne_zero
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

/-- **Bockstein induction on degree-`2` mod-`ℓ^n` cohomology**: if mod-`ℓ` cohomology
`H2 G (ModPowTateTwist χ r 1)` is finite, then `H2 G (ModPowTateTwist χ r n)` is finite for every
level `n : ℕ`. -/
theorem finite_h2_modPow_of_modPrime (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin₁ : Finite (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r 1))) (n : ℕ) :
    Finite (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r n)) := by
  induction n with
  | zero =>
    infer_instance
  | succ n ih =>
    let S := CyclotomicTwist.bocksteinShortExact χ r 1 n
    let ιH : CyclotomicTwist.ModPowTateTwist χ r 1 →+[G]
        CyclotomicTwist.ModPowTateTwist χ r (n + 1) :=
      { S.incl with map_smul' := S.incl_equivariant }
    let πH : CyclotomicTwist.ModPowTateTwist χ r (n + 1) →+[G]
        CyclotomicTwist.ModPowTateTwist χ r n :=
      { S.proj with map_smul' := S.proj_equivariant }
    let fIncl := ContCohomology.explicitCoeff2 G _ ιH continuous_of_discreteTopology
    let fProj := ContCohomology.explicitCoeff2 G _ πH continuous_of_discreteTopology
    have hex : Function.Exact fIncl fProj :=
      exact_explicitCoeff2_of_discreteShortExact ιH πH
        S.incl_injective S.exact S.proj_surjective
    have hker_eq : fProj.ker = fIncl.range := AddMonoidHom.exact_iff.mp hex
    have hfin_ker : Finite fProj.ker := by
      rw [hker_eq]
      exact Finite.of_surjective fIncl.rangeRestrict fIncl.rangeRestrict_surjective
    have hfin_quot : Finite
        (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r (n + 1)) ⧸ fProj.ker) :=
      Finite.of_injective (QuotientAddGroup.kerLift fProj)
        (QuotientAddGroup.kerLift_injective fProj)
    exact finite_of_addSubgroup_and_quotient fProj.ker

/-- **Integral `H2` finiteness equivalence on the mod-`ℓ^n` projection images**: when mod-`ℓ`
cohomology `H2 G (ModPowTateTwist χ r 1)` is finite, integral cohomology `H2 G (PadicTateTwist χ r)`
is finite if and only if the cardinalities of `(cohomModProj χ r n).range` are uniformly bounded
across all `n : ℕ`. -/
theorem finite_h2_padic_iff_bdd_proj (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin₁ : Finite (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r 1))) :
    Finite (ContCohomology.H2 G (PadicTateTwist χ r)) ↔
      ∃ C : ℕ, ∀ n : ℕ, Nat.card (cohomModProj χ r n).range ≤ C := by
  constructor
  · intro hfin
    refine ⟨Nat.card (ContCohomology.H2 G (PadicTateTwist χ r)), fun n ↦ ?_⟩
    exact Nat.card_le_card_of_surjective (cohomModProj χ r n).rangeRestrict
      (cohomModProj χ r n).rangeRestrict_surjective
  · rintro ⟨C, hC⟩
    have hfg : Module.Finite ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)) :=
      moduleFinite_h2_of_finite_mod χ r hfin₁
    rw [SouleChern.Finiteness.finite_iff_exists_pow_smul_top_eq_bot (ℓ := ℓ)]
    by_contra hnot
    push Not at hnot
    have hgrow : ∀ n : ℕ, ℓ ^ n ≤
        Nat.card (ContCohomology.H2 G (PadicTateTwist χ r) ⧸
          (((ℓ : ℤ_[ℓ]) ^ n) •
            (⊤ : Submodule ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r))))) := by
      intro n
      induction n with
      | zero =>
        simp
      | succ n ih =>
        have hne_eq : (((ℓ : ℤ_[ℓ]) ^ (n + 1)) •
            (⊤ : Submodule ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)))) ≠
            (((ℓ : ℤ_[ℓ]) ^ n) • ⊤) := by
          intro heq
          let Nsub : Submodule ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)) :=
            ((ℓ : ℤ_[ℓ]) ^ n) • ⊤
          have hN_le : Nsub ≤ Ideal.span {(ℓ : ℤ_[ℓ])} • Nsub := by
            intro z hz
            dsimp only [Nsub] at hz
            rw [← heq, Submodule.mem_smul_pointwise_iff_exists] at hz
            rcases hz with ⟨x, _, rfl⟩
            change ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • x ∈ Ideal.span {(ℓ : ℤ_[ℓ])} • Nsub
            rw [pow_succ', mul_smul]
            have hx_mem : ((ℓ : ℤ_[ℓ]) ^ n) • x ∈ Nsub := by
              rw [Submodule.mem_smul_pointwise_iff_exists]
              exact ⟨x, Submodule.mem_top, rfl⟩
            exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (ℓ : ℤ_[ℓ])) hx_mem
          have hN_bot : Nsub = ⊥ :=
            eq_bot_of_fg_of_le_span_ell_smul Nsub (IsNoetherian.noetherian Nsub) hN_le
          exact hnot n hN_bot
        let S₁ : Submodule ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)) :=
          ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • ⊤
        let S₀ : Submodule ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)) :=
          ((ℓ : ℤ_[ℓ]) ^ n) • ⊤
        have hle : S₁ ≤ S₀ := by
          intro z hz
          rw [Submodule.mem_smul_pointwise_iff_exists] at hz
          rcases hz with ⟨x, _, rfl⟩
          change ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • x ∈ S₀
          rw [pow_succ, mul_smul, Submodule.mem_smul_pointwise_iff_exists]
          exact ⟨(ℓ : ℤ_[ℓ]) • x, Submodule.mem_top, rfl⟩
        have hfq₁ : Finite (ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₁) :=
          SouleChern.Finiteness.finite_quotSMulTop_padicPow (ℓ := ℓ)
            (M := ContCohomology.H2 G (PadicTateTwist χ r)) n.succ
        let mapQ : (ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₁) →ₗ[ℤ_[ℓ]]
            (ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₀) :=
          Submodule.factor hle
        have hsurjQ : Function.Surjective mapQ := Submodule.factor_surjective hle
        have hkerQ_nontriv : Nontrivial (LinearMap.ker mapQ) := by
          rw [nontrivial_iff]
          refine ⟨0, ?_⟩
          have hnot_le : ¬ S₀ ≤ S₁ := fun h01 ↦ hne_eq (le_antisymm hle h01)
          obtain ⟨x, hx0, hx1⟩ := Set.not_subset.mp hnot_le
          refine ⟨⟨Submodule.Quotient.mk x, ?_⟩, fun heq ↦ hx1 ?_⟩
          · change Submodule.Quotient.mk x = (0 : ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₀)
            exact (Submodule.Quotient.mk_eq_zero S₀).mpr hx0
          · have hmk0 : (Submodule.Quotient.mk x :
                ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₁) = 0 :=
              congrArg Subtype.val heq.symm
            exact (Submodule.Quotient.mk_eq_zero S₁).mp hmk0
        have hkerQ_ell : ∀ v : LinearMap.ker mapQ, ℓ • v = 0 := by
          rintro ⟨q, hq⟩
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S₁ q
          have hx0 : x ∈ S₀ := (Submodule.Quotient.mk_eq_zero S₀).mp hq
          rw [Submodule.mem_smul_pointwise_iff_exists] at hx0
          rcases hx0 with ⟨y, _, rfl⟩
          apply Subtype.ext
          change Submodule.Quotient.mk (ℓ • (((ℓ : ℤ_[ℓ]) ^ n) • y)) =
            (0 : ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₁)
          rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], smul_smul, ← pow_succ', Submodule.Quotient.mk_eq_zero,
            Submodule.mem_smul_pointwise_iff_exists]
          exact ⟨y, Submodule.mem_top, rfl⟩
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : LinearMap.ker mapQ)
        have hord_ne1 : addOrderOf v₀ ≠ 1 := fun h1 ↦
          hv₀ (by rw [← one_nsmul v₀, ← h1, addOrderOf_nsmul_eq_zero])
        have hord : addOrderOf v₀ = ℓ :=
          ((hℓ.out.dvd_iff_eq hord_ne1).mp
            (addOrderOf_dvd_of_nsmul_eq_zero (hkerQ_ell v₀))).symm
        have hcard_ker : ℓ ≤ Nat.card (LinearMap.ker mapQ) := by
          have hdvd : addOrderOf v₀ ∣ Nat.card (LinearMap.ker mapQ) :=
            addOrderOf_dvd_natCard v₀
          rw [hord] at hdvd
          exact Nat.le_of_dvd Nat.card_pos hdvd
        have hmul_card : Nat.card (ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₁) =
            Nat.card (ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₀) *
              Nat.card (LinearMap.ker mapQ) := by
          have heq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
            (LinearMap.ker mapQ).toAddSubgroup
          have hquot_eq : Nat.card ((ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₁) ⧸
              (LinearMap.ker mapQ).toAddSubgroup) =
              Nat.card (ContCohomology.H2 G (PadicTateTwist χ r) ⧸ S₀) :=
            Nat.card_congr
              (QuotientAddGroup.quotientKerEquivOfSurjective mapQ.toAddMonoidHom hsurjQ).toEquiv
          rwa [hquot_eq] at heq
        rw [pow_succ', hmul_card, mul_comm ℓ]
        exact Nat.mul_le_mul ih hcard_ker
    let N₀ : ℕ := C + 1
    let Ksub : Submodule ℤ_[ℓ] (ContCohomology.H2 G (PadicTateTwist χ r)) :=
      ((ℓ : ℤ_[ℓ]) ^ N₀) • ⊤
    have hker_eq : Ksub.toAddSubgroup = (cohomModProj χ r N₀).ker := by
      ext c
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists,
        mem_ker_cohomModProj_iff]
      constructor
      · rintro ⟨d, _, rfl⟩
        exact ⟨d, rfl⟩
      · rintro ⟨d, rfl⟩
        exact ⟨d, Submodule.mem_top, rfl⟩
    let equivRange : (ContCohomology.H2 G (PadicTateTwist χ r) ⧸ Ksub.toAddSubgroup) ≃+
        (cohomModProj χ r N₀).range :=
      (QuotientAddGroup.quotientAddEquivOfEq hker_eq).trans
        (QuotientAddGroup.quotientKerEquivRange (cohomModProj χ r N₀))
    have hcard_le : Nat.card (ContCohomology.H2 G (PadicTateTwist χ r) ⧸ Ksub) ≤ C := by
      have heq_card : Nat.card (ContCohomology.H2 G (PadicTateTwist χ r) ⧸ Ksub) =
          Nat.card (cohomModProj χ r N₀).range :=
        Nat.card_congr equivRange.toEquiv
      exact heq_card.le.trans (hC N₀)
    have hlt : C < ℓ ^ N₀ :=
      (Nat.lt_succ_self C).trans_le (Nat.le_of_lt (Nat.lt_pow_self hℓ.out.one_lt))
    exact absurd ((hgrow N₀).trans hcard_le) (not_le_of_gt hlt)

/-- Finiteness of `H2 G (PadicTateTwist χ r)` from mod-`ℓ` finiteness and a uniform cardinality
bound on `H2 G (ModPowTateTwist χ r n)` across all levels `n : ℕ`. -/
theorem finite_h2_padic_of_bdd_modPow (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (hfin₁ : Finite (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r 1)))
    (hbdd : ∃ C : ℕ, ∀ n : ℕ,
      Nat.card (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r n)) ≤ C) :
    Finite (ContCohomology.H2 G (PadicTateTwist χ r)) := by
  obtain ⟨C, hC⟩ := hbdd
  refine (finite_h2_padic_iff_bdd_proj χ r hfin₁).mpr ⟨C, fun n ↦ ?_⟩
  have hfin_n : Finite (ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r n)) :=
    finite_h2_modPow_of_modPrime χ r hfin₁ n
  exact (Nat.card_le_card_of_injective (cohomModProj χ r n).range.subtype
    Subtype.val_injective).trans (hC n)

/-! ### 3. Coprime-Index Restriction Injectivity and Ground $\hat{\mathbb{Z}}$ Vanishing -/

/-- **Coprime-index restriction injectivity on mod-`ℓ^n` degree-`2` cohomology**: for any open
finite-index subgroup `U ≤ G` with `Nat.Coprime U.index ℓ`, restriction
`explicitRes2 : H2 G (ModPowTateTwist χ r n) →+ H2 U (ModPowTateTwist χ r n)` is injective. -/
theorem injective_res2_modPow_coprime (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) (n : ℕ)
    (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G)) (hcop : Nat.Coprime U.index ℓ) :
    Function.Injective
      (ContCohomology.explicitRes2 G (CyclotomicTwist.ModPowTateTwist χ r n) U) := by
  intro x y hxy
  have hcor := congrArg
    (ContCohomology.explicitCor2 G (CyclotomicTwist.ModPowTateTwist χ r n) U hU) hxy
  rw [ContCohomology.explicitCor2_comp_res2, ContCohomology.explicitCor2_comp_res2] at hcor
  have hexp : ∀ z : ContCohomology.H2 G (CyclotomicTwist.ModPowTateTwist χ r n),
      (ℓ ^ n) • z = 0 := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H c =>
      rw [← QuotientAddGroup.mk_nsmul]
      have hc0 : (ℓ ^ n) • c = 0 := by
        refine Subtype.ext (funext fun q ↦ CyclotomicTwist.ModPowTateTwist.ext ?_)
        change ℓ ^ n • (c.1 q).val = 0
        rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
      rw [hc0, QuotientAddGroup.mk_zero]
  exact (TauCeti.nsmul_right_bijective_of_coprime hexp (hcop.pow_right n)).1 hcor

/-- **Coprime-index restriction injectivity on integral `ℓ`-adic degree-`2` cohomology**: for any
open finite-index subgroup `U ≤ G` with `Nat.Coprime U.index ℓ`, restriction
`explicitRes2 : H2 G (PadicTateTwist χ r) →+ H2 U (PadicTateTwist χ r)` is injective. -/
theorem injective_res2_padic_coprime (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ)
    (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G)) (hcop : Nat.Coprime U.index ℓ) :
    Function.Injective (ContCohomology.explicitRes2 G (PadicTateTwist χ r) U) := by
  intro x y hxy
  have hcor := congrArg (ContCohomology.explicitCor2 G (PadicTateTwist χ r) U hU) hxy
  rw [ContCohomology.explicitCor2_comp_res2, ContCohomology.explicitCor2_comp_res2] at hcor
  have hu : IsUnit (U.index : ℤ_[ℓ]) := by
    by_contra hnu
    have hmem : (U.index : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] :=
      not_not.mp (IsLocalRing.notMem_maximalIdeal.mp.mt hnu)
    rw [PadicInt.maximalIdeal_eq_span_p] at hmem
    have hmem1 : (U.index : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 1} := by
      rwa [pow_one]
    rw [← PadicInt.ker_toZModPow 1, RingHom.mem_ker, map_natCast] at hmem1
    have hdvd : ℓ ∣ U.index := by
      have hdvd1 : ℓ ^ 1 ∣ U.index := (ZMod.natCast_eq_zero_iff U.index (ℓ ^ 1)).mp hmem1
      rwa [pow_one] at hdvd1
    exact hℓ.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl ℓ))
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← Nat.cast_smul_eq_nsmul ℤ_[ℓ]] at hcor
  have hsub : (U.index : ℤ_[ℓ]) • (x - y) = 0 := by
    rw [smul_sub (U.index : ℤ_[ℓ]) x y, sub_eq_zero]
    exact hcor
  exact sub_eq_zero.mp (hu.smul_eq_zero.mp hsub)

end CohomologyNakayama

/-- **Unconditional ground vanishing over profinite integers $\hat{\mathbb{Z}}$**: for every prime
$\ell$, continuous character $\chi : \hat{\mathbb{Z}} \to_{\mathrm{t}*} \mathbb{Z}_\ell^\times$, and
integer twist $r \in \mathbb{Z}$, degree-$2$ continuous cohomology
`H2 zHat (PadicTateTwist χ r)` is a subsingleton. -/
theorem subsingleton_h2_zHat_padicTwist (ℓ : ℕ) [Fact ℓ.Prime]
    (χ : TauCeti.zHat.{u} →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Subsingleton (ContCohomology.H2 TauCeti.zHat.{u} (PadicTateTwist χ r)) :=
  subsingleton_h2_of_modPrime χ r inferInstance

end PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.PadicSecondNakayama
