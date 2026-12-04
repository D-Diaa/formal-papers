/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.HidaCongruenceIdeal
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AlgebraicModularForms
public import PaperLib.NumberTheory.Automorphic.PicardPelShimura.BellaicheConstTerm
public import PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence.BernoulliLValues
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra
public import PaperLib.NumberTheory.Iwasawa.CongruenceIdeal.CuspidalCongruenceDepth

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Unitary $U(3)$ Eisenstein Congruence Ideal Lower Bounds via Constant Terms and Petersson Pairings

Unconditional textbook lower bounds on the cuspidal Eisenstein congruence module
$\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}$ of unitary algebraic modular forms, proved under
standard Lean axioms by combining both the Klingen/Borel constant-term subtraction mechanism and
the definite unitary Petersson/bilinear orthogonal congruence mechanism.

Building directly on `BernoulliLValues`, `CuspidalCongruenceDepth`, `BellaicheConstTerm`,
`HidaCongruenceIdeal`, `UnitaryHeckeAlgebra`, and `DefiniteUnitaryBaseChange.AlgebraicModularForms`,
this module provides:

1. **Commutative cuspidal Hecke ring & exact quotient identification**: wraps
   `Congruence.cuspidalHeckeAlgebra` into a commutative $\Lambda$-algebra `CuspidalHeckeRing`
   acting faithfully on `cuspidalSubmodule ct`, establishes the canonical $\Lambda$-algebra
   isomorphisms
   $$\Lambda / \eta_{\mathrm{Eis}} \xrightarrow{\sim} \mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}},
     \qquad
     \Lambda / (J + \eta_{\mathrm{Eis}}) \xrightarrow{\sim}
       \mathbb{T}_{\mathrm{cusp}} / (J \mathbb{T}_{\mathrm{cusp}} + I_{\mathrm{Eis}}),$$
   and bridges to `CongruenceIdeal.hidaCongruenceIdeal` and `UnitaryHeckeAlgebra.CongruenceModule`.
2. **Mechanism A (Klingen / Borel constant-term lower bound)**: over any discrete valuation ring
   $\mathcal{O}$, whenever an Eisenstein eigenform $E$ has constant term $L_{\mathrm{val}} \cdot
   b_0$ and a unit interior functional value, proves
   $$v_{\mathcal{O}}(L_{\mathrm{val}}) \le
       \mathrm{length}_{\mathcal{O}}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}),$$
   exact non-triviality and length $m$ of
   $\mathbb{T}_{\mathrm{cusp}} / (\varpi^m, I_{\mathrm{Eis}})$
   for all $1 \le m \le v_{\mathcal{O}}(L_{\mathrm{val}})$, specialization to genuine
   $\ell$-adic Dirichlet $L$-values $v_\ell(L(1 - k, \chi))$ over $\mathbb{Z}_\ell$, and a direct
   comparison with `PicardPelShimura.length_congruence_quotient_of_constTerm`.
3. **Mechanism B (Bilinear orthogonal & definite unitary Petersson lower bound)**: on any integral
   $\mathcal{O}$-lattice equipped with a bilinear pairing $B$ and an Eisenstein or endoscopic
   $U(2) \times U(1)$ eigenclass $E$ whose orthogonal complement $E^\perp = \ker(B(E, -))$ is
   preserved by commuting Hecke operators satisfying $B(E, T_i x) = \lambda_{\mathrm{Eis}}(i)
   B(E, x)$, proves unconditionally that
   $$v_{\mathcal{O}}(B(E, E)) \le
       \mathrm{length}_{\mathcal{O}}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}).$$
   Specializing to definite unitary `AlgModFormSpace I Γ (fun _ ↦ 1)` with scaled integral
   Petersson pairing matching `M * peterssonInner I Γ`, proves
   $$v_\ell(\mathrm{mass}(I, \Gamma)) \le
       \mathrm{length}_{\mathbb{Z}_\ell}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$$
   and deduces $v_\ell(L(1 - k, \chi)) \le
   \mathrm{length}_{\mathbb{Z}_\ell}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$ whenever
   the arithmetic mass matches $c \cdot L(1 - k, \chi)$ for an $\ell$-adic unit
   $c \in \mathbb{Q}^\times$.

## Main definitions

* `CuspidalHeckeRing`, `cuspidalHeckeRingGen`, `cuspidalEisensteinIdeal`,
  `cuspidalHeckeQuotEisensteinEquiv`, `cuspidalHeckeQuotModIdealEquiv`,
  `cuspidalHeckeQuotModElemEquiv`, `cuspidalHeckeModPowHom`.
* `eisensteinOrthogonalSubmodule`, `classSetMassRat`, `constAlgModForm`,
  `scaledPeterssonBilinear`, `integralHeckeCorrOp`.

## Main results

* `addVal_le_length_cuspidalHeckeQuot_of_constTerm`,
  `nontrivial_cuspidalHeckeQuot_pow_eisenstein`,
  `padicValLValue_le_length_cuspidalHeckeQuot`,
  `bellaiche_constTerm_length_le_cuspidalHeckeQuot`,
  `hidaCongruenceIdeal_le_eisensteinCongruenceIdeal`.
* `addVal_selfPairing_le_length_bilinearOrthogonalHeckeQuot`,
  `addVal_selfPairing_le_length_of_bilinearAdjoint`,
  `scaledPeterssonBilinear_eq_mul_peterssonInner`,
  `peterssonInner_constAlgModForm_eq_classSetMassRat`,
  `algModFormHeckeOp_isSymmetric_of_massBalanced`,
  `definiteAlgModForm_mass_le_length_cuspidalHeckeQuot`,
  `definiteAlgModForm_dirichletLValue_le_length_cuspidalHeckeQuot`.

## References

* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/BF01403065.
* J. Bellaïche and G. Chenevier, *Formes non tempérées pour $\mathrm{U}(3)$ et conjectures de
  Bloch--Kato*, Ann. Sci. École Norm. Sup. (4) **37** (2004), 611--662,
  doi:10.1016/j.ansens.2004.04.001.
* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France, 2009, Chapters 6--9.
* M.-L. Hsieh, *Eisenstein congruence on unitary groups and Iwasawa main conjectures for CM
  fields*, J. Amer. Math. Soc. **27** (2014), no. 3, 753--862,
  doi:10.1090/S0894-0347-2014-00786-4.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), no. 1, 1--277, doi:10.1007/s00222-013-0448-1.
-/

public noncomputable section

open scoped BigOperators
open PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

namespace PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence

/-! ### 1. Commutative Cuspidal Hecke Ring and Exact Quotient Identification -/

section CuspidalHeckeRingSection

variable {Λ : Type*} [CommRing Λ]
variable {M B : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup B] [Module Λ B]
variable {ct : M →ₗ[Λ] B} {ι : Type*} {T_op : ι → (M →ₗ[Λ] M)}

/-- Commutative cuspidal Hecke ring $\mathbb{T}_{\mathrm{cusp}}$ wrapping
`Congruence.cuspidalHeckeAlgebra ct T_op hpres` under pairwise commutativity `hcomm`. -/
@[ext]
structure CuspidalHeckeRing (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : Congruence.IsCuspidalPreserving ct T_op)
    (hcomm : Congruence.IsCommutingFamily T_op) where
  /-- Underlying operator in `Congruence.cuspidalHeckeAlgebra ct T_op hpres`. -/
  val : Congruence.cuspidalHeckeAlgebra ct T_op hpres

section CuspidalHeckeRingInstances

variable {hpres : Congruence.IsCuspidalPreserving ct T_op}
variable {hcomm : Congruence.IsCommutingFamily T_op}

instance instCommRingCuspidalHeckeRing :
    CommRing (CuspidalHeckeRing ct T_op hpres hcomm) :=
  let : Zero (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨⟨0⟩⟩
  let : One (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨⟨1⟩⟩
  let : Add (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
  let : Mul (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
  let : Neg (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨fun a ↦ ⟨-a.val⟩⟩
  let : Sub (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
  let : SMul ℕ (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
  let : SMul ℤ (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨fun z a ↦ ⟨z • a.val⟩⟩
  let : Pow (CuspidalHeckeRing ct T_op hpres hcomm) ℕ := ⟨fun a n ↦ ⟨a.val ^ n⟩⟩
  let : NatCast (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨fun n ↦ ⟨n⟩⟩
  let : IntCast (CuspidalHeckeRing ct T_op hpres hcomm) := ⟨fun z ↦ ⟨z⟩⟩
  { toRing := Function.Injective.ring CuspidalHeckeRing.val (fun _ _ ↦ CuspidalHeckeRing.ext)
      rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    mul_comm a b :=
      CuspidalHeckeRing.ext (Congruence.cuspidalHeckeAlgebra_mul_comm hpres hcomm a.val b.val) }

instance instAlgebraCuspidalHeckeRing :
    Algebra Λ (CuspidalHeckeRing ct T_op hpres hcomm) :=
  let f := algebraMap Λ (Congruence.cuspidalHeckeAlgebra ct T_op hpres)
  ({ toFun r := ⟨f r⟩
     map_one' := CuspidalHeckeRing.ext (map_one f)
     map_mul' r₁ r₂ := CuspidalHeckeRing.ext (map_mul f r₁ r₂)
     map_zero' := CuspidalHeckeRing.ext (map_zero f)
     map_add' r₁ r₂ := CuspidalHeckeRing.ext (map_add f r₁ r₂) } :
    Λ →+* CuspidalHeckeRing ct T_op hpres hcomm).toAlgebra

instance instModuleCuspidalHeckeRing :
    Module (CuspidalHeckeRing ct T_op hpres hcomm) (Congruence.cuspidalSubmodule ct) where
  smul t s := t.val.1 s
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero t := map_zero t.val.1
  smul_add t := map_add t.val.1
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance instIsScalarTowerCuspidalHeckeRing :
    IsScalarTower Λ (CuspidalHeckeRing ct T_op hpres hcomm) (Congruence.cuspidalSubmodule ct) :=
  ⟨fun r t s ↦ by
    change ((algebraMap Λ (Congruence.cuspidalHeckeAlgebra ct T_op hpres) r) * t.val).1 s =
      r • t.val.1 s
    simp [Algebra.algebraMap_eq_smul_one]⟩

instance instFaithfulSMulCuspidalHeckeRing :
    FaithfulSMul (CuspidalHeckeRing ct T_op hpres hcomm) (Congruence.cuspidalSubmodule ct) :=
  ⟨fun h ↦ CuspidalHeckeRing.ext (Subtype.ext (LinearMap.ext h))⟩

/-- Canonical `Λ`-algebra isomorphism identifying `CuspidalHeckeRing` with the underlying
subalgebra `Congruence.cuspidalHeckeAlgebra`. -/
def cuspidalHeckeRingEquivAlgebra :
    CuspidalHeckeRing ct T_op hpres hcomm ≃ₐ[Λ]
      Congruence.cuspidalHeckeAlgebra ct T_op hpres where
  toFun t := t.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The $i$-th Hecke generator $T_i|_S$ inside `CuspidalHeckeRing ct T_op hpres hcomm`. -/
def cuspidalHeckeRingGen (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : Congruence.IsCuspidalPreserving ct T_op)
    (hcomm : Congruence.IsCommutingFamily T_op) (i : ι) :
    CuspidalHeckeRing ct T_op hpres hcomm :=
  ⟨Congruence.cuspidalHeckeGen ct T_op hpres i⟩

/-- Action of `cuspidalHeckeRingGen` on a cuspidal form equals `Congruence.cuspidalHeckeOp`. -/
@[simp]
theorem cuspidalHeckeRingGen_smul (i : ι) (s : Congruence.cuspidalSubmodule ct) :
    (cuspidalHeckeRingGen ct T_op hpres hcomm i) • s =
      Congruence.cuspidalHeckeOp ct T_op hpres i s := by
  rfl

/-- The Eisenstein ideal $I_{\mathrm{Eis}} \subseteq \mathbb{T}_{\mathrm{cusp}}$ generated by
$\{T_i|_S - \lambda_{\mathrm{Eis}}(i) \cdot 1 : i \in \iota\}$ in the commutative Hecke ring
`CuspidalHeckeRing`. -/
def cuspidalEisensteinIdeal (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : Congruence.IsCuspidalPreserving ct T_op)
    (hcomm : Congruence.IsCommutingFamily T_op) (eig : ι → Λ) :
    Ideal (CuspidalHeckeRing ct T_op hpres hcomm) :=
  Ideal.span (Set.range fun i : ι ↦
    cuspidalHeckeRingGen ct T_op hpres hcomm i -
      algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm) (eig i))

/-- Definitional unfolding of `cuspidalEisensteinIdeal`. -/
theorem cuspidalEisensteinIdeal_def (eig : ι → Λ) :
    cuspidalEisensteinIdeal ct T_op hpres hcomm eig =
      Ideal.span (Set.range fun i : ι ↦
        cuspidalHeckeRingGen ct T_op hpres hcomm i -
          algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm) (eig i)) := by
  rfl

/-- Membership equivalence between `cuspidalEisensteinIdeal` and `Congruence.eisensteinIdeal`. -/
theorem mem_cuspidalEisensteinIdeal_iff (eig : ι → Λ)
    (t : CuspidalHeckeRing ct T_op hpres hcomm) :
    t ∈ cuspidalEisensteinIdeal ct T_op hpres hcomm eig ↔
      t.val ∈ Congruence.eisensteinIdeal ct T_op hpres eig := by
  let e : CuspidalHeckeRing ct T_op hpres hcomm ≃+*
      Congruence.cuspidalHeckeAlgebra ct T_op hpres :=
    (cuspidalHeckeRingEquivAlgebra (ct := ct) (T_op := T_op) (hpres := hpres)
      (hcomm := hcomm)).toRingEquiv
  have hmap :
      Ideal.map e.toRingHom (cuspidalEisensteinIdeal ct T_op hpres hcomm eig) =
        Congruence.eisensteinIdeal ct T_op hpres eig := by
    rw [cuspidalEisensteinIdeal, Ideal.map_span]
    change Ideal.span _ = Ideal.span _
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨cuspidalHeckeRingGen ct T_op hpres hcomm i - algebraMap Λ _ (eig i), ⟨i, rfl⟩, rfl⟩
  rw [← hmap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun ht ↦ ⟨t, ht, rfl⟩, fun ⟨u, hu, hue⟩ ↦ (e.injective hue) ▸ hu⟩

/-- Pullback of `cuspidalEisensteinIdeal` along $\Lambda \to \mathbb{T}_{\mathrm{cusp}}$ equals
`Congruence.eisensteinCongruenceIdeal`. -/
theorem comap_cuspidalEisensteinIdeal (eig : ι → Λ) :
    Ideal.comap (algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm))
        (cuspidalEisensteinIdeal ct T_op hpres hcomm eig) =
      Congruence.eisensteinCongruenceIdeal ct T_op hpres eig := by
  ext r
  exact mem_cuspidalEisensteinIdeal_iff eig (algebraMap Λ _ r)

/-- Every element of `CuspidalHeckeRing` is congruent modulo `cuspidalEisensteinIdeal` to a scalar
from $\Lambda$; equivalently, the structure map $\Lambda \to \mathbb{T}_{\mathrm{cusp}} /
I_{\mathrm{Eis}}$ is surjective. -/
theorem algebraMap_quotient_cuspidalEisensteinIdeal_surjective (eig : ι → Λ) :
    Function.Surjective
      (algebraMap Λ
        (CuspidalHeckeRing ct T_op hpres hcomm ⧸
          cuspidalEisensteinIdeal ct T_op hpres hcomm eig)) := by
  let I := cuspidalEisensteinIdeal ct T_op hpres hcomm eig
  intro q
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
  suffices h : ∀ (Φ : Module.End Λ (Congruence.cuspidalSubmodule ct))
      (hΦ : Φ ∈ Congruence.cuspidalHeckeAlgebra ct T_op hpres),
      ∃ r : Λ, Ideal.Quotient.mk I (⟨⟨Φ, hΦ⟩⟩ : CuspidalHeckeRing ct T_op hpres hcomm) =
        algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm ⧸ I) r by
    obtain ⟨r, hr⟩ := h t.val.1 t.val.2
    exact ⟨r, hr.symm⟩
  intro Φ hΦ
  refine Algebra.adjoin_induction (R := Λ)
    (p := fun Φ hΦ ↦ ∃ r : Λ,
      Ideal.Quotient.mk I (⟨⟨Φ, hΦ⟩⟩ : CuspidalHeckeRing ct T_op hpres hcomm) =
        algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm ⧸ I) r)
    ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨i, rfl⟩
    refine ⟨eig i, ?_⟩
    change Ideal.Quotient.mk I (cuspidalHeckeRingGen ct T_op hpres hcomm i) =
      Ideal.Quotient.mk I (algebraMap Λ _ (eig i))
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  · intro r
    exact ⟨r, rfl⟩
  · intro Φ₁ Φ₂ h₁ h₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    refine ⟨r₁ + r₂, ?_⟩
    change Ideal.Quotient.mk I (⟨⟨Φ₁, h₁⟩⟩ + ⟨⟨Φ₂, h₂⟩⟩) = _
    rw [map_add, hr₁, hr₂, ← map_add]
  · intro Φ₁ Φ₂ h₁ h₂ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    refine ⟨r₁ * r₂, ?_⟩
    change Ideal.Quotient.mk I (⟨⟨Φ₁, h₁⟩⟩ * ⟨⟨Φ₂, h₂⟩⟩) = _
    rw [map_mul, hr₁, hr₂, ← map_mul]

/-- **Canonical Eisenstein quotient isomorphism**:
$$\Lambda / \eta_{\mathrm{Eis}} \xrightarrow{\sim}
    \mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}$$
as $\Lambda$-algebras. -/
def cuspidalHeckeQuotEisensteinEquiv (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : Congruence.IsCuspidalPreserving ct T_op)
    (hcomm : Congruence.IsCommutingFamily T_op) (eig : ι → Λ) :
    (Λ ⧸ Congruence.eisensteinCongruenceIdeal ct T_op hpres eig) ≃ₐ[Λ]
      (CuspidalHeckeRing ct T_op hpres hcomm ⧸
        cuspidalEisensteinIdeal ct T_op hpres hcomm eig) := by
  let f : Λ →ₐ[Λ] (CuspidalHeckeRing ct T_op hpres hcomm ⧸
      cuspidalEisensteinIdeal ct T_op hpres hcomm eig) :=
    Algebra.ofId Λ _
  have hker : RingHom.ker f.toRingHom = Congruence.eisensteinCongruenceIdeal ct T_op hpres eig := by
    ext r
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (cuspidalEisensteinIdeal ct T_op hpres hcomm eig)
      (algebraMap Λ _ r) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, ← comap_cuspidalEisensteinIdeal (hcomm := hcomm) eig]
    rfl
  exact (Ideal.quotientEquivAlgOfEq Λ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f)
      (algebraMap_quotient_cuspidalEisensteinIdeal_surjective (hcomm := hcomm) eig))

/-- **Modular Eisenstein quotient isomorphism**: for any ideal $J \trianglelefteq \Lambda$,
$$\Lambda / (J + \eta_{\mathrm{Eis}}) \xrightarrow{\sim}
    \mathbb{T}_{\mathrm{cusp}} / (J \mathbb{T}_{\mathrm{cusp}} + I_{\mathrm{Eis}})$$
as $\Lambda$-algebras. -/
def cuspidalHeckeQuotModIdealEquiv (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : Congruence.IsCuspidalPreserving ct T_op)
    (hcomm : Congruence.IsCommutingFamily T_op) (eig : ι → Λ) (J : Ideal Λ) :
    (Λ ⧸ (J ⊔ Congruence.eisensteinCongruenceIdeal ct T_op hpres eig)) ≃ₐ[Λ]
      (CuspidalHeckeRing ct T_op hpres hcomm ⧸
        (Ideal.map (algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm)) J ⊔
          cuspidalEisensteinIdeal ct T_op hpres hcomm eig)) := by
  let 𝕋 := CuspidalHeckeRing ct T_op hpres hcomm
  let I := cuspidalEisensteinIdeal ct T_op hpres hcomm eig
  let K : Ideal 𝕋 := Ideal.map (algebraMap Λ 𝕋) J ⊔ I
  let f : Λ →ₐ[Λ] (𝕋 ⧸ K) := Algebra.ofId Λ (𝕋 ⧸ K)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨r, hr⟩ := algebraMap_quotient_cuspidalEisensteinIdeal_surjective (ct := ct)
      (T_op := T_op) (hpres := hpres) (hcomm := hcomm) eig (Ideal.Quotient.mk I t)
    refine ⟨r, ?_⟩
    change Ideal.Quotient.mk K (algebraMap Λ 𝕋 r) = Ideal.Quotient.mk K t
    rw [Ideal.Quotient.eq]
    have hI : algebraMap Λ 𝕋 r - t ∈ I := Ideal.Quotient.eq.mp hr
    exact Ideal.mem_sup_right hI
  have hker : RingHom.ker f.toRingHom =
      J ⊔ Congruence.eisensteinCongruenceIdeal ct T_op hpres eig := by
    ext r
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk K (algebraMap Λ 𝕋 r) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup, Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      have ha_decomp : ∃ j ∈ J, a - algebraMap Λ 𝕋 j ∈ I := by
        have hmem_span : a ∈ Ideal.span (algebraMap Λ 𝕋 '' (J : Set Λ)) := ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_span
        · rintro _ ⟨j, hj, rfl⟩
          exact ⟨j, hj, by rw [sub_self]; exact I.zero_mem⟩
        · exact ⟨0, J.zero_mem, by rw [map_zero, sub_self]; exact I.zero_mem⟩
        · rintro x y _ _ ⟨j₁, hj₁, hx₁⟩ ⟨j₂, hj₂, hy₂⟩
          refine ⟨j₁ + j₂, J.add_mem hj₁ hj₂, ?_⟩
          rw [map_add, show x + y - (algebraMap Λ 𝕋 j₁ + algebraMap Λ 𝕋 j₂) =
            (x - algebraMap Λ 𝕋 j₁) + (y - algebraMap Λ 𝕋 j₂) by ring]
          exact I.add_mem hx₁ hy₂
        · rintro t x _ ⟨j, hj, hx⟩
          obtain ⟨c, hc⟩ := algebraMap_quotient_cuspidalEisensteinIdeal_surjective (ct := ct)
            (T_op := T_op) (hpres := hpres) (hcomm := hcomm) eig (Ideal.Quotient.mk I t)
          have htc : t - algebraMap Λ 𝕋 c ∈ I := Ideal.Quotient.eq.mp hc.symm
          refine ⟨c * j, J.mul_mem_left c hj, ?_⟩
          have hdiff : t * x - algebraMap Λ 𝕋 (c * j) =
              t * (x - algebraMap Λ 𝕋 j) + (t - algebraMap Λ 𝕋 c) * algebraMap Λ 𝕋 j := by
            rw [map_mul]
            ring
          rw [smul_eq_mul, hdiff]
          exact I.add_mem (I.mul_mem_left t hx) (I.mul_mem_right _ htc)
      obtain ⟨j, hj, haj⟩ := ha_decomp
      refine ⟨j, hj, r - j, ?_, add_sub_cancel j r⟩
      rw [← comap_cuspidalEisensteinIdeal (hcomm := hcomm) eig, Ideal.mem_comap, map_sub]
      have heq : algebraMap Λ 𝕋 r - algebraMap Λ 𝕋 j = (a - algebraMap Λ 𝕋 j) + b := by
        rw [← hab]
        ring
      rw [heq]
      exact I.add_mem haj hb
    · rintro ⟨j, hj, e, he, rfl⟩
      rw [map_add]
      refine ⟨algebraMap Λ 𝕋 j, Ideal.mem_map_of_mem _ hj, algebraMap Λ 𝕋 e, ?_, rfl⟩
      rwa [← comap_cuspidalEisensteinIdeal (hcomm := hcomm) eig] at he
  exact (Ideal.quotientEquivAlgOfEq Λ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f) hsurj)

/-- Specialization of `cuspidalHeckeQuotModIdealEquiv` to a principal ideal `(c)` containing
`eisensteinCongruenceIdeal`:
$$\Lambda / (c) \xrightarrow{\sim} \mathbb{T}_{\mathrm{cusp}} / (c, I_{\mathrm{Eis}}).$$ -/
def cuspidalHeckeQuotModElemEquiv (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : Congruence.IsCuspidalPreserving ct T_op)
    (hcomm : Congruence.IsCommutingFamily T_op) (eig : ι → Λ) {c : Λ}
    (hle : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {c}) :
    (Λ ⧸ Ideal.span {c}) ≃ₐ[Λ]
      (CuspidalHeckeRing ct T_op hpres hcomm ⧸
        (Ideal.span {algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm) c} ⊔
          cuspidalEisensteinIdeal ct T_op hpres hcomm eig)) := by
  have hsup : Ideal.span {c} ⊔ Congruence.eisensteinCongruenceIdeal ct T_op hpres eig =
      Ideal.span {c} := sup_eq_left.mpr hle
  have hmap : Ideal.map (algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm)) (Ideal.span {c}) =
      Ideal.span {algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm) c} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact ((Ideal.quotientEquivAlgOfEq Λ hsup.symm).trans
    (cuspidalHeckeQuotModIdealEquiv ct T_op hpres hcomm eig (Ideal.span {c}))).trans
    (Ideal.quotientEquivAlgOfEq Λ (by rw [hmap]))

/-- Canonical surjective $\Lambda$-algebra homomorphism
$\mathbb{T}_{\mathrm{cusp}} \twoheadrightarrow \Lambda / (c)$ sending every Hecke generator
$T_i|_S$ to $\lambda_{\mathrm{Eis}}(i) \bmod c$, whenever $\eta_{\mathrm{Eis}} \subseteq (c)$. -/
def cuspidalHeckeModElemHom (ct : M →ₗ[Λ] B) {ι : Type*} (T_op : ι → (M →ₗ[Λ] M))
    (hpres : Congruence.IsCuspidalPreserving ct T_op)
    (hcomm : Congruence.IsCommutingFamily T_op) (eig : ι → Λ) {c : Λ}
    (hle : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {c}) :
    CuspidalHeckeRing ct T_op hpres hcomm →ₐ[Λ] (Λ ⧸ Ideal.span {c}) :=
  (cuspidalHeckeQuotModElemEquiv ct T_op hpres hcomm eig hle).symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ Λ
      (Ideal.span {algebraMap Λ (CuspidalHeckeRing ct T_op hpres hcomm) c} ⊔
        cuspidalEisensteinIdeal ct T_op hpres hcomm eig))

/-- Surjectivity and generator evaluation of `cuspidalHeckeModElemHom`. -/
theorem cuspidalHeckeModElemHom_spec (eig : ι → Λ) {c : Λ}
    (hle : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {c}) :
    Function.Surjective (cuspidalHeckeModElemHom ct T_op hpres hcomm eig hle) ∧
      (∀ i : ι,
        cuspidalHeckeModElemHom ct T_op hpres hcomm eig hle
            (cuspidalHeckeRingGen ct T_op hpres hcomm i) =
          Ideal.Quotient.mk (Ideal.span {c}) (eig i)) := by
  constructor
  · exact (cuspidalHeckeQuotModElemEquiv ct T_op hpres hcomm eig hle).symm.surjective.comp
      Ideal.Quotient.mk_surjective
  · intro i
    let e := cuspidalHeckeQuotModElemEquiv ct T_op hpres hcomm eig hle
    apply e.injective
    change e (e.symm (Ideal.Quotient.mk _ (cuspidalHeckeRingGen ct T_op hpres hcomm i))) =
      e (Ideal.Quotient.mk (Ideal.span {c}) (eig i))
    rw [e.apply_symm_apply]
    change Ideal.Quotient.mk _ (cuspidalHeckeRingGen ct T_op hpres hcomm i) =
      e (algebraMap Λ (Λ ⧸ Ideal.span {c}) (eig i))
    rw [e.commutes]
    change Ideal.Quotient.mk _ (cuspidalHeckeRingGen ct T_op hpres hcomm i) =
      Ideal.Quotient.mk _ (algebraMap Λ _ (eig i))
    rw [Ideal.Quotient.eq]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)

/-- **Hida--Wiles congruence-ideal comparison bridge**: if a full commutative Hecke algebra
$\mathbb{T}_{\mathrm{full}}$ with Eisenstein augmentation $\lambda_{\mathrm{Eis}} :
\mathbb{T}_{\mathrm{full}} \to_{\Lambda} \Lambda$ surjects onto $\mathbb{T}_{\mathrm{cusp}}$
via $\pi : \mathbb{T}_{\mathrm{full}} \twoheadrightarrow \mathbb{T}_{\mathrm{cusp}}$ carrying
$\ker(\lambda_{\mathrm{Eis}})$ into $I_{\mathrm{Eis}}$ and $\ker(\pi)$ into
$\mathrm{Ann}(\ker \lambda_{\mathrm{Eis}})$, then Hida's congruence ideal
$\eta_{\mathrm{Hida}}(\lambda_{\mathrm{Eis}})$ is contained in $\eta_{\mathrm{Eis}}$ when
$\ker(\pi) = \mathrm{Ann}(\ker \lambda_{\mathrm{Eis}})$ and, more generally,
$\eta_{\mathrm{Eis}}$ is contained in $\eta_{\mathrm{Hida}}(\lambda_{\mathrm{Eis}})$ whenever
$I_{\mathrm{Eis}} \subseteq \pi(\ker \lambda_{\mathrm{Eis}})$ and
$\mathrm{Ann}(\ker \lambda_{\mathrm{Eis}}) \subseteq \ker(\pi)$. In the exact Gorenstein /
subdirect case $\pi(\ker \lambda_{\mathrm{Eis}}) = I_{\mathrm{Eis}}$ and
$\ker(\pi) = \mathrm{Ann}(\ker \lambda_{\mathrm{Eis}})$, we obtain an explicit isomorphism
$$\mathrm{CongruenceModule}(\lambda_{\mathrm{Eis}}) \simeq_{\Lambda}
    \mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}} \simeq_{\Lambda}
    \Lambda / \eta_{\mathrm{Eis}}.$$ -/
theorem congruenceModule_equiv_cuspidalHeckeQuot {𝕋_full : Type*} [CommRing 𝕋_full]
    [Algebra Λ 𝕋_full] (lam : 𝕋_full →ₐ[Λ] Λ)
    (π : 𝕋_full →ₐ[Λ] CuspidalHeckeRing ct T_op hpres hcomm) (hπ_surj : Function.Surjective π)
    (eig : ι → Λ)
    (hker_map : Ideal.map π.toRingHom (RingHom.ker lam.toRingHom) =
      cuspidalEisensteinIdeal ct T_op hpres hcomm eig)
    (hker_ann : RingHom.ker π.toRingHom = (RingHom.ker lam.toRingHom).annihilator) :
    PaperLib.NumberTheory.Automorphic.CongruenceIdeal.hidaCongruenceIdeal Λ 𝕋_full lam =
        Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ∧
      Nonempty
        (PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra.CongruenceModule
            lam ≃ₐ[Λ]
          (CuspidalHeckeRing ct T_op hpres hcomm ⧸
            cuspidalEisensteinIdeal ct T_op hpres hcomm eig)) := by
  let I := cuspidalEisensteinIdeal ct T_op hpres hcomm eig
  let ψ : 𝕋_full →ₐ[Λ] (CuspidalHeckeRing ct T_op hpres hcomm ⧸ I) :=
    (Ideal.Quotient.mkₐ Λ I).comp π
  have hψ_surj : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hπ_surj
  have hψ_ker : RingHom.ker ψ.toRingHom =
      RingHom.ker lam.toRingHom ⊔ (RingHom.ker lam.toRingHom).annihilator := by
    ext x
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk I (π x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    dsimp only [I]
    rw [← hker_map, Ideal.mem_map_iff_of_surjective π.toRingHom hπ_surj, Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, hπa⟩
      refine ⟨a, ha, x - a, ?_, add_sub_cancel a x⟩
      rw [← hker_ann, RingHom.mem_ker, map_sub]
      change π x - π.toRingHom a = 0
      rw [hπa, sub_self]
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [← hker_ann, RingHom.mem_ker] at hb
      refine ⟨a, ha, ?_⟩
      change π.toRingHom a = π.toRingHom (a + b)
      rw [map_add, hb, add_zero]
  have heq_alg :
      PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryHeckeAlgebra.CongruenceModule
          lam ≃ₐ[Λ]
        (CuspidalHeckeRing ct T_op hpres hcomm ⧸ I) :=
    (Ideal.quotientEquivAlgOfEq Λ hψ_ker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := ψ) hψ_surj)
  have hhida :
      PaperLib.NumberTheory.Automorphic.CongruenceIdeal.hidaCongruenceIdeal Λ 𝕋_full lam =
        Congruence.eisensteinCongruenceIdeal ct T_op hpres eig := by
    ext r
    rw [PaperLib.NumberTheory.Automorphic.CongruenceIdeal.mem_hidaCongruenceIdeal_iff,
      ← comap_cuspidalEisensteinIdeal (hcomm := hcomm) eig, Ideal.mem_comap]
    constructor
    · rintro ⟨t, ht_ann, rfl⟩
      have ht_ker : t ∈ RingHom.ker π.toRingHom := hker_ann.symm ▸
        Submodule.mem_annihilator.mpr ht_ann
      have hdiff : algebraMap Λ 𝕋_full (lam t) - t ∈ RingHom.ker lam.toRingHom := by
        rw [RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lam.commutes,
          Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      have hmem : π (algebraMap Λ 𝕋_full (lam t) - t) ∈
          cuspidalEisensteinIdeal ct T_op hpres hcomm eig :=
        hker_map ▸ Ideal.mem_map_of_mem π.toRingHom hdiff
      rw [map_sub, π.commutes, show π t = 0 from ht_ker, sub_zero] at hmem
      exact hmem
    · intro hr
      have hmem : algebraMap Λ _ r ∈ Ideal.map π.toRingHom (RingHom.ker lam.toRingHom) :=
        hker_map.symm ▸ hr
      rw [Ideal.mem_map_iff_of_surjective π.toRingHom hπ_surj] at hmem
      obtain ⟨a, ha, hπa⟩ := hmem
      refine ⟨algebraMap Λ 𝕋_full r - a, ?_, ?_⟩
      · have hker_elem : algebraMap Λ 𝕋_full r - a ∈ RingHom.ker π.toRingHom := by
          rw [RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, π.commutes,
            show π a = algebraMap Λ _ r from hπa, sub_self]
        rw [hker_ann, Submodule.mem_annihilator] at hker_elem
        exact hker_elem
      · rw [map_sub, lam.commutes, Algebra.algebraMap_self, RingHom.id_apply,
          show lam a = 0 from ha, sub_zero]
  exact ⟨hhida, ⟨heq_alg⟩⟩

end CuspidalHeckeRingInstances

end CuspidalHeckeRingSection

/-! ### 2. Mechanism A: Klingen / Borel Constant-Term Congruence Lower Bound over DVRs -/

section ConstantTermLowerBound

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable {M B Idx : Type*} [AddCommGroup M] [Module 𝒪 M] [AddCommGroup B] [Module 𝒪 B]
variable {ct : M →ₗ[𝒪] B} {ι : Type*} {T_op : ι → (M →ₗ[𝒪] M)}
variable {hpres : Congruence.IsCuspidalPreserving ct T_op}
variable {hcomm : Congruence.IsCommutingFamily T_op}

/-- Exact DVR length of `𝒪 ⧸ Ideal.span {x}` equals `addVal 𝒪 x` for every `x : 𝒪` (including
`x = 0`, where both sides equal `⊤`). -/
theorem dvr_length_quotient_span_eq_addVal_all (x : 𝒪) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {x}) = IsDiscreteValuationRing.addVal 𝒪 x := by
  by_cases hx : x = 0
  · subst hx
    rw [Ideal.span_singleton_zero, IsDiscreteValuationRing.addVal_zero]
    have hbot : Function.Injective (⊥ : Ideal 𝒪).mkQ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]
    exact top_le_iff.mp
      (PaperLib.NumberTheory.Automorphic.CongruenceIdeal.dvr_length_self_eq_top 𝒪 ▸
        Module.length_le_of_injective (⊥ : Ideal 𝒪).mkQ hbot)
  · exact PaperLib.NumberTheory.Automorphic.CongruenceIdeal.dvr_length_quotient_span_eq_addVal hx

/-- Monotonicity of DVR congruence-quotient length from ideal containment
`η_Eis ≤ Ideal.span {L_val}`. -/
theorem addVal_le_length_cuspidalHeckeQuot_of_le_span {eig : ι → 𝒪} {L_val : 𝒪}
    (hle : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {L_val}) :
    IsDiscreteValuationRing.addVal 𝒪 L_val ≤
      Module.length 𝒪
        (CuspidalHeckeRing ct T_op hpres hcomm ⧸
          cuspidalEisensteinIdeal ct T_op hpres hcomm eig) := by
  rw [← (cuspidalHeckeQuotEisensteinEquiv ct T_op hpres hcomm eig).toLinearEquiv.length_eq,
    ← dvr_length_quotient_span_eq_addVal_all L_val]
  exact Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

/-- **Mechanism A — Unconditional Klingen / Borel Constant-Term Congruence Lower Bound**:
over any discrete valuation ring $\mathcal{O}$, suppose an Eisenstein eigenform $E \in M$
satisfies $\mathrm{ct}(E) = L_{\mathrm{val}} \cdot b_0$, admits a boundary lift $E_{\mathrm{lift}}$
with $\mathrm{ct}(E_{\mathrm{lift}}) = b_0$ and $\mathrm{ct}(T_i E_{\mathrm{lift}}) =
\lambda_{\mathrm{Eis}}(i) \cdot b_0$, and has an $\mathcal{O}$-unit interior coefficient
$c_\beta(E) \in \mathcal{O}^\times$. Then:
1. $v_{\mathcal{O}}(L_{\mathrm{val}}) \le
     \mathrm{length}_{\mathcal{O}}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$ in
   $\mathbb{N}_\infty$;
2. for every uniformizer $\varpi$ and $m \in \mathbb{N}$ with
   $m \le v_{\mathcal{O}}(L_{\mathrm{val}})$,
   $(m : \mathbb{N}_\infty) \le
     \mathrm{length}_{\mathcal{O}}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$,
   $\mathrm{length}_{\mathcal{O}}(\mathbb{T}_{\mathrm{cusp}} / (\varpi^m, I_{\mathrm{Eis}})) = m$,
   and there is a surjective $\mathcal{O}$-algebra homomorphism
   $\mathbb{T}_{\mathrm{cusp}} \twoheadrightarrow \mathcal{O} / (\varpi^m)$ sending
   $T_i|_S \mapsto \lambda_{\mathrm{Eis}}(i) \bmod \varpi^m$;
3. whenever $1 \le m \le v_{\mathcal{O}}(L_{\mathrm{val}})$, both
   $\mathbb{T}_{\mathrm{cusp}} / (\varpi^m, I_{\mathrm{Eis}})$ and
   $\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}$ are nontrivial. -/
theorem addVal_le_length_cuspidalHeckeQuot_of_constTerm
    (coeffPair : M →ₗ[𝒪] (Idx → 𝒪)) {eig : ι → 𝒪} {L_val : 𝒪} {E E_lift : M} {b₀ : B}
    (hE_eig : Congruence.IsHeckeEigenform T_op eig E) (hE_ct : ct E = L_val • b₀)
    (hlift_ct : ct E_lift = b₀) (hbdry_eig : ∀ i : ι, ct (T_op i E_lift) = eig i • b₀)
    {β : Idx} (hunit : IsUnit (coeffPair E β)) :
    Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {L_val} ∧
      IsDiscreteValuationRing.addVal 𝒪 L_val ≤
        Module.length 𝒪
          (CuspidalHeckeRing ct T_op hpres hcomm ⧸
            cuspidalEisensteinIdeal ct T_op hpres hcomm eig) := by
  have hle : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {L_val} :=
    Congruence.eisensteinCongruenceIdeal_le_span_of_isUnit hpres coeffPair hE_eig hE_ct hlift_ct
      hbdry_eig hunit
  exact ⟨hle, addVal_le_length_cuspidalHeckeQuot_of_le_span (hcomm := hcomm) hle⟩

/-- **Non-triviality and exact length of the truncated Eisenstein quotient**:
for any uniformizer $\varpi$ of $\mathcal{O}$ and any $m \in \mathbb{N}$ with
$(m : \mathbb{N}_\infty) \le v_{\mathcal{O}}(L_{\mathrm{val}})$ and
$\eta_{\mathrm{Eis}} \subseteq (L_{\mathrm{val}})$, the truncated congruence quotient
$\mathbb{T}_{\mathrm{cusp}} / (\varpi^m, I_{\mathrm{Eis}})$ has exact length $m$, admits a
surjective $\mathcal{O}$-algebra homomorphism $\mathbb{T}_{\mathrm{cusp}} \twoheadrightarrow
\mathcal{O} / (\varpi^m)$ sending $T_i|_S \mapsto \lambda_{\mathrm{Eis}}(i) \bmod \varpi^m$,
and (for $1 \le m$) both $\mathbb{T}_{\mathrm{cusp}} / (\varpi^m, I_{\mathrm{Eis}})$ and
$\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}$ are nontrivial. -/
theorem nontrivial_cuspidalHeckeQuot_pow_eisenstein {eig : ι → 𝒪} {L_val ϖ : 𝒪}
    (hϖ : Irreducible ϖ)
    (hle : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {L_val})
    {m : ℕ} (hm_val : (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪 L_val) :
    let 𝕋 := CuspidalHeckeRing ct T_op hpres hcomm
    let I := cuspidalEisensteinIdeal ct T_op hpres hcomm eig
    let Qm := 𝕋 ⧸ (Ideal.span {algebraMap 𝒪 𝕋 (ϖ ^ m)} ⊔ I)
    (m : ℕ∞) ≤ Module.length 𝒪 (𝕋 ⧸ I) ∧
      Module.length 𝒪 Qm = (m : ℕ∞) ∧
      (∃ φ : 𝕋 →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ m}),
        Function.Surjective φ ∧
          ∀ i : ι, φ (cuspidalHeckeRingGen ct T_op hpres hcomm i) =
            Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (eig i)) ∧
      (1 ≤ m → Nontrivial Qm ∧ Nontrivial (𝕋 ⧸ I)) := by
  intro 𝕋 I Qm
  have hdvd : ϖ ^ m ∣ L_val := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hϖ.addVal_pow]
    exact hm_val
  have hle_pow : Congruence.eisensteinCongruenceIdeal ct T_op hpres eig ≤ Ideal.span {ϖ ^ m} :=
    hle.trans (Ideal.span_singleton_le_span_singleton.mpr hdvd)
  have hlen_ge : (m : ℕ∞) ≤ Module.length 𝒪 (𝕋 ⧸ I) :=
    hm_val.trans (addVal_le_length_cuspidalHeckeQuot_of_le_span (hcomm := hcomm) hle)
  have hlen_Qm : Module.length 𝒪 Qm = (m : ℕ∞) := by
    rw [← (cuspidalHeckeQuotModElemEquiv ct T_op hpres hcomm eig hle_pow).toLinearEquiv.length_eq]
    exact PaperLib.NumberTheory.Automorphic.CongruenceIdeal.dvr_length_quotient_pow_uniformizer hϖ m
  refine ⟨hlen_ge, hlen_Qm,
    ⟨cuspidalHeckeModElemHom ct T_op hpres hcomm eig hle_pow,
      cuspidalHeckeModElemHom_spec (hcomm := hcomm) eig hle_pow⟩, fun hm1 ↦ ?_⟩
  have hQm_nontriv : Nontrivial Qm := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have h0 : Module.length 𝒪 Qm = 0 := Module.length_eq_zero_iff.mpr hsub
    rw [hlen_Qm] at h0
    have : m = 0 := Nat.cast_injective h0
    omega
  have hQ_nontriv : Nontrivial (𝕋 ⧸ I) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have h0 : Module.length 𝒪 (𝕋 ⧸ I) = 0 := Module.length_eq_zero_iff.mpr hsub
    rw [h0] at hlen_ge
    have : m ≤ 0 := Nat.cast_le.mp hlen_ge
    omega
  exact ⟨hQm_nontriv, hQ_nontriv⟩

/-- **Arithmetic Dirichlet $L$-value specialization over $\mathbb{Z}_\ell$**:
if an Eisenstein eigenform over $\mathbb{Z}_\ell$ has constant term
$\mathrm{ct}(E) = (u \cdot L(1 - k, \chi)) \cdot b_0$ (with $u \in \mathbb{Z}_\ell^\times$ and
genuine $\ell$-integral rational special value `padicLValueInt ℓ k χ hint`) and a unit interior
coefficient, then
$$v_\ell(L(1 - k, \chi)) \le
    \mathrm{length}_{\mathbb{Z}_\ell}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}),$$
and for every $1 \le m \le v_\ell(L(1 - k, \chi))$, the quotient
$\mathbb{T}_{\mathrm{cusp}} / (\ell^m, I_{\mathrm{Eis}})$ is nontrivial of exact length $m$ and
receives a surjective mod-$\ell^m$ Hecke algebra character matching $\lambda_{\mathrm{Eis}}$. -/
theorem padicValLValue_le_length_cuspidalHeckeQuot {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} [NeZero N]
    {k : ℕ} {χ : DirichletCharacter ℚ N}
    (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den)
    {M' B' Idx' : Type*} [AddCommGroup M'] [Module ℤ_[ℓ] M'] [AddCommGroup B'] [Module ℤ_[ℓ] B']
    {ct' : M' →ₗ[ℤ_[ℓ]] B'} {ι' : Type*} {T_op' : ι' → (M' →ₗ[ℤ_[ℓ]] M')}
    {hpres' : Congruence.IsCuspidalPreserving ct' T_op'}
    {hcomm' : Congruence.IsCommutingFamily T_op'}
    (coeffPair : M' →ₗ[ℤ_[ℓ]] (Idx' → ℤ_[ℓ])) {eig : ι' → ℤ_[ℓ]} {u : ℤ_[ℓ]}
    (hu : IsUnit u) {E E_lift : M'} {b₀ : B'}
    (hE_eig : Congruence.IsHeckeEigenform T_op' eig E)
    (hE_ct : ct' E = (u * padicLValueInt ℓ k χ hint) • b₀)
    (hlift_ct : ct' E_lift = b₀) (hbdry_eig : ∀ i : ι', ct' (T_op' i E_lift) = eig i • b₀)
    {β : Idx'} (hunit : IsUnit (coeffPair E β)) :
    let 𝕋 := CuspidalHeckeRing ct' T_op' hpres' hcomm'
    let I := cuspidalEisensteinIdeal ct' T_op' hpres' hcomm' eig
    padicValLValue ℓ k χ hint ≤ Module.length ℤ_[ℓ] (𝕋 ⧸ I) ∧
      ∀ (m : ℕ), 1 ≤ m → (m : ℕ∞) ≤ padicValLValue ℓ k χ hint →
        let Qm := 𝕋 ⧸ (Ideal.span {algebraMap ℤ_[ℓ] 𝕋 ((ℓ : ℤ_[ℓ]) ^ m)} ⊔ I)
        Nontrivial Qm ∧
          Module.length ℤ_[ℓ] Qm = (m : ℕ∞) ∧
          ∃ φ : 𝕋 →ₐ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}),
            Function.Surjective φ ∧
              ∀ i : ι', φ (cuspidalHeckeRingGen ct' T_op' hpres' hcomm' i) =
                Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (eig i) := by
  intro 𝕋 I
  obtain ⟨hle_u, hlen_u⟩ := addVal_le_length_cuspidalHeckeQuot_of_constTerm (hcomm := hcomm')
    coeffPair hE_eig hE_ct hlift_ct hbdry_eig hunit
  have hval_eq :
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (u * padicLValueInt ℓ k χ hint) =
        padicValLValue ℓ k χ hint := by
    rw [IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu, zero_add, padicValLValue_def]
  rw [hval_eq] at hlen_u
  refine ⟨hlen_u, fun m hm1 hm_le ↦ ?_⟩
  have hπ : Irreducible (ℓ : ℤ_[ℓ]) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    exact PadicInt.maximalIdeal_eq_span_p
  have hm_u : (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal ℤ_[ℓ] (u * padicLValueInt ℓ k χ hint) := by
    rwa [hval_eq]
  obtain ⟨_, hlen_Qm, hφ, hnt⟩ :=
    nontrivial_cuspidalHeckeQuot_pow_eisenstein (hcomm := hcomm') hπ hle_u hm_u
  exact ⟨(hnt hm1).1, hlen_Qm, hφ⟩

/-- **Bellaïche--Chenevier constant-term quotient bridge**: for a surjective DVR constant-term
functional $\varphi : M \to_{\mathcal{O}} \mathcal{O}$ with $\varphi(E) = u \cdot \varpi^n$
($u \in \mathcal{O}^\times$), the length `n` of the Bellaïche--Chenevier congruence quotient
`M ⧸ (ker φ ⊔ 𝒪 · E)` (proved in `PicardPelShimura.length_congruence_quotient_of_constTerm`)
bounds the cuspidal Hecke Eisenstein congruence length from below whenever $E$ is a Hecke
eigenform with a unit interior functional value and a boundary lift $E_{\mathrm{lift}}$ satisfying
$\varphi(E_{\mathrm{lift}}) = 1$ and $\varphi(T_i E_{\mathrm{lift}}) = \lambda_{\mathrm{Eis}}(i)$.
-/
theorem bellaiche_constTerm_length_le_cuspidalHeckeQuot
    {φ : M →ₗ[𝒪] 𝒪} (hφ : Function.Surjective φ)
    {T_op' : ι → (M →ₗ[𝒪] M)} (hpres' : Congruence.IsCuspidalPreserving φ T_op')
    (hcomm' : Congruence.IsCommutingFamily T_op')
    (coeffPair : M →ₗ[𝒪] (Idx → 𝒪)) {eig : ι → 𝒪} {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (u : 𝒪ˣ) (n : ℕ) {E E_lift : M}
    (hE_eig : Congruence.IsHeckeEigenform T_op' eig E) (hE_ct : φ E = (u : 𝒪) * ϖ ^ n)
    (hlift_ct : φ E_lift = 1) (hbdry_eig : ∀ i : ι, φ (T_op' i E_lift) = eig i)
    {β : Idx} (hunit : IsUnit (coeffPair E β)) :
    Module.length 𝒪 (M ⧸ (LinearMap.ker φ ⊔ Submodule.span 𝒪 ({E} : Set M))) = (n : ℕ∞) ∧
      Module.length 𝒪 (M ⧸ (LinearMap.ker φ ⊔ Submodule.span 𝒪 ({E} : Set M))) ≤
        Module.length 𝒪
          (CuspidalHeckeRing φ T_op' hpres' hcomm' ⧸
            cuspidalEisensteinIdeal φ T_op' hpres' hcomm' eig) := by
  have hlen_bc :=
    PaperLib.PicardPelShimura.length_congruence_quotient_of_constTerm φ hφ hϖ u n hE_ct
  refine ⟨hlen_bc, ?_⟩
  rw [hlen_bc]
  have hE_ct' : φ E = ((u : 𝒪) * ϖ ^ n) • (1 : 𝒪) := by rw [smul_eq_mul, mul_one, hE_ct]
  have hbdry' : ∀ i : ι, φ (T_op' i E_lift) = eig i • (1 : 𝒪) := fun i ↦ by
    rw [smul_eq_mul, mul_one, hbdry_eig i]
  obtain ⟨_, hval_le⟩ := addVal_le_length_cuspidalHeckeQuot_of_constTerm (hcomm := hcomm')
    coeffPair hE_eig hE_ct' hlift_ct hbdry' hunit
  have hadd : IsDiscreteValuationRing.addVal 𝒪 ((u : 𝒪) * ϖ ^ n) = (n : ℕ∞) := by
    rw [IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr u.isUnit, zero_add, hϖ.addVal_pow]
  rwa [hadd] at hval_le

end ConstantTermLowerBound

/-! ### 3. Mechanism B: Integral Bilinear / Petersson Orthogonal Congruence Mechanism -/

section BilinearOrthogonalMechanism

variable {𝒪 : Type*} [CommRing 𝒪]
variable {L : Type*} [AddCommGroup L] [Module 𝒪 L]

/-- Orthogonal complement $E^\perp = \{x \in L \mid B(E, x) = 0\}$ of an Eisenstein or endoscopic
$U(2) \times U(1)$ eigenclass $E$ with respect to an integral bilinear pairing
$B : L \times L \to \mathcal{O}$, realized as `Congruence.cuspidalSubmodule (B E)`. -/
def eisensteinOrthogonalSubmodule (B : L →ₗ[𝒪] L →ₗ[𝒪] 𝒪) (E : L) : Submodule 𝒪 L :=
  Congruence.cuspidalSubmodule (B E)

/-- Membership in `eisensteinOrthogonalSubmodule B E` holds iff `B E x = 0`. -/
theorem mem_eisensteinOrthogonalSubmodule_iff (B : L →ₗ[𝒪] L →ₗ[𝒪] 𝒪) (E x : L) :
    x ∈ eisensteinOrthogonalSubmodule B E ↔ B E x = 0 :=
  Iff.rfl

/-- If a Hecke family $T_i$ satisfies $B(E, T_i x) = \lambda_{\mathrm{Eis}}(i) B(E, x)$ for all
$x \in L$, then every $T_i$ preserves the orthogonal cuspidal lattice $E^\perp$. -/
theorem isCuspidalPreserving_of_bilinear_eig (B : L →ₗ[𝒪] L →ₗ[𝒪] 𝒪) {ι : Type*}
    {T_op : ι → (L →ₗ[𝒪] L)} {eig : ι → 𝒪} {E : L}
    (hB_eig : ∀ i : ι, ∀ x : L, B E (T_op i x) = eig i * B E x) :
    Congruence.IsCuspidalPreserving (B E) T_op := by
  intro i x hx
  change B E (T_op i x) = 0
  rw [hB_eig i x, show B E x = 0 from hx, mul_zero]

/-- If $T_i^*$ is a $B$-left-adjoint to $T_i$ ($B(T_i^* x, y) = B(x, T_i y)$) and $E$ is a
$T_i^*$-eigenclass with eigenvalue $\lambda_{\mathrm{Eis}}(i)$, then
$B(E, T_i x) = \lambda_{\mathrm{Eis}}(i) B(E, x)$ automatically. -/
theorem bilinear_eig_of_adjoint (B : L →ₗ[𝒪] L →ₗ[𝒪] 𝒪) {ι : Type*}
    {T_op T_star : ι → (L →ₗ[𝒪] L)} {eig : ι → 𝒪} {E : L}
    (hadj : ∀ i : ι, ∀ x y : L, B (T_star i x) y = B x (T_op i y))
    (hE_star : Congruence.IsHeckeEigenform T_star eig E) :
    ∀ i : ι, ∀ x : L, B E (T_op i x) = eig i * B E x := by
  intro i x
  rw [← hadj i E x, hE_star i, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- **Mechanism B — Integral Bilinear / Inner-Product Orthogonal Congruence Lower Bound**:
let $B : L \times L \to \mathcal{O}$ be an integral bilinear pairing on a lattice $L$ over a DVR
$\mathcal{O}$, and let $E \in L$ be an Eisenstein (or endoscopic $U(2) \times U(1)$) Hecke
eigenclass with $T_i E = \lambda_{\mathrm{Eis}}(i) E$ and
$B(E, T_i x) = \lambda_{\mathrm{Eis}}(i) B(E, x)$. If there exist an integral dual vector
$E_{\mathrm{dual}} \in L$ with $B(E, E_{\mathrm{dual}}) \in \mathcal{O}^\times$ and a linear
functional $\psi : L \to_{\mathcal{O}} \mathcal{O}$ with $\psi(E) \in \mathcal{O}^\times$, then the
cuspidal Hecke ring $\mathbb{T}_{\mathrm{cusp}}$ acting on $E^\perp = \ker(B(E, -))$ satisfies:
1. $\eta_{\mathrm{Eis}} \subseteq (B(E, E))$;
2. $v_{\mathcal{O}}(B(E, E)) \le
     \mathrm{length}_{\mathcal{O}}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$. -/
theorem addVal_selfPairing_le_length_bilinearOrthogonalHeckeQuot
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (B : L →ₗ[𝒪] L →ₗ[𝒪] 𝒪) {ι : Type*} {T_op : ι → (L →ₗ[𝒪] L)}
    (hcomm : Congruence.IsCommutingFamily T_op) {eig : ι → 𝒪} {E E_dual : L}
    (hE_eig : Congruence.IsHeckeEigenform T_op eig E)
    (hB_eig : ∀ i : ι, ∀ x : L, B E (T_op i x) = eig i * B E x)
    (hdual : IsUnit (B E E_dual)) (ψ : L →ₗ[𝒪] 𝒪) (hψ : IsUnit (ψ E)) :
    let hpres := isCuspidalPreserving_of_bilinear_eig B hB_eig
    Congruence.eisensteinCongruenceIdeal (B E) T_op hpres eig ≤ Ideal.span {B E E} ∧
      IsDiscreteValuationRing.addVal 𝒪 (B E E) ≤
        Module.length 𝒪
          (CuspidalHeckeRing (B E) T_op hpres hcomm ⧸
            cuspidalEisensteinIdeal (B E) T_op hpres hcomm eig) := by
  intro hpres
  obtain ⟨u, hu⟩ := hdual
  let E_lift : L := ((u⁻¹ : 𝒪ˣ) : 𝒪) • E_dual
  have hlift_ct : B E E_lift = 1 := by
    dsimp only [E_lift]
    rw [map_smul, smul_eq_mul, ← hu, Units.inv_mul]
  have hE_ct : B E E = (B E E) • (1 : 𝒪) := by rw [smul_eq_mul, mul_one]
  have hbdry : ∀ i : ι, B E (T_op i E_lift) = eig i • (1 : 𝒪) := fun i ↦ by
    rw [hB_eig i E_lift, hlift_ct, smul_eq_mul]
  let coeffPair : L →ₗ[𝒪] (PUnit.{1} → 𝒪) :=
    { toFun := fun x _ ↦ ψ x
      map_add' := fun x y ↦ funext fun _ ↦ map_add ψ x y
      map_smul' := fun r x ↦ funext fun _ ↦ map_smul ψ r x }
  exact addVal_le_length_cuspidalHeckeQuot_of_constTerm (hcomm := hcomm) coeffPair hE_eig hE_ct
    hlift_ct hbdry (β := PUnit.unit) hψ

/-- Adjoint-operator corollary of `addVal_selfPairing_le_length_bilinearOrthogonalHeckeQuot`:
when each $T_i$ admits a $B$-adjoint $T_i^*$ with $T_i^* E = \lambda_{\mathrm{Eis}}(i) E$
(in particular when $T_i$ is $B$-self-adjoint), $v_{\mathcal{O}}(B(E, E))$ bounds
$\mathrm{length}_{\mathcal{O}}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$ from below. -/
theorem addVal_selfPairing_le_length_of_bilinearAdjoint
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (B : L →ₗ[𝒪] L →ₗ[𝒪] 𝒪) {ι : Type*} {T_op T_star : ι → (L →ₗ[𝒪] L)}
    (hcomm : Congruence.IsCommutingFamily T_op) {eig : ι → 𝒪} {E E_dual : L}
    (hadj : ∀ i : ι, ∀ x y : L, B (T_star i x) y = B x (T_op i y))
    (hE_eig : Congruence.IsHeckeEigenform T_op eig E)
    (hE_star : Congruence.IsHeckeEigenform T_star eig E)
    (hdual : IsUnit (B E E_dual)) (ψ : L →ₗ[𝒪] 𝒪) (hψ : IsUnit (ψ E)) :
    let hpres := isCuspidalPreserving_of_bilinear_eig B (bilinear_eig_of_adjoint B hadj hE_star)
    IsDiscreteValuationRing.addVal 𝒪 (B E E) ≤
      Module.length 𝒪
        (CuspidalHeckeRing (B E) T_op hpres hcomm ⧸
          cuspidalEisensteinIdeal (B E) T_op hpres hcomm eig) :=
  (addVal_selfPairing_le_length_bilinearOrthogonalHeckeQuot B hcomm hE_eig
    (bilinear_eig_of_adjoint B hadj hE_star) hdual ψ hψ).2

end BilinearOrthogonalMechanism

/-! ### 4. Direct Bridge to Definite Unitary `AlgModFormSpace` and Petersson Mass -/

section DefiniteAlgModFormBridge

/-- Rational stabilizer-weighted class-set mass $\sum_{i \in I} |\Gamma_i|^{-1} \in \mathbb{Q}$. -/
def classSetMassRat (I : Type*) [Fintype I] (Γ : I → Type*) [∀ i, Fintype (Γ i)] : ℚ :=
  ∑ i : I, ((Fintype.card (Γ i) : ℚ)⁻¹)

/-- Definitional unfolding of `classSetMassRat`. -/
theorem classSetMassRat_def (I : Type*) [Fintype I] (Γ : I → Type*) [∀ i, Fintype (Γ i)] :
    classSetMassRat I Γ = ∑ i : I, ((Fintype.card (Γ i) : ℚ)⁻¹) := by
  rfl

/-- Constant scalar algebraic modular form $1 \in \mathrm{AlgModFormSpace}(I, \Gamma, 1)$
(trivial stabilizer representation on $\mathbb{C}$). -/
def constAlgModForm (I : Type*) (Γ : I → Type*) [∀ i, Group (Γ i)] :
    AlgModFormSpace I Γ (fun _ ↦ (1 : Γ _ →* Module.End ℂ ℂ)) where
  toFun _ := 1
  invariant _ _ := rfl

/-- Complex embedding of an integral vector $f : I \to \mathbb{Z}$ as a scalar-weight algebraic
modular form in `AlgModFormSpace I Γ (fun _ ↦ 1)`. -/
def intVecToAlgModForm (I : Type*) (Γ : I → Type*) [∀ i, Group (Γ i)] (f : I → ℤ) :
    AlgModFormSpace I Γ (fun _ ↦ (1 : Γ _ →* Module.End ℂ ℂ)) where
  toFun i := (f i : ℂ)
  invariant _ _ := rfl

/-- Scaled integral stabilizer-weighted Petersson pairing
$$B_M(f, g) = \sum_{i \in I} \frac{M}{|\Gamma_i|} f(i) g(i)$$
over any commutative ring $R$, for a common multiple $M$ of the stabilizer orders $|\Gamma_i|$. -/
def scaledPeterssonBilinear (R : Type*) [CommRing R] (I : Type*) [Fintype I]
    (Γ : I → Type*) [∀ i, Fintype (Γ i)] (M : ℕ) : (I → R) →ₗ[R] (I → R) →ₗ[R] R where
  toFun f :=
    { toFun := fun g ↦ ∑ i : I, ((M / Fintype.card (Γ i) : ℕ) : R) * f i * g i
      map_add' := fun g₁ g₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  map_smul' r f := LinearMap.ext fun g ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

variable {I : Type*} [Fintype I] {Γ : I → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]

omit [∀ i, Group (Γ i)] in
private lemma peterssonInner_self_eq_sum (f : I → ℂ) :
    peterssonInner I Γ f f = ∑ i : I, ((Fintype.card (Γ i) : ℂ)⁻¹) * (‖f i‖ ^ 2 : ℂ) := by
  have hconj := peterssonInner_conj_symm (Γ := Γ) f f
  have him : (peterssonInner I Γ f f).im = 0 := by
    have h1 := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h1
    linarith
  apply Complex.ext
  · rw [peterssonInner_self_re, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcard : ((Fintype.card (Γ i) : ℂ)⁻¹) = (((Fintype.card (Γ i) : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcard, show (‖f i‖ ^ 2 : ℂ) = (((‖f i‖ ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [him, Complex.im_sum]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hcard : ((Fintype.card (Γ i) : ℂ)⁻¹) = (((Fintype.card (Γ i) : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcard, show (‖f i‖ ^ 2 : ℂ) = (((‖f i‖ ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_im]

omit [∀ i, Group (Γ i)] in
private lemma peterssonInner_eq_sum_complex (f g : I → ℂ) :
    peterssonInner I Γ f g =
      ∑ i : I, ((Fintype.card (Γ i) : ℂ)⁻¹) * (starRingEnd ℂ (f i) * g i) := by
  have hsub_left : ∀ u v w : I → ℂ,
      peterssonInner I Γ (u - v) w = peterssonInner I Γ u w - peterssonInner I Γ v w := by
    intro u v w
    rw [sub_eq_add_neg, peterssonInner_add_left,
      show -v = (-1 : ℂ) • v by ext i; simp, peterssonInner_smul_left, map_neg, map_one]
    ring
  have hsub_right : ∀ u v w : I → ℂ,
      peterssonInner I Γ u (v - w) = peterssonInner I Γ u v - peterssonInner I Γ u w := by
    intro u v w
    have h := peterssonInner_linear_right (Γ := Γ) (-1 : ℂ) u w v
    rw [show (-1 : ℂ) • w + v = v - w by ext i; simp [sub_eq_add_neg, add_comm]] at h
    rw [h]
    ring
  have hadd_right : ∀ u v w : I → ℂ,
      peterssonInner I Γ u (v + w) = peterssonInner I Γ u v + peterssonInner I Γ u w := by
    intro u v w
    have h := peterssonInner_linear_right (Γ := Γ) (1 : ℂ) u v w
    simpa only [one_smul, one_mul] using h
  have hsmul_right : ∀ (c : ℂ) (u v : I → ℂ),
      peterssonInner I Γ u (c • v) = c * peterssonInner I Γ u v := by
    intro c u v
    have h := peterssonInner_linear_right (Γ := Γ) c u v 0
    have h0 : peterssonInner I Γ u 0 = 0 := by
      have h0' := peterssonInner_linear_right (Γ := Γ) (1 : ℂ) u 0 0
      simp only [one_smul, add_zero, one_mul] at h0'
      linear_combination -h0'
    simpa only [add_zero, h0] using h
  have hpol :
      (4 : ℂ) * peterssonInner I Γ f g =
        peterssonInner I Γ (f + g) (f + g) - peterssonInner I Γ (f - g) (f - g) -
          Complex.I * peterssonInner I Γ (f + Complex.I • g) (f + Complex.I • g) +
          Complex.I * peterssonInner I Γ (f - Complex.I • g) (f - Complex.I • g) := by
    simp only [peterssonInner_add_left, hsub_left, hadd_right, hsub_right,
      peterssonInner_smul_left, hsmul_right, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hpol_pt : ∀ a b : ℂ,
      (4 : ℂ) * (starRingEnd ℂ a * b) =
        (‖a + b‖ ^ 2 : ℂ) - (‖a - b‖ ^ 2 : ℂ) -
          Complex.I * (‖a + Complex.I * b‖ ^ 2 : ℂ) +
          Complex.I * (‖a - Complex.I * b‖ ^ 2 : ℂ) := by
    intro a b
    have hsq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = starRingEnd ℂ z * z := fun z ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [hsq, map_add, map_sub, map_mul, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  rw [hpol, peterssonInner_self_eq_sum, peterssonInner_self_eq_sum,
    peterssonInner_self_eq_sum, peterssonInner_self_eq_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hp := hpol_pt (f i) (g i)
  symm
  calc (4 : ℂ) * ((Fintype.card (Γ i) : ℂ)⁻¹ * (starRingEnd ℂ (f i) * g i))
      = (Fintype.card (Γ i) : ℂ)⁻¹ * ((4 : ℂ) * (starRingEnd ℂ (f i) * g i)) := by ring
    _ = (Fintype.card (Γ i) : ℂ)⁻¹ * ((‖f i + g i‖ ^ 2 : ℂ) - (‖f i - g i‖ ^ 2 : ℂ) -
          Complex.I * (‖f i + Complex.I * g i‖ ^ 2 : ℂ) +
          Complex.I * (‖f i - Complex.I * g i‖ ^ 2 : ℂ)) := by rw [hp]
    _ = _ := by ring

/-- The Petersson self-inner product of the constant algebraic modular form equals
`classSetMassRat I Γ` (and agrees with `DefiniteUnitaryBaseChange.classSetMass I Γ` at neat
level and via `algModFormSpace_norm_sq_eq`). -/
theorem peterssonInner_constAlgModForm_eq_classSetMassRat :
    peterssonInner I Γ (constAlgModForm I Γ).toFun (constAlgModForm I Γ).toFun =
      (classSetMassRat I Γ : ℂ) := by
  rw [peterssonInner_self_eq_sum, classSetMassRat, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [constAlgModForm, norm_one, Complex.ofReal_one, one_pow, mul_one, Rat.cast_inv,
    Rat.cast_natCast]

omit [∀ i, Group (Γ i)] in
/-- Evaluation formula for `scaledPeterssonBilinear`. -/
@[simp]
theorem scaledPeterssonBilinear_apply {R : Type*} [CommRing R] (M : ℕ) (f g : I → R) :
    scaledPeterssonBilinear R I Γ M f g =
      ∑ i : I, ((M / Fintype.card (Γ i) : ℕ) : R) * f i * g i := by
  rfl

/-- Exact compatibility between `scaledPeterssonBilinear ℤ I Γ M` and the complex Petersson inner
product `peterssonInner I Γ` on `AlgModFormSpace I Γ (fun _ ↦ 1)`:
$(B_M(f, g) : \mathbb{C}) = M \cdot \langle f_{\mathbb{C}}, g_{\mathbb{C}} \rangle_{\mathrm{Pet}}$.
-/
theorem scaledPeterssonBilinear_eq_mul_peterssonInner {M : ℕ}
    (hM : ∀ i : I, Fintype.card (Γ i) ∣ M) (f g : I → ℤ) :
    ((scaledPeterssonBilinear ℤ I Γ M f g : ℤ) : ℂ) =
      (M : ℂ) *
        peterssonInner I Γ (intVecToAlgModForm I Γ f).toFun (intVecToAlgModForm I Γ g).toFun := by
  rw [scaledPeterssonBilinear_apply, peterssonInner_eq_sum_complex, Finset.mul_sum]
  simp only [intVecToAlgModForm, Int.cast_sum, Int.cast_mul, Int.cast_natCast, map_intCast]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (Fintype.card (Γ i) : ℂ) ≠ 0 := by
    have : Nonempty (Γ i) := ⟨1⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv : ((M / Fintype.card (Γ i) : ℕ) : ℂ) = (M : ℂ) * (Fintype.card (Γ i) : ℂ)⁻¹ := by
    have hmul : M / Fintype.card (Γ i) * Fintype.card (Γ i) = M := Nat.div_mul_cancel (hM i)
    have hmulC : ((M / Fintype.card (Γ i) : ℕ) : ℂ) * (Fintype.card (Γ i) : ℂ) = (M : ℂ) := by
      exact_mod_cast hmul
    rw [← hmulC]
    field_simp [hne]
  rw [hdiv]
  ring

/-- Integral Hecke correspondence operator $(T_K f)(i) = \sum_{j \in I} K_{i, j} f(j)$ on
$I \to R$. -/
def integralHeckeCorrOp {R : Type*} [CommRing R] (K : I → I → R) : (I → R) →ₗ[R] (I → R) where
  toFun f i := ∑ j : I, K i j * f j
  map_add' f₁ f₂ := funext fun i ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r f := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Evaluation formula for `integralHeckeCorrOp`. -/
@[simp]
theorem integralHeckeCorrOp_apply {R : Type*} [CommRing R] (K : I → I → R) (f : I → R) (i : I) :
    integralHeckeCorrOp K f i = ∑ j : I, K i j * f j := by
  rfl

omit [∀ i, Group (Γ i)] in
/-- Mass-balanced symmetry `((M / |Γ i|) : R) * K i j = ((M / |Γ j|) : R) * K j i` makes
`integralHeckeCorrOp K` self-adjoint with respect to `scaledPeterssonBilinear R I Γ M`. -/
theorem scaledPeterssonBilinear_integralHeckeCorrOp_symm {R : Type*} [CommRing R] {M : ℕ}
    {K : I → I → R}
    (hbal : ∀ i j : I,
      ((M / Fintype.card (Γ i) : ℕ) : R) * K i j =
        ((M / Fintype.card (Γ j) : ℕ) : R) * K j i)
    (f g : I → R) :
    scaledPeterssonBilinear R I Γ M (integralHeckeCorrOp K f) g =
      scaledPeterssonBilinear R I Γ M f (integralHeckeCorrOp K g) := by
  simp only [scaledPeterssonBilinear_apply, integralHeckeCorrOp_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  calc ((M / Fintype.card (Γ i) : ℕ) : R) * (K i j * f j) * g i
      = (((M / Fintype.card (Γ i) : ℕ) : R) * K i j) * f j * g i := by ring
    _ = (((M / Fintype.card (Γ j) : ℕ) : R) * K j i) * f j * g i := by rw [hbal i j]
    _ = ((M / Fintype.card (Γ j) : ℕ) : R) * f j * (K j i * g i) := by ring

/-- Exact Petersson symmetry of the complex `algModFormHeckeOp` induced by an integer
mass-balanced kernel `K : I → I → ℤ` on `AlgModFormSpace I Γ (fun _ ↦ 1)`. -/
theorem algModFormHeckeOp_isSymmetric_of_massBalanced {M : ℕ} (hM_pos : 0 < M)
    (hM : ∀ i : I, Fintype.card (Γ i) ∣ M) {K : I → I → ℤ}
    (hbal : ∀ i j : I,
      ((M / Fintype.card (Γ i) : ℕ) : ℤ) * K i j =
        ((M / Fintype.card (Γ j) : ℕ) : ℤ) * K j i) :
    (algModFormHeckeOp I Γ (fun _ ↦ (1 : Γ _ →* Module.End ℂ ℂ))
      (fun i j ↦ ((K i j : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)))).IsSymmetric := by
  intro f g
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hdiv : ∀ k : I, ((M / Fintype.card (Γ k) : ℕ) : ℂ) =
      (M : ℂ) * (Fintype.card (Γ k) : ℂ)⁻¹ := fun k ↦ by
    have : Nonempty (Γ k) := ⟨1⟩
    have hne : (Fintype.card (Γ k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmulC : ((M / Fintype.card (Γ k) : ℕ) : ℂ) * (Fintype.card (Γ k) : ℂ) = (M : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel (hM k)
    rw [← hmulC]
    field_simp [hne]
  have hscalar : ∀ i j : I, (Fintype.card (Γ i) : ℂ)⁻¹ * (K i j : ℂ) =
      (Fintype.card (Γ j) : ℂ)⁻¹ * (K j i : ℂ) := fun i j ↦ by
    have hbalC : ((M / Fintype.card (Γ i) : ℕ) : ℂ) * (K i j : ℂ) =
        ((M / Fintype.card (Γ j) : ℕ) : ℂ) * (K j i : ℂ) := by
      have h := congrArg (Int.cast : ℤ → ℂ) (hbal i j)
      simpa only [Int.cast_mul, Int.cast_natCast] using h
    rw [hdiv i, hdiv j] at hbalC
    exact mul_left_cancel₀ hM_ne (by linear_combination hbalC)
  have hequiv : IsStabEquivariantKernel I Γ (fun _ ↦ (1 : Γ _ →* Module.End ℂ ℂ))
      (fun i j ↦ ((K i j : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))) :=
    isStabEquivariantKernel_of_left_invariant fun _ _ _ ↦ by
      simp only [MonoidHom.one_apply, Module.End.one_eq_id, LinearMap.id_comp]
  rw [algModFormSpace_inner_eq, algModFormSpace_inner_eq,
    algModFormHeckeOp_apply_toFun_of_equivariant hequiv,
    algModFormHeckeOp_apply_toFun_of_equivariant hequiv,
    peterssonInner_eq_sum_complex, peterssonInner_eq_sum_complex]
  simp only [heckeCorrOp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    map_sum, map_mul, map_intCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  calc (Fintype.card (Γ i) : ℂ)⁻¹ * ((K i j : ℂ) * starRingEnd ℂ (f.toFun j) * g.toFun i)
      = ((Fintype.card (Γ i) : ℂ)⁻¹ * (K i j : ℂ)) * (starRingEnd ℂ (f.toFun j) * g.toFun i) := by
          ring
    _ = ((Fintype.card (Γ j) : ℂ)⁻¹ * (K j i : ℂ)) * (starRingEnd ℂ (f.toFun j) * g.toFun i) := by
          rw [hscalar i j]
    _ = (Fintype.card (Γ j) : ℂ)⁻¹ * (starRingEnd ℂ (f.toFun j) * ((K j i : ℂ) * g.toFun i)) := by
          ring

/-- When `M` is a common multiple of all stabilizer orders $|\Gamma_i|$ with $\ell \nmid M$, the
rational class-set mass `classSetMassRat I Γ` is $\ell$-integral and its scaled self-pairing
`scaledPeterssonBilinear ℤ_[ℓ] I Γ M 1 1` equals
`(M : ℤ_[ℓ]) * padicIntOfRat ℓ (classSetMassRat I Γ) _`. -/
theorem scaledPeterssonBilinear_one_one_eq_mass {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {M : ℕ}
    (hM : ∀ i : I, Fintype.card (Γ i) ∣ M) (hM_ndvd : ¬ ℓ ∣ M) :
    ∃ hmass_int : ¬ ℓ ∣ (classSetMassRat I Γ).den,
      scaledPeterssonBilinear ℤ_[ℓ] I Γ M (fun _ ↦ 1) (fun _ ↦ 1) =
        (M : ℤ_[ℓ]) * padicIntOfRat ℓ (classSetMassRat I Γ) hmass_int := by
  have hQ_eq : (M : ℚ) * classSetMassRat I Γ =
      ((∑ i : I, M / Fintype.card (Γ i) : ℕ) : ℚ) := by
    rw [classSetMassRat, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : Nonempty (Γ i) := ⟨1⟩
    have hne : (Fintype.card (Γ i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmulQ : ((M / Fintype.card (Γ i) : ℕ) : ℚ) * (Fintype.card (Γ i) : ℚ) = (M : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hM i)
    rw [← hmulQ]
    field_simp [hne]
  have hmass_int : ¬ ℓ ∣ (classSetMassRat I Γ).den := by
    intro hdvd
    let S : ℕ := ∑ i : I, M / Fintype.card (Γ i)
    have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ hM_ndvd (h0 ▸ dvd_zero ℓ)
    have hq_div : classSetMassRat I Γ = (S : ℚ) / (M : ℚ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hM_pos.ne'), mul_comm]
      exact hQ_eq
    rw [hq_div, div_eq_mul_inv] at hdvd
    have hmul := dvd_trans hdvd (Rat.mul_den_dvd (S : ℚ) (M : ℚ)⁻¹)
    rw [Rat.den_natCast, one_mul, Rat.inv_natCast_den_of_pos hM_pos] at hmul
    exact hM_ndvd hmul
  refine ⟨hmass_int, ?_⟩
  apply PadicInt.ext
  rw [PadicInt.coe_mul, PadicInt.coe_natCast, coe_padicIntOfRat]
  simp only [scaledPeterssonBilinear_apply, mul_one, ← Nat.cast_sum, PadicInt.coe_natCast]
  have hQ_cast : ((M : ℚ) : ℚ_[ℓ]) * (classSetMassRat I Γ : ℚ_[ℓ]) =
      (((∑ i : I, M / Fintype.card (Γ i) : ℕ) : ℚ) : ℚ_[ℓ]) := by
    rw [← Rat.cast_mul, hQ_eq]
  simpa only [Rat.cast_natCast] using hQ_cast.symm

/-- **Definite Unitary Algebraic Modular Form Mass Congruence Lower Bound**:
for a nonempty finite class set $(I, \Gamma)$ with stabilizer common multiple $M$ ($\ell \nmid M$)
and a pairwise commuting family of mass-balanced $\mathbb{Z}_\ell$-Hecke correspondence kernels
$K_h$ whose row sums equal the Eisenstein eigenvalues $\lambda_{\mathrm{Eis}}(h)$, the cuspidal
Hecke ring $\mathbb{T}_{\mathrm{cusp}}$ acting on the Petersson-orthogonal space
$S = \mathbf{1}^\perp \subseteq (I \to \mathbb{Z}_\ell)$ satisfies
$$v_\ell(\mathrm{mass}(I, \Gamma)) \le
    \mathrm{length}_{\mathbb{Z}_\ell}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}}).$$ -/
theorem definiteAlgModForm_mass_le_length_cuspidalHeckeQuot [Nonempty I]
    {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} (hM : ∀ i : I, Fintype.card (Γ i) ∣ M) (hM_ndvd : ¬ ℓ ∣ M)
    {ℋ : Type*} (K : ℋ → I → I → ℤ_[ℓ]) (eig : ℋ → ℤ_[ℓ])
    (hbal : ∀ (h : ℋ) (i j : I),
      ((M / Fintype.card (Γ i) : ℕ) : ℤ_[ℓ]) * K h i j =
        ((M / Fintype.card (Γ j) : ℕ) : ℤ_[ℓ]) * K h j i)
    (hrow : ∀ (h : ℋ) (i : I), ∑ j : I, K h i j = eig h)
    (hcomm : Congruence.IsCommutingFamily (fun h : ℋ ↦ integralHeckeCorrOp (K h))) :
    let B := scaledPeterssonBilinear ℤ_[ℓ] I Γ M
    let E : I → ℤ_[ℓ] := fun _ ↦ 1
    let T_op : ℋ → ((I → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (I → ℤ_[ℓ])) := fun h ↦ integralHeckeCorrOp (K h)
    have hE_eig : Congruence.IsHeckeEigenform T_op eig E := fun h ↦
      funext fun i ↦ by simp only [T_op, E, integralHeckeCorrOp_apply, mul_one, Pi.smul_apply,
        smul_eq_mul, hrow h i]
    have hB_eig : ∀ h x, B E (T_op h x) = eig h * B E x :=
      bilinear_eig_of_adjoint B (fun h x y ↦ scaledPeterssonBilinear_integralHeckeCorrOp_symm
        (hbal h) x y) hE_eig
    let hpres := isCuspidalPreserving_of_bilinear_eig B hB_eig
    ∃ hmass_int : ¬ ℓ ∣ (classSetMassRat I Γ).den,
      Congruence.eisensteinCongruenceIdeal (B E) T_op hpres eig ≤
          Ideal.span {padicIntOfRat ℓ (classSetMassRat I Γ) hmass_int} ∧
        IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ (classSetMassRat I Γ) hmass_int) ≤
          Module.length ℤ_[ℓ]
            (CuspidalHeckeRing (B E) T_op hpres hcomm ⧸
              cuspidalEisensteinIdeal (B E) T_op hpres hcomm eig) := by
  intro B E T_op hE_eig hB_eig hpres
  classical
  obtain ⟨hmass_int, hB_mass⟩ := scaledPeterssonBilinear_one_one_eq_mass (ℓ := ℓ) hM hM_ndvd
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let E_dual : I → ℤ_[ℓ] := fun i ↦ if i = i₀ then 1 else 0
  have hdual_val : B E E_dual = ((M / Fintype.card (Γ i₀) : ℕ) : ℤ_[ℓ]) := by
    simp only [B, E, E_dual, scaledPeterssonBilinear_apply, mul_one, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiv_ndvd : ¬ ℓ ∣ (M / Fintype.card (Γ i₀)) := fun hd ↦
    hM_ndvd (dvd_trans hd (Nat.div_dvd_of_dvd (hM i₀)))
  have hdual_unit : IsUnit (B E E_dual) := by
    rw [hdual_val]
    exact PadicInt.isUnit_natCast_iff.mpr hdiv_ndvd
  let ψ : (I → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] ℤ_[ℓ] := LinearMap.proj i₀
  have hψ_unit : IsUnit (ψ E) := isUnit_one
  obtain ⟨hle, hlen⟩ :=
    addVal_selfPairing_le_length_bilinearOrthogonalHeckeQuot B hcomm hE_eig hB_eig hdual_unit ψ
      hψ_unit
  have hM_unit : IsUnit (M : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.mpr hM_ndvd
  have hspan_eq : Ideal.span {B E E} =
      Ideal.span {padicIntOfRat ℓ (classSetMassRat I Γ) hmass_int} := by
    rw [hB_mass, Ideal.span_singleton_eq_span_singleton]
    obtain ⟨uM, huM⟩ := hM_unit
    exact ⟨uM⁻¹, by rw [← huM, mul_comm (uM : ℤ_[ℓ]), mul_assoc, Units.mul_inv, mul_one]⟩
  have hval_eq : IsDiscreteValuationRing.addVal ℤ_[ℓ] (B E E) =
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ (classSetMassRat I Γ) hmass_int) := by
    rw [hB_mass, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hM_unit, zero_add]
  refine ⟨hmass_int, ?_, ?_⟩
  · rwa [← hspan_eq]
  · rwa [← hval_eq]

/-- **Definite Unitary Dirichlet $L$-Value Congruence Lower Bound**:
under the hypotheses of `definiteAlgModForm_mass_le_length_cuspidalHeckeQuot`, whenever the
rational class-set mass matches an $\ell$-adic unit multiple of the special Dirichlet $L$-value,
`classSetMassRat I Γ = c * dirichletLValueNegInt k χ` with $\ell \nmid c.\mathrm{den}$ and
$\ell \nmid c.\mathrm{num}.\mathrm{natAbs}$, we obtain unconditionally
$$v_\ell(L(1 - k, \chi)) \le
    \mathrm{length}_{\mathbb{Z}_\ell}(\mathbb{T}_{\mathrm{cusp}} / I_{\mathrm{Eis}})$$
together with non-triviality and exact length $m$ of
$\mathbb{T}_{\mathrm{cusp}} / (\ell^m, I_{\mathrm{Eis}})$ for all
$1 \le m \le v_\ell(L(1 - k, \chi))$. -/
theorem definiteAlgModForm_dirichletLValue_le_length_cuspidalHeckeQuot [Nonempty I]
    {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} [NeZero N] {k : ℕ} {χ : DirichletCharacter ℚ N}
    (hint : ¬ ℓ ∣ (dirichletLValueNegInt k χ).den)
    {M : ℕ} (hM : ∀ i : I, Fintype.card (Γ i) ∣ M) (hM_ndvd : ¬ ℓ ∣ M)
    {c : ℚ} (hc_den : ¬ ℓ ∣ c.den) (hc_num : ¬ ℓ ∣ c.num.natAbs)
    (hmass_L : classSetMassRat I Γ = c * dirichletLValueNegInt k χ)
    {ℋ : Type*} (K : ℋ → I → I → ℤ_[ℓ]) (eig : ℋ → ℤ_[ℓ])
    (hbal : ∀ (h : ℋ) (i j : I),
      ((M / Fintype.card (Γ i) : ℕ) : ℤ_[ℓ]) * K h i j =
        ((M / Fintype.card (Γ j) : ℕ) : ℤ_[ℓ]) * K h j i)
    (hrow : ∀ (h : ℋ) (i : I), ∑ j : I, K h i j = eig h)
    (hcomm : Congruence.IsCommutingFamily (fun h : ℋ ↦ integralHeckeCorrOp (K h))) :
    let B := scaledPeterssonBilinear ℤ_[ℓ] I Γ M
    let E : I → ℤ_[ℓ] := fun _ ↦ 1
    let T_op : ℋ → ((I → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] (I → ℤ_[ℓ])) := fun h ↦ integralHeckeCorrOp (K h)
    have hE_eig : Congruence.IsHeckeEigenform T_op eig E := fun h ↦
      funext fun i ↦ by simp only [T_op, E, integralHeckeCorrOp_apply, mul_one, Pi.smul_apply,
        smul_eq_mul, hrow h i]
    have hB_eig : ∀ h x, B E (T_op h x) = eig h * B E x :=
      bilinear_eig_of_adjoint B (fun h x y ↦ scaledPeterssonBilinear_integralHeckeCorrOp_symm
        (hbal h) x y) hE_eig
    let hpres := isCuspidalPreserving_of_bilinear_eig B hB_eig
    let 𝕋 := CuspidalHeckeRing (B E) T_op hpres hcomm
    let I_Eis := cuspidalEisensteinIdeal (B E) T_op hpres hcomm eig
    padicValLValue ℓ k χ hint ≤ Module.length ℤ_[ℓ] (𝕋 ⧸ I_Eis) ∧
      ∀ (m : ℕ), 1 ≤ m → (m : ℕ∞) ≤ padicValLValue ℓ k χ hint →
        let Qm := 𝕋 ⧸ (Ideal.span {algebraMap ℤ_[ℓ] 𝕋 ((ℓ : ℤ_[ℓ]) ^ m)} ⊔ I_Eis)
        Nontrivial Qm ∧
          Module.length ℤ_[ℓ] Qm = (m : ℕ∞) ∧
          ∃ φ : 𝕋 →ₐ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}),
            Function.Surjective φ ∧
              ∀ h : ℋ, φ (cuspidalHeckeRingGen (B E) T_op hpres hcomm h) =
                Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (eig h) := by
  intro B E T_op hE_eig hB_eig hpres 𝕋 I_Eis
  obtain ⟨hmass_int, hle_mass, hlen_mass⟩ :=
    definiteAlgModForm_mass_le_length_cuspidalHeckeQuot (ℓ := ℓ) hM hM_ndvd K eig hbal hrow hcomm
  have hmass_prod :
      padicIntOfRat ℓ (classSetMassRat I Γ) hmass_int =
        padicIntOfRat ℓ c hc_den * padicLValueInt ℓ k χ hint := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, coe_padicIntOfRat, coe_padicIntOfRat, coe_padicLValueInt, hmass_L,
      Rat.cast_mul]
  have hc_unit : IsUnit (padicIntOfRat ℓ c hc_den) :=
    isUnit_padicIntOfRat_of_not_dvd hc_den hc_num
  have hval_mass :
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ (classSetMassRat I Γ) hmass_int) =
        padicValLValue ℓ k χ hint := by
    rw [hmass_prod, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hc_unit, zero_add, padicValLValue_def]
  rw [hval_mass] at hlen_mass
  refine ⟨hlen_mass, fun m hm1 hm_le ↦ ?_⟩
  have hπ : Irreducible (ℓ : ℤ_[ℓ]) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    exact PadicInt.maximalIdeal_eq_span_p
  have hm_mass :
      (m : ℕ∞) ≤
        IsDiscreteValuationRing.addVal ℤ_[ℓ] (padicIntOfRat ℓ (classSetMassRat I Γ) hmass_int) := by
    rwa [hval_mass]
  obtain ⟨_, hlen_Qm, hφ, hnt⟩ :=
    nontrivial_cuspidalHeckeQuot_pow_eisenstein (hcomm := hcomm) hπ hle_mass hm_mass
  exact ⟨(hnt hm1).1, hlen_Qm, hφ⟩

end DefiniteAlgModFormBridge

end PaperLib.NumberTheory.Automorphic.UnitaryEisensteinCongruence
