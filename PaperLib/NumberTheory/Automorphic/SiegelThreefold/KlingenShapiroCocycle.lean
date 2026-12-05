/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.ShapiroGaloisSeed
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Divisible $\ell$-adic Tate Twists, Rigid Shapiro Subcarriers, and Tensor Cohomology

Constructs the Galois-cohomological foundation for the Klingen--Eisenstein Selmer comparison under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Concrete Divisible $\ell$-adic Tate Twists and Plus Selmer Submodules**: defines the smooth
   discrete Galois module `DivisibleTateTwist ℓ χ j` on $\mathbb{Q}_\ell / \mathbb{Z}_\ell$ with
   $\chi^j$ action, equips continuous `H1 G M` with its canonical `R`-module structure
   `moduleH1Discrete`, constructs the canonical lift-independent `Gal(E / ℚ)` conjugation action
   `galConjActionH1`, and defines `plusSelmerSubmodule` and `localTrivialTateSelmer` inside
   `ContCohomology.H1 (Field.absoluteGaloisGroup E) (DivisibleTateTwist ...)`.
2. **Rigid Shapiro Subcarriers and Odd Isotypic Decomposition**: defines
   `IsPlusShaShapiroSubcarrier`, proves full `Gal(E / ℚ)`-equivariance of `j_gal` on `W` for
   abelian CM fields (`j_gal_equivariant_of_isPlusShaShapiroSubcarrier`), and establishes
   `exists_shapiroOddIsotypic_plusSelmer`.
3. **Twisted Divisible Tate Modules and Finite-Free Tensor Cohomology Comparison**: defines
   `TwistedDivisibleTate ℓ R χ_cyc j χ_tw` on $R \otimes_{\mathbb{Z}_\ell} (\mathbb{Q}_\ell /
   \mathbb{Z}_\ell)$, proves smoothness for locally constant $\chi_{\mathrm{tw}}$, and constructs
   the canonical $R$-linear isomorphism `tensorH1Equiv` identifying
   $R \otimes_{\mathbb{Z}_\ell} H^1(G, \mathbb{Q}_\ell / \mathbb{Z}_\ell(\chi^j))$ with
   $H^1(G, R \otimes_{\mathbb{Z}_\ell} \mathbb{Q}_\ell / \mathbb{Z}_\ell(\chi^j))$.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  *Astérisque* **324**, Société Mathématique de France, Paris, 2009, Chapters 1 and 8.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  323, Springer, Berlin, 2008, Chapter I (§§5–6).
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer, 1997, Chapters 4–5.
-/

public section

noncomputable section

open NumberField TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4
open scoped BigOperators IsMulCommutative NumberField TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle

/-! ### 1. Concrete Divisible $\ell$-adic Tate Twists, `R`-Linear `H¹`, and `Gal(E/ℚ)` Action -/

section DivisibleTateTwistSection

/-- Underlying divisible $\ell$-adic quotient $\mathbb{Q}_\ell / \mathbb{Z}_\ell$. -/
abbrev DivisiblePadicQuot (ℓ : ℕ) [Fact ℓ.Prime] : Type :=
  ℚ_[ℓ] ⧸ (1 : Submodule ℤ_[ℓ] ℚ_[ℓ])

/-- Discrete smooth divisible $\ell$-adic Tate twist $\mathbb{Q}_\ell / \mathbb{Z}_\ell(\chi^j)$
for a continuous $\ell$-adic character $\chi : G \to \mathbb{Z}_\ell^\times$ and integer twist
weight $j$. -/
@[ext]
structure DivisibleTateTwist (ℓ : ℕ) [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) : Type where
  /-- Underlying class in $\mathbb{Q}_\ell / \mathbb{Z}_\ell$. -/
  val : DivisiblePadicQuot ℓ

section DivisibleTateTwistInstances

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ}

instance : Zero (DivisibleTateTwist ℓ χ j) := ⟨⟨0⟩⟩

instance : Add (DivisibleTateTwist ℓ χ j) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (DivisibleTateTwist ℓ χ j) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (DivisibleTateTwist ℓ χ j) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : SMul ℕ (DivisibleTateTwist ℓ χ j) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (DivisibleTateTwist ℓ χ j) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance : AddCommGroup (DivisibleTateTwist ℓ χ j) :=
  Function.Injective.addCommGroup DivisibleTateTwist.val (fun _ _ ↦ DivisibleTateTwist.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : SMul ℤ_[ℓ] (DivisibleTateTwist ℓ χ j) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance : Module ℤ_[ℓ] (DivisibleTateTwist ℓ χ j) where
  one_smul x := DivisibleTateTwist.ext (one_smul ℤ_[ℓ] x.val)
  mul_smul a b x := DivisibleTateTwist.ext (mul_smul a b x.val)
  smul_zero a := DivisibleTateTwist.ext (smul_zero a)
  smul_add a x y := DivisibleTateTwist.ext (smul_add a x.val y.val)
  add_smul a b x := DivisibleTateTwist.ext (add_smul a b x.val)
  zero_smul x := DivisibleTateTwist.ext (zero_smul ℤ_[ℓ] x.val)

instance : TopologicalSpace (DivisibleTateTwist ℓ χ j) := ⊥

instance : DiscreteTopology (DivisibleTateTwist ℓ χ j) := ⟨rfl⟩

instance : IsTopologicalAddGroup (DivisibleTateTwist ℓ χ j) := inferInstance

instance : SMul G (DivisibleTateTwist ℓ χ j) :=
  ⟨fun g x ↦ ⟨(((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • x.val⟩⟩

/-- Pointwise evaluation of the Galois action on `DivisibleTateTwist`. -/
@[simp]
theorem DivisibleTateTwist.val_smul (g : G) (x : DivisibleTateTwist ℓ χ j) :
    (g • x).val = (((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • x.val := rfl

instance : DistribMulAction G (DivisibleTateTwist ℓ χ j) where
  one_smul x := DivisibleTateTwist.ext <| by simp [DivisibleTateTwist.val_smul]
  mul_smul g h x := DivisibleTateTwist.ext <| by
    simp only [DivisibleTateTwist.val_smul, map_mul, mul_zpow, Units.val_mul, mul_smul]
  smul_zero g := DivisibleTateTwist.ext (smul_zero _)
  smul_add g x y := DivisibleTateTwist.ext (smul_add _ x.val y.val)

instance : SMulCommClass G ℤ_[ℓ] (DivisibleTateTwist ℓ χ j) where
  smul_comm g z x := DivisibleTateTwist.ext <| by
    simp only [DivisibleTateTwist.val_smul]
    change (((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • (z • x.val) =
      z • ((((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • x.val)
    rw [smul_smul, smul_smul, mul_comm]

instance : SMulCommClass ℤ_[ℓ] G (DivisibleTateTwist ℓ χ j) :=
  SMulCommClass.symm G ℤ_[ℓ] (DivisibleTateTwist ℓ χ j)

/-- Every element of `ℚ_[ℓ] ⧸ ℤ_[ℓ]` is annihilated by some prime power `(ℓ : ℤ_[ℓ]) ^ n`. -/
theorem exists_pow_smul_eq_zero_divisiblePadicQuot (x : DivisiblePadicQuot ℓ) :
    ∃ n : ℕ, ((ℓ : ℤ_[ℓ]) ^ n) • x = 0 := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  by_cases hq : q = 0
  · exact ⟨0, by rw [hq, pow_zero, one_smul]; rfl⟩
  · refine ⟨(-q.valuation).toNat, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
    have hnorm_le : ‖((ℓ : ℤ_[ℓ]) ^ (-q.valuation).toNat) • q‖ ≤ 1 := by
      have hp_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Fact.out : ℓ.Prime).pos
      have hsmul : ((ℓ : ℤ_[ℓ]) ^ (-q.valuation).toNat) • q =
          (ℓ : ℚ_[ℓ]) ^ (-q.valuation).toNat * q := by
        change ((((ℓ : ℤ_[ℓ]) ^ (-q.valuation).toNat : ℤ_[ℓ]) : ℚ_[ℓ])) * q = _
        simp
      rw [hsmul, norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hq,
        inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hp_pos.ne',
        show (-((-q.valuation).toNat : ℤ) + -q.valuation) =
          -(q.valuation + ((-q.valuation).toNat : ℤ)) by ring]
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_le) (by omega)
    exact ⟨⟨((ℓ : ℤ_[ℓ]) ^ (-q.valuation).toNat) • q, hnorm_le⟩, rfl⟩

/-- Smoothness (continuity of the `G`-action) of `DivisibleTateTwist ℓ χ j`. -/
instance : ContinuousSMul G (DivisibleTateTwist ℓ χ j) := by
  refine ⟨continuous_discrete_rng.mpr fun y ↦ ?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨g₀, x₀⟩ hg₀
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_divisiblePadicQuot (ℓ := ℓ) x₀.val
  have hcont_pow : Continuous (fun g : G ↦ ((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) :=
    Units.continuous_val.comp ((continuous_zpow j).comp χ.continuous)
  let f : G → ZMod (ℓ ^ n) := fun g ↦ PadicInt.toZModPow n (((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))
  have hf_open : IsOpen (f ⁻¹' {f g₀}) :=
    (isOpen_discrete {f g₀}).preimage ((PadicInt.continuous_toZModPow n).comp hcont_pow)
  refine Filter.mem_of_superset ((hf_open.prod (isOpen_discrete {x₀})).mem_nhds ⟨rfl, rfl⟩) ?_
  rintro ⟨g, x⟩ ⟨hg, hx⟩
  have hxeq : x = x₀ := Set.mem_singleton_iff.mp hx
  subst hxeq
  change g • x = y
  have hdiff : (((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - (((χ g₀ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) ∈
      Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hg
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hdiff
  have heq : g • x = g₀ • x := DivisibleTateTwist.ext <| by
    simp only [DivisibleTateTwist.val_smul]
    apply sub_eq_zero.mp
    rw [← sub_smul, hc, mul_comm, mul_smul, hn, smul_zero]
  exact heq.trans hg₀

end DivisibleTateTwistInstances

/-! ### Canonical `R`-Module Structure on Explicit Continuous `H¹` -/

section LinearH1

/-- Equivariant scalar multiplication `r • ·` on a discrete `R`-module commuting with `G`. -/
@[expose]
def scalarCoeffHom {R G M : Type*} [CommRing R] [Monoid G] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] (r : R) : M →+[G] M where
  toFun m := r • m
  map_zero' := smul_zero r
  map_add' m₁ m₂ := smul_add r m₁ m₂
  map_smul' g m := (smul_comm g r m).symm

/-- Equivariance of `scalarCoeffHom r` along `ContinuousMonoidHom.id G`. -/
theorem scalarCoeffHom_smul_id {R G M : Type*} [CommRing R] [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (r : R) (g : G) (m : M) :
    (scalarCoeffHom (G := G) r).toAddMonoidHom ((ContinuousMonoidHom.id G) g • m) =
      g • (scalarCoeffHom (G := G) r).toAddMonoidHom m :=
  (smul_comm g r m).symm

/-- Scalar multiplication by `R` on explicit continuous `H1 G M` for a discrete `R`-module `M`. -/
@[expose]
def smulH1Discrete {R G M : Type*} [CommRing R] [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Module R M]
    [DistribMulAction G M] [ContinuousSMul G M] [SMulCommClass G R M]
    (r : R) (x : H1 G M) : H1 G M :=
  explicitMap1 G M G M (ContinuousMonoidHom.id G) (scalarCoeffHom (G := G) r).toAddMonoidHom
    continuous_of_discreteTopology (scalarCoeffHom_smul_id r) x

/-- On a cocycle class, `smulH1Discrete r` scales values pointwise by `r`. -/
theorem smulH1Discrete_mk {R G M : Type*} [CommRing R] [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Module R M]
    [DistribMulAction G M] [ContinuousSMul G M] [SMulCommClass G R M]
    (r : R) (c : Z1 G M) :
    smulH1Discrete r (c : H1 G M) =
      (cocyclesMap1 G M G M (ContinuousMonoidHom.id G)
        (scalarCoeffHom (G := G) r).toAddMonoidHom continuous_of_discreteTopology
        (scalarCoeffHom_smul_id r) c : H1 G M) :=
  explicitMap1_mk G M G M (ContinuousMonoidHom.id G) (scalarCoeffHom (G := G) r).toAddMonoidHom
    continuous_of_discreteTopology (scalarCoeffHom_smul_id r) c

/-- Canonical `Module R (H1 G M)` for any discrete `R`-module `M` with commuting `G`-action. -/
@[expose, instance_reducible]
def moduleH1Discrete (R G M : Type*) [CommRing R] [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Module R M]
    [DistribMulAction G M] [ContinuousSMul G M] [SMulCommClass G R M] :
    Module R (H1 G M) where
  smul := smulH1Discrete
  one_smul x := by
    induction x using QuotientAddGroup.induction_on with | _ c =>
    change smulH1Discrete (1 : R) (c : H1 G M) = (c : H1 G M)
    rw [smulH1Discrete_mk]
    refine congrArg (H1pi G M) (Subtype.ext (funext fun g ↦ ?_))
    rw [cocyclesMap1_apply]
    exact one_smul R (c.1 g)
  mul_smul r s x := by
    induction x using QuotientAddGroup.induction_on with | _ c =>
    change smulH1Discrete (r * s) (c : H1 G M) =
      smulH1Discrete r (smulH1Discrete s (c : H1 G M))
    rw [smulH1Discrete_mk, smulH1Discrete_mk, smulH1Discrete_mk]
    refine congrArg (H1pi G M) (Subtype.ext (funext fun g ↦ ?_))
    rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
    exact mul_smul r s (c.1 g)
  smul_zero r := by
    change explicitMap1 G M G M (ContinuousMonoidHom.id G)
      (scalarCoeffHom (G := G) r).toAddMonoidHom continuous_of_discreteTopology
      (scalarCoeffHom_smul_id r) 0 = 0
    exact map_zero _
  smul_add r x y := by
    change explicitMap1 G M G M (ContinuousMonoidHom.id G)
        (scalarCoeffHom (G := G) r).toAddMonoidHom continuous_of_discreteTopology
        (scalarCoeffHom_smul_id r) (x + y) =
      explicitMap1 G M G M (ContinuousMonoidHom.id G)
        (scalarCoeffHom (G := G) r).toAddMonoidHom continuous_of_discreteTopology
        (scalarCoeffHom_smul_id r) x +
      explicitMap1 G M G M (ContinuousMonoidHom.id G)
        (scalarCoeffHom (G := G) r).toAddMonoidHom continuous_of_discreteTopology
        (scalarCoeffHom_smul_id r) y
    exact map_add _ x y
  add_smul r s x := by
    induction x using QuotientAddGroup.induction_on with | _ c =>
    change smulH1Discrete (r + s) (c : H1 G M) =
      smulH1Discrete r (c : H1 G M) + smulH1Discrete s (c : H1 G M)
    rw [smulH1Discrete_mk, smulH1Discrete_mk, smulH1Discrete_mk]
    change H1pi G M _ = H1pi G M _ + H1pi G M _
    rw [← map_add]
    refine congrArg (H1pi G M) (Subtype.ext (funext fun g ↦ ?_))
    rw [AddSubgroup.coe_add, Pi.add_apply, cocyclesMap1_apply, cocyclesMap1_apply,
      cocyclesMap1_apply]
    exact add_smul r s (c.1 g)
  zero_smul x := by
    induction x using QuotientAddGroup.induction_on with | _ c =>
    change smulH1Discrete (0 : R) (c : H1 G M) = 0
    rw [smulH1Discrete_mk]
    change H1pi G M _ = H1pi G M 0
    refine congrArg (H1pi G M) (Subtype.ext (funext fun g ↦ ?_))
    rw [cocyclesMap1_apply]
    exact zero_smul R (c.1 g)

/-- `explicitMap1` along an `R`-linear coefficient map is `R`-linear for `moduleH1Discrete`. -/
@[expose]
def explicitLinearMap1 {R G M H N : Type*} [CommRing R]
    [Monoid G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [Module R M] [DistribMulAction G M] [ContinuousSMul G M] [SMulCommClass G R M]
    [Monoid H] [TopologicalSpace H] [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [Module R N] [DistribMulAction H N] [ContinuousSMul H N] [SMulCommClass H R N]
    (φ : H →ₜ* G) (f : M →ₗ[R] N) (hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    let _ : Module R (H1 G M) := moduleH1Discrete R G M
    let _ : Module R (H1 H N) := moduleH1Discrete R H N
    H1 G M →ₗ[R] H1 H N := by
  let _ : Module R (H1 G M) := moduleH1Discrete R G M
  let _ : Module R (H1 H N) := moduleH1Discrete R H N
  have hφ' : ∀ (h : H) (m : M), f.toAddMonoidHom (φ h • m) = h • f.toAddMonoidHom m := hφ
  exact
    { toFun := explicitMap1 G M H N φ f.toAddMonoidHom continuous_of_discreteTopology hφ'
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        induction x using QuotientAddGroup.induction_on with | _ c =>
        change explicitMap1 G M H N φ f.toAddMonoidHom continuous_of_discreteTopology hφ'
            (smulH1Discrete r (c : H1 G M)) =
          smulH1Discrete r (explicitMap1 G M H N φ f.toAddMonoidHom
            continuous_of_discreteTopology hφ' (c : H1 G M))
        rw [smulH1Discrete_mk, explicitMap1_mk, explicitMap1_mk, smulH1Discrete_mk]
        refine congrArg (H1pi H N) (Subtype.ext (funext fun h ↦ ?_))
        rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
        exact f.map_smul r (c.1 (φ h)) }

end LinearH1

/-- Global continuous Galois cohomology $H^1(G_E, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j))$ of a
field `E`. -/
abbrev galDivisibleTateH1 (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] (j : ℤ) : Type _ :=
  H1 (Field.absoluteGaloisGroup E)
    (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) j)

instance instModuleGalDivisibleTateH1 (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] (j : ℤ) :
    Module ℤ_[ℓ] (galDivisibleTateH1 ℓ E j) :=
  moduleH1Discrete ℤ_[ℓ] (Field.absoluteGaloisGroup E)
    (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) j)

/-! ### Canonical `Gal(E / ℚ)` Conjugation Action on `galDivisibleTateH1` -/

/-- Lift of a finite Galois automorphism `σ : E ≃ₐ[ℚ] E` to `AlgebraicClosure E`. -/
theorem exists_algEquiv_lift_algebraicClosure.{u} (E : Type u) [Field E] [NumberField E]
    (σ : E ≃ₐ[ℚ] E) :
    ∃ τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E,
      ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
        algebraMap E (AlgebraicClosure E) (σ a) := by
  have _ : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  have _ : Algebra.IsAlgebraic E (AlgebraicClosure E) := AlgebraicClosure.isAlgebraic E
  have _ : Algebra.IsAlgebraic ℚ (AlgebraicClosure E) :=
    Algebra.IsAlgebraic.trans (R := ℚ) (S := E) (A := AlgebraicClosure E)
  obtain ⟨fQ, hfQ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := E) (E := AlgebraicClosure E) (M := AlgebraicClosure E)
    ((IsScalarTower.toAlgHom ℚ E (AlgebraicClosure E)).comp σ.toAlgHom)
  exact ⟨AlgEquiv.ofBijective fQ (Algebra.IsAlgebraic.algHom_bijective fQ),
    fun a ↦ DFunLike.congr_fun hfQ a⟩

/-- Inverse conjugation homomorphism `g ↦ τ⁻¹ g τ` on `Field.absoluteGaloisGroup E` along a lift
`τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E` of `σ : E ≃ₐ[ℚ] E`. -/
@[expose]
def conjGalMonoidHom.{u} (E : Type u) [Field E] [NumberField E]
    (σ : E ≃ₐ[ℚ] E) (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ : ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a)) :
    Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E where
  toFun g :=
    let g' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := g
    { τ.toRingEquiv.trans (g'.toRingEquiv.trans τ.symm.toRingEquiv) with
      commutes' := fun a ↦ by
        change τ.symm (g' (τ (algebraMap E (AlgebraicClosure E) a))) =
          algebraMap E (AlgebraicClosure E) a
        rw [hτ a, g'.commutes, ← hτ a, τ.symm_apply_apply] }
  map_one' := AlgEquiv.ext fun x ↦ τ.symm_apply_apply x
  map_mul' g₁ g₂ := AlgEquiv.ext fun x ↦ by
    let g₁' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := g₁
    let g₂' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := g₂
    change τ.symm (g₁' (g₂' (τ x))) = τ.symm (g₁' (τ (τ.symm (g₂' (τ x)))))
    rw [τ.apply_symm_apply]

/-- Continuity of `conjGalMonoidHom` for the Krull topology on `Field.absoluteGaloisGroup E`. -/
theorem continuous_conjGalMonoidHom.{u} (E : Type u) [Field E] [NumberField E]
    (σ : E ≃ₐ[ℚ] E) (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ : ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a)) :
    Continuous (conjGalMonoidHom E σ τ hτ) := by
  apply continuous_of_continuousAt_one (conjGalMonoidHom E σ τ hτ)
  rw [ContinuousAt, map_one]
  refine ((galGroupBasis E (AlgebraicClosure E)).nhds_one_hasBasis.tendsto_iff
    (galGroupBasis E (AlgebraicClosure E)).nhds_one_hasBasis).mpr ?_
  rintro _ ⟨_, ⟨F, hF : FiniteDimensional E F, rfl⟩, rfl⟩
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element E F
  let F' : IntermediateField E (AlgebraicClosure E) :=
    IntermediateField.adjoin E {τ (β : AlgebraicClosure E)}
  have hF' : FiniteDimensional E F' :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (τ (β : AlgebraicClosure E)))
  let M : IntermediateField E F :=
    { carrier := {y : F | τ (y : AlgebraicClosure E) ∈ F'}
      zero_mem' := by simpa only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, map_zero]
        using F'.zero_mem
      one_mem' := by simpa only [Set.mem_ofPred_eq, OneMemClass.coe_one, map_one] using F'.one_mem
      add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
        simpa only [Set.mem_ofPred_eq, AddMemClass.coe_add, map_add] using F'.add_mem hy₁ hy₂
      mul_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
        simpa only [Set.mem_ofPred_eq, MulMemClass.coe_mul, map_mul] using F'.mul_mem hy₁ hy₂
      inv_mem' := fun {y} hy ↦ by
        change τ (y : AlgebraicClosure E)⁻¹ ∈ F'
        simpa only [map_inv₀] using F'.inv_mem hy
      algebraMap_mem' := fun a ↦ by
        change τ (algebraMap E (AlgebraicClosure E) a) ∈ F'
        simpa only [hτ a] using F'.algebraMap_mem (σ a) }
  have hM_top : M = ⊤ := by
    rw [eq_top_iff, ← hβ, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.mem_adjoin_simple_self E (τ (β : AlgebraicClosure E))
  refine ⟨_, ⟨_, ⟨F', hF', rfl⟩, rfl⟩, fun g hg ⟨y, hy⟩ ↦ ?_⟩
  have hyF' : τ y ∈ F' := (hM_top ▸ IntermediateField.mem_top : (⟨y, hy⟩ : F) ∈ M)
  have hg_fix : (g : Gal(AlgebraicClosure E/E)) (τ y) = τ y := hg ⟨τ y, hyF'⟩
  change τ.symm ((g : Gal(AlgebraicClosure E/E)) (τ y)) = y
  rw [hg_fix, τ.symm_apply_apply]

/-- Continuous inverse-conjugation endomorphism of `Field.absoluteGaloisGroup E`. -/
@[expose]
def conjGalContHom.{u} (E : Type u) [Field E] [NumberField E]
    (σ : E ≃ₐ[ℚ] E) (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ : ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a)) :
    Field.absoluteGaloisGroup E →ₜ* Field.absoluteGaloisGroup E :=
  ⟨conjGalMonoidHom E σ τ hτ, continuous_conjGalMonoidHom E σ τ hτ⟩

/-- Invariance of `localCyclotomicCharacter ℓ E` under `conjGalContHom`. -/
theorem localCyclotomicCharacter_conjGalContHom.{u} (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type u) [Field E] [NumberField E]
    (σ : E ≃ₐ[ℚ] E) (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ : ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a))
    (g : Field.absoluteGaloisGroup E) :
    localCyclotomicCharacter ℓ E (conjGalContHom E σ τ hτ g) =
      localCyclotomicCharacter ℓ E g := by
  rw [localCyclotomicCharacter_apply, localCyclotomicCharacter_apply]
  have hre : ((conjGalContHom E σ τ hτ g : Gal(AlgebraicClosure E/E)).toRingEquiv) =
      τ.toRingEquiv⁻¹ * (g : Gal(AlgebraicClosure E/E)).toRingEquiv * τ.toRingEquiv :=
    RingEquiv.ext fun _ ↦ rfl
  change cyclotomicCharacter (AlgebraicClosure E) ℓ
      (conjGalContHom E σ τ hτ g : Gal(AlgebraicClosure E/E)).toRingEquiv =
    cyclotomicCharacter (AlgebraicClosure E) ℓ (g : Gal(AlgebraicClosure E/E)).toRingEquiv
  rw [hre, map_mul, map_mul, map_inv, mul_comm (cyclotomicCharacter _ _ _)⁻¹, mul_assoc,
    inv_mul_cancel, mul_one]

/-- Coefficient action `m ↦ χ_cyc(τ)^{-e} • m` on `DivisibleTateTwist`. -/
@[expose]
def liftCoeffAddHom.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E] (e : ℕ)
    (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E) :
    DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)) →+
      DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)) where
  toFun m :=
    ⟨(((cyclotomicCharacter (AlgebraicClosure E) ℓ τ.toRingEquiv ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
      m.val)⟩
  map_zero' := DivisibleTateTwist.ext (smul_zero _)
  map_add' a b := DivisibleTateTwist.ext (smul_add _ a.val b.val)

/-- Equivariance of `liftCoeffAddHom` with `conjGalContHom`. -/
theorem liftCoeffAddHom_equiv.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E]
    [NumberField E] (e : ℕ) (σ : E ≃ₐ[ℚ] E)
    (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ : ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a))
    (g : Field.absoluteGaloisGroup E)
    (m : DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ))) :
    liftCoeffAddHom ℓ E e τ (conjGalContHom E σ τ hτ g • m) = g • liftCoeffAddHom ℓ E e τ m := by
  apply DivisibleTateTwist.ext
  change (((cyclotomicCharacter (AlgebraicClosure E) ℓ τ.toRingEquiv ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]) • (((continuousLocalCyclotomicCharacter ℓ E (conjGalContHom E σ τ hτ g) ^
        (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • m.val)) =
    (((continuousLocalCyclotomicCharacter ℓ E g ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
      (((cyclotomicCharacter (AlgebraicClosure E) ℓ τ.toRingEquiv ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) :
        ℤ_[ℓ]) • m.val))
  rw [continuousLocalCyclotomicCharacter_apply, continuousLocalCyclotomicCharacter_apply,
    localCyclotomicCharacter_conjGalContHom, smul_smul, smul_smul, mul_comm]

/-- Lifted `ℤ_[ℓ]`-linear conjugation action on `galDivisibleTateH1 ℓ E (-(e : ℤ))`. -/
@[expose]
def galLiftActH1.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E]
    (e : ℕ) (σ : E ≃ₐ[ℚ] E) (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ : ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a)) :
    galDivisibleTateH1 ℓ E (-(e : ℤ)) →ₗ[ℤ_[ℓ]] galDivisibleTateH1 ℓ E (-(e : ℤ)) where
  toFun := explicitMap1 _ _ _ _ (conjGalContHom E σ τ hτ) (liftCoeffAddHom ℓ E e τ)
    continuous_of_discreteTopology (liftCoeffAddHom_equiv ℓ E e σ τ hτ)
  map_add' := map_add _
  map_smul' z x := by
    induction x using QuotientAddGroup.induction_on with | _ c =>
    change explicitMap1 _ _ _ _ (conjGalContHom E σ τ hτ) (liftCoeffAddHom ℓ E e τ)
        continuous_of_discreteTopology (liftCoeffAddHom_equiv ℓ E e σ τ hτ)
        (smulH1Discrete z (c : H1 _ _)) =
      smulH1Discrete z (explicitMap1 _ _ _ _ (conjGalContHom E σ τ hτ) (liftCoeffAddHom ℓ E e τ)
        continuous_of_discreteTopology (liftCoeffAddHom_equiv ℓ E e σ τ hτ) (c : H1 _ _))
    rw [smulH1Discrete_mk, explicitMap1_mk, explicitMap1_mk, smulH1Discrete_mk]
    refine congrArg (H1pi _ _) (Subtype.ext (funext fun g ↦ DivisibleTateTwist.ext ?_))
    rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
    change _ • (z • (c.1 (conjGalContHom E σ τ hτ g)).val) =
      z • (_ • (c.1 (conjGalContHom E σ τ hτ g)).val)
    rw [smul_smul, smul_smul, mul_comm]

/-- Evaluation of `galLiftActH1` on a continuous `1`-cocycle class. -/
theorem galLiftActH1_mk.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E]
    (e : ℕ) (σ : E ≃ₐ[ℚ] E) (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ : ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a))
    (c : Z1 (Field.absoluteGaloisGroup E)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-(e : ℤ)))) :
    galLiftActH1 ℓ E e σ τ hτ (c : galDivisibleTateH1 ℓ E (-(e : ℤ))) =
      (cocyclesMap1 _ _ _ _ (conjGalContHom E σ τ hτ) (liftCoeffAddHom ℓ E e τ)
        continuous_of_discreteTopology (liftCoeffAddHom_equiv ℓ E e σ τ hτ) c :
        galDivisibleTateH1 ℓ E (-(e : ℤ))) :=
  explicitMap1_mk _ _ _ _ (conjGalContHom E σ τ hτ) (liftCoeffAddHom ℓ E e τ)
    continuous_of_discreteTopology (liftCoeffAddHom_equiv ℓ E e σ τ hτ) c

private theorem galLiftActH1_comp.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E]
    [NumberField E] (e : ℕ) {σ₁ σ₂ : E ≃ₐ[ℚ] E}
    (τ₁ τ₂ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ₁ : ∀ a : E, τ₁ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ₁ a))
    (hτ₂ : ∀ a : E, τ₂ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ₂ a)) :
    (galLiftActH1 ℓ E e σ₁ τ₁ hτ₁).comp (galLiftActH1 ℓ E e σ₂ τ₂ hτ₂) =
      galLiftActH1 ℓ E e (σ₁ * σ₂) (τ₁ * τ₂) (fun a ↦ by
        change τ₁ (τ₂ (algebraMap E (AlgebraicClosure E) a)) = _
        rw [hτ₂ a, hτ₁ (σ₂ a)]; rfl) := by
  ext x
  induction x using QuotientAddGroup.induction_on with | _ c =>
  change galLiftActH1 ℓ E e σ₁ τ₁ hτ₁ (galLiftActH1 ℓ E e σ₂ τ₂ hτ₂ (c : H1 _ _)) =
    galLiftActH1 ℓ E e (σ₁ * σ₂) (τ₁ * τ₂) _ (c : H1 _ _)
  rw [galLiftActH1_mk, galLiftActH1_mk, galLiftActH1_mk]
  refine congrArg (H1pi _ _) (Subtype.ext (funext fun g ↦ DivisibleTateTwist.ext ?_))
  rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
  have hg_eq : conjGalContHom E σ₂ τ₂ hτ₂ (conjGalContHom E σ₁ τ₁ hτ₁ g) =
      conjGalContHom E (σ₁ * σ₂) (τ₁ * τ₂) (fun a ↦ by
        change τ₁ (τ₂ (algebraMap E (AlgebraicClosure E) a)) = _
        rw [hτ₂ a, hτ₁ (σ₂ a)]; rfl) g := AlgEquiv.ext fun _ ↦ rfl
  rw [hg_eq]
  change (((cyclotomicCharacter (AlgebraicClosure E) ℓ τ₁.toRingEquiv ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]) • (((cyclotomicCharacter (AlgebraicClosure E) ℓ τ₂.toRingEquiv ^ (-(e : ℤ)) :
        ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • _)) =
    (((cyclotomicCharacter (AlgebraicClosure E) ℓ (τ₁ * τ₂).toRingEquiv ^ (-(e : ℤ)) : ℤ_[ℓ]ˣ) :
      ℤ_[ℓ]) • _)
  rw [show (τ₁ * τ₂).toRingEquiv = τ₁.toRingEquiv * τ₂.toRingEquiv from rfl,
    map_mul, mul_zpow, Units.val_mul, smul_smul]

private theorem galLiftActH1_id_of_fixes_E.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E]
    [NumberField E] (e : ℕ) (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ : ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) ((1 : E ≃ₐ[ℚ] E) a)) :
    galLiftActH1 ℓ E e 1 τ hτ = LinearMap.id := by
  let u : Field.absoluteGaloisGroup E := { τ.toRingEquiv with commutes' := hτ }
  ext x
  induction x using QuotientAddGroup.induction_on with | _ c =>
  change galLiftActH1 ℓ E e 1 τ hτ (c : H1 _ _) = (c : H1 _ _)
  rw [galLiftActH1_mk, H1pi_eq_iff, mem_B1_iff]
  refine ⟨c.1 u, fun g ↦ ?_⟩
  rw [Pi.sub_apply, cocyclesMap1_apply,
    show conjGalContHom E 1 τ hτ g = u⁻¹ * g * u from AlgEquiv.ext fun _ ↦ rfl]
  have hc1 := (mem_Z1_iff.mp c.2).2 u (u⁻¹ * g * u)
  have hc2 := (mem_Z1_iff.mp c.2).2 g u
  rw [show u * (u⁻¹ * g * u) = g * u by group] at hc1
  have hcoeff : liftCoeffAddHom ℓ E e τ (c.1 (u⁻¹ * g * u)) = u • c.1 (u⁻¹ * g * u) := by
    apply DivisibleTateTwist.ext
    rw [DivisibleTateTwist.val_smul, continuousLocalCyclotomicCharacter_apply,
      localCyclotomicCharacter_apply]
    rfl
  rw [hcoeff]
  have hrel := hc1.symm.trans hc2
  apply eq_sub_of_add_eq
  calc g • c.1 u - c.1 u + c.1 g = (g • c.1 u + c.1 g) - c.1 u := by abel
    _ = (u • c.1 (u⁻¹ * g * u) + c.1 u) - c.1 u := by rw [← hrel]
    _ = u • c.1 (u⁻¹ * g * u) := by abel

private theorem galLiftActH1_eq_of_same_res.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E]
    [NumberField E] (e : ℕ) {σ : E ≃ₐ[ℚ] E}
    (τ₁ τ₂ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ₁ : ∀ a : E, τ₁ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a))
    (hτ₂ : ∀ a : E, τ₂ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a)) :
    galLiftActH1 ℓ E e σ τ₁ hτ₁ = galLiftActH1 ℓ E e σ τ₂ hτ₂ := by
  have hinv_fix : ∀ a : E, (τ₁⁻¹ * τ₂) (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) ((1 : E ≃ₐ[ℚ] E) a) := fun a ↦ by
    change τ₁.symm (τ₂ (algebraMap E (AlgebraicClosure E) a)) = _
    rw [hτ₂ a, ← hτ₁ a, τ₁.symm_apply_apply]; rfl
  have hcomp := galLiftActH1_comp ℓ E e τ₁ (τ₁⁻¹ * τ₂) hτ₁ hinv_fix
  rw [galLiftActH1_id_of_fixes_E ℓ E e (τ₁⁻¹ * τ₂) hinv_fix, LinearMap.comp_id] at hcomp
  have hτ : τ₁ * (τ₁⁻¹ * τ₂) = τ₂ := mul_inv_cancel_left τ₁ τ₂
  have hσ : σ * (1 : E ≃ₐ[ℚ] E) = σ := mul_one σ
  rw [hcomp]
  congr 1

/-- Canonical `Gal(E / ℚ)` conjugation action on the global continuous Galois cohomology
`ℤ_[ℓ]`-module `galDivisibleTateH1 ℓ E (-(e : ℤ))`, independent of the choice of lift to
`AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E`. -/
def galConjActionH1.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E] (e : ℕ) :
    (E ≃ₐ[ℚ] E) →*
      (galDivisibleTateH1 ℓ E (-(e : ℤ)) →ₗ[ℤ_[ℓ]] galDivisibleTateH1 ℓ E (-(e : ℤ))) where
  toFun σ :=
    let h := exists_algEquiv_lift_algebraicClosure E σ
    galLiftActH1 ℓ E e σ h.choose h.choose_spec
  map_one' := by
    let h := exists_algEquiv_lift_algebraicClosure E (1 : E ≃ₐ[ℚ] E)
    exact galLiftActH1_id_of_fixes_E ℓ E e h.choose h.choose_spec
  map_mul' σ₁ σ₂ := by
    let h₁ := exists_algEquiv_lift_algebraicClosure E σ₁
    let h₂ := exists_algEquiv_lift_algebraicClosure E σ₂
    let h₁₂ := exists_algEquiv_lift_algebraicClosure E (σ₁ * σ₂)
    change galLiftActH1 ℓ E e (σ₁ * σ₂) h₁₂.choose h₁₂.choose_spec =
      (galLiftActH1 ℓ E e σ₁ h₁.choose h₁.choose_spec).comp
        (galLiftActH1 ℓ E e σ₂ h₂.choose h₂.choose_spec)
    rw [galLiftActH1_comp ℓ E e h₁.choose h₂.choose h₁.choose_spec h₂.choose_spec]
    exact galLiftActH1_eq_of_same_res ℓ E e h₁₂.choose (h₁.choose * h₂.choose) h₁₂.choose_spec _

/-- Evaluation of `galConjActionH1` using any explicit lift `τ : AlgebraicClosure E ≃ₐ[ℚ]
AlgebraicClosure E` extending `σ : E ≃ₐ[ℚ] E`. -/
theorem galConjActionH1_eq_lift.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E]
    (e : ℕ) {σ : E ≃ₐ[ℚ] E} (τ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτ : ∀ a : E, τ (algebraMap E (AlgebraicClosure E) a) =
      algebraMap E (AlgebraicClosure E) (σ a)) :
    galConjActionH1 ℓ E e σ = galLiftActH1 ℓ E e σ τ hτ :=
  galLiftActH1_eq_of_same_res ℓ E e _ τ _ hτ

/-- The concrete plus-Selmer (odd-involution) `ℤ_[ℓ]`-submodule attached to any `SelmerStructure`
`𝓕_E` on `galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))` whose Selmer group is stable under
`ℤ_[ℓ]` scalar multiplication (e.g., locally trivial `Sha¹` or unramified-outside-`S` classes). -/
@[expose]
def plusSelmerSubmodule.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] [NumberField E]
    [IsCMField E] (m : ℕ)
    {ι : Type*} {Hloc : ι → Type*} [∀ s, Monoid (Hloc s)] [∀ s, TopologicalSpace (Hloc s)]
    {Nloc : ι → Type*} [∀ s, AddCommGroup (Nloc s)] [∀ s, TopologicalSpace (Nloc s)]
    [∀ s, IsTopologicalAddGroup (Nloc s)] [∀ s, DistribMulAction (Hloc s) (Nloc s)]
    [∀ s, ContinuousSMul (Hloc s) (Nloc s)]
    (𝓕_E : SelmerStructure (Field.absoluteGaloisGroup E)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-((2 * m + 1 : ℕ) : ℤ)))
      Hloc Nloc)
    (hsmul : ∀ (z : ℤ_[ℓ]) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → z • x ∈ 𝓕_E.selmerGroup) :
    Submodule ℤ_[ℓ] (galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))) where
  carrier :=
    {x | x ∈ 𝓕_E.selmerGroup ∧
      galConjActionH1 ℓ E (2 * m + 1) ((IsCMField.complexConj E).restrictScalars ℚ) x = -x}
  zero_mem' := ⟨𝓕_E.selmerGroup.zero_mem, by rw [map_zero, neg_zero]⟩
  add_mem' {x y} hx hy :=
    ⟨𝓕_E.selmerGroup.add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, neg_add]⟩
  smul_mem' z x hx :=
    ⟨hsmul z x hx.1, by rw [map_smul, hx.2, smul_neg]⟩

/-- Membership criterion for `plusSelmerSubmodule`. -/
@[simp]
theorem mem_plusSelmerSubmodule_iff.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E]
    [NumberField E] [IsCMField E] (m : ℕ)
    {ι : Type*} {Hloc : ι → Type*} [∀ s, Monoid (Hloc s)] [∀ s, TopologicalSpace (Hloc s)]
    {Nloc : ι → Type*} [∀ s, AddCommGroup (Nloc s)] [∀ s, TopologicalSpace (Nloc s)]
    [∀ s, IsTopologicalAddGroup (Nloc s)] [∀ s, DistribMulAction (Hloc s) (Nloc s)]
    [∀ s, ContinuousSMul (Hloc s) (Nloc s)]
    (𝓕_E : SelmerStructure (Field.absoluteGaloisGroup E)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-((2 * m + 1 : ℕ) : ℤ)))
      Hloc Nloc)
    (hsmul : ∀ (z : ℤ_[ℓ]) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → z • x ∈ 𝓕_E.selmerGroup)
    (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))) :
    x ∈ plusSelmerSubmodule ℓ E m 𝓕_E hsmul ↔
      x ∈ 𝓕_E.selmerGroup ∧
      galConjActionH1 ℓ E (2 * m + 1) ((IsCMField.complexConj E).restrictScalars ℚ) x = -x :=
  Iff.rfl

/-- Concrete unramified-outside-`S` / locally-trivial `SelmerStructure` on
`Field.absoluteGaloisGroup E` cut out by vanishing on a family of local subgroups
`locSub : ι → Subgroup (Field.absoluteGaloisGroup E)` (such as inertia groups outside `S` or all
decomposition groups for `Sha¹`). -/
@[expose]
def localTrivialTateSelmer.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] (m : ℕ)
    {ι : Type*} (locSub : ι → Subgroup (Field.absoluteGaloisGroup E)) :
    SelmerStructure (Field.absoluteGaloisGroup E)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-((2 * m + 1 : ℕ) : ℤ)))
      (fun s ↦ ↥(locSub s))
      (fun _ ↦
        DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-((2 * m + 1 : ℕ) : ℤ)))
    where
  groupHom s := ContinuousMonoidHom.subgroupSubtype (locSub s)
  coeffHom _ := AddMonoidHom.id _
  continuous_coeffHom _ := continuous_id
  coeffHom_smul _ _ _ := rfl
  localCondition _ := ⊥

/-- `localTrivialTateSelmer` is automatically stable under `ℤ_[ℓ]` scalar multiplication. -/
theorem localTrivialTateSelmer_smul_mem.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E] (m : ℕ)
    {ι : Type*} (locSub : ι → Subgroup (Field.absoluteGaloisGroup E))
    (z : ℤ_[ℓ]) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ)))
    (hx : x ∈ (localTrivialTateSelmer ℓ E m locSub).selmerGroup) :
    z • x ∈ (localTrivialTateSelmer ℓ E m locSub).selmerGroup := by
  rw [SelmerStructure.mem_selmerGroup_iff] at hx ⊢
  intro s
  have hs : (localTrivialTateSelmer ℓ E m locSub).localization s x = 0 :=
    AddSubgroup.mem_bot.mp (hx s)
  change (localTrivialTateSelmer ℓ E m locSub).localization s (z • x) ∈ (⊥ : AddSubgroup _)
  rw [AddSubgroup.mem_bot]
  let _ : Module ℤ_[ℓ] (H1 (locSub s)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-((2 * m + 1 : ℕ) : ℤ)))) :=
    moduleH1Discrete ℤ_[ℓ] (locSub s) _
  let resLin := explicitLinearMap1 (R := ℤ_[ℓ])
    (ContinuousMonoidHom.subgroupSubtype (locSub s))
    (LinearMap.id : DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E)
      (-((2 * m + 1 : ℕ) : ℤ)) →ₗ[ℤ_[ℓ]] _)
    (fun h m ↦ by
      change (h : Field.absoluteGaloisGroup E) • m = h • m
      rfl)
  have hres_eq : ∀ y : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ)),
      (localTrivialTateSelmer ℓ E m locSub).localization s y = resLin y := fun y ↦ by
    rw [SelmerStructure.localization_eq_explicitMap1]
    rfl
  rw [hres_eq, map_smul, ← hres_eq, hs, smul_zero]

end DivisibleTateTwistSection

/-! ### 2. Rigid Equivariant Shapiro Subcarrier and Odd Isotypic Decomposition -/

section ShapiroSubcarrierSection

private theorem exists_padic_retraction.{u} {ℓ : ℕ} [Fact ℓ.Prime] (R : Type u) [CommRing R]
    [IsLocalRing R] [Algebra ℤ_[ℓ] R] [Module.Finite ℤ_[ℓ] R] [Module.Free ℤ_[ℓ] R]
    (hunram : Ideal.span {(ℓ : R)} = IsLocalRing.maximalIdeal R) :
    ∃ π1 : R →ₗ[ℤ_[ℓ]] ℤ_[ℓ], π1 1 = 1 := by
  classical
  let b := Module.finBasis ℤ_[ℓ] R
  have hnot_all : ¬ ∀ i, b.repr 1 i ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := fun hall ↦ by
    have hdiv : ∀ i, ∃ c : ℤ_[ℓ], b.repr 1 i = (ℓ : ℤ_[ℓ]) * c := fun i ↦ by
      have hm := hall i
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    choose c hc using hdiv
    have h1_mem : (1 : R) ∈ Ideal.span {(ℓ : R)} := by
      refine Ideal.mem_span_singleton.mpr ⟨∑ i, c i • b i, ?_⟩
      calc (1 : R) = ∑ i, b.repr 1 i • b i := (b.sum_repr 1).symm
        _ = ∑ i, ((ℓ : ℤ_[ℓ]) * c i) • b i := Finset.sum_congr rfl fun i _ ↦ by rw [hc i]
        _ = (ℓ : ℤ_[ℓ]) • ∑ i, c i • b i := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        _ = (ℓ : R) * ∑ i, c i • b i := by rw [Algebra.smul_def, map_natCast]
    rw [hunram, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1_mem
    exact h1_mem isUnit_one
  push Not at hnot_all
  obtain ⟨i₀, hi₀⟩ := hnot_all
  have hu : IsUnit (b.repr 1 i₀) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hi₀
  refine ⟨((hu.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • b.coord i₀, ?_⟩
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
  exact hu.val_inv_mul

/-- **Rigid Equivariant Shapiro Subcarrier Predicate**: ties an `R`-module `(W, galAct)` rigidly
to a `ℤ_[ℓ]`-module `P_mod` equipped with an injective inflation map
`infP : P_mod →ₗ[ℤ_[ℓ]] galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))` (such as
`plusSelmerSubmodule.subtype`) via `ι : P_mod →ₗ[ℤ_[ℓ]] W`,
`j_gal : W →ₗ[R] R ⊗_{ℤ_[ℓ]} galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))`, orbit generation,
complex-conjugation equivariance, and the Shapiro length bound. -/
@[expose]
def IsPlusShaShapiroSubcarrier.{u}
    (E : Type u) [Field E] [NumberField E] [IsCMField E]
    (m ℓ : ℕ) [Fact ℓ.Prime]
    (R : Type u) [CommRing R] [Algebra ℤ_[ℓ] R]
    {P_mod : Type u} [AddCommGroup P_mod] [Module ℤ_[ℓ] P_mod]
    (infP : P_mod →ₗ[ℤ_[ℓ]] galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ)))
    (W : Type u) [AddCommGroup W] [Module R W]
    (galAct : (E ≃ₐ[ℚ] E) →* (W →ₗ[R] W)) : Prop :=
  let H := galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))
  let cE : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
  let actH : (E ≃ₐ[ℚ] E) →* (H →ₗ[ℤ_[ℓ]] H) := galConjActionH1 ℓ E (2 * m + 1)
  let _ : Module ℤ_[ℓ] W := Module.compHom W (algebraMap ℤ_[ℓ] R)
  galAct cE = -LinearMap.id ∧
  (∃ (ι : P_mod →ₗ[ℤ_[ℓ]] W) (j_gal : W →ₗ[R] TensorProduct ℤ_[ℓ] R H),
    Function.Injective ι ∧
    Function.Injective j_gal ∧
    (∀ x : P_mod, j_gal (ι x) = (1 : R) ⊗ₜ[ℤ_[ℓ]] infP x) ∧
    (∀ (σ : E ≃ₐ[ℚ] E) (z : W),
      LinearMap.lTensor R (actH cE) (j_gal z) = -(j_gal z) →
        j_gal (galAct σ z) = LinearMap.lTensor R (actH σ) (j_gal z)) ∧
    (∀ (σ : E ≃ₐ[ℚ] E) (z : W),
      j_gal (galAct σ z) - LinearMap.lTensor R (actH cE) (j_gal (galAct σ z)) =
        LinearMap.lTensor R (actH σ)
          (j_gal z - LinearMap.lTensor R (actH cE) (j_gal z))) ∧
    Submodule.span R (⋃ σ : E ≃ₐ[ℚ] E, Set.range (fun x : P_mod ↦ galAct σ (ι x))) = ⊤) ∧
  Module.length R W ≤
    ((Module.finrank ℤ_[ℓ] R * Module.finrank ℚ E : ℕ) : ℕ∞) * Module.length ℤ_[ℓ] P_mod

/-- **Full `Gal(E / ℚ)`-Equivariance of `j_gal` on the Odd-Involution Subcarrier**: for an abelian
CM field `E`, whenever `infP` lands in the `(-1)`-eigenspace of `galConjActionH1 ℓ E (2 * m + 1)
c_E` (as holds identically for `plusSelmerSubmodule`), the Galois embedding `j_gal` of any
`IsPlusShaShapiroSubcarrier` satisfies `lTensor R (actH c_E) (j_gal z) = -(j_gal z)` and
`j_gal (galAct σ z) = lTensor R (actH σ) (j_gal z)` for **every** `z : W` and `σ : E ≃ₐ[ℚ] E`. -/
theorem j_gal_equivariant_of_isPlusShaShapiroSubcarrier.{u}
    {E : Type u} [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {m ℓ : ℕ} [Fact ℓ.Prime] {R : Type u} [CommRing R] [Algebra ℤ_[ℓ] R]
    {P_mod : Type u} [AddCommGroup P_mod] [Module ℤ_[ℓ] P_mod]
    {infP : P_mod →ₗ[ℤ_[ℓ]] galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))}
    (hinfP_odd : ∀ x : P_mod,
      galConjActionH1 ℓ E (2 * m + 1) ((IsCMField.complexConj E).restrictScalars ℚ) (infP x) =
        -(infP x))
    {W : Type u} [AddCommGroup W] [Module R W]
    {galAct : (E ≃ₐ[ℚ] E) →* (W →ₗ[R] W)}
    (hsub : IsPlusShaShapiroSubcarrier E m ℓ R infP W galAct) :
    let H := galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))
    let cE : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
    let actH := galConjActionH1 ℓ E (2 * m + 1)
    let _ : Module ℤ_[ℓ] W := Module.compHom W (algebraMap ℤ_[ℓ] R)
    ∃ (ι : P_mod →ₗ[ℤ_[ℓ]] W) (j_gal : W →ₗ[R] TensorProduct ℤ_[ℓ] R H),
      Function.Injective ι ∧
      Function.Injective j_gal ∧
      (∀ x : P_mod, j_gal (ι x) = (1 : R) ⊗ₜ[ℤ_[ℓ]] infP x) ∧
      (∀ z : W, LinearMap.lTensor R (actH cE) (j_gal z) = -(j_gal z)) ∧
      (∀ (σ : E ≃ₐ[ℚ] E) (z : W),
        j_gal (galAct σ z) = LinearMap.lTensor R (actH σ) (j_gal z)) := by
  dsimp only
  let H := galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))
  let cE : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
  let actH := galConjActionH1 ℓ E (2 * m + 1)
  obtain ⟨_, ⟨ι, j_gal, hι_inj, hj_inj, hjι, heqv_odd, _, hspan⟩, _⟩ := hsub
  have hltensor_smul : ∀ (τ : E ≃ₐ[ℚ] E) (r : R) (t : TensorProduct ℤ_[ℓ] R H),
      LinearMap.lTensor R (actH τ) (r • t) = r • LinearMap.lTensor R (actH τ) t := by
    intro τ r t
    induction t using TensorProduct.inductionOn with
    | tmul s h =>
      change LinearMap.lTensor R (actH τ) ((r * s) ⊗ₜ[ℤ_[ℓ]] h) =
        r • (s ⊗ₜ[ℤ_[ℓ]] actH τ h)
      simp only [LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    | add t₁ t₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  have hltensor_mul : ∀ (τ₁ τ₂ : E ≃ₐ[ℚ] E) (t : TensorProduct ℤ_[ℓ] R H),
      LinearMap.lTensor R (actH τ₁) (LinearMap.lTensor R (actH τ₂) t) =
        LinearMap.lTensor R (actH (τ₁ * τ₂)) t := by
    intro τ₁ τ₂ t
    induction t using TensorProduct.inductionOn with
    | tmul s h =>
      simp only [LinearMap.lTensor_tmul, map_mul]
      rfl
    | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
  let S : Submodule R W :=
    { carrier := {z | LinearMap.lTensor R (actH cE) (j_gal z) = -(j_gal z)}
      zero_mem' := by simp
      add_mem' := fun {z₁ z₂} h₁ h₂ ↦ by
        change LinearMap.lTensor R (actH cE) (j_gal (z₁ + z₂)) = -(j_gal (z₁ + z₂))
        rw [map_add, map_add, h₁, h₂]
        exact (neg_add (j_gal z₁) (j_gal z₂)).symm
      smul_mem' := fun r z hz ↦ by
        change LinearMap.lTensor R (actH cE) (j_gal (r • z)) = -(j_gal (r • z))
        rw [map_smul, hltensor_smul, hz, smul_neg] }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro w hw
    rcases Set.mem_iUnion.mp hw with ⟨σ, x, rfl⟩
    have hx_odd : LinearMap.lTensor R (actH cE) (j_gal (ι x)) = -(j_gal (ι x)) := by
      rw [hjι x, LinearMap.lTensor_tmul, hinfP_odd x, TensorProduct.tmul_neg]
    have hσx : j_gal (galAct σ (ι x)) = LinearMap.lTensor R (actH σ) (j_gal (ι x)) :=
      heqv_odd σ (ι x) hx_odd
    change LinearMap.lTensor R (actH cE) (j_gal (galAct σ (ι x))) = -(j_gal (galAct σ (ι x)))
    rw [hσx, hltensor_mul, mul_comm cE σ, ← hltensor_mul, hx_odd, map_neg]
  have hodd_all : ∀ z : W, LinearMap.lTensor R (actH cE) (j_gal z) = -(j_gal z) := fun z ↦ by
    have hz : z ∈ S := by rw [hS_top]; exact Submodule.mem_top
    exact hz
  exact ⟨ι, j_gal, hι_inj, hj_inj, hjι, hodd_all, fun σ z ↦ heqv_odd σ z (hodd_all z)⟩

/-- **Equivariant Shapiro Subcarrier and Odd Character-Isotypic Decomposition**: for any abelian
CM field `E`, prime `ℓ ≥ 11` coprime to `[E : ℚ]`, and finite-length `ℤ_[ℓ]`-module `P_mod`
injecting into `galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))`, produces an unramified splitting
DVR `R` over `ℤ_[ℓ]`, a rigid subcarrier `(W, galAct)` satisfying `IsPlusShaShapiroSubcarrier`,
and a finite set `S_odd` of odd characters (`S_odd.card ≤ [E : ℚ]`, `ψ c_E = -1`) bounding
`Module.length ℤ_[ℓ] P_mod ≤ finrank ℤ_[ℓ] R * ∑ ψ ∈ S_odd, Module.length R (W[ψ])`. -/
theorem exists_shapiroOddIsotypic_plusSelmer.{u}
    (E : Type u) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {m ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ11 : 11 ≤ ℓ)
    (hndvd_deg : ¬ (ℓ ∣ Module.finrank ℚ E))
    {P_mod : Type u} [AddCommGroup P_mod] [Module ℤ_[ℓ] P_mod]
    (infP : P_mod →ₗ[ℤ_[ℓ]] galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ)))
    (hinfP_inj : Function.Injective infP)
    (hlen_lt : Module.length ℤ_[ℓ] P_mod < ⊤) :
    let cE : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra ℤ_[ℓ] R) (_ : Module.Finite ℤ_[ℓ] R) (_ : Module.Free ℤ_[ℓ] R),
      Finite (R ⧸ IsLocalRing.maximalIdeal R) ∧
      Ideal.span {(ℓ : R)} = IsLocalRing.maximalIdeal R ∧
      (1 ≤ Module.finrank ℤ_[ℓ] R ∧ Module.finrank ℤ_[ℓ] R ≤ Module.finrank ℚ E) ∧
      ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W)
        (galAct : (E ≃ₐ[ℚ] E) →* (W →ₗ[R] W))
        (S_odd : Finset ((E ≃ₐ[ℚ] E) →* Rˣ)),
        IsPlusShaShapiroSubcarrier.{u} E m ℓ R infP W galAct ∧
        S_odd.card ≤ Module.finrank ℚ E ∧
        (∀ ψ ∈ S_odd, ψ cE = -1 ∧
          Module.length R (OddIsotypicSplit.charIsotypicSubmodule galAct ψ) < ⊤ ∧
          (ShapiroGaloisSeed.cmKlingenGaloisSeed E R ℓ m ψ).weightParam = m) ∧
        Module.length ℤ_[ℓ] P_mod ≤
          (Module.finrank ℤ_[ℓ] R : ℕ∞) *
            ∑ ψ ∈ S_odd, Module.length R (OddIsotypicSplit.charIsotypicSubmodule galAct ψ) := by
  classical
  dsimp only
  let cE : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
  have hcE_sq : cE ^ 2 = 1 := AlgEquiv.ext fun x ↦ by
    rw [sq, AlgEquiv.mul_apply]; exact IsCMField.complexConj_apply_apply E x
  have hcE_ne : cE ≠ 1 := fun h ↦
    IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x)
  obtain ⟨R, _, _, _, _, _, _, hfin_res, hunram, ⟨hrk_lo, hrk_hi⟩, ⟨ζ, hζ⟩⟩ :=
    ShapiroGaloisSeed.exists_unramified_splitting_dvr.{u} (ℓ := ℓ) (d := Module.finrank ℚ E)
      (ShapiroGaloisSeed.abelianCm_two_le_finrank E) (hℓ.out.coprime_iff_not_dvd.mpr hndvd_deg)
  have hcardG : Fintype.card (E ≃ₐ[ℚ] E) = Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ E
  let _ : CommGroup (E ≃ₐ[ℚ] E) := { (inferInstance : Group (E ≃ₐ[ℚ] E)) with mul_comm := mul_comm }
  obtain ⟨hcard_hom, ψ_odd, hψ_odd⟩ :=
    ShapiroGaloisSeed.natCard_hom_and_exists_odd_char (G := E ≃ₐ[ℚ] E) (R := R)
      (hcardG.symm ▸ hζ) cE hcE_sq hcE_ne
  obtain ⟨π1, hπ1⟩ := exists_padic_retraction R hunram
  have hndvd_2 : ¬ (ℓ ∣ 2) := fun hd ↦ by have := Nat.le_of_dvd (by norm_num) hd; omega
  have hu2_Z : IsUnit (2 : ℤ_[ℓ]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff (n := 2).mpr (hℓ.out.coprime_iff_not_dvd.mpr hndvd_2))
  have hu2_R : IsUnit (2 : R) := by simpa only [map_ofNat] using hu2_Z.map (algebraMap ℤ_[ℓ] R)
  obtain ⟨W, _, _, galAct, hgal_c, hpack, hlen_W⟩ :=
    ShapiroGaloisSeed.exists_equivariant_subcarrier.{u} cE hcE_sq R hrk_lo π1 hπ1 hu2_R
      ψ_odd hψ_odd (galConjActionH1 ℓ E (2 * m + 1)) infP hinfP_inj
  have hW_lt : Module.length R W < ⊤ := by
    have hrhs_lt : ((Module.finrank ℤ_[ℓ] R * Fintype.card (E ≃ₐ[ℚ] E) : ℕ) : ℕ∞) *
        Module.length ℤ_[ℓ] P_mod < ⊤ := by
      rw [← ENat.natCast_toNat hlen_lt.ne, ← Nat.cast_mul]; exact ENat.natCast_lt_top _
    exact lt_of_le_of_lt hlen_W hrhs_lt
  have ⟨ι, _, hι_inj, _, _, _, _, _⟩ := hpack
  obtain ⟨S_odd, hScard, hSsign, _, hlen_P_le⟩ :=
    OddIsotypicSplit.oddIsotypic_length_sum_bound (G := E ≃ₐ[ℚ] E) (𝒪 := R) (M := P_mod)
      (M_𝒪 := W) cE galAct (by omega) (hcardG.symm ▸ hndvd_deg) hcard_hom hcE_sq hcE_ne
      hgal_c hW_lt ⟨ι, hι_inj⟩
  have hsub_W : IsPlusShaShapiroSubcarrier.{u} E m ℓ R infP W galAct :=
    ⟨hgal_c, hpack, hcardG ▸ hlen_W⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hfin_res, hunram, ⟨hrk_lo, hrk_hi⟩, W, inferInstance, inferInstance, galAct,
    S_odd, hsub_W, hcardG ▸ hScard, fun ψ hψ ↦ ?_, hlen_P_le⟩
  exact ⟨hSsign ψ hψ, lt_of_le_of_lt (Module.length_le_of_injective
    (OddIsotypicSplit.charIsotypicSubmodule galAct ψ).subtype (Submodule.subtype_injective _))
    hW_lt, rfl⟩

end ShapiroSubcarrierSection

/-! ### 3. Twisted Divisible Tate Modules and Finite-Free Tensor Cohomology Comparison -/

section TwistedTateAndTensorH1

/-- Discrete tensor-product carrier `R ⊗_{ℤ_[ℓ]} (ℚ_[ℓ] ⧸ ℤ_[ℓ])` carrying an `R`-module structure
and a commuting `G`-action twisted by `χ_tw * χ_cyc^j`. -/
@[ext]
structure TwistedDivisibleTate (ℓ : ℕ) [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    {G : Type*} [Group G] [TopologicalSpace G]
    (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (χ_tw : G →* Rˣ) : Type _ where
  /-- Underlying element of `R ⊗_{ℤ_[ℓ]} (ℚ_[ℓ] ⧸ ℤ_[ℓ])`. -/
  val : TensorProduct ℤ_[ℓ] R (DivisiblePadicQuot ℓ)

section TwistedDivisibleTateInstances

variable {ℓ : ℕ} [Fact ℓ.Prime] {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R]
  {G : Type*} [Group G] [TopologicalSpace G]
  {χ_cyc : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ} {χ_tw : G →* Rˣ}

instance : Zero (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := ⟨⟨0⟩⟩

instance : Add (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : SMul ℕ (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance : AddCommGroup (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) :=
  Function.Injective.addCommGroup TwistedDivisibleTate.val (fun _ _ ↦ TwistedDivisibleTate.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : SMul R (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance : Module R (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) where
  one_smul x := TwistedDivisibleTate.ext (one_smul R x.val)
  mul_smul a b x := TwistedDivisibleTate.ext (mul_smul a b x.val)
  smul_zero a := TwistedDivisibleTate.ext (smul_zero a)
  smul_add a x y := TwistedDivisibleTate.ext (smul_add a x.val y.val)
  add_smul a b x := TwistedDivisibleTate.ext (add_smul a b x.val)
  zero_smul x := TwistedDivisibleTate.ext (zero_smul R x.val)

instance : TopologicalSpace (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := ⊥

instance : DiscreteTopology (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := ⟨rfl⟩

instance : IsTopologicalAddGroup (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := inferInstance

instance : SMul G (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) :=
  ⟨fun g x ↦ ⟨((χ_tw g : R) * algebraMap ℤ_[ℓ] R ((χ_cyc g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • x.val⟩⟩

/-- Pointwise evaluation of the `G`-action on `TwistedDivisibleTate`. -/
@[simp]
theorem TwistedDivisibleTate.val_smul (g : G) (x : TwistedDivisibleTate ℓ R χ_cyc j χ_tw) :
    (g • x).val = ((χ_tw g : R) * algebraMap ℤ_[ℓ] R ((χ_cyc g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) • x.val :=
  rfl

instance : DistribMulAction G (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) where
  one_smul x := TwistedDivisibleTate.ext <| by simp [TwistedDivisibleTate.val_smul]
  mul_smul g h x := TwistedDivisibleTate.ext <| by
    simp only [TwistedDivisibleTate.val_smul, map_mul, mul_zpow, Units.val_mul, smul_smul]
    congr 1
    ring
  smul_zero g := TwistedDivisibleTate.ext (smul_zero _)
  smul_add g x y := TwistedDivisibleTate.ext (smul_add _ x.val y.val)

instance : SMulCommClass G R (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) where
  smul_comm g r x := TwistedDivisibleTate.ext <| by
    simp only [TwistedDivisibleTate.val_smul]
    change _ • (r • x.val) = r • (_ • x.val)
    rw [smul_smul, smul_smul, mul_comm]

instance : SMulCommClass R G (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) :=
  SMulCommClass.symm G R (TwistedDivisibleTate ℓ R χ_cyc j χ_tw)

/-- Every element of `R ⊗_{ℤ_[ℓ]} (ℚ_[ℓ] ⧸ ℤ_[ℓ])` is annihilated by some `(ℓ : R) ^ n`. -/
theorem exists_pow_smul_eq_zero_tensorDivisible (t : TensorProduct ℤ_[ℓ] R (DivisiblePadicQuot ℓ)) :
    ∃ n : ℕ, ((ℓ : R) ^ n) • t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_divisiblePadicQuot (ℓ := ℓ) x
    refine ⟨n, ?_⟩
    have h1 : ((ℓ : R) ^ n) • (r ⊗ₜ[ℤ_[ℓ]] x) = r ⊗ₜ[ℤ_[ℓ]] (((ℓ : ℤ_[ℓ]) ^ n) • x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, ← TensorProduct.smul_tmul, Algebra.smul_def,
        map_pow, map_natCast]
    rw [h1, hn, TensorProduct.tmul_zero]
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨n₁, hn₁⟩ := h₁
    obtain ⟨n₂, hn₂⟩ := h₂
    refine ⟨n₁ + n₂, ?_⟩
    have ha : ((ℓ : R) ^ (n₁ + n₂)) • t₁ = 0 := by
      rw [pow_add, mul_comm, mul_smul, hn₁, smul_zero]
    have hb : ((ℓ : R) ^ (n₁ + n₂)) • t₂ = 0 := by
      rw [pow_add, mul_smul, hn₂, smul_zero]
    rw [smul_add, ha, hb, add_zero]

/-- Smoothness of `TwistedDivisibleTate` whenever `χ_tw` is locally constant. -/
theorem continuousSMul_twistedDivisibleTate_of_locallyConstant
    (htw : IsLocallyConstant (fun g : G ↦ (χ_tw g : R))) :
    ContinuousSMul G (TwistedDivisibleTate ℓ R χ_cyc j χ_tw) := by
  refine ⟨continuous_discrete_rng.mpr fun y ↦ ?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨g₀, x₀⟩ hg₀
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_tensorDivisible (ℓ := ℓ) (R := R) x₀.val
  have hcont_pow : Continuous (fun g : G ↦ ((χ_cyc g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) :=
    Units.continuous_val.comp ((continuous_zpow j).comp χ_cyc.continuous)
  let f : G → ZMod (ℓ ^ n) := fun g ↦ PadicInt.toZModPow n (((χ_cyc g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))
  have hf_open : IsOpen (f ⁻¹' {f g₀}) :=
    (isOpen_discrete {f g₀}).preimage ((PadicInt.continuous_toZModPow n).comp hcont_pow)
  have htw_open : IsOpen ((fun g : G ↦ (χ_tw g : R)) ⁻¹' {(χ_tw g₀ : R)}) :=
    htw.isOpen_fiber (χ_tw g₀ : R)
  let U : Set G := (f ⁻¹' {f g₀}) ∩ ((fun g : G ↦ (χ_tw g : R)) ⁻¹' {(χ_tw g₀ : R)})
  have hU_open : IsOpen U := hf_open.inter htw_open
  have hmem : (g₀, x₀) ∈ U ×ˢ ({x₀} : Set _) := ⟨⟨rfl, rfl⟩, rfl⟩
  refine Filter.mem_of_superset ((hU_open.prod (isOpen_discrete {x₀})).mem_nhds hmem) ?_
  rintro ⟨g, x⟩ ⟨⟨hg_cyc, hg_tw⟩, hx⟩
  have hxeq : x = x₀ := Set.mem_singleton_iff.mp hx
  subst hxeq
  change g • x = y
  have hdiff : (((χ_cyc g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - (((χ_cyc g₀ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) ∈
      Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hg_cyc
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hdiff
  have htw_eq : (χ_tw g : R) = (χ_tw g₀ : R) := hg_tw
  have heq : g • x = g₀ • x := TwistedDivisibleTate.ext <| by
    simp only [TwistedDivisibleTate.val_smul, htw_eq]
    apply sub_eq_zero.mp
    rw [← sub_smul, ← mul_sub, ← map_sub, hc, map_mul, map_pow, map_natCast,
      show (χ_tw g₀ : R) * ((ℓ : R) ^ n * algebraMap ℤ_[ℓ] R c) =
        ((χ_tw g₀ : R) * algebraMap ℤ_[ℓ] R c) * (ℓ : R) ^ n by ring,
      mul_smul, hn, smul_zero]
  exact heq.trans hg₀

end TwistedDivisibleTateInstances

/-- The untwisted discrete `R`-module `TwistedDivisibleTate ℓ R χ_cyc j 1`. -/
abbrev UntwistedDivisibleTate {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    {G : Type*} [Group G] [TopologicalSpace G] (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) :=
  TwistedDivisibleTate ℓ R χ_cyc j (1 : G →* Rˣ)

instance instContinuousSMulUntwisted {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R]
    [Algebra ℤ_[ℓ] R] {G : Type*} [Group G] [TopologicalSpace G]
    (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) :
    ContinuousSMul G (UntwistedDivisibleTate R χ_cyc j) :=
  continuousSMul_twistedDivisibleTate_of_locallyConstant (IsLocallyConstant.const (1 : R))

/-- Pure-tensor `G`-equivariant additive map `m ↦ r ⊗ m` from `DivisibleTateTwist` into
`UntwistedDivisibleTate`. -/
@[expose]
def tmulTateCoeffHom {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    {G : Type*} [Group G] [TopologicalSpace G] (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (r : R) :
    DivisibleTateTwist ℓ χ_cyc j →+ UntwistedDivisibleTate R χ_cyc j where
  toFun m := ⟨r ⊗ₜ[ℤ_[ℓ]] m.val⟩
  map_zero' := TwistedDivisibleTate.ext (by
    change r ⊗ₜ[ℤ_[ℓ]] (0 : DivisiblePadicQuot ℓ) = 0
    exact TensorProduct.tmul_zero _ r)
  map_add' m₁ m₂ := TwistedDivisibleTate.ext (TensorProduct.tmul_add r m₁.val m₂.val)

/-- `G`-equivariance of `tmulTateCoeffHom`. -/
theorem tmulTateCoeffHom_smul {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    {G : Type*} [Group G] [TopologicalSpace G] (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (r : R)
    (g : G) (m : DivisibleTateTwist ℓ χ_cyc j) :
    tmulTateCoeffHom R χ_cyc j r (g • m) = g • tmulTateCoeffHom R χ_cyc j r m := by
  apply TwistedDivisibleTate.ext
  change r ⊗ₜ[ℤ_[ℓ]] (g • m).val =
    (g • (⟨r ⊗ₜ[ℤ_[ℓ]] m.val⟩ : UntwistedDivisibleTate R χ_cyc j)).val
  rw [DivisibleTateTwist.val_smul, TwistedDivisibleTate.val_smul, MonoidHom.one_apply,
    Units.val_one, one_mul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
    smul_eq_mul]

/-- Bilinear `ℤ_[ℓ]`-map underlying coordinate projection `R ⊗ (ℚ_[ℓ]/ℤ_[ℓ]) → ℚ_[ℓ]/ℤ_[ℓ]`. -/
@[expose]
def projTateBil {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    (f : R →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    R →ₗ[ℤ_[ℓ]] (DivisiblePadicQuot ℓ →ₗ[ℤ_[ℓ]] DivisiblePadicQuot ℓ) where
  toFun r :=
    { toFun := fun x ↦ f r • x
      map_add' := fun x₁ x₂ ↦ smul_add (f r) x₁ x₂
      map_smul' := fun z x ↦ smul_comm (f r) z x }
  map_add' r₁ r₂ := LinearMap.ext fun x ↦ by
    change f (r₁ + r₂) • x = f r₁ • x + f r₂ • x
    rw [map_add, add_smul]
  map_smul' z r := LinearMap.ext fun x ↦ by
    change f (z • r) • x = z • (f r • x)
    rw [map_smul, smul_eq_mul, mul_smul]

/-- Coordinate projection `R ⊗ (ℚ_[ℓ]/ℤ_[ℓ]) → ℚ_[ℓ]/ℤ_[ℓ]` attached to `f : R →ₗ[ℤ_[ℓ]] ℤ_[ℓ]`. -/
@[expose]
def projTateCoeffHom {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    {G : Type*} [Group G] [TopologicalSpace G] (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ)
    (f : R →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    UntwistedDivisibleTate R χ_cyc j →+ DivisibleTateTwist ℓ χ_cyc j where
  toFun t := ⟨TensorProduct.lift (projTateBil R f) t.val⟩
  map_zero' := DivisibleTateTwist.ext (map_zero _)
  map_add' t₁ t₂ := DivisibleTateTwist.ext (map_add _ t₁.val t₂.val)

/-- `G`-equivariance of `projTateCoeffHom`. -/
theorem projTateCoeffHom_smul {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    {G : Type*} [Group G] [TopologicalSpace G] (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ)
    (f : R →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (g : G) (t : UntwistedDivisibleTate R χ_cyc j) :
    projTateCoeffHom R χ_cyc j f (g • t) = g • projTateCoeffHom R χ_cyc j f t := by
  apply DivisibleTateTwist.ext
  change TensorProduct.lift (projTateBil R f) (g • t).val =
    (g • (⟨TensorProduct.lift (projTateBil R f) t.val⟩ : DivisibleTateTwist ℓ χ_cyc j)).val
  rw [TwistedDivisibleTate.val_smul, MonoidHom.one_apply, Units.val_one, one_mul,
    DivisibleTateTwist.val_smul, algebraMap_smul R, map_smul]

/-- Equivariance of `tmulTateCoeffHom` along `ContinuousMonoidHom.id G`. -/
theorem tmulTateCoeffHom_smul_id {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R]
    [Algebra ℤ_[ℓ] R] {G : Type*} [Group G] [TopologicalSpace G] (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ)
    (j : ℤ) (r : R) (g : G) (m : DivisibleTateTwist ℓ χ_cyc j) :
    tmulTateCoeffHom R χ_cyc j r ((ContinuousMonoidHom.id G) g • m) =
      g • tmulTateCoeffHom R χ_cyc j r m :=
  tmulTateCoeffHom_smul R χ_cyc j r g m

/-- Equivariance of `projTateCoeffHom` along `ContinuousMonoidHom.id G`. -/
theorem projTateCoeffHom_smul_id {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R]
    [Algebra ℤ_[ℓ] R] {G : Type*} [Group G] [TopologicalSpace G] (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ)
    (j : ℤ) (f : R →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (g : G) (t : UntwistedDivisibleTate R χ_cyc j) :
    projTateCoeffHom R χ_cyc j f ((ContinuousMonoidHom.id G) g • t) =
      g • projTateCoeffHom R χ_cyc j f t :=
  projTateCoeffHom_smul R χ_cyc j f g t

/-- **Canonical Finite-Free Tensor-to-Cohomology Isomorphism**: for any finite free
`ℤ_[ℓ]`-algebra `R`, `R ⊗_{ℤ_[ℓ]} H¹(G, ℚ_ℓ/ℤ_ℓ(χ^j)) ≃ₗ[R] H¹(G, R ⊗_{ℤ_[ℓ]} ℚ_ℓ/ℤ_ℓ(χ^j))`,
sending `r ⊗ [c]` to `[g ↦ r ⊗ c(g)]`. -/
def tensorH1Equiv {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    [Module.Finite ℤ_[ℓ] R] [Module.Free ℤ_[ℓ] R]
    {G : Type*} [Group G] [TopologicalSpace G]
    (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) :
    let _ : Module ℤ_[ℓ] (H1 G (DivisibleTateTwist ℓ χ_cyc j)) :=
      moduleH1Discrete ℤ_[ℓ] G (DivisibleTateTwist ℓ χ_cyc j)
    let _ : Module R (H1 G (UntwistedDivisibleTate R χ_cyc j)) :=
      moduleH1Discrete R G (UntwistedDivisibleTate R χ_cyc j)
    TensorProduct ℤ_[ℓ] R (H1 G (DivisibleTateTwist ℓ χ_cyc j)) ≃ₗ[R]
      H1 G (UntwistedDivisibleTate R χ_cyc j) := by
  classical
  let _ : Module ℤ_[ℓ] (H1 G (DivisibleTateTwist ℓ χ_cyc j)) :=
    moduleH1Discrete ℤ_[ℓ] G (DivisibleTateTwist ℓ χ_cyc j)
  let _ : Module R (H1 G (UntwistedDivisibleTate R χ_cyc j)) :=
    moduleH1Discrete R G (UntwistedDivisibleTate R χ_cyc j)
  let _ : Module ℤ_[ℓ] (H1 G (UntwistedDivisibleTate R χ_cyc j)) :=
    Module.compHom _ (algebraMap ℤ_[ℓ] R)
  let ι_B := Module.Free.ChooseBasisIndex ℤ_[ℓ] R
  let b : Module.Basis ι_B ℤ_[ℓ] R := Module.Free.chooseBasis ℤ_[ℓ] R
  let bil : R →ₗ[ℤ_[ℓ]] (H1 G (DivisibleTateTwist ℓ χ_cyc j) →ₗ[ℤ_[ℓ]]
      H1 G (UntwistedDivisibleTate R χ_cyc j)) :=
    { toFun := fun r ↦
        { toFun := explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (tmulTateCoeffHom R χ_cyc j r) continuous_of_discreteTopology
            (tmulTateCoeffHom_smul_id R χ_cyc j r)
          map_add' := map_add _
          map_smul' := fun z x ↦ by
            induction x using QuotientAddGroup.induction_on with | _ c =>
            change explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
                (tmulTateCoeffHom R χ_cyc j r) continuous_of_discreteTopology
                (tmulTateCoeffHom_smul_id R χ_cyc j r)
                (smulH1Discrete z (c : H1 G (DivisibleTateTwist ℓ χ_cyc j))) =
              smulH1Discrete (algebraMap ℤ_[ℓ] R z)
                (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
                  (tmulTateCoeffHom R χ_cyc j r) continuous_of_discreteTopology
                  (tmulTateCoeffHom_smul_id R χ_cyc j r)
                  (c : H1 G (DivisibleTateTwist ℓ χ_cyc j)))
            rw [smulH1Discrete_mk, explicitMap1_mk, explicitMap1_mk, smulH1Discrete_mk]
            refine congrArg (H1pi G _) (Subtype.ext (funext fun g ↦ TwistedDivisibleTate.ext ?_))
            rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
            change r ⊗ₜ[ℤ_[ℓ]] (z • (c.1 g).val) =
              (algebraMap ℤ_[ℓ] R z) • (r ⊗ₜ[ℤ_[ℓ]] (c.1 g).val)
            rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
              smul_eq_mul] }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun x ↦ by
        induction x using QuotientAddGroup.induction_on with | _ c =>
        change explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (tmulTateCoeffHom R χ_cyc j (r₁ + r₂)) continuous_of_discreteTopology
            (tmulTateCoeffHom_smul_id R χ_cyc j (r₁ + r₂))
            (c : H1 G (DivisibleTateTwist ℓ χ_cyc j)) =
          explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (tmulTateCoeffHom R χ_cyc j r₁) continuous_of_discreteTopology
            (tmulTateCoeffHom_smul_id R χ_cyc j r₁)
            (c : H1 G (DivisibleTateTwist ℓ χ_cyc j)) +
          explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (tmulTateCoeffHom R χ_cyc j r₂) continuous_of_discreteTopology
            (tmulTateCoeffHom_smul_id R χ_cyc j r₂)
            (c : H1 G (DivisibleTateTwist ℓ χ_cyc j))
        rw [explicitMap1_mk, explicitMap1_mk, explicitMap1_mk]
        change H1pi G _ _ = H1pi G _ _ + H1pi G _ _
        rw [← map_add]
        refine congrArg (H1pi G _) (Subtype.ext (funext fun g ↦ TwistedDivisibleTate.ext ?_))
        rw [AddSubgroup.coe_add, Pi.add_apply, cocyclesMap1_apply, cocyclesMap1_apply,
          cocyclesMap1_apply]
        exact TensorProduct.add_tmul r₁ r₂ (c.1 g).val
      map_smul' := fun z r ↦ LinearMap.ext fun x ↦ by
        induction x using QuotientAddGroup.induction_on with | _ c =>
        change explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (tmulTateCoeffHom R χ_cyc j (z • r)) continuous_of_discreteTopology
            (tmulTateCoeffHom_smul_id R χ_cyc j (z • r))
            (c : H1 G (DivisibleTateTwist ℓ χ_cyc j)) =
          smulH1Discrete (algebraMap ℤ_[ℓ] R z)
            (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
              (tmulTateCoeffHom R χ_cyc j r) continuous_of_discreteTopology
              (tmulTateCoeffHom_smul_id R χ_cyc j r)
              (c : H1 G (DivisibleTateTwist ℓ χ_cyc j)))
        rw [explicitMap1_mk, explicitMap1_mk, smulH1Discrete_mk]
        refine congrArg (H1pi G _) (Subtype.ext (funext fun g ↦ TwistedDivisibleTate.ext ?_))
        rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
        change (z • r) ⊗ₜ[ℤ_[ℓ]] (c.1 g).val = (algebraMap ℤ_[ℓ] R z) • (r ⊗ₜ[ℤ_[ℓ]] (c.1 g).val)
        rw [TensorProduct.smul_tmul', Algebra.smul_def, ← smul_eq_mul, ← TensorProduct.smul_tmul'] }
  let fwdZ := TensorProduct.lift bil
  let fwd : TensorProduct ℤ_[ℓ] R (H1 G (DivisibleTateTwist ℓ χ_cyc j)) →ₗ[R]
      H1 G (UntwistedDivisibleTate R χ_cyc j) :=
    { toFun := fwdZ
      map_add' := fwdZ.map_add
      map_smul' := fun r t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s x =>
          induction x using QuotientAddGroup.induction_on with | _ c =>
          change fwdZ ((r * s) ⊗ₜ[ℤ_[ℓ]] (c : H1 G (DivisibleTateTwist ℓ χ_cyc j))) =
            smulH1Discrete r (fwdZ (s ⊗ₜ[ℤ_[ℓ]] (c : H1 G (DivisibleTateTwist ℓ χ_cyc j))))
          simp only [fwdZ, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk]
          rw [explicitMap1_mk, explicitMap1_mk, smulH1Discrete_mk]
          refine congrArg (H1pi G _) (Subtype.ext (funext fun g ↦ TwistedDivisibleTate.ext ?_))
          rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
          change (r * s) ⊗ₜ[ℤ_[ℓ]] (c.1 g).val = r • (s ⊗ₜ[ℤ_[ℓ]] (c.1 g).val)
          rw [TensorProduct.smul_tmul', smul_eq_mul]
        | add t₁ t₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂] }
  let bwd : H1 G (UntwistedDivisibleTate R χ_cyc j) →ₗ[R]
      TensorProduct ℤ_[ℓ] R (H1 G (DivisibleTateTwist ℓ χ_cyc j)) :=
    { toFun := fun y ↦
        ∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]]
          (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (projTateCoeffHom R χ_cyc j (b.coord i)) continuous_of_discreteTopology
            (projTateCoeffHom_smul_id R χ_cyc j (b.coord i)) y)
      map_add' := fun y₁ y₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun r y ↦ by
        induction y using QuotientAddGroup.induction_on with | _ c =>
        let yc : H1 G (UntwistedDivisibleTate R χ_cyc j) :=
          (c : H1 G (UntwistedDivisibleTate R χ_cyc j))
        change (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]]
            (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
              (projTateCoeffHom R χ_cyc j (b.coord i)) continuous_of_discreteTopology
              (projTateCoeffHom_smul_id R χ_cyc j (b.coord i)) (smulH1Discrete r yc))) =
          r • ∑ k : ι_B, (b k) ⊗ₜ[ℤ_[ℓ]]
            (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
              (projTateCoeffHom R χ_cyc j (b.coord k)) continuous_of_discreteTopology
              (projTateCoeffHom_smul_id R χ_cyc j (b.coord k)) yc)
        rw [Finset.smul_sum]
        have hr_exp : ∀ k : ι_B,
            r • (b k) = ∑ i : ι_B, (b.repr (r * b k) i) • (b i) := fun k ↦ by
          rw [smul_eq_mul, b.sum_repr]
        have hrhs : (∑ k : ι_B, r • ((b k) ⊗ₜ[ℤ_[ℓ]]
              (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
                (projTateCoeffHom R χ_cyc j (b.coord k)) continuous_of_discreteTopology
                (projTateCoeffHom_smul_id R χ_cyc j (b.coord k)) yc))) =
            ∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] (∑ k : ι_B, (b.repr (r * b k) i) •
              (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
                (projTateCoeffHom R χ_cyc j (b.coord k)) continuous_of_discreteTopology
                (projTateCoeffHom_smul_id R χ_cyc j (b.coord k)) yc)) := by
          trans (∑ k : ι_B, ∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] ((b.repr (r * b k) i) •
            (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
              (projTateCoeffHom R χ_cyc j (b.coord k)) continuous_of_discreteTopology
              (projTateCoeffHom_smul_id R χ_cyc j (b.coord k)) yc)))
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [TensorProduct.smul_tmul', hr_exp k, TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun i _ ↦ TensorProduct.smul_tmul _ _ _
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.tmul_sum _ _ _).symm
        rw [hrhs]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg ((b i) ⊗ₜ[ℤ_[ℓ]] ·) ?_
        dsimp only [yc]
        rw [smulH1Discrete_mk, explicitMap1_mk]
        have hsum_mk : (∑ k : ι_B, (b.repr (r * b k) i) •
              (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
                (projTateCoeffHom R χ_cyc j (b.coord k)) continuous_of_discreteTopology
                (projTateCoeffHom_smul_id R χ_cyc j (b.coord k))
                (c : H1 G (UntwistedDivisibleTate R χ_cyc j)))) =
            H1pi G _ (∑ k : ι_B,
              cocyclesMap1 G _ G _ (ContinuousMonoidHom.id G)
                (scalarCoeffHom (G := G) (b.repr (r * b k) i)).toAddMonoidHom
                continuous_of_discreteTopology
                (scalarCoeffHom_smul_id (b.repr (r * b k) i))
                (cocyclesMap1 G _ G _ (ContinuousMonoidHom.id G)
                  (projTateCoeffHom R χ_cyc j (b.coord k)) continuous_of_discreteTopology
                  (projTateCoeffHom_smul_id R χ_cyc j (b.coord k)) c)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [explicitMap1_mk]
          exact smulH1Discrete_mk _ _
        rw [hsum_mk]
        refine congrArg (H1pi G _) (Subtype.ext (funext fun g ↦ DivisibleTateTwist.ext ?_))
        rw [AddSubgroup.val_finsetSum, Finset.sum_apply, cocyclesMap1_apply, cocyclesMap1_apply]
        let valHom : DivisibleTateTwist ℓ χ_cyc j →+ DivisiblePadicQuot ℓ :=
          { toFun := DivisibleTateTwist.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        change _ = valHom (∑ k : ι_B, _)
        rw [map_sum]
        simp_rw [valHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cocyclesMap1_apply]
        change TensorProduct.lift (projTateBil R (b.coord i)) (r • (c.1 g).val) =
          ∑ k : ι_B, (b.repr (r * b k) i) •
            TensorProduct.lift (projTateBil R (b.coord k)) (c.1 g).val
        generalize (c.1 g).val = t_g
        induction t_g using TensorProduct.inductionOn with
        | tmul s x =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change (b.coord i (r * s)) • x = ∑ k : ι_B, (b.repr (r * b k) i) • ((b.coord k s) • x)
          have hcoord : b.coord i (r * s) = ∑ k : ι_B, b.repr (r * b k) i * b.coord k s := by
            have hs : r * s = ∑ k : ι_B, (b.coord k s) • (r * b k) := by
              conv_lhs => rw [← b.sum_repr s]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by
                change r * (b.repr s k • b k) = b.coord k s • (r * b k)
                rw [Algebra.smul_def, Algebra.smul_def, Module.Basis.coord_apply]; ring
            rw [hs, map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.coord_apply,
              mul_comm]
          rw [hcoord, Finset.sum_smul]
          exact Finset.sum_congr rfl fun k _ ↦ mul_smul _ _ _
        | add t₁ t₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [map_add, smul_add] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · ext y
    induction y using QuotientAddGroup.induction_on with | _ c =>
    let yc : H1 G (UntwistedDivisibleTate R χ_cyc j) :=
      (c : H1 G (UntwistedDivisibleTate R χ_cyc j))
    change fwd (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]]
      (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
        (projTateCoeffHom R χ_cyc j (b.coord i)) continuous_of_discreteTopology
        (projTateCoeffHom_smul_id R χ_cyc j (b.coord i))
        (c : H1 G (UntwistedDivisibleTate R χ_cyc j)))) = yc
    rw [map_sum]
    have hsum : (∑ i : ι_B, fwd ((b i) ⊗ₜ[ℤ_[ℓ]]
          (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (projTateCoeffHom R χ_cyc j (b.coord i)) continuous_of_discreteTopology
            (projTateCoeffHom_smul_id R χ_cyc j (b.coord i))
            (c : H1 G (UntwistedDivisibleTate R χ_cyc j))))) =
        H1pi G _ (∑ i : ι_B,
          cocyclesMap1 G _ G _ (ContinuousMonoidHom.id G)
            (tmulTateCoeffHom R χ_cyc j (b i)) continuous_of_discreteTopology
            (tmulTateCoeffHom_smul_id R χ_cyc j (b i))
            (cocyclesMap1 G _ G _ (ContinuousMonoidHom.id G)
              (projTateCoeffHom R χ_cyc j (b.coord i)) continuous_of_discreteTopology
              (projTateCoeffHom_smul_id R χ_cyc j (b.coord i)) c)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
          (tmulTateCoeffHom R χ_cyc j (b i)) continuous_of_discreteTopology
          (tmulTateCoeffHom_smul_id R χ_cyc j (b i))
          (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (projTateCoeffHom R χ_cyc j (b.coord i)) continuous_of_discreteTopology
            (projTateCoeffHom_smul_id R χ_cyc j (b.coord i))
            (c : H1 G (UntwistedDivisibleTate R χ_cyc j))) = _
      rw [explicitMap1_mk, explicitMap1_mk]
      rfl
    rw [hsum]
    refine congrArg (H1pi G _) (Subtype.ext (funext fun g ↦ TwistedDivisibleTate.ext ?_))
    rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
    let valHomT : UntwistedDivisibleTate R χ_cyc j →+
        TensorProduct ℤ_[ℓ] R (DivisiblePadicQuot ℓ) :=
      { toFun := TwistedDivisibleTate.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change valHomT (∑ i : ι_B, _) = (c.1 g).val
    rw [map_sum]
    simp_rw [valHomT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cocyclesMap1_apply]
    change ∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]]
      TensorProduct.lift (projTateBil R (b.coord i)) (c.1 g).val = (c.1 g).val
    generalize (c.1 g).val = t_g
    induction t_g using TensorProduct.inductionOn with
    | tmul r x =>
      change ∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] ((b.repr r i) • x) = r ⊗ₜ[ℤ_[ℓ]] x
      have h1 : (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] ((b.repr r i) • x)) =
          (∑ i : ι_B, (b.repr r i) • b i) ⊗ₜ[ℤ_[ℓ]] x := by
        rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul _ _ _).symm
      rw [h1, b.sum_repr]
    | add t₁ t₂ h₁ h₂ =>
      trans (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] TensorProduct.lift (projTateBil R (b.coord i)) t₁) +
        (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] TensorProduct.lift (projTateBil R (b.coord i)) t₂)
      · rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, TensorProduct.tmul_add]
      · rw [h₁, h₂]
  · refine LinearMap.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul r x =>
      induction x using QuotientAddGroup.induction_on with | _ c =>
      let xc : H1 G (DivisibleTateTwist ℓ χ_cyc j) := (c : H1 G (DivisibleTateTwist ℓ χ_cyc j))
      change (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]]
          (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (projTateCoeffHom R χ_cyc j (b.coord i)) continuous_of_discreteTopology
            (projTateCoeffHom_smul_id R χ_cyc j (b.coord i))
            (fwd (r ⊗ₜ[ℤ_[ℓ]] xc)))) = r ⊗ₜ[ℤ_[ℓ]] xc
      have hstep : ∀ i : ι_B,
          explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (projTateCoeffHom R χ_cyc j (b.coord i)) continuous_of_discreteTopology
            (projTateCoeffHom_smul_id R χ_cyc j (b.coord i))
            (fwd (r ⊗ₜ[ℤ_[ℓ]] xc)) = (b.repr r i) • xc := fun i ↦ by
        change explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
            (projTateCoeffHom R χ_cyc j (b.coord i)) continuous_of_discreteTopology
            (projTateCoeffHom_smul_id R χ_cyc j (b.coord i))
            (explicitMap1 G _ G _ (ContinuousMonoidHom.id G)
              (tmulTateCoeffHom R χ_cyc j r) continuous_of_discreteTopology
              (tmulTateCoeffHom_smul_id R χ_cyc j r)
              (c : H1 G (DivisibleTateTwist ℓ χ_cyc j))) =
          smulH1Discrete (b.repr r i) (c : H1 G (DivisibleTateTwist ℓ χ_cyc j))
        rw [explicitMap1_mk, explicitMap1_mk, smulH1Discrete_mk]
        refine congrArg (H1pi G _) (Subtype.ext (funext fun g ↦ DivisibleTateTwist.ext ?_))
        rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
        rfl
      refine (Finset.sum_congr rfl fun i _ ↦ congrArg ((b i) ⊗ₜ[ℤ_[ℓ]] ·) (hstep i)).trans ?_
      have h1 : (∑ i : ι_B, (b i) ⊗ₜ[ℤ_[ℓ]] ((b.repr r i) • xc)) =
          (∑ i : ι_B, (b.repr r i) • b i) ⊗ₜ[ℤ_[ℓ]] xc := by
        rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul _ _ _).symm
      rw [h1, b.sum_repr]
    | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Evaluation of `tensorH1Equiv` on a pure tensor `r ⊗ [c]`. -/
theorem tensorH1Equiv_tmul_mk {ℓ : ℕ} [Fact ℓ.Prime] (R : Type*) [CommRing R] [Algebra ℤ_[ℓ] R]
    [Module.Finite ℤ_[ℓ] R] [Module.Free ℤ_[ℓ] R]
    {G : Type*} [Group G] [TopologicalSpace G]
    (χ_cyc : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (r : R) (c : Z1 G (DivisibleTateTwist ℓ χ_cyc j)) :
    let _ : Module ℤ_[ℓ] (H1 G (DivisibleTateTwist ℓ χ_cyc j)) :=
      moduleH1Discrete ℤ_[ℓ] G (DivisibleTateTwist ℓ χ_cyc j)
    tensorH1Equiv R χ_cyc j (r ⊗ₜ[ℤ_[ℓ]] (c : H1 G (DivisibleTateTwist ℓ χ_cyc j))) =
      (cocyclesMap1 G _ G _ (ContinuousMonoidHom.id G)
        (tmulTateCoeffHom R χ_cyc j r) continuous_of_discreteTopology
        (tmulTateCoeffHom_smul_id R χ_cyc j r) c : H1 G (UntwistedDivisibleTate R χ_cyc j)) :=
  explicitMap1_mk G _ G _ (ContinuousMonoidHom.id G)
    (tmulTateCoeffHom R χ_cyc j r) continuous_of_discreteTopology
    (tmulTateCoeffHom_smul_id R χ_cyc j r) c

end TwistedTateAndTensorH1

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle

end
