module

public import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerBrauerDescent
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.TateTwistTower
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Tactic.Abel
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.NumberTheory.LocalField.Unramified.ZHat
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison
/-!
# Tate–Shafarevich Place-Set Enlargement Invariance and Bounded-Exponent Finiteness

Building on `KummerBrauerDescent` and `TateTwistTower`, this module establishes local unramified
$H^1$ vanishing, arbitrary place-set enlargement invariance, and bounded-exponent finiteness for
the $S$-ramified Tate–Shafarevich group `sRamifiedTateShafarevich`:

1. **Divisible Kummer–torsion sequence and local unramified $H^1$ vanishing**: we identify
   `DivisibleTateTwist χ j` equivariantly with `DivisiblePadicTateTwist χ j`, construct
   `etaleSelmerDivisibleShortExact`, prove $\ell$-primary torsion of degree-one classes on compact
   profinite groups, and prove unramified local $H^1$ vanishing outside `primesAboveSet F ℓ` for all
   nonzero twists $j \neq 0$.
2. **Place-set enlargement isomorphism and bounded-exponent finiteness**: we construct
   `unramifiedOutsideEnlargeMk`, `sRamifiedShafarevichStructure`, and `sRamifiedTateShafarevich`,
   prove the canonical inflation isomorphism `unramifiedOutsideTateShafarevichEnlargeEquiv` across
   arbitrary place-set enlargements `primesAboveSet F ℓ ⊆ S₁ ⊆ S₂` for $j \neq 0$, and establish
   the bounded-exponent finiteness criterion
   `finite_unramifiedOutsideTateShafarevich_iff_exists_exponent` and enlargement finiteness
   equivalence `finite_unramifiedOutsideTateShafarevich_enlarge_iff`.

## Main declarations

* `etaleSelmerDivisibleEquiv`, `etaleSelmerDivisibleEquiv_smul`, `etaleSelmerTorsionIncl`,
  `etaleSelmerDivisibleShortExact`, `exists_pow_nsmul_eq_zero_h1_divisiblePadic`,
  `subsingleton_h1_zHat_of_surjective_gen_sub`,
  `subsingleton_h1_unramified_divisiblePadicTateTwist`.
* `unramifiedOutsideEnlargeMk`, `unramifiedOutsideEnlargeMk_comp_mk`,
  `surjective_unramifiedOutsideEnlargeMk`, `unramifiedOutsideCyclotomicChar_enlarge`,
  `sRamifiedShafarevichStructure`, `sRamifiedTateShafarevich`,
  `unramifiedOutsideTateShafarevichEnlargeEquiv`,
  `finite_unramifiedOutsideTateShafarevich_iff_exists_exponent`,
  `finite_unramifiedOutsideTateShafarevich_enlarge_iff`.

## Source correspondence

Companion TeX outline: `ShafarevichEnlargementInvariance.tex`
(`\label{sec:es_shafarevich_enlargement}`).

## References

* J. Tate, *Invent. Math.* **36** (1976), 257–274. C. Soulé, *Invent. Math.* **55** (1979),
  251–295. J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, Ch. I, §4.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
open TauCeti TauCeti.ContCohomology
open PaperLib.NumberTheory.Iwasawa PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
open PaperLib.GaloisCohomology.KummerSelmer
open scoped NumberField Topology AdicCompletionExtension

namespace PaperLib.NumberTheory.Iwasawa.EtaleSelmer

/-- Scoped additive group instance on `DivisibleTateTwist χ r`. -/
scoped instance instAddCommGroupDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    AddCommGroup (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instAddCommGroup χ r

/-- Scoped `ℤ_[ℓ]`-scalar action on `DivisibleTateTwist χ r`. -/
scoped instance instSMulPadicIntDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    SMul ℤ_[ℓ] (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instSMulPadicInt χ r

/-- Scoped `ℤ_[ℓ]`-module structure on `DivisibleTateTwist χ r`. -/
scoped instance instModulePadicIntDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    Module ℤ_[ℓ] (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instModulePadicInt χ r

/-- Scoped discrete topology on `DivisibleTateTwist χ r`. -/
scoped instance instTopologicalSpaceDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    TopologicalSpace (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instTopologicalSpace χ r

/-- Scoped discrete-topology property on `DivisibleTateTwist χ r`. -/
scoped instance instDiscreteTopologyDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    DiscreteTopology (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instDiscreteTopology χ r

/-- Scoped topological additive group instance on `DivisibleTateTwist χ r`. -/
scoped instance instIsTopologicalAddGroupDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    IsTopologicalAddGroup (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instIsTopologicalAddGroup χ r

/-- Scoped continuity of `ℤ_[ℓ]`-scalar multiplication on `DivisibleTateTwist χ r`. -/
scoped instance instContinuousSMulPadicIntDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    ContinuousSMul ℤ_[ℓ] (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instContinuousSMulPadicInt χ r

/-- Scoped twisted `G`-action on `DivisibleTateTwist χ r`. -/
scoped instance instSMulGDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    SMul G (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instSMulG χ r

/-- Scoped distributive `G`-action on `DivisibleTateTwist χ r`. -/
scoped instance instDistribMulActionGDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    DistribMulAction G (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instDistribMulActionG χ r

/-- Scoped commutativity of the `G`- and `ℤ_[ℓ]`-actions on `DivisibleTateTwist χ r`. -/
scoped instance instSMulCommClassGPadicIntDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    SMulCommClass G ℤ_[ℓ] (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instSMulCommClassGPadicInt χ r

/-- Scoped continuity of the twisted `G`-action on `DivisibleTateTwist χ r`. -/
scoped instance instContinuousSMulGDivisibleTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    ContinuousSMul G (DivisibleTateTwist χ r) :=
  DivisibleTateTwist.instContinuousSMulG χ r

universe u

/-! ### 1. Divisible Torsion Sequence, Unramified Local $H^1$ Vanishing, and $S$-Enlargement -/

section DivisibleSequenceAndEnlargement

/-- Canonical `ℤ_[ℓ]`-linear equivalence identifying `ℚ_[ℓ] ⧸ (1 : Submodule ℤ_[ℓ] ℚ_[ℓ])`
with `PadicQuotientZ ℓ`. -/
@[expose]
def padicQuotientOneEquiv (ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    (ℚ_[ℓ] ⧸ (1 : Submodule ℤ_[ℓ] ℚ_[ℓ])) ≃ₗ[ℤ_[ℓ]] PadicQuotientZ ℓ :=
  Submodule.quotEquivOfEq _ _ (by
    ext q
    rw [Submodule.mem_one, Submodule.mem_span_singleton]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by simpa [Algebra.algebraMap_eq_smul_one] using hr⟩,
      fun ⟨r, hr⟩ ↦ ⟨r, by simpa [Algebra.algebraMap_eq_smul_one] using hr⟩⟩)

/-- Canonical $G$-equivariant additive equivalence between `CyclotomicTwist.DivisibleTateTwist χ j`
and `SouleEtaleChern.DivisiblePadicTateTwist χ j`. -/
@[expose]
def etaleSelmerDivisibleEquiv {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*} [Group G]
    [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) :
    DivisibleTateTwist χ j ≃+ DivisiblePadicTateTwist χ j where
  toFun z := ⟨padicQuotientOneEquiv ℓ z.val⟩
  invFun w := ⟨(padicQuotientOneEquiv ℓ).symm w.val⟩
  left_inv z := DivisibleTateTwist.ext ((padicQuotientOneEquiv ℓ).symm_apply_apply z.val)
  right_inv w := DivisiblePadicTateTwist.ext ((padicQuotientOneEquiv ℓ).apply_symm_apply w.val)
  map_add' x y := DivisiblePadicTateTwist.ext
    ((map_add (padicQuotientOneEquiv ℓ) x.val y.val).trans
      (DivisiblePadicTateTwist.val_add χ j _ _).symm)

private lemma divisiblePadic_val_sub {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ)
    (x y : DivisiblePadicTateTwist χ j) :
    (x - y).val = x.val - y.val :=
  map_sub ({ toFun := DivisiblePadicTateTwist.val
             map_zero' := DivisiblePadicTateTwist.val_zero χ j
             map_add' := DivisiblePadicTateTwist.val_add χ j } :
    DivisiblePadicTateTwist χ j →+ PadicQuotientZ ℓ) x y

/-- $G$-equivariance of `etaleSelmerDivisibleEquiv`. -/
@[scoped simp]
theorem etaleSelmerDivisibleEquiv_smul {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (g : G) (z : DivisibleTateTwist χ j) :
    etaleSelmerDivisibleEquiv χ j (g • z) = g • etaleSelmerDivisibleEquiv χ j z := by
  apply DivisiblePadicTateTwist.ext
  rw [DivisiblePadicTateTwist.val_smul]
  change padicQuotientOneEquiv ℓ (((charPow χ j g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • z.val) =
    ((χ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • padicQuotientOneEquiv ℓ z.val
  rw [charPow_apply, map_smul]

/-- $G$-equivariance of `(etaleSelmerDivisibleEquiv χ j).symm`. -/
@[scoped simp]
theorem etaleSelmerDivisibleEquiv_symm_smul {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (g : G) (w : DivisiblePadicTateTwist χ j) :
    (etaleSelmerDivisibleEquiv χ j).symm (g • w) = g • (etaleSelmerDivisibleEquiv χ j).symm w :=
  AddEquiv.symm_map_smul_of_map_smul (etaleSelmerDivisibleEquiv χ j)
    (etaleSelmerDivisibleEquiv_smul χ j) g w

/-- Canonical $G$-equivariant torsion embedding of `ModPowTateTwist χ j n` into
`DivisiblePadicTateTwist χ j`. -/
@[expose]
def etaleSelmerTorsionIncl {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (n : ℕ) :
    ModPowTateTwist χ j n →+[G] DivisiblePadicTateTwist χ j where
  toAddMonoidHom :=
    (etaleSelmerDivisibleEquiv χ j).toAddMonoidHom.comp (torsionIncl χ j n).toAddMonoidHom
  map_smul' g x := by
    change etaleSelmerDivisibleEquiv χ j (torsionIncl χ j n (g • x)) =
      g • etaleSelmerDivisibleEquiv χ j (torsionIncl χ j n x)
    rw [torsionIncl_equivariant, etaleSelmerDivisibleEquiv_smul]

/-- The Kummer–torsion short exact sequence
`0 → ModPowTateTwist χ j n → DivisiblePadicTateTwist χ j → DivisiblePadicTateTwist χ j → 0`
directly on `SouleEtaleChern.DivisiblePadicTateTwist`. -/
@[expose]
def etaleSelmerDivisibleShortExact {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ) (n : ℕ) :
    DiscreteShortExact G (ModPowTateTwist χ j n) (DivisiblePadicTateTwist χ j)
      (DivisiblePadicTateTwist χ j) where
  incl := (etaleSelmerTorsionIncl χ j n).toAddMonoidHom
  proj := nsmulAddMonoidHom (ℓ ^ n)
  incl_equivariant g x := (etaleSelmerTorsionIncl χ j n).map_smul g x
  proj_equivariant g w := smul_comm (ℓ ^ n) g w
  incl_injective :=
    (etaleSelmerDivisibleEquiv χ j).injective.comp (torsionIncl_injective χ j n)
  proj_surjective w := by
    obtain ⟨z, hz⟩ := (kummerTorsionShortExact χ j n).proj_surjective
      ((etaleSelmerDivisibleEquiv χ j).symm w)
    refine ⟨etaleSelmerDivisibleEquiv χ j z, ?_⟩
    change ℓ ^ n • etaleSelmerDivisibleEquiv χ j z = w
    rw [← map_nsmul, show ℓ ^ n • z = (kummerTorsionShortExact χ j n).proj z from
      (kummerTorsionShortExact_proj_apply χ j n z).symm, hz, AddEquiv.apply_symm_apply]
  exact w := by
    constructor
    · intro hw
      have hw' : ℓ ^ n • (etaleSelmerDivisibleEquiv χ j).symm w = 0 := by
        rw [← map_nsmul]
        exact (etaleSelmerDivisibleEquiv χ j).symm.map_eq_zero_iff.mpr hw
      obtain ⟨x, hx⟩ := (mem_range_torsionIncl_iff χ j n _).mpr hw'
      refine ⟨x, ?_⟩
      change etaleSelmerDivisibleEquiv χ j (torsionIncl χ j n x) = w
      rw [hx, AddEquiv.apply_symm_apply]
    · rintro ⟨x, rfl⟩
      change ℓ ^ n • etaleSelmerDivisibleEquiv χ j (torsionIncl χ j n x) = 0
      rw [← map_nsmul, ← map_nsmul, ModPowTateTwist.pow_nsmul_eq_zero, map_zero, map_zero]

private lemma exists_pow_nsmul_eq_zero_elem {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {G : Type*} [Group G]
    [TopologicalSpace G] {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ} (w : DivisiblePadicTateTwist χ j) :
    ∃ n : ℕ, ℓ ^ n • w = 0 := by
  obtain ⟨n, hn⟩ := DivisibleTateTwist.exists_pow_nsmul_eq_zero χ j
    ((etaleSelmerDivisibleEquiv χ j).symm w)
  refine ⟨n, ?_⟩
  rw [← (etaleSelmerDivisibleEquiv χ j).apply_symm_apply w, ← map_nsmul, hn, map_zero]

/-- On any compact topological group `G`, every class in `H1 G (DivisiblePadicTateTwist χ j)` is
annihilated by `ℓ ^ n` for some `n : ℕ`. -/
theorem exists_pow_nsmul_eq_zero_h1_divisiblePadic {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] {G : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (j : ℤ)
    (x : H1 G (DivisiblePadicTateTwist χ j)) :
    ∃ n : ℕ, ℓ ^ n • x = 0 := by
  induction x using QuotientAddGroup.induction_on with | H c => ?_
  have hcont : Continuous (c : G → DivisiblePadicTateTwist χ j) := (mem_Z1_iff.mp c.2).1
  have hfin_range : (Set.range (c : G → DivisiblePadicTateTwist χ j)).Finite :=
    (isCompact_range hcont).finite_of_discrete
  choose nFn hnFn using fun y : Set.range (c : G → DivisiblePadicTateTwist χ j) ↦
    exists_pow_nsmul_eq_zero_elem y.1
  let instLocal1 : Fintype (Set.range (c : G → DivisiblePadicTateTwist χ j)) := hfin_range.fintype
  let N : ℕ := Finset.univ.sup nFn
  refine ⟨N, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul]
  suffices hc0 : ℓ ^ N • c = 0 by rw [hc0, QuotientAddGroup.mk_zero]
  apply Subtype.ext
  funext g
  change ℓ ^ N • (c : G → DivisiblePadicTateTwist χ j) g = 0
  let yg : Set.range (c : G → DivisiblePadicTateTwist χ j) := ⟨c.1 g, ⟨g, rfl⟩⟩
  have hle : nFn yg ≤ N := Finset.le_sup (Finset.mem_univ yg)
  have hpow : ℓ ^ N = ℓ ^ (N - nFn yg) * ℓ ^ nFn yg := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_smul, hnFn yg, smul_zero]

private lemma eq_zero_of_eq_add_self {A : Type*} [AddCommGroup A] {x : A} (h : x = x + x) :
    x = 0 := by
  calc x = (x + x) - x := (add_sub_cancel_right x x).symm
    _ = x - x := by rw [← h]
    _ = 0 := sub_self x

/-- **Vanishing of $H^1(\widehat{\mathbb{Z}}, M)$ under Surjective Frobenius-Minus-One**:
if `M` is a discrete continuous `zHat`-module on which `m ↦ zHat.gen • m - m` is surjective, then
`H1 zHat M` is a `Subsingleton`. -/
theorem subsingleton_h1_zHat_of_surjective_gen_sub {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction zHat.{u} M]
    [ContinuousSMul zHat.{u} M]
    (hsurj : Function.Surjective (fun m : M ↦ (zHat.gen : zHat.{u}) • m - m)) :
    Subsingleton (H1 zHat.{u} M) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ w : H1 zHat.{u} M, w = 0 by rw [h0 x, h0 y]
  intro w
  induction w using QuotientAddGroup.induction_on with | H c => ?_
  obtain ⟨hcont_c, hcoc_c⟩ := mem_Z1_iff.mp c.2
  obtain ⟨m, hm⟩ := hsurj ((c : zHat.{u} → M) zHat.gen)
  let f : zHat.{u} → M := fun z ↦ (c : zHat.{u} → M) z - (z • m - m)
  have hf_cont : Continuous f :=
    hcont_c.sub ((continuous_id.smul continuous_const).sub continuous_const)
  have hf_coc : ∀ a b : zHat.{u}, f (a * b) = a • f b + f a := fun a b ↦ by
    dsimp [f]
    rw [hcoc_c a b, mul_smul, smul_sub, smul_sub]
    abel
  have hf_one : f 1 = 0 := by
    have h1 := hf_coc 1 1
    rw [mul_one, one_smul] at h1
    exact eq_zero_of_eq_add_self h1
  have hf_gen : f zHat.gen = 0 := sub_eq_zero.mpr hm.symm
  let K : Subgroup zHat.{u} :=
    { carrier := {z | f z = 0}
      one_mem' := hf_one
      mul_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, hf_coc a b, ha, hb, smul_zero, add_zero]
      inv_mem' := fun {a} ha ↦ by
        rw [Set.mem_ofPred_eq]
        have h := hf_coc a⁻¹ a
        rw [inv_mul_cancel, hf_one, ha, smul_zero, zero_add] at h
        exact h.symm }
  have hgen_K : (zHat.gen : zHat.{u}) ∈ K := hf_gen
  have hofInt : ∀ z : Multiplicative ℤ, f ((zHat.ofInt : Multiplicative ℤ →* zHat.{u}) z) = 0 := by
    intro z
    let k : ℤ := Multiplicative.toAdd z
    have hk : Multiplicative.ofAdd k = z := rfl
    rw [← hk, zHat.ofInt_ofAdd]
    exact K.zpow_mem hgen_K k
  have hf_zero : f = 0 :=
    zHat.denseRange_ofInt.equalizer hf_cont continuous_const (funext hofInt)
  rw [H1pi_eq_zero_iff, mem_B1_iff]
  refine ⟨m, fun z ↦ ?_⟩
  have hz0 : (c : zHat.{u} → M) z - (z • m - m) = 0 := congrFun hf_zero z
  exact (sub_eq_zero.mp hz0).symm

private lemma surjective_padicInt_sub_one_smul_padicQuotientZ {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {u : ℤ_[ℓ]ˣ} (hu : u ≠ 1) :
    Function.Surjective (fun y : PadicQuotientZ ℓ ↦ ((u : ℤ_[ℓ]) - 1) • y) := by
  intro y
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let d : ℤ_[ℓ] := (u : ℤ_[ℓ]) - 1
  have hd_ne : d ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hu (Units.ext (h.trans Units.val_one.symm))
  have hd_alg_ne : algebraMap ℤ_[ℓ] ℚ_[ℓ] d ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])).mpr hd_ne
  let q₀ : ℚ_[ℓ] := (algebraMap ℤ_[ℓ] ℚ_[ℓ] d)⁻¹ * q
  refine ⟨Submodule.Quotient.mk q₀, ?_⟩
  change Submodule.Quotient.mk (d • q₀) = Submodule.Quotient.mk q
  congr 1
  rw [Algebra.smul_def]
  exact mul_inv_cancel_left₀ hd_alg_ne q

private lemma inertia_localCyclotomicCharacter_eq_one {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesAboveSet F ℓ)
    {σ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hσ : σ ∈ TauCeti.inertiaSubgroup (v.adicCompletion F)) :
    continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F) σ = 1 := by
  let Kv := v.adicCompletion F
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  have hv_not_ℓ : (ℓ : 𝓞 F) ∉ v.asIdeal := mt mem_primesAboveSet_iff.mpr hv
  have hv_not_pow : ((ℓ ^ n : ℕ) : 𝓞 F) ∉ v.asIdeal := by
    rw [Nat.cast_pow]
    exact fun hp ↦ hv_not_ℓ (v.isPrime.mem_of_pow_mem n hp)
  have hp_ndvd : ¬ ringChar 𝓀[Kv] ∣ ℓ ^ n :=
    mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hv_not_pow
  have hm_cop : (ℓ ^ n).Coprime (ringChar 𝓀[Kv]) :=
    ((CharP.prime_ringChar 𝓀[Kv]).coprime_iff_not_dvd.mpr hp_ndvd).symm
  have hInst1 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  have hInst2 : CharZero Kv :=
    ⟨fun a b h ↦ Nat.cast_injective (R := F) ((algebraMap F Kv).injective <| by
      rw [map_natCast, map_natCast]
      exact h)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure Kv) (ℓ ^ n)
  let σK : Gal(AlgebraicClosure Kv/Kv) := σ
  have hfix : σK ζ = ζ :=
    apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hm_cop hζ.pow_eq_one
  have hspec := cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ.pow_eq_one
  rw [← localCyclotomicCharacter_apply, ← continuousLocalCyclotomicCharacter_apply] at hspec
  change σK ζ = _ at hspec
  rw [hfix] at hspec
  rcases eq_or_ne n 0 with rfl | hn0
  · exact (ZMod.subsingleton_iff.mpr (pow_zero ℓ)).elim _ _
  · have h1_lt : 1 < ℓ ^ n := one_lt_pow₀ hℓ.out.one_lt hn0
    have hpow1 : ζ ^ (PadicInt.toZModPow n
        (continuousLocalCyclotomicCharacter ℓ Kv σ : ℤ_[ℓ])).val = ζ ^ 1 := by
      rw [← hspec, pow_one]
    have hval1 : (PadicInt.toZModPow n
        (continuousLocalCyclotomicCharacter ℓ Kv σ : ℤ_[ℓ])).val =
        (1 : ZMod (ℓ ^ n)).val := by
      rw [ZMod.val_one'' h1_lt.ne']
      exact hζ.pow_inj (ZMod.val_lt _) h1_lt hpow1
    rw [Units.val_one, map_one]
    exact ZMod.val_injective (ℓ ^ n) hval1

private lemma nat_lt_pow_self {b : ℕ} (hb : 1 < b) : ∀ k : ℕ, k < b ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
    calc k + 1 < b ^ k + 1 := Nat.add_lt_add_right ih 1
      _ ≤ b ^ k + b ^ k := Nat.add_le_add_left h1 _
      _ = 2 * b ^ k := (two_mul _).symm
      _ ≤ b * b ^ k := Nat.mul_le_mul_right _ hb
      _ = b ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma frobenius_lift_cyclotomic_zpow_ne_one {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesAboveSet F ℓ) {j : ℤ} (hj : j ≠ 0)
    {σ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hσ_frob : restrictMaximalUnramifiedHom (v.adicCompletion F) σ =
      maximalUnramifiedFrobenius (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))) :
    continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F) σ ^ j ≠ 1 := by
  let Kv := v.adicCompletion F
  have hInst1 : CharZero Kv :=
    ⟨fun a b h ↦ Nat.cast_injective (R := F) ((algebraMap F Kv).injective <| by
      rw [map_natCast, map_natCast]
      exact h)⟩
  let q := Nat.card 𝓀[Kv]
  have hq_gt1 : 1 < q := Finite.one_lt_card
  let m : ℕ := j.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hj
  have hqm_gt1 : 1 < q ^ m := one_lt_pow₀ hq_gt1 hm_pos.ne'
  let r : ℕ := q ^ m
  have hr_lt : q ^ m < ℓ ^ r := nat_lt_pow_self hℓ.out.one_lt r
  have hr_ne : r ≠ 0 := by omega
  have hv_not_pow : ((ℓ ^ r : ℕ) : 𝓞 F) ∉ v.asIdeal := by
    rw [Nat.cast_pow]
    exact fun hp ↦ hv (mem_primesAboveSet_iff.mpr (v.isPrime.mem_of_pow_mem r hp))
  have hp_ndvd : ¬ ringChar 𝓀[Kv] ∣ ℓ ^ r :=
    mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hv_not_pow
  have hp_not_dvd_ℓ : ¬ ringChar 𝓀[Kv] ∣ ℓ := fun hd ↦ hp_ndvd (dvd_pow hd hr_ne)
  have hcop_p : (ringChar 𝓀[Kv]).Coprime ℓ :=
    (CharP.prime_ringChar 𝓀[Kv]).coprime_iff_not_dvd.mpr hp_not_dvd_ℓ
  let instLocal1 : Fintype 𝓀[Kv] := Fintype.ofFinite 𝓀[Kv]
  obtain ⟨f_deg, -, hf_card⟩ := FiniteField.card 𝓀[Kv] (ringChar 𝓀[Kv])
  have hq_eq : q = (ringChar 𝓀[Kv]) ^ (f_deg : ℕ) := by
    rw [← Nat.card_eq_fintype_card] at hf_card
    exact hf_card
  have hcop_q : q.Coprime (ℓ ^ r) := by
    rw [hq_eq]
    exact (hcop_p.pow_left _).pow_right r
  have hInst2 : NeZero (ℓ ^ r) := ⟨pow_ne_zero r hℓ.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure Kv) (ℓ ^ r)
  have hζ_pow_one : ζ ^ (ℓ ^ r) =
      algebraMap Kv (AlgebraicClosure Kv) ((1 : Kvˣ) : Kv) := by
    rw [hζ.pow_eq_one, Units.val_one, map_one]
  have hζ_ur : ζ ∈ maximalUnramifiedExtension Kv (AlgebraicClosure Kv) :=
    mem_maximalUnramifiedExtension_of_pow_eq hp_ndvd (one_mem (unitFiltration Kv 0)) hζ_pow_one
  let ζu : maximalUnramifiedExtension Kv (AlgebraicClosure Kv) := ⟨ζ, hζ_ur⟩
  have htot_ne : (ℓ ^ r).totient ≠ 0 := (Nat.totient_pos.mpr (pow_pos hℓ.out.pos r)).ne'
  have hmod_tot : q ^ (ℓ ^ r).totient % (ℓ ^ r) = 1 % (ℓ ^ r) :=
    Nat.ModEq.pow_totient hcop_q
  have h1_lt_lr : 1 < ℓ ^ r := one_lt_pow₀ hℓ.out.one_lt hr_ne
  have hζu_frob_root : ζu ^ q ^ (ℓ ^ r).totient = ζu := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    change ζ ^ (q ^ (ℓ ^ r).totient) = ζ
    rw [pow_eq_pow_mod _ hζ.pow_eq_one, hmod_tot, Nat.mod_eq_of_lt h1_lt_lr, pow_one]
  have hfrob_ζ : maximalUnramifiedFrobenius Kv (AlgebraicClosure Kv) ζu = ζu ^ q :=
    maximalUnramifiedFrobenius_apply_of_pow_natCard_pow_eq_self htot_ne hζu_frob_root
  let σK : Gal(AlgebraicClosure Kv/Kv) := σ
  have hσ_ζ : σK ζ = ζ ^ q := by
    have hcomm := restrictMaximalUnramifiedHom_coe_apply σ ζu
    rw [hσ_frob, hfrob_ζ, SubmonoidClass.coe_pow] at hcomm
    exact hcomm.symm
  have hspec := cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ.pow_eq_one
  rw [← localCyclotomicCharacter_apply, ← continuousLocalCyclotomicCharacter_apply] at hspec
  change σK ζ = _ at hspec
  rw [hσ_ζ] at hspec
  have htoZMod : PadicInt.toZModPow r
      (continuousLocalCyclotomicCharacter ℓ Kv σ : ℤ_[ℓ]) = (q : ZMod (ℓ ^ r)) := by
    have hq_mod : ζ ^ ((q : ZMod (ℓ ^ r)).val) = ζ ^ q := by
      rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    have hpow_eq : ζ ^ ((q : ZMod (ℓ ^ r)).val) =
        ζ ^ (PadicInt.toZModPow r (continuousLocalCyclotomicCharacter ℓ Kv σ : ℤ_[ℓ])).val :=
      hq_mod.trans hspec
    exact (ZMod.val_injective (ℓ ^ r)
      (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow_eq)).symm
  intro hpow1
  have hm1 : continuousLocalCyclotomicCharacter ℓ Kv σ ^ m = 1 := by
    rcases Int.natAbs_eq j with hj_eq | hj_neg
    · rw [hj_eq, zpow_natCast] at hpow1
      exact hpow1
    · rw [hj_neg, zpow_neg, zpow_natCast, inv_eq_one] at hpow1
      exact hpow1
  have hmod1 : PadicInt.toZModPow r
      ((continuousLocalCyclotomicCharacter ℓ Kv σ ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
    rw [hm1, Units.val_one, map_one]
  rw [Units.val_pow_eq_pow_val, map_pow, htoZMod, ← Nat.cast_pow] at hmod1
  have hval_eq : ((q ^ m : ℕ) : ZMod (ℓ ^ r)).val = (1 : ZMod (ℓ ^ r)).val :=
    congrArg ZMod.val hmod1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt, ZMod.val_one'' h1_lt_lr.ne'] at hval_eq
  omega

private lemma subsingleton_H1_of_equiv_zHat
    {Q M : Type*} [Group Q] [TopologicalSpace Q]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Q M] [ContinuousSMul Q M] (e : Q ≃ₜ* zHat)
    (hsurj : Function.Surjective (fun m : M ↦ e.symm zHat.gen • m - m)) :
    Subsingleton (H1 Q M) := by
  let instLocal1 : DistribMulAction zHat M := DistribMulAction.compHom M e.symm.toMonoidHom
  have hInst1 : ContinuousSMul zHat M :=
    { continuous_smul := by
        let actQ : Q × M → M := fun p ↦ p.1 • p.2
        have hcontQ : Continuous actQ := continuous_smul
        exact hcontQ.comp (e.symm.continuous.prodMap continuous_id) }
  have hInst2 : Subsingleton (H1 zHat M) := subsingleton_h1_zHat_of_surjective_gen_sub hsurj
  let eH1 := explicitMap1Equiv zHat M Q M e (AddEquiv.refl M)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun q x ↦ by
      change e.symm (e q) • x = q • x
      rw [e.symm_apply_apply])
  exact eH1.symm.injective.subsingleton

/-- **Local Unramified $H^1$ Vanishing on `DivisiblePadicTateTwist` Outside $S_\ell$**:
for every prime `ℓ`, number field `F`, place `v ∉ primesAboveSet F ℓ`, and nonzero twist `j ≠ 0`,
the unramified local cohomology group
`H1 (G_{F_v} ⧸ I_v) (FixedPoints.addSubgroup I_v (DivisiblePadicTateTwist χ_v j))` vanishes. -/
theorem subsingleton_h1_unramified_divisiblePadicTateTwist {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesAboveSet F ℓ) {j : ℤ} (hj : j ≠ 0) :
    Subsingleton (H1
      (Field.absoluteGaloisGroup (v.adicCompletion F) ⧸
        TauCeti.inertiaSubgroup (v.adicCompletion F))
      (FixedPoints.addSubgroup (TauCeti.inertiaSubgroup (v.adicCompletion F))
        (DivisiblePadicTateTwist
          (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j))) := by
  let Kv := v.adicCompletion F
  let I_v := TauCeti.inertiaSubgroup Kv
  let χ_v := continuousLocalCyclotomicCharacter ℓ Kv
  let D_v := DivisiblePadicTateTwist χ_v j
  let M_v := FixedPoints.addSubgroup I_v D_v
  have hIv_triv : ∀ d : D_v, d ∈ M_v := fun d ⟨σ, hσ⟩ ↦ by
    apply DivisiblePadicTateTwist.ext
    rw [Subgroup.smul_def, DivisiblePadicTateTwist.val_smul,
      inertia_localCyclotomicCharacter_eq_one hv hσ, one_zpow, Units.val_one, one_smul]
  let eZ : (Field.absoluteGaloisGroup Kv ⧸ I_v) ≃ₜ* zHat :=
    (absoluteGaloisGroupQuotientEquivOfEq (inertiaSubgroup_def Kv)).trans
      (maximalUnramifiedGaloisGroupEquivZHat Kv (AlgebraicClosure Kv))
  let q_gen : Field.absoluteGaloisGroup Kv ⧸ I_v := eZ.symm zHat.gen
  obtain ⟨σ_gen, hσ_gen⟩ := QuotientGroup.mk_surjective q_gen
  have hσ_frob : restrictMaximalUnramifiedHom Kv σ_gen =
      maximalUnramifiedFrobenius Kv (AlgebraicClosure Kv) := by
    have hq : absoluteGaloisGroupQuotientEquivOfEq (inertiaSubgroup_def Kv)
        (σ_gen : Field.absoluteGaloisGroup Kv ⧸ I_v) =
        (maximalUnramifiedGaloisGroupEquivZHat Kv (AlgebraicClosure Kv)).symm zHat.gen := by
      change absoluteGaloisGroupQuotientEquivOfEq (inertiaSubgroup_def Kv)
        (QuotientGroup.mk σ_gen) = _
      rw [hσ_gen]
      exact (absoluteGaloisGroupQuotientEquivOfEq (inertiaSubgroup_def Kv)).apply_symm_apply _
    rw [absoluteGaloisGroupQuotientEquivOfEq_mk (inertiaSubgroup_def Kv) σ_gen,
      maximalUnramifiedGaloisGroupEquivZHat_symm_apply_gen] at hq
    let σ_gal : Gal(AlgebraicClosure Kv/Kv) := σ_gen
    exact AlgEquiv.ext fun x ↦ Subtype.ext <|
      (restrictMaximalUnramifiedHom_coe_apply σ_gen x).trans
        ((σ_gal.restrictNormal_commutes
          (maximalUnramifiedExtension Kv (AlgebraicClosure Kv)) x).symm.trans
            (congrArg Subtype.val (AlgEquiv.congr_fun hq x)))
  have hu_ne : χ_v σ_gen ^ j ≠ 1 := frobenius_lift_cyclotomic_zpow_ne_one hv hj hσ_frob
  refine subsingleton_H1_of_equiv_zHat eZ fun m ↦ ?_
  obtain ⟨y₀, hy₀⟩ := surjective_padicInt_sub_one_smul_padicQuotientZ hu_ne m.1.val
  let m₀ : M_v := ⟨⟨y₀⟩, hIv_triv ⟨y₀⟩⟩
  refine ⟨m₀, Subtype.ext (DivisiblePadicTateTwist.ext ?_)⟩
  have hsmul : ((q_gen • m₀ : M_v) : D_v) = σ_gen • ⟨y₀⟩ := by
    rw [← hσ_gen, coe_quotient_smul_fixedPoints_addSubgroup σ_gen m₀,
      coe_smul_fixedPoints_addSubgroup σ_gen m₀]
  change (((q_gen • m₀ : M_v) : D_v) - ⟨y₀⟩).val = m.1.val
  rw [hsmul, divisiblePadic_val_sub, DivisiblePadicTateTwist.val_smul]
  calc ((χ_v σ_gen ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • y₀ - y₀
      = ((χ_v σ_gen ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • y₀ - (1 : ℤ_[ℓ]) • y₀ := by rw [one_smul]
    _ = (((χ_v σ_gen ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • y₀ := (sub_smul _ _ _).symm
    _ = m.1.val := hy₀

/-- Canonical continuous surjective Galois restriction homomorphism
`sRamifiedGaloisGroup F S₂ →ₜ* sRamifiedGaloisGroup F S₁` for `S₁ ⊆ S₂`. -/
@[expose]
def unramifiedOutsideEnlargeMk {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    sRamifiedGaloisGroup F S₂ →ₜ* sRamifiedGaloisGroup F S₁ := by
  let M₁ := maximalUnramifiedField F S₁
  let M₂ := maximalUnramifiedField F S₂
  have hmem : ∀ (g : sRamifiedGaloisGroup F S₂) (x : M₁),
      (g ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩).1 ∈ M₁ := by
    intro g x
    obtain ⟨σ, rfl⟩ := surjective_sRamifiedMk F S₂ g
    let σF : Gal(AlgebraicClosure F/F) := σ
    have h2 : (sRamifiedMk F S₂ σ
        ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩ : AlgebraicClosure F) = σF x.1 :=
      σF.restrictNormal_commutes M₂ ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩
    have h1 : (sRamifiedMk F S₁ σ x : AlgebraicClosure F) = σF x.1 :=
      σF.restrictNormal_commutes M₁ x
    rw [h2, ← h1]
    exact (sRamifiedMk F S₁ σ x).2
  let resFun : sRamifiedGaloisGroup F S₂ → sRamifiedGaloisGroup F S₁ :=
    fun g ↦
      { toFun := fun x ↦ ⟨(g ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩).1, hmem g x⟩
        invFun := fun x ↦
          ⟨(g.symm ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩).1, hmem g.symm x⟩
        left_inv := fun x ↦ Subtype.ext (by
          dsimp only
          rw [Subtype.eta]
          exact congrArg Subtype.val
            (g.symm_apply_apply ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩))
        right_inv := fun x ↦ Subtype.ext (by
          dsimp only
          rw [Subtype.eta]
          exact congrArg Subtype.val
            (g.apply_symm_apply ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩))
        map_mul' := fun x y ↦ Subtype.ext (by
          dsimp only
          rw [show (⟨(x * y).1, unramifiedOutsideMaximalField_mono hS (x * y).2⟩ : M₂) =
            ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩ *
              ⟨y.1, unramifiedOutsideMaximalField_mono hS y.2⟩ from Subtype.ext rfl]
          exact congrArg Subtype.val (map_mul g _ _))
        map_add' := fun x y ↦ Subtype.ext (by
          dsimp only
          rw [show (⟨(x + y).1, unramifiedOutsideMaximalField_mono hS (x + y).2⟩ : M₂) =
            ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩ +
              ⟨y.1, unramifiedOutsideMaximalField_mono hS y.2⟩ from Subtype.ext rfl]
          exact congrArg Subtype.val (map_add g _ _))
        commutes' := fun c ↦ Subtype.ext (by
          dsimp only
          rw [show (⟨(algebraMap F M₁ c).1,
            unramifiedOutsideMaximalField_mono hS (algebraMap F M₁ c).2⟩ : M₂) =
            algebraMap F M₂ c from Subtype.ext rfl]
          exact congrArg Subtype.val (g.commutes c)) }
  have hcomp_mk : ∀ σ : Field.absoluteGaloisGroup F,
      resFun (sRamifiedMk F S₂ σ) = sRamifiedMk F S₁ σ := fun σ ↦ by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    let σF : Gal(AlgebraicClosure F/F) := σ
    have h2 : (sRamifiedMk F S₂ σ
        ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩ : AlgebraicClosure F) = σF x.1 :=
      σF.restrictNormal_commutes M₂ ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩
    have h1 : (sRamifiedMk F S₁ σ x : AlgebraicClosure F) = σF x.1 :=
      σF.restrictNormal_commutes M₁ x
    exact h2.trans h1.symm
  have hInst1 : T2Space (sRamifiedGaloisGroup F S₂) := krullTopology_t2
  have hquot : Topology.IsQuotientMap (sRamifiedMk F S₂) :=
    (sRamifiedMk F S₂).continuous.isClosedMap.isQuotientMap
      (sRamifiedMk F S₂).continuous (surjective_sRamifiedMk F S₂)
  exact
    { toFun := resFun
      map_one' := AlgEquiv.ext fun _ ↦ Subtype.ext rfl
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun _ ↦ Subtype.ext rfl
      continuous_toFun := by
        rw [hquot.continuous_iff, show resFun ∘ sRamifiedMk F S₂ =
          sRamifiedMk F S₁ from funext hcomp_mk]
        exact (sRamifiedMk F S₁).continuous }

theorem unramifiedOutsideEnlargeMk_comp_mk {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂)
    (σ : Field.absoluteGaloisGroup F) :
    unramifiedOutsideEnlargeMk hS (sRamifiedMk F S₂ σ) =
      sRamifiedMk F S₁ σ := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  let σF : Gal(AlgebraicClosure F/F) := σ
  have h2 : (sRamifiedMk F S₂ σ
      ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩ : AlgebraicClosure F) = σF x.1 :=
    σF.restrictNormal_commutes (maximalUnramifiedField F S₂)
      ⟨x.1, unramifiedOutsideMaximalField_mono hS x.2⟩
  have h1 : (sRamifiedMk F S₁ σ x : AlgebraicClosure F) = σF x.1 :=
    σF.restrictNormal_commutes (maximalUnramifiedField F S₁) x
  exact h2.trans h1.symm

theorem surjective_unramifiedOutsideEnlargeMk {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    Function.Surjective (unramifiedOutsideEnlargeMk hS) := fun g₁ ↦ by
  obtain ⟨σ, rfl⟩ := surjective_sRamifiedMk F S₁ g₁
  exact ⟨sRamifiedMk F S₂ σ, unramifiedOutsideEnlargeMk_comp_mk hS σ⟩

@[scoped simp]
theorem unramifiedOutsideCyclotomicChar_enlarge {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ : primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) (g : sRamifiedGaloisGroup F S₂) :
    sRamifiedCyclotomicChar ℓ F S₁ hS₁ (unramifiedOutsideEnlargeMk hS g) =
      sRamifiedCyclotomicChar ℓ F S₂ (hS₁.trans hS) g := by
  obtain ⟨σ, rfl⟩ := surjective_sRamifiedMk F S₂ g
  rw [unramifiedOutsideEnlargeMk_comp_mk, sRamifiedCyclotomicChar_mk,
    sRamifiedCyclotomicChar_mk]

private lemma explicitMap1_comp_square_eq
    {G₁ M₁ G₂ M₂ G₃ M₃ G₂' M₂' : Type*}
    [Monoid G₁] [TopologicalSpace G₁]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
      [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [Monoid G₂] [TopologicalSpace G₂]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
      [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    [Monoid G₃] [TopologicalSpace G₃]
    [AddCommGroup M₃] [TopologicalSpace M₃] [IsTopologicalAddGroup M₃]
      [DistribMulAction G₃ M₃] [ContinuousSMul G₃ M₃]
    [Monoid G₂'] [TopologicalSpace G₂']
    [AddCommGroup M₂'] [TopologicalSpace M₂'] [IsTopologicalAddGroup M₂']
      [DistribMulAction G₂' M₂'] [ContinuousSMul G₂' M₂']
    (φ₁ : G₂ →ₜ* G₁) (f₁ : M₁ →+ M₂) (hf₁ : Continuous f₁) (heq₁ : ∀ g m, f₁ (φ₁ g • m) = g • f₁ m)
    (φ₂ : G₃ →ₜ* G₂) (f₂ : M₂ →+ M₃) (hf₂ : Continuous f₂) (heq₂ : ∀ g m, f₂ (φ₂ g • m) = g • f₂ m)
    (ψ₁ : G₂' →ₜ* G₁) (g₁ : M₁ →+ M₂') (hg₁ : Continuous g₁)
    (hgeq₁ : ∀ g m, g₁ (ψ₁ g • m) = g • g₁ m)
    (ψ₂ : G₃ →ₜ* G₂') (g₂ : M₂' →+ M₃) (hg₂ : Continuous g₂)
    (hgeq₂ : ∀ g m, g₂ (ψ₂ g • m) = g • g₂ m)
    (hφ : φ₁.comp φ₂ = ψ₁.comp ψ₂) (hf : f₂.comp f₁ = g₂.comp g₁) (x : H1 G₁ M₁) :
    explicitMap1 G₂ M₂ G₃ M₃ φ₂ f₂ hf₂ heq₂ (explicitMap1 G₁ M₁ G₂ M₂ φ₁ f₁ hf₁ heq₁ x) =
      explicitMap1 G₂' M₂' G₃ M₃ ψ₂ g₂ hg₂ hgeq₂
        (explicitMap1 G₁ M₁ G₂' M₂' ψ₁ g₁ hg₁ hgeq₁ x) := by
  induction x using QuotientAddGroup.induction_on with | H c => ?_
  rw [explicitMap1_mk, explicitMap1_mk, explicitMap1_mk, explicitMap1_mk]
  refine congrArg (fun w : Z1 G₃ M₃ ↦ (w : H1 G₃ M₃)) (Subtype.ext (funext fun g₃ ↦ ?_))
  rw [cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply, cocyclesMap1_apply]
  have hφg := DFunLike.congr_fun hφ g₃
  change φ₁ (φ₂ g₃) = ψ₁ (ψ₂ g₃) at hφg
  rw [hφg]
  exact DFunLike.congr_fun hf ((c : G₁ → M₁) (ψ₁ (ψ₂ g₃)))

private lemma explicitMap1_injective_of_surjective_hom
    {G₁ M₁ G₂ M₂ : Type*} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
      [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
      [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    (π : G₂ →ₜ* G₁) (hπ : Function.Surjective π)
    (e : M₁ ≃+ M₂) (hf : Continuous e.toAddMonoidHom)
    (heq : ∀ g m, e.toAddMonoidHom (π g • m) = g • e.toAddMonoidHom m) :
    Function.Injective
      (explicitMap1 G₁ M₁ G₂ M₂ π e.toAddMonoidHom hf heq) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | H c => ?_
  rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
  obtain ⟨m₂, hm₂⟩ := hx
  rw [H1pi_eq_zero_iff, mem_B1_iff]
  refine ⟨e.symm m₂, fun g₁ ↦ ?_⟩
  obtain ⟨g₂, rfl⟩ := hπ g₁
  apply e.injective
  have hc := hm₂ g₂
  rw [cocyclesMap1_apply, AddEquiv.coe_toAddMonoidHom] at hc
  have heq' : e (π g₂ • e.symm m₂) = g₂ • e (e.symm m₂) := heq g₂ (e.symm m₂)
  rw [map_sub, heq', e.apply_symm_apply, ← hc]

private lemma exists_explicitMap1_eq_of_ker_zero
    {G₁ M₁ G₂ M₂ : Type*} [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [Group G₂] [TopologicalSpace G₂] [CompactSpace G₂]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
      [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
      [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    (π : G₂ →ₜ* G₁) (hπ : Function.Surjective π)
    (e : M₁ ≃+ M₂) (heq : ∀ g m, e.toAddMonoidHom (π g • m) = g • e.toAddMonoidHom m)
    (c₂ : Z1 G₂ M₂) (hker : ∀ u : G₂, π u = 1 → (c₂ : G₂ → M₂) u = 0) :
    ∃ x₁ : H1 G₁ M₁,
      explicitMap1 G₁ M₁ G₂ M₂ π e.toAddMonoidHom continuous_of_discreteTopology heq x₁ =
        (c₂ : H1 G₂ M₂) := by
  obtain ⟨hc₂_cont, hc₂_coc⟩ := mem_Z1_iff.mp c₂.2
  have hconst : ∀ g g' : G₂, π g = π g' → (c₂ : G₂ → M₂) g = (c₂ : G₂ → M₂) g' := by
    intro g g' hgg'
    have hu1 : π (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, hgg', inv_mul_cancel]
    have hmul := hc₂_coc g (g⁻¹ * g')
    rw [mul_inv_cancel_left, hker _ hu1, smul_zero, zero_add] at hmul
    exact hmul.symm
  let f₂ : G₂ → M₁ := fun g₂ ↦ e.symm ((c₂ : G₂ → M₂) g₂)
  have hf₂_cont : Continuous f₂ := continuous_of_discreteTopology.comp hc₂_cont
  let c₁ : G₁ → M₁ := fun g₁ ↦ f₂ (Classical.choose (hπ g₁))
  have hc₁_comp : ∀ g₂ : G₂, c₁ (π g₂) = f₂ g₂ := fun g₂ ↦
    congrArg e.symm (hconst _ g₂ (Classical.choose_spec (hπ (π g₂))))
  have hc₁_cont : Continuous c₁ := by
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : π ⁻¹' (c₁ ⁻¹' s) = f₂ ⁻¹' s := Set.ext fun g₂ ↦ by
      simp only [Set.mem_preimage, hc₁_comp g₂]
    have hcl : IsClosed (π ⁻¹' (c₁ ⁻¹' s)) := hpre ▸ hs.preimage hf₂_cont
    rw [← Set.image_preimage_eq (c₁ ⁻¹' s) hπ]
    exact (hcl.isCompact.image π.continuous).isClosed
  have hc₁_coc : ∀ a₁ b₁ : G₁, c₁ (a₁ * b₁) = a₁ • c₁ b₁ + c₁ a₁ := by
    intro a₁ b₁
    obtain ⟨a₂, rfl⟩ := hπ a₁
    obtain ⟨b₂, rfl⟩ := hπ b₁
    apply e.injective
    have heq' : e (π a₂ • c₁ (π b₂)) = a₂ • e (c₁ (π b₂)) := heq a₂ (c₁ (π b₂))
    rw [← map_mul, hc₁_comp (a₂ * b₂), map_add, heq', hc₁_comp b₂, hc₁_comp a₂]
    simp only [f₂, e.apply_symm_apply]
    exact hc₂_coc a₂ b₂
  let z₁ : Z1 G₁ M₁ := ⟨c₁, mem_Z1_iff.mpr ⟨hc₁_cont, hc₁_coc⟩⟩
  refine ⟨(z₁ : H1 G₁ M₁), ?_⟩
  rw [explicitMap1_mk]
  refine congrArg (fun w : Z1 G₂ M₂ ↦ (w : H1 G₂ M₂)) (Subtype.ext (funext fun g₂ ↦ ?_))
  rw [cocyclesMap1_apply]
  change e (c₁ (π g₂)) = (c₂ : G₂ → M₂) g₂
  rw [hc₁_comp g₂]
  exact e.apply_symm_apply _

private lemma cocycle_conj_eq_zero_of_smul_eq_self
    {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    {c : G → M} (hc : ∀ a b : G, c (a * b) = a • c b + c a)
    {h : G} (hh_act : ∀ g : G, h • c g = c g) (hh0 : c h = 0) (g : G) :
    c (g * h * g⁻¹) = 0 := by
  have hc1 : c 1 = 0 := by
    have h1 := hc 1 1
    rw [mul_one, one_smul] at h1
    exact eq_zero_of_eq_add_self h1
  have hginv : g • c g⁻¹ + c g = 0 := by
    rw [← hc g g⁻¹, mul_inv_cancel, hc1]
  have hhg : c (h * g⁻¹) = c g⁻¹ := by
    rw [hc h g⁻¹, hh_act g⁻¹, hh0, add_zero]
  rw [mul_assoc, hc g (h * g⁻¹), hhg, hginv]

/-- Locally trivial Selmer structure on
`DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) j` imposing vanishing at all
completions `v.1.adicCompletion F` for `v ∈ S`. -/
@[expose]
def sRamifiedShafarevichStructure (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (j : ℤ) :
    SelmerStructure (sRamifiedGaloisGroup F S)
      (DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) j)
      (fun v : S ↦ Field.absoluteGaloisGroup (v.1.adicCompletion F))
      (fun v : S ↦
        DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F)) j) :=
  { groupHom := fun v ↦
      (sRamifiedMk F S).comp
        (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)))
    coeffHom := fun _ ↦
      { toFun := fun x ↦ ⟨x.val⟩
        map_zero' := DivisiblePadicTateTwist.ext (by simp)
        map_add' := fun _ _ ↦ DivisiblePadicTateTwist.ext (by simp) }
    continuous_coeffHom := fun _ ↦ continuous_of_discreteTopology
    coeffHom_smul := fun v h x ↦ by
      apply DivisiblePadicTateTwist.ext
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, DivisiblePadicTateTwist.val_smul]
      change ((sRamifiedCyclotomicChar ℓ F S hSℓ
        (sRamifiedMk F S
          (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h)) ^ j :
            ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x.val =
        ((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F) h ^ j : ℤ_[ℓ]ˣ) :
          ℤ_[ℓ]) • x.val
      rw [sRamifiedCyclotomicChar_mk, localCyclotomicCharacter_map,
        continuousLocalCyclotomicCharacter_apply]
    localCondition := fun _ ↦ ⊥ }

/-- The $S$-ramified Tate–Shafarevich group
$\mathrm{Sha}^1(\mathcal{O}_{F, S}, (\mathbb{Q}_\ell / \mathbb{Z}_\ell)(\chi^j))$ defined as the
Selmer subgroup of `sRamifiedShafarevichStructure ℓ F S hSℓ j`. -/
abbrev sRamifiedTateShafarevich (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (j : ℤ) :
    AddSubgroup (H1 (sRamifiedGaloisGroup F S)
      (DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) j)) :=
  (sRamifiedShafarevichStructure ℓ F S hSℓ j).selmerGroup

/-- Additive equivalence on `DivisiblePadicTateTwist` across `S₁ ⊆ S₂`. -/
@[expose]
def enlargeDivisibleEquiv {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {F : Type u} [Field F]
    [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ : primesAboveSet F ℓ ⊆ S₁) (hS₂ : primesAboveSet F ℓ ⊆ S₂) (j : ℤ) :
    DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S₁ hS₁) j ≃+
      DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S₂ hS₂) j where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := DivisiblePadicTateTwist.ext rfl
  right_inv _ := DivisiblePadicTateTwist.ext rfl
  map_add' _ _ := DivisiblePadicTateTwist.ext (by simp)

/-- Equivariance of `enlargeDivisibleEquiv` along `unramifiedOutsideEnlargeMk hS`. -/
theorem enlargeDivisibleEquiv_smul {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {F : Type u} [Field F]
    [NumberField F] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ : primesAboveSet F ℓ ⊆ S₁) (hS₂ : primesAboveSet F ℓ ⊆ S₂)
    (hS : S₁ ⊆ S₂) (j : ℤ) (g : sRamifiedGaloisGroup F S₂)
    (x : DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S₁ hS₁) j) :
    (enlargeDivisibleEquiv hS₁ hS₂ j).toAddMonoidHom (unramifiedOutsideEnlargeMk hS g • x) =
      g • (enlargeDivisibleEquiv hS₁ hS₂ j).toAddMonoidHom x := by
  apply DivisiblePadicTateTwist.ext
  simp only [enlargeDivisibleEquiv, AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    DivisiblePadicTateTwist.val_smul]
  rw [unramifiedOutsideCyclotomicChar_enlarge hS₁ hS g]

/-- Degree-one inflation homomorphism on divisible Tate twists along `S₁ ⊆ S₂`. -/
@[expose]
def enlargeInflateH1 {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {F : Type u} [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ : primesAboveSet F ℓ ⊆ S₁) (hS₂ : primesAboveSet F ℓ ⊆ S₂)
    (hS : S₁ ⊆ S₂) (j : ℤ) :
    H1 (sRamifiedGaloisGroup F S₁)
      (DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S₁ hS₁) j) →+
    H1 (sRamifiedGaloisGroup F S₂)
      (DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S₂ hS₂) j) :=
  explicitMap1 (sRamifiedGaloisGroup F S₁)
    (DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S₁ hS₁) j)
    (sRamifiedGaloisGroup F S₂)
    (DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S₂ hS₂) j)
    (unramifiedOutsideEnlargeMk hS) (enlargeDivisibleEquiv hS₁ hS₂ j).toAddMonoidHom
    continuous_of_discreteTopology (enlargeDivisibleEquiv_smul hS₁ hS₂ hS j)

/-- Injectivity of `enlargeInflateH1` along `S₁ ⊆ S₂`. -/
theorem enlargeInflateH1_injective {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {F : Type u} [Field F]
    [NumberField F] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ : primesAboveSet F ℓ ⊆ S₁) (hS₂ : primesAboveSet F ℓ ⊆ S₂)
    (hS : S₁ ⊆ S₂) (j : ℤ) :
    Function.Injective (enlargeInflateH1 hS₁ hS₂ hS j) :=
  explicitMap1_injective_of_surjective_hom (unramifiedOutsideEnlargeMk hS)
    (surjective_unramifiedOutsideEnlargeMk hS) (enlargeDivisibleEquiv hS₁ hS₂ j)
    continuous_of_discreteTopology (enlargeDivisibleEquiv_smul hS₁ hS₂ hS j)

/-- Inflation `enlargeInflateH1` maps `sRamifiedTateShafarevich` for `S₁` into `S₂` when `j ≠ 0`. -/
theorem enlargeInflateH1_mem {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {F : Type u} [Field F]
    [NumberField F] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ : primesAboveSet F ℓ ⊆ S₁) (hS₂ : primesAboveSet F ℓ ⊆ S₂)
    (hS : S₁ ⊆ S₂) {j : ℤ} (hj : j ≠ 0)
    (x : sRamifiedTateShafarevich ℓ F S₁ hS₁ j) :
    enlargeInflateH1 hS₁ hS₂ hS j x.1 ∈ sRamifiedTateShafarevich ℓ F S₂ hS₂ j := by
  refine (SelmerStructure.mem_selmerGroup_iff
    (sRamifiedShafarevichStructure ℓ F S₂ hS₂ j)).mpr ?_
  intro ⟨v, hv₂⟩
  rw [SelmerStructure.localization_eq_explicitMap1]
  by_cases hv₁ : v ∈ S₁
  · have hx₁ := (SelmerStructure.mem_selmerGroup_iff
      (sRamifiedShafarevichStructure ℓ F S₁ hS₁ j)).mp x.2 ⟨v, hv₁⟩
    rw [SelmerStructure.localization_eq_explicitMap1] at hx₁
    have heq_loc := explicitMap1_comp_square_eq
      (unramifiedOutsideEnlargeMk hS) (enlargeDivisibleEquiv hS₁ hS₂ j).toAddMonoidHom
      continuous_of_discreteTopology (enlargeDivisibleEquiv_smul hS₁ hS₂ hS j)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).groupHom ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).coeffHom ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).continuous_coeffHom ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).coeffHom_smul ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₁ hS₁ j).groupHom ⟨v, hv₁⟩)
      ((sRamifiedShafarevichStructure ℓ F S₁ hS₁ j).coeffHom ⟨v, hv₁⟩)
      ((sRamifiedShafarevichStructure ℓ F S₁ hS₁ j).continuous_coeffHom ⟨v, hv₁⟩)
      ((sRamifiedShafarevichStructure ℓ F S₁ hS₁ j).coeffHom_smul ⟨v, hv₁⟩)
      (ContinuousMonoidHom.id (Field.absoluteGaloisGroup (v.adicCompletion F)))
      (AddMonoidHom.id
        (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j))
      continuous_of_discreteTopology
      (fun _ _ ↦ rfl)
      (ContinuousMonoidHom.ext fun σ ↦
        unramifiedOutsideEnlargeMk_comp_mk hS
          (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ))
      (AddMonoidHom.ext fun _ ↦ rfl) x.1
    exact heq_loc.trans (by rw [hx₁, map_zero])
  · have hv_not_ℓ : v ∉ primesAboveSet F ℓ := fun hm ↦ hv₁ (hS₁ hm)
    let Kv := v.adicCompletion F
    let I_v := TauCeti.inertiaSubgroup Kv
    let D₁ := DivisiblePadicTateTwist (sRamifiedCyclotomicChar ℓ F S₁ hS₁) j
    let D_v := DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ Kv) j
    have hIv_triv : ∀ d : D_v, d ∈ FixedPoints.addSubgroup I_v D_v := fun d ⟨σ, hσ⟩ ↦ by
      apply DivisiblePadicTateTwist.ext
      rw [Subgroup.smul_def, DivisiblePadicTateTwist.val_smul,
        inertia_localCyclotomicCharacter_eq_one hv_not_ℓ hσ, one_zpow, Units.val_one, one_smul]
    let φ_loc : Field.absoluteGaloisGroup Kv →ₜ* sRamifiedGaloisGroup F S₁ :=
      (sRamifiedMk F S₁).comp (Field.absoluteGaloisGroup.map (algebraMap F Kv))
    have hIv_ker : I_v ≤ φ_loc.toMonoidHom.ker := fun σ hσ ↦
      unramifiedOutsideMk_map_inertia_eq_one hv₁ hσ
    let ψ_v : (Field.absoluteGaloisGroup Kv ⧸ I_v) →ₜ* sRamifiedGaloisGroup F S₁ :=
      { toMonoidHom := QuotientGroup.lift I_v φ_loc.toMonoidHom hIv_ker
        continuous_toFun :=
          QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp φ_loc.continuous }
    let f_v : D₁ →+ FixedPoints.addSubgroup I_v D_v :=
      { toFun := fun d ↦ ⟨⟨d.val⟩, hIv_triv ⟨d.val⟩⟩
        map_zero' := Subtype.ext (DivisiblePadicTateTwist.ext (by
          dsimp [D₁, D_v]
          simp))
        map_add' := fun _ _ ↦ Subtype.ext (DivisiblePadicTateTwist.ext (by
          dsimp [D₁, D_v]
          simp)) }
    have hψf_smul : ∀ (q : Field.absoluteGaloisGroup Kv ⧸ I_v) (d : D₁),
        f_v (ψ_v q • d) = q • f_v d := by
      intro q d
      induction q using QuotientGroup.induction_on with | H σ => ?_
      apply Subtype.ext
      rw [coe_quotient_smul_fixedPoints_addSubgroup]
      apply DivisiblePadicTateTwist.ext
      dsimp only [f_v, AddMonoidHom.coe_mk, ZeroHom.coe_mk, D₁, D_v]
      rw [coe_smul_fixedPoints_addSubgroup, DivisiblePadicTateTwist.val_smul,
        DivisiblePadicTateTwist.val_smul]
      change ((sRamifiedCyclotomicChar ℓ F S₁ hS₁
          (sRamifiedMk F S₁ (Field.absoluteGaloisGroup.map
            (algebraMap F Kv) σ)) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • d.val =
        ((continuousLocalCyclotomicCharacter ℓ Kv σ ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • d.val
      rw [sRamifiedCyclotomicChar_mk, localCyclotomicCharacter_map,
        continuousLocalCyclotomicCharacter_apply]
    have hsub := subsingleton_h1_unramified_divisiblePadicTateTwist hv_not_ℓ hj
    let w_v : H1 (Field.absoluteGaloisGroup Kv ⧸ I_v) (FixedPoints.addSubgroup I_v D_v) :=
      explicitMap1 (sRamifiedGaloisGroup F S₁) D₁ (Field.absoluteGaloisGroup Kv ⧸ I_v)
        (FixedPoints.addSubgroup I_v D_v) ψ_v f_v continuous_of_discreteTopology hψf_smul x.1
    have hw0 : w_v = 0 := hsub.elim w_v 0
    have hfac := explicitMap1_comp_square_eq
      (unramifiedOutsideEnlargeMk hS) (enlargeDivisibleEquiv hS₁ hS₂ j).toAddMonoidHom
      continuous_of_discreteTopology (enlargeDivisibleEquiv_smul hS₁ hS₂ hS j)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).groupHom ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).coeffHom ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).continuous_coeffHom ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).coeffHom_smul ⟨v, hv₂⟩)
      ψ_v f_v continuous_of_discreteTopology hψf_smul
      (Subgroup.quotientMkContinuousMonoidHom I_v)
      (FixedPoints.addSubgroup I_v D_v).subtype
      continuous_of_discreteTopology I_v.fixedPoints_subtype_quotientMk_smul
      (ContinuousMonoidHom.ext fun σ ↦ by
        change unramifiedOutsideEnlargeMk hS
          (sRamifiedMk F S₂ (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ)) =
          ψ_v (Subgroup.quotientMkContinuousMonoidHom I_v σ)
        rw [Subgroup.quotientMkContinuousMonoidHom_apply]
        exact unramifiedOutsideEnlargeMk_comp_mk hS
          (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ))
      (AddMonoidHom.ext fun _ ↦ rfl) x.1
    refine hfac.trans ?_
    change explicitMap1 _ _ _ _ _ _ _ _ w_v = 0
    rw [hw0, map_zero]

/-- Every class in `sRamifiedTateShafarevich ℓ F S₂ hS₂ j` descends along `enlargeInflateH1`
to `sRamifiedTateShafarevich ℓ F S₁ hS₁ j` whenever `primesAboveSet F ℓ ⊆ S₁ ⊆ S₂`. -/
theorem exists_enlargeInflateH1_eq {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {F : Type u} [Field F]
    [NumberField F] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ : primesAboveSet F ℓ ⊆ S₁) (hS₂ : primesAboveSet F ℓ ⊆ S₂)
    (hS : S₁ ⊆ S₂) (j : ℤ)
    (y : sRamifiedTateShafarevich ℓ F S₂ hS₂ j) :
    ∃ x : sRamifiedTateShafarevich ℓ F S₁ hS₁ j,
      enlargeInflateH1 hS₁ hS₂ hS j x.1 = y.1 := by
  let G₁ := sRamifiedGaloisGroup F S₁
  let G₂ := sRamifiedGaloisGroup F S₂
  let χ₂ := sRamifiedCyclotomicChar ℓ F S₂ hS₂
  let D₂ := DivisiblePadicTateTwist χ₂ j
  let π := unramifiedOutsideEnlargeMk hS
  have hy_mem : ∀ v : S₂,
      (sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).localization v y.1 = 0 :=
    (SelmerStructure.mem_selmerGroup_iff _).mp y.2
  obtain ⟨c₂, hcy⟩ : ∃ c₂ : Z1 G₂ D₂, (c₂ : H1 G₂ D₂) = y.1 := QuotientAddGroup.mk_surjective y.1
  obtain ⟨hc₂_cont, hc₂_coc⟩ := mem_Z1_iff.mp c₂.2
  have hfin_range : (Set.range (c₂ : G₂ → D₂)).Finite :=
    (isCompact_range hc₂_cont).finite_of_discrete
  choose nFn hnFn using fun z : Set.range (c₂ : G₂ → D₂) ↦ exists_pow_nsmul_eq_zero_elem z.1
  let instLocal1 : Fintype (Set.range (c₂ : G₂ → D₂)) := hfin_range.fintype
  let n : ℕ := Finset.univ.sup nFn
  have hann_c : ∀ g : G₂, ℓ ^ n • (c₂ : G₂ → D₂) g = 0 := fun g ↦ by
    let zg : Set.range (c₂ : G₂ → D₂) := ⟨(c₂ : G₂ → D₂) g, ⟨g, rfl⟩⟩
    have hle : nFn zg ≤ n := Finset.le_sup (Finset.mem_univ zg)
    have hpow : ℓ ^ n = ℓ ^ (n - nFn zg) * ℓ ^ nFn zg := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul, hnFn zg, smul_zero]
  let modChar : G₂ → ZMod (ℓ ^ n) := fun g ↦ PadicInt.toZModPow n ((χ₂ g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
  have hmod_cont : Continuous modChar :=
    (PadicInt.continuous_toZModPow n).comp
      (Units.continuous_val.comp ((continuous_zpow j).comp χ₂.continuous))
  have htriv_on_im : ∀ {h : G₂}, modChar h = 1 → ∀ g : G₂,
      h • (c₂ : G₂ → D₂) g = (c₂ : G₂ → D₂) g := by
    intro h hh g
    obtain ⟨x_mod, hx_mod⟩ :=
      (etaleSelmerDivisibleShortExact χ₂ j n).exact ((c₂ : G₂ → D₂) g) |>.mp (hann_c g)
    rw [← hx_mod, ← (etaleSelmerDivisibleShortExact χ₂ j n).incl_equivariant h x_mod]
    congr 1
    apply ModPowTateTwist.ext
    change PadicInt.toZModPow n ((charPow χ₂ j h : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * x_mod.val = x_mod.val
    rw [charPow_apply, show PadicInt.toZModPow n ((χ₂ h ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 from hh,
      one_mul]
  have hc1 : (c₂ : G₂ → D₂) 1 = 0 := by
    have h1 := hc₂_coc 1 1
    rw [mul_one, one_smul] at h1
    exact eq_zero_of_eq_add_self h1
  let H : Subgroup G₂ :=
    { carrier := {h | modChar h = 1 ∧ (c₂ : G₂ → D₂) h = 0}
      one_mem' := ⟨by simp [modChar], hc1⟩
      mul_mem' := fun {a b} ⟨ha1, ha0⟩ ⟨hb1, hb0⟩ ↦
        ⟨by
          have hm : modChar (a * b) = modChar a * modChar b := by
            dsimp only [modChar]
            rw [map_mul, (Commute.all (χ₂ a) (χ₂ b)).mul_zpow j, Units.val_mul, map_mul]
          rw [hm, ha1, hb1, mul_one],
         by rw [hc₂_coc a b, hb0, ha0, smul_zero, add_zero]⟩
      inv_mem' := fun {a} ⟨ha1, ha0⟩ ↦ by
        have hinv1 : modChar a⁻¹ = 1 := by
          have hm : modChar a * modChar a⁻¹ = 1 := by
            dsimp only [modChar]
            rw [← map_mul, ← Units.val_mul, ← (Commute.all (χ₂ a) (χ₂ a⁻¹)).mul_zpow j,
              ← map_mul, mul_inv_cancel, map_one, one_zpow, Units.val_one, map_one]
          rwa [ha1, one_mul] at hm
        have hinv0 : (c₂ : G₂ → D₂) a⁻¹ = 0 := by
          have hm := hc₂_coc a⁻¹ a
          rw [inv_mul_cancel, hc1, ha0, smul_zero, zero_add] at hm
          exact hm.symm
        exact ⟨hinv1, hinv0⟩ }
  have hH_open : IsOpen (H : Set G₂) :=
    (isOpen_discrete ({1} : Set (ZMod (ℓ ^ n))) |>.preimage hmod_cont).inter
      (isOpen_discrete ({0} : Set D₂) |>.preimage hc₂_cont)
  have hH_normal : H.Normal := by
    refine ⟨fun h hh g ↦ ?_⟩
    rcases hh with ⟨hh1, hh0⟩
    refine ⟨?_, cocycle_conj_eq_zero_of_smul_eq_self hc₂_coc (htriv_on_im hh1) hh0 g⟩
    have hconj : χ₂ (g * h * g⁻¹) = χ₂ h := by
      rw [map_mul, map_mul, map_inv, mul_right_comm (χ₂ g) (χ₂ h) (χ₂ g)⁻¹,
        mul_inv_cancel, one_mul]
    change PadicInt.toZModPow n ((χ₂ (g * h * g⁻¹) ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1
    rw [hconj]
    exact hh1
  let q₂_gal : Gal(AlgebraicClosure F/F) →* G₂ :=
    AlgEquiv.restrictNormalHom (maximalUnramifiedField F S₂)
  let H_F : Subgroup Gal(AlgebraicClosure F/F) := H.comap q₂_gal
  have hHF_open : IsOpen (H_F : Set Gal(AlgebraicClosure F/F)) :=
    hH_open.preimage (InfiniteGalois.restrictNormalHom_continuous
      (maximalUnramifiedField F S₂))
  have hHF_normal : H_F.Normal := ⟨fun σ hσ τ ↦ by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact hH_normal.conj_mem _ hσ _⟩
  let L : IntermediateField F (AlgebraicClosure F) := IntermediateField.fixedField H_F
  have hfix_L : L.fixingSubgroup = H_F :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H_F, H_F.isClosed_of_isOpen hHF_open⟩
  have hInst1 : FiniteDimensional F L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (hfix_L ▸ hHF_open)
  have hInst2 : IsGalois F L :=
    (InfiniteGalois.normal_iff_isGalois L).mp (hfix_L.symm ▸ hHF_normal)
  have hur_L :
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S₁ → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
    intro v hv₁
    refine (isUnramifiedIn_iff_local_inertia_le_fixingSubgroup L v).mpr fun σ hσ ↦ ?_
    let τ_gal : Gal(AlgebraicClosure F/F) :=
      Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ
    suffices hτ_HF : τ_gal ∈ H_F by
      have hτ_fix : τ_gal ∈ L.fixingSubgroup := hfix_L.symm ▸ hτ_HF
      exact hτ_fix
    rw [Subgroup.mem_comap, show q₂_gal τ_gal = sRamifiedMk F S₂
      (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ) from
        (sRamifiedMk_apply F S₂ _).symm]
    by_cases hv₂ : v ∈ S₂
    · have hv_not_ℓ : v ∉ primesAboveSet F ℓ := fun hm ↦ hv₁ (hS₁ hm)
      let Kv := v.adicCompletion F
      have hχ1 : χ₂ (sRamifiedMk F S₂
          (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ)) = 1 := by
        rw [sRamifiedCyclotomicChar_mk, localCyclotomicCharacter_map,
          ← continuousLocalCyclotomicCharacter_apply]
        exact inertia_localCyclotomicCharacter_eq_one hv_not_ℓ hσ
      have hmod1 : modChar (sRamifiedMk F S₂
          (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ)) = 1 := by
        dsimp only [modChar]
        rw [hχ1, one_zpow, Units.val_one, map_one]
      have hloc0 := hy_mem ⟨v, hv₂⟩
      rw [← hcy, SelmerStructure.localization_eq_explicitMap1, explicitMap1_mk,
        H1pi_eq_zero_iff, mem_B1_iff] at hloc0
      obtain ⟨d_v, hd_v⟩ := hloc0
      have hd_eval := hd_v σ
      rw [cocyclesMap1_apply] at hd_eval
      have hσ_triv : σ • d_v = d_v := by
        apply DivisiblePadicTateTwist.ext
        rw [DivisiblePadicTateTwist.val_smul,
          inertia_localCyclotomicCharacter_eq_one hv_not_ℓ hσ, one_zpow, Units.val_one,
          one_smul]
      rw [hσ_triv, sub_self] at hd_eval
      have hc0 : (c₂ : G₂ → D₂)
          (sRamifiedMk F S₂ (Field.absoluteGaloisGroup.map (algebraMap F Kv) σ)) = 0 :=
        DivisiblePadicTateTwist.ext
          (by simpa [sRamifiedShafarevichStructure] using
            (congrArg DivisiblePadicTateTwist.val hd_eval).symm)
      exact ⟨hmod1, hc0⟩
    · rw [unramifiedOutsideMk_map_inertia_eq_one hv₂ hσ]
      exact H.one_mem
  have hL_le_M1 : L ≤ maximalUnramifiedField F S₁ := by
    rw [unramifiedOutsideMaximalField_eq_sSup]
    exact le_sSup ⟨inferInstance, inferInstance, hur_L⟩
  have hfix_M1_le : (maximalUnramifiedField F S₁).fixingSubgroup ≤ H_F := by
    rw [← hfix_L]
    exact fun σ hσ ⟨x, hx⟩ ↦ hσ ⟨x, hL_le_M1 hx⟩
  have hker_zero : ∀ u : G₂, π u = 1 → (c₂ : G₂ → D₂) u = 0 := by
    intro u hu
    obtain ⟨σ, rfl⟩ := surjective_sRamifiedMk F S₂ u
    rw [unramifiedOutsideEnlargeMk_comp_mk hS σ] at hu
    let σF : Gal(AlgebraicClosure F/F) := σ
    have hσ_fix : σF ∈ (maximalUnramifiedField F S₁).fixingSubgroup := by
      intro x
      have h1 : (sRamifiedMk F S₁ σ x : AlgebraicClosure F) = σF x.1 :=
        σF.restrictNormal_commutes (maximalUnramifiedField F S₁) x
      rw [hu, AlgEquiv.one_apply] at h1
      exact h1.symm
    exact (hfix_M1_le hσ_fix).2
  have hInst3 : T2Space G₁ := krullTopology_t2
  obtain ⟨x₁, hx₁⟩ := exists_explicitMap1_eq_of_ker_zero π
    (surjective_unramifiedOutsideEnlargeMk hS) (enlargeDivisibleEquiv hS₁ hS₂ j)
    (enlargeDivisibleEquiv_smul hS₁ hS₂ hS j) c₂ hker_zero
  have hx₁_mem : x₁ ∈ sRamifiedTateShafarevich ℓ F S₁ hS₁ j := by
    refine (SelmerStructure.mem_selmerGroup_iff
      (sRamifiedShafarevichStructure ℓ F S₁ hS₁ j)).mpr ?_
    intro ⟨v, hv₁⟩
    rw [SelmerStructure.localization_eq_explicitMap1]
    have hv₂ : v ∈ S₂ := hS hv₁
    have heq_loc := explicitMap1_comp_square_eq
      π (enlargeDivisibleEquiv hS₁ hS₂ j).toAddMonoidHom continuous_of_discreteTopology
      (enlargeDivisibleEquiv_smul hS₁ hS₂ hS j)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).groupHom ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).coeffHom ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).continuous_coeffHom ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₂ hS₂ j).coeffHom_smul ⟨v, hv₂⟩)
      ((sRamifiedShafarevichStructure ℓ F S₁ hS₁ j).groupHom ⟨v, hv₁⟩)
      ((sRamifiedShafarevichStructure ℓ F S₁ hS₁ j).coeffHom ⟨v, hv₁⟩)
      ((sRamifiedShafarevichStructure ℓ F S₁ hS₁ j).continuous_coeffHom ⟨v, hv₁⟩)
      ((sRamifiedShafarevichStructure ℓ F S₁ hS₁ j).coeffHom_smul ⟨v, hv₁⟩)
      (ContinuousMonoidHom.id (Field.absoluteGaloisGroup (v.adicCompletion F)))
      (AddMonoidHom.id
        (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j))
      continuous_of_discreteTopology
      (fun _ _ ↦ rfl)
      (ContinuousMonoidHom.ext fun σ ↦
        unramifiedOutsideEnlargeMk_comp_mk hS
          (Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) σ))
      (AddMonoidHom.ext fun _ ↦ rfl) x₁
    rw [explicitMap1_id (Field.absoluteGaloisGroup (v.adicCompletion F))
        (DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.adicCompletion F)) j),
      AddMonoidHom.id_apply] at heq_loc
    have hloc2 := hy_mem ⟨v, hv₂⟩
    rw [← hcy, SelmerStructure.localization_eq_explicitMap1] at hloc2
    exact heq_loc.symm.trans ((congrArg _ hx₁).trans hloc2)
  exact ⟨⟨x₁, hx₁_mem⟩, hx₁.trans hcy⟩

/-- **Place-Set Enlargement Isomorphism for `sRamifiedTateShafarevich`**:
for every prime `ℓ`, algebraic number field `F`, sets of places `primesAboveSet F ℓ ⊆ S₁ ⊆ S₂`
(neither assumed finite!), and nonzero integer twist `j ≠ 0`, inflation along
`unramifiedOutsideEnlargeMk hS` induces a canonical additive isomorphism
`sRamifiedTateShafarevich ℓ F S₁ hS₁ j ≃+ sRamifiedTateShafarevich ℓ F S₂ hS₂ j`. -/
@[expose]
def unramifiedOutsideTateShafarevichEnlargeEquiv (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ : primesAboveSet F ℓ ⊆ S₁) (hS₂ : primesAboveSet F ℓ ⊆ S₂)
    (hS : S₁ ⊆ S₂) {j : ℤ} (hj : j ≠ 0) :
    sRamifiedTateShafarevich ℓ F S₁ hS₁ j ≃+
      sRamifiedTateShafarevich ℓ F S₂ hS₂ j :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨enlargeInflateH1 hS₁ hS₂ hS j x.1, enlargeInflateH1_mem hS₁ hS₂ hS hj x⟩
       map_zero' := Subtype.ext (map_zero (enlargeInflateH1 hS₁ hS₂ hS j))
       map_add' := fun a b ↦ Subtype.ext (map_add (enlargeInflateH1 hS₁ hS₂ hS j) a.1 b.1) } :
      sRamifiedTateShafarevich ℓ F S₁ hS₁ j →+
        sRamifiedTateShafarevich ℓ F S₂ hS₂ j)
    ⟨fun _ _ h ↦ Subtype.ext (enlargeInflateH1_injective hS₁ hS₂ hS j (congrArg Subtype.val h)),
     fun y ↦
       ⟨(exists_enlargeInflateH1_eq hS₁ hS₂ hS j y).choose,
        Subtype.ext (exists_enlargeInflateH1_eq hS₁ hS₂ hS j y).choose_spec⟩⟩

end DivisibleSequenceAndEnlargement

/-! ### 2. Bounded-Exponent Criterion and Place-Set Enlargement Finiteness -/

section ExponentAndEnlargement

private lemma finite_h1_modPow_of_eq_set {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {F : Type u} [Field F]
    [NumberField F] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hEq : S₁ = S₂)
    (hS₁ : primesAboveSet F ℓ ⊆ S₁) (hS₂ : primesAboveSet F ℓ ⊆ S₂) (j : ℤ) (N : ℕ)
    (hfin : Finite (H1 (sRamifiedGaloisGroup F S₁)
      (ModPowTateTwist (sRamifiedCyclotomicChar ℓ F S₁ hS₁) j N))) :
    Finite (H1 (sRamifiedGaloisGroup F S₂)
      (ModPowTateTwist (sRamifiedCyclotomicChar ℓ F S₂ hS₂) j N)) := by
  subst hEq
  exact hfin

/-- **Bounded-Exponent Finiteness Criterion for `sRamifiedTateShafarevich`**:
for any prime `ℓ`, algebraic number field `F`, finite set of places `S` (`hSfin : S.Finite`) with
`primesAboveSet F ℓ ⊆ S`, and integer twist `j : ℤ`, the Tate–Shafarevich group
`sRamifiedTateShafarevich ℓ F S hSℓ j` is finite if and only if it is annihilated by `ℓ ^ N`
for some `N : ℕ`. -/
theorem finite_unramifiedOutsideTateShafarevich_iff_exists_exponent
    (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)] (F : Type u) [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (j : ℤ) :
    Finite (sRamifiedTateShafarevich ℓ F S hSℓ j) ↔
      ∃ N : ℕ, ∀ x ∈ sRamifiedTateShafarevich ℓ F S hSℓ j, ℓ ^ N • x = 0 := by
  constructor
  · intro hfin
    let χ := sRamifiedCyclotomicChar ℓ F S hSℓ
    let instLocal1 : Fintype (sRamifiedTateShafarevich ℓ F S hSℓ j) := Fintype.ofFinite _
    choose nFn hnFn using fun x : sRamifiedTateShafarevich ℓ F S hSℓ j ↦
      exists_pow_nsmul_eq_zero_h1_divisiblePadic χ j x.1
    let N : ℕ := Finset.univ.sup nFn
    refine ⟨N, fun x hx ↦ ?_⟩
    let xs : sRamifiedTateShafarevich ℓ F S hSℓ j := ⟨x, hx⟩
    have hle : nFn xs ≤ N := Finset.le_sup (Finset.mem_univ xs)
    have hpow : ℓ ^ N = ℓ ^ (N - nFn xs) * ℓ ^ nFn xs := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul, hnFn xs, smul_zero]
  · rintro ⟨N, hN⟩
    let S_fin : Finset (HeightOneSpectrum (𝓞 F)) := hSfin.toFinset
    have hcoe : (S_fin : Set (HeightOneSpectrum (𝓞 F))) = S := hSfin.coe_toFinset
    have hSℓ_fin : primesAboveSet F ℓ ⊆ (S_fin : Set (HeightOneSpectrum (𝓞 F))) :=
      hcoe.symm ▸ hSℓ
    have hfin_mod : Finite (H1 (sRamifiedGaloisGroup F S)
        (ModPowTateTwist (sRamifiedCyclotomicChar ℓ F S hSℓ) j N)) :=
      finite_h1_modPow_of_eq_set hcoe hSℓ_fin hSℓ j N
        (finite_h1_modPowTateTwist_unramifiedOutside ℓ F S_fin hSℓ_fin j N)
    let G := sRamifiedGaloisGroup F S
    let χ := sRamifiedCyclotomicChar ℓ F S hSℓ
    let D := DivisiblePadicTateTwist χ j
    let instLocal2 : Finite (H1 G (ModPowTateTwist χ j N)) := hfin_mod
    let KS := etaleSelmerDivisibleShortExact χ j N
    let κ_H1 := explicitCoeff1 G (ModPowTateTwist χ j N)
      KS.inclDistribMulActionHom continuous_of_discreteTopology
    have hproj_nsmul : ∀ x : H1 G D,
        explicitCoeff1 G D KS.projDistribMulActionHom continuous_of_discreteTopology x =
          ℓ ^ N • x :=
      explicitCoeff1_eq_nsmul G D KS.projDistribMulActionHom continuous_of_discreteTopology
        (fun b ↦ KS.projDistribMulActionHom_apply b)
    have hle_range : sRamifiedTateShafarevich ℓ F S hSℓ j ≤ κ_H1.range := by
      intro x hx
      rw [KS.explicitLongExact_H1B, AddMonoidHom.mem_ker, hproj_nsmul]
      exact hN x hx
    have hInst1 : Finite κ_H1.range := Set.finite_range κ_H1 |>.to_subtype
    exact Finite.of_injective (AddSubgroup.inclusion hle_range)
      (AddSubgroup.inclusion_injective hle_range)

/-- **Place-Set Enlargement Invariance of Finiteness for `sRamifiedTateShafarevich`**:
for any `primesAboveSet F ℓ ⊆ S₁ ⊆ S₂` and nonzero `j ≠ 0`, `sRamifiedTateShafarevich` on
`S₁` is finite if and only if it is finite on `S₂`. -/
theorem finite_unramifiedOutsideTateShafarevich_enlarge_iff
    (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hS₁ : primesAboveSet F ℓ ⊆ S₁) (hS₂ : primesAboveSet F ℓ ⊆ S₂)
    (hS : S₁ ⊆ S₂) {j : ℤ} (hj : j ≠ 0) :
    Finite (sRamifiedTateShafarevich ℓ F S₁ hS₁ j) ↔
      Finite (sRamifiedTateShafarevich ℓ F S₂ hS₂ j) :=
  (unramifiedOutsideTateShafarevichEnlargeEquiv ℓ F hS₁ hS₂ hS hj).toEquiv.finite_iff

end ExponentAndEnlargement

end PaperLib.NumberTheory.Iwasawa.EtaleSelmer

end
