/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisWeilSelmer.AbsoluteGaloisFrobenius
public import PaperLib.NumberTheory.GaloisWeilSelmer.MatrixGaloisRep
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact

import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# Tate Global Euler–Poincaré Characteristic and Continuous $p$-adic Tate Twists

Continuous $p$-adic, mod-$p^n$, and $p$-divisible Tate twists over profinite Galois groups with
restricted ramification, Bockstein short exact sequences, unconditional archimedean $H^0$ and
global $H^0$ computations, universal-coefficient Bockstein rank passage, and open conjecture
predicates under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.padicCyclotomicCharUnramified`:
  descent of the continuous $p$-adic cyclotomic character to `GaloisGroupUnramifiedOutside F S`
  when `S` contains all finite places dividing `p`.
* `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.CharPadicIntTwist`,
  `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.CharModPowTwist`,
  `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.CharDivisibleTwist`:
  genuine continuous $\mathbb{Z}_p(i)$, $(\mathbb{Z}/p^n\mathbb{Z})(i)$, and
  $(\mathbb{Q}_p/\mathbb{Z}_p)(i)$ modules for any continuous character `χ : G →ₜ* ℤ_[p]ˣ`,
  specialized to `AbsoluteGaloisGroup F` and `GaloisGroupUnramifiedOutside F S`.
* `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.tateArchimedeanDefect`:
  the Borel–Tate archimedean defect $d_i(F)$ (`r₂` for even `i`, `r₁ + r₂` for odd `i`).
* `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.LeopoldtConjecture`,
  `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.SchneiderNegativeTwistConjecture`:
  open cohomological conjecture predicates.

## Main results

* `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.modPowTwistBocksteinShortExact`,
  `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.divisibleTwistBocksteinShortExact`:
  continuous cohomology Bockstein short exact sequences for Tate twists.
* `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.tate_archimedean_euler_product`:
  unconditional archimedean product
  $\prod_{v \mid \infty} \#H^0(F_v, (\mathbb{Z}/p^n)(i)) / (p^n)^{[F:\mathbb{Q}]} = p^{-n d_i(F)}$.
* `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.h0_padicIntTateTwist_eq_bot`,
  `PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.finite_h0_divisibleTateTwist`:
  unconditional vanishing of global $H^0(\mathbb{Z}_p(i))$ and finiteness of
  $H^0((\mathbb{Q}_p/\mathbb{Z}_p)(i))$ for $i \ne 0$.
* Universal-coefficient Bockstein rank passage
  $\mathrm{rk}_{\mathbb{Z}_p} H^1 - \mathrm{rk}_{\mathbb{Z}_p} H^2 = d_i(F)$:
`PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.bockstein_euler_rank_eq_of_mod_card`.

## References

* J. Tate, *Duality theorems in Galois cohomology over number fields*, Proc. Internat. Congr.
  Math. (Stockholm, 1962), pp. 288–295.
* P. Schneider, *Über gewisse Galoiscohomologiegruppen*, Math. Z. 168 (1979), 181–205.
* J. S. Milne, *Arithmetic Duality Theorems*, Perspect. Math. 1, Academic Press, 1986.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Grundlehren Math.
  Wiss. 323, Springer, 2008.
-/

public section
noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti
open NumberTheory.Galois NumberTheory.GaloisRep
open scoped NumberField Pointwise

/-! ### 1. Unramified $p$-adic cyclotomic character on `GaloisGroupUnramifiedOutside` -/

section CyclotomicDescent

/-- Continuous $p$-adic cyclotomic character `G_{F, S} →ₜ* ℤ_[p]ˣ` descended to the global
Galois group unramified outside a set `S` containing all finite places dividing `p`. -/
def padicCyclotomicCharUnramified (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S) :
    GaloisGroupUnramifiedOutside F S →ₜ* ℤ_[p]ˣ :=
  liftUnramifiedOutside (padicCyclotomicChar p F) fun v hv τ ↦ by
    have hvp : (p : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ hv (hSp v hmem)
    intro g hg
    rw [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.mem_ker]
    exact padicCyclotomicChar_eq_one_of_mem_localInertiaSubgroup p hvp τ hg

theorem padicCyclotomicCharUnramified_mk (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (g : AbsoluteGaloisGroup F) :
    padicCyclotomicCharUnramified F S p hSp (mkUnramifiedOutside F S g) =
      padicCyclotomicChar p F g :=
  liftUnramifiedOutside_mk _ _ g

@[simp]
theorem padicCyclotomicCharUnramified_comp_mk (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S) :
    (padicCyclotomicCharUnramified F S p hSp).comp (mkUnramifiedOutside F S) =
      padicCyclotomicChar p F :=
  liftUnramifiedOutside_comp_mkUnramifiedOutside _ _

end CyclotomicDescent

/-! ### 2. Continuous $p$-adic, mod-$p^n$, and $p$-divisible Tate twists -/

section TateTwistCarriers

private lemma isOpen_padicInt_span_pow (p n : ℕ) [Fact p.Prime] :
    IsOpen (Ideal.span {(p : ℤ_[p]) ^ n} : Set ℤ_[p]) := by
  have hsub : (Ideal.span {(p : ℤ_[p]) ^ n} : Set ℤ_[p]) =
      Metric.ball (0 : ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ) + 1)) := by
    ext x
    simp only [SetLike.mem_coe, Metric.mem_ball, dist_zero_right]
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow,
      PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  rw [hsub]
  exact Metric.isOpen_ball

private lemma continuous_padicInt_toZModPow (p n : ℕ) [Fact p.Prime] :
    Continuous (PadicInt.toZModPow (p := p) n) := by
  rw [continuous_discrete_rng]
  intro q
  obtain ⟨r, rfl⟩ := ZMod.natCast_zmod_surjective q
  have hpre : PadicInt.toZModPow (p := p) n ⁻¹' {(r : ZMod (p ^ n))} =
      (fun x : ℤ_[p] ↦ x - (r : ℤ_[p])) ⁻¹' (Ideal.span {(p : ℤ_[p]) ^ n} : Set ℤ_[p]) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
      ← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]
  rw [hpre]
  exact (isOpen_padicInt_span_pow p n).preimage (continuous_id.sub continuous_const)

private lemma isOpen_padicInt_subring (p : ℕ) [Fact p.Prime] :
    IsOpen (PadicInt.subring p : Set ℚ_[p]) := by
  have hrange : (PadicInt.subring p : Set ℚ_[p]) = Set.range (Subtype.val : ℤ_[p] → ℚ_[p]) := by
    ext x; simp [PadicInt.mem_subring_iff]
  rw [hrange]
  exact (PadicInt.isOpenEmbedding_coe (p := p)).isOpen_range

/-- Continuous $\mathbb{Z}_p$-linear representation $\mathbb{Z}_p(i)$ associated to a
continuous $p$-adic character `χ : G →ₜ* ℤ_[p]ˣ` and integer twist `i : ℤ`. -/
@[ext]
structure CharPadicIntTwist {G : Type*} [Monoid G] [TopologicalSpace G]
    (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) where
  /-- Underlying `ℤ_[p]`-element. -/
  val : ℤ_[p]

namespace CharPadicIntTwist

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {p : ℕ} [Fact p.Prime] {χ : G →ₜ* ℤ_[p]ˣ} {i : ℤ}

instance : Zero (CharPadicIntTwist p χ i) := ⟨⟨0⟩⟩
instance : Add (CharPadicIntTwist p χ i) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance : Neg (CharPadicIntTwist p χ i) := ⟨fun a ↦ ⟨-a.val⟩⟩
instance : Sub (CharPadicIntTwist p χ i) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance : SMul ℕ (CharPadicIntTwist p χ i) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
instance : SMul ℤ (CharPadicIntTwist p χ i) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

instance : AddCommGroup (CharPadicIntTwist p χ i) :=
  Function.Injective.addCommGroup val (fun _ _ h ↦ CharPadicIntTwist.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem add_val (a b : CharPadicIntTwist p χ i) : (a + b).val = a.val + b.val := rfl
@[simp] theorem zero_val : (0 : CharPadicIntTwist p χ i).val = 0 := rfl
@[simp] theorem neg_val (a : CharPadicIntTwist p χ i) : (-a).val = -a.val := rfl
@[simp] theorem sub_val (a b : CharPadicIntTwist p χ i) : (a - b).val = a.val - b.val := rfl

instance : SMul ℤ_[p] (CharPadicIntTwist p χ i) := ⟨fun c a ↦ ⟨c * a.val⟩⟩

@[simp] theorem smul_padicInt_val (c : ℤ_[p]) (a : CharPadicIntTwist p χ i) :
    (c • a).val = c * a.val := rfl

instance : Module ℤ_[p] (CharPadicIntTwist p χ i) where
  one_smul a := by ext; simp [one_mul]
  mul_smul c d a := by ext; simp [mul_assoc]
  smul_zero c := by ext; simp
  smul_add c a b := by ext; simp [mul_add]
  add_smul c d a := by ext; simp [add_mul]
  zero_smul a := by ext; simp

instance : TopologicalSpace (CharPadicIntTwist p χ i) :=
  TopologicalSpace.induced val inferInstance

theorem isInducing_val : Topology.IsInducing (val (p := p) (χ := χ) (i := i)) := ⟨rfl⟩
theorem continuous_val : Continuous (val (p := p) (χ := χ) (i := i)) := isInducing_val.continuous

instance : T2Space (CharPadicIntTwist p χ i) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_val, fun _ _ h ↦ CharPadicIntTwist.ext h⟩

instance : IsTopologicalAddGroup (CharPadicIntTwist p χ i) where
  continuous_add := isInducing_val.continuous_iff.mpr (continuous_val.fst'.add continuous_val.snd')
  continuous_neg := isInducing_val.continuous_iff.mpr continuous_val.neg

instance : ContinuousSMul ℤ_[p] (CharPadicIntTwist p χ i) where
  continuous_smul := isInducing_val.continuous_iff.mpr (continuous_fst.mul continuous_val.snd')

end CharPadicIntTwist

section CharPadicIntTwistGroup
variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {p : ℕ} [Fact p.Prime] {χ : G →ₜ* ℤ_[p]ˣ} {i : ℤ}

instance : SMul G (CharPadicIntTwist p χ i) :=
  ⟨fun g a ↦ ⟨((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * a.val⟩⟩

@[simp] theorem CharPadicIntTwist.smul_group_val (g : G) (a : CharPadicIntTwist p χ i) :
    (g • a).val = ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * a.val := rfl

instance : DistribMulAction G (CharPadicIntTwist p χ i) where
  one_smul a := by ext; simp
  mul_smul g h a := by ext; simp [map_mul, mul_zpow, Units.val_mul, mul_assoc]
  smul_zero g := by ext; simp
  smul_add g a b := by ext; simp [mul_add]

instance : SMulCommClass G ℤ_[p] (CharPadicIntTwist p χ i) where
  smul_comm g c a := by ext; simp [mul_left_comm]

instance : ContinuousSMul G (CharPadicIntTwist p χ i) where
  continuous_smul := CharPadicIntTwist.isInducing_val.continuous_iff.mpr <| by
    have hpow : Continuous (fun g : G ↦ ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p])) :=
      Units.continuous_val.comp ((continuous_zpow i).comp χ.continuous)
    exact (hpow.comp continuous_fst).mul CharPadicIntTwist.continuous_val.snd'

end CharPadicIntTwistGroup

/-- Continuous finite mod-$p^n$ Tate twist $(\mathbb{Z}/p^n\mathbb{Z})(i)$ for a continuous
character `χ : G →ₜ* ℤ_[p]ˣ`. -/
@[ext]
structure CharModPowTwist {G : Type*} [Monoid G] [TopologicalSpace G]
    (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (n : ℕ) (i : ℤ) where
  /-- Underlying `ZMod (p ^ n)`-element. -/
  val : ZMod (p ^ n)

namespace CharModPowTwist

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {p : ℕ} [Fact p.Prime] {χ : G →ₜ* ℤ_[p]ˣ} {n : ℕ} {i : ℤ}

instance : Zero (CharModPowTwist p χ n i) := ⟨⟨0⟩⟩
instance : Add (CharModPowTwist p χ n i) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance : Neg (CharModPowTwist p χ n i) := ⟨fun a ↦ ⟨-a.val⟩⟩
instance : Sub (CharModPowTwist p χ n i) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance : SMul ℕ (CharModPowTwist p χ n i) := ⟨fun k a ↦ ⟨k • a.val⟩⟩
instance : SMul ℤ (CharModPowTwist p χ n i) := ⟨fun k a ↦ ⟨k • a.val⟩⟩

instance : AddCommGroup (CharModPowTwist p χ n i) :=
  Function.Injective.addCommGroup val (fun _ _ h ↦ CharModPowTwist.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem add_val (a b : CharModPowTwist p χ n i) : (a + b).val = a.val + b.val := rfl
@[simp] theorem zero_val : (0 : CharModPowTwist p χ n i).val = 0 := rfl
@[simp] theorem neg_val (a : CharModPowTwist p χ n i) : (-a).val = -a.val := rfl

instance : SMul ℤ_[p] (CharModPowTwist p χ n i) :=
  ⟨fun c a ↦ ⟨PadicInt.toZModPow n c * a.val⟩⟩

@[simp] theorem smul_padicInt_val (c : ℤ_[p]) (a : CharModPowTwist p χ n i) :
    (c • a).val = PadicInt.toZModPow n c * a.val := rfl

instance : Module ℤ_[p] (CharModPowTwist p χ n i) where
  one_smul a := by ext; simp
  mul_smul c d a := by ext; simp [map_mul, mul_assoc]
  smul_zero c := by ext; simp
  smul_add c a b := by ext; simp [mul_add]
  add_smul c d a := by ext; simp [map_add, add_mul]
  zero_smul a := by ext; simp

instance : Finite (CharModPowTwist p χ n i) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_injective val fun _ _ h ↦ CharModPowTwist.ext h

instance : TopologicalSpace (CharModPowTwist p χ n i) := ⊥
instance : DiscreteTopology (CharModPowTwist p χ n i) := ⟨rfl⟩
instance : IsTopologicalAddGroup (CharModPowTwist p χ n i) := inferInstance
instance : ContinuousConstSMul ℤ_[p] (CharModPowTwist p χ n i) :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- Additive equivalence between `CharModPowTwist p χ n i` and `ZMod (p ^ n)`. -/
def addEquivZMod : CharModPowTwist p χ n i ≃+ ZMod (p ^ n) where
  toFun := val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem natCard_eq : Nat.card (CharModPowTwist p χ n i) = p ^ n := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr addEquivZMod.toEquiv, Nat.card_zmod]

end CharModPowTwist

section CharModPowTwistGroup
variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {p : ℕ} [Fact p.Prime] {χ : G →ₜ* ℤ_[p]ˣ} {n : ℕ} {i : ℤ}

instance : SMul G (CharModPowTwist p χ n i) :=
  ⟨fun g a ↦ ⟨PadicInt.toZModPow n ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * a.val⟩⟩

@[simp] theorem CharModPowTwist.smul_group_val (g : G) (a : CharModPowTwist p χ n i) :
    (g • a).val = PadicInt.toZModPow n ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) * a.val := rfl

instance : DistribMulAction G (CharModPowTwist p χ n i) where
  one_smul a := by ext; simp
  mul_smul g h a := by ext; simp [map_mul, mul_zpow, Units.val_mul, mul_assoc]
  smul_zero g := by ext; simp
  smul_add g a b := by ext; simp [mul_add]

instance : SMulCommClass G ℤ_[p] (CharModPowTwist p χ n i) where
  smul_comm g c a := by ext; simp [mul_left_comm]

instance : ContinuousSMul G (CharModPowTwist p χ n i) where
  continuous_smul := by
    rw [continuous_discrete_rng]
    intro y
    let f : G → ZMod (p ^ n) := fun g ↦ PadicInt.toZModPow n ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p])
    have hf : Continuous f :=
      (continuous_padicInt_toZModPow p n).comp
        (Units.continuous_val.comp ((continuous_zpow i).comp χ.continuous))
    have hpre : (fun q : G × CharModPowTwist p χ n i ↦ q.1 • q.2) ⁻¹' {y} =
        ⋃ x : CharModPowTwist p χ n i, (f ⁻¹' {c : ZMod (p ^ n) | c * x.val = y.val}) ×ˢ {x} := by
      ext ⟨g, x⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod,
        Set.mem_ofPred_eq, f]
      constructor
      · intro h; exact ⟨x, ⟨congrArg CharModPowTwist.val h, rfl⟩⟩
      · rintro ⟨x', hx', rfl⟩; exact CharModPowTwist.ext hx'
    rw [hpre]
    exact isOpen_iUnion fun x ↦
      ((isOpen_discrete _).preimage hf).prod (isOpen_discrete _)

end CharModPowTwistGroup

/-- Continuous discrete $p$-divisible Tate twist $(\mathbb{Q}_p/\mathbb{Z}_p)(i)$ associated to
a continuous character `χ : G →ₜ* ℤ_[p]ˣ`. -/
@[ext]
structure CharDivisibleTwist {G : Type*} [Monoid G] [TopologicalSpace G]
    (p : ℕ) [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) where
  /-- Underlying `ℚ_[p] ⧸ ℤ_[p]`-element. -/
  val : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup

namespace CharDivisibleTwist

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {p : ℕ} [Fact p.Prime] {χ : G →ₜ* ℤ_[p]ˣ} {i : ℤ}

/-- Scalar multiplication by `c : ℤ_[q]` on the divisible quotient `ℚ_[q] ⧸ ℤ_[q]`. -/
@[expose] def padicIntQModZSMul (q : ℕ) [Fact q.Prime] (c : ℤ_[q]) :
    ℚ_[q] ⧸ (PadicInt.subring q).toAddSubgroup →+
      ℚ_[q] ⧸ (PadicInt.subring q).toAddSubgroup :=
  QuotientAddGroup.lift (PadicInt.subring q).toAddSubgroup
    ((QuotientAddGroup.mk' _).comp
      { toFun := fun x ↦ (c : ℚ_[q]) * x
        map_zero' := mul_zero _
        map_add' := fun _ _ ↦ mul_add _ _ _ }) fun x hx ↦ by
      change QuotientAddGroup.mk ((c : ℚ_[q]) * x) = 0
      rw [QuotientAddGroup.eq_zero_iff, Subring.mem_toAddSubgroup, PadicInt.mem_subring_iff]
      rw [Subring.mem_toAddSubgroup, PadicInt.mem_subring_iff] at hx
      rw [norm_mul]
      calc ‖(c : ℚ_[q])‖ * ‖x‖ ≤ 1 * 1 :=
          mul_le_mul (PadicInt.norm_le_one c) hx (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

private lemma padicIntQModZSMul_mk {q : ℕ} [Fact q.Prime] (c : ℤ_[q]) (x : ℚ_[q]) :
    padicIntQModZSMul q c (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((c : ℚ_[q]) * x) := rfl

instance : Zero (CharDivisibleTwist p χ i) := ⟨⟨0⟩⟩
instance : Add (CharDivisibleTwist p χ i) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance : Neg (CharDivisibleTwist p χ i) := ⟨fun a ↦ ⟨-a.val⟩⟩
instance : Sub (CharDivisibleTwist p χ i) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance : SMul ℕ (CharDivisibleTwist p χ i) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
instance : SMul ℤ (CharDivisibleTwist p χ i) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

instance : AddCommGroup (CharDivisibleTwist p χ i) :=
  Function.Injective.addCommGroup val (fun _ _ h ↦ CharDivisibleTwist.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem add_val (a b : CharDivisibleTwist p χ i) : (a + b).val = a.val + b.val := rfl
@[simp] theorem zero_val : (0 : CharDivisibleTwist p χ i).val = 0 := rfl
@[simp] theorem neg_val (a : CharDivisibleTwist p χ i) : (-a).val = -a.val := rfl
@[simp] theorem sub_val (a b : CharDivisibleTwist p χ i) : (a - b).val = a.val - b.val := rfl

instance : SMul ℤ_[p] (CharDivisibleTwist p χ i) := ⟨fun c a ↦ ⟨padicIntQModZSMul p c a.val⟩⟩

@[simp] theorem smul_padicInt_val (c : ℤ_[p]) (a : CharDivisibleTwist p χ i) :
    (c • a).val = padicIntQModZSMul p c a.val := rfl

instance : Module ℤ_[p] (CharDivisibleTwist p χ i) where
  one_smul a := by
    ext; rw [smul_padicInt_val]
    exact QuotientAddGroup.induction_on a.val fun x ↦ by simp [padicIntQModZSMul_mk]
  mul_smul c d a := by
    ext; simp only [smul_padicInt_val]
    exact QuotientAddGroup.induction_on a.val fun x ↦ by simp [padicIntQModZSMul_mk, mul_assoc]
  smul_zero c := by ext; simp [smul_padicInt_val]
  smul_add c a b := by ext; simp [smul_padicInt_val]
  add_smul c d a := by
    ext; simp only [add_val, smul_padicInt_val]
    exact QuotientAddGroup.induction_on a.val fun x ↦ by
      simp [padicIntQModZSMul_mk, add_mul, QuotientAddGroup.mk_add]
  zero_smul a := by
    ext; rw [smul_padicInt_val, zero_val]
    exact QuotientAddGroup.induction_on a.val fun x ↦ by simp [padicIntQModZSMul_mk]

/-- Canonical quotient map `ℚ_[p] → CharDivisibleTwist p χ i`. -/
@[expose] def ofPadic (x : ℚ_[p]) : CharDivisibleTwist p χ i := ⟨QuotientAddGroup.mk x⟩

theorem ofPadic_surjective :
    Function.Surjective (ofPadic (p := p) (χ := χ) (i := i)) := fun a ↦ by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective a.val
  exact ⟨x, CharDivisibleTwist.ext hx⟩

@[simp] theorem ofPadic_add (x y : ℚ_[p]) :
    ofPadic (p := p) (χ := χ) (i := i) (x + y) = ofPadic x + ofPadic y := rfl

@[simp] theorem ofPadic_sub (x y : ℚ_[p]) :
    ofPadic (p := p) (χ := χ) (i := i) (x - y) = ofPadic x - ofPadic y := rfl

@[simp] theorem ofPadic_smul (c : ℤ_[p]) (x : ℚ_[p]) :
    ofPadic (p := p) (χ := χ) (i := i) ((c : ℚ_[p]) * x) = c • ofPadic x := rfl

theorem ofPadic_eq_zero_iff (x : ℚ_[p]) :
    ofPadic (p := p) (χ := χ) (i := i) x = 0 ↔ x ∈ PadicInt.subring p := by
  simp [ofPadic, CharDivisibleTwist.ext_iff, QuotientAddGroup.eq_zero_iff]

instance : TopologicalSpace (CharDivisibleTwist p χ i) := ⊥
instance : DiscreteTopology (CharDivisibleTwist p χ i) := ⟨rfl⟩
instance : IsTopologicalAddGroup (CharDivisibleTwist p χ i) := inferInstance
instance : ContinuousConstSMul ℤ_[p] (CharDivisibleTwist p χ i) :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

end CharDivisibleTwist

section CharDivisibleTwistGroup
variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {p : ℕ} [Fact p.Prime] {χ : G →ₜ* ℤ_[p]ˣ} {i : ℤ}

instance : SMul G (CharDivisibleTwist p χ i) :=
  ⟨fun g a ↦ (((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • a)⟩

theorem CharDivisibleTwist.smul_group_eq (g : G) (a : CharDivisibleTwist p χ i) :
    g • a = ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • a := rfl

instance : DistribMulAction G (CharDivisibleTwist p χ i) where
  one_smul a := by change ((χ 1 ^ i : ℤ_[p]ˣ) : ℤ_[p]) • a = a; simp
  mul_smul g h a := by
    change ((χ (g * h) ^ i : ℤ_[p]ˣ) : ℤ_[p]) • a =
      ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • (((χ h ^ i : ℤ_[p]ˣ) : ℤ_[p]) • a)
    simp [map_mul, mul_zpow, Units.val_mul, mul_smul]
  smul_zero g := by change ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • (0 : CharDivisibleTwist p χ i) = 0; simp
  smul_add g a b := by change ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • (a + b) = _; rw [smul_add]; rfl

instance : SMulCommClass G ℤ_[p] (CharDivisibleTwist p χ i) where
  smul_comm g c a := by
    change ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • (c • a) = c • (((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • a)
    rw [smul_smul, mul_comm, ← smul_smul]

instance : ContinuousSMul G (CharDivisibleTwist p χ i) where
  continuous_smul := by
    rw [continuous_discrete_rng]
    intro y
    have hpre : (fun q : G × CharDivisibleTwist p χ i ↦ q.1 • q.2) ⁻¹' {y} =
        ⋃ x : CharDivisibleTwist p χ i, {g : G | g • x = y} ×ˢ {x} := by
      ext ⟨g, x⟩; simp
    rw [hpre]
    refine isOpen_iUnion fun x ↦ IsOpen.prod ?_ (isOpen_discrete _)
    obtain ⟨qx, rfl⟩ := CharDivisibleTwist.ofPadic_surjective (p := p) (χ := χ) (i := i) x
    obtain ⟨qy, rfl⟩ := CharDivisibleTwist.ofPadic_surjective (p := p) (χ := χ) (i := i) y
    have hset : {g : G | g • CharDivisibleTwist.ofPadic qx =
          CharDivisibleTwist.ofPadic (p := p) (χ := χ) (i := i) qy} =
        (fun g : G ↦ (((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * qx - qy) ⁻¹'
          (PadicInt.subring p : Set ℚ_[p]) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
      rw [← sub_eq_zero, ← CharDivisibleTwist.ofPadic_eq_zero_iff (p := p) (χ := χ) (i := i)]
      have hact : g • CharDivisibleTwist.ofPadic (p := p) (χ := χ) (i := i) qx =
          CharDivisibleTwist.ofPadic ((((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * qx) := rfl
      rw [hact, ← CharDivisibleTwist.ofPadic_sub]
    rw [hset]
    have hcont : Continuous (fun g : G ↦
        (((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * qx - qy) := by
      have h1 : Continuous (fun g : G ↦ ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p])) :=
        Units.continuous_val.comp ((continuous_zpow i).comp χ.continuous)
      exact (((PadicInt.isOpenEmbedding_coe (p := p)).continuous.comp h1).mul
        continuous_const).sub continuous_const
    exact (isOpen_padicInt_subring p).preimage hcont

end CharDivisibleTwistGroup

/-- Continuous `AbsoluteGaloisGroup F`-module `ℤ_[p](i)`. -/
abbrev PadicIntTateTwist (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (i : ℤ) :=
  CharPadicIntTwist p (padicCyclotomicChar p F) i

/-- Continuous `AbsoluteGaloisGroup F`-module `(ZMod (p ^ n))(i)`. -/
abbrev ModPowTateTwist (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (n : ℕ) (i : ℤ) :=
  CharModPowTwist p (padicCyclotomicChar p F) n i

/-- Continuous `AbsoluteGaloisGroup F`-module `(ℚ_[p] / ℤ_[p])(i)`. -/
abbrev DivisibleTateTwist (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (i : ℤ) :=
  CharDivisibleTwist p (padicCyclotomicChar p F) i

/-- Continuous `GaloisGroupUnramifiedOutside F S`-module `(ZMod (p ^ n))(i)` for `S_p ⊆ S`. -/
abbrev UnramifiedModPowTateTwist (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (n : ℕ) (i : ℤ) :=
  CharModPowTwist p (padicCyclotomicCharUnramified F S p hSp) n i

/-- Continuous `GaloisGroupUnramifiedOutside F S`-module `(ℚ_[p] / ℤ_[p])(i)` for `S_p ⊆ S`. -/
abbrev UnramifiedDivisibleTateTwist (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (i : ℤ) :=
  CharDivisibleTwist p (padicCyclotomicCharUnramified F S p hSp) i

end TateTwistCarriers

/-! ### 3. Bockstein short exact sequences for Tate twists -/

section BocksteinShortExact

private lemma zmod_mul_pow_injective {p m n : ℕ} [hp : Fact p.Prime] :
    Function.Injective (fun x : ZMod (p ^ m) ↦
      ((p ^ n * x.val : ℕ) : ZMod (p ^ (m + n)))) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have : NeZero (p ^ (m + n)) := ⟨pow_ne_zero (m + n) hp.out.ne_zero⟩
  intro x y hxy
  rw [ZMod.natCast_eq_natCast_iff] at hxy
  have hm : (p ^ n * x.val : ℤ) ≡ (p ^ n * y.val : ℤ) [ZMOD p ^ (m + n)] := by exact_mod_cast hxy
  have hdvd : ((p ^ n : ℤ) * p ^ m) ∣ (p ^ n : ℤ) * ((y.val : ℤ) - x.val) := by
    simpa [mul_sub, pow_add, mul_comm] using Int.modEq_iff_dvd.mp hm
  have hm' : (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD p ^ m] :=
    Int.modEq_iff_dvd.mpr (Int.dvd_of_mul_dvd_mul_left
      (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hdvd)
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ZMod.natCast_eq_natCast_iff]
  exact_mod_cast hm'

/-- Bockstein short exact sequence
`0 → (ℤ/p^m)(i) → (ℤ/p^(m+n))(i) → (ℤ/p^n)(i) → 0` for `ContCohomology`. -/
def modPowTwistBocksteinShortExact {G : Type*} [Monoid G] [TopologicalSpace G]
    {p : ℕ} [hp : Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (m n : ℕ) (i : ℤ) :
    ContCohomology.DiscreteShortExact G (CharModPowTwist p χ m i)
      (CharModPowTwist p χ (m + n) i) (CharModPowTwist p χ n i) :=
  let hdvd_mn : p ^ m ∣ p ^ (m + n) := ⟨p ^ n, pow_add p m n⟩
  let hdvd_nm : p ^ n ∣ p ^ (m + n) := ⟨p ^ m, by rw [pow_add, mul_comm]⟩
  let mCast : ZMod (p ^ (m + n)) →+* ZMod (p ^ m) := ZMod.castHom hdvd_mn (ZMod (p ^ m))
  let gCast : ZMod (p ^ (m + n)) →+* ZMod (p ^ n) := ZMod.castHom hdvd_nm (ZMod (p ^ n))
  { incl :=
      { toFun := fun x ↦ ⟨((p ^ n * x.val.val : ℕ) : ZMod (p ^ (m + n)))⟩
        map_zero' := by
          have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
          ext; simp [ZMod.val_zero]
        map_add' := fun x y ↦ by
          have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
          have : NeZero (p ^ (m + n)) := ⟨pow_ne_zero (m + n) hp.out.ne_zero⟩
          have hmod : (x.val + y.val).val ≡ x.val.val + y.val.val [MOD p ^ m] := by
            rw [ZMod.val_add]; exact Nat.mod_modEq _ _
          obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (by exact_mod_cast hmod :
            ((x.val + y.val).val : ℤ) ≡ (x.val.val + y.val.val : ℤ) [ZMOD p ^ m])
          have hmul : p ^ n * (x.val + y.val).val ≡ p ^ n * (x.val.val + y.val.val)
              [MOD p ^ (m + n)] := by
            refine Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨k, ?_⟩)
            push_cast [pow_add]; linear_combination (p : ℤ) ^ n * hk
          ext
          change (((p ^ n * (x.val + y.val).val : ℕ) : ZMod (p ^ (m + n)))) =
            ((p ^ n * x.val.val : ℕ) : ZMod (p ^ (m + n))) +
            ((p ^ n * y.val.val : ℕ) : ZMod (p ^ (m + n)))
          rw [← Nat.cast_add, ← Nat.mul_add, ZMod.natCast_eq_natCast_iff]
          exact hmul }
    proj :=
      { toFun := fun y ↦ ⟨gCast y.val⟩
        map_zero' := by ext; simp
        map_add' := fun a b ↦ by ext; simp [map_add] }
    incl_equivariant := fun g x ↦ by
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
      have : NeZero (p ^ (m + n)) := ⟨pow_ne_zero (m + n) hp.out.ne_zero⟩
      set u : ℤ_[p] := ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p])
      let cmn := PadicInt.toZModPow (m + n) u
      have hm_eq : PadicInt.toZModPow m u = (cmn.val : ZMod (p ^ m)) := by
        have h1 := congrArg (fun f ↦ f u)
          (PadicInt.zmod_cast_comp_toZModPow (p := p) m (m + n) (Nat.le_add_right m n))
        change mCast cmn = PadicInt.toZModPow m u at h1
        rw [← h1]; conv_lhs => rw [← ZMod.natCast_zmod_val cmn, map_natCast]
      have hmod : ((cmn.val : ZMod (p ^ m)) * x.val).val ≡ cmn.val * x.val.val [MOD p ^ m] := by
        rw [ZMod.val_mul, ZMod.val_natCast]
        exact (Nat.mod_modEq _ _).trans (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _))
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (by exact_mod_cast hmod :
        (((cmn.val : ZMod (p ^ m)) * x.val).val : ℤ) ≡ (cmn.val * x.val.val : ℤ) [ZMOD p ^ m])
      have hmul : p ^ n * ((cmn.val : ZMod (p ^ m)) * x.val).val ≡
          p ^ n * (cmn.val * x.val.val) [MOD p ^ (m + n)] := by
        refine Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨k, ?_⟩)
        push_cast [pow_add]; linear_combination (p : ℤ) ^ n * hk
      ext
      change ((p ^ n * (PadicInt.toZModPow m u * x.val).val : ℕ) : ZMod (p ^ (m + n))) =
        cmn * ((p ^ n * x.val.val : ℕ) : ZMod (p ^ (m + n)))
      rw [hm_eq, ← ZMod.natCast_zmod_val cmn, ← Nat.cast_mul, ZMod.natCast_zmod_val,
        show cmn.val * (p ^ n * x.val.val) = p ^ n * (cmn.val * x.val.val) from by ring,
        ZMod.natCast_eq_natCast_iff]
      exact hmul
    proj_equivariant := fun g y ↦ by
      ext; simp only [CharModPowTwist.smul_group_val]
      change gCast (PadicInt.toZModPow (m + n) _ * y.val) = _
      rw [map_mul]; congr 1
      exact congrArg (fun f ↦ f ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]))
        (PadicInt.zmod_cast_comp_toZModPow (p := p) n (m + n) (Nat.le_add_left n m))
    incl_injective := fun x y hxy ↦
      CharModPowTwist.ext (zmod_mul_pow_injective (congrArg CharModPowTwist.val hxy))
    proj_surjective := fun z ↦ by
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      refine ⟨⟨(z.val.val : ZMod (p ^ (m + n)))⟩, CharModPowTwist.ext ?_⟩
      change gCast (z.val.val : ZMod (p ^ (m + n))) = z.val
      rw [map_natCast, ZMod.natCast_zmod_val]
    exact := fun y ↦ by
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      have : NeZero (p ^ (m + n)) := ⟨pow_ne_zero (m + n) hp.out.ne_zero⟩
      constructor
      · intro hy
        have hcast : gCast (y.val.val : ZMod (p ^ (m + n))) = 0 := by
          simpa using congrArg CharModPowTwist.val hy
        rw [map_natCast, ZMod.natCast_eq_zero_iff] at hcast
        obtain ⟨k, hk⟩ := hcast
        have hk_lt : k < p ^ m := by
          have hy : y.val.val < p ^ n * p ^ m := by
            simpa [pow_add, mul_comm] using ZMod.val_lt y.val
          exact Nat.lt_of_mul_lt_mul_left (hk ▸ hy)
        refine ⟨⟨(k : ZMod (p ^ m))⟩, CharModPowTwist.ext ?_⟩
        change ((p ^ n * (k : ZMod (p ^ m)).val : ℕ) : ZMod (p ^ (m + n))) = y.val
        rw [ZMod.val_natCast_of_lt hk_lt, ← hk, ZMod.natCast_zmod_val]
      · rintro ⟨x, rfl⟩; ext
        change gCast ((p ^ n * x.val.val : ℕ) : ZMod (p ^ (m + n))) = 0
        rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact ⟨x.val.val, rfl⟩ }

/-- Multiplication-by-$p^n$ Bockstein short exact sequence
`0 → (ℤ/p^n)(i) → (ℚ_p/ℤ_p)(i) → (ℚ_p/ℤ_p)(i) → 0`. -/
def divisibleTwistBocksteinShortExact {G : Type*} [Monoid G] [TopologicalSpace G]
    {p : ℕ} [hp : Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) (n : ℕ) (i : ℤ) :
    ContCohomology.DiscreteShortExact G (CharModPowTwist p χ n i)
      (CharDivisibleTwist p χ i) (CharDivisibleTwist p χ i) where
  incl :=
    { toFun := fun x ↦ CharDivisibleTwist.ofPadic ((x.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ n)
      map_zero' := by
        have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
        simp [ZMod.val_zero, CharDivisibleTwist.ofPadic_eq_zero_iff, (PadicInt.subring p).zero_mem]
      map_add' := fun a b ↦ by
        have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
        have hpq : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        rw [← CharDivisibleTwist.ofPadic_add, ← sub_eq_zero, ← CharDivisibleTwist.ofPadic_sub,
          ← add_div, ← sub_div, CharDivisibleTwist.ofPadic_eq_zero_iff, PadicInt.mem_subring_iff]
        have hle : (a.val + b.val).val ≤ a.val.val + b.val.val := by
          rw [ZMod.val_add]; exact Nat.mod_le _ _
        obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp
          (by rw [ZMod.val_add]; exact Nat.mod_modEq _ _ :
            (a.val + b.val).val ≡ a.val.val + b.val.val [MOD p ^ n])
        have hk' : (a.val.val : ℚ_[p]) + b.val.val =
            ((a.val + b.val).val : ℚ_[p]) + (p : ℚ_[p]) ^ n * k := by
          exact_mod_cast ((Nat.sub_eq_iff_eq_add hle).mp hk).trans (add_comm _ _)
        have hcast : (((a + b).val.val : ℚ_[p]) - ((a.val.val : ℚ_[p]) + b.val.val)) /
            (p : ℚ_[p]) ^ n = -(k : ℚ_[p]) := by
          change (((a.val + b.val).val : ℚ_[p]) - ((a.val.val : ℚ_[p]) + b.val.val)) /
            (p : ℚ_[p]) ^ n = -(k : ℚ_[p])
          rw [hk']; field_simp [hpq]; ring
        rw [hcast, norm_neg]; exact PadicInt.norm_le_one (k : ℤ_[p]) }
  proj :=
    { toFun := fun y ↦ (p ^ n : ℕ) • y
      map_zero' := nsmul_zero _
      map_add' := fun a b ↦ nsmul_add a b (p ^ n) }
  incl_equivariant := fun g x ↦ by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    have hpq : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    set u : ℤ_[p] := ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p])
    let r : ZMod (p ^ n) := PadicInt.toZModPow n u * x.val
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (by
      rw [← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self] : u - ((PadicInt.toZModPow n u).val : ℤ_[p]) ∈
        Ideal.span {(p : ℤ_[p]) ^ n})
    obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton.mp (by
      rw [← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub, map_mul, map_natCast,
        map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      simp [r, sub_self] : ((r.val : ℤ_[p]) - ((PadicInt.toZModPow n u).val : ℤ_[p]) *
        x.val.val) ∈ Ideal.span {(p : ℤ_[p]) ^ n})
    have hdiff : (r.val : ℚ_[p]) / (p : ℚ_[p]) ^ n -
        (u : ℚ_[p]) * ((x.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
        ((w' : ℚ_[p]) - (w : ℚ_[p]) * x.val.val) := by
      have hwq := congrArg (fun t : ℤ_[p] ↦ (t : ℚ_[p])) hw
      have hwq' := congrArg (fun t : ℤ_[p] ↦ (t : ℚ_[p])) hw'
      push_cast at hwq hwq'
      rw [eq_add_of_sub_eq hwq, eq_add_of_sub_eq hwq']; field_simp [hpq]; ring
    have hact : g • CharDivisibleTwist.ofPadic (p := p) (χ := χ) (i := i)
          ((x.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
        CharDivisibleTwist.ofPadic ((u : ℚ_[p]) * ((x.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ n)) := rfl
    rw [← sub_eq_zero]
    change CharDivisibleTwist.ofPadic ((r.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) -
      g • CharDivisibleTwist.ofPadic ((x.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) = 0
    rw [hact, ← CharDivisibleTwist.ofPadic_sub, hdiff, CharDivisibleTwist.ofPadic_eq_zero_iff,
      PadicInt.mem_subring_iff]
    exact PadicInt.norm_le_one (w' - w * (x.val.val : ℤ_[p]))
  proj_equivariant := fun g y ↦ by
    change (p ^ n : ℕ) • (g • y) = g • ((p ^ n : ℕ) • y)
    induction (p ^ n) with | zero => simp | succ k ih => simp [succ_nsmul, ih, smul_add]
  incl_injective := fun a b hab ↦ by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    have hpq : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hdiff : CharDivisibleTwist.ofPadic (p := p) (χ := χ) (i := i)
        (((a.val.val : ℚ_[p]) - b.val.val) / (p : ℚ_[p]) ^ n) = 0 := by
      have h0 : CharDivisibleTwist.ofPadic (p := p) (χ := χ) (i := i)
            ((a.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) -
          CharDivisibleTwist.ofPadic ((b.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) = 0 :=
        sub_eq_zero.mpr hab
      rwa [← CharDivisibleTwist.ofPadic_sub, ← sub_div] at h0
    rw [CharDivisibleTwist.ofPadic_eq_zero_iff, PadicInt.mem_subring_iff] at hdiff
    let z : ℤ_[p] := ⟨((a.val.val : ℚ_[p]) - b.val.val) / (p : ℚ_[p]) ^ n, hdiff⟩
    have hz' : (a.val.val : ℚ_[p]) - b.val.val = (z : ℚ_[p]) * (p : ℚ_[p]) ^ n := by
      change (a.val.val : ℚ_[p]) - b.val.val =
        (((a.val.val : ℚ_[p]) - b.val.val) / (p : ℚ_[p]) ^ n) * (p : ℚ_[p]) ^ n
      rw [div_mul_cancel₀ _ hpq]
    have hdvd_z : (p : ℤ_[p]) ^ n ∣ ((a.val.val : ℤ_[p]) - b.val.val) :=
      ⟨z, PadicInt.coe_inj.mp (by push_cast; simpa [mul_comm] using hz')⟩
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow n, RingHom.mem_ker] at hdvd_z
    ext; simpa [sub_eq_zero] using hdvd_z
  proj_surjective := fun y ↦ by
    obtain ⟨q, rfl⟩ := CharDivisibleTwist.ofPadic_surjective (p := p) (χ := χ) (i := i) y
    have hpq : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    refine ⟨CharDivisibleTwist.ofPadic (q / (p : ℚ_[p]) ^ n), ?_⟩
    have h1 : (p ^ n : ℕ) • (q / (p : ℚ_[p]) ^ n) = q := by
      rw [nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ hpq]
    ext; change ((p ^ n : ℕ) • QuotientAddGroup.mk (q / (p : ℚ_[p]) ^ n) :
      ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) = QuotientAddGroup.mk q
    rw [← QuotientAddGroup.mk_nsmul, h1]
  exact := fun y ↦ by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    have hpq : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    obtain ⟨q, rfl⟩ := CharDivisibleTwist.ofPadic_surjective (p := p) (χ := χ) (i := i) y
    constructor
    · intro hy
      have hmul : CharDivisibleTwist.ofPadic (p := p) (χ := χ) (i := i)
          ((p : ℚ_[p]) ^ n * q) = 0 := by
        rw [CharDivisibleTwist.ext_iff]
        change QuotientAddGroup.mk ((p : ℚ_[p]) ^ n * q) = 0
        rw [← Nat.cast_pow, ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]
        exact congrArg CharDivisibleTwist.val hy
      rw [CharDivisibleTwist.ofPadic_eq_zero_iff, PadicInt.mem_subring_iff] at hmul
      let z : ℤ_[p] := ⟨(p : ℚ_[p]) ^ n * q, hmul⟩
      have hq : q = (z : ℚ_[p]) / (p : ℚ_[p]) ^ n := by
        change q = ((p : ℚ_[p]) ^ n * q) / (p : ℚ_[p]) ^ n; rw [mul_div_cancel_left₀ _ hpq]
      let r : ZMod (p ^ n) := PadicInt.toZModPow n z
      refine ⟨⟨r⟩, ?_⟩
      rw [← sub_eq_zero]
      change CharDivisibleTwist.ofPadic ((r.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) -
        CharDivisibleTwist.ofPadic q = 0
      rw [← CharDivisibleTwist.ofPadic_sub, hq, ← sub_div, CharDivisibleTwist.ofPadic_eq_zero_iff,
        PadicInt.mem_subring_iff]
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (by
        rw [← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub, map_natCast,
          ZMod.natCast_zmod_val, sub_self] :
        ((r.val : ℤ_[p]) - z) ∈ Ideal.span {(p : ℤ_[p]) ^ n})
      have hwq := congrArg (fun t : ℤ_[p] ↦ (t : ℚ_[p])) hw
      push_cast at hwq; rw [hwq, mul_div_cancel_left₀ _ hpq]; exact PadicInt.norm_le_one w
    · rintro ⟨x, hx⟩; rw [← hx]
      have h1 : (p ^ n : ℕ) • ((x.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) = (x.val.val : ℚ_[p]) := by
        rw [nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ hpq]
      ext; change ((p ^ n : ℕ) • QuotientAddGroup.mk ((x.val.val : ℚ_[p]) / (p : ℚ_[p]) ^ n) :
        ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) = 0
      rw [← QuotientAddGroup.mk_nsmul, h1, QuotientAddGroup.eq_zero_iff,
        Subring.mem_toAddSubgroup, PadicInt.mem_subring_iff]
      exact PadicInt.norm_le_one (x.val.val : ℤ_[p])

end BocksteinShortExact

/-! ### 4. Borel–Tate archimedean defect and archimedean $H^0$ Euler product -/

section ArchimedeanEuler

/-- The Borel–Tate archimedean twist defect $d_i(F)$ of a number field $F$ at integer weight
$i \in \mathbb{Z}$: equals $r_2(F)$ when $i$ is even and $r_1(F) + r_2(F)$ when $i$ is odd. -/
@[expose]
def tateArchimedeanDefect (F : Type*) [Field F] [NumberField F] (i : ℤ) : ℕ :=
  if Even i then nrComplexPlaces F else nrRealPlaces F + nrComplexPlaces F

theorem tateArchimedeanDefect_of_even (F : Type*) [Field F] [NumberField F] {i : ℤ}
    (hi : Even i) : tateArchimedeanDefect F i = nrComplexPlaces F := by
  simp [tateArchimedeanDefect, hi]

theorem tateArchimedeanDefect_of_odd (F : Type*) [Field F] [NumberField F] {i : ℤ}
    (hi : Odd i) : tateArchimedeanDefect F i = nrRealPlaces F + nrComplexPlaces F := by
  have hne : ¬ Even i := Int.not_even_iff_odd.mpr hi
  simp [tateArchimedeanDefect, hne]

@[simp]
theorem tateArchimedeanDefect_add_two (F : Type*) [Field F] [NumberField F] (i : ℤ) :
    tateArchimedeanDefect F (i + 2) = tateArchimedeanDefect F i := by
  rcases Int.even_or_odd i with hi | hi
  · exact (tateArchimedeanDefect_of_even F (hi.add even_two)).trans
      (tateArchimedeanDefect_of_even F hi).symm
  · exact (tateArchimedeanDefect_of_odd F (hi.add_even even_two)).trans
      (tateArchimedeanDefect_of_odd F hi).symm

theorem tateArchimedeanDefect_consecutive_sum (F : Type*) [Field F] [NumberField F] (i : ℤ) :
    tateArchimedeanDefect F i + tateArchimedeanDefect F (i + 1) = Module.finrank ℚ F := by
  have hdeg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  rcases Int.even_or_odd i with hi | hi
  · rw [tateArchimedeanDefect_of_even F hi, tateArchimedeanDefect_of_odd F hi.add_one]; omega
  · rw [tateArchimedeanDefect_of_odd F hi, tateArchimedeanDefect_of_even F hi.add_one]; omega

theorem tateArchimedeanDefect_isTotallyReal_even (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] {i : ℤ} (hi : Even i) :
    tateArchimedeanDefect F i = 0 := by
  rw [tateArchimedeanDefect_of_even F hi, IsTotallyReal.nrComplexPlaces_eq_zero F]

theorem tateArchimedeanDefect_isTotallyReal_odd (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] {i : ℤ} (hi : Odd i) :
    tateArchimedeanDefect F i = Module.finrank ℚ F := by
  have h0 := IsTotallyReal.nrComplexPlaces_eq_zero F
  have hdeg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [tateArchimedeanDefect_of_odd F hi, h0]; omega

@[simp]
theorem tateArchimedeanDefect_rat_even {i : ℤ} (hi : Even i) :
    tateArchimedeanDefect ℚ i = 0 :=
  tateArchimedeanDefect_isTotallyReal_even ℚ hi

@[simp]
theorem tateArchimedeanDefect_rat_odd {i : ℤ} (hi : Odd i) :
    tateArchimedeanDefect ℚ i = 1 := by
  rw [tateArchimedeanDefect_isTotallyReal_odd ℚ hi, Module.finrank_self]

theorem natCard_h0_modPowTateTwist_of_isComplex {F : Type*} [Field F]
    {w : InfinitePlace F} (hw : w.IsComplex) (p : ℕ) [Fact p.Prime] (n : ℕ) (i : ℤ) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
      (ModPowTateTwist w.Completion p n i)) = p ^ n := by
  have hsub : Subsingleton (AbsoluteGaloisGroup w.Completion) :=
    subsingleton_absoluteGaloisGroup_of_isComplex hw
  have htop : ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
      (ModPowTateTwist w.Completion p n i) = ⊤ := by
    ext x
    simp only [ContCohomology.H0, AddSubgroup.mem_top, iff_true]
    intro g; rw [Subsingleton.elim g 1, one_smul]
  rw [htop, Nat.card_congr (AddSubgroup.topEquiv.toEquiv), CharModPowTwist.natCard_eq]

/-- At a real infinite place `w`, the unique nontrivial element
`g ∈ AbsoluteGaloisGroup w.Completion` acts on the $p$-adic cyclotomic character by `-1`. -/
theorem exists_padicCyclotomicChar_eq_neg_one_of_isReal {F : Type*} [Field F]
    {w : InfinitePlace F} (hw : w.IsReal) (p : ℕ) [Fact p.Prime] :
    ∃ g : AbsoluteGaloisGroup w.Completion, padicCyclotomicChar p w.Completion g = -1 := by
  have hcard : Nat.card (AbsoluteGaloisGroup w.Completion) = 2 :=
    natCard_absoluteGaloisGroup_of_isReal hw
  have hne : ∃ a b : AbsoluteGaloisGroup w.Completion, a ≠ b := by
    by_contra! h
    have hsub : Subsingleton (AbsoluteGaloisGroup w.Completion) := ⟨h⟩
    have hle : Nat.card (AbsoluteGaloisGroup w.Completion) ≤ 1 := by simp
    omega
  have hnt : Nontrivial (AbsoluteGaloisGroup w.Completion) := ⟨hne⟩
  obtain ⟨g, hg1⟩ := exists_ne (1 : AbsoluteGaloisGroup w.Completion)
  refine ⟨g, ?_⟩
  rw [padicCyclotomicChar_apply]
  let embR : w.Completion →+* ℝ := Completion.extensionEmbeddingOfIsReal hw
  let _instAlg : Algebra w.Completion ℂ := RingHom.toAlgebra (Complex.ofRealHom.comp embR)
  let φ : SeparableClosure w.Completion →ₐ[w.Completion] ℂ := IsAlgClosed.lift
  have hφ : ∀ r : w.Completion,
      φ (algebraMap w.Completion (SeparableClosure w.Completion) r) =
        ((embR r : ℝ) : ℂ) := fun r ↦ by
    rw [φ.commutes]; rfl
  have hembR_surj : Function.Surjective embR :=
    Completion.surjective_extensionEmbeddingOfIsReal hw
  have : CharZero (SeparableClosure w.Completion) := RingHom.charZero φ.toRingHom
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : SeparableClosure w.Completion, i₀ ^ 2 = -1 := by
    obtain ⟨i₀, hi₀⟩ := IsSepClosed.isSquare (-1 : SeparableClosure w.Completion)
    exact ⟨i₀, by rw [sq, ← hi₀]⟩
  have hφi₀ : φ i₀ = Complex.I ∨ φ i₀ = -Complex.I := by
    have h1 : (φ i₀) ^ 2 = Complex.I ^ 2 := by
      rw [← map_pow, hi₀, map_neg, map_one, Complex.I_sq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
  have hspan : ∀ x : SeparableClosure w.Completion,
      ∃ a b : w.Completion,
        x = algebraMap w.Completion _ a + algebraMap w.Completion _ b * i₀ := by
    intro x
    obtain ⟨a, ha⟩ := hembR_surj (φ x).re
    rcases hφi₀ with hi_pos | hi_neg
    · obtain ⟨b, hb⟩ := hembR_surj (φ x).im
      refine ⟨a, b, φ.injective ?_⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, hφ, ha, hb, hi_pos]
      exact (Complex.re_add_im (φ x)).symm
    · obtain ⟨b, hb⟩ := hembR_surj (-(φ x).im)
      refine ⟨a, b, φ.injective ?_⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, hφ, ha, hb, hi_neg]
      calc
        φ x = (φ x).re + (φ x).im * Complex.I := (Complex.re_add_im (φ x)).symm
        _ = (φ x).re + (-(φ x).im : ℝ) * (-Complex.I) := by push_cast; ring
  have hgi₀ : g i₀ = -i₀ := by
    have hsq_g : (g i₀) ^ 2 = i₀ ^ 2 := by
      change (g.toRingEquiv i₀) ^ 2 = i₀ ^ 2
      rw [← map_pow, show g.toRingEquiv (i₀ ^ 2) = g.toRingEquiv (-1) from congrArg _ hi₀,
        map_neg, map_one, hi₀]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_g with heq | hneg
    · exfalso
      apply hg1
      ext x
      obtain ⟨a, b, rfl⟩ := hspan x
      simp [AlgEquiv.one_apply, map_add, map_mul, AlgEquiv.commutes, heq]
    · exact hneg
  refine TauCeti.cyclotomicCharacter_eq_neg_one p fun m t ht ↦ ?_
  obtain ⟨a, b, rfl⟩ := hspan t
  have hgt : g (algebraMap w.Completion _ a + algebraMap w.Completion _ b * i₀) =
      algebraMap w.Completion _ a - algebraMap w.Completion _ b * i₀ := by
    rw [map_add, map_mul, g.commutes, g.commutes, hgi₀]; ring
  rw [show g.toRingEquiv (algebraMap w.Completion _ a + algebraMap w.Completion _ b * i₀) =
    g (algebraMap w.Completion _ a + algebraMap w.Completion _ b * i₀) from rfl, hgt]
  apply φ.injective
  have hnorm : ‖φ (algebraMap w.Completion _ a + algebraMap w.Completion _ b * i₀)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _)
      (pow_ne_zero m (Fact.out : p.Prime).ne_zero)).mp <| by
      rw [← norm_pow, ← map_pow, ht, map_one, norm_one]
  have hnsq :
      Complex.normSq (φ (algebraMap w.Completion _ a + algebraMap w.Completion _ b * i₀)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hcalc : φ (algebraMap w.Completion _ a - algebraMap w.Completion _ b * i₀) *
      φ (algebraMap w.Completion _ a + algebraMap w.Completion _ b * i₀) =
      ((embR a : ℂ) ^ 2 + (embR b : ℂ) ^ 2) := by
    simp only [map_sub, map_add, map_mul, hφ]
    have hsqc : (φ i₀) ^ 2 = -1 := by rw [← map_pow, hi₀, map_neg, map_one]
    calc ((embR a : ℂ) - (embR b : ℂ) * φ i₀) * ((embR a : ℂ) + (embR b : ℂ) * φ i₀)
        = (embR a : ℂ) ^ 2 - (embR b : ℂ) ^ 2 * (φ i₀) ^ 2 := by ring
      _ = (embR a : ℂ) ^ 2 + (embR b : ℂ) ^ 2 := by rw [hsqc]; ring
  have hnsq_eq : (embR a) ^ 2 + (embR b) ^ 2 = 1 := by
    rcases hφi₀ with hi_pos | hi_neg
    · rw [show φ (algebraMap w.Completion _ a + algebraMap w.Completion _ b * i₀) =
        (embR a : ℂ) + (embR b : ℂ) * Complex.I by simp [map_add, map_mul, hφ, hi_pos]] at hnsq
      simpa [Complex.normSq_apply, sq] using hnsq
    · rw [show φ (algebraMap w.Completion _ a + algebraMap w.Completion _ b * i₀) =
        (embR a : ℂ) + (-(embR b) : ℝ) * Complex.I by
        simp only [map_add, map_mul, hφ, hi_neg]; push_cast; ring] at hnsq
      simpa [Complex.normSq_apply, sq] using hnsq
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_one]
  rw [hcalc]; exact_mod_cast hnsq_eq

theorem natCard_h0_modPowTateTwist_of_isReal_even {F : Type*} [Field F]
    {w : InfinitePlace F} (hw : w.IsReal) (p : ℕ) [Fact p.Prime] (n : ℕ) {i : ℤ}
    (hi : Even i) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
      (ModPowTateTwist w.Completion p n i)) = p ^ n := by
  have hcard : Nat.card (AbsoluteGaloisGroup w.Completion) = 2 :=
    natCard_absoluteGaloisGroup_of_isReal hw
  have hfin : Finite (AbsoluteGaloisGroup w.Completion) := Nat.finite_of_card_ne_zero (by omega)
  let _instFin : Fintype (AbsoluteGaloisGroup w.Completion) := Fintype.ofFinite _
  have hsq : ∀ g : AbsoluteGaloisGroup w.Completion, g ^ 2 = 1 := fun g ↦
    orderOf_dvd_iff_pow_eq_one.mp <| by
      rw [show 2 = Fintype.card (AbsoluteGaloisGroup w.Completion) by
        simpa [Nat.card_eq_fintype_card] using hcard.symm]; exact orderOf_dvd_card
  have htop : ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
      (ModPowTateTwist w.Completion p n i) = ⊤ := by
    ext x; simp only [ContCohomology.H0, AddSubgroup.mem_top, iff_true]; intro g
    rcases even_iff_two_dvd.mp hi with ⟨k, rfl⟩
    have hpow : padicCyclotomicChar p w.Completion g ^ (2 * k) = 1 := by
      rw [zpow_mul, show padicCyclotomicChar p w.Completion g ^ (2 : ℤ) =
        padicCyclotomicChar p w.Completion (g ^ 2) from by rw [map_pow]; norm_cast,
        hsq g, map_one, one_zpow]
    ext; rw [CharModPowTwist.smul_group_val, hpow, Units.val_one, map_one, one_mul]
  rw [htop, Nat.card_congr (AddSubgroup.topEquiv.toEquiv), CharModPowTwist.natCard_eq]

theorem natCard_h0_modPowTateTwist_of_isReal_odd {F : Type*} [Field F]
    {w : InfinitePlace F} (hw : w.IsReal) {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (n : ℕ) {i : ℤ} (hi : Odd i) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
      (ModPowTateTwist w.Completion p n i)) = 1 := by
  obtain ⟨g, hg⟩ := exists_padicCyclotomicChar_eq_neg_one_of_isReal hw p
  have hpow : padicCyclotomicChar p w.Completion g ^ i = -1 := by rw [hg, hi.neg_one_zpow]
  have hbot : ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
      (ModPowTateTwist w.Completion p n i) = ⊥ := by
    ext x
    simp only [ContCohomology.H0, AddSubgroup.mem_bot]
    constructor
    · intro hx
      have hgx : (g • x).val = x.val := congrArg CharModPowTwist.val (hx g)
      rw [CharModPowTwist.smul_group_val, hpow, Units.val_neg, Units.val_one, map_neg,
        map_one, neg_one_mul] at hgx
      have h2x : (2 : ZMod (p ^ n)) * x.val = 0 := by
        calc (2 : ZMod (p ^ n)) * x.val = x.val - (-x.val) := by ring
          _ = 0 := by rw [hgx, sub_self]
      have hcop : Nat.Coprime 2 (p ^ n) := Nat.Coprime.pow_right n <|
        Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦ by
          have := (hp.out.dvd_iff_eq (by decide)).mp hdvd; omega
      ext; exact ((ZMod.isUnit_iff_coprime 2 (p ^ n)).mpr hcop).mul_right_eq_zero.mp h2x
    · rintro rfl h; exact smul_zero h
  rw [hbot, Nat.card_unique]

/-- **Unconditional archimedean Euler product** for $(\mathbb{Z}/p^n\mathbb{Z})(i)$ ($p \ge 3$):
$$\frac{\prod_{w \mid \infty} \#H^0(F_w, (\mathbb{Z}/p^n\mathbb{Z})(i))}{(p^n)^{[F:\mathbb{Q}]}}
  = (p^n)^{-d_i(F)}.$$ -/
theorem tate_archimedean_euler_product (F : Type*) [Field F] [NumberField F]
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) (i : ℤ) :
    (∏ w : InfinitePlace F,
      (Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
        (ModPowTateTwist w.Completion p n i)) : ℚ)) /
      ((p ^ n : ℚ) ^ Module.finrank ℚ F) =
      ((p ^ n : ℚ) ^ tateArchimedeanDefect F i)⁻¹ := by
  classical
  have hprod : (∏ w : InfinitePlace F,
      (Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
        (ModPowTateTwist w.Completion p n i)) : ℚ)) =
      (p ^ n : ℚ) ^ (if Even i then nrRealPlaces F + nrComplexPlaces F else nrComplexPlaces F) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : InfinitePlace F ↦ w.IsReal)]
    have hreal : ∀ w ∈ Finset.univ.filter (fun w : InfinitePlace F ↦ w.IsReal),
        (Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
          (ModPowTateTwist w.Completion p n i)) : ℚ) =
          if Even i then (p ^ n : ℚ) else 1 := fun w hw ↦ by
      have hw' : w.IsReal := (Finset.mem_filter.mp hw).2
      split_ifs with hev
      · exact_mod_cast natCard_h0_modPowTateTwist_of_isReal_even hw' p n hev
      · exact_mod_cast
          natCard_h0_modPowTateTwist_of_isReal_odd hw' hp3 n (Int.not_even_iff_odd.mp hev)
    have hcplx : ∀ w ∈ Finset.univ.filter (fun w : InfinitePlace F ↦ ¬ w.IsReal),
        (Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
          (ModPowTateTwist w.Completion p n i)) : ℚ) = (p ^ n : ℚ) := fun w hw ↦ by
      have hw' : w.IsComplex :=
        InfinitePlace.not_isReal_iff_isComplex.mp (Finset.mem_filter.mp hw).2
      exact_mod_cast natCard_h0_modPowTateTwist_of_isComplex hw' p n i
    rw [Finset.prod_congr rfl hreal, Finset.prod_congr rfl hcplx,
      Finset.prod_const, Finset.prod_const]
    have hcardR : (Finset.univ.filter (fun w : InfinitePlace F ↦ w.IsReal)).card =
        nrRealPlaces F := by rw [nrRealPlaces, Fintype.card_subtype]
    have hcardC : (Finset.univ.filter (fun w : InfinitePlace F ↦ ¬ w.IsReal)).card =
        nrComplexPlaces F := by
      have hset : Finset.univ.filter (fun w : InfinitePlace F ↦ ¬ w.IsReal) =
          Finset.univ.filter (fun w : InfinitePlace F ↦ w.IsComplex) := by
        ext w; simp [InfinitePlace.not_isReal_iff_isComplex]
      rw [hset, nrComplexPlaces, Fintype.card_subtype]
    rw [hcardR, hcardC]; split_ifs with hev
    · rw [← pow_add]
    · rw [one_pow, one_mul]
  rw [hprod]
  have hdeg : nrRealPlaces F + 2 * nrComplexPlaces F = Module.finrank ℚ F :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hsum : (if Even i then nrRealPlaces F + nrComplexPlaces F else nrComplexPlaces F) +
      tateArchimedeanDefect F i = Module.finrank ℚ F := by
    by_cases hev : Even i
    · simp only [hev, ↓reduceIte, tateArchimedeanDefect_of_even F hev]; omega
    · simp only [hev, ↓reduceIte, tateArchimedeanDefect_of_odd F (Int.not_even_iff_odd.mp hev)]
      omega
  have hpn : (p ^ n : ℚ) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [← hsum, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ hpn), one_div]

end ArchimedeanEuler

/-! ### 5. Global $H^0$ vanishing and finiteness -/

section GlobalH0

private lemma padicInt_isUnit_of_not_p_dvd {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (hz : PadicInt.toZMod z ≠ 0) : IsUnit z := by
  rw [PadicInt.isUnit_iff]
  apply le_antisymm (PadicInt.norm_le_one z)
  rw [← not_lt, PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
  exact hz

private lemma infinite_padicInt_units (p : ℕ) [hp : Fact p.Prime] : Infinite ℤ_[p]ˣ := by
  have hu (k : ℕ) : IsUnit (1 + (p : ℤ_[p]) ^ (k + 1)) :=
    padicInt_isUnit_of_not_p_dvd <| by
      rw [map_add, map_one, map_pow, map_natCast, ZMod.natCast_self,
        zero_pow (Nat.succ_ne_zero k), add_zero]; exact one_ne_zero
  refine Infinite.of_injective (fun k : ℕ ↦ (hu k).unit) fun m n hmn ↦ ?_
  have hv := congrArg (fun u : ℤ_[p]ˣ ↦ (u : ℤ_[p])) hmn
  simp only [IsUnit.unit_spec, add_right_inj] at hv
  have hnorm := congrArg norm hv
  simp only [norm_pow, PadicInt.norm_p] at hnorm
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hinj := StrictAnti.injective
    (fun a b hab ↦ pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) hab)
  have := hinj hnorm; omega

/-- Over any number field `F` and nonzero twist `i ≠ 0`, `padicCyclotomicChar p F g ^ i ≠ 1`
for some `g ∈ AbsoluteGaloisGroup F`. -/
theorem exists_padicCyclotomicChar_pow_ne_one (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [hp : Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    ∃ g : AbsoluteGaloisGroup F, padicCyclotomicChar p F g ^ i ≠ 1 := by
  let ι : F →ₐ[ℚ] SeparableClosure ℚ := IsAlgClosed.lift
  let E : IntermediateField ℚ (SeparableClosure ℚ) := ι.fieldRange
  have hfinE : FiniteDimensional ℚ E :=
    LinearMap.finiteDimensional_of_surjective ι.rangeRestrict.toLinearMap
      (LinearMap.range_eq_top.mpr ι.rangeRestrict_surjective)
  have hfi : E.fixingSubgroup.FiniteIndex :=
    ⟨by rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  let imH : Subgroup ℤ_[p]ˣ := E.fixingSubgroup.map (padicCyclotomicChar p ℚ).toMonoidHom
  have hfin_quot_im : Finite (ℤ_[p]ˣ ⧸ imH) := by
    let ψ : (AbsoluteGaloisGroup ℚ ⧸ E.fixingSubgroup) → (ℤ_[p]ˣ ⧸ imH) :=
      Quotient.map' (padicCyclotomicChar p ℚ) fun a b hab ↦ by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        rw [← map_inv, ← map_mul]; exact ⟨a⁻¹ * b, hab, rfl⟩
    have hψ_surj : Function.Surjective ψ := fun q ↦ by
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨g, rfl⟩ := surjective_padicCyclotomicChar_rat p u
      exact ⟨QuotientGroup.mk g, rfl⟩
    exact Finite.of_surjective ψ hψ_surj
  have hfi_im : imH.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ imH hfin_quot_im
  have hinf_im : Infinite imH := by
    have _instInf := infinite_padicInt_units p
    exact Subgroup.infinite_of_finiteIndex imH
  have hfin_roots : ({u : ℤ_[p]ˣ | u ^ i = 1} : Set ℤ_[p]ˣ).Finite := by
    have hsub : {u : ℤ_[p]ˣ | u ^ i = 1} ⊆ {u : ℤ_[p]ˣ | (u : ℤ_[p]) ^ i.natAbs = 1} := by
      intro u hu; change u ^ i = 1 at hu
      have habs : u ^ i.natAbs = 1 := by
        rcases Int.natAbs_eq i with hpos | hneg
        · simpa [zpow_natCast] using (show u ^ (i.natAbs : ℤ) = 1 by rw [← hpos]; exact hu)
        · have : u ^ (-(i.natAbs : ℤ)) = 1 := by rw [← hneg]; exact hu
          rw [zpow_neg, zpow_natCast, inv_eq_one] at this; exact this
      simpa [Units.val_pow_eq_pow_val] using congrArg (fun z : ℤ_[p]ˣ ↦ (z : ℤ_[p])) habs
    refine Set.Finite.subset ?_ hsub
    classical
    let P : Polynomial ℤ_[p] := Polynomial.X ^ i.natAbs - 1
    have hP : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : Polynomial ℤ_[p] ↦ q.coeff i.natAbs) h0
      have hi0 : i.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hi
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    have hpoly : ({z : ℤ_[p] | z ^ i.natAbs = 1} : Set ℤ_[p]).Finite := by
      have hset : {z : ℤ_[p] | z ^ i.natAbs = 1} = (P.roots.toFinset : Set ℤ_[p]) := by
        ext z; simp [P, Polynomial.mem_roots hP, sub_eq_zero]
      rw [hset]; exact Finset.finite_toSet _
    exact hpoly.preimage (Set.injOn_of_injective Units.val_injective)
  have hnot_sub : ¬ (imH : Set ℤ_[p]ˣ) ⊆ {u : ℤ_[p]ˣ | u ^ i = 1} := fun hsub ↦
    @not_finite imH hinf_im (hfin_roots.subset hsub).to_subtype
  rw [Set.not_subset] at hnot_sub
  obtain ⟨u, ⟨σ, hσE, hσu⟩, hu_ne⟩ := hnot_sub
  let _instAlgF : Algebra F (SeparableClosure ℚ) := RingHom.toAlgebra ι.toRingHom
  let τ : SeparableClosure F →ₐ[F] SeparableClosure ℚ := IsAlgClosed.lift
  have halg_rat : Algebra.IsAlgebraic ℚ (SeparableClosure F) :=
    Algebra.IsAlgebraic.trans ℚ F (SeparableClosure F)
  have hτ_bij : Function.Bijective τ := by
    refine ⟨τ.injective, fun y ↦ ?_⟩
    have hy_alg : IsAlgebraic F y :=
      IsAlgebraic.tower_top (K := ℚ) (L := F) (Algebra.IsAlgebraic.isAlgebraic y)
    let p_min := minpoly F y
    have hspl : (p_min.map (algebraMap F (SeparableClosure F))).Splits := IsAlgClosed.splits _
    let rootsF := (p_min.map (algebraMap F (SeparableClosure F))).roots
    have hprod : p_min.map (algebraMap F (SeparableClosure F)) =
        (rootsF.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod :=
      hspl.eq_prod_roots_of_monic ((minpoly.monic hy_alg.isIntegral).map _)
    have hmap : p_min.map (algebraMap F (SeparableClosure ℚ)) =
        (rootsF.map (fun r ↦ Polynomial.X - Polynomial.C (τ r))).prod := by
      have hcomp : algebraMap F (SeparableClosure ℚ) =
          τ.toRingHom.comp (algebraMap F (SeparableClosure F)) :=
        RingHom.ext fun x ↦ (τ.commutes x).symm
      rw [hcomp, ← Polynomial.map_map, hprod, Polynomial.map_multiset_prod]
      simp [Multiset.map_map, Polynomial.map_sub]
    have heval : Polynomial.eval y (p_min.map (algebraMap F (SeparableClosure ℚ))) = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval F y
    rw [hmap, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at heval
    simp only [Multiset.mem_map] at heval
    obtain ⟨q, ⟨r, _, rfl⟩, hr⟩ := heval
    exact ⟨r, (sub_eq_zero.mp (by simpa using hr)).symm⟩
  let eτ : SeparableClosure F ≃ₐ[F] SeparableClosure ℚ := AlgEquiv.ofBijective τ hτ_bij
  have hσ_fix : ∀ x : F, σ (ι x) = ι x := fun x ↦
    (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσE (ι x) ⟨x, rfl⟩
  let g_F : AbsoluteGaloisGroup F :=
    { toFun := fun x ↦ eτ.symm (σ (eτ x)), invFun := fun x ↦ eτ.symm (σ.symm (eτ x))
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
      map_mul' := fun _ _ ↦ by simp, map_add' := fun _ _ ↦ by simp
      commutes' := fun x ↦ by
        change eτ.symm (σ (eτ (algebraMap F _ x))) = algebraMap F _ x
        have h1 : eτ (algebraMap F (SeparableClosure F) x) = ι x := eτ.commutes x
        rw [h1, hσ_fix x, ← h1, eτ.symm_apply_apply] }
  refine ⟨g_F, ?_⟩
  have hcyc : padicCyclotomicChar p F g_F = padicCyclotomicChar p ℚ σ := by
    rw [padicCyclotomicChar_apply, padicCyclotomicChar_apply]
    refine TauCeti.cyclotomicCharacter_eq_of_injective p eτ.symm.toRingHom.injective
      (fun m x _ ↦ ?_) (fun H j ↦ by
        obtain ⟨ζ, hζ⟩ := H j; exact ⟨eτ ζ, hζ.map_of_injective eτ.toRingHom.injective⟩)
    change eτ.symm (σ (eτ (eτ.symm x))) = eτ.symm (σ x); rw [eτ.apply_symm_apply]
  rw [hcyc]; change (padicCyclotomicChar p ℚ).toMonoidHom σ ^ i ≠ 1; rw [hσu]; exact hu_ne

private lemma h0_charPadicIntTwist_eq_bot {G : Type*} [Group G] [TopologicalSpace G]
    {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) {i : ℤ} (hex : ∃ g : G, χ g ^ i ≠ 1) :
    ContCohomology.H0 G (CharPadicIntTwist p χ i) = ⊥ := by
  obtain ⟨g, hg⟩ := hex
  ext x; simp only [ContCohomology.H0, AddSubgroup.mem_bot]
  constructor
  · intro hx
    have hgx := congrArg CharPadicIntTwist.val (hx g)
    rw [CharPadicIntTwist.smul_group_val] at hgx
    have hmul : (((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1) * x.val = 0 := by linear_combination hgx
    have hne : ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1 ≠ 0 := fun h0 ↦
      hg (Units.ext (sub_eq_zero.mp h0))
    exact CharPadicIntTwist.ext ((mul_eq_zero.mp hmul).resolve_left hne)
  · rintro rfl g'; exact smul_zero g'

/-- For any number field `F` and nonzero twist `i ≠ 0`, `H⁰(G_F, ℤ_[p](i)) = ⊥`. -/
theorem h0_padicIntTateTwist_eq_bot (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    ContCohomology.H0 (AbsoluteGaloisGroup F) (PadicIntTateTwist F p i) = ⊥ :=
  h0_charPadicIntTwist_eq_bot _ (exists_padicCyclotomicChar_pow_ne_one F p hi)

/-- For `S_p ⊆ S` and `i ≠ 0`, `H⁰(G_{F, S}, ℤ_[p](i)) = ⊥`. -/
theorem h0_unramifiedPadicIntTateTwist_eq_bot (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    {i : ℤ} (hi : i ≠ 0) :
    ContCohomology.H0 (GaloisGroupUnramifiedOutside F S)
      (CharPadicIntTwist p (padicCyclotomicCharUnramified F S p hSp) i) = ⊥ :=
  h0_charPadicIntTwist_eq_bot _ <| by
    obtain ⟨g, hg⟩ := exists_padicCyclotomicChar_pow_ne_one F p hi
    exact ⟨mkUnramifiedOutside F S g, by rw [padicCyclotomicCharUnramified_mk]; exact hg⟩

private lemma finite_h0_charDivisibleTwist_of_exists_ne_one {G : Type*} [Group G]
    [TopologicalSpace G] {p : ℕ} [Fact p.Prime] (χ : G →ₜ* ℤ_[p]ˣ) {i : ℤ}
    (hex : ∃ g : G, χ g ^ i ≠ 1) :
    Finite (ContCohomology.H0 G (CharDivisibleTwist p χ i)) := by
  obtain ⟨g, hg⟩ := hex
  set c : ℤ_[p] := ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1
  have hc : c ≠ 0 := fun h0 ↦ hg (Units.ext (sub_eq_zero.mp h0))
  let k := PadicInt.valuation c
  let u := PadicInt.unitCoeff hc
  have hcu : c = (u : ℤ_[p]) * (p : ℤ_[p]) ^ k := PadicInt.unitCoeff_spec hc
  let dse := divisibleTwistBocksteinShortExact χ k i
  have hsub : ∀ x : ContCohomology.H0 G (CharDivisibleTwist p χ i),
      ∃ y : CharModPowTwist p χ k i, dse.incl y = x.1 := by
    intro ⟨x, hx⟩
    have hx_c : c • x = 0 := by
      have hgx : ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x = x :=
        (CharDivisibleTwist.smul_group_eq g x).symm.trans (hx g)
      rw [show c = ((χ g ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1 from rfl, sub_smul, one_smul, hgx, sub_self]
    have hpk : (p ^ k : ℕ) • x = 0 := by
      have h1 : ((u : ℤ_[p]) * (p : ℤ_[p]) ^ k) • x = 0 := by rw [← hcu]; exact hx_c
      rw [mul_smul] at h1
      have h2 : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((u : ℤ_[p]) • ((p : ℤ_[p]) ^ k • x)) = 0 := by
        rw [h1, smul_zero]
      have hu_inv : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [← mul_smul, hu_inv, one_smul] at h2
      simpa [← Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ k) x, Nat.cast_pow] using h2
    exact (dse.exact x).mp hpk
  choose f hf using hsub
  refine Finite.of_injective f fun a b hab ↦ Subtype.ext ?_
  rw [← hf a, ← hf b, hab]

/-- For every number field `F` and nonzero twist `i ≠ 0`, `H⁰(G_F, (ℚ_p/ℤ_p)(i))` is finite. -/
theorem finite_h0_divisibleTateTwist (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    Finite (ContCohomology.H0 (AbsoluteGaloisGroup F) (DivisibleTateTwist F p i)) :=
  finite_h0_charDivisibleTwist_of_exists_ne_one (padicCyclotomicChar p F)
    (exists_padicCyclotomicChar_pow_ne_one F p hi)

/-- For `S_p ⊆ S` and `i ≠ 0`, `H⁰(G_{F, S}, (ℚ_p/ℤ_p)(i))` is finite. -/
theorem finite_h0_unramifiedDivisibleTateTwist (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime]
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    {i : ℤ} (hi : i ≠ 0) :
    Finite (ContCohomology.H0 (GaloisGroupUnramifiedOutside F S)
      (UnramifiedDivisibleTateTwist F S p hSp i)) :=
  finite_h0_charDivisibleTwist_of_exists_ne_one (padicCyclotomicCharUnramified F S p hSp) <| by
    obtain ⟨g, hg⟩ := exists_padicCyclotomicChar_pow_ne_one F p hi
    exact ⟨mkUnramifiedOutside F S g, by rw [padicCyclotomicCharUnramified_mk]; exact hg⟩

end GlobalH0

/-! ### 6. Universal-coefficient Bockstein rank passage and open conjecture predicates -/

section BocksteinRankAndConjectures

/-- For any finite additive group `T` and `n : ℕ`, `#(T ⧸ n • ⊤) = #ker(x ↦ n • x)`. -/
theorem natCard_quot_nsmul_eq_natCard_ker {T : Type*} [AddCommGroup T] [Finite T] (n : ℕ) :
    Nat.card (T ⧸ (AddMonoidHom.range (nsmulAddMonoidHom n : T →+ T))) =
      Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom n : T →+ T)) := by
  let f : T →+ T := nsmulAddMonoidHom n
  have h1 := AddSubgroup.card_mul_index f.range
  have h2 := AddSubgroup.card_ker_mul_card_range f
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  have heq : Nat.card f.range * Nat.card (T ⧸ f.range) = Nat.card f.range * Nat.card f.ker := by
    rw [← AddSubgroup.index_eq_card, h1, ← h2, mul_comm]
  exact mul_left_cancel₀ hpos.ne' heq

private def torsionByProductEquiv {p n r : ℕ} [hp : Fact p.Prime] {M T : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup T] [Module ℤ_[p] T]
    (e : M ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]) × T) :
    Submodule.torsionBy ℤ_[p] M ((p : ℤ_[p]) ^ n) ≃+
      Submodule.torsionBy ℤ_[p] T ((p : ℤ_[p]) ^ n) where
  toFun := fun ⟨m, hm⟩ ↦ ⟨(e m).2, by
    rw [Submodule.mem_torsionBy_iff] at hm ⊢
    have hsmul : e ((p : ℤ_[p]) ^ n • m) = (p : ℤ_[p]) ^ n • e m := e.map_smul _ _
    exact congrArg Prod.snd (hsmul.symm.trans (by rw [hm, map_zero]))⟩
  invFun := fun ⟨t, ht⟩ ↦ ⟨e.symm (0, t), by
    rw [Submodule.mem_torsionBy_iff] at ht ⊢
    apply e.injective
    rw [e.map_smul, e.apply_symm_apply, map_zero, Prod.smul_mk, smul_zero, ht]; rfl⟩
  left_inv := fun ⟨m, hm⟩ ↦ Subtype.ext <| by
    apply e.injective; rw [e.apply_symm_apply]
    have hsmul : e ((p : ℤ_[p]) ^ n • m) = (p : ℤ_[p]) ^ n • e m := e.map_smul _ _
    have hm' : (p : ℤ_[p]) ^ n • (e m).1 = 0 :=
      congrArg Prod.fst (hsmul.symm.trans (by
        rw [(Submodule.mem_torsionBy_iff _ _).mp hm, map_zero]))
    refine Prod.ext (funext fun j ↦ ?_) rfl
    have hj : (p : ℤ_[p]) ^ n * (e m).1 j = 0 := congrFun hm' j
    have hpn : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.out.ne_zero)
    exact ((mul_eq_zero.mp hj).resolve_left hpn).symm
  right_inv := fun ⟨t, _⟩ ↦ Subtype.ext (by simp)
  map_add' := fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (by simp)

/-- Universal-coefficient Bockstein cardinality identity for a free-plus-finite `ℤ_[p]`-module
`M ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]) × T`: `#(M / p^n M) = p^(n * r) * #(M[p^n])`. -/
theorem natCard_quot_pow_eq_mul_torsionBy {p n r : ℕ} [hp : Fact p.Prime]
    {M T : Type*} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup T] [Module ℤ_[p] T]
    [Finite T] (e : M ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]) × T) :
    Nat.card (M ⧸ ((p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] M))) =
      p ^ (n * r) * Nat.card (Submodule.torsionBy ℤ_[p] M ((p : ℤ_[p]) ^ n)) := by
  let S_M := (p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] M)
  let S_F := (p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] (Fin r → ℤ_[p]))
  let S_T := (p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] T)
  have hquot_equiv : (M ⧸ S_M) ≃+ ((Fin r → ℤ_[p]) ⧸ S_F) × (T ⧸ S_T) := by
    let φ : M →+ ((Fin r → ℤ_[p]) ⧸ S_F) × (T ⧸ S_T) :=
      { toFun := fun m ↦ (Submodule.Quotient.mk (e m).1, Submodule.Quotient.mk (e m).2)
        map_zero' := by simp
        map_add' := fun a b ↦ by simp }
    have hker : φ.ker = S_M.toAddSubgroup := by
      ext m
      rw [AddMonoidHom.mem_ker]
      change (Submodule.Quotient.mk (e m).1, Submodule.Quotient.mk (e m).2) = (0, 0) ↔ m ∈ S_M
      rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists,
        Submodule.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨⟨a, _, ha⟩, ⟨b, _, hb⟩⟩
        refine ⟨e.symm (a, b), trivial, e.injective ?_⟩
        rw [e.map_smul, e.apply_symm_apply]; exact Prod.ext ha hb
      · rintro ⟨y, _, rfl⟩
        rw [e.map_smul]; exact ⟨⟨(e y).1, trivial, rfl⟩, ⟨(e y).2, trivial, rfl⟩⟩
    have hsurj : Function.Surjective φ := fun ⟨q₁, q₂⟩ ↦ by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      exact ⟨e.symm (a, b), by simp [φ]⟩
    exact ((QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hker)).symm
  have hF_equiv : ((Fin r → ℤ_[p]) ⧸ S_F) ≃+ (Fin r → ZMod (p ^ n)) := by
    let ψ : (Fin r → ℤ_[p]) →+ (Fin r → ZMod (p ^ n)) :=
      { toFun := fun f j ↦ PadicInt.toZModPow n (f j)
        map_zero' := by ext; simp, map_add' := fun f g ↦ by ext; simp }
    have hkerF : ψ.ker = S_F.toAddSubgroup := by
      ext f; rw [AddMonoidHom.mem_ker, funext_iff]
      change (∀ j, PadicInt.toZModPow n (f j) = 0) ↔ f ∈ S_F
      simp_rw [← RingHom.mem_ker, PadicInt.ker_toZModPow n, Ideal.mem_span_singleton]
      rw [Submodule.mem_smul_pointwise_iff_exists]; constructor
      · intro h
        have h' : ∀ j, ∃ x : ℤ_[p], (p : ℤ_[p]) ^ n * x = f j := fun j ↦
          let ⟨x, hx⟩ := h j; ⟨x, hx.symm⟩
        choose g hg using h'; exact ⟨g, trivial, funext hg⟩
      · rintro ⟨g, _, rfl⟩ j; exact ⟨g j, rfl⟩
    have hsurjF : Function.Surjective ψ := fun f ↦ by
      have hsurj_zmod : Function.Surjective (PadicInt.toZModPow (p := p) n) := fun q ↦ by
        obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective q; exact ⟨a, by simp⟩
      choose g hg using fun j ↦ hsurj_zmod (f j); exact ⟨g, funext hg⟩
    exact (QuotientAddGroup.quotientAddEquivOfEq hkerF.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurjF)
  have hF_card : Nat.card ((Fin r → ℤ_[p]) ⧸ S_F) = p ^ (n * r) := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    rw [Nat.card_congr hF_equiv.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]
  have hT_card : Nat.card (T ⧸ S_T) =
      Nat.card (Submodule.torsionBy ℤ_[p] T ((p : ℤ_[p]) ^ n)) := by
    have hrange : S_T.toAddSubgroup = AddMonoidHom.range (nsmulAddMonoidHom (p ^ n) : T →+ T) := by
      ext t; simp only [Submodule.mem_toAddSubgroup, S_T, Submodule.mem_smul_pointwise_iff_exists,
        AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]; constructor
      · rintro ⟨y, _, rfl⟩; exact ⟨y, by rw [← Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ n), Nat.cast_pow]⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, trivial, by rw [← Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ n), Nat.cast_pow]⟩
    have hkerT : (Submodule.torsionBy ℤ_[p] T ((p : ℤ_[p]) ^ n)).toAddSubgroup =
        AddMonoidHom.ker (nsmulAddMonoidHom (p ^ n) : T →+ T) := by
      ext t; simp only [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff,
        AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ n),
        Nat.cast_pow]
    change Nat.card (T ⧸ S_T.toAddSubgroup) = _
    rw [Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hrange).toEquiv,
      natCard_quot_nsmul_eq_natCard_ker]
    exact congrArg (fun S : AddSubgroup T ↦ Nat.card S) hkerT.symm
  rw [Nat.card_congr hquot_equiv.toEquiv, Nat.card_prod, hF_card, hT_card,
    Nat.card_congr (torsionByProductEquiv e).toEquiv]

/-- **Universal-coefficient Bockstein rank passage**: if $H^1$ and $H^2$ are finitely generated
$\mathbb{Z}_p$-modules with $H^0 = 0$ and Bockstein short exact sequences
$0 \to H^q / p^n \to M_q \to H^{q+1}[p^n] \to 0$ ($q = 0, 1, 2$, $H^3[p^n] = 0$) satisfying
$\#M_0 \cdot \#M_2 \cdot p^{n d} = \#M_1$, then
$\mathrm{rk}_{\mathbb{Z}_p}(H^1) - \mathrm{rk}_{\mathbb{Z}_p}(H^2) = d$. -/
theorem bockstein_euler_rank_eq_of_mod_card {p n r₁ r₂ d : ℕ} [hp : Fact p.Prime]
    (hn : 1 ≤ n) {H1 H2 T1 T2 : Type*}
    [AddCommGroup H1] [Module ℤ_[p] H1] [AddCommGroup T1] [Module ℤ_[p] T1] [Finite T1]
    [AddCommGroup H2] [Module ℤ_[p] H2] [AddCommGroup T2] [Module ℤ_[p] T2] [Finite T2]
    (e1 : H1 ≃ₗ[ℤ_[p]] (Fin r₁ → ℤ_[p]) × T1) (e2 : H2 ≃ₗ[ℤ_[p]] (Fin r₂ → ℤ_[p]) × T2)
    {c0 c1 c2 : ℕ} (hc0 : c0 = Nat.card (Submodule.torsionBy ℤ_[p] H1 ((p : ℤ_[p]) ^ n)))
    (hc1 : c1 = Nat.card (H1 ⧸ ((p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] H1))) *
      Nat.card (Submodule.torsionBy ℤ_[p] H2 ((p : ℤ_[p]) ^ n)))
    (hc2 : c2 = Nat.card (H2 ⧸ ((p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] H2))))
    (heuler : c0 * c2 * (p ^ n) ^ d = c1) : (r₁ : ℤ) - r₂ = d := by
  rw [natCard_quot_pow_eq_mul_torsionBy e1] at hc1
  rw [natCard_quot_pow_eq_mul_torsionBy e2] at hc2
  rw [hc0, hc1, hc2] at heuler
  have : Finite (Submodule.torsionBy ℤ_[p] H1 ((p : ℤ_[p]) ^ n)) :=
    Finite.of_equiv _ (torsionByProductEquiv e1).symm.toEquiv
  have : Finite (Submodule.torsionBy ℤ_[p] H2 ((p : ℤ_[p]) ^ n)) :=
    Finite.of_equiv _ (torsionByProductEquiv e2).symm.toEquiv
  set t1 := Nat.card (Submodule.torsionBy ℤ_[p] H1 ((p : ℤ_[p]) ^ n))
  set t2 := Nat.card (Submodule.torsionBy ℤ_[p] H2 ((p : ℤ_[p]) ^ n))
  have hpow : p ^ (n * r₂ + n * d) = p ^ (n * r₁) := by
    have hmul : (t1 * t2) * p ^ (n * r₂ + n * d) = (t1 * t2) * p ^ (n * r₁) := by
      calc _ = t1 * (p ^ (n * r₂) * t2) * (p ^ n) ^ d := by rw [pow_add, pow_mul p n d]; ring
        _ = (p ^ (n * r₁) * t1) * t2 := heuler
        _ = _ := by ring
    exact mul_left_cancel₀ (Nat.mul_pos Nat.card_pos Nat.card_pos).ne' hmul
  have hexp : n * r₂ + n * d = n * r₁ := Nat.pow_right_injective hp.out.two_le hpow
  have hnat : r₂ + d = r₁ := mul_left_cancel₀ (Nat.ne_of_gt hn) (by rw [mul_add, hexp])
  omega

/-- **Finiteness equivalence**: if
$\mathrm{rk}_{\mathbb{Z}_p}(H^1) - \mathrm{rk}_{\mathbb{Z}_p}(H^2) = d_i(F)$, then $H^2$ is finite
($r_2 = 0$) iff $r_1 = d_i(F)$. -/
theorem finite_h2_iff_rank_h1_eq_defect {F : Type*} [Field F] [NumberField F] {i : ℤ}
    {r₁ r₂ : ℕ} (hrank : (r₁ : ℤ) - r₂ = tateArchimedeanDefect F i) :
    r₂ = 0 ↔ r₁ = tateArchimedeanDefect F i := by omega

/-- **Leopoldt's conjecture** for a number field `F` at a prime `p`, formulated as vanishing of
$H^2(G_{F, S_p}, \mathbb{Q}_p/\mathbb{Z}_p)$. -/
def LeopoldtConjecture (F : Type*) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S),
    S.Finite →
      Subsingleton (ContCohomology.H2 (GaloisGroupUnramifiedOutside F S)
        (UnramifiedDivisibleTateTwist F S p hSp 0))

/-- **Schneider's vanishing conjecture** at negative Tate twists $i < 0$: boundedness of $p$-primary
torsion in $H^2(G_{F, S}, (\mathbb{Q}_p/\mathbb{Z}_p)(i))$. -/
def SchneiderNegativeTwistConjecture (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (i : ℤ) : Prop :=
  i < 0 → ∀ (S : Set (HeightOneSpectrum (𝓞 F)))
      (hSp : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S),
      S.Finite → ∃ N : ℕ, ∀ x : ContCohomology.H2 (GaloisGroupUnramifiedOutside F S)
        (UnramifiedDivisibleTateTwist F S p hSp i), (p ^ N : ℕ) • x = 0

end BocksteinRankAndConjectures

/-! ### 7. Unnamed non-vacuity and sharpness examples -/

section Examples

example : tateArchimedeanDefect ℚ 2 = 0 ∧ tateArchimedeanDefect ℚ (-1) = 1 :=
  ⟨tateArchimedeanDefect_rat_even (by decide), tateArchimedeanDefect_rat_odd (by decide)⟩

example : ∀ (n : ℕ) (i : ℤ),
    (∏ w : InfinitePlace ℚ, (Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
      (ModPowTateTwist w.Completion 3 n i)) : ℚ)) / ((3 ^ n : ℚ) ^ Module.finrank ℚ ℚ) =
      ((3 ^ n : ℚ) ^ tateArchimedeanDefect ℚ i)⁻¹ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact fun n i ↦ tate_archimedean_euler_product ℚ (by decide) n i

example {w : InfinitePlace ℚ} (_hw : w.IsReal) :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
      (ModPowTateTwist w.Completion 2 1 (-1 : ℤ))) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have htop : ContCohomology.H0 (AbsoluteGaloisGroup w.Completion)
      (ModPowTateTwist w.Completion 2 1 (-1 : ℤ)) = ⊤ := by
    ext x; simp only [ContCohomology.H0, AddSubgroup.mem_top, iff_true]; intro g
    apply CharModPowTwist.ext; rw [CharModPowTwist.smul_group_val]
    have hu : IsUnit (PadicInt.toZModPow 1
        ((padicCyclotomicChar 2 w.Completion g ^ (-1 : ℤ) : ℤ_[2]ˣ) : ℤ_[2])) :=
      ((padicCyclotomicChar 2 w.Completion g ^ (-1 : ℤ)).map
        (PadicInt.toZModPow 1 : ℤ_[2] →+* ZMod 2).toMonoidHom).isUnit
    have h1 : ∀ u : ZMod 2, IsUnit u → u = 1 := fun u hu ↦ by
      by_cases hu0 : u = 0
      · exact absurd (hu0 ▸ hu) not_isUnit_zero
      · have hv0 : u.val ≠ 0 := fun hz ↦ hu0 (by rw [← ZMod.natCast_zmod_val u, hz, Nat.cast_zero])
        have hval : u.val = 1 := by have := ZMod.val_lt u; omega
        rw [← ZMod.natCast_zmod_val u, hval, Nat.cast_one]
    rw [h1 _ hu, one_mul]
  rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, CharModPowTwist.natCard_eq, pow_one]

example : (1 : ℤ) - 0 = tateArchimedeanDefect ℚ (-1) ∧
    ((0 : ℕ) = 0 ↔ 1 = tateArchimedeanDefect ℚ (-1)) :=
  ⟨by rw [tateArchimedeanDefect_rat_odd (by decide)]; rfl,
   finite_h2_iff_rank_h1_eq_defect (F := ℚ) (i := -1) (r₁ := 1) (r₂ := 0)
     (by rw [tateArchimedeanDefect_rat_odd (by decide)]; rfl)⟩

end Examples
end PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality
