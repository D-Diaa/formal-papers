module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair
public import PaperLib.RingTheory.WittVector.CuntzDeninger

import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.TeichmullerSeries
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Subring
import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
import TauCeti.RingTheory.Perfectoid.Complete
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.Pair

/-!
# Interoperability of Uniform Perfectoid Tilts, Fontaine's `θ`, and Cuntz–Deninger Witt Vectors

This module establishes the structural bridge connecting the uniform perfectoid tilt
`TauCeti.Perfectoid.uniformTilt p B` and its bounded integral subring `plusSubring p h` with
Mathlib's `WittVector.fontaineTheta` construction and the Cuntz–Deninger ghost-space realization
`WittVector.cuntzDeningerX p R` of `p`-typical Witt vectors (all proved under standard Lean axioms).

## Main declarations

1. **Perfection and explicit Frobenius on `uniformTilt` and `plusSubring`**:
   * `uniformTilt_pow_p_bijective`, `uniformTilt_frobeniusBijective`: bijectivity of `x ↦ x ^ p`
     and `_root_.frobenius (uniformTilt p B) p`.
   * `uniformTilt_coeff_frobenius`, `uniformTilt_coeff_succ_frobenius`,
     `uniformTilt_coeff_frobeniusEquiv_symm`, `uniformTilt_coeff_iterate_frobeniusEquiv_symm`:
     coordinate shift identities for Frobenius and its inverse.
   * `plusSubring_charP`, `plusSubring_pow_p_bijective`, `plusSubring_frobeniusBijective`,
     `plusSubringFrobeniusEquiv`, `uniformTilt_map_comm_frobenius`: characteristic-`p` perfection
     automorphism on `plusSubring p h` and functoriality along continuous ring homomorphisms.
2. **Bounded plus-subring sharp map modulo `p` and modulo ideals**:
   * `plusSharpModPRingHom`, `plusSharp_multiplicative_modP_ringHom`,
     `sharpQuot_eq_factor_comp`, `plusSharp_modP_eq_coeff_zero_plusEquiv`, `plusSharp_mono`,
     `sharpQuot_mono`: modulo-`p` specialization of `TauCeti.Perfectoid.uniformTilt.sharpQuot`,
     uniqueness modulo `p`, factorization via `Ideal.Quotient.factor`, identification with
     `Perfection.coeff _ p 0 ∘ plusEquiv h (Ideal.span {(p : Bplus)})`, and monotonicity under
     `Bplus ≤ Cplus`.
3. **Teichmüller-lift Fontaine `θ` map on `WittVector p (plusSubring p h)`**:
   * `fontaineThetaTilt`, `fontaineThetaTiltModPPow`, `teichmullerTilt_fontaineTheta_lift`,
     `mk_pow_fontaineThetaTilt`, `mk_fontaineThetaTilt_eq_plusSharp_modP`,
     `fontaineThetaTilt_verschiebung_mem_span_p`, `fontaineThetaTilt_unique_of_teichmuller`,
     `surjective_fontaineThetaTilt_of_frobenius_surjective`.
4. **Characteristic-`p` tilt identification and Witt Frobenius equivalence**:
   * `charPTiltEquivWittFrobeniusIso`, `charP_tiltEquiv_wittFrobeniusIso`,
     `charPPlusEquivWittIso`: canonical Witt ring isomorphisms induced by `equivOfCharP p B` and
     `plusEquivOfCharP p h`, commuting with Witt Frobenius, Verschiebung, and Teichmüller lifts.
5. **Cuntz–Deninger ghost-space operators and `piMap` interoperability**:
   * `wittGhost_cuntzDeninger_piMap_simp`, `wittGhost_cuntzDeninger_piMap_comp`,
     `piMap_iterate_cuntzDeningerV`, `cuntzDeningerV_X_commutation_identity`,
     `ghostToCuntzDeningerX_iterate_verschiebung`, `cuntzDeningerX_map_charP_tiltEquiv`,
     `cuntzDeningerX_map_uniformTiltMap_comm_V`, `cuntzDeningerX_map_plusSharpModP_ghostToX`,
     `cuntzDeningerX_V_eq_zero_of_charP`.
6. **Concrete non-vacuity and sharpness witnesses**:
   * `exists_nontrivial_perfectoid_uniformTilt_fontaineTheta` (instantiated via `ℂ_[p]`),
     `exists_nontrivial_charP_perfect_uniformTilt_witt` (instantiated via `uniformTilt p ℂ_[p]`),
     `cuntzDeningerV_X_witness_int`, and `cuntzDeningerV_X_vanish_zmod`.
-/

public section

namespace RingTheory.UniformTiltWittInterop

open TauCeti.Huber TauCeti.Perfectoid TauCeti.Perfectoid.uniformTilt

/-! ### 1. Perfection & Explicit Frobenius Equivalence on `uniformTilt` and `plusSubring` -/

section UniformTiltPerfection

variable {p : ℕ} {B : Type*} [CommRing B] [hp : Fact p.Prime] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

variable (p B) in
/-- Raising to the `p`-th power is unconditionally bijective on `uniformTilt p B`. -/
theorem uniformTilt_pow_p_bijective :
    Function.Bijective (fun x : uniformTilt p B ↦ x ^ p) :=
  PerfectRing.bijective_frobenius

variable (p B) in
/-- For a nontrivial complete uniform Tate ring `B` with `p` topologically nilpotent, the
Frobenius endomorphism on `uniformTilt p B` is bijective. -/
theorem uniformTilt_frobeniusBijective [Nontrivial B] :
    Function.Bijective (_root_.frobenius (uniformTilt p B) p) :=
  bijective_frobenius (uniformTilt p B) p

/-- The `n`-th coordinate of `_root_.frobenius (uniformTilt p B) p x` is `(coeff p B n x) ^ p`. -/
theorem uniformTilt_coeff_frobenius [Nontrivial B] (x : uniformTilt p B) (n : ℕ) :
    coeff p B n (_root_.frobenius (uniformTilt p B) p x) = coeff p B n x ^ p := by
  rw [frobenius_def, map_pow]

/-- The `(n + 1)`-st coordinate of `_root_.frobenius (uniformTilt p B) p x` equals `coeff p B n x`.
-/
@[scoped simp]
theorem uniformTilt_coeff_succ_frobenius [Nontrivial B] (x : uniformTilt p B) (n : ℕ) :
    coeff p B (n + 1) (_root_.frobenius (uniformTilt p B) p x) = coeff p B n x := by
  rw [uniformTilt_coeff_frobenius, coeff_pow_p]

/-- The inverse of `_root_.frobeniusEquiv (uniformTilt p B) p` shifts coordinates left:
its `n`-th coordinate is the `(n + 1)`-st coordinate of the input. -/
@[scoped simp]
theorem uniformTilt_coeff_frobeniusEquiv_symm [Nontrivial B] (x : uniformTilt p B) (n : ℕ) :
    coeff p B n ((_root_.frobeniusEquiv (uniformTilt p B) p).symm x) = coeff p B (n + 1) x := by
  have hx : _root_.frobenius (uniformTilt p B) p
      ((_root_.frobeniusEquiv (uniformTilt p B) p).symm x) = x :=
    frobenius_apply_frobeniusEquiv_symm (uniformTilt p B) p x
  calc
    coeff p B n ((_root_.frobeniusEquiv (uniformTilt p B) p).symm x)
      = coeff p B (n + 1) (_root_.frobenius (uniformTilt p B) p
          ((_root_.frobeniusEquiv (uniformTilt p B) p).symm x)) :=
        (uniformTilt_coeff_succ_frobenius _ n).symm
    _ = coeff p B (n + 1) x := by rw [hx]

/-- The `m`-th iterate of `(_root_.frobeniusEquiv (uniformTilt p B) p).symm` shifts coordinates
by `+ m`. -/
@[scoped simp]
theorem uniformTilt_coeff_iterate_frobeniusEquiv_symm [Nontrivial B]
    (x : uniformTilt p B) (n m : ℕ) :
    coeff p B n (((_root_.frobeniusEquiv (uniformTilt p B) p).symm^[m]) x) =
      coeff p B (n + m) x := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', uniformTilt_coeff_frobeniusEquiv_symm, ih,
      Nat.add_right_comm n 1 m, Nat.add_assoc]

/-- Raising a sum to the `p`-th power distributes in `uniformTilt p B` without requiring
nontriviality of `B`. -/
theorem uniformTilt_add_pow_p (x y : uniformTilt p B) :
    (x + y) ^ p = x ^ p + y ^ p := by
  by_cases hnt : Nontrivial B
  · exact add_pow_char (R := uniformTilt p B) (p := p) x y
  · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
    exact Subsingleton.elim _ _

variable (p) in
/-- When `B` is nontrivial, every bounded integral subring `plusSubring p h` has characteristic `p`.
Declared as a theorem rather than a global instance. -/
theorem plusSubring_charP [Nontrivial B] {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) : CharP (plusSubring p h) p :=
  SubsemiringClass.charP_iff.mpr inferInstance

private noncomputable def plusSubringPthRoot {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (x : plusSubring p h) : plusSubring p h :=
  ⟨(powMulEquiv (uniformTilt p B) p).symm (x : uniformTilt p B), by
    rw [mem_plusSubring_iff]
    intro n
    set y : uniformTilt p B := (powMulEquiv (uniformTilt p B) p).symm (x : uniformTilt p B)
    have hy : y ^ p = (x : uniformTilt p B) := powMulEquiv_symm_pow_p (uniformTilt p B) p x.1
    have hcoeff : coeff p B n y = coeff p B (n + 1) (x : uniformTilt p B) := by
      rw [← hy, map_pow, coeff_pow_p]
    rw [hcoeff]
    exact mem_plusSubring_iff.mp x.2 (n + 1)⟩

private theorem coe_plusSubringPthRoot {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (x : plusSubring p h) :
    (plusSubringPthRoot h x : uniformTilt p B) =
      (powMulEquiv (uniformTilt p B) p).symm (x : uniformTilt p B) :=
  rfl

variable (p) in
/-- Raising to the `p`-th power is unconditionally bijective on `plusSubring p h`. -/
theorem plusSubring_pow_p_bijective {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) :
    Function.Bijective (fun x : plusSubring p h ↦ x ^ p) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨plusSubringPthRoot h, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply Subtype.ext
    rw [coe_plusSubringPthRoot, SubmonoidClass.coe_pow]
    exact (powMulEquiv (uniformTilt p B) p).symm_apply_apply (x : uniformTilt p B)
  · apply Subtype.ext
    rw [SubmonoidClass.coe_pow, coe_plusSubringPthRoot]
    exact (powMulEquiv (uniformTilt p B) p).apply_symm_apply (x : uniformTilt p B)

variable (p) in
/-- For nontrivial `B`, the Frobenius endomorphism on `plusSubring p h` is bijective. -/
theorem plusSubring_frobeniusBijective [Nontrivial B] {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) :
    let := plusSubring_charP p h
    Function.Bijective (_root_.frobenius (plusSubring p h) p) := by
  let := plusSubring_charP p h
  convert plusSubring_pow_p_bijective p h using 1
  exact funext fun x ↦ frobenius_def (R := plusSubring p h) p x

variable (p) in
/-- The Frobenius ring automorphism `plusSubring p h ≃+* plusSubring p h` on the integral tilt. -/
@[expose] noncomputable def plusSubringFrobeniusEquiv {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) :
    plusSubring p h ≃+* plusSubring p h :=
  { Equiv.ofBijective (fun x : plusSubring p h ↦ x ^ p) (plusSubring_pow_p_bijective p h) with
    map_mul' := fun x y ↦ mul_pow x y p
    map_add' := fun x y ↦ Subtype.ext (uniformTilt_add_pow_p (x : uniformTilt p B) y) }

/-- Applying `plusSubringFrobeniusEquiv p h` raises an element to the `p`-th power. -/
@[simp]
theorem plusSubringFrobeniusEquiv_apply {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (x : plusSubring p h) :
    plusSubringFrobeniusEquiv p h x = x ^ p :=
  rfl

/-- Applying `(plusSubringFrobeniusEquiv p h).symm` shifts coordinates left by one index. -/
@[simp]
theorem plusSubringFrobeniusEquiv_symm_coeff {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (x : plusSubring p h) (n : ℕ) :
    coeff p B n ((plusSubringFrobeniusEquiv p h).symm x : uniformTilt p B) =
      coeff p B (n + 1) (x : uniformTilt p B) := by
  have hx : ((plusSubringFrobeniusEquiv p h).symm x) ^ p = x :=
    (plusSubringFrobeniusEquiv p h).apply_symm_apply x
  have hcoe : ((plusSubringFrobeniusEquiv p h).symm x : uniformTilt p B) ^ p =
      (x : uniformTilt p B) := by
    simpa [SubmonoidClass.coe_pow] using congrArg Subtype.val hx
  rw [← hcoe, map_pow, coeff_pow_p]

/-- Raising `(plusSubringFrobeniusEquiv p h).symm x` to the `p`-th power recovers `x`. -/
@[simp]
theorem plusSubringFrobeniusEquiv_symm_pow_p {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (x : plusSubring p h) :
    ((plusSubringFrobeniusEquiv p h).symm x) ^ p = x :=
  (plusSubringFrobeniusEquiv p h).apply_symm_apply x

/-- Functoriality of `uniformTilt.map` with respect to `_root_.frobenius`. -/
theorem uniformTilt_map_comm_frobenius {C : Type*} [CommRing C] [UniformSpace C]
    [IsUniformAddGroup C] [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    [IsUniform C] [Fact (IsTopologicallyNilpotent (p : C))]
    [Nontrivial B] [Nontrivial C]
    (g : B →+* C) (hg : Continuous g) (x : uniformTilt p B) :
    uniformTilt.map g hg (_root_.frobenius (uniformTilt p B) p x) =
      _root_.frobenius (uniformTilt p C) p (uniformTilt.map g hg x) := by
  rw [frobenius_def, frobenius_def, map_pow]

/-- Functoriality of `uniformTilt.map` with respect to `(_root_.frobeniusEquiv _ p).symm`. -/
theorem uniformTilt_map_comm_frobeniusEquiv_symm {C : Type*} [CommRing C] [UniformSpace C]
    [IsUniformAddGroup C] [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    [IsUniform C] [Fact (IsTopologicallyNilpotent (p : C))]
    [Nontrivial B] [Nontrivial C]
    (g : B →+* C) (hg : Continuous g) (x : uniformTilt p B) :
    uniformTilt.map g hg ((_root_.frobeniusEquiv (uniformTilt p B) p).symm x) =
      (_root_.frobeniusEquiv (uniformTilt p C) p).symm (uniformTilt.map g hg x) := by
  ext n
  rw [coeff_map, uniformTilt_coeff_frobeniusEquiv_symm, uniformTilt_coeff_frobeniusEquiv_symm,
    coeff_map]

end UniformTiltPerfection

/-! ### 2. Bounded Plus-Subring Sharp Map Modulo `p` and Modulo Ideals -/

section SharpModIdeal

variable {p : ℕ} {B : Type*} [CommRing B] [hp : Fact p.Prime] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

variable (p) in
/-- The sharp map `plusSharp p h : plusSubring p h →*₀ Bplus` reduced modulo `p`, defined as
the `I = Ideal.span {(p : Bplus)}` specialization of `TauCeti.Perfectoid.uniformTilt.sharpQuot`.
-/
noncomputable abbrev plusSharpModPRingHom
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus) :
    plusSubring p h →+* Bplus ⧸ Ideal.span {(p : Bplus)} :=
  sharpQuot h (Ideal.span {(p : Bplus)}) (Ideal.mem_span_singleton_self _)

/-- Definitional unfolding of `plusSharpModPRingHom`. -/
theorem plusSharpModPRingHom_def
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus) :
    ⇑(plusSharpModPRingHom p h) =
      fun x : plusSubring p h ↦
        Ideal.Quotient.mk (Ideal.span {(p : Bplus)}) (plusSharp p h x) :=
  funext fun x ↦
    sharpQuot_apply h (Ideal.span {(p : Bplus)}) (Ideal.mem_span_singleton_self _) x

/-- Evaluation of `plusSharpModPRingHom` on an element `x : plusSubring p h`. -/
theorem plusSharpModPRingHom_apply
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus) (x : plusSubring p h) :
    plusSharpModPRingHom p h x =
      Ideal.Quotient.mk (Ideal.span {(p : Bplus)}) (plusSharp p h x) :=
  sharpQuot_apply h (Ideal.span {(p : Bplus)}) (Ideal.mem_span_singleton_self _) x

/-- Compatibility of `plusSharpModPRingHom` with `p`-th powers. -/
theorem plusSharpModPRingHom_pow_p
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus) (x : plusSubring p h) :
    plusSharpModPRingHom p h (x ^ p) =
      (plusSharpModPRingHom p h x) ^ p :=
  map_pow _ x p

variable (p) in
/-- Existence and uniqueness of the sharp reduction ring homomorphism modulo `p`: there is a unique
ring homomorphism `plusSubring p h →+* Bplus ⧸ Ideal.span {(p : Bplus)}` sending each `x` to the
class of `plusSharp p h x` modulo `p`. -/
theorem plusSharp_multiplicative_modP_ringHom
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus) :
    ∃! φ : plusSubring p h →+* Bplus ⧸ Ideal.span {(p : Bplus)},
      ∀ x : plusSubring p h,
        φ x = Ideal.Quotient.mk (Ideal.span {(p : Bplus)}) (plusSharp p h x) :=
  ⟨plusSharpModPRingHom p h, plusSharpModPRingHom_apply h,
    fun _ hφ ↦ RingHom.ext fun x ↦ (hφ x).trans (plusSharpModPRingHom_apply h x).symm⟩

/-- The sharp image `plusSharp p h x` is the `p`-th power of the first coordinate of `x` in
`Bplus`. -/
theorem plusSharp_eq_coeff_one_pow_p
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus) (x : plusSubring p h) :
    plusSharp p h x = ⟨coeff p B 1 x, mem_plusSubring_iff.mp x.2 1⟩ ^ p := by
  apply Subtype.ext
  rw [coe_plusSharp, SubmonoidClass.coe_pow]
  exact (coeff_pow_p (x : uniformTilt p B) 0).symm

/-- Factorization of `sharpQuot h I hI` through `plusSharpModPRingHom p h` via
`Ideal.Quotient.factor`. -/
theorem sharpQuot_eq_factor_comp
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    (I : Ideal Bplus) (hI : (p : Bplus) ∈ I) :
    sharpQuot h I hI =
      (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem I).mpr hI)).comp
        (plusSharpModPRingHom p h) := by
  ext x
  simp

/-- Identification of `plusSharpModPRingHom` with the zeroth coordinate of
`plusEquiv h (Ideal.span {(p : Bplus)})`. -/
theorem plusSharp_modP_eq_coeff_zero_plusEquiv
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [CharP (Bplus ⧸ Ideal.span {(p : Bplus)}) p]
    [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (x : plusSubring p h) :
    Perfection.coeff (Bplus ⧸ Ideal.span {(p : Bplus)}) p 0
        (plusEquiv h (Ideal.span {(p : Bplus)}) x) =
      plusSharpModPRingHom p h x := by
  rw [coeff_zero_plusEquiv h (Ideal.span {(p : Bplus)}) (Ideal.mem_span_singleton_self _) x,
    sharpQuot_apply]

/-- Monotonicity of `plusSharp` along an inclusion `Bplus ≤ Cplus` of rings of integral
elements. -/
theorem plusSharp_mono {Bplus Cplus : Subring B}
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus)
    (hBC : Bplus ≤ Cplus) (x : plusSubring p hB) :
    plusSharp p hC (Subring.inclusion (plusSubring_mono hB hC hBC) x) =
      Subring.inclusion hBC (plusSharp p hB x) := by
  apply Subtype.ext
  simp only [coe_plusSharp, Subring.coe_inclusion]

/-- Monotonicity of `sharpQuot` along an inclusion `Bplus ≤ Cplus` and compatible
ideals `I : Ideal Bplus`, `J : Ideal Cplus`. -/
theorem sharpQuot_mono {Bplus Cplus : Subring B}
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus)
    (hBC : Bplus ≤ Cplus) (I : Ideal Bplus) (J : Ideal Cplus)
    (hI : (p : Bplus) ∈ I) (hJ : (p : Cplus) ∈ J)
    (hIJ : I ≤ Ideal.comap (Subring.inclusion hBC) J) (x : plusSubring p hB) :
    sharpQuot hC J hJ (Subring.inclusion (plusSubring_mono hB hC hBC) x) =
      Ideal.quotientMap J (Subring.inclusion hBC) hIJ (sharpQuot hB I hI x) := by
  rw [sharpQuot_apply, sharpQuot_apply, Ideal.quotientMap_mk, plusSharp_mono hB hC hBC x]

end SharpModIdeal

/-! ### 3. Teichmüller-Lift Fontaine `θ` Map on `W(B^{♭+})` -/

private theorem nontrivial_of_not_isUnit_natCast {p : ℕ} {B : Type*} [CommRing B]
    {Bplus : Subring B} (hpnu : Fact ¬IsUnit (p : Bplus)) : Nontrivial Bplus :=
  ⟨⟨0, 1, fun h01 ↦
    hpnu.out ((subsingleton_of_zero_eq_one h01).elim (p : Bplus) 1 ▸ isUnit_one)⟩⟩

section FontaineThetaTilt

variable {p : ℕ} {B : Type*} [CommRing B] [hp : Fact p.Prime] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

private noncomputable def plusPreTiltEquiv
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus] :
    plusSubring p h ≃+* PreTilt Bplus p :=
  plusEquiv h (Ideal.span {(p : Bplus)})

private theorem untilt_plusPreTiltEquiv
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (x : plusSubring p h) :
    (plusPreTiltEquiv h x).untilt = plusSharp p h x := by
  apply Subtype.ext
  have h0 := coeff_zero_plusEquiv_symm (Bplus := Bplus) h
    (Ideal.span {(p : Bplus)}) (plusEquiv h (Ideal.span {(p : Bplus)}) x)
  rw [RingEquiv.symm_apply_apply] at h0
  rw [coe_plusSharp, h0]
  rfl

variable (p) in
/-- Fontaine's `θ` homomorphism `WittVector p (plusSubring p h) →+* Bplus`, obtained by
transporting `WittVector.fontaineTheta Bplus p` along `plusEquiv h (Ideal.span {(p : Bplus)})`. -/
noncomputable def fontaineThetaTilt
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus] :
    WittVector p (plusSubring p h) →+* Bplus :=
  (WittVector.fontaineTheta Bplus p).comp (WittVector.map (plusPreTiltEquiv h).toRingHom)

variable (p) in
/-- Modulo `p ^ (n + 1)` truncation of Fontaine's `θ` map on `WittVector p (plusSubring p h)`. -/
noncomputable def fontaineThetaTiltModPPow
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (n : ℕ) :
    WittVector p (plusSubring p h) →+* Bplus ⧸ (Ideal.span {(p : Bplus)}) ^ (n + 1) :=
  (WittVector.fontaineThetaModPPow Bplus p n).comp
    (WittVector.map (plusPreTiltEquiv h).toRingHom)

/-- **Teichmüller-lift property of `fontaineThetaTilt`**: for every `x : plusSubring p h`,
`fontaineThetaTilt p h (WittVector.teichmuller p x) = plusSharp p h x`. -/
@[simp]
theorem teichmullerTilt_fontaineTheta_lift
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (x : plusSubring p h) :
    fontaineThetaTilt p h (WittVector.teichmuller p x) = plusSharp p h x := by
  rw [fontaineThetaTilt, RingHom.comp_apply, WittVector.map_teichmuller,
    WittVector.fontaineTheta_teichmuller]
  exact untilt_plusPreTiltEquiv h x

/-- **Teichmüller-lift property of `fontaineThetaTiltModPPow`**: for every `x : plusSubring p h`,
`fontaineThetaTiltModPPow p h n (WittVector.teichmuller p x)` is the class of `plusSharp p h x`
modulo `p ^ (n + 1)`. -/
@[simp]
theorem fontaineThetaTiltModPPow_teichmuller
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (n : ℕ) (x : plusSubring p h) :
    fontaineThetaTiltModPPow p h n (WittVector.teichmuller p x) =
      Ideal.Quotient.mk ((Ideal.span {(p : Bplus)}) ^ (n + 1)) (plusSharp p h x) := by
  rw [fontaineThetaTiltModPPow, RingHom.comp_apply, WittVector.map_teichmuller,
    WittVector.fontaineThetaModPPow_teichmuller]
  exact congrArg (Ideal.Quotient.mk _) (untilt_plusPreTiltEquiv h x)

/-- Reducing `fontaineThetaTilt p h w` modulo `p ^ (n + 1)` recovers
`fontaineThetaTiltModPPow p h n w`. -/
theorem mk_pow_fontaineThetaTilt
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (n : ℕ) (w : WittVector p (plusSubring p h)) :
    Ideal.Quotient.mk ((Ideal.span {(p : Bplus)}) ^ (n + 1)) (fontaineThetaTilt p h w) =
      fontaineThetaTiltModPPow p h n w :=
  WittVector.mk_pow_fontaineTheta n (WittVector.map (plusPreTiltEquiv h).toRingHom w)

/-- Reducing `fontaineThetaTilt p h w` modulo `p` equals
`plusSharpModPRingHom p h (WittVector.constantCoeff w)`. -/
theorem mk_fontaineThetaTilt_eq_plusSharp_modP
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (w : WittVector p (plusSubring p h)) :
    Ideal.Quotient.mk (Ideal.span {(p : Bplus)}) (fontaineThetaTilt p h w) =
      plusSharpModPRingHom p h (WittVector.constantCoeff w) := by
  rw [fontaineThetaTilt, RingHom.comp_apply, WittVector.mk_fontaineTheta,
    WittVector.map_coeff, WittVector.constantCoeff_apply]
  exact plusSharp_modP_eq_coeff_zero_plusEquiv h (w.coeff 0)

/-- The image of `WittVector.verschiebung w` under `fontaineThetaTilt p h` lies in `p Bplus`. -/
theorem fontaineThetaTilt_verschiebung_mem_span_p
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (w : WittVector p (plusSubring p h)) :
    fontaineThetaTilt p h (WittVector.verschiebung w) ∈ Ideal.span {(p : Bplus)} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, mk_fontaineThetaTilt_eq_plusSharp_modP,
    WittVector.constantCoeff_apply, WittVector.verschiebung_coeff_zero, map_zero]

/-- For every `n : ℕ`, the image of `WittVector.verschiebung^[n] w` under `fontaineThetaTilt p h`
lies in `(Ideal.span {(p : Bplus)}) ^ n`. -/
theorem fontaineThetaTilt_iterate_verschiebung_mem_span_p_pow
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [hpnu : Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (n : ℕ) (w : WittVector p (plusSubring p h)) :
    fontaineThetaTilt p h (WittVector.verschiebung^[n] w) ∈
      (Ideal.span {(p : Bplus)}) ^ n := by
  have hntBplus : Nontrivial Bplus := nontrivial_of_not_isUnit_natCast hpnu
  have : Nontrivial B :=
    @Function.Injective.nontrivial Bplus B hntBplus Bplus.subtype Bplus.subtype_injective
  have : CharP (plusSubring p h) p := plusSubring_charP p h
  have : PerfectRing (plusSubring p h) p := ⟨plusSubring_pow_p_bijective p h⟩
  let u : WittVector p (plusSubring p h) :=
    (WittVector.frobeniusEquiv p (plusSubring p h)).symm^[n] w
  have hu : WittVector.frobenius^[n] u = w :=
    Function.RightInverse.iterate
      (WittVector.frobeniusEquiv p (plusSubring p h)).apply_symm_apply n w
  have hV : WittVector.verschiebung^[n] w = u * (p : WittVector p (plusSubring p h)) ^ n := by
    rw [← hu, WittVector.iterate_verschiebung_iterate_frobenius]
  rw [hV, map_mul, map_pow, map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact ⟨fontaineThetaTilt p h u, rfl⟩

private theorem modPPow_comp_eq_of_teichmuller
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    [CharP (plusSubring p h) p] [PerfectRing (plusSubring p h) p]
    (φ : WittVector p (plusSubring p h) →+* Bplus)
    (hφ : ∀ x : plusSubring p h, φ (WittVector.teichmuller p x) = plusSharp p h x)
    (n : ℕ) :
    (Ideal.Quotient.mk ((Ideal.span {(p : Bplus)}) ^ (n + 1))).comp φ =
      (Ideal.Quotient.mk ((Ideal.span {(p : Bplus)}) ^ (n + 1))).comp
        (fontaineThetaTilt p h) := by
  set I : Ideal Bplus := (Ideal.span {(p : Bplus)}) ^ (n + 1)
  have hnil : IsNilpotent (p : Bplus ⧸ I) := by
    refine ⟨n + 1, ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow (Ideal.Quotient.mk I),
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) (n + 1)
  refine WittVector.eq_of_apply_teichmuller_eq _ _ hnil fun x ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, hφ x, teichmullerTilt_fontaineTheta_lift]

/-- **Uniqueness of `fontaineThetaTilt`**: any ring homomorphism
`φ : WittVector p (plusSubring p h) →+* Bplus` agreeing with `plusSharp p h` on all Teichmüller
representatives equals `fontaineThetaTilt p h`. -/
theorem fontaineThetaTilt_unique_of_teichmuller
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [hpnu : Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (φ : WittVector p (plusSubring p h) →+* Bplus)
    (hφ : ∀ x : plusSubring p h, φ (WittVector.teichmuller p x) = plusSharp p h x) :
    φ = fontaineThetaTilt p h := by
  have hntBplus : Nontrivial Bplus := nontrivial_of_not_isUnit_natCast hpnu
  have : Nontrivial B :=
    @Function.Injective.nontrivial Bplus B hntBplus Bplus.subtype Bplus.subtype_injective
  have : CharP (plusSubring p h) p := plusSubring_charP p h
  have : PerfectRing (plusSubring p h) p := ⟨plusSubring_pow_p_bijective p h⟩
  refine RingHom.ext fun w ↦ ?_
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : Bplus)})]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  cases n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n =>
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact RingHom.congr_fun (modPPow_comp_eq_of_teichmuller h φ hφ n) w

/-- Surjectivity of `fontaineThetaTilt p h` whenever Frobenius on `Bplus ⧸ (p)` is surjective. -/
theorem surjective_fontaineThetaTilt_of_frobenius_surjective
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    [Fact ¬IsUnit (p : Bplus)] [IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus]
    (hF : Function.Surjective (_root_.frobenius (Bplus ⧸ Ideal.span {(p : Bplus)}) p)) :
    Function.Surjective (fontaineThetaTilt p h) := by
  rw [fontaineThetaTilt, RingHom.coe_comp]
  exact (surjective_fontaineTheta (R := Bplus) (p := p) hF).comp
    (WittVector.map_surjective _ (plusPreTiltEquiv h).surjective)

end FontaineThetaTilt

/-! ### 4. Characteristic-`p` Tilt Identification & Witt Frobenius Equivalence -/

section CharPWittEquiv

variable (p : ℕ) (B : Type*) [CommRing B] [hp : Fact p.Prime] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [CharP B p] [PerfectRing B p]

/-- Canonical Witt-vector ring equivalence `WittVector p (uniformTilt p B) ≃+* WittVector p B`
induced by `uniformTilt.equivOfCharP p B` for a perfect complete uniform Tate ring of
characteristic `p`. -/
@[expose] noncomputable def charPTiltEquivWittFrobeniusIso :
    WittVector p (uniformTilt p B) ≃+* WittVector p B where
  toFun := WittVector.map (equivOfCharP p B).toRingHom
  invFun := WittVector.map (equivOfCharP p B).symm.toRingHom
  left_inv w := by
    ext n
    simp
  right_inv w := by
    ext n
    simp
  map_mul' := map_mul _
  map_add' := map_add _

/-- Definitional unfolding of `charPTiltEquivWittFrobeniusIso`. -/
theorem charPTiltEquivWittFrobeniusIso_def :
    (charPTiltEquivWittFrobeniusIso p B).toRingHom =
      WittVector.map (equivOfCharP p B).toRingHom :=
  rfl

variable {p B}

/-- Forward evaluation formula for `charPTiltEquivWittFrobeniusIso`. -/
@[grind =]
theorem charPTiltEquivWittFrobeniusIso_apply (w : WittVector p (uniformTilt p B)) :
    charPTiltEquivWittFrobeniusIso p B w = WittVector.map (equivOfCharP p B).toRingHom w :=
  rfl

/-- Inverse evaluation formula for `charPTiltEquivWittFrobeniusIso`. -/
@[grind =]
theorem charPTiltEquivWittFrobeniusIso_symm_apply (w : WittVector p B) :
    (charPTiltEquivWittFrobeniusIso p B).symm w =
      WittVector.map (equivOfCharP p B).symm.toRingHom w :=
  rfl

/-- Coordinate formula for `charPTiltEquivWittFrobeniusIso`. -/
@[simp]
theorem charPTiltEquivWittFrobeniusIso_coeff
    (w : WittVector p (uniformTilt p B)) (n : ℕ) :
    (charPTiltEquivWittFrobeniusIso p B w).coeff n = coeff p B 0 (w.coeff n) := by
  simp [charPTiltEquivWittFrobeniusIso_apply]

/-- Coordinate formula for `(charPTiltEquivWittFrobeniusIso p B).symm`. -/
@[simp]
theorem charPTiltEquivWittFrobeniusIso_symm_coeff (w : WittVector p B) (n : ℕ) :
    ((charPTiltEquivWittFrobeniusIso p B).symm w).coeff n =
      (equivOfCharP p B).symm (w.coeff n) :=
  rfl

/-- `charPTiltEquivWittFrobeniusIso` intertwines Witt Frobenius on
`WittVector p (uniformTilt p B)` with Witt Frobenius on `WittVector p B`. -/
@[simp]
theorem charPTiltEquivWittFrobeniusIso_comm_frobenius
    (w : WittVector p (uniformTilt p B)) :
    charPTiltEquivWittFrobeniusIso p B (WittVector.frobenius w) =
      WittVector.frobenius (charPTiltEquivWittFrobeniusIso p B w) := by
  have : Nontrivial B := CharP.nontrivial_of_char_ne_one (R := B) hp.out.ne_one
  ext n
  simp [WittVector.coeff_frobenius_charP]

/-- `charPTiltEquivWittFrobeniusIso` intertwines `WittVector.frobeniusEquiv`. -/
theorem charPTiltEquivWittFrobeniusIso_comm_frobeniusEquiv
    (w : WittVector p (uniformTilt p B)) :
    let := CharP.nontrivial_of_char_ne_one (R := B) hp.out.ne_one
    charPTiltEquivWittFrobeniusIso p B
        (WittVector.frobeniusEquiv p (uniformTilt p B) w) =
      WittVector.frobeniusEquiv p B (charPTiltEquivWittFrobeniusIso p B w) := by
  let := CharP.nontrivial_of_char_ne_one (R := B) hp.out.ne_one
  simp

/-- `charPTiltEquivWittFrobeniusIso` intertwines `(WittVector.frobeniusEquiv _ _).symm`. -/
theorem charPTiltEquivWittFrobeniusIso_comm_frobeniusEquiv_symm
    (w : WittVector p (uniformTilt p B)) :
    let := CharP.nontrivial_of_char_ne_one (R := B) hp.out.ne_one
    charPTiltEquivWittFrobeniusIso p B
        ((WittVector.frobeniusEquiv p (uniformTilt p B)).symm w) =
      (WittVector.frobeniusEquiv p B).symm (charPTiltEquivWittFrobeniusIso p B w) := by
  let := CharP.nontrivial_of_char_ne_one (R := B) hp.out.ne_one
  apply (WittVector.frobeniusEquiv p B).injective
  rw [RingEquiv.apply_symm_apply, ← charPTiltEquivWittFrobeniusIso_comm_frobeniusEquiv,
    RingEquiv.apply_symm_apply]

/-- `charPTiltEquivWittFrobeniusIso` commutes with `WittVector.verschiebung`. -/
@[simp]
theorem charPTiltEquivWittFrobeniusIso_comm_verschiebung
    (w : WittVector p (uniformTilt p B)) :
    charPTiltEquivWittFrobeniusIso p B (WittVector.verschiebung w) =
      WittVector.verschiebung (charPTiltEquivWittFrobeniusIso p B w) := by
  rw [charPTiltEquivWittFrobeniusIso_apply, charPTiltEquivWittFrobeniusIso_apply,
    WittVector.map_verschiebung]

/-- `charPTiltEquivWittFrobeniusIso` maps Teichmüller representatives via `equivOfCharP p B`. -/
@[simp]
theorem charPTiltEquivWittFrobeniusIso_teichmuller (x : uniformTilt p B) :
    charPTiltEquivWittFrobeniusIso p B (WittVector.teichmuller p x) =
      WittVector.teichmuller p (equivOfCharP p B x) := by
  rw [charPTiltEquivWittFrobeniusIso_apply, WittVector.map_teichmuller]
  rfl

variable (p B) in
/-- In characteristic `p`, there exists a Witt-vector ring isomorphism
`WittVector p (uniformTilt p B) ≃+* WittVector p B` projecting each coordinate via `coeff p B 0`
and intertwining Witt Frobenius and Verschiebung. -/
theorem charP_tiltEquiv_wittFrobeniusIso :
    ∃ e : WittVector p (uniformTilt p B) ≃+* WittVector p B,
      (∀ (w : WittVector p (uniformTilt p B)) (n : ℕ),
        (e w).coeff n = coeff p B 0 (w.coeff n)) ∧
      (∀ w : WittVector p (uniformTilt p B),
        e (WittVector.frobenius w) = WittVector.frobenius (e w)) ∧
      (∀ w : WittVector p (uniformTilt p B),
        e (WittVector.verschiebung w) = WittVector.verschiebung (e w)) :=
  ⟨charPTiltEquivWittFrobeniusIso p B,
    charPTiltEquivWittFrobeniusIso_coeff,
    charPTiltEquivWittFrobeniusIso_comm_frobenius,
    charPTiltEquivWittFrobeniusIso_comm_verschiebung⟩

variable (p) in
/-- Canonical Witt-vector ring equivalence `WittVector p (plusSubring p h) ≃+* WittVector p Bplus`
induced by `uniformTilt.plusEquivOfCharP p h` in characteristic `p`. -/
@[expose] noncomputable def charPPlusEquivWittIso {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) :
    WittVector p (plusSubring p h) ≃+* WittVector p Bplus where
  toFun := WittVector.map (plusEquivOfCharP p h).toRingHom
  invFun := WittVector.map (plusEquivOfCharP p h).symm.toRingHom
  left_inv w := by
    ext n
    simp
  right_inv w := by
    ext n
    simp
  map_mul' := map_mul _
  map_add' := map_add _

/-- Definitional unfolding of `charPPlusEquivWittIso`. -/
theorem charPPlusEquivWittIso_def {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) :
    (charPPlusEquivWittIso p h).toRingHom =
      WittVector.map (plusEquivOfCharP p h).toRingHom :=
  rfl

/-- Forward evaluation formula for `charPPlusEquivWittIso`. -/
@[grind =]
theorem charPPlusEquivWittIso_apply {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (w : WittVector p (plusSubring p h)) :
    charPPlusEquivWittIso p h w = WittVector.map (plusEquivOfCharP p h).toRingHom w :=
  rfl

/-- Inverse evaluation formula for `charPPlusEquivWittIso`. -/
@[grind =]
theorem charPPlusEquivWittIso_symm_apply {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (w : WittVector p Bplus) :
    (charPPlusEquivWittIso p h).symm w =
      WittVector.map (plusEquivOfCharP p h).symm.toRingHom w :=
  rfl

/-- Coordinate formula for `charPPlusEquivWittIso`. -/
@[simp]
theorem charPPlusEquivWittIso_coeff {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (w : WittVector p (plusSubring p h)) (n : ℕ) :
    ((charPPlusEquivWittIso p h w).coeff n : B) = coeff p B 0 (w.coeff n) :=
  coe_plusEquivOfCharP p h (w.coeff n)

/-- `charPPlusEquivWittIso` commutes with Witt Frobenius. -/
@[simp]
theorem charPPlusEquivWittIso_comm_frobenius {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (w : WittVector p (plusSubring p h)) :
    charPPlusEquivWittIso p h (WittVector.frobenius w) =
      WittVector.frobenius (charPPlusEquivWittIso p h w) := by
  have : Nontrivial B := CharP.nontrivial_of_char_ne_one (R := B) hp.out.ne_one
  have : CharP (plusSubring p h) p := plusSubring_charP p h
  have : CharP Bplus p := SubsemiringClass.charP_iff.mpr inferInstance
  ext n
  simp [WittVector.coeff_frobenius_charP]

/-- `charPPlusEquivWittIso` commutes with `WittVector.verschiebung`. -/
@[simp]
theorem charPPlusEquivWittIso_comm_verschiebung {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (w : WittVector p (plusSubring p h)) :
    charPPlusEquivWittIso p h (WittVector.verschiebung w) =
      WittVector.verschiebung (charPPlusEquivWittIso p h w) := by
  rw [charPPlusEquivWittIso_apply, charPPlusEquivWittIso_apply, WittVector.map_verschiebung]

/-- `charPPlusEquivWittIso` maps Teichmüller representatives via `plusEquivOfCharP p h`. -/
@[simp]
theorem charPPlusEquivWittIso_teichmuller {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (x : plusSubring p h) :
    charPPlusEquivWittIso p h (WittVector.teichmuller p x) =
      WittVector.teichmuller p (plusEquivOfCharP p h x) := by
  rw [charPPlusEquivWittIso_apply, WittVector.map_teichmuller]
  rfl

/-- Compatibility of `charPPlusEquivWittIso` with `charPTiltEquivWittFrobeniusIso` along the
canonical subring inclusions `plusSubring p h ≤ uniformTilt p B` and `Bplus ≤ B`. -/
theorem charPPlusEquivWittIso_compat {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) (w : WittVector p (plusSubring p h)) :
    WittVector.map Bplus.subtype (charPPlusEquivWittIso p h w) =
      charPTiltEquivWittFrobeniusIso p B
        (WittVector.map (plusSubring p h).subtype w) := by
  ext n
  simp [charPPlusEquivWittIso_apply, charPTiltEquivWittFrobeniusIso_apply]

end CharPWittEquiv

/-! ### 5. Cuntz–Deninger Ghost-Space Operators & `piMap` Interoperability -/

section CuntzDeningerInterop

section AmbientInterop

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- `WittVector.piMap f` commutes with arbitrary iterates of `WittVector.cuntzDeningerV`. -/
theorem piMap_iterate_cuntzDeningerV (f : R →+* S) (n : ℕ) (g : ℕ → R) :
    WittVector.piMap f ((WittVector.cuntzDeningerV p R)^[n] g) =
      (WittVector.cuntzDeningerV p S)^[n] (WittVector.piMap f g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      WittVector.piMap_cuntzDeningerV, ih]

/-- **Cuntz–Deninger `V`–`X.map` commutation identity**: for any `f : R →+* S` and `n : ℕ`,
`cuntzDeningerX.map f` commutes with the `n`-th iterate of `cuntzDeningerX.V`. -/
theorem cuntzDeningerV_X_commutation_identity (f : R →+* S) (n : ℕ)
    (x : WittVector.cuntzDeningerX p R) :
    WittVector.cuntzDeningerX.map (p := p) f
        (WittVector.iterateAddHom (WittVector.cuntzDeningerX.V p R) n x) =
      WittVector.iterateAddHom (WittVector.cuntzDeningerX.V p S) n
        (WittVector.cuntzDeningerX.map (p := p) f x) := by
  apply Subtype.ext
  simp [piMap_iterate_cuntzDeningerV]

/-- In characteristic `p`, the ambient Cuntz–Deninger Verschiebung `WittVector.cuntzDeningerV p R`
vanishes identically. -/
theorem cuntzDeningerV_eq_zero_of_charP [CharP R p] :
    WittVector.cuntzDeningerV p R = 0 := by
  ext f n
  cases n with
  | zero => simp
  | succ k => simp [CharP.cast_eq_zero]

/-- In characteristic `p`, the restricted Cuntz–Deninger Verschiebung
`WittVector.cuntzDeningerX.V p R` vanishes identically. -/
theorem cuntzDeningerX_V_eq_zero_of_charP [CharP R p] :
    WittVector.cuntzDeningerX.V p R = 0 := by
  ext x n
  simp [cuntzDeningerV_eq_zero_of_charP]

end AmbientInterop

section GhostInterop

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- **Naturality of Witt ghost maps with respect to `WittVector.piMap`**: for any ring
homomorphism `f : R →+* S` and Witt vector `w : WittVector p R`,
`WittVector.ghostMap (WittVector.map f w) = WittVector.piMap f (WittVector.ghostMap w)`. -/
@[scoped simp]
theorem wittGhost_cuntzDeninger_piMap_simp (f : R →+* S) (w : WittVector p R) :
    WittVector.ghostMap (WittVector.map f w) = WittVector.piMap f (WittVector.ghostMap w) := by
  ext n
  simp [WittVector.ghostMap_apply, WittVector.ghostComponent_apply, aeval_wittPolynomial]

/-- Additive-homomorphism composition identity intertwining `WittVector.ghostMap`,
`WittVector.map f`, and `WittVector.piMap f`. -/
theorem wittGhost_cuntzDeninger_piMap_comp (f : R →+* S) :
    (WittVector.ghostMap (p := p) (R := S)).toAddMonoidHom.comp
        (WittVector.map f).toAddMonoidHom =
      (WittVector.piMap f).comp (WittVector.ghostMap (p := p) (R := R)).toAddMonoidHom :=
  AddMonoidHom.ext (wittGhost_cuntzDeninger_piMap_simp f)

/-- `WittVector.ghostToCuntzDeningerX p R` intertwines `WittVector.verschiebung^[n]` with
`WittVector.iterateAddHom (WittVector.cuntzDeningerX.V p R) n`. -/
@[scoped simp]
theorem ghostToCuntzDeningerX_iterate_verschiebung (n : ℕ) (w : WittVector p R) :
    WittVector.ghostToCuntzDeningerX p R (WittVector.verschiebung^[n] w) =
      WittVector.iterateAddHom (WittVector.cuntzDeningerX.V p R) n
        (WittVector.ghostToCuntzDeningerX p R w) := by
  apply Subtype.ext
  simp [WittVector.ghostMap_iterate_verschiebung]

end GhostInterop

section PerfectoidCuntzDeninger

variable {p : ℕ} {B : Type*} [CommRing B] [hp : Fact p.Prime] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

/-- Compatibility of `WittVector.cuntzDeningerX.map (equivOfCharP p B).toRingHom` with
`WittVector.ghostToCuntzDeningerX` and `charPTiltEquivWittFrobeniusIso` in characteristic `p`.
-/
theorem cuntzDeningerX_map_charP_tiltEquiv [CharP B p] [PerfectRing B p]
    (w : WittVector p (uniformTilt p B)) :
    WittVector.cuntzDeningerX.map (p := p) (equivOfCharP p B).toRingHom
        (WittVector.ghostToCuntzDeningerX p (uniformTilt p B) w) =
      WittVector.ghostToCuntzDeningerX p B (charPTiltEquivWittFrobeniusIso p B w) :=
  (WittVector.ghostToCuntzDeningerX_map (equivOfCharP p B).toRingHom w).symm

/-- `WittVector.cuntzDeningerX.map (uniformTilt.map g hg)` commutes with arbitrary iterates of
`WittVector.cuntzDeningerX.V`. -/
theorem cuntzDeningerX_map_uniformTiltMap_comm_V
    {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
    [Fact (IsTopologicallyNilpotent (p : C))]
    (g : B →+* C) (hg : Continuous g) (n : ℕ)
    (x : WittVector.cuntzDeningerX p (uniformTilt p B)) :
    WittVector.cuntzDeningerX.map (p := p) (uniformTilt.map g hg)
        (WittVector.iterateAddHom (WittVector.cuntzDeningerX.V p (uniformTilt p B)) n x) =
      WittVector.iterateAddHom (WittVector.cuntzDeningerX.V p (uniformTilt p C)) n
        (WittVector.cuntzDeningerX.map (p := p) (uniformTilt.map g hg) x) :=
  cuntzDeningerV_X_commutation_identity (uniformTilt.map g hg) n x

/-- Interoperability of `WittVector.cuntzDeningerX.map (plusSharpModPRingHom p h)`
with `WittVector.ghostToCuntzDeningerX`. -/
theorem cuntzDeningerX_map_plusSharpModP_ghostToX
    {Bplus : Subring B} (h : IsRingOfIntegralElements Bplus)
    (w : WittVector p (plusSubring p h)) :
    WittVector.cuntzDeningerX.map (p := p) (plusSharpModPRingHom p h)
        (WittVector.ghostToCuntzDeningerX p (plusSubring p h) w) =
      WittVector.ghostToCuntzDeningerX p (Bplus ⧸ Ideal.span {(p : Bplus)})
        (WittVector.map (plusSharpModPRingHom p h) w) :=
  (WittVector.ghostToCuntzDeningerX_map (plusSharpModPRingHom p h) w).symm

/-- Specialization of `cuntzDeningerX_V_eq_zero_of_charP` to `uniformTilt p B`: for any
nontrivial `B`, `WittVector.cuntzDeningerX.V p (uniformTilt p B) = 0`. -/
theorem cuntzDeningerX_V_uniformTilt_eq_zero [Nontrivial B] :
    WittVector.cuntzDeningerX.V p (uniformTilt p B) = 0 :=
  cuntzDeningerX_V_eq_zero_of_charP

end PerfectoidCuntzDeninger

end CuntzDeningerInterop

/-! ### 6. Concrete Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- **Concrete perfectoid non-vacuity witness**: instantiated over `B = ℂ_[p]` and
`Bplus = powerBoundedSubring ℂ_[p]`, witnessing nontrivial `B` and `Bplus`, bijective Frobenius
on `uniformTilt p B`, surjective `fontaineThetaTilt` lifting `plusSharp`, and surjective
`plusSharpModPRingHom`. -/
theorem exists_nontrivial_perfectoid_uniformTilt_fontaineTheta (p : ℕ) [Fact p.Prime] :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (_ : IsUniform B) (_ : Fact (IsTopologicallyNilpotent (p : B))) (_ : Nontrivial B)
      (Bplus : Subring B) (h : IsRingOfIntegralElements Bplus)
      (_ : Fact ¬IsUnit (p : Bplus)) (_ : IsAdicComplete (Ideal.span {(p : Bplus)}) Bplus),
      Nontrivial Bplus ∧
      Function.Bijective (_root_.frobenius (uniformTilt p B) p) ∧
      Function.Surjective (fontaineThetaTilt p h) ∧
      (∀ x : plusSubring p h,
        fontaineThetaTilt p h (WittVector.teichmuller p x) = plusSharp p h x) ∧
      Function.Surjective (plusSharpModPRingHom p h) := by
  have hpn : Fact (IsTopologicallyNilpotent (p : ℂ_[p])) :=
    ⟨(isPseudoUniformizer_natCast_padicComplex p).isTopologicallyNilpotent⟩
  let h : IsRingOfIntegralElements (powerBoundedSubring ℂ_[p]) :=
    isRingOfIntegralElements_powerBoundedSubring ℂ_[p]
  have : IsIntegralPerfectoid p (powerBoundedSubring ℂ_[p]) := h.isIntegralPerfectoid
  have : Fact (¬IsUnit (p : powerBoundedSubring ℂ_[p])) :=
    ⟨IsIntegralPerfectoid.not_isUnit_natCast (p := p) (A := powerBoundedSubring ℂ_[p])⟩
  have hF : Function.Surjective
      (_root_.frobenius (powerBoundedSubring ℂ_[p] ⧸
        Ideal.span {(p : powerBoundedSubring ℂ_[p])}) p) := by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, c, hbc⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) a
    refine ⟨Ideal.Quotient.mk _ b, ?_⟩
    rw [frobenius_def, ← map_pow]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, hbc⟩)).symm
  refine ⟨ℂ_[p], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hpn, inferInstance,
    powerBoundedSubring ℂ_[p], h, inferInstance, inferInstance,
    inferInstance, uniformTilt_frobeniusBijective p ℂ_[p],
    surjective_fontaineThetaTilt_of_frobenius_surjective h hF,
    teichmullerTilt_fontaineTheta_lift h, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := sharpQuot_surjective (Ideal.span {(p : powerBoundedSubring ℂ_[p])})
    (Ideal.mem_span_singleton_self _) y
  exact ⟨x, by simpa [sharpQuot_apply] using hx⟩

/-- **Characteristic-`p` perfectoid non-vacuity witness**: instantiated over
`B = uniformTilt p ℂ_[p]` and `Bplus = plusSubring p (isRingOfIntegralElements_powerBoundedSubring
ℂ_[p])`, witnessing joint non-vacuity of `[CharP B p] [PerfectRing B p]` and Witt Frobenius
compatibility for `charPTiltEquivWittFrobeniusIso` and `charPPlusEquivWittIso`. -/
theorem exists_nontrivial_charP_perfect_uniformTilt_witt (p : ℕ) [hp : Fact p.Prime] :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (_ : IsUniform B) (_ : Fact (IsTopologicallyNilpotent (p : B)))
      (_ : CharP B p) (_ : PerfectRing B p) (_ : Nontrivial B)
      (Bplus : Subring B) (h : IsRingOfIntegralElements Bplus),
      Nontrivial Bplus ∧
      Function.Bijective (_root_.frobenius (uniformTilt p B) p) ∧
      (∀ w : WittVector p (uniformTilt p B),
        charPTiltEquivWittFrobeniusIso p B (WittVector.frobenius w) =
          WittVector.frobenius (charPTiltEquivWittFrobeniusIso p B w)) ∧
      (∀ w : WittVector p (plusSubring p h),
        charPPlusEquivWittIso p h (WittVector.frobenius w) =
          WittVector.frobenius (charPPlusEquivWittIso p h w)) := by
  have : IsUniform ℂ_[p] := IsPerfectoidTateRing.isUniform (p := p) (R := ℂ_[p])
  have : Fact (IsTopologicallyNilpotent (p : ℂ_[p])) :=
    ⟨(isPseudoUniformizer_natCast_padicComplex p).isTopologicallyNilpotent⟩
  have : IsTateRing (uniformTilt p ℂ_[p]) :=
    RingHom.isTateRing_uniformTilt (RingHom.id ℂ_[p]) continuous_id
  have hpt : IsPerfectoidTateRing p (uniformTilt p ℂ_[p]) :=
    RingHom.isPerfectoidTateRing_uniformTilt (RingHom.id ℂ_[p]) continuous_id
  have : IsUniform (uniformTilt p ℂ_[p]) := hpt.isUniform
  have : Fact (IsTopologicallyNilpotent (p : uniformTilt p ℂ_[p])) := by
    rw [CharP.cast_eq_zero (uniformTilt p ℂ_[p]) p]
    exact ⟨IsTopologicallyNilpotent.zero⟩
  let h0 : IsRingOfIntegralElements (powerBoundedSubring ℂ_[p]) :=
    isRingOfIntegralElements_powerBoundedSubring ℂ_[p]
  let Bplus : Subring (uniformTilt p ℂ_[p]) := plusSubring p h0
  have hBplus : IsRingOfIntegralElements Bplus := isRingOfIntegralElements_plusSubring h0
  exact ⟨uniformTilt p ℂ_[p], inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Bplus, hBplus, inferInstance,
    uniformTilt_frobeniusBijective p _,
    fun w ↦ charPTiltEquivWittFrobeniusIso_comm_frobenius w,
    fun w ↦ charPPlusEquivWittIso_comm_frobenius hBplus w⟩

/-- **Positive `p`-regular sharpness witness over `ℤ`**:
`WittVector.cuntzDeningerX.V p ℤ (WittVector.cuntzDeningerX.teich p ℤ 1) ≠ 0`. -/
theorem cuntzDeningerV_X_witness_int (p : ℕ) [hp : Fact p.Prime] :
    WittVector.cuntzDeningerX.V p ℤ (WittVector.cuntzDeningerX.teich p ℤ 1) ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : WittVector.cuntzDeningerX p ℤ ↦ (z : ℕ → ℤ) 1) h
  simp only [WittVector.cuntzDeningerX.coe_V, WittVector.cuntzDeningerV_succ,
    WittVector.cuntzDeningerX.coe_teich, WittVector.cuntzDeningerTeich_apply, one_pow, mul_one,
    ZeroMemClass.coe_zero, Pi.zero_apply, Nat.cast_eq_zero] at h1
  exact hp.out.ne_zero h1

/-- **Characteristic-`p` degeneration witness over `ZMod p`**:
`WittVector.cuntzDeningerX.V p (ZMod p) = 0`, whereas
`WittVector.verschiebung (WittVector.teichmuller p (1 : ZMod p)) ≠ 0`. -/
theorem cuntzDeningerV_X_vanish_zmod (p : ℕ) [hp : Fact p.Prime] :
    WittVector.cuntzDeningerX.V p (ZMod p) = 0 ∧
      WittVector.verschiebung (WittVector.teichmuller p (1 : ZMod p)) ≠ 0 := by
  refine ⟨cuntzDeningerX_V_eq_zero_of_charP, fun h ↦ ?_⟩
  have h1 := congrArg (fun w : WittVector p (ZMod p) ↦ w.coeff 1) h
  simp only [WittVector.verschiebung_coeff_succ, WittVector.teichmuller_coeff_zero,
    WittVector.zero_coeff] at h1
  exact one_ne_zero h1

end Witnesses

end RingTheory.UniformTiltWittInterop
