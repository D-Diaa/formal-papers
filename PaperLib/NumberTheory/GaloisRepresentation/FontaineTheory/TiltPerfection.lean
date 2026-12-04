/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.WittVector.Compare
public import TauCeti.RingTheory.Perfect.Basic
public import TauCeti.RingTheory.Teichmuller

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.SModEq.Pow
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Perfection, Integral Tilting, Compatible Root Systems, and Untilt Arithmetic

Under standard Lean axioms, this module develops the foundational arithmetic of characteristic-$p$
perfection, integral tilting $R^\flat = \mathrm{PreTilt}\,R\,p$, multiplicative untilting
$x \mapsto x^\sharp$, compatible $p$-power root systems in mixed-characteristic rings, $p$-adic
cyclotomic exponentiation with the Galois formula $g([\varepsilon]) = [\varepsilon]^{\chi(g)}$,
classical witnesses over $\mathbb{Z}_p$ and $\mathcal{O}_{\mathbb{C}_p}$, and sharpness
counterexamples when mod-$p$ Frobenius fails to be surjective:

1. **Perfection, reducedness of $R^\flat$, untilt arithmetic, and intrinsic addition**:
   unconditional reducedness and nontriviality of `PreTilt R p`, `untiltZeroHom`
   (`R^\flat \to*_0 R`), unit reflection `isUnit_untilt_iff`, intrinsic addition congruence
   $(x + y)^\sharp \equiv ((\varphi^{-n} x)^\sharp + (\varphi^{-n} y)^\sharp)^{p^n} \pmod{p^{n+1}}$,
   and Teichmüller series approximation of `WittVector.fontaineTheta`.
2. **Compatible $p$-power root systems, cyclotomic $\varepsilon$, and pseudo-uniformizer tilts**:
   `CompatibleRootSystem R p`, coordinate projections `rootCoord`, reduction `toPreTilt`,
   multiplicative equivalence `compatibleRootEquivPreTilt` ($R^\flat \simeq \varprojlim R$) on
   $p$-adically complete rings, cyclotomic tilts $\varepsilon$ with
   $[\varepsilon] - 1 \in \ker\theta$ and Fontaine's element
   $\xi_\zeta = \sum_{i < p} [\varphi^{-1}(\varepsilon)]^i \in \ker\theta$, and $p$-root tilts
   $p^\flat$ with $[p^\flat] - p \in \ker\theta$ and $(p^\flat)$-adic completeness of $R^\flat$.
3. **Functoriality of untilt and Galois cyclotomic law
   $g([\varepsilon]) = [\varepsilon]^{\chi(g)}$**:
   functorial maps `preTiltRingHom`, `wittPreTiltRingHom`, and `wittPreTiltGalEquiv`, naturality
   $(f^\flat(x))^\sharp = f(x^\sharp)$ and $\theta_S \circ W(f^\flat) = f \circ \theta_R$,
   $p$-adic integer exponentiation `cyclotomicPadicPow`, `epsPadicPow`, and
   `teichmullerEpsPadicPow`, and the equivariance identity
   `wittPreTiltGalEquiv_teichmuller_cyclotomic`.
4. **Classical witnesses**: over $R = \mathbb{Z}_p$,
   $(\mathbb{Z}_p)^\flat \simeq \mathbb{Z}/p\mathbb{Z}$, uniqueness of
   $W(\mathbb{Z}/p\mathbb{Z}) \to+* \mathbb{Z}_p$, bijectivity of
   $\theta_{\mathbb{Z}_p} : W((\mathbb{Z}_p)^\flat) \simeq+* \mathbb{Z}_p$, and triviality of
   cyclotomic towers in $\mathbb{Z}_p$; over $\mathcal{O}_{\mathbb{C}_p}$, unconditional existence
   of nontrivial cyclotomic ($\varepsilon \ne 1$) and $p$-root ($p^\flat \ne 0$) systems.
5. **Sharpness counterexamples**: non-surjectivity of mod-$p$ Frobenius, $\mathrm{coeff}_0$, and
   Fontaine's $\theta$ both in mixed characteristic on $\widehat{\mathbb{Z}_p[T]}_p$ (`TatePoly p`)
   and in characteristic $p$ on $(\mathbb{Z}/p\mathbb{Z})[T]/(T^p)$ (`TruncPolyModP p`).

## Main declarations

* `FontaineTheory.TiltPerfection.isReduced_preTilt`, `FontaineTheory.TiltPerfection.untiltZeroHom`,
  `FontaineTheory.TiltPerfection.isUnit_untilt_iff`,
  `FontaineTheory.TiltPerfection.untilt_add_sModEq_pow`,
  `FontaineTheory.TiltPerfection.fontaineTheta_sModEq_teichmuller_sum`.
* `FontaineTheory.TiltPerfection.CompatibleRootSystem`, `FontaineTheory.TiltPerfection.rootCoord`,
  `FontaineTheory.TiltPerfection.toPreTilt`,
  `FontaineTheory.TiltPerfection.compatibleRootEquivPreTilt`,
  `FontaineTheory.TiltPerfection.IsCyclotomicRootSystem`,
  `FontaineTheory.TiltPerfection.cyclotomicXi`,
  `FontaineTheory.TiltPerfection.cyclotomicXi_mem_ker_fontaineTheta`.
* `FontaineTheory.TiltPerfection.preTiltRingHom`,
  `FontaineTheory.TiltPerfection.wittPreTiltRingHom`,
  `FontaineTheory.TiltPerfection.wittPreTiltGalEquiv`,
  `FontaineTheory.TiltPerfection.untilt_preTiltRingHom`,
  `FontaineTheory.TiltPerfection.fontaineTheta_wittPreTiltRingHom`,
  `FontaineTheory.TiltPerfection.cyclotomicPadicPow`, `FontaineTheory.TiltPerfection.epsPadicPow`,
  `FontaineTheory.TiltPerfection.teichmullerEpsPadicPow`,
  `FontaineTheory.TiltPerfection.wittPreTiltGalEquiv_teichmuller_cyclotomic`.
* `FontaineTheory.TiltPerfection.preTiltPadicIntEquiv`,
  `FontaineTheory.TiltPerfection.subsingleton_wittZModToPadicInt`,
  `FontaineTheory.TiltPerfection.fontaineThetaPadicIntEquiv`,
  `FontaineTheory.TiltPerfection.exists_nontrivial_cyclotomic_padicComplexInt`,
  `FontaineTheory.TiltPerfection.exists_p_rootSystem_padicComplexInt`.
* `FontaineTheory.TiltPerfection.TatePoly`,
  `FontaineTheory.TiltPerfection.not_surjective_fontaineTheta_tatePoly`,
  `FontaineTheory.TiltPerfection.TruncPolyModP`,
  `FontaineTheory.TiltPerfection.not_surjective_fontaineTheta_truncPolyModP`.

## References

* J.-M. Fontaine, *Le corps des périodes $p$-adiques*, Astérisque 223 (1994), 59–111.
* O. Brinon and B. Conrad, *CMI Summer School Notes on $p$-Adic Hodge Theory* (2009).
* L. Berger, *An introduction to the theory of $p$-adic representations*, Astérisque 298 (2004),
  1–60.
-/

public section

universe u v

open Finset Ideal Polynomial

namespace PaperLib.FontaineTheory.TiltPerfection

/-! ### 1. Perfection structure, multiplicative untilt, and intrinsic addition -/

section PreTiltStructure

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]

/-- For any commutative ring `R` in which `p` is not a unit, the integral tilt `PreTilt R p` is
reduced, even when `ModP R p` contains nonzero nilpotent elements. -/
theorem isReduced_preTilt : IsReduced (PreTilt R p) :=
  TauCeti.isReduced_of_perfectRing (PreTilt R p) p

/-- For any commutative ring `R` in which `p` is not a unit, `PreTilt R p` is nontrivial. -/
theorem nontrivial_preTilt : Nontrivial (PreTilt R p) :=
  CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one

variable {R p}

/-- Coordinatewise extensionality on `PreTilt R p` phrased directly in terms of `PreTilt.coeff`. -/
theorem preTilt_ext {x y : PreTilt R p} (h : ∀ n : ℕ, PreTilt.coeff n x = PreTilt.coeff n y) :
    x = y := Perfection.ext h

/-- For every `x ∈ PreTilt R p` and all `m, n : ℕ`, `(x^{(m+n)})^(p^n) = x^{(m)}` in `ModP R p`. -/
theorem coeff_pow_p_pow_eq (x : PreTilt R p) (m n : ℕ) :
    (PreTilt.coeff (m + n) x) ^ (p ^ n) = PreTilt.coeff m x :=
  Perfection.coeffMonoidHom_pow_p_pow' x m n

/-- For every `x ∈ PreTilt R p` and `n : ℕ`, `(x^{(n)})^(p^n) = x^{(0)}` in `ModP R p`. -/
theorem coeff_pow_p_pow_zero (x : PreTilt R p) (n : ℕ) :
    (PreTilt.coeff n x) ^ (p ^ n) = PreTilt.coeff 0 x :=
  Perfection.coeffMonoidHom_pow_p_pow_self x n
end PreTiltStructure

section UntiltArithmetic
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The untilt of `0 : PreTilt R p` in any `p`-adically complete ring `R` is `0`. -/
theorem untilt_zero : (0 : PreTilt R p).untilt = 0 := Perfection.teichmuller_zero

variable (R p) in
/-- Multiplicative untilt packaged as a `MonoidWithZeroHom` `PreTilt R p →*₀ R`. -/
@[expose] noncomputable def untiltZeroHom : PreTilt R p →*₀ R where
  toFun x := x.untilt
  map_zero' := untilt_zero
  map_one' := map_one PreTilt.untilt
  map_mul' := map_mul PreTilt.untilt

/-- Applying `untiltZeroHom R p` computes `PreTilt.untilt`. -/
@[simp]
theorem untiltZeroHom_apply (x : PreTilt R p) : untiltZeroHom R p x = x.untilt := rfl

variable (R p) in
/-- Group homomorphism `(PreTilt R p)ˣ →* Rˣ` induced on units by `PreTilt.untilt`. -/
@[expose] noncomputable def untiltUnits : (PreTilt R p)ˣ →* Rˣ := Units.map PreTilt.untilt

/-- Underlying value in `R` of `untiltUnits R p u`. -/
@[simp]
theorem val_untiltUnits (u : (PreTilt R p)ˣ) :
    ((untiltUnits R p u : Rˣ) : R) = (u : PreTilt R p).untilt := rfl

/-- An element `x : PreTilt R p` has a unit untilt `x.untilt` in `R` if and only if `x` is itself a
unit in `PreTilt R p`. -/
theorem isUnit_untilt_iff {x : PreTilt R p} : IsUnit x.untilt ↔ IsUnit x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.map PreTilt.untilt⟩
  have hx0 : IsUnit (PreTilt.coeff 0 x) := by
    rw [← PreTilt.mk_untilt_eq_coeff_zero]
    exact hx.map (Ideal.Quotient.mk (Ideal.span {(p : R)}))
  have hunit : ∀ n : ℕ, IsUnit (PreTilt.coeff n x) := fun n ↦
    (isUnit_pow_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
      (coeff_pow_p_pow_zero x n ▸ hx0)
  let y : PreTilt R p :=
    ⟨fun n ↦ ↑(hunit n).unit⁻¹, fun n ↦ (hunit n).mul_right_inj.mp <| by
      rw [← PreTilt.coeff_pow_p x n, ← mul_pow, (hunit (n + 1)).mul_val_inv, one_pow,
        PreTilt.coeff_pow_p, (hunit n).mul_val_inv]⟩
  exact isUnit_iff_exists_inv.mpr ⟨y, preTilt_ext fun n ↦ (hunit n).mul_val_inv⟩

/-- Untilt commutes with `p^n`-th powers: `(x ^ (p ^ n)).untilt = (x.untilt) ^ (p ^ n)`. -/
theorem untilt_pow_p_pow (x : PreTilt R p) (n : ℕ) :
    (x ^ (p ^ n)).untilt = (x.untilt) ^ (p ^ n) :=
  map_pow PreTilt.untilt x (p ^ n)

/-- Untilt intertwines `frobeniusEquiv` on `PreTilt R p` with raising to the `p`-th power in `R`. -/
theorem untilt_frobeniusEquiv (x : PreTilt R p) :
    (frobeniusEquiv (PreTilt R p) p x).untilt = (x.untilt) ^ p :=
  map_pow PreTilt.untilt x p

/-- Iterated Frobenius on `PreTilt R p` maps under `untilt` to `p^n`-th powers in `R`. -/
theorem untilt_iterate_frobeniusEquiv (x : PreTilt R p) (n : ℕ) :
    (((frobeniusEquiv (PreTilt R p) p : PreTilt R p →+* PreTilt R p)^[n]) x).untilt =
      (x.untilt) ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((frobeniusEquiv (PreTilt R p) p)
      (((frobeniusEquiv (PreTilt R p) p : PreTilt R p →+* PreTilt R p)^[n]) x)).untilt = _
    rw [untilt_frobeniusEquiv, ih, ← pow_mul, ← pow_succ]

/-- Reducing the untilt of `(frobeniusEquiv _ p).symm^[n] x` modulo `p` recovers
`PreTilt.coeff n x`. -/
theorem mk_untilt_iterate_frobeniusEquiv_symm (x : PreTilt R p) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(p : R)})
      ((((frobeniusEquiv (PreTilt R p) p).symm^[n]) x).untilt) = PreTilt.coeff n x := by
  rw [PreTilt.mk_untilt_eq_coeff_zero, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]

/-- If `y ∈ R` lifts `PreTilt.coeff n x`, then `x.untilt ≡ y ^ (p ^ n) [SMOD (p)^(n+1)]`. -/
theorem untilt_sModEq_pow {x : PreTilt R p} {y : R} {n : ℕ}
    (hy : Ideal.Quotient.mk (Ideal.span {(p : R)}) y = PreTilt.coeff n x) :
    x.untilt ≡ y ^ (p ^ n) [SMOD (Ideal.span {(p : R)}) ^ (n + 1)] :=
  Perfection.teichmuller_sModEq hy

/-- Intrinsic `p`-adic addition congruence reconstructing `(x + y).untilt` modulo `p^(n+1)` as the
`p^n`-th power of the sum of untilts of `p^n`-th roots. -/
theorem untilt_add_sModEq_pow (x y : PreTilt R p) (n : ℕ) :
    (x + y).untilt ≡
      ((((frobeniusEquiv (PreTilt R p) p).symm^[n]) x).untilt +
        (((frobeniusEquiv (PreTilt R p) p).symm^[n]) y).untilt) ^ (p ^ n)
      [SMOD (Ideal.span {(p : R)}) ^ (n + 1)] := by
  refine untilt_sModEq_pow ?_
  rw [map_add, mk_untilt_iterate_frobeniusEquiv_symm, mk_untilt_iterate_frobeniusEquiv_symm,
    map_add]

/-- Modulo `p`, the untilt map is additive: `(x + y)^\sharp ≡ x^\sharp + y^\sharp (mod p)`. -/
theorem mk_untilt_add (x y : PreTilt R p) :
    Ideal.Quotient.mk (Ideal.span {(p : R)}) ((x + y).untilt) =
      Ideal.Quotient.mk (Ideal.span {(p : R)}) (x.untilt + y.untilt) := by
  rw [PreTilt.mk_untilt_eq_coeff_zero, map_add, map_add, PreTilt.mk_untilt_eq_coeff_zero,
    PreTilt.mk_untilt_eq_coeff_zero]

/-- Teichmüller series approximation of Fontaine's period homomorphism `θ_R`: modulo `p^(n+1)`,
`θ_R(w)` agrees with `∑_{i ≤ n} ((φ^{-i}(w_i)).untilt) * p^i`. -/
theorem fontaineTheta_sModEq_teichmuller_sum (w : WittVector p (PreTilt R p)) (n : ℕ) :
    WittVector.fontaineTheta R p w ≡
      ∑ i ∈ Finset.Iic n,
        ((((frobeniusEquiv (PreTilt R p) p).symm ^ i) (w.coeff i)).untilt) * (p : R) ^ i
      [SMOD (Ideal.span {(p : R)}) ^ (n + 1)] := by
  obtain ⟨c, hc⟩ := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff w n
  have hmap := congrArg (WittVector.fontaineTheta R p) hc
  simp only [map_sub, map_sum, map_mul, map_pow, map_natCast,
    WittVector.fontaineTheta_teichmuller] at hmap
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨WittVector.fontaineTheta R p c, hmap⟩

end UntiltArithmetic

/-! ### 2. Compatible `p`-power root systems, cyclotomic `ε`, and pseudo-uniformizer tilts -/

/-- The commutative monoid of compatible `p`-power root systems `(r_n)_{n ∈ ℕ}` in `R` satisfying
`r_{n+1}^p = r_n` for all `n : ℕ`. -/
abbrev CompatibleRootSystem (R : Type u) [Pow R ℕ] (p : ℕ) : Type u := Perfection R p

section CompatibleRoots
variable {R : Type u}

/-- Evaluation monoid homomorphism extracting `r_n` of a compatible `p`-power root system in `R`. -/
@[expose] def rootCoord [CommMonoid R] (p : ℕ) (n : ℕ) : CompatibleRootSystem R p →* R :=
  Perfection.coeffMonoidHom R p n

/-- Coordinate evaluation on an explicitly constructed compatible `p`-power root sequence. -/
@[simp]
theorem rootCoord_mk [CommMonoid R] {p : ℕ} (f : ℕ → R) (hf : ∀ n, f (n + 1) ^ p = f n) (n : ℕ) :
    rootCoord p n ⟨f, hf⟩ = f n := rfl

/-- Compatibility relation `(r_{n+1})^p = r_n` for `rootCoord`. -/
@[simp]
theorem rootCoord_succ_pow [CommMonoid R] {p : ℕ} (r : CompatibleRootSystem R p) (n : ℕ) :
    (rootCoord p (n + 1) r) ^ p = rootCoord p n r := r.2 n

/-- Iterated compatibility relation `(r_{m+n})^(p^n) = r_m` for `rootCoord`. -/
theorem rootCoord_add_pow [CommMonoid R] {p : ℕ} (r : CompatibleRootSystem R p) (m n : ℕ) :
    (rootCoord p (m + n) r) ^ (p ^ n) = rootCoord p m r :=
  Perfection.coeffMonoidHom_pow_p_pow' r m n

/-- Raising the `n`-th coordinate of a compatible root system to `p^n` yields `r_0`. -/
theorem rootCoord_pow_p_pow_zero [CommMonoid R] {p : ℕ} (r : CompatibleRootSystem R p) (n : ℕ) :
    (rootCoord p n r) ^ (p ^ n) = rootCoord p 0 r :=
  Perfection.coeffMonoidHom_pow_p_pow_self r n

/-- Canonical multiplicative map sending a compatible `p`-power root system `(r_n)_{n ∈ ℕ}` in `R`
to its coordinatewise mod-`p` reduction in `PreTilt R p`. -/
@[expose] def toPreTilt [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)] :
    CompatibleRootSystem R p →* PreTilt R p :=
  Perfection.mapMonoidHom p
    ((Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →+* ModP R p) : R →* ModP R p)

/-- The `n`-th coordinate of `toPreTilt p r` in `ModP R p` is `r_n mod p`. -/
@[simp]
theorem coeff_toPreTilt [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
    (r : CompatibleRootSystem R p) (n : ℕ) :
    PreTilt.coeff n (toPreTilt p r) = Ideal.Quotient.mk (Ideal.span {(p : R)}) (rootCoord p n r) :=
  (PreTilt.coeff_def n _).trans
    (Perfection.coeff_mapMonoidHom
      ((Ideal.Quotient.mk (Ideal.span {(p : R)}) : R →+* ModP R p) : R →* ModP R p) n r)

section Complete
variable [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- Untilt of the tilt associated to a compatible `p`-power root system recovers `r_0`. -/
@[simp]
theorem untilt_toPreTilt (r : CompatibleRootSystem R p) :
    (toPreTilt p r).untilt = rootCoord p 0 r :=
  Perfection.teichmuller_spec fun n ↦
    ⟨rootCoord p n r, (coeff_toPreTilt r n).symm.trans (PreTilt.coeff_def n _), by
      rw [rootCoord_pow_p_pow_zero]⟩

/-- Untilt of the `n`-fold inverse Frobenius of `toPreTilt p r` recovers `r_n`. -/
theorem untilt_iterate_frobeniusEquiv_symm_toPreTilt (r : CompatibleRootSystem R p) (n : ℕ) :
    ((((frobeniusEquiv (PreTilt R p) p).symm^[n]) (toPreTilt p r)).untilt) = rootCoord p n r := by
  refine Perfection.teichmuller_spec fun k ↦ ⟨rootCoord p (k + n) r, ?_, ?_⟩
  · rw [← PreTilt.coeff_def, PreTilt.coeff_iterate_frobeniusEquiv_symm, coeff_toPreTilt]
  · rw [add_comm k n, rootCoord_add_pow]

variable (R p) in
/-- Multiplicative isomorphism `CompatibleRootSystem R p ≃* PreTilt R p` between compatible
`p`-power root sequences in a `p`-adically complete ring `R` and elements of `PreTilt R p`. -/
@[expose]
noncomputable def compatibleRootEquivPreTilt : CompatibleRootSystem R p ≃* PreTilt R p where
  toFun := toPreTilt p
  invFun x :=
    (⟨fun n ↦ (((frobeniusEquiv (PreTilt R p) p).symm^[n]) x).untilt, fun n ↦ by
      rw [← map_pow PreTilt.untilt, Function.iterate_succ_apply']
      exact congrArg PreTilt.untilt ((frobeniusEquiv (PreTilt R p) p).apply_symm_apply _)⟩ :
      CompatibleRootSystem R p)
  left_inv r := Perfection.extMonoid fun n ↦ untilt_iterate_frobeniusEquiv_symm_toPreTilt r n
  right_inv x := preTilt_ext fun n ↦
    (coeff_toPreTilt _ n).trans (mk_untilt_iterate_frobeniusEquiv_symm x n)
  map_mul' := map_mul (toPreTilt p)

/-- The forward map of `compatibleRootEquivPreTilt R p` is `toPreTilt p`. -/
@[simp]
theorem compatibleRootEquivPreTilt_apply (r : CompatibleRootSystem R p) :
    compatibleRootEquivPreTilt R p r = toPreTilt p r := rfl

/-- Fontaine's period map `θ_R` carries the Teichmüller lift `[toPreTilt p r]` to `r_0`. -/
theorem fontaineTheta_teichmuller_toPreTilt (r : CompatibleRootSystem R p) :
    WittVector.fontaineTheta R p (WittVector.teichmuller p (toPreTilt p r)) = rootCoord p 0 r := by
  rw [WittVector.fontaineTheta_teichmuller, untilt_toPreTilt]

/-- The `n`-th coordinate of `(compatibleRootEquivPreTilt R p).symm x` in `R` equals the untilt of
`(frobeniusEquiv (PreTilt R p) p).symm^[n] x`. -/
theorem rootCoord_compatibleRootEquivPreTilt_symm (x : PreTilt R p) (n : ℕ) :
    rootCoord p n ((compatibleRootEquivPreTilt R p).symm x) =
      ((((frobeniusEquiv (PreTilt R p) p).symm^[n]) x).untilt) := rfl

/-- Over a `p`-adically complete ring `R`, `toPreTilt p` is injective. -/
theorem toPreTilt_injective : Function.Injective (toPreTilt (R := R) p) :=
  (compatibleRootEquivPreTilt R p).injective

/-- Over a `p`-adically complete ring `R`, `toPreTilt p r = 1` if and only if `r = 1`. -/
theorem toPreTilt_eq_one_iff {r : CompatibleRootSystem R p} : toPreTilt p r = 1 ↔ r = 1 :=
  map_eq_one_iff (toPreTilt p) toPreTilt_injective
end Complete
end CompatibleRoots

section CyclotomicAndPseudoUniformizer
variable {R : Type u}

/-- A compatible `p`-power root system `ζ = (ζ_n)_{n ∈ ℕ}` is cyclotomic if `ζ_0 = 1`. -/
@[expose] def IsCyclotomicRootSystem [CommMonoid R] (p : ℕ) (ζ : CompatibleRootSystem R p) : Prop :=
  rootCoord p 0 ζ = 1

/-- Definitional unfolding of `IsCyclotomicRootSystem`. -/
@[simp]
theorem isCyclotomicRootSystem_iff [CommMonoid R] {p : ℕ} {ζ : CompatibleRootSystem R p} :
    IsCyclotomicRootSystem p ζ ↔ rootCoord p 0 ζ = 1 := Iff.rfl

/-- Every coordinate `ζ_n` of a cyclotomic `p`-power root system satisfies `ζ_n^(p^n) = 1`. -/
theorem rootCoord_pow_p_pow_eq_one [CommMonoid R] {p : ℕ} {ζ : CompatibleRootSystem R p}
    (hζ : IsCyclotomicRootSystem p ζ) (n : ℕ) :
    (rootCoord p n ζ) ^ (p ^ n) = 1 := by
  rw [rootCoord_pow_p_pow_zero, hζ]

variable [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]

variable (p) in
/-- Fontaine's cyclotomic Witt element `ξ_ζ = ∑_{i < p} [φ⁻¹(ε)]^i ∈ W(R♭)` associated to a
compatible `p`-power root system `ζ` with tilt `ε = toPreTilt p ζ`. -/
@[expose]
noncomputable def cyclotomicXi (ζ : CompatibleRootSystem R p) : WittVector p (PreTilt R p) :=
  ∑ i ∈ Finset.range p,
    WittVector.teichmuller p ((frobeniusEquiv (PreTilt R p) p).symm (toPreTilt p ζ)) ^ i

/-- Without completeness hypotheses on `R`, `toPreTilt p ζ ≠ 1` if and only if `p` fails to divide
`ζ_n - 1` for some `n : ℕ`. -/
theorem toPreTilt_ne_one_iff_exists_not_dvd (ζ : CompatibleRootSystem R p) :
    toPreTilt p ζ ≠ 1 ↔ ∃ n : ℕ, ¬((p : R) ∣ rootCoord p n ζ - 1) := by
  constructor
  · intro hne
    by_contra! hdvd
    apply hne
    refine preTilt_ext fun n ↦ ?_
    rw [coeff_toPreTilt, map_one, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : R)})),
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hdvd n
  · rintro ⟨n, hndvd⟩ heq
    apply hndvd
    have hc := congrArg (PreTilt.coeff n) heq
    rw [coeff_toPreTilt, map_one, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : R)})),
      Ideal.Quotient.eq, Ideal.mem_span_singleton] at hc
    exact hc

/-- Algebraic factorization `ξ_ζ * ([φ⁻¹(ε)] - 1) = [ε] - 1` in `W(R♭)`. -/
theorem cyclotomicXi_mul_sub_one (ζ : CompatibleRootSystem R p) :
    cyclotomicXi p ζ *
        (WittVector.teichmuller p ((frobeniusEquiv (PreTilt R p) p).symm (toPreTilt p ζ)) - 1) =
      WittVector.teichmuller p (toPreTilt p ζ) - 1 := by
  unfold cyclotomicXi
  rw [geom_sum_mul, ← map_pow]
  have hp : ((frobeniusEquiv (PreTilt R p) p).symm (toPreTilt p ζ)) ^ p = toPreTilt p ζ :=
    (frobeniusEquiv (PreTilt R p) p).apply_symm_apply (toPreTilt p ζ)
  rw [hp]

/-- If `w = (ϖ_n)_{n ∈ ℕ}` satisfies `ϖ_0 = p`, then `(toPreTilt p w)^{(0)} = 0` in `ModP R p`. -/
theorem coeff_zero_toPreTilt_of_rootCoord_zero_eq_p {w : CompatibleRootSystem R p}
    (hw : rootCoord p 0 w = (p : R)) :
    PreTilt.coeff 0 (toPreTilt p w) = 0 := by
  rw [coeff_toPreTilt, hw, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self (p : R)

private theorem coeff_pow_eq_zero_of_ge {t : PreTilt R p} (ht : PreTilt.coeff 0 t = 0)
    {k j : ℕ} (hkj : p ^ k ≤ j) : PreTilt.coeff k (t ^ j) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  rw [pow_add, map_mul, map_pow, coeff_pow_p_pow_zero t k, ht, zero_mul]

private def preTiltTsumAux {t : PreTilt R p} (ht : PreTilt.coeff 0 t = 0)
    (c : ℕ → PreTilt R p) : PreTilt R p :=
  ⟨fun k ↦ ∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c j), fun k ↦ by
    have h1 : (∑ j ∈ range (p ^ (k + 1)), PreTilt.coeff (k + 1) (t ^ j * c j)) ^ p =
        ∑ j ∈ range (p ^ (k + 1)), PreTilt.coeff k (t ^ j * c j) := by
      rw [← frobenius_def, map_sum]
      exact sum_congr rfl fun j _ ↦ by rw [frobenius_def, PreTilt.coeff_pow_p]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ k))
    have hzero : ∑ x ∈ range m, PreTilt.coeff k (t ^ (p ^ k + x) * c (p ^ k + x)) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [map_mul, coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _), zero_mul]
    rw [h1, hm, sum_range_add, hzero, add_zero]⟩

private theorem preTiltTsumAux_split {t : PreTilt R p} (ht : PreTilt.coeff 0 t = 0)
    (c : ℕ → PreTilt R p) (n : ℕ) :
    preTiltTsumAux ht c =
      ∑ j ∈ range n, t ^ j * c j + t ^ n * preTiltTsumAux ht (fun j ↦ c (n + j)) := by
  refine preTilt_ext fun k ↦ ?_
  change (∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c j)) =
    PreTilt.coeff k (∑ j ∈ range n, t ^ j * c j + t ^ n * preTiltTsumAux ht (fun j ↦ c (n + j)))
  rw [map_add, map_sum, map_mul]
  change (∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c j)) =
    (∑ j ∈ range n, PreTilt.coeff k (t ^ j * c j)) +
      PreTilt.coeff k (t ^ n) * ∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c (n + j))
  rcases le_or_gt (p ^ k) n with hkn | hnk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h1 : ∑ x ∈ range d, PreTilt.coeff k (t ^ (p ^ k + x) * c (p ^ k + x)) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [map_mul, coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _), zero_mul]
    have h2 : PreTilt.coeff k (t ^ (p ^ k + d)) = 0 :=
      coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _)
    rw [sum_range_add, h1, h2, add_zero, zero_mul, add_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnk.le
    have hp : p ^ k = d + n := by omega
    conv_lhs => rw [hd, sum_range_add]
    congr 1
    have hzero : ∑ x ∈ range n,
        PreTilt.coeff k (t ^ n) * PreTilt.coeff k (t ^ (d + x) * c (n + (d + x))) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [← map_mul, ← mul_assoc, ← pow_add, map_mul,
          coeff_pow_eq_zero_of_ge ht (by omega : p ^ k ≤ n + (d + x)), zero_mul]
    rw [mul_sum, hp, sum_range_add, hzero, add_zero]
    exact sum_congr rfl fun j _ ↦ by rw [← map_mul, ← mul_assoc, ← pow_add]

/-- If `w = (ϖ_n)_{n ∈ ℕ}` satisfies `ϖ_0 = p`, then `PreTilt R p` is `(toPreTilt p w)`-adically
complete and separated. -/
theorem isAdicComplete_span_toPreTilt_of_rootCoord_zero_eq_p {w : CompatibleRootSystem R p}
    (hw : rootCoord p 0 w = (p : R)) :
    IsAdicComplete (Ideal.span {toPreTilt p w}) (PreTilt R p) := by
  have ht := coeff_zero_toPreTilt_of_rootCoord_zero_eq_p hw
  refine { haus' := fun x hx ↦ preTilt_ext fun k ↦ ?_, prec' := fun f hf ↦ ?_ }
  · have hk := hx (p ^ k)
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hk
    rcases hk with ⟨c, rfl⟩
    rw [map_zero, map_mul, coeff_pow_eq_zero_of_ge ht le_rfl, zero_mul]
  · classical
    have hd : ∀ n : ℕ, ∃ c : PreTilt R p, (toPreTilt p w) ^ n * c = f (n + 1) - f n := fun n ↦ by
      have h := SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm
      rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
      exact h.imp fun _ hc ↦ hc.symm
    choose c hc using hd
    refine ⟨f 0 + preTiltTsumAux ht c, fun n ↦ ?_⟩
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, preTiltTsumAux_split ht c n]
    have htel : ∑ j ∈ range n, (toPreTilt p w) ^ j * c j = f n - f 0 := by
      simp only [hc]
      exact sum_range_sub f n
    exact ⟨-(preTiltTsumAux ht fun j ↦ c (n + j)), by linear_combination -htel⟩

section CompleteCyclotomic

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- For a cyclotomic `p`-power root system `ζ`, the untilt of `ε = toPreTilt p ζ` equals `1`. -/
theorem untilt_of_isCyclotomicRootSystem {ζ : CompatibleRootSystem R p}
    (hζ : IsCyclotomicRootSystem p ζ) :
    (toPreTilt p ζ).untilt = 1 := by
  rw [untilt_toPreTilt ζ, hζ]

/-- For a cyclotomic `p`-power root system `ζ`, `[ε] - 1` lies in `ker(θ_R)`. -/
theorem teichmuller_sub_one_mem_ker_fontaineTheta {ζ : CompatibleRootSystem R p}
    (hζ : IsCyclotomicRootSystem p ζ) :
    WittVector.teichmuller p (toPreTilt p ζ) - 1 ∈
      RingHom.ker (WittVector.fontaineTheta R p) := by
  rw [RingHom.mem_ker, map_sub, map_one, fontaineTheta_teichmuller_toPreTilt ζ, hζ, sub_self]

/-- Over a `p`-adically complete ring `R`, `toPreTilt p ζ ≠ 1` if and only if `ζ_n ≠ 1` for some
`n : ℕ`. -/
theorem toPreTilt_ne_one_iff_exists_ne_one (ζ : CompatibleRootSystem R p) :
    toPreTilt p ζ ≠ 1 ↔ ∃ n : ℕ, rootCoord p n ζ ≠ 1 := by
  rw [ne_eq, toPreTilt_eq_one_iff]
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra! hall
    exact hne (Perfection.extMonoid fun n ↦ hall n)
  · rintro ⟨n, hn⟩ rfl
    exact hn rfl

/-- Over a `p`-adically complete ring `R`, if `ζ_1 ≠ 1`, then `ε = toPreTilt p ζ ≠ 1`. -/
theorem toPreTilt_ne_one_of_rootCoord_one_ne_one {ζ : CompatibleRootSystem R p}
    (h1 : rootCoord p 1 ζ ≠ 1) :
    toPreTilt p ζ ≠ 1 :=
  (toPreTilt_ne_one_iff_exists_ne_one ζ).mpr ⟨1, h1⟩

/-- Evaluation of Fontaine's `θ_R` on `cyclotomicXi p ζ` yields `∑_{i < p} ζ_1^i`. -/
theorem fontaineTheta_cyclotomicXi (ζ : CompatibleRootSystem R p) :
    WittVector.fontaineTheta R p (cyclotomicXi p ζ) =
      ∑ i ∈ Finset.range p, (rootCoord p 1 ζ) ^ i := by
  unfold cyclotomicXi
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, WittVector.fontaineTheta_teichmuller]
  have h1 := untilt_iterate_frobeniusEquiv_symm_toPreTilt ζ 1
  simpa only [Function.iterate_one] using congrArg (· ^ i) h1

/-- Over an integral domain `R` that is `p`-adically complete, if `ζ` is cyclotomic and `ζ_1 ≠ 1`,
then `cyclotomicXi p ζ ∈ ker(θ_R)`. -/
theorem cyclotomicXi_mem_ker_fontaineTheta [IsDomain R] {ζ : CompatibleRootSystem R p}
    (hζ : IsCyclotomicRootSystem p ζ) (h1 : rootCoord p 1 ζ ≠ 1) :
    cyclotomicXi p ζ ∈ RingHom.ker (WittVector.fontaineTheta R p) := by
  rw [RingHom.mem_ker, fontaineTheta_cyclotomicXi]
  have hmul : (∑ i ∈ Finset.range p, (rootCoord p 1 ζ) ^ i) * (rootCoord p 1 ζ - 1) = 0 := by
    rw [geom_sum_mul, rootCoord_succ_pow, hζ, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)

/-- If `w = (ϖ_n)_{n ∈ ℕ}` satisfies `ϖ_0 = p`, then `[toPreTilt p w] - p ∈ ker(θ_R)`. -/
theorem teichmuller_sub_p_mem_ker_fontaineTheta {w : CompatibleRootSystem R p}
    (hw : rootCoord p 0 w = (p : R)) :
    WittVector.teichmuller p (toPreTilt p w) - (p : WittVector p (PreTilt R p)) ∈
      RingHom.ker (WittVector.fontaineTheta R p) := by
  rw [RingHom.mem_ker, map_sub, fontaineTheta_teichmuller_toPreTilt w, map_natCast, hw, sub_self]

/-- Over a `p`-adically complete ring `R` with `(p : R) ≠ 0`, any compatible `p`-power root system
`w` of `p` has nonzero tilt `toPreTilt p w ≠ 0`. -/
theorem toPreTilt_ne_zero_of_rootCoord_zero_eq_p {w : CompatibleRootSystem R p}
    (hw : rootCoord p 0 w = (p : R)) (hp0 : (p : R) ≠ 0) :
    toPreTilt p w ≠ 0 := by
  intro h0
  have hu := congrArg PreTilt.untilt h0
  rw [untilt_toPreTilt w, hw, untilt_zero] at hu
  exact hp0 hu

end CompleteCyclotomic

end CyclotomicAndPseudoUniformizer

/-! ### 3. Functoriality of untilt and Galois cyclotomic law `g([ε]) = [ε]^χ(g)` -/

section FunctorialityAndCyclotomicGalois
variable (p : ℕ) [Fact p.Prime]

section RingHomFunctoriality
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]

/-- Functorial ring homomorphism `PreTilt R p →+* PreTilt S p` induced by `f : R →+* S`. -/
@[expose] def preTiltRingHom (f : R →+* S) : PreTilt R p →+* PreTilt S p :=
  Perfection.map p (Ideal.quotientMap (Ideal.span {(p : S)}) f
    (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <|
      Ideal.mem_span_singleton.mpr ⟨1, by simp⟩))

/-- Coordinate evaluation of `preTiltRingHom p f` on residue classes modulo `p`. -/
theorem coeff_preTiltRingHom_mk (f : R →+* S) (n : ℕ) {x : PreTilt R p} {r : R}
    (hr : PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {(p : R)}) r) :
    PreTilt.coeff n (preTiltRingHom p f x) = Ideal.Quotient.mk (Ideal.span {(p : S)}) (f r) := by
  have hmap : PreTilt.coeff n (preTiltRingHom p f x) =
      Ideal.quotientMap (Ideal.span {(p : S)}) f
        (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <|
          Ideal.mem_span_singleton.mpr ⟨1, by simp⟩) (PreTilt.coeff n x) :=
    (PreTilt.coeff_def n _).trans (Perfection.coeff_map p _ x n)
  rw [hmap, hr, Ideal.quotientMap_mk]

/-- Functorial Witt-vector ring homomorphism `W(R♭) →+* W(S♭)` induced by `f : R →+* S`. -/
@[expose] noncomputable def wittPreTiltRingHom (f : R →+* S) :
    WittVector p (PreTilt R p) →+* WittVector p (PreTilt S p) := WittVector.map (preTiltRingHom p f)

/-- Naturality `(f♭(x))^\sharp = f(x^\sharp)` of `PreTilt.untilt` along any ring homomorphism
between `p`-adically complete rings. -/
theorem untilt_preTiltRingHom [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsAdicComplete (Ideal.span {(p : S)}) S] (f : R →+* S) (x : PreTilt R p) :
    (preTiltRingHom p f x).untilt = f (x.untilt) := by
  refine Perfection.teichmuller_spec fun n ↦ ?_
  let z : R := (PreTilt.coeff n x).out
  refine ⟨f z, (coeff_preTiltRingHom_mk p f n (Ideal.Quotient.mk_out _).symm).symm, ?_⟩
  have hR := (untilt_sModEq_pow (Ideal.Quotient.mk_out (PreTilt.coeff n x))).symm
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hR ⊢
  rcases hR with ⟨c, hc⟩
  exact ⟨f c, by simpa only [map_sub, map_pow, map_mul, map_natCast] using congrArg f hc⟩

/-- Naturality `θ_S (W(f♭)(w)) = f (θ_R w)` of Fontaine's period homomorphism. -/
theorem fontaineTheta_wittPreTiltRingHom [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsAdicComplete (Ideal.span {(p : S)}) S] (f : R →+* S) (w : WittVector p (PreTilt R p)) :
    WittVector.fontaineTheta S p (wittPreTiltRingHom p f w) =
      f (WittVector.fontaineTheta R p w) := by
  refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : S)})).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.idealQuotientMk]
  let φ₁ : WittVector p (PreTilt R p) →+* S ⧸ Ideal.span {(p : S)} ^ n :=
    (Ideal.Quotient.mk _).comp ((WittVector.fontaineTheta S p).comp (wittPreTiltRingHom p f))
  let φ₂ : WittVector p (PreTilt R p) →+* S ⧸ Ideal.span {(p : S)} ^ n :=
    (Ideal.Quotient.mk _).comp (f.comp (WittVector.fontaineTheta R p))
  have hnilp : IsNilpotent (p : S ⧸ Ideal.span {(p : S)} ^ n) :=
    ⟨n, by
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (p : S)) n⟩
  have heq : φ₁ = φ₂ := WittVector.eq_of_apply_teichmuller_eq φ₁ φ₂ hnilp fun x ↦ by
    simp only [φ₁, φ₂, RingHom.comp_apply, wittPreTiltRingHom, WittVector.map_teichmuller,
      WittVector.fontaineTheta_teichmuller, untilt_preTiltRingHom]
  exact RingHom.congr_fun heq w

/-- Compatibility of `preTiltRingHom` with `toPreTilt` on compatible root systems. -/
theorem preTiltRingHom_toPreTilt (f : R →+* S) (r : CompatibleRootSystem R p) :
    preTiltRingHom p f (toPreTilt p r) =
      toPreTilt p (Perfection.mapMonoidHom p f.toMonoidHom r) := by
  refine preTilt_ext fun n ↦ ?_
  rw [coeff_preTiltRingHom_mk p f n (coeff_toPreTilt r n), coeff_toPreTilt, rootCoord, rootCoord,
    Perfection.coeffMonoidHom_mapMonoidHom]
  rfl
end RingHomFunctoriality

/-- Ring automorphism of `W(R♭)` induced by `g : G` acting on `R` by ring automorphisms. -/
@[expose] noncomputable def wittPreTiltGalEquiv (G : Type*) (R : Type u)
    [Group G] [CommRing R] [Fact ¬IsUnit (p : R)] [MulSemiringAction G R] (g : G) :
    WittVector p (PreTilt R p) ≃+* WittVector p (PreTilt R p) :=
  RingEquiv.ofRingHom
    (wittPreTiltRingHom p (MulSemiringAction.toRingHom G R g))
    (wittPreTiltRingHom p (MulSemiringAction.toRingHom G R g⁻¹))
    (RingHom.ext fun w ↦ WittVector.ext fun n ↦ preTilt_ext fun k ↦ by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff k (w.coeff n))
      simp only [RingHom.comp_apply, RingHom.id_apply, wittPreTiltRingHom, WittVector.map_coeff]
      rw [coeff_preTiltRingHom_mk p _ k (coeff_preTiltRingHom_mk p _ k hr.symm)]
      simp [← hr])
    (RingHom.ext fun w ↦ WittVector.ext fun n ↦ preTilt_ext fun k ↦ by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff k (w.coeff n))
      simp only [RingHom.comp_apply, RingHom.id_apply, wittPreTiltRingHom, WittVector.map_coeff]
      rw [coeff_preTiltRingHom_mk p _ k (coeff_preTiltRingHom_mk p _ k hr.symm)]
      simp [← hr])

/-- Galois equivariance `(g • x).untilt = g • (x.untilt)` on `PreTilt R p`. -/
theorem untilt_galois_smul {G : Type*} {R : Type u} [Group G] [CommRing R]
    [Fact ¬IsUnit (p : R)] [MulSemiringAction G R] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (g : G) (x : PreTilt R p) :
    (preTiltRingHom p (MulSemiringAction.toRingHom G R g) x).untilt = g • x.untilt :=
  untilt_preTiltRingHom p (MulSemiringAction.toRingHom G R g) x

/-- Galois equivariance `θ_R (g • w) = g • θ_R(w)` on `W(R♭)`. -/
theorem fontaineTheta_wittPreTiltGalEquiv {G : Type*} {R : Type u} [Group G] [CommRing R]
    [Fact ¬IsUnit (p : R)] [MulSemiringAction G R] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (g : G) (w : WittVector p (PreTilt R p)) :
    WittVector.fontaineTheta R p (wittPreTiltGalEquiv p G R g w) =
      g • WittVector.fontaineTheta R p w := by
  exact fontaineTheta_wittPreTiltRingHom p (MulSemiringAction.toRingHom G R g) w

private lemma pow_eq_of_modeq_of_pow_eq_one {M : Type*} [Monoid M] {z : M} {q u v : ℕ}
    (hz : z ^ q = 1) (huv : u ≡ v [MOD q]) : z ^ u = z ^ v := by
  have hmod : ∀ m : ℕ, z ^ m = z ^ (m % q) := fun m ↦ by
    conv_lhs => rw [← Nat.mod_add_div m q]
    rw [pow_add, pow_mul, hz, one_pow, mul_one]
  rw [hmod u, hmod v, huv]

/-- Exponentiation `ζ^a` of a cyclotomic `p`-power root system `ζ` by `a : ℤ_[p]`, defined at
level `n` by `ζ_n^(a mod p^n)`. -/
@[expose]
noncomputable def cyclotomicPadicPow {R : Type u} [CommMonoid R] (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) (a : ℤ_[p]) : CompatibleRootSystem R p :=
  ⟨fun n ↦ (rootCoord p n ζ) ^ (PadicInt.toZModPow n a).val, fun n ↦ by
    rw [← pow_mul, mul_comm, pow_mul, rootCoord_succ_pow]
    refine pow_eq_of_modeq_of_pow_eq_one (rootCoord_pow_p_pow_eq_one hζ n) ?_
    have hc := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n)) a
    simp only [RingHom.comp_apply] at hc
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← hc]
    conv_rhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (n + 1) a)]
    rw [map_natCast]⟩

/-- Coordinate formula for `cyclotomicPadicPow`. -/
@[simp]
theorem rootCoord_cyclotomicPadicPow {R : Type u} [CommMonoid R] (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) (a : ℤ_[p]) (n : ℕ) :
    rootCoord p n (cyclotomicPadicPow p ζ hζ a) =
      (rootCoord p n ζ) ^ (PadicInt.toZModPow n a).val := rfl

/-- On natural numbers `k : ℕ`, `cyclotomicPadicPow p ζ hζ (k : ℤ_[p])` agrees with `ζ ^ k`. -/
theorem cyclotomicPadicPow_natCast {R : Type u} [CommMonoid R] (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) (k : ℕ) :
    cyclotomicPadicPow p ζ hζ (k : ℤ_[p]) = ζ ^ k := by
  refine Perfection.extMonoid fun n ↦ ?_
  change rootCoord p n (cyclotomicPadicPow p ζ hζ (k : ℤ_[p])) = (rootCoord p n ζ) ^ k
  rw [rootCoord_cyclotomicPadicPow]
  refine pow_eq_of_modeq_of_pow_eq_one (rootCoord_pow_p_pow_eq_one hζ n) ?_
  rw [← ZMod.natCast_eq_natCast_iff, map_natCast, ZMod.natCast_zmod_val]

/-- Zero exponent law `cyclotomicPadicPow p ζ hζ 0 = 1`. -/
@[simp]
theorem cyclotomicPadicPow_zero {R : Type u} [CommMonoid R] (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) : cyclotomicPadicPow p ζ hζ 0 = 1 := by
  simpa using cyclotomicPadicPow_natCast p ζ hζ 0

/-- Unit exponent law `cyclotomicPadicPow p ζ hζ 1 = ζ`. -/
@[simp]
theorem cyclotomicPadicPow_one {R : Type u} [CommMonoid R] (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) : cyclotomicPadicPow p ζ hζ 1 = ζ := by
  simpa using cyclotomicPadicPow_natCast p ζ hζ 1

/-- Additive exponent law `ζ^(a + b) = ζ^a * ζ^b` for `a, b : ℤ_[p]`. -/
theorem cyclotomicPadicPow_add {R : Type u} [CommMonoid R] (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) (a b : ℤ_[p]) :
    cyclotomicPadicPow p ζ hζ (a + b) =
      cyclotomicPadicPow p ζ hζ a * cyclotomicPadicPow p ζ hζ b := by
  refine Perfection.extMonoid fun n ↦ ?_
  change rootCoord p n (cyclotomicPadicPow p ζ hζ (a + b)) =
    rootCoord p n (cyclotomicPadicPow p ζ hζ a) * rootCoord p n (cyclotomicPadicPow p ζ hζ b)
  rw [rootCoord_cyclotomicPadicPow, rootCoord_cyclotomicPadicPow, rootCoord_cyclotomicPadicPow,
    ← pow_add]
  refine pow_eq_of_modeq_of_pow_eq_one (rootCoord_pow_p_pow_eq_one hζ n) ?_
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, map_add]

section EpsPadicPow
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]

/-- `p`-adic integer power `ε^a ∈ PreTilt R p` of `ε = toPreTilt p ζ`. -/
@[expose] noncomputable def epsPadicPow (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) (a : ℤ_[p]) : PreTilt R p :=
  toPreTilt p (cyclotomicPadicPow p ζ hζ a)

/-- `p`-adic integer power `[ε]^a = [ε^a] ∈ W(R♭)` of the Teichmüller lift `[ε]`. -/
@[expose] noncomputable def teichmullerEpsPadicPow (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) (a : ℤ_[p]) : WittVector p (PreTilt R p) :=
  WittVector.teichmuller p (epsPadicPow p ζ hζ a)

/-- Unfolding formula for `teichmullerEpsPadicPow`. -/
@[simp]
theorem teichmullerEpsPadicPow_apply (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) (a : ℤ_[p]) :
    teichmullerEpsPadicPow p ζ hζ a = WittVector.teichmuller p (epsPadicPow p ζ hζ a) := rfl

/-- For natural numbers `k : ℕ`, `[ε]^(k : ℤ_[p]) = ([ε])^k` in `W(R♭)`. -/
theorem teichmullerEpsPadicPow_natCast (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) (k : ℕ) :
    teichmullerEpsPadicPow p ζ hζ (k : ℤ_[p]) =
      (WittVector.teichmuller p (toPreTilt p ζ)) ^ k := by
  rw [teichmullerEpsPadicPow_apply, epsPadicPow, cyclotomicPadicPow_natCast, map_pow, map_pow]

/-- Additive `p`-adic exponent law `[ε]^(a + b) = [ε]^a * [ε]^b` in `W(R♭)`. -/
theorem teichmullerEpsPadicPow_add (ζ : CompatibleRootSystem R p)
    (hζ : IsCyclotomicRootSystem p ζ) (a b : ℤ_[p]) :
    teichmullerEpsPadicPow p ζ hζ (a + b) =
      teichmullerEpsPadicPow p ζ hζ a * teichmullerEpsPadicPow p ζ hζ b := by
  rw [teichmullerEpsPadicPow_apply, teichmullerEpsPadicPow_apply, teichmullerEpsPadicPow_apply,
    epsPadicPow, epsPadicPow, epsPadicPow, cyclotomicPadicPow_add, map_mul, map_mul]

/-- Fontaine's period homomorphism `θ_R` maps `[ε]^a` to `1` for every `a : ℤ_[p]`. -/
theorem fontaineTheta_teichmullerEpsPadicPow [IsAdicComplete (Ideal.span {(p : R)}) R]
    (ζ : CompatibleRootSystem R p) (hζ : IsCyclotomicRootSystem p ζ) (a : ℤ_[p]) :
    WittVector.fontaineTheta R p (teichmullerEpsPadicPow p ζ hζ a) = 1 := by
  rw [teichmullerEpsPadicPow_apply, epsPadicPow,
    fontaineTheta_teichmuller_toPreTilt (cyclotomicPadicPow p ζ hζ a),
    rootCoord_cyclotomicPadicPow, hζ, one_pow]

/-- Galois cyclotomic law `g(ε) = ε^{χ(g)}` in `PreTilt R p` when `G` acts on the cyclotomic tower
`ζ` through a character `χ : G →* ℤ_[p]ˣ`. -/
theorem preTiltGalois_cyclotomic {G : Type*} [Group G] [MulSemiringAction G R]
    (ζ : CompatibleRootSystem R p) (hζ : IsCyclotomicRootSystem p ζ) (χ : G →* ℤ_[p]ˣ)
    (hact : ∀ (g : G) (n : ℕ),
      g • rootCoord p n ζ = (rootCoord p n ζ) ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val)
    (g : G) :
    preTiltRingHom p (MulSemiringAction.toRingHom G R g) (toPreTilt p ζ) =
      epsPadicPow p ζ hζ (χ g : ℤ_[p]) := by
  rw [preTiltRingHom_toPreTilt]
  refine preTilt_ext fun n ↦ ?_
  rw [epsPadicPow, coeff_toPreTilt, coeff_toPreTilt, rootCoord_cyclotomicPadicPow]
  exact congrArg (Ideal.Quotient.mk (Ideal.span {(p : R)})) (hact g n)

/-- Galois cyclotomic action formula `g([ε]) = [ε]^{χ(g)}` in `W(R♭)`. -/
theorem wittPreTiltGalEquiv_teichmuller_cyclotomic {G : Type*} [Group G] [MulSemiringAction G R]
    (ζ : CompatibleRootSystem R p) (hζ : IsCyclotomicRootSystem p ζ) (χ : G →* ℤ_[p]ˣ)
    (hact : ∀ (g : G) (n : ℕ),
      g • rootCoord p n ζ = (rootCoord p n ζ) ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val)
    (g : G) :
    wittPreTiltGalEquiv p G R g (WittVector.teichmuller p (toPreTilt p ζ)) =
      teichmullerEpsPadicPow p ζ hζ (χ g : ℤ_[p]) := by
  change WittVector.map (preTiltRingHom p (MulSemiringAction.toRingHom G R g))
    (WittVector.teichmuller p (toPreTilt p ζ)) = _
  rw [WittVector.map_teichmuller, preTiltGalois_cyclotomic p ζ hζ χ hact g,
    teichmullerEpsPadicPow_apply]

end EpsPadicPow

end FunctorialityAndCyclotomicGalois

/-! ### 4. Classical witnesses: unramified `ℤ_[p]` and algebraically closed `𝓞_ℂ_[p]` -/

section PadicIntWitness
variable (p : ℕ) [Fact p.Prime]

local instance instFactNotIsUnitPadicIntP : Fact ¬IsUnit (p : ℤ_[p]) := ⟨PadicInt.p_nonunit⟩

local instance instIsAdicCompleteSpanPPadicInt :
    IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] :=
  PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance

/-- Canonical ring isomorphism `ModP ℤ_[p] p ≃+* ZMod p` induced by `PadicInt.toZMod`. -/
@[expose] noncomputable def modPPadicIntEquiv : ModP ℤ_[p] p ≃+* ZMod p :=
  (Ideal.quotEquivOfEq
    (PadicInt.ker_toZMod.trans (PadicInt.maximalIdeal_eq_span_p (p := p))).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))

/-- `modPPadicIntEquiv p` evaluates to `PadicInt.toZMod` on residue classes. -/
@[simp]
theorem modPPadicIntEquiv_mk (x : ℤ_[p]) :
    modPPadicIntEquiv p (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) x) = PadicInt.toZMod x := rfl

/-- Bijectivity of `x ↦ modPPadicIntEquiv p (PreTilt.coeff 0 x)` on `PreTilt ℤ_[p] p`. -/
theorem bijective_modPPadicInt_comp_coeff_zero :
    Function.Bijective ((modPPadicIntEquiv p).toRingHom.comp (PreTilt.coeff 0)) := by
  let φ : PreTilt ℤ_[p] p →+* ZMod p := (modPPadicIntEquiv p).toRingHom.comp (PreTilt.coeff 0)
  have hconst : ∀ (x : PreTilt ℤ_[p] p) (n : ℕ),
      modPPadicIntEquiv p (PreTilt.coeff n x) = φ x := fun x n ↦ by
    have hpow := congrArg (modPPadicIntEquiv p) (coeff_pow_p_pow_zero x n)
    rwa [map_pow, ZMod.pow_card_pow] at hpow
  refine ⟨fun x y hxy ↦ preTilt_ext fun n ↦ (modPPadicIntEquiv p).injective ?_, fun a ↦
    ⟨ZMod.castHom dvd_rfl (PreTilt ℤ_[p] p) a, RingHom.congr_fun
      (Subsingleton.elim (φ.comp (ZMod.castHom dvd_rfl _)) (RingHom.id (ZMod p))) a⟩⟩
  rw [hconst x n, hconst y n, hxy]

/-- Canonical ring isomorphism `PreTilt ℤ_[p] p ≃+* ZMod p` via zeroth coordinate evaluation. -/
@[expose] noncomputable def preTiltPadicIntEquiv : PreTilt ℤ_[p] p ≃+* ZMod p :=
  RingEquiv.ofBijective ((modPPadicIntEquiv p).toRingHom.comp (PreTilt.coeff 0))
    (bijective_modPPadicInt_comp_coeff_zero p)

/-- `preTiltPadicIntEquiv p` reads off the zeroth coordinate via `modPPadicIntEquiv p`. -/
@[simp]
theorem preTiltPadicIntEquiv_apply (x : PreTilt ℤ_[p] p) :
    preTiltPadicIntEquiv p x = modPPadicIntEquiv p (PreTilt.coeff 0 x) := rfl

/-- Uniqueness of ring homomorphisms `WittVector p (ZMod p) →+* ℤ_[p]`. -/
theorem subsingleton_wittZModToPadicInt : Subsingleton (WittVector p (ZMod p) →+* ℤ_[p]) := by
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  have hmod : ∀ (f : WittVector p (ZMod p) →+* ℤ_[p]) (a : ZMod p),
      PadicInt.toZMod (f (WittVector.teichmuller p a)) = a := fun f a ↦ by
    let g : WittVector p (ZMod p) →+* ZMod p := PadicInt.toZMod.comp f
    have hmem : WittVector.teichmuller p a - (a.val : WittVector p (ZMod p)) ∈
        Ideal.span {(p : WittVector p (ZMod p))} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self]
    rcases Ideal.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hg := congrArg g hc
    simp only [map_sub, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, sub_eq_zero] at hg
    simpa only [g, RingHom.comp_apply, ZMod.natCast_zmod_val] using hg
  have hpow : ∀ (f : WittVector p (ZMod p) →+* ℤ_[p]) (a : ZMod p) (n : ℕ),
      (f (WittVector.teichmuller p a)) ^ (p ^ n) = f (WittVector.teichmuller p a) := by
    intro f a n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, ← map_pow, ← map_pow, ZMod.pow_card]
  have hteich : ∀ a : ZMod p,
      f₁ (WittVector.teichmuller p a) = f₂ (WittVector.teichmuller p a) := fun a ↦ by
    have h1 : f₁ (WittVector.teichmuller p a) ≡ f₂ (WittVector.teichmuller p a)
        [SMOD Ideal.span {(p : ℤ_[p])}] := by
      rw [SModEq.sub_mem, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
        RingHom.mem_ker, map_sub, hmod f₁ a, hmod f₂ a, sub_self]
    refine (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : ℤ_[p])})).mpr fun n ↦ ?_
    rw [smul_eq_mul, Ideal.mul_top]
    cases n with
    | zero => simp
    | succ n =>
      have hn := SModEq.pow_pow_add_one (Ideal.mem_span_singleton_self (p : ℤ_[p])) h1 n
      rwa [hpow f₁ a n, hpow f₂ a n] at hn
  rw [← PadicInt.toZModPow_eq_iff_ext]
  intro n
  refine WittVector.eq_of_apply_teichmuller_eq _ _
    ⟨n, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩ fun a ↦ ?_
  simp only [RingHom.comp_apply, hteich a]

/-- Fontaine's period map `WittVector.fontaineTheta ℤ_[p] p` is bijective. -/
theorem bijective_fontaineTheta_padicInt :
    Function.Bijective (WittVector.fontaineTheta ℤ_[p] p) := by
  let wEquiv : WittVector p (PreTilt ℤ_[p] p) ≃+* WittVector p (ZMod p) :=
    RingEquiv.ofRingHom
      (WittVector.map (preTiltPadicIntEquiv p).toRingHom)
      (WittVector.map (preTiltPadicIntEquiv p).symm.toRingHom)
      (RingHom.ext fun x ↦ WittVector.ext fun n ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply, WittVector.map_coeff]
        exact (preTiltPadicIntEquiv p).apply_symm_apply (x.coeff n))
      (RingHom.ext fun x ↦ WittVector.ext fun n ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply, WittVector.map_coeff]
        exact (preTiltPadicIntEquiv p).symm_apply_apply (x.coeff n))
  have heq : (WittVector.fontaineTheta ℤ_[p] p).comp wEquiv.symm.toRingHom =
      (WittVector.equiv p).toRingHom :=
    (subsingleton_wittZModToPadicInt p).elim _ _
  have hcomp : ∀ z : WittVector p (ZMod p),
      WittVector.fontaineTheta ℤ_[p] p (wEquiv.symm z) = WittVector.equiv p z := fun z ↦
    RingHom.congr_fun heq z
  refine ⟨fun x y hxy ↦ ?_, fun a ↦ ?_⟩
  · have hz : WittVector.equiv p (wEquiv x) = WittVector.equiv p (wEquiv y) := by
      rw [← hcomp, ← hcomp, wEquiv.symm_apply_apply, wEquiv.symm_apply_apply, hxy]
    exact wEquiv.injective ((WittVector.equiv p).injective hz)
  · exact ⟨wEquiv.symm ((WittVector.equiv p).symm a), by rw [hcomp, RingEquiv.apply_symm_apply]⟩

/-- Fontaine's period homomorphism `WittVector.fontaineTheta ℤ_[p] p` upgraded to a ring
isomorphism `W(PreTilt ℤ_[p] p) ≃+* ℤ_[p]`. -/
@[expose] noncomputable def fontaineThetaPadicIntEquiv : WittVector p (PreTilt ℤ_[p] p) ≃+* ℤ_[p] :=
  RingEquiv.ofBijective (WittVector.fontaineTheta ℤ_[p] p) (bijective_fontaineTheta_padicInt p)

/-- Applying `fontaineThetaPadicIntEquiv p` evaluates `WittVector.fontaineTheta ℤ_[p] p`. -/
@[simp]
theorem fontaineThetaPadicIntEquiv_apply (w : WittVector p (PreTilt ℤ_[p] p)) :
    fontaineThetaPadicIntEquiv p w = WittVector.fontaineTheta ℤ_[p] p w :=
  rfl

/-- Over unramified `ℤ_[p]`, the kernel of Fontaine's period map `θ_{ℤ_[p]}` is trivial. -/
theorem ker_fontaineTheta_padicInt :
    RingHom.ker (WittVector.fontaineTheta ℤ_[p] p) = ⊥ :=
  le_bot_iff.mp fun _ hw ↦
    (bijective_fontaineTheta_padicInt p).1 (hw.trans (map_zero _).symm)

/-- Under `preTiltPadicIntEquiv p`, `PreTilt.untilt` on `ℤ_[p]` coincides with the classical
Teichmüller lift `WittVector.equiv p (WittVector.teichmuller p _)`, satisfying `(x.untilt)^p =
x.untilt`. -/
theorem untilt_padicInt_eq_teichmuller (x : PreTilt ℤ_[p] p) :
    x.untilt = WittVector.equiv p (WittVector.teichmuller p (preTiltPadicIntEquiv p x)) ∧
      (x.untilt) ^ p = x.untilt := by
  have heq : (WittVector.fontaineTheta ℤ_[p] p).comp
      (WittVector.map (preTiltPadicIntEquiv p).symm.toRingHom) = (WittVector.equiv p).toRingHom :=
    (subsingleton_wittZModToPadicInt p).elim _ _
  have hx := RingHom.congr_fun heq (WittVector.teichmuller p (preTiltPadicIntEquiv p x))
  simp only [RingHom.comp_apply, WittVector.map_teichmuller,
    WittVector.fontaineTheta_teichmuller] at hx
  change PreTilt.untilt ((preTiltPadicIntEquiv p).symm (preTiltPadicIntEquiv p x)) =
    WittVector.equiv p (WittVector.teichmuller p (preTiltPadicIntEquiv p x)) at hx
  rw [RingEquiv.symm_apply_apply] at hx
  exact ⟨hx, by rw [hx, ← map_pow, ← map_pow, ZMod.pow_card]⟩

/-- Every cyclotomic `p`-power root system in `ℤ_[p]` is trivial (`ζ = 1`). -/
theorem cyclotomicRootSystem_padicInt_eq_one {ζ : CompatibleRootSystem ℤ_[p] p}
    (hζ : IsCyclotomicRootSystem p ζ) :
    ζ = 1 := by
  rw [← toPreTilt_eq_one_iff (p := p)]
  apply (preTiltPadicIntEquiv p).injective
  rw [map_one, preTiltPadicIntEquiv_apply, ← PreTilt.mk_untilt_eq_coeff_zero,
    untilt_of_isCyclotomicRootSystem hζ, map_one, map_one]

end PadicIntWitness

section PadicComplexWitness

private lemma not_isUnit_p_padicComplexInt (p : ℕ) [Fact p.Prime] :
    ¬IsUnit (p : 𝓞_ℂ_[p]) := by
  rintro ⟨u, hu⟩
  let v : 𝓞_ℂ_[p] := ↑u⁻¹
  have hv_le : ‖(v : ℂ_[p])‖ ≤ 1 := by
    have hv : Valued.v (v : ℂ_[p]) ≤ 1 := v.2
    rwa [← NNReal.coe_le_coe, PadicComplex.valuation_coe] at hv
  have hmul : (p : ℂ_[p]) * (v : ℂ_[p]) = 1 :=
    congrArg Subtype.val (show (p : 𝓞_ℂ_[p]) * v = 1 from hu ▸ u.val_inv)
  have h1 : (1 : ℝ) = ‖(p : ℂ_[p])‖ * ‖(v : ℂ_[p])‖ := by
    rw [← norm_mul, hmul, norm_one]
  have hle : (1 : ℝ) ≤ ‖(p : ℂ_[p])‖ := by
    calc (1 : ℝ) = ‖(p : ℂ_[p])‖ * ‖(v : ℂ_[p])‖ := h1
      _ ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  linarith [PadicComplex.norm_p_lt_one p]

/-- Unconditional existence of a nontrivial cyclotomic `p`-power root system `ζ` in the valuation
ring `𝓞_ℂ_[p]` of `ℂ_[p]` (`ζ_0 = 1`, `ζ_1 ≠ 1`, and `toPreTilt p ζ ≠ 1` when `p` is a nonunit). -/
theorem exists_nontrivial_cyclotomic_padicComplexInt (p : ℕ) [hp : Fact p.Prime] :
    ∃ (hnp : Fact ¬IsUnit (p : 𝓞_ℂ_[p])) (ζ : CompatibleRootSystem 𝓞_ℂ_[p] p),
      let _ := hnp
      IsCyclotomicRootSystem p ζ ∧ rootCoord p 1 ζ ≠ 1 ∧ toPreTilt p ζ ≠ 1 := by
  let hnp : Fact ¬IsUnit (p : 𝓞_ℂ_[p]) := ⟨not_isUnit_p_padicComplexInt p⟩
  let P : Polynomial ℂ_[p] := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have heval : ∀ z : ℂ_[p], P.eval z = ∑ i ∈ Finset.range p, z ^ i := fun z ↦ by
    change Polynomial.eval₂AddMonoidHom (RingHom.id ℂ_[p]) z P = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hP1 : P.eval 1 = (p : ℂ_[p]) := by simp [heval]
  have hP0 : P.eval 0 = 1 := by
    have hm := congrArg (Polynomial.eval 0) (geom_sum_mul (Polynomial.X : Polynomial ℂ_[p]) p)
    simpa [P, zero_pow hp.out.ne_zero] using hm
  have hP_ne_C : P ≠ Polynomial.C (P.coeff 0) := fun heq ↦ by
    have he1 := congrArg (Polynomial.eval 1) heq
    have he0 := congrArg (Polynomial.eval 0) heq
    rw [hP0, eval_C] at he0
    rw [hP1, eval_C, ← he0, ← Nat.cast_one] at he1
    exact hp.out.ne_one (Nat.cast_injective he1)
  have hP_ne_zero : P ≠ 0 := fun h0 ↦
    Nat.cast_ne_zero.mpr hp.out.ne_zero (hP1.symm.trans (by simp [h0]))
  obtain ⟨z₁, hz₁_mem⟩ :=
    Multiset.exists_mem_of_ne_zero (mt IsAlgClosed.roots_eq_zero_iff.mp hP_ne_C)
  have hz₁_sum : ∑ i ∈ Finset.range p, z₁ ^ i = 0 :=
    (heval z₁).symm.trans ((Polynomial.mem_roots hP_ne_zero).mp hz₁_mem)
  have hz₁_pow : z₁ ^ p = 1 := by
    have hm : (∑ i ∈ Finset.range p, z₁ ^ i) * (z₁ - 1) = 0 := by rw [hz₁_sum, zero_mul]
    rw [geom_sum_mul] at hm
    exact sub_eq_zero.mp hm
  have hz₁_ne : z₁ ≠ 1 := fun h1 ↦
    hp.out.ne_zero (by simpa [h1, ← heval 1, hP1] using hz₁_sum)
  choose pthRoot hpthRoot using
    fun w : ℂ_[p] ↦ IsAlgClosed.exists_pow_nat_eq w hp.out.pos
  let seqAux : ℕ → ℂ_[p] := fun k ↦ Nat.rec z₁ (fun _ prev ↦ pthRoot prev) k
  let seqC : ℕ → ℂ_[p] := fun n ↦ Nat.casesOn n 1 seqAux
  have hseq_pow : ∀ n : ℕ, (seqC (n + 1)) ^ p = seqC n := fun n ↦ by
    cases n with
    | zero => exact hz₁_pow
    | succ n => exact hpthRoot (seqAux n)
  have hseq_one : ∀ n : ℕ, (seqC n) ^ (p ^ n) = 1 := fun n ↦ by
    induction n with
    | zero => simp [seqC]
    | succ n ih => rw [pow_succ', pow_mul, hseq_pow, ih]
  have hseq_mem : ∀ n : ℕ, seqC n ∈ 𝓞_ℂ_[p] := fun n ↦ by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
      PadicComplex.valuation_coe]
    have hnorm : ‖seqC n‖ ^ (p ^ n) = 1 := by rw [← norm_pow, hseq_one n, norm_one]
    by_contra! hgt
    linarith [one_lt_pow₀ hgt (pow_ne_zero n hp.out.ne_zero)]
  let ζ : CompatibleRootSystem 𝓞_ℂ_[p] p :=
    ⟨fun n ↦ ⟨seqC n, hseq_mem n⟩, fun n ↦ Subtype.ext (hseq_pow n)⟩
  have hζ0 : IsCyclotomicRootSystem p ζ := Subtype.ext rfl
  have hζ1 : rootCoord p 1 ζ ≠ 1 := fun h ↦ hz₁_ne (congrArg Subtype.val h)
  refine ⟨hnp, ζ, hζ0, hζ1, fun heq ↦ ?_⟩
  have hdvd_all : ∀ m : ℕ, (p : 𝓞_ℂ_[p]) ^ (m + 1) ∣ rootCoord p 1 ζ - 1 := fun m ↦ by
    have hm := congrArg (PreTilt.coeff (1 + m)) heq
    rw [coeff_toPreTilt, map_one, ← map_one (Ideal.Quotient.mk _), ← SModEq.idealQuotientMk] at hm
    have hpm := SModEq.pow_pow_add_one (Ideal.mem_span_singleton_self (p : 𝓞_ℂ_[p])) hm m
    rwa [rootCoord_add_pow, one_pow, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hpm
  have hpos : 0 < ‖z₁ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₁_ne)
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := by
    simpa [PadicComplex.norm_p] using PadicComplex.norm_p_lt_one p
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos hp_inv_lt
  rcases hdvd_all m with ⟨c, hc⟩
  have hc_val : z₁ - 1 = (p : ℂ_[p]) ^ (m + 1) * (c : ℂ_[p]) := congrArg Subtype.val hc
  have hc_le : ‖(c : ℂ_[p])‖ ≤ 1 := by
    have hv : Valued.v (c : ℂ_[p]) ≤ 1 := c.2
    rwa [← NNReal.coe_le_coe, PadicComplex.valuation_coe] at hv
  have hle : ‖z₁ - 1‖ ≤ (p : ℝ)⁻¹ ^ m := by
    calc ‖z₁ - 1‖ = ‖(p : ℂ_[p])‖ ^ (m + 1) * ‖(c : ℂ_[p])‖ := by rw [hc_val, norm_mul, norm_pow]
      _ = (p : ℝ)⁻¹ ^ (m + 1) * ‖(c : ℂ_[p])‖ := by rw [PadicComplex.norm_p]
      _ ≤ (p : ℝ)⁻¹ ^ (m + 1) * 1 :=
          mul_le_mul_of_nonneg_left hc_le (pow_nonneg (by positivity) _)
      _ ≤ (p : ℝ)⁻¹ ^ m := by
          rw [mul_one, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (by positivity) _) hp_inv_lt.le
  linarith

/-- Unconditional existence of a compatible `p`-power root system `w` of `p` in `𝓞_ℂ_[p]` whose
tilt `p♭ = toPreTilt p w` satisfies `p♭ ≠ 0` while `(p♭)^{(0)} = 0`. -/
theorem exists_p_rootSystem_padicComplexInt (p : ℕ) [hp : Fact p.Prime] :
    ∃ (hnp : Fact ¬IsUnit (p : 𝓞_ℂ_[p])) (w : CompatibleRootSystem 𝓞_ℂ_[p] p),
      let _ := hnp
      rootCoord p 0 w = (p : 𝓞_ℂ_[p]) ∧
        PreTilt.coeff 0 (toPreTilt p w) = 0 ∧
        toPreTilt p w ≠ 0 := by
  let hnp : Fact ¬IsUnit (p : 𝓞_ℂ_[p]) := ⟨not_isUnit_p_padicComplexInt p⟩
  choose pthRoot hpthRoot using
    fun z : ℂ_[p] ↦ IsAlgClosed.exists_pow_nat_eq z hp.out.pos
  let seqP : ℕ → ℂ_[p] := fun n ↦ Nat.rec (p : ℂ_[p]) (fun _ prev ↦ pthRoot prev) n
  have hseq_pow : ∀ n : ℕ, (seqP (n + 1)) ^ p = seqP n := fun n ↦ hpthRoot (seqP n)
  have hseq_p : ∀ n : ℕ, (seqP n) ^ (p ^ n) = (p : ℂ_[p]) := fun n ↦ by
    induction n with
    | zero => simp [seqP]
    | succ n ih => rw [pow_succ', pow_mul, hseq_pow, ih]
  have hseq_mem : ∀ n : ℕ, seqP n ∈ 𝓞_ℂ_[p] := fun n ↦ by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
      PadicComplex.valuation_coe]
    by_contra! hgt
    have hpow_gt : 1 < ‖seqP n‖ ^ (p ^ n) := one_lt_pow₀ hgt (pow_ne_zero n hp.out.ne_zero)
    rw [← norm_pow, hseq_p n] at hpow_gt
    linarith [PadicComplex.norm_p_lt_one p]
  let w : CompatibleRootSystem 𝓞_ℂ_[p] p :=
    ⟨fun n ↦ ⟨seqP n, hseq_mem n⟩, fun n ↦ Subtype.ext (hseq_pow n)⟩
  have hw0 : rootCoord p 0 w = (p : 𝓞_ℂ_[p]) := Subtype.ext rfl
  refine ⟨hnp, w, hw0, coeff_zero_toPreTilt_of_rootCoord_zero_eq_p hw0, fun h0 ↦ ?_⟩
  have hc1 := congrArg (PreTilt.coeff 1) h0
  rw [coeff_toPreTilt, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hc1
  rcases hc1 with ⟨c, hc⟩
  have hc_val : seqP 1 = (p : ℂ_[p]) * (c : ℂ_[p]) := congrArg Subtype.val hc
  have hc_le : ‖(c : ℂ_[p])‖ ≤ 1 := by
    have hv : Valued.v (c : ℂ_[p]) ≤ 1 := c.2
    rwa [← NNReal.coe_le_coe, PadicComplex.valuation_coe] at hv
  have hnorm1 : ‖seqP 1‖ ≤ (p : ℝ)⁻¹ := by
    calc ‖seqP 1‖ = ‖(p : ℂ_[p])‖ * ‖(c : ℂ_[p])‖ := by rw [hc_val, norm_mul]
      _ = (p : ℝ)⁻¹ * ‖(c : ℂ_[p])‖ := by rw [PadicComplex.norm_p]
      _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = (p : ℝ)⁻¹ := mul_one _
  have h1p : seqP 1 ^ p = (p : ℂ_[p]) := by simpa only [pow_one] using hseq_p 1
  have hp_eq : (p : ℝ)⁻¹ = ‖seqP 1‖ ^ p := by
    rw [← norm_pow, h1p]
    exact (PadicComplex.norm_p p).symm
  have hp_le : (p : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ ^ p :=
    hp_eq.trans_le (pow_le_pow_left₀ (norm_nonneg _) hnorm1 p)
  have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
  have hp_lt : (p : ℝ)⁻¹ ^ p < (p : ℝ)⁻¹ :=
    pow_lt_self_of_lt_one₀ hp_pos
      (by simpa [PadicComplex.norm_p] using PadicComplex.norm_p_lt_one p) hp.out.one_lt
  linarith

end PadicComplexWitness

/-! ### 5. Sharpness counterexamples: failure without surjective mod-`p` Frobenius -/

section TatePolyCounterexample

/-- Mixed-characteristic one-variable Tate algebra `ℤ_[p]⟨T⟩`, defined as the `(p)`-adic completion
of `Polynomial ℤ_[p]`. -/
abbrev TatePoly (p : ℕ) [Fact p.Prime] : Type :=
  AdicCompletion (Ideal.span {(p : Polynomial ℤ_[p])}) (Polynomial ℤ_[p])

variable (p : ℕ) [hp : Fact p.Prime]

local instance instIsAdicCompleteSpanPTatePoly :
    IsAdicComplete (Ideal.span {(p : TatePoly p)}) (TatePoly p) := by
  have hmap : (Ideal.span {(p : Polynomial ℤ_[p])}).map
      (algebraMap (Polynomial ℤ_[p]) (TatePoly p)) = Ideal.span {(p : TatePoly p)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hmap, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (p : Polynomial ℤ_[p]))

/-- Canonical ring isomorphism `ModP (TatePoly p) p ≃+* Polynomial (ZMod p)`. -/
@[expose] noncomputable def modPTatePolyEquiv : ModP (TatePoly p) p ≃+* Polynomial (ZMod p) := by
  have hker1 : RingHom.ker
      (AdicCompletion.evalOneₐ (Ideal.span {(p : Polynomial ℤ_[p])})).toRingHom =
      Ideal.span {(p : TatePoly p)} := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _),
      Ideal.map_span, Set.image_singleton, map_natCast]
  let e1 : ModP (TatePoly p) p ≃+* Polynomial ℤ_[p] ⧸ Ideal.span {(p : Polynomial ℤ_[p])} :=
    (Ideal.quotEquivOfEq hker1.symm).trans
      (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective _))
  let φ : Polynomial ℤ_[p] →+* Polynomial (ZMod p) := Polynomial.mapRingHom PadicInt.toZMod
  have hsurj : Function.Surjective φ :=
    Polynomial.map_surjective PadicInt.toZMod (ZMod.ringHom_surjective PadicInt.toZMod)
  have hker : RingHom.ker φ = Ideal.span {(p : Polynomial ℤ_[p])} := by
    refine le_antisymm (fun f hf ↦ ?_)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero])))
    have hdvd : ∀ n : ℕ, ∃ c : ℤ_[p], f.coeff n = (p : ℤ_[p]) * c := fun n ↦ by
      have hm : f.coeff n ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
        simpa [φ] using congrArg (fun q ↦ q.coeff n) hf
      rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    choose c hc using hdvd
    rw [← Polynomial.sum_C_mul_X_pow_eq f, Polynomial.sum_def]
    refine Submodule.sum_mem _ fun n _ ↦
      Ideal.mem_span_singleton.mpr ⟨Polynomial.C (c n) * Polynomial.X ^ n, ?_⟩
    rw [hc n, map_mul, map_natCast, mul_assoc]
  exact e1.trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))

local instance instFactNotIsUnitTatePolyP : Fact ¬IsUnit (p : TatePoly p) :=
  ⟨fun hu ↦ by
    have htop : Ideal.span {(p : TatePoly p)} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
    have hsub : Subsingleton (ModP (TatePoly p) p) := Ideal.Quotient.subsingleton_iff.mpr htop
    have hsub' : Subsingleton (Polynomial (ZMod p)) :=
      (modPTatePolyEquiv p).symm.injective.subsingleton
    exact zero_ne_one (hsub'.elim (0 : Polynomial (ZMod p)) 1)⟩

private lemma coeff_one_pow_p_poly_zmod (f : Polynomial (ZMod p)) :
    (f ^ p).coeff 1 = 0 := by
  have hsplit : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX :=
    (Polynomial.X_mul_divX_add f).symm.trans (add_comm _ _)
  rw [hsplit, add_pow_char, mul_pow, ← Polynomial.C_pow, coeff_add, coeff_C]
  simp only [one_ne_zero, ↓reduceIte, zero_add]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp.out.two_le
  have hXp : (Polynomial.X : Polynomial (ZMod p)) ^ p = Polynomial.X ^ 2 * Polynomial.X ^ k := by
    rw [← pow_add, ← hk]
  rw [hXp, mul_assoc, coeff_X_pow_mul']
  exact ite_eq_right (by omega)

/-- Frobenius `u ↦ u ^ p` on `ModP (TatePoly p) p` is not surjective (`T mod p` has no `p`-th
root). -/
theorem not_surjective_frobenius_modP_tatePoly :
    ¬Function.Surjective (frobenius (ModP (TatePoly p) p) p) := by
  intro hsurj
  obtain ⟨u, hu⟩ := hsurj ((modPTatePolyEquiv p).symm Polynomial.X)
  have hmap := congrArg (modPTatePolyEquiv p) hu
  rw [frobenius_def, map_pow, RingEquiv.apply_symm_apply] at hmap
  have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 1) hmap
  rw [coeff_one_pow_p_poly_zmod p, coeff_X_one] at hc
  exact zero_ne_one hc

/-- The zeroth coordinate projection `PreTilt.coeff 0` on `PreTilt (TatePoly p) p` is not
surjective. -/
theorem not_surjective_coeff_zero_tatePoly :
    ¬Function.Surjective (PreTilt.coeff (O := TatePoly p) (p := p) 0) := by
  intro hsurj
  apply not_surjective_frobenius_modP_tatePoly p
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨PreTilt.coeff 1 x, PreTilt.coeff_pow_p x 0⟩

/-- Fontaine's period homomorphism `WittVector.fontaineTheta (TatePoly p) p` is not surjective:
the image of `X` in `TatePoly p` does not lie in its range. -/
theorem not_surjective_fontaineTheta_tatePoly :
    ¬Function.Surjective (WittVector.fontaineTheta (TatePoly p) p) := by
  intro hsurj
  obtain ⟨w, hw⟩ := hsurj (algebraMap (Polynomial ℤ_[p]) (TatePoly p) Polynomial.X)
  have hmk := WittVector.mk_fontaineTheta w
  rw [hw, ← PreTilt.coeff_pow_p (w.coeff 0) 0] at hmk
  have hmap := congrArg (modPTatePolyEquiv p) hmk
  rw [map_pow] at hmap
  have hX : modPTatePolyEquiv p
      (Ideal.Quotient.mk (Ideal.span {(p : TatePoly p)})
        (algebraMap (Polynomial ℤ_[p]) (TatePoly p) Polynomial.X)) = Polynomial.X := by
    dsimp [modPTatePolyEquiv]
    change Polynomial.mapRingHom PadicInt.toZMod Polynomial.X = Polynomial.X
    simp
  rw [hX] at hmap
  have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 1) hmap
  rw [coeff_X_one, coeff_one_pow_p_poly_zmod p] at hc
  exact one_ne_zero hc

end TatePolyCounterexample

section TruncPolyCounterexample

/-- Characteristic-`p` truncated polynomial quotient `(ZMod p)[X] ⧸ (X^p)` where `X` is nilpotent
and lacks a `p`-th root. -/
abbrev TruncPolyModP (p : ℕ) [Fact p.Prime] : Type :=
  Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}

variable (p : ℕ) [hp : Fact p.Prime]

private lemma nontrivial_truncPolyModP : Nontrivial (TruncPolyModP p) := by
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top]
  intro hu
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [Polynomial.natDegree_X_pow] at hdeg
  exact hp.out.ne_zero hdeg

local instance instCharPTruncPolyModP : CharP (TruncPolyModP p) p := by
  have : Nontrivial (TruncPolyModP p) := nontrivial_truncPolyModP p
  let ψ : ZMod p →+* TruncPolyModP p :=
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p})).comp Polynomial.C
  refine ⟨fun x ↦ ?_⟩
  rw [← map_natCast ψ, map_eq_zero_iff ψ ψ.injective, ZMod.natCast_eq_zero_iff]

local instance instFactNotIsUnitTruncPolyModP : Fact ¬IsUnit (p : TruncPolyModP p) :=
  ⟨by
    have : Nontrivial (TruncPolyModP p) := nontrivial_truncPolyModP p
    rw [CharP.cast_eq_zero]
    exact not_isUnit_zero⟩

local instance instIsAdicCompleteSpanPTruncPolyModP :
    IsAdicComplete (Ideal.span {(p : TruncPolyModP p)}) (TruncPolyModP p) := by
  have hbot : Ideal.span {(p : TruncPolyModP p)} = ⊥ := by simp
  rw [hbot]
  exact
    { haus' := fun x hx ↦ by simpa [SModEq.zero] using hx 1
      prec' := fun f hf ↦ ⟨f 1, fun n ↦ by
        cases n with
        | zero => simp
        | succ n =>
          have hn := hf (Nat.succ_le_succ (Nat.zero_le n))
          have hpow : (⊥ : Ideal (TruncPolyModP p)) ^ (n + 1) = ⊥ :=
            Ideal.bot_pow (Nat.succ_ne_zero n)
          have h1 : (⊥ : Ideal (TruncPolyModP p)) ^ 1 = ⊥ := pow_one ⊥
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, h1, Ideal.mem_bot] at hn
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hpow, Ideal.mem_bot]
          exact sub_eq_zero.mpr (sub_eq_zero.mp hn).symm⟩ }

private lemma barX_ne_in_zmod_range :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) Polynomial.X ∉
      Set.range (ZMod.castHom dvd_rfl (TruncPolyModP p)) := by
  rintro ⟨c, hc⟩
  let ψ : ZMod p →+* TruncPolyModP p :=
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p})).comp Polynomial.C
  have hq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p})
      (Polynomial.C c) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) Polynomial.X := by
    have hψ : ψ c = ZMod.castHom dvd_rfl (TruncPolyModP p) c :=
      RingHom.congr_fun (Subsingleton.elim ψ _) c
    exact hψ.trans hc
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq
  rcases hq with ⟨g, hg⟩
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero] at hg
    have hc1 := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff 1) hg
    simp at hc1
  · have hdeg := congrArg Polynomial.natDegree hg
    have hle : (Polynomial.C c - Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    have hge : p ≤ (Polynomial.X ^ p * g).natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero p Polynomial.X_ne_zero) hg0,
        Polynomial.natDegree_X_pow]
      exact Nat.le_add_right p g.natDegree
    have hp2 := hp.out.two_le
    omega

private lemma pow_p_truncPolyModP_eq_cast (y : TruncPolyModP p) :
    ∃ c : ZMod p, y ^ p = ZMod.castHom dvd_rfl (TruncPolyModP p) c := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨f.coeff 0, ?_⟩
  have hsplit : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX :=
    (Polynomial.X_mul_divX_add f).symm.trans (add_comm _ _)
  conv_lhs =>
    rw [← map_pow, hsplit, add_pow_char, mul_pow, ← Polynomial.C_pow, ZMod.pow_card, map_add]
  have hzero : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p})
      (Polynomial.X ^ p * f.divX ^ p) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨f.divX ^ p, rfl⟩
  rw [hzero, add_zero]
  let ψ : ZMod p →+* TruncPolyModP p :=
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p})).comp Polynomial.C
  exact RingHom.congr_fun (Subsingleton.elim ψ (ZMod.castHom dvd_rfl (TruncPolyModP p))) (f.coeff 0)

/-- Frobenius `u ↦ u ^ p` on `TruncPolyModP p = (ZMod p)[X] ⧸ (X^p)` is not surjective. -/
theorem not_surjective_frobenius_truncPolyModP :
    ¬Function.Surjective (frobenius (TruncPolyModP p) p) := fun hsurj ↦ by
  obtain ⟨y, hy⟩ := hsurj (Ideal.Quotient.mk _ Polynomial.X)
  obtain ⟨c, hc⟩ := pow_p_truncPolyModP_eq_cast p y
  exact barX_ne_in_zmod_range p ⟨c, hc.symm.trans hy⟩

private noncomputable def modPTruncPolyEquiv : ModP (TruncPolyModP p) p ≃+* TruncPolyModP p :=
  (Ideal.quotEquivOfEq (by simp : Ideal.span {(p : TruncPolyModP p)} = ⊥)).trans
    (RingEquiv.quotientBot (TruncPolyModP p))

/-- Bijectivity of `ZMod.castHom` into `PreTilt (TruncPolyModP p) p`. -/
theorem bijective_zmodCast_preTilt_truncPolyModP :
    Function.Bijective (ZMod.castHom dvd_rfl (PreTilt (TruncPolyModP p) p)) := by
  have : Nontrivial (PreTilt (TruncPolyModP p) p) := nontrivial_preTilt (TruncPolyModP p) p
  let φ : ZMod p →+* PreTilt (TruncPolyModP p) p := ZMod.castHom dvd_rfl _
  refine ⟨φ.injective, fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := pow_p_truncPolyModP_eq_cast p (modPTruncPolyEquiv p (PreTilt.coeff 1 x))
  refine ⟨c, preTilt_ext fun n ↦ ?_⟩
  obtain ⟨cₙ, hcₙ⟩ := pow_p_truncPolyModP_eq_cast p (modPTruncPolyEquiv p (PreTilt.coeff (n + 1) x))
  have hxn : modPTruncPolyEquiv p (PreTilt.coeff n x) =
      ZMod.castHom dvd_rfl (TruncPolyModP p) cₙ := by
    rw [← PreTilt.coeff_pow_p x n, map_pow, hcₙ]
  have hc_eq : cₙ = c := by
    have hpow := congrArg (modPTruncPolyEquiv p) (coeff_pow_p_pow_zero x n)
    rw [map_pow, hxn, ← map_pow, ZMod.pow_card_pow, ← PreTilt.coeff_pow_p x 0, map_pow, hc] at hpow
    have : Nontrivial (TruncPolyModP p) := nontrivial_truncPolyModP p
    exact (ZMod.castHom dvd_rfl (TruncPolyModP p)).injective hpow
  rw [hc_eq] at hxn
  apply (modPTruncPolyEquiv p).injective
  rw [hxn]
  exact RingHom.congr_fun
    (Subsingleton.elim ((modPTruncPolyEquiv p).toRingHom.comp ((PreTilt.coeff n).comp φ)) _) c

/-- The tilt `PreTilt (TruncPolyModP p) p` of `(ZMod p)[X] ⧸ (X^p)` collapses to `ZMod p`. -/
@[expose] noncomputable def preTiltTruncPolyModPEquiv : PreTilt (TruncPolyModP p) p ≃+* ZMod p :=
  (RingEquiv.ofBijective (ZMod.castHom dvd_rfl (PreTilt (TruncPolyModP p) p))
    (bijective_zmodCast_preTilt_truncPolyModP p)).symm

/-- Fontaine's period map `WittVector.fontaineTheta (TruncPolyModP p) p` is not surjective. -/
theorem not_surjective_fontaineTheta_truncPolyModP :
    ¬Function.Surjective (WittVector.fontaineTheta (TruncPolyModP p) p) := fun hsurj ↦ by
  obtain ⟨w, hw⟩ := hsurj (Ideal.Quotient.mk _ Polynomial.X)
  have hmk := WittVector.mk_fontaineTheta w
  rw [hw, ← PreTilt.coeff_pow_p (w.coeff 0) 0] at hmk
  have hmap := congrArg (modPTruncPolyEquiv p) hmk
  rw [map_pow] at hmap
  obtain ⟨c, hc⟩ :=
    pow_p_truncPolyModP_eq_cast p (modPTruncPolyEquiv p (PreTilt.coeff 1 (w.coeff 0)))
  have hX : modPTruncPolyEquiv p
      (Ideal.Quotient.mk (Ideal.span {(p : TruncPolyModP p)})
        (Ideal.Quotient.mk _ Polynomial.X)) = Ideal.Quotient.mk _ Polynomial.X := rfl
  rw [hX, hc] at hmap
  exact barX_ne_in_zmod_range p ⟨c, hmap.symm⟩
end TruncPolyCounterexample
end PaperLib.FontaineTheory.TiltPerfection
