/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.DeRhamFiltration
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.DeRhamValuation
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.FontaineLogUniformizer
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.ThetaKernel
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.TiltPerfection

import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Tilting, Fontaine's Witt Period Map $\theta$, and Filtered Ring $\mathbb{B}_{\mathrm{dR}}^+$

Under standard Lean axioms, this module synthesizes the unified graduate-textbook interface and
end-to-end theorems connecting characteristic-$p$ tilting $R^\flat$, Fontaine's Witt period ring
$A_{\mathrm{inf}}(R) = W(R^\flat)$, the $(p)$-adically continuous period homomorphism $\theta_R$,
the complete discrete valuation ring $\mathbb{B}_{\mathrm{dR}}^+(R)$ with fraction field
$\mathbb{B}_{\mathrm{dR}}(R)$, and Fontaine's logarithmic uniformizer $t = \log([\varepsilon])$
carrying the full $\mathbb{Z}_p^\times$-linear Galois cyclotomic action $g(t) = \chi(g) \cdot t$:

1. **Unified tilting, $A_{\mathrm{inf}}(R) = W(R^\flat)$, bijective Frobenius, and $\theta_R$**:
   `TiltRing`, `AInfRing`, `AInfInvertP`, `tiltRingHom`, `ainfRingHom`, `ainfFrobeniusEquiv`,
   `thetaRingHom`, `thetaInvertPRingHom`, and `bDeRhamPlusPadicIntHom`, with perfection,
   compatible root-system equivalence, uniqueness, $(p)$-adic continuity, and Galois equivariance.
2. **Infinitesimal jet $(p)$-regularity, $(p)$-adic separatedness, and $\mathbb{Z}_p$-linear
   cyclotomic scaling of $t = \log([\varepsilon])$**: $p$-torsion-freeness and $(p)$-adic
   Hausdorffness of $A_{\mathrm{inf}}(R) / (\xi^k)$, injectivity into
   $A_{\mathrm{inf}}(R)[1/p] / (\xi^k)$, $t(\varepsilon^a) = \iota_{\mathbb{Z}_p}(a) t(\varepsilon)$
   for all $a \in \mathbb{Z}_p$, and $g(t) = \chi(g)\,t$ on $\mathbb{B}_{\mathrm{dR}}^+$ and
   $\mathbb{B}_{\mathrm{dR}}$.
3. **End-to-end DVR, logarithmic uniformizer, and Hodge--Tate twists of $\mathbb{B}_{\mathrm{dR}}^+$
   and $\mathbb{B}_{\mathrm{dR}}$**: characteristic-zero DVR structure, irreducibility of
   $t = \log([\varepsilon])$, $\mathrm{Fil}^k \mathbb{B}_{\mathrm{dR}}^+(R) = (t^k)$,
   $\mathbb{B}_{\mathrm{dR}}(R) \simeq \mathbb{B}_{\mathrm{dR}}^+(R)[1/t]$, residue field
   $\simeq R[1/p]$, and one-dimensional Hodge--Tate graded twists.
4. **Unconditional classical instantiation on $\mathcal{O}_{\mathbb{C}_p}$**: $(p)$-adic
   completeness, $p$-th root surjectivity, $\mathcal{O}_{\mathbb{C}_p}[1/p] \simeq \mathbb{C}_p$,
   surjectivity and associated generators $(\xi_p) = (\xi_{\mathrm{cyc}})$ of $\ker(\theta)$,
   maximality of $\ker(\theta_{1/p})$, DVR structure of
   $\mathbb{B}_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_p})$ with residue field $\mathbb{C}_p$,
   field structure of $\mathbb{B}_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_p})$, and existence of an
   irreducible uniformizer $t = \log([\varepsilon])$.
5. **Unramified degeneration on $\mathbb{Z}_p$ and hypothesis-sharpness suite**: vanishing of $t$
   and field collapse $\mathbb{B}_{\mathrm{dR}}^+(\mathbb{Z}_p) \simeq \mathbb{Q}_p$, failure of
   $\theta$-surjectivity on $\widehat{\mathbb{Z}_p[T]}_p$ and $\mathbb{F}_p[T]/(T^p)$, failure of
   kernel generation for $\xi^2$ and $p\xi$ on $\mathcal{O}_{\mathbb{C}_p}$, failure of DVR
   structure on $\mathbb{Z}[\![X]\!]$, and non-integrality of $\log(1 + X)$ over $\mathbb{Z}[1/p]$.

## References

* J.-M. Fontaine, *Le corps des périodes $p$-adiques*, Astérisque 223 (1994), 59–111.
* O. Brinon and B. Conrad, *CMI Summer School Notes on $p$-Adic Hodge Theory* (2009).
* L. Berger, *An introduction to the theory of $p$-adic representations*, Astérisque 298 (2004),
  1–60.
-/

public section

universe u v

open Ideal Polynomial WittVector
open scoped nonZeroDivisors TensorProduct

namespace PaperLib.FontaineTheory

open scoped PaperLib.FontaineTheory.DeRhamValuation PaperLib.FontaineTheory.FontaineLog

/-! ### 1. Unified Tilting, Witt Infinitesimal Period Ring `A_inf(R)`, Frobenius, and `θ_R` -/

/-- The integral perfection tilt `R♭ = PreTilt R p` of a commutative ring `R` at a prime `p`. -/
abbrev TiltRing (p : ℕ) (R : Type u) [CommRing R] : Type u := PreTilt R p

/-- Fontaine's Witt infinitesimal period ring `A_inf(R) = W(R♭)` over `TiltRing p R`. -/
abbrev AInfRing (p : ℕ) (R : Type u) [CommRing R] : Type u := WittVector p (TiltRing p R)

/-- Rationalized Witt infinitesimal period ring `A_inf(R)[1/p] = Localization.Away (p : W(R♭))`. -/
abbrev AInfInvertP (p : ℕ) (R : Type u) [CommRing R] [Fact p.Prime] [Fact ¬IsUnit (p : R)] :
    Type u :=
  Localization.Away (p : AInfRing p R)

section UnifiedAInfAndTheta
variable (p : ℕ) [Fact p.Prime]

section FunctorialMaps
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]

/-- Functorial ring homomorphism `R♭ →+* S♭` on integral tilts induced by `f : R →+* S`. -/
@[expose]
def tiltRingHom (f : R →+* S) : TiltRing p R →+* TiltRing p S := TiltPerfection.preTiltRingHom p f

/-- Coordinate projection formula for `tiltRingHom p f` on mod-`p` residue classes. -/
theorem coeff_tiltRingHom_mk (f : R →+* S) (n : ℕ) {x : TiltRing p R} {r : R}
    (hr : PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {(p : R)}) r) :
    PreTilt.coeff n (tiltRingHom p f x) = Ideal.Quotient.mk (Ideal.span {(p : S)}) (f r) :=
  TiltPerfection.coeff_preTiltRingHom_mk p f n hr

/-- Untilt naturality `(f♭(x))♯ = f(x♯)` for `tiltRingHom` over `(p)`-adically complete rings. -/
@[simp]
theorem untilt_tiltRingHom [IsAdicComplete (Ideal.span {(p : R)}) R]
    [IsAdicComplete (Ideal.span {(p : S)}) S] (f : R →+* S) (x : TiltRing p R) :
    (tiltRingHom p f x).untilt = f x.untilt := TiltPerfection.untilt_preTiltRingHom p f x

/-- Functorial Witt ring homomorphism `A_inf(R) →+* A_inf(S)` induced by `f : R →+* S`. -/
@[expose] noncomputable def ainfRingHom (f : R →+* S) : AInfRing p R →+* AInfRing p S :=
  TiltPerfection.wittPreTiltRingHom p f

/-- `ainfRingHom p f` maps Teichmüller lifts `[x]` to `[tiltRingHom p f x]`. -/
@[simp]
theorem ainfRingHom_teichmuller (f : R →+* S) (x : TiltRing p R) :
    ainfRingHom p f (WittVector.teichmuller p x) = WittVector.teichmuller p (tiltRingHom p f x) :=
  WittVector.map_teichmuller p (tiltRingHom p f) x

/-- On Witt coordinates, `(ainfRingHom p f w).coeff n = tiltRingHom p f (w.coeff n)`. -/
@[simp]
theorem coeff_ainfRingHom (f : R →+* S) (w : AInfRing p R) (n : ℕ) :
    (ainfRingHom p f w).coeff n = tiltRingHom p f (w.coeff n) :=
  WittVector.map_coeff (tiltRingHom p f) w n
end FunctorialMaps

/-- Bijective Witt Frobenius ring automorphism `φ : A_inf(R) ≃+* A_inf(R)`. -/
@[expose] noncomputable def ainfFrobeniusEquiv (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] :
    AInfRing p R ≃+* AInfRing p R := PadicHodge.ainfFrobeniusEquiv p R

/-- `ainfFrobeniusEquiv p R` agrees pointwise with `WittVector.frobenius`. -/
theorem ainfFrobeniusEquiv_apply {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
    (w : AInfRing p R) : ainfFrobeniusEquiv p R w = WittVector.frobenius w := by
  ext n
  rw [ainfFrobeniusEquiv, PadicHodge.coeff_ainfFrobeniusEquiv, WittVector.coeff_frobenius_charP]

/-- `ainfFrobeniusEquiv p R` maps Teichmüller lifts `[x]` to `[x ^ p]`. -/
@[simp]
theorem ainfFrobeniusEquiv_teichmuller {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
    (x : TiltRing p R) :
    ainfFrobeniusEquiv p R (WittVector.teichmuller p x) = WittVector.teichmuller p (x ^ p) :=
  PadicHodge.ainfFrobeniusEquiv_teichmuller x

/-- On Witt coordinates, `(ainfFrobeniusEquiv p R w).coeff n = (w.coeff n) ^ p`. -/
@[simp]
theorem coeff_ainfFrobeniusEquiv {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
    (w : AInfRing p R) (n : ℕ) : (ainfFrobeniusEquiv p R w).coeff n = (w.coeff n) ^ p :=
  PadicHodge.coeff_ainfFrobeniusEquiv w n

/-- `ainfFrobeniusEquiv` commutes with `ainfRingHom p f` for every `f : R →+* S`. -/
theorem ainfFrobeniusEquiv_ainfRingHom {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] (f : R →+* S) (w : AInfRing p R) :
    ainfFrobeniusEquiv p S (ainfRingHom p f w) = ainfRingHom p f (ainfFrobeniusEquiv p R w) := by
  refine WittVector.ext fun n ↦ ?_
  rw [coeff_ainfFrobeniusEquiv, coeff_ainfRingHom, coeff_ainfRingHom,
    coeff_ainfFrobeniusEquiv, map_pow]

section CompleteRingAPI
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]

variable (R) in
/-- Fontaine's Witt period homomorphism `θ_R : A_inf(R) →+* R` on a `(p)`-adically complete ring. -/
@[expose] noncomputable def thetaRingHom : AInfRing p R →+* R := WittVector.fontaineTheta R p

/-- Definitional agreement of `thetaRingHom p R` with `WittVector.fontaineTheta R p`. -/
theorem thetaRingHom_apply (w : AInfRing p R) :
    thetaRingHom p R w = WittVector.fontaineTheta R p w := rfl

/-- `thetaRingHom p R` evaluates Teichmüller lifts `[x]` to `x.untilt`. -/
@[simp]
theorem thetaRingHom_teichmuller (x : TiltRing p R) :
    thetaRingHom p R (WittVector.teichmuller p x) = x.untilt :=
  WittVector.fontaineTheta_teichmuller x

variable (R) in
/-- Fontaine's localized period homomorphism `θ_{R,1/p} : A_inf(R)[1/p] →+* R[1/p]`. -/
@[expose] noncomputable def thetaInvertPRingHom : AInfInvertP p R →+* Localization.Away (p : R) :=
  fontaineThetaInvertP R p

/-- Definitional agreement of `thetaInvertPRingHom p R` with `fontaineThetaInvertP R p`. -/
theorem thetaInvertPRingHom_apply (z : AInfInvertP p R) :
    thetaInvertPRingHom p R z = fontaineThetaInvertP R p z := rfl

/-- Compatibility of `thetaInvertPRingHom p R` with `thetaRingHom p R` along `algebraMap`. -/
@[simp]
theorem thetaInvertPRingHom_algebraMap (w : AInfRing p R) :
    thetaInvertPRingHom p R (algebraMap (AInfRing p R) (AInfInvertP p R) w) =
      algebraMap R (Localization.Away (p : R)) (thetaRingHom p R w) :=
  ThetaKernel.fontaineThetaInvertP_algebraMap_eq w

variable (R) in
/-- Canonical ring homomorphism `ℤ_[p] →+* BDeRhamPlus R p` via `ℤ_[p] ≃ W(𝔽_p) → A_inf(R)`. -/
@[expose] noncomputable def bDeRhamPlusPadicIntHom : ℤ_[p] →+* BDeRhamPlus R p :=
  (algebraMap (AInfInvertP p R) (BDeRhamPlus R p)).comp
    ((algebraMap (AInfRing p R) (AInfInvertP p R)).comp (PadicHodge.padicIntToAinf p R))

/-- Unfolding formula for `bDeRhamPlusPadicIntHom p R`. -/
@[simp]
theorem bDeRhamPlusPadicIntHom_apply (a : ℤ_[p]) :
    bDeRhamPlusPadicIntHom p R a =
      algebraMap (AInfInvertP p R) (BDeRhamPlus R p)
        (algebraMap (AInfRing p R) (AInfInvertP p R) (PadicHodge.padicIntToAinf p R a)) := rfl

variable (R) in
/-- Perfection, reducedness, nontriviality, and compatible `p`-power root-system equivalence for
`TiltRing p R`. -/
theorem tiltRing_perfect_and_compatibleRoots :
    IsReduced (TiltRing p R) ∧
      Nontrivial (TiltRing p R) ∧
      Function.Bijective (_root_.frobenius (TiltRing p R) p) ∧
      (∀ r : TiltPerfection.CompatibleRootSystem R p,
        (TiltPerfection.compatibleRootEquivPreTilt R p r).untilt =
          TiltPerfection.rootCoord p 0 r) ∧
      (∀ (x : TiltRing p R) (n : ℕ),
        TiltPerfection.rootCoord p n ((TiltPerfection.compatibleRootEquivPreTilt R p).symm x) =
          (((frobeniusEquiv (TiltRing p R) p).symm^[n]) x).untilt) :=
  ⟨TiltPerfection.isReduced_preTilt R p, TiltPerfection.nontrivial_preTilt R p,
    PerfectRing.bijective_frobenius, fun r ↦ TiltPerfection.untilt_toPreTilt r,
    fun x n ↦ TiltPerfection.rootCoord_compatibleRootEquivPreTilt_symm x n⟩

variable (R) in
/-- Uniqueness on Teichmüller lifts, `(p)`-adic continuity, and truncated Teichmüller expansion of
`thetaRingHom p R`. -/
theorem thetaRingHom_unique_and_continuous :
    (∀ φ : AInfRing p R →+* R,
      (∀ x : TiltRing p R, φ (WittVector.teichmuller p x) = x.untilt) → φ = thetaRingHom p R) ∧
      @Continuous (AInfRing p R) R
        (Ideal.adicTopology (Ideal.span {(p : AInfRing p R)}))
        (Ideal.adicTopology (Ideal.span {(p : R)})) (thetaRingHom p R) ∧
      (∀ (w : AInfRing p R) (n : ℕ),
        (p : R) ^ (n + 1) ∣
          thetaRingHom p R w -
            ∑ i ≤ n,
              (((frobeniusEquiv (TiltRing p R) p).symm ^ i) (w.coeff i)).untilt * (p : R) ^ i) :=
  ⟨fun φ hφ ↦ ThetaKernel.eq_fontaineTheta_of_apply_teichmuller φ hφ,
    ThetaKernel.continuous_fontaineTheta_adic,
    fun w n ↦ ThetaKernel.fontaineTheta_dvd_sub_teichmuller_sum w n⟩

end CompleteRingAPI

/-- Mod-`p` Frobenius compatibility `θ_R(φ(w)) ≡ θ_R(w)^p (mod p)` and functoriality
`θ_S(A_inf(f)(w)) = f(θ_R(w))` of `thetaRingHom`. -/
theorem thetaRingHom_frobenius_and_functorial {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (f : R →+* S) (w : AInfRing p R) :
    Ideal.Quotient.mk (Ideal.span {(p : R)}) (thetaRingHom p R (ainfFrobeniusEquiv p R w)) =
      Ideal.Quotient.mk (Ideal.span {(p : R)}) (thetaRingHom p R w ^ p) ∧
      thetaRingHom p S (ainfRingHom p f w) = f (thetaRingHom p R w) := by
  refine ⟨?_, TiltPerfection.fontaineTheta_wittPreTiltRingHom p f w⟩
  rw [ainfFrobeniusEquiv_apply, thetaRingHom_apply, thetaRingHom_apply,
    ThetaKernel.mk_fontaineTheta_frobenius]

/-- Surjectivity of `thetaRingHom` and `thetaInvertPRingHom` under mod-`p` Frobenius surjectivity,
together with Galois equivariance and cyclotomic Teichmüller scaling `g([ε]) = [ε]^{χ(g)}`. -/
theorem thetaRingHom_surjective_and_galois {G : Type*} {R : Type u} [Group G] [CommRing R]
    [Fact ¬IsUnit (p : R)] [MulSemiringAction G R] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p))
    (ζ : TiltPerfection.CompatibleRootSystem R p)
    (hζ : TiltPerfection.IsCyclotomicRootSystem p ζ) (χ : G →* ℤ_[p]ˣ)
    (hact : ∀ (g : G) (n : ℕ),
      g • TiltPerfection.rootCoord p n ζ =
        (TiltPerfection.rootCoord p n ζ) ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val) :
    Function.Surjective (thetaRingHom p R) ∧
      Function.Surjective (thetaInvertPRingHom p R) ∧
      (∀ (g : G) (w : AInfRing p R),
        thetaRingHom p R (TiltPerfection.wittPreTiltGalEquiv p G R g w) =
          g • thetaRingHom p R w) ∧
      (∀ g : G,
        TiltPerfection.wittPreTiltGalEquiv p G R g
          (WittVector.teichmuller p (TiltPerfection.toPreTilt p ζ)) =
          TiltPerfection.teichmullerEpsPadicPow p ζ hζ (χ g : ℤ_[p])) :=
  ⟨(ThetaKernel.surjective_fontaineTheta_and_invertP hF).1,
    (ThetaKernel.surjective_fontaineTheta_and_invertP hF).2,
    fun g w ↦ TiltPerfection.fontaineTheta_wittPreTiltGalEquiv p g w,
    fun g ↦ TiltPerfection.wittPreTiltGalEquiv_teichmuller_cyclotomic p ζ hζ χ hact g⟩

/-- Pointwise Galois invariance of the canonical `ℤ_[p]`-embedding into `BDeRhamPlus R p`. -/
theorem bDeRhamPlusGaloisEquiv_bDeRhamPlusPadicIntHom {G : Type*} {R : Type u}
    [Group G] [CommRing R] [Fact ¬IsUnit (p : R)] [MulSemiringAction G R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (g : G) (a : ℤ_[p]) :
    DeRhamValuation.bDeRhamPlusGaloisEquiv p G R g (bDeRhamPlusPadicIntHom p R a) =
      bDeRhamPlusPadicIntHom p R a := by
  have hainf : PadicHodge.ainfGaloisEquiv p G R g (PadicHodge.padicIntToAinf p R a) =
      PadicHodge.padicIntToAinf p R a := by
    refine WittVector.ext fun n ↦ ?_
    change PadicHodge.periodTiltMap p (MulSemiringAction.toRingHom G R g)
        (ZMod.castHom dvd_rfl (TiltRing p R) ((WittVector.fromPadicInt p a).coeff n)) =
      ZMod.castHom dvd_rfl (TiltRing p R) ((WittVector.fromPadicInt p a).coeff n)
    exact RingHom.congr_fun
      (RingHom.ext_zmod
        ((PadicHodge.periodTiltMap p (MulSemiringAction.toRingHom G R g)).comp
          (ZMod.castHom dvd_rfl (TiltRing p R)))
        (ZMod.castHom dvd_rfl (TiltRing p R)))
      ((WittVector.fromPadicInt p a).coeff n)
  rw [bDeRhamPlusPadicIntHom_apply]
  change DeRhamValuation.bDeRhamPlusGaloisEquiv p G R g
      (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _
        (algebraMap (AInfRing p R) (AInfInvertP p R) (PadicHodge.padicIntToAinf p R a))) = _
  rw [DeRhamValuation.bDeRhamPlusGaloisEquiv_of, DeRhamValuation.wittInvPGaloisEquiv_algebraMap,
    hainf]
  rfl

end UnifiedAInfAndTheta

/-! ### 2. Jet `(p)`-Regularity, `(p)`-Adic Separatedness, and `ℤ_[p]`-Linear Cyclotomic Law -/

section JetHausdorffAndCyclotomicScaling

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

omit [IsAdicComplete (Ideal.span {(p : R)}) R] in
private lemma xi_mem_nonZeroDivisors_of_isDistinguished {ξ : AInfRing p R}
    (hξ : WittVector.IsDistinguished ξ) : ξ ∈ (AInfRing p R)⁰ := by
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ
  have heq : ξ = ThetaKernel.xiOfUntiltAssoc (ξ.coeff 0) (-u) := by
    conv_lhs => rw [hu]
    rw [ThetaKernel.xiOfUntiltAssoc_def, Units.val_neg, mul_neg, sub_neg_eq_add]
  rw [heq]
  exact ThetaKernel.xiOfUntiltAssoc_mem_nonZeroDivisors (ξ.coeff 0) (-u)

/-- **Infinitesimal jet `p`-torsion-freeness**: if `(p : R) ∈ R⁰`, `ξ` is distinguished, and
`ker(θ_R) = (ξ)`, then `(p : AInfRing p R) ^ m * y ∈ (ξ ^ k)` implies `y ∈ (ξ ^ k)` for all
`k, m : ℕ`. -/
theorem thetaJet_mem_span_of_p_pow_mul_mem (hp_reg : (p : R) ∈ R⁰) {ξ : AInfRing p R}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ_ker : RingHom.ker (WittVector.fontaineTheta R p) = Ideal.span {ξ}) :
    ∀ {k m : ℕ} {y : AInfRing p R},
      (p : AInfRing p R) ^ m * y ∈ Ideal.span {ξ ^ k} → y ∈ Ideal.span {ξ ^ k} := by
  have hreg_xi : ξ ∈ (AInfRing p R)⁰ := xi_mem_nonZeroDivisors_of_isDistinguished hξ_dist
  have hone : ∀ {k : ℕ} {y : AInfRing p R},
      (p : AInfRing p R) * y ∈ Ideal.span {ξ ^ k} → y ∈ Ideal.span {ξ ^ k} := by
    intro k
    induction k with
    | zero =>
      intro y _
      rw [pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
    | succ k ih =>
      intro y hpy
      have hle : Ideal.span {ξ ^ (k + 1)} ≤ Ideal.span {ξ ^ k} := by
        rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
        exact Ideal.pow_le_pow_right (Nat.le_succ k)
      obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton.mp (ih (hle hpy))
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hpy
      have hcancel : (p : AInfRing p R) * y' - ξ * c = 0 :=
        mem_nonZeroDivisors_iff_left.mp (Submonoid.pow_mem _ hreg_xi k) _ (by
          rw [pow_succ] at hc
          linear_combination -hy' * (p : AInfRing p R) + hc)
      have hpy'_ker : (p : AInfRing p R) * y' ∈ RingHom.ker (WittVector.fontaineTheta R p) := by
        rw [hξ_ker, Ideal.mem_span_singleton]
        exact ⟨c, sub_eq_zero.mp hcancel⟩
      rw [RingHom.mem_ker, map_mul, map_natCast] at hpy'_ker
      have hy'_ker : y' ∈ Ideal.span {ξ} := by
        rw [← hξ_ker, RingHom.mem_ker]
        exact mem_nonZeroDivisors_iff_left.mp hp_reg _ hpy'_ker
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy'_ker
      exact Ideal.mem_span_singleton.mpr ⟨z, by
        rw [hy', hz, pow_succ]
        ring⟩
  intro k m
  induction m with
  | zero =>
    intro y hy
    simpa using hy
  | succ m ihm =>
    intro y hy
    rw [pow_succ, mul_assoc] at hy
    exact hone (ihm hy)

/-- **Injectivity of jet localization**: under `(p : R) ∈ R⁰` and distinguished `ker(θ_R) = (ξ)`,
an element `w : AInfRing p R` maps into `(ker θ_{R,1/p}) ^ k` in `AInfInvertP p R` if and only if
`w ∈ Ideal.span {ξ ^ k}`. -/
theorem thetaJet_injective_to_invertP (hp_reg : (p : R) ∈ R⁰) {ξ : AInfRing p R}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ_ker : RingHom.ker (WittVector.fontaineTheta R p) = Ideal.span {ξ})
    (k : ℕ) (w : AInfRing p R) :
    algebraMap (AInfRing p R) (AInfInvertP p R) w ∈
        (RingHom.ker (fontaineThetaInvertP R p)) ^ k ↔
      w ∈ Ideal.span {ξ ^ k} := by
  have hkerQ := ThetaKernel.ker_fontaineThetaInvertP_eq_span_xi hξ_ker
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [hkerQ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hw
    obtain ⟨z, hz⟩ := hw
    obtain ⟨r, u, hru⟩ := IsLocalization.Away.surj (p : AInfRing p R) z
    let φ := algebraMap (AInfRing p R) (AInfInvertP p R)
    have hz' : φ w = φ ξ ^ k * z := hz
    have hru' : z * φ p ^ r = φ u := hru
    have heq_loc : φ ((p : AInfRing p R) ^ r * w) = φ (ξ ^ k * u) := by
      rw [map_mul, map_pow, map_mul, map_pow, hz', ← hru']
      ring
    obtain ⟨s, hs⟩ := IsLocalization.Away.exists_of_eq (p : AInfRing p R) heq_loc
    have hp_cancel : ∀ (t : ℕ) (x : AInfRing p R),
        (p : AInfRing p R) ^ t * x = 0 → x = 0 := by
      intro t
      induction t with
      | zero =>
        intro x hx
        simpa using hx
      | succ t iht =>
        intro x hx
        rw [pow_succ, mul_assoc] at hx
        have hstep : x * (p : AInfRing p R) = 0 := by
          rw [mul_comm]
          exact iht _ hx
        exact WittVector.eq_zero_of_p_mul_eq_zero x hstep
    have hsub0 : (p : AInfRing p R) ^ r * w - ξ ^ k * u = 0 :=
      hp_cancel s _ (by rw [mul_sub, hs, sub_self])
    exact thetaJet_mem_span_of_p_pow_mul_mem hp_reg hξ_dist hξ_ker
      (Ideal.mem_span_singleton.mpr ⟨u, sub_eq_zero.mp hsub0⟩)
  · rw [hkerQ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hw
    exact ⟨algebraMap (AInfRing p R) (AInfInvertP p R) c, by rw [map_mul, map_pow]⟩

/-- **Infinitesimal jet `(p)`-adic separatedness**: if `(p : R) ∈ R⁰`, `ξ` is distinguished, and
`ker(θ_R) = (ξ)`, then any `x : AInfRing p R` congruent modulo `ξ ^ k` to multiples of `p ^ m` for
every `m : ℕ` lies in `Ideal.span {ξ ^ k}`. -/
theorem thetaJet_p_adic_hausdorff (hp_reg : (p : R) ∈ R⁰) {ξ : AInfRing p R}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ_ker : RingHom.ker (WittVector.fontaineTheta R p) = Ideal.span {ξ}) (k : ℕ)
    {x : AInfRing p R}
    (hx : ∀ m : ℕ, ∃ y : AInfRing p R, x - (p : AInfRing p R) ^ m * y ∈ Ideal.span {ξ ^ k}) :
    x ∈ Ideal.span {ξ ^ k} := by
  have hreg_xi : ξ ∈ (AInfRing p R)⁰ := xi_mem_nonZeroDivisors_of_isDistinguished hξ_dist
  induction k with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one]
    exact Submodule.mem_top
  | succ k ih =>
    have hle : Ideal.span {ξ ^ (k + 1)} ≤ Ideal.span {ξ ^ k} := by
      rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
      exact Ideal.pow_le_pow_right (Nat.le_succ k)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp
      (ih fun m ↦ let ⟨y, hy⟩ := hx m
        ⟨y, hle hy⟩)
    have hw0 : WittVector.fontaineTheta R p w = 0 := by
      refine IsHausdorff.haus (I := Ideal.span {(p : R)}) inferInstance _ fun m ↦ ?_
      rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      obtain ⟨y, hy⟩ := hx m
      have hpy_mem : (p : AInfRing p R) ^ m * y ∈ Ideal.span {ξ ^ k} := by
        have hdiff : ξ ^ k * w - (ξ ^ k * w - (p : AInfRing p R) ^ m * y) =
            (p : AInfRing p R) ^ m * y := by ring
        rw [← hdiff]
        exact Ideal.sub_mem _ (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩) (hle hy)
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
        (thetaJet_mem_span_of_p_pow_mul_mem hp_reg hξ_dist hξ_ker hpy_mem)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy
      have hcancel : w - (p : AInfRing p R) ^ m * z - ξ * c = 0 :=
        mem_nonZeroDivisors_iff_left.mp (Submonoid.pow_mem _ hreg_xi k) _ (by
          rw [pow_succ] at hc
          linear_combination hc + (p : AInfRing p R) ^ m * hz)
      have hw_ker : w - (p : AInfRing p R) ^ m * z ∈
          RingHom.ker (WittVector.fontaineTheta R p) := by
        rw [hξ_ker, Ideal.mem_span_singleton]
        exact ⟨c, sub_eq_zero.mp hcancel⟩
      rw [RingHom.mem_ker, map_sub, map_mul, map_pow, map_natCast] at hw_ker
      exact ⟨WittVector.fontaineTheta R p z, sub_eq_zero.mp hw_ker⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (by
      rw [← hξ_ker, RingHom.mem_ker]
      exact hw0)
    exact Ideal.mem_span_singleton.mpr ⟨u, by
      rw [pow_succ]
      ring⟩

/-- Agreement between `DeRhamValuation.bDeRhamPlusGaloisEquiv` and `FontaineLog.bDeRhamPlusMap`. -/
theorem bDeRhamPlusGaloisEquiv_eq_bDeRhamPlusMap {G : Type*} [Group G] [MulSemiringAction G R]
    (g : G) (x : BDeRhamPlus R p) :
    DeRhamValuation.bDeRhamPlusGaloisEquiv p G R g x =
      FontaineLog.bDeRhamPlusMap p (MulSemiringAction.toRingHom G R g) x := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  let fg := MulSemiringAction.toRingHom G R g
  have hwitt : ∀ w : AInfRing p R,
      PadicHodge.ainfGaloisEquiv p G R g w = WittVector.map (FontaineLog.preTiltMap p fg) w :=
    fun w ↦ WittVector.ext fun n ↦ Perfection.ext fun m ↦ rfl
  have hloc : (DeRhamValuation.wittInvPGaloisEquiv p G R g).toRingHom =
      Localization.awayLift
        ((algebraMap (AInfRing p R) (AInfInvertP p R)).comp
          (WittVector.map (FontaineLog.preTiltMap p fg)))
        (p : AInfRing p R)
        (by simpa using IsLocalization.Away.algebraMap_isUnit (p : AInfRing p R)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : AInfRing p R))
    ext w
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      DeRhamValuation.wittInvPGaloisEquiv_algebraMap, hwitt w, RingHom.comp_apply,
      Localization.awayLift, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  refine AdicCompletion.ext_evalₐ (I := I) fun k ↦ ?_
  have hev1 := DeRhamValuation.evalₐ_bDeRhamPlusGaloisEquiv p G R g k x
  have hev2 := FontaineLog.evalₐ_adicMapAlgHom I I
    { (Localization.awayLift
        ((algebraMap (AInfRing p R) (AInfInvertP p R)).comp
          (WittVector.map (FontaineLog.preTiltMap p fg)))
        (p : AInfRing p R)
        (by simpa using IsLocalization.Away.algebraMap_isUnit (p : AInfRing p R))) with
      commutes' := fun q ↦ RingHom.map_rat_algebraMap _ q }
    (fun _ hz ↦ FontaineLog.awayLift_preTiltMap_mem_ker p fg hz) k x
  refine hev1.trans (Eq.trans ?_ hev2.symm)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I k x)
  rw [← hz, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk (I ^ k)) (RingHom.congr_fun hloc z)

private lemma pow_eq_of_modeq_of_pow_one {M : Type*} [Monoid M] {z : M} {q u v : ℕ}
    (hz : z ^ q = 1) (huv : u ≡ v [MOD q]) : z ^ u = z ^ v := by
  have hmod : ∀ m : ℕ, z ^ m = z ^ (m % q) := fun m ↦ by
    conv_lhs => rw [← Nat.mod_add_div m q]
    rw [pow_add, pow_mul, hz, one_pow, mul_one]
  rw [hmod u, hmod v, huv]

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- A `p`-adic integer power `ζ^a` of a cyclotomic root system remains cyclotomic. -/
theorem cyclotomicPadicPow_isCyclotomic (ζ : TiltPerfection.CompatibleRootSystem R p)
    (hζ : TiltPerfection.IsCyclotomicRootSystem p ζ) (a : ℤ_[p]) :
    TiltPerfection.IsCyclotomicRootSystem p (TiltPerfection.cyclotomicPadicPow p ζ hζ a) := by
  rw [TiltPerfection.isCyclotomicRootSystem_iff, TiltPerfection.rootCoord_cyclotomicPadicPow, hζ,
    one_pow]

omit [IsAdicComplete (Ideal.span {(p : R)}) R] in
private lemma epsPadicPow_p_pow_mul (ζ : TiltPerfection.CompatibleRootSystem R p)
    (hζ : TiltPerfection.IsCyclotomicRootSystem p ζ) (m : ℕ) (b : ℤ_[p]) :
    TiltPerfection.epsPadicPow p ζ hζ ((p : ℤ_[p]) ^ m * b) =
      (TiltPerfection.epsPadicPow p ζ hζ b) ^ (p ^ m) := by
  have hroot : TiltPerfection.cyclotomicPadicPow p ζ hζ ((p : ℤ_[p]) ^ m * b) =
      (TiltPerfection.cyclotomicPadicPow p ζ hζ b) ^ (p ^ m) := by
    refine Perfection.extMonoid fun n ↦ ?_
    change TiltPerfection.rootCoord p n
        (TiltPerfection.cyclotomicPadicPow p ζ hζ ((p : ℤ_[p]) ^ m * b)) =
      (TiltPerfection.rootCoord p n (TiltPerfection.cyclotomicPadicPow p ζ hζ b)) ^ (p ^ m)
    rw [TiltPerfection.rootCoord_cyclotomicPadicPow, TiltPerfection.rootCoord_cyclotomicPadicPow,
      ← pow_mul]
    refine pow_eq_of_modeq_of_pow_one (TiltPerfection.rootCoord_pow_p_pow_eq_one hζ n) ?_
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, map_mul, map_pow, map_natCast,
      Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, mul_comm]
  change TiltPerfection.toPreTilt p
      (TiltPerfection.cyclotomicPadicPow p ζ hζ ((p : ℤ_[p]) ^ m * b)) = _
  rw [hroot, map_pow]
  rfl

private noncomputable def bDeRhamPlusEvalHom (k : ℕ) :
    BDeRhamPlus R p →+* AInfInvertP p R ⧸ (RingHom.ker (fontaineThetaInvertP R p)) ^ k where
  toFun x := AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) k x
  map_one' := map_one (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) k)
  map_mul' x y := map_mul (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) k) x y
  map_zero' := map_zero (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) k)
  map_add' x y := map_add (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) k) x y

private noncomputable def integralLogPartialSum (δ : AInfRing p R) (k : ℕ) : AInfRing p R :=
  ∑ n ∈ Finset.Icc 1 k,
    (-1 : AInfRing p R) ^ (n - 1) * ((k.factorial / n : ℕ) : AInfRing p R) * δ ^ n

private lemma factorial_mul_eval_fontainePeriodT (ε' : TiltRing p R) (hε' : ε'.untilt = 1)
    (k : ℕ) :
    ((k.factorial : ℕ) :
        AInfInvertP p R ⧸ (RingHom.ker (fontaineThetaInvertP R p)) ^ k) *
      bDeRhamPlusEvalHom k (FontaineLog.fontainePeriodT R p ε' hε') =
      Ideal.Quotient.mk ((RingHom.ker (fontaineThetaInvertP R p)) ^ k)
        (algebraMap (AInfRing p R) (AInfInvertP p R)
          (integralLogPartialSum (WittVector.teichmuller p ε' - 1) k)) := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  change ((k.factorial : ℕ) : AInfInvertP p R ⧸ I ^ k) *
    AdicCompletion.evalₐ I k
      (FontaineLog.adicLogOneAdd I (FontaineLog.teichmullerSubOne R p ε') _) = _
  rw [FontaineLog.evalₐ_adicLogOneAdd_eq_sum_Icc,
    ← map_natCast (Ideal.Quotient.mk (I ^ k)) k.factorial, ← map_mul]
  refine congrArg (Ideal.Quotient.mk (I ^ k)) ?_
  rw [Finset.mul_sum, integralLogPartialSum, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnk : n ≤ k := (Finset.mem_Icc.mp hn).2
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdvd : n ∣ k.factorial := Nat.dvd_factorial (by omega) hnk
  have hq : (k.factorial : ℚ) * (n : ℚ)⁻¹ = ((k.factorial / n : ℕ) : ℚ) :=
    mul_right_cancel₀ hn0 (by
      rw [mul_assoc, inv_mul_cancel₀ hn0, mul_one, ← Nat.cast_mul, Nat.div_mul_cancel hdvd])
  have hfk : ((k.factorial : ℕ) : AInfInvertP p R) =
      algebraMap ℚ (AInfInvertP p R) (k.factorial : ℚ) :=
    (map_natCast (algebraMap ℚ (AInfInvertP p R)) k.factorial).symm
  have hdiv_cast : ((k.factorial / n : ℕ) : AInfInvertP p R) =
      algebraMap ℚ (AInfInvertP p R) ((k.factorial / n : ℕ) : ℚ) :=
    (map_natCast (algebraMap ℚ (AInfInvertP p R)) (k.factorial / n)).symm
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [hfk, hdiv_cast, ← hq, map_mul]
  change algebraMap ℚ (AInfInvertP p R) (k.factorial : ℚ) *
      ((-1 : AInfInvertP p R) ^ (n - 1) *
        (algebraMap ℚ (AInfInvertP p R) (n : ℚ)⁻¹ *
          (FontaineLog.teichmullerSubOne R p ε') ^ n)) =
    (-1 : AInfInvertP p R) ^ (n - 1) *
      (algebraMap ℚ (AInfInvertP p R) (k.factorial : ℚ) *
        algebraMap ℚ (AInfInvertP p R) (n : ℚ)⁻¹) *
      (FontaineLog.teichmullerSubOne R p ε') ^ n
  ring

/-- **Exact `ℤ_[p]`-Exponent Law for Fontaine's Uniformizer `t = log([ε])`**: when `(p : R) ∈ R⁰`
and `ker(θ_R)` is generated by a distinguished element `ξ`, for every cyclotomic root system `ζ`
and every `a : ℤ_[p]` one has `t(ε^a) = ι_{ℤ_p}(a) * t(ε)` in `BDeRhamPlus R p`. -/
theorem tDeRham_epsPadicPow (hp_reg : (p : R) ∈ R⁰) {ξ : AInfRing p R}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ_ker : RingHom.ker (WittVector.fontaineTheta R p) = Ideal.span {ξ})
    (ζ : TiltPerfection.CompatibleRootSystem R p)
    (hζ : TiltPerfection.IsCyclotomicRootSystem p ζ) (a : ℤ_[p]) :
    FontaineLog.fontainePeriodT R p (TiltPerfection.epsPadicPow p ζ hζ a)
        (TiltPerfection.untilt_of_isCyclotomicRootSystem
          (cyclotomicPadicPow_isCyclotomic ζ hζ a)) =
      bDeRhamPlusPadicIntHom p R a *
        FontaineLog.fontainePeriodT R p (TiltPerfection.toPreTilt p ζ)
          (TiltPerfection.untilt_of_isCyclotomicRootSystem hζ) := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  let ε := TiltPerfection.toPreTilt p ζ
  have hε : ε.untilt = 1 := TiltPerfection.untilt_of_isCyclotomicRootSystem hζ
  let tEps : ℤ_[p] → BDeRhamPlus R p := fun c ↦
    FontaineLog.fontainePeriodT R p (TiltPerfection.epsPadicPow p ζ hζ c)
      (TiltPerfection.untilt_of_isCyclotomicRootSystem (cyclotomicPadicPow_isCyclotomic ζ hζ c))
  have hdecomp : ∀ m : ℕ, ∃ b : ℤ_[p],
      tEps a - bDeRhamPlusPadicIntHom p R a * FontaineLog.fontainePeriodT R p ε hε =
        (p : BDeRhamPlus R p) ^ m *
          (tEps b - bDeRhamPlusPadicIntHom p R b * FontaineLog.fontainePeriodT R p ε hε) := by
    intro m
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec m a)
    have ha_eq : a = (a.appr m : ℤ_[p]) + (p : ℤ_[p]) ^ m * b := by linear_combination hb
    refine ⟨b, ?_⟩
    have heps_eq : TiltPerfection.epsPadicPow p ζ hζ a =
        ε ^ (a.appr m) * (TiltPerfection.epsPadicPow p ζ hζ b) ^ (p ^ m) := by
      have hadd : TiltPerfection.epsPadicPow p ζ hζ a =
          TiltPerfection.epsPadicPow p ζ hζ (a.appr m : ℤ_[p]) *
            TiltPerfection.epsPadicPow p ζ hζ ((p : ℤ_[p]) ^ m * b) := by
        conv_lhs => rw [ha_eq]
        change TiltPerfection.toPreTilt p (TiltPerfection.cyclotomicPadicPow p ζ hζ _) = _
        rw [TiltPerfection.cyclotomicPadicPow_add, map_mul]
        rfl
      have hnat : TiltPerfection.epsPadicPow p ζ hζ (a.appr m : ℤ_[p]) = ε ^ (a.appr m) := by
        change TiltPerfection.toPreTilt p (TiltPerfection.cyclotomicPadicPow p ζ hζ _) = _
        rw [TiltPerfection.cyclotomicPadicPow_natCast, map_pow]
      rw [hadd, hnat, epsPadicPow_p_pow_mul]
    have hεb : (TiltPerfection.epsPadicPow p ζ hζ b).untilt = 1 :=
      TiltPerfection.untilt_of_isCyclotomicRootSystem (cyclotomicPadicPow_isCyclotomic ζ hζ b)
    have ht_eq : tEps a =
        ((a.appr m : ℕ) : BDeRhamPlus R p) * FontaineLog.fontainePeriodT R p ε hε +
          (p : BDeRhamPlus R p) ^ m * tEps b := by
      have hcongr : tEps a =
          FontaineLog.fontainePeriodT R p
            (ε ^ (a.appr m) * (TiltPerfection.epsPadicPow p ζ hζ b) ^ (p ^ m))
            (by rw [map_mul, map_pow, map_pow, hε, hεb, one_pow, one_pow, mul_one]) := by
        dsimp only [tEps]
        congr 1
      rw [hcongr, FontaineLog.fontainePeriodT_mul R p
        (by rw [map_pow, hε, one_pow]) (by rw [map_pow, hεb, one_pow]),
        FontaineLog.fontainePeriodT_pow R p hε (a.appr m),
        FontaineLog.fontainePeriodT_pow R p hεb (p ^ m),
        Algebra.smul_def, Algebra.smul_def, map_natCast, map_natCast, Nat.cast_pow]
    have hhom_eq : bDeRhamPlusPadicIntHom p R a =
        ((a.appr m : ℕ) : BDeRhamPlus R p) +
          (p : BDeRhamPlus R p) ^ m * bDeRhamPlusPadicIntHom p R b := by
      conv_lhs => rw [ha_eq]
      rw [map_add, map_mul, map_pow, map_natCast, map_natCast]
    rw [ht_eq, hhom_eq]
    ring
  refine AdicCompletion.ext_evalₐ (I := I) fun k ↦ ?_
  change bDeRhamPlusEvalHom k (tEps a) =
    bDeRhamPlusEvalHom k (bDeRhamPlusPadicIntHom p R a * FontaineLog.fontainePeriodT R p ε hε)
  rw [← sub_eq_zero, ← map_sub]
  let wDiff : ℤ_[p] → AInfRing p R := fun c ↦
    integralLogPartialSum
      (WittVector.teichmuller p (TiltPerfection.epsPadicPow p ζ hζ c) - 1) k -
      PadicHodge.padicIntToAinf p R c *
        integralLogPartialSum (WittVector.teichmuller p ε - 1) k
  have hfac_eval : ∀ c : ℤ_[p],
      ((k.factorial : ℕ) : AInfInvertP p R ⧸ I ^ k) *
        bDeRhamPlusEvalHom k
          (tEps c - bDeRhamPlusPadicIntHom p R c * FontaineLog.fontainePeriodT R p ε hε) =
        Ideal.Quotient.mk (I ^ k) (algebraMap (AInfRing p R) (AInfInvertP p R) (wDiff c)) := by
    intro c
    dsimp only [tEps]
    have h1 := factorial_mul_eval_fontainePeriodT (TiltPerfection.epsPadicPow p ζ hζ c)
      (TiltPerfection.untilt_of_isCyclotomicRootSystem (cyclotomicPadicPow_isCyclotomic ζ hζ c)) k
    have h2 := factorial_mul_eval_fontainePeriodT ε hε k
    rw [map_sub, map_mul, mul_sub, h1,
      mul_left_comm ((k.factorial : ℕ) : AInfInvertP p R ⧸ I ^ k), h2]
    have hev_hom : bDeRhamPlusEvalHom k (bDeRhamPlusPadicIntHom p R c) =
        Ideal.Quotient.mk (I ^ k)
          (algebraMap (AInfRing p R) (AInfInvertP p R) (PadicHodge.padicIntToAinf p R c)) :=
      AdicCompletion.evalₐ_of I k _
    rw [hev_hom, ← map_mul, ← map_sub, ← map_mul, ← map_sub]
  have hw_mem : wDiff a ∈ Ideal.span {ξ ^ k} := by
    refine thetaJet_p_adic_hausdorff hp_reg hξ_dist hξ_ker k fun m ↦ ?_
    obtain ⟨b, hb⟩ := hdecomp m
    refine ⟨wDiff b, ?_⟩
    rw [← thetaJet_injective_to_invertP hp_reg hξ_dist hξ_ker k, ← Ideal.Quotient.eq_zero_iff_mem,
      map_sub, map_mul, map_pow, map_natCast, map_sub, ← hfac_eval a, hb, map_mul, map_pow,
      map_natCast, mul_left_comm ((k.factorial : ℕ) : AInfInvertP p R ⧸ I ^ k), hfac_eval b,
      map_mul, map_pow, map_natCast, sub_self]
  have hprod0 : ((k.factorial : ℕ) : AInfInvertP p R ⧸ I ^ k) *
      bDeRhamPlusEvalHom k
        (tEps a - bDeRhamPlusPadicIntHom p R a * FontaineLog.fontainePeriodT R p ε hε) = 0 := by
    rw [hfac_eval a, Ideal.Quotient.eq_zero_iff_mem]
    exact (thetaJet_injective_to_invertP hp_reg hξ_dist hξ_ker k (wDiff a)).mpr hw_mem
  have hunit_fac : IsUnit (((k.factorial : ℕ) : AInfInvertP p R ⧸ I ^ k)) := by
    have hq_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    let φQ : ℚ →+* AInfInvertP p R ⧸ I ^ k :=
      (Ideal.Quotient.mk (I ^ k)).comp (algebraMap ℚ (AInfInvertP p R))
    rw [(map_natCast φQ k.factorial).symm]
    exact IsUnit.of_mul_eq_one (φQ (k.factorial : ℚ)⁻¹)
      (by rw [← map_mul, mul_inv_cancel₀ hq_ne, map_one])
  exact hunit_fac.mul_right_eq_zero.mp hprod0

/-- **Full Cyclotomic Galois Action `g(t) = χ(g) • t` on `BDeRhamPlus R p`**: for any group `G`
acting on `R` and scaling `ζ` via `χ : G →* ℤ_[p]ˣ`, every `g : G` scales `fontainePeriodT` by
`bDeRhamPlusPadicIntHom p R (χ g : ℤ_[p])`. -/
theorem bDeRhamPlusGaloisEquiv_tDeRham_cyclotomic {G : Type*} [Group G] [MulSemiringAction G R]
    (hp_reg : (p : R) ∈ R⁰) {ξ : AInfRing p R}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ_ker : RingHom.ker (WittVector.fontaineTheta R p) = Ideal.span {ξ})
    (ζ : TiltPerfection.CompatibleRootSystem R p)
    (hζ : TiltPerfection.IsCyclotomicRootSystem p ζ) (χ : G →* ℤ_[p]ˣ)
    (hact : ∀ (g : G) (n : ℕ),
      g • TiltPerfection.rootCoord p n ζ =
        (TiltPerfection.rootCoord p n ζ) ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val)
    (g : G) :
    DeRhamValuation.bDeRhamPlusGaloisEquiv p G R g
        (FontaineLog.fontainePeriodT R p (TiltPerfection.toPreTilt p ζ)
          (TiltPerfection.untilt_of_isCyclotomicRootSystem hζ)) =
      bDeRhamPlusPadicIntHom p R (χ g : ℤ_[p]) *
        FontaineLog.fontainePeriodT R p (TiltPerfection.toPreTilt p ζ)
          (TiltPerfection.untilt_of_isCyclotomicRootSystem hζ) := by
  let fg := MulSemiringAction.toRingHom G R g
  have htilt_eq : FontaineLog.preTiltMap p fg (TiltPerfection.toPreTilt p ζ) =
      TiltPerfection.epsPadicPow p ζ hζ (χ g : ℤ_[p]) := by
    have h1 : FontaineLog.preTiltMap p fg = TiltPerfection.preTiltRingHom p fg :=
      RingHom.ext fun _ ↦ Perfection.ext fun _ ↦ rfl
    rw [h1]
    exact TiltPerfection.preTiltGalois_cyclotomic p ζ hζ χ hact g
  rw [bDeRhamPlusGaloisEquiv_eq_bDeRhamPlusMap, FontaineLog.bDeRhamPlusMap_fontainePeriodT]
  have hcongr : FontaineLog.fontainePeriodT R p
      (FontaineLog.preTiltMap p fg (TiltPerfection.toPreTilt p ζ))
      (by
        rw [FontaineLog.untilt_preTiltMap,
          TiltPerfection.untilt_of_isCyclotomicRootSystem hζ, map_one]) =
      FontaineLog.fontainePeriodT R p (TiltPerfection.epsPadicPow p ζ hζ (χ g : ℤ_[p]))
        (TiltPerfection.untilt_of_isCyclotomicRootSystem
          (cyclotomicPadicPow_isCyclotomic ζ hζ (χ g : ℤ_[p]))) := by
    congr 1
  rw [hcongr, tDeRham_epsPadicPow hp_reg hξ_dist hξ_ker ζ hζ (χ g : ℤ_[p])]

/-- **Integer-Power Cyclotomic Galois Scaling `g(t_dR ^ i) = χ(g) ^ i * t_dR ^ i` in `BDeRham`**.
-/
theorem bDeRhamGaloisEquiv_tDeRham_zpow {G : Type*} [Group G] [MulSemiringAction G R]
    (hp_reg : (p : R) ∈ R⁰) {ξ : AInfRing p R}
    (hξ_dist : WittVector.IsDistinguished ξ)
    (hξ_ker : RingHom.ker (WittVector.fontaineTheta R p) = Ideal.span {ξ})
    (ζ : TiltPerfection.CompatibleRootSystem R p)
    (hζ : TiltPerfection.IsCyclotomicRootSystem p ζ) (χ : G →* ℤ_[p]ˣ)
    (hact : ∀ (g : G) (n : ℕ),
      g • TiltPerfection.rootCoord p n ζ =
        (TiltPerfection.rootCoord p n ζ) ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val)
    (ut : (BDeRham R p)ˣ)
    (hut : (ut : BDeRham R p) =
      algebraMap (BDeRhamPlus R p) (BDeRham R p)
        (FontaineLog.fontainePeriodT R p (TiltPerfection.toPreTilt p ζ)
          (TiltPerfection.untilt_of_isCyclotomicRootSystem hζ)))
    (g : G) (i : ℤ) :
    DeRhamValuation.bDeRhamGaloisEquiv p G R g ((ut ^ i : (BDeRham R p)ˣ) : BDeRham R p) =
      (((Units.map ((algebraMap (BDeRhamPlus R p) (BDeRham R p)).comp
          (bDeRhamPlusPadicIntHom p R)).toMonoidHom (χ g)) ^ i : (BDeRham R p)ˣ) : BDeRham R p) *
        ((ut ^ i : (BDeRham R p)ˣ) : BDeRham R p) := by
  let ψ : ℤ_[p] →+* BDeRham R p :=
    (algebraMap (BDeRhamPlus R p) (BDeRham R p)).comp (bDeRhamPlusPadicIntHom p R)
  let uχ : (BDeRham R p)ˣ := Units.map ψ.toMonoidHom (χ g)
  let σu : (BDeRham R p)ˣ →* (BDeRham R p)ˣ :=
    Units.map (DeRhamValuation.bDeRhamGaloisEquiv p G R g).toRingHom.toMonoidHom
  have hσ_ut : σu ut = uχ * ut := by
    ext
    change DeRhamValuation.bDeRhamGaloisEquiv p G R g (ut : BDeRham R p) =
      ψ (χ g : ℤ_[p]) * (ut : BDeRham R p)
    rw [hut, DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
      bDeRhamPlusGaloisEquiv_tDeRham_cyclotomic hp_reg hξ_dist hξ_ker ζ hζ χ hact g, map_mul]
    rfl
  change ((σu (ut ^ i) : (BDeRham R p)ˣ) : BDeRham R p) =
    ((uχ ^ i : (BDeRham R p)ˣ) : BDeRham R p) * ((ut ^ i : (BDeRham R p)ˣ) : BDeRham R p)
  rw [map_zpow, hσ_ut, mul_zpow, Units.val_mul]

end JetHausdorffAndCyclotomicScaling

/-! ### 3. End-to-End DVR, Logarithmic Uniformizer `t`, and Hodge–Tate Twists of `BDeRham` -/

section BDeRhamUniformizerSynthesis

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

omit [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- Definitional agreement between `FontaineLog.cyclotomicKerGen R p ε` and
`ThetaKernel.xiCyclotomic ε`. -/
theorem cyclotomicKerGen_eq_xiCyclotomic (ε : TiltRing p R) :
    FontaineLog.cyclotomicKerGen R p ε = ThetaKernel.xiCyclotomic ε := rfl

section CyclotomicFiltrationAndDVR

variable {ε : TiltRing p R}
  (hcyc : ∑ i ∈ Finset.range p, (((frobeniusEquiv (TiltRing p R) p).symm ε).untilt) ^ i = 0)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = Ideal.span {ThetaKernel.xiCyclotomic ε})

include hcyc hker in
/-- **Filtration Power Theorem**: for every `k : ℕ`, `Fil^k BDeRhamPlus R p = Ideal.span {t ^ k}`.
-/
theorem deRhamFiltration_eq_span_tDeRham_pow (k : ℕ) :
    DeRhamValuation.filBDeRhamPlus R p k = Ideal.span {(FontaineLog.fontainePeriodT R p ε
      (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1) ^ k} := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  let B := Localization.Away (p : WittVector p (PreTilt R p))
  let ξQ : B := algebraMap (WittVector p (PreTilt R p)) B (ThetaKernel.xiCyclotomic ε)
  have hkerQ : I = Ideal.span {ξQ} := ThetaKernel.ker_fontaineThetaInvertP_eq_span_xi hker
  have hfg : I.FG := by
    rw [hkerQ]
    exact Submodule.fg_span_singleton ξQ
  let tA : AdicCompletion I B :=
    FontaineLog.fontainePeriodT R p ε (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1
  have hfil := DeRhamValuation.adicFiltration_eq_map_pow hfg k
  have hmap_span : I.map (algebraMap B (AdicCompletion I B)) = Ideal.span {tA} := by
    rw [congrArg (Ideal.map (algebraMap B (AdicCompletion I B))) hkerQ,
      Ideal.map_span, Set.image_singleton]
    exact (FontaineLog.span_fontainePeriodT_eq_span_cyclotomicKerGen R p ε hcyc).symm
  rw [hmap_span, Ideal.span_singleton_pow] at hfil
  ext x
  let xA : AdicCompletion I B := x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx' : xA ∈ DeRhamValuation.adicFiltration I k := hx
    rw [hfil, Ideal.mem_span_singleton] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact Ideal.mem_span_singleton.mpr ⟨c, hc⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx
    have hx' : xA ∈ Ideal.span {tA ^ k} := Ideal.mem_span_singleton.mpr ⟨c, hc⟩
    rw [← hfil] at hx'
    exact hx'

variable (hmax : (RingHom.ker (fontaineThetaInvertP R p)).IsMaximal)
include hcyc hker hmax

private lemma ker_invertP_and_nondeg_of_cyclotomic :
    let ξQ := algebraMap (AInfRing p R) (AInfInvertP p R) (ThetaKernel.xiCyclotomic ε)
    RingHom.ker (fontaineThetaInvertP R p) = Ideal.span {ξQ} ∧ (Ideal.span {ξQ}).IsMaximal ∧
      (∀ n : ℕ, ξQ ^ n ∉ (Ideal.span {ξQ}) ^ (n + 1)) := by
  intro ξQ
  have hε : ε.untilt = 1 := (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1
  have hkerQ := ThetaKernel.ker_fontaineThetaInvertP_eq_span_xi hker
  have hmaxQ : (Ideal.span {ξQ}).IsMaximal := hkerQ ▸ hmax
  have hregQ : ξQ ∈ (AInfInvertP p R)⁰ :=
    ThetaKernel.algebraMap_mem_nonZeroDivisors_invertP (ThetaKernel.isDistinguished_xiCyclotomic hε)
  exact ⟨hkerQ, hmaxQ, DeRhamValuation.pow_notMem_pow_succ_of_regular hregQ hmaxQ.ne_top⟩

/-- Under cyclotomic kernel generation and maximality, `BDeRhamPlus R p` is an integral domain. -/
theorem bDeRhamPlus_isDomain_of_cyclotomic : IsDomain (BDeRhamPlus R p) :=
  let ⟨hkerQ, hmaxQ, hnondeg⟩ := ker_invertP_and_nondeg_of_cyclotomic hcyc hker hmax
  DeRhamValuation.isDomain_bDeRhamPlus hkerQ hmaxQ hnondeg

/-- Under cyclotomic kernel generation and maximality, `BDeRhamPlus R p` has characteristic zero. -/
theorem bDeRhamPlus_charZero_of_cyclotomic : CharZero (BDeRhamPlus R p) :=
  let _ : IsDomain (BDeRhamPlus R p) := bDeRhamPlus_isDomain_of_cyclotomic hcyc hker hmax
  (RingHom.charZero_iff (algebraMap ℚ (BDeRhamPlus R p)).injective).mp inferInstance

/-- Under cyclotomic kernel generation and maximality, `BDeRhamPlus R p` is a local ring. -/
theorem bDeRhamPlus_isLocalRing_of_cyclotomic : IsLocalRing (BDeRhamPlus R p) :=
  let ⟨hkerQ, hmaxQ, _⟩ := ker_invertP_and_nondeg_of_cyclotomic hcyc hker hmax
  DeRhamValuation.isLocalRing_bDeRhamPlus hkerQ hmaxQ

/-- Under cyclotomic kernel generation and maximality, `BDeRhamPlus R p` is a DVR. -/
theorem bDeRhamPlus_isDiscreteValuationRing_of_cyclotomic :
    let _ : IsDomain (BDeRhamPlus R p) := bDeRhamPlus_isDomain_of_cyclotomic hcyc hker hmax
    IsDiscreteValuationRing (BDeRhamPlus R p) :=
  let ⟨hkerQ, hmaxQ, hnondeg⟩ := ker_invertP_and_nondeg_of_cyclotomic hcyc hker hmax
  DeRhamValuation.isDiscreteValuationRing_bDeRhamPlus hkerQ hmaxQ hnondeg

/-- **Irreducibility of Fontaine's Logarithmic Period `t = log([ε])`**. -/
theorem tDeRham_irreducible_of_cyclotomic :
    Irreducible
      (FontaineLog.fontainePeriodT R p ε (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1) := by
  let _ : IsDomain (BDeRhamPlus R p) := bDeRhamPlus_isDomain_of_cyclotomic hcyc hker hmax
  obtain ⟨hkerQ, hmaxQ, hnondeg⟩ := ker_invertP_and_nondeg_of_cyclotomic hcyc hker hmax
  have hirr_xi := DeRhamValuation.irreducible_of_bDeRhamPlus hkerQ hmaxQ hnondeg
  have hspan0 := FontaineLog.span_fontainePeriodT_eq_span_cyclotomicKerGen R p ε hcyc
  have hspan : Ideal.span (α := BDeRhamPlus R p)
      {FontaineLog.fontainePeriodT R p ε (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1} =
      Ideal.span (α := BDeRhamPlus R p)
        {algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)
          (algebraMap (AInfRing p R) (AInfInvertP p R) (ThetaKernel.xiCyclotomic ε))} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hspan0 ▸ Ideal.mem_span_singleton.mpr ⟨c, hc⟩)
      exact Ideal.mem_span_singleton.mpr ⟨d, hd⟩
    · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hx
      obtain ⟨c, hc⟩ :=
        Ideal.mem_span_singleton.mp (hspan0.symm ▸ Ideal.mem_span_singleton.mpr ⟨d, hd⟩)
      exact Ideal.mem_span_singleton.mpr ⟨c, hc⟩
  exact (Ideal.span_singleton_eq_span_singleton.mp hspan.symm).irreducible hirr_xi

/-- Under the hypotheses of `tDeRham_irreducible_of_cyclotomic`, `t = log([ε]) ≠ 0`. -/
theorem tDeRham_ne_zero_of_cyclotomic :
    FontaineLog.fontainePeriodT R p ε (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1 ≠ 0 :=
  (tDeRham_irreducible_of_cyclotomic hcyc hker hmax).ne_zero

/-- Both `maximalIdeal (BDeRhamPlus R p)` and `ker(fontaineThetaDeRham R p)` equal `span {t}`. -/
theorem bDeRhamPlus_maximalIdeal_eq_span_tDeRham :
    let _ : IsLocalRing (BDeRhamPlus R p) := bDeRhamPlus_isLocalRing_of_cyclotomic hcyc hker hmax
    let t := FontaineLog.fontainePeriodT R p ε (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1
    IsLocalRing.maximalIdeal (BDeRhamPlus R p) = Ideal.span {t} ∧
      RingHom.ker (fontaineThetaDeRham R p) = Ideal.span {t} := by
  let _ : IsDomain (BDeRhamPlus R p) := bDeRhamPlus_isDomain_of_cyclotomic hcyc hker hmax
  let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
    bDeRhamPlus_isDiscreteValuationRing_of_cyclotomic hcyc hker hmax
  refine ⟨(tDeRham_irreducible_of_cyclotomic hcyc hker hmax).maximalIdeal_eq, ?_⟩
  rw [ker_fontaineThetaDeRham_eq_span hker]
  exact (FontaineLog.span_fontainePeriodT_eq_span_cyclotomicKerGen R p ε hcyc).symm

/-- Under cyclotomic kernel generation and maximality, `BDeRham R p` is a fraction ring. -/
theorem bDeRham_isFractionRing_of_cyclotomic : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
  let ⟨hkerQ, hmaxQ, hnondeg⟩ := ker_invertP_and_nondeg_of_cyclotomic hcyc hker hmax
  DeRhamValuation.isFractionRing_bDeRham hkerQ hmaxQ hnondeg

/-- **Period-Field Localization Theorem**: `BDeRham R p` is `Localization.Away t`. -/
theorem bDeRham_isLocalizationAway_tDeRham :
    IsLocalization.Away
      (FontaineLog.fontainePeriodT R p ε (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1)
      (BDeRham R p) := by
  let _ : IsDomain (BDeRhamPlus R p) := bDeRhamPlus_isDomain_of_cyclotomic hcyc hker hmax
  let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
    bDeRhamPlus_isDiscreteValuationRing_of_cyclotomic hcyc hker hmax
  let _ : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
    bDeRham_isFractionRing_of_cyclotomic hcyc hker hmax
  exact DeRhamValuation.isLocalizationAway_of_dvr
    (tDeRham_irreducible_of_cyclotomic hcyc hker hmax) (BDeRham R p)

/-- Canonical `BDeRhamPlus R p`-algebra isomorphism `BDeRham R p ≃ₐ Localization.Away t`. -/
@[expose] noncomputable def bDeRhamEquivAwayTDeRham :
    BDeRham R p ≃ₐ[BDeRhamPlus R p] Localization.Away (FontaineLog.fontainePeriodT R p ε
      (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1) := by
  let _ := bDeRham_isLocalizationAway_tDeRham hcyc hker hmax
  exact IsLocalization.algEquiv (Submonoid.powers
    (FontaineLog.fontainePeriodT R p ε (FontaineLog.cyclotomicKerGen_mem_ker R p ε hcyc).1))
    (BDeRham R p) _

/-- `bDeRhamEquivAwayTDeRham` commutes with `algebraMap` from `BDeRhamPlus R p`. -/
theorem bDeRhamEquivAwayTDeRham_algebraMap (x : BDeRhamPlus R p) :
    bDeRhamEquivAwayTDeRham hcyc hker hmax (algebraMap (BDeRhamPlus R p) (BDeRham R p) x) =
      algebraMap (BDeRhamPlus R p) _ x := AlgEquiv.commutes _ x

/-- Under cyclotomic kernel generation and maximality, `BDeRham R p` is a field. -/
theorem bDeRham_isField_of_cyclotomic : IsField (BDeRham R p) :=
  let ⟨hkerQ, hmaxQ, hnondeg⟩ := ker_invertP_and_nondeg_of_cyclotomic hcyc hker hmax
  DeRhamValuation.isField_bDeRham hkerQ hmaxQ hnondeg

/-- The `i`-th Hodge–Tate graded piece `gr^i BDeRham R p` (`i : ℤ`). -/
noncomputable abbrev hodgeTateGraded (i : ℤ) : Type u :=
  let _ : IsDomain (BDeRhamPlus R p) := bDeRhamPlus_isDomain_of_cyclotomic hcyc hker hmax
  let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
    bDeRhamPlus_isDiscreteValuationRing_of_cyclotomic hcyc hker hmax
  let _ : Field (BDeRham R p) := (bDeRham_isField_of_cyclotomic hcyc hker hmax).toField
  DeRhamValuation.dvrGraded (BDeRhamPlus R p) (BDeRham R p) i

/-- **Hodge–Tate Residue, One-Dimensional Graded Pieces, and Tensor Multiplicativity**. -/
theorem hodgeTateGraded_equiv_and_tensor
    (hF : Function.Surjective (_root_.frobenius (ModP R p) p)) (i j : ℤ) :
    let _ : IsDomain (BDeRhamPlus R p) := bDeRhamPlus_isDomain_of_cyclotomic hcyc hker hmax
    let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
      bDeRhamPlus_isDiscreteValuationRing_of_cyclotomic hcyc hker hmax
    let _ : Field (BDeRham R p) := (bDeRham_isField_of_cyclotomic hcyc hker hmax).toField
    let _ : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
      bDeRham_isFractionRing_of_cyclotomic hcyc hker hmax
    Nonempty (IsLocalRing.ResidueField (BDeRhamPlus R p) ≃+* Localization.Away (p : R)) ∧
      Module.rank (IsLocalRing.ResidueField (BDeRhamPlus R p))
        (hodgeTateGraded hcyc hker hmax i) = 1 ∧
      Nonempty (hodgeTateGraded hcyc hker hmax i ≃+ Localization.Away (p : R)) ∧
      Nonempty ((hodgeTateGraded hcyc hker hmax i ⊗[IsLocalRing.ResidueField (BDeRhamPlus R p)]
        hodgeTateGraded hcyc hker hmax j) ≃ₗ[IsLocalRing.ResidueField (BDeRhamPlus R p)]
        hodgeTateGraded hcyc hker hmax (i + j)) := by
  let _ : IsDomain (BDeRhamPlus R p) := bDeRhamPlus_isDomain_of_cyclotomic hcyc hker hmax
  let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
    bDeRhamPlus_isDiscreteValuationRing_of_cyclotomic hcyc hker hmax
  let _ : Field (BDeRham R p) := (bDeRham_isField_of_cyclotomic hcyc hker hmax).toField
  let _ : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
    bDeRham_isFractionRing_of_cyclotomic hcyc hker hmax
  obtain ⟨hkerQ, hmaxQ, _⟩ := ker_invertP_and_nondeg_of_cyclotomic hcyc hker hmax
  have hsurjQ := (ThetaKernel.surjective_fontaineTheta_and_invertP hF).2
  have hirr_t := tDeRham_irreducible_of_cyclotomic hcyc hker hmax
  have eRes := DeRhamValuation.bDeRhamPlusResidueEquiv hkerQ hmaxQ hsurjQ
  exact ⟨⟨eRes⟩, DeRhamValuation.rank_dvrGraded_eq_one i,
    ⟨(DeRhamValuation.dvrGradedEquivResidueField (D := BDeRhamPlus R p)
      (L := BDeRham R p) hirr_t i).toAddEquiv.trans eRes.toAddEquiv⟩,
    ⟨DeRhamValuation.dvrGradedTensorEquiv (D := BDeRhamPlus R p)
      (L := BDeRham R p) hirr_t i j⟩⟩
end CyclotomicFiltrationAndDVR
end BDeRhamUniformizerSynthesis

/-! ### 4. Unconditional Classical Instantiation on `𝓞_ℂ_[p]` (`PadicComplexInt`) -/

section PadicComplexClassical
variable (p : ℕ) [hp : Fact p.Prime]

/-- Canonical ring isomorphism between `𝓞_ℂ_[p]` and `TauCeti.Huber.powerBoundedSubring ℂ_[p]`. -/
@[expose] noncomputable def thetaPadicComplexIntEquivPowerBounded :
    𝓞_ℂ_[p] ≃+* TauCeti.Huber.powerBoundedSubring ℂ_[p] where
  toFun x := ⟨x.1, TauCeti.Huber.mem_powerBoundedSubring.mpr
    (TauCeti.Huber.isPowerBounded_iff_norm_le_one.mpr <| by
      rw [← PadicComplex.valuation_coe]
      exact_mod_cast x.2)⟩
  invFun y := ⟨y.1, by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
      PadicComplex.valuation_coe]
    exact TauCeti.Huber.isPowerBounded_iff_norm_le_one.mp
      (TauCeti.Huber.mem_powerBoundedSubring.mp y.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- Underlying `ℂ_[p]`-value of `thetaPadicComplexIntEquivPowerBounded`. -/
@[simp]
theorem coe_thetaPadicComplexIntEquivPowerBounded (x : 𝓞_ℂ_[p]) :
    ((thetaPadicComplexIntEquivPowerBounded p x : TauCeti.Huber.powerBoundedSubring ℂ_[p]) :
      ℂ_[p]) = (x : ℂ_[p]) := rfl

/-- In the valuation ring `𝓞_ℂ_[p]` of `ℂ_[p]`, `p` is not a unit. -/
theorem thetaPadicComplexIntNotIsUnitP : ¬IsUnit (p : 𝓞_ℂ_[p]) := fun hu ↦
  (TauCeti.Huber.isRingOfIntegralElements_powerBoundedSubring ℂ_[p]).not_isUnit_natCast (p := p)
    (by simpa using (thetaPadicComplexIntEquivPowerBounded p).toRingHom.isUnit_map hu)

/-- `Fact` wrapper recording `¬IsUnit (p : 𝓞_ℂ_[p])`. -/
theorem thetaFactNotIsUnitPadicComplexInt : Fact ¬IsUnit (p : 𝓞_ℂ_[p]) :=
  ⟨thetaPadicComplexIntNotIsUnitP p⟩

attribute [local instance] thetaFactNotIsUnitPadicComplexInt

/-- The valuation ring `𝓞_ℂ_[p]` is `(p)`-adically complete and separated. -/
theorem thetaIsAdicCompletePadicComplexInt :
    IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] := by
  let PB := TauCeti.Huber.powerBoundedSubring ℂ_[p]
  let e := thetaPadicComplexIntEquivPowerBounded p
  have hpB : IsAdicComplete (Ideal.span {(p : PB)}) PB :=
    (TauCeti.Huber.isRingOfIntegralElements_powerBoundedSubring ℂ_[p]).isAdicComplete_span_singleton
      (p : PB) (TauCeti.Perfectoid.isPseudoUniformizer_natCast_padicComplex p)
  refine { haus' := fun x hx ↦ e.injective ?_, prec' := fun f hf ↦ ?_ }
  · rw [map_zero]
    refine hpB.toIsHausdorff.haus (e x) fun n ↦ ?_
    have hxn := hx n
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hxn ⊢
    obtain ⟨c, rfl⟩ := hxn
    exact ⟨e c, by rw [map_mul, map_pow, map_natCast]⟩
  · have hfB : ∀ {m n : ℕ}, m ≤ n →
        e (f m) ≡ e (f n) [SMOD (Ideal.span {(p : PB)}) ^ m • (⊤ : Ideal PB)] := by
      intro m n hmn
      have hsub := hf hmn
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at hsub ⊢
      obtain ⟨c, hc⟩ := hsub
      exact ⟨e c, by rw [← map_sub, hc, map_mul, map_pow, map_natCast]⟩
    obtain ⟨y, hy⟩ := hpB.toIsPrecomplete.prec' (fun n ↦ e (f n)) hfB
    refine ⟨e.symm y, fun n ↦ ?_⟩
    have hyn := hy n
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hyn ⊢
    obtain ⟨d, hd⟩ := hyn
    exact ⟨e.symm d, e.injective (by
      rw [map_sub, map_mul, map_pow, map_natCast, e.apply_symm_apply, e.apply_symm_apply, hd])⟩

attribute [local instance] thetaIsAdicCompletePadicComplexInt

/-- Every element of `𝓞_ℂ_[p]` has an exact `p`-th root in `𝓞_ℂ_[p]`. -/
theorem thetaSurjectivePowPPadicComplexInt :
    Function.Surjective (fun x : 𝓞_ℂ_[p] ↦ x ^ p) := by
  intro a
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ_[p]) hp.out.pos
  have hz_mem : z ∈ 𝓞_ℂ_[p] := by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
      PadicComplex.valuation_coe]
    have ha_le : ‖(a : ℂ_[p])‖ ≤ 1 := by
      rw [← PadicComplex.valuation_coe]
      exact_mod_cast a.2
    by_contra! hgt
    have hpow_gt : 1 < ‖z‖ ^ p := one_lt_pow₀ hgt hp.out.ne_zero
    rw [← norm_pow, hz] at hpow_gt
    linarith
  exact ⟨⟨z, hz_mem⟩, Subtype.ext hz⟩

/-- Frobenius `x ↦ x ^ p` on `ModP 𝓞_ℂ_[p] p` is surjective. -/
theorem thetaSurjectiveFrobeniusModPPadicComplexInt :
    Function.Surjective (_root_.frobenius (ModP 𝓞_ℂ_[p] p) p) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b, rfl⟩ := thetaSurjectivePowPPadicComplexInt p a
  exact ⟨Ideal.Quotient.mk _ b, by rw [_root_.frobenius_def, ← map_pow]⟩

/-- `ℂ_[p]` is canonically the localization of `𝓞_ℂ_[p]` away from `(p : 𝓞_ℂ_[p])`. -/
theorem thetaIsLocalizationAwayPadicComplexInt :
    IsLocalization.Away (p : 𝓞_ℂ_[p]) ℂ_[p] := by
  have hp_unit : IsUnit (algebraMap 𝓞_ℂ_[p] ℂ_[p] (p : 𝓞_ℂ_[p])) :=
    isUnit_iff_ne_zero.mpr (by simpa using (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℂ_[p]) ≠ 0))
  refine IsLocalization.Away.mk (p : 𝓞_ℂ_[p]) hp_unit (fun z ↦ ?_) (fun a b hab ↦
    ⟨0, by simpa using Subtype.ext hab⟩)
  by_cases hz : z = 0
  · exact ⟨0, 0, by simp [hz]⟩
  · have hp_lt : (p : ℝ)⁻¹ < 1 := by simpa [PadicComplex.norm_p] using PadicComplex.norm_p_lt_one p
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hz)) hp_lt
    have hzm_mem : z * (p : ℂ_[p]) ^ m ∈ 𝓞_ℂ_[p] := by
      rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
        PadicComplex.valuation_coe, norm_mul, norm_pow, PadicComplex.norm_p]
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hmul_lt := mul_lt_mul_of_pos_left hm hnz
      rw [mul_inv_cancel₀ hnz.ne'] at hmul_lt
      exact hmul_lt.le
    exact ⟨m, ⟨z * (p : ℂ_[p]) ^ m, hzm_mem⟩, by simp⟩

/-- Canonical ring isomorphism `Localization.Away (p : 𝓞_ℂ_[p]) ≃+* ℂ_[p]`. -/
@[expose] noncomputable def thetaPadicComplexIntInvertPEquiv :
    Localization.Away (p : 𝓞_ℂ_[p]) ≃+* ℂ_[p] := by
  let _ := thetaIsLocalizationAwayPadicComplexInt p
  exact (IsLocalization.algEquiv (Submonoid.powers (p : 𝓞_ℂ_[p]))
    (Localization.Away (p : 𝓞_ℂ_[p])) ℂ_[p]).toRingEquiv

/-- `thetaPadicComplexIntInvertPEquiv` maps `algebraMap 𝓞_ℂ_[p] _ x` to `(x : ℂ_[p])`. -/
@[simp]
theorem thetaPadicComplexIntInvertPEquiv_algebraMap (x : 𝓞_ℂ_[p]) :
    thetaPadicComplexIntInvertPEquiv p (algebraMap 𝓞_ℂ_[p] _ x) = (x : ℂ_[p]) := by
  let _ := thetaIsLocalizationAwayPadicComplexInt p
  exact (IsLocalization.algEquiv (Submonoid.powers (p : 𝓞_ℂ_[p]))
    (Localization.Away (p : 𝓞_ℂ_[p])) ℂ_[p]).commutes x

/-- Surjectivity of `fontaineTheta 𝓞_ℂ_[p] p`, `fontaineThetaInvertP 𝓞_ℂ_[p] p`, and
`fontaineThetaDeRham 𝓞_ℂ_[p] p`. -/
theorem thetaSurjective_padicComplexInt :
    Function.Surjective (WittVector.fontaineTheta 𝓞_ℂ_[p] p) ∧
      Function.Surjective (fontaineThetaInvertP 𝓞_ℂ_[p] p) ∧
      Function.Surjective (fontaineThetaDeRham 𝓞_ℂ_[p] p) := by
  have h12 := ThetaKernel.surjective_fontaineTheta_and_invertP
    (thetaSurjectiveFrobeniusModPPadicComplexInt p)
  exact ⟨h12.1, h12.2, (DeRhamValuation.surjective_fontaineThetaDeRham_iff 𝓞_ℂ_[p] p).mpr h12.2⟩

/-- **End-to-End Classical Fontaine `θ`-Theorem on `𝓞_ℂ_[p]`**: unconditional existence of both a
`p`-power root tilt `wflat ≠ 0` (`wflat.untilt = p`) and a nontrivial cyclotomic tower `ζ`
(`ε = toPreTilt p ζ ≠ 1`) generating `ker(θ) = (ξ_p) = (ξ_cyc)` and `ker(θ_{1/p})` as associated
distinguished non-zero-divisors. -/
theorem thetaPrincipalKernel_padicComplexInt :
    ∃ (wflat : TiltRing p 𝓞_ℂ_[p]) (ζ : TiltPerfection.CompatibleRootSystem 𝓞_ℂ_[p] p),
      let ε := TiltPerfection.toPreTilt p ζ
      let ξP := ThetaKernel.xiOfUntiltP wflat
      let ξCyc := ThetaKernel.xiCyclotomic ε
      (wflat ≠ 0 ∧ wflat.untilt = (p : 𝓞_ℂ_[p])) ∧
      (TiltPerfection.IsCyclotomicRootSystem p ζ ∧
        TiltPerfection.rootCoord p 1 ζ ≠ 1 ∧ ε ≠ 1) ∧
      RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {ξP} ∧
      RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {ξCyc} ∧
      RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p) =
        Ideal.span {algebraMap (AInfRing p 𝓞_ℂ_[p]) (AInfInvertP p 𝓞_ℂ_[p]) ξP} ∧
      RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p) =
        Ideal.span {algebraMap (AInfRing p 𝓞_ℂ_[p]) (AInfInvertP p 𝓞_ℂ_[p]) ξCyc} ∧
      Associated ξP ξCyc := by
  obtain ⟨hnpW, w, hw0, _, hw_ne⟩ := TiltPerfection.exists_p_rootSystem_padicComplexInt p
  obtain ⟨hnpZ, ζ, hζ0, hζ1, hε_ne⟩ :=
    TiltPerfection.exists_nontrivial_cyclotomic_padicComplexInt p
  have hnp_eqW : hnpW = thetaFactNotIsUnitPadicComplexInt p := Subsingleton.elim _ _
  have hnp_eqZ : hnpZ = thetaFactNotIsUnitPadicComplexInt p := Subsingleton.elim _ _
  subst hnp_eqW
  subst hnp_eqZ
  let wflat : TiltRing p 𝓞_ℂ_[p] := TiltPerfection.toPreTilt p w
  let ε : TiltRing p 𝓞_ℂ_[p] := TiltPerfection.toPreTilt p ζ
  have hw_untilt : wflat.untilt = (p : 𝓞_ℂ_[p]) := (TiltPerfection.untilt_toPreTilt w).trans hw0
  have hε_untilt : ε.untilt = 1 := TiltPerfection.untilt_of_isCyclotomicRootSystem hζ0
  have hε1_untilt : ((frobeniusEquiv (TiltRing p 𝓞_ℂ_[p]) p).symm ε).untilt ≠ 1 := by
    have h1 := TiltPerfection.untilt_iterate_frobeniusEquiv_symm_toPreTilt ζ 1
    rw [Function.iterate_one] at h1
    exact h1.symm ▸ hζ1
  have hpC : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hkerP := ThetaKernel.ker_fontaineTheta_eq_span_xiOfUntiltP_of_valuationIntegers
    (PadicComplex.valued p).v (PadicComplexInt.integers p) hpC hw_untilt
  have hkerCyc := ThetaKernel.ker_fontaineTheta_eq_span_xiCyclotomic_of_valuationIntegers
    (PadicComplex.valued p).v (PadicComplexInt.integers p) hpC hε_untilt hε1_untilt
  exact ⟨wflat, ζ, ⟨hw_ne, hw_untilt⟩, ⟨hζ0, hζ1, hε_ne⟩, hkerP, hkerCyc,
    ThetaKernel.ker_fontaineThetaInvertP_eq_span_xi hkerP,
    ThetaKernel.ker_fontaineThetaInvertP_eq_span_xi hkerCyc,
    ThetaKernel.associated_of_ker_fontaineTheta_eq_span
      (ThetaKernel.isDistinguished_xiOfUntiltP wflat) hkerP hkerCyc⟩

/-- Unconditionally under `[Fact p.Prime]`, `ker(fontaineThetaInvertP 𝓞_ℂ_[p] p)` is maximal. -/
theorem isMaximal_ker_fontaineThetaInvertP_padicComplexInt :
    (RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)).IsMaximal := by
  rw [DeRhamValuation.isMaximal_ker_fontaineThetaInvertP_iff_isField
    (thetaSurjective_padicComplexInt p).2.1]
  exact DeRhamValuation.isField_of_ringEquiv
    (thetaPadicComplexIntInvertPEquiv p).symm (Field.toIsField ℂ_[p])

private lemma exists_cyclotomic_sum_zero_padicComplexInt :
    ∃ ζ : TiltPerfection.CompatibleRootSystem 𝓞_ℂ_[p] p,
      let ε := TiltPerfection.toPreTilt p ζ
      TiltPerfection.IsCyclotomicRootSystem p ζ ∧ ε ≠ 1 ∧
        (∑ i ∈ Finset.range p, (((frobeniusEquiv (TiltRing p 𝓞_ℂ_[p]) p).symm ε).untilt) ^ i) = 0 ∧
        RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) =
          Ideal.span {ThetaKernel.xiCyclotomic ε} := by
  obtain ⟨_, ζ, _, ⟨hζ0, _, hε_ne⟩, _, hkerCyc, _, _, _⟩ := thetaPrincipalKernel_padicComplexInt p
  let ε := TiltPerfection.toPreTilt p ζ
  have hmem : ThetaKernel.xiCyclotomic ε ∈ RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) :=
    hkerCyc ▸ Ideal.mem_span_singleton_self _
  exact ⟨ζ, hζ0, hε_ne, (ThetaKernel.xiCyclotomic_mem_ker_iff ε).mp hmem, hkerCyc⟩

/-- Unconditionally under `[Fact p.Prime]`, `BDeRhamPlus 𝓞_ℂ_[p] p` is an integral domain. -/
theorem isDomain_bDeRhamPlus_padicComplexInt : IsDomain (BDeRhamPlus 𝓞_ℂ_[p] p) :=
  let ⟨_, _, _, hcyc, hkerCyc⟩ := exists_cyclotomic_sum_zero_padicComplexInt p
  bDeRhamPlus_isDomain_of_cyclotomic hcyc hkerCyc
    (isMaximal_ker_fontaineThetaInvertP_padicComplexInt p)

/-- Unconditionally under `[Fact p.Prime]`, `BDeRhamPlus 𝓞_ℂ_[p] p` has characteristic zero. -/
theorem charZero_bDeRhamPlus_padicComplexInt : CharZero (BDeRhamPlus 𝓞_ℂ_[p] p) :=
  let ⟨_, _, _, hcyc, hkerCyc⟩ := exists_cyclotomic_sum_zero_padicComplexInt p
  bDeRhamPlus_charZero_of_cyclotomic hcyc hkerCyc
    (isMaximal_ker_fontaineThetaInvertP_padicComplexInt p)

/-- Unconditionally under `[Fact p.Prime]`, `BDeRhamPlus 𝓞_ℂ_[p] p` is a local ring. -/
theorem isLocalRing_bDeRhamPlus_padicComplexInt : IsLocalRing (BDeRhamPlus 𝓞_ℂ_[p] p) :=
  let ⟨_, _, _, hcyc, hkerCyc⟩ := exists_cyclotomic_sum_zero_padicComplexInt p
  bDeRhamPlus_isLocalRing_of_cyclotomic hcyc hkerCyc
    (isMaximal_ker_fontaineThetaInvertP_padicComplexInt p)

/-- **Unconditional DVR Theorem for `BDeRhamPlus 𝓞_ℂ_[p] p`**. -/
theorem isDiscreteValuationRing_bDeRhamPlus_padicComplexInt :
    let _ : IsDomain (BDeRhamPlus 𝓞_ℂ_[p] p) := isDomain_bDeRhamPlus_padicComplexInt p
    IsDiscreteValuationRing (BDeRhamPlus 𝓞_ℂ_[p] p) :=
  let ⟨_, _, _, hcyc, hkerCyc⟩ := exists_cyclotomic_sum_zero_padicComplexInt p
  bDeRhamPlus_isDiscreteValuationRing_of_cyclotomic hcyc hkerCyc
    (isMaximal_ker_fontaineThetaInvertP_padicComplexInt p)

/-- **Unconditional Period-Field Theorem for `BDeRham 𝓞_ℂ_[p] p`**. -/
theorem isField_bDeRham_padicComplexInt : IsField (BDeRham 𝓞_ℂ_[p] p) :=
  let ⟨_, _, _, hcyc, hkerCyc⟩ := exists_cyclotomic_sum_zero_padicComplexInt p
  bDeRham_isField_of_cyclotomic hcyc hkerCyc
    (isMaximal_ker_fontaineThetaInvertP_padicComplexInt p)

/-- Canonical residue-field isomorphism `ResidueField (BDeRhamPlus 𝓞_ℂ_[p] p) ≃+* ℂ_[p]`. -/
@[expose] noncomputable def bDeRhamPlusResidueEquivPadicComplexInt :
    let _ : IsLocalRing (BDeRhamPlus 𝓞_ℂ_[p] p) := isLocalRing_bDeRhamPlus_padicComplexInt p
    IsLocalRing.ResidueField (BDeRhamPlus 𝓞_ℂ_[p] p) ≃+* ℂ_[p] := by
  let _ : IsLocalRing (BDeRhamPlus 𝓞_ℂ_[p] p) := isLocalRing_bDeRhamPlus_padicComplexInt p
  let φ : BDeRhamPlus 𝓞_ℂ_[p] p →+* ℂ_[p] :=
    (thetaPadicComplexIntInvertPEquiv p).toRingHom.comp (fontaineThetaDeRham 𝓞_ℂ_[p] p)
  have hsurj : Function.Surjective φ :=
    (thetaPadicComplexIntInvertPEquiv p).surjective.comp (thetaSurjective_padicComplexInt p).2.2
  have hmax : RingHom.ker φ = IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) :=
    IsLocalRing.ker_eq_maximalIdeal φ hsurj
  exact (Ideal.quotEquivOfEq hmax.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- `bDeRhamPlusResidueEquivPadicComplexInt` evaluates residue classes via
`fontaineThetaDeRham`. -/
@[simp]
theorem bDeRhamPlusResidueEquivPadicComplexInt_residue (x : BDeRhamPlus 𝓞_ℂ_[p] p) :
    let _ : IsLocalRing (BDeRhamPlus 𝓞_ℂ_[p] p) := isLocalRing_bDeRhamPlus_padicComplexInt p
    bDeRhamPlusResidueEquivPadicComplexInt p (IsLocalRing.residue _ x) =
      thetaPadicComplexIntInvertPEquiv p (fontaineThetaDeRham 𝓞_ℂ_[p] p x) := rfl

/-- **Crown-Jewel Classical Uniformizer Theorem on `𝓞_ℂ_[p]`**: unconditional existence under
`[Fact p.Prime]` of a nontrivial cyclotomic tower `ζ` in `𝓞_ℂ_[p]` whose logarithmic period
`t = log([ε]) ∈ BDeRhamPlus 𝓞_ℂ_[p] p` is a nonzero irreducible uniformizer generating the maximal
ideal, every `Fil^k = (t ^ k)`, `BDeRham 𝓞_ℂ_[p] p ≃ (BDeRhamPlus 𝓞_ℂ_[p] p)[1/t]`, and obeying
`t(ε^a) = ι_{ℤ_p}(a) * t` for all `a : ℤ_[p]`. -/
theorem tDeRham_exists_uniformizer_padicComplexInt :
    let _ : IsDomain (BDeRhamPlus 𝓞_ℂ_[p] p) := isDomain_bDeRhamPlus_padicComplexInt p
    let _ : IsLocalRing (BDeRhamPlus 𝓞_ℂ_[p] p) := isLocalRing_bDeRhamPlus_padicComplexInt p
    ∃ (ζ : TiltPerfection.CompatibleRootSystem 𝓞_ℂ_[p] p)
      (hζ : TiltPerfection.IsCyclotomicRootSystem p ζ),
      let ε := TiltPerfection.toPreTilt p ζ
      let hε : ε.untilt = 1 := TiltPerfection.untilt_of_isCyclotomicRootSystem hζ
      let t := FontaineLog.fontainePeriodT 𝓞_ℂ_[p] p ε hε
      ε ≠ 1 ∧
      (Irreducible t ∧ t ≠ 0) ∧
      (IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t} ∧
        RingHom.ker (fontaineThetaDeRham 𝓞_ℂ_[p] p) = Ideal.span {t}) ∧
      (∀ k : ℕ, DeRhamValuation.filBDeRhamPlus 𝓞_ℂ_[p] p k = Ideal.span {t ^ k}) ∧
      IsLocalization.Away t (BDeRham 𝓞_ℂ_[p] p) ∧
      (∀ a : ℤ_[p],
        FontaineLog.fontainePeriodT 𝓞_ℂ_[p] p (TiltPerfection.epsPadicPow p ζ hζ a)
          (TiltPerfection.untilt_of_isCyclotomicRootSystem
            (cyclotomicPadicPow_isCyclotomic ζ hζ a)) =
          bDeRhamPlusPadicIntHom p 𝓞_ℂ_[p] a * t) := by
  intro _ _
  obtain ⟨ζ, hζ, hε_ne, hcyc, hkerCyc⟩ := exists_cyclotomic_sum_zero_padicComplexInt p
  have hmax := isMaximal_ker_fontaineThetaInvertP_padicComplexInt p
  have hp_reg : (p : 𝓞_ℂ_[p]) ∈ (𝓞_ℂ_[p])⁰ :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hdist : WittVector.IsDistinguished
      (ThetaKernel.xiCyclotomic (TiltPerfection.toPreTilt p ζ)) :=
    ThetaKernel.isDistinguished_xiCyclotomic (TiltPerfection.untilt_of_isCyclotomicRootSystem hζ)
  exact ⟨ζ, hζ, hε_ne,
    ⟨tDeRham_irreducible_of_cyclotomic hcyc hkerCyc hmax,
      tDeRham_ne_zero_of_cyclotomic hcyc hkerCyc hmax⟩,
    bDeRhamPlus_maximalIdeal_eq_span_tDeRham hcyc hkerCyc hmax,
    fun k ↦ deRhamFiltration_eq_span_tDeRham_pow hcyc hkerCyc k,
    bDeRham_isLocalizationAway_tDeRham hcyc hkerCyc hmax,
    fun a ↦ tDeRham_epsPadicPow hp_reg hdist hkerCyc ζ hζ a⟩

end PadicComplexClassical

/-! ### 5. Unramified Degeneration (`ℤ_[p]`) and Comprehensive Hypothesis-Sharpness Suite -/

section UnramifiedAndSharpness

variable (p : ℕ) [hp : Fact p.Prime]

/-- Over unramified `ℤ_[p]`, every `ε : TiltRing p ℤ_[p]` with `ε.untilt = 1` satisfies `ε = 1` and
`FontaineLog.fontainePeriodT ℤ_[p] p ε hε = 0`. -/
theorem tDeRham_padicInt_eq_zero (ε : TiltRing p ℤ_[p]) (hε : ε.untilt = 1) :
    ε = 1 ∧ FontaineLog.fontainePeriodT ℤ_[p] p ε hε = 0 := by
  have hε1 : ε = 1 := (TiltPerfection.preTiltPadicIntEquiv p).injective <| by
    rw [map_one, TiltPerfection.preTiltPadicIntEquiv_apply, ← PreTilt.mk_untilt_eq_coeff_zero, hε,
      map_one, map_one]
  refine ⟨hε1, ?_⟩
  subst hε1
  exact FontaineLog.fontainePeriodT_one ℤ_[p] p

/-- **Unramified Degeneration on `ℤ_[p]`**: `θ : W(ℤ_p♭) →+* ℤ_[p]` is bijective with trivial
rationalized kernel, and `BDeRhamPlus ℤ_[p] p ≃+* ℚ_[p]` is a field (hence not a DVR). -/
theorem bDeRhamPlus_unramified_padicInt :
    let _ : IsDomain (BDeRhamPlus ℤ_[p] p) :=
      (DeRhamValuation.bDeRhamPlusPadicIntEquiv p).toMulEquiv.isDomain ℚ_[p]
    Function.Bijective (WittVector.fontaineTheta ℤ_[p] p) ∧
      RingHom.ker (fontaineThetaInvertP ℤ_[p] p) = ⊥ ∧
      IsField (BDeRhamPlus ℤ_[p] p) ∧
      ¬IsDiscreteValuationRing (BDeRhamPlus ℤ_[p] p) := by
  intro _
  have hbij := DeRhamValuation.bijective_fontaineTheta_padicInt p
  have hker0 : RingHom.ker (WittVector.fontaineTheta ℤ_[p] p) = Ideal.span {0} := by
    rw [Ideal.span_singleton_zero, RingHom.ker_eq_bot_iff_eq_zero]
    exact fun _ hw ↦ hbij.1 (hw.trans (map_zero _).symm)
  have hkerQ : RingHom.ker (fontaineThetaInvertP ℤ_[p] p) = ⊥ := by
    rw [ThetaKernel.ker_fontaineThetaInvertP_eq_span_xi hker0, map_zero, Ideal.span_singleton_zero]
  exact ⟨hbij, hkerQ,
    DeRhamValuation.isField_of_ringEquiv (DeRhamValuation.bDeRhamPlusPadicIntEquiv p).symm
      (Field.toIsField ℚ_[p]),
    DeRhamValuation.not_isDiscreteValuationRing_bDeRhamPlus_padicInt p⟩

attribute [local instance] TiltPerfection.instFactNotIsUnitTatePolyP
  TiltPerfection.instIsAdicCompleteSpanPTatePoly TiltPerfection.instCharPTruncPolyModP
  TiltPerfection.instFactNotIsUnitTruncPolyModP
  TiltPerfection.instIsAdicCompleteSpanPTruncPolyModP in
/-- **Sharpness of mod-`p` Frobenius surjectivity** on `TatePoly p` and `TruncPolyModP p`. -/
theorem thetaSharpness_frobenius_surjectivity :
    ¬Function.Surjective (_root_.frobenius (ModP (TiltPerfection.TatePoly p) p) p) ∧
      ¬Function.Surjective (WittVector.fontaineTheta (TiltPerfection.TatePoly p) p) ∧
      ¬Function.Surjective (_root_.frobenius (TiltPerfection.TruncPolyModP p) p) ∧
      ¬Function.Surjective (WittVector.fontaineTheta (TiltPerfection.TruncPolyModP p) p) :=
  ⟨TiltPerfection.not_surjective_frobenius_modP_tatePoly p,
    TiltPerfection.not_surjective_fontaineTheta_tatePoly p,
    TiltPerfection.not_surjective_frobenius_truncPolyModP p,
    TiltPerfection.not_surjective_fontaineTheta_truncPolyModP p⟩

attribute [local instance] thetaFactNotIsUnitPadicComplexInt thetaIsAdicCompletePadicComplexInt
  ThetaKernel.instNontrivialPreTilt in
/-- **Sharpness of distinguishedness on `𝓞_ℂ_[p]`** for `ξ ^ 2` and `p * ξ`. -/
theorem thetaSharpness_nonprimitive_padicComplexInt :
    ∃ ξ : AInfRing p 𝓞_ℂ_[p], WittVector.IsDistinguished ξ ∧
      RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {ξ} ∧
      (ξ ^ 2 ≠ 0 ∧ (p : AInfRing p 𝓞_ℂ_[p]) * ξ ≠ 0) ∧
      (¬WittVector.IsDistinguished (ξ ^ 2) ∧
        ¬WittVector.IsDistinguished ((p : AInfRing p 𝓞_ℂ_[p]) * ξ)) ∧
      Ideal.span {ξ ^ 2} < RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) ∧
      Ideal.span {(p : AInfRing p 𝓞_ℂ_[p]) * ξ} <
        RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) := by
  obtain ⟨wflat, _, _, _, hkerP, _, _, _, _⟩ := thetaPrincipalKernel_padicComplexInt p
  let ξ : AInfRing p 𝓞_ℂ_[p] := ThetaKernel.xiOfUntiltP wflat
  have hdist : WittVector.IsDistinguished ξ := ThetaKernel.isDistinguished_xiOfUntiltP wflat
  have hreg : ξ ∈ (AInfRing p 𝓞_ℂ_[p])⁰ := ThetaKernel.xiOfUntiltP_mem_nonZeroDivisors wflat
  have hξ_ker : ξ ∈ RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) :=
    hkerP ▸ Ideal.mem_span_singleton_self ξ
  have hsq_ne : ξ ^ 2 ≠ 0 := by
    rw [sq]
    exact nonZeroDivisors.ne_zero (Submonoid.mul_mem _ hreg hreg)
  have hp_mul_ne : (p : AInfRing p 𝓞_ℂ_[p]) * ξ ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero hreg (WittVector.eq_zero_of_p_mul_eq_zero ξ (by
      rw [mul_comm]
      exact h0))
  exact ⟨ξ, hdist, hkerP, ⟨hsq_ne, hp_mul_ne⟩,
    ⟨ThetaKernel.not_isDistinguished_sq_of_mem_ker hξ_ker,
      ThetaKernel.not_isDistinguished_p_mul_of_mem_ker hξ_ker⟩,
    ThetaKernel.span_sq_lt_ker_fontaineTheta hdist hkerP,
    ThetaKernel.span_p_mul_lt_ker_fontaineTheta hdist hkerP⟩

/-- **Sharpness of maximality for DVR completions and `ℚ`-coefficients for `log(1 + X)`**:
`AdicCompletion (span {X}) ℤ[X]` is an integral domain that fails to be a DVR because `(X)` is not
maximal in `ℤ[X]`, and `log(1 + X) ∈ ℚ⟦X⟧` admits no preimage in `(Localization.Away (p : ℤ))⟦X⟧`.
-/
theorem bDeRhamSharpness_dvr_and_logarithm :
    IsDomain (AdicCompletion (Ideal.span {(Polynomial.X : ℤ[X])}) ℤ[X]) ∧
      ¬(Ideal.span {(Polynomial.X : ℤ[X])}).IsMaximal ∧
      ¬IsDiscreteValuationRing (AdicCompletion (Ideal.span {(Polynomial.X : ℤ[X])}) ℤ[X]) ∧
      ¬∃ g : PowerSeries (Localization.Away (p : ℤ)),
        PowerSeries.map
          (Localization.awayLift (Int.castRingHom ℚ) (p : ℤ)
            (isUnit_iff_ne_zero.mpr (by simp [hp.out.ne_zero]))) g =
          PowerSeries.log ℚ :=
  ⟨DeRhamValuation.isDomain_adicCompletion_intPolyX,
    DeRhamValuation.not_isDiscreteValuationRing_adicCompletion_intPolyX.1,
    DeRhamValuation.not_isDiscreteValuationRing_adicCompletion_intPolyX.2,
    FontaineLog.not_exists_localizationAwayInt_powerSeries_map_eq_log p⟩

end UnramifiedAndSharpness

end PaperLib.FontaineTheory
