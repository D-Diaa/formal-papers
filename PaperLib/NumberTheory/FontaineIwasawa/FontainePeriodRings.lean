module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.DividedPowerEnvelope.Envelope
public import PaperLib.NumberTheory.PadicHodge.PeriodAlgebra
public import PaperLib.RingTheory.Perfectoid.DeRhamPeriod
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.DividedPowers.Padic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.WittVector.Compare

/-!
# Fontaine's Period Rings, Filtrations, and Fundamental Exact Sequence

Under standard Lean axioms, this module constructs and connects Fontaine's hierarchy of $p$-adic
period rings (`PeriodTilt`, `Ainf`, `BHT`, `BDeRhamPlus`, `BDeRham`, `AcrisAlg`, `Acris`,
`BcrisPlus`, `beSubring`) together with their Frobenius automorphisms, semilinear Galois actions,
exhaustively separated decreasing filtrations, and the fundamental exact sequence:

1. **Integral tilts $R^\flat$, Fontaine's $A_{\mathrm{inf}}(R) = W(R^\flat)$, bijective Frobenius,
   and Galois functoriality**: `PadicHodge.PeriodTilt`, `PadicHodge.Ainf`,
   `PadicHodge.ainfFrobeniusEquiv`, functorial maps `PadicHodge.ainfMap` and automorphisms
   `PadicHodge.ainfGaloisEquiv`, commutation $\varphi \circ g = g \circ \varphi$, and general
   $(p)$-adic Galois equivariance of Fontaine's $\theta \colon A_{\mathrm{inf}}(R) \to R$.
2. **Hodge--Tate period algebra $B_{\mathrm{HT}}(K) = K[t, t^{-1}]$**: graded pieces
   `PadicHodge.bhtGradedSubmodule` ($\simeq_K K$), exhaustive separated decreasing filtration
   `PadicHodge.bhtFiltration`, twisted Galois action `PadicHodge.bhtTwistHom` /
   `PadicHodge.bhtTwistEquiv`, and the Tate--Sen invariant theorem
   `PadicHodge.mem_bhtTwistInvariants_iff_const`.
3. **De Rham fractional filtration**: uniformizer-independent fractional $\mathbb{Z}$-filtration
   `PadicHodge.dvrFiltration` on the fraction field of any discrete valuation ring (antitonicity,
   multiplicativity, exhaustiveness, separatedness), instantiated on Fontaine's
   `(BDeRhamPlus K° p, BDeRham K° p)` over characteristic-zero perfectoid fields and $\mathbb{C}_p$.
4. **Crystalline and semistable period rings ($A_{\mathrm{cris}}, B_{\mathrm{cris}}^+, B_e,
   B_{\mathrm{st}}$) and Fontaine's fundamental exact sequence**: Berthelot's divided-power
   envelope `PadicHodge.AcrisAlg` over `(ℤ_[p], (p), PadicInt.dividedPowers p)`, its $(p)$-adic
   completion `PadicHodge.Acris`, $p$-inversion `PadicHodge.BcrisPlus`, fixed subring
   `PadicHodge.beSubring` ($B_e = B_{\mathrm{cris}}^{\varphi = 1}$), polynomial $B_{\mathrm{st}}$
   simultaneous $(\varphi = 1, N = 0)$ characterization with monodromy-sharpness counterexample,
   abstract fundamental exact sequence `PadicHodge.IsFundamentalPeriodExact` with quotient
   isomorphism $B_e / F \simeq_F B_{\mathrm{dR}} / B_{\mathrm{dR}}^+$, and non-degenerate classical
   realization on $K((X))$ (`PadicHodge.isFundamentalPeriodExact_laurentSeries`).

## Main declarations

* `PadicHodge.PeriodTilt`, `PadicHodge.Ainf`, `PadicHodge.ainfFrobeniusEquiv`,
  `PadicHodge.ainfMap`, `PadicHodge.ainfGaloisEquiv`, `PadicHodge.fontaineTheta_ainfMap`,
  `PadicHodge.fontaineTheta_ainfGaloisEquiv`, `PadicHodge.padicIntToAinf`.
* `PadicHodge.BHT`, `PadicHodge.bhtCoeffProj`, `PadicHodge.bhtGradedSubmodule`,
  `PadicHodge.bhtGradedEquiv`, `PadicHodge.bhtFiltration`,
  `PadicHodge.isExhaustiveSeparatedDecreasing_bhtFiltration`, `PadicHodge.bhtTwistHom`,
  `PadicHodge.bhtTwistEquiv`, `PadicHodge.mem_bhtTwistInvariants_iff_const`.
* `PadicHodge.dvrFiltration`, `PadicHodge.dvrFiltration_eq_of_irreducible`,
  `PadicHodge.dvrFiltration_antitone`, `PadicHodge.dvrFiltration_mul_mem`,
  `PadicHodge.iSup_dvrFiltration_eq_top`, `PadicHodge.iInf_dvrFiltration_eq_bot`,
  `PadicHodge.bdRFiltration`, `PadicHodge.bdRFiltration_padicComplex_exhaustive_separated`.
* `PadicHodge.ainfThetaPlusPIdeal`, `PadicHodge.AcrisAlg`, `PadicHodge.Acris`,
  `PadicHodge.BcrisPlus`, `PadicHodge.beSubring`,
  `PadicHodge.mem_bst_frob_one_monodromy_zero_iff`,
  `PadicHodge.exists_polyFrob_fixed_not_monodromy_zero`,
  `PadicHodge.fundamentalDiffMap`, `PadicHodge.IsFundamentalPeriodExact`,
  `PadicHodge.beQuotientEquivBdRQuotient`,
  `PadicHodge.laurentNegPolyHom`, `PadicHodge.laurentPosPowerSeriesHom`,
  `PadicHodge.isFundamentalPeriodExact_laurentSeries`.
-/

@[expose] public section

universe u v

open Ideal Polynomial TauCeti.Huber TauCeti.Perfectoid
open scoped nonZeroDivisors

namespace PadicHodge

/-! ### 1. Integral tilts $R^\flat$, Fontaine's $A_{\mathrm{inf}}(R)$, Frobenius, and Galois maps -/

section AinfTheory

/-- The integral perfection tilt $R^\flat = \varprojlim_{x \mapsto x^p} R / p R$ of a commutative
ring $R$ at $p$. -/
abbrev PeriodTilt (p : ℕ) (R : Type u) [CommRing R] : Type u := PreTilt R p

/-- Fontaine's infinitesimal period ring $A_{\mathrm{inf}}(R) = W(R^\flat)$ of $p$-typical Witt
vectors over the integral tilt $R^\flat$. -/
abbrev Ainf (p : ℕ) (R : Type u) [CommRing R] : Type u := WittVector p (PeriodTilt p R)

private lemma wittMap_comp {p : ℕ} [Fact p.Prime] {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T] (f : S →+* T) (g : R →+* S) :
    (WittVector.map (p := p) f).comp (WittVector.map g) = WittVector.map (f.comp g) :=
  RingHom.ext fun _ ↦ WittVector.ext fun _ ↦ by simp

private lemma wittMap_comp_apply {p : ℕ} [Fact p.Prime] {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T] (f : S →+* T) (g : R →+* S) (w : WittVector p R) :
    WittVector.map (p := p) f (WittVector.map g w) = WittVector.map (f.comp g) w := by
  rw [← RingHom.comp_apply, wittMap_comp]

private lemma map_wittGhostComponent (p : ℕ) [Fact p.Prime] {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (w : WittVector p R) :
    f (WittVector.ghostComponent n w) = WittVector.ghostComponent n (WittVector.map f w) := by
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply, MvPolynomial.map_aeval,
    MvPolynomial.aeval_def, RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
  exact congrArg (fun g ↦ MvPolynomial.eval₂ (algebraMap ℤ S) g _) (funext fun _ ↦ by simp)

/-- Bijective Witt-vector Frobenius automorphism $\varphi \colon A_{\mathrm{inf}}(R) \simeq+*
A_{\mathrm{inf}}(R)$ induced by the perfection Frobenius equivalence on $R^\flat$. -/
noncomputable def ainfFrobeniusEquiv (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] : Ainf p R ≃+* Ainf p R :=
  RingEquiv.ofRingHom
    (WittVector.map (frobeniusEquiv (PeriodTilt p R) p).toRingHom)
    (WittVector.map (frobeniusEquiv (PeriodTilt p R) p).symm.toRingHom)
    (by
      rw [wittMap_comp]
      convert WittVector.map_id (p := p) (R := PeriodTilt p R)
      exact RingHom.ext fun z ↦ (frobeniusEquiv (PeriodTilt p R) p).apply_symm_apply z)
    (by
      rw [wittMap_comp]
      convert WittVector.map_id (p := p) (R := PeriodTilt p R)
      exact RingHom.ext fun z ↦ (frobeniusEquiv (PeriodTilt p R) p).symm_apply_apply z)

/-- Unfolded `toRingHom` of `PadicHodge.ainfFrobeniusEquiv`. -/
theorem ainfFrobeniusEquiv_def (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] :
    (ainfFrobeniusEquiv p R).toRingHom =
      WittVector.map (frobeniusEquiv (PeriodTilt p R) p).toRingHom := rfl

/-- On Witt coordinates, `ainfFrobeniusEquiv p R` raises each coordinate to its $p$-th power. -/
@[simp, grind =]
theorem coeff_ainfFrobeniusEquiv {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] (x : Ainf p R) (n : ℕ) :
    (ainfFrobeniusEquiv p R x).coeff n = x.coeff n ^ p := by
  change (WittVector.map (frobeniusEquiv (PeriodTilt p R) p).toRingHom x).coeff n = x.coeff n ^ p
  rw [WittVector.map_coeff]
  rfl

/-- `ainfFrobeniusEquiv` raises Teichmüller lifts $[z] \in A_{\mathrm{inf}}(R)$ to $[z^p]$. -/
@[simp, grind =]
theorem ainfFrobeniusEquiv_teichmuller {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] (z : PeriodTilt p R) :
    ainfFrobeniusEquiv p R (WittVector.teichmuller p z) = WittVector.teichmuller p (z ^ p) := by
  change WittVector.map (frobeniusEquiv (PeriodTilt p R) p).toRingHom
    (WittVector.teichmuller p z) = WittVector.teichmuller p (z ^ p)
  rw [WittVector.map_teichmuller]
  rfl

/-- Functorial reduction homomorphism $R / p R \to+* S / p S$ induced by $f \colon R \to+* S$. -/
def modPRingHom (p : ℕ) {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) :
    ModP R p →+* ModP S p :=
  Ideal.quotientMap (Ideal.span {(p : S)}) f fun x hx ↦ by
    rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨f y, by simp⟩

@[simp, grind =]
theorem modPRingHom_mk (p : ℕ) {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) :
    modPRingHom p f (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (f r) := rfl

/-- Functorial tilt homomorphism $R^\flat \to+* S^\flat$ induced by $f \colon R \to+* S$. -/
def periodTiltMap (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] (f : R →+* S) :
    PeriodTilt p R →+* PeriodTilt p S :=
  Perfection.map p (modPRingHom p f)

@[simp, grind =]
theorem coeff_periodTiltMap (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    (f : R →+* S) (n : ℕ) (z : PeriodTilt p R) :
    Perfection.coeff (ModP S p) p n (periodTiltMap p f z) =
      modPRingHom p f (Perfection.coeff (ModP R p) p n z) := rfl

/-- Functorial ring homomorphism $A_{\mathrm{inf}}(f) \colon A_{\mathrm{inf}}(R) \to+*
A_{\mathrm{inf}}(S)$ induced by $f \colon R \to+* S$. -/
noncomputable def ainfMap (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] (f : R →+* S) :
    Ainf p R →+* Ainf p S :=
  WittVector.map (periodTiltMap p f)

/-- Identity functoriality of `PadicHodge.ainfMap`. -/
@[simp, grind =]
theorem ainfMap_id (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] :
    ainfMap p (RingHom.id R) = RingHom.id (Ainf p R) := by
  have htilt : periodTiltMap p (RingHom.id R) = RingHom.id (PeriodTilt p R) :=
    RingHom.ext fun z ↦ Perfection.ext fun n ↦ by
      rw [coeff_periodTiltMap, RingHom.id_apply]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff (ModP R p) p n z)
      rw [← hr]; rfl
  rw [ainfMap, htilt, WittVector.map_id]

/-- Composition functoriality of `PadicHodge.ainfMap`. -/
theorem ainfMap_comp (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)] [Fact ¬IsUnit (p : T)]
    (g : S →+* T) (f : R →+* S) :
    (ainfMap p g).comp (ainfMap p f) = ainfMap p (g.comp f) := by
  rw [ainfMap, ainfMap, ainfMap, wittMap_comp]
  refine congrArg WittVector.map (RingHom.ext fun z ↦ Perfection.ext fun n ↦ ?_)
  simp only [RingHom.comp_apply, coeff_periodTiltMap]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff (ModP R p) p n z)
  rw [← hr]; rfl

/-- `ainfMap` commutes with `ainfFrobeniusEquiv`. -/
theorem ainfFrobeniusEquiv_ainfMap (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    (f : R →+* S) (x : Ainf p R) :
    ainfFrobeniusEquiv p S (ainfMap p f x) = ainfMap p f (ainfFrobeniusEquiv p R x) := by
  refine WittVector.ext fun n ↦ ?_
  rw [coeff_ainfFrobeniusEquiv, ainfMap, WittVector.map_coeff, WittVector.map_coeff,
    coeff_ainfFrobeniusEquiv, map_pow]

/-- Ring automorphism of $A_{\mathrm{inf}}(R)$ induced by an element $g \in G$ acting by
semiring automorphisms on $R$. -/
noncomputable def ainfGaloisEquiv (p : ℕ) [Fact p.Prime] (G : Type*) (R : Type u)
    [Group G] [CommRing R] [Fact ¬IsUnit (p : R)] [MulSemiringAction G R] (g : G) :
    Ainf p R ≃+* Ainf p R :=
  RingEquiv.ofRingHom
    (ainfMap p (MulSemiringAction.toRingHom G R g))
    (ainfMap p (MulSemiringAction.toRingHom G R g⁻¹))
    (by
      rw [ainfMap_comp]
      have h : (MulSemiringAction.toRingHom G R g).comp (MulSemiringAction.toRingHom G R g⁻¹) =
          RingHom.id R := by ext r; simp
      rw [h, ainfMap_id])
    (by
      rw [ainfMap_comp]
      have h : (MulSemiringAction.toRingHom G R g⁻¹).comp (MulSemiringAction.toRingHom G R g) =
          RingHom.id R := by ext r; simp
      rw [h, ainfMap_id])

@[simp, grind =]
theorem ainfGaloisEquiv_toRingHom (p : ℕ) [Fact p.Prime] {G : Type*} {R : Type u}
    [Group G] [CommRing R] [Fact ¬IsUnit (p : R)] [MulSemiringAction G R] (g : G) :
    (ainfGaloisEquiv p G R g : Ainf p R →+* Ainf p R) =
      ainfMap p (MulSemiringAction.toRingHom G R g) := rfl

/-- Identity element law for `ainfGaloisEquiv`. -/
@[simp, grind =]
theorem ainfGaloisEquiv_one (p : ℕ) [Fact p.Prime] (G : Type*) (R : Type u)
    [Group G] [CommRing R] [Fact ¬IsUnit (p : R)] [MulSemiringAction G R] :
    ainfGaloisEquiv p G R 1 = RingEquiv.refl (Ainf p R) := by
  refine RingEquiv.ext fun x ↦ ?_
  change ainfMap p (MulSemiringAction.toRingHom G R 1) x = x
  have h1 : MulSemiringAction.toRingHom G R (1 : G) = RingHom.id R := by ext r; simp
  rw [h1, ainfMap_id, RingHom.id_apply]

/-- Multiplication law for `ainfGaloisEquiv`. -/
theorem ainfGaloisEquiv_mul (p : ℕ) [Fact p.Prime] {G : Type*} {R : Type u}
    [Group G] [CommRing R] [Fact ¬IsUnit (p : R)] [MulSemiringAction G R]
    (g h : G) (x : Ainf p R) :
    ainfGaloisEquiv p G R (g * h) x =
      ainfGaloisEquiv p G R g (ainfGaloisEquiv p G R h x) := by
  change ainfMap p (MulSemiringAction.toRingHom G R (g * h)) x =
    ((ainfMap p (MulSemiringAction.toRingHom G R g)).comp
      (ainfMap p (MulSemiringAction.toRingHom G R h))) x
  rw [ainfMap_comp]
  have hm : (MulSemiringAction.toRingHom G R g).comp (MulSemiringAction.toRingHom G R h) =
      MulSemiringAction.toRingHom G R (g * h) := by ext r; simp [mul_smul]
  rw [hm]

/-- Naturality $\theta_S \circ A_{\mathrm{inf}}(f) = f \circ \theta_R$ of Fontaine's homomorphism
$\theta \colon A_{\mathrm{inf}}(R) \to+* R$ along any ring homomorphism between $(p)$-adically
complete rings. -/
theorem fontaineTheta_ainfMap (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (f : R →+* S) (x : Ainf p R) :
    WittVector.fontaineTheta S p (ainfMap p f x) = f (WittVector.fontaineTheta R p x) := by
  let IR : Ideal R := Ideal.span {(p : R)}
  let IS : Ideal S := Ideal.span {(p : S)}
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := IS) (M := S) _ fun n ↦ ?_)
  cases n with
  | zero => simp [SModEq.zero]
  | succ n =>
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
    let fn : (R ⧸ IR ^ (n + 1)) →+* (S ⧸ IS ^ (n + 1)) :=
      Ideal.quotientMap (IS ^ (n + 1)) f fun a ha ↦ by
        rw [Ideal.span_singleton_pow] at ha ⊢
        rcases Ideal.mem_span_singleton.mp ha with ⟨b, rfl⟩
        exact Ideal.mem_span_singleton.mpr ⟨f b, by simp⟩
    have hfn : Ideal.Quotient.mk (IS ^ (n + 1)) (f (WittVector.fontaineTheta R p x)) =
        fn (Ideal.Quotient.mk (IR ^ (n + 1)) (WittVector.fontaineTheta R p x)) := rfl
    rw [hfn, WittVector.mk_pow_fontaineTheta, WittVector.mk_pow_fontaineTheta]
    have hghost : ∀ w : WittVector p (R ⧸ IR),
        WittVector.ghostComponentModPPow n (WittVector.map (modPRingHom p f) w) =
          fn (WittVector.ghostComponentModPPow n w) := fun w ↦ by
      obtain ⟨w0, rfl⟩ := WittVector.map_surjective _ Ideal.Quotient.mk_surjective w
      have hmap : WittVector.map (modPRingHom p f) (WittVector.map (Ideal.Quotient.mk IR) w0) =
          WittVector.map (Ideal.Quotient.mk IS) (WittVector.map f w0) := by
        rw [wittMap_comp_apply, wittMap_comp_apply]; rfl
      rw [hmap, WittVector.ghostComponentModPPow_map_mk, WittVector.ghostComponentModPPow_map_mk]
      exact (congrArg (Ideal.Quotient.mk (IS ^ (n + 1)))
        (map_wittGhostComponent p f n w0)).symm
    let eR := frobeniusEquiv (PeriodTilt p R) p
    let eS := frobeniusEquiv (PeriodTilt p S) p
    have hfrob : ∀ z : PeriodTilt p R,
        eS.symm (periodTiltMap p f z) = periodTiltMap p f (eR.symm z) :=
      fun z ↦ eS.injective <| by
        rw [RingEquiv.apply_symm_apply]
        change periodTiltMap p f z = (periodTiltMap p f (eR.symm z)) ^ p
        rw [← map_pow]
        exact congrArg (periodTiltMap p f) (eR.apply_symm_apply z).symm
    have hfrobIter : ∀ (k : ℕ) (z : PeriodTilt p R),
        eS.symm^[k] (periodTiltMap p f z) = periodTiltMap p f (eR.symm^[k] z) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hfrob]
    dsimp [WittVector.fontaineThetaModPPow, ainfMap]
    rw [← hghost, wittMap_comp_apply, wittMap_comp_apply, wittMap_comp_apply, wittMap_comp_apply]
    refine congrArg (fun h : PeriodTilt p R →+* ModP S p ↦
      WittVector.ghostComponentModPPow n (WittVector.map h x)) (RingHom.ext fun z ↦ ?_)
    change PreTilt.coeff 0 (eS.symm^[n] (periodTiltMap p f z)) =
      modPRingHom p f (PreTilt.coeff 0 (eR.symm^[n] z))
    rw [hfrobIter]; rfl

/-- Galois equivariance $\theta(g \cdot x) = g \cdot \theta(x)$ of Fontaine's $\theta$ over any
$(p)$-adically complete ring carrying a $G$-action. -/
theorem fontaineTheta_ainfGaloisEquiv (p : ℕ) [Fact p.Prime] {G : Type*} {R : Type u}
    [Group G] [CommRing R] [Fact ¬IsUnit (p : R)] [MulSemiringAction G R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (g : G) (x : Ainf p R) :
    WittVector.fontaineTheta R p (ainfGaloisEquiv p G R g x) =
      g • WittVector.fontaineTheta R p x :=
  fontaineTheta_ainfMap p (MulSemiringAction.toRingHom G R g) x

/-- Canonical $\mathbb{Z}_p$-algebra homomorphism $\mathbb{Z}_p \to+* A_{\mathrm{inf}}(R)$ via
$\mathbb{Z}_p \simeq W(\mathbb{F}_p) \to W(R^\flat)$. -/
noncomputable def padicIntToAinf (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] : ℤ_[p] →+* Ainf p R :=
  (WittVector.map (ZMod.castHom dvd_rfl (PeriodTilt p R))).comp (WittVector.fromPadicInt p)

/-- Canonical $\mathbb{Z}_p$-algebra structure on $A_{\mathrm{inf}}(R)$. -/
noncomputable instance instAlgebraPadicIntAinf (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] : Algebra ℤ_[p] (Ainf p R) :=
  (padicIntToAinf p R).toAlgebra

end AinfTheory

/-! ### 2. Hodge--Tate period algebra $B_{\mathrm{HT}}(K) = K[t, t^{-1}]$ and Tate--Sen invariants
-/

section BHTTheory

/-- Fontaine's graded Hodge--Tate period ring $B_{\mathrm{HT}}(K) = K[t, t^{-1}]$ over $K$. -/
abbrev BHT (K : Type u) [CommSemiring K] : Type u := LaurentPolynomial K

/-- Coordinate $i$-th Laurent-coefficient projection $B_{\mathrm{HT}}(K) \to_K K$. -/
noncomputable def bhtCoeffProj (K : Type u) [CommSemiring K] (i : ℤ) : BHT K →ₗ[K] K where
  toFun f := f.coeff i
  map_add' f g := by simp
  map_smul' c f := by simp

@[simp, grind =]
theorem bhtCoeffProj_apply {K : Type u} [CommSemiring K] (i : ℤ) (f : BHT K) :
    bhtCoeffProj K i f = f.coeff i := rfl

/-- The homogeneous degree-$i$ Hodge--Tate component $K \cdot t^i \le B_{\mathrm{HT}}(K)$. -/
def bhtGradedSubmodule (K : Type u) [CommSemiring K] (i : ℤ) : Submodule K (BHT K) where
  carrier := {f | ∀ n : ℤ, n ≠ i → f.coeff n = 0}
  zero_mem' _ _ := by simp
  add_mem' {f g} hf hg n hn := by
    have hf0 : f.coeff n = 0 := hf n hn
    have hg0 : g.coeff n = 0 := hg n hn
    simp [hf0, hg0]
  smul_mem' c {f} hf n hn := by
    have hf0 : f.coeff n = 0 := hf n hn
    simp [hf0]

@[simp, grind =]
theorem mem_bhtGradedSubmodule_iff {K : Type u} [CommSemiring K] {i : ℤ} {f : BHT K} :
    f ∈ bhtGradedSubmodule K i ↔ ∀ n : ℤ, n ≠ i → f.coeff n = 0 := Iff.rfl

private lemma coeff_C_mul_T {K : Type u} [CommRing K] (c : K) (i n : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T i).coeff n = if n = i then c else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change Finsupp.single i c n = if n = i then c else 0
  rw [Finsupp.single_apply]
  by_cases h : i = n
  · subst h; simp
  · have hn : n ≠ i := fun hni ↦ h hni.symm
    simp [h, hn]

/-- Linear isomorphism $K \simeq_K K \cdot t^i$ onto the $i$-th graded piece of $B_{\mathrm{HT}}$.
-/
noncomputable def bhtGradedEquiv (K : Type u) [CommRing K] (i : ℤ) :
    K ≃ₗ[K] bhtGradedSubmodule K i where
  toFun c := ⟨LaurentPolynomial.C c * LaurentPolynomial.T i, fun n hn ↦ by
    change (LaurentPolynomial.C c * LaurentPolynomial.T i).coeff n = 0
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    change Finsupp.single i c n = 0
    rw [Finsupp.single_apply, ite_eq_right_iff]
    exact fun h ↦ False.elim (hn h.symm)⟩
  map_add' a b := Subtype.ext <| LaurentPolynomial.ext fun n ↦ by
    change (LaurentPolynomial.C (a + b) * LaurentPolynomial.T i).coeff n =
      (LaurentPolynomial.C a * LaurentPolynomial.T i +
        LaurentPolynomial.C b * LaurentPolynomial.T i).coeff n
    rw [map_add, add_mul]
  map_smul' c a := Subtype.ext <| LaurentPolynomial.ext fun n ↦ by
    change (LaurentPolynomial.C (c * a) * LaurentPolynomial.T i).coeff n =
      (c • (LaurentPolynomial.C a * LaurentPolynomial.T i)).coeff n
    rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, ← mul_assoc, ← map_mul]
  invFun f := f.1.coeff i
  left_inv c := by
    change (LaurentPolynomial.C c * LaurentPolynomial.T i).coeff i = c
    simp [coeff_C_mul_T]
  right_inv f := Subtype.ext <| LaurentPolynomial.ext fun n ↦ by
    change (LaurentPolynomial.C (f.1.coeff i) * LaurentPolynomial.T i).coeff n = f.1.coeff n
    rw [coeff_C_mul_T]
    split_ifs with hn
    · subst hn; rfl
    · exact (mem_bhtGradedSubmodule_iff.mp f.2 n hn).symm

/-- Decreasing Hodge--Tate filtration $\mathrm{Fil}^i B_{\mathrm{HT}}(K) = \bigoplus_{n \ge i}
K \cdot t^n$. -/
def bhtFiltration (K : Type u) [CommRing K] (i : ℤ) : Submodule K (BHT K) where
  carrier := {f | ∀ n : ℤ, n < i → f.coeff n = 0}
  zero_mem' _ _ := by simp
  add_mem' {f g} hf hg n hn := by
    have hf0 : f.coeff n = 0 := hf n hn
    have hg0 : g.coeff n = 0 := hg n hn
    simp [hf0, hg0]
  smul_mem' c {f} hf n hn := by
    have hf0 : f.coeff n = 0 := hf n hn
    simp [hf0]

@[simp, grind =]
theorem mem_bhtFiltration_iff {K : Type u} [CommRing K] {i : ℤ} {f : BHT K} :
    f ∈ bhtFiltration K i ↔ ∀ n : ℤ, n < i → f.coeff n = 0 := Iff.rfl

/-- `bhtFiltration K` is exhaustive, separated, and decreasing on $B_{\mathrm{HT}}(K)$. -/
theorem isExhaustiveSeparatedDecreasing_bhtFiltration (K : Type u) [CommRing K] :
    Submodule.IsExhaustiveSeparatedDecreasing (bhtFiltration K) := by
  refine ⟨fun i j hij f hf n hn ↦ hf n (lt_of_lt_of_le hn hij), ?_, ?_⟩
  · rw [eq_top_iff]
    intro f _
    by_cases hf : f.coeff.support.Nonempty
    · refine Submodule.mem_iSup_of_mem (f.coeff.support.min' hf) fun n hn ↦ ?_
      by_contra hne
      exact not_le_of_gt hn (f.coeff.support.min'_le n (Finsupp.mem_support_iff.mpr hne))
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hf
      have hf0 : f = 0 := LaurentPolynomial.ext fun n ↦ by simp [hf]
      rw [hf0]
      exact zero_mem _
  · rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    refine LaurentPolynomial.ext fun n ↦ ?_
    have hmem : f ∈ bhtFiltration K (n + 1) := (Submodule.mem_iInf _).mp hf (n + 1)
    simpa using mem_bhtFiltration_iff.mp hmem n (by omega)

private lemma eq_sum_support_C_mul_T {K : Type u} [CommRing K] (f : BHT K) :
    f = ∑ a ∈ f.coeff.support, LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T a := by
  refine LaurentPolynomial.ext fun n ↦ ?_
  have hsum : (∑ a ∈ f.coeff.support,
      LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T a).coeff n =
      ∑ a ∈ f.coeff.support,
        (LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T a).coeff n :=
    map_sum (bhtCoeffProj K n)
      (fun a ↦ LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T a) f.coeff.support
  rw [hsum]
  simp_rw [coeff_C_mul_T]
  by_cases hn : n ∈ f.coeff.support
  · rw [Finset.sum_eq_single n
      (fun a _ han ↦ ite_eq_right_iff.mpr fun h : n = a ↦ False.elim (han h.symm))
      (fun h ↦ False.elim (h hn))]
    simp
  · rw [Finset.sum_eq_zero fun a ha ↦
      ite_eq_right_iff.mpr fun h : n = a ↦ False.elim (hn (h.symm ▸ ha))]
    exact Finsupp.notMem_support_iff.mp hn

/-- Multiplicativity of `bhtFiltration`: $\mathrm{Fil}^i \cdot \mathrm{Fil}^j \subseteq
\mathrm{Fil}^{i + j}$. -/
theorem bhtFiltration_mul_mem {K : Type u} [CommRing K] {i j : ℤ} {f g : BHT K}
    (hf : f ∈ bhtFiltration K i) (hg : g ∈ bhtFiltration K j) :
    f * g ∈ bhtFiltration K (i + j) := by
  rw [eq_sum_support_C_mul_T f, eq_sum_support_C_mul_T g, Finset.sum_mul]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  have hai : i ≤ a := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp ha) (mem_bhtFiltration_iff.mp hf a (not_le.mp hlt))
  have hbj : j ≤ b := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hb) (mem_bhtFiltration_iff.mp hg b (not_le.mp hlt))
  have hmon : (LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T a) *
      (LaurentPolynomial.C (g.coeff b) * LaurentPolynomial.T b) =
      LaurentPolynomial.C (f.coeff a * g.coeff b) * LaurentPolynomial.T (a + b) := by
    calc (LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T a) *
            (LaurentPolynomial.C (g.coeff b) * LaurentPolynomial.T b)
        = (LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.C (g.coeff b)) *
            (LaurentPolynomial.T a * LaurentPolynomial.T b) := by ring
      _ = LaurentPolynomial.C (f.coeff a * g.coeff b) * LaurentPolynomial.T (a + b) := by
          rw [← map_mul, ← LaurentPolynomial.T_add]
  rw [hmon, mem_bhtFiltration_iff]
  intro n hn
  rw [coeff_C_mul_T, ite_eq_right_iff]
  intro h; omega

/-- The canonical monomial unit $t \in B_{\mathrm{HT}}(K)^\times$. -/
noncomputable def bhtUnitT (K : Type u) [CommRing K] : (BHT K)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private lemma bhtUnitT_zpow_val {K : Type u} [CommRing K] (n : ℤ) :
    ((bhtUnitT K) ^ n).val = LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    exact (LaurentPolynomial.T_add k 1).symm
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (-1) = _
    rw [← LaurentPolynomial.T_add]
    ring_nf

/-- Scaled monomial unit $u \cdot t \in B_{\mathrm{HT}}(K)^\times$ associated to $u \in K^\times$.
-/
noncomputable def bhtTwistedUnit {K : Type u} [CommRing K] (u : Kˣ) : (BHT K)ˣ :=
  Units.map LaurentPolynomial.C.toMonoidHom u * bhtUnitT K

private lemma bhtTwistedUnit_zpow_val {K : Type u} [CommRing K] (u : Kˣ) (n : ℤ) :
    ((bhtTwistedUnit u) ^ n).val =
      LaurentPolynomial.C ((u ^ n : Kˣ) : K) * LaurentPolynomial.T n := by
  rw [bhtTwistedUnit, mul_zpow, Units.val_mul, ← MonoidHom.map_zpow, bhtUnitT_zpow_val]
  rfl

/-- Cyclotomic-twisted Galois endomorphism of $B_{\mathrm{HT}}(K)$ associated to a character
$\chi \colon G \to* K^\times$, acting by $g \cdot (c t^n) = (g \cdot c)\,\chi(g)^n t^n$. -/
noncomputable def bhtTwistHom {G : Type*} {K : Type u} [Group G] [CommRing K]
    [MulSemiringAction G K] (χ : G →* Kˣ) (g : G) : BHT K →+* BHT K :=
  LaurentPolynomial.eval₂
    (LaurentPolynomial.C.comp (MulSemiringAction.toRingHom G K g))
    (bhtTwistedUnit (χ g))

@[simp, grind =]
theorem bhtTwistHom_C {G : Type*} {K : Type u} [Group G] [CommRing K]
    [MulSemiringAction G K] (χ : G →* Kˣ) (g : G) (c : K) :
    bhtTwistHom χ g (LaurentPolynomial.C c) = LaurentPolynomial.C (g • c) := by
  simp [bhtTwistHom]

@[simp, grind =]
theorem bhtTwistHom_T {G : Type*} {K : Type u} [Group G] [CommRing K]
    [MulSemiringAction G K] (χ : G →* Kˣ) (g : G) (n : ℤ) :
    bhtTwistHom χ g (LaurentPolynomial.T n) =
      LaurentPolynomial.C ((χ g ^ n : Kˣ) : K) * LaurentPolynomial.T n := by
  rw [bhtTwistHom, LaurentPolynomial.eval₂_T, bhtTwistedUnit_zpow_val]

@[simp, grind =]
theorem coeff_bhtTwistHom {G : Type*} {K : Type u} [Group G] [CommRing K]
    [MulSemiringAction G K] (χ : G →* Kˣ) (g : G) (f : BHT K) (n : ℤ) :
    (bhtTwistHom χ g f).coeff n = (g • f.coeff n) * ((χ g ^ n : Kˣ) : K) := by
  conv_lhs => rw [eq_sum_support_C_mul_T f, map_sum]
  have hsum : (∑ a ∈ f.coeff.support,
      bhtTwistHom χ g (LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T a)).coeff n =
      ∑ a ∈ f.coeff.support,
        (bhtTwistHom χ g (LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T a)).coeff n :=
    map_sum (bhtCoeffProj K n) _ f.coeff.support
  rw [hsum]
  have hterm : ∀ a : ℤ,
      (bhtTwistHom χ g (LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T a)).coeff n =
        if n = a then (g • f.coeff a) * ((χ g ^ a : Kˣ) : K) else 0 := fun a ↦ by
    rw [map_mul, bhtTwistHom_C, bhtTwistHom_T, ← mul_assoc, ← map_mul, coeff_C_mul_T]
  simp_rw [hterm]
  by_cases hn : n ∈ f.coeff.support
  · rw [Finset.sum_eq_single n
      (fun a _ han ↦ ite_eq_right_iff.mpr fun h : n = a ↦ False.elim (han h.symm))
      (fun h ↦ False.elim (h hn))]
    simp
  · rw [Finset.sum_eq_zero fun a ha ↦
      ite_eq_right_iff.mpr fun h : n = a ↦ False.elim (hn (h.symm ▸ ha))]
    have h0 : f.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
    rw [h0, smul_zero, zero_mul]

/-- Identity action law for `bhtTwistHom`. -/
@[simp, grind =]
theorem bhtTwistHom_one {G : Type*} {K : Type u} [Group G] [CommRing K]
    [MulSemiringAction G K] (χ : G →* Kˣ) :
    bhtTwistHom χ (1 : G) = RingHom.id (BHT K) := by
  refine RingHom.ext fun f ↦ LaurentPolynomial.ext fun n ↦ ?_
  simp [coeff_bhtTwistHom]

/-- Multiplication law for `bhtTwistHom` when $G$ fixes the values of $\chi$ (as holds for
$\chi_{\mathrm{cyc}} \colon G_K \to \mathbb{Z}_p^\times \subseteq K^\times$). -/
theorem bhtTwistHom_mul {G : Type*} {K : Type u} [Group G] [CommRing K]
    [MulSemiringAction G K] {χ : G →* Kˣ}
    (hχ : ∀ g h : G, g • ((χ h : Kˣ) : K) = ((χ h : Kˣ) : K))
    (g h : G) (f : BHT K) :
    bhtTwistHom χ (g * h) f = bhtTwistHom χ g (bhtTwistHom χ h f) := by
  refine LaurentPolynomial.ext fun n ↦ ?_
  rw [coeff_bhtTwistHom, coeff_bhtTwistHom, coeff_bhtTwistHom, smul_mul', mul_smul, mul_assoc]
  congr 1
  let ug : Kˣ →* Kˣ := Units.map (MulSemiringAction.toRingHom G K g).toMonoidHom
  have hug : ug (χ h) = χ h := Units.ext (hχ g h)
  have hpow : g • ((χ h ^ n : Kˣ) : K) = ((χ h ^ n : Kˣ) : K) := by
    change (ug (χ h ^ n) : K) = ((χ h ^ n : Kˣ) : K)
    rw [map_zpow, hug]
  rw [hpow, map_mul, mul_zpow, Units.val_mul, mul_comm (((χ h ^ n : Kˣ) : K))]

/-- Ring automorphism of $B_{\mathrm{HT}}(K)$ when $G$ fixes the values of $\chi$. -/
noncomputable def bhtTwistEquiv {G : Type*} {K : Type u} [Group G] [CommRing K]
    [MulSemiringAction G K] {χ : G →* Kˣ}
    (hχ : ∀ g h : G, g • ((χ h : Kˣ) : K) = ((χ h : Kˣ) : K)) (g : G) :
    BHT K ≃+* BHT K :=
  RingEquiv.ofRingHom (bhtTwistHom χ g) (bhtTwistHom χ g⁻¹)
    (RingHom.ext fun f ↦ by simp [← bhtTwistHom_mul hχ])
    (RingHom.ext fun f ↦ by simp [← bhtTwistHom_mul hχ])

/-- `bhtTwistHom` preserves each homogeneous graded component $K \cdot t^i$. -/
theorem bhtTwistHom_mem_bhtGradedSubmodule {G : Type*} {K : Type u} [Group G] [CommRing K]
    [MulSemiringAction G K] (χ : G →* Kˣ) (g : G) {i : ℤ} {f : BHT K}
    (hf : f ∈ bhtGradedSubmodule K i) :
    bhtTwistHom χ g f ∈ bhtGradedSubmodule K i := by
  rw [mem_bhtGradedSubmodule_iff] at hf ⊢
  intro n hn
  rw [coeff_bhtTwistHom, hf n hn, smul_zero, zero_mul]

/-- `bhtTwistHom` preserves each step of `bhtFiltration K`. -/
theorem bhtTwistHom_mem_bhtFiltration {G : Type*} {K : Type u} [Group G] [CommRing K]
    [MulSemiringAction G K] (χ : G →* Kˣ) (g : G) {i : ℤ} {f : BHT K}
    (hf : f ∈ bhtFiltration K i) :
    bhtTwistHom χ g f ∈ bhtFiltration K i := by
  rw [mem_bhtFiltration_iff] at hf ⊢
  intro n hn
  rw [coeff_bhtTwistHom, hf n hn, smul_zero, zero_mul]

/-- **Tate--Sen Hodge--Tate Invariant Theorem**: over a domain $K$, if for every nonzero integer
$n \neq 0$ there exists $h \in G$ acting trivially on $K$ with $\chi(h)^n \neq 1$, then the
$G$-invariants of $B_{\mathrm{HT}}(K)$ consist strictly of $G$-invariant constants $K^G \cdot t^0$.
-/
theorem mem_bhtTwistInvariants_iff_const {G : Type*} {K : Type u} [Group G] [CommRing K]
    [IsDomain K] [MulSemiringAction G K] {χ : G →* Kˣ}
    (hnt : ∀ n : ℤ, n ≠ 0 → ∃ h : G, (∀ c : K, h • c = c) ∧ χ h ^ n ≠ 1)
    (f : BHT K) :
    (∀ g : G, bhtTwistHom χ g f = f) ↔
      (∀ n : ℤ, n ≠ 0 → f.coeff n = 0) ∧ (∀ g : G, g • f.coeff 0 = f.coeff 0) := by
  refine ⟨fun hinv ↦ ⟨fun n hn ↦ ?_, fun g ↦ ?_⟩, fun ⟨hzero, h0⟩ g ↦ ?_⟩
  · obtain ⟨h, htriv, hne⟩ := hnt n hn
    have hcoeff : (bhtTwistHom χ h f).coeff n = f.coeff n := by rw [hinv h]
    rw [coeff_bhtTwistHom, htriv (f.coeff n)] at hcoeff
    have hmul : f.coeff n * (((χ h ^ n : Kˣ) : K) - 1) = 0 := by
      rw [mul_sub, mul_one, hcoeff, sub_self]
    rcases mul_eq_zero.mp hmul with hc0 | hunit
    · exact hc0
    · exact False.elim (hne (Units.ext (sub_eq_zero.mp hunit)))
  · have hcoeff : (bhtTwistHom χ g f).coeff 0 = f.coeff 0 := by rw [hinv g]
    simpa [coeff_bhtTwistHom] using hcoeff
  · refine LaurentPolynomial.ext fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [coeff_bhtTwistHom, h0 g]
    · rw [coeff_bhtTwistHom, hzero n hn, smul_zero, zero_mul]

end BHTTheory

/-! ### 3. Canonical DVR fractional filtration on $B_{\mathrm{dR}}$ and $\mathbb{C}_p$ -/

section DeRhamFiltration

section DVRBasic
variable {A : Type u} {L : Type v} [CommRing A] [Field L] [Algebra A L]

/-- The $\mathbb{Z}$-indexed fractional-ideal de Rham filtration $\mathrm{Fil}^i L = A \cdot
\varpi^i \le L$ on the fraction field $L$ of a discrete valuation ring $A$ with uniformizer
$\varpi$. -/
def dvrFiltration (ϖ : A) (i : ℤ) : Submodule A L :=
  Submodule.span A {(algebraMap A L ϖ) ^ i}

@[simp, grind =]
theorem mem_dvrFiltration_iff {ϖ : A} {i : ℤ} {x : L} :
    x ∈ dvrFiltration (L := L) ϖ i ↔ ∃ a : A, a • (algebraMap A L ϖ) ^ i = x :=
  Submodule.mem_span_singleton

/-- At index $0$, $\mathrm{Fil}^0 L$ is the image of $A$ in $L$. -/
theorem dvrFiltration_zero_eq_range (ϖ : A) :
    dvrFiltration (L := L) ϖ 0 = LinearMap.range (Algebra.linearMap A L) := by
  ext x
  simp [mem_dvrFiltration_iff, Algebra.smul_def]

end DVRBasic

private lemma algebraMap_ne_zero_of_ne_zero {A : Type u} {L : Type v} [CommRing A] [Field L]
    [Algebra A L] [IsFractionRing A L] {x : A} (hx : x ≠ 0) : algebraMap A L x ≠ 0 :=
  fun h ↦ hx (IsFractionRing.injective A L (h.trans (map_zero _).symm))

section GeneralDVR
variable {A : Type u} {L : Type v} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field L] [Algebra A L] [IsFractionRing A L]

/-- `dvrFiltration` is independent of the choice of irreducible uniformizer of $A$. -/
theorem dvrFiltration_eq_of_irreducible {ϖ₁ ϖ₂ : A} (h₁ : Irreducible ϖ₁) (h₂ : Irreducible ϖ₂)
    (i : ℤ) :
    dvrFiltration (L := L) ϖ₁ i = dvrFiltration (L := L) ϖ₂ i := by
  obtain ⟨u, rfl⟩ := IsDiscreteValuationRing.associated_of_irreducible A h₁ h₂
  have hu0 : algebraMap A L (u : A) ≠ 0 := algebraMap_ne_zero_of_ne_zero (Units.ne_zero u)
  have hϖ0 : algebraMap A L ϖ₁ ≠ 0 := algebraMap_ne_zero_of_ne_zero h₁.ne_zero
  ext x
  simp only [mem_dvrFiltration_iff, map_mul, mul_zpow]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · by_cases hi : 0 ≤ i
    · lift i to ℕ using hi
      refine ⟨a * (u⁻¹ ^ i : Aˣ), ?_⟩
      rw [Algebra.smul_def] at ha ⊢
      rw [← ha, map_mul, Units.val_pow_eq_pow_val, map_pow, zpow_natCast, zpow_natCast]
      have hcancel : algebraMap A L ↑u⁻¹ * algebraMap A L ↑u = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      calc algebraMap A L a * (algebraMap A L ↑u⁻¹) ^ i *
            (algebraMap A L ϖ₁ ^ i * (algebraMap A L ↑u) ^ i)
          = algebraMap A L a * algebraMap A L ϖ₁ ^ i *
              (algebraMap A L ↑u⁻¹ * algebraMap A L ↑u) ^ i := by ring
        _ = algebraMap A L a * algebraMap A L ϖ₁ ^ i := by rw [hcancel, one_pow, mul_one]
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.mp hi))
      refine ⟨a * (u ^ k : Aˣ), ?_⟩
      rw [Algebra.smul_def] at ha ⊢
      rw [← ha, map_mul, Units.val_pow_eq_pow_val, map_pow, zpow_neg, zpow_neg, zpow_natCast,
        zpow_natCast]
      field_simp [hu0, hϖ0]
  · by_cases hi : 0 ≤ i
    · lift i to ℕ using hi
      refine ⟨a * (u ^ i : Aˣ), ?_⟩
      rw [Algebra.smul_def] at ha ⊢
      rw [← ha, map_mul, Units.val_pow_eq_pow_val, map_pow, zpow_natCast, zpow_natCast]
      ring
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.mp hi))
      refine ⟨a * (u⁻¹ ^ k : Aˣ), ?_⟩
      rw [Algebra.smul_def] at ha ⊢
      rw [← ha, map_mul, Units.val_pow_eq_pow_val, map_pow, zpow_neg, zpow_neg, zpow_natCast,
        zpow_natCast]
      have h : algebraMap A L ↑u⁻¹ * algebraMap A L ↑u = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have hpow : (algebraMap A L ↑u⁻¹) ^ k * (algebraMap A L ↑u) ^ k = 1 := by
        rw [← mul_pow, h, one_pow]
      have huinv0 : algebraMap A L (u⁻¹ : Aˣ) ≠ 0 :=
        algebraMap_ne_zero_of_ne_zero (Units.ne_zero u⁻¹)
      field_simp [hu0, huinv0, hϖ0]
      calc algebraMap A L a * (algebraMap A L ↑u⁻¹) ^ k * (algebraMap A L ↑u) ^ k
          = algebraMap A L a * ((algebraMap A L ↑u⁻¹) ^ k * (algebraMap A L ↑u) ^ k) := by ring
        _ = algebraMap A L a := by rw [hpow, mul_one]

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- `dvrFiltration` is decreasing (antitone) for any irreducible uniformizer $\varpi$. -/
theorem dvrFiltration_antitone {ϖ : A} (hϖ : Irreducible ϖ) :
    Antitone (dvrFiltration (L := L) ϖ) := by
  intro i j hij x hx
  rcases mem_dvrFiltration_iff.mp hx with ⟨a, rfl⟩
  have hϖ0 : algebraMap A L ϖ ≠ 0 := algebraMap_ne_zero_of_ne_zero hϖ.ne_zero
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij)
  refine mem_dvrFiltration_iff.mpr ⟨a * ϖ ^ k, ?_⟩
  have hj : j = i + k := by omega
  rw [hj, zpow_add₀ hϖ0, zpow_natCast, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]
  ring

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- Multiplicativity of `dvrFiltration`: $\mathrm{Fil}^i L \cdot \mathrm{Fil}^j L \subseteq
\mathrm{Fil}^{i + j} L$. -/
theorem dvrFiltration_mul_mem {ϖ : A} (hϖ : Irreducible ϖ) {i j : ℤ} {x y : L}
    (hx : x ∈ dvrFiltration (L := L) ϖ i) (hy : y ∈ dvrFiltration (L := L) ϖ j) :
    x * y ∈ dvrFiltration (L := L) ϖ (i + j) := by
  rcases mem_dvrFiltration_iff.mp hx with ⟨a, rfl⟩
  rcases mem_dvrFiltration_iff.mp hy with ⟨b, rfl⟩
  have hϖ0 : algebraMap A L ϖ ≠ 0 := algebraMap_ne_zero_of_ne_zero hϖ.ne_zero
  refine mem_dvrFiltration_iff.mpr ⟨a * b, ?_⟩
  rw [zpow_add₀ hϖ0, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
  ring

/-- Exhaustiveness $\bigsqcup_{i \in \mathbb{Z}} \mathrm{Fil}^i L = \top$ of `dvrFiltration`. -/
theorem iSup_dvrFiltration_eq_top {ϖ : A} (hϖ : Irreducible ϖ) :
    (⨆ i : ℤ, dvrFiltration (L := L) ϖ i) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective A⁰ z
  have hb0 : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbL : algebraMap A L (b : A) ≠ 0 := algebraMap_ne_zero_of_ne_zero hb0
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
  refine Submodule.mem_iSup_of_mem (-(k : ℤ)) ?_
  refine mem_dvrFiltration_iff.mpr ⟨a * (u⁻¹ : Aˣ), ?_⟩
  rw [Algebra.smul_def, map_mul, zpow_neg, zpow_natCast]
  apply mul_right_cancel₀ hbL
  have hmk : IsLocalization.mk' L a b * algebraMap A L (b : A) = algebraMap A L a := by
    rw [mul_comm]; exact IsLocalization.mk'_spec' L a b
  rw [hmk, hu, map_mul, map_pow]
  have hϖk : algebraMap A L ϖ ^ k ≠ 0 := pow_ne_zero k (algebraMap_ne_zero_of_ne_zero hϖ.ne_zero)
  have hu_inv : algebraMap A L (u⁻¹ : Aˣ) * algebraMap A L (u : A) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  calc algebraMap A L a * algebraMap A L ↑u⁻¹ * (algebraMap A L ϖ ^ k)⁻¹ *
          (algebraMap A L ↑u * algebraMap A L ϖ ^ k)
      = algebraMap A L a * (algebraMap A L ↑u⁻¹ * algebraMap A L ↑u) *
          ((algebraMap A L ϖ ^ k)⁻¹ * algebraMap A L ϖ ^ k) := by ring
    _ = algebraMap A L a := by rw [hu_inv, inv_mul_cancel₀ hϖk, mul_one, mul_one]

/-- Separatedness $\bigcap_{i \in \mathbb{Z}} \mathrm{Fil}^i L = \bot$ of `dvrFiltration`. -/
theorem iInf_dvrFiltration_eq_bot {ϖ : A} (hϖ : Irreducible ϖ) :
    (⨅ i : ℤ, dvrFiltration (L := L) ϖ i) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  by_contra hz0
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective A⁰ z
  rw [← hab] at hz0 hz
  have ha0 : a ≠ 0 := fun ha ↦ hz0 (by simp [ha])
  have hb0 : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨m, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨k, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
  have hmem := mem_dvrFiltration_iff.mp ((Submodule.mem_iInf _).mp hz ((m : ℤ) - (k : ℤ) + 1))
  rcases hmem with ⟨c, hc⟩
  have hϖ0 : algebraMap A L ϖ ≠ 0 := algebraMap_ne_zero_of_ne_zero hϖ.ne_zero
  rw [Algebra.smul_def] at hc
  have hmul : algebraMap A L c * (algebraMap A L ϖ ^ ((m : ℤ) - (k : ℤ) + 1) *
      algebraMap A L (b : A)) = algebraMap A L a := by
    calc algebraMap A L c * (algebraMap A L ϖ ^ ((m : ℤ) - (k : ℤ) + 1) * algebraMap A L (b : A))
        = (algebraMap A L c * algebraMap A L ϖ ^ ((m : ℤ) - (k : ℤ) + 1)) *
            algebraMap A L (b : A) := by ring
      _ = algebraMap A L (b : A) * IsLocalization.mk' L a b := by rw [hc, mul_comm]
      _ = algebraMap A L a := IsLocalization.mk'_spec' L a b
  have hpowL : algebraMap A L ϖ ^ ((m : ℤ) - (k : ℤ) + 1) * algebraMap A L (b : A) =
      algebraMap A L ((ub : A) * ϖ ^ (m + 1)) := by
    rw [hub, map_mul, map_mul, map_pow, map_pow]
    have hexp : (m : ℤ) - (k : ℤ) + 1 + (k : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
    calc algebraMap A L ϖ ^ ((m : ℤ) - (k : ℤ) + 1) *
            (algebraMap A L ↑ub * algebraMap A L ϖ ^ k)
        = algebraMap A L ↑ub *
            (algebraMap A L ϖ ^ ((m : ℤ) - (k : ℤ) + 1) * algebraMap A L ϖ ^ (k : ℤ)) := by
          rw [zpow_natCast]; ring
      _ = algebraMap A L ↑ub * algebraMap A L ϖ ^ (m + 1) := by
          rw [← zpow_add₀ hϖ0, hexp, zpow_natCast]
  rw [hpowL, ← map_mul] at hmul
  have heqA : c * ((ub : A) * ϖ ^ (m + 1)) = a := IsFractionRing.injective A L hmul
  rw [hua] at heqA
  have hcancel : c * ((ub : A) * ϖ) = (ua : A) := by
    apply mul_right_cancel₀ (pow_ne_zero m hϖ.ne_zero)
    calc c * ((ub : A) * ϖ) * ϖ ^ m
        = c * ((ub : A) * (ϖ * ϖ ^ m)) := by ring
      _ = c * ((ub : A) * ϖ ^ (m + 1)) := by rw [pow_succ']
      _ = (ua : A) * ϖ ^ m := heqA
  have hunit : IsUnit ϖ := isUnit_of_dvd_unit ⟨c * (ub : A), by rw [← hcancel]; ring⟩ ua.isUnit
  exact hϖ.not_isUnit hunit

end GeneralDVR

/-- Canonical uniformizer-independent de Rham filtration $\mathrm{Fil}^i B_{\mathrm{dR}}(K^\circ,
p)$ over any characteristic-zero perfectoid field $K$. -/
noncomputable def bdRFiltration (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] (i : ℤ) :
    Submodule (BDeRhamPlus (powerBoundedSubring K) p) (BDeRham (powerBoundedSubring K) p) := by
  let _ : Field (BDeRham (powerBoundedSubring K) p) :=
    (IsPerfectoidField.isField_bDeRham_powerBoundedSubring (p := p) (K := K)).toField
  exact dvrFiltration (Classical.choose
    (IsDiscreteValuationRing.exists_irreducible (BDeRhamPlus (powerBoundedSubring K) p))) i

/-- On $\mathbb{C}_p$, Fontaine's de Rham filtration `bdRFiltration p ℂ_[p]` is antitone,
exhaustive ($\bigsqcup_i \mathrm{Fil}^i = \top$), and separated ($\bigcap_i \mathrm{Fil}^i =
\bot$). -/
theorem bdRFiltration_padicComplex_exhaustive_separated (p : ℕ) [Fact p.Prime] :
    Antitone (bdRFiltration p ℂ_[p]) ∧
    (⨆ i : ℤ, bdRFiltration p ℂ_[p] i) = ⊤ ∧
    (⨅ i : ℤ, bdRFiltration p ℂ_[p] i) = ⊥ := by
  let _ : Field (BDeRham (powerBoundedSubring ℂ_[p]) p) :=
    (IsPerfectoidField.isField_bDeRham_powerBoundedSubring (p := p) (K := ℂ_[p])).toField
  have hϖ : Irreducible (Classical.choose
      (IsDiscreteValuationRing.exists_irreducible (BDeRhamPlus (powerBoundedSubring ℂ_[p]) p))) :=
    Classical.choose_spec
      (IsDiscreteValuationRing.exists_irreducible (BDeRhamPlus (powerBoundedSubring ℂ_[p]) p))
  exact ⟨dvrFiltration_antitone hϖ, iSup_dvrFiltration_eq_top hϖ, iInf_dvrFiltration_eq_bot hϖ⟩

end DeRhamFiltration

/-! ### 4. Crystalline & semistable period rings ($A_{\mathrm{cris}}, B_{\mathrm{cris}}^+, B_e,
B_{\mathrm{st}}$) and Fontaine's fundamental exact sequence -/

section CrystallineAndFundamentalExact

/-- The ideal $\ker(\theta) \sqcup (p) \triangleleft A_{\mathrm{inf}}(R)$ thickened in Fontaine's
construction of $A_{\mathrm{cris}}(R)$. -/
noncomputable def ainfThetaPlusPIdeal (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] : Ideal (Ainf p R) :=
  RingHom.ker (WittVector.fontaineTheta R p) ⊔ Ideal.span {(p : Ainf p R)}

/-- Berthelot's algebraic divided-power envelope $D_{A_{\mathrm{inf}}(R), \gamma_p}(\ker \theta +
(p))$ over $(\mathbb{Z}_p, (p), \gamma_p)$. -/
abbrev AcrisAlg (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] : Type u :=
  DividedPowerAlgebra (Ainf p R) (ainfThetaPlusPIdeal p R) ⧸
    DividedPowers.envelopeQuotIdeal (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p R)

/-- Definitional agreement of `PadicHodge.AcrisAlg` with `DividedPowers.DPEnvelope`. -/
theorem acrisAlg_eq_dpEnvelope (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] :
    AcrisAlg p R =
      DividedPowers.DPEnvelope (PadicInt.dividedPowers p) (ainfThetaPlusPIdeal p R) := rfl

/-- Fontaine's integral crystalline period ring $A_{\mathrm{cris}}(R)$, defined as the $(p)$-adic
completion of `AcrisAlg p R`. -/
abbrev Acris (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] : Type u :=
  AdicCompletion (Ideal.span {(p : AcrisAlg p R)}) (AcrisAlg p R)

/-- Fontaine's positive crystalline period ring
$B_{\mathrm{cris}}^+(R) = A_{\mathrm{cris}}(R)[1/p]$. -/
abbrev BcrisPlus (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] : Type u :=
  Localization.Away (p : Acris p R)

/-- Fontaine's Frobenius-invariant subring $B_e = B_{\mathrm{cris}}^{\varphi = 1}$ associated to a
ring endomorphism $\varphi \colon B_{\mathrm{cris}} \to+* B_{\mathrm{cris}}$. -/
def beSubring {Bcris : Type*} [CommRing Bcris] (φ : Bcris →+* Bcris) : Subring Bcris :=
  RingHom.eqLocus φ (RingHom.id Bcris)

@[simp, grind =]
theorem mem_beSubring_iff {Bcris : Type*} [CommRing Bcris] {φ : Bcris →+* Bcris} {x : Bcris} :
    x ∈ beSubring φ ↔ φ x = x := Iff.rfl

/-- Simultaneous $(\varphi = 1, N = 0)$ invariants inside the polynomial semistable ring
$B_{\mathrm{st}} = B_{\mathrm{cris}}[X]$ equal $B_e = B_{\mathrm{cris}}^{\varphi = 1}$. -/
theorem mem_bst_frob_one_monodromy_zero_iff {Bcris : Type*} [CommRing Bcris]
    [NoZeroSMulDivisors ℕ Bcris] (φ : Bcris →+* Bcris) (p : ℕ) (P : Bcris[X]) :
    (polyFrob φ (p : Bcris) P = P ∧ polyMonodromy Bcris P = 0) ↔
      ∃ b ∈ beSubring φ, P = Polynomial.C b := by
  refine ⟨fun ⟨hφ, hN⟩ ↦ ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := bst_fixed_iff.mp ⟨hφ, hN⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact bst_fixed_iff.mpr ⟨b, hb, rfl⟩

/-- **Sharpness of monodromy condition $N = 0$**: on $B_{\mathrm{cris}} = \mathbb{Q}[T, T^{-1}]$
with Frobenius $\varphi(T) = p T$, the element $T^{-1}$ satisfies $\varphi(T^{-1}) = p^{-1}
T^{-1}$, so $P = T^{-1} X \in B_{\mathrm{cris}}[X]$ satisfies $\mathrm{polyFrob}(P) = P$ while
$\mathrm{polyMonodromy}(P) = -T^{-1} \neq 0$. -/
theorem exists_polyFrob_fixed_not_monodromy_zero (p : ℕ) [hp : Fact p.Prime] :
    ∃ (φ : LaurentPolynomial ℚ →+* LaurentPolynomial ℚ) (P : (LaurentPolynomial ℚ)[X]),
      polyFrob φ (p : LaurentPolynomial ℚ) P = P ∧ polyMonodromy (LaurentPolynomial ℚ) P ≠ 0 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let u : (LaurentPolynomial ℚ)ˣ := bhtTwistedUnit (Units.mk0 (p : ℚ) hp0)
  let φ : LaurentPolynomial ℚ →+* LaurentPolynomial ℚ :=
    LaurentPolynomial.eval₂ LaurentPolynomial.C u
  refine ⟨φ, Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X, ?_, ?_⟩
  · have hφT : φ (LaurentPolynomial.T (-1)) =
        LaurentPolynomial.C (p : ℚ)⁻¹ * LaurentPolynomial.T (-1) := by
      change LaurentPolynomial.eval₂ LaurentPolynomial.C u (LaurentPolynomial.T (-1)) = _
      rw [LaurentPolynomial.eval₂_T, bhtTwistedUnit_zpow_val]
      simp
    calc polyFrob φ (p : LaurentPolynomial ℚ)
            (Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X)
        = Polynomial.C (φ (LaurentPolynomial.T (-1))) *
            (Polynomial.C (p : LaurentPolynomial ℚ) * Polynomial.X) := by
          rw [map_mul, polyFrob_C, polyFrob_X]
      _ = Polynomial.C (LaurentPolynomial.C (p : ℚ)⁻¹ * LaurentPolynomial.T (-1)) *
            (Polynomial.C (LaurentPolynomial.C (p : ℚ)) * Polynomial.X) := by
          rw [hφT, ← map_natCast LaurentPolynomial.C p]
      _ = Polynomial.C (LaurentPolynomial.C (p : ℚ)⁻¹ * LaurentPolynomial.T (-1) *
            LaurentPolynomial.C (p : ℚ)) * Polynomial.X := by
          rw [← mul_assoc, ← Polynomial.C_mul]
      _ = Polynomial.C (LaurentPolynomial.C ((p : ℚ) * (p : ℚ)⁻¹) * LaurentPolynomial.T (-1)) *
            Polynomial.X := by
          congr 1; congr 1
          rw [map_mul]
          ring
      _ = Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X := by
          rw [mul_inv_cancel₀ hp0, map_one, one_mul]
  · intro hN
    let cT : LaurentPolynomial ℚ := LaurentPolynomial.T (-1 : ℤ)
    have hderiv : polyMonodromy (LaurentPolynomial ℚ) (Polynomial.C cT * Polynomial.X) =
        -Polynomial.C cT := by
      rw [polyMonodromy_mul, polyMonodromy_C, polyMonodromy_X]
      ring
    change polyMonodromy (LaurentPolynomial ℚ) (Polynomial.C cT * Polynomial.X) = 0 at hN
    rw [hderiv, neg_eq_zero] at hN
    have hT0 : cT = 0 := Polynomial.C_injective (by simpa using hN)
    have hc : cT.coeff (-1) = 0 := by rw [hT0]; rfl
    simp [cT] at hc

/-- Difference map $(x, y) \mapsto \iota_e(x) - \iota_+(y)$ of Fontaine's fundamental exact
sequence $0 \to F \to B_e \oplus B_{\mathrm{dR}}^+ \to B_{\mathrm{dR}} \to 0$. -/
def fundamentalDiffMap {F Be BdRPlus BdR : Type*} [CommRing F]
    [AddCommGroup Be] [Module F Be] [AddCommGroup BdRPlus] [Module F BdRPlus]
    [AddCommGroup BdR] [Module F BdR]
    (ιe : Be →ₗ[F] BdR) (ιPlus : BdRPlus →ₗ[F] BdR) : Be × BdRPlus →ₗ[F] BdR :=
  ιe.coprod (-ιPlus)

@[simp, grind =]
theorem fundamentalDiffMap_apply {F Be BdRPlus BdR : Type*} [CommRing F]
    [AddCommGroup Be] [Module F Be] [AddCommGroup BdRPlus] [Module F BdRPlus]
    [AddCommGroup BdR] [Module F BdR]
    (ιe : Be →ₗ[F] BdR) (ιPlus : BdRPlus →ₗ[F] BdR) (p : Be × BdRPlus) :
    fundamentalDiffMap ιe ιPlus p = ιe p.1 - ιPlus p.2 := by
  simp [fundamentalDiffMap, sub_eq_add_neg]

/-- Exactness predicate for Fontaine's fundamental period sequence
$0 \to F \xrightarrow{(\iota_{0, e}, \iota_{0, +})} B_e \oplus B_{\mathrm{dR}}^+
\xrightarrow{\iota_e - \iota_+} B_{\mathrm{dR}} \to 0$. -/
def IsFundamentalPeriodExact {F Be BdRPlus BdR : Type*} [CommRing F]
    [AddCommGroup Be] [Module F Be] [AddCommGroup BdRPlus] [Module F BdRPlus]
    [AddCommGroup BdR] [Module F BdR]
    (ι0e : F →ₗ[F] Be) (ι0Plus : F →ₗ[F] BdRPlus)
    (ιe : Be →ₗ[F] BdR) (ιPlus : BdRPlus →ₗ[F] BdR) : Prop :=
  Function.Injective (ι0e.prod ι0Plus) ∧
  Function.Exact (ι0e.prod ι0Plus) (fundamentalDiffMap ιe ιPlus) ∧
  Function.Surjective (fundamentalDiffMap ιe ιPlus)

/-- Unfolded definition of `PadicHodge.IsFundamentalPeriodExact`. -/
theorem isFundamentalPeriodExact_def {F Be BdRPlus BdR : Type*} [CommRing F]
    [AddCommGroup Be] [Module F Be] [AddCommGroup BdRPlus] [Module F BdRPlus]
    [AddCommGroup BdR] [Module F BdR]
    (ι0e : F →ₗ[F] Be) (ι0Plus : F →ₗ[F] BdRPlus)
    (ιe : Be →ₗ[F] BdR) (ιPlus : BdRPlus →ₗ[F] BdR) :
    IsFundamentalPeriodExact ι0e ι0Plus ιe ιPlus =
      (Function.Injective (ι0e.prod ι0Plus) ∧
        Function.Exact (ι0e.prod ι0Plus) (fundamentalDiffMap ιe ιPlus) ∧
        Function.Surjective (fundamentalDiffMap ιe ιPlus)) := rfl

/-- Under `IsFundamentalPeriodExact` (with injective $\iota_+$), $B_e / \mathrm{im}(\iota_{0, e})$
is canonically $F$-linearly isomorphic to $B_{\mathrm{dR}} / \mathrm{im}(\iota_+)$. -/
noncomputable def beQuotientEquivBdRQuotient {F Be BdRPlus BdR : Type*} [CommRing F]
    [AddCommGroup Be] [Module F Be] [AddCommGroup BdRPlus] [Module F BdRPlus]
    [AddCommGroup BdR] [Module F BdR]
    {ι0e : F →ₗ[F] Be} {ι0Plus : F →ₗ[F] BdRPlus}
    {ιe : Be →ₗ[F] BdR} {ιPlus : BdRPlus →ₗ[F] BdR}
    (hex : IsFundamentalPeriodExact ι0e ι0Plus ιe ιPlus)
    (hinjPlus : Function.Injective ιPlus) :
    (Be ⧸ LinearMap.range ι0e) ≃ₗ[F] (BdR ⧸ LinearMap.range ιPlus) := by
  let π : BdR →ₗ[F] BdR ⧸ LinearMap.range ιPlus := Submodule.mkQ (LinearMap.range ιPlus)
  let φ : Be →ₗ[F] BdR ⧸ LinearMap.range ιPlus := π.comp ιe
  have hker : LinearMap.ker φ = LinearMap.range ι0e := by
    ext x
    simp only [φ, π, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have hd : fundamentalDiffMap ιe ιPlus (x, y) = 0 := by
        simp [fundamentalDiffMap_apply, hy]
      obtain ⟨a, ha⟩ := hex.2.1 (x, y) |>.mp hd
      exact ⟨a, congrArg Prod.fst ha⟩
    · subst ha
      refine ⟨ι0Plus a, ?_⟩
      have hd : fundamentalDiffMap ιe ιPlus ((ι0e.prod ι0Plus) a) = 0 :=
        hex.2.1 ((ι0e.prod ι0Plus) a) |>.mpr ⟨a, rfl⟩
      exact (sub_eq_zero.mp (by simpa [fundamentalDiffMap_apply] using hd)).symm
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨⟨x, y⟩, hxy⟩ := hex.2.2 z
    refine ⟨x, ?_⟩
    change Submodule.Quotient.mk (ιe x) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    refine ⟨y, ?_⟩
    have hsub : ιe x - ιPlus y = z := by simpa [fundamentalDiffMap_apply] using hxy
    calc ιPlus y = ιe x - (ιe x - ιPlus y) := by abel
      _ = ιe x - z := by rw [hsub]
  let _ := hinjPlus
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- Embedding $K[Y] \to_K K((X))$ sending $\sum_{k=0}^N c_k Y^k \mapsto \sum_{k=0}^N c_k X^{-k}$,
realizing $K[X^{-1}] \subseteq K((X))$ in the Laurent-series fundamental exact sequence. -/
noncomputable def laurentNegPolyHom (K : Type u) [Field K] :
    K[X] →ₗ[K] LaurentSeries K where
  toFun P :=
    HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ if n ≤ 0 then P.coeff (-n).toNat else 0)
      ⟨-(P.natDegree : ℤ), fun n hn ↦ by
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
        by_contra hlt; push Not at hlt
        have hgt : P.natDegree < (-n).toNat := by omega
        exact hn.2 (Polynomial.coeff_eq_zero_of_natDegree_lt hgt)⟩
  map_add' P Q := by
    ext n
    change (if n ≤ 0 then (P + Q).coeff (-n).toNat else 0) =
      (if n ≤ 0 then P.coeff (-n).toNat else 0) + (if n ≤ 0 then Q.coeff (-n).toNat else 0)
    split_ifs <;> simp
  map_smul' c P := by
    ext n
    change (if n ≤ 0 then (c • P).coeff (-n).toNat else 0) =
      c • (if n ≤ 0 then P.coeff (-n).toNat else 0)
    split_ifs <;> simp

@[simp, grind =]
theorem coeff_laurentNegPolyHom {K : Type u} [Field K] (P : K[X]) (n : ℤ) :
    (laurentNegPolyHom K P).coeff n = if n ≤ 0 then P.coeff (-n).toNat else 0 := rfl

/-- Canonical $K$-linear embedding $K\llbracket X \rrbracket \to_K K((X))$ into formal Laurent
series. -/
noncomputable def laurentPosPowerSeriesHom (K : Type u) [Field K] :
    PowerSeries K →ₗ[K] LaurentSeries K where
  toFun := HahnSeries.ofPowerSeries ℤ K
  map_add' := map_add (HahnSeries.ofPowerSeries ℤ K)
  map_smul' c F := by
    ext n
    rcases lt_or_ge n 0 with hn | hn
    · have h1 : (HahnSeries.ofPowerSeries ℤ K (c • F)).coeff n = 0 := by
        refine HahnSeries.embDomain_of_notMem_range ?_
        rintro ⟨m, hm⟩
        have : (0 : ℤ) ≤ n := by rw [← hm]; exact Int.natCast_nonneg m
        omega
      have h2 : (HahnSeries.ofPowerSeries ℤ K F).coeff n = 0 := by
        refine HahnSeries.embDomain_of_notMem_range ?_
        rintro ⟨m, hm⟩
        have : (0 : ℤ) ≤ n := by rw [← hm]; exact Int.natCast_nonneg m
        omega
      change (HahnSeries.ofPowerSeries ℤ K (c • F)).coeff n =
        c * (HahnSeries.ofPowerSeries ℤ K F).coeff n
      rw [h1, h2, mul_zero]
    · lift n to ℕ using hn
      change (HahnSeries.ofPowerSeries ℤ K (c • F)).coeff (n : ℕ) =
        c * (HahnSeries.ofPowerSeries ℤ K F).coeff (n : ℕ)
      rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
      simp

@[simp, grind =]
theorem laurentPosPowerSeriesHom_apply {K : Type u} [Field K] (F : PowerSeries K) :
    laurentPosPowerSeriesHom K F = HahnSeries.ofPowerSeries ℤ K F := rfl

/-- **Classical Laurent-Series Realization of Fontaine's Fundamental Exact Sequence**: over any
field $K$, the sequence $0 \to K \to K[X^{-1}] \oplus K\llbracket X \rrbracket \to K((X)) \to 0$
satisfies `IsFundamentalPeriodExact`. -/
theorem isFundamentalPeriodExact_laurentSeries (K : Type u) [Field K] :
    IsFundamentalPeriodExact
      (Algebra.linearMap K K[X])
      (Algebra.linearMap K (PowerSeries K))
      (laurentNegPolyHom K)
      (laurentPosPowerSeriesHom K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have h1 : Polynomial.C a = Polynomial.C b := congrArg Prod.fst hab
    exact Polynomial.C_injective h1
  · intro pq
    rcases pq with ⟨P, F⟩
    change fundamentalDiffMap (laurentNegPolyHom K) (laurentPosPowerSeriesHom K) (P, F) = 0 ↔
      ∃ a : K, ((Algebra.linearMap K K[X]).prod (Algebra.linearMap K (PowerSeries K))) a = (P, F)
    rw [fundamentalDiffMap_apply, sub_eq_zero, laurentPosPowerSeriesHom_apply]
    refine ⟨fun hEq ↦ ?_, ?_⟩
    · refine ⟨P.coeff 0, Prod.ext ?_ ?_⟩
      · ext k
        rcases eq_zero_or_pos k with rfl | hk
        · simp
        · have hc := congrArg (fun s : LaurentSeries K ↦ s.coeff (-(k : ℤ))) hEq
          have hlhs : (laurentNegPolyHom K P).coeff (-(k : ℤ)) = P.coeff k := by
            simp [coeff_laurentNegPolyHom]
          have hrhs : (HahnSeries.ofPowerSeries ℤ K F).coeff (-(k : ℤ)) = 0 := by
            refine HahnSeries.embDomain_of_notMem_range ?_
            rintro ⟨m, hm⟩
            have : (0 : ℤ) ≤ -(k : ℤ) := by rw [← hm]; exact Int.natCast_nonneg m
            omega
          rw [hlhs, hrhs] at hc
          simpa [Polynomial.coeff_C, hk.ne'] using hc.symm
      · ext m
        rcases eq_zero_or_pos m with rfl | hm
        · have hc := congrArg (fun s : LaurentSeries K ↦ s.coeff ((0 : ℕ) : ℤ)) hEq
          rw [HahnSeries.ofPowerSeries_apply_coeff] at hc
          have hlhs : (laurentNegPolyHom K P).coeff ((0 : ℕ) : ℤ) = P.coeff 0 := by simp
          rw [hlhs] at hc
          simpa using hc
        · have hc := congrArg (fun s : LaurentSeries K ↦ s.coeff ((m : ℕ) : ℤ)) hEq
          have hlhs : (laurentNegPolyHom K P).coeff ((m : ℕ) : ℤ) = 0 := by
            rw [coeff_laurentNegPolyHom, ite_eq_right_iff]
            exact fun h ↦ by omega
          rw [hlhs, HahnSeries.ofPowerSeries_apply_coeff] at hc
          simpa [PowerSeries.coeff_C, hm.ne'] using hc
    · rintro ⟨a, ha⟩
      rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
      ext n
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · have hlhs : (laurentNegPolyHom K (Polynomial.C a)).coeff n = 0 := by
          have hk : (-n).toNat ≠ 0 := by omega
          simp [coeff_laurentNegPolyHom, le_of_lt hn, Polynomial.coeff_C, hk]
        have hrhs : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C a)).coeff n = 0 := by
          refine HahnSeries.embDomain_of_notMem_range ?_
          rintro ⟨m, hm⟩
          have : (0 : ℤ) ≤ n := by rw [← hm]; exact Int.natCast_nonneg m
          omega
        exact hlhs.trans hrhs.symm
      · have hlhs : (laurentNegPolyHom K (Polynomial.C a)).coeff 0 = a := by simp
        have hrhs : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C a)).coeff (0 : ℕ) = a := by
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_C]
        exact hlhs.trans hrhs.symm
      · lift n to ℕ using le_of_lt hn
        have hn0 : n ≠ 0 := by omega
        have hlhs : (laurentNegPolyHom K (Polynomial.C a)).coeff (n : ℤ) = 0 := by
          rw [coeff_laurentNegPolyHom, ite_eq_right_iff]
          exact fun h ↦ by omega
        have hrhs : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C a)).coeff (n : ℕ) = 0 := by
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C, ite_eq_right_iff]
          exact fun h ↦ False.elim (hn0 h)
        exact hlhs.trans hrhs.symm
  · intro s
    let B : ℤ := s.order
    let N : ℕ := (-min B 0).toNat
    let term : ℕ → K[X] := fun k ↦
      if k = 0 then 0 else Polynomial.monomial k (s.coeff (-(k : ℤ)))
    let P : K[X] := ∑ k ∈ Finset.range (N + 1), term k
    have hPcoeff : ∀ m : ℕ, P.coeff m = ∑ j ∈ Finset.range (N + 1), (term j).coeff m :=
      fun m ↦ map_sum (Polynomial.lcoeff K m) term (Finset.range (N + 1))
    let F : PowerSeries K := PowerSeries.mk fun m : ℕ ↦ -s.coeff (m : ℤ)
    refine ⟨(P, F), ?_⟩
    ext n
    rw [fundamentalDiffMap_apply, laurentPosPowerSeriesHom_apply, HahnSeries.coeff_sub]
    rcases lt_or_ge n 0 with hn | hn
    · have hrhs : (HahnSeries.ofPowerSeries ℤ K F).coeff n = 0 := by
        refine HahnSeries.embDomain_of_notMem_range ?_
        rintro ⟨m, hm⟩
        have : (0 : ℤ) ≤ n := by rw [← hm]; exact Int.natCast_nonneg m
        omega
      rw [hrhs, sub_zero, coeff_laurentNegPolyHom, ite_eq_left_iff.mpr fun h ↦
        False.elim (h (le_of_lt hn))]
      set k := (-n).toNat
      have hk0 : k ≠ 0 := by omega
      have hkn : -(k : ℤ) = n := by omega
      by_cases hkN : k ≤ N
      · have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        rw [hPcoeff k, Finset.sum_eq_single k]
        · simp [term, hk0, hkn]
        · intro j _ hjk
          by_cases hj0 : j = 0
          · simp [term, hj0]
          · simp [term, hj0, Polynomial.coeff_monomial, hjk]
        · exact fun h ↦ False.elim (h hmem)
      · have hnotmem : k ∉ Finset.range (N + 1) := by simp; omega
        have hP0 : P.coeff k = 0 := by
          rw [hPcoeff k]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjk : j ≠ k := fun h ↦ hnotmem (h ▸ hj)
          by_cases hj0 : j = 0
          · simp [term, hj0]
          · simp [term, hj0, Polynomial.coeff_monomial, hjk]
        have hs0 : s.coeff n = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by omega)
        rw [hP0, hs0]
    · lift n to ℕ using hn
      have hrhs : (HahnSeries.ofPowerSeries ℤ K F).coeff (n : ℕ) = -s.coeff (n : ℤ) := by
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      rcases eq_zero_or_pos n with rfl | hpos
      · have hlhs : (laurentNegPolyHom K P).coeff ((0 : ℕ) : ℤ) = 0 := by
          change (laurentNegPolyHom K P).coeff 0 = 0
          rw [coeff_laurentNegPolyHom]
          simp only [le_refl, ↓reduceIte, neg_zero, Int.toNat_zero, hPcoeff 0]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj0 : j = 0
          · simp [term, hj0]
          · simp [term, hj0, Polynomial.coeff_monomial]
        change (laurentNegPolyHom K P).coeff ((0 : ℕ) : ℤ) -
          (HahnSeries.ofPowerSeries ℤ K F).coeff (0 : ℕ) = s.coeff ((0 : ℕ) : ℤ)
        rw [hlhs, hrhs]
        simp
      · have hlhs : (laurentNegPolyHom K P).coeff (n : ℤ) = 0 := by
          rw [coeff_laurentNegPolyHom, ite_eq_right_iff]
          exact fun h ↦ by omega
        change (laurentNegPolyHom K P).coeff (n : ℤ) -
          (HahnSeries.ofPowerSeries ℤ K F).coeff (n : ℕ) = s.coeff (n : ℤ)
        rw [hlhs, hrhs]
        ring

end CrystallineAndFundamentalExact

end PadicHodge
