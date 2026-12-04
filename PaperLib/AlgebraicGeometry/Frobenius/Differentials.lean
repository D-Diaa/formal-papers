/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Relative Derivations, Infinitesimal Rigidity, and the Grothendieck–Radu–André Criterion

In characteristic `p`, the Leibniz identity `D(s^p) = p s^{p-1} D(s) = 0` governs the interaction
between Frobenius morphisms, perfection, Kähler differentials, and étale morphisms. Under
standard Lean axioms, this module (in namespace `PaperLib.AlgebraicGeometry.Frobenius`) develops:

1. Vanishing of `R`-derivations of `𝒪_X` on `p`-th powers, `p^{n+1}`-th powers, and Frobenius
   pullbacks of local sections, together with triviality of `M.Derivation R` and of the sheaf of
   relative differentials `X.relativeDifferentials R` on any `p`-perfect scheme `X`;
2. Infinitesimal rigidity of `p`-perfect schemes: every morphism `f : T ⟶ S` out of a `p`-perfect
   scheme is formally unramified (and unramified when locally of finite type), in particular the
   perfection morphism `X.fromPerfection p hX : X^perf ⟶ X` is formally unramified and lifts
   across thickenings are unique;
3. The six-way étale/invertibility characterization (`List.TFAE`) of `p`-perfect schemes via
   `F_X`, `F_X^n`, and `X.fromPerfection p hX`;
4. The scheme-level Grothendieck–Radu–André criterion: equivalence of invertibility, étaleness,
   and cartesianness for `F_{X/S}` and `F_{X/S}^n`, descent of formal unramifiedness from
   `F_{X/S}` to `π` for any morphism locally of finite type, and the full characterization of
   étale morphisms among flat morphisms locally of finite presentation by formal unramifiedness or
   invertibility of `F_{X/S}`.

## Main results

* `PaperLib.AlgebraicGeometry.Frobenius.d_pow_prime_eq_zero`,
  `PaperLib.AlgebraicGeometry.Frobenius.d_frobenius_appLE_eq_zero`,
  `PaperLib.AlgebraicGeometry.Frobenius.d_frobenius_appTop_eq_zero`,
  `PaperLib.AlgebraicGeometry.Frobenius.d_pow_prime_pow_succ_eq_zero`,
  `PaperLib.AlgebraicGeometry.Frobenius.d_iterateFrobenius_succ_appLE_eq_zero`, and
  `PaperLib.AlgebraicGeometry.Frobenius.d_iterateFrobenius_succ_appTop_eq_zero`: vanishing of
  sheaf derivations on `p`-th powers, Frobenius pullbacks, and `p^{n+1}`-th powers.
* `PaperLib.AlgebraicGeometry.Frobenius.subsingleton_derivation_of_isPerfect` and
  `PaperLib.AlgebraicGeometry.Frobenius.isZero_relativeDifferentials_of_isPerfect`: triviality of
  all `R`-derivations and of `Ω^1_{X/R}` on a `p`-perfect scheme `X`.
* `PaperLib.AlgebraicGeometry.Frobenius.formallyUnramified_of_isPerfect`,
  `PaperLib.AlgebraicGeometry.Frobenius.unramified_of_isPerfect`,
  `PaperLib.AlgebraicGeometry.Frobenius.formallyUnramified_fromPerfection`, and
  `PaperLib.AlgebraicGeometry.Frobenius.thickening_hom_ext_of_isPerfect`: formal unramifiedness,
  unramifiedness, and unique infinitesimal lifting along thickenings for morphisms from
  `p`-perfect schemes.
* `PaperLib.AlgebraicGeometry.Frobenius.isPerfect_tfae`: six-way `List.TFAE` characterizing
  `Scheme.IsPerfect X p` by invertibility or étaleness of `F_X`, `F_X^n` (`n ≥ 1`), and
  `X.fromPerfection p hX`.
* `PaperLib.AlgebraicGeometry.Frobenius.relativeFrobenius_isIso_tfae` and
  `PaperLib.AlgebraicGeometry.Frobenius.iterateRelativeFrobenius_isIso_tfae`: four-way `List.TFAE`
  characterizing invertibility and étaleness of `F_{X/S}` and `F_{X/S}^n`.
* `PaperLib.AlgebraicGeometry.Frobenius.formallyUnramified_of_formallyUnramified_relativeFrobenius`,
  `PaperLib.AlgebraicGeometry.Frobenius.etale_of_flat_tfae`, and
  `formallyUnramified_perfectClosure_and_not_formallyUnramified_relativeFrobenius`:
  descent of formal unramifiedness from `F_{X/S}` to a morphism `π : X ⟶ S` locally of finite
  type, the Grothendieck–Radu–André equivalence characterizing étaleness of flat morphisms locally
  of finite presentation, and explicit examples over `Spec 𝔽_p`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  **209** (2017), Section 3, Definitions 3.1–3.2 and Lemma 3.4.
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*][proetale2015] (2015),
  Astérisque, 99–201, ISBN 978-2-85629-805-3, Zbl 1351.19001.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York–Heidelberg, Section II.8, ISBN 0-387-90244-9, MR463157.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des
  schémas et des morphismes de schémas (Première partie)*][ega-iv-1] (1964), Publ. Math. IHÉS
  **20**, 101–355, doi:10.1007/BF02684747, Zbl 0136.15901.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tags 01UM (differentials
  of ringed spaces), 02G4/02G8 (unramified morphisms), 0CC6 (Frobenii), and 0EBS (relative
  Frobenius of an étale morphism).

## Tags

Frobenius, relative Frobenius, perfection, Kähler differentials, formally unramified,
étale morphism, Grothendieck–Radu–André criterion
-/

public section

open CategoryTheory Limits MorphismProperty AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

universe u

namespace PaperLib.AlgebraicGeometry.Frobenius

noncomputable section

/-! ### Vanishing of derivations and relative differentials -/

section Derivations

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **Vanishing of derivations on `p`-th powers.** On any scheme `X` over `R` in which the natural
number `p` vanishes on global sections, every `R`-derivation `D` of `𝒪_X` vanishes on `s ^ p` for
every open `U` and section `s ∈ Γ(X, U)`
(simp-scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
@[scoped simp, scoped grind =]
theorem d_pow_prime_eq_zero {M : X.Modules} (D : M.Derivation R)
    {p : ℕ} (hX : (p : Γ(X, ⊤)) = 0) {U : X.Opens} (s : Γ(X, U)) :
    D.d (X := op U) (s ^ p) = 0 := by
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let _ : Module R (M.val.obj (op U)) :=
    Module.compHom (M.val.obj (op U)) ((X.baseRingToStructurePresheaf R).app (op U)).hom
  let d : _root_.Derivation R Γ(X, U) (M.val.obj (op U)) := D.app (op U)
  have hpU : (p : Γ(X, U)) = 0 := X.natCast_app_eq_zero hX U
  have h : d (s ^ p) = p • s ^ (p - 1) • d s := d.leibniz_pow s p
  rw [← Nat.cast_smul_eq_nsmul Γ(X, U), hpU, zero_smul] at h
  exact h

/-- Every `R`-derivation of `𝒪_X` vanishes on sections pulled back along the absolute Frobenius
`X.frobenius p hX` (grind-scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
@[scoped grind =]
theorem d_frobenius_appLE_eq_zero {M : X.Modules} (D : M.Derivation R)
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {U V : X.Opens}
    (hUV : V ≤ (X.frobenius p hX) ⁻¹ᵁ U) (s : Γ(X, U)) :
    D.d (X := op V) ((X.frobenius p hX).appLE U V hUV s) = 0 := by
  rw [X.frobenius_appLE_apply hX U V hUV s]
  exact d_pow_prime_eq_zero D hX _

/-- Every `R`-derivation of `𝒪_X` vanishes on global sections pulled back along the absolute
Frobenius `X.frobenius p hX` (grind-scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
@[scoped grind =]
theorem d_frobenius_appTop_eq_zero {M : X.Modules} (D : M.Derivation R)
    (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (s : Γ(X, ⊤)) :
    D.d (X := op ⊤) ((X.frobenius p hX).appTop s) = 0 := by
  rw [X.frobenius_appTop_apply hX s]
  exact d_pow_prime_eq_zero D hX s

/-- On a scheme `X` in which `p` vanishes, every `R`-derivation of `𝒪_X` vanishes on `s ^ p^(n+1)`
for every `n : ℕ` (grind-scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
@[scoped grind =]
theorem d_pow_prime_pow_succ_eq_zero {M : X.Modules} (D : M.Derivation R)
    {p : ℕ} (hX : (p : Γ(X, ⊤)) = 0) {U : X.Opens} (n : ℕ) (s : Γ(X, U)) :
    D.d (X := op U) (s ^ p ^ (n + 1)) = 0 := by
  rw [pow_succ, pow_mul]
  exact d_pow_prime_eq_zero D hX (s ^ p ^ n)

private theorem congr_appLE_d_eq_zero {M : X.Modules} (D : M.Derivation R)
    {f g : X ⟶ X} (hfg : f = g) {U V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U))
    (h0 : D.d (X := op V) (g.appLE U V (hfg ▸ hf) s) = 0) :
    D.d (X := op V) (f.appLE U V hf s) = 0 := by
  subst hfg
  exact h0

/-- Every `R`-derivation of `𝒪_X` vanishes on local sections pulled back along `(n + 1)`-fold
iterated Frobenius `X.iterateFrobenius p hX (n + 1)` (simp-scoped in
`PaperLib.AlgebraicGeometry.Frobenius`). -/
@[scoped simp, scoped grind =]
theorem d_iterateFrobenius_succ_appLE_eq_zero {M : X.Modules}
    (D : M.Derivation R) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {U V : X.Opens}
    (n : ℕ) (hUV : V ≤ (X.iterateFrobenius p hX (n + 1)) ⁻¹ᵁ U) (s : Γ(X, U)) :
    D.d (X := op V) ((X.iterateFrobenius p hX (n + 1)).appLE U V hUV s) = 0 := by
  have hfn : X.iterateFrobenius p hX (n + 1) =
      X.frobenius p hX ≫ X.iterateFrobenius p hX n := by
    rw [← X.iterateFrobenius_one hX, ← X.iterateFrobenius_add hX 1 n, add_comm]
  refine congr_appLE_d_eq_zero D hfn hUV s ?_
  rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
  exact d_frobenius_appLE_eq_zero D p hX _ _

/-- Every `R`-derivation of `𝒪_X` vanishes on global sections pulled back along `(n + 1)`-fold
iterated Frobenius `X.iterateFrobenius p hX (n + 1)` (grind-scoped in
`PaperLib.AlgebraicGeometry.Frobenius`). -/
@[scoped grind =]
theorem d_iterateFrobenius_succ_appTop_eq_zero {M : X.Modules}
    (D : M.Derivation R) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (s : Γ(X, ⊤)) :
    D.d (X := op ⊤) ((X.iterateFrobenius p hX (n + 1)).appTop s) = 0 := by
  rw [X.iterateFrobenius_appTop_apply hX (n + 1) s]
  exact d_pow_prime_pow_succ_eq_zero D hX n s

variable (R X) in
/-- **Vanishing of all derivations on a `p`-perfect scheme.** For any `p`-perfect scheme `X` over
`R` and any `𝒪_X`-module `M`, `M.Derivation R` is a subsingleton (every `R`-derivation of `𝒪_X` is
zero). -/
theorem subsingleton_derivation_of_isPerfect (p : ℕ) [Fact p.Prime] [Scheme.IsPerfect X p]
    (M : X.Modules) :
    Subsingleton (M.Derivation R) := by
  refine ⟨fun D₁ D₂ ↦ ?_⟩
  ext U s
  have hX : (p : Γ(X, ⊤)) = 0 := Scheme.IsPerfect.natCast_eq_zero (X := X) (p := p)
  have hperf : PerfectRing Γ(X, U.unop) p := inferInstance
  obtain ⟨t, rfl⟩ := hperf.bijective_frobenius.2 s
  change D₁.d (X := op U.unop) (t ^ p) = D₂.d (X := op U.unop) (t ^ p)
  rw [d_pow_prime_eq_zero D₁ hX t, d_pow_prime_eq_zero D₂ hX t]

variable (R X) in
/-- **Vanishing of the sheaf of relative differentials on a `p`-perfect scheme.** For any
`p`-perfect scheme `X` over `R`, `X.relativeDifferentials R` is a zero object in `X.Modules`. -/
theorem isZero_relativeDifferentials_of_isPerfect (p : ℕ) [Fact p.Prime] [Scheme.IsPerfect X p] :
    Limits.IsZero (X.relativeDifferentials R) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  have : Subsingleton ((X.relativeDifferentials R).Derivation R) :=
    subsingleton_derivation_of_isPerfect R X p _
  exact (X.relativeDifferentialsHomEquiv R (X.relativeDifferentials R)).injective
    (Subsingleton.elim _ _)

end Derivations

/-! ### Infinitesimal rigidity of perfect schemes and perfection -/

section Rigidity

private theorem subsingleton_kaehlerDifferential_of_perfectRing
    (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] (p : ℕ)
    (hB : (p : B) = 0) [PerfectRing B p] :
    Subsingleton Ω[B⁄R] := by
  refine (subsingleton_iff_forall_eq 0).2 fun ω ↦ ?_
  have hid : (LinearMap.id : Ω[B⁄R] →ₗ[B] Ω[B⁄R]) = 0 := by
    apply (KaehlerDifferential.linearMapEquivDerivation R B).injective
    ext b
    obtain ⟨c, rfl⟩ := (PerfectRing.bijective_frobenius (R := B) (p := p)).2 b
    have h := (KaehlerDifferential.D R B).leibniz_pow p (a := c)
    rw [← Nat.cast_smul_eq_nsmul B, hB, zero_smul] at h
    exact h
  exact LinearMap.congr_fun hid ω

/-- **Every morphism out of a `p`-perfect scheme is formally unramified.** -/
theorem formallyUnramified_of_isPerfect {T S : Scheme.{u}} (f : T ⟶ S) (p : ℕ) [Fact p.Prime]
    [Scheme.IsPerfect T p] : FormallyUnramified f := by
  refine ⟨fun {U _ V _ hVU} ↦ ?_⟩
  let _ : Algebra Γ(S, U) Γ(T, V) := (f.appLE U V hVU).hom.toAlgebra
  have hTV : (p : Γ(T, V)) = 0 :=
    T.natCast_app_eq_zero (Scheme.IsPerfect.natCast_eq_zero (X := T) (p := p)) V
  exact ⟨subsingleton_kaehlerDifferential_of_perfectRing Γ(S, U) Γ(T, V) p hTV⟩

/-- Every morphism locally of finite type out of a `p`-perfect scheme is unramified. -/
theorem unramified_of_isPerfect {T S : Scheme.{u}} (f : T ⟶ S) [LocallyOfFiniteType f]
    (p : ℕ) [Fact p.Prime] [Scheme.IsPerfect T p] : Unramified f :=
  have := formallyUnramified_of_isPerfect f p
  ⟨⟩

/-- **The perfection morphism `X.fromPerfection p hX : X^perf ⟶ X` is formally unramified**
(scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
scoped instance formallyUnramified_fromPerfection (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) : FormallyUnramified (X.fromPerfection p hX) :=
  formallyUnramified_of_isPerfect (X.fromPerfection p hX) p

/-- **Unique infinitesimal lifting into a `p`-perfect scheme.** For any `p`-perfect scheme `T` over
`S` and any nilpotent closed immersion (infinitesimal thickening) `i : Z₀ ⟶ Z`, two `S`-morphisms
`g₁, g₂ : Z ⟶ T` agreeing on `Z₀` are equal. -/
theorem thickening_hom_ext_of_isPerfect {Z₀ Z T S : Scheme.{u}} (i : Z₀ ⟶ Z)
    [IsClosedImmersion i] (hi : IsNilpotent i.ker) (f : T ⟶ S) (p : ℕ) [Fact p.Prime]
    [Scheme.IsPerfect T p] {g₁ g₂ : Z ⟶ T} (hig : i ≫ g₁ = i ≫ g₂) (hgf : g₁ ≫ f = g₂ ≫ f) :
    g₁ = g₂ :=
  have := formallyUnramified_of_isPerfect f p
  FormallyUnramified.hom_ext i hi f hig hgf

/-- **Six-way étale and invertibility characterization of `p`-perfect schemes.** For a scheme `X`
in which the prime `p` vanishes, the following are equivalent:
1. `X` is `p`-perfect;
2. `F_X^n : X ⟶ X` is an isomorphism for some `n ≥ 1`;
3. `F_X : X ⟶ X` is étale;
4. `F_X^n : X ⟶ X` is étale for some `n ≥ 1`;
5. `X.fromPerfection p hX : X^perf ⟶ X` is an isomorphism;
6. `X.fromPerfection p hX : X^perf ⟶ X` is étale. -/
theorem isPerfect_tfae (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    List.TFAE
      [Scheme.IsPerfect X p,
       ∃ n : ℕ, 1 ≤ n ∧ IsIso (X.iterateFrobenius p hX n),
       Etale (X.frobenius p hX),
       ∃ n : ℕ, 1 ≤ n ∧ Etale (X.iterateFrobenius p hX n),
       IsIso (X.fromPerfection p hX),
       Etale (X.fromPerfection p hX)] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨1, le_rfl, by rw [Scheme.iterateFrobenius_one]; exact (Scheme.isPerfect_iff_isIso hX).1 h⟩
  tfae_have 2 → 1 := by
    rintro ⟨n, hn, hIso⟩
    rcases n with _ | m
    · omega
    · refine (Scheme.isPerfect_iff_isIso hX).2 ?_
      have h1 : X.iterateFrobenius p hX m ≫ X.frobenius p hX = X.iterateFrobenius p hX (m + 1) :=
        (X.iterateFrobenius_succ hX m).symm
      have h2 : X.frobenius p hX ≫ X.iterateFrobenius p hX m =
          X.iterateFrobenius p hX (m + 1) := by
        rw [← X.iterateFrobenius_one hX, ← X.iterateFrobenius_add hX 1 m, add_comm]
      have : IsIso (X.iterateFrobenius p hX m ≫ X.frobenius p hX) := h1 ▸ hIso
      have : IsIso (X.frobenius p hX ≫ X.iterateFrobenius p hX m) := h2 ▸ hIso
      have hm : Mono (X.iterateFrobenius p hX m) :=
        mono_of_mono (X.iterateFrobenius p hX m) (X.frobenius p hX)
      exact ⟨⟨X.iterateFrobenius p hX m ≫ inv (X.frobenius p hX ≫ X.iterateFrobenius p hX m),
        by rw [← Category.assoc, IsIso.hom_inv_id],
        by rw [← cancel_mono (X.iterateFrobenius p hX m), Category.assoc, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id, Category.id_comp]⟩⟩
  tfae_have 1 → 3 := fun h ↦ by
    have : IsIso (X.frobenius p hX) := (Scheme.isPerfect_iff_isIso hX).1 h
    infer_instance
  tfae_have 3 → 4 := fun h ↦ ⟨1, le_rfl, by rwa [Scheme.iterateFrobenius_one]⟩
  tfae_have 4 → 2 := by
    rintro ⟨n, hn, hEt⟩
    exact ⟨n, hn, isIso_of_etale_of_universallyInjective_of_surjective _⟩
  tfae_have 1 → 5 := fun h ↦ @Scheme.isIso_fromPerfection X p _ hX h
  tfae_have 5 → 6 := fun _ ↦ inferInstance
  tfae_have 6 → 1 := fun _ ↦ by
    have : IsIso (X.fromPerfection p hX) :=
      isIso_of_etale_of_universallyInjective_of_surjective _
    exact @Scheme.IsPerfect.of_etale _ _ p _ (inv (X.fromPerfection p hX)) inferInstance
      (X.isPerfect_perfection p hX)
  tfae_finish

end Rigidity

/-! ### The scheme-level Grothendieck–Radu–André criterion -/

section RaduAndre

open Polynomial

private theorem subsingleton_kaehlerDifferential_of_formallyUnramified_powRingHom
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] (p : ℕ) [Fact p.Prime]
    (hB : (p : B) = 0) (hfrob : (TauCeti.powRingHom B p hB).FormallyUnramified) :
    Subsingleton Ω[B⁄R] := by
  refine (subsingleton_iff_forall_eq 0).2 fun ω ↦ ?_
  let A := Polynomial B
  let e : A →+* B := Polynomial.evalRingHom 0
  have he : Function.Surjective e := fun b ↦ ⟨Polynomial.C b, Polynomial.eval_C⟩
  let φ : A →+* B := (TauCeti.powRingHom B p hB).comp e
  have hφ : φ.FormallyUnramified :=
    RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.of_surjective he) hfrob
  let algAB : Algebra A B := φ.toAlgebra
  have hUnram : @Algebra.FormallyUnramified A B _ _ algAB := hφ
  let modAO : Module A Ω[B⁄R] := Module.compHom Ω[B⁄R] φ
  have hst : @IsScalarTower A B Ω[B⁄R] algAB.toSMul _ modAO.toSMul :=
    ⟨fun a b m ↦ mul_smul (φ a) b m⟩
  let D : Derivation R B Ω[B⁄R] := KaehlerDifferential.D R B
  have hD_pow (x : B) : D (x ^ p) = 0 := by
    rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, hB, zero_smul]
  let lmap : @LinearMap A A _ _ (RingHom.id A) B Ω[B⁄R] _ _ algAB.toModule modAO :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun a x ↦ by
        change D (φ a * x) = φ a • D x
        have hφa : φ a = (e a) ^ p := TauCeti.powRingHom_apply hB (e a)
        rw [D.leibniz, hφa, hD_pow (e a), smul_zero, add_zero] }
  let DA : @Derivation A B Ω[B⁄R] _ _ _ algAB _ modAO :=
    @Derivation.mk' A _ B _ algAB Ω[B⁄R] _ modAO _ lmap D.leibniz
  have hsub : Subsingleton (@Derivation A B Ω[B⁄R] _ _ _ algAB _ modAO) :=
    (@KaehlerDifferential.linearMapEquivDerivation A B _ _ algAB Ω[B⁄R] _ modAO _ hst
      ).symm.subsingleton
  have hzero : DA = 0 := @Subsingleton.elim _ hsub DA 0
  have hid : (LinearMap.id : Ω[B⁄R] →ₗ[B] Ω[B⁄R]) = 0 := by
    apply (KaehlerDifferential.linearMapEquivDerivation R B).injective
    ext b
    exact DFunLike.congr_fun hzero b
  exact LinearMap.congr_fun hid ω

/-- **Equivalence of invertibility and étaleness for the relative Frobenius.** For any morphism of
schemes `π : X ⟶ S` where `p` vanishes on `S`, the following are equivalent:
1. `F_{X/S} : X ⟶ X^{(p)}` is an isomorphism of schemes;
2. `F_{X/S} : X ⟶ X^{(p)}` is étale;
3. `F_{X/S}` is flat, locally of finite presentation, and formally unramified;
4. the naturality square of `F_X` and `F_S` over `π` is cartesian. -/
theorem relativeFrobenius_isIso_tfae {X S : Scheme.{u}} (π : X ⟶ S) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) :
    List.TFAE
      [IsIso (π.relativeFrobenius p hS),
       Etale (π.relativeFrobenius p hS),
       Flat (π.relativeFrobenius p hS) ∧ FormallyUnramified (π.relativeFrobenius p hS) ∧
         LocallyOfFinitePresentation (π.relativeFrobenius p hS),
       IsPullback (X.frobenius p (Scheme.natCast_eq_zero_of_hom π hS)) π π
         (S.frobenius p hS)] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 1 := fun _ ↦ isIso_of_etale_of_universallyInjective_of_surjective _
  tfae_have 2 ↔ 3 := Etale.iff_flat_and_formallyUnramified
  tfae_have 1 ↔ 4 := π.isIso_relativeFrobenius_iff_isPullback p hS
  tfae_finish

/-- **Equivalence of invertibility and étaleness for the iterated relative Frobenius.** For any
morphism of schemes `π : X ⟶ S` where `p` vanishes on `S` and any `n : ℕ`, the following are
equivalent:
1. `F_{X/S}^n : X ⟶ X^{(p^n)}` is an isomorphism of schemes;
2. `F_{X/S}^n : X ⟶ X^{(p^n)}` is étale;
3. `F_{X/S}^n` is flat, formally unramified, and locally of finite presentation;
4. the naturality square of `F_X^n` and `F_S^n` over `π` is cartesian. -/
theorem iterateRelativeFrobenius_isIso_tfae {X S : Scheme.{u}} (π : X ⟶ S) (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    List.TFAE
      [IsIso (π.iterateRelativeFrobenius p hS n),
       Etale (π.iterateRelativeFrobenius p hS n),
       Flat (π.iterateRelativeFrobenius p hS n) ∧
         FormallyUnramified (π.iterateRelativeFrobenius p hS n) ∧
         LocallyOfFinitePresentation (π.iterateRelativeFrobenius p hS n),
       IsPullback (X.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom π hS) n) π π
         (S.iterateFrobenius p hS n)] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 1 := fun _ ↦ isIso_of_etale_of_universallyInjective_of_surjective _
  tfae_have 2 ↔ 3 := Etale.iff_flat_and_formallyUnramified
  tfae_have 1 ↔ 4 := π.isIso_iterateRelativeFrobenius_iff_isPullback p hS n
  tfae_finish

/-- **Descent of formal unramifiedness from relative Frobenius.** If `π : X ⟶ S` is locally of
finite type over a scheme `S` in which `p` vanishes and `π.relativeFrobenius p hS` is formally
unramified, then `π` itself is formally unramified (and hence unramified). -/
theorem formallyUnramified_of_formallyUnramified_relativeFrobenius
    {X S : Scheme.{u}} (π : X ⟶ S) [LocallyOfFiniteType π] (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) [FormallyUnramified (π.relativeFrobenius p hS)] :
    FormallyUnramified π := by
  -- Step 1: Reduce via fiberwise formal unramifiedness to field-valued base changes
  -- `s : Spec K ⟶ S`, then pass to the perfect closure `L := PerfectClosure K p`.
  refine π.formallyUnramified_of_formallyUnramified_baseChange_field fun K _ s ↦ ?_
  have hK : (p : K) = 0 := by
    have hs : (p : Γ(Spec (.of K), ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom s hS
    let e := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    rw [← map_eq_zero_iff e.symm e.symm.injective, map_natCast]
    exact hs
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hK
  let L := PerfectClosure K p
  let iKL : CommRingCat.of K ⟶ CommRingCat.of L := CommRingCat.ofHom (PerfectClosure.of K p)
  have hFlat : Flat (Spec.map iKL) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ : Algebra K L := (PerfectClosure.of K p).toAlgebra
    change (PerfectClosure.of K p).Flat
    rw [← RingHom.algebraMap_toAlgebra (PerfectClosure.of K p), RingHom.flat_algebraMap_iff]
    exact Module.Flat.of_free
  have hSurj : Surjective (Spec.map iKL) := inferInstance
  have hQC : QuasiCompact (Spec.map iKL) := inferInstance
  -- Step 2: Over the perfect field `L`, the absolute Frobenius of `X_L := pullback π t` is
  -- formally unramified because `F_{Spec L}` is an isomorphism.
  let t : Spec (.of L) ⟶ S := Spec.map iKL ≫ s
  have ht : (p : Γ(Spec (.of L), ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom t hS
  let πL := pullback.snd π t
  have hrelL : FormallyUnramified (πL.relativeFrobenius p ht) :=
    MorphismProperty.of_isPullback (P := @FormallyUnramified.{u})
      (π.isPullback_relativeFrobenius hS t).flip inferInstance
  have hPerfL : Scheme.IsPerfect (Spec (.of L)) p := inferInstance
  have hIsoFL : IsIso ((Spec (.of L)).frobenius p ht) :=
    (Scheme.isPerfect_iff_isIso ht).1 hPerfL
  have hIsoFst : IsIso (pullback.fst πL ((Spec (.of L)).frobenius p ht)) := inferInstance
  have hFrobXL : FormallyUnramified ((pullback π t).frobenius p
      (Scheme.natCast_eq_zero_of_hom πL ht)) := by
    rw [← Scheme.Hom.relativeFrobenius_fst πL p ht]
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ hrelL inferInstance
  -- Step 3: On every affine open `V ⊆ X_L`, formal unramifiedness of `F_{X_L}` forces
  -- `Ω^1_{𝒪(V)/𝒪(U)} = 0`, establishing `FormallyUnramified πL`.
  have hπL : FormallyUnramified πL := by
    refine ⟨fun {U _ V hV hVU} ↦ ?_⟩
    let _ : Algebra Γ(Spec (.of L), U) Γ(pullback π t, V) := (πL.appLE U V hVU).hom.toAlgebra
    have hPV : (p : Γ(pullback π t, V)) = 0 :=
      (pullback π t).natCast_app_eq_zero (Scheme.natCast_eq_zero_of_hom πL ht) V
    have hV_frob : FormallyUnramified
        ((V : Scheme.{u}).frobenius p (Scheme.natCast_eq_zero_of_hom V.ι
          (Scheme.natCast_eq_zero_of_hom πL ht))) := by
      have hpV := V.ι.isPullback_frobenius_of_etale p (Scheme.natCast_eq_zero_of_hom πL ht)
      exact MorphismProperty.of_isPullback (P := @FormallyUnramified.{u}) hpV.flip hFrobXL
    have hSpecV_frob : FormallyUnramified
        ((Spec (.of Γ(pullback π t, V))).frobenius p
          (Scheme.natCast_eq_zero_of_hom hV.isoSpec.inv
            (Scheme.natCast_eq_zero_of_hom V.ι (Scheme.natCast_eq_zero_of_hom πL ht)))) := by
      have hpSpec := hV.isoSpec.inv.isPullback_frobenius_of_etale p
        (Scheme.natCast_eq_zero_of_hom V.ι (Scheme.natCast_eq_zero_of_hom πL ht))
      exact MorphismProperty.of_isPullback (P := @FormallyUnramified.{u}) hpSpec.flip hV_frob
    rw [← Scheme.Spec_map_powRingHom (.of Γ(pullback π t, V)) hPV,
      HasRingHomProperty.Spec_iff (P := @FormallyUnramified)] at hSpecV_frob
    exact ⟨subsingleton_kaehlerDifferential_of_formallyUnramified_powRingHom
      Γ(Spec (.of L), U) Γ(pullback π t, V) p hPV hSpecV_frob⟩
  -- Step 4: Descend formal unramifiedness along the fpqc morphism `Spec L ⟶ Spec K`.
  let m : pullback π t ⟶ pullback π s :=
    pullback.lift (pullback.fst π t) (πL ≫ Spec.map iKL)
      (by rw [Category.assoc, ← pullback.condition])
  have hm_snd : m ≫ pullback.snd π s = πL ≫ Spec.map iKL := pullback.lift_snd _ _ _
  have hm_fst : m ≫ pullback.fst π s = pullback.fst π t := pullback.lift_fst _ _ _
  have hpb : IsPullback πL m (Spec.map iKL) (pullback.snd π s) := by
    refine (IsPullback.of_right ?_ hm_snd (IsPullback.of_hasPullback π s)).flip
    have ht_pb := IsPullback.of_hasPullback π t
    rwa [← hm_fst] at ht_pb
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @FormallyUnramified.{u})
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    hpb ⟨⟨hSurj, hFlat⟩, hQC⟩ hπL

/-- **Scheme-level Grothendieck–Radu–André criterion.** For a flat morphism locally of finite
presentation `π : X ⟶ S` over a scheme `S` in which `p` vanishes, `π` is étale if and only if
`F_{X/S}` is formally unramified, if and only if `F_{X/S}` is étale, if and only if `F_{X/S}` is
an isomorphism of schemes. -/
theorem etale_of_flat_tfae {X S : Scheme.{u}} (π : X ⟶ S) [Flat π]
    [LocallyOfFinitePresentation π] (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    List.TFAE
      [Etale π,
       IsIso (π.relativeFrobenius p hS),
       Etale (π.relativeFrobenius p hS),
       FormallyUnramified (π.relativeFrobenius p hS)] := by
  tfae_have 1 → 2 := fun _ ↦ π.isIso_relativeFrobenius p hS
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 1 := fun _ ↦ by
    have : FormallyUnramified π :=
      formallyUnramified_of_formallyUnramified_relativeFrobenius π p hS
    exact Etale.of_formallyUnramified_of_flat π
  tfae_finish

end RaduAndre

/-! ### Explicit examples on the affine line and its perfection -/

section Examples

open Polynomial

/-- Explicit positive and negative examples over `Spec (ULift.{u} (ZMod p))`:
1. The perfection `Spec (PerfectClosure (ULift.{u} (ZMod p))[X] p)` of `𝔸¹_{𝔽_p}` is a nonempty
   `p`-perfect scheme whose structure morphism to `Spec (ULift.{u} (ZMod p))` is formally
   unramified (even though it is not locally of finite type);
2. On the affine line `𝔸¹_{𝔽_p} = Spec (ULift.{u} (ZMod p))[X]` over `Spec (ULift.{u} (ZMod p))`,
   the structure morphism is flat and locally of finite presentation, yet its relative Frobenius is
   *not* formally unramified because `𝔸¹_{𝔽_p} ⟶ Spec (ULift.{u} (ZMod p))` is not étale. -/
theorem formallyUnramified_perfectClosure_and_not_formallyUnramified_relativeFrobenius
    (p : ℕ) [Fact p.Prime] :
    (Nonempty (Spec (.of (PerfectClosure (ULift.{u} (ZMod p))[X] p))) ∧
      Scheme.IsPerfect (Spec (.of (PerfectClosure (ULift.{u} (ZMod p))[X] p))) p ∧
      FormallyUnramified (Spec.map (CommRingCat.ofHom
        ((PerfectClosure.of (ULift.{u} (ZMod p))[X] p).comp
          (Polynomial.C : ULift.{u} (ZMod p) →+* (ULift.{u} (ZMod p))[X]))))) ∧
      (Nonempty (Spec (.of (ULift.{u} (ZMod p))[X])) ∧
        Flat (Spec.map (CommRingCat.ofHom
          (Polynomial.C : ULift.{u} (ZMod p) →+* (ULift.{u} (ZMod p))[X]))) ∧
        LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
          (Polynomial.C : ULift.{u} (ZMod p) →+* (ULift.{u} (ZMod p))[X]))) ∧
        ¬ FormallyUnramified
          ((Spec.map (CommRingCat.ofHom
            (Polynomial.C :
              ULift.{u} (ZMod p) →+* (ULift.{u} (ZMod p))[X]))).relativeFrobenius p
            (Scheme.natCast_spec_eq_zero (p := p) (.of (ULift.{u} (ZMod p)))))) := by
  let k := ULift.{u} (ZMod p)
  let S := Spec (.of k)
  have hS : (p : Γ(S, ⊤)) = 0 := Scheme.natCast_spec_eq_zero (p := p) (.of k)
  refine ⟨?_, ?_⟩
  · -- Step 1: Perfection of `𝔸¹_{𝔽_p}` yields a nonempty `p`-perfect formally unramified morphism.
    let T := Spec (.of (PerfectClosure k[X] p))
    let f : T ⟶ S := Spec.map (CommRingCat.ofHom
      ((PerfectClosure.of k[X] p).comp (Polynomial.C : k →+* k[X])))
    exact ⟨inferInstanceAs (Nonempty (PrimeSpectrum (PerfectClosure k[X] p))),
      inferInstance, formallyUnramified_of_isPerfect f p⟩
  · -- Step 2: `𝔸¹_{𝔽_p} ⟶ Spec 𝔽_p` is flat and finitely presented, yet its relative Frobenius
    -- fails formal unramifiedness since `𝔸¹_{𝔽_p}` is not `p`-perfect.
    let X := Spec (.of k[X])
    let π : X ⟶ S := Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))
    have hFlat : Flat π := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom]
      change (algebraMap k k[X]).Flat
      rw [RingHom.flat_algebraMap_iff]
      exact Module.Flat.of_free
    have hFP : LocallyOfFinitePresentation π := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation), CommRingCat.hom_ofHom]
      change (algebraMap k k[X]).FinitePresentation
      rw [RingHom.finitePresentation_algebraMap]
      exact inferInstanceAs (Algebra.FinitePresentation k k[X])
    refine ⟨inferInstanceAs (Nonempty (PrimeSpectrum k[X])), hFlat, hFP, fun hFU ↦ ?_⟩
    have hEt : Etale π := by
      have : FormallyUnramified π :=
        formallyUnramified_of_formallyUnramified_relativeFrobenius π p hS
      exact Etale.of_formallyUnramified_of_flat π
    have hIso : IsIso (π.relativeFrobenius p hS) := π.isIso_relativeFrobenius p hS
    have hPerfS : Scheme.IsPerfect S p := inferInstance
    have hIsoFS : IsIso (S.frobenius p hS) := (Scheme.isPerfect_iff_isIso hS).1 hPerfS
    have hIsoFst : IsIso (pullback.fst π (S.frobenius p hS)) := inferInstance
    have hIsoFX : IsIso (X.frobenius p (Scheme.natCast_eq_zero_of_hom π hS)) := by
      rw [← π.relativeFrobenius_fst p hS]
      exact IsIso.comp_isIso
    exact Scheme.not_isPerfect_Spec_polynomial (p := p) k
      ((Scheme.isPerfect_iff_isIso (Scheme.natCast_eq_zero_of_hom π hS)).2 hIsoFX)

end Examples

end

end PaperLib.AlgebraicGeometry.Frobenius
