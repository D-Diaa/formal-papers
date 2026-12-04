/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Duality.ThomIsomorphism

import Mathlib.Data.ZMod.QuotientRing

/-!
# Gysin Low-Degree Pullback, Integral Torsion Quotient, and Mod-2 Spin Criteria

This module establishes the low-degree pullback, integral torsion quotient, and mod-$2$
orientability and spin kernel consequences of the Gysin long exact sequence of a real vector
bundle, all proved unconditionally under standard Lean axioms:

1. **Abstract Gysin Integral Torsion Quotient**: for any exact sequence of additive abelian groups
   $H_0 \xrightarrow{\mu} H_r \xrightarrow{p} H_S \to 0$ with $p$ surjective and additive
   equivalences $\alpha_0 : H_0 \simeq_+ \mathbb{Z}$ and $\alpha_r : H_r \simeq_+ \mathbb{Z}$
   sending $\alpha_r(\mu(\alpha_0^{-1}(1))) = k$, `ker_comp_symm_eq_span_singleton` identifies
   $\ker(p \circ \alpha_r^{-1}) = (k)$ and `gysinTorsionAddEquiv` constructs the explicit additive
   isomorphism $H_S \simeq_+ \mathbb{Z}/|k|\mathbb{Z}$ (`ZMod k.natAbs`).
2. **Gysin Low-Degree Pullback and Degree-$r$ Surjectivity**: relative Thom-pair vanishing under
   $H^1(B; M) = 0$ (`isZero_thomPair_one_add_of_isZero_base_one`), low-degree injectivity
   (`gysinSlitPullback_injective_of_lt`), bijectivity (`gysinSlitPullback_bijective_of_add_one_lt`,
   bundled as `gysinSlitPullbackLinearEquiv`), degree-$r$ surjectivity
   (`gysinSlitPullback_surjective_of_isZero_base_one`), and degree-$r$ exactness
   (`exact_gysinCupEuler_zero_gysinSlitPullback`).
3. **Integral Bundle Torsion and Mod-$2$ Slit-Bundle Spin Criteria**: bundle specialization
   `gysinSlitTorsionAddEquiv` ($H^r(E^\times; \mathbb{Z}) \simeq_+ \mathbb{Z}/|k|\mathbb{Z}$) and
   mod-$2$ orientability and spin kernel characterizations in degree $1$
   (`gysinSlitPullback_one_mod2_eq_zero_iff`, `gysinSlitPullback_one_mod2_eq_zero_iff_of_two_le`),
   rank $r = 2$ (`gysinSlitPullback_two_mod2_eq_zero_iff_of_rank_two`,
   `gysinSlitPullback_two_mod2_eq_zero_iff_of_rank_two_connected`), and degree $2$ / rank
   $r \ge 3$ (`gysinSlitPullback_two_mod2_eq_zero_iff`,
   `gysinSlitPullback_two_mod2_eq_zero_iff_of_three_le`).

## Main definitions

All public declarations live in `PaperLib.AlgebraicTopology.CharacteristicClass`:

* `gysinTorsionAddEquiv`: explicit additive isomorphism $H_S \simeq_+ \mathbb{Z}/|k|\mathbb{Z}$
  from an exact sequence $H_0 \xrightarrow{\mu} H_r \xrightarrow{p} H_S \to 0$ with
  $H_0 \simeq_+ \mathbb{Z}$ and $H_r \simeq_+ \mathbb{Z}$.
* `gysinSlitPullbackLinearEquiv`: bundled $K$-linear equivalence
  $H^m(B; M) \simeq_K H^m(E^\times; M)$ for $m + 1 < r$ when $H^n(E, E^\times; M) = 0$ for all
  $n < r$.
* `gysinSlitTorsionAddEquiv`: integral Gysin torsion quotient
  $H^r(E^\times; \mathbb{Z}) \simeq_+ \mathbb{Z}/|k|\mathbb{Z}$.

## Main results

* `ker_comp_symm_eq_span_singleton`, `gysinTorsionAddEquiv_apply`,
  `gysinTorsionAddEquiv_symm_intCast`: kernel identification and forward/inverse evaluation
  formulas for `gysinTorsionAddEquiv`.
* `isZero_thomPair_one_add_of_isZero_base_one`, `isZero_thomPair_add_one_of_isZero_base_one`,
  `gysinSlitPullback_injective_of_isZero`, `gysinSlitPullback_eq_zero_iff_of_isZero`,
  `gysinSlitPullback_surjective_of_isZero_succ`, `gysinSlitPullback_injective_of_lt`,
  `gysinSlitPullback_bijective_of_add_one_lt`, `gysinSlitPullbackLinearEquiv_apply`,
  `gysinSlitPullback_linearEquiv_symm`, `gysinSlitPullbackLinearEquiv_symm_apply`,
  `gysinSlitPullback_surjective_of_isZero_base_one`, `exact_gysinCupEuler_zero_gysinSlitPullback`:
  low-degree injectivity/bijectivity and degree-$r$ surjectivity/exactness of `gysinSlitPullback`.
* `gysinSlitTorsionAddEquiv_apply`, `gysinSlitTorsionAddEquiv_symm_intCast`,
  `gysinSlitPullback_one_mod2_eq_zero_iff`, `gysinSlitPullback_one_mod2_eq_zero_iff_of_two_le`,
  `gysinSlitPullback_two_mod2_eq_zero_iff_of_rank_two`,
  `gysinSlitPullback_two_mod2_eq_zero_iff_of_rank_two_connected`,
  `gysinSlitPullback_two_mod2_eq_zero_iff`, `gysinSlitPullback_two_mod2_eq_zero_iff_of_three_le`:
  bundle integral torsion formulas and mod-$2$ orientability and spin kernel criteria.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 3–4, §§3.1–3.2, 4.D, ISBN 0-521-79540-0, Zbl 1044.55001.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, Princeton, NJ, 1974, §§10, 12.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, 3rd ed., Ch. I, §§2–4,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Gysin sequence, Thom isomorphism, Euler class, Stiefel–Whitney classes, integral torsion, spin
structure
-/

public section

namespace PaperLib.AlgebraicTopology.CharacteristicClass

noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits TauCeti

/-! ### Abstract Gysin integral torsion quotient -/

section AbstractGysinTorsion

/-- Kernel identification for an exact additive sequence $H_0 \xrightarrow{\mu} H_r
\xrightarrow{p} H_S \to 0$ with $H_0 \simeq_+ \mathbb{Z}$ and $H_r \simeq_+ \mathbb{Z}$: if
$\alpha_r(\mu(\alpha_0^{-1}(1))) = k$, then $\ker(p \circ \alpha_r^{-1}) = (k)$ in $\mathbb{Z}$. -/
theorem ker_comp_symm_eq_span_singleton {H₀ Hᵣ Hₛ : Type*} [AddCommGroup H₀] [AddCommGroup Hᵣ]
    [AddCommGroup Hₛ] (μ : H₀ →+ Hᵣ) (p : Hᵣ →+ Hₛ) (hexact : Function.Exact μ p)
    (α₀ : H₀ ≃+ ℤ) (αᵣ : Hᵣ ≃+ ℤ) (k : ℤ) (hk : αᵣ (μ (α₀.symm 1)) = k) :
    LinearMap.ker (p.toIntLinearMap.comp αᵣ.symm.toIntLinearEquiv.toLinearMap) =
      Ideal.span ({k} : Set ℤ) := by
  ext m
  rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
  change p (αᵣ.symm m) = 0 ↔ k ∣ m
  rw [hexact (αᵣ.symm m)]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨α₀ c, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨α₀.symm n, ?_⟩⟩
  · have hc' : c = α₀ c • α₀.symm 1 :=
      (α₀.symm_apply_apply c).symm.trans (by simpa [zsmul_one] using map_zsmul α₀.symm (α₀ c) 1)
    have hm : m = αᵣ (μ c) := by rw [hc, αᵣ.apply_symm_apply]
    rw [hm]
    nth_rw 1 [hc']
    rw [map_zsmul, map_zsmul, hk, smul_eq_mul, mul_comm]
  · subst hn
    apply αᵣ.injective
    have hn' : α₀.symm n = n • α₀.symm 1 := by simpa [zsmul_one] using map_zsmul α₀.symm n 1
    rw [αᵣ.apply_symm_apply, hn', map_zsmul, map_zsmul, hk, smul_eq_mul, mul_comm]

/-- Explicit additive group isomorphism $H_S \simeq_+ \mathbb{Z}/|k|\mathbb{Z}$ (`ZMod k.natAbs`)
induced by an exact sequence $H_0 \xrightarrow{\mu} H_r \xrightarrow{p} H_S \to 0$ with
$\alpha_0 : H_0 \simeq_+ \mathbb{Z}$, $\alpha_r : H_r \simeq_+ \mathbb{Z}$, and
$\alpha_r(\mu(\alpha_0^{-1}(1))) = k$, sending $p(x) \mapsto \overline{\alpha_r(x)}$. -/
def gysinTorsionAddEquiv {H₀ Hᵣ Hₛ : Type*} [AddCommGroup H₀] [AddCommGroup Hᵣ] [AddCommGroup Hₛ]
    (μ : H₀ →+ Hᵣ) (p : Hᵣ →+ Hₛ) (hexact : Function.Exact μ p) (hsurj : Function.Surjective p)
    (α₀ : H₀ ≃+ ℤ) (αᵣ : Hᵣ ≃+ ℤ) (k : ℤ) (hk : αᵣ (μ (α₀.symm 1)) = k) :
    Hₛ ≃+ ZMod k.natAbs :=
  let f : ℤ →ₗ[ℤ] Hₛ := p.toIntLinearMap.comp αᵣ.symm.toIntLinearEquiv.toLinearMap
  ((f.quotKerEquivOfSurjective (hsurj.comp αᵣ.symm.surjective)).symm.toAddEquiv.trans
    (Submodule.quotEquivOfEq (LinearMap.ker f) (Ideal.span ({k} : Set ℤ))
      (ker_comp_symm_eq_span_singleton μ p hexact α₀ αᵣ k hk)).toAddEquiv).trans
    (Int.quotientSpanEquivZMod k).toAddEquiv

/-- Evaluation of `gysinTorsionAddEquiv` on an image $p(x)$ yields $\overline{\alpha_r(x)}$ in
$\mathbb{Z}/|k|\mathbb{Z}$. -/
@[simp, grind =]
theorem gysinTorsionAddEquiv_apply {H₀ Hᵣ Hₛ : Type*} [AddCommGroup H₀]
    [AddCommGroup Hᵣ] [AddCommGroup Hₛ] (μ : H₀ →+ Hᵣ) (p : Hᵣ →+ Hₛ)
    (hexact : Function.Exact μ p) (hsurj : Function.Surjective p) (α₀ : H₀ ≃+ ℤ) (αᵣ : Hᵣ ≃+ ℤ)
    (k : ℤ) (hk : αᵣ (μ (α₀.symm 1)) = k) (x : Hᵣ) :
    gysinTorsionAddEquiv μ p hexact hsurj α₀ αᵣ k hk (p x) = (αᵣ x : ZMod k.natAbs) := by
  let f : ℤ →ₗ[ℤ] Hₛ := p.toIntLinearMap.comp αᵣ.symm.toIntLinearEquiv.toLinearMap
  have hfx : p x = f (αᵣ x) := by change p x = p (αᵣ.symm (αᵣ x)); rw [αᵣ.symm_apply_apply]
  rw [hfx]
  dsimp only [gysinTorsionAddEquiv, AddEquiv.trans_apply]
  have h1 : (f.quotKerEquivOfSurjective (hsurj.comp αᵣ.symm.surjective)).symm.toAddEquiv
      (f (αᵣ x)) = Submodule.Quotient.mk (αᵣ x) :=
    (f.quotKerEquivOfSurjective (hsurj.comp αᵣ.symm.surjective)).symm_apply_eq.mpr rfl
  have h2 : (Submodule.quotEquivOfEq (LinearMap.ker f) (Ideal.span ({k} : Set ℤ))
      (ker_comp_symm_eq_span_singleton μ p hexact α₀ αᵣ k hk)).toAddEquiv
      (Submodule.Quotient.mk (αᵣ x)) = Submodule.Quotient.mk (αᵣ x) :=
    Submodule.quotEquivOfEq_mk (LinearMap.ker f) (Ideal.span ({k} : Set ℤ))
      (ker_comp_symm_eq_span_singleton μ p hexact α₀ αᵣ k hk) (αᵣ x)
  rw [h1, h2]
  rfl

/-- Evaluation of `(gysinTorsionAddEquiv ...).symm` on an integer class $\overline{n}$ yields
$p(\alpha_r^{-1}(n))$. -/
@[simp, grind =]
theorem gysinTorsionAddEquiv_symm_intCast {H₀ Hᵣ Hₛ : Type*} [AddCommGroup H₀]
    [AddCommGroup Hᵣ] [AddCommGroup Hₛ] (μ : H₀ →+ Hᵣ) (p : Hᵣ →+ Hₛ)
    (hexact : Function.Exact μ p) (hsurj : Function.Surjective p) (α₀ : H₀ ≃+ ℤ) (αᵣ : Hᵣ ≃+ ℤ)
    (k : ℤ) (hk : αᵣ (μ (α₀.symm 1)) = k) (n : ℤ) :
    (gysinTorsionAddEquiv μ p hexact hsurj α₀ αᵣ k hk).symm (n : ZMod k.natAbs) =
      p (αᵣ.symm n) := by
  apply (gysinTorsionAddEquiv μ p hexact hsurj α₀ αᵣ k hk).injective
  rw [AddEquiv.apply_symm_apply, gysinTorsionAddEquiv_apply, αᵣ.apply_symm_apply]

-- Non-vacuity sanity check instantiating `gysinTorsionAddEquiv` on the exact sequence
-- `ℤ →[×2] ℤ → ZMod 2 → 0` (`k = 2`), verifying nontriviality and nonzero evaluation at `1`.
example :
    let θ : ZMod 2 ≃+ ZMod 2 :=
      gysinTorsionAddEquiv (AddMonoidHom.mulLeft (2 : ℤ)) (Int.castAddHom (ZMod 2))
        (fun m ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).trans (exists_congr fun _ ↦ eq_comm))
        ZMod.intCast_surjective (AddEquiv.refl ℤ) (AddEquiv.refl ℤ) 2 rfl
    Nontrivial (ZMod 2) ∧ θ (Int.castAddHom (ZMod 2) (1 : ℤ)) ≠ 0 := by
  refine ⟨inferInstance, ?_⟩
  have h1 :
      gysinTorsionAddEquiv (AddMonoidHom.mulLeft (2 : ℤ)) (Int.castAddHom (ZMod 2))
          (fun m ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).trans (exists_congr fun _ ↦ eq_comm))
          ZMod.intCast_surjective (AddEquiv.refl ℤ) (AddEquiv.refl ℤ) 2 rfl
          (Int.castAddHom (ZMod 2) (1 : ℤ)) =
        ((1 : ℤ) : ZMod 2) :=
    gysinTorsionAddEquiv_apply (AddMonoidHom.mulLeft (2 : ℤ)) (Int.castAddHom (ZMod 2))
      (fun m ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).trans (exists_congr fun _ ↦ eq_comm))
      ZMod.intCast_surjective (AddEquiv.refl ℤ) (AddEquiv.refl ℤ) 2 rfl (1 : ℤ)
  change gysinTorsionAddEquiv (AddMonoidHom.mulLeft (2 : ℤ)) (Int.castAddHom (ZMod 2))
      (fun m ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).trans (exists_congr fun _ ↦ eq_comm))
      ZMod.intCast_surjective (AddEquiv.refl ℤ) (AddEquiv.refl ℤ) 2 rfl
      (Int.castAddHom (ZMod 2) (1 : ℤ)) ≠ 0
  rw [h1]
  decide

end AbstractGysinTorsion

/-! ### Gysin low-degree pullback, integral torsion specialization, and mod-$2$ spin criteria -/

universe w

section ThomVanishing

variable {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- If $H^1(B; M) = 0$, any Thom isomorphism class $u \in H^r(E, E^\times; K)$ forces
$H^{1 + r}(E, E^\times; M) = 0$. -/
theorem isZero_thomPair_one_add_of_isZero_base_one {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u)
    (hB1 : IsZero ((TopCat.of B).singularCohomology (ModuleCat.of K K) K M 1)) :
    IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M (1 + r)) :=
  hB1.of_iso (hu.thomLinearEquiv (rfl : 1 + r = 1 + r)).symm.toModuleIso

/-- Commuted degree form: if $H^1(B; M) = 0$, any Thom isomorphism class $u \in H^r(E, E^\times; K)$
forces $H^{r + 1}(E, E^\times; M) = 0$. -/
theorem isZero_thomPair_add_one_of_isZero_base_one {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u)
    (hB1 : IsZero ((TopCat.of B).singularCohomology (ModuleCat.of K K) K M 1)) :
    IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M (r + 1)) :=
  hB1.of_iso (hu.thomLinearEquiv (Nat.add_comm 1 r)).symm.toModuleIso

end ThomVanishing

section GysinTorsionAndSpin

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

private lemma isZero_elem_eq_zero {X : ModuleCat.{w} K} (hX : IsZero X) (x : X) : x = 0 := by
  have hx : x = (𝟙 X) x := rfl
  rw [hX.eq_of_src (𝟙 X) 0] at hx
  exact hx

/-- Single-degree slit pullback injectivity: if $H^m(E, E^\times; M) = 0$, then
$\pi_0^* : H^m(B; M) \to H^m(E^\times; M)$ is injective. -/
theorem gysinSlitPullback_injective_of_isZero {m : ℕ}
    (hrel : IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M m)) :
    Function.Injective (gysinSlitPullback F E M m) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro b hb
  rw [LinearMap.mem_ker] at hb
  change gysinSlitPullback F E M m b = 0 at hb
  rw [gysinSlitPullback_apply] at hb
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((thomPair F E).singularCohomology_exact_space (ModuleCat.of K K) K M m)
    (TopCat.singularCohomologyMap (thomPairProj F E) m b) hb
  change (thomPair F E).singularCohomologyπ (ModuleCat.of K K) K M m y =
    TopCat.singularCohomologyMap (thomPairProj F E) m b at hy
  rw [isZero_elem_eq_zero hrel y, map_zero] at hy
  exact (thomPairProjCohomologyEquiv F E (ModuleCat.of K K) K M m).injective
    (hy.symm.trans (map_zero _).symm)

/-- Kernel triviality equivalence $\pi_0^*(w) = 0 \iff w = 0$ when $H^m(E, E^\times; M) = 0$. -/
theorem gysinSlitPullback_eq_zero_iff_of_isZero {m : ℕ}
    (hrel : IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M m))
    (w : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m) :
    gysinSlitPullback F E M m w = 0 ↔ w = 0 :=
  map_eq_zero_iff (ModuleCat.Hom.hom (gysinSlitPullback F E M m))
    (gysinSlitPullback_injective_of_isZero F E M hrel)

/-- Single-degree slit pullback surjectivity: if $H^{m+1}(E, E^\times; M) = 0$, then
$\pi_0^* : H^m(B; M) \to H^m(E^\times; M)$ is surjective. -/
theorem gysinSlitPullback_surjective_of_isZero_succ {m : ℕ}
    (hrel : IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M (m + 1))) :
    Function.Surjective (gysinSlitPullback F E M m) := fun x ↦ by
  have hδ : (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M m (m + 1) rfl x = 0 :=
    isZero_elem_eq_zero hrel _
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((thomPair F E).singularCohomology_exact_subspace (ModuleCat.of K K) K M m (m + 1) rfl) x hδ
  change TopCat.singularCohomologyMap (thomPair F E).map m z = x at hz
  refine ⟨TopCat.singularCohomologyMap (zeroSectionHom F E) m z, ?_⟩
  rw [gysinSlitPullback_apply]
  have hz' : TopCat.singularCohomologyMap (thomPairProj F E) m
      (TopCat.singularCohomologyMap (zeroSectionHom F E) m z) = z :=
    (thomPairProjCohomologyEquiv F E (ModuleCat.of K K) K M m).apply_symm_apply z
  rw [hz', hz]

/-- Low-degree slit pullback injectivity: if $H^n(E, E^\times; M) = 0$ for all $n < r$, then
$\pi_0^* : H^m(B; M) \to H^m(E^\times; M)$ is injective for every $m < r$. -/
theorem gysinSlitPullback_injective_of_lt {r m : ℕ}
    (hlow : ∀ n < r, IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M n))
    (hm : m < r) : Function.Injective (gysinSlitPullback F E M m) :=
  gysinSlitPullback_injective_of_isZero F E M (hlow m hm)

/-- Low-degree slit pullback bijectivity: if $H^n(E, E^\times; M) = 0$ for all $n < r$, then
$\pi_0^* : H^m(B; M) \to H^m(E^\times; M)$ is bijective whenever $m + 1 < r$. -/
theorem gysinSlitPullback_bijective_of_add_one_lt {r m : ℕ}
    (hlow : ∀ n < r, IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M n))
    (hm : m + 1 < r) : Function.Bijective (gysinSlitPullback F E M m) :=
  ⟨gysinSlitPullback_injective_of_lt F E M hlow (Nat.lt_of_succ_lt hm),
    gysinSlitPullback_surjective_of_isZero_succ F E M (hlow (m + 1) hm)⟩

/-- Bundled $K$-linear equivalence $H^m(B; M) \simeq_K H^m(E^\times; M)$ induced by
`gysinSlitPullback` when $m + 1 < r$ and $H^n(E, E^\times; M) = 0$ for all $n < r$. -/
def gysinSlitPullbackLinearEquiv {r m : ℕ}
    (hlow : ∀ n < r, IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M n))
    (hm : m + 1 < r) :
    (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m ≃ₗ[K]
      (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M m :=
  LinearEquiv.ofBijective (ModuleCat.Hom.hom (gysinSlitPullback F E M m))
    (gysinSlitPullback_bijective_of_add_one_lt F E M hlow hm)

/-- Evaluation of `gysinSlitPullbackLinearEquiv` agrees with `gysinSlitPullback`. -/
@[simp, grind =]
theorem gysinSlitPullbackLinearEquiv_apply {r m : ℕ}
    (hlow : ∀ n < r, IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M n))
    (hm : m + 1 < r) (b : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m) :
    gysinSlitPullbackLinearEquiv F E M hlow hm b = gysinSlitPullback F E M m b := by
  dsimp only [gysinSlitPullbackLinearEquiv]
  rfl

/-- Applying `gysinSlitPullback` to the inverse of `gysinSlitPullbackLinearEquiv` recovers the
original class. -/
@[grind =]
theorem gysinSlitPullback_linearEquiv_symm {r m : ℕ}
    (hlow : ∀ n < r, IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M n))
    (hm : m + 1 < r)
    (y : (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M m) :
    gysinSlitPullback F E M m ((gysinSlitPullbackLinearEquiv F E M hlow hm).symm y) = y :=
  (gysinSlitPullbackLinearEquiv F E M hlow hm).apply_symm_apply y

/-- Applying the inverse of `gysinSlitPullbackLinearEquiv` to `gysinSlitPullback` recovers the
original class. -/
@[grind =]
theorem gysinSlitPullbackLinearEquiv_symm_apply {r m : ℕ}
    (hlow : ∀ n < r, IsZero ((thomPair F E).singularCohomology (ModuleCat.of K K) K M n))
    (hm : m + 1 < r)
    (b : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M m) :
    (gysinSlitPullbackLinearEquiv F E M hlow hm).symm (gysinSlitPullback F E M m b) = b :=
  (gysinSlitPullbackLinearEquiv F E M hlow hm).symm_apply_apply b

/-- Degree-$r$ slit pullback surjectivity: if $H^1(B; M) = 0$ and $u \in H^r(E, E^\times; K)$ is a
Thom isomorphism class, then $\pi_0^* : H^r(B; M) \to H^r(E^\times; M)$ is surjective. -/
theorem gysinSlitPullback_surjective_of_isZero_base_one {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u)
    (hB1 : IsZero ((TopCat.of B).singularCohomology (ModuleCat.of K K) K M 1)) :
    Function.Surjective (gysinSlitPullback F E M r) := fun x ↦
  (ShortComplex.moduleCat_exact_iff _).mp (gysin_exact_slit F E M (Nat.add_comm r 1) hu) x
    (isZero_elem_eq_zero hB1 _)

/-- Exactness `Function.Exact` of the degree-$r$ Gysin pair
$H^0(B; M) \xrightarrow{\smile e(u)} H^r(B; M) \xrightarrow{\pi_0^*} H^r(E^\times; M)$. -/
theorem exact_gysinCupEuler_zero_gysinSlitPullback {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : IsThomIsoClass F E M u) :
    Function.Exact (gysinCupEuler F E M 0 r (Nat.zero_add r) u)
      (gysinSlitPullback F E M r) := fun b ↦
  ⟨(ShortComplex.moduleCat_exact_iff _).mp (gysin_exact_base F E M (Nat.zero_add r) hu) b,
    fun ⟨a, ha⟩ ↦ by
      subst ha
      simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using
        ConcreteCategory.congr_hom
          (gysinCupEuler_comp_gysinSlitPullback F E M (Nat.zero_add r) u) a⟩

end GysinTorsionAndSpin

section IntegralAndMod2Gysin

variable {B : Type} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

attribute [local instance high] ModuleCat.instLinear in
/-- Concrete integral Gysin torsion quotient isomorphism
$H^r(E^\times; \mathbb{Z}) \simeq_+ \mathbb{Z}/|k|\mathbb{Z}$ when $H^1(B; \mathbb{Z}) = 0$,
$H^0(B; \mathbb{Z}) \simeq_+ \mathbb{Z}$, $H^r(B; \mathbb{Z}) \simeq_+ \mathbb{Z}$, and
$\alpha_r(1_B \smile e(u)) = k$. -/
def gysinSlitTorsionAddEquiv {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) r}
    (hu : IsThomIsoClass F E (ModuleCat.of ℤ ℤ) u)
    (hB1 : IsZero ((TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1))
    (α₀ : (TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0 ≃+ ℤ)
    (αᵣ : (TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) r ≃+ ℤ)
    (k : ℤ)
    (hk : αᵣ (gysinCupEuler F E (ModuleCat.of ℤ ℤ) 0 r (Nat.zero_add r) u (α₀.symm 1)) = k) :
    (thomPair F E).snd.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) r ≃+
      ZMod k.natAbs :=
  gysinTorsionAddEquiv
    (ModuleCat.Hom.hom (gysinCupEuler F E (ModuleCat.of ℤ ℤ) 0 r (Nat.zero_add r) u)).toAddMonoidHom
    (ModuleCat.Hom.hom (gysinSlitPullback F E (ModuleCat.of ℤ ℤ) r)).toAddMonoidHom
    (exact_gysinCupEuler_zero_gysinSlitPullback F E (ModuleCat.of ℤ ℤ) hu)
    (gysinSlitPullback_surjective_of_isZero_base_one F E (ModuleCat.of ℤ ℤ) hu hB1)
    α₀ αᵣ k hk

attribute [local instance high] ModuleCat.instLinear in
/-- Evaluation of `gysinSlitTorsionAddEquiv` on a slit-pullback image $\pi_0^*(x)$. -/
@[grind =]
theorem gysinSlitTorsionAddEquiv_apply {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) r}
    (hu : IsThomIsoClass F E (ModuleCat.of ℤ ℤ) u)
    (hB1 : IsZero ((TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1))
    (α₀ : (TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0 ≃+ ℤ)
    (αᵣ : (TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) r ≃+ ℤ)
    (k : ℤ)
    (hk : αᵣ (gysinCupEuler F E (ModuleCat.of ℤ ℤ) 0 r (Nat.zero_add r) u (α₀.symm 1)) = k)
    (x : (TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) r) :
    gysinSlitTorsionAddEquiv F E hu hB1 α₀ αᵣ k hk
      (gysinSlitPullback F E (ModuleCat.of ℤ ℤ) r x) = (αᵣ x : ZMod k.natAbs) :=
  gysinTorsionAddEquiv_apply
    (ModuleCat.Hom.hom
      (gysinCupEuler F E (ModuleCat.of ℤ ℤ) 0 r (Nat.zero_add r) u)).toAddMonoidHom
    (ModuleCat.Hom.hom (gysinSlitPullback F E (ModuleCat.of ℤ ℤ) r)).toAddMonoidHom
    (exact_gysinCupEuler_zero_gysinSlitPullback F E (ModuleCat.of ℤ ℤ) hu)
    (gysinSlitPullback_surjective_of_isZero_base_one F E (ModuleCat.of ℤ ℤ) hu hB1)
    α₀ αᵣ k hk x

attribute [local instance high] ModuleCat.instLinear in
/-- Evaluation of `(gysinSlitTorsionAddEquiv ...).symm` on an integer class $\overline{n}$ yields
$\pi_0^*(\alpha_r^{-1}(n))$. -/
@[simp, grind =]
theorem gysinSlitTorsionAddEquiv_symm_intCast {r : ℕ}
    {u : (thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) r}
    (hu : IsThomIsoClass F E (ModuleCat.of ℤ ℤ) u)
    (hB1 : IsZero ((TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1))
    (α₀ : (TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0 ≃+ ℤ)
    (αᵣ : (TopCat.of B).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) r ≃+ ℤ)
    (k : ℤ)
    (hk : αᵣ (gysinCupEuler F E (ModuleCat.of ℤ ℤ) 0 r (Nat.zero_add r) u (α₀.symm 1)) = k)
    (n : ℤ) :
    (gysinSlitTorsionAddEquiv F E hu hB1 α₀ αᵣ k hk).symm (n : ZMod k.natAbs) =
      gysinSlitPullback F E (ModuleCat.of ℤ ℤ) r (αᵣ.symm n) :=
  gysinTorsionAddEquiv_symm_intCast
    (ModuleCat.Hom.hom
      (gysinCupEuler F E (ModuleCat.of ℤ ℤ) 0 r (Nat.zero_add r) u)).toAddMonoidHom
    (ModuleCat.Hom.hom (gysinSlitPullback F E (ModuleCat.of ℤ ℤ) r)).toAddMonoidHom
    (exact_gysinCupEuler_zero_gysinSlitPullback F E (ModuleCat.of ℤ ℤ) hu)
    (gysinSlitPullback_surjective_of_isZero_base_one F E (ModuleCat.of ℤ ℤ) hu hB1)
    α₀ αᵣ k hk n

/-- Mod-$2$ slit-bundle orientability criterion: if $H^1(E, E^\times; \mathbb{Z}/2\mathbb{Z}) = 0$,
then $\pi_0^*(w_1) = 0 \iff w_1 = 0$ for every $w_1 \in H^1(B; \mathbb{Z}/2\mathbb{Z})$. -/
theorem gysinSlitPullback_one_mod2_eq_zero_iff
    (hrel₁ : IsZero ((thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 1))
    (w₁ : (TopCat.of B).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 1) :
    gysinSlitPullback F E (ModuleCat.of (ZMod 2) (ZMod 2)) 1 w₁ = 0 ↔ w₁ = 0 :=
  gysinSlitPullback_eq_zero_iff_of_isZero F E (ModuleCat.of (ZMod 2) (ZMod 2)) hrel₁ w₁

/-- Mod-$2$ slit-bundle orientability criterion in rank $r \ge 2$: if
$H^m(E, E^\times; \mathbb{Z}/2\mathbb{Z}) = 0$ for all $m < r$, then
$\pi_0^*(w_1) = 0 \iff w_1 = 0$ for every $w_1 \in H^1(B; \mathbb{Z}/2\mathbb{Z})$. -/
theorem gysinSlitPullback_one_mod2_eq_zero_iff_of_two_le {r : ℕ} (hr : 2 ≤ r)
    (hlow : ∀ m < r, IsZero ((thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) m))
    (w₁ : (TopCat.of B).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 1) :
    gysinSlitPullback F E (ModuleCat.of (ZMod 2) (ZMod 2)) 1 w₁ = 0 ↔ w₁ = 0 :=
  gysinSlitPullback_one_mod2_eq_zero_iff F E (hlow 1 (by omega)) w₁

/-- Mod-$2$ slit-bundle spin kernel criterion in rank $r = 2$: for any mod-$2$ Thom isomorphism
class $u \in H^r(E, E^\times; \mathbb{Z}/2\mathbb{Z})$ with $r = 2$,
$\pi_0^*(w_2) = 0 \iff \exists c \in H^0(B; \mathbb{Z}/2\mathbb{Z}),\, w_2 = c \smile e(u)$. -/
theorem gysinSlitPullback_two_mod2_eq_zero_iff_of_rank_two {r : ℕ} (hr : r = 2)
    {u : (thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) r}
    (hu : IsThomIsoClass F E (ModuleCat.of (ZMod 2) (ZMod 2)) u)
    (w₂ : (TopCat.of B).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 2) :
    gysinSlitPullback F E (ModuleCat.of (ZMod 2) (ZMod 2)) 2 w₂ = 0 ↔
      ∃ c : (TopCat.of B).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 0,
        w₂ = gysinCupEuler F E (ModuleCat.of (ZMod 2) (ZMod 2)) 0 2
          ((Nat.zero_add r).trans hr) u c := by
  subst hr
  rw [exact_gysinCupEuler_zero_gysinSlitPullback F E (ModuleCat.of (ZMod 2) (ZMod 2)) hu w₂]
  exact exists_congr fun _ ↦ eq_comm

/-- Connected-base mod-$2$ spin alternative in rank $r = 2$: given an additive isomorphism
$\alpha_0 : H^0(B; \mathbb{Z}/2\mathbb{Z}) \simeq_+ \mathbb{Z}/2\mathbb{Z}$,
$\pi_0^*(w_2) = 0$ if and only if $w_2 = 0$ or $w_2 = 1_B \smile e(u)$. -/
theorem gysinSlitPullback_two_mod2_eq_zero_iff_of_rank_two_connected {r : ℕ} (hr : r = 2)
    {u : (thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) r}
    (hu : IsThomIsoClass F E (ModuleCat.of (ZMod 2) (ZMod 2)) u)
    (α₀ : (TopCat.of B).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 0 ≃+ ZMod 2)
    (w₂ : (TopCat.of B).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 2) :
    gysinSlitPullback F E (ModuleCat.of (ZMod 2) (ZMod 2)) 2 w₂ = 0 ↔
      w₂ = 0 ∨ w₂ = gysinCupEuler F E (ModuleCat.of (ZMod 2) (ZMod 2)) 0 2
        ((Nat.zero_add r).trans hr) u (α₀.symm 1) := by
  rw [gysinSlitPullback_two_mod2_eq_zero_iff_of_rank_two F E hr hu w₂]
  have hbit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hc
    have hc' : c = α₀.symm (α₀ c) := (α₀.symm_apply_apply c).symm
    rcases hbit (α₀ c) with h0 | h1
    · left
      rw [hc', h0, map_zero, map_zero]
    · right
      rw [hc', h1]
  · rcases h with rfl | rfl
    · exact ⟨0, (map_zero _).symm⟩
    · exact ⟨α₀.symm 1, rfl⟩

/-- Mod-$2$ slit-bundle spin kernel criterion: if $H^2(E, E^\times; \mathbb{Z}/2\mathbb{Z}) = 0$,
then $\pi_0^*(w_2) = 0 \iff w_2 = 0$ for every $w_2 \in H^2(B; \mathbb{Z}/2\mathbb{Z})$. -/
theorem gysinSlitPullback_two_mod2_eq_zero_iff
    (hrel₂ : IsZero ((thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 2))
    (w₂ : (TopCat.of B).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 2) :
    gysinSlitPullback F E (ModuleCat.of (ZMod 2) (ZMod 2)) 2 w₂ = 0 ↔ w₂ = 0 :=
  gysinSlitPullback_eq_zero_iff_of_isZero F E (ModuleCat.of (ZMod 2) (ZMod 2)) hrel₂ w₂

/-- Mod-$2$ slit-bundle spin kernel criterion in rank $r \ge 3$: if
$H^m(E, E^\times; \mathbb{Z}/2\mathbb{Z}) = 0$ for all $m < r$, then
$\pi_0^*(w_2) = 0 \iff w_2 = 0$ for every $w_2 \in H^2(B; \mathbb{Z}/2\mathbb{Z})$. -/
theorem gysinSlitPullback_two_mod2_eq_zero_iff_of_three_le {r : ℕ} (hr : 3 ≤ r)
    (hlow : ∀ m < r, IsZero ((thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) m))
    (w₂ : (TopCat.of B).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 2) :
    gysinSlitPullback F E (ModuleCat.of (ZMod 2) (ZMod 2)) 2 w₂ = 0 ↔ w₂ = 0 :=
  gysinSlitPullback_two_mod2_eq_zero_iff F E (hlow 2 (by omega)) w₂

end IntegralAndMod2Gysin

end

end PaperLib.AlgebraicTopology.CharacteristicClass
