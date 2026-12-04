/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.KoszulComplex.Basic

import PaperLib.RingTheory.Flat.FaithfullyFlat
import TauCeti.Algebra.CharP.Frobenius.Flat
import TauCeti.RingTheory.Ideal.ArtinRees
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.RegularLocalRing.Frobenius
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Kunz's Regularity Criterion via Flatness of Frobenius and Perfection

A fundamental theorem of Kunz (1969) states that a Noetherian ring `R` of prime characteristic `p`
is regular if and only if its Frobenius endomorphism `F_R : R →+* R` (`a ↦ a ^ p`) is flat. The
forward implication is provided by `TauCeti.IsRegularLocalRing.flat_frobenius` and
`TauCeti.IsRegularRing.flat_frobenius`. Under standard Lean axioms, this module (in namespace
`PaperLib.AlgebraicGeometry.Frobenius`) establishes Herzog's homological converse (1974) via
Artin–Rees control on Koszul cycles and minimal free resolutions of the residue field, extends the
characterization to all positive Frobenius iterates and to the canonical perfection map
`R →+* ColimitPerfection R p hR`, and globalizes the five-way `List.TFAE` equivalence to locally
Noetherian schemes in which `p` vanishes.

## Main results

* `PaperLib.AlgebraicGeometry.Frobenius.smul_ker_koszulDifferential_le_range`,
  `PaperLib.AlgebraicGeometry.Frobenius.exists_koszul_artin_rees_shift`, and
  `PaperLib.AlgebraicGeometry.Frobenius.herzog_free_complex_boundary_eq_zero`: Herzog's Koszul
  cycle annihilation, Artin–Rees uniform lifting shift, and Nakayama vanishing of the top boundary
  map in a sufficiently deep exact sequence of finitely generated free modules over a Noetherian
  local ring.
* `PaperLib.AlgebraicGeometry.Frobenius.isRegularLocalRing_of_flat_iterateFrobenius`:
  Herzog–Kunz homological converse showing that if `(iterateFrobenius R p n).Flat` holds for some
  `1 ≤ n` on a Noetherian local ring `R` of prime characteristic `p`, then `IsRegularLocalRing R`.
* `PaperLib.AlgebraicGeometry.Frobenius.flat_frobenius_iff_flat_colimitPerfectionOf`: flatness
  equivalence between `frobenius R p` and `ColimitPerfection.of R p (CharP.cast_eq_zero R p)` for
  any commutative ring of prime characteristic `p`.
* `PaperLib.AlgebraicGeometry.Frobenius.isRegularLocalRing_kunz_tfae` and
  `PaperLib.AlgebraicGeometry.Frobenius.isRegularRing_kunz_tfae`: five-way `List.TFAE` Kunz
  regularity characterizations for Noetherian local rings and arbitrary Noetherian rings of prime
  characteristic `p`.
* `PaperLib.AlgebraicGeometry.Frobenius.flat_fromPerfection_iff`,
  `PaperLib.AlgebraicGeometry.Frobenius.flat_iterateFrobenius_iff`,
  `PaperLib.AlgebraicGeometry.Frobenius.flat_frobenius_iff`, and
  `PaperLib.AlgebraicGeometry.Frobenius.isRegular_kunz_tfae`: Zariski-local flatness
  characterizations and five-way `List.TFAE` scheme-theoretic Kunz regularity criterion for
  locally Noetherian schemes `X` in which `p` vanishes.
* `PaperLib.AlgebraicGeometry.Frobenius.exists_regular_flat_frobenius_and_not_flat_frobenius`:
  positive and negative non-vacuity and sharpness witnesses on `𝔸¹_{𝔽_p}` and
  `Spec (𝔽_p[ε] / (ε²))`.

## References

* E. Kunz, *Characterizations of regular local rings of characteristic p*, Amer. J. Math. **91**
  (1969), 772–784.
* J. Herzog, *Ringe der Charakteristik p und Frobeniusfunktoren*, Math. Z. **140** (1974).
* [W. Bruns and J. Herzog, *Cohen-Macaulay rings*][brunsHerzog1998] (1998), Revised ed.,
  Cambridge Studies in Advanced Mathematics 39, Section 8.2, ISBN 0-521-56674-6,
  doi:10.1017/CBO9780511608681.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Section 19, ISBN 9781139171762, doi:10.1017/CBO9781139171762.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley, Ch. 10, MR242802.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der mathematischen Wissenschaften 166, ISBN
  978-3-540-05113-8.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 0EC0.

## Tags

Kunz theorem, regular local ring, regular scheme, Frobenius endomorphism, flatness,
Koszul complex, perfection
-/

public section

open CategoryTheory TensorProduct IsLocalRing Ideal AlgebraicGeometry Polynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Frobenius

universe u

noncomputable section

/-! ### Herzog–Artin–Rees Koszul acyclicity and free-complex boundary vanishing -/

section HerzogKoszul

/-- **Annihilation of Koszul cycles by the image ideal.** For any linear functional `φ : M →ₗ[R] R`
and any degree `j : ℕ`, multiplying a Koszul cycle in `ker(koszulDifferential φ j)` by an element
of `LinearMap.range φ` lands in `LinearMap.range (koszulDifferential φ (j + 1))`. -/
theorem smul_ker_koszulDifferential_le_range {R : Type u} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] (φ : Module.Dual R M) (j : ℕ) :
    LinearMap.range φ • LinearMap.ker (koszulDifferential φ j) ≤
      LinearMap.range (koszulDifferential φ (j + 1)) := by
  rw [Submodule.smul_le]
  rintro a ⟨m, rfl⟩ z hz
  have h := LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add φ m j) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero, zero_add,
    LinearMap.smul_apply, LinearMap.id_apply] at h
  exact ⟨ExteriorAlgebra.wedgeLeft m (j + 1) z, h⟩

/-- **Artin–Rees controlled lifting of Koszul cycles.** Over a Noetherian ring `R`, for a linear
functional `φ : M →ₗ[R] R` on a finite `R`-module `M` with `I ≤ LinearMap.range φ`, for every
degree `j : ℕ` there exists a uniform shift `k : ℕ` such that for all `m : ℕ`, every cycle
`z ∈ ker(koszulDifferential φ j)` lying in `I ^ (m + 1 + k) • ⊤` lifts to an element
`w ∈ I ^ m • ⊤` satisfying `koszulDifferential φ (j + 1) w = z`. -/
theorem exists_koszul_artin_rees_shift {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (φ : Module.Dual R M) (I : Ideal R) (hI : I ≤ LinearMap.range φ) (j : ℕ) :
    ∃ k : ℕ, ∀ (m : ℕ) (z : ⋀[R]^(j + 1) M),
      koszulDifferential φ j z = 0 →
        z ∈ (I ^ (m + 1 + k) • ⊤ : Submodule R (⋀[R]^(j + 1) M)) →
          ∃ w ∈ (I ^ m • ⊤ : Submodule R (⋀[R]^(j + 2) M)),
            koszulDifferential φ (j + 1) w = z := by
  let K := LinearMap.ker (koszulDifferential φ j)
  let B := LinearMap.range (koszulDifferential φ (j + 1))
  obtain ⟨k₁, hk₁⟩ := I.exists_pow_inf_eq_pow_smul K
  obtain ⟨k₂, hk₂⟩ := ArtinRees.exists_controlled_lift I B
  refine ⟨k₁ + k₂, fun m z hz₁ hz₂ ↦ ?_⟩
  have hmem₁ : z ∈ I ^ (m + k₂ + 1 + k₁) • ⊤ ⊓ K := by
    refine ⟨?_, LinearMap.mem_ker.2 hz₁⟩
    have hexp : m + k₂ + 1 + k₁ = m + 1 + (k₁ + k₂) := by omega
    rwa [hexp]
  rw [hk₁ (m + k₂ + 1 + k₁) (by omega), Nat.add_sub_cancel] at hmem₁
  have hmem₂ : z ∈ I ^ (m + k₂ + 1) • K :=
    (Submodule.smul_mono le_rfl inf_le_right) hmem₁
  have hmem₃ : z ∈ I ^ (m + k₂) • B := by
    rw [pow_succ, mul_smul] at hmem₂
    refine Submodule.smul_mono le_rfl ?_ hmem₂
    exact (Submodule.smul_mono hI le_rfl).trans (smul_ker_koszulDifferential_le_range φ j)
  have hmem₄ : z ∈ (I ^ (m + k₂) • ⊤ : Submodule R (⋀[R]^(j + 1) M)) :=
    Submodule.smul_mono le_rfl le_top hmem₃
  have hzB : z ∈ B := Submodule.smul_le_right hmem₃
  obtain ⟨w, hw, hwz⟩ := hk₂ (koszulDifferential φ (j + 1)).rangeRestrict
    (koszulDifferential φ (j + 1)).surjective_rangeRestrict m ⟨z, hzB⟩ hmem₄
  exact ⟨w, hw, congrArg Subtype.val hwz⟩

private def dVert {R : Type u} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    {a b : ℕ} (g : (Fin a → R) →ₗ[R] (Fin b → R)) :
    (Fin a → N) →ₗ[R] (Fin b → N) :=
  (TensorProduct.piScalarRight R R N (Fin b)).toLinearMap ∘ₗ
    g.lTensor N ∘ₗ
    (TensorProduct.piScalarRight R R N (Fin a)).symm.toLinearMap

private theorem dVert_apply {R : Type u} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    {a b : ℕ} (g : (Fin a → R) →ₗ[R] (Fin b → R)) (u : Fin a → N) (i : Fin b) :
    dVert g u i = ∑ l : Fin a, g (Pi.single l 1) i • u l := by
  have hu : u = ∑ l : Fin a, LinearMap.single R (fun _ ↦ N) l (u l) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [dVert]

private theorem dVert_self {R : Type u} [CommRing R] {a b : ℕ}
    (g : (Fin a → R) →ₗ[R] (Fin b → R)) (u : Fin a → R) :
    dVert g u = g u := by
  have hu : u = ∑ l : Fin a, u l • Pi.single l (1 : R) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  rw [dVert_apply]
  conv_rhs => rw [hu, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

private theorem dVert_comp_left {R : Type u} [CommRing R] {N₁ N₂ : Type*}
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (h : N₁ →ₗ[R] N₂) {a b : ℕ} (g : (Fin a → R) →ₗ[R] (Fin b → R)) (u : Fin a → N₁) :
    h ∘ dVert g u = dVert g (h ∘ u) := by
  ext i
  simp [dVert_apply, map_sum, map_smul]

private theorem dVert_comp {R : Type u} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    {a b c : ℕ} (g₁ : (Fin b → R) →ₗ[R] (Fin c → R)) (g₂ : (Fin a → R) →ₗ[R] (Fin b → R))
    (u : Fin a → N) :
    dVert g₁ (dVert g₂ u) = dVert (g₁ ∘ₗ g₂) u := by
  let e (m : ℕ) := TensorProduct.piScalarRight R R N (Fin m)
  change e c ((g₁.lTensor N) ((e b).symm (e b ((g₂.lTensor N) ((e a).symm u))))) =
    e c (((g₁ ∘ₗ g₂).lTensor N) ((e a).symm u))
  rw [LinearEquiv.symm_apply_apply, LinearMap.lTensor_comp, LinearMap.comp_apply]

private theorem exact_dVert {R : Type u} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Flat R N] {a b c : ℕ} (g₁ : (Fin a → R) →ₗ[R] (Fin b → R))
    (g₂ : (Fin b → R) →ₗ[R] (Fin c → R)) (hex : Function.Exact g₁ g₂) :
    Function.Exact (dVert (N := N) g₁) (dVert (N := N) g₂) := by
  let e (m : ℕ) := TensorProduct.piScalarRight R R N (Fin m)
  have hfg : Function.Exact (g₁.lTensor N) (g₂.lTensor N) :=
    Module.Flat.lTensor_exact N hex
  intro v
  rw [Set.mem_range]
  refine ⟨fun hv ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hv' : g₂.lTensor N ((e b).symm v) = 0 :=
      (e c).injective (by simpa [dVert, e] using hv)
    obtain ⟨t, ht⟩ := (hfg ((e b).symm v)).1 hv'
    refine ⟨e a t, ?_⟩
    change e b (g₁.lTensor N ((e a).symm (e a t))) = v
    rw [LinearEquiv.symm_apply_apply, ht, LinearEquiv.apply_symm_apply]
  · subst hu
    change e c (g₂.lTensor N ((e b).symm (e b (g₁.lTensor N ((e a).symm u))))) = 0
    rw [LinearEquiv.symm_apply_apply, (hfg _).2 ⟨_, rfl⟩, map_zero]

private theorem pi_mem_smul_top_iff {R : Type u} [CommRing R] {N : Type*}
    [AddCommGroup N] [Module R N] (I : Ideal R) {a : ℕ} (u : Fin a → N) :
    (∀ i, u i ∈ (I • ⊤ : Submodule R N)) ↔ u ∈ (I • ⊤ : Submodule R (Fin a → N)) := by
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have hu : u = ∑ i : Fin a, LinearMap.single R (fun _ ↦ N) i (u i) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hu]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let f : N →ₗ[R] (Fin a → N) := LinearMap.single R (fun _ ↦ N) i
    have hf : f (u i) ∈ (I • ⊤ : Submodule R N).map f := Submodule.mem_map_of_mem (h i)
    rw [Submodule.map_smul''] at hf
    exact Submodule.smul_mono le_rfl le_top hf
  · let proj : (Fin a → N) →ₗ[R] N := LinearMap.proj i
    have hp : proj u ∈ (I • ⊤ : Submodule R (Fin a → N)).map proj := Submodule.mem_map_of_mem h
    rw [Submodule.map_smul''] at hp
    exact Submodule.smul_mono le_rfl le_top hp

private theorem dVert_mem_mul_smul {R : Type u} [CommRing R] {N : Type*}
    [AddCommGroup N] [Module R N] (I J : Ideal R) {a b : ℕ}
    (g : (Fin a → R) →ₗ[R] (Fin b → R))
    (hg : LinearMap.range g ≤ I • ⊤) {u : Fin a → N}
    (hu : ∀ l, u l ∈ (J • ⊤ : Submodule R N)) (i : Fin b) :
    dVert g u i ∈ ((I * J) • ⊤ : Submodule R N) := by
  rw [dVert_apply, mul_smul]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  have hgl : g (Pi.single l 1) ∈ (I • ⊤ : Submodule R (Fin b → R)) :=
    hg (LinearMap.mem_range_self g _)
  have hgli : g (Pi.single l 1) i ∈ I := by
    have hgli' := (pi_mem_smul_top_iff I (g (Pi.single l 1))).2 hgl i
    rwa [Ideal.smul_eq_mul, Ideal.mul_top] at hgli'
  exact Submodule.smul_mem_smul hgli (hu l)

private theorem herzog_step_induction {R : Type u} [CommRing R] [IsLocalRing R]
    {r' : ℕ} (φ : Module.Dual R (Fin (r' + 1) → R)) (k : ℕ → ℕ)
    (hk : ∀ (j m : ℕ) (z : ⋀[R]^(j + 1) (Fin (r' + 1) → R)),
      koszulDifferential φ j z = 0 →
        z ∈ (maximalIdeal R ^ (m + 1 + k j) • ⊤ : Submodule R (⋀[R]^(j + 1) (Fin (r' + 1) → R))) →
          ∃ w ∈ (maximalIdeal R ^ m • ⊤ : Submodule R (⋀[R]^(j + 2) (Fin (r' + 1) → R))),
            koszulDifferential φ (j + 1) w = z)
    (rk : ℕ → ℕ) (dP : ∀ q : ℕ, (Fin (rk (q + 1)) → R) →ₗ[R] (Fin (rk q) → R))
    (hex : ∀ s : ℕ, s < r' + 1 → Function.Exact (dP (s + 1)) (dP s))
    {M : ℕ} (hM : 1 + ∑ j ∈ Finset.range (r' + 1), (k j + 1) < M)
    (hIm : ∀ q : ℕ, q ≤ r' + 1 → LinearMap.range (dP q) ≤ maximalIdeal R ^ M • ⊤) :
    ∀ (s : ℕ) (_ : s ≤ r') (j : ℕ) (_ : j + s = r') (m : ℕ)
      (u : Fin (rk (s + 1)) → ⋀[R]^(j + 1) (Fin (r' + 1) → R)),
      (∀ i, u i ∈ (maximalIdeal R ^ m • ⊤ : Submodule R (⋀[R]^(j + 1) (Fin (r' + 1) → R)))) →
      (∀ i, koszulDifferential φ j (dVert (dP s) u i) = 0) →
      ∃ v : Fin (rk (s + 2)) → ⋀[R]^(j + 1) (Fin (r' + 1) → R),
        koszulDifferential φ j ∘ u = koszulDifferential φ j ∘ dVert (dP (s + 1)) v := by
  intro s
  induction s with
  | zero =>
    -- Step 1: base case `s = 0` (`j = r'`); `⋀^{r' + 2} R^{r' + 1} = 0` gives `dVert (dP 0) u = 0`.
    intro hs j hjs m u hu hdu
    have hj : j = r' := by omega
    subst hj
    have hsub : Subsingleton (⋀[R]^(j + 2) (Fin (j + 1) → R)) := by
      refine ⟨fun x y ↦ ?_⟩
      rw [exteriorPower.eq_zero_of_finrank_lt (j + 2) (by simp) x,
        exteriorPower.eq_zero_of_finrank_lt (j + 2) (by simp) y]
    have hzero : dVert (dP 0) u = 0 := by
      funext i
      have hi_mem : dVert (dP 0) u i ∈
          ((maximalIdeal R ^ M * maximalIdeal R ^ m) • ⊤ :
            Submodule R (⋀[R]^(j + 1) (Fin (j + 1) → R))) :=
        dVert_mem_mul_smul (maximalIdeal R ^ M) (maximalIdeal R ^ m) (dP 0) (hIm 0 (by omega)) hu i
      rw [← pow_add] at hi_mem
      have hk_le : k j + 1 ≤ ∑ x ∈ Finset.range (j + 1), (k x + 1) :=
        Finset.single_le_sum (f := fun x ↦ k x + 1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.2 (by omega))
      have hi_mem' : dVert (dP 0) u i ∈
          (maximalIdeal R ^ ((M + m - (1 + k j)) + 1 + k j) • ⊤ :
            Submodule R (⋀[R]^(j + 1) (Fin (j + 1) → R))) := by
        have hexp : M + m = M + m - (1 + k j) + 1 + k j := by omega
        rwa [← hexp]
      obtain ⟨w, -, hw⟩ := hk j (M + m - (1 + k j)) (dVert (dP 0) u i) (hdu i) hi_mem'
      rw [← hw, Subsingleton.elim w 0, map_zero, Pi.zero_apply]
    have : Module.Free R (⋀[R]^(j + 1) (Fin (j + 1) → R)) := inferInstance
    obtain ⟨v, hv⟩ := (exact_dVert (N := ⋀[R]^(j + 1) (Fin (j + 1) → R))
      (dP 1) (dP 0) (hex 0 (by omega)) u).1 hzero
    exact ⟨v, by rw [hv]⟩
  | succ s ih =>
    -- Step 2: inductive step `s + 1`: lift `dVert (dP (s + 1)) u` horizontally along `d_{j + 1}`.
    intro hs j hjs m u hu hdu
    have hk_le : k j + 1 ≤ ∑ x ∈ Finset.range (r' + 1), (k x + 1) :=
      Finset.single_le_sum (f := fun x ↦ k x + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    let m' := M + m - (1 + k j)
    have hex_lift : ∀ i : Fin (rk (s + 1)),
        ∃ w ∈ (maximalIdeal R ^ m' • ⊤ : Submodule R (⋀[R]^(j + 2) (Fin (r' + 1) → R))),
          koszulDifferential φ (j + 1) w = dVert (dP (s + 1)) u i := by
      intro i
      have hi_mem : dVert (dP (s + 1)) u i ∈
          ((maximalIdeal R ^ M * maximalIdeal R ^ m) • ⊤ :
            Submodule R (⋀[R]^(j + 1) (Fin (r' + 1) → R))) :=
        dVert_mem_mul_smul (maximalIdeal R ^ M) (maximalIdeal R ^ m)
          (dP (s + 1)) (hIm (s + 1) (by omega)) hu i
      rw [← pow_add] at hi_mem
      have hi_mem' : dVert (dP (s + 1)) u i ∈
          (maximalIdeal R ^ (m' + 1 + k j) • ⊤ :
            Submodule R (⋀[R]^(j + 1) (Fin (r' + 1) → R))) := by
        have hexp : M + m = m' + 1 + k j := by omega
        rwa [← hexp]
      exact hk j m' (dVert (dP (s + 1)) u i) (hdu i) hi_mem'
    choose u' hu'_mem hu'_eq using hex_lift
    -- Step 3: apply IH to `u'` and pull `u - d_{j + 1} ∘ v'` back along exact `dP (s + 2)`.
    have hdu' : ∀ i : Fin (rk s),
        koszulDifferential φ (j + 1) (dVert (dP s) u' i) = 0 := by
      intro i
      have h1 := congrFun (dVert_comp_left (koszulDifferential φ (j + 1)) (dP s) u') i
      have hfun : ⇑(koszulDifferential φ (j + 1)) ∘ u' = dVert (dP (s + 1)) u := funext hu'_eq
      change (⇑(koszulDifferential φ (j + 1)) ∘ dVert (dP s) u') i = 0
      rw [h1, hfun, dVert_comp]
      have hcomp0 : dP s ∘ₗ dP (s + 1) = 0 :=
        LinearMap.ext fun x ↦ congrFun (hex s (by omega)).comp_eq_zero x
      rw [hcomp0, dVert_apply]
      simp
    obtain ⟨v', hv'⟩ := ih (by omega) (j + 1) (by omega) m' u' hu'_mem hdu'
    have hdiff : dVert (dP (s + 1)) (u - koszulDifferential φ (j + 1) ∘ v') = 0 := by
      rw [map_sub, sub_eq_zero]
      have h1 := (dVert_comp_left (koszulDifferential φ (j + 1)) (dP (s + 1)) v').symm
      rw [h1, ← hv']
      exact (funext hu'_eq).symm
    have : Module.Free R (⋀[R]^(j + 1) (Fin (r' + 1) → R)) := inferInstance
    obtain ⟨v, hv⟩ := (exact_dVert (N := ⋀[R]^(j + 1) (Fin (r' + 1) → R))
      (dP (s + 2)) (dP (s + 1)) (hex (s + 1) (by omega)) _).1 hdiff
    refine ⟨v, ?_⟩
    have hv_eq : u = dVert (dP (s + 2)) v + koszulDifferential φ (j + 1) ∘ v' :=
      eq_add_of_sub_eq hv.symm
    ext i
    rw [Function.comp_apply, Function.comp_apply, hv_eq, Pi.add_apply, map_add,
      Function.comp_apply, koszulDifferential_koszulDifferential, add_zero]

/-- **Herzog's free-complex boundary vanishing lemma.** Let `(R, 𝔪)` be a Noetherian local ring,
let `φ : (Fin r → R) →ₗ[R] R` have image `𝔪`, and let `k : ℕ → ℕ` be Artin–Rees lifting shifts
for the Koszul differentials of `φ`. For any exact sequence of finite free modules
`P_{r+1} → P_r → ⋯ → P_0` whose differentials `dP q` (`0 ≤ q ≤ r`) have images contained in
`𝔪 ^ M • ⊤` with `M > 1 + ∑_{j < r} (k j + 1)`, the top boundary map `dP r` vanishes. -/
theorem herzog_free_complex_boundary_eq_zero {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {r : ℕ} (φ : Module.Dual R (Fin r → R))
    (hφ : LinearMap.range φ = maximalIdeal R) (k : ℕ → ℕ)
    (hk : ∀ (j m : ℕ) (z : ⋀[R]^(j + 1) (Fin r → R)),
      koszulDifferential φ j z = 0 →
        z ∈ (maximalIdeal R ^ (m + 1 + k j) • ⊤ : Submodule R (⋀[R]^(j + 1) (Fin r → R))) →
          ∃ w ∈ (maximalIdeal R ^ m • ⊤ : Submodule R (⋀[R]^(j + 2) (Fin r → R))),
            koszulDifferential φ (j + 1) w = z)
    (rk : ℕ → ℕ) (dP : ∀ q : ℕ, (Fin (rk (q + 1)) → R) →ₗ[R] (Fin (rk q) → R))
    (hex : ∀ s : ℕ, s < r → Function.Exact (dP (s + 1)) (dP s))
    {M : ℕ} (hM : 1 + ∑ j ∈ Finset.range r, (k j + 1) < M)
    (hIm : ∀ q : ℕ, q ≤ r → LinearMap.range (dP q) ≤ maximalIdeal R ^ M • ⊤) :
    dP r = 0 := by
  have hjac : maximalIdeal R ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  -- Step 1: degenerate case `r = 0` (`R` is a field, so `𝔪 = ⊥` forces `dP 0 = 0`).
  rcases r with _ | r'
  · have hm_bot : maximalIdeal R = ⊥ := by
      rw [← hφ]
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        rw [Subsingleton.elim v 0, map_zero, Submodule.mem_bot]
      · rintro rfl
        exact ⟨0, map_zero φ⟩
    have hrng : LinearMap.range (dP 0) ≤ ⊥ := by
      refine (hIm 0 le_rfl).trans ?_
      rw [hm_bot, Ideal.bot_pow (by omega), Submodule.bot_smul]
    exact LinearMap.range_eq_bot.1 (le_bot_iff.1 hrng)
  -- Step 2: for `r = r' + 1`, lift `dP (r' + 1) y` along `ψ0 : ⋀^1 R^r → 𝔪` into `𝔪 ^ (M - 1) • ⊤`.
  have hclaim := herzog_step_induction φ k hk rk dP hex hM hIm
  have hsub : LinearMap.range (dP (r' + 1)) ≤ maximalIdeal R • LinearMap.range (dP (r' + 1)) := by
    rintro _ ⟨y, rfl⟩
    have hyM : dP (r' + 1) y ∈ (maximalIdeal R ^ M • ⊤ : Submodule R (Fin (rk (r' + 1)) → R)) :=
      hIm (r' + 1) le_rfl (LinearMap.mem_range_self _ y)
    have hMpos : 1 ≤ M := by omega
    have hMne : M ≠ 0 := by omega
    let e0 := exteriorPower.zeroEquiv R (Fin (r' + 1) → R)
    let e1 := exteriorPower.oneEquiv R (Fin (r' + 1) → R)
    let ψ0 : ⋀[R]^1 (Fin (r' + 1) → R) →ₗ[R] R := e0.toLinearMap ∘ₗ koszulDifferential φ 0
    have hψ0_eq : ψ0 = φ ∘ₗ e1.toLinearMap := zeroEquiv_comp_koszulDifferential_zero φ
    have hsurj_ψ0 : LinearMap.range ψ0 = maximalIdeal R := by
      rw [hψ0_eq, LinearMap.range_comp_of_range_eq_top _ e1.range, hφ]
    have hlift0 : ∀ i : Fin (rk (r' + 1)),
        ∃ z ∈ (maximalIdeal R ^ (M - 1) • ⊤ : Submodule R (⋀[R]^1 (Fin (r' + 1) → R))),
          ψ0 z = dP (r' + 1) y i := by
      intro i
      have hyi : dP (r' + 1) y i ∈ maximalIdeal R ^ M := by
        have h' := (pi_mem_smul_top_iff (maximalIdeal R ^ M) (dP (r' + 1) y)).2 hyM i
        rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h'
      have hyi' : dP (r' + 1) y i ∈ maximalIdeal R ^ (M - 1) • maximalIdeal R := by
        rw [Ideal.smul_eq_mul, ← pow_succ, Nat.sub_add_cancel hMpos]
        exact hyi
      let g0 : ⋀[R]^1 (Fin (r' + 1) → R) →ₗ[R] maximalIdeal R :=
        ψ0.codRestrict (maximalIdeal R) fun x ↦ hsurj_ψ0 ▸ LinearMap.mem_range_self _ x
      have hg0_surj : Function.Surjective g0 := fun ⟨a, ha⟩ ↦ by
        rw [← hsurj_ψ0] at ha
        obtain ⟨z, rfl⟩ := ha
        exact ⟨z, rfl⟩
      have hmap : (maximalIdeal R ^ (M - 1) • ⊤ : Submodule R (⋀[R]^1 (Fin (r' + 1) → R))).map g0 =
          (maximalIdeal R ^ (M - 1) • ⊤ : Submodule R (maximalIdeal R)) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hg0_surj]
      have htop : (⟨dP (r' + 1) y i, Ideal.pow_le_self hMne hyi⟩ : maximalIdeal R) ∈
          (maximalIdeal R ^ (M - 1) • ⊤ : Submodule R (maximalIdeal R)) :=
        (Submodule.mem_smul_top_iff (maximalIdeal R ^ (M - 1)) (maximalIdeal R) _).2 hyi'
      rw [← hmap] at htop
      obtain ⟨z, hz, hgz⟩ := Submodule.mem_map.1 htop
      exact ⟨z, hz, congrArg Subtype.val hgz⟩
    choose u hu_mem hu_eq using hlift0
    -- Step 3: apply `herzog_step_induction` and descend to `im(dP (r' + 1)) ≤ 𝔪 • im(dP (r' + 1))`.
    have hdu : ∀ i : Fin (rk r'), koszulDifferential φ 0 (dVert (dP r') u i) = 0 := by
      intro i
      apply e0.injective
      rw [map_zero]
      have h1 := congrFun (dVert_comp_left ψ0 (dP r') u) i
      have hfun : ⇑ψ0 ∘ u = dP (r' + 1) y := funext hu_eq
      change (⇑ψ0 ∘ dVert (dP r') u) i = 0
      rw [h1, hfun, dVert_self]
      exact congrFun (congrFun (hex r' (by omega)).comp_eq_zero y) i
    obtain ⟨v, hv⟩ := hclaim r' le_rfl 0 (zero_add r') (M - 1) u hu_mem hdu
    let w : Fin (rk (r' + 2)) → R := ψ0 ∘ v
    have hw_mem : w ∈ (maximalIdeal R • ⊤ : Submodule R (Fin (rk (r' + 2)) → R)) := by
      refine (pi_mem_smul_top_iff (maximalIdeal R) w).1 fun l ↦ ?_
      rw [Ideal.smul_eq_mul, Ideal.mul_top, ← hsurj_ψ0]
      exact LinearMap.mem_range_self ψ0 (v l)
    have hmap_w : dP (r' + 1) w = dP (r' + 1) y := by
      rw [← dVert_self (dP (r' + 1)) w]
      have h1 := (dVert_comp_left ψ0 (dP (r' + 1)) v).symm
      change dVert (dP (r' + 1)) (⇑ψ0 ∘ v) = dP (r' + 1) y
      rw [h1]
      ext i
      rw [← hu_eq i]
      exact (congrArg e0 (congrFun hv i)).symm
    rw [← hmap_w]
    have hmap_smul : (maximalIdeal R • ⊤ : Submodule R (Fin (rk (r' + 2)) → R)).map (dP (r' + 1)) =
        maximalIdeal R • LinearMap.range (dP (r' + 1)) := by
      rw [Submodule.map_smul'', Submodule.map_top]
    rw [← hmap_smul]
    exact Submodule.mem_map_of_mem hw_mem
  -- Step 4: conclude `dP (r' + 1) = 0` by Nakayama's lemma.
  have hrng_bot : LinearMap.range (dP (r' + 1)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) (LinearMap.range (dP (r' + 1)))
      (IsNoetherian.noetherian _) hsub hjac
  exact LinearMap.range_eq_bot.1 hrng_bot

end HerzogKoszul

/-! ### Minimal syzygy base-change and Kunz's theorem for rings -/

section RingKunz

@[ext]
private structure ScalarTarget (R : Type u) where
  val : R

private def scalarTargetEquiv (R : Type u) : ScalarTarget R ≃ R where
  toFun a := a.val
  invFun r := ⟨r⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instCommRingScalarTarget {R : Type u} [CommRing R] :
    CommRing (ScalarTarget R) :=
  (scalarTargetEquiv R).commRing

private def toScalarTargetRingEquiv (R : Type u) [CommRing R] : R ≃+* ScalarTarget R :=
  { (scalarTargetEquiv R).symm with
    map_mul' _ _ := rfl
    map_add' _ _ := rfl }

private def mapPiLinear {R : Type u} [CommRing R] (ψ : R →+* R) {a b : ℕ}
    (g : (Fin a → R) →ₗ[R] (Fin b → R)) :
    (Fin a → R) →ₗ[R] (Fin b → R) where
  toFun u i := ∑ l : Fin a, ψ (g (Pi.single l 1) i) * u l
  map_add' u v := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

private theorem exact_mapPiLinear {R : Type u} [CommRing R] {ψ : R →+* R} (hψ : ψ.Flat)
    {a b c : ℕ} (g₁ : (Fin a → R) →ₗ[R] (Fin b → R))
    (g₂ : (Fin b → R) →ₗ[R] (Fin c → R)) (hex : Function.Exact g₁ g₂) :
    Function.Exact (mapPiLinear ψ g₁) (mapPiLinear ψ g₂) := by
  let ψ' : R →+* ScalarTarget R := (toScalarTargetRingEquiv R).toRingHom.comp ψ
  have hψ' : ψ'.Flat :=
    hψ.comp (RingHom.Flat.of_bijective (toScalarTargetRingEquiv R).bijective)
  algebraize [ψ']
  have hexS : Function.Exact (dVert (N := ScalarTarget R) g₁) (dVert (N := ScalarTarget R) g₂) :=
    exact_dVert g₁ g₂ hex
  have h_apply {m n : ℕ} (g : (Fin m → R) →ₗ[R] (Fin n → R))
      (u : Fin m → R) (i : Fin n) :
      (dVert (N := ScalarTarget R) g (fun l ↦ ⟨u l⟩) i).val = mapPiLinear ψ g u i := by
    rw [dVert_apply]
    change ((toScalarTargetRingEquiv R).symm
      (∑ l : Fin m, g (Pi.single l 1) i • (⟨u l⟩ : ScalarTarget R))) = mapPiLinear ψ g u i
    rw [map_sum, mapPiLinear]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rfl
  intro v
  rw [Set.mem_range]
  refine ⟨fun hv ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hvS : dVert (N := ScalarTarget R) g₂ (fun i ↦ ⟨v i⟩) = 0 := by
      ext i
      exact (h_apply g₂ v i).trans (congrFun hv i)
    obtain ⟨uS, huS⟩ := (hexS (fun i ↦ ⟨v i⟩)).1 hvS
    refine ⟨fun l ↦ (uS l).val, ?_⟩
    ext i
    exact (h_apply g₁ (fun l ↦ (uS l).val) i).symm.trans
      (congrArg ScalarTarget.val (congrFun huS i))
  · subst hu
    ext i
    rw [← h_apply g₂ (mapPiLinear ψ g₁ u) i]
    have h1 : (fun k : Fin b ↦ (⟨mapPiLinear ψ g₁ u k⟩ : ScalarTarget R)) =
        dVert (N := ScalarTarget R) g₁ (fun l ↦ ⟨u l⟩) := by
      ext k
      exact (h_apply g₁ u k).symm
    rw [h1, (hexS _).2 ⟨_, rfl⟩]
    rfl

section Syzygy

private structure MinFreeStep (R : Type u) [CommRing R] [IsLocalRing R]
    (K : Type u) [AddCommGroup K] [Module R K] [Module.Finite R K] where
  rk : ℕ
  f : (Fin rk → R) →ₗ[R] K
  surj : Function.Surjective f
  ker_le : LinearMap.ker f ≤ maximalIdeal R • ⊤

private def mkMinFreeStep (R : Type u) [CommRing R] [IsLocalRing R]
    (K : Type u) [AddCommGroup K] [Module R K] [Module.Finite R K] : MinFreeStep R K :=
  let h := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul R K
  ⟨_, h.choose, h.choose_spec.1, h.choose_spec.2⟩

private structure SyzygyAt (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] where
  M : Type u
  addCommGroup : AddCommGroup M
  module : Module R M
  finite : Module.Finite R M

attribute [local instance] SyzygyAt.addCommGroup SyzygyAt.module SyzygyAt.finite

private def syzygySeq (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ℕ → SyzygyAt R
  | 0 => ⟨R ⧸ maximalIdeal R, inferInstance, inferInstance, inferInstance⟩
  | q + 1 =>
    let S := syzygySeq R q
    let step := mkMinFreeStep R S.M
    ⟨LinearMap.ker step.f, inferInstance, inferInstance, inferInstance⟩

private def syzygyRk (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (q : ℕ) : ℕ :=
  (mkMinFreeStep R (syzygySeq R q).M).rk

private def syzygyDiff (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (q : ℕ) : (Fin (syzygyRk R (q + 1)) → R) →ₗ[R] (Fin (syzygyRk R q) → R) :=
  (LinearMap.ker (mkMinFreeStep R (syzygySeq R q).M).f).subtype ∘ₗ
    (mkMinFreeStep R (syzygySeq R (q + 1)).M).f

private theorem exact_syzygyDiff (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (s : ℕ) : Function.Exact (syzygyDiff R (s + 1)) (syzygyDiff R s) := by
  let step0 := mkMinFreeStep R (syzygySeq R s).M
  let step1 := mkMinFreeStep R (syzygySeq R (s + 1)).M
  let step2 := mkMinFreeStep R (syzygySeq R (s + 2)).M
  intro x
  rw [Set.mem_range]
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hx' : step1.f x = 0 := (LinearMap.ker step0.f).injective_subtype hx
    obtain ⟨y, hy⟩ := step2.surj ⟨x, LinearMap.mem_ker.2 hx'⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · subst hy
    have hker : step1.f ((LinearMap.ker step1.f).subtype (step2.f y)) = 0 :=
      (step2.f y).2
    exact congrArg (LinearMap.ker step0.f).subtype hker

private theorem range_syzygyDiff_le (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (q : ℕ) : LinearMap.range (syzygyDiff R q) ≤ maximalIdeal R • ⊤ := by
  rintro _ ⟨x, rfl⟩
  exact (mkMinFreeStep R (syzygySeq R q).M).ker_le ((mkMinFreeStep R (syzygySeq R (q + 1)).M).f x).2

private theorem hasProjectiveDimensionLE_syzygySeq_of_syzygyDiff_eq_zero
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {r : ℕ} (hr : syzygyDiff R r = 0) :
    ∀ s : ℕ, s ≤ r →
      HasProjectiveDimensionLE (ModuleCat.of R (syzygySeq R (r - s)).M) s := by
  intro s
  induction s with
  | zero =>
    intro _
    rw [Nat.sub_zero]
    let step_r := mkMinFreeStep R (syzygySeq R r).M
    let step_r1 := mkMinFreeStep R (syzygySeq R (r + 1)).M
    have hbij : Function.Bijective step_r.f := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, step_r.surj⟩
      obtain ⟨y, hy⟩ := step_r1.surj ⟨x, LinearMap.mem_ker.2 hx⟩
      have hy0 : syzygyDiff R r y = 0 := LinearMap.congr_fun hr y
      exact (congrArg Subtype.val hy).symm.trans hy0
    let e := LinearEquiv.ofBijective step_r.f hbij
    have : Module.Free R (syzygySeq R r).M := Module.Free.of_equiv e
    have : Module.Projective R (syzygySeq R r).M := Module.Projective.of_free
    have : Projective (ModuleCat.of R (syzygySeq R r).M) :=
      ModuleCat.projective_of_categoryTheory_projective _
    exact projective_iff_hasProjectiveDimensionLT_one.1 inferInstance
  | succ s ih =>
    intro hs
    have h_eq : r - s = r - (s + 1) + 1 := by omega
    have ih' := ih (by omega)
    rw [h_eq] at ih'
    let step := mkMinFreeStep R (syzygySeq R (r - (s + 1))).M
    have hS := step.f.shortExact_shortComplexKer step.surj
    have hfree : Projective (ModuleCat.of R (Fin step.rk → R)) :=
      ModuleCat.projective_of_categoryTheory_projective _
    exact hS.hasProjectiveDimensionLT_X₃ (s + 1) ih'
      (hasProjectiveDimensionLT_of_ge _ 1 (s + 1 + 1) (by omega))

end Syzygy

private theorem flat_iterateFrobenius_mul {R : Type u} [CommRing R] (p : ℕ) [ExpChar R p]
    {n : ℕ} (h : (iterateFrobenius R p n).Flat) (m : ℕ) :
    (iterateFrobenius R p (n * m)).Flat := by
  induction m with
  | zero => simpa using RingHom.Flat.id R
  | succ m ih =>
    rw [Nat.mul_succ, iterateFrobenius_add]
    exact h.comp ih

private theorem flat_of_subsingleton {R S : Type*} [CommRing R] [CommRing S]
    [Subsingleton R] [Subsingleton S] (f : R →+* S) : f.Flat :=
  RingHom.Flat.of_bijective (Function.bijective_of_subsingleton' f)

private theorem subsingleton_colimitPerfection (R : Type*) [CommRing R] [Subsingleton R]
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) :
    Subsingleton (ColimitPerfection R p hR) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨n, x, y, rfl, rfl⟩ := ColimitPerfection.exists_eq_mk₂ a b
  rw [Subsingleton.elim x y]

private theorem powRingHom_pow_apply {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime]
    (hS : (p : S) = 0) (n : ℕ) (x : S) :
    (powRingHom S p hS ^ n) x = x ^ p ^ n := by
  have h1 : ⇑(powRingHom S p hS) = fun y ↦ y ^ p := by
    ext y
    exact powRingHom_apply hS y
  rw [RingHom.coe_pow, h1]
  exact congrFun (pow_iterate p n) x

private theorem powRingHom_pow_eq_iterateFrobenius (S : Type u) [CommRing S] (p : ℕ)
    [hp : Fact p.Prime] [CharP S p] (hS : (p : S) = 0) (n : ℕ) :
    powRingHom S p hS ^ n = iterateFrobenius S p n := by
  have : ExpChar S p := .prime hp.out
  rw [powRingHom_eq_frobenius hS, iterateFrobenius_eq_pow]

/-- **Herzog–Kunz homological converse.** Let `R` be a Noetherian local ring of prime
characteristic `p`. If some positive iterate `iterateFrobenius R p n` (`1 ≤ n`) is flat, then `R`
is a regular local ring. -/
theorem isRegularLocalRing_of_flat_iterateFrobenius {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    {n : ℕ} (hn : 1 ≤ n) (hflat : (iterateFrobenius R p n).Flat) :
    IsRegularLocalRing R := by
  -- Step 1: pick generators of `maximalIdeal R` and Koszul Artin–Rees lifting shifts `k j`.
  have : ExpChar R p := .prime hp.out
  obtain ⟨s, hs⟩ := (maximalIdeal R).fg_of_isNoetherianRing
  let r := s.card
  let eFin : Fin r ≃ s := (Finset.equivFin s).symm
  let x : Fin r → R := fun i ↦ (eFin i).1
  let φ : Module.Dual R (Fin r → R) := Fintype.linearCombination R x
  have hφ : LinearMap.range φ = maximalIdeal R := by
    rw [Fintype.range_linearCombination]
    have hrange : Set.range x = (s : Set R) := by
      ext a
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eFin i).2,
        fun ha ↦ ⟨eFin.symm ⟨a, ha⟩, by simp [x]⟩⟩
    rw [hrange]
    exact hs
  choose k hk using fun j ↦
    exists_koszul_artin_rees_shift φ (maximalIdeal R) hφ.ge j
  let B := 1 + ∑ j ∈ Finset.range r, (k j + 1)
  -- Step 2: choose `m` with `p ^ (n * m) > B` and base-change the resolution along `F^{nm}`.
  let m := B + 1
  have hm_gt : B < p ^ (n * m) := by
    have h1 : B + 1 ≤ n * m := by
      have : 1 * m ≤ n * m := Nat.mul_le_mul_right m hn
      omega
    have h2 : n * m < p ^ (n * m) := Nat.lt_pow_self hp.out.one_lt
    omega
  let ψ := iterateFrobenius R p (n * m)
  have hψ_flat : ψ.Flat := flat_iterateFrobenius_mul p hflat m
  have hψ_comap : Function.Surjective (PrimeSpectrum.comap ψ) := fun P ↦
    ⟨P, PrimeSpectrum.ext <| Ideal.ext fun a ↦ by
      simp [ψ, iterateFrobenius_def, P.2.pow_mem_iff_mem (p ^ (n * m)) (pow_pos hp.out.pos _)]⟩
  have hψ_inj : Function.Injective ψ :=
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨hψ_flat, hψ_comap⟩).injective
  let dP (q : ℕ) := mapPiLinear ψ (syzygyDiff R q)
  have hex_dP : ∀ s < r, Function.Exact (dP (s + 1)) (dP s) := fun s _ ↦
    exact_mapPiLinear hψ_flat _ _ (exact_syzygyDiff R s)
  have hIm_dP : ∀ q ≤ r, LinearMap.range (dP q) ≤ maximalIdeal R ^ (p ^ (n * m)) • ⊤ := by
    rintro q _ _ ⟨u, rfl⟩
    refine (pi_mem_smul_top_iff (maximalIdeal R ^ (p ^ (n * m))) (dP q u)).1 fun i ↦ ?_
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    change ∑ l : Fin (syzygyRk R (q + 1)), ψ (syzygyDiff R q (Pi.single l 1) i) * u l ∈
      maximalIdeal R ^ (p ^ (n * m))
    refine Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_right _ _ ?_
    have hmem : syzygyDiff R q (Pi.single l 1) ∈
        (maximalIdeal R • ⊤ : Submodule R (Fin (syzygyRk R q) → R)) :=
      range_syzygyDiff_le R q (LinearMap.mem_range_self _ _)
    have hi_mem : syzygyDiff R q (Pi.single l 1) i ∈ maximalIdeal R := by
      have h' := (pi_mem_smul_top_iff (maximalIdeal R) (syzygyDiff R q (Pi.single l 1))).2 hmem i
      rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h'
    change syzygyDiff R q (Pi.single l 1) i ^ p ^ (n * m) ∈ maximalIdeal R ^ (p ^ (n * m))
    exact Ideal.pow_mem_pow hi_mem _
  -- Step 3: Herzog's lemma kills `dP r`; injectivity of `ψ` kills `syzygyDiff R r`.
  have hdP_zero : dP r = 0 :=
    herzog_free_complex_boundary_eq_zero φ hφ k hk (syzygyRk R) dP hex_dP hm_gt hIm_dP
  have hsyz_zero : syzygyDiff R r = 0 := by
    apply LinearMap.ext
    intro y
    ext i
    have hy : y = ∑ l : Fin (syzygyRk R (r + 1)), y l • Pi.single l (1 : R) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum, Finset.sum_apply, LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : dP r (Pi.single l (1 : R)) i = 0 := by rw [hdP_zero]; rfl
    change (∑ l' : Fin (syzygyRk R (r + 1)),
      ψ (syzygyDiff R r (Pi.single l' (1 : R)) i) *
        (Pi.single l (1 : R) : Fin (syzygyRk R (r + 1)) → R) l') = 0 at h0
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h0
    have hentry : syzygyDiff R r (Pi.single l 1) i = 0 :=
      hψ_inj (h0.trans (map_zero ψ).symm)
    rw [hentry, mul_zero]
  have hpd₀ : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ maximalIdeal R)) r := by
    have h := hasProjectiveDimensionLE_syzygySeq_of_syzygyDiff_eq_zero R hsyz_zero r le_rfl
    rwa [Nat.sub_self] at h
  have hpd_shrink : HasProjectiveDimensionLE
      (ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R))) r :=
    hasProjectiveDimensionLT_of_iso
      (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).symm.toModuleIso (r + 1)
  exact IsRegularLocalRing.of_hasProjectiveDimensionLE r

/-- **Flatness equivalence between Frobenius and colimit perfection.** For any commutative ring `R`
of prime characteristic `p`, the Frobenius endomorphism `frobenius R p` is flat if and only if the
canonical map `ColimitPerfection.of R p (CharP.cast_eq_zero R p)` into the colimit perfection is
flat. -/
theorem flat_frobenius_iff_flat_colimitPerfectionOf {R : Type u} [CommRing R] (p : ℕ)
    [hp : Fact p.Prime] [CharP R p] :
    (frobenius R p).Flat ↔ (ColimitPerfection.of R p (CharP.cast_eq_zero R p)).Flat := by
  let hR : (p : R) = 0 := CharP.cast_eq_zero R p
  let ι := ColimitPerfection.of R p hR
  have : ExpChar R p := .prime hp.out
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have : Subsingleton (ColimitPerfection R p hR) := subsingleton_colimitPerfection R p hR
    exact ⟨fun _ ↦ flat_of_subsingleton ι, fun _ ↦ flat_of_subsingleton (frobenius R p)⟩
  have : Nontrivial (ColimitPerfection R p hR) := by
    refine (subsingleton_or_nontrivial _).resolve_left fun _ ↦ ?_
    obtain ⟨k, hk⟩ := ColimitPerfection.of_eq_zero_iff.1 (Subsingleton.elim (ι 1) 0)
    simp at hk
  have : CharP (ColimitPerfection R p hR) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 ColimitPerfection.natCast_eq_zero
  have : ExpChar (ColimitPerfection R p hR) p := .prime hp.out
  have : IsPerfectClosure ι p := ColimitPerfection.isPRadical R p hR
  refine ⟨fun hF ↦ RingHom.Flat.of_isPerfectClosure ι p hF, fun hι ↦ ?_⟩
  have hff : ι.FaithfullyFlat := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2
    ⟨hι, (IsPRadical.isHomeomorph_comap ι p).surjective⟩
  have hcomp : ι.comp (frobenius R p) = (frobenius (ColimitPerfection R p hR) p).comp ι := by
    ext x
    simp [frobenius_def]
  have hflat_comp : (ι.comp (frobenius R p)).Flat := by
    rw [hcomp]
    exact hι.comp (RingHom.Flat.of_bijective PerfectRing.bijective_frobenius)
  exact PaperLib.RingHom.Flat.of_comp_faithfullyFlat hflat_comp hff

/-- **Kunz's regularity theorem for Noetherian local rings (`List.TFAE`).** For a Noetherian local
ring `R` of prime characteristic `p`, the following are equivalent:
1. `R` is a regular local ring;
2. `frobenius R p` is flat;
3. every iterate `iterateFrobenius R p n` (`n : ℕ`) is flat;
4. there exists `n ≥ 1` such that `iterateFrobenius R p n` is flat;
5. `ColimitPerfection.of R p (CharP.cast_eq_zero R p)` is flat. -/
theorem isRegularLocalRing_kunz_tfae {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    List.TFAE
      [IsRegularLocalRing R,
       (frobenius R p).Flat,
       ∀ n : ℕ, (iterateFrobenius R p n).Flat,
       ∃ n : ℕ, 1 ≤ n ∧ (iterateFrobenius R p n).Flat,
       (ColimitPerfection.of R p (CharP.cast_eq_zero R p)).Flat] := by
  have : ExpChar R p := .prime hp.out
  tfae_have 1 → 2 := fun _ ↦ IsRegularLocalRing.flat_frobenius p
  tfae_have 2 → 3 := fun h n ↦ flat_iterateFrobenius p h n
  tfae_have 3 → 4 := fun h ↦ ⟨1, le_rfl, h 1⟩
  tfae_have 4 → 1 := fun ⟨n, hn, hflat⟩ ↦ isRegularLocalRing_of_flat_iterateFrobenius p hn hflat
  tfae_have 2 ↔ 5 := flat_frobenius_iff_flat_colimitPerfectionOf p
  tfae_finish

private theorem flat_iterate_powRingHom_iff_forall_prime {R : Type u} [CommRing R] (p : ℕ)
    [hp : Fact p.Prime] (hR : (p : R) = 0) (n : ℕ) :
    (powRingHom R p hR ^ n).Flat ↔
      ∀ (J : Ideal R) [J.IsPrime],
        (powRingHom (Localization.AtPrime J) p
          (by rw [← map_natCast (algebraMap R _), hR, map_zero]) ^ n).Flat := by
  let ψ := powRingHom R p hR ^ n
  have hψ (x : R) : ψ x = x ^ p ^ n := powRingHom_pow_apply p hR n x
  have hψJ (J : Ideal R) [J.IsPrime] (y : Localization.AtPrime J) :
      (powRingHom (Localization.AtPrime J) p
        (by rw [← map_natCast (algebraMap R _), hR, map_zero]) ^ n) y = y ^ p ^ n :=
    powRingHom_pow_apply p _ n y
  refine ⟨fun h J hJ ↦ ?_, fun h ↦ ?_⟩
  · have hQ : J = J.comap ψ := by
      ext a
      exact (hJ.pow_mem_iff_mem (p ^ n) (pow_pos hp.out.pos n)).symm.trans
        (by simp [Ideal.mem_comap, hψ])
    have hloc : (Localization.localRingHom J J ψ hQ).Flat :=
      RingHom.Flat.localRingHom h J J hQ
    have heq : Localization.localRingHom J J ψ hQ =
        powRingHom (Localization.AtPrime J) p
          (by rw [← map_natCast (algebraMap R _), hR, map_zero]) ^ n := by
      refine IsLocalization.ringHom_ext J.primeCompl (RingHom.ext fun a ↦ ?_)
      rw [RingHom.comp_apply, Localization.localRingHom_to_map, RingHom.comp_apply,
        hψ, hψJ, map_pow]
    rwa [← heq]
  · refine RingHom.Flat.ofLocalizationPrime ψ fun J hJ ↦ ?_
    have hQ : J.comap ψ = J.comap (RingHom.id R) := by
      ext a
      simp [Ideal.mem_comap, hψ, hJ.pow_mem_iff_mem (p ^ n) (pow_pos hp.out.pos n)]
    have hcomp : Localization.localRingHom (J.comap ψ) J ψ rfl =
        (powRingHom (Localization.AtPrime J) p
          (by rw [← map_natCast (algebraMap R _), hR, map_zero]) ^ n).comp
          (Localization.localRingHom (J.comap ψ) J (RingHom.id R) hQ) := by
      refine IsLocalization.ringHom_ext (J.comap ψ).primeCompl (RingHom.ext fun a ↦ ?_)
      rw [RingHom.comp_apply, Localization.localRingHom_to_map, RingHom.comp_apply,
        RingHom.comp_apply, Localization.localRingHom_to_map, RingHom.id_apply, hψ, hψJ, map_pow]
    rw [hcomp]
    exact (RingHom.Flat.localRingHom (RingHom.Flat.id R) J _ hQ).comp (h J)

/-- **Kunz's regularity theorem for Noetherian rings (`List.TFAE`).** For any commutative Noetherian
ring `R` of prime characteristic `p`, the following are equivalent:
1. `R` is a regular ring (`IsRegularRing R`);
2. `frobenius R p` is flat;
3. every iterate `iterateFrobenius R p n` (`n : ℕ`) is flat;
4. there exists `n ≥ 1` such that `iterateFrobenius R p n` is flat;
5. `ColimitPerfection.of R p (CharP.cast_eq_zero R p)` is flat. -/
theorem isRegularRing_kunz_tfae {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [hp : Fact p.Prime] [CharP R p] :
    List.TFAE
      [IsRegularRing R,
       (frobenius R p).Flat,
       ∀ n : ℕ, (iterateFrobenius R p n).Flat,
       ∃ n : ℕ, 1 ≤ n ∧ (iterateFrobenius R p n).Flat,
       (ColimitPerfection.of R p (CharP.cast_eq_zero R p)).Flat] := by
  have : ExpChar R p := .prime hp.out
  tfae_have 1 → 2 := fun _ ↦ IsRegularRing.flat_frobenius p
  tfae_have 2 → 3 := fun h n ↦ flat_iterateFrobenius p h n
  tfae_have 3 → 4 := fun h ↦ ⟨1, le_rfl, h 1⟩
  tfae_have 4 → 1 := by
    rintro ⟨n, hn, hflat⟩
    refine isRegularRing_iff.2 fun J hJ ↦ ?_
    have : CharP (Localization.AtPrime J) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
      rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero, map_zero]
    rw [← powRingHom_pow_eq_iterateFrobenius R p (CharP.cast_eq_zero R p) n,
      flat_iterate_powRingHom_iff_forall_prime p (CharP.cast_eq_zero R p) n] at hflat
    have hflatJ := hflat J
    rw [powRingHom_pow_eq_iterateFrobenius (Localization.AtPrime J) p _ n] at hflatJ
    exact isRegularLocalRing_of_flat_iterateFrobenius p hn hflatJ
  tfae_have 2 ↔ 5 := flat_frobenius_iff_flat_colimitPerfectionOf p
  tfae_finish

end RingKunz

/-! ### Scheme-theoretic Kunz regularity criterion and sharpness witnesses -/

section SchemeKunz

private theorem flat_respectsIso : MorphismProperty.RespectsIso @Flat.{u} := by
  rw [HasRingHomProperty.eq_affineLocally (P := @Flat.{u})]
  exact affineLocally_respectsIso _ RingHom.Flat.respectsIso

/-- The perfection morphism `X.fromPerfection p hX` of a scheme `X` in which `p` vanishes is flat
if and only if the colimit perfection map on `Γ(X, U)` is flat for every affine open `U` of `X`. -/
theorem flat_fromPerfection_iff (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    Flat (X.fromPerfection p hX) ↔
      ∀ U : X.affineOpens,
        (ColimitPerfection.of Γ(X, U.1) p (X.natCast_app_eq_zero hX U.1)).Flat := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := @RingHom.Flat)
  have : MorphismProperty.RespectsIso @Flat.{u} := flat_respectsIso
  have h := X.fromPerfection_iff p hX @Flat.{u}
  change Flat (X.fromPerfection p hX) ↔ _ at h
  rw [h]
  refine forall_congr' fun U ↦ ?_
  exact Flat.SpecMap_iff

/-- The `n`-fold absolute Frobenius `X.iterateFrobenius p hX n` of a scheme `X` in which `p`
vanishes is flat if and only if `(powRingHom Γ(X, U.1) p _ ^ n)` is flat on every affine open `U`
of `X`. -/
theorem flat_iterateFrobenius_iff (X : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    Flat (X.iterateFrobenius p hX n) ↔
      ∀ U : X.affineOpens,
        (powRingHom Γ(X, U.1) p (X.natCast_app_eq_zero hX U.1) ^ n).Flat := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := @RingHom.Flat)
  have : MorphismProperty.RespectsIso @Flat.{u} := flat_respectsIso
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat.{u}) _ (iSup_affineOpens_eq_top X)]
  refine forall_congr' fun U ↦ ?_
  have hpre : X.iterateFrobenius p hX n ⁻¹ᵁ U.1 = U.1 := by
    ext x
    change X.iterateFrobenius p hX n x ∈ U.1 ↔ x ∈ U.1
    rw [X.iterateFrobenius_apply]
  let e : ((X.iterateFrobenius p hX n ⁻¹ᵁ U.1 : X.Opens) : Scheme.{u}) ≅ U.1 :=
    X.isoOfEq hpre
  have hU0 : (p : Γ((U.1 : Scheme.{u}), ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom U.1.ι hX
  have hnat : X.iterateFrobenius p hX n ∣_ U.1 =
      e.hom ≫ (U.1 : Scheme.{u}).iterateFrobenius p hU0 n := by
    apply (cancel_mono U.1.ι).1
    rw [morphismRestrict_ι, Category.assoc,
      Scheme.iterateFrobenius_naturality hU0 hX U.1.ι n, ← Category.assoc, Scheme.isoOfEq_hom_ι]
  change Flat (X.iterateFrobenius p hX n ∣_ U.1) ↔ _
  rw [hnat, MorphismProperty.cancel_left_of_respectsIso @Flat.{u}]
  rcases subsingleton_or_nontrivial Γ(X, U.1) with hsub | hnt
  · refine ⟨fun _ ↦ flat_of_subsingleton _, fun _ ↦ ?_⟩
    have hSpecEmpty : IsEmpty (Spec (.of Γ(X, U.1))) :=
      inferInstanceAs (IsEmpty (PrimeSpectrum Γ(X, U.1)))
    have hEmpty : IsEmpty (U.1 : Scheme.{u}) := Function.isEmpty U.2.isoSpec.hom
    exact Flat.of_stalkMap _ fun x ↦ isEmptyElim x
  · have : CharP Γ(X, U.1) p :=
      (CharP.charP_iff_prime_eq_zero hp.out).2 (X.natCast_app_eq_zero hX U.1)
    have : ExpChar Γ(X, U.1) p := .prime hp.out
    have hSpec : U.2.isoSpec.inv ≫
        (U.1 : Scheme.{u}).iterateFrobenius p hU0 n =
        Spec.map (CommRingCat.ofHom (iterateFrobenius Γ(X, U.1) p n)) ≫
          U.2.isoSpec.inv := by
      rw [Scheme.Spec_map_iterateFrobenius]
      exact (Scheme.iterateFrobenius_naturality _ _ U.2.isoSpec.inv n).symm
    rw [← MorphismProperty.cancel_left_of_respectsIso @Flat.{u} U.2.isoSpec.inv, hSpec,
      MorphismProperty.cancel_right_of_respectsIso @Flat.{u}]
    change Flat (Spec.map (CommRingCat.ofHom (iterateFrobenius Γ(X, U.1) p n))) ↔ _
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom,
      powRingHom_pow_eq_iterateFrobenius Γ(X, U.1) p (X.natCast_app_eq_zero hX U.1) n]

/-- The absolute Frobenius `X.frobenius p hX` of a scheme `X` in which `p` vanishes is flat if and
only if `powRingHom Γ(X, U.1) p _` is flat on every affine open `U` of `X`. -/
theorem flat_frobenius_iff (X : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) :
    Flat (X.frobenius p hX) ↔
      ∀ U : X.affineOpens,
        (powRingHom Γ(X, U.1) p (X.natCast_app_eq_zero hX U.1)).Flat := by
  rw [← X.iterateFrobenius_one hX, flat_iterateFrobenius_iff X p hX 1]
  refine forall_congr' fun U ↦ ?_
  rw [pow_one]

/-- **Scheme-theoretic Kunz regularity criterion (`List.TFAE`).** Let `X` be a locally Noetherian
scheme in which the prime `p` vanishes (`hX : (p : Γ(X, ⊤)) = 0`). The following are equivalent:
1. `X` is a regular scheme (`TauCeti.AlgebraicGeometry.IsRegular X`);
2. the absolute Frobenius morphism `X.frobenius p hX : X ⟶ X` is flat;
3. every iterate `X.iterateFrobenius p hX n : X ⟶ X` (`n : ℕ`) is flat;
4. there exists `n ≥ 1` such that `X.iterateFrobenius p hX n` is flat;
5. the perfection morphism `X.fromPerfection p hX : X.perfection p hX ⟶ X` is flat. -/
theorem isRegular_kunz_tfae (X : Scheme.{u}) [IsLocallyNoetherian X] (p : ℕ) [hp : Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) :
    List.TFAE
      [IsRegular X,
       Flat (X.frobenius p hX),
       ∀ n : ℕ, Flat (X.iterateFrobenius p hX n),
       ∃ n : ℕ, 1 ≤ n ∧ Flat (X.iterateFrobenius p hX n),
       Flat (X.fromPerfection p hX)] := by
  tfae_have 1 → 2 := by
    intro hreg
    rw [flat_frobenius_iff X p hX]
    intro U
    rcases subsingleton_or_nontrivial Γ(X, U.1) with hsub | hnt
    · exact flat_of_subsingleton _
    · have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
      have hregU : IsRegularRing Γ(X, U.1) := (isRegular_iff_forall_affineOpens.1 hreg) U
      have : CharP Γ(X, U.1) p :=
        (CharP.charP_iff_prime_eq_zero hp.out).2 (X.natCast_app_eq_zero hX U.1)
      have : ExpChar Γ(X, U.1) p := .prime hp.out
      rw [powRingHom_eq_frobenius (X.natCast_app_eq_zero hX U.1)]
      exact ((isRegularRing_kunz_tfae (R := Γ(X, U.1)) p).out 1 2).mp hregU
  tfae_have 2 → 3 := by
    intro hF n
    induction n with
    | zero =>
      rw [X.iterateFrobenius_zero hX]
      infer_instance
    | succ n ih =>
      rw [X.iterateFrobenius_succ hX n]
      exact Flat.comp _ _
  tfae_have 3 → 4 := fun h ↦ ⟨1, le_rfl, h 1⟩
  tfae_have 4 → 1 := by
    rintro ⟨n, hn, hflat⟩
    rw [flat_iterateFrobenius_iff X p hX n] at hflat
    refine isRegular_iff_forall_affineOpens.2 fun U ↦ ?_
    have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
    rcases subsingleton_or_nontrivial Γ(X, U.1) with hsub | hnt
    · exact isRegularRing_iff.2 fun J hJ ↦ False.elim (hJ.ne_top (Subsingleton.elim J ⊤))
    · have : CharP Γ(X, U.1) p :=
        (CharP.charP_iff_prime_eq_zero hp.out).2 (X.natCast_app_eq_zero hX U.1)
      have : ExpChar Γ(X, U.1) p := .prime hp.out
      have hflatU := hflat U
      rw [powRingHom_pow_eq_iterateFrobenius Γ(X, U.1) p (X.natCast_app_eq_zero hX U.1) n]
        at hflatU
      have h41 := (isRegularRing_kunz_tfae (R := Γ(X, U.1)) p).out 4 1
      exact h41.mp ⟨n, hn, hflatU⟩
  tfae_have 2 ↔ 5 := by
    rw [flat_frobenius_iff X p hX, flat_fromPerfection_iff X p hX]
    refine forall_congr' fun U ↦ ?_
    rcases subsingleton_or_nontrivial Γ(X, U.1) with hsub | hnt
    · have : Subsingleton (ColimitPerfection Γ(X, U.1) p (X.natCast_app_eq_zero hX U.1)) :=
        subsingleton_colimitPerfection Γ(X, U.1) p (X.natCast_app_eq_zero hX U.1)
      exact ⟨fun _ ↦ flat_of_subsingleton _, fun _ ↦ flat_of_subsingleton _⟩
    · have : CharP Γ(X, U.1) p :=
        (CharP.charP_iff_prime_eq_zero hp.out).2 (X.natCast_app_eq_zero hX U.1)
      have : ExpChar Γ(X, U.1) p := .prime hp.out
      rw [powRingHom_eq_frobenius (X.natCast_app_eq_zero hX U.1)]
      exact flat_frobenius_iff_flat_colimitPerfectionOf p
  tfae_finish

end SchemeKunz

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive and negative Kunz witnesses on nonempty locally Noetherian schemes in universe `u`.**
For every prime `p`:
1. On the affine line `X = Spec 𝔽_p[t]` (`𝔸¹_{𝔽_p}`), `X` is nonempty, locally Noetherian, regular,
   and non-perfect (`¬ Scheme.IsPerfect X p`), yet both `X.frobenius p hX` and
   `X.fromPerfection p hX` are flat;
2. On the dual numbers `Y = Spec (𝔽_p[ε] / (ε²))`, `Y` is nonempty and locally Noetherian, and
   neither `Y.frobenius p hY` nor `Y.fromPerfection p hY` is flat (and `¬ IsRegular Y`). -/
theorem exists_regular_flat_frobenius_and_not_flat_frobenius (p : ℕ) [hp : Fact p.Prime] :
    ∃ (X Y : Scheme.{u}) (_ : Nonempty X) (_ : Nonempty Y)
      (_ : IsLocallyNoetherian X) (_ : IsLocallyNoetherian Y)
      (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0),
      IsRegular X ∧ ¬ Scheme.IsPerfect X p ∧
      Flat (X.frobenius p hX) ∧ Flat (X.fromPerfection p hX) ∧
      ¬ IsRegular Y ∧ ¬ Flat (Y.frobenius p hY) ∧ ¬ Flat (Y.fromPerfection p hY) := by
  let k := ULift.{u} (ZMod p)
  have hk_char : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast (ULift.ringEquiv (R := ZMod p)).symm, CharP.cast_eq_zero, map_zero]
  have hkX_reg : IsRegularRing k[X] :=
    IsRegularRing.of_ringEquiv (Polynomial.mapEquiv (ULift.ringEquiv (R := ZMod p)).symm)
  have hZ_noeth : IsNoetherianRing (TrivSqZeroExt (ZMod p) (ZMod p)) :=
    IsNoetherianRing.of_finite (ZMod p) (TrivSqZeroExt (ZMod p) (ZMod p))
  let eD : TrivSqZeroExt (ZMod p) (ZMod p) ≃+* TrivSqZeroExt k k :=
    { toFun := fun x ↦ TrivSqZeroExt.inl ⟨x.fst⟩ + TrivSqZeroExt.inr ⟨x.snd⟩
      invFun := fun y ↦ TrivSqZeroExt.inl y.fst.down + TrivSqZeroExt.inr y.snd.down
      left_inv := fun x ↦ by ext <;> simp
      right_inv := fun y ↦ by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp [mul_comm] <;> rfl
      map_add' := fun x y ↦ by ext <;> simp <;> rfl }
  let X : Scheme.{u} := Spec (.of k[X])
  let Y : Scheme.{u} := Spec (.of (TrivSqZeroExt k k))
  have hX : (p : Γ(X, ⊤)) = 0 := Scheme.natCast_spec_eq_zero (.of k[X])
  have hD_char : CharP (TrivSqZeroExt k k) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
      rw [← map_natCast (TrivSqZeroExt.inlHom k k), CharP.cast_eq_zero, map_zero]
  have hY : (p : Γ(Y, ⊤)) = 0 := Scheme.natCast_spec_eq_zero (.of (TrivSqZeroExt k k))
  have hX_ne : Nonempty X := inferInstanceAs (Nonempty (PrimeSpectrum k[X]))
  have hY_ne : Nonempty Y := inferInstanceAs (Nonempty (PrimeSpectrum (TrivSqZeroExt k k)))
  have hD_noeth : IsNoetherianRing (TrivSqZeroExt k k) := isNoetherianRing_of_ringEquiv _ eD
  have hX_ln : IsLocallyNoetherian X := inferInstance
  have hY_ln : IsLocallyNoetherian Y := isLocallyNoetherian_Spec.2 hD_noeth
  have hX_reg : IsRegular X := inferInstance
  have hX_nperf : ¬ Scheme.IsPerfect X p := Scheme.not_isPerfect_Spec_polynomial (p := p) k
  have hX_frob : Flat (X.frobenius p hX) :=
    ((isRegular_kunz_tfae X p hX).out 1 2).mp hX_reg
  have hX_perf : Flat (X.fromPerfection p hX) :=
    ((isRegular_kunz_tfae X p hX).out 1 5).mp hX_reg
  have hD_not_red : ¬ IsReduced (TrivSqZeroExt k k) := by
    intro hred
    have hsq : (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) ^ 2 = 0 := by
      rw [sq, TrivSqZeroExt.inr_mul_inr]
    have h0 : (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) = 0 :=
      hred.eq_zero _ ⟨2, hsq⟩
    exact one_ne_zero (congrArg TrivSqZeroExt.snd h0)
  have hD_not_flat : ¬ (frobenius (TrivSqZeroExt k k) p).Flat := by
    intro hf
    have : ExpChar (TrivSqZeroExt k k) p := .prime hp.out
    exact hD_not_red (TauCeti.isReduced_of_flat_frobenius p hp.out.one_lt hf)
  have hY_not_frob : ¬ Flat (Y.frobenius p hY) := by
    intro hf
    have hSpec : Y.frobenius p hY =
        Spec.map (CommRingCat.ofHom (frobenius (TrivSqZeroExt k k) p)) := by
      rw [← Y.iterateFrobenius_one hY,
        ← Scheme.Spec_map_iterateFrobenius (TrivSqZeroExt k k) 1,
        iterateFrobenius_one]
    rw [hSpec, Flat.SpecMap_iff] at hf
    exact hD_not_flat hf
  have hY_not_reg : ¬ IsRegular Y :=
    fun hreg ↦ hY_not_frob (((isRegular_kunz_tfae Y p hY).out 1 2).mp hreg)
  have hY_not_perf : ¬ Flat (Y.fromPerfection p hY) :=
    fun hperf ↦ hY_not_frob (((isRegular_kunz_tfae Y p hY).out 2 5).mpr hperf)
  exact ⟨X, Y, hX_ne, hY_ne, hX_ln, hY_ln, hX, hY, hX_reg, hX_nperf, hX_frob, hX_perf,
    hY_not_reg, hY_not_frob, hY_not_perf⟩

end Witnesses

end

end PaperLib.AlgebraicGeometry.Frobenius
