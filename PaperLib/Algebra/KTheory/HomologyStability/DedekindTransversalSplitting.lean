/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction
public import PaperLib.Algebra.KTheory.DedekindHomologyStability

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Ordered Simplicial Chains, Bass Shortening, and Dedekind Transversal Splitting

Following H. Bass (*Publ. Math. IHÉS* **22** (1964), 5–60), R. M. Charney (*Invent. Math.* **56**
(1980), 1–17), and W. van der Kallen (*Invent. Math.* **60** (1980), 269–295), this module provides
under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) the
ordered simplicial chain complex infrastructure, Bass stable range `≤ 2` unimodular shortening, and
the Dedekind transversal splitting lemma:

## Main definitions

* `PaperLib.Algebra.KTheory.HomologyStability.DedekindTransversalSplitting.OrderedSimplicialComplex`
  (`OrderedSimplicialComplex`): ordered semi-simplicial complex with free integer chain groups
  `C_p = X_p →₀ ℤ`, boundary differentials `∂_p`, augmentation `ε`, isomorphism transport `Iso`,
  and degree-`q` augmented exactness `IsAugmentedAcyclic`.

## Main results

* `dedekind_unimodular_shorten` and `dedekind_unimodular_shorten_span`: Bass stable range `≤ 2`
  unimodular row shortening for arbitrary length `n + 1 ≥ 3` over any Dedekind domain `R`.
* `exists_split_ortho_of_isDedekindDomain`: transversal split-frame existence over any Dedekind
  domain `R`, producing a biorthogonal pair `(u, φ)` orthogonal to `a` given vectors and `b` given
  covectors whenever `a + b + 2 ≤ N`.

## References

* H. Bass, *K-theory and stable algebra*, Publ. Math. IHÉS **22** (1964), 5–60.
* R. M. Charney, *Homology stability for $\mathrm{GL}_n$ of a Dedekind domain*, Invent. Math. **56**
  (1980), 1–17.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
-/

public noncomputable section

open IsDedekindDomain Matrix
open PaperLib.Algebra.KTheory.HomologyStability (hasStableRange_two_of_isDedekindDomain)
open PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction (bass_stable_two)
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.HomologyStability.DedekindTransversalSplitting

universe u

/-! ### 1. Ordered Simplicial Complexes and Augmented Integer Chain Exactness -/

/-- Ordered simplicial complex (semi-simplicial set) given by `p`-simplices and face maps
satisfying `dᵢ ∘ d_{j+1} = dⱼ ∘ dᵢ` for `i ≤ j` (`\label{def:hs-dts-complex}`). -/
structure OrderedSimplicialComplex where
  /-- Type of `p`-simplices. -/
  simplex : ℕ → Type u
  /-- Simplicial face map `dᵢ : X_{p+1} → X_p` deleting vertex `i`. -/
  face : ∀ {p : ℕ}, Fin (p + 2) → simplex (p + 1) → simplex p
  /-- Simplicial identity `dᵢ ∘ d_{j+1} = dⱼ ∘ dᵢ` for `i ≤ j`. -/
  face_comp_succ : ∀ {p : ℕ} {i j : Fin (p + 2)}, i ≤ j → ∀ σ : simplex (p + 2),
    face i (face j.succ σ) = face j (face i.castSucc σ)

namespace OrderedSimplicialComplex

/-- Free integer `p`-chain group `C_p(X; ℤ) = X_p →₀ ℤ` (`\label{def:hs-dts-complex}`). -/
abbrev chain (X : OrderedSimplicialComplex.{u}) (p : ℕ) : Type u :=
  X.simplex p →₀ ℤ

/-- Simplicial boundary differential `∂_p : C_{p+1}(X; ℤ) →ₗ[ℤ] C_p(X; ℤ)`
(`\label{def:hs-dts-complex}`). -/
def boundary (X : OrderedSimplicialComplex.{u}) (p : ℕ) : X.chain (p + 1) →ₗ[ℤ] X.chain p :=
  Finsupp.lsum ℤ fun σ ↦ ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lsingle (X.face i σ)

/-- Evaluation of `boundary` on a single generator (`\label{def:hs-dts-complex}`). -/
@[scoped simp]
theorem boundary_single (X : OrderedSimplicialComplex.{u}) (p : ℕ) (σ : X.simplex (p + 1))
    (c : ℤ) :
    X.boundary p (Finsupp.single σ c) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (X.face i σ) c := by
  simp [boundary]

/-- Augmentation `ε : C_0(X; ℤ) →ₗ[ℤ] ℤ` summing vertex coefficients
(`\label{def:hs-dts-complex}`). -/
def augment (X : OrderedSimplicialComplex.{u}) : X.chain 0 →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (R := ℤ) fun _ ↦ LinearMap.id

/-- Evaluation of `augment` on a single generator (`\label{def:hs-dts-complex}`). -/
@[scoped simp]
theorem augment_single (X : OrderedSimplicialComplex.{u}) (σ : X.simplex 0) (c : ℤ) :
    X.augment (Finsupp.single σ c) = c := by
  simp [augment]

/-- Augmentation annihilates `∂_0`: `ε ∘ ∂_0 = 0` (`\label{thm:hs-dts-chain}`). -/
@[scoped simp]
theorem augment_comp_boundary (X : OrderedSimplicialComplex.{u}) :
    X.augment.comp (X.boundary 0) = 0 := by
  refine Finsupp.lhom_ext fun σ c ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, boundary_single, Fin.sum_univ_two, map_add,
    LinearMap.map_smul, LinearMap.map_smul]
  simp

/-- Simplicial chain-complex identity `∂_p ∘ ∂_{p+1} = 0` (`\label{thm:hs-dts-chain}`). -/
@[scoped simp]
theorem boundary_comp_boundary (X : OrderedSimplicialComplex.{u}) (p : ℕ) :
    (X.boundary p).comp (X.boundary (p + 1)) = 0 := by
  refine Finsupp.lhom_ext fun σ c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, boundary_single, map_sum,
    LinearMap.map_smul, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
  let term : Fin (p + 3) × Fin (p + 2) → X.chain p := fun q ↦
    ((-1 : ℤ) ^ (q.1 : ℕ) * (-1 : ℤ) ^ (q.2 : ℕ)) •
      Finsupp.single (X.face q.2 (X.face q.1 σ)) c
  change ∑ q ∈ (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))), term q = 0
  let invMap : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2) := fun q ↦
    if hq : (q.1 : ℕ) ≤ (q.2 : ℕ) then (q.2.succ, ⟨q.1, by omega⟩)
    else (q.2.castSucc, ⟨q.1 - 1, by omega⟩)
  refine Finset.sum_involution (fun q _ ↦ invMap q) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
  · intro q _
    by_cases hq : (q.1 : ℕ) ≤ (q.2 : ℕ)
    · simp only [invMap, hq, ↓reduceDIte]
      let i' : Fin (p + 2) := ⟨q.1, by omega⟩
      change term q + ((-1 : ℤ) ^ ((q.2 : ℕ) + 1) * (-1 : ℤ) ^ (i' : ℕ)) •
        Finsupp.single (X.face i' (X.face q.2.succ σ)) c = 0
      rw [X.face_comp_succ (hq : i' ≤ q.2) σ, show i'.castSucc = q.1 from Fin.ext rfl]
      dsimp only [term]
      rw [← add_smul, pow_succ]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
    · simp only [invMap, hq, ↓reduceDIte]
      let j' : Fin (p + 2) := ⟨q.1 - 1, by omega⟩
      have hj' : q.2 ≤ j' := Nat.le_sub_one_of_lt (Nat.lt_of_not_le hq)
      have hsucc : j'.succ = q.1 := Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ (q.1 : ℕ)))
      change term q + ((-1 : ℤ) ^ (q.2 : ℕ) * (-1 : ℤ) ^ (j' : ℕ)) •
        Finsupp.single (X.face j' (X.face q.2.castSucc σ)) c = 0
      rw [← X.face_comp_succ hj' σ, hsucc]
      dsimp only [term]
      rw [← add_smul, show (q.1 : ℕ) = (j' : ℕ) + 1 from
        (Nat.sub_add_cancel (by omega : 1 ≤ (q.1 : ℕ))).symm, pow_succ]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
  · intro q _ _ hfix
    have h1 := congrArg (fun r : Fin (p + 3) × Fin (p + 2) ↦ (r.1 : ℕ)) hfix
    by_cases hq : (q.1 : ℕ) ≤ (q.2 : ℕ)
    · simp only [invMap, hq, ↓reduceDIte, Fin.val_succ] at h1
      omega
    · simp only [invMap, hq, ↓reduceDIte, Fin.val_castSucc] at h1
      omega
  · intro q _
    by_cases hq : (q.1 : ℕ) ≤ (q.2 : ℕ)
    · simp only [invMap, hq, ↓reduceDIte, Fin.val_succ,
        show ¬ (q.2 : ℕ) + 1 ≤ (q.1 : ℕ) by omega]
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · simp only [invMap, hq, ↓reduceDIte, Fin.val_castSucc,
        show (q.2 : ℕ) ≤ (q.1 : ℕ) - 1 by omega]
      exact Prod.ext (Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ (q.1 : ℕ)))) (Fin.ext rfl)

/-- Exactness (acyclicity) of the augmented integer chain complex of `X` in degree `q`:
`ker(ε) = range(∂_0)` for `q = 0` and `ker(∂_p) = range(∂_{p+1})` for `q = p + 1`
(`\label{def:hs-dts-complex}`). -/
@[expose] def IsAugmentedAcyclic (X : OrderedSimplicialComplex.{u}) : ℕ → Prop
  | 0 => LinearMap.ker X.augment = LinearMap.range (X.boundary 0)
  | p + 1 => LinearMap.ker (X.boundary p) = LinearMap.range (X.boundary (p + 1))

/-- Surjectivity of augmentation whenever `X` has at least one `0`-simplex
(`\label{thm:hs-dts-chain}`). -/
theorem surjective_augment_of_nonempty (X : OrderedSimplicialComplex.{u})
    (h : Nonempty (X.simplex 0)) : Function.Surjective X.augment := by
  obtain ⟨x⟩ := h
  exact fun c ↦ ⟨Finsupp.single x c, X.augment_single x c⟩

/-- Isomorphism of ordered simplicial complexes (`\label{def:hs-dts-complex}`). -/
structure Iso (X Y : OrderedSimplicialComplex.{u}) where
  /-- Degreewise equivalence of `p`-simplices. -/
  equiv : ∀ p : ℕ, X.simplex p ≃ Y.simplex p
  /-- Compatibility with all simplicial face maps. -/
  map_face : ∀ {p : ℕ} (i : Fin (p + 2)) (σ : X.simplex (p + 1)),
    equiv p (X.face i σ) = Y.face i (equiv (p + 1) σ)

/-- Transport of `IsAugmentedAcyclic` across an isomorphism of ordered simplicial complexes
(`\label{thm:hs-dts-chain}`). -/
theorem IsAugmentedAcyclic.of_iso {X Y : OrderedSimplicialComplex.{u}} (e : Iso X Y) {q : ℕ}
    (hX : X.IsAugmentedAcyclic q) : Y.IsAugmentedAcyclic q := by
  have hchain : ∀ p (z : X.chain (p + 1)),
      Y.boundary p (Finsupp.lmapDomain ℤ ℤ (e.equiv (p + 1)) z) =
        Finsupp.lmapDomain ℤ ℤ (e.equiv p) (X.boundary p z) := fun p z ↦ by
    refine Finsupp.induction_linear z (by simp)
      (fun a b ha hb ↦ by rw [map_add, map_add, map_add, map_add, ha, hb]) fun σ c ↦ ?_
    simp [Finsupp.lmapDomain_apply, map_sum, e.map_face]
  have hchain_symm : ∀ p (z : Y.chain (p + 1)),
      X.boundary p (Finsupp.lmapDomain ℤ ℤ (e.equiv (p + 1)).symm z) =
        Finsupp.lmapDomain ℤ ℤ (e.equiv p).symm (Y.boundary p z) := fun p z ↦ by
    refine Finsupp.induction_linear z (by simp)
      (fun a b ha hb ↦ by rw [map_add, map_add, map_add, map_add, ha, hb]) fun σ c ↦ ?_
    have hmap : ∀ i : Fin (p + 2),
        X.face i ((e.equiv (p + 1)).symm σ) = (e.equiv p).symm (Y.face i σ) := fun i ↦ by
      apply (e.equiv p).injective
      rw [e.map_face, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [Finsupp.lmapDomain_apply, map_sum, hmap]
  have hlmap_inv : ∀ p (z : Y.chain p),
      Finsupp.lmapDomain ℤ ℤ (e.equiv p) (Finsupp.lmapDomain ℤ ℤ (e.equiv p).symm z) = z := by
    intro p z
    refine Finsupp.induction_linear z (by simp)
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
      fun σ c ↦ by simp [Finsupp.lmapDomain_apply]
  have haug_symm : ∀ z : Y.chain 0,
      X.augment (Finsupp.lmapDomain ℤ ℤ (e.equiv 0).symm z) = Y.augment z := fun z ↦ by
    refine Finsupp.induction_linear z (by simp)
      (fun a b ha hb ↦ by rw [map_add, map_add, map_add, ha, hb])
      fun σ c ↦ by simp [Finsupp.lmapDomain_apply]
  cases q with
  | zero =>
    refine le_antisymm (fun z hz ↦ ?_) fun z ⟨w, hw⟩ ↦ ?_
    · have hzX : Finsupp.lmapDomain ℤ ℤ (e.equiv 0).symm z ∈ LinearMap.ker X.augment := by
        rw [LinearMap.mem_ker, haug_symm, LinearMap.mem_ker.mp hz]
      rw [hX] at hzX
      obtain ⟨w, hw⟩ := hzX
      refine ⟨Finsupp.lmapDomain ℤ ℤ (e.equiv 1) w, ?_⟩
      rw [hchain 0 w, hw, hlmap_inv 0 z]
    · rw [LinearMap.mem_ker, ← hw, ← LinearMap.comp_apply, Y.augment_comp_boundary,
        LinearMap.zero_apply]
  | succ p =>
    refine le_antisymm (fun z hz ↦ ?_) fun z ⟨w, hw⟩ ↦ ?_
    · have hzX :
          Finsupp.lmapDomain ℤ ℤ (e.equiv (p + 1)).symm z ∈ LinearMap.ker (X.boundary p) := by
        rw [LinearMap.mem_ker, hchain_symm p z, LinearMap.mem_ker.mp hz, map_zero]
      rw [hX] at hzX
      obtain ⟨w, hw⟩ := hzX
      refine ⟨Finsupp.lmapDomain ℤ ℤ (e.equiv (p + 2)) w, ?_⟩
      rw [hchain (p + 1) w, hw, hlmap_inv (p + 1) z]
    · rw [LinearMap.mem_ker, ← hw, ← LinearMap.comp_apply, Y.boundary_comp_boundary,
        LinearMap.zero_apply]

end OrderedSimplicialComplex

/-! ### 2. Bass Stable Range Two Shortening and Dedekind Transversal Splitting -/

/-- **Bass Stable Range `≤ 2` Unimodular Shortening Lemma**: over any Dedekind domain `R`, every
unimodular row `r : Fin (n + 1) → R` of length `n + 1 ≥ 3` (`2 ≤ n`) shortens to a unimodular row
`i ↦ r i.castSucc + s i * r (Fin.last n)` of length `n` (`\label{thm:hs-dts-shorten}`). -/
theorem dedekind_unimodular_shorten (R : Type u) [CommRing R] [IsDedekindDomain R] {n : ℕ}
    (hn : 2 ≤ n) (r : Fin (n + 1) → R) (hr : Module.IsUnimodular R r) :
    ∃ s : Fin n → R,
      Module.IsUnimodular R (fun i : Fin n ↦ r i.castSucc + s i * r (Fin.last n)) := by
  have hsr : Ring.HasStableRange n R := (hasStableRange_two_of_isDedekindDomain R).mono hn
  exact (Ring.hasStableRange_iff_forall_isStableUnimodularRow.mp hsr) r hr

/-- Ideal-span formulation of `dedekind_unimodular_shorten` (`\label{thm:hs-dts-shorten}`). -/
theorem dedekind_unimodular_shorten_span (R : Type u) [CommRing R] [IsDedekindDomain R] {n : ℕ}
    (hn : 2 ≤ n) (r : Fin (n + 1) → R) (hr : Ideal.span (Set.range r) = ⊤) :
    ∃ s : Fin n → R,
      Ideal.span (Set.range fun i : Fin n ↦ r i.castSucc + s i * r (Fin.last n)) = ⊤ := by
  have h1 : (1 : R) ∈ Ideal.span (Set.range r) := hr ▸ Submodule.mem_top
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  have hu : Module.IsUnimodular R r :=
    Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mpr
      ⟨c, by simpa [dotProduct, mul_comm] using hc⟩
  obtain ⟨s, hs⟩ := dedekind_unimodular_shorten R hn r hu
  obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hs
  refine ⟨s, (Ideal.eq_top_iff_one _).mpr ?_⟩
  rw [Ideal.mem_span_range_iff_exists_fun]
  exact ⟨w, by simpa [dotProduct, mul_comm] using hw⟩

private def dotMap {R : Type u} [CommRing R] {m N : ℕ} (M : Fin m → Fin N → R) :
    (Fin N → R) →ₗ[R] (Fin m → R) where
  toFun x i := ∑ j : Fin N, M i j * x j
  map_add' x y := funext fun i ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem mem_ker_dotMap_iff {R : Type u} [CommRing R] {m N : ℕ} (M : Fin m → Fin N → R)
    {x : Fin N → R} :
    x ∈ LinearMap.ker (dotMap M) ↔ ∀ i : Fin m, (∑ j : Fin N, M i j * x j) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  rfl

private theorem finrank_ker_dotMap_field {K : Type u} [Field K] {m N : ℕ}
    (M : Fin m → Fin N → K) :
    N - m ≤ Module.finrank K (LinearMap.ker (dotMap M)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotMap M)
  have hdom : Module.finrank K (Fin N → K) = N := by simp
  have hcod : Module.finrank K (LinearMap.range (dotMap M)) ≤ m := by
    calc Module.finrank K (LinearMap.range (dotMap M))
        ≤ Module.finrank K (Fin m → K) := Submodule.finrank_le _
      _ = m := by simp
  omega

private theorem exists_nonzero_pairing_of_finrank {K : Type u} [Field K] {N a b : ℕ}
    (hN : a + b + 1 ≤ N) (U W : Submodule K (Fin N → K))
    (hU : N - b ≤ Module.finrank K U) (hW : N - a ≤ Module.finrank K W) :
    ∃ φ ∈ W, ∃ u ∈ U, (∑ m : Fin N, φ m * u m) ≠ 0 := by
  let pairMap : (Fin N → K) →ₗ[K] (U →ₗ[K] K) :=
    { toFun := fun φ ↦
        { toFun := fun u ↦ ∑ m : Fin N, φ m * u.1 m
          map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r x ↦ by
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring }
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun u ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ LinearMap.ext fun u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring }
  have hsurj : Function.Surjective pairMap := fun f ↦ by
    obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
    let g : (Fin N → K) →ₗ[K] K := f.comp (Submodule.projectionOnto U V hUV)
    refine ⟨fun m ↦ g (Pi.single m 1), LinearMap.ext fun u ↦ ?_⟩
    have hu : u.1 = ∑ m : Fin N, u.1 m • (Pi.single m (1 : K) : Fin N → K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hg_eq : g u.1 = ∑ m : Fin N, g (Pi.single m 1) * u.1 m := by
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    change (∑ m : Fin N, g (Pi.single m 1) * u.1 m) = f u
    rw [← hg_eq]
    change f (Submodule.projectionOnto U V hUV u.1) = f u
    rw [Submodule.projectionOnto_apply_left hUV u]
  have hker_le : Module.finrank K (LinearMap.ker pairMap) ≤ b := by
    have hrn := LinearMap.finrank_range_add_finrank_ker pairMap
    have hdom : Module.finrank K (Fin N → K) = N := by simp
    have hrng : Module.finrank K (LinearMap.range pairMap) = Module.finrank K U := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap,
        Module.finrank_self, mul_one]
    omega
  have hnot_le : ¬ (W ≤ LinearMap.ker pairMap) := fun hle ↦ by
    have hle_dim : Module.finrank K W ≤ Module.finrank K (LinearMap.ker pairMap) :=
      Submodule.finrank_mono hle
    omega
  obtain ⟨φ, hφW, hφ_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  rw [LinearMap.mem_ker] at hφ_not
  have hex_u : ∃ u : U, pairMap φ u ≠ 0 := by
    by_contra! hall
    exact hφ_not (LinearMap.ext hall)
  obtain ⟨u, hu⟩ := hex_u
  exact ⟨φ, hφW, u.1, u.2, hu⟩

private theorem exists_ortho_nonzero_domain {R : Type u} [CommRing R] [IsDomain R] {N a b : ℕ}
    (hN : a + b + 1 ≤ N) (A : Fin a → Fin N → R) (B : Fin b → Fin N → R) :
    ∃ u φ : Fin N → R,
      (∑ m : Fin N, φ m * u m) ≠ 0 ∧
      (∀ i : Fin a, (∑ m : Fin N, φ m * A i m) = 0) ∧
      (∀ j : Fin b, (∑ m : Fin N, B j m * u m) = 0) := by
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  let AK : Fin a → Fin N → K := fun i m ↦ ι (A i m)
  let BK : Fin b → Fin N → K := fun j m ↦ ι (B j m)
  obtain ⟨φK, hφK, uK, huK, hpair⟩ := exists_nonzero_pairing_of_finrank hN
    (LinearMap.ker (dotMap BK)) (LinearMap.ker (dotMap AK))
    (finrank_ker_dotMap_field BK) (finrank_ker_dotMap_field AK)
  have hclear : ∀ v : Fin N → K, ∃ (s : nonZeroDivisors R) (vR : Fin N → R),
      ∀ m : Fin N, ι (vR m) = ι s.1 * v m := fun v ↦ by
    choose d hden using fun m : Fin N ↦ IsLocalization.surj (nonZeroDivisors R) (v m)
    let s : nonZeroDivisors R := ∏ m : Fin N, (d m).2
    refine ⟨s, fun m ↦ (∏ k ∈ Finset.univ.erase m, ((d k).2 : R)) * (d m).1, fun m ↦ ?_⟩
    have hsplit : (s : R) = (∏ k ∈ Finset.univ.erase m, ((d k).2 : R)) * ((d m).2 : R) := by
      change Submonoid.subtype (nonZeroDivisors R) (∏ k : Fin N, (d k).2) = _
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), mul_comm]
      rfl
    rw [hsplit, map_mul, map_mul, mul_assoc, mul_comm (ι ((d m).2 : R)), ← hden m]
  obtain ⟨s₁, u, hu⟩ := hclear uK
  obtain ⟨s₂, φ, hφ⟩ := hclear φK
  refine ⟨u, φ, ?_, ?_, ?_⟩
  · intro hzero
    have hK0 : ι (∑ m : Fin N, φ m * u m) = 0 := by rw [hzero, map_zero]
    rw [map_sum] at hK0
    have hrew : (∑ m : Fin N, ι (φ m * u m)) = ι s₂.1 * ι s₁.1 * (∑ m : Fin N, φK m * uK m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, hφ m, hu m]; ring
    rw [hrew] at hK0
    have hs₁0 : ι s₁.1 ≠ 0 := (map_ne_zero_iff ι hinj).mpr (nonZeroDivisors.ne_zero s₁.2)
    have hs₂0 : ι s₂.1 ≠ 0 := (map_ne_zero_iff ι hinj).mpr (nonZeroDivisors.ne_zero s₂.2)
    exact mul_ne_zero (mul_ne_zero hs₂0 hs₁0) hpair hK0
  · intro i
    apply hinj
    rw [map_zero, map_sum]
    have hrew : (∑ m : Fin N, ι (φ m * A i m)) = ι s₂.1 * (∑ m : Fin N, AK i m * φK m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, hφ m]; dsimp only [AK]; ring
    rw [hrew, (mem_ker_dotMap_iff AK).mp hφK i, mul_zero]
  · intro j
    apply hinj
    rw [map_zero, map_sum]
    have hrew : (∑ m : Fin N, ι (B j m * u m)) = ι s₁.1 * (∑ m : Fin N, BK j m * uK m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, hu m]; dsimp only [BK]; ring
    rw [hrew, (mem_ker_dotMap_iff BK).mp huK j, mul_zero]

private theorem finrank_reduction_ker_dotMap_pid {D K : Type u} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] (q : D →+* K) {m N : ℕ} (M : Fin m → Fin N → D) :
    N - m ≤ Module.finrank K
      (Submodule.span K
        { v : Fin N → K | ∃ u ∈ LinearMap.ker (dotMap M), v = fun j ↦ q (u j) }) := by
  let red : Submodule K (Fin N → K) :=
    Submodule.span K { v : Fin N → K | ∃ u ∈ LinearMap.ker (dotMap M), v = fun j ↦ q (u j) }
  let f : (Fin N → D) →ₗ[D] (Fin m → D) := dotMap M
  let U : Submodule D (Fin N → D) := LinearMap.ker f
  let Rng : Submodule D (Fin m → D) := LinearMap.range f
  obtain ⟨s, bR⟩ := Rng.basisOfPid (Pi.basisFun D (Fin m))
  obtain ⟨n, snf⟩ := U.smithNormalForm (Pi.basisFun D (Fin N))
  have hs_le : s ≤ m := by
    have h1 := Module.finrank_eq_card_basis bR
    have h2 : Module.finrank D Rng ≤ Module.finrank D (Fin m → D) := Submodule.finrank_le Rng
    have h3 : Module.finrank D (Fin m → D) = m := by simp
    simp only [Fintype.card_fin] at h1
    omega
  choose pre hpre using fun i : Fin s ↦ (bR i).2
  let sec : Rng →ₗ[D] (Fin N → D) := bR.constr D pre
  have hf_sec : ∀ y : Rng, f (sec y) = y.1 := fun y ↦ by
    have hy : y = ∑ i : Fin s, bR.repr y i • bR i := (bR.sum_repr y).symm
    conv_lhs => rw [hy]
    rw [map_sum, map_sum]
    conv_rhs => rw [hy]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_smul, Module.Basis.constr_basis, hpre i]
  let equivProd : (Fin N → D) ≃ₗ[D] U × Rng :=
    { toFun := fun x ↦
        (⟨x - sec ⟨f x, ⟨x, rfl⟩⟩, by rw [LinearMap.mem_ker, map_sub, hf_sec, sub_self]⟩,
          ⟨f x, ⟨x, rfl⟩⟩)
      invFun := fun p ↦ p.1.1 + sec p.2
      map_add' := fun x y ↦ Prod.ext (Subtype.ext (by
        have harg : (⟨f (x + y), ⟨x + y, rfl⟩⟩ : Rng) = ⟨f x, ⟨x, rfl⟩⟩ + ⟨f y, ⟨y, rfl⟩⟩ :=
          Subtype.ext (map_add f x y)
        change x + y - sec ⟨f (x + y), ⟨x + y, rfl⟩⟩ =
          (x - sec ⟨f x, ⟨x, rfl⟩⟩) + (y - sec ⟨f y, ⟨y, rfl⟩⟩)
        rw [harg, map_add]; abel)) (Subtype.ext (map_add f x y))
      map_smul' := fun r x ↦ Prod.ext (Subtype.ext (by
        have harg : (⟨f (r • x), ⟨r • x, rfl⟩⟩ : Rng) = r • ⟨f x, ⟨x, rfl⟩⟩ :=
          Subtype.ext (map_smul f r x)
        change r • x - sec ⟨f (r • x), ⟨r • x, rfl⟩⟩ = r • (x - sec ⟨f x, ⟨x, rfl⟩⟩)
        rw [harg, map_smul, smul_sub])) (Subtype.ext (map_smul f r x))
      left_inv := fun x ↦ by simp
      right_inv := fun p ↦ Prod.ext (Subtype.ext (by
        have harg : (⟨f (p.1.1 + sec p.2), ⟨p.1.1 + sec p.2, rfl⟩⟩ : Rng) = p.2 :=
          Subtype.ext (by
            change f (p.1.1 + sec p.2) = p.2.1
            rw [map_add, LinearMap.mem_ker.mp p.1.2, zero_add, hf_sec])
        change p.1.1 + sec p.2 - sec ⟨f (p.1.1 + sec p.2), ⟨p.1.1 + sec p.2, rfl⟩⟩ = p.1.1
        rw [harg]; abel)) (Subtype.ext (by
        change f (p.1.1 + sec p.2) = p.2.1
        rw [map_add, LinearMap.mem_ker.mp p.1.2, zero_add, hf_sec])) }
  have hns : n + s = N := by
    have h1 := LinearEquiv.finrank_eq equivProd
    have h2 : Module.finrank D (Fin N → D) = N := by simp
    have h3 : Module.finrank D (U × Rng) = Module.finrank D U + Module.finrank D Rng :=
      Module.finrank_prod
    have h4 : Module.finrank D U = n := by simpa using Module.finrank_eq_card_basis snf.bN
    have h5 : Module.finrank D Rng = s := by simpa using Module.finrank_eq_card_basis bR
    omega
  have hmemU : ∀ i : Fin n, snf.bM (snf.f i) ∈ U := fun i ↦ by
    have ha0 : snf.a i ≠ 0 := fun h0 ↦
      snf.bN.ne_zero i (Subtype.ext (by rw [snf.snf i, h0, zero_smul]; rfl))
    have hmem := (snf.bN i).2
    rw [snf.snf i, LinearMap.mem_ker, map_smul] at hmem
    rw [LinearMap.mem_ker]
    ext j
    have hj := congrFun hmem j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left ha0
  let P : Matrix (Fin N) (Fin N) D := Matrix.of fun row col ↦ snf.bM col row
  let Q : Matrix (Fin N) (Fin N) D := Matrix.of fun row col ↦ snf.bM.repr (Pi.single col 1) row
  have hQP : Q * P = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hlin : (∑ j : Fin N, Q a j * P j b) = snf.bM.repr (snf.bM b) a := by
      have hvec : snf.bM b = ∑ j : Fin N, snf.bM b j • (Pi.single j (1 : D) : Fin N → D) := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hvec, map_sum]
      change _ = Finsupp.applyAddHom a (∑ j : Fin N, snf.bM.repr (snf.bM b j • Pi.single j 1))
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Q a j * P j b = (snf.bM.repr (snf.bM b j • Pi.single j 1)) a
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]; rfl
    rw [hlin, snf.bM.repr_self, Finsupp.single_apply]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  let redVecs : Fin n → red := fun i ↦
    ⟨fun j ↦ q (snf.bM (snf.f i) j), Submodule.subset_span ⟨snf.bM (snf.f i), hmemU i, rfl⟩⟩
  have hind : LinearIndependent K redVecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hzero : ∀ l : Fin N, ∑ t : Fin n, c t * q (snf.bM (snf.f t) l) = 0 := fun l ↦ by
      have hl := congrFun (congrArg Subtype.val hc) l
      simpa [redVecs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hl
    have hmul : ∑ l : Fin N, q (Q (snf.f i) l) * (∑ t : Fin n, c t * q (snf.bM (snf.f t) l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [hzero l, mul_zero]
    have hswap :
        (∑ l : Fin N, q (Q (snf.f i) l) * (∑ t : Fin n, c t * q (snf.bM (snf.f t) l))) =
          ∑ t : Fin n, c t * q ((Q * P) (snf.f i) (snf.f t)) := by
      trans ∑ l : Fin N, ∑ t : Fin n, c t * (q (Q (snf.f i) l) * q (P l (snf.f t)))
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [P, Matrix.of_apply]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.mul_sum, Matrix.mul_apply, map_sum]
        refine congrArg (c t * ·) (Finset.sum_congr rfl fun l _ ↦ (map_mul q _ _).symm)
    rw [hswap, hQP] at hmul
    rw [Finset.sum_eq_single i] at hmul
    · simpa [Matrix.one_apply] using hmul
    · intro t _ hti
      have hne : snf.f i ≠ snf.f t := fun h ↦ hti (snf.f.injective h).symm
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hn_le : n ≤ Module.finrank K red := by
    simpa [Fintype.card_fin] using hind.fintype_card_le_finrank
  exact le_trans (by omega : N - m ≤ n) hn_le

private theorem exists_ortho_notMem_pid_hom {D K : Type u} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] (q : D →+* K) {N a b : ℕ} (hN : a + b + 1 ≤ N)
    (AD : Fin a → Fin N → D) (BD : Fin b → Fin N → D) :
    ∃ φD ∈ LinearMap.ker (dotMap AD), ∃ uD ∈ LinearMap.ker (dotMap BD),
      (∑ m : Fin N, q (φD m) * q (uD m)) ≠ 0 := by
  let Ured : Submodule K (Fin N → K) :=
    Submodule.span K { v : Fin N → K | ∃ u ∈ LinearMap.ker (dotMap BD), v = fun j ↦ q (u j) }
  let Wred : Submodule K (Fin N → K) :=
    Submodule.span K { v : Fin N → K | ∃ φ ∈ LinearMap.ker (dotMap AD), v = fun j ↦ q (φ j) }
  have hU : N - b ≤ Module.finrank K Ured := finrank_reduction_ker_dotMap_pid q BD
  have hW : N - a ≤ Module.finrank K Wred := finrank_reduction_ker_dotMap_pid q AD
  obtain ⟨φk, hφk, uk, huk, hne_pair⟩ := exists_nonzero_pairing_of_finrank hN Ured Wred hU hW
  by_contra! hall
  have hzero : ∀ φ ∈ Wred, ∀ u ∈ Ured, (∑ m : Fin N, φ m * u m) = 0 := by
    intro φ hφ
    refine Submodule.span_induction (p := fun φ _ ↦ ∀ u ∈ Ured, (∑ m : Fin N, φ m * u m) = 0)
      ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨φD, hφD, rfl⟩ u hu
      refine Submodule.span_induction
        (p := fun u _ ↦ (∑ m : Fin N, q (φD m) * u m) = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨uD, huD, rfl⟩; exact hall φD hφD uD huD
      · simp
      · intro x y _ _ hx hy; simp [mul_add, Finset.sum_add_distrib, hx, hy]
      · intro c x _ hx
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show (∑ m : Fin N, q (φD m) * (c * x m)) = c * ∑ m : Fin N, q (φD m) * x m by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring]
        rw [hx, mul_zero]
    · intro u _; simp
    · intro x y _ _ hx hy u hu; simp [add_mul, Finset.sum_add_distrib, hx u hu, hy u hu]
    · intro c x _ hx u hu
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (∑ m : Fin N, c * x m * u m) = c * ∑ m : Fin N, x m * u m by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring]
      rw [hx u hu, mul_zero]
  exact hne_pair (hzero φk hφk uk huk)

private theorem exists_ortho_notMem_local_atPrime {R D : Type u} [CommRing R] [IsDomain R]
    [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] [IsLocalRing D] [Algebra R D]
    {𝔪 : Ideal R} [𝔪.IsPrime] [IsLocalization.AtPrime D 𝔪] {N a b : ℕ} (hN : a + b + 1 ≤ N)
    (A : Fin a → Fin N → R) (B : Fin b → Fin N → R) :
    ∃ u φ : Fin N → R,
      (∑ m : Fin N, φ m * u m) ∉ 𝔪 ∧
      (∀ i : Fin a, (∑ m : Fin N, φ m * A i m) = 0) ∧
      (∀ j : Fin b, (∑ m : Fin N, B j m * u m) = 0) := by
  let ι : R →+* D := algebraMap R D
  have hinj : Function.Injective ι :=
    IsLocalization.injective D 𝔪.primeCompl_le_nonZeroDivisors
  let q : D →+* IsLocalRing.ResidueField D := IsLocalRing.residue D
  let AD : Fin a → Fin N → D := fun i m ↦ ι (A i m)
  let BD : Fin b → Fin N → D := fun j m ↦ ι (B j m)
  obtain ⟨φD, hφD, uD, huD, hne_k⟩ := exists_ortho_notMem_pid_hom q hN AD BD
  have hclearD : ∀ v : Fin N → D, ∃ (s : 𝔪.primeCompl) (vR : Fin N → R),
      ∀ m : Fin N, ι (vR m) = ι s.1 * v m := fun v ↦ by
    choose d hden using fun m : Fin N ↦ IsLocalization.surj 𝔪.primeCompl (v m)
    let s : 𝔪.primeCompl := ∏ m : Fin N, (d m).2
    refine ⟨s, fun m ↦ (∏ t ∈ Finset.univ.erase m, ((d t).2 : R)) * (d m).1, fun m ↦ ?_⟩
    have hsplit : (s : R) = (∏ t ∈ Finset.univ.erase m, ((d t).2 : R)) * ((d m).2 : R) := by
      change Submonoid.subtype 𝔪.primeCompl (∏ t : Fin N, (d t).2) = _
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), mul_comm]
      rfl
    rw [hsplit, map_mul, map_mul, mul_assoc, mul_comm (ι ((d m).2 : R)), ← hden m]
  obtain ⟨s₁, u, hu⟩ := hclearD uD
  obtain ⟨s₂, φ, hφ⟩ := hclearD φD
  refine ⟨u, φ, ?_, ?_, ?_⟩
  · intro hmem
    have hq0 : q (ι (∑ m : Fin N, φ m * u m)) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff D 𝔪 _).mpr hmem)
    have hrew : q (ι (∑ m : Fin N, φ m * u m)) =
        q (ι s₂.1) * q (ι s₁.1) * (∑ m : Fin N, q (φD m) * q (uD m)) := by
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by
        rw [map_mul, hφ m, hu m, map_mul, map_mul, map_mul]; ring
    rw [hrew] at hq0
    have hs₁0 : q (ι s₁.1) ≠ 0 := fun h0 ↦
      s₁.2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff D 𝔪 _).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp h0))
    have hs₂0 : q (ι s₂.1) ≠ 0 := fun h0 ↦
      s₂.2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff D 𝔪 _).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp h0))
    exact mul_ne_zero (mul_ne_zero hs₂0 hs₁0) hne_k hq0
  · intro i
    apply hinj
    rw [map_zero, map_sum]
    have hrew : (∑ m : Fin N, ι (φ m * A i m)) = ι s₂.1 * (∑ m : Fin N, AD i m * φD m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, hφ m]; dsimp only [AD]; ring
    rw [hrew, (mem_ker_dotMap_iff AD).mp hφD i, mul_zero]
  · intro j
    apply hinj
    rw [map_zero, map_sum]
    have hrew : (∑ m : Fin N, ι (B j m * u m)) = ι s₁.1 * (∑ m : Fin N, BD j m * uD m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, hu m]; dsimp only [BD]; ring
    rw [hrew, (mem_ker_dotMap_iff BD).mp huD j, mul_zero]

private theorem exists_ortho_notMem_maximal {R : Type u} [CommRing R] [IsDedekindDomain R]
    {𝔪 : Ideal R} (h𝔪_max : 𝔪.IsMaximal) (h𝔪_bot : 𝔪 ≠ ⊥) {N a b : ℕ} (hN : a + b + 1 ≤ N)
    (A : Fin a → Fin N → R) (B : Fin b → Fin N → R) :
    ∃ u φ : Fin N → R,
      (∑ m : Fin N, φ m * u m) ∉ 𝔪 ∧
      (∀ i : Fin a, (∑ m : Fin N, φ m * A i m) = 0) ∧
      (∀ j : Fin b, (∑ m : Fin N, B j m * u m) = 0) := by
  have : 𝔪.IsPrime := h𝔪_max.isPrime
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔪) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h𝔪_bot
      (Localization.AtPrime 𝔪)
  exact exists_ortho_notMem_local_atPrime (D := Localization.AtPrime 𝔪) hN A B

private theorem exists_finset_maximal_containing {R : Type u} [CommRing R] [IsDedekindDomain R]
    {a : R} (ha : a ≠ 0) :
    ∃ S : Finset (Ideal R), (∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥) ∧
      ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → a ∈ 𝔪 → 𝔪 ∈ S := by
  classical
  let I : Ideal R := Ideal.span ({a} : Set R)
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors I).toFinset, ?_, ?_⟩
  · intro P hP
    obtain ⟨hP_prime, hIP⟩ :=
      (Ideal.mem_normalizedFactors_iff hI).mp (Multiset.mem_toFinset.mp hP)
    have hPbot : P ≠ ⊥ := ne_bot_of_le_ne_bot hI hIP
    exact ⟨hP_prime.isMaximal hPbot, hPbot⟩
  · intro 𝔪 h𝔪 ha𝔪
    apply Multiset.mem_toFinset.mpr
    exact (Ideal.mem_normalizedFactors_iff hI).mpr
      ⟨h𝔪.isPrime, (Ideal.span_singleton_le_iff_mem 𝔪).mpr ha𝔪⟩

private theorem exists_crt_indicator {R : Type u} [CommRing R]
    {S : Finset (Ideal R)} (hS : ∀ P ∈ S, P.IsMaximal) {P₀ : Ideal R} (hP₀ : P₀ ∈ S) :
    ∃ t : R, (1 - t) ∈ P₀ ∧ ∀ P ∈ S, P ≠ P₀ → t ∈ P := by
  classical
  let rest : Finset (Ideal R) := S.erase P₀
  have hcop : IsCoprime P₀ (∏ P ∈ rest, P) :=
    IsCoprime.prod_right fun P hP ↦ by
      have hne : P₀ ≠ P := (Finset.mem_erase.mp hP).1.symm
      exact Ideal.isCoprime_iff_sup_eq.mpr
        ((hS P₀ hP₀).coprime_of_ne (hS P (Finset.mem_erase.mp hP).2) hne)
  obtain ⟨u, hu, t, ht, hut⟩ := Ideal.isCoprime_iff_exists.mp hcop
  refine ⟨t, ?_, fun P hP hne ↦ Ideal.le_of_dvd
    (Finset.dvd_prod_of_mem (fun Q ↦ Q) (Finset.mem_erase.mpr ⟨hne, hP⟩)) ht⟩
  have hsub : 1 - t = u := by linear_combination -hut
  rwa [hsub]

/-- **Dedekind Transversal Splitting Lemma**: over any Dedekind domain `R`, given `a` vectors
`A : Fin a → Fin N → R` and `b` covectors `B : Fin b → Fin N → R` with `a + b + 2 ≤ N`, there
exists a split unimodular `1`-frame `(u, φ)` in `R^N` satisfying `φ · u = 1`, `φ · Aᵢ = 0`, and
`Bⱼ · u = 0` (`\label{thm:hs-dts-transversal}`). -/
theorem exists_split_ortho_of_isDedekindDomain (R : Type u) [CommRing R] [IsDedekindDomain R]
    {N a b : ℕ} (hN : a + b + 2 ≤ N) (A : Fin a → Fin N → R) (B : Fin b → Fin N → R) :
    ∃ u φ : Fin N → R,
      (∑ m : Fin N, φ m * u m) = 1 ∧
      (∀ i : Fin a, (∑ m : Fin N, φ m * A i m) = 0) ∧
      (∀ j : Fin b, (∑ m : Fin N, B j m * u m) = 0) := by
  classical
  obtain ⟨u₁, φ₁, hd_ne, hφ₁A, hu₁B⟩ :=
    exists_ortho_nonzero_domain (by omega : a + b + 1 ≤ N) A B
  let d : R := ∑ m : Fin N, φ₁ m * u₁ m
  obtain ⟨S, hS_props, hS_mem⟩ := exists_finset_maximal_containing hd_ne
  let B' : Fin (b + 1) → Fin N → R := Fin.snoc B φ₁
  let Aortho : Submodule R (Fin N → R) := LinearMap.ker (dotMap A)
  have hmem_Aortho : ∀ φ : Fin N → R,
      φ ∈ Aortho ↔ ∀ i : Fin a, (∑ m : Fin N, φ m * A i m) = 0 := fun φ ↦ by
    rw [mem_ker_dotMap_iff]
    exact forall_congr' fun i ↦ by simp only [mul_comm]
  let pairIdeal : (Fin N → R) → Ideal R := fun u ↦
    { carrier := { r : R | ∃ φ ∈ Aortho, (∑ m : Fin N, φ m * u m) = r }
      add_mem' := fun {r₁ r₂} ⟨ψ₁, hψ₁, hr₁⟩ ⟨ψ₂, hψ₂, hr₂⟩ ↦
        ⟨ψ₁ + ψ₂, Aortho.add_mem hψ₁ hψ₂, by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hr₁, hr₂]⟩
      zero_mem' := ⟨0, Aortho.zero_mem, by simp⟩
      smul_mem' := fun c {r} ⟨ψ, hψ, hr⟩ ↦
        ⟨c • ψ, Aortho.smul_mem c hψ, by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hr]⟩ }
  choose zFn ψFn hzψ hψA hzB' using fun P : S ↦
    exists_ortho_notMem_maximal (hS_props P.1 P.2).1 (hS_props P.1 P.2).2
      (by omega : a + (b + 1) + 1 ≤ N) A B'
  choose tFn ht_one ht_other using fun P : S ↦
    exists_crt_indicator (fun Q hQ ↦ (hS_props Q hQ).1) P.2
  let S₁ : Finset S := Finset.univ.filter fun P : S ↦ pairIdeal u₁ ≤ P.1
  let u : Fin N → R := u₁ + ∑ P ∈ S₁, tFn P • zFn P
  have hexpand_dot : ∀ w : Fin N → R, (∑ m : Fin N, w m * u m) =
      (∑ m : Fin N, w m * u₁ m) + ∑ P ∈ S₁, tFn P * (∑ m : Fin N, w m * zFn P m) := fun w ↦ by
    simp only [u, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have huB : ∀ j : Fin b, (∑ m : Fin N, B j m * u m) = 0 := fun j ↦ by
    rw [hexpand_dot (B j), hu₁B j, zero_add]
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    have hzBj : (∑ m : Fin N, B j m * zFn P m) = 0 := by simpa [B'] using hzB' P j.castSucc
    rw [hzBj, mul_zero]
  have hφ₁u : (∑ m : Fin N, φ₁ m * u m) = d := by
    rw [hexpand_dot φ₁]
    have hzero : (∑ P ∈ S₁, tFn P * (∑ m : Fin N, φ₁ m * zFn P m)) = 0 := by
      refine Finset.sum_eq_zero fun P _ ↦ ?_
      have hzφ : (∑ m : Fin N, φ₁ m * zFn P m) = 0 := by simpa [B'] using hzB' P (Fin.last b)
      rw [hzφ, mul_zero]
    rw [hzero, add_zero]
  have htop : pairIdeal u = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal (pairIdeal u) hne
    have hd_mem : d ∈ 𝔪 := hle ⟨φ₁, (hmem_Aortho φ₁).mpr hφ₁A, hφ₁u⟩
    have h𝔪S : 𝔪 ∈ S := hS_mem 𝔪 h𝔪_max hd_mem
    let P₀ : S := ⟨𝔪, h𝔪S⟩
    by_cases hP₀ : pairIdeal u₁ ≤ 𝔪
    · have hP₀_mem : P₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, hP₀⟩
      have hψ_u_mem : (∑ m : Fin N, ψFn P₀ m * u m) ∈ 𝔪 :=
        hle ⟨ψFn P₀, (hmem_Aortho (ψFn P₀)).mpr (hψA P₀), rfl⟩
      have hψ_u₁_mem : (∑ m : Fin N, ψFn P₀ m * u₁ m) ∈ 𝔪 :=
        hP₀ ⟨ψFn P₀, (hmem_Aortho (ψFn P₀)).mpr (hψA P₀), rfl⟩
      have hrest_mem :
          (∑ P ∈ S₁.erase P₀, tFn P * (∑ m : Fin N, ψFn P₀ m * zFn P m)) ∈ 𝔪 := by
        refine 𝔪.sum_mem fun P hP ↦ ?_
        have hneP : 𝔪 ≠ P.1 := fun heq ↦ (Finset.mem_erase.mp hP).1 (Subtype.ext heq.symm)
        exact 𝔪.mul_mem_right _ (ht_other P 𝔪 h𝔪S hneP)
      have hsplit : (∑ P ∈ S₁, tFn P * (∑ m : Fin N, ψFn P₀ m * zFn P m)) =
          tFn P₀ * (∑ m : Fin N, ψFn P₀ m * zFn P₀ m) +
            ∑ P ∈ S₁.erase P₀, tFn P * (∑ m : Fin N, ψFn P₀ m * zFn P m) :=
        (Finset.add_sum_erase S₁ _ hP₀_mem).symm
      have ht_prod_mem : tFn P₀ * (∑ m : Fin N, ψFn P₀ m * zFn P₀ m) ∈ 𝔪 := by
        have heq : tFn P₀ * (∑ m : Fin N, ψFn P₀ m * zFn P₀ m) =
            (∑ m : Fin N, ψFn P₀ m * u m) - (∑ m : Fin N, ψFn P₀ m * u₁ m) -
              ∑ P ∈ S₁.erase P₀, tFn P * (∑ m : Fin N, ψFn P₀ m * zFn P m) := by
          rw [hexpand_dot (ψFn P₀), hsplit]; ring
        rw [heq]
        exact 𝔪.sub_mem (𝔪.sub_mem hψ_u_mem hψ_u₁_mem) hrest_mem
      have hfinal : (∑ m : Fin N, ψFn P₀ m * zFn P₀ m) ∈ 𝔪 := by
        have heq : (∑ m : Fin N, ψFn P₀ m * zFn P₀ m) =
            (1 - tFn P₀) * (∑ m : Fin N, ψFn P₀ m * zFn P₀ m) +
              tFn P₀ * (∑ m : Fin N, ψFn P₀ m * zFn P₀ m) := by ring
        rw [heq]
        exact 𝔪.add_mem (𝔪.mul_mem_right _ (ht_one P₀)) ht_prod_mem
      exact hzψ P₀ hfinal
    · obtain ⟨r, hr_u₁, hr_not⟩ := IsConcreteLE.not_le_iff_exists.mp hP₀
      obtain ⟨ψ, hψ_mem, rfl⟩ := hr_u₁
      have hψ_u_mem : (∑ m : Fin N, ψ m * u m) ∈ 𝔪 := hle ⟨ψ, hψ_mem, rfl⟩
      have hsum_mem : (∑ P ∈ S₁, tFn P * (∑ m : Fin N, ψ m * zFn P m)) ∈ 𝔪 := by
        refine 𝔪.sum_mem fun P hP ↦ ?_
        have hP_le : pairIdeal u₁ ≤ P.1 := (Finset.mem_filter.mp hP).2
        have hneP : 𝔪 ≠ P.1 := fun heq ↦ hP₀ (heq ▸ hP_le)
        exact 𝔪.mul_mem_right _ (ht_other P 𝔪 h𝔪S hneP)
      have hmem1 : (∑ m : Fin N, ψ m * u₁ m) ∈ 𝔪 := by
        have heq : (∑ m : Fin N, ψ m * u₁ m) =
            (∑ m : Fin N, ψ m * u m) - ∑ P ∈ S₁, tFn P * (∑ m : Fin N, ψ m * zFn P m) := by
          rw [hexpand_dot ψ]; ring
        rw [heq]
        exact 𝔪.sub_mem hψ_u_mem hsum_mem
      exact hr_not hmem1
  have h1_mem : (1 : R) ∈ pairIdeal u := htop ▸ Submodule.mem_top
  obtain ⟨φ, hφ_mem, hφu⟩ := h1_mem
  exact ⟨u, φ, hφu, (hmem_Aortho φ).mp hφ_mem, huB⟩

end PaperLib.Algebra.KTheory.HomologyStability.DedekindTransversalSplitting
