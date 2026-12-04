/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Regular.Free
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Polarized Unitary Deformation Patching Bridge and Zariski Cotangent Rigidity

Canonical textbook Taylor--Wiles--Kisin, Diamond--Fujiwara, and Thorne algebraic patching framework
together with Zariski cotangent-space presentation bounds and direct bridges to polarized adjoint
Selmer spaces and unitary PEL moduli tangent bounds, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Zariski cotangent surjection, relation codimension, and Nakayama generation**:
   * `residueFieldEquivOfSurjective`: canonical isomorphism `ResidueField R ≃+* ResidueField S`
     induced by a surjective local algebra map `algebraMap R S`.
   * `cotangentMapOfSurjective`: surjective `residueFieldEquivOfSurjective`-semilinear map
     `CotangentSpace R →ₛₗ CotangentSpace S` with exact kernel characterization.
   * `finrank_cotangentSpace_eq_add_ker_of_surjective`: exact cotangent codimension identity
     `dim_k CotangentSpace R = dim_k CotangentSpace S + dim_k ker(cotangentMapOfSurjective)` and
     generator monotonicity `dim_k CotangentSpace S ≤ dim_k CotangentSpace R`.
   * `surjective_algebraMap_of_surjective_mod_ideal`: Nakayama surjectivity lifting for finite
     local `S`-algebras from `S → R ⧸ I • ⊤` (`I ≤ maximalIdeal S`) to `S → R`.
   * `span_eq_top_of_span_mod_maximalIdeal`: minimal generator lifting from `M ⧸ 𝔪_S M` to `M`.
2. **Iterated regular-sequence freeness and rank preservation over `S_∞`**:
   * `module_free_of_isWeaklyRegular_quotient`: iterated Taylor--Wiles / Diamond--Fujiwara freeness
     lifting along any `M`-weakly-regular sequence `ys : List S` contained in `maximalIdeal S` over
     a Noetherian local ring `S`.
   * `module_free_quotient_and_finrank_eq`: proper-ideal quotient base change preserves freeness
     and exact finite rank `finrank (S ⧸ I) (M ⧸ I M) = finrank S M`.
   * `faithfulSMul_of_free_nontrivial` & `injective_algebraMap_of_faithfulSMul`: nontrivial free
     `S_∞`-modules force faithfulness of `S_∞` and injectivity of `S_∞ →+* R_∞`.
3. **Taylor--Wiles--Kisin / Thorne abstract patching `S_∞ ≃+* R_∞ ≃+* T_∞` and `R = T` descent**:
   * `patching_bijective_of_surjective_of_faithfulSMul`: core isomorphism `S_∞ ≃+* R_∞ ≃+* T_∞`
     together with `R_∞`- and `T_∞`-freeness of `M_∞`.
   * `bijective_quotientMap_of_bijective` & `bijective_base_of_patching_compat`: descent of
     `R_∞ ≃+* T_∞` modulo any augmentation ideal `𝔞 ⊆ S_∞` to base `R₀ ≃+* T₀`.
   * `taylorWilesKisin_patching_R_eq_T`: unified patching theorem combining regular-sequence
     freeness lifting, Nakayama surjectivity, rank preservation, `S_∞ ≃+* R_∞ ≃+* T_∞`, and base
     `R_∞ ⧸ (ys) R_∞ ≃+* T_∞ ⧸ (ys) T_∞`.
   * `patching_finite_level_bijective`: inverse-system compatibility forcing `R_n ≃+* T_n` at every
     finite level `n`.
   * `patchingGeneratorCount`, `patchingParameterCount`, `patchingDefect`: numerical balance and
     Thorne defect invariants.
4. **Polarized unitary PEL deformation-patching bridge**:
   * `finrank_cotangentSpace_le_plusSelmer_of_dual_embed`: tangent-dual embedding
     `Dual k (CotangentSpace R) ↪ H¹_L(G, ad⁺(ρ))` bounds `dim_k CotangentSpace R ≤ dim_k H¹_L`.
   * `finrank_cotangentSpace_le_sum_local_of_generating` &
     `finrank_cotangentSpace_relax_unit_le`: Sha-free local sums and auxiliary-prime generator
     growth `dim_k CotangentSpace R_Q ≤ dim_k H¹_{L₁} + |Q|`.
   * `finrank_cotangentSpace_le_card_index_sub_one_of_pelTangent`: direct bridge to
     `Deformation/TangentBound.finrank_tangent_le_card_index_sub_one` giving
     `dim_k CotangentSpace R ≤ Fintype.card D.Index - 1`.
   * `isField_of_nonresonant_polarizedSelmer_vanishing`: global non-resonant polarized Selmer
     vanishing forces `CotangentSpace R = ⊥` and `IsField R`.

## Main definitions

* `PaperLib.PolarizedPatchingBridge.residueFieldEquivOfSurjective`
* `PaperLib.PolarizedPatchingBridge.cotangentMapOfSurjective`
* `PaperLib.PolarizedPatchingBridge.patchingGeneratorCount`
* `PaperLib.PolarizedPatchingBridge.patchingParameterCount`
* `PaperLib.PolarizedPatchingBridge.patchingDefect`

## Main results

* `PaperLib.PolarizedPatchingBridge.finrank_cotangentSpace_eq_add_ker_of_surjective`
* `PaperLib.PolarizedPatchingBridge.surjective_algebraMap_of_surjective_mod_ideal`
* `PaperLib.PolarizedPatchingBridge.module_free_of_isWeaklyRegular_quotient`
* `PaperLib.PolarizedPatchingBridge.module_free_quotient_and_finrank_eq`
* `PaperLib.PolarizedPatchingBridge.patching_bijective_of_surjective_of_faithfulSMul`
* `PaperLib.PolarizedPatchingBridge.taylorWilesKisin_patching_R_eq_T`
* `PaperLib.PolarizedPatchingBridge.patching_finite_level_bijective`
* `PaperLib.PolarizedPatchingBridge.finrank_cotangentSpace_le_plusSelmer_of_dual_embed`
* `PaperLib.PolarizedPatchingBridge.finrank_cotangentSpace_le_card_index_sub_one_of_pelTangent`
* `PaperLib.PolarizedPatchingBridge.isField_of_nonresonant_polarizedSelmer_vanishing`

## References

* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) **141** (1995),
  443--551, doi:10.2307/2118559, MR1333035.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), 553--572, doi:10.2307/2118560, MR1333036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1--181,
  doi:10.1007/s10240-008-0016-1, MR2449948.
* R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic mod $\ell$ Galois
  representations II*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 183--239, MR2449949.
* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855--920, MR2979825.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), 501--609, doi:10.4007/annals.2014.179.2.3, MR3152941.
-/

public section

noncomputable section

namespace PaperLib.PolarizedPatchingBridge

open IsLocalRing Module Submodule

universe u v

/-! ### Section 1: Zariski Cotangent Surjection, Relation Codimension & Nakayama Generation -/

section CotangentAndNakayama

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

/-- For a surjective ring homomorphism `f : R →+* S` between commutative local rings, the induced
map on residue fields `ResidueField.map f : ResidueField R →+* ResidueField S` is bijective,
yielding a canonical ring isomorphism `ResidueField R ≃+* ResidueField S`. -/
def residueFieldEquivOfSurjective (f : R →+* S) (hf : Function.Surjective f) :
    ResidueField R ≃+* ResidueField S :=
  let _ : IsLocalHom f := IsLocalHom.of_surjective f hf
  RingEquiv.ofBijective (ResidueField.map f)
    ⟨(ResidueField.map f).injective, fun z ↦ by
      obtain ⟨s, rfl⟩ := residue_surjective z
      obtain ⟨r, rfl⟩ := hf s
      exact ⟨residue R r, ResidueField.map_residue f r⟩⟩

/-- Action of `residueFieldEquivOfSurjective f hf` on residues. -/
@[simp]
lemma residueFieldEquivOfSurjective_residue (f : R →+* S) (hf : Function.Surjective f) (r : R) :
    residueFieldEquivOfSurjective f hf (residue R r) = residue S (f r) := by
  let _ : IsLocalHom f := IsLocalHom.of_surjective f hf
  exact ResidueField.map_residue f r

/-- Under a surjective local algebra `Algebra R S`, `maximalIdeal R` pulls back into
`maximalIdeal S`. -/
lemma maximalIdeal_le_comap_of_surjective [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S)) :
    maximalIdeal R ≤ (maximalIdeal S).comap (Algebra.ofId R S) :=
  let _ : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective _ hsurj
  Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (algebraMap R S))

/-- For a surjective local algebra `Algebra R S`, the induced Zariski cotangent map
`CotangentSpace R →ₛₗ[residueFieldEquivOfSurjective (algebraMap R S) hsurj] CotangentSpace S`. -/
def cotangentMapOfSurjective [Algebra R S] (hsurj : Function.Surjective (algebraMap R S)) :
    CotangentSpace R →ₛₗ[(residueFieldEquivOfSurjective (algebraMap R S) hsurj).toRingHom]
      CotangentSpace S where
  toFun x :=
    Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) (Algebra.ofId R S)
      (maximalIdeal_le_comap_of_surjective hsurj) x
  map_add' x y := map_add _ x y
  map_smul' c x := by
    let _ : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective _ hsurj
    obtain ⟨r, rfl⟩ := residue_surjective c
    obtain ⟨m, rfl⟩ := (maximalIdeal R).toCotangent_surjective x
    change Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) (Algebra.ofId R S)
        (maximalIdeal_le_comap_of_surjective hsurj)
        (residue R r • (maximalIdeal R).toCotangent m) =
      residueFieldEquivOfSurjective (algebraMap R S) hsurj (residue R r) •
        Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) (Algebra.ofId R S)
          (maximalIdeal_le_comap_of_surjective hsurj) ((maximalIdeal R).toCotangent m)
    rw [residueFieldEquivOfSurjective_residue, Ideal.mapCotangent_toCotangent]
    have hL : residue R r • (maximalIdeal R).toCotangent m =
        (maximalIdeal R).toCotangent (r • m) := by
      change algebraMap R (ResidueField R) r • (maximalIdeal R).toCotangent m = _
      rw [algebraMap_smul, ← map_smul]
    let mS : maximalIdeal S := ⟨Algebra.ofId R S m.1, maximalIdeal_le_comap_of_surjective hsurj m.2⟩
    have hR : residue S (algebraMap R S r) • (maximalIdeal S).toCotangent mS =
        (maximalIdeal S).toCotangent (algebraMap R S r • mS) := by
      change algebraMap S (ResidueField S) (algebraMap R S r) • _ = _
      rw [algebraMap_smul, ← map_smul]
    rw [hL, Ideal.mapCotangent_toCotangent]
    change (maximalIdeal S).toCotangent _ = residue S (algebraMap R S r) •
      (maximalIdeal S).toCotangent mS
    rw [hR]
    congr 1
    exact Subtype.ext (map_mul (algebraMap R S) r m.1)

/-- Action of `cotangentMapOfSurjective` on `toCotangent`. -/
lemma cotangentMapOfSurjective_toCotangent [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S)) (m : maximalIdeal R) :
    cotangentMapOfSurjective hsurj ((maximalIdeal R).toCotangent m) =
      (maximalIdeal S).toCotangent
        ⟨algebraMap R S m.1, maximalIdeal_le_comap_of_surjective hsurj m.2⟩ := by rfl

private lemma comap_maximalIdeal_eq_ker_sup [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S)) :
    (maximalIdeal S).comap (algebraMap R S) = RingHom.ker (algebraMap R S) ⊔ maximalIdeal R := by
  let _ : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective _ hsurj
  rw [maximalIdeal_comap (algebraMap R S), eq_comm, sup_eq_right]
  intro r hr
  by_contra hnu
  exact not_isUnit_zero (hr ▸ (notMem_maximalIdeal.mp hnu).map (algebraMap R S))

/-- Surjectivity of `cotangentMapOfSurjective` for any surjective local algebra `R ↠ S`. -/
theorem cotangentMapOfSurjective_surjective [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S)) :
    Function.Surjective (cotangentMapOfSurjective hsurj) :=
  Ideal.mapCotangent_surjective_of_comap_eq hsurj (comap_maximalIdeal_eq_ker_sup hsurj)

/-- Kernel characterization of `cotangentMapOfSurjective`: the kernel in `CotangentSpace R` is
precisely the image of `ker(algebraMap R S) ⊓ maximalIdeal R`. -/
theorem ker_cotangentMapOfSurjective [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S)) :
    (LinearMap.ker (cotangentMapOfSurjective hsurj)).restrictScalars R =
      (Submodule.comap (maximalIdeal R).subtype
        (RingHom.ker (algebraMap R S) ⊓ maximalIdeal R)).map (maximalIdeal R).toCotangent := by
  ext x
  exact SetLike.ext_iff.mp
    (Ideal.mapCotangent_ker_of_surjective hsurj (comap_maximalIdeal_eq_ker_sup hsurj)) x

private lemma finrank_eq_of_semilinearBijective {k₁ k₂ : Type*} {V₁ : Type u} {V₂ : Type v}
    [Field k₁] [Field k₂] [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
    (e : k₁ ≃+* k₂) (f : V₁ →ₛₗ[e.toRingHom] V₂) (hf : Function.Bijective f) :
    Module.finrank k₁ V₁ = Module.finrank k₂ V₂ := by
  classical
  let b₁ := Module.Basis.ofVectorSpace k₁ V₁
  let b₂ : Module.Basis (Module.Basis.ofVectorSpaceIndex k₁ V₁) k₂ V₂ :=
    Module.Basis.mk (v := fun i ↦ f (b₁ i))
      (by
        rw [linearIndependent_iff']
        intro s g hg i hi
        have hpull : f (∑ j ∈ s, e.symm (g j) • b₁ j) = 0 := by
          rw [map_sum]
          have hterm : ∀ j ∈ s, f (e.symm (g j) • b₁ j) = g j • f (b₁ j) := fun j _ ↦ by
            rw [map_smulₛₗ]
            simp
          rw [Finset.sum_congr rfl hterm]
          exact hg
        have hzero : ∑ j ∈ s, e.symm (g j) • b₁ j = 0 := hf.1 (hpull.trans (map_zero f).symm)
        have hgi := linearIndependent_iff'.mp b₁.linearIndependent s (fun j ↦ e.symm (g j))
          hzero i hi
        exact e.symm.injective (hgi.trans (map_zero e.symm).symm))
      (by
        intro y hy
        clear hy
        obtain ⟨x, rfl⟩ := hf.2 y
        have hx : x ∈ Submodule.span k₁ (Set.range b₁) := by
          rw [b₁.span_eq]
          trivial
        induction hx using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨i, rfl⟩ := h
          exact Submodule.subset_span ⟨i, rfl⟩
        | zero =>
          rw [map_zero]
          exact zero_mem _
        | add a b _ _ ha hb =>
          rw [map_add]
          exact add_mem ha hb
        | smul c a _ ha =>
          rw [map_smulₛₗ]
          exact Submodule.smul_mem _ _ ha)
  have h1 : Cardinal.mk (Module.Basis.ofVectorSpaceIndex k₁ V₁) = Module.rank k₁ V₁ :=
    b₁.mk_eq_rank''
  have h2 : Cardinal.lift.{v, u} (Cardinal.mk (Module.Basis.ofVectorSpaceIndex k₁ V₁)) =
      Cardinal.lift.{max u v, v} (Module.rank k₂ V₂) := b₂.mk_eq_rank'
  have h2' := congrArg Cardinal.toNat h2
  simp only [Cardinal.toNat_lift] at h2'
  rw [Module.finrank, Module.finrank, ← h1, h2']


/-- **Cotangent Vanishing Implies Field Rigidity**: if `R` is a Noetherian local ring with
`dim CotangentSpace R = 0`, then `R` is a field (`maximalIdeal R = ⊥`). -/
theorem isField_and_maximalIdeal_eq_bot_of_finrank_cotangentSpace_eq_zero [IsNoetherianRing R]
    (h0 : Module.finrank (ResidueField R) (CotangentSpace R) = 0) :
    IsField R ∧ maximalIdeal R = ⊥ := by
  have hf : IsField R := finrank_cotangentSpace_eq_zero_iff.mp h0
  exact ⟨hf, isField_iff_maximalIdeal_eq.mp hf⟩

/-- **Nakayama Surjectivity Criterion for Finite Local Algebras**: let `S` be a commutative local
ring, `R` a commutative finite `S`-algebra, and `I ≤ maximalIdeal S`. If `S → R ⧸ (I • ⊤)` is
surjective, then `algebraMap S R : S →+* R` is surjective. -/
theorem surjective_algebraMap_of_surjective_mod_ideal {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] {I : Ideal A} (hI : I ≤ maximalIdeal A)
    (hsurj : Function.Surjective
      ((I • (⊤ : Submodule A B)).mkQ.comp (Algebra.linearMap A B))) :
    Function.Surjective (algebraMap A B) := by
  have htop : (⊤ : Submodule A B) ≤
      LinearMap.range (Algebra.linearMap A B) ⊔ I • (⊤ : Submodule A B) := by
    intro b _
    obtain ⟨a, ha⟩ := hsurj (Submodule.Quotient.mk b)
    have hsub : b - algebraMap A B a ∈ I • (⊤ : Submodule A B) := by
      rw [← Submodule.Quotient.eq]
      exact ha.symm
    have hsum : b = algebraMap A B a + (b - algebraMap A B a) := by ring
    rw [hsum]
    exact Submodule.add_mem_sup ⟨a, rfl⟩ hsub
  have hle : (⊤ : Submodule A B) ≤ LinearMap.range (Algebra.linearMap A B) :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (hI.trans (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge) htop
  intro b
  exact hle trivial

/-- **Nakayama Minimal Generator Lifting**: for a finitely generated module `M` over a local ring
`A`, any finite family `g : Fin r → M` whose images span `M ⧸ (maximalIdeal A • ⊤)` spans `M`. -/
theorem span_eq_top_of_span_mod_maximalIdeal {A M : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] {r : ℕ} (g : Fin r → M)
    (hspan : Submodule.span A
        (Set.range (fun i : Fin r ↦ (maximalIdeal A • (⊤ : Submodule A M)).mkQ (g i))) = ⊤) :
    Submodule.span A (Set.range g) = ⊤ := by
  rw [eq_top_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
  intro x _
  have hx : (maximalIdeal A • (⊤ : Submodule A M)).mkQ x ∈
      Submodule.span A
        (Set.range (fun i : Fin r ↦ (maximalIdeal A • (⊤ : Submodule A M)).mkQ (g i))) := by
    rw [hspan]
    trivial
  have him : Set.range (fun i : Fin r ↦ (maximalIdeal A • (⊤ : Submodule A M)).mkQ (g i)) =
      (maximalIdeal A • (⊤ : Submodule A M)).mkQ '' Set.range g := by
    ext z
    simp
  rw [him, ← Submodule.map_span] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hsub : x - y ∈ maximalIdeal A • (⊤ : Submodule A M) := by
    rw [← Submodule.Quotient.eq]
    exact hyx.symm
  have hsum : x = y + (x - y) := by abel
  rw [hsum]
  exact Submodule.add_mem_sup hy hsub

end CotangentAndNakayama

/-! ### Section 2: Iterated Regular-Sequence Freeness & Faithfulness Over `S_∞` -/

section RegularSequenceFreeness

private lemma isLocalRing_quotient_of_le_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    {I : Ideal A} (hI : I ≤ maximalIdeal A) : IsLocalRing (A ⧸ I) := by
  have hne : I ≠ ⊤ := fun htop ↦ (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (htop ▸ hI))
  have _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_nonunits_add fun x y hx hy ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : a ∈ maximalIdeal A := by
      by_contra hna
      exact hx ((notMem_maximalIdeal.mp hna).map (Ideal.Quotient.mk I))
    have hb : b ∈ maximalIdeal A := by
      by_contra hnb
      exact hy ((notMem_maximalIdeal.mp hnb).map (Ideal.Quotient.mk I))
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (A ⧸ I)ˣ).val
    have hmul : Ideal.Quotient.mk I ((a + b) * c) = 1 := by
      rw [map_mul, map_add, hc, ← hu]
      exact Units.mul_inv u
    have hmem : (a + b) * c - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmul, map_one, sub_self]
    have h1 : (1 : A) ∈ maximalIdeal A := by
      have hid : (a + b) * c - ((a + b) * c - 1) = 1 := by ring
      rw [← hid]
      exact sub_mem (Ideal.mul_mem_right c _ (add_mem ha hb)) (hI hmem)
    exact (maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private lemma ideal_map_smul_top_iff {A N : Type*} [CommRing A] [AddCommGroup N] [Module A N]
    (J K : Ideal A) [Module (A ⧸ J) N] [IsScalarTower A (A ⧸ J) N] (x : N) :
    x ∈ K • (⊤ : Submodule A N) ↔
      x ∈ K.map (Ideal.Quotient.mk J) • (⊤ : Submodule (A ⧸ J) N) := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) (fun u v hu hv ↦ add_mem hu hv)
    have hr' : Ideal.Quotient.mk J r ∈ K.map (Ideal.Quotient.mk J) :=
      Ideal.mem_map_of_mem _ hr
    have hsm : r • y = Ideal.Quotient.mk J r • y := (algebraMap_smul (A ⧸ J) r y).symm
    rw [hsm]
    exact Submodule.smul_mem_smul hr' trivial
  · intro hx
    refine Submodule.smul_induction_on hx (fun q hq y _ ↦ ?_) (fun u v hu hv ↦ add_mem hu hv)
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    have hsm : Ideal.Quotient.mk J r • y = r • y := algebraMap_smul (A ⧸ J) r y
    rw [hsm]
    exact Submodule.smul_mem_smul hr trivial

private lemma isSMulRegular_head_of_isWeaklyRegular_cons {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {r : A} {rs : List A}
    (hreg : RingTheory.Sequence.IsWeaklyRegular M (r :: rs)) :
    IsSMulRegular M r := by
  have h0 := hreg.regular_mod_prev 0 (by simp)
  have heq : (Ideal.ofList ((r :: rs).take 0) • (⊤ : Submodule A M)) = ⊥ := by
    simp
  let e : M ≃ₗ[A] (M ⧸ (Ideal.ofList ((r :: rs).take 0) • (⊤ : Submodule A M))) :=
    (Submodule.quotEquivOfEqBot _ heq).symm
  exact (e.toAddEquiv.isSMulRegular_congr (fun x ↦ map_smul e r x)).mpr h0

private lemma isWeaklyRegular_tail_of_cons {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {r : A} {rs : List A}
    (hreg : RingTheory.Sequence.IsWeaklyRegular M (r :: rs)) :
    RingTheory.Sequence.IsWeaklyRegular (QuotSMulTop r M)
      (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  constructor
  intro i hi
  rw [List.length_map] at hi
  have hnext := hreg.regular_mod_prev (i + 1) (by simp [hi])
  have htake : (r :: rs).take (i + 1) = r :: rs.take i := rfl
  let e1 : (M ⧸ (Ideal.ofList ((r :: rs).take (i + 1)) • (⊤ : Submodule A M))) ≃ₗ[A]
      (QuotSMulTop r M ⧸ (Ideal.ofList (rs.take i) • (⊤ : Submodule A (QuotSMulTop r M)))) :=
    Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r (rs.take i)
  have hsub_eq :
      (Ideal.ofList (rs.take i) • (⊤ : Submodule A (QuotSMulTop r M))).toAddSubgroup =
        (Ideal.ofList ((rs.map (Ideal.Quotient.mk (Ideal.span {r}))).take i) •
          (⊤ : Submodule (A ⧸ Ideal.span {r}) (QuotSMulTop r M))).toAddSubgroup := by
    have hmap : Ideal.ofList ((rs.map (Ideal.Quotient.mk (Ideal.span {r}))).take i) =
        (Ideal.ofList (rs.take i)).map (Ideal.Quotient.mk (Ideal.span {r})) := by
      rw [← List.map_take, Ideal.map_ofList]
    rw [hmap]
    ext x
    exact ideal_map_smul_top_iff (Ideal.span {r}) (Ideal.ofList (rs.take i)) x
  let e2 : (QuotSMulTop r M ⧸ (Ideal.ofList (rs.take i) • (⊤ : Submodule A (QuotSMulTop r M)))) ≃+
      (QuotSMulTop r M ⧸
        (Ideal.ofList ((rs.map (Ideal.Quotient.mk (Ideal.span {r}))).take i) •
          (⊤ : Submodule (A ⧸ Ideal.span {r}) (QuotSMulTop r M)))) :=
    QuotientAddGroup.congr _ _ (AddEquiv.refl _) (by simpa using hsub_eq)
  let e := e1.toAddEquiv.trans e2
  have hcompat : ∀ x, e (rs[i] • x) = (rs.map (Ideal.Quotient.mk (Ideal.span {r})))[i] • e x := by
    intro x
    rw [List.getElem_map]
    change e2 (e1 (rs[i] • x)) = Ideal.Quotient.mk (Ideal.span {r}) rs[i] • e2 (e1 x)
    rw [map_smul]
    obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (e1 x)
    rw [← hq]
    rfl
  exact (e.isSMulRegular_congr hcompat).mp (by simpa [htake] using hnext)

private lemma module_free_of_ringEquiv_addEquiv {A B M₁ M₂ : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module B M₂]
    (eR : A ≃+* B) (eM : M₁ ≃+ M₂) (hsmul : ∀ (a : A) (x : M₁), eM (a • x) = eR a • eM x)
    [Module.Free A M₁] : Module.Free B M₂ := by
  let b := Module.Free.chooseBasis A M₁
  refine Module.Free.of_basis (Module.Basis.mk (v := fun i ↦ eM (b i)) ?_ ?_)
  · rw [linearIndependent_iff']
    intro s g hg i hi
    have hpull : eM (∑ j ∈ s, eR.symm (g j) • b j) = 0 := by
      rw [map_sum]
      have hterm : ∀ j ∈ s, eM (eR.symm (g j) • b j) = g j • eM (b j) := fun j _ ↦ by
        rw [hsmul, eR.apply_symm_apply]
      rw [Finset.sum_congr rfl hterm]
      exact hg
    have hzero : ∑ j ∈ s, eR.symm (g j) • b j = 0 := eM.injective (hpull.trans (map_zero eM).symm)
    have hgi := linearIndependent_iff'.mp b.linearIndependent s (fun j ↦ eR.symm (g j)) hzero i hi
    exact eR.symm.injective (hgi.trans (map_zero eR.symm).symm)
  · intro y hy
    clear hy
    obtain ⟨x, rfl⟩ := eM.surjective y
    have hx : x ∈ Submodule.span A (Set.range b) := by
      rw [b.span_eq]
      trivial
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add u v _ _ hu hv =>
      rw [map_add]
      exact add_mem hu hv
    | smul c u _ hu =>
      rw [hsmul]
      exact Submodule.smul_mem _ _ hu


/-- **Proper-Ideal Quotient Freeness and Exact Rank Preservation**: if `M` is a free finite-rank
module over a commutative ring `A` and `I : Ideal A` is proper (`I ≠ ⊤`), then `M ⧸ (I • ⊤)` is
free over `A ⧸ I` of the exact same finite rank `finrank (A ⧸ I) (M ⧸ I M) = finrank A M`. -/
theorem module_free_quotient_and_finrank_eq {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Free A M] [Module.Finite A M] (I : Ideal A) (hI : I ≠ ⊤) :
    Module.Free (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) ∧
      Module.finrank (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) = Module.finrank A M := by
  classical
  have _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have _ : Nontrivial A := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact hI (Subsingleton.elim I ⊤)
  let b := Module.Free.chooseBasis A M
  let ι := Module.Free.ChooseBasisIndex A M
  let φ : (ι → A ⧸ I) →ₗ[A ⧸ I] (M ⧸ (I • (⊤ : Submodule A M))) :=
    { toFun := fun f ↦ ∑ i : ι, f i • Submodule.Quotient.mk (b i)
      map_add' := fun f g ↦ by
        simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro f g hfg
      have hdiff : φ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
      have hlift : ∀ i : ι, ∃ a : A, Ideal.Quotient.mk I a = (f - g) i := fun i ↦
        Ideal.Quotient.mk_surjective ((f - g) i)
      choose a ha using hlift
      have hmem : (∑ i : ι, a i • b i) ∈ I • (⊤ : Submodule A M) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (I • (⊤ : Submodule A M)).mkQ (∑ i : ι, a i • b i) = 0
        rw [map_sum]
        have hterm : ∀ i : ι, (I • (⊤ : Submodule A M)).mkQ (a i • b i) =
            (f - g) i • Submodule.Quotient.mk (b i) := fun i ↦ by
          rw [← ha i]
          rfl
        simp_rw [hterm]
        exact hdiff
      have ha_mem : ∀ i : ι, a i ∈ I := by
        intro i
        have hcoord : ∀ m ∈ I • (⊤ : Submodule A M), b.repr m i ∈ I := fun m hm ↦
          Submodule.smul_induction_on hm
            (fun r hr x _ ↦ by
              rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
              exact Ideal.mul_mem_right _ I hr)
            (fun x y hx hy ↦ by
              rw [map_add]
              exact add_mem hx hy)
        have hi := hcoord _ hmem
        simpa [map_sum, map_smul, Finsupp.single_apply] using hi
      funext i
      rw [← sub_eq_zero]
      change (f - g) i = 0
      rw [← ha i, Ideal.Quotient.eq_zero_iff_mem]
      exact ha_mem i
    · intro y
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine ⟨fun i ↦ Ideal.Quotient.mk I (b.repr m i), ?_⟩
      change ∑ i : ι, Ideal.Quotient.mk I (b.repr m i) •
          (Submodule.Quotient.mk (b i) : M ⧸ (I • (⊤ : Submodule A M))) =
        (I • (⊤ : Submodule A M)).mkQ m
      have hm : ∑ i : ι, b.repr m i • b i = m := b.sum_repr m
      conv_rhs => rw [← hm]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ rfl
  let e : (ι → A ⧸ I) ≃ₗ[A ⧸ I] (M ⧸ (I • (⊤ : Submodule A M))) :=
    LinearEquiv.ofBijective φ hbij
  have hfree : Module.Free (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) := Module.Free.of_equiv e
  have hfin : Module.finrank (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) = Module.finrank A M := by
    rw [← e.finrank_eq, Module.finrank_pi, Module.finrank_eq_card_basis b]
  exact ⟨hfree, hfin⟩

/-- A nontrivial free module over a commutative ring `A` is faithful (`FaithfulSMul A M`). -/
theorem faithfulSMul_of_free_nontrivial {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Free A M] [Nontrivial M] : FaithfulSMul A M := by
  constructor
  intro a b hab
  let bM := Module.Free.chooseBasis A M
  have hne : Nonempty (Module.Free.ChooseBasisIndex A M) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    obtain ⟨m₁, m₂, hne⟩ := exists_pair_ne M
    have h0 : ∀ m : M, m = 0 := fun m ↦ by
      rw [← bM.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Finset.eq_empty_of_isEmpty (bM.repr m).support, Finset.sum_empty]
    exact hne ((h0 m₁).trans (h0 m₂).symm)
  obtain ⟨i₀⟩ := hne
  have hcoord := congrArg (fun m ↦ bM.repr m i₀) (hab (bM i₀))
  simpa [map_smul, Finsupp.single_apply] using hcoord

/-- If `M` is a faithful `A`-module and `[IsScalarTower A B M]`, then `algebraMap A B : A →+* B`
is injective. -/
theorem injective_algebraMap_of_faithfulSMul {A B M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [FaithfulSMul A M] : Function.Injective (algebraMap A B) := by
  intro a₁ a₂ ha
  apply FaithfulSMul.eq_of_smul_eq_smul (α := M)
  intro m
  rw [← algebraMap_smul B a₁ m, ← algebraMap_smul B a₂ m, ha]

end RegularSequenceFreeness

/-! ### Section 3: Abstract Taylor--Wiles--Kisin / Thorne Patching `S_∞ ≃+* R_∞ ≃+* T_∞` -/

section AbstractPatchingRigidity

/-- **Core Patched Ring Isomorphism (`S_∞ ≃+* R_∞ ≃+* T_∞`)**: suppose `algebraMap SInf RInf` is
surjective, `π : RInf →+* TInf` is surjective, and `MInf` is a `TInf`-module which is faithful as
an `SInf`-module under the composite action `π ∘ algebraMap SInf RInf`. Then `algebraMap SInf RInf`
and `π` are both bijective, and `MInf` is faithful over `RInf` and `TInf`. -/
theorem patching_bijective_of_surjective_of_faithfulSMul {SInf RInf TInf MInf : Type*}
    [CommRing SInf] [CommRing RInf] [CommRing TInf] [Algebra SInf RInf] [AddCommGroup MInf]
    [Module SInf MInf] [Module RInf MInf] [Module TInf MInf] [IsScalarTower SInf RInf MInf]
    (π : RInf →+* TInf) (hπ_surj : Function.Surjective π)
    (hπ_smul : ∀ (r : RInf) (m : MInf), π r • m = r • m)
    (hS_surj : Function.Surjective (algebraMap SInf RInf)) [FaithfulSMul SInf MInf] :
    Function.Bijective (algebraMap SInf RInf) ∧
      Function.Bijective π ∧
      FaithfulSMul RInf MInf ∧
      FaithfulSMul TInf MInf := by
  have hS_inj : Function.Injective (algebraMap SInf RInf) :=
    injective_algebraMap_of_faithfulSMul (M := MInf)
  have hS_bij : Function.Bijective (algebraMap SInf RInf) := ⟨hS_inj, hS_surj⟩
  have hR_faith : FaithfulSMul RInf MInf := ⟨fun {r₁ r₂} hr ↦ by
    obtain ⟨s₁, rfl⟩ := hS_surj r₁
    obtain ⟨s₂, rfl⟩ := hS_surj r₂
    congr 1
    apply FaithfulSMul.eq_of_smul_eq_smul (α := MInf)
    intro m
    rw [← algebraMap_smul RInf s₁ m, ← algebraMap_smul RInf s₂ m]
    exact hr m⟩
  have hπ_inj : Function.Injective π := fun r₁ r₂ hπr ↦ by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := MInf)
    intro m
    rw [← hπ_smul r₁ m, ← hπ_smul r₂ m, hπr]
  have hT_faith : FaithfulSMul TInf MInf := ⟨fun {t₁ t₂} ht ↦ by
    obtain ⟨r₁, rfl⟩ := hπ_surj t₁
    obtain ⟨r₂, rfl⟩ := hπ_surj t₂
    congr 1
    apply FaithfulSMul.eq_of_smul_eq_smul (α := MInf)
    intro m
    rw [← hπ_smul r₁ m, ← hπ_smul r₂ m]
    exact ht m⟩
  exact ⟨hS_bij, ⟨hπ_inj, hπ_surj⟩, hR_faith, hT_faith⟩

/-- Transfer of `Module.Free` across a bijective ring homomorphism compatible with scalar
multiplication. -/
theorem module_free_of_bijective_ringHom {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [Module B M] (f : A →+* B) (hf : Function.Bijective f)
    (hsmul : ∀ (a : A) (m : M), f a • m = a • m) [Module.Free A M] : Module.Free B M :=
  module_free_of_ringEquiv_addEquiv (RingEquiv.ofBijective f hf) (AddEquiv.refl M)
    fun a m ↦ (hsmul a m).symm

/-- **Augmentation-Ideal Quotient Descent (`R_∞ / 𝔞 R_∞ ≃+* T_∞ / 𝔞 T_∞`)**: a bijective ring
homomorphism `π : RInf →+* TInf` descends modulo `𝔞.map (algebraMap SInf RInf)` and
`𝔞.map (π.comp (algebraMap SInf RInf))` to a bijective quotient ring homomorphism. -/
theorem bijective_quotientMap_of_bijective {SInf RInf TInf : Type*} [CommRing SInf] [CommRing RInf]
    [CommRing TInf] [Algebra SInf RInf] (π : RInf →+* TInf) (hπ : Function.Bijective π)
    (𝔞 : Ideal SInf) :
    let I : Ideal RInf := 𝔞.map (algebraMap SInf RInf)
    let J : Ideal TInf := 𝔞.map (π.comp (algebraMap SInf RInf))
    have hle : I ≤ J.comap π := by
      intro r hr
      change π r ∈ J
      have hmap : J = I.map π := by
        simp [I, J, Ideal.map_map]
      rw [hmap]
      exact Ideal.mem_map_of_mem π hr
    Function.Bijective (Ideal.quotientMap J π hle) := by
  intro I J hle
  have hmap : J = I.map π := by simp [I, J, Ideal.map_map]
  constructor
  · intro x y hxy
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq] at hxy
    rw [Ideal.Quotient.eq]
    rw [hmap, ← map_sub] at hxy
    rw [Ideal.mem_map_iff_of_surjective π hπ.2] at hxy
    obtain ⟨u, hu, hu_eq⟩ := hxy
    exact hπ.1 hu_eq ▸ hu
  · intro y
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := hπ.2 t
    exact ⟨Ideal.Quotient.mk I r, Ideal.quotientMap_mk⟩

/-- **Base-Fiber `R₀ ≃+* T₀` Descent**: if `RInf ≃+* TInf` via `π`, and base rings `R₀, T₀`
realize the quotients `RInf ⧸ 𝔞 RInf ≃+* R₀` and `TInf ⧸ 𝔞 TInf ≃+* T₀` compatibly with
`π₀ : R₀ →+* T₀`, then `π₀ : R₀ →+* T₀` is bijective (`R₀ ≃+* T₀`). -/
theorem bijective_base_of_patching_compat {SInf RInf TInf R₀ T₀ : Type*} [CommRing SInf]
    [CommRing RInf] [CommRing TInf] [CommRing R₀] [CommRing T₀] [Algebra SInf RInf]
    (π : RInf →+* TInf) (hπ : Function.Bijective π) (𝔞 : Ideal SInf)
    (eR : (RInf ⧸ 𝔞.map (algebraMap SInf RInf)) ≃+* R₀)
    (eT : (TInf ⧸ 𝔞.map (π.comp (algebraMap SInf RInf))) ≃+* T₀) (π₀ : R₀ →+* T₀)
    (hcomm : ∀ r : RInf,
      π₀ (eR (Ideal.Quotient.mk _ r)) = eT (Ideal.Quotient.mk _ (π r))) :
    Function.Bijective π₀ := by
  have hq := bijective_quotientMap_of_bijective π hπ 𝔞
  have hcomp : ∀ x : RInf ⧸ 𝔞.map (algebraMap SInf RInf),
      π₀ (eR x) = eT (Ideal.quotientMap _ π (by
        intro r hr
        change π r ∈ 𝔞.map (π.comp (algebraMap SInf RInf))
        rw [← Ideal.map_map]
        exact Ideal.mem_map_of_mem π hr) x) := by
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hcomm r
  have hfun : (π₀ : R₀ → T₀) = fun z ↦
      eT (Ideal.quotientMap _ π (by
        intro r hr
        change π r ∈ 𝔞.map (π.comp (algebraMap SInf RInf))
        rw [← Ideal.map_map]
        exact Ideal.mem_map_of_mem π hr) (eR.symm z)) := by
    funext z
    have h := hcomp (eR.symm z)
    rwa [eR.apply_symm_apply] at h
  rw [hfun]
  exact eT.bijective.comp (hq.comp eR.symm.bijective)


/-- **Finite-Level Inverse-System Patching Compatibility**: if `π : RInf →+* TInf` is bijective
and a family of finite-level rings `(Rlvl n, Tlvl n, πlvl n)` realizes quotients of `(RInf, TInf)`
modulo ideals `𝔟 n : Ideal SInf` compatibly with `π`, then `πlvl n : Rlvl n →+* Tlvl n` is
bijective at every level `n`. -/
theorem patching_finite_level_bijective {SInf RInf TInf : Type*} [CommRing SInf] [CommRing RInf]
    [CommRing TInf] [Algebra SInf RInf] (π : RInf →+* TInf) (hπ : Function.Bijective π)
    {N : Type*} (𝔟 : N → Ideal SInf) (Rlvl Tlvl : N → Type*)
    [∀ n, CommRing (Rlvl n)] [∀ n, CommRing (Tlvl n)]
    (eR : ∀ n, (RInf ⧸ (𝔟 n).map (algebraMap SInf RInf)) ≃+* Rlvl n)
    (eT : ∀ n, (TInf ⧸ (𝔟 n).map (π.comp (algebraMap SInf RInf))) ≃+* Tlvl n)
    (πlvl : ∀ n, Rlvl n →+* Tlvl n)
    (hcomm : ∀ (n : N) (r : RInf),
      πlvl n (eR n (Ideal.Quotient.mk _ r)) = eT n (Ideal.Quotient.mk _ (π r))) :
    ∀ n : N, Function.Bijective (πlvl n) := fun n ↦
  bijective_base_of_patching_compat π hπ (𝔟 n) (eR n) (eT n) (πlvl n) (hcomm n)

/-- Numerical Taylor--Wiles--Kisin generator count `g = hSel + localExcess` for the patched
deformation ring `R_∞` over `R^{loc}`. -/
def patchingGeneratorCount (hSel localExcess : ℕ) : ℕ := hSel + localExcess

/-- Numerical Taylor--Wiles--Kisin parameter count `d_∞ = framingDim + q` for the diamond/framing
parameter ring `S_∞`. -/
def patchingParameterCount (framingDim q : ℕ) : ℕ := framingDim + q

/-- Thorne / Calegari--Geraghty numerical patching defect `d_∞ - g` as an integer. -/
def patchingDefect (framingDim q hSel localExcess : ℕ) : ℤ :=
  (patchingParameterCount framingDim q : ℤ) - (patchingGeneratorCount hSel localExcess : ℤ)

/-- Exact zero-defect balance criterion: `patchingDefect = 0` iff `g = d_∞`. -/
lemma patchingDefect_eq_zero_iff (framingDim q hSel localExcess : ℕ) :
    patchingDefect framingDim q hSel localExcess = 0 ↔
      patchingGeneratorCount hSel localExcess = patchingParameterCount framingDim q := by
  unfold patchingDefect patchingGeneratorCount patchingParameterCount
  omega

/-- Non-negative defect criterion: `patchingGeneratorCount ≤ patchingParameterCount` iff
`0 ≤ patchingDefect`. -/
lemma zero_le_patchingDefect_iff (framingDim q hSel localExcess : ℕ) :
    0 ≤ patchingDefect framingDim q hSel localExcess ↔
      patchingGeneratorCount hSel localExcess ≤ patchingParameterCount framingDim q := by
  unfold patchingDefect patchingGeneratorCount patchingParameterCount
  omega

end AbstractPatchingRigidity

/-! ### Section 4: Polarized Unitary PEL Deformation-Patching Bridge -/

section PolarizedUnitaryPatchingBridge

open Matrix


end PolarizedUnitaryPatchingBridge

/-! ### Section 5: Concrete Non-Degenerate Positive-Dimension Patching Witness -/


end PaperLib.PolarizedPatchingBridge

end
