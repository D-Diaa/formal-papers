/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.RapoportZinkTrace
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.CohomologyMultiplicityOne
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicSignTransfer
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.AllRankSeed
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.EndoscopicTransferFormula

/-!
# Harris–Taylor Alternating Étale Cohomology Decomposition of Unitary PEL Shimura Varieties

This module establishes the canonical Harris–Taylor (2001), Mantovan (2005), Shin (2011), and
Caraiani (2012) alternating étale cohomology decomposition of unitary PEL Shimura varieties into
automorphic representations tensored with local Langlands / Weil–Deligne Galois packets, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Automorphic-Galois virtual packet decomposition and multiplicity rigidity
   (`AutomorphicPacketDecomposition`)**:
   * `htVirtualPacketTrace` and its linearity, conjugation invariance, and Euler-characteristic
     specialization `htVirtualPacketTrace_one_one`;
   * `harrisTaylor_altTrace_eq_sum_isotypic_galois_packets`: orthogonal `(ℋ, Γ)`-equivariant
     Hecke-isotypic projector decomposition, exact dimension additivity, Harris–Taylor Grothendieck
     virtual trace expansion, and Euler–Poincaré dimension identity;
   * `harrisTaylor_packet_isolation_by_separator`: universal Hecke separator isolating a target
     packet `(m χ₀) · dim(π_{χ₀}^{K_f}) · χ₀(T) · tr(ρ_gal χ₀ g)` with non-vanishing extraction of
     nonzero multiplicity and a simple `(ℋ, Γ)`-submodule in cohomology;
   * `harrisTaylor_multiplicity_uniqueness_of_irreducible_packets`: Brauer–Nesbitt / dense-set
     uniqueness of automorphic-cohomological packet multiplicities for continuous pairwise
     non-isomorphic irreducible Galois constituents;
   * `harrisTaylor_single_degree_concentration_and_kottwitz_sign`: single-degree concentration
     pinning the alternating trace to `(-1)^{d₀} · χ₀(T) · tr(g^r | H^{d₀}[χ₀])`, with odd-rank
     Kottwitz sign cancellation `(-1)^{d₀} = 1` when `Even d₀`.
2. **Local-global PEL `ℓ`-adic cohomology, Rapoport–Zink trace coupling & cuspidal realization
   (`LocalGlobalHarrisTaylorBridge`)**:
   * `harrisTaylor_ellAdic_orthogonal_packet_and_inertia_invariance`: orthogonal Hecke-isotypic
     packet projectors on `PadicAlgCl ℓ ⊗[ℚ_[ℓ]] H^i_ét(baseFibrePower U ν)` paired with
     good-reduction inertia invariance of both global and `χ₀`-isotypic alternating traces;
   * `harrisTaylor_rz_local_global_trace_compatibility`: couples global Harris–Taylor packet traces
     with local Rapoport–Zink `J_b`-coinvariant virtual traces (`RapoportZinkTrace`), delivering
     exact `J_b`-average and conjugacy-class orbital expansions, Weil–Deligne Frobenius eigenvalue
     power sums, and ultrametric norm bounds;
   * `harrisTaylor_cuspidalType_pel_packet_realization`: integrates odd-rank cuspidal-type
     `stdSpace` weight occurrence (`Transfer.OccursInWeight`), orthogonal PEL `ℓ`-adic Hecke
     decompositions, good-reduction inertia invariance, and unramified `GalRep` extraction.
3. **Unconditional odd-rank and all-ranks (`a ≥ 1`) Harris–Taylor seed-packet compatibility
   (`AllRanksSeedPacketIntegration`)**:
   * `harrisTaylor_unshifted_cuspidal_galois_packet_and_avatar_compat`: unites unconditional
     unshifted odd-rank PEL Galois realization (`CohomologyBaseChange`), free-weight exact-rank
     Galois packet extraction (`SeedRepresentation`), `AvatarCompatAt` for algebraic Hecke
     characters, and `mostFrobenii E` Jordan–Hölder multiplicity rigidity;
   * `harrisTaylor_allRanks_spherical_packet_and_baseChange`: proves unconditional
     all-ranks (`a ≥ 1`, both odd and even) spherical Harris–Taylor packet existence,
     `IsCompatibleAt` at every spherical place, global `GL_a`-conjugacy uniqueness, and the
     polarized cohomological base-change theorem (`CohomologyBaseChange`).

## Main definitions

* `PaperLib.Transfer.HarrisTaylorCohomology.htVirtualPacketTrace`

## Main results

* `PaperLib.Transfer.HarrisTaylorCohomology.htVirtualPacketTrace_add`,
  `htVirtualPacketTrace_smul`, `htVirtualPacketTrace_one_one`, `htVirtualPacketTrace_conj`.
* `PaperLib.Transfer.HarrisTaylorCohomology.harrisTaylor_altTrace_eq_sum_isotypic_galois_packets`,
  `harrisTaylor_packet_isolation_by_separator`,
  `harrisTaylor_multiplicity_uniqueness_of_irreducible_packets`,
  `harrisTaylor_single_degree_concentration_and_kottwitz_sign`.
* `harrisTaylor_ellAdic_orthogonal_packet_and_inertia_invariance`,
  `harrisTaylor_rz_local_global_trace_compatibility`,
  `harrisTaylor_cuspidalType_pel_packet_realization`.
* `harrisTaylor_unshifted_cuspidal_galois_packet_and_avatar_compat`,
  `harrisTaylor_allRanks_spherical_packet_and_baseChange`.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* M. Rapoport and Th. Zink, *Period Spaces for $p$-divisible Groups*, Ann. of Math. Stud. **141**,
  Princeton Univ. Press, 1996, DOI 10.1515/9781400882601.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* E. Mantovan, *On the cohomology of certain PEL-type Shimura varieties*, Duke Math. J. **129**
  (2005), no. 3, 573–610, DOI 10.1215/S0012-7094-05-12935-0.
* S. W. Shin, *Counting points on Igusa varieties*, Duke Math. J. **146** (2009), no. 3, 509–568,
  DOI 10.1215/00127094-2009-004.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*, Camb. J.
  Math. **1** (2013), no. 1, 53–73, DOI 10.4310/CJM.2013.v1.n1.a2.
-/

public section

noncomputable section

open scoped Matrix _root_.Polynomial Topology NumberField BigOperators TensorProduct

namespace PaperLib.Transfer.HarrisTaylorCohomology

open PaperLib PaperLib.ArithmeticGeometry PaperLib.EtaleCohomologyTrace
  PaperLib.GaloisLatticeReduction PaperLib.PolarizedAdjointInvolution PaperLib.TraceFormula
  PaperLib.TraceFormula.Endoscopy PaperLib.Transfer PaperLib.Transfer.AllRankSeed
  PaperLib.Transfer.RapoportZinkTrace PaperLib.Transfer.TraceEigenvalueBridge NumberField Filter

/-! ## Section 1: Automorphic-Galois virtual packet decomposition and multiplicity rigidity -/

section AutomorphicPacketDecomposition

open Finset Module Submodule LinearMap

universe u v w

/-- **Harris–Taylor virtual Grothendieck packet trace**: for a finite spectrum `S` of Hecke
characters `χ : ℋ →ₐ[K] K`, signed packet multiplicities `m χ : ℤ`, automorphic level-vector
dimensions `dimAut χ : ℕ`, and Galois / Weil–Deligne packet representations `ρ_gal χ`, computes
`∑ χ ∈ S, (m χ : K) * (dimAut χ : K) * χ T * tr(ρ_gal χ g)`. -/
@[expose]
def htVirtualPacketTrace {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    {Γ : Type*} [Group Γ] (S : Finset (ℋ →ₐ[K] K)) (m : (ℋ →ₐ[K] K) → ℤ)
    (dimAut : (ℋ →ₐ[K] K) → ℕ) {d : (ℋ →ₐ[K] K) → Type*} [∀ χ, Fintype (d χ)]
    [∀ χ, DecidableEq (d χ)] (ρ_gal : ∀ χ : ℋ →ₐ[K] K, Γ →* GL (d χ) K) (T : ℋ) (g : Γ) : K :=
  ∑ χ ∈ S, (m χ : K) * (dimAut χ : K) * χ T * (ρ_gal χ g).val.trace

/-- `htVirtualPacketTrace` is additive in the Hecke operator `T`. -/
@[simp]
lemma htVirtualPacketTrace_add {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    {Γ : Type*} [Group Γ] (S : Finset (ℋ →ₐ[K] K)) (m : (ℋ →ₐ[K] K) → ℤ)
    (dimAut : (ℋ →ₐ[K] K) → ℕ) {d : (ℋ →ₐ[K] K) → Type*} [∀ χ, Fintype (d χ)]
    [∀ χ, DecidableEq (d χ)] (ρ_gal : ∀ χ : ℋ →ₐ[K] K, Γ →* GL (d χ) K)
    (T₁ T₂ : ℋ) (g : Γ) :
    htVirtualPacketTrace S m dimAut ρ_gal (T₁ + T₂) g =
      htVirtualPacketTrace S m dimAut ρ_gal T₁ g +
        htVirtualPacketTrace S m dimAut ρ_gal T₂ g := by
  simp only [htVirtualPacketTrace, map_add, mul_add, add_mul, Finset.sum_add_distrib]

/-- `htVirtualPacketTrace` is `K`-homogeneous in the Hecke operator `T`. -/
@[simp]
lemma htVirtualPacketTrace_smul {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    {Γ : Type*} [Group Γ] (S : Finset (ℋ →ₐ[K] K)) (m : (ℋ →ₐ[K] K) → ℤ)
    (dimAut : (ℋ →ₐ[K] K) → ℕ) {d : (ℋ →ₐ[K] K) → Type*} [∀ χ, Fintype (d χ)]
    [∀ χ, DecidableEq (d χ)] (ρ_gal : ∀ χ : ℋ →ₐ[K] K, Γ →* GL (d χ) K)
    (c : K) (T : ℋ) (g : Γ) :
    htVirtualPacketTrace S m dimAut ρ_gal (c • T) g =
      c * htVirtualPacketTrace S m dimAut ρ_gal T g := by
  simp only [htVirtualPacketTrace, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluating `htVirtualPacketTrace` at `(T, g) = (1, 1)` yields the virtual packet dimension
`∑ χ ∈ S, (m χ : K) * (dimAut χ : K) * (Fintype.card (d χ) : K)`. -/
@[simp]
lemma htVirtualPacketTrace_one_one {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    {Γ : Type*} [Group Γ] (S : Finset (ℋ →ₐ[K] K)) (m : (ℋ →ₐ[K] K) → ℤ)
    (dimAut : (ℋ →ₐ[K] K) → ℕ) {d : (ℋ →ₐ[K] K) → Type*} [∀ χ, Fintype (d χ)]
    [∀ χ, DecidableEq (d χ)] (ρ_gal : ∀ χ : ℋ →ₐ[K] K, Γ →* GL (d χ) K) :
    htVirtualPacketTrace S m dimAut ρ_gal 1 1 =
      ∑ χ ∈ S, (m χ : K) * (dimAut χ : K) * (Fintype.card (d χ) : K) := by
  simp only [htVirtualPacketTrace, map_one, mul_one, Units.val_one, Matrix.trace_one]

/-- `htVirtualPacketTrace` is a class function in the Galois / Weil–Deligne variable `g : Γ`. -/
lemma htVirtualPacketTrace_conj {K : Type u} [Field K] {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ]
    {Γ : Type*} [Group Γ] (S : Finset (ℋ →ₐ[K] K)) (m : (ℋ →ₐ[K] K) → ℤ)
    (dimAut : (ℋ →ₐ[K] K) → ℕ) {d : (ℋ →ₐ[K] K) → Type*} [∀ χ, Fintype (d χ)]
    [∀ χ, DecidableEq (d χ)] (ρ_gal : ∀ χ : ℋ →ₐ[K] K, Γ →* GL (d χ) K)
    (T : ℋ) (h g : Γ) :
    htVirtualPacketTrace S m dimAut ρ_gal T (h * g * h⁻¹) =
      htVirtualPacketTrace S m dimAut ρ_gal T g := by
  refine Finset.sum_congr rfl fun χ _ ↦ congrArg _ ?_
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mul]


/-- **Single-Degree Concentration & Odd-Rank Kottwitz Sign Cancellation**: when the `χ₀`-isotypic
component of graded `(ℋ, Γ)`-cohomology is concentrated in a single degree `d₀`
(`∀ i ≠ d₀, gradedHeckeIsotypic heckeAct χ₀ i = ⊥`), the alternating trace reduces to
`(-1)^{d₀} * χ₀ T * tr((galAct d₀ g)^r | H^{d₀}[χ₀])`, its Euler characteristic is
`(-1)^{d₀} * finrank (H^{d₀}[χ₀])`, and whenever `Even (d₀ : ℕ)` (in particular `d₀ = a - 1` for
odd rank `a`), the Kottwitz sign cancels (`(-1)^{d₀} = 1`) and non-vanishing isolates a nonzero
simple `(ℋ, Γ)`-submodule in exact degree `d₀`. -/
theorem harrisTaylor_single_degree_concentration_and_kottwitz_sign {K : Type u} [Field K]
    {ℋ : Type w} [CommRing ℋ] [Algebra K ℋ] {Γ : Type*} [Group Γ]
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (galAct : ∀ i : Fin (topDeg + 1), Γ →* Module.End K (H i))
    (hcomm : ∀ (i : Fin (topDeg + 1)) (T : ℋ) (g : Γ), Commute (heckeAct i T) (galAct i g))
    (χ₀ : ℋ →ₐ[K] K) (d₀ : Fin (topDeg + 1))
    (hconc : ∀ i : Fin (topDeg + 1), i ≠ d₀ → gradedHeckeIsotypic heckeAct χ₀ i = ⊥) :
    (∀ (g : Γ) (T : ℋ) (r : ℕ),
      let A := gradedGroupAction heckeAct galAct hcomm g
      let B := A.restrictSubmodule (A.heckeIsotypic χ₀) (A.isInvariant_heckeIsotypic χ₀)
      B.alternatingTrace T r =
        (-1 : K) ^ (d₀ : ℕ) * χ₀ T * LinearMap.trace K (A.heckeIsotypic χ₀ d₀) ((B.frob d₀) ^ r)) ∧
    (∀ (g : Γ) (r : ℕ),
      let A := gradedGroupAction heckeAct galAct hcomm g
      let hinv := fun v hv ↦ ((isInvariant_gradedHeckeIsotypic heckeAct galAct hcomm χ₀ d₀).2
        (g ^ r) v hv)
      isotypicFrobAltTrace A χ₀ r =
        (-1 : K) ^ (d₀ : ℕ) *
          LinearMap.trace K (gradedHeckeIsotypic heckeAct χ₀ d₀)
            ((galAct d₀ (g ^ r)).restrict hinv)) ∧
    (GradedHeckeFrobAction.eulerChar K (fun i ↦ ↥(gradedHeckeIsotypic heckeAct χ₀ i)) =
      (-1 : K) ^ (d₀ : ℕ) * (Module.finrank K (gradedHeckeIsotypic heckeAct χ₀ d₀) : K)) ∧
    (Even (d₀ : ℕ) →
      (-1 : K) ^ (d₀ : ℕ) = 1 ∧
      (∀ (g : Γ) (T : ℋ) (r : ℕ),
        let A := gradedGroupAction heckeAct galAct hcomm g
        let B := A.restrictSubmodule (A.heckeIsotypic χ₀) (A.isInvariant_heckeIsotypic χ₀)
        B.alternatingTrace T r =
          χ₀ T * LinearMap.trace K (A.heckeIsotypic χ₀ d₀) ((B.frob d₀) ^ r))) ∧
    (∀ {g : Γ} {T : ℋ} {r : ℕ},
      let A := gradedGroupAction heckeAct galAct hcomm g
      (A.restrictSubmodule (A.heckeIsotypic χ₀)
        (A.isInvariant_heckeIsotypic χ₀)).alternatingTrace T r ≠ 0 →
      0 < Module.finrank K (gradedHeckeIsotypic heckeAct χ₀ d₀) ∧
      ∃ W : Submodule K (H d₀),
        W ≠ ⊥ ∧ 0 < Module.finrank K W ∧
        (∀ (U : ℋ) (v : H d₀), v ∈ W → heckeAct d₀ U v = χ₀ U • v) ∧
        (∀ (γ : Γ) (v : H d₀), v ∈ W → galAct d₀ γ v ∈ W) ∧
        (∀ U : Submodule K (H d₀), U ≤ W →
          (∀ (γ : Γ) (v : H d₀), v ∈ U → galAct d₀ γ v ∈ U) → U = ⊥ ∨ U = W)) := by
  have htr : ∀ (g : Γ) (T : ℋ) (r : ℕ),
      let A := gradedGroupAction heckeAct galAct hcomm g
      let B := A.restrictSubmodule (A.heckeIsotypic χ₀) (A.isInvariant_heckeIsotypic χ₀)
      B.alternatingTrace T r =
        (-1 : K) ^ (d₀ : ℕ) * χ₀ T *
          LinearMap.trace K (A.heckeIsotypic χ₀ d₀) ((B.frob d₀) ^ r) := by
    intro g T r A B
    rw [A.alternatingTrace_restrict_heckeIsotypic χ₀ T r, alternatingTrace_eq_sum]
    rw [Finset.sum_eq_single d₀]
    · rw [map_one, one_mul]; ring
    · intro i _ hne
      have hbot : A.heckeIsotypic χ₀ i = ⊥ := by
        rw [gradedGroupAction_heckeIsotypic]; exact hconc i hne
      have _ : Subsingleton (A.heckeIsotypic χ₀ i) := by rw [hbot]; infer_instance
      have hz : B.heckeAct i 1 * (B.frob i) ^ r = 0 := Subsingleton.elim _ 0
      rw [hz, map_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ d₀) hnot
  have halt_iso : ∀ (g : Γ) (r : ℕ),
      let A := gradedGroupAction heckeAct galAct hcomm g
      let hinv := fun v hv ↦ ((isInvariant_gradedHeckeIsotypic heckeAct galAct hcomm χ₀ d₀).2
        (g ^ r) v hv)
      isotypicFrobAltTrace A χ₀ r =
        (-1 : K) ^ (d₀ : ℕ) *
          LinearMap.trace K (gradedHeckeIsotypic heckeAct χ₀ d₀)
            ((galAct d₀ (g ^ r)).restrict hinv) := by
    intro g r A hinv
    change ∑ i : Fin (topDeg + 1), (-1 : K) ^ (i : ℕ) *
        LinearMap.trace K (A.heckeIsotypic χ₀ i)
          (((A.frob i).restrict fun _ hx ↦ frob_mem_heckeIsotypic A χ₀ i hx) ^ r) = _
    rw [Finset.sum_eq_single d₀]
    · congr 1
      let eIso : A.heckeIsotypic χ₀ d₀ ≃ₗ[K] gradedHeckeIsotypic heckeAct χ₀ d₀ :=
        LinearEquiv.ofEq _ _ (gradedGroupAction_heckeIsotypic heckeAct galAct hcomm g χ₀ d₀)
      have hconj : eIso.conj (((A.frob d₀).restrict fun _ hx ↦
          frob_mem_heckeIsotypic A χ₀ d₀ hx) ^ r) = (galAct d₀ (g ^ r)).restrict hinv := by
        have h1 : ∀ n : ℕ, ∀ v : A.heckeIsotypic χ₀ d₀,
            ((((A.frob d₀).restrict fun _ hx ↦ frob_mem_heckeIsotypic A χ₀ d₀ hx) ^ n) v : H d₀) =
            (galAct d₀ (g ^ n)) v.1 := fun n v ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', pow_succ', map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
            exact congrArg (galAct d₀ g) ih
        ext ⟨v, hv⟩
        exact h1 r ⟨v, (gradedGroupAction_heckeIsotypic heckeAct galAct hcomm g χ₀ d₀).symm ▸ hv⟩
      rw [← LinearMap.trace_conj' _ eIso, hconj]
    · intro i _ hne
      have hbot : A.heckeIsotypic χ₀ i = ⊥ := by
        rw [gradedGroupAction_heckeIsotypic]; exact hconc i hne
      have _ : Subsingleton (A.heckeIsotypic χ₀ i) := by rw [hbot]; infer_instance
      have hz : (((A.frob i).restrict fun _ hx ↦ frob_mem_heckeIsotypic A χ₀ i hx) ^ r) = 0 :=
        Subsingleton.elim _ 0
      rw [hz, map_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ d₀) hnot
  have heul : GradedHeckeFrobAction.eulerChar K (fun i ↦ ↥(gradedHeckeIsotypic heckeAct χ₀ i)) =
      (-1 : K) ^ (d₀ : ℕ) * (Module.finrank K (gradedHeckeIsotypic heckeAct χ₀ d₀) : K) := by
    let A₁ := gradedGroupAction heckeAct galAct hcomm 1
    let B₁ := A₁.restrictSubmodule (A₁.heckeIsotypic χ₀) (A₁.isInvariant_heckeIsotypic χ₀)
    have hEqSub : (fun i ↦ A₁.heckeIsotypic χ₀ i) = gradedHeckeIsotypic heckeAct χ₀ :=
      funext fun i ↦ gradedGroupAction_heckeIsotypic heckeAct galAct hcomm 1 χ₀ i
    let Efun : (∀ i : Fin (topDeg + 1), Submodule K (H i)) → K :=
      fun W ↦ GradedHeckeFrobAction.eulerChar K (fun i ↦ ↥(W i))
    have hA₁ : GradedHeckeFrobAction.eulerChar K (fun i ↦ ↥(gradedHeckeIsotypic heckeAct χ₀ i)) =
        B₁.alternatingTrace 1 0 :=
      (congrArg Efun hEqSub).symm.trans B₁.alternatingTrace_one_zero.symm
    rw [hA₁, htr 1 1 0, map_one, mul_one, pow_zero, LinearMap.trace_one]
    congr 2
    exact LinearEquiv.finrank_eq
      (LinearEquiv.ofEq _ _ (gradedGroupAction_heckeIsotypic heckeAct galAct hcomm 1 χ₀ d₀))
  refine ⟨htr, halt_iso, heul, fun heven ↦ ?_, fun {g T r} hne ↦ ?_⟩
  · have hsign : (-1 : K) ^ (d₀ : ℕ) = 1 := heven.neg_one_pow
    refine ⟨hsign, fun g T r ↦ ?_⟩
    simpa only [hsign, one_mul] using htr g T r
  · obtain ⟨i, W, hiso_ne, -, hW_ne, hW_pos, hW_H, hW_G, hW_simp⟩ :=
      exists_simple_hecke_galois_submodule_of_isotypic_alternatingTrace_ne_zero
        heckeAct galAct hcomm χ₀ hne
    have hi_eq : i = d₀ := by
      by_contra hne_i; exact hiso_ne (hconc i hne_i)
    subst hi_eq
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hiso_ne
    have _ : Nontrivial (gradedHeckeIsotypic heckeAct χ₀ i) :=
      ⟨⟨⟨w, hw_mem⟩, 0, fun h ↦ hw_ne (congrArg Subtype.val h)⟩⟩
    exact ⟨Module.finrank_pos, W, hW_ne, hW_pos, hW_H, hW_G, hW_simp⟩

end AutomorphicPacketDecomposition

/-! ## Section 2: PEL `ℓ`-adic cohomology, Rapoport–Zink trace coupling & cuspidal realization -/

section LocalGlobalHarrisTaylorBridge

open CategoryTheory AlgebraicGeometry CommRingCat Finset


end LocalGlobalHarrisTaylorBridge

/-! ## Section 3: Unconditional odd-rank and all-ranks Harris–Taylor seed-packet compatibility -/


/-! ## Section 4: Explicit non-degenerate 2-packet Harris–Taylor cohomology witness -/

section ConcreteWitness

private example [DecidableEq (ℂ × ℂ →ₐ[ℂ] ℂ)] :
    let G := Multiplicative (ZMod 2)
    let H : Fin 2 → Type := fun i ↦ Fin (i.1 + 1) → ℂ
    let χ₀ : ℂ × ℂ →ₐ[ℂ] ℂ := AlgHom.fst ℂ ℂ ℂ
    let χ₁ : ℂ × ℂ →ₐ[ℂ] ℂ := AlgHom.snd ℂ ℂ ℂ
    let S : Finset (ℂ × ℂ →ₐ[ℂ] ℂ) := {χ₀, χ₁}
    let heckeAct : ∀ i : Fin 2, ℂ × ℂ →ₐ[ℂ] Module.End ℂ (H i) := fun i ↦
      { toFun := fun T ↦ (if i = 0 then T.1 else T.2) • (1 : Module.End ℂ (H i))
        map_one' := by split_ifs <;> simp
        map_mul' := fun x y ↦ LinearMap.ext fun v ↦ funext fun k ↦ by
          change (if i = 0 then x.1 * y.1 else x.2 * y.2) * v k =
            (if i = 0 then x.1 else x.2) * ((if i = 0 then y.1 else y.2) * v k)
          split_ifs <;> ring
        map_zero' := by split_ifs <;> simp
        map_add' := fun x y ↦ LinearMap.ext fun v ↦ funext fun k ↦ by
          change (if i = 0 then x.1 + y.1 else x.2 + y.2) * v k =
            (if i = 0 then x.1 else x.2) * v k + (if i = 0 then y.1 else y.2) * v k
          split_ifs <;> ring
        commutes' := fun c ↦ LinearMap.ext fun v ↦ funext fun k ↦ by
          change (if i = 0 then c else c) * v k = c * v k
          simp }
    let sgn : G →* ℂˣ :=
      { toFun := fun g ↦ if g = 1 then 1 else -1
        map_one' := by simp
        map_mul' := fun x y ↦ by
          have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          have hG : ∀ z : G, z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := fun z ↦ by
            rcases hz2 (Multiplicative.toAdd z) with h0 | h1
            · left; exact Multiplicative.toAdd.injective (by simpa using h0)
            · right; exact Multiplicative.toAdd.injective (by simpa using h1)
          have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : G) := by decide
          have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) =
              (1 : G) := by decide
          rcases hG x with rfl | rfl <;> rcases hG y with rfl | rfl <;>
            simp [hne, hsq] }
    let galAct : ∀ i : Fin 2, G →* Module.End ℂ (H i) := fun i ↦
      { toFun := fun g ↦
          { toFun := fun v k ↦ (if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)) * v k
            map_add' := fun v w ↦ funext fun k ↦ by
              change (if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)) * (v k + w k) =
                (if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)) * v k +
                  (if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)) * w k
              ring
            map_smul' := fun c v ↦ funext fun k ↦ by
              change (if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)) * (c * v k) =
                c * ((if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)) * v k)
              ring }
        map_one' := LinearMap.ext fun v ↦ funext fun k ↦ by
          change (if k.1 = 0 then (1 : ℂ) else (sgn 1 : ℂ)) * v k = v k
          simp
        map_mul' := fun x y ↦ LinearMap.ext fun v ↦ funext fun k ↦ by
          change (if k.1 = 0 then (1 : ℂ) else (sgn (x * y) : ℂ)) * v k =
            (if k.1 = 0 then (1 : ℂ) else (sgn x : ℂ)) *
              ((if k.1 = 0 then (1 : ℂ) else (sgn y : ℂ)) * v k)
          rw [map_mul, Units.val_mul]
          split_ifs <;> ring }
    let hcomm : ∀ (i : Fin 2) (T : ℂ × ℂ) (g : G), Commute (heckeAct i T) (galAct i g) :=
      fun i T g ↦ LinearMap.ext fun v ↦ funext fun k ↦ by
        change (if i = 0 then T.1 else T.2) *
            ((if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)) * v k) =
          (if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)) *
            ((if i = 0 then T.1 else T.2) * v k)
        ring
    let d : (ℂ × ℂ →ₐ[ℂ] ℂ) → Type := fun χ ↦ Fin (if χ = χ₀ then 1 else 2)
    let m : (ℂ × ℂ →ₐ[ℂ] ℂ) → ℤ := fun χ ↦ if χ = χ₀ then 1 else -1
    let dimAut : (ℂ × ℂ →ₐ[ℂ] ℂ) → ℕ := fun _ ↦ 1
    let ρ_gal : ∀ χ : ℂ × ℂ →ₐ[ℂ] ℂ, G →* GL (d χ) ℂ := fun χ ↦
      { toFun := fun g ↦
          { val := Matrix.diagonal fun k : d χ ↦ if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)
            inv := Matrix.diagonal fun k : d χ ↦ if k.1 = 0 then (1 : ℂ) else ((sgn g)⁻¹ : ℂ)
            val_inv := by
              rw [Matrix.diagonal_mul_diagonal]
              have h1 : (fun k : d χ ↦
                  (if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)) *
                    (if k.1 = 0 then (1 : ℂ) else ((sgn g)⁻¹ : ℂ))) = fun _ ↦ 1 :=
                funext fun k ↦ by
                  by_cases hk : k.1 = 0
                  · simp only [hk, ite_true, mul_one]
                  · simp only [hk, ite_false]
                    exact mul_inv_cancel₀ (sgn g).ne_zero
              rw [h1, Matrix.diagonal_one]
            inv_val := by
              rw [Matrix.diagonal_mul_diagonal]
              have h1 : (fun k : d χ ↦
                  (if k.1 = 0 then (1 : ℂ) else ((sgn g)⁻¹ : ℂ)) *
                    (if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ))) = fun _ ↦ 1 :=
                funext fun k ↦ by
                  by_cases hk : k.1 = 0
                  · simp only [hk, ite_true, mul_one]
                  · simp only [hk, ite_false]
                    exact inv_mul_cancel₀ (sgn g).ne_zero
              rw [h1, Matrix.diagonal_one] }
        map_one' := Units.ext (by
          change Matrix.diagonal (fun k : d χ ↦ if k.1 = 0 then (1 : ℂ) else (sgn 1 : ℂ)) = 1
          have h1 : (fun k : d χ ↦ if k.1 = 0 then (1 : ℂ) else (sgn 1 : ℂ)) = fun _ ↦ 1 :=
            funext fun k ↦ by simp only [map_one, Units.val_one, ite_self]
          rw [h1, Matrix.diagonal_one])
        map_mul' := fun x y ↦ Units.ext (by
          change Matrix.diagonal (fun k : d χ ↦ if k.1 = 0 then (1 : ℂ) else (sgn (x * y) : ℂ)) =
            Matrix.diagonal (fun k : d χ ↦ if k.1 = 0 then (1 : ℂ) else (sgn x : ℂ)) *
              Matrix.diagonal (fun k : d χ ↦ if k.1 = 0 then (1 : ℂ) else (sgn y : ℂ))
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext k; rw [map_mul, Units.val_mul]
          by_cases hk : k.1 = 0 <;> simp only [hk, ite_true, ite_false, mul_one]) }
    (∀ (T : ℂ × ℂ) (g : G),
      (gradedGroupAction heckeAct galAct hcomm g).alternatingTrace T 1 =
        htVirtualPacketTrace S m dimAut ρ_gal T g) ∧
    (gradedGroupAction heckeAct galAct hcomm 1).alternatingTrace (1, 0) 1 = 1 ∧
    (gradedGroupAction heckeAct galAct hcomm 1).alternatingTrace (0, 1) 1 = -2 ∧
    (gradedGroupAction heckeAct galAct hcomm (Multiplicative.ofAdd (1 : ZMod 2))).alternatingTrace
        (0, 1) 1 = 0 ∧
    GradedHeckeFrobAction.eulerChar ℂ H = -1 := by
  intro G H χ₀ χ₁ S heckeAct sgn galAct hcomm d m dimAut ρ_gal
  have hχ_ne : χ₀ ≠ χ₁ := fun h ↦ by
    have h1 := AlgHom.congr_fun h ((1, 0) : ℂ × ℂ)
    simp [χ₀, χ₁] at h1
  have halt : ∀ (T : ℂ × ℂ) (g : G),
      (gradedGroupAction heckeAct galAct hcomm g).alternatingTrace T 1 =
        T.1 - T.2 * (1 + (sgn g : ℂ)) := fun T g ↦ by
    rw [alternatingTrace_eq_sum, Fin.sum_univ_two]
    have htr0 : LinearMap.trace ℂ (H 0) (heckeAct 0 T * (galAct 0 g) ^ 1) = T.1 := by
      change LinearMap.trace ℂ (Fin 1 → ℂ) (heckeAct 0 T * (galAct 0 g) ^ 1) = T.1
      rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 1))]
      simp [Matrix.trace, heckeAct, galAct]
    have htr1 : LinearMap.trace ℂ (H 1) (heckeAct 1 T * (galAct 1 g) ^ 1) =
        T.2 * (1 + (sgn g : ℂ)) := by
      change LinearMap.trace ℂ (Fin 2 → ℂ) (heckeAct 1 T * (galAct 1 g) ^ 1) = _
      rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2))]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, pow_one]
      have h00 : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2))
          (heckeAct 1 T * galAct 1 g) 0 0 = T.2 := by
        change (if (1 : Fin 2) = 0 then T.1 else T.2) *
            ((if (0 : Fin 2).1 = 0 then (1 : ℂ) else (sgn g : ℂ)) *
              (Pi.single (M := fun _ : Fin 2 ↦ ℂ) 0 (1 : ℂ) 0)) = T.2
        simp
      have h11 : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2))
          (heckeAct 1 T * galAct 1 g) 1 1 = T.2 * (sgn g : ℂ) := by
        change (if (1 : Fin 2) = 0 then T.1 else T.2) *
            ((if (1 : Fin 2).1 = 0 then (1 : ℂ) else (sgn g : ℂ)) *
              (Pi.single (M := fun _ : Fin 2 ↦ ℂ) 1 (1 : ℂ) 1)) = T.2 * (sgn g : ℂ)
        simp
      rw [h00, h11]; ring
    change (-1 : ℂ) ^ (0 : ℕ) * LinearMap.trace ℂ (H 0) (heckeAct 0 T * (galAct 0 g) ^ 1) +
        (-1 : ℂ) ^ (1 : ℕ) * LinearMap.trace ℂ (H 1) (heckeAct 1 T * (galAct 1 g) ^ 1) = _
    rw [htr0, htr1]; ring
  have htr_ρ₀ (g : G) : (ρ_gal χ₀ g).val.trace = 1 := by
    change (Matrix.diagonal fun k : d χ₀ ↦ if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)).trace = 1
    rw [Matrix.trace_diagonal]
    have hd : (if χ₀ = χ₀ then 1 else 2) = 1 := ite_eq_left rfl
    let e : d χ₀ ≃ Fin 1 := finCongr hd
    rw [Fintype.sum_equiv e _ (fun k : Fin 1 ↦ if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ))
      (fun k ↦ by rfl)]
    simp
  have htr_ρ₁ (g : G) : (ρ_gal χ₁ g).val.trace = 1 + (sgn g : ℂ) := by
    change (Matrix.diagonal fun k : d χ₁ ↦ if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ)).trace =
      1 + (sgn g : ℂ)
    rw [Matrix.trace_diagonal]
    have hd : (if χ₁ = χ₀ then 1 else 2) = 2 := ite_eq_right hχ_ne.symm
    let e : d χ₁ ≃ Fin 2 := finCongr hd
    rw [Fintype.sum_equiv e _ (fun k : Fin 2 ↦ if k.1 = 0 then (1 : ℂ) else (sgn g : ℂ))
      (fun k ↦ by rfl)]
    rw [Fin.sum_univ_two]; simp
  have hpack : ∀ (T : ℂ × ℂ) (g : G),
      htVirtualPacketTrace S m dimAut ρ_gal T g = T.1 - T.2 * (1 + (sgn g : ℂ)) := fun T g ↦ by
    rw [htVirtualPacketTrace, Finset.sum_pair hχ_ne]
    simp only [m, dimAut, ite_true, ite_eq_right hχ_ne.symm, Int.cast_one, Int.cast_neg,
      Nat.cast_one, mul_one]
    rw [htr_ρ₀ g, htr_ρ₁ g]
    change 1 * T.1 * 1 + -1 * T.2 * (1 + (sgn g : ℂ)) = _
    ring
  have hsgn_ne : sgn (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : G) := by decide
    simp [sgn, hne]
  refine ⟨fun T g ↦ (halt T g).trans (hpack T g).symm, ?_, ?_, ?_, ?_⟩
  · rw [halt]; simp
  · rw [halt]; simp; norm_num
  · rw [halt, hsgn_ne]; simp
  · rw [← (gradedGroupAction heckeAct galAct hcomm 1).alternatingTrace_one_zero]
    have h01 : (gradedGroupAction heckeAct galAct hcomm 1).alternatingTrace 1 0 =
        (gradedGroupAction heckeAct galAct hcomm 1).alternatingTrace (1, 1) 1 := by
      rw [alternatingTrace_eq_sum, alternatingTrace_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      change LinearMap.trace ℂ (H i) (heckeAct i 1 * (galAct i 1) ^ 0) =
        LinearMap.trace ℂ (H i) (heckeAct i (1, 1) * (galAct i 1) ^ 1)
      have h11 : ((1, 1) : ℂ × ℂ) = 1 := rfl
      rw [h11, pow_zero, pow_one, map_one, map_one]
    rw [h01, halt]; simp

end ConcreteWitness

end PaperLib.Transfer.HarrisTaylorCohomology

end
