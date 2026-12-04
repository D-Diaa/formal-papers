/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.KasparovBimodule.Defs
public import Mathlib.Topology.Homotopy.Path

/-!
# Operator Homotopy, Relatively Compact Perturbations, and Symmetrization

This module develops norm-continuous operator homotopy for odd Kasparov `(A, B)`-bimodules,
mirror compactness identities for `φ(a)(F - F*)` and `φ(a)(F² - 1)`, relatively compact
perturbations (including compact-ideal and self-adjoint specializations), and real-part
symmetrization `(φ, (2 : ℂ)⁻¹ • (F + F*))` together with explicit affine operator homotopies.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.CStarModule.KasparovBimodule.OperatorHomotopic`: norm-continuous operator homotopy
  over `unitInterval` between odd Kasparov `(A, B)`-bimodules on a Hilbert `C*`-module.
* `PaperLib.CStarModule.KasparovBimodule.perturb`,
  `PaperLib.CStarModule.KasparovBimodule.perturbPath`,
  `PaperLib.CStarModule.KasparovBimodule.perturbOfMemCompactIdeal`,
  `PaperLib.CStarModule.KasparovBimodule.perturbOfSelfAdjoint`: relatively compact perturbations
  and their affine operator paths.
* `PaperLib.CStarModule.KasparovBimodule.symmetrize`,
  `PaperLib.CStarModule.KasparovBimodule.symmetrizePath`: real-part symmetrization to a
  self-adjoint cycle and its affine operator path.

## Main results

* `PaperLib.CStarModule.KasparovBimodule.operatorHomotopic_iff_exists_path`,
  `PaperLib.CStarModule.KasparovBimodule.equivalence_operatorHomotopic`,
  `PaperLib.CStarModule.KasparovBimodule.OperatorHomotopic.conj`: path characterization,
  equivalence relation, and unitary-conjugation equivariance for operator homotopy.
* `PaperLib.CStarModule.KasparovBimodule.rep_mul_skew_mem_compactIdeal`,
  `PaperLib.CStarModule.KasparovBimodule.rep_mul_mul_self_sub_one_mem_compactIdeal`,
  `PaperLib.CStarModule.KasparovBimodule.rep_mul_mem_compactIdeal_of_isSelfAdjoint`: mirror
  compactness lemmas over involutive `⋆`-algebras.
* `PaperLib.CStarModule.KasparovBimodule.operatorHomotopic_perturb`,
  `PaperLib.CStarModule.KasparovBimodule.operatorHomotopic_perturbOfMemCompactIdeal`,
  `PaperLib.CStarModule.KasparovBimodule.operatorHomotopic_perturbOfSelfAdjoint`: affine operator
  homotopies for relatively compact perturbations.
* `PaperLib.CStarModule.KasparovBimodule.isSelfAdjointCycle_symmetrize`,
  `PaperLib.CStarModule.KasparovBimodule.symmetrize_eq_self`,
  `PaperLib.CStarModule.KasparovBimodule.operatorHomotopic_symmetrize`: self-adjointness,
  idempotence on self-adjoint cycles, and affine operator homotopy for real-part symmetrization.

## References

* G. G. Kasparov, *The operator K-functor and extensions of C*-algebras*, Izv. Akad. Nauk SSSR
  Ser. Mat. **44** (1980), no. 3, 571–636 (English transl.: Math. USSR-Izv. **16** (1981),
  no. 3, 513–572), DOI `10.1070/im1981v016n03abeh001320`.
* G. G. Kasparov, *Equivariant KK-theory and the Novikov conjecture*, Invent. Math. **91**
  (1988), no. 1, 147–201, DOI `10.1007/bf01404917`.
* B. Blackadar, *K-Theory for Operator Algebras*, Springer, New York (1986),
  DOI `10.1007/978-1-4613-9572-0`.
* K. K. Jensen and K. Thomsen, *Elements of KK-Theory*, Birkhäuser, Boston (1991),
  DOI `10.1007/978-1-4612-0449-7`.
* N. Higson, *Bivariant K-theory and the Novikov conjecture*, Geom. Funct. Anal. **10** (2000),
  no. 3, 563–581, DOI `10.1007/pl00001630`.
* P. D. Mitchener, *KK-Theory of C*-Categories and the Analytic Assembly Map*, K-Theory **26**
  (2002), no. 4, 307–344, DOI `10.1023/a:1020623132356`.

## Tags

kasparov bimodule, kk-theory, operator homotopy, compact perturbation, hilbert c*-module
-/

public section

open _root_.CStarModule
open _root_.CStarModule.KasparovBimodule

namespace PaperLib.CStarModule.KasparovBimodule

/-! ### Operator Homotopy of Odd Kasparov `(A, B)`-Bimodules -/

section OperatorHomotopy
variable {A B E : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- Operator homotopy of odd Kasparov `(A, B)`-bimodules `M₀` and `M₁` on `E`: `M₀.rep = M₁.rep`
and a norm-continuous path `F : C(unitInterval, AdjointableEnd B E)` from `M₀.operator` to
`M₁.operator` satisfying the three Kasparov compactness conditions at every `t : unitInterval`. -/
@[expose] def OperatorHomotopic (M₀ M₁ : KasparovBimodule A B E) : Prop :=
  M₀.rep = M₁.rep ∧ ∃ F : C(unitInterval, AdjointableEnd B E),
    F 0 = M₀.operator ∧ F 1 = M₁.operator ∧ ∀ (t : unitInterval) (a : A),
      (F t - star (F t)) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
      (F t * F t - 1) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
      F t * M₀.rep a - M₀.rep a * F t ∈ AdjointableEnd.compactIdeal B E

/-- Definitional expansion of `PaperLib.CStarModule.KasparovBimodule.OperatorHomotopic`. -/
lemma operatorHomotopic_def (M₀ M₁ : KasparovBimodule A B E) :
    OperatorHomotopic M₀ M₁ =
      (M₀.rep = M₁.rep ∧ ∃ F : C(unitInterval, AdjointableEnd B E),
        F 0 = M₀.operator ∧ F 1 = M₁.operator ∧ ∀ (t : unitInterval) (a : A),
          (F t - star (F t)) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
          (F t * F t - 1) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
          F t * M₀.rep a - M₀.rep a * F t ∈ AdjointableEnd.compactIdeal B E) := rfl

/-- Characterization of `OperatorHomotopic` in terms of a norm-continuous path of Fredholm
operators in `AdjointableEnd B E`. -/
@[grind =] lemma operatorHomotopic_iff {M₀ M₁ : KasparovBimodule A B E} :
    OperatorHomotopic M₀ M₁ ↔
      M₀.rep = M₁.rep ∧ ∃ F : C(unitInterval, AdjointableEnd B E),
        F 0 = M₀.operator ∧ F 1 = M₁.operator ∧ ∀ (t : unitInterval) (a : A),
          (F t - star (F t)) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
          (F t * F t - 1) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
          F t * M₀.rep a - M₀.rep a * F t ∈ AdjointableEnd.compactIdeal B E := Iff.rfl

/-- Characterization of `OperatorHomotopic` via `Path M₀.operator M₁.operator`. -/
theorem operatorHomotopic_iff_exists_path {M₀ M₁ : KasparovBimodule A B E} :
    OperatorHomotopic M₀ M₁ ↔
      M₀.rep = M₁.rep ∧ ∃ γ : Path M₀.operator M₁.operator, ∀ t : unitInterval,
        ∃ M : KasparovBimodule A B E, M.rep = M₀.rep ∧ M.operator = γ t := by
  refine ⟨fun ⟨hrep, F, h0, h1, hF⟩ ↦ ⟨hrep, ⟨F, h0, h1⟩, fun t ↦
    ⟨⟨M₀.rep, F t, fun a ↦ (hF t a).1, fun a ↦ (hF t a).2.1,
      fun a ↦ (hF t a).2.2⟩, rfl, rfl⟩⟩,
    fun ⟨hrep, γ, hγ⟩ ↦ ⟨hrep, γ.toContinuousMap, γ.source, γ.target, fun t a ↦ ?_⟩⟩
  obtain ⟨M, hMr, hMo⟩ := hγ t
  change (γ t - star (γ t)) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
    (γ t * γ t - 1) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
    γ t * M₀.rep a - M₀.rep a * γ t ∈ AdjointableEnd.compactIdeal B E
  rw [← hMo, ← hMr]
  exact ⟨M.skew_mem_compactIdeal a, M.mul_self_sub_one_mem_compactIdeal a,
    M.commutator_mem_compactIdeal a⟩

/-- Reflexivity of operator homotopy on odd Kasparov bimodules. -/
@[refl] theorem OperatorHomotopic.refl (M : KasparovBimodule A B E) : OperatorHomotopic M M :=
  ⟨rfl, ContinuousMap.const unitInterval M.operator, rfl, rfl, fun _ a ↦
    ⟨M.skew_mem_compactIdeal a, M.mul_self_sub_one_mem_compactIdeal a,
      M.commutator_mem_compactIdeal a⟩⟩

/-- Symmetry of operator homotopy on odd Kasparov bimodules via `Path.symm`. -/
@[symm] theorem OperatorHomotopic.symm {M₀ M₁ : KasparovBimodule A B E}
    (h : OperatorHomotopic M₀ M₁) : OperatorHomotopic M₁ M₀ := by
  obtain ⟨hrep, F, h0, h1, hF⟩ := h
  let γ : Path M₀.operator M₁.operator := ⟨F, h0, h1⟩
  refine ⟨hrep.symm, γ.symm.toContinuousMap, γ.symm.source, γ.symm.target, fun t a ↦ ?_⟩
  rw [← hrep]; exact hF (unitInterval.symm t) a

/-- Transitivity of operator homotopy on odd Kasparov bimodules via `Path.trans`. -/
@[trans] theorem OperatorHomotopic.trans {M₀ M₁ M₂ : KasparovBimodule A B E}
    (h₀₁ : OperatorHomotopic M₀ M₁) (h₁₂ : OperatorHomotopic M₁ M₂) : OperatorHomotopic M₀ M₂ := by
  obtain ⟨hrep₀₁, F₁, h₁0, h₁1, hF₁⟩ := h₀₁; obtain ⟨hrep₁₂, F₂, h₂0, h₂1, hF₂⟩ := h₁₂
  let γ₁ : Path M₀.operator M₁.operator := ⟨F₁, h₁0, h₁1⟩
  let γ₂ : Path M₁.operator M₂.operator := ⟨F₂, h₂0, h₂1⟩
  refine ⟨hrep₀₁.trans hrep₁₂, (γ₁.trans γ₂).toContinuousMap,
    (γ₁.trans γ₂).source, (γ₁.trans γ₂).target, fun t a ↦ ?_⟩
  change ((γ₁.trans γ₂) t - star ((γ₁.trans γ₂) t)) * M₀.rep a ∈
      AdjointableEnd.compactIdeal B E ∧
    ((γ₁.trans γ₂) t * (γ₁.trans γ₂) t - 1) * M₀.rep a ∈ AdjointableEnd.compactIdeal B E ∧
    (γ₁.trans γ₂) t * M₀.rep a - M₀.rep a * (γ₁.trans γ₂) t ∈ AdjointableEnd.compactIdeal B E
  rw [Path.trans_apply]; split_ifs
  · exact hF₁ _ a
  · rw [hrep₀₁]; exact hF₂ _ a

/-- `OperatorHomotopic` is an equivalence relation on `KasparovBimodule A B E`. -/
theorem equivalence_operatorHomotopic :
    Equivalence (OperatorHomotopic : KasparovBimodule A B E → KasparovBimodule A B E → Prop) :=
  ⟨OperatorHomotopic.refl, OperatorHomotopic.symm, OperatorHomotopic.trans⟩

/-- Operator homotopy is preserved under unitary conjugation. -/
theorem OperatorHomotopic.conj {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B E'] [CStarModule B E']
    {M₀ M₁ : KasparovBimodule A B E} (h : OperatorHomotopic M₀ M₁)
    (U : UnitaryEquiv B E E') : OperatorHomotopic (M₀.conj U) (M₁.conj U) := by
  obtain ⟨hrep, F, h0, h1, hF⟩ := h
  let cU : C(AdjointableEnd B E, AdjointableEnd B E') :=
    ⟨U.conjStarAlgEquiv, U.continuous_conjStarAlgEquiv⟩
  exact ⟨by rw [conj_rep, conj_rep, hrep], cU.comp F,
    by change U.conjStarAlgEquiv (F 0) = U.conjStarAlgEquiv M₀.operator; rw [h0],
    by change U.conjStarAlgEquiv (F 1) = U.conjStarAlgEquiv M₁.operator; rw [h1],
    fun t a ↦ AdjointableEnd.conjStarAlgEquiv_pair_compact U
      (hF t a).1 (hF t a).2.1 (hF t a).2.2⟩

end OperatorHomotopy

/-! ### Mirror Compactness, Perturbations, and Real-Part Symmetrization -/

section PerturbAndSymmetrize
variable {A B E : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [InvolutiveStar A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

private lemma add_skew_mem_compactIdeal
    (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E) {F K : AdjointableEnd B E}
    (hskew : ∀ a, (F - star F) * φ a ∈ AdjointableEnd.compactIdeal B E)
    (hK₁ : ∀ a, K * φ a ∈ AdjointableEnd.compactIdeal B E)
    (hK₂ : ∀ a, φ a * K ∈ AdjointableEnd.compactIdeal B E) (a : A) :
    (F + K - star (F + K)) * φ a ∈ AdjointableEnd.compactIdeal B E := by
  let I := AdjointableEnd.compactIdeal B E
  have hKstar : star K * φ a ∈ I := by
    have hs := AdjointableEnd.star_mem_compactIdeal_iff.mpr (hK₂ (star a))
    rwa [star_mul, map_star, star_star] at hs
  have heq : (F + K - star (F + K)) * φ a =
      (F - star F) * φ a + K * φ a - star K * φ a := by rw [star_add]; noncomm_ring
  rw [heq]; exact I.sub_mem (I.add_mem (hskew a) (hK₁ a)) hKstar

private lemma add_sq_mem_compactIdeal {F K T : AdjointableEnd B E}
    (hsq : (F * F - 1) * T ∈ AdjointableEnd.compactIdeal B E)
    (hcomm : F * T - T * F ∈ AdjointableEnd.compactIdeal B E)
    (hK : K * T ∈ AdjointableEnd.compactIdeal B E) :
    ((F + K) * (F + K) - 1) * T ∈ AdjointableEnd.compactIdeal B E := by
  let I := AdjointableEnd.compactIdeal B E
  have heq : ((F + K) * (F + K) - 1) * T =
      (F * F - 1) * T + F * (K * T) + (K * T) * F + K * (F * T - T * F) + K * (K * T) := by
    noncomm_ring
  rw [heq]
  exact I.add_mem (I.add_mem
    (I.add_mem (I.add_mem hsq (I.mul_mem_left _ _ hK)) (I.mul_mem_right _ _ hK))
    (I.mul_mem_left _ _ hcomm)) (I.mul_mem_left _ _ hK)

private lemma add_commutator_mem_compactIdeal {F K T : AdjointableEnd B E}
    (hcomm : F * T - T * F ∈ AdjointableEnd.compactIdeal B E)
    (hK₁ : K * T ∈ AdjointableEnd.compactIdeal B E)
    (hK₂ : T * K ∈ AdjointableEnd.compactIdeal B E) :
    (F + K) * T - T * (F + K) ∈ AdjointableEnd.compactIdeal B E := by
  let I := AdjointableEnd.compactIdeal B E
  have heq : (F + K) * T - T * (F + K) = (F * T - T * F) + K * T - T * K := by noncomm_ring
  rw [heq]; exact I.sub_mem (I.add_mem hcomm hK₁) hK₂

/-- Mirror skew-compactness: `φ(a) (F - F*) ∈ 𝓚_B(E)` for every `a : A`. -/
theorem rep_mul_skew_mem_compactIdeal (M : KasparovBimodule A B E) (a : A) :
    M.rep a * (M.operator - star M.operator) ∈ AdjointableEnd.compactIdeal B E := by
  have h1 := AdjointableEnd.star_mem_compactIdeal_iff.mpr (M.skew_mem_compactIdeal (star a))
  have h2 : M.rep a * (M.operator - star M.operator) =
      -star ((M.operator - star M.operator) * M.rep (star a)) := by
    rw [star_mul, map_star, star_star, star_sub, star_star, mul_sub, mul_sub, neg_sub]
  rw [h2]; exact (AdjointableEnd.compactIdeal B E).neg_mem h1

/-- Mirror square-defect compactness: `φ(a) (F² - 1) ∈ 𝓚_B(E)` for every `a : A`. -/
theorem rep_mul_mul_self_sub_one_mem_compactIdeal (M : KasparovBimodule A B E) (a : A) :
    M.rep a * (M.operator * M.operator - 1) ∈ AdjointableEnd.compactIdeal B E := by
  let I := AdjointableEnd.compactIdeal B E
  have h1 : (M.operator - star M.operator) * M.operator * M.rep (star a) ∈ I := by
    have heq : (M.operator - star M.operator) * M.operator * M.rep (star a) =
        ((M.operator - star M.operator) * M.rep (star a)) * M.operator +
          (M.operator - star M.operator) *
            (M.operator * M.rep (star a) - M.rep (star a) * M.operator) := by noncomm_ring
    rw [heq]
    exact I.add_mem (I.mul_mem_right _ _ (M.skew_mem_compactIdeal (star a)))
      (I.mul_mem_left _ _ (M.commutator_mem_compactIdeal (star a)))
  have h3 : (star M.operator * star M.operator - 1) * M.rep (star a) ∈ I := by
    have heq : (star M.operator * star M.operator - 1) * M.rep (star a) =
        (M.operator * M.operator - 1) * M.rep (star a) -
          (M.operator - star M.operator) * M.operator * M.rep (star a) -
          star M.operator * ((M.operator - star M.operator) * M.rep (star a)) := by noncomm_ring
    rw [heq]
    exact I.sub_mem (I.sub_mem (M.mul_self_sub_one_mem_compactIdeal (star a)) h1)
      (I.mul_mem_left _ _ (M.skew_mem_compactIdeal (star a)))
  have h4 := AdjointableEnd.star_mem_compactIdeal_iff.mpr h3
  rwa [star_mul, map_star, star_star, star_sub, star_mul, star_star, star_one] at h4

/-- Mirror relative compactness for a self-adjoint operator: if `K φ(a) ∈ 𝓚_B(E)` for every
`a : A`, then `φ(a) K ∈ 𝓚_B(E)` for every `a : A`. -/
lemma rep_mul_mem_compactIdeal_of_isSelfAdjoint (M : KasparovBimodule A B E)
    {K : AdjointableEnd B E} (hKsa : IsSelfAdjoint K)
    (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E) (a : A) :
    M.rep a * K ∈ AdjointableEnd.compactIdeal B E := by
  have hs := AdjointableEnd.star_mem_compactIdeal_iff.mpr (hK₁ (star a))
  rwa [star_mul, map_star, star_star, hKsa.star_eq] at hs

/-- Relatively compact perturbation `(φ, F + K)` of an odd Kasparov `(A, B)`-bimodule. -/
@[expose] def perturb (M : KasparovBimodule A B E) (K : AdjointableEnd B E)
    (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E)
    (hK₂ : ∀ a, M.rep a * K ∈ AdjointableEnd.compactIdeal B E) : KasparovBimodule A B E where
  rep := M.rep
  operator := M.operator + K
  skew_mem_compactIdeal a := by
    exact add_skew_mem_compactIdeal M.rep M.skew_mem_compactIdeal hK₁ hK₂ a
  mul_self_sub_one_mem_compactIdeal a := by
    exact add_sq_mem_compactIdeal (M.mul_self_sub_one_mem_compactIdeal a)
      (M.commutator_mem_compactIdeal a) (hK₁ a)
  commutator_mem_compactIdeal a := by
    exact add_commutator_mem_compactIdeal (M.commutator_mem_compactIdeal a) (hK₁ a) (hK₂ a)

@[simp, grind =] lemma perturb_rep (M : KasparovBimodule A B E) (K : AdjointableEnd B E)
    (hK₁ hK₂) : (perturb M K hK₁ hK₂).rep = M.rep := rfl

@[simp, grind =] lemma perturb_operator (M : KasparovBimodule A B E) (K : AdjointableEnd B E)
    (hK₁ hK₂) : (perturb M K hK₁ hK₂).operator = M.operator + K := rfl

/-- Affine path `t ↦ M.operator + (t : ℝ) • K` for relatively compact perturbations. -/
@[expose] noncomputable def perturbPath (M : KasparovBimodule A B E) (K : AdjointableEnd B E) :
    C(unitInterval, AdjointableEnd B E) where
  toFun t := M.operator + (t : ℝ) • K
  continuous_toFun := continuous_const.add (continuous_subtype_val.smul continuous_const)

/-- Definitional expansion of `PaperLib.CStarModule.KasparovBimodule.perturbPath`. -/
lemma perturbPath_def (M : KasparovBimodule A B E) (K : AdjointableEnd B E) :
    ⇑(perturbPath M K) = fun t : unitInterval ↦ M.operator + (t : ℝ) • K := rfl

@[simp, grind =] lemma perturbPath_apply (M : KasparovBimodule A B E) (K : AdjointableEnd B E)
    (t : unitInterval) : perturbPath M K t = M.operator + (t : ℝ) • K := rfl

/-- Along the affine perturbation path `t ↦ M.operator + t • K`, the three Kasparov defects
remain compact for every `t : unitInterval` and `a : A`. -/
lemma perturb_step_defects (M : KasparovBimodule A B E) (K : AdjointableEnd B E)
    (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E)
    (hK₂ : ∀ a, M.rep a * K ∈ AdjointableEnd.compactIdeal B E) (t : unitInterval) (a : A) :
    ((M.operator + (t : ℝ) • K) - star (M.operator + (t : ℝ) • K)) * M.rep a ∈
        AdjointableEnd.compactIdeal B E ∧
      ((M.operator + (t : ℝ) • K) * (M.operator + (t : ℝ) • K) - 1) * M.rep a ∈
        AdjointableEnd.compactIdeal B E ∧
      (M.operator + (t : ℝ) • K) * M.rep a - M.rep a * (M.operator + (t : ℝ) • K) ∈
        AdjointableEnd.compactIdeal B E := by
  have ht₁ : ∀ b, ((t : ℝ) • K) * M.rep b ∈ AdjointableEnd.compactIdeal B E := fun b ↦ by
    rw [← Complex.coe_smul, smul_mul_assoc, Complex.coe_smul]
    exact AdjointableEnd.real_smul_mem_compactIdeal (t : ℝ) (hK₁ b)
  have ht₂ : ∀ b, M.rep b * ((t : ℝ) • K) ∈ AdjointableEnd.compactIdeal B E := fun b ↦ by
    rw [← Complex.coe_smul, mul_smul_comm, Complex.coe_smul]
    exact AdjointableEnd.real_smul_mem_compactIdeal (t : ℝ) (hK₂ b)
  exact ⟨add_skew_mem_compactIdeal M.rep M.skew_mem_compactIdeal ht₁ ht₂ a,
    add_sq_mem_compactIdeal (M.mul_self_sub_one_mem_compactIdeal a)
      (M.commutator_mem_compactIdeal a) (ht₁ a),
    add_commutator_mem_compactIdeal (M.commutator_mem_compactIdeal a) (ht₁ a) (ht₂ a)⟩

/-- Any relatively compact perturbation `(φ, F + K)` is operator homotopic to `(φ, F)` via
`t ↦ F + t • K`. -/
theorem operatorHomotopic_perturb (M : KasparovBimodule A B E) (K : AdjointableEnd B E)
    (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E)
    (hK₂ : ∀ a, M.rep a * K ∈ AdjointableEnd.compactIdeal B E) :
    OperatorHomotopic M (perturb M K hK₁ hK₂) :=
  ⟨rfl, perturbPath M K, by simp, by simp, perturb_step_defects M K hK₁ hK₂⟩

/-- Perturbation of an odd Kasparov `(A, B)`-bimodule by `K ∈ AdjointableEnd.compactIdeal B E`. -/
@[expose] def perturbOfMemCompactIdeal (M : KasparovBimodule A B E) {K : AdjointableEnd B E}
    (hK : K ∈ AdjointableEnd.compactIdeal B E) : KasparovBimodule A B E :=
  perturb M K (fun a ↦ (AdjointableEnd.compactIdeal B E).mul_mem_right K (M.rep a) hK)
    (fun a ↦ (AdjointableEnd.compactIdeal B E).mul_mem_left (M.rep a) K hK)

@[simp, grind =] lemma perturbOfMemCompactIdeal_rep (M : KasparovBimodule A B E)
    {K : AdjointableEnd B E} (hK : K ∈ AdjointableEnd.compactIdeal B E) :
    (perturbOfMemCompactIdeal M hK).rep = M.rep := rfl

@[simp, grind =] lemma perturbOfMemCompactIdeal_operator (M : KasparovBimodule A B E)
    {K : AdjointableEnd B E} (hK : K ∈ AdjointableEnd.compactIdeal B E) :
    (perturbOfMemCompactIdeal M hK).operator = M.operator + K := rfl

/-- Perturbing an odd Kasparov bimodule by `K ∈ compactIdeal B E` gives an operator homotopy. -/
theorem operatorHomotopic_perturbOfMemCompactIdeal (M : KasparovBimodule A B E)
    {K : AdjointableEnd B E} (hK : K ∈ AdjointableEnd.compactIdeal B E) :
    OperatorHomotopic M (perturbOfMemCompactIdeal M hK) := operatorHomotopic_perturb M K _ _

/-- Perturbation by a self-adjoint `K` with `K φ(a) ∈ 𝓚_B(E)` for every `a : A`. -/
@[expose] def perturbOfSelfAdjoint (M : KasparovBimodule A B E) (K : AdjointableEnd B E)
    (hKsa : IsSelfAdjoint K) (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E) :
    KasparovBimodule A B E :=
  perturb M K hK₁ (rep_mul_mem_compactIdeal_of_isSelfAdjoint M hKsa hK₁)

@[simp, grind =] lemma perturbOfSelfAdjoint_rep (M : KasparovBimodule A B E)
    (K : AdjointableEnd B E) (hKsa hK₁) :
    (perturbOfSelfAdjoint M K hKsa hK₁).rep = M.rep := rfl

@[simp, grind =] lemma perturbOfSelfAdjoint_operator (M : KasparovBimodule A B E)
    (K : AdjointableEnd B E) (hKsa hK₁) :
    (perturbOfSelfAdjoint M K hKsa hK₁).operator = M.operator + K := rfl

/-- Perturbing by a self-adjoint relatively compact operator gives an operator homotopy. -/
theorem operatorHomotopic_perturbOfSelfAdjoint (M : KasparovBimodule A B E)
    (K : AdjointableEnd B E) (hKsa : IsSelfAdjoint K)
    (hK₁ : ∀ a, K * M.rep a ∈ AdjointableEnd.compactIdeal B E) :
    OperatorHomotopic M (perturbOfSelfAdjoint M K hKsa hK₁) :=
  operatorHomotopic_perturb M K hK₁ _

/-- Real-part symmetrization `(φ, (2 : ℂ)⁻¹ • (F + F*))` of an odd Kasparov bimodule. -/
@[expose] noncomputable def symmetrize (M : KasparovBimodule A B E) : KasparovBimodule A B E where
  rep := M.rep
  operator := (2 : ℂ)⁻¹ • (M.operator + star M.operator)
  skew_mem_compactIdeal a := by
    have hsa : star ((2 : ℂ)⁻¹ • (M.operator + star M.operator)) =
        (2 : ℂ)⁻¹ • (M.operator + star M.operator) := by
      rw [star_smul, star_inv₀, Complex.star_def, map_ofNat, star_add, star_star, add_comm]
    rw [hsa, sub_self, zero_mul]; exact (AdjointableEnd.compactIdeal B E).zero_mem
  mul_self_sub_one_mem_compactIdeal a := by
    have heq : (2 : ℂ)⁻¹ • (M.operator + star M.operator) =
        M.operator + (-(2 : ℂ)⁻¹) • (M.operator - star M.operator) := by module
    rw [heq]
    refine add_sq_mem_compactIdeal (M.mul_self_sub_one_mem_compactIdeal a)
      (M.commutator_mem_compactIdeal a) ?_
    rw [smul_mul_assoc]; exact AdjointableEnd.smul_mem_compactIdeal _ (M.skew_mem_compactIdeal a)
  commutator_mem_compactIdeal a := by
    have heq : (2 : ℂ)⁻¹ • (M.operator + star M.operator) =
        M.operator + (-(2 : ℂ)⁻¹) • (M.operator - star M.operator) := by module
    rw [heq]
    refine add_commutator_mem_compactIdeal (M.commutator_mem_compactIdeal a) ?_ ?_
    · rw [smul_mul_assoc]; exact AdjointableEnd.smul_mem_compactIdeal _ (M.skew_mem_compactIdeal a)
    · rw [mul_smul_comm]
      exact AdjointableEnd.smul_mem_compactIdeal _ (rep_mul_skew_mem_compactIdeal M a)

@[simp, grind =] lemma symmetrize_rep (M : KasparovBimodule A B E) :
    (symmetrize M).rep = M.rep := rfl

@[simp, grind =] lemma symmetrize_operator (M : KasparovBimodule A B E) :
    (symmetrize M).operator = (2 : ℂ)⁻¹ • (M.operator + star M.operator) := rfl

/-- The symmetrized bimodule `symmetrize M` is always a self-adjoint cycle. -/
@[simp] theorem isSelfAdjointCycle_symmetrize (M : KasparovBimodule A B E) :
    (symmetrize M).IsSelfAdjointCycle := by
  rw [isSelfAdjointCycle_iff, IsSelfAdjoint, symmetrize_operator, star_smul, star_inv₀,
    Complex.star_def, map_ofNat, star_add, star_star, add_comm]

/-- If `M` is already self-adjoint, `symmetrize M = M`. -/
@[simp] theorem symmetrize_eq_self {M : KasparovBimodule A B E} (hM : M.IsSelfAdjointCycle) :
    symmetrize M = M := by
  ext a x
  · rfl
  · simp only [symmetrize_operator, hM.star_eq]
    have h2 : (2 : ℂ)⁻¹ • (M.operator + M.operator) = M.operator := by module
    rw [h2]

/-- Affine operator homotopy path `t ↦ (1 - t) • F + t • F̃` from `M` to `symmetrize M`. -/
@[expose] noncomputable def symmetrizePath (M : KasparovBimodule A B E) :
    C(unitInterval, AdjointableEnd B E) where
  toFun t := (1 - (t : ℝ)) • M.operator + (t : ℝ) • (symmetrize M).operator
  continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)

/-- Definitional expansion of `PaperLib.CStarModule.KasparovBimodule.symmetrizePath`. -/
lemma symmetrizePath_def (M : KasparovBimodule A B E) :
    ⇑(symmetrizePath M) = fun t : unitInterval ↦
      (1 - (t : ℝ)) • M.operator + (t : ℝ) • (symmetrize M).operator := rfl

@[simp, grind =] lemma symmetrizePath_apply (M : KasparovBimodule A B E) (t : unitInterval) :
    symmetrizePath M t = (1 - (t : ℝ)) • M.operator + (t : ℝ) • (symmetrize M).operator := rfl

/-- Expresses `symmetrizePath M t` as an affine perturbation of `M.operator` by its skew part. -/
lemma symmetrizePath_eq_add_skew (M : KasparovBimodule A B E) (t : unitInterval) :
    symmetrizePath M t =
      M.operator + (t : ℝ) • ((-(2 : ℂ)⁻¹) • (M.operator - star M.operator)) := by
  rw [symmetrizePath_apply, symmetrize_operator, ← Complex.coe_smul, ← Complex.coe_smul,
    ← Complex.coe_smul, Complex.ofReal_sub, Complex.ofReal_one]
  module

/-- Along `symmetrizePath M`, the three Kasparov defects remain compact for every `t` and `a`. -/
lemma symmetrizePath_defects (M : KasparovBimodule A B E) (t : unitInterval) (a : A) :
    (symmetrizePath M t - star (symmetrizePath M t)) * M.rep a ∈
        AdjointableEnd.compactIdeal B E ∧
      (symmetrizePath M t * symmetrizePath M t - 1) * M.rep a ∈
        AdjointableEnd.compactIdeal B E ∧
      symmetrizePath M t * M.rep a - M.rep a * symmetrizePath M t ∈
        AdjointableEnd.compactIdeal B E := by
  rw [symmetrizePath_eq_add_skew M t]
  refine perturb_step_defects M ((-(2 : ℂ)⁻¹) • (M.operator - star M.operator))
    (fun b ↦ ?_) (fun b ↦ ?_) t a
  · rw [smul_mul_assoc]; exact AdjointableEnd.smul_mem_compactIdeal _ (M.skew_mem_compactIdeal b)
  · rw [mul_smul_comm]
    exact AdjointableEnd.smul_mem_compactIdeal _ (rep_mul_skew_mem_compactIdeal M b)

/-- Every odd Kasparov `(A, B)`-bimodule `M` is operator homotopic to `symmetrize M` via
`t ↦ (1 - t) • F + t • ((2 : ℂ)⁻¹ • (F + F*))`. -/
theorem operatorHomotopic_symmetrize (M : KasparovBimodule A B E) :
    OperatorHomotopic M (symmetrize M) :=
  ⟨rfl, symmetrizePath M, by simp, by simp, symmetrizePath_defects M⟩

end PerturbAndSymmetrize

end PaperLib.CStarModule.KasparovBimodule
