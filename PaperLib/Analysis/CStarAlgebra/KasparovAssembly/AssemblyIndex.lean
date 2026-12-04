/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness
public import PaperLib.Analysis.KasparovAssembly.ProperAssembly.FredholmDescent
public import PaperLib.Analysis.KasparovAssembly.ProperAssembly.HaarExistence

/-!
# Equivariant Fredholm Index Assembly and Cutoff Invariance

This module bridges `PaperLib.Analysis.KasparovAssembly.ProperAssembly` and
`PaperLib.Analysis.KasparovAssembly.IndexPairing` to construct the assembled equivariant even
Fredholm index on proper $G$-spaces and establish its cutoff invariance, descent to concrete
regular crossed products, specialization on `PUnit` for compact groups to the $G$-invariant chiral
operator $F|_{\mathcal{H}_+^G} : \mathcal{H}_+^G \to \mathcal{H}_-^G$, and nontrivial shift
witnesses of assembled index $\mp 1$ on $\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FredholmModule.comap`, `PaperLib.EvenFredholmModule.comap`: contravariant pullback of
  odd and even Fredholm modules along non-unital $*$-homomorphisms.
* `PaperLib.CStarAction.assembledEvenIndex`: assembled even Fredholm index over the full crossed
  product $C_0(X, \mathbb{C}) \rtimes_\alpha G$ at a cutoff function $c \in C_c(X, \mathbb{R})$.
* `PaperLib.CStarAction.CovariantRepresentation.conj`,
  `PaperLib.CStarAction.assembledIndexOfCovariant`: unitary conjugation of covariant
  representations and assembled even Fredholm index for covariant cycles $(P, F, \gamma)$.
* `PaperLib.CStarAction.regularAssembledEvenIndex`: assembled even Fredholm index over a concrete
  regular crossed product $C_0(X, \mathbb{C}) \rtimes_{\alpha, \rho} G$.
* `PaperLib.CStarAction.discreteInducedCovariant`,
  `PaperLib.CStarAction.discreteInducedEvenModule`: induced covariant representations and
  equivariant even Fredholm modules on finite discrete groups.
* `PaperLib.CStarAction.z2ShiftAssembledModule`,
  `PaperLib.CStarAction.z2ShiftOpAssembledModule`: explicit equivariant shift modules on
  $\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$.

## Main results

* `PaperLib.EvenFredholmModule.evenIndexPairing_congr`,
  `PaperLib.EvenFredholmModule.evenIndexPairing_comap`,
  `PaperLib.EvenFredholmModule.evenIndexPairing_eq_of_murrayVonNeumannEquiv`,
  `PaperLib.EvenFredholmModule.evenIndexPairing_matrixAmplify_single`: functoriality, Murray–von
  Neumann invariance, and diagonal matrix corner stability of `evenIndexPairing`.
* `PaperLib.EvenFredholmModule.posSubspace_eq_inf`,
  `PaperLib.EvenFredholmModule.negSubspace_eq_inf`: chiral subspace decomposition as
  $\mathrm{ran}\,\pi(p) \cap \mathrm{ran}\,\Gamma_\pm$.
* `PaperLib.CStarAction.isFredholm_chiralPlus_fullCutoffProjection`,
  `PaperLib.CStarAction.assembledEvenIndex_eq_of_isProperCutoff`,
  `PaperLib.CStarAction.assembledEvenIndex_conj`,
  `PaperLib.CStarAction.assembledEvenIndex_perturb`,
  `PaperLib.CStarAction.assembledEvenIndex_eq_zero_of_degenerate`: Fredholmness, cutoff
  invariance, unitary conjugation invariance, compact-perturbation invariance, and degenerate
  vanishing of the full assembled index.
* `PaperLib.CStarAction.assembledIndexOfCovariant_eq_of_isProperCutoff`,
  `PaperLib.CStarAction.assembledIndexOfCovariant_conj`,
  `PaperLib.CStarAction.assembledIndexOfCovariant_perturb`,
  `PaperLib.CStarAction.assembledIndexOfCovariant_eq_zero_of_degenerate`: cutoff, conjugation,
  perturbation, and degenerate-vanishing properties of the covariant assembled index.
* `PaperLib.CStarAction.regularAssembledEvenIndex_eq_of_isProperCutoff`,
  `PaperLib.CStarAction.assembledEvenIndex_comap_fromFull`: cutoff invariance over regular crossed
  products and pullback compatibility along `RegularCrossedProduct.fromFull`.
* `PaperLib.CStarAction.posSubspace_ofUnitaryPUnit_haarCutoffPUnit`,
  `PaperLib.CStarAction.negSubspace_ofUnitaryPUnit_haarCutoffPUnit`,
  `PaperLib.CStarAction.coe_chiralPlus_ofUnitaryPUnit_haarCutoffPUnit_apply_of_commute`:
  identification of compact-group Haar chiral subspaces and operator on `PUnit` with
  $H_\pm^G$ and $F|_{H_+^G}$.
* `PaperLib.CStarAction.assembledEvenIndex_discreteInducedEvenModule`,
  `PaperLib.CStarAction.exists_assembledEvenIndex_neg_one_and_one_and_zero`: induced finite-group
  index formula and realization of $-1$, $+1$, and $0$ on
  $\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, MSRI Publications **5**, Springer (1986),
  DOI `10.1007/978-1-4613-9572-0`.
* G. G. Kasparov, *Equivariant $KK$-theory and the Novikov conjecture*, Invent. Math. **91**
  (1988), no. 1, 147–201, DOI `10.1007/bf01404917`.
* P. Baum, A. Connes, and N. Higson, *Classifying space for proper actions and $K$-theory of
  group $C^*$-algebras*, Contemp. Math. **167** (1994), 240–291,
  DOI `10.1090/conm/167/1292018`.
* G. Yu, *Localization algebras and the coarse Baum–Connes conjecture*, K-Theory **11** (1997),
  no. 4, 307–318, DOI `10.1023/a:1007766031161`.
* G. Yu, *The Novikov conjecture for groups with finite asymptotic dimension*, Ann. of Math. (2)
  **147** (1998), no. 2, 325–355, DOI `10.2307/121011`.
* J. Roe, *Lectures on Coarse Geometry*, University Lecture Series **31**, Amer. Math. Soc.
  (2003), DOI `10.1090/ulect/031`.
* R. Willett and G. Yu, *Higher Index Theory*, Cambridge University Press (2020),
  DOI `10.1017/9781108867351`.

## Tags

fredholm module, crossed product, baum-connes assembly, cutoff projection, equivariant index
-/

public section
noncomputable section
open MeasureTheory
open scoped CompactlySupported CStarAlgebra InnerProductSpace ZeroAtInfty

/-! ### 1. Fredholm Module Pullback, Murray–von Neumann Invariance, and Corner Stability -/

namespace PaperLib.FredholmModule

open TauCeti

section Comap

variable {A B C H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
  [NonUnitalNonAssocSemiring C] [Module ℂ C] [Star C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pull back an odd `FredholmModule` along a non-unital $*$-homomorphism $\varphi : B \to A$. -/
def comap (M : TauCeti.FredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) : TauCeti.FredholmModule B H where
  rep := M.rep.comp φ
  operator := M.operator
  isSelfAdjoint_operator := M.isSelfAdjoint_operator
  isCompactOperator_commutator b := M.isCompactOperator_commutator (φ b)
  isCompactOperator_mul_self_sub_one_mul b := M.isCompactOperator_mul_self_sub_one_mul (φ b)

/-- Defining fields of the pulled-back odd Fredholm module `comap M φ`. -/
lemma comap_def (M : TauCeti.FredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) :
    (comap M φ).rep = M.rep.comp φ ∧ (comap M φ).operator = M.operator := by exact ⟨rfl, rfl⟩

/-- The representation of a pulled-back odd Fredholm module is `M.rep.comp φ`. -/
@[simp, grind =] theorem comap_rep (M : TauCeti.FredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) :
    (comap M φ).rep = M.rep.comp φ := by rfl

/-- Pullback preserves the Fredholm operator of an odd Fredholm module. -/
@[simp, grind =] theorem comap_operator (M : TauCeti.FredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) :
    (comap M φ).operator = M.operator := by rfl

/-- Pulling back an odd Fredholm module along the identity $*$-homomorphism leaves it unchanged. -/
@[simp] theorem comap_id (M : TauCeti.FredholmModule A H) :
    comap M (NonUnitalStarAlgHom.id ℂ A) = M := by
  ext <;> rfl

/-- Pullback of Fredholm modules is contravariantly functorial under composition. -/
theorem comap_comp (M : TauCeti.FredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) (ψ : C →⋆ₙₐ[ℂ] B) :
    comap (comap M φ) ψ = comap M (φ.comp ψ) := by ext <;> rfl

end Comap

end PaperLib.FredholmModule

namespace PaperLib.EvenFredholmModule

open ContinuousLinearMap TauCeti TauCeti.EvenFredholmModule

section ComapAndCongr

variable {A B C H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
  [NonUnitalNonAssocSemiring C] [Module ℂ C] [Star C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pull back an `EvenFredholmModule` along a non-unital $*$-homomorphism $\varphi : B \to A$. -/
def comap (M : TauCeti.EvenFredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) :
    TauCeti.EvenFredholmModule B H where
  toFredholmModule := PaperLib.FredholmModule.comap M.toFredholmModule φ
  grading := M.grading
  isSelfAdjoint_grading := M.isSelfAdjoint_grading
  grading_mul_grading := M.grading_mul_grading
  commute_grading_rep b := M.commute_grading_rep (φ b)
  grading_mul_operator := M.grading_mul_operator

/-- Defining fields of the pulled-back even Fredholm module `comap M φ`. -/
lemma comap_def (M : TauCeti.EvenFredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) :
    (comap M φ).toFredholmModule = PaperLib.FredholmModule.comap M.toFredholmModule φ ∧
      (comap M φ).grading = M.grading := by exact ⟨rfl, rfl⟩

/-- The underlying odd Fredholm module of `comap M φ` is `PaperLib.FredholmModule.comap`. -/
@[simp, grind =] theorem comap_toFredholmModule (M : TauCeti.EvenFredholmModule A H)
    (φ : B →⋆ₙₐ[ℂ] A) :
    (comap M φ).toFredholmModule = PaperLib.FredholmModule.comap M.toFredholmModule φ := by rfl

/-- Pullback preserves the grading operator of an even Fredholm module. -/
@[simp, grind =] theorem comap_grading (M : TauCeti.EvenFredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) :
    (comap M φ).grading = M.grading := by rfl

/-- The representation of a pulled-back even Fredholm module is `M.rep.comp φ`. -/
@[grind =] theorem comap_rep (M : TauCeti.EvenFredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) :
    (comap M φ).rep = M.rep.comp φ := by rfl

/-- Pulling back an even Fredholm module along the identity $*$-homomorphism leaves it unchanged. -/
@[simp] theorem comap_id (M : TauCeti.EvenFredholmModule A H) :
    comap M (NonUnitalStarAlgHom.id ℂ A) = M := by ext <;> rfl

/-- Pullback of even Fredholm modules is contravariantly functorial under composition. -/
theorem comap_comp (M : TauCeti.EvenFredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) (ψ : C →⋆ₙₐ[ℂ] B) :
    comap (comap M φ) ψ = comap M (φ.comp ψ) := by ext <;> rfl

/-- Two even Fredholm modules on $H$ with $\pi_1(p_1) = \pi_2(p_2)$ and matching operators and
gradings have equal chiral index pairings. -/
theorem evenIndexPairing_congr (M₁ : TauCeti.EvenFredholmModule A H)
    (M₂ : TauCeti.EvenFredholmModule B H)
    {p₁ : A} {p₂ : B} (hrep : M₁.rep p₁ = M₂.rep p₂)
    (hop : M₁.operator = M₂.operator) (hgrad : M₁.grading = M₂.grading) :
    M₁.evenIndexPairing p₁ = M₂.evenIndexPairing p₂ := by
  have hpos : M₁.repPosProj p₁ = M₂.repPosProj p₂ := by
    rw [repPosProj_def, repPosProj_def, posGradingProj_def, posGradingProj_def, hrep, hgrad]
  have hneg : M₁.repNegProj p₁ = M₂.repNegProj p₂ := by
    rw [repNegProj_def, repNegProj_def, negGradingProj_def, negGradingProj_def, hrep, hgrad]
  let ePos : M₁.posSubspace p₁ ≃L[ℂ] M₂.posSubspace p₂ := ContinuousLinearEquiv.ofEq _ _
    (congrArg (fun P : H →L[ℂ] H ↦ LinearMap.range (P : H →ₗ[ℂ] H)) hpos)
  let eNeg : M₁.negSubspace p₁ ≃L[ℂ] M₂.negSubspace p₂ := ContinuousLinearEquiv.ofEq _ _
    (congrArg (fun P : H →L[ℂ] H ↦ LinearMap.range (P : H →ₗ[ℂ] H)) hneg)
  have hchiral : (M₂.chiralPlus p₂).comp (ePos : M₁.posSubspace p₁ →L[ℂ] M₂.posSubspace p₂) =
      (eNeg : M₁.negSubspace p₁ →L[ℂ] M₂.negSubspace p₂).comp (M₁.chiralPlus p₁) := by
    ext x
    have hx1 : ((ePos x : M₂.posSubspace p₂) : H) = x := rfl
    have hx2 : ((eNeg (M₁.chiralPlus p₁ x) : M₂.negSubspace p₂) : H) = M₁.chiralPlus p₁ x := rfl
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, hx2, coe_chiralPlus_apply, hx1, hneg, hop]
  have hidx := congrArg index hchiral
  rw [index_comp_equiv, index_equiv_comp] at hidx
  rw [evenIndexPairing_def, evenIndexPairing_def, hidx]

/-- Pulling back an even Fredholm module along $\varphi : B \to A$ evaluates the even index pairing
at $\varphi(b)$. -/
@[simp, grind =]
theorem evenIndexPairing_comap (M : TauCeti.EvenFredholmModule A H) (φ : B →⋆ₙₐ[ℂ] A) (b : B) :
    (comap M φ).evenIndexPairing b = M.evenIndexPairing (φ b) :=
  evenIndexPairing_congr (comap M φ) M rfl rfl rfl

end ComapAndCongr

private lemma range_mul_eq_inf_of_commute {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P G : H →L[ℂ] H} (hP : IsIdempotentElem P) (hG : IsIdempotentElem G) (hc : Commute G P) :
    LinearMap.range (P * G : H →ₗ[ℂ] H) =
      LinearMap.range (P : H →ₗ[ℂ] H) ⊓ LinearMap.range (G : H →ₗ[ℂ] H) := by
  ext v; rw [Submodule.mem_inf]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨⟨G w, hw⟩, ⟨P w, ?_⟩⟩, fun ⟨hvP, hvG⟩ ↦ ⟨v, ?_⟩⟩
  · simpa only [coe_coe, mul_apply_eq_comp] using (DFunLike.congr_fun hc.eq w).trans hw
  · change P (G v) = v
    rw [IsIdempotentElem.apply_coe_range hG ⟨v, hvG⟩, IsIdempotentElem.apply_coe_range hP ⟨v, hvP⟩]

section Eigenspaces

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A vector $v \in H$ lies in $\mathrm{ran}\,\Gamma_+$ if and only if $\gamma v = v$. -/
@[grind =]
theorem mem_range_posGradingProj_iff (M : TauCeti.EvenFredholmModule A H) (v : H) :
    v ∈ LinearMap.range (M.posGradingProj : H →ₗ[ℂ] H) ↔ M.grading v = v := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ⟨v, ?_⟩⟩
  · have hfix := IsIdempotentElem.apply_coe_range
      M.isStarProjection_posGradingProj.isIdempotentElem ⟨v, hv⟩
    have htwo := congrArg ((2 : ℂ) • ·) hfix
    rw [posGradingProj_apply, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0), two_smul] at htwo
    exact add_left_cancel htwo
  · rw [coe_coe, posGradingProj_apply, hv, ← two_smul ℂ v,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- A vector $v \in H$ lies in $\mathrm{ran}\,\Gamma_-$ if and only if $\gamma v = -v$. -/
@[grind =]
theorem mem_range_negGradingProj_iff (M : TauCeti.EvenFredholmModule A H) (v : H) :
    v ∈ LinearMap.range (M.negGradingProj : H →ₗ[ℂ] H) ↔ M.grading v = -v := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ⟨v, ?_⟩⟩
  · have hfix := IsIdempotentElem.apply_coe_range
      M.isStarProjection_negGradingProj.isIdempotentElem ⟨v, hv⟩
    have htwo := congrArg ((2 : ℂ) • ·) hfix
    rw [negGradingProj_apply, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0), two_smul] at htwo
    calc M.grading v = v - (v - M.grading v) := (sub_sub_cancel v _).symm
      _ = v - (v + v) := by rw [htwo]
      _ = -v := by abel
  · rw [coe_coe, negGradingProj_apply, hv, sub_neg_eq_add, ← two_smul ℂ v,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- For every idempotent $p \in A$, $\mathcal{H}_{p, +} = \mathrm{ran}\,\pi(p) \cap
\mathrm{ran}\,\Gamma_+$. -/
theorem posSubspace_eq_inf (M : TauCeti.EvenFredholmModule A H) {p : A} (hp : IsIdempotentElem p) :
    M.posSubspace p =
      LinearMap.range (M.rep p : H →ₗ[ℂ] H) ⊓ LinearMap.range (M.posGradingProj : H →ₗ[ℂ] H) :=
  (congrArg (fun P : H →L[ℂ] H ↦ LinearMap.range (P : H →ₗ[ℂ] H)) (M.repPosProj_def p)).trans <|
    range_mul_eq_inf_of_commute (hp.map M.rep)
      M.isStarProjection_posGradingProj.isIdempotentElem (M.commute_posGradingProj_rep p)

/-- For every idempotent $p \in A$, $\mathcal{H}_{p, -} = \mathrm{ran}\,\pi(p) \cap
\mathrm{ran}\,\Gamma_-$. -/
theorem negSubspace_eq_inf (M : TauCeti.EvenFredholmModule A H) {p : A} (hp : IsIdempotentElem p) :
    M.negSubspace p =
      LinearMap.range (M.rep p : H →ₗ[ℂ] H) ⊓ LinearMap.range (M.negGradingProj : H →ₗ[ℂ] H) :=
  (congrArg (fun P : H →L[ℂ] H ↦ LinearMap.range (P : H →ₗ[ℂ] H)) (M.repNegProj_def p)).trans <|
    range_mul_eq_inf_of_commute (hp.map M.rep)
      M.isStarProjection_negGradingProj.isIdempotentElem (M.commute_negGradingProj_rep p)

end Eigenspaces

section SingleCoordEquiv

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [DecidableEq I]

private def singleCoordRangeEquiv (i : I)
    (P : PiLp 2 (fun _ : I ↦ H) →L[ℂ] PiLp 2 (fun _ : I ↦ H)) (Q : H →L[ℂ] H)
    (hPQ : ∀ (ξ : PiLp 2 (fun _ : I ↦ H)) (k : I), P ξ k = if k = i then Q (ξ i) else 0) :
    LinearMap.range (P : PiLp 2 (fun _ : I ↦ H) →ₗ[ℂ] PiLp 2 (fun _ : I ↦ H)) ≃L[ℂ]
      LinearMap.range (Q : H →ₗ[ℂ] H) :=
  let RP := LinearMap.range (P : PiLp 2 (fun _ : I ↦ H) →ₗ[ℂ] PiLp 2 (fun _ : I ↦ H))
  let RQ := LinearMap.range (Q : H →ₗ[ℂ] H)
  let ι_i : H →L[ℂ] PiLp 2 (fun _ : I ↦ H) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ (fun _ : I ↦ H) i
  let π_i : PiLp 2 (fun _ : I ↦ H) →L[ℂ] H := PiLp.proj 2 (fun _ : I ↦ H) i
  ContinuousLinearEquiv.equivOfInverse
    ((π_i.comp RP.subtypeL).codRestrict RQ fun ⟨ξ, η, hη⟩ ↦ ⟨η i, by
      have hi : P η i = ξ i := congrArg (fun z : PiLp 2 (fun _ : I ↦ H) ↦ z i) hη
      rw [hPQ η i] at hi; simp only [ite_true] at hi; exact hi⟩)
    ((ι_i.comp RQ.subtypeL).codRestrict RP fun ⟨v, w, hw⟩ ↦ ⟨ι_i w, by
      ext k; change P (ι_i w) k = (ι_i v) k; rw [hPQ]
      by_cases hk : k = i
      · subst hk; simpa [ι_i, Pi.single_eq_same] using hw
      · simp [ι_i, hk]⟩)
    (fun ⟨ξ, η, hη⟩ ↦ Subtype.ext <| by
      ext k; have hk_eq : P η k = ξ k := congrArg (fun z : PiLp 2 (fun _ : I ↦ H) ↦ z k) hη
      rw [hPQ] at hk_eq
      by_cases hk : k = i
      · subst hk; simp [ι_i, π_i]
      · simp only [hk, ite_false] at hk_eq; simpa [ι_i, hk] using hk_eq)
    (fun _ ↦ Subtype.ext (by simp [ι_i, π_i]))

private lemma singleCoordRangeEquiv_apply (i : I)
    (P : PiLp 2 (fun _ : I ↦ H) →L[ℂ] PiLp 2 (fun _ : I ↦ H)) (Q : H →L[ℂ] H) (hPQ)
    (x : LinearMap.range (P : PiLp 2 (fun _ : I ↦ H) →ₗ[ℂ] PiLp 2 (fun _ : I ↦ H))) :
    ((singleCoordRangeEquiv i P Q hPQ x : LinearMap.range (Q : H →ₗ[ℂ] H)) : H) = x.1 i := rfl

end SingleCoordEquiv

section MurrayVonNeumannAndCorner

variable {A H I : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Murray–von Neumann invariance of the even chiral index pairing: if $p \in A$ is idempotent and
`StarProjection.MurrayVonNeumannEquiv p q`, then `M.evenIndexPairing p = M.evenIndexPairing q`. -/
theorem evenIndexPairing_eq_of_murrayVonNeumannEquiv (M : TauCeti.EvenFredholmModule A H)
    {p q : A} (hp : IsIdempotentElem p) (hpq : StarProjection.MurrayVonNeumannEquiv p q) :
    M.evenIndexPairing p = M.evenIndexPairing q :=
  M.evenIndexPairing_eq_of_partialIsometry hp hpq.star_witness_mul_witness
    hpq.witness_mul_star_witness

private lemma matrixRep_single_comp_diag [Fintype I] [DecidableEq I]
    (M : TauCeti.EvenFredholmModule A H) (i : I) (p : A) (G₀ : H →L[ℂ] H)
    (ξ : PiLp 2 (fun _ : I ↦ H)) (k : I) :
    M.matrixRep (Matrix.single i i p) (PiLp.diagStarAlgHom ℂ H I G₀ ξ) k =
      if k = i then M.rep p (G₀ (ξ i)) else 0 := by
  rw [TauCeti.FredholmModule.matrixRep_apply]; simp_rw [PiLp.diagStarAlgHom_apply]
  by_cases hk : k = i
  · rw [ite_eq_left hk, Finset.sum_eq_single i]
    · simp [hk]
    · intro j _ hji; simp [hk, Matrix.single, hji.symm]
    · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, Ne.symm hk]

/-- Corner stability of `EvenFredholmModule.matrixAmplify`: embedding $p \in A$ in the $(i, i)$
diagonal corner of $M_I(A)$ preserves the even chiral index pairing. -/
theorem evenIndexPairing_matrixAmplify_single [Fintype I] [DecidableEq I]
    (M : TauCeti.EvenFredholmModule A H) (i : I) (p : A) :
    (M.matrixAmplify I).evenIndexPairing (Matrix.single i i p) = M.evenIndexPairing p := by
  have hrep_amp : (M.matrixAmplify I).rep = M.matrixRep := by
    rw [matrixAmplify_toFredholmModule, TauCeti.FredholmModule.matrixAmplify_rep]
  have hpos (ξ : PiLp 2 (fun _ : I ↦ H)) (k : I) :
      (M.matrixAmplify I).repPosProj (Matrix.single i i p) ξ k =
        if k = i then M.repPosProj p (ξ i) else 0 := by
    rw [repPosProj_apply, hrep_amp, show (M.matrixAmplify I).posGradingProj =
      PiLp.diagStarAlgHom ℂ H I M.posGradingProj by ext; simp [posGradingProj_apply],
      repPosProj_apply]
    exact matrixRep_single_comp_diag M i p M.posGradingProj ξ k
  have hneg (ξ : PiLp 2 (fun _ : I ↦ H)) (k : I) :
      (M.matrixAmplify I).repNegProj (Matrix.single i i p) ξ k =
        if k = i then M.repNegProj p (ξ i) else 0 := by
    rw [repNegProj_apply, hrep_amp, show (M.matrixAmplify I).negGradingProj =
      PiLp.diagStarAlgHom ℂ H I M.negGradingProj by ext; simp [negGradingProj_apply],
      repNegProj_apply]
    exact matrixRep_single_comp_diag M i p M.negGradingProj ξ k
  let ePos := singleCoordRangeEquiv i ((M.matrixAmplify I).repPosProj (Matrix.single i i p))
    (M.repPosProj p) hpos
  let eNeg := singleCoordRangeEquiv i ((M.matrixAmplify I).repNegProj (Matrix.single i i p))
    (M.repNegProj p) hneg
  have hop_amp : (M.matrixAmplify I).operator = PiLp.diagStarAlgHom ℂ H I M.operator := by
    rw [matrixAmplify_toFredholmModule, TauCeti.FredholmModule.matrixAmplify_operator]
  have hchiral : (M.chiralPlus p).comp
      (ePos : (M.matrixAmplify I).posSubspace (Matrix.single i i p) →L[ℂ] M.posSubspace p) =
      (eNeg : (M.matrixAmplify I).negSubspace (Matrix.single i i p) →L[ℂ] M.negSubspace p).comp
        ((M.matrixAmplify I).chiralPlus (Matrix.single i i p)) := by
    ext ξ; simp only [comp_apply, ContinuousLinearEquiv.coe_coe, singleCoordRangeEquiv_apply,
      coe_chiralPlus_apply, ePos, eNeg, hneg, ite_true, hop_amp, PiLp.diagStarAlgHom_apply]
  have hidx := congrArg index hchiral
  rw [index_comp_equiv, index_equiv_comp] at hidx
  rw [evenIndexPairing_def, evenIndexPairing_def, hidx.symm]

end MurrayVonNeumannAndCorner

end PaperLib.EvenFredholmModule

/-! ### 2. Assembled Equivariant Fredholm Index and Cutoff Invariance -/

namespace PaperLib.CStarAction

open TauCeti TauCeti.CStarAction

section FullAssembledIndex

variable {G X H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [MulAction G X] [ProperSMul G X] {μ : Measure G} [μ.IsHaarMeasure]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Assembled even Fredholm index $\mu_{\mathrm{ind}}(M; c) \coloneqq
\langle [\mathrm{of}(p_c)], [M] \rangle_{\mathrm{even}} \in \mathbb{Z}$ of an `EvenFredholmModule`
$M$ over $C_0(X, \mathbb{C}) \rtimes_\alpha G$ at $c \in C_c(X, \mathbb{R})$. -/
def assembledEvenIndex (M : TauCeti.EvenFredholmModule (FullCrossedProduct (ofZeroAtInfty G X) μ) H)
    (c : C_c(X, ℝ)) : ℤ :=
  M.evenIndexPairing (fullCutoffProjection G μ c)

/-- Unfolding identity for `assembledEvenIndex`. -/
theorem assembledEvenIndex_def
    (M : TauCeti.EvenFredholmModule (FullCrossedProduct (ofZeroAtInfty G X) μ) H) (c : C_c(X, ℝ)) :
    assembledEvenIndex M c = M.evenIndexPairing (fullCutoffProjection G μ c) := by rfl

/-- For every proper cutoff function $c$, the assembled chiral operator $D_{\mathrm{of}(p_c)}^+$ is
Fredholm. -/
theorem isFredholm_chiralPlus_fullCutoffProjection
    (M : TauCeti.EvenFredholmModule (FullCrossedProduct (ofZeroAtInfty G X) μ) H)
    {c : C_c(X, ℝ)} (hc : ProperSMul.IsProperCutoff G μ c) :
    ContinuousLinearMap.IsFredholm (M.chiralPlus (fullCutoffProjection G μ c)) :=
  M.isFredholm_chiralPlus (isStarProjection_fullCutoffProjection hc)

/-- **Cutoff invariance of the assembled even Fredholm index**: for any two proper cutoff functions
$c_1, c_2 \in C_c(X, \mathbb{R})$, `assembledEvenIndex M c₁ = assembledEvenIndex M c₂`. -/
theorem assembledEvenIndex_eq_of_isProperCutoff
    (M : TauCeti.EvenFredholmModule (FullCrossedProduct (ofZeroAtInfty G X) μ) H)
    {c₁ c₂ : C_c(X, ℝ)} (hc₁ : ProperSMul.IsProperCutoff G μ c₁)
    (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    assembledEvenIndex M c₁ = assembledEvenIndex M c₂ := by
  rw [assembledEvenIndex_def, assembledEvenIndex_def]
  exact PaperLib.EvenFredholmModule.evenIndexPairing_eq_of_murrayVonNeumannEquiv M
    (isStarProjection_fullCutoffProjection hc₁).isIdempotentElem
    (murrayVonNeumannEquiv_fullCutoffProjection hc₁ hc₂)

/-- Unitary conjugation invariance of `assembledEvenIndex` along $W : H \simeq_{\mathbb{C}} H'$. -/
@[simp] theorem assembledEvenIndex_conj {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    (M : TauCeti.EvenFredholmModule (FullCrossedProduct (ofZeroAtInfty G X) μ) H)
    (W : H ≃ₗᵢ[ℂ] H') (c : C_c(X, ℝ)) :
    assembledEvenIndex (M.conj W) c = assembledEvenIndex M c := by
  rw [assembledEvenIndex_def, assembledEvenIndex_def]
  exact M.evenIndexPairing_conj W (fullCutoffProjection G μ c)

/-- Grading-odd relatively compact self-adjoint perturbations preserve `assembledEvenIndex` at
every proper cutoff function $c$. -/
theorem assembledEvenIndex_perturb
    (M : TauCeti.EvenFredholmModule (FullCrossedProduct (ofZeroAtInfty G X) μ) H)
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K) (hKc : ∀ x, IsCompactOperator ⇑(K * M.rep x))
    (hγK : M.grading * K = -(K * M.grading)) {c : C_c(X, ℝ)}
    (hc : ProperSMul.IsProperCutoff G μ c) :
    assembledEvenIndex (M.perturb K hK hKc hγK) c = assembledEvenIndex M c := by
  rw [assembledEvenIndex_def, assembledEvenIndex_def]
  exact M.evenIndexPairing_perturb K hK hKc hγK (isStarProjection_fullCutoffProjection hc)

/-- Degenerate vanishing of `assembledEvenIndex` when $[F, \Pi(\mathrm{of}(p_c))] = 0$ and
$(F^2 - 1)\Pi(\mathrm{of}(p_c)) = 0$. -/
theorem assembledEvenIndex_eq_zero_of_degenerate
    (M : TauCeti.EvenFredholmModule (FullCrossedProduct (ofZeroAtInfty G X) μ) H)
    {c : C_c(X, ℝ)} (hc : ProperSMul.IsProperCutoff G μ c)
    (hcomm : M.operator * M.rep (fullCutoffProjection G μ c) =
      M.rep (fullCutoffProjection G μ c) * M.operator)
    (hsq : (M.operator * M.operator - 1) * M.rep (fullCutoffProjection G μ c) = 0) :
    assembledEvenIndex M c = 0 := by
  rw [assembledEvenIndex_def]
  exact M.evenIndexPairing_eq_zero_of_degenerate (isStarProjection_fullCutoffProjection hc)
    hcomm hsq

end FullAssembledIndex

/-! ### 3. Covariant Equivariant Cycles and Regular Crossed-Product Descent -/

namespace CovariantRepresentation

open TauCeti.CStarAction.CovariantRepresentation

section Conj

variable {G A H H' : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {α : TauCeti.CStarAction G A}

/-- Transport a `CovariantRepresentation` along a Hilbert-space unitary isomorphism
$W : H \simeq_{\mathbb{C}} H'$ by conjugating both the coefficient and group operators. -/
def conj (P : TauCeti.CStarAction.CovariantRepresentation α H) (W : H ≃ₗᵢ[ℂ] H') :
    TauCeti.CStarAction.CovariantRepresentation α H' where
  coefficient := (NonUnitalStarAlgHom.ofClass W.conjStarAlgEquiv).comp P.coefficient
  group := ContRepresentation.ofMonoidHom (W.conjStarAlgEquiv.toMonoidHom.comp P.group.toMonoidHom)
  isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
    change ‖W (P.group g (W.symm v))‖ = ‖v‖; rw [W.norm_map, P.isUnitary.norm_map, W.symm.norm_map]
  continuous_orbit v := W.continuous.comp (P.continuous_orbit (W.symm v))
  covariance g a v := by
    change W (P.group g (W.symm (W (P.coefficient a (W.symm v))))) =
      W (P.coefficient (α g a) (W.symm (W (P.group g (W.symm v)))))
    simp [P.covariance]

/-- Defining components of the unitarily conjugated covariant representation `conj P W`. -/
lemma conj_def (P : TauCeti.CStarAction.CovariantRepresentation α H) (W : H ≃ₗᵢ[ℂ] H') :
    (conj P W).coefficient = (NonUnitalStarAlgHom.ofClass W.conjStarAlgEquiv).comp P.coefficient ∧
      (conj P W).group = ContRepresentation.ofMonoidHom
        (W.conjStarAlgEquiv.toMonoidHom.comp P.group.toMonoidHom) := by exact ⟨rfl, rfl⟩

/-- Evaluation of the coefficient homomorphism of `conj P W`. -/
@[simp, grind =] theorem conj_coefficient_apply
    (P : TauCeti.CStarAction.CovariantRepresentation α H) (W : H ≃ₗᵢ[ℂ] H') (a : A) :
    (conj P W).coefficient a = W.conjStarAlgEquiv (P.coefficient a) :=
  by rfl

/-- Evaluation of the group representation of `conj P W`. -/
@[simp, grind =] theorem conj_group_apply
    (P : TauCeti.CStarAction.CovariantRepresentation α H) (W : H ≃ₗᵢ[ℂ] H') (g : G) :
    (conj P W).group g = W.conjStarAlgEquiv (P.group g) := by rfl

/-- Conjugating a covariant representation by a unitary `W` conjugates its integrated
$*$-homomorphism on the convolution algebra. -/
theorem integratedStarAlgHom_conj [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (P : TauCeti.CStarAction.CovariantRepresentation α H)
    (W : H ≃ₗᵢ[ℂ] H') (μ : Measure G) [μ.IsHaarMeasure] (f : ConvolutionAlgebra α μ) :
    (conj P W).integratedStarAlgHom μ f = W.conjStarAlgEquiv (P.integratedStarAlgHom μ f) := by
  ext v
  simp only [integratedStarAlgHom_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply,
    ContinuousLinearMap.comp_apply, integratedOperator_apply]
  change ∫ g : G, (conj P W).coefficient (f.ofConv g) ((conj P W).group g v) ∂μ =
    (W : H →L[ℂ] H') (∫ g : G, P.coefficient (f.ofConv g) (P.group g (W.symm v)) ∂μ)
  rw [← (W : H →L[ℂ] H').integral_comp_comm (P.integrable_integrand μ f.ofConv (W.symm v))]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only; rw [conj_coefficient_apply, conj_group_apply]; simp

/-- Conjugating a covariant representation by a unitary `W` conjugates its integrated
representation of the full crossed product. -/
theorem integratedFull_conj [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (P : TauCeti.CStarAction.CovariantRepresentation α H)
    (W : H ≃ₗᵢ[ℂ] H') (μ : Measure G) [μ.IsHaarMeasure] (x : FullCrossedProduct α μ) :
    (conj P W).integratedFull μ x = W.conjStarAlgEquiv (P.integratedFull μ x) :=
  FullCrossedProduct.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ by
    rw [integratedFull_of, integratedFull_of, integratedStarAlgHom_conj]

end Conj

end CovariantRepresentation

section CovariantAssembledIndex

variable {G X H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [MulAction G X] [ProperSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : TauCeti.CStarAction.CovariantRepresentation (ofZeroAtInfty G X) H)
  (μ : Measure G) [μ.IsHaarMeasure]
  (F : H →L[ℂ] H) (hF : IsSelfAdjoint F)
  (hc_comm : ∀ f : ConvolutionAlgebra (ofZeroAtInfty G X) μ,
    IsCompactOperator ⇑(F * P.integratedStarAlgHom μ f - P.integratedStarAlgHom μ f * F))
  (hs_sq : ∀ f : ConvolutionAlgebra (ofZeroAtInfty G X) μ,
    IsCompactOperator ⇑((F * F - 1) * P.integratedStarAlgHom μ f))
  (γ : H →L[ℂ] H) (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1)
  (hγπ : ∀ a : C₀(X, ℂ), Commute γ (P.coefficient a))
  (hγU : ∀ g : G, Commute γ (P.group g)) (hγF : γ * F = -(F * γ))

/-- Assembled equivariant Fredholm index $\mu_{\mathrm{ind}}(P, F, \gamma; c) \in \mathbb{Z}$
associated directly to a covariant representation $P = (\pi, U)$ of `ofZeroAtInfty G X` and a
grading-odd self-adjoint Fredholm operator $(F, \gamma)$ on $H$. -/
def assembledIndexOfCovariant (c : C_c(X, ℝ)) : ℤ :=
  assembledEvenIndex
    (P.evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF) c

/-- Unfolding identity for `assembledIndexOfCovariant`. -/
theorem assembledIndexOfCovariant_def (c : C_c(X, ℝ)) :
    assembledIndexOfCovariant P μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF c =
      assembledEvenIndex
        (P.evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF) c := by rfl

/-- Cutoff invariance of `assembledIndexOfCovariant` for any two proper cutoff functions
$c_1, c_2 \in C_c(X, \mathbb{R})$. -/
theorem assembledIndexOfCovariant_eq_of_isProperCutoff {c₁ c₂ : C_c(X, ℝ)}
    (hc₁ : ProperSMul.IsProperCutoff G μ c₁) (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    assembledIndexOfCovariant P μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF c₁ =
      assembledIndexOfCovariant P μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF c₂ := by
  rw [assembledIndexOfCovariant_def, assembledIndexOfCovariant_def]
  exact assembledEvenIndex_eq_of_isProperCutoff _ hc₁ hc₂

/-- Unitary conjugation invariance of `assembledIndexOfCovariant` under $W : H \simeq_{\mathbb{C}}
H'$. -/
theorem assembledIndexOfCovariant_conj {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (W : H ≃ₗᵢ[ℂ] H') (c : C_c(X, ℝ)) :
    assembledIndexOfCovariant (CovariantRepresentation.conj P W) μ (W.conjStarAlgEquiv F)
      (hF.map W.conjStarAlgEquiv)
      (fun f ↦ by
        rw [CovariantRepresentation.integratedStarAlgHom_conj, ← map_mul, ← map_mul, ← map_sub]
        exact (hc_comm f).conjStarAlgEquiv W)
      (fun f ↦ by
        rw [CovariantRepresentation.integratedStarAlgHom_conj, ← map_mul,
          ← map_one W.conjStarAlgEquiv, ← map_sub, ← map_mul]
        exact (hs_sq f).conjStarAlgEquiv W)
      (W.conjStarAlgEquiv γ) (hγ.map W.conjStarAlgEquiv) (by rw [← map_mul, hγγ, map_one])
      (fun a ↦ by rw [CovariantRepresentation.conj_coefficient_apply]; exact (hγπ a).map _)
      (fun g ↦ by rw [CovariantRepresentation.conj_group_apply]; exact (hγU g).map _)
      (by rw [← map_mul, hγF, map_neg, map_mul]) c =
      assembledIndexOfCovariant P μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF c := by
  let M := P.evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF
  rw [assembledIndexOfCovariant_def, assembledIndexOfCovariant_def,
    assembledEvenIndex_def, assembledEvenIndex_def,
    show (P.evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU
        hγF).evenIndexPairing (fullCutoffProjection G μ c) =
      M.evenIndexPairing (fullCutoffProjection G μ c) from rfl,
    ← M.evenIndexPairing_conj W (fullCutoffProjection G μ c)]
  refine PaperLib.EvenFredholmModule.evenIndexPairing_congr _ _ ?_ (by simp [M]) (by simp [M])
  rw [TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_rep,
    CovariantRepresentation.integratedFull_conj, TauCeti.EvenFredholmModule.conj_toFredholmModule,
    TauCeti.FredholmModule.conj_rep_apply,
    TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_rep]

/-- Grading-odd self-adjoint perturbations $K \in \mathcal{B}(H)$ with $K(\pi \rtimes U)(f)$
compact on $C_c(G, C_0(X, \mathbb{C}))$ preserve `assembledIndexOfCovariant` at proper cutoffs. -/
theorem assembledIndexOfCovariant_perturb (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ f : ConvolutionAlgebra (ofZeroAtInfty G X) μ,
      IsCompactOperator ⇑(K * P.integratedStarAlgHom μ f)) (hγK : γ * K = -(K * γ))
    {c : C_c(X, ℝ)} (hc : ProperSMul.IsProperCutoff G μ c) :
    assembledIndexOfCovariant P μ (F + K) (hF.add hK)
      (fun f ↦ ContinuousLinearMap.isCompactOperator_add_commutator (hc_comm f) (hKc f) (by
        simpa only [star_mul, map_star, star_star, hK.star_eq] using (hKc (star f)).star))
      (fun f ↦ ContinuousLinearMap.isCompactOperator_add_mul_self_sub_one_mul
        (hc_comm f) (hs_sq f) (hKc f))
      γ hγ hγγ hγπ hγU (by rw [mul_add, add_mul, hγF, hγK, neg_add]) c =
      assembledIndexOfCovariant P μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF c := by
  let M := P.evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF
  have hKc_full : ∀ x : FullCrossedProduct (ofZeroAtInfty G X) μ,
      IsCompactOperator ⇑(K * M.rep x) := fun x ↦ by
    rw [TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_rep]
    exact P.isCompactOperator_comp_integratedFull μ (K * ·) (by fun_prop) hKc x
  have hγK' : M.grading * K = -(K * M.grading) := by
    rw [TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_grading]
    exact hγK
  rw [assembledIndexOfCovariant_def, assembledIndexOfCovariant_def,
    show assembledEvenIndex
        (P.evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF) c =
      assembledEvenIndex M c from rfl,
    ← assembledEvenIndex_perturb M K hK hKc_full hγK' hc,
    assembledEvenIndex_def, assembledEvenIndex_def]
  refine PaperLib.EvenFredholmModule.evenIndexPairing_congr _ _ ?_ (by simp [M]) (by simp [M])
  rw [TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_rep,
    TauCeti.EvenFredholmModule.perturb_toFredholmModule, TauCeti.FredholmModule.perturb_rep,
    TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_rep]

/-- Degenerate equivariant cycles — where $F$ commutes strictly with $\pi(a)$ and $U_g$ and
$(F^2 - 1)\pi(a) = 0$ — have vanishing assembled index at every proper cutoff function $c$. -/
theorem assembledIndexOfCovariant_eq_zero_of_degenerate
    (hFπ : ∀ a : C₀(X, ℂ), Commute F (P.coefficient a))
    (hFU : ∀ g : G, Commute F (P.group g))
    (hFsq : ∀ a : C₀(X, ℂ), (F * F - 1) * P.coefficient a = 0)
    {c : C_c(X, ℝ)} (hc : ProperSMul.IsProperCutoff G μ c) :
    assembledIndexOfCovariant P μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF c = 0 := by
  let M := P.evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF
  have hMop : M.operator = F := by simp [M]
  rw [assembledIndexOfCovariant_def]
  refine assembledEvenIndex_eq_zero_of_degenerate M hc ?_ ?_
  · rw [hMop, TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_rep]
    exact (P.commute_integratedFull μ hFπ hFU _).eq
  · rw [hMop, TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_rep,
      fullCutoffProjection_def, P.integratedFull_of, P.integratedStarAlgHom_apply]
    ext v
    rw [mul_apply_eq_comp, zero_apply,
      TauCeti.CStarAction.CovariantRepresentation.integratedOperator_apply,
      ← (F * F - 1).integral_comp_comm (P.integrable_integrand μ _ v)]
    have hzero : (fun g : G ↦ (F * F - 1)
        (P.coefficient ((cutoffProjection G μ c).ofConv g) (P.group g v))) = fun _ ↦ 0 := by
      ext g; simpa only [mul_apply_eq_comp, zero_apply] using
        DFunLike.congr_fun (hFsq ((cutoffProjection G μ c).ofConv g)) (P.group g v)
    rw [hzero, integral_zero]

end CovariantAssembledIndex

section RegularAssembledIndex

universe u v w z

variable {G : Type u} {X : Type v} {H₀ : Type w} {H : Type z}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [MulAction G X] [ProperSMul G X]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {ρ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Assembled even Fredholm index over the concrete regular crossed product
`regularAlgebra (ofZeroAtInfty G X) ρ μ` evaluated at `regularCutoffProjection G μ ρ c`. -/
def regularAssembledEvenIndex
    (M : TauCeti.EvenFredholmModule (regularAlgebra (ofZeroAtInfty G X) ρ μ) H)
    (c : C_c(X, ℝ)) : ℤ :=
  M.evenIndexPairing (regularCutoffProjection G μ ρ c)

/-- Unfolding identity for `regularAssembledEvenIndex`. -/
theorem regularAssembledEvenIndex_def
    (M : TauCeti.EvenFredholmModule (regularAlgebra (ofZeroAtInfty G X) ρ μ) H) (c : C_c(X, ℝ)) :
    regularAssembledEvenIndex M c = M.evenIndexPairing (regularCutoffProjection G μ ρ c) := by rfl

/-- Fredholmness of the regular assembled chiral operator $D_{\mathrm{of}_r(p_c)}^+$ at any proper
cutoff function $c$. -/
theorem isFredholm_chiralPlus_regularCutoffProjection
    (M : TauCeti.EvenFredholmModule (regularAlgebra (ofZeroAtInfty G X) ρ μ) H)
    {c : C_c(X, ℝ)} (hc : ProperSMul.IsProperCutoff G μ c) :
    ContinuousLinearMap.IsFredholm (M.chiralPlus (regularCutoffProjection G μ ρ c)) :=
  M.isFredholm_chiralPlus (isStarProjection_regularCutoffProjection ρ hc)

/-- Cutoff invariance of `regularAssembledEvenIndex` over every concrete regular crossed product
`regularAlgebra (ofZeroAtInfty G X) ρ μ`. -/
theorem regularAssembledEvenIndex_eq_of_isProperCutoff
    (M : TauCeti.EvenFredholmModule (regularAlgebra (ofZeroAtInfty G X) ρ μ) H)
    {c₁ c₂ : C_c(X, ℝ)} (hc₁ : ProperSMul.IsProperCutoff G μ c₁)
    (hc₂ : ProperSMul.IsProperCutoff G μ c₂) :
    regularAssembledEvenIndex M c₁ = regularAssembledEvenIndex M c₂ := by
  rw [regularAssembledEvenIndex_def, regularAssembledEvenIndex_def]
  exact PaperLib.EvenFredholmModule.evenIndexPairing_eq_of_murrayVonNeumannEquiv M
    (isStarProjection_regularCutoffProjection ρ hc₁).isIdempotentElem
    (murrayVonNeumannEquiv_regularCutoffProjection ρ hc₁ hc₂)

end RegularAssembledIndex

section RegularFromFull

universe u v z

variable {G : Type u} {X : Type v} {H₀ : Type v} {H : Type z}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [MulAction G X] [ProperSMul G X]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  (ρ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Image of `fullCutoffProjection G μ c` under the regular quotient
`RegularCrossedProduct.fromFull`. -/
@[simp, grind =] theorem fromFull_fullCutoffProjection (c : C_c(X, ℝ)) :
    RegularCrossedProduct.fromFull (ofZeroAtInfty G X) μ ρ (fullCutoffProjection G μ c) =
      regularCutoffProjection G μ ρ c := by
  rw [fullCutoffProjection_def, regularCutoffProjection_def, RegularCrossedProduct.fromFull_of]

/-- Pulling back a regular crossed-product Fredholm module along `RegularCrossedProduct.fromFull`
yields a full crossed-product Fredholm module with the exact same assembled index. -/
theorem assembledEvenIndex_comap_fromFull
    (M : TauCeti.EvenFredholmModule (regularAlgebra (ofZeroAtInfty G X) ρ μ) H) (c : C_c(X, ℝ)) :
    assembledEvenIndex
        (PaperLib.EvenFredholmModule.comap M
          (RegularCrossedProduct.fromFull (ofZeroAtInfty G X) μ ρ)) c =
      regularAssembledEvenIndex M c := by
  rw [assembledEvenIndex_def, regularAssembledEvenIndex_def,
    PaperLib.EvenFredholmModule.evenIndexPairing_comap, fromFull_fullCutoffProjection]

end RegularFromFull

/-! ### 4. Compact-Group Haar Equivariant Index Specialization on `PUnit` -/

section CompactGroupPUnitIndex

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : ContRepresentation ℂ G H) (hU : U.IsUnitary)
  (hcont : ∀ v : H, Continuous fun g : G ↦ U g v) (μ : Measure G) [μ.IsHaarMeasure]
  (F : H →L[ℂ] H) (hF : IsSelfAdjoint F)
  (hc_comm : ∀ f : ConvolutionAlgebra (ofZeroAtInfty G PUnit.{1}) μ,
    IsCompactOperator ⇑(F *
      (TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU hcont).integratedStarAlgHom
        μ f -
      (TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU hcont).integratedStarAlgHom
        μ f * F))
  (hs_sq : ∀ f : ConvolutionAlgebra (ofZeroAtInfty G PUnit.{1}) μ,
    IsCompactOperator ⇑((F * F - 1) *
      (TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU hcont).integratedStarAlgHom
        μ f))
  (γ : H →L[ℂ] H) (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1)
  (hγπ : ∀ a : C₀(PUnit.{1}, ℂ),
    Commute γ
      ((TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU hcont).coefficient a))
  (hγU : ∀ g : G,
    Commute γ ((TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU hcont).group g))
  (hγF : γ * F = -(F * γ))

/-- In `(ofUnitaryPUnit U hU hcont).evenFredholmModuleOfIntegrated`, the Haar cutoff projection
`haarCutoffPUnit G μ` acts as the orthogonal projection `U.invariants.starProjection` onto $H^G$. -/
theorem rep_ofUnitaryPUnit_haarCutoffPUnit :
    let _ : CompleteSpace U.invariants := (isClosed_invariants U).completeSpace_coe
    ((TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU
        hcont).evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF).rep
      (fullCutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ))) =
      U.invariants.starProjection := by
  let _ : CompleteSpace U.invariants := (isClosed_invariants U).completeSpace_coe
  ext v; rw [TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_rep,
    fullCutoffProjection_def, TauCeti.CStarAction.CovariantRepresentation.integratedFull_of]
  exact (integratedStarAlgHom_cutoffProjection_haarCutoffPUnit_apply U hU hcont μ v).2

/-- For a compact group $G$ acting unitarily via $U$ on $H$, the positive chiral subspace at
`haarCutoffPUnit G μ` equals $H_+^G = H^G \cap \mathrm{ran}\,\Gamma_+$. -/
theorem posSubspace_ofUnitaryPUnit_haarCutoffPUnit :
    let M := (TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU
      hcont).evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF
    M.posSubspace (fullCutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ))) =
      U.invariants ⊓ LinearMap.range (M.posGradingProj : H →ₗ[ℂ] H) := by
  let _ : CompleteSpace U.invariants := (isClosed_invariants U).completeSpace_coe
  intro M
  have hp := isStarProjection_fullCutoffProjection (ProperSMul.isProperCutoff_haarCutoffPUnit G μ :
    ProperSMul.IsProperCutoff G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ)))
  rw [PaperLib.EvenFredholmModule.posSubspace_eq_inf M hp.isIdempotentElem,
    rep_ofUnitaryPUnit_haarCutoffPUnit U hU hcont μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF,
    Submodule.range_starProjection]

/-- For a compact group $G$ acting unitarily via $U$ on $H$, the negative chiral subspace at
`haarCutoffPUnit G μ` equals $H_-^G = H^G \cap \mathrm{ran}\,\Gamma_-$. -/
theorem negSubspace_ofUnitaryPUnit_haarCutoffPUnit :
    let M := (TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU
      hcont).evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF
    M.negSubspace (fullCutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ))) =
      U.invariants ⊓ LinearMap.range (M.negGradingProj : H →ₗ[ℂ] H) := by
  let _ : CompleteSpace U.invariants := (isClosed_invariants U).completeSpace_coe
  intro M
  have hp := isStarProjection_fullCutoffProjection (ProperSMul.isProperCutoff_haarCutoffPUnit G μ :
    ProperSMul.IsProperCutoff G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ)))
  rw [PaperLib.EvenFredholmModule.negSubspace_eq_inf M hp.isIdempotentElem,
    rep_ofUnitaryPUnit_haarCutoffPUnit U hU hcont μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF,
    Submodule.range_starProjection]

/-- Membership in the assembled positive chiral subspace on `PUnit`:
$v \in \mathcal{H}_{p_{\mathrm{Haar}}, +} \iff v \in H^G \text{ and } \gamma v = v$. -/
@[grind =] theorem mem_posSubspace_ofUnitaryPUnit_haarCutoffPUnit_iff (v : H) :
    v ∈ ((TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU
        hcont).evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU
        hγF).posSubspace
      (fullCutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ))) ↔
      v ∈ U.invariants ∧ γ v = v := by
  rw [posSubspace_ofUnitaryPUnit_haarCutoffPUnit, Submodule.mem_inf,
    PaperLib.EvenFredholmModule.mem_range_posGradingProj_iff,
    TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_grading]

/-- Membership in the assembled negative chiral subspace on `PUnit`:
$v \in \mathcal{H}_{p_{\mathrm{Haar}}, -} \iff v \in H^G \text{ and } \gamma v = -v$. -/
@[grind =] theorem mem_negSubspace_ofUnitaryPUnit_haarCutoffPUnit_iff (v : H) :
    v ∈ ((TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU
        hcont).evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU
        hγF).negSubspace
      (fullCutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ))) ↔
      v ∈ U.invariants ∧ γ v = -v := by
  rw [negSubspace_ofUnitaryPUnit_haarCutoffPUnit, Submodule.mem_inf,
    PaperLib.EvenFredholmModule.mem_range_negGradingProj_iff,
    TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_grading]

/-- When $F$ commutes strictly with $U$, the assembled chiral operator
$D_{\mathrm{of}(p_{\mathrm{Haar}})}^+ : H_+^G \to H_-^G$ acts directly as $v \mapsto F v$. -/
theorem coe_chiralPlus_ofUnitaryPUnit_haarCutoffPUnit_apply_of_commute
    (hFU : ∀ g : G, Commute F (U g))
    (x : ((TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU
        hcont).evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU
        hγF).posSubspace
      (fullCutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ)))) :
    (((TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU
        hcont).evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU
        hγF).chiralPlus
      (fullCutoffProjection G μ (ProperSMul.haarCutoffPUnit G μ : C_c(PUnit.{1}, ℝ))) x : H) =
      F x := by
  let _ : CompleteSpace U.invariants := (isClosed_invariants U).completeSpace_coe
  obtain ⟨hx_inv, hx_γ⟩ := (mem_posSubspace_ofUnitaryPUnit_haarCutoffPUnit_iff
    U hU hcont μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF (x : H)).mp x.2
  have hFx_inv : F x ∈ U.invariants := by
    rw [ContRepresentation.mem_invariants]; intro g
    have hcomm := DFunLike.congr_fun (hFU g).symm.eq (x : H)
    simp only [mul_apply_eq_comp] at hcomm; rw [hcomm, hx_inv g]
  have hFx_γ : γ (F x) = -(F x) := by
    have hanti := DFunLike.congr_fun hγF (x : H)
    simp only [mul_apply_eq_comp, neg_apply] at hanti; rw [hanti, hx_γ]
  let M := (TauCeti.CStarAction.CovariantRepresentation.ofUnitaryPUnit U hU
    hcont).evenFredholmModuleOfIntegrated μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF
  have hMop : M.operator = F := by simp [M]
  have hFx_neg : M.negGradingProj (F x) = F x := by
    have hmem : F (x : H) ∈ LinearMap.range (M.negGradingProj : H →ₗ[ℂ] H) := by
      rw [PaperLib.EvenFredholmModule.mem_range_negGradingProj_iff M,
        TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_grading]
      exact hFx_γ
    exact ContinuousLinearMap.IsIdempotentElem.apply_coe_range
      M.isStarProjection_negGradingProj.isIdempotentElem ⟨F x, hmem⟩
  change M.chiralPlus _ x = F x
  rw [TauCeti.EvenFredholmModule.coe_chiralPlus_apply, hMop,
    TauCeti.EvenFredholmModule.repNegProj_apply,
    rep_ofUnitaryPUnit_haarCutoffPUnit U hU hcont μ F hF hc_comm hs_sq γ hγ hγγ hγπ hγU hγF,
    hFx_neg, Submodule.starProjection_eq_self_iff.mpr hFx_inv]

end CompactGroupPUnitIndex

/-! ### 5. Induced Finite-Group Cycles and Nontrivial Witnesses on $\mathbb{Z}/2\mathbb{Z}$ -/

section FiniteGroupCovariant

variable (G : Type*) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

private def discreteDiagCoeff [Fintype G] [TopologicalSpace G] [CompleteSpace H₀]
    (M₀ : TauCeti.EvenFredholmModule ℂ H₀) :
    C₀(G, ℂ) →⋆ₙₐ[ℂ] (PiLp 2 (fun _ : G ↦ H₀) →L[ℂ] PiLp 2 (fun _ : G ↦ H₀)) where
  toFun f := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : G ↦ H₀)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.piMap (fun g : G ↦ M₀.rep (f g)) ∘L
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : G ↦ H₀)).toContinuousLinearMap
  map_smul' c f := by ext ξ i; exact DFunLike.congr_fun (map_smul M₀.rep c (f i)) (ξ i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η; simp only [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪M₀.rep (star (f i)) (ξ i), η i⟫_ℂ = ⟪ξ i, M₀.rep (f i) (η i)⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

@[local simp] private lemma discreteDiagCoeff_apply [Fintype G] [TopologicalSpace G]
    [CompleteSpace H₀]
    (M₀ : TauCeti.EvenFredholmModule ℂ H₀) (f : C₀(G, ℂ)) (ξ : PiLp 2 (fun _ : G ↦ H₀)) (i : G) :
    discreteDiagCoeff G M₀ f ξ i = M₀.rep (f i) (ξ i) := rfl

private def discreteLeftShiftGroup [Group G] [Fintype G] :
    ContRepresentation ℂ G (PiLp 2 (fun _ : G ↦ H₀)) :=
  ContRepresentation.ofMonoidHom
    { toFun g := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ H₀
        (Equiv.mulLeft g)).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by ext ξ i; change ξ ((1 : G)⁻¹ * i) = ξ i; simp
      map_mul' g h := by
        ext ξ i; change ξ ((g * h)⁻¹ * i) = ξ (h⁻¹ * (g⁻¹ * i)); rw [mul_inv_rev, mul_assoc] }

@[local simp] private lemma discreteLeftShiftGroup_apply [Group G] [Fintype G] (g : G)
    (ξ : PiLp 2 (fun _ : G ↦ H₀)) (i : G) :
    discreteLeftShiftGroup G (H₀ := H₀) g ξ i = ξ (g⁻¹ * i) := rfl

variable [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G] [CompleteSpace H₀]

/-- Covariant representation of `(ofZeroAtInfty G G)` on $\ell^2(G, H_0)$ induced by
$M_0 : \mathrm{EvenFredholmModule}\ \mathbb{C}\ H_0$ on a finite discrete group $G$. -/
def discreteInducedCovariant (M₀ : TauCeti.EvenFredholmModule ℂ H₀) :
    TauCeti.CStarAction.CovariantRepresentation (ofZeroAtInfty G G) (PiLp 2 (fun _ : G ↦ H₀)) where
  coefficient := discreteDiagCoeff G M₀
  group := discreteLeftShiftGroup G
  isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g ξ ↦
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ H₀ (Equiv.mulLeft g)).norm_map ξ
  continuous_orbit _ := continuous_of_discreteTopology
  covariance g f ξ := by ext i; simp [smul_eq_mul]

/-- Characterization of the coefficient and group actions of `discreteInducedCovariant G M₀`. -/
lemma discreteInducedCovariant_def (M₀ : TauCeti.EvenFredholmModule ℂ H₀) :
    (∀ (f : C₀(G, ℂ)) (ξ : PiLp 2 (fun _ : G ↦ H₀)) (i : G),
        (discreteInducedCovariant G M₀).coefficient f ξ i = M₀.rep (f i) (ξ i)) ∧
      (∀ (g : G) (ξ : PiLp 2 (fun _ : G ↦ H₀)) (i : G),
        (discreteInducedCovariant G M₀).group g ξ i = ξ (g⁻¹ * i)) := by
  exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Evaluation formula for the coefficient representation of `discreteInducedCovariant`. -/
@[simp, grind =]
theorem discreteInducedCovariant_coefficient_apply (M₀ : TauCeti.EvenFredholmModule ℂ H₀)
    (f : C₀(G, ℂ)) (ξ : PiLp 2 (fun _ : G ↦ H₀)) (i : G) :
    (discreteInducedCovariant G M₀).coefficient f ξ i = M₀.rep (f i) (ξ i) := by rfl

/-- Evaluation formula for the unitary group action of `discreteInducedCovariant`. -/
@[simp, grind =]
theorem discreteInducedCovariant_group_apply (M₀ : TauCeti.EvenFredholmModule ℂ H₀) (g : G)
    (ξ : PiLp 2 (fun _ : G ↦ H₀)) (i : G) :
    (discreteInducedCovariant G M₀).group g ξ i = ξ (g⁻¹ * i) := by rfl

end FiniteGroupCovariant

section FiniteGroupInduction

variable (G : Type*) [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

private lemma integratedStarAlgHom_discreteInducedCovariant_eq_matrixRep
    (M₀ : TauCeti.EvenFredholmModule ℂ H₀)
    (φ : ConvolutionAlgebra (ofZeroAtInfty G G) (Measure.count : Measure G)) :
    (discreteInducedCovariant G M₀).integratedStarAlgHom (Measure.count : Measure G) φ =
      (M₀.matrixAmplify G).rep (Matrix.of fun i j : G ↦ φ.ofConv (i * j⁻¹) i) := by
  have hrep : (M₀.matrixAmplify G).rep = M₀.matrixRep := by
    rw [TauCeti.EvenFredholmModule.matrixAmplify_toFredholmModule,
      TauCeti.FredholmModule.matrixAmplify_rep]
  ext ξ i; rw [TauCeti.CStarAction.CovariantRepresentation.integratedStarAlgHom_apply,
    TauCeti.CStarAction.CovariantRepresentation.integratedOperator_apply, integral_count,
    hrep, TauCeti.FredholmModule.matrixRep_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [discreteInducedCovariant_coefficient_apply, discreteInducedCovariant_group_apply]
  exact Fintype.sum_equiv (Equiv.inv G |>.trans (Equiv.mulRight i)) _ _ fun g ↦ by
    simp [Equiv.trans_apply]

/-- Induced equivariant `EvenFredholmModule` over $C_0(G, \mathbb{C}) \rtimes_\alpha G$ on
$\ell^2(G, H_0)$ built from $M_0 : \mathrm{EvenFredholmModule}\ \mathbb{C}\ H_0$ on a finite
discrete group $G$ equipped with counting measure. -/
def discreteInducedEvenModule (M₀ : TauCeti.EvenFredholmModule ℂ H₀) :
    TauCeti.EvenFredholmModule (FullCrossedProduct (ofZeroAtInfty G G) (Measure.count : Measure G))
      (PiLp 2 (fun _ : G ↦ H₀)) :=
  (discreteInducedCovariant G M₀).evenFredholmModuleOfIntegrated (Measure.count : Measure G)
    (M₀.matrixAmplify G).operator (M₀.matrixAmplify G).isSelfAdjoint_operator
    (fun φ ↦ by
      rw [integratedStarAlgHom_discreteInducedCovariant_eq_matrixRep]
      exact (M₀.matrixAmplify G).isCompactOperator_commutator _)
    (fun φ ↦ by
      rw [integratedStarAlgHom_discreteInducedCovariant_eq_matrixRep]
      exact (M₀.matrixAmplify G).isCompactOperator_mul_self_sub_one_mul _)
    (M₀.matrixAmplify G).grading (M₀.matrixAmplify G).isSelfAdjoint_grading
    (M₀.matrixAmplify G).grading_mul_grading
    (fun f ↦ by
      ext ξ i
      rw [TauCeti.EvenFredholmModule.matrixAmplify_grading, mul_apply_eq_comp, mul_apply_eq_comp,
        PiLp.diagStarAlgHom_apply, discreteInducedCovariant_coefficient_apply,
        discreteInducedCovariant_coefficient_apply, PiLp.diagStarAlgHom_apply]
      simpa only [mul_apply_eq_comp] using
        DFunLike.congr_fun (M₀.commute_grading_rep (f i)).eq (ξ i))
    (fun g ↦ by ext ξ i; simp [TauCeti.EvenFredholmModule.matrixAmplify_grading])
    (M₀.matrixAmplify G).grading_mul_operator

/-- Defining representation, operator, and grading of `discreteInducedEvenModule G M₀`. -/
lemma discreteInducedEvenModule_def (M₀ : TauCeti.EvenFredholmModule ℂ H₀) :
    (discreteInducedEvenModule G M₀).rep =
        (discreteInducedCovariant G M₀).integratedFull (Measure.count : Measure G) ∧
      (discreteInducedEvenModule G M₀).operator = (M₀.matrixAmplify G).operator ∧
      (discreteInducedEvenModule G M₀).grading = (M₀.matrixAmplify G).grading :=
  ⟨TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_rep _ _ _ _ _ _ _ _
      _ _ _ _,
    by simp [discreteInducedEvenModule],
    TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated_grading _ _ _ _ _ _ _
      _ _ _ _ _⟩

/-- For any finite discrete group $G$, any even Fredholm module $M_0$ over $\mathbb{C}$, and any
proper cutoff function $c \in C_c(G, \mathbb{R})$ with respect to counting measure, the assembled
index of `discreteInducedEvenModule G M₀` equals `M₀.evenIndexPairing 1`. -/
theorem assembledEvenIndex_discreteInducedEvenModule (M₀ : TauCeti.EvenFredholmModule ℂ H₀)
    {c : C_c(G, ℝ)} (hc : ProperSMul.IsProperCutoff G (Measure.count : Measure G) c) :
    assembledEvenIndex (discreteInducedEvenModule G M₀) c = M₀.evenIndexPairing 1 := by
  classical
  let c₁ : C_c(G, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun x : G ↦ if x = 1 then (1 : ℝ) else 0, continuous_of_discreteTopology⟩
  have hc₁ : ProperSMul.IsProperCutoff G (Measure.count : Measure G) c₁ := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · change 0 ≤ if x = 1 then (1 : ℝ) else 0; split_ifs <;> norm_num
    · rw [integral_count]
      have hsum : (∑ g : G, c₁ (g⁻¹ • x)) = ∑ g : G, if g = x then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun g _ ↦ by
          change (if g⁻¹ * x = 1 then (1 : ℝ) else 0) = if g = x then 1 else 0
          simp [inv_mul_eq_one, eq_comm]
      rw [hsum, Finset.sum_ite_eq' Finset.univ x]; simp
  rw [assembledEvenIndex_eq_of_isProperCutoff (discreteInducedEvenModule G M₀) hc hc₁,
    assembledEvenIndex_def]
  have hmat : (Matrix.of fun i j : G ↦
        (cutoffProjection G (Measure.count : Measure G) c₁).ofConv (i * j⁻¹) i) =
      Matrix.single (1 : G) (1 : G) (1 : ℂ) := by
    ext i j
    rw [Matrix.of_apply, cutoffProjection_ofConv_apply, modularCharacter_eq_one_of_compactSpace,
      NNReal.coe_one, Real.sqrt_one, one_mul, show (i * j⁻¹)⁻¹ • i = j by simp [smul_eq_mul]]
    change (((Real.sqrt ((if i = 1 then (1 : ℝ) else 0) *
      (if j = 1 then (1 : ℝ) else 0))) : ℝ) : ℂ) = Matrix.single (1 : G) (1 : G) (1 : ℂ) i j
    by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp [hi, hj, Matrix.single, eq_comm]
  have hrep : (discreteInducedEvenModule G M₀).rep
      (fullCutoffProjection G (Measure.count : Measure G) c₁) =
      (M₀.matrixAmplify G).rep (Matrix.single (1 : G) (1 : G) (1 : ℂ)) := by
    rw [(discreteInducedEvenModule_def G M₀).1, fullCutoffProjection_def,
      TauCeti.CStarAction.CovariantRepresentation.integratedFull_of,
      integratedStarAlgHom_discreteInducedCovariant_eq_matrixRep, hmat]
  rw [PaperLib.EvenFredholmModule.evenIndexPairing_congr (discreteInducedEvenModule G M₀)
    (M₀.matrixAmplify G) hrep (discreteInducedEvenModule_def G M₀).2.1
    (discreteInducedEvenModule_def G M₀).2.2]
  exact PaperLib.EvenFredholmModule.evenIndexPairing_matrixAmplify_single M₀ (1 : G) (1 : ℂ)

end FiniteGroupInduction

section Z2AssembledWitnesses

/-- Explicit equivariant even Fredholm module over the full crossed product of
`Multiplicative (ZMod 2)` acting on itself, induced from `lp.shiftEvenFredholmModule`. -/
def z2ShiftAssembledModule :
    TauCeti.EvenFredholmModule (FullCrossedProduct
        (ofZeroAtInfty (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
        (Measure.count : Measure (Multiplicative (ZMod 2))))
      (PiLp 2 (fun _ : Multiplicative (ZMod 2) ↦
        WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2))) :=
  discreteInducedEvenModule (Multiplicative (ZMod 2)) lp.shiftEvenFredholmModule

/-- Unfolding identity for `z2ShiftAssembledModule`. -/
lemma z2ShiftAssembledModule_def : z2ShiftAssembledModule =
    discreteInducedEvenModule (Multiplicative (ZMod 2)) lp.shiftEvenFredholmModule := by rfl

/-- Opposite explicit equivariant even Fredholm module over the full crossed product of
`Multiplicative (ZMod 2)` acting on itself, induced from `lp.shiftOpEvenFredholmModule`. -/
def z2ShiftOpAssembledModule :
    TauCeti.EvenFredholmModule (FullCrossedProduct
        (ofZeroAtInfty (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
        (Measure.count : Measure (Multiplicative (ZMod 2))))
      (PiLp 2 (fun _ : Multiplicative (ZMod 2) ↦
        WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2))) :=
  discreteInducedEvenModule (Multiplicative (ZMod 2)) lp.shiftOpEvenFredholmModule

/-- Unfolding identity for `z2ShiftOpAssembledModule`. -/
lemma z2ShiftOpAssembledModule_def : z2ShiftOpAssembledModule =
    discreteInducedEvenModule (Multiplicative (ZMod 2)) lp.shiftOpEvenFredholmModule := by rfl

/-- At `ProperSMul.z2IndicatorCutoff`, `z2ShiftAssembledModule` has assembled index $-1$. -/
@[simp] theorem assembledEvenIndex_z2ShiftAssembledModule_z2IndicatorCutoff :
    assembledEvenIndex z2ShiftAssembledModule ProperSMul.z2IndicatorCutoff = -1 := by
  rw [z2ShiftAssembledModule_def, assembledEvenIndex_discreteInducedEvenModule
    (Multiplicative (ZMod 2)) lp.shiftEvenFredholmModule
    ProperSMul.isProperCutoff_z2IndicatorCutoff, lp.evenIndexPairing_shiftEvenFredholmModule_one]

/-- At `ProperSMul.z2UniformCutoff`, `z2ShiftAssembledModule` also has assembled index $-1$. -/
@[simp] theorem assembledEvenIndex_z2ShiftAssembledModule_z2UniformCutoff :
    assembledEvenIndex z2ShiftAssembledModule ProperSMul.z2UniformCutoff = -1 := by
  rw [z2ShiftAssembledModule_def, assembledEvenIndex_discreteInducedEvenModule
    (Multiplicative (ZMod 2)) lp.shiftEvenFredholmModule ProperSMul.isProperCutoff_z2UniformCutoff,
    lp.evenIndexPairing_shiftEvenFredholmModule_one]

/-- Explicit cutoff invariance witness on `Multiplicative (ZMod 2)` comparing the distinct proper
cutoffs `z2IndicatorCutoff` and `z2UniformCutoff` on `z2ShiftAssembledModule`. -/
theorem assembledEvenIndex_z2ShiftAssembledModule_eq :
    assembledEvenIndex z2ShiftAssembledModule ProperSMul.z2IndicatorCutoff =
      assembledEvenIndex z2ShiftAssembledModule ProperSMul.z2UniformCutoff :=
  assembledEvenIndex_eq_of_isProperCutoff z2ShiftAssembledModule
    ProperSMul.isProperCutoff_z2IndicatorCutoff ProperSMul.isProperCutoff_z2UniformCutoff

/-- At `ProperSMul.z2IndicatorCutoff`, `z2ShiftOpAssembledModule` has assembled index $+1$. -/
@[simp] theorem assembledEvenIndex_z2ShiftOpAssembledModule_z2IndicatorCutoff :
    assembledEvenIndex z2ShiftOpAssembledModule ProperSMul.z2IndicatorCutoff = 1 := by
  rw [z2ShiftOpAssembledModule_def, assembledEvenIndex_discreteInducedEvenModule
    (Multiplicative (ZMod 2)) lp.shiftOpEvenFredholmModule
    ProperSMul.isProperCutoff_z2IndicatorCutoff, lp.evenIndexPairing_shiftOpEvenFredholmModule_one]

/-- At `ProperSMul.z2UniformCutoff`, `z2ShiftOpAssembledModule` also has assembled index $+1$. -/
@[simp] theorem assembledEvenIndex_z2ShiftOpAssembledModule_z2UniformCutoff :
    assembledEvenIndex z2ShiftOpAssembledModule ProperSMul.z2UniformCutoff = 1 := by
  rw [z2ShiftOpAssembledModule_def, assembledEvenIndex_discreteInducedEvenModule
    (Multiplicative (ZMod 2)) lp.shiftOpEvenFredholmModule
    ProperSMul.isProperCutoff_z2UniformCutoff, lp.evenIndexPairing_shiftOpEvenFredholmModule_one]

/-- Explicit cutoff invariance witness on `Multiplicative (ZMod 2)` comparing the distinct proper
cutoffs `z2IndicatorCutoff` and `z2UniformCutoff` on `z2ShiftOpAssembledModule`. -/
theorem assembledEvenIndex_z2ShiftOpAssembledModule_eq :
    assembledEvenIndex z2ShiftOpAssembledModule ProperSMul.z2IndicatorCutoff =
      assembledEvenIndex z2ShiftOpAssembledModule ProperSMul.z2UniformCutoff :=
  assembledEvenIndex_eq_of_isProperCutoff z2ShiftOpAssembledModule
    ProperSMul.isProperCutoff_z2IndicatorCutoff ProperSMul.isProperCutoff_z2UniformCutoff

/-- Non-vacuity and sign-realization witness on the `[Nontrivial]` group `Multiplicative (ZMod 2)`:
`assembledEvenIndex` achieves $-1$, $+1$, and $0$ on the same Hilbert space. -/
theorem exists_assembledEvenIndex_neg_one_and_one_and_zero :
    let A := FullCrossedProduct
      (ofZeroAtInfty (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
      (Measure.count : Measure (Multiplicative (ZMod 2)))
    let H := PiLp 2 (fun _ : Multiplicative (ZMod 2) ↦
      WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2))
    (∃ M : TauCeti.EvenFredholmModule A H,
      assembledEvenIndex M ProperSMul.z2IndicatorCutoff = -1) ∧
    (∃ M : TauCeti.EvenFredholmModule A H,
      assembledEvenIndex M ProperSMul.z2IndicatorCutoff = 1) ∧
    (∃ M : TauCeti.EvenFredholmModule A H,
      assembledEvenIndex M ProperSMul.z2IndicatorCutoff = 0) := by
  refine ⟨⟨z2ShiftAssembledModule, assembledEvenIndex_z2ShiftAssembledModule_z2IndicatorCutoff⟩,
    ⟨z2ShiftOpAssembledModule, assembledEvenIndex_z2ShiftOpAssembledModule_z2IndicatorCutoff⟩, ?_⟩
  let M_zero :
      TauCeti.EvenFredholmModule ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) :=
    { rep := 0, operator := 0, isSelfAdjoint_operator := IsSelfAdjoint.zero _,
      isCompactOperator_commutator := fun _ ↦ by simp [isCompactOperator_zero],
      isCompactOperator_mul_self_sub_one_mul := fun _ ↦ by simp [isCompactOperator_zero],
      grading := lp.shiftEvenFredholmModule.grading,
      isSelfAdjoint_grading := lp.shiftEvenFredholmModule.isSelfAdjoint_grading,
      grading_mul_grading := lp.shiftEvenFredholmModule.grading_mul_grading,
      commute_grading_rep := fun _ ↦ Commute.zero_right _, grading_mul_operator := by simp }
  refine ⟨discreteInducedEvenModule (Multiplicative (ZMod 2)) M_zero, ?_⟩
  rw [assembledEvenIndex_discreteInducedEvenModule (Multiplicative (ZMod 2)) M_zero
    ProperSMul.isProperCutoff_z2IndicatorCutoff]
  exact M_zero.evenIndexPairing_eq_zero_of_degenerate (IsStarProjection.one ℂ) (by simp [M_zero])
    (by simp [M_zero])

end Z2AssembledWitnesses

end PaperLib.CStarAction

end
