/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SatakeMultiplicity
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AutomorphicCarriers
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Algebraic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.UnitCompatibility
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Automorphic-to-Hecke Extraction and Weil Type-$(A_0)$ Algebraic Avatars at Rank One

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module extracts the
underlying Weil type-$(A_0)$ algebraic Hecke character and its canonical number-field avatar from
any regular $C$-algebraic unitary cuspidal automorphic representation $\pi$ of
$\mathrm{GL}_1(\mathbb{A}_E)$ over a CM number field $E$, following A. Weil (*Proc. Internat. Symp.
Algebraic Number Theory, Tokyo & Nikko*, 1955, pp. 1–7) and J.-P. Serre (*Abelian $\ell$-Adic
Representations and Elliptic Curves*, Benjamin, 1968, Ch. II):

1. **Rank-one scalar collapse**: every $g \in \mathrm{GL}_1(R)$ equals $\mathrm{scalar}_1(\det g)$,
   so any unitary cuspidal representation $\pi$ of $\mathrm{GL}_1(\mathbb{A}_E)$ with central
   character $\omega$ acts by $\pi(g) x = \omega(\det g) \cdot x$ (`gl1_action_eq_hecke_det_smul`).
2. **Archimedean Borel weight extraction**: from
   `IsRegularAlgebraicArchimedeanOfWeight` at every complex place $w \mid \infty$ of
   $E$, the archimedean component $\omega_w$ equals $z \mapsto z^{-a_{w}(0)} \bar{z}^{a_{w}(0)}$,
   identifying $\omega.\mathrm{infinityType}$ with the algebraic infinity type $\tau \mapsto
   -a_\tau(0)$, proving $\omega.\mathrm{IsAlgebraic}$, and evaluating $\prod_{w \mid \infty}
   \omega_w(x) = \prod_{\tau : E \to \mathbb{C}} \tau(x)^{-a_\tau(0)}$ for all $x \in E^\times$.
3. **Unramified Satake and conductor extraction**: at every finite place $w \notin S$, spherical
   invariance under $\mathrm{GL}_1(\mathcal{O}_{E_w})$ forces $\omega.\mathrm{conductorExponent}\,w
   = 0$ (`w ∉ (finiteConductorModulus ω).support`), and the degree-$1$ spherical Hecke eigenvalue
   identifies $\alpha(w)(0)$ with $\omega.\mathrm{idealCharacter}(\mathfrak{p}_w)$.
4. **Weil rationality and uniform number-field finiteness**: using finiteness of
   `RayClassGroup (finiteConductorModulus ω)`, there exists a single finite extension
   $M / \mathbb{Q}$ inside $\overline{\mathbb{Q}}$ containing all $\overline{\mathbb{Q}}$-embeddings
   of $E$ together with a canonical algebraic ideal character
   $\omega_{\mathrm{alg}} : I^{\mathfrak{f}(\omega)} \to M^\times$ intertwining $i_\infty$ with
   $\omega.\mathrm{idealCharacter}$ and mapping every principal congruence ideal $(x)$
   ($x \equiv 1 \pmod{\mathfrak{f}(\omega)}$) to
   $\prod_{\sigma_0 : E \to \overline{\mathbb{Q}}} \sigma_0(x)^{a_{i_\infty \circ \sigma_0}(0)}$.

## Source correspondence

- `AlgebraicHeckeAvatar.tex` (`\label{sec:pra-aha-overview}`).
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open NumberField.InfinitePlace.Completion
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.LFunctions
open scoped BigOperators ComplexConjugate InnerProductSpace MatrixGroups
open scoped NumberField nonZeroDivisors Topology

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-! ### 1. Rank-One Scalar Matrix Collapse and Central-Character Action -/

section ScalarCollapse

/-- Every $1 \times 1$ invertible matrix over a commutative ring equals the scalar matrix of its
determinant. -/
theorem gl1_eq_scalar_det {R : Type*} [CommRing R] (g : GL (Fin 1) R) :
    g = Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  fin_cases j
  change g.val 0 0 =
    (Matrix.diagonal fun _ : Fin 1 ↦ (Matrix.GeneralLinearGroup.det g : R)) 0 0
  rw [Matrix.diagonal_apply_eq]
  exact (Matrix.det_fin_one g.val).symm

/-- Multiplication in $\mathrm{GL}_1(R)$ over a commutative ring $R$ is commutative. -/
theorem gl1_mul_comm {R : Type*} [CommRing R] (g h : GL (Fin 1) R) :
    g * h = h * g := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- For any unitary cuspidal automorphic representation $\pi$ of $\mathrm{GL}_1(\mathbb{A}_E)$ with
central Hecke character $\omega$, $\pi(g)$ acts on every $x \in H$ by scalar multiplication by
$\omega(\det g)$. -/
theorem gl1_action_eq_hecke_det_smul {E : Type*} [Field E] [NumberField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (g : GL (Fin 1) (AdeleRing (𝓞 E) E)) (x : H) :
    π g x = (ω (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) • x := by
  conv_lhs => rw [gl1_eq_scalar_det g]
  exact hπ.2.2.2.2.2.1 (Matrix.GeneralLinearGroup.det g) x

end ScalarCollapse

/-! ### 2. Archimedean Borel Weight Extraction and Algebraic Infinity Type -/

section ArchimedeanExtraction

/-- Algebraic infinity type $\tau \mapsto -a_\tau(0)$ associated to a rank-one cohomological weight
$a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,1 \to \mathbb{Z}$. -/
@[expose]
def rankOneInfinityType {E : Type*} [Field E] (a : (E →+* ℂ) → Fin 1 → ℤ) :
    AlgebraicInfinityType E :=
  fun τ ↦ -a τ 0

@[simp]
theorem rankOneInfinityType_apply {E : Type*} [Field E]
    (a : (E →+* ℂ) → Fin 1 → ℤ) (τ : E →+* ℂ) :
    rankOneInfinityType a τ = -a τ 0 :=
  rfl

private def gl1BorelScalar (z : ℂˣ) :
    AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) z,
    ⟨fun i j hij ↦ by
      fin_cases i
      fin_cases j
      exact False.elim (lt_irrefl _ hij),
     fun i j hij ↦ by
      fin_cases i
      fin_cases j
      exact False.elim (lt_irrefl _ hij)⟩⟩

private lemma coe_borelWeightChar_gl1BorelScalar {E : Type*} [Field E]
    (a : (E →+* ℂ) → Fin 1 → ℤ) (τ : E →+* ℂ) (z : ℂˣ) :
    (borelWeightChar a τ (gl1BorelScalar z) : ℂ) =
      (z : ℂ) ^ (-a τ 0) * (starRingEnd ℂ (z : ℂ)) ^ (a τ 0) := by
  have hb : borelWeightChar a τ (gl1BorelScalar z) =
      z ^ (-a τ 0) *
        (Units.map (starRingEnd ℂ).toMonoidHom z) ^
          (a τ 0 + ((1 : ℤ) - 1 - 2 * (0 : ℤ))) := by
    change (∏ k : Fin 1,
      (borelDiagUnit k (gl1BorelScalar z)) ^ (-a τ k) *
        (Units.map (starRingEnd ℂ).toMonoidHom
          (borelDiagUnit k (gl1BorelScalar z))) ^
            (a τ k + ((1 : ℤ) - 1 - 2 * (k.1 : ℤ)))) = _
    rw [Fin.prod_univ_one]
    have hdiag : borelDiagUnit 0 (gl1BorelScalar z) = z := by
      apply Units.ext
      rfl
    rw [hdiag]
    rfl
  rw [hb]
  have hexp : a τ 0 + ((1 : ℤ) - 1 - 2 * (0 : ℤ)) = a τ 0 := by ring
  rw [hexp, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  rfl

private lemma symm_continuousMulEquivComplex_eq_map {E : Type*} [Field E]
    (w : InfinitePlace E) (hw : w.IsComplex) (z : ℂˣ) :
    (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex hw)).symm z =
      Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm.toMonoidHom z := by
  apply (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex hw)).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Units.ext
  symm
  change continuousMulEquivComplexOfIsComplex hw
    ((InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm (z : ℂ)) = (z : ℂ)
  rw [continuousMulEquivComplexOfIsComplex_apply]
  exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).apply_symm_apply (z : ℂ)

/-- At every archimedean place $w$ of a CM field $E$, the complex component of $\omega$ at $w$ is
$z \mapsto z^{-a_{w}(0)} \bar{z}^{a_{w}(0)}$. -/
theorem coe_complexComponent_eq_of_regularAlgebraic
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (w : InfinitePlace E) (hw : w.IsComplex) (z : ℂˣ) :
    (ω.complexComponent ⟨w, hw⟩ z : ℂ) =
      (z : ℂ) ^ (-a w.embedding 0) * (starRingEnd ℂ (z : ℂ)) ^ (a w.embedding 0) := by
  have _ : Nontrivial H := hπ.2.2.2.2.1.nontrivial
  obtain ⟨_, _, hreg_arch⟩ :=
    (isRegularAlgebraicArchimedeanOfWeight_iff a π).mp hreg
  obtain ⟨μK, S, _, _, _, hdense, hS⟩ := hreg_arch w
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H)
  obtain ⟨u₀, hu₀_ne, hu₀S⟩ :=
    hdense.inter_open_nonempty {(0 : H)}ᶜ isOpen_compl_singleton ⟨y₀, hy₀⟩
  have hneS : ∃ W ∈ S, W ≠ ⊥ := by
    by_contra hbot
    push Not at hbot
    have hsup : sSup S = ⊥ := sSup_eq_bot.mpr hbot
    rw [hsup, SetLike.mem_coe, Submodule.mem_bot] at hu₀S
    exact hu₀_ne hu₀S
  obtain ⟨Ww, hWwS, hWw_ne⟩ := hneS
  obtain ⟨hinvW, jw, hinter_jw, hjw_prop⟩ := hS Ww hWwS
  have hinj_jw : Function.Injective jw :=
    PaperLib.AutomorphicForm.injective_of_l2UnitaryIsometry μK jw fun x ↦ (hjw_prop x).2.2
  obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWw_ne
  let x₀ : Ww := ⟨v₀, hv₀W⟩
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hv₀_ne (congrArg Subtype.val h0)
  have hjw_ne : jw x₀ ≠ 0 := fun h0 ↦ hx₀_ne (hinj_jw (h0.trans jw.map_zero.symm))
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hjw_ne
  let ew : w.Completion ≃+* ℂ :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  have hew_proof : InfinitePlace.Completion.ringEquivComplexOfIsComplex hw = ew := rfl
  let b := gl1BorelScalar z
  have hmem : π (AutomorphicForm.glOfCompletion E 1 w
      (Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1)) x₀.1 ∈ Ww :=
    hinvW b.1 x₀
  have hrhs : jw ⟨π (AutomorphicForm.glOfCompletion E 1 w
      (Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1)) x₀.1, hmem⟩ g₀ =
      (borelWeightChar a w.embedding b : ℂ) * jw x₀ g₀ := by
    rw [hinter_jw x₀ b.1 g₀ hmem, gl1_mul_comm g₀ b.1, (hjw_prop x₀).2.1 b g₀]
  have hdet_map : Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1) =
      Units.map ew.symm.toMonoidHom z := by
    apply Units.ext
    change Matrix.det ((Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1).val) =
      ew.symm (z : ℂ)
    rw [Matrix.det_fin_one]
    rfl
  have hact : π (AutomorphicForm.glOfCompletion E 1 w
      (Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1)) x₀.1 =
      (ω.complexComponent ⟨w, hw⟩ z : ℂ) • x₀.1 := by
    rw [gl1_action_eq_hecke_det_smul hπ, AutomorphicForm.det_glOfCompletion_one, hdet_map,
      complexComponent_apply, symm_continuousMulEquivComplex_eq_map w hw z, hew_proof,
      infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply]
  have hsub : (⟨π (AutomorphicForm.glOfCompletion E 1 w
      (Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1)) x₀.1, hmem⟩ : Ww) =
      (ω.complexComponent ⟨w, hw⟩ z : ℂ) • x₀ :=
    Subtype.ext hact
  rw [hsub, jw.map_smul, Pi.smul_apply, smul_eq_mul] at hrhs
  exact (mul_right_cancel₀ hg₀ hrhs).trans
    (coe_borelWeightChar_gl1BorelScalar a w.embedding z)

/-- The infinity type of $\omega$ equals the continuous infinity type of $\tau \mapsto -a_\tau(0)$.
-/
theorem infinityType_eq_of_regularAlgebraic
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π) :
    ω.infinityType = AlgebraicInfinityType.toContinuous (rankOneInfinityType a) := by
  have ha := hreg.2.1
  rw [HeckeCharacter.infinityType_eq_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ False.elim (InfinitePlace.not_isReal_iff_isComplex.mpr
    (IsTotallyComplex.isComplex w) hw), fun ⟨w, hw⟩ ↦ ?_⟩
  ext z
  rw [coe_complexComponent_eq_of_regularAlgebraic hπ hreg w hw z]
  have hconj : rankOneInfinityType a (ComplexEmbedding.conjugate w.embedding) =
      a w.embedding 0 := by
    change -a ((starRingEnd ℂ).comp w.embedding) 0 = a w.embedding 0
    have hcsd_wt := ha.2 w.embedding 0
    have hrev : (Fin.rev (0 : Fin 1)) = 0 := Subsingleton.elim _ _
    rw [hrev] at hcsd_wt
    linarith
  rw [AlgebraicInfinityType.toContinuous_complexExponent,
    AlgebraicInfinityType.toContinuous_complexAngularFrequency, hconj,
    rankOneInfinityType_apply]
  dsimp only
  rw [← Int.cast_add]
  exact (coe_complexUnitsCharacter_intCast (-a w.embedding 0) (a w.embedding 0) z).symm

/-- Any Hecke character $\omega$ underlying a regular algebraic unitary cuspidal representation of
$\mathrm{GL}_1(\mathbb{A}_E)$ is algebraic (`HeckeCharacter.IsAlgebraic`). -/
theorem isAlgebraic_of_regularAlgebraic
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π) :
    ω.IsAlgebraic :=
  HeckeCharacter.isAlgebraic_iff.mpr
    ⟨rankOneInfinityType a, 0, by
      rw [infinityType_eq_of_regularAlgebraic hπ hreg, map_zero, add_zero]⟩

/-- On every global unit $x \in E^\times$, the product of the archimedean components of $\omega$
evaluates to $\prod_{\tau : E \to+* \mathbb{C}} \tau(x)^{-a_\tau(0)}$. -/
theorem coe_prod_infiniteComponent_eq_of_regularAlgebraic
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (x : Eˣ) :
    ((∏ w : InfinitePlace E,
        ω.infiniteComponent w (Units.map (algebraMap E w.Completion).toMonoidHom x)) : ℂ) =
      ∏ τ : E →+* ℂ, τ (x : E) ^ (-a τ 0) := by
  have hagree : ω.infinityType.AgreesOnIdentityComponent
      (AlgebraicInfinityType.toContinuous (rankOneInfinityType a)) := by
    rw [ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType]
    exact ⟨0, by rw [infinityType_eq_of_regularAlgebraic hπ hreg, map_zero, add_zero]⟩
  have hreal : ∀ w : {w : InfinitePlace E // w.IsReal},
      ω.infinityType.realParity w ≠
        (AlgebraicInfinityType.toContinuous (rankOneInfinityType a)).realParity w →
        0 < InfinitePlace.embedding_of_isReal w.2 (x : E) :=
    fun ⟨w, hw⟩ _ ↦ False.elim
      (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w) hw)
  exact (ω.coe_prod_infiniteComponent_eq_embeddingCharacter_of_realParity
    (rankOneInfinityType a) hagree x hreal).trans (by simp [rankOneInfinityType])

end ArchimedeanExtraction

/-! ### 3. Unramified Satake Parameter and Conductor Extraction Away from $S$ -/

section UnramifiedSatakeExtraction

/-- If $\pi$ has an unramified Satake parameter at a finite place $w$, then $\omega$ is unramified
at $w$ (`ω.conductorExponent w = 0`). -/
theorem conductorExponent_eq_zero_of_hasUnramifiedSatake
    {E : Type*} [Field E] [NumberField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    {w : HeightOneSpectrum (𝓞 E)} {αw : Fin 1 → ℂˣ}
    (hαw : AutomorphicForm.HasUnramifiedSatakeParameter π w αw) :
    ω.conductorExponent w = 0 := by
  obtain ⟨x₀, hinv₀, hx₀, -⟩ :=
    (AutomorphicForm.hasUnramifiedSatakeParameter_iff π w αw).mp hαw
  rw [HeckeCharacter.conductorExponent_eq_zero_iff]
  intro u hu
  have hv_eq : Valued.v (u : w.adicCompletion E) = 1 :=
    (w.mem_unitFiltration_adicCompletion_iff.mp hu).1
  have hvinv_eq : Valued.v ((u⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := by
    have hprod : Valued.v (u : w.adicCompletion E) *
        Valued.v ((u⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [hv_eq, one_mul] at hprod
  let u_int : (w.adicCompletionIntegers E)ˣ :=
    { val := ⟨(u : w.adicCompletion E), hv_eq.le⟩
      inv := ⟨((u⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E), hvinv_eq.le⟩
      val_inv := Subtype.ext (Units.mul_inv u)
      inv_val := Subtype.ext (Units.inv_mul u) }
  let k_int : GL (Fin 1) (w.adicCompletionIntegers E) :=
    Matrix.GeneralLinearGroup.scalar (Fin 1) u_int
  let k : GL (Fin 1) (w.adicCompletion E) :=
    Matrix.GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype k_int
  have hk_mem : k ∈ AutomorphicForm.localHyperspecialSubgroup E 1 w := by
    rw [AutomorphicForm.localHyperspecialSubgroup_def]
    exact ⟨k_int, rfl⟩
  have hfix := hinv₀ k hk_mem
  have hdet_k : Matrix.GeneralLinearGroup.det k = u := by
    apply Units.ext
    change Matrix.det k.val = (u : w.adicCompletion E)
    rw [Matrix.det_fin_one]
    rfl
  rw [gl1_action_eq_hecke_det_smul hπ, AutomorphicForm.det_glOfAdicCompletion_one, hdet_k] at hfix
  have hfc_eq : ω (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 E) E w u)) =
      ω.finiteComponent w u := by
    simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
  rw [hfc_eq] at hfix
  have hsub : ((ω.finiteComponent w u : ℂ) - 1) • x₀ = 0 := by
    rw [sub_smul, one_smul, hfix, sub_self]
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx₀))

/-- If $\pi$ has an unramified Satake parameter at $w$, then $w$ lies outside the support of
`finiteConductorModulus ω`. -/
theorem notMem_support_finiteConductorModulus_of_hasUnramifiedSatake
    {E : Type*} [Field E] [NumberField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    {w : HeightOneSpectrum (𝓞 E)} {αw : Fin 1 → ℂˣ}
    (hαw : AutomorphicForm.HasUnramifiedSatakeParameter π w αw) :
    w ∉ (finiteConductorModulus ω).support := by
  rw [mem_support_finiteConductorModulus_iff, ω.dvd_finiteConductor_iff, not_not]
  exact conductorExponent_eq_zero_of_hasUnramifiedSatake hπ hαw

/-- Coprimality of $w.\mathrm{asIdeal}$ to `finiteConductorModulus ω` whenever $w$ lies outside its
support. -/
theorem isCoprimeTo_finiteConductorModulus {E : Type*} [Field E] [NumberField E]
    {ω : HeckeCharacter E} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ (finiteConductorModulus ω).support) :
    (finiteConductorModulus ω).IsCoprimeTo w.asIdeal := by
  rw [Modulus.isCoprimeTo_iff]
  refine ⟨w.ne_bot, fun v hv hdvd ↦ hw ?_⟩
  have heq : w = v :=
    HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hdvd))
  exact heq ▸ hv

/-- Invertible fractional ideal in `idealsPrimeTo (finiteConductorModulus ω)` attached to a prime
$w \notin (\mathrm{finiteConductorModulus}\,\omega).\mathrm{support}$. -/
@[expose]
def primeIdealPrimeTo {E : Type*} [Field E] [NumberField E]
    {ω : HeckeCharacter E} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ (finiteConductorModulus ω).support) :
    idealsPrimeTo (finiteConductorModulus ω) :=
  ⟨FractionalIdeal.mk0 E ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩,
    coe_mk0_mem_idealsPrimeTo (isCoprimeTo_finiteConductorModulus hw)⟩

@[simp]
theorem coe_primeIdealPrimeTo {E : Type*} [Field E] [NumberField E]
    {ω : HeckeCharacter E} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ (finiteConductorModulus ω).support) :
    ((primeIdealPrimeTo hw : idealsPrimeTo (finiteConductorModulus ω)) :
      (FractionalIdeal (𝓞 E)⁰ E)ˣ).val = (w.asIdeal : FractionalIdeal (𝓞 E)⁰ E) := by
  change (FractionalIdeal.mk0 E ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ :
      FractionalIdeal (𝓞 E)⁰ E) = (w.asIdeal : FractionalIdeal (𝓞 E)⁰ E)
  exact FractionalIdeal.coe_mk0 (K := E) _

/-- At every finite place $w$ where $\pi$ admits an unramified Satake parameter $\alpha_w$, the
unique Satake root $\alpha_w(0)$ equals both $\omega.\mathrm{idealCharacter}(\mathfrak{p}_w)$ and
the multiplicative L-function weight `(unitaryHeckeWeight ω hπ.2.1).1 w.asIdeal`. -/
theorem satake_eq_idealCharacter_of_hasUnramifiedSatake
    {E : Type*} [Field E] [NumberField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    {w : HeightOneSpectrum (𝓞 E)} {αw : Fin 1 → ℂˣ}
    (hαw : AutomorphicForm.HasUnramifiedSatakeParameter π w αw) :
    let hw := notMem_support_finiteConductorModulus_of_hasUnramifiedSatake hπ hαw
    αw 0 = ω.idealCharacter (primeIdealPrimeTo hw) ∧
      (αw 0 : ℂ) = (unitaryHeckeWeight ω hπ.2.1).1 w.asIdeal := by
  intro hw
  obtain ⟨x₀, hinv₀, hx₀, heig₀⟩ :=
    (AutomorphicForm.hasUnramifiedSatakeParameter_iff π w αw).mp hαw
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (w.adicCompletion E)
  obtain ⟨hfin, hsum⟩ := heig₀ ϖ hϖ 0
  have hsub_q : Subsingleton (AutomorphicForm.localHyperspecialSubgroup E 1 w ⧸
      AutomorphicForm.sphericalDoubleCosetStab E 1 w ϖ 1) := by
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨u₂, rfl⟩ := Quotient.exists_rep q₂
    refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
    rw [AutomorphicForm.mem_sphericalDoubleCosetStab_iff]
    have hcomm : (AutomorphicForm.fundamentalCoweightDiag (n := 1) ϖ 1)⁻¹ * (u₁⁻¹ * u₂).1 *
        AutomorphicForm.fundamentalCoweightDiag (n := 1) ϖ 1 = (u₁⁻¹ * u₂).1 := by
      rw [gl1_mul_comm _ (AutomorphicForm.fundamentalCoweightDiag (n := 1) ϖ 1),
        ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hcomm]
    exact (u₁⁻¹ * u₂).2
  let q₀ : AutomorphicForm.localHyperspecialSubgroup E 1 w ⧸
      AutomorphicForm.sphericalDoubleCosetStab E 1 w ϖ 1 :=
    Quotient.mk (QuotientGroup.leftRel (AutomorphicForm.sphericalDoubleCosetStab E 1 w ϖ 1)) 1
  have huniv : @Finset.univ (AutomorphicForm.localHyperspecialSubgroup E 1 w ⧸
      AutomorphicForm.sphericalDoubleCosetStab E 1 w ϖ 1) (@Fintype.ofFinite _ hfin) = {q₀} := by
    ext q
    simp [Subsingleton.elim q q₀]
  rw [huniv, Finset.sum_singleton] at hsum
  dsimp only [q₀] at hsum
  change AutomorphicForm.sphericalCosetTerm π (AutomorphicForm.glOfAdicCompletion E 1 w) x₀
      hinv₀ ϖ 1 (Quotient.mk _ 1) =
    (((Ideal.absNorm w.asIdeal : ℂ) ^
        ((((1 : ℕ) : ℝ) * ((1 - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
      MvPolynomial.aeval (fun j : Fin 1 ↦ (αw j : ℂ))
        (MvPolynomial.esymm (Fin 1) ℂ 1)) • x₀ at hsum
  rw [AutomorphicForm.sphericalCosetTerm_mk, Subgroup.coe_one, one_mul,
    gl1_action_eq_hecke_det_smul hπ, AutomorphicForm.det_glOfAdicCompletion_one] at hsum
  have hdet_diag : Matrix.GeneralLinearGroup.det
      (AutomorphicForm.fundamentalCoweightDiag (n := 1) ϖ 1) = ϖ := by
    apply Units.ext
    simp
  have hexp0 : ((((1 : ℕ) : ℝ) * ((1 - 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) = 0 := by norm_num
  have hesymm1 : MvPolynomial.aeval (fun j : Fin 1 ↦ (αw j : ℂ))
      (MvPolynomial.esymm (Fin 1) ℂ 1) = (αw 0 : ℂ) := by
    have hc := AutomorphicForm.coeff_unramifiedSatakeInvPoly (fun j : Fin 1 ↦ (αw j : ℂ)) 1
    rw [AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_one] at hc
    have hcoeff1 : (1 - C (αw 0 : ℂ) * X).coeff 1 = -(αw 0 : ℂ) := by
      simp [Polynomial.coeff_one]
    rw [hcoeff1, pow_one] at hc
    linear_combination hc
  rw [hdet_diag, hexp0, Complex.cpow_zero, one_mul, hesymm1] at hsum
  have hfc_eq : ω (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 E) E w ϖ)) =
      ω.finiteComponent w ϖ := by
    simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
  rw [hfc_eq] at hsum
  have hval_eq : (ω.finiteComponent w ϖ : ℂ) = (αw 0 : ℂ) := by
    have hdiff : ((ω.finiteComponent w ϖ : ℂ) - (αw 0 : ℂ)) • x₀ = 0 := by
      rw [sub_smul, hsum, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hx₀)
  have hϖ_val : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1) :=
    w.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hideal_eq : ω.idealCharacter (primeIdealPrimeTo hw) = ω.finiteComponent w ϖ :=
    ω.idealCharacter_apply_prime (primeIdealPrimeTo hw) w (coe_primeIdealPrimeTo hw) ϖ hϖ_val
  have hu_eq : αw 0 = ω.idealCharacter (primeIdealPrimeTo hw) :=
    Units.ext (hval_eq.symm.trans (congrArg Units.val hideal_eq.symm))
  refine ⟨hu_eq, ?_⟩
  rw [hu_eq, val_unitaryHeckeWeight,
    heckeMultiplicativeWeight_apply_of_isCoprimeTo ω (isCoprimeTo_finiteConductorModulus hw)]
  rfl

end UnramifiedSatakeExtraction

/-! ### 4. Weil Rationality, Number-Field Finiteness, and Algebraic Ideal Avatar -/

section WeilRationalityAndAvatar

/-- Bijection `(E →+* AlgebraicClosure ℚ) ≃ (E →+* ℂ)` induced by post-composition with any
ring homomorphism `i_inf : AlgebraicClosure ℚ →+* ℂ`. -/
@[expose]
def algClosureEmbeddingEquiv (E : Type*) [Field E] [NumberField E]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    (E →+* AlgebraicClosure ℚ) ≃ (E →+* ℂ) :=
  Equiv.ofBijective (fun σ₀ ↦ i_inf.comp σ₀) <| by
    have hinj : Function.Injective (fun σ₀ : E →+* AlgebraicClosure ℚ ↦ i_inf.comp σ₀) := by
      intro σ₁ σ₂ h
      ext x
      exact i_inf.injective (RingHom.congr_fun h x)
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, (Embeddings.card E (AlgebraicClosure ℚ)).trans (Embeddings.card E ℂ).symm⟩

@[simp]
theorem algClosureEmbeddingEquiv_apply {E : Type*} [Field E] [NumberField E]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (σ₀ : E →+* AlgebraicClosure ℚ) :
    algClosureEmbeddingEquiv E i_inf σ₀ = i_inf.comp σ₀ :=
  rfl

/-- Every complex number algebraic over $\mathbb{Q}$ lies in the range of
`i_inf : AlgebraicClosure ℚ →+* ℂ`. -/
theorem exists_algClosure_map_eq_of_isAlgebraic
    (i_inf : AlgebraicClosure ℚ →+* ℂ) {z : ℂ} (hz : _root_.IsAlgebraic ℚ z) :
    ∃ β : AlgebraicClosure ℚ, i_inf β = z := by
  let P : ℚ[X] := minpoly ℚ z
  have hmonic : P.Monic := minpoly.monic hz.isIntegral
  let Q : (AlgebraicClosure ℚ)[X] := P.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hQ_monic : Q.Monic := hmonic.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hQ_prod : Q = (Q.roots.map fun r ↦ X - C r).prod :=
    hQ_splits.eq_prod_roots_of_monic hQ_monic
  have hmap_Q : Q.map i_inf = P.map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map, RingHom.ext_rat (i_inf.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
      (algebraMap ℚ ℂ)]
  have heval_zero : Polynomial.eval z (Q.map i_inf) = 0 := by
    rw [hmap_Q, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ z
  rw [hQ_prod, Polynomial.map_multiset_prod, Multiset.map_map,
    Polynomial.eval_multiset_prod] at heval_zero
  have hmem0 : (0 : ℂ) ∈
      Multiset.map (Polynomial.eval z)
        (Multiset.map (Polynomial.map i_inf ∘ fun r ↦ X - C r) Q.roots) :=
    Multiset.prod_eq_zero_iff.mp heval_zero
  obtain ⟨q, hq_mem, hq_eval⟩ := Multiset.mem_map.mp hmem0
  obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp hq_mem
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hq_eval
  exact ⟨β, (sub_eq_zero.mp hq_eval).symm⟩

/-- **Weil's Rationality and Algebraic Ideal Avatar Theorem**: every regular $C$-algebraic unitary
cuspidal representation $\pi$ of $\mathrm{GL}_1(\mathbb{A}_E)$ over a CM field $E$ admits a single
finite extension $M / \mathbb{Q}$ inside $\overline{\mathbb{Q}}$ containing all
$\overline{\mathbb{Q}}$-embeddings of $E$ together with an algebraic ideal-character avatar
$\omega_{\mathrm{alg}} : I^{\mathfrak{f}(\omega)} \to M^\times$ compatible with
$\omega.\mathrm{idealCharacter}$ and $\alpha(w)(0)$ ($w \notin S$) along $i_\infty$ and matching
$\prod_{\sigma_0} \sigma_0(x)^{a_{i_\infty \circ \sigma_0}(0)}$ on principal congruence ideals. -/
theorem exists_algebraic_idealAvatar
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hα : ∀ w ∉ S, AutomorphicForm.HasUnramifiedSatakeParameter π w (α w))
    (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    ∃ M : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ M ∧
      (∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M) ∧
      ∃ ω_alg : idealsPrimeTo (finiteConductorModulus ω) →* Mˣ,
        (∀ I : idealsPrimeTo (finiteConductorModulus ω),
          i_inf ((ω_alg I : M) : AlgebraicClosure ℚ) = (ω.idealCharacter I : ℂ)) ∧
        (∀ w ∉ S, ∃ hw : w ∉ (finiteConductorModulus ω).support,
          (α w 0 : ℂ) =
            i_inf ((ω_alg (primeIdealPrimeTo hw) : M) : AlgebraicClosure ℚ)) ∧
        (∀ (x : Eˣ) (hx : IsCongrOne (finiteConductorModulus ω) x),
          ((ω_alg ⟨toPrincipalIdeal (𝓞 E) E x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ :
              M) : AlgebraicClosure ℚ) =
            ∏ σ₀ : E →+* AlgebraicClosure ℚ, σ₀ (x : E) ^ (a (i_inf.comp σ₀) 0)) := by
  classical
  let 𝔣 : Modulus E := finiteConductorModulus ω
  have hω_alg : ω.IsAlgebraic := isAlgebraic_of_regularAlgebraic hπ hreg
  let _ : Fintype (RayClassGroup 𝔣) := Fintype.ofFinite (RayClassGroup 𝔣)
  choose repIdeal hrepIdeal using fun c : RayClassGroup 𝔣 ↦ rayClassMk_surjective 𝔣 c
  choose repVal hrepVal using fun c : RayClassGroup 𝔣 ↦
    exists_algClosure_map_eq_of_isAlgebraic i_inf
      (hω_alg.isAlgebraic_idealCharacter (repIdeal c))
  let bE := Module.finBasis ℚ E
  let sEmb : Finset (AlgebraicClosure ℚ) :=
    Finset.univ.image fun p : (E →+* AlgebraicClosure ℚ) × Fin (Module.finrank ℚ E) ↦
      p.1 (bE p.2)
  let sRay : Finset (AlgebraicClosure ℚ) := Finset.univ.image repVal
  let sGen : Finset (AlgebraicClosure ℚ) := sEmb ∪ sRay
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ (sGen : Set (AlgebraicClosure ℚ))
  have hFD_M : FiniteDimensional ℚ M :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  have hemb_mem : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M := fun σ₀ x ↦ by
    rw [← bE.sum_repr x, map_sum]
    refine M.sum_mem fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    have hrat_mem : σ₀ (algebraMap ℚ E (bE.repr x j)) ∈ M := by
      rw [eq_ratCast, map_ratCast, ← eq_ratCast (algebraMap ℚ (AlgebraicClosure ℚ))]
      exact M.algebraMap_mem (bE.repr x j)
    refine M.mul_mem hrat_mem (IntermediateField.subset_adjoin ℚ _ ?_)
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(σ₀, j),
      Finset.mem_univ _, rfl⟩))
  have hrep_mem : ∀ c : RayClassGroup 𝔣, repVal c ∈ M := fun c ↦
    IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)))
  have hprinc_eq : ∀ (x : Eˣ) (hx : IsCongrOne 𝔣 x),
      (ω.idealCharacter ⟨toPrincipalIdeal (𝓞 E) E x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ :
          ℂ) =
        i_inf (∏ σ₀ : E →+* AlgebraicClosure ℚ, σ₀ (x : E) ^ (a (i_inf.comp σ₀) 0)) := by
    intro x hx
    have hagree : ω.infinityType.AgreesOnIdentityComponent
        (AlgebraicInfinityType.toContinuous (rankOneInfinityType a)) := by
      rw [ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType]
      exact ⟨0, by rw [infinityType_eq_of_regularAlgebraic hπ hreg, map_zero, add_zero]⟩
    have hreal : ∀ w : {w : InfinitePlace E // w.IsReal},
        ω.infinityType.realParity w ≠
          (AlgebraicInfinityType.toContinuous (rankOneInfinityType a)).realParity w →
          0 < InfinitePlace.embedding_of_isReal w.2 (x : E) :=
      fun ⟨w, hw⟩ _ ↦ False.elim
        (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w) hw)
    have hid := ω.idealCharacter_apply_toPrincipalIdeal_eq_embeddingCharacter_inv
      (rankOneInfinityType a) hagree x hx hreal
    have hval := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hid
    rw [Units.val_inv_eq_inv_val, AlgebraicInfinityType.coe_embeddingCharacter_apply,
      ← Finset.prod_inv_distrib] at hval
    have hsimp : (∏ τ : E →+* ℂ, (τ (x : E) ^ rankOneInfinityType a τ)⁻¹) =
        ∏ τ : E →+* ℂ, τ (x : E) ^ (a τ 0) :=
      Finset.prod_congr rfl fun τ _ ↦ by
        rw [rankOneInfinityType_apply, _root_.zpow_neg, inv_inv]
    rw [hsimp] at hval
    rw [hval, map_prod]
    have hbij : (∏ τ : E →+* ℂ, τ (x : E) ^ (a τ 0)) =
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          (algClosureEmbeddingEquiv E i_inf σ₀) (x : E) ^
            (a (algClosureEmbeddingEquiv E i_inf σ₀) 0) :=
      (Equiv.prod_comp (algClosureEmbeddingEquiv E i_inf)
        (fun τ : E →+* ℂ ↦ τ (x : E) ^ (a τ 0))).symm
    rw [hbij]
    refine Finset.prod_congr rfl fun σ₀ _ ↦ ?_
    rw [algClosureEmbeddingEquiv_apply, RingHom.comp_apply, map_zpow₀]
  have hex_M : ∀ I : idealsPrimeTo 𝔣, ∃ y : M, i_inf (y : AlgebraicClosure ℚ) =
      (ω.idealCharacter I : ℂ) := fun I ↦ by
    let c := rayClassMk 𝔣 I
    have hray1 : rayClassMk 𝔣 (I * (repIdeal c)⁻¹) = 1 := by
      rw [map_mul, map_inv, hrepIdeal c, mul_inv_cancel]
    obtain ⟨x, hx_congr, hx_prin⟩ := mem_ray_iff.mp (rayClassMk_eq_one_iff.mp hray1)
    let P_x : idealsPrimeTo 𝔣 := ⟨toPrincipalIdeal (𝓞 E) E x,
      hx_congr.toPrincipalIdeal_mem_idealsPrimeTo⟩
    have hPx_eq : P_x = I * (repIdeal c)⁻¹ := Subtype.ext hx_prin
    have hI_eq : I = P_x * repIdeal c := by rw [hPx_eq, inv_mul_cancel_right]
    let y_prin : M := ⟨∏ σ₀ : E →+* AlgebraicClosure ℚ, σ₀ (x : E) ^ (a (i_inf.comp σ₀) 0),
      M.prod_mem fun σ₀ _ ↦ zpow_mem (hemb_mem σ₀ (x : E)) _⟩
    let y_rep : M := ⟨repVal c, hrep_mem c⟩
    refine ⟨y_prin * y_rep, ?_⟩
    have hy_coe : ((y_prin * y_rep : M) : AlgebraicClosure ℚ) =
        (∏ σ₀ : E →+* AlgebraicClosure ℚ, σ₀ (x : E) ^ (a (i_inf.comp σ₀) 0)) * repVal c :=
      rfl
    rw [hy_coe, map_mul, ← hprinc_eq x hx_congr, hrepVal c, hI_eq, map_mul, Units.val_mul]
  choose liftM hliftM using hex_M
  have hliftM_mul : ∀ I J : idealsPrimeTo 𝔣, liftM (I * J) = liftM I * liftM J := fun I J ↦ by
    apply Subtype.ext
    apply i_inf.injective
    have hcoe_mul : ((liftM I * liftM J : M) : AlgebraicClosure ℚ) =
        (liftM I : AlgebraicClosure ℚ) * (liftM J : AlgebraicClosure ℚ) :=
      rfl
    rw [hliftM (I * J), map_mul, Units.val_mul, hcoe_mul, map_mul, hliftM I, hliftM J]
  have hliftM_one : liftM 1 = 1 := by
    apply Subtype.ext
    apply i_inf.injective
    have hcoe_one : ((1 : M) : AlgebraicClosure ℚ) = 1 := rfl
    rw [hliftM 1, map_one, Units.val_one, hcoe_one, map_one]
  let ω_alg : idealsPrimeTo 𝔣 →* Mˣ :=
    { toFun := fun I ↦
        { val := liftM I
          inv := liftM I⁻¹
          val_inv := by rw [← hliftM_mul, mul_inv_cancel, hliftM_one]
          inv_val := by rw [← hliftM_mul, inv_mul_cancel, hliftM_one] }
      map_one' := Units.ext hliftM_one
      map_mul' := fun I J ↦ Units.ext (hliftM_mul I J) }
  refine ⟨M, hFD_M, hemb_mem, ω_alg, fun I ↦ hliftM I, fun w hwS ↦ ?_, fun x hx ↦ ?_⟩
  · have hsat := satake_eq_idealCharacter_of_hasUnramifiedSatake hπ (hα w hwS)
    dsimp only at hsat
    refine ⟨notMem_support_finiteConductorModulus_of_hasUnramifiedSatake hπ (hα w hwS), ?_⟩
    rw [hsat.1]
    exact (hliftM _).symm
  · apply i_inf.injective
    let P_x : idealsPrimeTo 𝔣 := ⟨toPrincipalIdeal (𝓞 E) E x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩
    change i_inf (liftM P_x : AlgebraicClosure ℚ) = _
    rw [hliftM P_x, hprinc_eq x hx]

/-- Uniform number-field rationality of all unramified Satake parameters $\alpha(w)(0)$ ($w \notin
S$) for a regular $C$-algebraic unitary cuspidal representation of $\mathrm{GL}_1(\mathbb{A}_E)$.
-/
theorem exists_numberField_satake_mem_image
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : IsRegularAlgebraicArchimedeanOfWeight a π)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hα : ∀ w ∉ S, AutomorphicForm.HasUnramifiedSatakeParameter π w (α w))
    (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    ∃ M : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ M ∧
      ∀ w ∉ S, (α w 0 : ℂ) ∈ i_inf '' (M : Set (AlgebraicClosure ℚ)) := by
  obtain ⟨M, hFD_M, _, ω_alg, _, hsat, _⟩ := exists_algebraic_idealAvatar hπ hreg S α hα i_inf
  refine ⟨M, hFD_M, fun w hwS ↦ ?_⟩
  obtain ⟨hw, heq⟩ := hsat w hwS
  exact ⟨((ω_alg (primeIdealPrimeTo hw) : M) : AlgebraicClosure ℚ),
    (ω_alg (primeIdealPrimeTo hw) : M).2, heq.symm⟩

end WeilRationalityAndAvatar

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
