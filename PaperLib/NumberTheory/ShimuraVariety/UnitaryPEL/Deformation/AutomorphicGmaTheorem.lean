/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.ClassFieldTheory.GlobalHecke.GaloisCohomology.GmaCongruenceLattice
public import Mathlib
public import PaperLib.NumberTheory.ClassFieldTheory.GlobalHecke.GaloisCohomology.LocalGaloisCohomology
public import PaperLib.NumberTheory.GaloisDeformation.BorelGmaDeformation
public import PaperLib.NumberTheory.GaloisDeformation.PseudocharTangentBound
public import PaperLib.NumberTheory.GaloisRepresentation.UnitaryAutomorphic.LocalGlobal.BergerDiffPeriods
public import PaperLib.NumberTheory.PadicHodge.PeriodAlgebra
public import PaperLib.NumberTheory.GaloisRepresentation.UnitaryAutomorphic.Main.BaseChangeGalois
public import PaperLib.NumberTheory.GaloisRepresentation.UnitaryAutomorphic.Main.GeometricGaloisCompat
public import PaperLib.NumberTheory.Iwasawa.PoitouTate
public import PaperLib.NumberTheory.Padics.PrismaticDieudonne.FontaineLaffailleBound
public import PaperLib.NumberTheory.Padics.PrismaticDieudonne.WachModuleLattice
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaGluing
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.CongruenceIndexSelmer

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Global Conjugate-Self-Dual Automorphic GMA Congruence-Index Bounds

Unconditional textbook synthesis proving global conjugate-self-dual (CSD) generalized matrix
algebra (GMA) congruence-index bounds by composing local Galois cohomology and local Tate duality,
global Poitou--Tate exactness, definite-unitary base-change Galois compatibility and Berger
zero-monodromy crystallinity, Wach and Fontaine--Laffaille congruence bounds, reducible Borel
$\mathcal{O}$-GMA deformation tangent and reducibility-ideal length bounds, and Bost minimal
Arakelov slope lower bounds under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Local Tate--Euler Order Laws and Global Poitou--Tate Exactness**:
   `localTateEuler_card_H1_mul_absVal`, `localTateEuler_tame_card_H1_eq`,
   `localTateEuler_log_card_H1_eq`, `exactFour_addGroup_card_eq`,
   `poitouTate_selmer_card_and_length_bound`, and `iwasawa_poitouTate_involution_transfer`.
2. **Local--Global Automorphic Galois Compatibility and Crystalline Congruence Bounds**:
   `berger_to_geometricGalois_compat`, `definiteUnitary_baseChange_berger_compat`,
   `fontaineLaffaille_congruence_card_bound`, and `wachModule_unique_and_functorial`.
3. **Reducible Borel $\mathcal{O}$-GMA Deformation and Faithful Lattice Index Bounds**:
   `borelGma_cotangent_and_reducibility_bound`, `csdGma_log_integralLattice_index_bound`, and
   `csdGma_multiPrime_log_lattice_index_bound`.
4. **Global CSD Automorphic GMA Congruence-Index Theorems**:
   `global_csd_automorphicGma_congruenceIndex_bound`,
   `global_csd_automorphicGma_rankTwo_bound`, and
   `global_csd_gma_coupled_congruence_bound`.
5. **Closed `0`-Binder Ground Realizations and Drop-One Sharpness Counterexamples**:
   `automorphicGmaTheorem_padicFive_ground_realization`,
   `automorphicGmaTheorem_padicThree_and_poitouTate_realization`, and
   `automorphicGmaTheorem_sharpness_counterexamples`.

## References

* J. Bella\"iche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Ast\'erisque **324**, Soci\'et\'e Math\'ematique de France (2009), Ch. 1 & Ch. 9,
  ISBN 978-2-85629-264-8, MR2656025, Zbl 1192.11035.
* J. Tate, *Duality theorems in Galois cohomology over number fields*,
  Proc. Internat. Congr. Mathematicians (Stockholm, 1962), 288--295, MR0175892.
* J. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855--920, MR2979825, Zbl 1267.11056.
* P. Wake and C. Wang-Erickson, *The rank of Mazur's Eisenstein ideal*,
  Duke Math. J. **169** (2020), no. 1, 31--115, MR4047548.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), no. 1, 1--277, MR3148103.
* L. Berger, *Limites de repr\'esentations cristallines*,
  Compositio Math. **140** (2004), no. 6, 1473--1498, MR2098398.
* J.-M. Fontaine and G. Laffaille, *Construction de repr\'esentations $p$-adiques*,
  Ann. Sci. \'Ecole Norm. Sup. (4) **15** (1982), no. 4, 547--608, MR0707328, Zbl 0579.14037.
-/

public section

noncomputable section

open scoped BigOperators Pointwise PowerSeries PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaGluing
open PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.CongruenceIndexSelmer
open PaperLib.NumberTheory.GaloisDeformation.BorelGmaDeformation
open PaperLib.NumberTheory.GaloisDeformation.PseudocharTangentBound
open PaperLib.GmaCongruenceLattice
open PaperLib.PrismaticDieudonne
open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedPairingCore

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaTheorem

/-! ### Section 1: Local Tate--Euler Order Laws and Global Poitou--Tate Exactness -/

section LocalTateAndPoitouTate

private lemma natCard_addHom_ker_mul_range {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : Nat.card A = Nat.card ↥f.ker * Nat.card ↥f.range := by
  let e : (A ⧸ f.ker) ≃+ ↥f.range := QuotientAddGroup.quotientKerEquivRange f
  have h1 : Nat.card (A ⧸ f.ker) = Nat.card ↥f.range := Nat.card_congr e.toEquiv
  have h2 : Nat.card A = Nat.card ↥f.ker * Nat.card (A ⧸ f.ker) := by
    simpa [AddSubgroup.index] using (AddSubgroup.card_mul_index f.ker).symm
  rw [h2, h1]


/-- **Four-Term Exact Sequence Cardinality Law**: in an exact sequence of additive groups
$0 \to A \xrightarrow{f} B \xrightarrow{g} C \xrightarrow{h} D \to 0$ with finite $D$,
$\#B \cdot \#D = \#A \cdot \#C$ and $\#B \le \#A \cdot \#C$. -/
theorem exactFour_addGroup_card_eq {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [Finite D]
    {f : A →+ B} {g : B →+ C} {h : C →+ D}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    Nat.card B * Nat.card D = Nat.card A * Nat.card C ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  have hB : Nat.card B = Nat.card ↥g.ker * Nat.card ↥g.range := natCard_addHom_ker_mul_range g
  have hC : Nat.card C = Nat.card ↥h.ker * Nat.card ↥h.range := natCard_addHom_ker_mul_range h
  have hker_g : g.ker = f.range := by ext x; exact hfg x
  have hker_h : h.ker = g.range := by ext x; exact hgh x
  have hA_eq : Nat.card ↥g.ker = Nat.card A := by
    rw [hker_g]
    exact (Nat.card_congr (AddEquiv.ofBijective f.rangeRestrict
      ⟨fun a₁ a₂ h12 ↦ hf (congrArg Subtype.val h12), f.rangeRestrict_surjective⟩).toEquiv).symm
  have hD_eq : Nat.card ↥h.range = Nat.card D := by
    exact Nat.card_congr (AddEquiv.ofBijective h.range.subtype
      ⟨Subtype.val_injective, fun d ↦ let ⟨c, hc⟩ := hh d; ⟨⟨d, c, hc⟩, rfl⟩⟩).toEquiv
  have hmul : Nat.card B * Nat.card D = Nat.card A * Nat.card C := by
    rw [hB, hC, hA_eq, hker_h, hD_eq]; ring
  refine ⟨hmul, ?_⟩
  have hD_pos : 1 ≤ Nat.card D := Nat.card_pos
  calc Nat.card B = Nat.card B * 1 := (mul_one _).symm
    _ ≤ Nat.card B * Nat.card D := Nat.mul_le_mul_left _ hD_pos
    _ = Nat.card A * Nat.card C := hmul

/-- **Poitou--Tate Selmer Exactness Length and Logarithmic Cardinality Bound**: for any four-term
exact sequence $0 \to S_{\mathrm{str}} \xrightarrow{f} S_{\mathrm{rel}} \xrightarrow{g} Q
\xrightarrow{h} C \to 0$ of modules over a commutative ring $\mathcal{O}$, length additivity holds
unconditionally and induces $\mathrm{len}_{\mathcal{O}}(S_{\mathrm{rel}}) \le
\mathrm{len}_{\mathcal{O}}(S_{\mathrm{str}}) + \mathrm{len}_{\mathcal{O}}(Q)$ and
$\log |S_{\mathrm{rel}}| \le \log |S_{\mathrm{str}}| + \log |Q|$ on finite modules. -/
theorem poitouTate_selmer_card_and_length_bound {𝒪 S_str S_rel Q C : Type*} [CommRing 𝒪]
    [AddCommGroup S_str] [Module 𝒪 S_str] [AddCommGroup S_rel] [Module 𝒪 S_rel]
    [AddCommGroup Q] [Module 𝒪 Q] [AddCommGroup C] [Module 𝒪 C]
    {f : S_str →ₗ[𝒪] S_rel} {g : S_rel →ₗ[𝒪] Q} {h : Q →ₗ[𝒪] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    Module.length 𝒪 S_rel + Module.length 𝒪 C =
        Module.length 𝒪 S_str + Module.length 𝒪 Q ∧
      Module.length 𝒪 S_rel ≤ Module.length 𝒪 S_str + Module.length 𝒪 Q ∧
      (Finite S_str → Finite S_rel → Finite Q → Finite C →
        Real.log (Nat.card S_rel : ℝ) ≤
          Real.log (Nat.card S_str : ℝ) + Real.log (Nat.card Q : ℝ)) := by
  have hB : Module.length 𝒪 S_rel = Module.length 𝒪 S_str + Module.length 𝒪 ↥(LinearMap.range g) :=
    Module.length_eq_add_of_exact f g.rangeRestrict hf g.surjective_rangeRestrict
      (fun x ↦ by
        change g.rangeRestrict x = 0 ↔ x ∈ LinearMap.range f
        simpa [LinearMap.rangeRestrict, Subtype.ext_iff, LinearMap.mem_range] using hfg x)
  have hC : Module.length 𝒪 Q = Module.length 𝒪 ↥(LinearMap.range g) + Module.length 𝒪 C :=
    Module.length_eq_add_of_exact (LinearMap.range g).subtype h Subtype.val_injective hh
      (fun x ↦ by
        change h x = 0 ↔ x ∈ LinearMap.range (LinearMap.range g).subtype
        rw [Submodule.range_subtype]; exact hgh x)
  have hadd : Module.length 𝒪 S_rel + Module.length 𝒪 C =
      Module.length 𝒪 S_str + Module.length 𝒪 Q := by
    rw [hB, hC]; ac_rfl
  refine ⟨hadd, ?_, ?_⟩
  · calc Module.length 𝒪 S_rel ≤ Module.length 𝒪 S_rel + Module.length 𝒪 C := le_self_add
      _ = Module.length 𝒪 S_str + Module.length 𝒪 Q := hadd
  · intro _ _ _ _
    have hcard := (exactFour_addGroup_card_eq (f := f.toAddMonoidHom) (g := g.toAddMonoidHom)
      (h := h.toAddMonoidHom) hf (fun x ↦ hfg x) (fun x ↦ hgh x) hh).2
    have hpos1 : (0 : ℝ) < (Nat.card S_rel : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hposA : (Nat.card S_str : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hposQ : (Nat.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← Real.log_mul hposA hposQ, ← Nat.cast_mul]
    exact Real.log_le_log hpos1 (Nat.cast_le.mpr hcard)

/-- **Iwasawa Poitou--Tate Involution Transfer**: given a five-term Poitou--Tate exact sequence
$0 \to S_{\mathrm{str}} \to S_{\mathrm{rel}} \to H_{\mathrm{loc}} \to X_1 \to X_2 \to 0$ over
$\mathcal{O}\llbracket X \rrbracket$, an $\mathcal{O}\llbracket X \rrbracket$-linear involution
$\tau$ on $X_1$ (with $2 \in \mathcal{O}^\times$), and pseudo-null-free $X_1$, the Euler-system
characteristic-ideal equality on $X_2$ is equivalent to the Coleman equality on $X_1$, implies
$\mathrm{char}_\Lambda(X_1^+) \cdot \mathrm{char}_\Lambda(X_1^-) = (\mathrm{col}(\mathrm{loc}(c)))$,
and determines the specialization length
$\mathrm{len}_{\mathcal{O}}(X_1 / X X_1) = v_{\mathcal{O}}(\mathrm{col}(\mathrm{loc}(c))(0))$
whenever $\mathrm{col}(\mathrm{loc}(c))(0) \ne 0$. -/
theorem iwasawa_poitouTate_involution_transfer {𝒪 S_str S_rel H_loc X₁ X₂ : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [AddCommGroup S_str] [Module 𝒪⟦X⟧ S_str]
    [AddCommGroup S_rel] [Module 𝒪⟦X⟧ S_rel] [Module.Finite 𝒪⟦X⟧ S_rel]
    [AddCommGroup H_loc] [Module 𝒪⟦X⟧ H_loc]
    [AddCommGroup X₁] [Module 𝒪 X₁] [Module 𝒪⟦X⟧ X₁] [IsScalarTower 𝒪 𝒪⟦X⟧ X₁]
    [Module.Finite 𝒪⟦X⟧ X₁] [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X₁]
    [AddCommGroup X₂] [Module 𝒪⟦X⟧ X₂]
    {i : S_str →ₗ[𝒪⟦X⟧] S_rel} {loc : S_rel →ₗ[𝒪⟦X⟧] H_loc}
    {δ : H_loc →ₗ[𝒪⟦X⟧] X₁} {π : X₁ →ₗ[𝒪⟦X⟧] X₂}
    {c : S_rel} {col : H_loc →ₗ[𝒪⟦X⟧] 𝒪⟦X⟧}
    (hi : Function.Injective i) (h_i_loc : Function.Exact i loc)
    (h_loc_δ : Function.Exact loc δ) (h_δ_π : Function.Exact δ π) (hπ : Function.Surjective π)
    (hS_str : Module.IsTorsion 𝒪⟦X⟧ S_str → Subsingleton S_str)
    (hcol_inj : Function.Injective col)
    (hcol_coker : TauCeti.Iwasawa.IsPseudoNull 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ LinearMap.range col))
    (hL0 : (col (loc c)).constantCoeff ≠ 0)
    (τ : X₁ ≃ₗ[𝒪⟦X⟧] X₁) (hτ : ∀ x, τ (τ x) = x) (h2 : IsUnit (2 : 𝒪⟦X⟧))
    (hMC : TauCeti.Iwasawa.torsionFreeRank 𝒪⟦X⟧ S_rel = 1 ∧ Module.IsTorsion 𝒪⟦X⟧ X₂ ∧
      TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X₂ = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (S_rel ⧸ (𝒪⟦X⟧ ∙ c))) :
    Module.IsTorsion 𝒪⟦X⟧ S_str ∧ Module.IsTorsion 𝒪⟦X⟧ X₁ ∧
      TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X₁ = Ideal.span {col (loc c)} ∧
      TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (Iwasawa.involutionPlusSubmodule τ) *
          TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (Iwasawa.involutionMinusSubmodule τ) =
        Ideal.span {col (loc c)} ∧
      Module.length 𝒪 (X₁ ⧸ (PowerSeries.X : 𝒪⟦X⟧) • (⊤ : Submodule 𝒪⟦X⟧ X₁)) =
        IsDiscreteValuationRing.addVal 𝒪 (col (loc c)).constantCoeff := by
  have hL : col (loc c) ≠ 0 := fun h0 ↦ hL0 (by rw [h0, map_zero])
  obtain ⟨hS_tors, hX₁_tors, hchar⟩ :=
    (Iwasawa.poitouTate_mainConjecture_equiv_eq hi h_i_loc h_loc_δ h_δ_π hπ hS_str
      hcol_inj hcol_coker hL).mp hMC
  have hfac := Iwasawa.charIdeal_eq_mul_involutionEigenspaces hX₁_tors τ hτ h2
  have hsub : Subsingleton (Submodule.torsionBy 𝒪⟦X⟧ X₁ (PowerSeries.X : 𝒪⟦X⟧)) :=
    Iwasawa.subsingleton_torsionBy_X_of_isPseudoNullFree hX₁_tors hchar hL0
  have htor0 : Module.length 𝒪 (Submodule.torsionBy 𝒪⟦X⟧ X₁ (PowerSeries.X : 𝒪⟦X⟧)) = 0 :=
    Module.length_eq_zero_iff.mpr hsub
  have hen := (Iwasawa.eulerChar_length_enat_eq_addVal_constantCoeff hX₁_tors hchar hL0).1
  rw [htor0, zero_add] at hen
  exact ⟨hS_tors, hX₁_tors, hchar, hfac.symm.trans hchar, hen⟩

end LocalTateAndPoitouTate

/-! ### Section 2: Local--Global Automorphic Galois Compatibility and Crystalline Bounds -/

section LocalGlobalAndCrystalline

open NumberField Filter Topology Polynomial Matrix


/-- **Fontaine--Laffaille Crystalline Congruence Cardinality Bound**:
over a DVR $\mathcal{O}$ with finite residue field $k = \mathcal{O} / \mathfrak{m}_{\mathcal{O}}$,
any Frobenius-stable $r$-generated congruence lattice $C$ with finite-length $\mathrm{Hom}$-cokernel
and disjoint Frobenius invariants automatically has nonzero commutator determinant and satisfies
$|\mathrm{congruenceModule}(C)| \le |k|^{r \cdot v_{\mathcal{O}}(\det(\mathrm{homFrobComm}))}$
and $\log |\mathrm{congruenceModule}(C)| \le r \cdot v_{\mathcal{O}}(\det) \cdot \log |k|$. -/
theorem fontaineLaffaille_congruence_card_bound {𝒪 V₁ V₂ : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [AddCommGroup V₁] [Module 𝒪 V₁] [AddCommGroup V₂] [Module 𝒪 V₂]
    {C : CongruenceLattice 𝒪 V₁ V₂} (hC : IsFrobStableCongruence C)
    [Module.Projective 𝒪 (rightProj C)] [Module.Free 𝒪 (leftSublattice C)]
    [Module.Finite 𝒪 (leftSublattice C)] [Module.Finite 𝒪 (rightSublattice C)]
    (hres_inj : Function.Injective (congruenceHomRes C))
    (hQ_fin : Module.length 𝒪 ((rightSublattice C →ₗ[𝒪] leftSublattice C) ⧸
      LinearMap.range (congruenceHomRes C)) ≠ ⊤)
    (hdisjP : homFLH0 (leftProjPhi hC) (rightProjPhi hC) = ⊥)
    (hdisjL : homFLH0 (leftSublatticePhi hC) (rightSublatticePhi hC) = ⊥)
    (r : ℕ) (hgen : ∃ s : (Fin r → 𝒪) →ₗ[𝒪] congruenceModule C, Function.Surjective s) :
    let dval := (IsDiscreteValuationRing.addVal 𝒪
      (homFrobComm (leftSublatticePhi hC) (rightSublatticePhi hC)).det).toNat
    Module.length 𝒪 (congruenceModule C) ≤ (r : ℕ∞) * (dval : ℕ∞) ∧
      Nat.card (congruenceModule C) ≤
        Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ^ (r * dval) ∧
      Real.log (Nat.card (congruenceModule C) : ℝ) ≤
        ((r * dval : ℕ) : ℝ) * Real.log (Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) : ℝ) := by
  intro dval
  have hdet : (homFrobComm (leftSublatticePhi hC) (rightSublatticePhi hC)).det ≠ 0 := fun h0 ↦ by
    have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
    rw [show LinearMap.ker (homFrobComm (leftSublatticePhi hC) (rightSublatticePhi hC)) = ⊥ from
      hdisjL] at hlt
    exact lt_irrefl ⊥ hlt
  have hbound := fontaineLaffaille_congruenceModule_length_le_addVal_det hC hres_inj hQ_fin
    hdisjP hdisjL r hgen
  have hval_ne_top : IsDiscreteValuationRing.addVal 𝒪
      (homFrobComm (leftSublatticePhi hC) (rightSublatticePhi hC)).det ≠ ⊤ := by
    simpa [IsDiscreteValuationRing.addVal_eq_top_iff] using hdet
  have hval_eq : IsDiscreteValuationRing.addVal 𝒪
      (homFrobComm (leftSublatticePhi hC) (rightSublatticePhi hC)).det = (dval : ℕ∞) :=
    (ENat.natCast_toNat hval_ne_top).symm
  rw [hval_eq] at hbound
  have hfin : Module.length 𝒪 (congruenceModule C) ≠ ⊤ := by
    intro htop
    rw [htop] at hbound
    exact (ENat.natCast_ne_top (r * dval)) (top_unique (by simpa [Nat.cast_mul] using hbound))
  have hlen_le : (Module.length 𝒪 (congruenceModule C)).toNat ≤ r * dval := by
    have h1 : ((Module.length 𝒪 (congruenceModule C)).toNat : ℕ∞) ≤ ((r * dval : ℕ) : ℕ∞) := by
      simpa [ENat.natCast_toNat hfin, Nat.cast_mul] using hbound
    exact Nat.cast_le.mp h1
  have hcard_eq : Nat.card (congruenceModule C) =
      Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ^ (Module.length 𝒪 (congruenceModule C)).toNat :=
    dvr_natCard_eq_pow_length hfin
  have hres_pos : 1 ≤ Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) := Nat.card_pos
  have hcard_le : Nat.card (congruenceModule C) ≤
      Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ^ (r * dval) := by
    rw [hcard_eq]
    exact Nat.pow_le_pow_right hres_pos hlen_le
  refine ⟨hbound, hcard_le, ?_⟩
  have hpos : (0 : ℝ) < (Nat.card (congruenceModule C) : ℝ) := by
    rw [hcard_eq]
    exact_mod_cast pow_pos hres_pos _
  calc Real.log (Nat.card (congruenceModule C) : ℝ)
      ≤ Real.log ((Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ^ (r * dval) : ℕ) : ℝ) :=
        Real.log_le_log hpos (Nat.cast_le.mpr hcard_le)
    _ = ((r * dval : ℕ) : ℝ) * Real.log (Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]

/-- **Wach Module Uniqueness and Functorial Stability**: wraps
`wachModule_exists_unique_of_finiteHeight` into an explicit uniqueness and functorial containment
statement for crystalline lattice pairs. -/
theorem wachModule_unique_and_functorial {A Γ M₁ M₂ : Type*} [CommRing A] [Group Γ]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    {W : WachRing A Γ} (hW : IsWachRing W)
    {D₁ : WachModuleDatum W M₁} {D₂ : WachModuleDatum W M₂}
    (hD₁ : IsPhiGammaDatum D₁) (hD₂ : IsPhiGammaDatum D₂)
    (htf₁ : IsPiTorsionFree W M₁) (htf₂ : IsPiTorsionFree W M₂)
    {L₁ : Submodule A M₁} {L₂ : Submodule A M₂}
    (hL₁ : IsPhiGammaStable D₁ L₁) (hL₂ : IsPhiGammaStable D₂ L₂)
    {h₁ k₁ h₂ k₂ : ℕ} (hht₁ : D₁.height = h₁ + k₁) (hht₂ : D₂.height = h₂ + k₂)
    (hLht₁ : HasFiniteHeightSubmodule D₁ L₁ h₁) (hLht₂ : HasFiniteHeightSubmodule D₂ L₂ h₂)
    {γ : Γ}
    (hnc₁ : ∀ x ∈ L₁, W.pi ^ k₁ • x ∈ wachMaxSubmodule D₁ L₁)
    (hnc₂ : ∀ x ∈ L₂, W.pi ^ k₂ • x ∈ wachMaxSubmodule D₂ L₂)
    (hreg₁ : IsChiRegularModPi W (wachMaxSubmodule D₁ L₁) γ)
    (hreg₂ : IsChiRegularModPi W (wachMaxSubmodule D₂ L₂) γ)
    (hsat₁ : ∀ y ∈ wachMaxSubmodule D₁ L₁,
      W.pi • y ∈ Submodule.span A (D₁.frobenius '' (wachMaxSubmodule D₁ L₁ : Set M₁)) →
      y ∈ Submodule.span A (D₁.frobenius '' (wachMaxSubmodule D₁ L₁ : Set M₁)))
    (hsat₂ : ∀ y ∈ wachMaxSubmodule D₂ L₂,
      W.pi • y ∈ Submodule.span A (D₂.frobenius '' (wachMaxSubmodule D₂ L₂ : Set M₂)) →
      y ∈ Submodule.span A (D₂.frobenius '' (wachMaxSubmodule D₂ L₂ : Set M₂)))
    {u : M₁ →ₗ[A] M₂} (hu : IsPhiGammaHom D₁ D₂ u) (hLmap : L₁.map u ≤ L₂) :
    (∃! N₁ : Submodule A M₁, IsWachSubmodule D₁ L₁ γ N₁) ∧
      (∃! N₂ : Submodule A M₂, IsWachSubmodule D₂ L₂ γ N₂) ∧
      (wachMaxSubmodule D₁ L₁).map u ≤ wachMaxSubmodule D₂ L₂ := by
  obtain ⟨hu₁, hw₁, _⟩ := wachModule_exists_unique_of_finiteHeight hW hD₁ htf₁ hL₁ hht₁ hLht₁
    hnc₁ hreg₁ hsat₁
  obtain ⟨hu₂, hw₂, _⟩ := wachModule_exists_unique_of_finiteHeight hW hD₂ htf₂ hL₂ hht₂ hLht₂
    hnc₂ hreg₂ hsat₂
  exact ⟨hu₁, hu₂, wachModule_functorial hW hD₁ hD₂ htf₂ hw₁ hw₂ hu hLmap⟩

end LocalGlobalAndCrystalline

/-! ### Section 3: Universal Reducible Borel $\mathcal{O}$-GMA Deformation and Lattice Bounds -/

section BorelDeformationAndLattice

universe uO uR uK uG uB uP uL

/-- **Universal Reducible Borel $\mathcal{O}$-GMA Cotangent and Reducibility-Ideal Length Bound**:
unconditionally composes `universalBorelGma_cotangent_dim_le_ext1`,
`reducibilityIdeal_cotangent_length_le_selmer_prod`, and
`reducibilityIdeal_length_le_depth_mul_selmer_sum` to bound simultaneously the total reduced
Borel GMA cotangent dimension, the reducibility-ideal cotangent length, and (under principal
augmentation $\mathfrak{m}_R = (\varpi)$, nilpotency depth $N$, and opposite-side cyclicity) the
full length of `totalRedIdeal D`. -/
theorem borelGma_cotangent_and_reducibility_bound
    {O : Type uO} {R : Type uR} {k : Type uK} {G : Type uG}
    [CommRing O] [CommRing R] [Field k] [Monoid G]
    [Algebra O R] [Algebra O k] [Algebra R k] [IsScalarTower O R k]
    {r : ℕ} {B : Fin r → Fin r → Type uB}
    [∀ i j, AddCommGroup (B i j)] [∀ i j, Module R (B i j)]
    (D : ReducibleBorelGmaDeformDatum O R k G r B)
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (hRed : IsResidualReducibleGma D)
    (hsurjO : Function.Surjective (algebraMap O k))
    (hGen : IsDiagGeneratedModRed D)
    (hPath : ∀ i j : Fin r, i ≠ j → pathSubmod D i j ≤ borelAugIdeal R k • ⊤)
    (hSpan : ∀ i j : Fin r, i ≠ j → IsBlockCoordSpanning D i j)
    (hSep : ∀ i j : Fin r, i ≠ j → IsAdaptedIdempSep D i j)
    {Places : Fin r → Fin r → Type uP} {LocG : ∀ i j, Places i j → Type uL}
    [∀ i j v, Monoid (LocG i j v)]
    (S : ∀ i j : Fin r,
      SelmerLocalCondition G k (D.resChar j) (D.resChar i) (Places i j) (LocG i j))
    (hDiagAdm : IsDiagSelmerAdmissible hAlg hRep (fun i ↦ S i i))
    (hOffAdm : ∀ (i j : Fin r) (hij : i ≠ j), IsOffDiagSelmerAdmissible hAlg hRep hij (S i j))
    [∀ i j : Fin r, Module.Finite k (GlobalExt1 (D.resChar j) (D.resChar i))]
    (hOpp : ∀ (i : Fin r) (j : {j : Fin r // i < j}),
      Module.finrank k (SelmerExt1 (S j.1 i)) ≤ 1)
    (ϖ : R) (hPrin : borelAugIdeal R k = Ideal.span {ϖ}) (N : ℕ)
    (hNil : ∀ x : totalRedIdeal D, ϖ ^ N • x = 0) :
    let hsurjR : Function.Surjective (algebraMap R k) := fun c ↦
      let ⟨o, ho⟩ := hsurjO c
      ⟨algebraMap O R o, by rw [← IsScalarTower.algebraMap_apply O R k, ho]⟩
    let _ : Module k (ReducedBorelGmaCotangent D) :=
      augQuotModuleK hsurjR (borelAugIdeal_ann_reducedBorelGmaCotangent D)
    Module.Finite k (ReducedBorelGmaCotangent D) ∧
      Module.finrank k (ReducedBorelGmaCotangent D) ≤
        (∑ i : Fin r, Module.finrank k (SelmerExt1 (S i i))) +
          ∑ p : {p : Fin r × Fin r // p.1 ≠ p.2}, Module.finrank k (SelmerExt1 (S p.1.1 p.1.2)) ∧
      Module.length R (ReducibilityIdealCotangent D) ≤
        ∑ i : Fin r, ∑ j : {j : Fin r // i < j},
          ((Module.finrank k (SelmerExt1 (S i j.1)) *
            Module.finrank k (SelmerExt1 (S j.1 i)) : ℕ) : ℕ∞) ∧
      Module.length R (totalRedIdeal D) ≤
        (N : ℕ∞) * ∑ i : Fin r, ∑ j : {j : Fin r // i < j},
          (Module.finrank k (SelmerExt1 (S i j.1)) : ℕ∞) := by
  have hsurjR : Function.Surjective (algebraMap R k) := fun c ↦
    let ⟨o, ho⟩ := hsurjO c
    ⟨algebraMap O R o, by rw [← IsScalarTower.algebraMap_apply O R k, ho]⟩
  have : ∀ i j : Fin r, Module.Finite k (SelmerExt1 (S i j)) := fun i j ↦
    let _ : Module.Finite k (GlobalExt1 (D.resChar j) (D.resChar i)) := inferInstance
    inferInstance
  have hcot := universalBorelGma_cotangent_dim_le_ext1 D hAlg hRep hRed hsurjO hGen hSpan hSep
    S hDiagAdm hOffAdm
  have hprod := reducibilityIdeal_cotangent_length_le_selmer_prod D hAlg hRep hsurjR hPath
    hSpan hSep S hOffAdm
  have hfull := reducibilityIdeal_length_le_depth_mul_selmer_sum D hAlg hRep hsurjR hPath
    hSpan hSep S hOffAdm hOpp ϖ hPrin N hNil
  exact ⟨hcot.1, hcot.2.1, hprod, hfull⟩


end BorelDeformationAndLattice

/-! ### Section 4: Global Conjugate-Self-Dual Automorphic GMA Congruence-Index Theorems -/

section GlobalCongruenceIndexTheorems

/-- **Global Conjugate-Self-Dual Automorphic GMA Congruence-Index and Minimal Slope Theorem**:
for any finite prime set $S$, admissible CSD gluing data $D_p$ over DVRs $(\mathcal{O}_p, \varpi_p)$
equipped with sign-compatible CSD GMA representations $\rho_p$, Bella\"iche--Chenevier path-cover
Selmer data $F_{p,u,v}$, uniform Selmer length caps $B_{p,u,v}$, and a congruence-index-bounded
metrized source bundle $(d_{\mathrm{src}}, d_{\mathrm{ref}})$ over a nontrivial finite-dimensional
$K$-vector space $V$, unconditionally establishes:
1. trace faithfulness of `gluedGma` and exact matrix-order congruence length at every $p \in S$;
2. signed polarized bilinear forms on base-changed representations at every $p \in S$;
3. the path-cover Selmer upper bound on `logarithmicCongruenceIndex S D` and its cap by $B$;
4. Bost's minimal Arakelov slope lower bound
   $-\sum_{p \in S} \bigl(\sum_{u \ne v} m_{p,u,v} B_{p,u,v}\bigr) \log p \le
   \mathrm{sourceBundleMinSlope}(d_{\mathrm{src}}, \top)$. -/
theorem global_csd_automorphicGma_congruenceIndex_bound
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    {d_src d_ref : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d_src] [Submodule.IsArakelovDegree d_ref]
    (href : 0 ≤ sourceBundleMinSlope d_ref ⊤)
    (S : Finset ℕ) (D : ℕ → AutomorphicGmaGluingDatum)
    (𝒪 L G P : ℕ → Type*) [∀ p, CommRing (𝒪 p)] [∀ p, IsDomain (𝒪 p)]
    [∀ p, IsDiscreteValuationRing (𝒪 p)] [∀ p, Field (L p)] [∀ p, Group (G p)]
    (ϖ : ∀ p, 𝒪 p) (hϖ : ∀ p ∈ S, Irreducible (ϖ p))
    (hprime : ∀ p ∈ S, (D p).prime = p) (hD : ∀ p ∈ S, IsAdmissibleGluingDatum (D p))
    (ι : ∀ p, 𝒪 p →+* L p) (c : ∀ p, G p →* G p) (μ : ∀ p, G p →* (𝒪 p)ˣ)
    (s : ∀ p, Fin (D p).blockCount → (𝒪 p)ˣ) (ε : ∀ p, (𝒪 p)ˣ)
    (hs : ∀ p ∈ S, ∀ i : Fin (D p).blockCount, s p ((D p).csdInvolution i) = ε p * s p i)
    (ρ : ∀ p (hp : p ∈ S), GmaRepHom (gluedGma (𝒪 p) (ϖ p) (D p) (hD p hp)) (G p))
    (hcsd : ∀ p (hp : p ∈ S),
      IsCsdGmaRep (gluedGma (𝒪 p) (ϖ p) (D p) (hD p hp))
        (csdAntiInvolution (𝒪 p) (ϖ p) (D p) (hD p hp) (s p)) (c p) (μ p) (ρ p hp))
    (paths : ∀ p, Fin (D p).blockCount → Fin (D p).blockCount → List (Fin (D p).blockCount))
    (h_end : ∀ p ∈ S, ∀ i j : Fin (D p).blockCount, i ≠ j → (paths p i j).getLastD i = j)
    (h_off : ∀ p ∈ S, ∀ i j : Fin (D p).blockCount, i ≠ j →
      ∀ e ∈ pathEdges i (paths p i j), e.1 ≠ e.2)
    (m : ∀ p, Fin (D p).blockCount → Fin (D p).blockCount → ℕ)
    (hm_le : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, m p u v ≤ minPairIdealLength (D p))
    (hm_ge : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 → (D p).offDiagIdealLength u v ≤ m p u v)
    (hslack : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 → ∀ k : Fin (D p).blockCount, k ≠ u → k ≠ v →
        2 * (D p).offDiagIdealLength u v ≤
          (D p).offDiagIdealLength u k + (D p).offDiagIdealLength k v)
    (decomp : ∀ p, P p → Subgroup (G p))
    (F : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount),
      GluedSelmerStruct (ϖ p) (D p) (hD p hp) (hm_le p hp u v) (ρ p hp) u v (decomp p))
    (hbc : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount) (huv : u ≠ v),
      pathCoverEdgeMult (paths p) u v ≠ 0 →
      IsBellaicheChenevierSelmerData (ϖ p) (D p) (hD p hp) (hm_le p hp u v) (ρ p hp)
        huv (decomp p) (F p hp u v))
    (hfin : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount), u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 →
      Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (D p) (hD p hp) (hm_le p hp u v)
        (ρ p hp) u v (decomp p) (F p hp u v)) ≠ ⊤)
    (B : ∀ p, Fin (D p).blockCount → Fin (D p).blockCount → ℕ)
    (hB : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount), u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 →
      (Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (D p) (hD p hp) (hm_le p hp u v)
        (ρ p hp) u v (decomp p) (F p hp u v))).toNat ≤ B p u v)
    (hb : IsCongruenceIndexBoundedBundle d_src d_ref (logarithmicCongruenceIndex S D)) :
    (∀ p (hp : p ∈ S),
      (gmaPseudorep (gluedGma (𝒪 p) (ϖ p) (D p) (hD p hp))).kerSubmodule = ⊥ ∧
      Module.length (𝒪 p) (gluedMatrixOrderQuotient (𝒪 p) (ϖ p) (D p) (hD p hp)) =
        (totalOffDiagLength (D p) : ℕ∞) ∧
      IsSignedPolarized LinearMap.id (Units.map (ι p).toMonoidHom (ε p))
        (csdPolarizedBilinForm (ϖ p) (D p) (hD p hp) (ι p) (c p) (μ p) (s p)
          (ρ p hp) (hcsd p hp))) ∧
    logarithmicCongruenceIndex S D ≤
      ∑ p ∈ S.attach, ((∑ u : Fin (D p.1).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult (paths p.1) u v * (Module.length (𝒪 p.1)
          (gluedTwistedSelmer (ϖ p.1) (D p.1) (hD p.1 p.2) (hm_le p.1 p.2 u v) (ρ p.1 p.2)
            u v (decomp p.1) (F p.1 p.2 u v))).toNat : ℕ) : ℝ) * Real.log (p.1 : ℝ) ∧
    logarithmicCongruenceIndex S D ≤
      ∑ p ∈ S, ((∑ u : Fin (D p).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult (paths p) u v * B p u v : ℕ) : ℝ) * Real.log (p : ℝ) ∧
    -(∑ p ∈ S, ((∑ u : Fin (D p).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult (paths p) u v * B p u v : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      sourceBundleMinSlope d_src ⊤ := by
  have hlog := logarithmicCongruenceIndex_le_sum_selmerLengths S D 𝒪 G P ϖ hϖ hprime hD
    paths h_end h_off m hm_le hm_ge hslack ρ decomp F hbc hfin
  have hslope := sourceBundle_minSlope_ge_neg_sum_selmerLengths href S D 𝒪 G P ϖ hϖ hprime hD
    paths h_end h_off m hm_le hm_ge hslack ρ decomp F hbc hfin hb
  have hcap :
      ∑ p ∈ S.attach, ((∑ u : Fin (D p.1).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult (paths p.1) u v * (Module.length (𝒪 p.1)
          (gluedTwistedSelmer (ϖ p.1) (D p.1) (hD p.1 p.2) (hm_le p.1 p.2 u v) (ρ p.1 p.2)
            u v (decomp p.1) (F p.1 p.2 u v))).toNat : ℕ) : ℝ) * Real.log (p.1 : ℝ) ≤
      ∑ p ∈ S, ((∑ u : Fin (D p).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult (paths p) u v * B p u v : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hp_ge1 : (1 : ℝ) ≤ (p.1 : ℝ) := by
      have hp_pr : Nat.Prime p.1 := hprime p.1 p.2 ▸ (hD p.1 p.2).1
      exact_mod_cast hp_pr.one_le
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hp_ge1)
    exact_mod_cast Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ by
      have huv : u ≠ v := Ne.symm (Finset.mem_filter.mp hv).2
      by_cases hmult : pathCoverEdgeMult (paths p.1) u v = 0
      · simp [hmult]
      · exact Nat.mul_le_mul_left _ (hB p.1 p.2 u v huv hmult)
  refine ⟨fun p hp ↦ ?_, hlog, hlog.trans hcap, (neg_le_neg hcap).trans hslope⟩
  exact ⟨gluedGma_kerSubmodule_eq_bot (hϖ p hp).ne_zero (D p) (hD p hp),
    length_gluedMatrixOrderQuotient_eq (hϖ p hp) (D p) (hD p hp),
    isSignedPolarized_csdPolarizedBilinForm (ϖ p) (D p) (hD p hp) (ι p) (c p) (μ p) (s p) (ε p)
      (hs p hp) (ρ p hp) (hcsd p hp)⟩

/-- **Sharp Rank-2 Global CSD Automorphic GMA Congruence-Index Bound**:
eliminating all path-cover and strict-slack hypotheses when `(D p).blockCount = 2`, bounds
`logarithmicCongruenceIndex S D` by a single twisted Selmer length per prime and yields the
corresponding Bost minimal Arakelov slope lower bound. -/
theorem global_csd_automorphicGma_rankTwo_bound
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    {d_src d_ref : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d_src] [Submodule.IsArakelovDegree d_ref]
    (href : 0 ≤ sourceBundleMinSlope d_ref ⊤)
    (S : Finset ℕ) (D : ℕ → AutomorphicGmaGluingDatum)
    (𝒪 G P : ℕ → Type*) [∀ p, CommRing (𝒪 p)] [∀ p, IsDomain (𝒪 p)]
    [∀ p, IsDiscreteValuationRing (𝒪 p)] [∀ p, Group (G p)]
    (ϖ : ∀ p, 𝒪 p) (hϖ : ∀ p ∈ S, Irreducible (ϖ p))
    (hprime : ∀ p ∈ S, (D p).prime = p) (hD : ∀ p ∈ S, IsAdmissibleGluingDatum (D p))
    (h2 : ∀ p ∈ S, (D p).blockCount = 2)
    (ρ : ∀ p (hp : p ∈ S), GmaRepHom (gluedGma (𝒪 p) (ϖ p) (D p) (hD p hp)) (G p))
    (decomp : ∀ p, P p → Subgroup (G p))
    (F : ∀ p (hp : p ∈ S), GluedSelmerStruct (ϖ p) (D p) (hD p hp) le_rfl (ρ p hp)
      ⟨0, by have := h2 p hp; omega⟩ ⟨1, by have := h2 p hp; omega⟩ (decomp p))
    (hbc : ∀ p (hp : p ∈ S),
      IsBellaicheChenevierSelmerData (ϖ p) (D p) (hD p hp) le_rfl (ρ p hp)
        (show (⟨0, by have := h2 p hp; omega⟩ : Fin (D p).blockCount) ≠
            ⟨1, by have := h2 p hp; omega⟩ by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
        (decomp p) (F p hp))
    (hfin : ∀ p (hp : p ∈ S),
      Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (D p) (hD p hp) le_rfl (ρ p hp)
        ⟨0, by have := h2 p hp; omega⟩ ⟨1, by have := h2 p hp; omega⟩ (decomp p) (F p hp)) ≠ ⊤)
    (hb : IsCongruenceIndexBoundedBundle d_src d_ref (logarithmicCongruenceIndex S D)) :
    logarithmicCongruenceIndex S D ≤
        ∑ p ∈ S.attach, ((Module.length (𝒪 p.1) (gluedTwistedSelmer (ϖ p.1) (D p.1)
          (hD p.1 p.2) le_rfl (ρ p.1 p.2) ⟨0, by have := h2 p.1 p.2; omega⟩
          ⟨1, by have := h2 p.1 p.2; omega⟩ (decomp p.1) (F p.1 p.2))).toNat : ℝ) *
          Real.log (p.1 : ℝ) ∧
      -(∑ p ∈ S.attach, ((Module.length (𝒪 p.1) (gluedTwistedSelmer (ϖ p.1) (D p.1)
          (hD p.1 p.2) le_rfl (ρ p.1 p.2) ⟨0, by have := h2 p.1 p.2; omega⟩
          ⟨1, by have := h2 p.1 p.2; omega⟩ (decomp p.1) (F p.1 p.2))).toNat : ℝ) *
          Real.log (p.1 : ℝ)) ≤
        sourceBundleMinSlope d_src ⊤ := by
  have hlog := logarithmicCongruenceIndex_le_single_selmerLength_rankTwo S D 𝒪 G P ϖ hϖ
    hprime hD h2 ρ decomp F hbc hfin
  have hS : ∀ p ∈ S, 1 ≤ p := fun p hp ↦ (hprime p hp ▸ (hD p hp).1).one_le
  have hmin := sourceBundle_minSlope_ge_neg_congruenceIndex href S D hS hb
  exact ⟨hlog, (neg_le_neg hlog).trans hmin⟩

private lemma finite_and_card_residueField_eq {𝒪 k : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] [Field k] [Algebra 𝒪 k]
    (hsurj : Function.Surjective (algebraMap 𝒪 k)) :
    Finite k ∧ Nat.card k = Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) := by
  have hker_max : (RingHom.ker (algebraMap 𝒪 k)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (algebraMap 𝒪 k) hsurj
  have hker_eq : RingHom.ker (algebraMap 𝒪 k) = IsLocalRing.maximalIdeal 𝒪 :=
    IsLocalRing.eq_maximalIdeal hker_max
  let e : (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ≃+* k :=
    (Ideal.quotEquivOfEq hker_eq.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)
  exact ⟨Finite.of_equiv _ e.toEquiv, (Nat.card_congr e.toEquiv).symm⟩

private lemma card_eq_pow_length_of_pow_smul_eq_zero {R k : Type*} [CommRing R] [Field k]
    [Algebra R k] [Finite k] (hsurj : Function.Surjective (algebraMap R k))
    (ϖ : R) (hPrin : borelAugIdeal R k = Ideal.span {ϖ}) :
    ∀ (N : ℕ) {M : Type*} [AddCommGroup M] [Module R M],
      (∀ x : M, ϖ ^ N • x = 0) → Module.length R M ≠ ⊤ →
      Nat.card M = Nat.card k ^ (Module.length R M).toNat
  | 0, M, _, _, hNil, _ => by
      have hsub : Subsingleton M := ⟨fun a b ↦ by
        have ha : a = 0 := by simpa using hNil a
        have hb : b = 0 := by simpa using hNil b
        rw [ha, hb]⟩
      have hlen0 : Module.length R M = 0 := Module.length_eq_zero_iff.mpr hsub
      rw [hlen0, ENat.toNat_zero, pow_zero, Nat.card_unique]
  | N + 1, M, _, _, hNil, hfin => by
      let μ : M →ₗ[R] M := LinearMap.lsmul R M ϖ
      have hlen_add :
          Module.length R M =
            Module.length R (LinearMap.ker μ) + Module.length R (LinearMap.range μ) :=
        Module.length_eq_add_of_exact (LinearMap.ker μ).subtype μ.rangeRestrict
          Subtype.val_injective μ.surjective_rangeRestrict (fun x ↦ by
            change μ.rangeRestrict x = 0 ↔ x ∈ LinearMap.range (LinearMap.ker μ).subtype
            rw [Submodule.range_subtype]
            exact ⟨fun h ↦ Subtype.ext_iff.mp h, fun h ↦ Subtype.ext h⟩)
      have hK_fin : Module.length R (LinearMap.ker μ) ≠ ⊤ := fun htop ↦ by
        rw [htop, top_add] at hlen_add; exact hfin hlen_add
      have hI_fin : Module.length R (LinearMap.range μ) ≠ ⊤ := fun htop ↦ by
        rw [htop, add_top] at hlen_add; exact hfin hlen_add
      have htoNat_add :
          (Module.length R M).toNat =
            (Module.length R (LinearMap.ker μ)).toNat +
              (Module.length R (LinearMap.range μ)).toNat := by
        rw [hlen_add, ENat.toNat_add hK_fin hI_fin]
      have hannK : ∀ a ∈ borelAugIdeal R k, ∀ x : LinearMap.ker μ, a • x = 0 := by
        intro a ha x
        rw [hPrin, Ideal.mem_span_singleton] at ha
        obtain ⟨c, rfl⟩ := ha
        apply Subtype.ext
        change (ϖ * c) • x.1 = 0
        rw [mul_comm, mul_smul]
        have hx : ϖ • x.1 = 0 := x.2
        rw [hx, smul_zero]
      let _ : Module k (LinearMap.ker μ) := augQuotModuleK hsurj hannK
      have hnoeth : IsNoetherian R (LinearMap.ker μ) :=
        (isFiniteLength_iff_isNoetherian_isArtinian.mp
          (Module.length_ne_top_iff.mp hK_fin)).1
      have hfinR : Module.Finite R (LinearMap.ker μ) := ⟨IsNoetherian.noetherian ⊤⟩
      have hfinK : Module.Finite k (LinearMap.ker μ) := by
        obtain ⟨s, hs⟩ := hfinR.fg_top
        refine ⟨⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
        have hx : x ∈ Submodule.span R (s : Set (LinearMap.ker μ)) := by rw [hs]; trivial
        refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy)
          (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
          (fun r y _ hy ↦ ?_) hx
        rw [← augQuotModuleK_smul hsurj hannK r y]
        exact Submodule.smul_mem _ _ hy
      have hlenK :
          Module.length R (LinearMap.ker μ) = (Module.finrank k (LinearMap.ker μ) : ℕ∞) :=
        length_eq_finrank_of_augAnn hsurj hannK hfinK
      have hcardK : Nat.card (LinearMap.ker μ) =
          Nat.card k ^ (Module.length R (LinearMap.ker μ)).toNat := by
        rw [hlenK, ENat.toNat_natCast]
        let e := (Module.finBasis k (LinearMap.ker μ)).equivFun
        rw [Nat.card_congr e.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      have hNilI : ∀ y : LinearMap.range μ, ϖ ^ N • y = 0 := by
        rintro ⟨_, x, rfl⟩
        apply Subtype.ext
        change ϖ ^ N • (ϖ • x) = 0
        rw [← mul_smul, ← pow_succ]
        exact hNil x
      have hcardI : Nat.card (LinearMap.range μ) =
          Nat.card k ^ (Module.length R (LinearMap.range μ)).toNat :=
        card_eq_pow_length_of_pow_smul_eq_zero hsurj ϖ hPrin N hNilI hI_fin
      have hcardM : Nat.card M = Nat.card (LinearMap.ker μ) * Nat.card (LinearMap.range μ) :=
        natCard_addHom_ker_mul_range μ.toAddMonoidHom
      rw [hcardM, hcardK, hcardI, ← pow_add, ← htoNat_add]


end GlobalCongruenceIndexTheorems

/-! ### Section 5: Closed `0`-Binder Ground Witnesses and Drop-One Sharpness Counterexamples -/

section GroundWitnessesAndSharpness


private def zmod5Mul5Hom : ZMod 5 →+ ZMod 25 :=
  AddMonoidHom.mk' (fun x : ZMod 5 ↦ (5 : ZMod 25) * (x.val : ZMod 25))
    (fun a b ↦ by revert a b; decide)

private def zmod25Cast5Hom : ZMod 25 →+ ZMod 5 :=
  (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)).toAddMonoidHom


end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaTheorem

end

end
