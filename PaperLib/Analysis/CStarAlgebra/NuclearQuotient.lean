/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.ChoiEffrosLifting
public import PaperLib.Analysis.CStarModelTheory.FreeGroupNuclearity
public import PaperLib.Analysis.CStarModelTheory.LocalLifting
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import TauCeti.Analysis.CStarAlgebra.Quotient

import PaperLib.Analysis.CStarAlgebra.InjectiveRepNuclear
import PaperLib.Analysis.CStarAlgebra.NuclearUnitization
import PaperLib.Analysis.CStarModelTheory.EffrosLance
import PaperLib.Analysis.CStarModelTheory.NuclearSubmodel
import PaperLib.Analysis.CStarModelTheory.WEP
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Quotient Permanence of Nuclear $C^*$-Algebras

This module proves Choi and Effros's general quotient-permanence theorem for nuclear $C^*$-algebras
(Choi–Effros 1977, Corollary 4; Kirchberg 1977; Brown–Ozawa 2008, Theorem 9.4.4) unconditionally
under standard Lean axioms: if $B$ is a nuclear (possibly nonunital, possibly nonseparable)
$C^*$-algebra and $I \triangleleft B$ is a closed two-sided ideal, then the quotient $C^*$-algebra
$B / I$ is nuclear. It also provides surjective $*$-homomorphism permanence corollaries together
with commutative and zero-ideal base cases and a free-group hypothesis-sharpness counterexample.

## Main results

- `CStarAlgebra.isNuclearCStarAlgebra_quotient_of_comm`: every quotient of a commutative unital
  $C^*$-algebra by a closed two-sided ideal is nuclear.
- `CStarAlgebra.isNuclearCStarAlgebra_quotient_bot`: the quotient $B / \{0\}$ of any nuclear
  $C^*$-algebra $B$ by its zero ideal is nuclear.
- `CStarAlgebra.not_isNuclearCStarAlgebra_quotient_bot_freeGroup`: for every generating type `S`
  with `2 ≤ ENat.card S`, the quotient $C^*(\mathbf{F}_S) / \{0\}$ of the full group $C^*$-algebra
  of `FreeGroup S` by its zero ideal is not nuclear, proving sharpness of
  `[IsNuclearCStarAlgebra B]`.
- `CStarAlgebra.hasUnitalCPAP_quotient_of_separable`: quotient permanence of `HasUnitalCPAP` for
  separable unital $C^*$-algebras via Effros–Lance representation injectivity and
  `PaperLib.CStarAlgebra.hasUnitalCPAP_of_forall_separable_rep_isInjective`.
- `CStarAlgebra.hasUnitalCPAP_quotient`: quotient permanence of `HasUnitalCPAP` for arbitrary
  unital $C^*$-algebras via downward Löwenheim–Skolem (`NuclearSubmodel`) and Arveson extension
  into matrix algebras.
- `CStarAlgebra.isNuclearCStarAlgebra_quotient`: Choi–Effros quotient permanence in full generality
  for possibly nonunital $C^*$-algebras by unitization permanence.
- `CStarAlgebra.isNuclearCStarAlgebra_of_surjective_nonUnitalStarAlgHom` and
  `CStarAlgebra.isNuclearCStarAlgebra_of_surjective_starAlgHom`: surjective $*$-homomorphism
  permanence corollaries.

## References

- M.-D. Choi and E. G. Effros, *Nuclear $C^*$-algebras and injectivity: the general case*,
  Indiana Univ. Math. J. **26** (1977), no. 3, 443–446, Corollary 4.
- E. Kirchberg, *$C^*$-nuclearity implies CPAP*, Math. Nachr. **76** (1977), 203–212.
- N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics **88**, Amer. Math. Soc., 2008, Theorem 9.4.4.
-/

public section

noncomputable section

open scoped CStarAlgebra Pointwise

namespace CStarAlgebra

open PaperLib.CStarAlgebra

/-! ### Section 1: Base-Case Witnesses and Hypothesis-Sharpness Counterexample -/

section BaseAndSharpness

private lemma isClosed_bot_twoSidedIdeal (B : Type*) [NonUnitalCStarAlgebra B] :
    IsClosed (((⊥ : TwoSidedIdeal B) : Set B)) := by
  have hset : (((⊥ : TwoSidedIdeal B) : Set B)) = {0} := by ext x; simp
  exact hset ▸ isClosed_singleton

private noncomputable def quotientBotStarAlgEquiv {B : Type*} [NonUnitalCStarAlgebra B]
    (I : TwoSidedIdeal B) (hI : I = ⊥) [IsClosed (I : Set B)] :
    (B ⧸ I) ≃⋆ₐ[ℂ] B :=
  have : IsClosed ((TwoSidedIdeal.ker (NonUnitalStarAlgHom.id ℂ B) : Set B)) :=
    TwoSidedIdeal.isClosed_ker continuous_id
  have hker : I = TwoSidedIdeal.ker (NonUnitalStarAlgHom.id ℂ B) := by
    rw [hI]; ext x; simp [TwoSidedIdeal.mem_ker]
  (TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq hker).trans
    ((NonUnitalStarAlgHom.id ℂ B).quotientKerEquivOfSurjective Function.surjective_id)

/-- **Commutative base case (standard Lean axioms):** every quotient `B ⧸ I` of a commutative
unital $C^*$-algebra `B` by a closed two-sided ideal `I` is commutative, hence nuclear. -/
theorem isNuclearCStarAlgebra_quotient_of_comm.{u} {B : Type u} [CommCStarAlgebra B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] :
    IsNuclearCStarAlgebra (B ⧸ I) :=
  isNuclearCStarAlgebra_of_comm

/-- **Zero-ideal base case (standard Lean axioms):** for every nuclear (possibly nonunital)
$C^*$-algebra `B` and ideal `I = ⊥`, the quotient `B ⧸ I` is nuclear. -/
theorem isNuclearCStarAlgebra_quotient_bot.{u} (B : Type u) [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [IsNuclearCStarAlgebra B]
    (I : TwoSidedIdeal B) (hI : I = ⊥) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] :
    IsNuclearCStarAlgebra (B ⧸ I) :=
  (quotientBotStarAlgEquiv I hI).isNuclearCStarAlgebra_iff.mpr inferInstance

/-- **Nuclearity-hypothesis sharpness (standard Lean axioms):** for every generating type `S` with
`2 ≤ ENat.card S` and ideal `I = ⊥`, the quotient `GroupCStarAlgebra (FreeGroup S) ⧸ I` of the
full group $C^*$-algebra $C^*(\mathbf{F}_S)$ by its closed zero ideal is not nuclear. Thus the
hypothesis `[IsNuclearCStarAlgebra B]` cannot be omitted from Choi–Effros quotient permanence. -/
theorem not_isNuclearCStarAlgebra_quotient_bot_freeGroup {S : Type*} (hS : 2 ≤ ENat.card S)
    (I : TwoSidedIdeal (GroupCStarAlgebra (FreeGroup S))) (hI : I = ⊥)
    [IsClosed (I : Set (GroupCStarAlgebra (FreeGroup S)))]
    [PartialOrder (GroupCStarAlgebra (FreeGroup S) ⧸ I)]
    [StarOrderedRing (GroupCStarAlgebra (FreeGroup S) ⧸ I)] :
    ¬ IsNuclearCStarAlgebra (GroupCStarAlgebra (FreeGroup S) ⧸ I) := fun hquot ↦
  not_isNuclearCStarAlgebra_groupCStarAlgebra_freeGroup hS
    ((quotientBotStarAlgEquiv I hI).isNuclearCStarAlgebra_iff.mp hquot)

-- Non-vacuity witness instantiating closedness and spectral-order instances at `S = Fin 2`.
example :
    let I : TwoSidedIdeal (GroupCStarAlgebra (FreeGroup (Fin 2))) := ⊥
    ∃ (hI : IsClosed (I : Set (GroupCStarAlgebra (FreeGroup (Fin 2)))))
      (po : PartialOrder (GroupCStarAlgebra (FreeGroup (Fin 2)) ⧸ I))
      (_ : @StarOrderedRing _ _ po _),
      ¬ @IsNuclearCStarAlgebra _ _ po ‹_› := by
  let I : TwoSidedIdeal (GroupCStarAlgebra (FreeGroup (Fin 2))) := ⊥
  have hI : IsClosed (I : Set (GroupCStarAlgebra (FreeGroup (Fin 2)))) :=
    isClosed_bot_twoSidedIdeal (GroupCStarAlgebra (FreeGroup (Fin 2)))
  let po := CStarAlgebra.spectralOrder (GroupCStarAlgebra (FreeGroup (Fin 2)) ⧸ I)
  have hso := CStarAlgebra.spectralOrderedRing (GroupCStarAlgebra (FreeGroup (Fin 2)) ⧸ I)
  exact ⟨hI, po, hso, not_isNuclearCStarAlgebra_quotient_bot_freeGroup (by simp) I rfl⟩

end BaseAndSharpness

/-! ### Section 2: Choi–Effros Quotient Permanence and Surjective Homomorphism Corollaries -/

section ChoiEffrosQuotient

private lemma separableSpace_adjoin_finset {B : Type*} [CStarAlgebra B] (F₀ : Finset B) :
    TopologicalSpace.SeparableSpace (StarAlgebra.adjoin ℂ (F₀ : Set B)).topologicalClosure := by
  have hstar : (star (F₀ : Set B)).Countable := by
    rw [← Set.image_star]
    exact F₀.countable_toSet.image star
  have hfin : ((F₀ : Set B) ∪ star (F₀ : Set B)).Countable :=
    F₀.countable_toSet.union hstar
  have hmon : (Submonoid.closure ((F₀ : Set B) ∪ star (F₀ : Set B)) : Set B).Countable := by
    have hsub : (Submonoid.closure ((F₀ : Set B) ∪ star (F₀ : Set B)) : Set B) ⊆
        ⋃ n : ℕ, (fun f : Fin n → B ↦ (List.ofFn f).prod) ''
          {f : Fin n → B | ∀ i, f i ∈ (F₀ : Set B) ∪ star (F₀ : Set B)} := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem a ha =>
        refine Set.mem_iUnion.mpr ⟨1, fun _ ↦ a, fun _ ↦ ha, ?_⟩
        simp
      | one =>
        refine Set.mem_iUnion.mpr ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
        simp
      | mul x y _ _ hx hy =>
        rcases Set.mem_iUnion.mp hx with ⟨m, f, hf, rfl⟩
        rcases Set.mem_iUnion.mp hy with ⟨n, g, hg, rfl⟩
        refine Set.mem_iUnion.mpr ⟨m + n, Fin.append f g, fun i ↦ ?_, ?_⟩
        · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
          · simpa [Fin.append_left] using hf j
          · simpa [Fin.append_right] using hg j
        · dsimp only
          rw [List.ofFn_fin_append, List.prod_append]
    refine Set.Countable.mono hsub (Set.countable_iUnion fun n ↦ ?_)
    have hfin_set : {f : Fin n → B | ∀ i, f i ∈ (F₀ : Set B) ∪ star (F₀ : Set B)}.Countable := by
      have : Countable {b : B // b ∈ (F₀ : Set B) ∪ star (F₀ : Set B)} := hfin.to_subtype
      let emb : (Fin n → {b : B // b ∈ (F₀ : Set B) ∪ star (F₀ : Set B)}) → (Fin n → B) :=
        fun f i ↦ (f i).1
      refine (Set.countable_range emb).mono ?_
      intro f hf
      exact ⟨fun i ↦ ⟨f i, hf i⟩, rfl⟩
    exact hfin_set.image _
  have hspan : TopologicalSpace.IsSeparable
      (Submodule.span ℂ (Submonoid.closure ((F₀ : Set B) ∪ star (F₀ : Set B)) : Set B) : Set B) :=
    TopologicalSpace.IsSeparable.span (R := ℂ) hmon.isSeparable
  have hadj : TopologicalSpace.IsSeparable (StarAlgebra.adjoin ℂ (F₀ : Set B) : Set B) := by
    rwa [← congr_arg SetLike.coe (StarAlgebra.adjoin_eq_span (R := ℂ) (F₀ : Set B))] at hspan
  apply TopologicalSpace.IsSeparable.separableSpace
  rw [StarSubalgebra.topologicalClosure_coe]
  exact hadj.closure

/-- **Separable unital quotient permanence (standard Lean axioms):** if `B` is a separable unital
$C^*$-algebra satisfying `HasUnitalCPAP B` and `I` is a closed two-sided ideal of `B`, then the
quotient $C^*$-algebra `B ⧸ I` satisfies `HasUnitalCPAP (B ⧸ I)`. -/
theorem hasUnitalCPAP_quotient_of_separable.{u} {B : Type u} [CStarAlgebra B]
    [TopologicalSpace.SeparableSpace B] (hB : HasUnitalCPAP B)
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] :
    HasUnitalCPAP (B ⧸ I) := by
  have hq_cont : Continuous (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I) := by
    rw [TwoSidedIdeal.Quotient.coe_mkUnitalStarAlgHom]
    exact TwoSidedIdeal.Quotient.continuous_mk I
  have : TopologicalSpace.SeparableSpace (B ⧸ I) :=
    (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I).denseRange.separableSpace hq_cont
  refine hasUnitalCPAP_of_forall_separable_rep_isInjective fun H _ _ _ _ π ↦ ?_
  let πB : B →⋆ₐ[ℂ] (H →L[ℂ] H) := π.comp (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I)
  have hrange :
      Set.range πB.toNonUnitalStarAlgHom = Set.range π.toNonUnitalStarAlgHom := by
    ext T
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I b, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I q
      exact ⟨b, rfl⟩
  have hvna :
      π.toNonUnitalStarAlgHom.vonNeumannAlgebra =
        πB.toNonUnitalStarAlgHom.vonNeumannAlgebra := by
    ext T
    change T ∈ VonNeumannAlgebra.adjoin (Set.range π.toNonUnitalStarAlgHom) ↔
      T ∈ VonNeumannAlgebra.adjoin (Set.range πB.toNonUnitalStarAlgHom)
    rw [hrange]
  exact hvna.symm ▸ isInjective_vonNeumannAlgebra_of_hasUnitalCPAP hB πB

/-- **General unital quotient permanence (standard Lean axioms):** if `B` is any unital
$C^*$-algebra satisfying `HasUnitalCPAP B` and `I` is a closed two-sided ideal of `B`, then the
quotient $C^*$-algebra `B ⧸ I` satisfies `HasUnitalCPAP (B ⧸ I)`. -/
theorem hasUnitalCPAP_quotient.{u} {B : Type u} [CStarAlgebra B] (hB : HasUnitalCPAP B)
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)] :
    HasUnitalCPAP (B ⧸ I) := by
  classical
  rw [hasUnitalCPAP_iff]
  intro F ε hε
  have hlift : ∀ q : B ⧸ I, ∃ b : B, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I b = q :=
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I
  choose lift hlift_eq using hlift
  let F₀ : Finset B := F.image lift
  let C₀ : StarSubalgebra ℂ B := (StarAlgebra.adjoin ℂ (F₀ : Set B)).topologicalClosure
  have hC₀_closed : IsClosed (C₀ : Set B) := StarSubalgebra.isClosed_topologicalClosure _
  have hC₀_sep : TopologicalSpace.SeparableSpace C₀ := separableSpace_adjoin_finset F₀
  obtain ⟨S, hS_closed, hS_sep, _, hS_cpap, hC₀_le_S⟩ :=
    NuclearSubmodel.exists_separable_elementarySubalgebra_hasUnitalCPAP hB C₀ hC₀_closed hC₀_sep
  let _ : IsClosed (S : Set B) := hS_closed
  let _ : TopologicalSpace.SeparableSpace S := hS_sep
  have hS_nuc : HasUnitalCPAP S := hS_cpap
  let πS : S →⋆ₐ[ℂ] (B ⧸ I) := (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I).comp S.subtype
  let I₀ : TwoSidedIdeal S := TwoSidedIdeal.ker πS.toNonUnitalStarAlgHom
  have hπS_cont : Continuous πS :=
    AddMonoidHomClass.continuous_of_bound πS 1 fun s ↦
      (NonUnitalStarAlgHom.norm_apply_le πS.toNonUnitalStarAlgHom s).trans_eq (one_mul _).symm
  have : IsClosed (I₀ : Set S) := TwoSidedIdeal.isClosed_ker hπS_cont
  have hquot_cpap : HasUnitalCPAP (S ⧸ I₀) := hasUnitalCPAP_quotient_of_separable hS_nuc I₀
  have hker_vanish : ∀ s ∈ I₀, πS s = 0 := fun s hs ↦ by
    simpa [I₀, TwoSidedIdeal.mem_ker] using hs
  let ι : (S ⧸ I₀) →⋆ₐ[ℂ] (B ⧸ I) :=
    TwoSidedIdeal.Quotient.liftUnitalStarAlgHom I₀ πS hker_vanish
  have hι_inj : Function.Injective ι := by
    have h := TwoSidedIdeal.Quotient.liftStarAlgHom_injective_of_ker_le
      (I := I₀) (f := πS.toNonUnitalStarAlgHom) hker_vanish le_rfl
    have hcoe :
        (⇑ι : (S ⧸ I₀) → (B ⧸ I)) =
          ⇑(TwoSidedIdeal.Quotient.liftStarAlgHom I₀ πS.toNonUnitalStarAlgHom hker_vanish) :=
      congrArg DFunLike.coe
        (TwoSidedIdeal.Quotient.toNonUnitalStarAlgHom_liftUnitalStarAlgHom I₀ πS hker_vanish)
    rwa [hcoe]
  have hmemS : ∀ q ∈ F, lift q ∈ S := fun q hq ↦
    hC₀_le_S (StarSubalgebra.le_topologicalClosure _
      (StarAlgebra.subset_adjoin ℂ (F₀ : Set B) (Finset.mem_image_of_mem lift hq)))
  let liftS : B ⧸ I → S ⧸ I₀ := fun q ↦
    if hq : q ∈ F then TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I₀ ⟨lift q, hmemS q hq⟩ else 0
  have hι_liftS : ∀ q ∈ F, ι (liftS q) = q := fun q hq ↦ by
    simp only [liftS, hq, ↓reduceDIte]
    have hcomp := TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_comp_mkUnitalStarAlgHom
      I₀ πS hker_vanish
    have hpt := congrArg (fun g : S →⋆ₐ[ℂ] (B ⧸ I) ↦ g ⟨lift q, hmemS q hq⟩) hcomp
    exact hpt.trans (hlift_eq q)
  obtain ⟨k, ψ₀, η₀, happrox⟩ := (hasUnitalCPAP_iff.mp hquot_cpap) (F.image liftS) ε hε
  obtain ⟨ψ, hψ_ext⟩ := arveson_extension_cstarMatrix ι hι_inj k ψ₀
  let η : UCPMap (CStarMatrix (Fin k) (Fin k) ℂ) (B ⧸ I) := (UCPMap.ofStarAlgHom ι).comp η₀
  refine ⟨k, ψ, η, fun q hq ↦ ?_⟩
  have h1 : η (ψ q) - q = ι (η₀ (ψ₀ (liftS q)) - liftS q) := by
    have hψq : ψ q = ψ₀ (liftS q) := by
      conv_lhs => rw [← hι_liftS q hq]
      exact hψ_ext (liftS q)
    change ι (η₀ (ψ q)) - q = ι (η₀ (ψ₀ (liftS q)) - liftS q)
    rw [hψq, map_sub, hι_liftS q hq]
  rw [h1]
  exact (NonUnitalStarAlgHom.norm_apply_le ι.toNonUnitalStarAlgHom _).trans_lt
    (happrox (liftS q) (Finset.mem_image_of_mem liftS hq))

/-- **Choi–Effros quotient permanence of nuclear $C^*$-algebras** (Choi–Effros 1977, Corollary 4;
Kirchberg 1977; Brown–Ozawa 2008, Theorem 9.4.4): the quotient `B ⧸ I` of any nuclear (possibly
nonunital) $C^*$-algebra `B` by a closed two-sided ideal `I` is nuclear. Proved unconditionally
under standard Lean axioms. -/
theorem isNuclearCStarAlgebra_quotient.{u} {B : Type u} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [IsNuclearCStarAlgebra B]
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] :
    IsNuclearCStarAlgebra (B ⧸ I) := by
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder (Unitization ℂ B)
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing (Unitization ℂ B)
  let _ : PartialOrder (Unitization ℂ (B ⧸ I)) :=
    CStarAlgebra.spectralOrder (Unitization ℂ (B ⧸ I))
  let _ : StarOrderedRing (Unitization ℂ (B ⧸ I)) :=
    CStarAlgebra.spectralOrderedRing (Unitization ℂ (B ⧸ I))
  have hB_unit : IsNuclearCStarAlgebra (Unitization ℂ B) := isNuclearCStarAlgebra_unitization
  have hB_cpap : HasUnitalCPAP (Unitization ℂ B) :=
    isNuclearCStarAlgebra_iff_hasUnitalCPAP.mp hB_unit
  let f : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ (B ⧸ I) :=
    Unitization.starMap (TwoSidedIdeal.Quotient.mkStarAlgHom I)
  have hf_surj : Function.Surjective f :=
    Unitization.starMap_surjective (TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I)
  have hf_cont : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1 fun x ↦
      (NonUnitalStarAlgHom.norm_apply_le f.toNonUnitalStarAlgHom x).trans_eq (one_mul _).symm
  have : IsClosed ((TwoSidedIdeal.ker f.toNonUnitalStarAlgHom : Set (Unitization ℂ B))) :=
    TwoSidedIdeal.isClosed_ker hf_cont
  have hquot_cpap : HasUnitalCPAP (Unitization ℂ B ⧸ TwoSidedIdeal.ker f.toNonUnitalStarAlgHom) :=
    hasUnitalCPAP_quotient hB_cpap (TwoSidedIdeal.ker f.toNonUnitalStarAlgHom)
  have hQ_cpap : HasUnitalCPAP (Unitization ℂ (B ⧸ I)) :=
    hquot_cpap.of_starAlgEquiv (f.quotientKerEquivOfSurjective hf_surj)
  have : IsNuclearCStarAlgebra (Unitization ℂ (B ⧸ I)) :=
    isNuclearCStarAlgebra_iff_hasUnitalCPAP.mpr hQ_cpap
  exact isNuclearCStarAlgebra_of_unitization

/-- Every surjective $*$-homomorphic image of a nuclear (possibly nonunital) $C^*$-algebra is
nuclear. -/
theorem isNuclearCStarAlgebra_of_surjective_nonUnitalStarAlgHom.{u, v} {A : Type u} {Q : Type v}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [IsNuclearCStarAlgebra A]
    [NonUnitalCStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
    (f : A →⋆ₙₐ[ℂ] Q) (hf : Function.Surjective f) :
    IsNuclearCStarAlgebra Q := by
  have : IsClosed ((TwoSidedIdeal.ker f : Set A)) :=
    TwoSidedIdeal.isClosed_ker (AddMonoidHomClass.continuous_of_bound f 1 fun a ↦
      (NonUnitalStarAlgHom.norm_apply_le f a).trans_eq (one_mul _).symm)
  let _ : PartialOrder (A ⧸ TwoSidedIdeal.ker f) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (A ⧸ TwoSidedIdeal.ker f) := CStarAlgebra.spectralOrderedRing _
  have hquot : IsNuclearCStarAlgebra (A ⧸ TwoSidedIdeal.ker f) :=
    isNuclearCStarAlgebra_quotient (TwoSidedIdeal.ker f)
  exact (f.quotientKerEquivOfSurjective hf).isNuclearCStarAlgebra_iff.mp hquot

/-- Every surjective unital $*$-homomorphic image of a nuclear unital $C^*$-algebra is nuclear. -/
theorem isNuclearCStarAlgebra_of_surjective_starAlgHom.{u, v} {A : Type u} {Q : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [IsNuclearCStarAlgebra A]
    [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
    (f : A →⋆ₐ[ℂ] Q) (hf : Function.Surjective f) :
    IsNuclearCStarAlgebra Q :=
  isNuclearCStarAlgebra_of_surjective_nonUnitalStarAlgHom f.toNonUnitalStarAlgHom hf

end ChoiEffrosQuotient

end CStarAlgebra

end
