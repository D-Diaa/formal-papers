/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenClassical
public import TauCeti.Algebra.Lie.HighestWeight.Isotypic
public import TauCeti.Algebra.Lie.HighestWeight.Pieri
public import TauCeti.Algebra.Lie.HighestWeight.Tensor
public import TauCeti.LinearAlgebra.RootSystem.SimpleReflections

/-!
# Classical $\mathfrak{so}_{2r}$ Characters, Minuscule Pieri Rule, and Submodule Decomposition

Proves uniformly that every `M : MinusculeRep r` ($r \ge 4$) is irreducible and
`TauCeti.IsMinuscule`, defines the classical irreducible weight multiplicities `classicalChar`,
and establishes the weight-cone bound `classical_wt_bound`, the classical Pieri identity
`classical_pieri_char`, and the invariant-subspace character decomposition
`classical_submod_char_decomp`.
-/

@[expose] public section

open scoped BigOperators TensorProduct

namespace CategoryTheory

private lemma opE_eq' {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    M.opE i = partialStepOp (M.eStep i) := rfl

private lemma opF_eq' {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    M.opF i = partialStepOp (M.fStep i) := rfl

private lemma tensorWordWtProj_apply_eq {r : ℕ} (L : List (MinusculeRep r)) (μ : SoEvenWt r)
    (v : TensorWordIdx L → ℂ) (p : TensorWordIdx L) :
    tensorWordWtProj L μ v p = if tensorWordWt L p = μ then v p else 0 := rfl

/-! ### Irreducibility and Minusculeness of Every `MinusculeRep r` -/

/-- Simple reflection action on `soEvenWeightDual r w`. -/
lemma simpleReflection_smul_soEvenWeightDual {r : ℕ} (hr : 4 ≤ r) (i : Fin r) (w : SoEvenWt r) :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
    (RootPairing.weylGroup.ofIdx P ((typeDBasis r hr).baseSupportEquiv i : (typeDCartan r).root)) •
        soEvenWeightDual r w =
      soEvenWeightDual r (w - soEvenCartanPair r w i • soEvenSimpleRoot r i) := by
  dsimp only
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let b := typeDBasis r hr
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply, TauCeti.rootSystem_coroot'_apply,
    LieAlgebra.IsKilling.rootSystem_coroot_apply, LieAlgebra.Basis.coroot_eq_h',
    soEvenWeightDual_apply_h' hr,
    LieAlgebra.IsKilling.rootSystem_root_apply, LieAlgebra.Basis.coe_baseSupportEquiv_apply,
    ← soEvenWeightDual_simpleRoot hr i, Int.cast_smul_eq_zsmul, ← soEvenWeightDual_zsmul,
    ← soEvenWeightDual_sub]

namespace ClassicalMinMod

variable {r : ℕ} (M : MinusculeRep r) (hr : 4 ≤ r)

/-- The canonical highest-weight vector `Pi.single M.pMax 1` in `ClassicalMinMod M hr`. -/
def hwVec : ClassicalMinMod M hr := ⟨Pi.single M.pMax 1⟩

lemma isHighestWeightVector_hwVec :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    TauCeti.IsHighestWeightVector (typeDBasis r hr).base
      (soEvenWeightDual r (M.wt M.pMax)) (hwVec M hr) := by
  dsimp only
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  rw [LieAlgebra.Basis.isHighestWeightVector_iff_forall_e (typeDBasis r hr)]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 : (hwVec M hr).val M.pMax = 0 := congrFun (congrArg ClassicalMinMod.val h) M.pMax
    simp [hwVec] at h1
  · intro x
    exact cartan_bracket_single (M := M) (hr := hr) M.pMax x
  · intro i
    apply (toFunEquiv M hr).injective
    change M.toClassicalLieHom hr ((typeDBasis r hr).e i) (Pi.single M.pMax 1) = 0
    rw [MinusculeRep.toClassicalLieHom_e, opE_eq', partialStepOp_single]
    cases he : M.eStep i M.pMax with
    | none => rfl
    | some q =>
      exfalso
      have hle := M.ht_le_max q
      have hwt := M.eStep_wt i M.pMax q he
      have hgt : soEvenInner4 (M.wt q).1 (soEvenFourRho r).1 =
          soEvenInner4 (M.wt M.pMax).1 (soEvenFourRho r).1 + 8 := by
        rw [hwt, AddSubgroup.coe_add, soEvenInner4_add_left,
          soEvenInner4_comm (soEvenSimpleRoot r i).1,
          soEvenInner4_simpleRoot (by omega : 2 ≤ r),
          soEvenCartanPair_fourRho (by omega : 2 ≤ r)]
        ring
      omega

lemma lieSpan_hwVec_eq_top :
    LieSubmodule.lieSpan ℂ (typeDLie r) ({hwVec M hr} : Set (ClassicalMinMod M hr)) = ⊤ := by
  classical
  let U := LieSubmodule.lieSpan ℂ (typeDLie r) ({hwVec M hr} : Set (ClassicalMinMod M hr))
  let S : Finset M.idx := Finset.univ.filter fun p ↦ (⟨Pi.single p 1⟩ : ClassicalMinMod M hr) ∉ U
  let ht : M.idx → ℤ := fun p ↦ soEvenInner4 (M.wt p).1 (soEvenFourRho r).1
  have hSempty : S = ∅ := by
    by_contra hne
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨p, hpS, hpMax⟩ := S.exists_max_image ht hSne
    have hpNot : (⟨Pi.single p 1⟩ : ClassicalMinMod M hr) ∉ U := (Finset.mem_filter.mp hpS).2
    have hpne : p ≠ M.pMax := by
      intro h; subst h
      exact hpNot (LieSubmodule.subset_lieSpan (Set.mem_singleton _))
    obtain ⟨i, hi⟩ := M.unique_hw p hpne
    cases he : M.eStep i p with
    | none => simp [he] at hi
    | some q =>
      have hqMem : (⟨Pi.single q 1⟩ : ClassicalMinMod M hr) ∈ U := by
        by_contra hqNot
        have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqNot⟩
        have hle := hpMax q hqS
        have hgt : ht q = ht p + 8 := by
          simp only [ht, M.eStep_wt i p q he, AddSubgroup.coe_add, soEvenInner4_add_left,
            soEvenInner4_comm (soEvenSimpleRoot r i).1,
            soEvenInner4_simpleRoot (by omega : 2 ≤ r),
            soEvenCartanPair_fourRho (by omega : 2 ≤ r)]
          ring
        omega
      have hf : M.fStep i q = some p := (M.eStep_iff_fStep i p q).mp he
      have hstep : ⁅(typeDBasis r hr).f i, (⟨Pi.single q 1⟩ : ClassicalMinMod M hr)⁆ =
          (⟨Pi.single p 1⟩ : ClassicalMinMod M hr) := by
        apply (toFunEquiv M hr).injective
        change M.toClassicalLieHom hr ((typeDBasis r hr).f i) (Pi.single q 1) = Pi.single p 1
        rw [MinusculeRep.toClassicalLieHom_f, opF_eq', partialStepOp_single, hf]
      exact hpNot (hstep ▸ U.lie_mem hqMem)
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ p : M.idx, v.val p • (⟨Pi.single p 1⟩ : ClassicalMinMod M hr) := by
    apply (toFunEquiv M hr).injective
    rw [map_sum]
    change v.val = ∑ p : M.idx,
      (toFunEquiv M hr) (v.val p • (⟨Pi.single p 1⟩ : ClassicalMinMod M hr))
    conv_lhs => rw [← Finset.univ_sum_single v.val]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul]; change Pi.single p (v.val p) = v.val p • Pi.single p 1
    ext; simp [Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem U.toSubmodule fun p _ ↦ U.smul_mem (v.val p) ?_
  by_contra hnot
  have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnot⟩
  rw [hSempty] at hmem
  exact Finset.notMem_empty p hmem

lemma isIrreducible : LieModule.IsIrreducible ℂ (typeDLie r) (ClassicalMinMod M hr) := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  exact TauCeti.isIrreducible_of_isHighestWeightVector_of_lieSpan_eq_top
    (isHighestWeightVector_hwVec M hr) (lieSpan_hwVec_eq_top M hr)

lemma nonempty_equiv_irreducibleQuotient :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    Nonempty (ClassicalMinMod M hr ≃ₗ⁅ℂ, typeDLie r⁆
      TauCeti.irreducibleQuotient (typeDBasis r hr).base (soEvenWeightDual r (M.wt M.pMax))) := by
  dsimp only
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let _ := isIrreducible M hr
  exact TauCeti.nonempty_lieModuleEquiv_of_isHighestWeightVector
    (isHighestWeightVector_hwVec M hr)
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (typeDBasis r hr).base _)

/-- Weight spaces of `ClassicalMinMod M hr`: `genWeightSpace` at `χ` is nonzero iff
`χ = soEvenWeightDual r (M.wt p)` for some `p : M.idx`. -/
lemma genWeightSpace_ne_bot_iff (χ : Module.Dual ℂ (typeDCartan r)) :
    LieModule.genWeightSpace (ClassicalMinMod M hr) (χ : typeDCartan r → ℂ) ≠ ⊥ ↔
      ∃ p : M.idx, soEvenWeightDual r (M.wt p) = χ := by
  classical
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    rw [eq_bot_iff]
    intro v hv
    rw [LieSubmodule.mem_bot]
    apply (toFunEquiv M hr).injective
    ext p
    have hv' := (LieModule.mem_genWeightSpace (ClassicalMinMod M hr)
      (χ : typeDCartan r → ℂ) v).mp hv
    have hneq : soEvenWeightDual r (M.wt p) ≠ χ := hnone p
    obtain ⟨x, hx⟩ : ∃ x : typeDCartan r, soEvenWeightDual r (M.wt p) x ≠ χ x := by
      by_contra hall; push Not at hall
      exact hneq (LinearMap.ext hall)
    obtain ⟨k, hk⟩ := hv' x
    have hpow : ∀ n : ℕ, (((LieModule.toEnd ℂ (typeDCartan r) (ClassicalMinMod M hr) x -
        χ x • 1) ^ n) v).val p =
        (soEvenWeightDual r (M.wt p) x - χ x) ^ n * v.val p := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc, ← ih]
        set u := ((LieModule.toEnd ℂ (typeDCartan r) (ClassicalMinMod M hr) x -
          χ x • 1) ^ n) v
        have hdecomp : u = ∑ q : M.idx, u.val q • (⟨Pi.single q 1⟩ : ClassicalMinMod M hr) := by
          apply (toFunEquiv M hr).injective
          rw [map_sum]
          change u.val = ∑ q : M.idx,
            (toFunEquiv M hr) (u.val q • (⟨Pi.single q 1⟩ : ClassicalMinMod M hr))
          conv_lhs => rw [← Finset.univ_sum_single u.val]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [map_smul]; change Pi.single q (u.val q) = u.val q • Pi.single q 1
          ext; simp [Pi.single_apply]
        have hxact : (⁅(x : typeDLie r), u⁆).val p = soEvenWeightDual r (M.wt p) x * u.val p := by
          conv_lhs => rw [hdecomp]
          rw [lie_sum]
          have hval : (∑ q : M.idx, ⁅(x : typeDLie r),
              u.val q • (⟨Pi.single q 1⟩ : ClassicalMinMod M hr)⁆).val p =
              ∑ q : M.idx, (u.val q • (soEvenWeightDual r (M.wt q) x •
                (⟨Pi.single q 1⟩ : ClassicalMinMod M hr))).val p := by
            have h1 : (∑ q : M.idx, ⁅(x : typeDLie r),
                u.val q • (⟨Pi.single q 1⟩ : ClassicalMinMod M hr)⁆) =
                ∑ q : M.idx, u.val q • (soEvenWeightDual r (M.wt q) x •
                  (⟨Pi.single q 1⟩ : ClassicalMinMod M hr)) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [lie_smul, cartan_bracket_single]
            rw [h1]
            exact (congrFun (map_sum (toFunEquiv M hr) _ _) p).trans (Finset.sum_apply p _ _)
          rw [hval, Finset.sum_eq_single p]
          · change u.val p * (soEvenWeightDual r (M.wt p) x *
              (Pi.single p (1 : ℂ) : M.idx → ℂ) p) = _
            simp [mul_comm]
          · intro q _ hqp
            change u.val q * (soEvenWeightDual r (M.wt q) x *
              (Pi.single q (1 : ℂ) : M.idx → ℂ) p) = 0
            simp [Pi.single_eq_of_ne (Ne.symm hqp)]
          · intro hp; exact (hp (Finset.mem_univ p)).elim
        change (⁅(x : typeDLie r), u⁆).val p - χ x * u.val p = _
        rw [hxact]; ring
    have h0 := congrFun (congrArg ClassicalMinMod.val hk) p
    rw [hpow k] at h0
    change (soEvenWeightDual r (M.wt p) x - χ x) ^ k * v.val p = 0 at h0
    rcases mul_eq_zero.mp h0 with hpow0 | hv0
    · exact (sub_ne_zero.mpr hx (eq_zero_of_pow_eq_zero hpow0)).elim
    · exact hv0
  · rintro ⟨p, rfl⟩
    intro hbot
    have hmem : (⟨Pi.single p 1⟩ : ClassicalMinMod M hr) ∈
        LieModule.genWeightSpace (ClassicalMinMod M hr)
          (soEvenWeightDual r (M.wt p) : typeDCartan r → ℂ) := by
      rw [LieModule.mem_genWeightSpace]
      intro x
      refine ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
        LinearMap.smul_apply, one_apply_eq_self]
      change ⁅(x : typeDLie r), (⟨Pi.single p 1⟩ : ClassicalMinMod M hr)⁆ -
        soEvenWeightDual r (M.wt p) x • (⟨Pi.single p 1⟩ : ClassicalMinMod M hr) = 0
      rw [cartan_bracket_single, sub_self]
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have h1 := congrFun (congrArg ClassicalMinMod.val hmem) p
    simp only [Pi.single_eq_same] at h1
    exact one_ne_zero h1

/-- Every weight of `M : MinusculeRep r` lies in the Weyl orbit of `M.wt M.pMax`. -/
lemma mem_weylOrbit_pMax (p : M.idx) :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    ∃ g : (LieAlgebra.IsKilling.rootSystem (typeDCartan r)).weylGroup,
      g • soEvenWeightDual r (M.wt M.pMax) = soEvenWeightDual r (M.wt p) := by
  classical
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  let S : Finset M.idx := Finset.univ.filter fun q ↦
    ¬ ∃ g : P.weylGroup, g • soEvenWeightDual r (M.wt M.pMax) = soEvenWeightDual r (M.wt q)
  let ht : M.idx → ℤ := fun q ↦ soEvenInner4 (M.wt q).1 (soEvenFourRho r).1
  have hSempty : S = ∅ := by
    by_contra hne
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨q, hqS, hqMax⟩ := S.exists_max_image ht hSne
    have hqNot := (Finset.mem_filter.mp hqS).2
    have hqne : q ≠ M.pMax := by
      intro h; subst h
      exact hqNot ⟨1, one_smul _ _⟩
    obtain ⟨i, hi⟩ := M.unique_hw q hqne
    cases he : M.eStep i q with
    | none => simp [he] at hi
    | some u =>
      have huOrb : ∃ g : P.weylGroup,
          g • soEvenWeightDual r (M.wt M.pMax) = soEvenWeightDual r (M.wt u) := by
        by_contra huNot
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huNot⟩
        have hle := hqMax u huS
        have hgt : ht u = ht q + 8 := by
          simp only [ht, M.eStep_wt i q u he, AddSubgroup.coe_add, soEvenInner4_add_left,
            soEvenInner4_comm (soEvenSimpleRoot r i).1,
            soEvenInner4_simpleRoot (by omega : 2 ≤ r),
            soEvenCartanPair_fourRho (by omega : 2 ≤ r)]
          ring
        omega
      rcases huOrb with ⟨g, hg⟩
      have hpair : soEvenCartanPair r (M.wt u) i = 1 := by
        have hf : M.fStep i u = some q := (M.eStep_iff_fStep i q u).mp he
        have hc := M.cartan_eq i u
        have hne_e : (M.eStep i u).isSome = false := by
          cases heu : M.eStep i u with
          | none => rfl
          | some v => exact (M.eStep_fStep_disjoint i u (by simp [heu]) (by simp [hf])).elim
        simpa [hf, hne_e] using hc
      let si : P.weylGroup :=
        RootPairing.weylGroup.ofIdx P ((typeDBasis r hr).baseSupportEquiv i : (typeDCartan r).root)
      refine hqNot ⟨si * g, ?_⟩
      rw [mul_smul, hg, simpleReflection_smul_soEvenWeightDual hr i (M.wt u), hpair, one_zsmul]
      congr 1
      rw [M.eStep_wt i q u he]; abel
  by_contra hnot
  have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnot⟩
  rw [hSempty] at hmem
  exact Finset.notMem_empty p hmem

end ClassicalMinMod

/-- Every `MinusculeRep r` ($r \ge 4$) has a `TauCeti.IsMinuscule` highest weight. -/
theorem MinusculeRep.isMinuscule_pMax {r : ℕ} (M : MinusculeRep r) (hr : 4 ≤ r) :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    TauCeti.IsMinuscule (typeDBasis r hr).base (soEvenWeightDual r (M.wt M.pMax)) := by
  dsimp only
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  have hdom : TauCeti.IsDominantIntegral (typeDBasis r hr).base
      (soEvenWeightDual r (M.wt M.pMax)) :=
    (ClassicalMinMod.isHighestWeightVector_hwVec M hr).isDominantIntegral
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hdom
  rw [TauCeti.isMinuscule_iff]
  refine ⟨hdom, fun nu hnu ↦ ?_⟩
  obtain ⟨e⟩ := ClassicalMinMod.nonempty_equiv_irreducibleQuotient M hr
  have hfe := TauCeti.formalCharacter_congr (K := ℂ) (L := typeDCartan r)
    (e.restrictLie (typeDCartan r))
  have hne : LieModule.genWeightSpace (ClassicalMinMod M hr) (nu : typeDCartan r → ℂ) ≠ ⊥ := by
    intro hbot
    apply hnu
    have h0 : (TauCeti.formalCharacter ℂ (typeDCartan r) (ClassicalMinMod M hr)).coeff nu = 0 :=
      TauCeti.formalCharacter_coeff_eq_zero_iff.mpr hbot
    rw [hfe] at h0
    exact TauCeti.formalCharacter_coeff_eq_zero_iff.mp h0
  obtain ⟨p, rfl⟩ := (ClassicalMinMod.genWeightSpace_ne_bot_iff M hr nu).mp hne
  exact ClassicalMinMod.mem_weylOrbit_pMax M hr p

/-! ### Classical Characters, Pieri Rule, Weight Bounds, and Submodule Decomposition -/

/-- Classical irreducible weight multiplicity $\dim L(\lambda)_\mu \in \mathbb{N}$ for a dominant
weight `w = 2λ` and weight `μ ∈ SoEvenWt r`. -/
noncomputable def classicalChar (r : ℕ) (hr : 4 ≤ r) (w : SoEvenWt r)
    (hw : soEvenDominant r w) (μ : SoEvenWt r) : ℕ :=
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  have hw' : TauCeti.IsDominantIntegral (typeDBasis r hr).base (soEvenWeightDual r w) :=
    (isDominantIntegral_soEvenWeightDual_iff hr w).mpr hw
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hw'
  Module.finrank ℂ (LieModule.genWeightSpace
    (TauCeti.irreducibleQuotient (typeDBasis r hr).base (soEvenWeightDual r w))
    (soEvenWeightDual r μ : typeDCartan r → ℂ))

lemma classicalChar_cast_eq_coeff {r : ℕ} (hr : 4 ≤ r) (w : SoEvenWt r)
    (hw : soEvenDominant r w) (μ : SoEvenWt r) :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    have hw' : TauCeti.IsDominantIntegral (typeDBasis r hr).base (soEvenWeightDual r w) :=
      (isDominantIntegral_soEvenWeightDual_iff hr w).mpr hw
    (classicalChar r hr w hw μ : ℤ) =
      (TauCeti.irreducibleFormalCharacter (typeDBasis r hr).base
        ⟨soEvenWeightDual r w, hw'⟩).coeff (soEvenWeightDual r μ) := by
  dsimp only
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  have hw' : TauCeti.IsDominantIntegral (typeDBasis r hr).base (soEvenWeightDual r w) :=
    (isDominantIntegral_soEvenWeightDual_iff hr w).mpr hw
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hw'
  rw [TauCeti.irreducibleFormalCharacter_def, TauCeti.formalCharacter_coeff]
  rfl

/-- Every weight in the positive root cone of `typeDBasis r hr` is a nonnegative integer
combination of `soEvenSimpleRoot r i`. -/
lemma exists_nat_combo_of_mem_posRootCone {r : ℕ} (hr : 4 ≤ r)
    {χ : Module.Dual ℂ (typeDCartan r)} :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    χ ∈ TauCeti.posRootCone (LieAlgebra.IsKilling.rootSystem (typeDCartan r))
        (typeDBasis r hr).base →
      ∃ c : Fin r → ℕ, χ = soEvenWeightDual r (∑ i : Fin r, (c i : ℤ) • soEvenSimpleRoot r i) := by
  dsimp only
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let b := typeDBasis r hr
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  intro hχ
  obtain ⟨f, rfl⟩ := (TauCeti.mem_posRootCone P b.base).mp hχ
  refine ⟨fun i ↦ f (b.baseSupportEquiv i), ?_⟩
  have hdual_sum : ∀ (s : Finset (Fin r)) (g : Fin r → SoEvenWt r),
      soEvenWeightDual r (∑ i ∈ s, g i) = ∑ i ∈ s, soEvenWeightDual r (g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [soEvenWeightDual_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, soEvenWeightDual_add, ih]
  rw [hdual_sum]
  symm
  refine Finset.sum_nbij (fun i : Fin r ↦ (b.baseSupportEquiv i : (typeDCartan r).root))
    (fun i _ ↦ (b.baseSupportEquiv i).2)
    (fun i _ j _ hij ↦ b.baseSupportEquiv.injective (Subtype.ext hij))
    (fun j hj ↦ ?_) (fun i _ ↦ ?_)
  · obtain ⟨i, hi⟩ := b.baseSupportEquiv.surjective ⟨j, hj⟩
    exact ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩
  · dsimp only
    have hroot : soEvenWeightDual r (soEvenSimpleRoot r i) = P.root (b.baseSupportEquiv i) := by
      rw [LieAlgebra.IsKilling.rootSystem_root_apply, LieAlgebra.Basis.coe_baseSupportEquiv_apply,
        soEvenWeightDual_simpleRoot hr i]
    rw [soEvenWeightDual_zsmul, natCast_zsmul, hroot]

/-- Every weight occurring in `L(w)` lies in `w - Q⁺`, hence in `SoEvenWt r`. -/
lemma irreducibleFormalCharacter_support_in_range {r : ℕ} (hr : 4 ≤ r)
    (w : SoEvenWt r) (hw : soEvenDominant r w) (χ : Module.Dual ℂ (typeDCartan r)) :
    let _ := isKilling_typeDLie r hr
    let _ := (typeDBasis r hr).isCartanSubalgebra
    let _ := (typeDBasis r hr).isTriangularizable
    have hw' : TauCeti.IsDominantIntegral (typeDBasis r hr).base (soEvenWeightDual r w) :=
      (isDominantIntegral_soEvenWeightDual_iff hr w).mpr hw
    (TauCeti.irreducibleFormalCharacter (typeDBasis r hr).base
        ⟨soEvenWeightDual r w, hw'⟩).coeff χ ≠ 0 →
      ∃ μ : SoEvenWt r, χ = soEvenWeightDual r μ ∧
        ∃ c : Fin r → ℕ, w - μ = ∑ i : Fin r, (c i : ℤ) • soEvenSimpleRoot r i := by
  dsimp only
  intro hne
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  have hw' : TauCeti.IsDominantIntegral (typeDBasis r hr).base (soEvenWeightDual r w) :=
    (isDominantIntegral_soEvenWeightDual_iff hr w).mpr hw
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hw'
  rw [TauCeti.irreducibleFormalCharacter_def] at hne
  have hcone := TauCeti.sub_mem_posRootCone_of_formalCharacter_coeff_ne_zero
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (typeDBasis r hr).base _)
    (TauCeti.lieSpan_irreducibleQuotientGenerator_eq_top (typeDBasis r hr).base _) hne
  obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_posRootCone hr hcone
  refine ⟨w - ∑ i : Fin r, (c i : ℤ) • soEvenSimpleRoot r i, ?_, c, by abel⟩
  rw [soEvenWeightDual_sub, ← hc, sub_sub_cancel]

/-- **Weight cone bound**: every weight `μ` with `classicalChar r hr w hw μ ≠ 0` lies in
`w - Q⁺`. -/
theorem classical_wt_bound {r : ℕ} (hr : 4 ≤ r) {w μ : SoEvenWt r}
    (hw : soEvenDominant r w) (hμ : classicalChar r hr w hw μ ≠ 0) :
    ∃ c : Fin r → ℕ, w - μ = ∑ i : Fin r, (c i : ℤ) • soEvenSimpleRoot r i := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  have hcoeff : (TauCeti.irreducibleFormalCharacter (typeDBasis r hr).base
      ⟨soEvenWeightDual r w, (isDominantIntegral_soEvenWeightDual_iff hr w).mpr hw⟩).coeff
        (soEvenWeightDual r μ) ≠ 0 := by
    rw [← classicalChar_cast_eq_coeff hr w hw μ]
    exact Int.natCast_ne_zero.mpr hμ
  obtain ⟨μ', hμ'eq, c, hc⟩ :=
    irreducibleFormalCharacter_support_in_range hr w hw (soEvenWeightDual r μ) hcoeff
  have hEq : μ = μ' := soEvenWeightDual_injective r hμ'eq
  exact hEq ▸ ⟨c, hc⟩

/-- The top weight multiplicity of `L(w)` equals `1`. -/
theorem classicalChar_self {r : ℕ} (hr : 4 ≤ r) (w : SoEvenWt r) (hw : soEvenDominant r w) :
    classicalChar r hr w hw w = 1 := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral
    ((isDominantIntegral_soEvenWeightDual_iff hr w).mpr hw)
  have h := TauCeti.formalCharacter_coeff_eq_one_of_isHighestWeightVector_of_lieSpan_eq_top
    (TauCeti.isHighestWeightVector_irreducibleQuotientGenerator (typeDBasis r hr).base
      (soEvenWeightDual r w))
    (TauCeti.lieSpan_irreducibleQuotientGenerator_eq_top (typeDBasis r hr).base _)
  have h2 := classicalChar_cast_eq_coeff hr w hw w
  dsimp only at h2
  rw [TauCeti.irreducibleFormalCharacter_def] at h2
  rw [h] at h2
  exact_mod_cast h2

/-- Height bound on classical characters: if `classicalChar w μ ≠ 0` then `ht(μ) ≤ ht(w)`, with
equality iff `μ = w`. -/
theorem classicalChar_ht_le {r : ℕ} (hr : 4 ≤ r) {w μ : SoEvenWt r}
    (hw : soEvenDominant r w) (hμ : classicalChar r hr w hw μ ≠ 0) :
    soEvenInner4 μ.1 (soEvenFourRho r).1 ≤ soEvenInner4 w.1 (soEvenFourRho r).1 ∧
      (soEvenInner4 μ.1 (soEvenFourRho r).1 = soEvenInner4 w.1 (soEvenFourRho r).1 → μ = w) := by
  obtain ⟨c, hc⟩ := classical_wt_bound hr hw hμ
  have hdiff : soEvenInner4 (w - μ).1 (soEvenFourRho r).1 = 8 * ∑ i : Fin r, (c i : ℤ) := by
    rw [hc]
    have hlin : ∀ s : Finset (Fin r),
        soEvenInner4 (∑ i ∈ s, (c i : ℤ) • soEvenSimpleRoot r i).1 (soEvenFourRho r).1 =
          ∑ i ∈ s, 8 * (c i : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add,
          soEvenInner4_add_left, ih]
        congr 1
        change soEvenInner4 ((c a : ℤ) • (soEvenSimpleRoot r a).1) (soEvenFourRho r).1 = _
        rw [soEvenInner4_smul_left, soEvenInner4_comm,
          soEvenInner4_simpleRoot (by omega : 2 ≤ r),
          soEvenCartanPair_fourRho (by omega : 2 ≤ r)]
        ring
    rw [hlin, ← Finset.mul_sum]
  have hsub : soEvenInner4 (w - μ).1 (soEvenFourRho r).1 =
      soEvenInner4 w.1 (soEvenFourRho r).1 - soEvenInner4 μ.1 (soEvenFourRho r).1 := by
    rw [sub_eq_add_neg, AddSubgroup.coe_add, AddSubgroup.coe_neg, soEvenInner4_add_left,
      soEvenInner4_neg_left, sub_eq_add_neg]
  have hsum_nn : 0 ≤ ∑ i : Fin r, (c i : ℤ) :=
    Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
  refine ⟨by omega, fun heq ↦ ?_⟩
  have hsum0 : ∑ i : Fin r, (c i : ℤ) = 0 := by omega
  have hci0 : ∀ i : Fin r, c i = 0 := fun i ↦ by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Int.natCast_nonneg (c j))).mp hsum0 i
      (Finset.mem_univ i)
    exact Int.ofNat.inj h
  have hsub0 : w - μ = 0 := by rw [hc]; simp [hci0]
  exact (sub_eq_zero.mp hsub0).symm

/-- The classical Pieri set for `L(w) ⊗ G`: dominant weights of the form `w + G.wt p`. -/
def pieriSet (r : ℕ) (w : SoEvenWt r) (G : MinusculeRep r) : Finset (SoEvenWt r) :=
  (Finset.univ.image fun p : G.idx ↦ w + G.wt p).filter (soEvenDominant r)

@[simp] lemma mem_pieriSet_iff {r : ℕ} {w ν : SoEvenWt r} {G : MinusculeRep r} :
    ν ∈ pieriSet r w G ↔ soEvenDominant r ν ∧ ∃ p : G.idx, w + G.wt p = ν := by
  simp [pieriSet, and_comm]

/-- **Classical Minuscule Pieri Character Identity**: for every dominant weight `w`, minuscule
representation `G`, and weight `μ`,
$\sum_{p \in G.\mathrm{idx}} \mathrm{ch}(L(w))_{\mu - G.\mathrm{wt}(p)}
  = \sum_{\nu \in \mathrm{pieriSet}(w, G)} \mathrm{ch}(L(\nu))_\mu$. -/
theorem classical_pieri_char {r : ℕ} (hr : 4 ≤ r) (w : SoEvenWt r) (hw : soEvenDominant r w)
    (G : MinusculeRep r) (μ : SoEvenWt r) :
    ∑ p : G.idx, classicalChar r hr w hw (μ - G.wt p) =
      ∑ ν ∈ (pieriSet r w G).attach,
        classicalChar r hr ν.1 (mem_pieriSet_iff.mp ν.2).1 μ := by
  classical
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let b := typeDBasis r hr
  have hw' : TauCeti.IsDominantIntegral b.base (soEvenWeightDual r w) :=
    (isDominantIntegral_soEvenWeightDual_iff hr w).mpr hw
  have hGmin : TauCeti.IsMinuscule b.base (soEvenWeightDual r (G.wt G.pMax)) :=
    G.isMinuscule_pMax hr
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral hw'
  let _ := TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral
    hGmin.isDominantIntegral
  have hcharG : ∀ χ : Module.Dual ℂ (typeDCartan r),
      (TauCeti.irreducibleFormalCharacter b.base
        ⟨soEvenWeightDual r (G.wt G.pMax), hGmin.isDominantIntegral⟩).coeff χ =
        if ∃ p : G.idx, soEvenWeightDual r (G.wt p) = χ then 1 else 0 := by
    intro χ
    obtain ⟨e⟩ := ClassicalMinMod.nonempty_equiv_irreducibleQuotient G hr
    have hfe := TauCeti.formalCharacter_congr (K := ℂ) (L := typeDCartan r)
      (e.restrictLie (typeDCartan r))
    rw [TauCeti.irreducibleFormalCharacter_def, ← hfe]
    by_cases hex : ∃ p : G.idx, soEvenWeightDual r (G.wt p) = χ
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨p, rfl⟩
      obtain ⟨g, hg⟩ := ClassicalMinMod.mem_weylOrbit_pMax G hr p
      rw [← hg]
      exact (
      TauCeti.formalCharacter_coeff_weylGroup_smul_eq_one_of_isHighestWeightVector_of_lieSpan_eq_top
        (ClassicalMinMod.isHighestWeightVector_hwVec G hr)
        (ClassicalMinMod.lieSpan_hwVec_eq_top G hr) g)
    · simp only [hex, ↓reduceIte]
      refine TauCeti.formalCharacter_coeff_eq_zero_iff.mpr ?_
      by_contra hne
      exact hex ((ClassicalMinMod.genWeightSpace_ne_bot_iff G hr χ).mp hne)
  have hGwt_iff : ∀ χ : Module.Dual ℂ (typeDCartan r),
      LieModule.genWeightSpace (TauCeti.irreducibleQuotient b.base
        (soEvenWeightDual r (G.wt G.pMax))) (χ : typeDCartan r → ℂ) ≠ ⊥ ↔
        ∃ p : G.idx, soEvenWeightDual r (G.wt p) = χ := by
    intro χ
    rw [← not_iff_not, not_not, ← TauCeti.formalCharacter_coeff_eq_zero_iff,
      ← TauCeti.irreducibleFormalCharacter_def b.base
        ⟨soEvenWeightDual r (G.wt G.pMax), hGmin.isDominantIntegral⟩, hcharG χ]
    split_ifs with h <;> simp [h]
  have hmul := TauCeti.irreducibleFormalCharacter_mul_eq_finsum_tensorMultiplicity_smul b.base
    ⟨soEvenWeightDual r w, hw'⟩ ⟨soEvenWeightDual r (G.wt G.pMax), hGmin.isDominantIntegral⟩
  have hcoeff := congrArg (fun f : AddMonoidAlgebra ℤ (Module.Dual ℂ (typeDCartan r)) ↦
    f.coeff (soEvenWeightDual r μ)) hmul
  -- Evaluate LHS of `hcoeff`:
  have hLHS : (TauCeti.irreducibleFormalCharacter b.base ⟨soEvenWeightDual r w, hw'⟩ *
      TauCeti.irreducibleFormalCharacter b.base
        ⟨soEvenWeightDual r (G.wt G.pMax), hGmin.isDominantIntegral⟩).coeff
      (soEvenWeightDual r μ) =
      ∑ p : G.idx, (classicalChar r hr w hw (μ - G.wt p) : ℤ) := by
    let fL := TauCeti.irreducibleFormalCharacter b.base ⟨soEvenWeightDual r w, hw'⟩
    let fG := TauCeti.irreducibleFormalCharacter b.base
      ⟨soEvenWeightDual r (G.wt G.pMax), hGmin.isDominantIntegral⟩
    change (fL * fG).coeff (soEvenWeightDual r μ) = _
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    have hsuppG : fG.coeff.support =
        Finset.univ.image (fun p : G.idx ↦ soEvenWeightDual r (G.wt p)) := by
      ext χ; simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
      rw [hcharG χ]
      split_ifs with h <;> simp [h]
    have hsum_inner : ∀ y ∈ fG.coeff.support,
        (∑ x ∈ fL.coeff.support,
          if x + y = soEvenWeightDual r μ then fL.coeff x * fG.coeff y else 0) =
          fL.coeff (soEvenWeightDual r μ - y) * fG.coeff y := by
      intro y hy
      by_cases hmem : soEvenWeightDual r μ - y ∈ fL.coeff.support
      · rw [Finset.sum_eq_single (soEvenWeightDual r μ - y)]
        · simp [sub_add_cancel]
        · intro x _ hne
          have hneq : x + y ≠ soEvenWeightDual r μ := fun h ↦ hne (eq_sub_of_add_eq h)
          simp only [hneq, ↓reduceIte]
        · intro h; exact (h hmem).elim
      · rw [Finset.sum_eq_zero]
        · have h0 : fL.coeff (soEvenWeightDual r μ - y) = 0 :=
            Finsupp.notMem_support_iff.mp hmem
          rw [h0, zero_mul]
        · intro x hx
          have hneq : x + y ≠ soEvenWeightDual r μ := fun h ↦ hmem (eq_sub_of_add_eq h ▸ hx)
          simp only [hneq, ↓reduceIte]
    rw [Finset.sum_congr rfl hsum_inner, hsuppG, Finset.sum_image]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hexp : ∃ q : G.idx, soEvenWeightDual r (G.wt q) = soEvenWeightDual r (G.wt p) :=
        ⟨p, rfl⟩
      rw [← soEvenWeightDual_sub, hcharG]
      simp only [hexp, ↓reduceIte, mul_one]
      exact (classicalChar_cast_eq_coeff hr w hw (μ - G.wt p)).symm
    · intro p _ q _ hpq
      exact G.wt_inj (soEvenWeightDual_injective r hpq)
  -- Evaluate RHS of `hcoeff`:
  let Dom := {l : Module.Dual ℂ (typeDCartan r) // TauCeti.IsDominantIntegral b.base l}
  let gfn : Dom → AddMonoidAlgebra ℤ (Module.Dual ℂ (typeDCartan r)) := fun nu ↦
    (TauCeti.tensorMultiplicity b.base (soEvenWeightDual r w)
      (soEvenWeightDual r (G.wt G.pMax)) nu.1 : ℤ) • TauCeti.irreducibleFormalCharacter b.base nu
  let embed : {ν // ν ∈ pieriSet r w G} → Dom := fun ν ↦
    ⟨soEvenWeightDual r ν.1,
      (isDominantIntegral_soEvenWeightDual_iff hr ν.1).mpr (mem_pieriSet_iff.mp ν.2).1⟩
  have hgfn_supp : Function.support gfn ⊆ Set.range embed := by
    intro nu hnu
    have htm : TauCeti.tensorMultiplicity b.base (soEvenWeightDual r w)
        (soEvenWeightDual r (G.wt G.pMax)) nu.1 ≠ 0 := by
      intro h0
      apply hnu
      change (TauCeti.tensorMultiplicity b.base (soEvenWeightDual r w)
        (soEvenWeightDual r (G.wt G.pMax)) nu.1 : ℤ) • _ = 0
      rw [h0, Nat.cast_zero, zero_smul]
    rw [TauCeti.minuscule_pieri b.base hw' hGmin nu.1 nu.2] at htm
    have hne : LieModule.genWeightSpace (TauCeti.irreducibleQuotient b.base
        (soEvenWeightDual r (G.wt G.pMax))) (⇑(nu.1 - soEvenWeightDual r w)) ≠ ⊥ := by
      by_contra hbot; simp [hbot] at htm
    obtain ⟨p, hp⟩ := (hGwt_iff (nu.1 - soEvenWeightDual r w)).mp hne
    have hnu_eq : nu.1 = soEvenWeightDual r (w + G.wt p) := by
      rw [soEvenWeightDual_add, hp, add_sub_cancel]
    have hdom_wp : soEvenDominant r (w + G.wt p) :=
      (isDominantIntegral_soEvenWeightDual_iff hr (w + G.wt p)).mp (hnu_eq ▸ nu.2)
    have hmem_pieri : w + G.wt p ∈ pieriSet r w G :=
      mem_pieriSet_iff.mpr ⟨hdom_wp, p, rfl⟩
    refine ⟨⟨w + G.wt p, hmem_pieri⟩, Subtype.ext hnu_eq.symm⟩
  have hRHS : (∑ᶠ nu : Dom, gfn nu).coeff (soEvenWeightDual r μ) =
      ∑ ν ∈ (pieriSet r w G).attach,
        (classicalChar r hr ν.1 (mem_pieriSet_iff.mp ν.2).1 μ : ℤ) := by
    let Sfin : Finset Dom := (pieriSet r w G).attach.image embed
    have hsub : Function.support gfn ⊆ (Sfin : Set Dom) := by
      intro nu hnu
      rcases hgfn_supp hnu with ⟨ν, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem embed (Finset.mem_attach _ ν))
    rw [finsum_eq_sum_of_support_subset gfn hsub, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finset.sum_image]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      change ((TauCeti.tensorMultiplicity b.base (soEvenWeightDual r w)
        (soEvenWeightDual r (G.wt G.pMax)) (soEvenWeightDual r ν.1) : ℤ) •
        TauCeti.irreducibleFormalCharacter b.base (embed ν)).coeff (soEvenWeightDual r μ) = _
      have htm1 : TauCeti.tensorMultiplicity b.base (soEvenWeightDual r w)
          (soEvenWeightDual r (G.wt G.pMax)) (soEvenWeightDual r ν.1) = 1 := by
        rw [TauCeti.tensorMultiplicity_eq_one_iff_of_isMinuscule b.base hw' hGmin (embed ν).2,
          hGwt_iff]
        rcases (mem_pieriSet_iff.mp ν.2).2 with ⟨p, hp⟩
        refine ⟨p, ?_⟩
        rw [← soEvenWeightDual_sub, ← hp, add_sub_cancel_left]
      rw [htm1, Nat.cast_one, one_smul, classicalChar_cast_eq_coeff hr ν.1
        (mem_pieriSet_iff.mp ν.2).1 μ]
    · intro ν₁ _ ν₂ _ h12
      exact Subtype.ext (soEvenWeightDual_injective r (congrArg Subtype.val h12))
  rw [hLHS, hRHS] at hcoeff
  exact_mod_cast hcoeff

/-- Any subspace `U` of `TensorWordIdx L → ℂ` invariant under classical raising and lowering
operators `tensorWordClOpE L i` and `tensorWordClOpF L i` is a `LieSubmodule` of
`ClassicalWordMod L hr`, and its weight-space dimensions decompose into a nonnegative integer
combination of `classicalChar`. -/
theorem classical_submod_char_decomp {r : ℕ} (hr : 4 ≤ r) (L : List (MinusculeRep r))
    (U : Submodule ℂ (TensorWordIdx L → ℂ))
    (hE : ∀ i : Fin r, ∀ v ∈ U, tensorWordClOpE L i v ∈ U)
    (hF : ∀ i : Fin r, ∀ v ∈ U, tensorWordClOpF L i v ∈ U) :
    ∃ (S : Finset (SoEvenWt r)) (hdom : ∀ w ∈ S, soEvenDominant r w) (mult : SoEvenWt r → ℕ),
      (∀ w ∈ S, 0 < mult w) ∧
      ∀ μ : SoEvenWt r,
        Module.finrank ℂ (U ⊓ LinearMap.range (tensorWordWtProj L μ) :
          Submodule ℂ (TensorWordIdx L → ℂ)) =
          ∑ w ∈ S.attach, mult w.1 * classicalChar r hr w.1 (hdom w.1 w.2) μ := by
  classical
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let b := typeDBasis r hr
  -- Lift `U` to a `LieSubmodule` of `ClassicalWordMod L hr` via `b.span_ef`:
  let U₀ : Submodule ℂ (ClassicalWordMod L hr) :=
    U.comap (ClassicalWordMod.toFunEquiv L hr).toLinearMap
  have hlieU : ∀ x : typeDLie r, ∀ v ∈ U₀, ⁅x, v⁆ ∈ U₀ := by
    let Stab : LieSubalgebra ℂ (typeDLie r) := {
      carrier := { x : typeDLie r | ∀ v ∈ U₀, ⁅x, v⁆ ∈ U₀ }
      zero_mem' := fun v _ ↦ by simp
      add_mem' := fun hx hy v hv ↦ by rw [add_lie]; exact U₀.add_mem (hx v hv) (hy v hv)
      smul_mem' := fun c _ hx v hv ↦ by rw [smul_lie]; exact U₀.smul_mem c (hx v hv)
      lie_mem' := fun {x y} hx hy v hv ↦ by
        rw [eq_sub_of_add_eq (leibniz_lie x y v).symm]
        exact U₀.sub_mem (hx _ (hy v hv)) (hy _ (hx v hv)) }
    have htop : Stab = ⊤ := by
      rw [eq_top_iff, ← b.span_ef, LieSubalgebra.lieSpan_le]
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) v hv
      · change tensorWordClassicalLieHom hr L (b.e i) v.val ∈ U
        rw [tensorWordClassicalLieHom_e]; exact hE i v.val hv
      · change tensorWordClassicalLieHom hr L (b.f i) v.val ∈ U
        rw [tensorWordClassicalLieHom_f]; exact hF i v.val hv
    intro x
    have hx : x ∈ Stab := htop ▸ trivial
    exact hx
  let ULie : LieSubmodule ℂ (typeDLie r) (ClassicalWordMod L hr) :=
    { U₀ with lie_mem := fun {x v} hv ↦ hlieU x v hv }
  have hdecomp := TauCeti.formalCharacter_eq_finsum_isotypicMultiplicity_smul (M := ULie) b.base
  -- Coordinate expansion and Cartan action helper on `ClassicalWordMod L hr`:
  have hword_decomp : ∀ v : ClassicalWordMod L hr,
      v = ∑ q : TensorWordIdx L, v.val q • (⟨Pi.single q 1⟩ : ClassicalWordMod L hr) := by
    intro v
    apply (ClassicalWordMod.toFunEquiv L hr).injective
    rw [map_sum]
    change v.val = ∑ q : TensorWordIdx L,
      (ClassicalWordMod.toFunEquiv L hr) (v.val q • (⟨Pi.single q 1⟩ : ClassicalWordMod L hr))
    conv_lhs => rw [← Finset.univ_sum_single v.val]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul]; change Pi.single q (v.val q) = v.val q • Pi.single q 1
    ext; simp [Pi.single_apply]
  have hword_cartan : ∀ (x : typeDCartan r) (v : ClassicalWordMod L hr) (p : TensorWordIdx L),
      (⁅(x : typeDLie r), v⁆).val p = soEvenWeightDual r (tensorWordWt L p) x * v.val p := by
    intro x v p
    conv_lhs => rw [hword_decomp v]
    rw [lie_sum]
    have h1 : (∑ q : TensorWordIdx L, ⁅(x : typeDLie r),
        v.val q • (⟨Pi.single q 1⟩ : ClassicalWordMod L hr)⁆) =
        ∑ q : TensorWordIdx L, v.val q • (soEvenWeightDual r (tensorWordWt L q) x •
          (⟨Pi.single q 1⟩ : ClassicalWordMod L hr)) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [lie_smul, ClassicalWordMod.cartan_bracket_single]
    rw [h1]
    have h2 : (∑ q : TensorWordIdx L, v.val q • (soEvenWeightDual r (tensorWordWt L q) x •
        (⟨Pi.single q 1⟩ : ClassicalWordMod L hr))).val p =
        ∑ q : TensorWordIdx L, (v.val q • (soEvenWeightDual r (tensorWordWt L q) x •
          (⟨Pi.single q 1⟩ : ClassicalWordMod L hr))).val p :=
      (congrFun (map_sum (ClassicalWordMod.toFunEquiv L hr) _ _) p).trans (Finset.sum_apply p _ _)
    rw [h2, Finset.sum_eq_single p]
    · change v.val p * (soEvenWeightDual r (tensorWordWt L p) x *
        (Pi.single p (1 : ℂ) : TensorWordIdx L → ℂ) p) = _
      simp [mul_comm]
    · intro q _ hqp
      change v.val q * (soEvenWeightDual r (tensorWordWt L q) x *
        (Pi.single q (1 : ℂ) : TensorWordIdx L → ℂ) p) = 0
      simp [Pi.single_eq_of_ne (Ne.symm hqp)]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  have hzero_gen : ∀ (χ : Module.Dual ℂ (typeDCartan r)) (u : ULie),
      u ∈ LieModule.genWeightSpace ULie (χ : typeDCartan r → ℂ) →
        ∀ p : TensorWordIdx L, soEvenWeightDual r (tensorWordWt L p) ≠ χ → u.1.val p = 0 := by
    intro χ u hu p hneq
    have hu' := (LieModule.mem_genWeightSpace ULie (χ : typeDCartan r → ℂ) u).mp hu
    obtain ⟨x, hx⟩ : ∃ x : typeDCartan r, soEvenWeightDual r (tensorWordWt L p) x ≠ χ x := by
      by_contra hall; push Not at hall; exact hneq (LinearMap.ext hall)
    obtain ⟨k, hk⟩ := hu' x
    have hpow : ∀ n : ℕ, ((((LieModule.toEnd ℂ (typeDCartan r) ULie x - χ x • 1) ^ n) u).1).val p =
        (soEvenWeightDual r (tensorWordWt L p) x - χ x) ^ n * u.1.val p := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc, ← ih]
        set z := ((LieModule.toEnd ℂ (typeDCartan r) ULie x - χ x • 1) ^ n) u
        change (⁅(x : typeDLie r), z.1⁆).val p - χ x * z.1.val p = _
        rw [hword_cartan]; ring
    have h0 := congrFun (congrArg (fun a : ULie ↦ a.1.val) hk) p
    rw [hpow k] at h0
    change (soEvenWeightDual r (tensorWordWt L p) x - χ x) ^ k * u.1.val p = 0 at h0
    rcases mul_eq_zero.mp h0 with hpow0 | hu0
    · exact (sub_ne_zero.mpr hx (eq_zero_of_pow_eq_zero hpow0)).elim
    · exact hu0
  -- Identify weight spaces of `ULie` with `U ⊓ range (tensorWordWtProj L μ)`:
  have hwt_finrank : ∀ μ : SoEvenWt r,
      Module.finrank ℂ (U ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) =
      Module.finrank ℂ (LieModule.genWeightSpace ULie
        (soEvenWeightDual r μ : typeDCartan r → ℂ)) := by
    intro μ
    have hmem_iff : ∀ u : ULie,
        u ∈ LieModule.genWeightSpace ULie (soEvenWeightDual r μ : typeDCartan r → ℂ) ↔
          u.1.val ∈ LinearMap.range (tensorWordWtProj L μ) := by
      intro u
      constructor
      · intro hu
        refine ⟨u.1.val, ?_⟩
        ext p
        rw [tensorWordWtProj_apply_eq]
        split_ifs with hp
        · rfl
        · exact (hzero_gen _ u hu p fun h ↦ hp (soEvenWeightDual_injective r h)).symm
      · rintro ⟨v, hv⟩
        rw [LieModule.mem_genWeightSpace]
        intro x
        refine ⟨1, ?_⟩
        rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
          LinearMap.smul_apply, one_apply_eq_self]
        apply Subtype.ext; apply (ClassicalWordMod.toFunEquiv L hr).injective
        have hu_supp : ∀ p : TensorWordIdx L, tensorWordWt L p ≠ μ → u.1.val p = 0 := by
          intro p hp
          have hvp := congrFun hv p
          simp only [tensorWordWtProj_apply_eq, hp, ↓reduceIte] at hvp
          exact hvp.symm
        ext p
        change (⁅(x : typeDLie r), u.1⁆).val p - soEvenWeightDual r μ x * u.1.val p = 0
        rw [hword_cartan]
        by_cases hp : tensorWordWt L p = μ
        · rw [hp, sub_self]
        · rw [hu_supp p hp, mul_zero, mul_zero, sub_self]
    let e : (U ⊓ LinearMap.range (tensorWordWtProj L μ) : Submodule ℂ (TensorWordIdx L → ℂ)) ≃ₗ[ℂ]
        LieModule.genWeightSpace ULie (soEvenWeightDual r μ : typeDCartan r → ℂ) :=
      { toFun := fun v ↦ ⟨⟨⟨v.1⟩, v.2.1⟩, (hmem_iff ⟨⟨v.1⟩, v.2.1⟩).mpr v.2.2⟩
        invFun := fun u ↦ ⟨u.1.1.val, u.1.2, (hmem_iff u.1).mp u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  -- Every dominant weight with positive multiplicity in `ULie` appears as a weight of `ULie`,
  -- hence lies in `Finset.univ.image (tensorWordWt L)`.
  let Dom := {l : Module.Dual ℂ (typeDCartan r) // TauCeti.IsDominantIntegral b.base l}
  let mDom : Dom → ℕ := fun l ↦
    LieModule.isotypicMultiplicity ℂ (typeDLie r) ULie (TauCeti.irreducibleQuotient b.base l.1)
  have hmDom_in_wt : ∀ l : Dom, mDom l ≠ 0 →
      ∃ p : TensorWordIdx L, soEvenWeightDual r (tensorWordWt L p) = l.1 := by
    intro l hl
    have hne := TauCeti.genWeightSpace_ne_bot_of_isotypicMultiplicity_irreducibleQuotient_ne_zero
      (M := ULie) b.base hl
    by_contra hnone; push Not at hnone
    apply hne; rw [eq_bot_iff]; intro u hu; rw [LieSubmodule.mem_bot]
    apply Subtype.ext; apply (ClassicalWordMod.toFunEquiv L hr).injective; ext p
    exact hzero_gen l.1 u hu p (hnone p)
  let mult : SoEvenWt r → ℕ := fun w ↦
    if h : soEvenDominant r w then
      mDom ⟨soEvenWeightDual r w, (isDominantIntegral_soEvenWeightDual_iff hr w).mpr h⟩
    else 0
  let S : Finset (SoEvenWt r) :=
    (Finset.univ.image (tensorWordWt L)).filter fun w ↦ soEvenDominant r w ∧ 0 < mult w
  have hdom : ∀ w ∈ S, soEvenDominant r w := fun w hw ↦ (Finset.mem_filter.mp hw).2.1
  have hpos : ∀ w ∈ S, 0 < mult w := fun w hw ↦ (Finset.mem_filter.mp hw).2.2
  refine ⟨S, hdom, mult, hpos, fun μ ↦ ?_⟩
  let embed : {w // w ∈ S} → Dom := fun w ↦
    ⟨soEvenWeightDual r w.1, (isDominantIntegral_soEvenWeightDual_iff hr w.1).mpr (hdom w.1 w.2)⟩
  let Sfin : Finset Dom := S.attach.image embed
  have hsupp : Function.support (fun l : Dom ↦
      (mDom l : ℤ) • TauCeti.irreducibleFormalCharacter b.base l) ⊆ (Sfin : Set Dom) := by
    intro l hl
    have hmne : mDom l ≠ 0 := fun h0 ↦ hl (by simp [h0])
    obtain ⟨p, hp⟩ := hmDom_in_wt l hmne
    have hdw : soEvenDominant r (tensorWordWt L p) :=
      (isDominantIntegral_soEvenWeightDual_iff hr (tensorWordWt L p)).mp (hp ▸ l.2)
    have hmw : 0 < mult (tensorWordWt L p) := by
      simp only [mult, hdw, ↓reduceDIte]
      have hl' : (⟨soEvenWeightDual r (tensorWordWt L p),
          (isDominantIntegral_soEvenWeightDual_iff hr (tensorWordWt L p)).mpr hdw⟩ : Dom) = l :=
        Subtype.ext hp
      rw [hl']; exact Nat.pos_of_ne_zero hmne
    have hmemS : tensorWordWt L p ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p), hdw, hmw⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨tensorWordWt L p, hmemS⟩, Finset.mem_attach _ _, Subtype.ext hp⟩)
  have hcoef := congrArg (fun f : AddMonoidAlgebra ℤ (Module.Dual ℂ (typeDCartan r)) ↦
    f.coeff (soEvenWeightDual r μ)) hdecomp
  rw [TauCeti.formalCharacter_coeff, finsum_eq_sum_of_support_subset _ hsupp,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_image] at hcoef
  · rw [hwt_finrank μ]
    have hcast : (Module.finrank ℂ (LieModule.genWeightSpace ULie
        (soEvenWeightDual r μ : typeDCartan r → ℂ)) : ℤ) =
        ∑ w ∈ S.attach, (mult w.1 : ℤ) * (classicalChar r hr w.1 (hdom w.1 w.2) μ : ℤ) := by
      rw [hcoef]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change ((mDom (embed w) : ℤ) • TauCeti.irreducibleFormalCharacter b.base (embed w)).coeff
        (soEvenWeightDual r μ) = _
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        classicalChar_cast_eq_coeff hr w.1 (hdom w.1 w.2) μ]
      congr 1
      simp only [mult, hdom w.1 w.2, ↓reduceDIte]
      rfl
    exact_mod_cast hcast
  · intro w₁ _ w₂ _ h12
    exact Subtype.ext (soEvenWeightDual_injective r (congrArg Subtype.val h12))


end CategoryTheory
