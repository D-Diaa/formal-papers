module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Coset
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalized
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma0
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.Petersson.Trace

import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Trace
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Modular Trace Operators, Hecke Commutation, and Atkin--Lehner Coset Trace Formulas

This module develops the modular trace operators
$\mathrm{Tr}_{\Gamma}^{\Gamma'}(f) = \sum_{\gamma \in \Gamma \backslash \Gamma'} f |_k \gamma$
between finite-index subgroups $\Gamma, \Gamma' \le \mathrm{SL}_2(\mathbb{Z})$ on both modular
forms $M_k$ and cusp forms $S_k$, proved unconditionally under standard Lean axioms:

1. **Trace linear maps and basic functoriality**: `PaperLib.ModularForm.modularTrace` and
   `PaperLib.ModularForm.cuspTrace`, explicit right-coset transversal expansions, restriction
   scaling by the relative index $[\Gamma' : \Gamma]$, and transitivity across subgroup towers
   $\Gamma \le \Gamma' \le \Gamma''$.
2. **Petersson adjointness**: left and right adjointness between `cuspTrace` and
   `CuspForm.restrict` with respect to the Petersson inner product `CuspForm.peterssonInnerCosets`,
   together with the unconditional specialization to congruence subgroups
   $\Gamma_0(M) \le \Gamma_0(N)$ for $N \mid M$.
3. **Commutation with prime Hecke operators**: `heckeTGamma0ModularForm` and
   `heckeTGamma0CuspForm`, their prime coset decompositions at $\ell \nmid N$, and commutation with
   modular and cuspidal trace from $\Gamma_0(M)$ to $\Gamma_0(N)$ for $\ell \nmid M$.
4. **Explicit $\Gamma_0(Np) \to \Gamma_0(N)$ Atkin--Lehner trace formula**: for a prime $p \nmid N$,
   $\mathrm{Tr}_{\Gamma_0(Np)}^{\Gamma_0(N)}(f) = f + p^{2-k} U_p(W_p f)$ (and its normalized
   Atkin--Lehner form with $p^{(2-k)/2}$), together with the resulting $q$-expansion coefficient
   identity for both modular forms and cusp forms.
5. **Instantiated level-two witnesses**: explicit trace evaluations from $\Gamma_0(2)$ to
   $\Gamma_0(1) = \mathrm{SL}_2(\mathbb{Z})$ on the restricted Eisenstein series $E_4$, the
   weight-two Eisenstein series `correctedE2 2`, and the level-raised form $E_4(2\tau)$.
-/

public section

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup UpperHalfPlane TauCeti ModularForm
open scoped MatrixGroups ModularForm Pointwise

namespace PaperLib.ModularForm

/-! ### Section 1: Modular and cuspidal trace operators -/

/-- The modular trace operator `Tr^{Γ'}_Γ : M_k(Γ) →ₗ[ℂ] M_k(Γ')` summing slash translates over
cosets of `Γ` in `Γ'`. -/
noncomputable def modularTrace {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (k : ℤ) : ModularForm (Γ.map (mapGL ℝ)) k →ₗ[ℂ] ModularForm (Γ'.map (mapGL ℝ)) k :=
  ModularForm.traceₗ (Γ'.map (mapGL ℝ))

/-- Defining equation for `modularTrace`. -/
theorem modularTrace_def {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : ℤ) :
    modularTrace (Γ := Γ) (Γ' := Γ') k = ModularForm.traceₗ (Γ'.map (mapGL ℝ)) := by rfl

/-- Evaluation of `modularTrace` in terms of Mathlib's `ModularForm.trace`. -/
@[simp]
theorem modularTrace_apply {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (k : ℤ) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    modularTrace (Γ := Γ) (Γ' := Γ') k f = ModularForm.trace (Γ'.map (mapGL ℝ)) f :=
  ModularForm.traceₗ_apply f

/-- Underlying function of `modularTrace`. -/
theorem coe_modularTrace {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (k : ℤ) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    (⇑(modularTrace (Γ := Γ) (Γ' := Γ') k f) : ℍ → ℂ) =
      ⇑(ModularForm.trace (Γ'.map (mapGL ℝ)) f) := by
  rw [modularTrace_apply]

private lemma det_mapGL_pos (γ : SL(2, ℤ)) :
    0 < ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  have h : ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Int.castRingHom ℝ).mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    simp [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
  rw [h, ← RingHom.map_det, γ.prop, map_one]
  exact zero_lt_one

/-- The cuspidal trace operator `Tr^{Γ'}_Γ : S_k(Γ) →ₗ[ℂ] S_k(Γ')`, wrapping `CuspForm.trace` as
a `ℂ`-linear map. -/
noncomputable def cuspTrace {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (k : ℤ) : CuspForm (Γ.map (mapGL ℝ)) k →ₗ[ℂ] CuspForm (Γ'.map (mapGL ℝ)) k where
  toFun f := CuspForm.trace (Γ'.map (mapGL ℝ)) f
  map_add' f g := by
    ext τ
    simp only [CuspForm.coe_trace, Finset.sum_apply, add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using Quotient.inductionOn with
    | h r => simp [SlashInvariantForm.quotientFunc_mk, SlashAction.add_slash]
  map_smul' c f := by
    ext τ
    simp only [CuspForm.coe_trace, Finset.sum_apply, smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using Quotient.inductionOn with
    | h r =>
      have hdet : 0 < ((r.1⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
        obtain ⟨γ, _, hγ⟩ := Subgroup.mem_map.mp (inv_mem r.2)
        rw [← hγ]
        exact det_mapGL_pos γ
      simp [SlashInvariantForm.quotientFunc_mk, ModularForm.smul_slash_of_det_pos k hdet]

/-- Evaluation of `cuspTrace` in terms of Mathlib's `CuspForm.trace`. -/
@[simp]
theorem cuspTrace_apply {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (k : ℤ) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    cuspTrace (Γ := Γ) (Γ' := Γ') k f = CuspForm.trace (Γ'.map (mapGL ℝ)) f := by rfl

/-- Underlying function of `cuspTrace`. -/
theorem coe_cuspTrace {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (k : ℤ) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    (⇑(cuspTrace (Γ := Γ) (Γ' := Γ') k f) : ℍ → ℂ) =
      ⇑(CuspForm.trace (Γ'.map (mapGL ℝ)) f) := by rfl

/-- Compatibility of `modularTrace` and `cuspTrace` under the inclusion `S_k ↪ M_k`. -/
theorem modularTrace_coe_cuspForm {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (k : ℤ) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    modularTrace (Γ := Γ) (Γ' := Γ') k (f : ModularForm (Γ.map (mapGL ℝ)) k) =
      (cuspTrace (Γ := Γ) (Γ' := Γ') k f : ModularForm (Γ'.map (mapGL ℝ)) k) := by
  rw [modularTrace_apply, cuspTrace_apply, TauCeti.trace_coe_cuspForm]
  ext τ
  rfl

private noncomputable def quotientMapGLEquiv {Γ Γ' : Subgroup SL(2, ℤ)} :
    Γ'.map (mapGL ℝ) ⧸ (Γ.map (mapGL ℝ)).subgroupOf (Γ'.map (mapGL ℝ)) ≃
      Γ' ⧸ Γ.subgroupOf Γ' := by
  have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := mapGL_injective
  let e := Subgroup.equivMapOfInjective Γ' (mapGL ℝ) hinj
  refine Quotient.congr e.symm.toEquiv fun a b ↦ ?_
  have key : ∀ y : Γ'.map (mapGL ℝ),
      ((e.symm y : Γ') : SL(2, ℤ)) ∈ Γ ↔ (y : GL (Fin 2) ℝ) ∈ Γ.map (mapGL ℝ) := by
    intro y
    have hy : mapGL ℝ ((e.symm y : Γ') : SL(2, ℤ)) = y := by
      rw [← Subgroup.coe_equivMapOfInjective_apply Γ' (mapGL ℝ) hinj, MulEquiv.apply_symm_apply]
    rw [← Subgroup.mem_map_iff_mem hinj, hy]
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
    Subgroup.mem_subgroupOf, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_inv, ← map_mul,
    key]

private lemma relIndex_mapGL_eq (Γ Γ' : Subgroup SL(2, ℤ)) :
    (Γ.map (mapGL ℝ)).relIndex (Γ'.map (mapGL ℝ)) = Γ.relIndex Γ' :=
  Nat.card_congr quotientMapGLEquiv

/-- Expansion of `modularTrace` as a sum over any right-coset transversal of `Γ` in `Γ'`.
Here `γ : ι → Γ'` is a right-coset transversal iff `i ↦ QuotientGroup.mk (γ i)⁻¹` is bijective
onto `Γ' ⧸ Γ.subgroupOf Γ'`. -/
theorem coe_modularTrace_eq_sum_rightCosets
    {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {ι : Type*} [Fintype ι] (γ : ι → Γ')
    (hγ : Function.Bijective fun i ↦ (QuotientGroup.mk (γ i)⁻¹ : Γ' ⧸ Γ.subgroupOf Γ'))
    (k : ℤ) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    (⇑(modularTrace (Γ := Γ) (Γ' := Γ') k f) : ℍ → ℂ) =
      ∑ i, ⇑f ∣[k] (γ i : SL(2, ℤ)) := by
  have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := mapGL_injective
  let e := Subgroup.equivMapOfInjective Γ' (mapGL ℝ) hinj
  let : Fintype (Γ'.map (mapGL ℝ) ⧸ (Γ.map (mapGL ℝ)).subgroupOf (Γ'.map (mapGL ℝ))) :=
    Fintype.ofFinite _
  let E : ι ≃ Γ'.map (mapGL ℝ) ⧸ (Γ.map (mapGL ℝ)).subgroupOf (Γ'.map (mapGL ℝ)) :=
    (Equiv.ofBijective _ hγ).trans quotientMapGLEquiv.symm
  rw [modularTrace_apply, ModularForm.coe_trace, ← E.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hEi : E i = QuotientGroup.mk (e (γ i)⁻¹) := by
    change quotientMapGLEquiv.symm (QuotientGroup.mk (γ i)⁻¹) = QuotientGroup.mk (e (γ i)⁻¹)
    apply quotientMapGLEquiv.injective
    rw [Equiv.apply_symm_apply]
    change (QuotientGroup.mk (γ i)⁻¹ : Γ' ⧸ Γ.subgroupOf Γ') =
      QuotientGroup.mk (e.symm (e (γ i)⁻¹))
    rw [MulEquiv.symm_apply_apply]
  rw [hEi, SlashInvariantForm.quotientFunc_mk]
  have hval : ((e (γ i)⁻¹ : Γ'.map (mapGL ℝ)) : GL (Fin 2) ℝ)⁻¹ = mapGL ℝ (γ i : SL(2, ℤ)) := by
    rw [Subgroup.coe_equivMapOfInjective_apply, Subgroup.coe_inv, map_inv, inv_inv]
  rw [hval, ModularForm.SL_slash]
  rfl

/-- Expansion of `cuspTrace` as a sum over any right-coset transversal of `Γ` in `Γ'`. -/
theorem coe_cuspTrace_eq_sum_rightCosets
    {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {ι : Type*} [Fintype ι] (γ : ι → Γ')
    (hγ : Function.Bijective fun i ↦ (QuotientGroup.mk (γ i)⁻¹ : Γ' ⧸ Γ.subgroupOf Γ'))
    (k : ℤ) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    (⇑(cuspTrace (Γ := Γ) (Γ' := Γ') k f) : ℍ → ℂ) =
      ∑ i, ⇑f ∣[k] (γ i : SL(2, ℤ)) := by
  have h := coe_modularTrace_eq_sum_rightCosets γ hγ k (f : ModularForm (Γ.map (mapGL ℝ)) k)
  rw [modularTrace_coe_cuspForm] at h
  exact h

/-- Applying `modularTrace` to a restricted modular form multiplies by the relative index
`[Γ' : Γ]`. -/
theorem modularTrace_restrict {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hle : Γ ≤ Γ') (k : ℤ) (f : ModularForm (Γ'.map (mapGL ℝ)) k) :
    modularTrace (Γ := Γ) (Γ' := Γ') k (ModularForm.restrict (Subgroup.map_mono hle) f) =
      (Γ.relIndex Γ' : ℂ) • f := by
  rw [modularTrace_def, ModularForm.traceₗ_restrict (Subgroup.map_mono hle) f, relIndex_mapGL_eq]

/-- Applying `cuspTrace` to a restricted cusp form multiplies by the relative index `[Γ' : Γ]`. -/
theorem cuspTrace_restrict {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hle : Γ ≤ Γ') (k : ℤ) (f : CuspForm (Γ'.map (mapGL ℝ)) k) :
    cuspTrace (Γ := Γ) (Γ' := Γ') k (CuspForm.restrict (Subgroup.map_mono hle) f) =
      (Γ.relIndex Γ' : ℂ) • f := by
  ext τ
  have hres : ModularForm.restrict (Subgroup.map_mono hle) (f : ModularForm (Γ'.map (mapGL ℝ)) k) =
      (CuspForm.restrict (Subgroup.map_mono hle) f : ModularForm (Γ.map (mapGL ℝ)) k) := rfl
  have h := modularTrace_restrict hle k (f : ModularForm (Γ'.map (mapGL ℝ)) k)
  rw [hres, modularTrace_coe_cuspForm] at h
  exact congrFun (congrArg DFunLike.coe h) τ

/-- Transitivity of `modularTrace` across a tower `Γ ≤ Γ' ≤ Γ''` of finite-index subgroups. -/
theorem modularTrace_trans {Γ Γ' Γ'' : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ'.FiniteIndex]
    (h₁ : Γ ≤ Γ') (h₂ : Γ' ≤ Γ'') (k : ℤ) (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    modularTrace (Γ := Γ') (Γ' := Γ'') k (modularTrace (Γ := Γ) (Γ' := Γ') k f) =
      modularTrace (Γ := Γ) (Γ' := Γ'') k f := by
  have : Finite (Γ' ⧸ Γ.subgroupOf Γ') := Finite.of_equiv _ quotientMapGLEquiv
  have : Finite (Γ'' ⧸ Γ'.subgroupOf Γ'') := Finite.of_equiv _ quotientMapGLEquiv
  let : Fintype (Γ' ⧸ Γ.subgroupOf Γ') := Fintype.ofFinite _
  let : Fintype (Γ'' ⧸ Γ'.subgroupOf Γ'') := Fintype.ofFinite _
  let γ₁ : (Γ' ⧸ Γ.subgroupOf Γ') → Γ' := fun q ↦ q.out⁻¹
  let γ₂ : (Γ'' ⧸ Γ'.subgroupOf Γ'') → Γ'' := fun r ↦ r.out⁻¹
  have hγ₁ : Function.Bijective fun q ↦ (QuotientGroup.mk (γ₁ q)⁻¹ : Γ' ⧸ Γ.subgroupOf Γ') := by
    have heq : (fun q ↦ (QuotientGroup.mk (γ₁ q)⁻¹ : Γ' ⧸ Γ.subgroupOf Γ')) = id := by
      funext q
      simp [γ₁]
    rw [heq]
    exact Function.bijective_id
  have hγ₂ : Function.Bijective fun r ↦ (QuotientGroup.mk (γ₂ r)⁻¹ : Γ'' ⧸ Γ'.subgroupOf Γ'') := by
    have heq : (fun r ↦ (QuotientGroup.mk (γ₂ r)⁻¹ : Γ'' ⧸ Γ'.subgroupOf Γ'')) = id := by
      funext r
      simp [γ₂]
    rw [heq]
    exact Function.bijective_id
  let γ₁₂ : (Γ'' ⧸ Γ'.subgroupOf Γ'') × (Γ' ⧸ Γ.subgroupOf Γ') → Γ'' :=
    fun x ↦ ⟨(γ₁ x.2 : SL(2, ℤ)) * (γ₂ x.1 : SL(2, ℤ)),
      Γ''.mul_mem (h₂ (γ₁ x.2).2) (γ₂ x.1).2⟩
  have hγ₁₂ :
      Function.Bijective fun x ↦ (QuotientGroup.mk (γ₁₂ x)⁻¹ : Γ'' ⧸ Γ.subgroupOf Γ'') := by
    have hval : ∀ x, ((γ₁₂ x)⁻¹ : Γ'') = x.1.out * ⟨(x.2.out : SL(2, ℤ)), h₂ x.2.out.2⟩ := by
      intro x
      apply Subtype.ext
      simp [γ₁₂, γ₁, γ₂, _root_.mul_inv_rev]
    constructor
    · intro x y hxy
      dsimp only at hxy
      rw [hval, hval, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hxy
      have hmem : ((x.1.out : SL(2, ℤ)) * (x.2.out : SL(2, ℤ)))⁻¹ *
          ((y.1.out : SL(2, ℤ)) * (y.2.out : SL(2, ℤ))) ∈ Γ := by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hxy
      have hr : x.1 = y.1 := by
        rw [← QuotientGroup.out_eq' x.1, ← QuotientGroup.out_eq' y.1, QuotientGroup.eq,
          Subgroup.mem_subgroupOf]
        have h' : (x.1.out : SL(2, ℤ))⁻¹ * (y.1.out : SL(2, ℤ)) =
            (x.2.out : SL(2, ℤ)) * (((x.1.out : SL(2, ℤ)) * (x.2.out : SL(2, ℤ)))⁻¹ *
              ((y.1.out : SL(2, ℤ)) * (y.2.out : SL(2, ℤ)))) * (y.2.out : SL(2, ℤ))⁻¹ := by
          group
        change (x.1.out : SL(2, ℤ))⁻¹ * (y.1.out : SL(2, ℤ)) ∈ Γ'
        rw [h']
        exact Γ'.mul_mem (Γ'.mul_mem x.2.out.2 (h₁ hmem)) (Γ'.inv_mem y.2.out.2)
      have hq : x.2 = y.2 := by
        rw [← QuotientGroup.out_eq' x.2, ← QuotientGroup.out_eq' y.2, QuotientGroup.eq,
          Subgroup.mem_subgroupOf]
        have h' : (x.2.out : SL(2, ℤ))⁻¹ * (y.2.out : SL(2, ℤ)) =
            ((x.1.out : SL(2, ℤ)) * (x.2.out : SL(2, ℤ)))⁻¹ *
              ((y.1.out : SL(2, ℤ)) * (y.2.out : SL(2, ℤ))) := by
          rw [hr]
          group
        change (x.2.out : SL(2, ℤ))⁻¹ * (y.2.out : SL(2, ℤ)) ∈ Γ
        rw [h']
        exact hmem
      exact Prod.ext hr hq
    · intro z
      let r : Γ'' ⧸ Γ'.subgroupOf Γ'' := QuotientGroup.mk z.out
      have hrz : (r.out : SL(2, ℤ))⁻¹ * (z.out : SL(2, ℤ)) ∈ Γ' := by
        have hrel : (QuotientGroup.mk r.out : Γ'' ⧸ Γ'.subgroupOf Γ'') = QuotientGroup.mk z.out :=
          QuotientGroup.out_eq' r
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hrel
        simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hrel
      let q : Γ' ⧸ Γ.subgroupOf Γ' :=
        QuotientGroup.mk ⟨(r.out : SL(2, ℤ))⁻¹ * (z.out : SL(2, ℤ)), hrz⟩
      refine ⟨(r, q), ?_⟩
      dsimp only
      rw [hval, ← QuotientGroup.out_eq' z, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have hqz : (q.out : SL(2, ℤ))⁻¹ * ((r.out : SL(2, ℤ))⁻¹ * (z.out : SL(2, ℤ))) ∈ Γ := by
        have hrel : (QuotientGroup.mk q.out : Γ' ⧸ Γ.subgroupOf Γ') =
            QuotientGroup.mk ⟨(r.out : SL(2, ℤ))⁻¹ * (z.out : SL(2, ℤ)), hrz⟩ :=
          QuotientGroup.out_eq' q
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hrel
        simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hrel
      simpa [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, mul_assoc] using hqz
  ext τ
  have hlhs := coe_modularTrace_eq_sum_rightCosets γ₂ hγ₂ k (modularTrace (Γ := Γ) (Γ' := Γ') k f)
  have hmid := coe_modularTrace_eq_sum_rightCosets γ₁ hγ₁ k f
  have hrhs := coe_modularTrace_eq_sum_rightCosets γ₁₂ hγ₁₂ k f
  have hfun : (⇑(modularTrace (Γ := Γ') (Γ' := Γ'') k (modularTrace (Γ := Γ) (Γ' := Γ') k f)) :
      ℍ → ℂ) = ⇑(modularTrace (Γ := Γ) (Γ' := Γ'') k f) := by
    rw [hlhs, hmid, hrhs, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [SlashAction.sum_slash]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← SlashAction.slash_mul]
  exact congrFun hfun τ

/-- Transitivity of `cuspTrace` across a tower `Γ ≤ Γ' ≤ Γ''` of finite-index subgroups. -/
theorem cuspTrace_trans {Γ Γ' Γ'' : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ'.FiniteIndex]
    (h₁ : Γ ≤ Γ') (h₂ : Γ' ≤ Γ'') (k : ℤ) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    cuspTrace (Γ := Γ') (Γ' := Γ'') k (cuspTrace (Γ := Γ) (Γ' := Γ') k f) =
      cuspTrace (Γ := Γ) (Γ' := Γ'') k f := by
  ext τ
  have h := congrFun (congrArg DFunLike.coe
    (modularTrace_trans h₁ h₂ k (f : ModularForm (Γ.map (mapGL ℝ)) k))) τ
  rw [modularTrace_coe_cuspForm, modularTrace_coe_cuspForm, modularTrace_coe_cuspForm] at h
  exact h

/-! ### Section 2: Petersson adjointness of modular trace -/

/-- Left adjointness of `cuspTrace` to `CuspForm.restrict` under the Petersson inner product. -/
theorem peterssonInnerCosets_cuspTrace_left {Γ Γ' : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ'.FiniteIndex] (hle : Γ ≤ Γ')
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ' → (-1 : SL(2, ℤ)) ∈ Γ)
    (k : ℤ) (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : CuspForm (Γ'.map (mapGL ℝ)) k) :
    CuspForm.peterssonInnerCosets (cuspTrace (Γ := Γ) (Γ' := Γ') k f) g =
      CuspForm.peterssonInnerCosets f (CuspForm.restrict (Subgroup.map_mono hle) g) := by
  rw [cuspTrace_apply]
  have hΓ : Γ.map (mapGL ℝ) = Γ.map (mapGL ℝ) ⊓ Γ'.map (mapGL ℝ) :=
    (inf_eq_left.mpr (Subgroup.map_mono hle)).symm
  have h := CuspForm.peterssonInnerCosets_trace_left (𝒢 := Γ.map (mapGL ℝ))
    (Γ := Γ') (Γ' := Γ) hΓ hneg f g
  have hf : CuspForm.restrict (hΓ.trans_le inf_le_left) f = f := by
    ext τ
    rfl
  simpa only [hf] using h

/-- Right adjointness of `cuspTrace` to `CuspForm.restrict` under the Petersson inner product. -/
theorem peterssonInnerCosets_cuspTrace_right {Γ Γ' : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ'.FiniteIndex] (hle : Γ ≤ Γ')
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ' → (-1 : SL(2, ℤ)) ∈ Γ)
    (k : ℤ) (g : CuspForm (Γ'.map (mapGL ℝ)) k) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    CuspForm.peterssonInnerCosets g (cuspTrace (Γ := Γ) (Γ' := Γ') k f) =
      CuspForm.peterssonInnerCosets (CuspForm.restrict (Subgroup.map_mono hle) g) f := by
  rw [← CuspForm.peterssonInnerCosets_conj_symm,
    peterssonInnerCosets_cuspTrace_left hle hneg k f g,
    CuspForm.peterssonInnerCosets_conj_symm]

/-- Left Petersson adjointness of `cuspTrace` for congruence subgroups `Γ₀(M) ≤ Γ₀(N)` when
`N ∣ M`. -/
theorem peterssonInnerCosets_cuspTrace_Gamma0_left {M N : ℕ} [NeZero M] [NeZero N]
    (hNM : N ∣ M) (k : ℤ)
    (f : CuspForm ((Gamma0 M).map (mapGL ℝ)) k) (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    CuspForm.peterssonInnerCosets (cuspTrace (Γ := Gamma0 M) (Γ' := Gamma0 N) k f) g =
      CuspForm.peterssonInnerCosets f
        (CuspForm.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd hNM)) g) :=
  peterssonInnerCosets_cuspTrace_left (Gamma0_le_Gamma0_of_dvd hNM)
    (fun _ ↦ neg_one_mem_Gamma0) k f g

/-- Right Petersson adjointness of `cuspTrace` for congruence subgroups `Γ₀(M) ≤ Γ₀(N)` when
`N ∣ M`. -/
theorem peterssonInnerCosets_cuspTrace_Gamma0_right {M N : ℕ} [NeZero M] [NeZero N]
    (hNM : N ∣ M) (k : ℤ)
    (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (f : CuspForm ((Gamma0 M).map (mapGL ℝ)) k) :
    CuspForm.peterssonInnerCosets g (cuspTrace (Γ := Gamma0 M) (Γ' := Gamma0 N) k f) =
      CuspForm.peterssonInnerCosets
        (CuspForm.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd hNM)) g) f :=
  peterssonInnerCosets_cuspTrace_right (Gamma0_le_Gamma0_of_dvd hNM)
    (fun _ ↦ neg_one_mem_Gamma0) k g f

/-! ### Section 3: Hecke operators on `Γ₀(N)` and commutation with modular trace -/

/-- The diagonal Hecke operator `T_ℓ` on `M_k(Γ₀(N))` attached to the double coset
`Γ₀(N) · diag(1, ℓ) · Γ₀(N)`. -/
noncomputable def heckeTGamma0ModularForm (N : ℕ) [NeZero N] (k : ℤ) (ℓ : ℕ) :
    Module.End ℂ (ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  HeckeRing.GL2.heckeSlashGamma0ModularFormEnd k
    (HeckeRing.GL2.diagCosetGamma0 N ![1, ℓ] fun _ ↦ Nat.coprime_one_left N)

/-- Defining equation for `heckeTGamma0ModularForm`. -/
theorem heckeTGamma0ModularForm_def (N : ℕ) [NeZero N] (k : ℤ) (ℓ : ℕ) :
    heckeTGamma0ModularForm N k ℓ =
      HeckeRing.GL2.heckeSlashGamma0ModularFormEnd k
        (HeckeRing.GL2.diagCosetGamma0 N ![1, ℓ] fun _ ↦ Nat.coprime_one_left N) := by rfl

/-- Underlying function of `heckeTGamma0ModularForm`. -/
@[simp]
theorem coe_heckeTGamma0ModularForm (N : ℕ) [NeZero N] (k : ℤ) (ℓ : ℕ)
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    (⇑(heckeTGamma0ModularForm N k ℓ f) : ℍ → ℂ) =
      HeckeRing.GL2.heckeSlashSum k
        (HeckeRing.GL2.diagCosetGamma0 N ![1, ℓ] fun _ ↦ Nat.coprime_one_left N) f :=
  HeckeRing.GL2.coe_heckeSlashGamma0ModularFormEnd k _ f

/-- The diagonal Hecke operator `T_ℓ` on `S_k(Γ₀(N))` attached to the double coset
`Γ₀(N) · diag(1, ℓ) · Γ₀(N)`. -/
noncomputable def heckeTGamma0CuspForm (N : ℕ) [NeZero N] (k : ℤ) (ℓ : ℕ) :
    Module.End ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  HeckeRing.GL2.heckeSlashGamma0CuspFormEnd k
    (HeckeRing.GL2.diagCosetGamma0 N ![1, ℓ] fun _ ↦ Nat.coprime_one_left N)

/-- Defining equation for `heckeTGamma0CuspForm`. -/
theorem heckeTGamma0CuspForm_def (N : ℕ) [NeZero N] (k : ℤ) (ℓ : ℕ) :
    heckeTGamma0CuspForm N k ℓ =
      HeckeRing.GL2.heckeSlashGamma0CuspFormEnd k
        (HeckeRing.GL2.diagCosetGamma0 N ![1, ℓ] fun _ ↦ Nat.coprime_one_left N) := by rfl

/-- Underlying function of `heckeTGamma0CuspForm`. -/
@[simp]
theorem coe_heckeTGamma0CuspForm (N : ℕ) [NeZero N] (k : ℤ) (ℓ : ℕ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    (⇑(heckeTGamma0CuspForm N k ℓ f) : ℍ → ℂ) =
      HeckeRing.GL2.heckeSlashSum k
        (HeckeRing.GL2.diagCosetGamma0 N ![1, ℓ] fun _ ↦ Nat.coprime_one_left N) f :=
  HeckeRing.GL2.coe_heckeSlashGamma0CuspFormEnd k _ f

/-- Compatibility of `heckeTGamma0ModularForm` and `heckeTGamma0CuspForm` under `S_k ↪ M_k`. -/
theorem heckeTGamma0ModularForm_coe_cuspForm (N : ℕ) [NeZero N] (k : ℤ) (ℓ : ℕ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    heckeTGamma0ModularForm N k ℓ (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) =
      (heckeTGamma0CuspForm N k ℓ f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) := by
  ext τ
  simp [coe_heckeTGamma0ModularForm, coe_heckeTGamma0CuspForm]

private lemma slash_mapGL_rat_eq_of_mem {G : Subgroup SL(2, ℤ)} {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F (G.map (mapGL ℝ)) k]
    (f : F) {γ : SL(2, ℤ)} (hγ : γ ∈ G) :
    (⇑f : ℍ → ℂ) ∣[k] mapGL ℚ γ = ⇑f := by
  have hmap : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (mapGL ℚ γ) = mapGL ℝ γ := by
    ext i j
    simp [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
  change (⇑f : ℍ → ℂ) ∣[k] Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (mapGL ℚ γ) = ⇑f
  rw [hmap]
  exact SlashInvariantFormClass.slash_action_eq f (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)

private lemma doubleCoset_out_diagCosetGamma0_eq_iUnion_rightCosets_of_prime
    {N ℓ : ℕ} {σ : SL(2, ℤ)} (hℓ : ℓ.Prime) (hσ10 : σ 1 0 = (N : ℤ)) (hσ11 : σ 1 1 = (ℓ : ℤ)) :
    DoubleCoset.doubleCoset
      ((HeckeRing.GL2.diagCosetGamma0 N ![1, ℓ] fun _ ↦ Nat.coprime_one_left N).out : GL (Fin 2) ℚ)
      ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) =
      ⋃ i : Option (Fin ℓ), MulOpposite.op (HeckeRing.GL2.primeRep σ ℓ i) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  let D := HeckeRing.GL2.diagCosetGamma0 N ![1, ℓ] fun _ ↦ Nat.coprime_one_left N
  have hout : DoubleCoset.doubleCoset (D.out : GL (Fin 2) ℚ)
      ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) =
      DoubleCoset.doubleCoset (HeckeRing.GLn.natDiagGL 2 ![1, ℓ])
        ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
    rw [← HeckeCoset.toSet_mk (H₁ := (Gamma0 N).map (mapGL ℚ))
      (H₂ := (Gamma0 N).map (mapGL ℚ)) D.out]
    have hmk : HeckeCoset.mk ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) D.out = D :=
      Quotient.out_eq D
    rw [hmk]
    exact HeckeRing.GL2.diagCosetGamma0_toSet N ![1, ℓ] (fun _ ↦ Nat.coprime_one_left N)
  rw [hout]
  exact HeckeRing.GL2.doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_prime hℓ hσ10 hσ11

/-- Prime coset expansion of `heckeTGamma0ModularForm` at a prime `ℓ ∤ N`. -/
theorem coe_heckeTGamma0ModularForm_of_prime {N ℓ : ℕ} [NeZero N] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ N) (k : ℤ) (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    (⇑(heckeTGamma0ModularForm N k ℓ f) : ℍ → ℂ) =
      HeckeRing.GL2.heckeSlashUpperTri k ℓ ⇑f + ⇑f ∣[k] HeckeRing.GL2.scaleRep ℓ := by
  let σ := gamma0Twist N ℓ hcop
  rw [coe_heckeTGamma0ModularForm,
    HeckeRing.GL2.heckeSlashSum_coe_eq_sum_of_rightCosets k _
      (HeckeRing.GL2.primeRep σ ℓ)
      (doubleCoset_out_diagCosetGamma0_eq_iUnion_rightCosets_of_prime hℓ
        (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop))
      (HeckeRing.GL2.op_primeRep_smul_injective (G := Gamma0 N) hℓ.one_lt) f,
    Fintype.sum_option, HeckeRing.GL2.heckeSlashUpperTri_def]
  simp only [HeckeRing.GL2.primeRep_some, HeckeRing.GL2.primeRep_none]
  rw [SlashAction.slash_mul, slash_mapGL_rat_eq_of_mem f (gamma0Twist_mem_Gamma0 hcop), add_comm]

/-- Prime coset expansion of `heckeTGamma0CuspForm` at a prime `ℓ ∤ N`. -/
theorem coe_heckeTGamma0CuspForm_of_prime {N ℓ : ℕ} [NeZero N] (hℓ : ℓ.Prime)
    (hcop : Nat.Coprime ℓ N) (k : ℤ) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    (⇑(heckeTGamma0CuspForm N k ℓ f) : ℍ → ℂ) =
      HeckeRing.GL2.heckeSlashUpperTri k ℓ ⇑f + ⇑f ∣[k] HeckeRing.GL2.scaleRep ℓ := by
  have h := coe_heckeTGamma0ModularForm_of_prime hℓ hcop k
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k)
  rw [heckeTGamma0ModularForm_coe_cuspForm] at h
  exact h

private noncomputable def stdPrimeRep (ℓ : ℕ) : Option (Fin ℓ) → GL (Fin 2) ℚ
  | some b => HeckeRing.GL2.upperTriRep ℓ b
  | none => HeckeRing.GL2.scaleRep ℓ

private lemma stdPrimeRep_apply_one_zero (ℓ : ℕ) (i : Option (Fin ℓ)) :
    (stdPrimeRep ℓ i : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by
  cases i with
  | some b => exact HeckeRing.GL2.upperTriRep_apply_one_zero ℓ b
  | none => exact HeckeRing.GL2.scaleRep_apply_one_zero ℓ

private lemma stdPrimeRep_entry_int (ℓ : ℕ) (hℓ : 0 < ℓ) (i : Option (Fin ℓ)) :
    ∃ a d : ℕ, (stdPrimeRep ℓ i : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = (a : ℚ) ∧
      (stdPrimeRep ℓ i : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = (d : ℚ) ∧
      (a = 1 ∧ d = ℓ ∨ a = ℓ ∧ d = 1) := by
  cases i with
  | some b =>
    refine ⟨1, ℓ, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · simp [stdPrimeRep, HeckeRing.GL2.coe_upperTriRep]
    · simp [stdPrimeRep, HeckeRing.GL2.coe_upperTriRep]
  | none =>
    refine ⟨ℓ, 1, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · simp [stdPrimeRep, HeckeRing.GL2.coe_scaleRep ℓ hℓ]
    · simp [stdPrimeRep, HeckeRing.GL2.coe_scaleRep ℓ hℓ]

private lemma eq_of_stdPrimeRep_eq_mapGL_mul {ℓ : ℕ} (hℓ : ℓ.Prime) {δ : SL(2, ℤ)}
    {i₁ i₂ : Option (Fin ℓ)} (h : stdPrimeRep ℓ i₁ = mapGL ℚ δ * stdPrimeRep ℓ i₂) :
    i₁ = i₂ := by
  have hm : (stdPrimeRep ℓ i₁ : Matrix (Fin 2) (Fin 2) ℚ) =
      (mapGL ℚ δ : Matrix (Fin 2) (Fin 2) ℚ) * (stdPrimeRep ℓ i₂ : Matrix (Fin 2) (Fin 2) ℚ) := by
    simpa [Units.val_mul] using congrArg Units.val h
  cases i₁ with
  | none =>
    cases i₂ with
    | none => rfl
    | some b₂ =>
      have h10 := congrFun (congrFun hm 1) 0
      have h11 := congrFun (congrFun hm 1) 1
      simp only [stdPrimeRep, HeckeRing.GL2.coe_scaleRep ℓ hℓ.pos,
        HeckeRing.GL2.coe_upperTriRep, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.map_apply, eq_intCast] at h10 h11
      have hδ10 : (δ 1 0 : ℤ) = 0 := by exact_mod_cast (by linarith : ((δ 1 0 : ℤ) : ℚ) = 0)
      have hδ11 : (1 : ℤ) = (δ 1 1 : ℤ) * (ℓ : ℤ) := by
        have : (1 : ℚ) = ((δ 1 1 : ℤ) : ℚ) * (ℓ : ℚ) := by
          rw [hδ10] at h11
          simpa using h11
        exact_mod_cast this
      have hdvd : (ℓ : ℤ) ∣ 1 := ⟨δ 1 1, by linarith⟩
      exact absurd (Int.natCast_dvd_natCast.mp hdvd) hℓ.not_dvd_one
  | some b₁ =>
    cases i₂ with
    | none =>
      have h00 := congrFun (congrFun hm 0) 0
      simp only [stdPrimeRep, HeckeRing.GL2.coe_scaleRep ℓ hℓ.pos,
        HeckeRing.GL2.coe_upperTriRep, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.map_apply, eq_intCast] at h00
      have hq : (1 : ℚ) = ((δ 0 0 : ℤ) : ℚ) * (ℓ : ℚ) := by linarith
      have hδ00 : (1 : ℤ) = (δ 0 0 : ℤ) * (ℓ : ℤ) := by exact_mod_cast hq
      have hdvd : (ℓ : ℤ) ∣ 1 := ⟨δ 0 0, by linarith⟩
      exact absurd (Int.natCast_dvd_natCast.mp hdvd) hℓ.not_dvd_one
    | some b₂ =>
      have h00 := congrFun (congrFun hm 0) 0
      have h01 := congrFun (congrFun hm 0) 1
      simp only [stdPrimeRep, HeckeRing.GL2.coe_upperTriRep, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.map_apply, eq_intCast] at h00 h01
      have hδ00 : (δ 0 0 : ℤ) = 1 := by exact_mod_cast (by linarith : ((δ 0 0 : ℤ) : ℚ) = 1)
      have hsub : ((b₁ : ℕ) : ℤ) - ((b₂ : ℕ) : ℤ) = (δ 0 1 : ℤ) * (ℓ : ℤ) := by
        have hq : ((b₁ : ℕ) : ℚ) = ((δ 0 0 : ℤ) : ℚ) * ((b₂ : ℕ) : ℚ) +
            ((δ 0 1 : ℤ) : ℚ) * (ℓ : ℚ) := by simpa using h01
        rw [hδ00] at hq
        have hq' : ((b₁ : ℕ) : ℚ) - ((b₂ : ℕ) : ℚ) = ((δ 0 1 : ℤ) : ℚ) * (ℓ : ℚ) := by
          norm_num at hq
          linarith
        exact_mod_cast hq'
      have hdvd : (ℓ : ℤ) ∣ ((b₁ : ℕ) : ℤ) - ((b₂ : ℕ) : ℤ) := ⟨δ 0 1, by linarith⟩
      have hmod : (b₁ : ℕ) ≡ (b₂ : ℕ) [MOD ℓ] := by
        rw [← Int.natCast_modEq_iff]
        exact (Int.modEq_iff_dvd.mpr hdvd).symm
      congr 1
      apply Fin.ext
      rw [Nat.ModEq, Nat.mod_eq_of_lt b₁.2, Nat.mod_eq_of_lt b₂.2] at hmod
      exact hmod

private lemma exists_mem_Gamma0_stdPrimeRep_mul {N ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ N)
    (i : Option (Fin ℓ)) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N) :
    ∃ (δ : SL(2, ℤ)) (i' : Option (Fin ℓ)), δ ∈ Gamma0 N ∧
      stdPrimeRep ℓ i * mapGL ℚ g = mapGL ℚ δ * stdPrimeRep ℓ i' := by
  let σ := gamma0Twist N ℓ hcop
  have hσ : σ ∈ Gamma0 N := gamma0Twist_mem_Gamma0 hcop
  have hcover := HeckeRing.GL2.doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_prime
    hℓ (gamma0Twist_apply_one_zero hcop) (gamma0Twist_apply_one_one hcop)
  have hmem_dc : stdPrimeRep ℓ i ∈ DoubleCoset.doubleCoset (HeckeRing.GLn.natDiagGL 2 ![1, ℓ])
      ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
    rw [hcover, Set.mem_iUnion]
    cases i with
    | some b =>
      refine ⟨some b, 1, Subgroup.one_mem _, ?_⟩
      simp [stdPrimeRep, HeckeRing.GL2.primeRep_some]
    | none =>
      refine ⟨none, mapGL ℚ σ⁻¹, Subgroup.mem_map_of_mem _ (Subgroup.inv_mem _ hσ), ?_⟩
      simp [stdPrimeRep, HeckeRing.GL2.primeRep_none, ← mul_assoc, σ]
  have hmul_dc : stdPrimeRep ℓ i * mapGL ℚ g ∈
      DoubleCoset.doubleCoset (HeckeRing.GLn.natDiagGL 2 ![1, ℓ])
        ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
    rcases hmem_dc with ⟨h₁, hh₁, h₂, hh₂, hEq⟩
    refine ⟨h₁, hh₁, h₂ * mapGL ℚ g, Subgroup.mul_mem _ hh₂ (Subgroup.mem_map_of_mem _ hg), ?_⟩
    dsimp only at hEq ⊢
    rw [← mul_assoc, hEq]
  rw [hcover, Set.mem_iUnion] at hmul_dc
  rcases hmul_dc with ⟨i', x, hx, hEq⟩
  rcases Subgroup.mem_map.mp hx with ⟨δ₀, hδ₀, rfl⟩
  have hEq' : stdPrimeRep ℓ i * mapGL ℚ g = mapGL ℚ δ₀ * HeckeRing.GL2.primeRep σ ℓ i' := by
    simpa using hEq.symm
  cases i' with
  | some b' =>
    exact ⟨δ₀, some b', hδ₀, by simpa [stdPrimeRep, HeckeRing.GL2.primeRep_some] using hEq'⟩
  | none =>
    refine ⟨δ₀ * σ, none, Subgroup.mul_mem _ hδ₀ hσ, ?_⟩
    simpa [stdPrimeRep, HeckeRing.GL2.primeRep_none, map_mul, mul_assoc] using hEq'

/-- Commutation of `modularTrace` from `Γ₀(M)` to `Γ₀(N)` with the prime Hecke operator `T_ℓ`
for `N ∣ M` and `ℓ ∤ M`. -/
theorem modularTrace_heckeTGamma0_comm {M N ℓ : ℕ} [NeZero M] [NeZero N]
    (hNM : N ∣ M) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ M) (k : ℤ)
    (f : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) :
    modularTrace (Γ := Gamma0 M) (Γ' := Gamma0 N) k (heckeTGamma0ModularForm M k ℓ f) =
      heckeTGamma0ModularForm N k ℓ (modularTrace (Γ := Gamma0 M) (Γ' := Gamma0 N) k f) := by
  have hcopN : Nat.Coprime ℓ N := hcop.coprime_dvd_right hNM
  have : Finite (Gamma0 N ⧸ (Gamma0 M).subgroupOf (Gamma0 N)) :=
    Finite.of_equiv _ quotientMapGLEquiv
  let : Fintype (Gamma0 N ⧸ (Gamma0 M).subgroupOf (Gamma0 N)) := Fintype.ofFinite _
  let ι := Gamma0 N ⧸ (Gamma0 M).subgroupOf (Gamma0 N)
  let γ : ι → Gamma0 N := fun q ↦ q.out⁻¹
  have hγ : Function.Bijective fun q : ι ↦
      (QuotientGroup.mk (γ q)⁻¹ : Gamma0 N ⧸ (Gamma0 M).subgroupOf (Gamma0 N)) := by
    have heq : (fun q : ι ↦
        (QuotientGroup.mk (γ q)⁻¹ : Gamma0 N ⧸ (Gamma0 M).subgroupOf (Gamma0 N))) = id := by
      funext q
      simp [γ]
    rw [heq]
    exact Function.bijective_id
  -- For each `(i, q) : Option (Fin ℓ) × ι`, decompose `stdPrimeRep ℓ i * γ q` as
  -- `δ * γ q' * stdPrimeRep ℓ i'` with `δ ∈ Gamma0 M`.
  have hdecomp : ∀ x : Option (Fin ℓ) × ι,
      ∃ (y : Option (Fin ℓ) × ι) (δ : SL(2, ℤ)), δ ∈ Gamma0 M ∧
        stdPrimeRep ℓ x.1 * mapGL ℚ (γ x.2 : SL(2, ℤ)) =
          mapGL ℚ δ * (mapGL ℚ (γ y.2 : SL(2, ℤ)) * stdPrimeRep ℓ y.1) := by
    intro ⟨i, q⟩
    obtain ⟨δN, i', hδN, hmul⟩ := exists_mem_Gamma0_stdPrimeRep_mul hℓ hcopN i (γ q).2
    let q' : ι := QuotientGroup.mk (⟨δN, hδN⟩ : Gamma0 N)⁻¹
    have hmem : δN * (γ q' : SL(2, ℤ))⁻¹ ∈ Gamma0 M := by
      have hrel : (QuotientGroup.mk (⟨δN, hδN⟩ : Gamma0 N)⁻¹ : ι) = QuotientGroup.mk (γ q')⁻¹ := by
        simp [γ, q']
      have hsub := (QuotientGroup.eq (s := (Gamma0 M).subgroupOf (Gamma0 N))).mp hrel
      rw [Subgroup.mem_subgroupOf] at hsub
      simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hsub
    refine ⟨(i', q'), δN * (γ q' : SL(2, ℤ))⁻¹, hmem, ?_⟩
    rw [hmul, map_mul, map_inv, mul_assoc, ← mul_assoc (mapGL ℚ (γ q' : SL(2, ℤ)))⁻¹,
      inv_mul_cancel, one_mul]
  choose Φ δ hδ hΦ using hdecomp
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ hEq
    have h1 := hΦ x₁
    have h2 := hΦ x₂
    rw [hEq] at h1
    let u : SL(2, ℤ) := (γ x₁.2 : SL(2, ℤ)) * (γ x₂.2 : SL(2, ℤ))⁻¹
    let d : SL(2, ℤ) := δ x₁ * (δ x₂)⁻¹
    have hrel : stdPrimeRep ℓ x₁.1 * mapGL ℚ u = mapGL ℚ d * stdPrimeRep ℓ x₂.1 := by
      have hc : stdPrimeRep ℓ x₁.1 * mapGL ℚ (γ x₁.2 : SL(2, ℤ)) *
          (stdPrimeRep ℓ x₂.1 * mapGL ℚ (γ x₂.2 : SL(2, ℤ)))⁻¹ = mapGL ℚ d := by
        rw [h1, h2, _root_.mul_inv_rev, mul_assoc, ← mul_assoc (mapGL ℚ (γ (Φ x₂).2 : SL(2, ℤ)) *
          stdPrimeRep ℓ (Φ x₂).1), mul_inv_cancel, one_mul, ← map_inv, ← map_mul]
      calc stdPrimeRep ℓ x₁.1 * mapGL ℚ u
          = (stdPrimeRep ℓ x₁.1 * mapGL ℚ (γ x₁.2 : SL(2, ℤ)) *
              (stdPrimeRep ℓ x₂.1 * mapGL ℚ (γ x₂.2 : SL(2, ℤ)))⁻¹) * stdPrimeRep ℓ x₂.1 := by
            simp [u, map_mul, map_inv, mul_assoc]
        _ = mapGL ℚ d * stdPrimeRep ℓ x₂.1 := by rw [hc]
    have hd : d ∈ Gamma0 M := Subgroup.mul_mem _ (hδ x₁) (Subgroup.inv_mem _ (hδ x₂))
    have hu : u ∈ Gamma0 M := by
      have hmat : (stdPrimeRep ℓ x₁.1 : Matrix (Fin 2) (Fin 2) ℚ) *
          (mapGL ℚ u : Matrix (Fin 2) (Fin 2) ℚ) =
          (mapGL ℚ d : Matrix (Fin 2) (Fin 2) ℚ) *
          (stdPrimeRep ℓ x₂.1 : Matrix (Fin 2) (Fin 2) ℚ) := by
        simpa only [Units.val_mul] using congrArg Units.val hrel
      have hm := congrFun (congrFun hmat 1) 0
      obtain ⟨a₁, d₁, _, hd₁, had₁⟩ := stdPrimeRep_entry_int ℓ hℓ.pos x₁.1
      obtain ⟨a₂, d₂, ha₂, _, _⟩ := stdPrimeRep_entry_int ℓ hℓ.pos x₂.1
      have h10_1 := stdPrimeRep_apply_one_zero ℓ x₁.1
      have h10_2 := stdPrimeRep_apply_one_zero ℓ x₂.1
      have hq : (d₁ : ℚ) * ((u 1 0 : ℤ) : ℚ) = ((d 1 0 : ℤ) : ℚ) * (a₂ : ℚ) := by
        simpa only [Matrix.mul_apply, Fin.sum_univ_two, h10_1, h10_2, hd₁, ha₂,
          mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
          Matrix.map_apply, eq_intCast, zero_mul, mul_zero, zero_add, add_zero] using hm
      have hz : (d₁ : ℤ) * u 1 0 = d 1 0 * (a₂ : ℤ) := by exact_mod_cast hq
      have hMd : (M : ℤ) ∣ d 1 0 := mem_Gamma0_iff_dvd.mp hd
      have hMmul : (M : ℤ) ∣ (d₁ : ℤ) * u 1 0 := by
        rw [hz]
        exact dvd_mul_of_dvd_left hMd _
      have hcop_d1 : IsCoprime (M : ℤ) (d₁ : ℤ) := by
        rcases had₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact (Int.isCoprime_iff_nat_coprime.mpr hcop.symm)
        · exact isCoprime_one_right
      exact mem_Gamma0_iff_dvd.mpr (hcop_d1.dvd_of_dvd_mul_left hMmul)
    have hq_eq : x₁.2 = x₂.2 := by
      apply hγ.1
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa [u, Subgroup.coe_mul, Subgroup.coe_inv] using hu
    have hi_eq : x₁.1 = x₂.1 := by
      have hu1 : u = 1 := by simp [u, hq_eq]
      rw [hu1, map_one, mul_one] at hrel
      exact eq_of_stdPrimeRep_eq_mapGL_mul hℓ hrel
    exact Prod.ext hi_eq hq_eq
  have hΦ_bij : Function.Bijective Φ := Finite.injective_iff_bijective.mp hΦ_inj
  -- Compare underlying functions by reindexing along `Φ`.
  ext τ
  have hlhs := coe_modularTrace_eq_sum_rightCosets γ hγ k (heckeTGamma0ModularForm M k ℓ f)
  have hT_M := coe_heckeTGamma0ModularForm_of_prime hℓ hcop k f
  have hT_N := coe_heckeTGamma0ModularForm_of_prime hℓ hcopN k
    (modularTrace (Γ := Gamma0 M) (Γ' := Gamma0 N) k f)
  have htr := coe_modularTrace_eq_sum_rightCosets γ hγ k f
  have hfun : (⇑(modularTrace (Γ := Gamma0 M) (Γ' := Gamma0 N) k
      (heckeTGamma0ModularForm M k ℓ f)) : ℍ → ℂ) =
      ⇑(heckeTGamma0ModularForm N k ℓ (modularTrace (Γ := Gamma0 M) (Γ' := Gamma0 N) k f)) := by
    rw [hlhs, hT_M, hT_N, htr, HeckeRing.GL2.heckeSlashUpperTri_def,
      HeckeRing.GL2.heckeSlashUpperTri_def]
    have hsum_std : ∀ g : ℍ → ℂ,
        (∑ b : Fin ℓ, g ∣[k] HeckeRing.GL2.upperTriRep ℓ b) + g ∣[k] HeckeRing.GL2.scaleRep ℓ =
          ∑ i : Option (Fin ℓ), g ∣[k] stdPrimeRep ℓ i := by
      intro g
      rw [Fintype.sum_option, add_comm]
      rfl
    rw [hsum_std, hsum_std]
    have hSL_rat : ∀ (g : ℍ → ℂ) (s : SL(2, ℤ)), g ∣[k] s = g ∣[k] mapGL ℚ s := by
      intro g s
      have hmap : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (mapGL ℚ s) = mapGL ℝ s := by
        ext i j
        simp [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
      change g ∣[k] mapGL ℝ s = g ∣[k] Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (mapGL ℚ s)
      rw [hmap]
    simp_rw [SlashAction.sum_slash, hSL_rat, ← SlashAction.slash_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    conv_rhs => rw [← (Equiv.ofBijective Φ hΦ_bij).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Equiv.ofBijective_apply, hΦ x, SlashAction.slash_mul, slash_mapGL_rat_eq_of_mem f (hδ x)]
  exact congrFun hfun τ

/-- Commutation of `cuspTrace` from `Γ₀(M)` to `Γ₀(N)` with the prime Hecke operator `T_ℓ`
for `N ∣ M` and `ℓ ∤ M`. -/
theorem cuspTrace_heckeTGamma0_comm {M N ℓ : ℕ} [NeZero M] [NeZero N]
    (hNM : N ∣ M) (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ M) (k : ℤ)
    (f : CuspForm ((Gamma0 M).map (mapGL ℝ)) k) :
    cuspTrace (Γ := Gamma0 M) (Γ' := Gamma0 N) k (heckeTGamma0CuspForm M k ℓ f) =
      heckeTGamma0CuspForm N k ℓ (cuspTrace (Γ := Gamma0 M) (Γ' := Gamma0 N) k f) := by
  ext τ
  have h := congrFun (congrArg DFunLike.coe
    (modularTrace_heckeTGamma0_comm hNM hℓ hcop k (f : ModularForm ((Gamma0 M).map (mapGL ℝ)) k))) τ
  rw [heckeTGamma0ModularForm_coe_cuspForm, modularTrace_coe_cuspForm, modularTrace_coe_cuspForm,
    heckeTGamma0ModularForm_coe_cuspForm] at h
  exact h

/-! ### Section 4: Explicit `Γ₀(N * p) → Γ₀(N)` Atkin--Lehner coset trace formula -/

private def alCosetTwist (N p : ℕ) (hcop : Nat.Coprime p N) : SL(2, ℤ) :=
  ⟨!![Nat.gcdA p N, 1; -(N : ℤ) * Nat.gcdB p N, (p : ℤ)], by
    rw [Matrix.det_fin_two_of]
    have hbez := Nat.gcd_eq_gcd_ab p N
    rw [hcop.gcd_eq_one] at hbez
    push_cast at hbez
    linarith⟩

private lemma alCosetTwist_mem_Gamma0 (N p : ℕ) (hcop : Nat.Coprime p N) :
    alCosetTwist N p hcop ∈ Gamma0 N := by
  rw [mem_Gamma0_iff_dvd]
  exact ⟨-Nat.gcdB p N, by simp [alCosetTwist, neg_mul]⟩

private lemma alCosetTwist_not_dvd_one_zero {N p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p N) :
    ¬ ((p : ℤ) ∣ alCosetTwist N p hcop 1 0) := by
  intro hdvd
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one (alCosetTwist N p hcop)
  have h11 : alCosetTwist N p hcop 1 1 = (p : ℤ) := rfl
  rw [h11] at hdet
  have h1 : (p : ℤ) ∣ 1 := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd _)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)

private def alCosetMatrix (N p : ℕ) (hcop : Nat.Coprime p N) : Matrix (Fin 2) (Fin 2) ℤ :=
  (alCosetTwist N p hcop : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1]

private lemma isAtkinLehnerMatrix_alCosetMatrix (N p : ℕ) (hcop : Nat.Coprime p N) :
    IsAtkinLehnerMatrix (N * p) p (alCosetMatrix N p hcop) where
  dvd_apply_zero_zero := by
    refine ⟨Nat.gcdA p N, ?_⟩
    simp [alCosetMatrix, alCosetTwist, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  dvd_apply_one_zero := by
    refine ⟨-Nat.gcdB p N, ?_⟩
    simp only [alCosetMatrix, alCosetTwist, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, Nat.cast_mul]
    ring
  dvd_apply_one_one := by
    refine ⟨1, ?_⟩
    simp [alCosetMatrix, alCosetTwist, Matrix.mul_apply, Fin.sum_univ_two]
  det_eq := by
    simp [alCosetMatrix, Matrix.det_mul, Matrix.det_fin_two_of]

private def gamma0MulPrimeRep (N p : ℕ) (hcop : Nat.Coprime p N) :
    Option (Fin p) → Gamma0 N
  | none => 1
  | some b =>
    ⟨alCosetTwist N p hcop * ModularGroup.T ^ (b : ℤ),
      Subgroup.mul_mem _ (alCosetTwist_mem_Gamma0 N p hcop)
        (Gamma1_in_Gamma0 N (T_zpow_mem_Gamma1 N _))⟩

private lemma gamma0MulPrimeRep_bijective {N p : ℕ} [NeZero N] (hp : p.Prime)
    (hcop : Nat.Coprime p N) :
    Function.Bijective fun i : Option (Fin p) ↦
      (QuotientGroup.mk (gamma0MulPrimeRep N p hcop i)⁻¹ :
        Gamma0 N ⧸ (Gamma0 (N * p)).subgroupOf (Gamma0 N)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (Gamma0 N ⧸ (Gamma0 (N * p)).subgroupOf (Gamma0 N)) :=
    Finite.of_equiv _ quotientMapGLEquiv
  let : Fintype (Gamma0 N ⧸ (Gamma0 (N * p)).subgroupOf (Gamma0 N)) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card]
  have hcard : Fintype.card (Option (Fin p)) =
      Fintype.card (Gamma0 N ⧸ (Gamma0 (N * p)).subgroupOf (Gamma0 N)) := by
    rw [Fintype.card_option, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    change p + 1 = (Gamma0 (N * p)).relIndex (Gamma0 N)
    rw [Gamma0_mul_eq_inf_of_coprime hcop.symm, inf_comm, Subgroup.inf_relIndex_right,
      Gamma0_relIndex_Gamma0_of_coprime hcop, Gamma0_prime_index p hp]
  refine ⟨?_, hcard⟩
  intro i j hij
  have hmem : ((gamma0MulPrimeRep N p hcop i : SL(2, ℤ)) *
      (gamma0MulPrimeRep N p hcop j : SL(2, ℤ))⁻¹) ∈ Gamma0 (N * p) := by
    have hsub := (QuotientGroup.eq (s := (Gamma0 (N * p)).subgroupOf (Gamma0 N))).mp hij
    rw [Subgroup.mem_subgroupOf] at hsub
    simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hsub
  have hdvd : (p : ℤ) ∣ ((gamma0MulPrimeRep N p hcop i : SL(2, ℤ)) *
      (gamma0MulPrimeRep N p hcop j : SL(2, ℤ))⁻¹) 1 0 :=
    dvd_trans ⟨(N : ℤ), by push_cast; ring⟩ (mem_Gamma0_iff_dvd.mp hmem)
  have hnot := alCosetTwist_not_dvd_one_zero hp hcop
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      have h10 : (((gamma0MulPrimeRep N p hcop none : SL(2, ℤ)) *
          (gamma0MulPrimeRep N p hcop (some b) : SL(2, ℤ))⁻¹) 1 0 : ℤ) =
          -(alCosetTwist N p hcop 1 0) := by
        change (((1 : SL(2, ℤ)) * (alCosetTwist N p hcop * ModularGroup.T ^ (b : ℤ))⁻¹) 1 0 : ℤ) =
          -(alCosetTwist N p hcop 1 0)
        rw [one_mul, _root_.mul_inv_rev, ← _root_.zpow_neg]
        rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
          Matrix.SpecialLinearGroup.SL2_inv_expl]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h10] at hdvd
      exact absurd (dvd_neg.mp hdvd) hnot
  | some b₁ =>
    cases j with
    | none =>
      have h10 : (((gamma0MulPrimeRep N p hcop (some b₁) : SL(2, ℤ)) *
          (gamma0MulPrimeRep N p hcop none : SL(2, ℤ))⁻¹) 1 0 : ℤ) =
          alCosetTwist N p hcop 1 0 := by
        change ((alCosetTwist N p hcop * ModularGroup.T ^ (b₁ : ℤ) * (1 : SL(2, ℤ))⁻¹) 1 0 : ℤ) =
          alCosetTwist N p hcop 1 0
        rw [inv_one, mul_one, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h10] at hdvd
      exact absurd hdvd hnot
    | some b₂ =>
      have h10 : (((gamma0MulPrimeRep N p hcop (some b₁) : SL(2, ℤ)) *
          (gamma0MulPrimeRep N p hcop (some b₂) : SL(2, ℤ))⁻¹) 1 0 : ℤ) =
          -(((b₁ : ℕ) : ℤ) - ((b₂ : ℕ) : ℤ)) * (alCosetTwist N p hcop 1 0) ^ 2 := by
        change ((alCosetTwist N p hcop * ModularGroup.T ^ (b₁ : ℤ) *
          (alCosetTwist N p hcop * ModularGroup.T ^ (b₂ : ℤ))⁻¹) 1 0 : ℤ) = _
        have hmul : alCosetTwist N p hcop * ModularGroup.T ^ (b₁ : ℤ) *
            (alCosetTwist N p hcop * ModularGroup.T ^ (b₂ : ℤ))⁻¹ =
            alCosetTwist N p hcop * ModularGroup.T ^ ((b₁ : ℤ) - (b₂ : ℤ)) *
              (alCosetTwist N p hcop)⁻¹ := by
          rw [_root_.mul_inv_rev, _root_.zpow_sub]
          group
        rw [hmul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.SL2_inv_expl]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h10] at hdvd
      have hdiv : (p : ℤ) ∣ (((b₁ : ℕ) : ℤ) -
        ((b₂ : ℕ) : ℤ)) * (alCosetTwist N p hcop 1 0) ^ 2 := by
        rw [neg_mul] at hdvd
        exact dvd_neg.mp hdvd
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hsub_dvd : (p : ℤ) ∣ ((b₁ : ℕ) : ℤ) - ((b₂ : ℕ) : ℤ) := by
        rcases hp_int.dvd_or_dvd hdiv with h | h
        · exact h
        · exact absurd (hp_int.dvd_of_dvd_pow h) hnot
      have hmod : (b₁ : ℕ) ≡ (b₂ : ℕ) [MOD p] := by
        rw [← Int.natCast_modEq_iff]
        exact (Int.modEq_iff_dvd.mpr hsub_dvd).symm
      congr 1
      apply Fin.ext
      rw [Nat.ModEq, Nat.mod_eq_of_lt b₁.2, Nat.mod_eq_of_lt b₂.2] at hmod
      exact hmod

private lemma atkinLehnerGL_mul_upperTriRep_eq_scalar_mul {N p : ℕ} (hp : 0 < p)
    (hcop : Nat.Coprime p N) (b : Fin p) :
    atkinLehnerGL hp (isAtkinLehnerMatrix_alCosetMatrix N p hcop) *
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (HeckeRing.GL2.upperTriRep p b) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : ℝ) (by positivity)) *
        mapGL ℝ (alCosetTwist N p hcop * ModularGroup.T ^ (b : ℤ)) := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, coe_atkinLehnerGL, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Units.val_mk0, mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, alCosetMatrix,
    Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply, HeckeRing.GL2.coe_upperTriRep,
    Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [alCosetTwist] <;> ring

/-- Explicit trace formula from `Γ₀(N * p)` to `Γ₀(N)` for a prime `p ∤ N`:
`Tr(f) = f + p^(2 - k) • U_p(W_p f)`. -/
theorem coe_modularTrace_Gamma0_mul_prime {N p : ℕ} [NeZero N] [NeZero p]
    (hp_prime : p.Prime) (hp : TauCeti.Nat.IsExactDivisor p (N * p)) (k : ℤ)
    (f : ModularForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) :
    (⇑(modularTrace (Γ := Gamma0 (N * p)) (Γ' := Gamma0 N) k f) : ℍ → ℂ) =
      ⇑f + (p : ℂ) ^ (2 - k) •
        HeckeRing.GL2.heckeSlashUpperTri k p ⇑(hp.atkinLehnerOperator k f) := by
  have hcop : Nat.Coprime p N := by
    have h := hp.coprime
    rwa [Nat.mul_div_left N hp_prime.pos] at h
  rw [coe_modularTrace_eq_sum_rightCosets (gamma0MulPrimeRep N p hcop)
      (gamma0MulPrimeRep_bijective hp_prime hcop) k f,
    Fintype.sum_option]
  have hnone : (⇑f : ℍ → ℂ) ∣[k] (gamma0MulPrimeRep N p hcop none : SL(2, ℤ)) = ⇑f := by
    simp [gamma0MulPrimeRep]
  rw [hnone]
  congr 1
  have hW : hp.atkinLehnerOperator k f =
      TauCeti.atkinLehnerOperator hp.pos hp.dvd (isAtkinLehnerMatrix_alCosetMatrix N p hcop) k f :=
    hp.atkinLehnerOperator_eq (isAtkinLehnerMatrix_alCosetMatrix N p hcop) f
  rw [hW, HeckeRing.GL2.heckeSlashUpperTri_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [TauCeti.coe_atkinLehnerOperator]
  change (⇑f : ℍ → ℂ) ∣[k] (alCosetTwist N p hcop * ModularGroup.T ^ (b : ℤ)) =
    (p : ℂ) ^ (2 - k) • ((⇑f ∣[k] atkinLehnerGL hp.pos (isAtkinLehnerMatrix_alCosetMatrix N p hcop))
      ∣[k] Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (HeckeRing.GL2.upperTriRep p b))
  conv_rhs =>
    rw [← SlashAction.slash_mul, atkinLehnerGL_mul_upperTriRep_eq_scalar_mul hp.pos hcop b,
      SlashAction.slash_mul, ModularForm.slash_scalar,
      ModularForm.smul_slash_of_det_pos k (det_mapGL_pos _),
      smul_smul, Units.val_mk0, Complex.ofReal_natCast,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)]
  have hexp : (2 - k) + (k - 2) = 0 := by ring
  rw [hexp, zpow_zero, one_smul, ModularForm.SL_slash]
  rfl

/-- Explicit trace formula from `Γ₀(N * p)` to `Γ₀(N)` on cusp forms for a prime `p ∤ N`. -/
theorem coe_cuspTrace_Gamma0_mul_prime {N p : ℕ} [NeZero N] [NeZero p]
    (hp_prime : p.Prime) (hp : TauCeti.Nat.IsExactDivisor p (N * p)) (k : ℤ)
    (f : CuspForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) :
    (⇑(cuspTrace (Γ := Gamma0 (N * p)) (Γ' := Gamma0 N) k f) : ℍ → ℂ) =
      ⇑f + (p : ℂ) ^ (2 - k) •
        HeckeRing.GL2.heckeSlashUpperTri k p ⇑(hp.atkinLehnerOperatorCusp k f) := by
  have h := coe_modularTrace_Gamma0_mul_prime hp_prime hp k
    (f : ModularForm ((Gamma0 (N * p)).map (mapGL ℝ)) k)
  rw [modularTrace_coe_cuspForm] at h
  have hW : hp.atkinLehnerOperator k (f : ModularForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) =
      (hp.atkinLehnerOperatorCusp k f : ModularForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) := by
    rw [hp.atkinLehnerOperator_eq (isAtkinLehnerMatrix_atkinLehnerMatrix hp),
      hp.atkinLehnerOperatorCusp_eq (isAtkinLehnerMatrix_atkinLehnerMatrix hp),
      atkinLehnerOperator_coe_cuspForm]
  rw [hW] at h
  exact h

/-- Explicit trace formula from `Γ₀(N * p)` to `Γ₀(N)` in terms of the normalized Atkin--Lehner
involution `W_p^norm` with scaling factor `(√p)^(2 - k)`. -/
theorem coe_modularTrace_Gamma0_mul_prime_normalized {N p : ℕ} [NeZero N] [NeZero p]
    (hp_prime : p.Prime) (hp : TauCeti.Nat.IsExactDivisor p (N * p)) (k : ℤ)
    (f : ModularForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) :
    (⇑(modularTrace (Γ := Gamma0 (N * p)) (Γ' := Gamma0 N) k f) : ℍ → ℂ) =
      ⇑f + ((Real.sqrt p : ℝ) : ℂ) ^ (2 - k) •
        HeckeRing.GL2.heckeSlashUpperTri k p ⇑(hp.normalizedAtkinLehnerOperator k f) := by
  rw [coe_modularTrace_Gamma0_mul_prime hp_prime hp k f]
  congr 1
  rw [hp.normalizedAtkinLehnerOperator_def, LinearMap.smul_apply, FunLike.coe_smul,
    HeckeRing.GL2.heckeSlashUpperTri_def, HeckeRing.GL2.heckeSlashUpperTri_def]
  have hsmul : ∀ b : Fin p,
      ((atkinLehnerNormalizer p k • ⇑(hp.atkinLehnerOperator k f)) ∣[k]
        HeckeRing.GL2.upperTriRep p b) =
      atkinLehnerNormalizer p k •
        (⇑(hp.atkinLehnerOperator k f) ∣[k] HeckeRing.GL2.upperTriRep p b) := by
    intro b
    have hdet : 0 < ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (HeckeRing.GL2.upperTriRep p b) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
      have hmap : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
          (HeckeRing.GL2.upperTriRep p b) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          (algebraMap ℚ ℝ).mapMatrix (HeckeRing.GL2.upperTriRep p b : Matrix (Fin 2) (Fin 2) ℚ) :=
        rfl
      rw [hmap, ← RingHom.map_det, HeckeRing.GL2.coe_upperTriRep, Matrix.det_fin_two_of]
      norm_num
      exact hp_prime.pos
    exact ModularForm.smul_slash_of_det_pos k hdet _ _
  simp_rw [hsmul, ← Finset.smul_sum, smul_smul, ← atkinLehnerNormalizer_def, ← sq,
    atkinLehnerNormalizer_sq]

/-- Explicit `q`-expansion coefficient formula for `modularTrace` from `Γ₀(N * p)` to `Γ₀(N)`
at a prime `p ∤ N`. -/
theorem qExpansion_coeff_modularTrace_Gamma0_mul_prime {N p : ℕ} [NeZero N] [NeZero p]
    (hp_prime : p.Prime) (hp : TauCeti.Nat.IsExactDivisor p (N * p)) (k : ℤ)
    (f : ModularForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) (m : ℕ) :
    (qExpansion 1 (modularTrace (Γ := Gamma0 (N * p)) (Γ' := Gamma0 N) k f)).coeff m =
      (qExpansion 1 f).coeff m +
        (p : ℂ) ^ (2 - k) * (qExpansion 1 (hp.atkinLehnerOperator k f)).coeff (p * m) := by
  have hper_N : (1 : ℝ) ∈ ((Gamma0 N).map (mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have hper_Np : (1 : ℝ) ∈ ((Gamma0 (N * p)).map (mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have hanal : AnalyticAt ℂ
      (cuspFunction 1 (modularTrace (Γ := Gamma0 (N * p)) (Γ' := Gamma0 N) k f)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero _ zero_lt_one hper_N
  symm
  refine TauCeti.UpperHalfPlane.qExpansion_coeff_unique
    (c := fun j ↦ (qExpansion 1 f).coeff j +
      (p : ℂ) ^ (2 - k) * (qExpansion 1 (hp.atkinLehnerOperator k f)).coeff (p * j))
    zero_lt_one hanal (fun τ ↦ ?_) m
  have hf_sum : HasSum (fun j : ℕ ↦ (qExpansion 1 f).coeff j •
      Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ j) (f τ) := by
    simpa [smul_eq_mul] using ModularForm.hasSum_qExpansion (f := f) zero_lt_one hper_Np τ
  have hW_per : Function.Periodic ((hp.atkinLehnerOperator k f : ℍ → ℂ) ∘ ofComplex) 1 := by
    intro z
    exact SlashInvariantFormClass.periodic_comp_ofComplex (hp.atkinLehnerOperator k f) hper_Np z
  have hW_bdd : IsBoundedAtImInfty (hp.atkinLehnerOperator k f : ℍ → ℂ) :=
    ModularFormClass.bdd_at_infty (hp.atkinLehnerOperator k f)
  have hU_sum := HeckeRing.GL2.hasSum_qExpansion_heckeSlashUpperTri k p hp_prime.pos
    hW_per (hp.atkinLehnerOperator k f).holo' hW_bdd τ
  have hsum := hf_sum.add (hU_sum.const_smul ((p : ℂ) ^ (2 - k)))
  have hval := congrFun (coe_modularTrace_Gamma0_mul_prime hp_prime hp k f) τ
  rw [hval]
  simpa [add_mul, mul_assoc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsum

/-- Explicit `q`-expansion coefficient formula for `cuspTrace` from `Γ₀(N * p)` to `Γ₀(N)`
at a prime `p ∤ N`. -/
theorem qExpansion_coeff_cuspTrace_Gamma0_mul_prime {N p : ℕ} [NeZero N] [NeZero p]
    (hp_prime : p.Prime) (hp : TauCeti.Nat.IsExactDivisor p (N * p)) (k : ℤ)
    (f : CuspForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) (m : ℕ) :
    (qExpansion 1 (cuspTrace (Γ := Gamma0 (N * p)) (Γ' := Gamma0 N) k f)).coeff m =
      (qExpansion 1 f).coeff m +
        (p : ℂ) ^ (2 - k) * (qExpansion 1 (hp.atkinLehnerOperatorCusp k f)).coeff (p * m) := by
  have h := qExpansion_coeff_modularTrace_Gamma0_mul_prime hp_prime hp k
    (f : ModularForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) m
  rw [modularTrace_coe_cuspForm] at h
  have hW : hp.atkinLehnerOperator k (f : ModularForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) =
      (hp.atkinLehnerOperatorCusp k f : ModularForm ((Gamma0 (N * p)).map (mapGL ℝ)) k) := by
    rw [hp.atkinLehnerOperator_eq (isAtkinLehnerMatrix_atkinLehnerMatrix hp),
      hp.atkinLehnerOperatorCusp_eq (isAtkinLehnerMatrix_atkinLehnerMatrix hp),
      atkinLehnerOperator_coe_cuspForm]
  rw [hW] at h
  exact h

/-! ### Section 5: Instantiated level-two trace witnesses -/

/-- Trace of the restricted Eisenstein series `E₄` from `Γ₀(2)` to `Γ₀(1)` equals `3 • E₄`. -/
theorem modularTrace_Gamma0_two_restrict_E4 :
    modularTrace (Γ := Gamma0 2) (Γ' := Gamma0 1) 4
      (ModularForm.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (one_dvd 2)))
        (ModularForm.restrict (le_of_eq (by rw [Gamma0_one_top, Subgroup.map_top])) E₄)) =
      (3 : ℂ) •
        ModularForm.restrict (le_of_eq (by rw [Gamma0_one_top, Subgroup.map_top])) E₄ := by
  rw [modularTrace_restrict (Gamma0_le_Gamma0_of_dvd (one_dvd 2)) 4]
  have hidx : (Gamma0 2).relIndex (Gamma0 1) = 3 := by
    rw [Gamma0_one_top, Subgroup.relIndex_top_right, Gamma0_prime_index 2 Nat.prime_two]
  rw [hidx]
  norm_num

/-- Trace of the weight-two Eisenstein series `correctedE2 2` from `Γ₀(2)` to `Γ₀(1)` vanishes,
since `M₂(SL₂(ℤ)) = 0`. -/
theorem modularTrace_Gamma0_two_correctedE2 :
    modularTrace (Γ := Gamma0 2) (Γ' := Gamma0 1) 2
      (TauCeti.EisensteinSeries.correctedE2 2) = 0 := by
  have hSL : (Gamma0 1).map (mapGL ℝ) = 𝒮ℒ := by
    rw [Gamma0_one_top, Subgroup.map_top]
  let g : ModularForm 𝒮ℒ 2 :=
    ModularForm.restrict (le_of_eq hSL.symm)
      (modularTrace (Γ := Gamma0 2) (Γ' := Gamma0 1) 2 (TauCeti.EisensteinSeries.correctedE2 2))
  have hsub : Subsingleton (ModularForm 𝒮ℒ 2) :=
    rank_zero_iff.mp ModularForm.levelOne_weight_two_rank_zero
  have hg : g = 0 := Subsingleton.elim g 0
  ext τ
  exact congrFun (congrArg DFunLike.coe hg) τ

/-- Explicit non-restricted level-two trace witness: the trace from `Γ₀(2)` to `Γ₀(1)` of the
level-raised Eisenstein series `τ ↦ E₄(2τ)` equals `(9 / 8) • E₄`. -/
theorem modularTrace_Gamma0_two_E4_two_mul :
    modularTrace (Γ := Gamma0 2) (Γ' := Gamma0 1) 4
      (TauCeti.ModularForm.levelRaise 2
        (by
          have h := TauCeti.Gamma0_map_le_conjAct_scaleGL 1 2
          rw [mul_one, Gamma0_one_top, Subgroup.map_top] at h
          exact h) E₄) =
      ((9 / 8 : ℚ) : ℂ) •
        ModularForm.restrict (le_of_eq (by rw [Gamma0_one_top, Subgroup.map_top])) E₄ := by
  have hSL : (Gamma0 1).map (mapGL ℝ) = 𝒮ℒ := by
    rw [Gamma0_one_top, Subgroup.map_top]
  have hconj : (Gamma0 2).map (mapGL ℝ) ≤ ConjAct.toConjAct (TauCeti.scaleGL 2)⁻¹ • 𝒮ℒ := by
    have h := TauCeti.Gamma0_map_le_conjAct_scaleGL 1 2
    rw [mul_one, hSL] at h
    exact h
  let f : ModularForm ((Gamma0 2).map (mapGL ℝ)) 4 :=
    TauCeti.ModularForm.levelRaise 2 hconj E₄
  let E₄' : ModularForm ((Gamma0 1).map (mapGL ℝ)) 4 :=
    ModularForm.restrict (le_of_eq hSL) E₄
  have hp : TauCeti.Nat.IsExactDivisor 2 (1 * 2) := ⟨dvd_mul_left 2 1, by norm_num⟩
  -- Compute `W₂ f = (2⁻¹) • E₄|_{Γ₀(2)}`.
  have hWf : hp.atkinLehnerOperator 4 f =
      (2⁻¹ : ℂ) • ModularForm.restrict
        (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (one_dvd 2))) E₄' := by
    have hfricke : IsAtkinLehnerMatrix (1 * 2) 2 !![0, -1; ((1 * 2 : ℕ) : ℤ), 0] :=
      isAtkinLehnerMatrix_fricke
    rw [hp.atkinLehnerOperator_eq hfricke]
    ext τ
    have hcoe := congrFun (TauCeti.coe_atkinLehnerOperator hp.pos hp.dvd hfricke f) τ
    rw [hcoe]
    have hmul : TauCeti.scaleGL 2 * atkinLehnerGL hp.pos hfricke =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℝ) (by positivity)) *
          mapGL ℝ ModularGroup.S := by
      apply Units.ext
      ext i j
      rw [Units.val_mul, Units.val_mul, coe_atkinLehnerGL, TauCeti.coe_scaleGL,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Units.val_mk0,
        mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_S]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.map_apply]
      fin_cases i <;> fin_cases j <;> simp
    have hfun : (⇑f : ℍ → ℂ) ∣[(4 : ℤ)] atkinLehnerGL hp.pos hfricke = (2⁻¹ : ℂ) • ⇑E₄ := by
      have hS_mem : mapGL ℝ ModularGroup.S ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨ModularGroup.S, rfl⟩
      rw [TauCeti.ModularForm.coe_levelRaise,
        ModularForm.smul_slash_of_det_pos 4 (val_det_atkinLehnerGL_pos hp.pos hfricke),
        ← SlashAction.slash_mul, hmul, SlashAction.slash_mul, ModularForm.slash_scalar,
        ModularForm.smul_slash_of_det_pos 4 (det_mapGL_pos ModularGroup.S),
        SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) E₄ (mapGL ℝ ModularGroup.S) hS_mem,
        smul_smul]
      congr 1
      norm_num
    simpa [E₄', smul_apply] using congrFun hfun τ
  -- Compute the constant term of `qExpansion 1 (modularTrace 4 f)`.
  have hperSL : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact AddSubgroup.mem_zmultiples 1
  have hcoeff_E4 : (qExpansion 1 E₄).coeff 0 = 1 := by
    rw [TauCeti.ModularForm.qExpansion_E₄_eq, PowerSeries.coeff_map, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff, map_one, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_divisorSumSeries]
    simp
  have hcoeff_f : (qExpansion 1 f).coeff 0 = 1 := by
    rw [TauCeti.ModularForm.qExpansion_levelRaise_coeff hperSL hconj E₄ 0]
    simp [hcoeff_E4]
  have hcoeff_tr :
      (qExpansion 1 (modularTrace (Γ := Gamma0 2) (Γ' := Gamma0 1) 4 f)).coeff 0 =
        ((9 / 8 : ℚ) : ℂ) := by
    have hq := qExpansion_coeff_modularTrace_Gamma0_mul_prime (N := 1) (p := 2)
      Nat.prime_two hp 4 f 0
    rw [hWf] at hq
    have hW0 : (qExpansion 1 (((2⁻¹ : ℂ) • ModularForm.restrict
        (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (one_dvd 2))) E₄') :
          ModularForm ((Gamma0 2).map (mapGL ℝ)) 4)).coeff 0 = 2⁻¹ := by
      have hper2 : (1 : ℝ) ∈ ((Gamma0 2).map (mapGL ℝ)).strictPeriods := by
        rw [CongruenceSubgroup.strictPeriods_Gamma0]
        exact AddSubgroup.mem_zmultiples 1
      have hlin := TauCeti.ModularForm.qExpansionLinearMap_apply (k := 4) zero_lt_one hper2
      rw [← hlin, map_smul, hlin, PowerSeries.coeff_smul, smul_eq_mul]
      have hcongr : qExpansion 1 (ModularForm.restrict
          (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (one_dvd 2))) E₄') = qExpansion 1 E₄ := rfl
      rw [hcongr, hcoeff_E4, mul_one]
    rw [hq, hcoeff_f, mul_zero, hW0]
    norm_num
  -- Use `Module.rank ℂ (ModularForm 𝒮ℒ 4) = 1` to conclude `tr f = (9 / 8) • E₄'`.
  let g : ModularForm 𝒮ℒ 4 :=
    ModularForm.restrict (le_of_eq hSL.symm)
      (modularTrace (Γ := Gamma0 2) (Γ' := Gamma0 1) 4 f)
  have hE4_ne : E₄ ≠ 0 := by
    intro h0
    have hlin := TauCeti.ModularForm.qExpansionLinearMap_apply (k := 4) zero_lt_one hperSL
    have : (qExpansion 1 E₄).coeff 0 = 0 := by rw [← hlin, h0, map_zero, map_zero]
    rw [hcoeff_E4] at this
    exact one_ne_zero this
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ 4) = 1 := by
    have hr := ModularForm.levelOne_weight_four_rank_one
    rw [← Module.finrank_eq_rank] at hr
    exact_mod_cast hr
  have hspan : Submodule.span ℂ {E₄} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_singleton hE4_ne, hfin])
  have hg_mem : g ∈ Submodule.span ℂ {E₄} := hspan.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg_mem
  have hc_val : c = ((9 / 8 : ℚ) : ℂ) := by
    have hlin := TauCeti.ModularForm.qExpansionLinearMap_apply (k := 4) zero_lt_one hperSL
    have h0 : (qExpansion 1 g).coeff 0 = c * (qExpansion 1 E₄).coeff 0 := by
      rw [← hc, ← hlin, map_smul, hlin, PowerSeries.coeff_smul, smul_eq_mul]
    have hg0 : (qExpansion 1 g).coeff 0 = ((9 / 8 : ℚ) : ℂ) := hcoeff_tr
    rw [hg0, hcoeff_E4, mul_one] at h0
    exact h0.symm
  ext τ
  have hτ := congrFun (congrArg DFunLike.coe hc) τ
  simpa [g, E₄', hc_val, smul_apply] using hτ.symm

end PaperLib.ModularForm

end
