module

public import PaperLib.RingTheory.Valuation.DecompositionResidue
public import Mathlib.FieldTheory.LinearDisjoint

import PaperLib.RingTheory.Henselian.Valuation
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.RamificationGroup
import TauCeti.FieldTheory.Minpoly.TorsionFree
import TauCeti.RingTheory.Valuation.RamificationGroup

/-!
# Full-Inertia Separable Residue Compositum

This module proves the full-inertia separable residue compositum theorem inside an ambient
valued field `(Ω, B)` (and for an additive valuation `w`) over `k`: if `E₁ / k` is finite with
`[E₁v : kv] = [E₁ : k]` and separable residue extension `E₁v / kv`, then for every
intermediate field `E₂` of `Ω / k`,
`(E₁ ⊔ E₂)v = E₁v ⊔ E₂v` (`ValuationSubring.residueIntermediateField_sup_eq_sup`,
`AddValuation.residueIntermediateField_sup_eq_sup`), and if in addition `E₁v` and `E₂v` are
linearly disjoint over `kv`, then `[(E₁ ⊔ E₂)v : E₂v] = [E₁ : k]`
(`ValuationSubring.residue_relfinrank_sup_eq_of_linearDisjoint`,
`AddValuation.residue_relfinrank_sup_eq_of_linearDisjoint`). A concrete quadratic compositum
witness over `ℚ` at `v_5` is also verified (`ValuationSubring.fullInertia_compositum_witness`).

## Main declarations

* `ValuationSubring.residueIntermediateField_sup_eq_sup`,
  `AddValuation.residueIntermediateField_sup_eq_sup`.
* `ValuationSubring.residue_relfinrank_sup_eq_of_linearDisjoint`,
  `AddValuation.residue_relfinrank_sup_eq_of_linearDisjoint`.
* `ValuationSubring.fullInertia_compositum_witness`.
-/

public section

open IsLocalRing Polynomial
open scoped IntermediateField

namespace ValuationSubring

section FullInertiaCompositum

private noncomputable def ringEquivOfEq {K : Type*} [Field K] {A₁ A₂ : ValuationSubring K}
    (h : A₁ = A₂) : A₁ ≃+* A₂ :=
  { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, h.symm ▸ y.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
    map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }

private noncomputable def subtypeRingEquiv {R S₁ S₂ : Type*} [CommRing R] [SetLike S₁ R]
    [SetLike S₂ R] [SubringClass S₁ R] [SubringClass S₂ R] {U : S₁} {V : S₂}
    (hUV : ∀ x, x ∈ U ↔ x ∈ V) : U ≃+* V :=
  { toFun := fun x ↦ ⟨x.1, (hUV x.1).mp x.2⟩, invFun := fun x ↦ ⟨x.1, (hUV x.1).mpr x.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
    map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }

private theorem finiteDimensional_of_equiv_equiv {F₁ F₂ K₁ K₂ : Type*} [Field F₁] [Field F₂]
    [Field K₁] [Field K₂] [Algebra F₁ K₁] [Algebra F₂ K₂] (e₁ : F₁ ≃+* F₂) (e₂ : K₁ ≃+* K₂)
    (h : (algebraMap F₂ K₂).comp e₁.toRingHom = e₂.toRingHom.comp (algebraMap F₁ K₁))
    [FiniteDimensional F₁ K₁] : FiniteDimensional F₂ K₂ := by
  classical
  let b := Module.finBasis F₁ K₁
  let s : Finset K₂ := Finset.univ.image (fun i ↦ e₂ (b i))
  have hspan : Submodule.span F₂ (s : Set K₂) = ⊤ := by
    rw [← top_le_iff]; intro y _
    have hy := congrArg e₂ (b.sum_repr (e₂.symm y)).symm
    rw [e₂.apply_symm_apply, map_sum] at hy; rw [hy]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsm :
        e₂ (b.repr (e₂.symm y) i • b i) = e₁ (b.repr (e₂.symm y) i) • e₂ (b i) := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      exact congrArg (· * e₂ (b i)) (RingHom.ext_iff.mp h (b.repr (e₂.symm y) i)).symm
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  exact ⟨hspan ▸ Submodule.fg_span s.finite_toSet⟩

private noncomputable def residueAlgHomEquivBase {F K N : Type*} [Field F] [Field K] [Field N]
    [Algebra F K] [Algebra F N] (φ : K →ₐ[F] N) (B : ValuationSubring K)
    (BN : ValuationSubring N) (hBN : BN.comap φ.toRingHom = B) :
    ResidueField (B.comap (algebraMap F K)) ≃+* ↥(BN.residueSubfield (algebraMap F N)) :=
  have hAN : BN.comap (algebraMap F N) = B.comap (algebraMap F K) := by
    rw [← φ.comp_algebraMap, ← comap_comap]; exact congrArg (·.comap (algebraMap F K)) hBN
  (ResidueField.mapEquiv (ringEquivOfEq hAN.symm)).trans
    (BN.residueFieldEquivResidueSubfield (algebraMap F N))

private noncomputable def residueAlgHomEquivTop {F K N : Type*} [Field F] [Field K] [Field N]
    [Algebra F K] [Algebra F N] (φ : K →ₐ[F] N) (B : ValuationSubring K)
    (BN : ValuationSubring N) (hBN : BN.comap φ.toRingHom = B) :
    ResidueField B ≃+* ↥(BN.residueIntermediateField φ.fieldRange) :=
  let e : K ≃ₐ[F] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  let eB : B ≃+* BN.comap φ.fieldRange.val.toRingHom :=
    { toFun := fun x ↦ ⟨e x.1, mem_comap.mpr
        ((mem_comap (f := φ.toRingHom) (x := x.1)).mp (hBN.symm ▸ x.2))⟩
      invFun := fun y ↦ ⟨e.symm y.1, hBN ▸ mem_comap.mpr (by
        have heq : φ (e.symm y.1) = y.1.1 := congrArg Subtype.val (e.apply_symm_apply y.1)
        change φ.toRingHom (e.symm y.1) ∈ BN; exact heq ▸ mem_comap.mp y.2)⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
  (ResidueField.mapEquiv eB).trans
    ((BN.residueFieldEquivResidueSubfield φ.fieldRange.val.toRingHom).trans
      (subtypeRingEquiv fun _ ↦ Iff.rfl))

private theorem residueAlgHomEquiv_comm {F K N : Type*} [Field F] [Field K] [Field N]
    [Algebra F K] [Algebra F N] (φ : K →ₐ[F] N) (B : ValuationSubring K)
    (BN : ValuationSubring N) (hBN : BN.comap φ.toRingHom = B) :
    (algebraMap ↥(BN.residueSubfield (algebraMap F N))
      ↥(BN.residueIntermediateField φ.fieldRange)).comp
        (residueAlgHomEquivBase φ B BN hBN).toRingHom =
      (residueAlgHomEquivTop φ B BN hBN).toRingHom.comp
        (algebraMap (ResidueField (B.comap (algebraMap F K))) (ResidueField B)) := by
  apply RingHom.ext; intro r; obtain ⟨a, rfl⟩ := residue_surjective r; apply Subtype.ext
  change BN.residueEmbed (algebraMap F N) (residue _ _) =
    BN.residueEmbed φ.fieldRange.val.toRingHom (residue _ _)
  rw [residueEmbed_residue, residueEmbed_residue]
  have ha_mem : algebraMap F N a.1 ∈ BN := by
    rw [← φ.commutes a.1]; change φ.toRingHom (algebraMap F K a.1) ∈ BN
    rw [← mem_comap, hBN]; exact mem_comap.mp a.2
  exact congrArg (residue BN) (Subtype.ext (φ.commutes a.1).symm :
    (⟨algebraMap F N a.1, ha_mem⟩ : BN) =
      ⟨φ.fieldRange.val.toRingHom ((AlgEquiv.ofInjectiveField φ) (algebraMap F K a.1)),
        mem_comap.mp (by change φ (algebraMap F K a.1) ∈ BN; rw [φ.commutes]; exact ha_mem)⟩)

private theorem residue_intermediateField_finiteDimensional {F N : Type*} [Field F] [Field N]
    [Algebra F N] (BN : ValuationSubring N) (M : IntermediateField F N)
    [FiniteDimensional F M] :
    FiniteDimensional ↥(BN.residueSubfield (algebraMap F N))
      ↥(BN.residueIntermediateField M) := by
  let BM := BN.comap M.val.toRingHom
  let BF := BM.comap (algebraMap F M)
  have hBF : BF = BN.comap (algebraMap F N) := by dsimp only [BF, BM]; rw [comap_comap]; rfl
  let e₁ := (ResidueField.mapEquiv (ringEquivOfEq hBF)).trans
    (BN.residueFieldEquivResidueSubfield (algebraMap F N))
  let e₂ : ResidueField BM ≃+* ↥(BN.residueIntermediateField M) :=
    (BN.residueFieldEquivResidueSubfield M.val.toRingHom).trans (subtypeRingEquiv fun _ ↦ Iff.rfl)
  have hcomm : (algebraMap ↥(BN.residueSubfield (algebraMap F N))
      ↥(BN.residueIntermediateField M)).comp e₁.toRingHom =
      e₂.toRingHom.comp (algebraMap (ResidueField BF) (ResidueField BM)) := by
    apply RingHom.ext; intro r; obtain ⟨a, rfl⟩ := residue_surjective r; apply Subtype.ext
    change BN.residueEmbed (algebraMap F N) (residue _ _) =
      BN.residueEmbed M.val.toRingHom (residue _ _)
    rw [residueEmbed_residue, residueEmbed_residue]; rfl
  have := BF.finiteDimensional_residueField BM
  exact finiteDimensional_of_equiv_equiv e₁ e₂ hcomm

private theorem exists_comap_eq_of_algHom {L K N : Type*} [Field L] [Field K] [Field N]
    [Algebra L K] [Algebra L N] [FiniteDimensional L N] (φ : K →ₐ[L] N)
    (B : ValuationSubring K) : ∃ BN : ValuationSubring N, BN.comap φ.toRingHom = B := by
  let _ : Algebra K N := φ.toRingHom.toAlgebra
  have _ : IsScalarTower L K N := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ : FiniteDimensional K N := FiniteDimensional.right L K N
  exact B.exists_comap_eq (L := N)

private theorem extendScalars_sup_eq_adjoin_simple {F N : Type*} [Field F] [Field N]
    [Algebra F N] (K₁ K₂ : IntermediateField F N) {θ : N} (hK₁ : K₁ = F⟮θ⟯) :
    IntermediateField.extendScalars (le_sup_right : K₂ ≤ K₁ ⊔ K₂) = K₂⟮θ⟯ := by
  apply le_antisymm
  · intro x hx
    let S' : IntermediateField F N := (K₂⟮θ⟯).restrictScalars F
    have hK₁_S' : K₁ ≤ S' :=
      hK₁ ▸ IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.mem_adjoin_simple_self K₂ θ)
    exact (sup_le hK₁_S' (fun w hw ↦ IntermediateField.algebraMap_mem K₂⟮θ⟯ ⟨w, hw⟩) :
      K₁ ⊔ K₂ ≤ S') hx
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      ((le_sup_left : K₁ ≤ K₁ ⊔ K₂) (hK₁ ▸ IntermediateField.mem_adjoin_simple_self F θ))

private theorem multiset_prod_X_sub_C_dvd_of_nodup {F : Type*} [Field F] {s : Multiset F}
    (hn : s.Nodup) {f : F[X]} (hf : ∀ a ∈ s, f.IsRoot a) :
    (s.map (fun a ↦ X - C a)).prod ∣ f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.nodup_cons] at hn; obtain ⟨hat, ht⟩ := hn
    obtain ⟨g, rfl⟩ := ih ht (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))
    have ha_root : eval a ((t.map (fun a ↦ X - C a)).prod * g) = 0 :=
      hf a (Multiset.mem_cons_self a t)
    rw [eval_mul, eval_multiset_prod, Multiset.map_map] at ha_root
    have hprod_ne : (t.map (eval a ∘ fun b ↦ X - C b)).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 ↦ by
        obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp h0
        simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at hba
        exact hat (hba ▸ hb)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp ha_root).resolve_left hprod_ne)
    exact ⟨q, by rw [Multiset.map_cons, Multiset.prod_cons]; ring⟩

private theorem exists_full_inertia_primitive {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (B : ValuationSubring Ω) (E₁ : IntermediateField k Ω) [FiniteDimensional k E₁]
    (hfull : IntermediateField.relfinrank (B.residueIntermediateField ⊥)
      (B.residueIntermediateField E₁) = Module.finrank k E₁)
    (hsep : Algebra.IsSeparable ↥(B.residueSubfield (algebraMap k Ω))
      ↥(B.residueIntermediateField E₁)) :
    ∃ (θ : Ω) (_hθ₁ : θ ∈ E₁) (_hθB : θ ∈ B) (P₀ : (B.comap (algebraMap k Ω))[X]),
      E₁ = k⟮θ⟯ ∧ P₀.Monic ∧ P₀.map (B.comap (algebraMap k Ω)).subtype = minpoly k θ ∧
      (minpoly k θ).Separable ∧
      (P₀.map (residue (B.comap (algebraMap k Ω)))).Separable := by
  have _ : FiniteDimensional ↥(B.residueSubfield (algebraMap k Ω))
      ↥(B.residueIntermediateField E₁) := residue_intermediateField_finiteDimensional B E₁
  obtain ⟨θbar_sub, hθbar_top⟩ := Field.exists_primitive_element
    ↥(B.residueSubfield (algebraMap k Ω)) ↥(B.residueIntermediateField E₁)
  obtain ⟨θ₁, hθB, hθ_eq⟩ := (B.mem_residueIntermediateField_iff E₁).mp θbar_sub.2
  let BE₁ := B.comap E₁.val.toRingHom
  let Bk' := BE₁.comap (algebraMap k E₁)
  let Bk := B.comap (algebraMap k Ω)
  have hBk_eq : Bk' = Bk := by dsimp only [Bk', BE₁, Bk]; rw [comap_comap]; rfl
  let eBk : Bk' ≃+* Bk := ringEquivOfEq hBk_eq
  let e₁' : ResidueField Bk' ≃+* ↥(B.residueSubfield (algebraMap k Ω)) :=
    (ResidueField.mapEquiv eBk).trans (B.residueFieldEquivResidueSubfield (algebraMap k Ω))
  let e₂ : ResidueField BE₁ ≃+* ↥(B.residueIntermediateField E₁) :=
    (B.residueFieldEquivResidueSubfield E₁.val.toRingHom).trans (subtypeRingEquiv fun _ ↦ Iff.rfl)
  have hcomm : (algebraMap ↥(B.residueSubfield (algebraMap k Ω))
      ↥(B.residueIntermediateField E₁)).comp e₁'.toRingHom =
      e₂.toRingHom.comp (algebraMap (ResidueField Bk') (ResidueField BE₁)) := by
    apply RingHom.ext; intro r; obtain ⟨a, rfl⟩ := residue_surjective r; apply Subtype.ext
    change B.residueEmbed (algebraMap k Ω) (residue _ _) =
      B.residueEmbed E₁.val.toRingHom (residue _ _)
    rw [residueEmbed_residue, residueEmbed_residue]; rfl
  have hdeg : Bk'.residueDegree BE₁ = Module.finrank k E₁ := by
    rw [residueDegree_def, Algebra.finrank_eq_of_equiv_equiv e₁' e₂ hcomm,
      ← IntermediateField.relfinrank_bot_left, ← B.residueIntermediateField_bot (k := k), hfull]
  have hint_cl : BE₁.toSubring = (integralClosure Bk' E₁).toSubring :=
    toSubring_eq_integralClosure_of_subsingleton_extensions
      (Bk'.unique_extension_of_residueDegree_eq_finrank BE₁ hdeg).1 rfl
  have hθ₁_int' : IsIntegral Bk' θ₁ := by
    rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubring, ← hint_cl]; exact hθB
  let P₀' : Bk'[X] := minpoly Bk' θ₁
  have hP₀'_mon : P₀'.Monic := minpoly.monic hθ₁_int'
  let P₀ : Bk[X] := P₀'.map eBk.toRingHom
  have hP₀_mon : P₀.Monic := hP₀'_mon.map eBk.toRingHom
  have hP₀_mp : P₀.map Bk.subtype = minpoly k (θ₁ : Ω) := by
    change (P₀'.map eBk.toRingHom).map Bk.subtype = minpoly k (E₁.val θ₁)
    rw [Polynomial.map_map, show Bk.subtype.comp eBk.toRingHom = algebraMap Bk' k from
        RingHom.ext fun _ ↦ rfl, minpoly.algHom_eq E₁.val E₁.val.injective θ₁,
      minpoly.isIntegrallyClosed_eq_field_fractions' k hθ₁_int']
  let Pbar_kv : (↥(B.residueSubfield (algebraMap k Ω)))[X] :=
    P₀'.map (e₁'.toRingHom.comp (residue Bk'))
  have hPbar_eval : aeval θbar_sub Pbar_kv = 0 := by
    let φ_Bk'_BE₁ : Bk' →+* BE₁ :=
      (algebraMap k E₁).restrict Bk' BE₁ fun _ hx ↦ mem_comap.mp hx
    let θ_BE₁ : BE₁ := ⟨θ₁, hθB⟩
    have hev_BE₁ : eval₂ φ_Bk'_BE₁ θ_BE₁ P₀' = 0 := Subtype.ext <| by
      change BE₁.subtype (eval₂ φ_Bk'_BE₁ θ_BE₁ P₀') = (0 : E₁)
      rw [Polynomial.hom_eval₂]; exact minpoly.aeval Bk' θ₁
    have hres_eq := congrArg (e₂.toRingHom.comp (residue BE₁)) hev_BE₁
    rw [map_zero, Polynomial.hom_eval₂] at hres_eq
    have hθ_sub_eq : e₂ (residue BE₁ θ_BE₁) = θbar_sub := Subtype.ext <| by
      change B.residueEmbed E₁.val.toRingHom (residue BE₁ θ_BE₁) = _
      rw [residueEmbed_residue]; exact hθ_eq
    have hcoeff_eq : (e₂.toRingHom.comp (residue BE₁)).comp φ_Bk'_BE₁ =
        (algebraMap ↥(B.residueSubfield (algebraMap k Ω))
          ↥(B.residueIntermediateField E₁)).comp (e₁'.toRingHom.comp (residue Bk')) := by
      apply RingHom.ext; intro c; apply Subtype.ext
      change B.residueEmbed E₁.val.toRingHom (residue BE₁ (φ_Bk'_BE₁ c)) =
        B.residueEmbed (algebraMap k Ω) (residue Bk (eBk c))
      rw [residueEmbed_residue, residueEmbed_residue]; rfl
    rw [aeval_def, eval₂_map, ← hθ_sub_eq, ← hcoeff_eq]; exact hres_eq
  have hθbar_int : IsIntegral ↥(B.residueSubfield (algebraMap k Ω)) θbar_sub :=
    ⟨Pbar_kv, hP₀'_mon.map _, hPbar_eval⟩
  let R_kv := minpoly ↥(B.residueSubfield (algebraMap k Ω)) θbar_sub
  have hR_dvd : R_kv ∣ Pbar_kv := minpoly.dvd _ _ hPbar_eval
  have hR_mon : R_kv.Monic := minpoly.monic hθbar_int
  have hPbar_mon : Pbar_kv.Monic := hP₀'_mon.map _
  have hR_deg : R_kv.natDegree = Module.finrank k E₁ := by
    rw [← IntermediateField.adjoin.finrank hθbar_int,
      (IntermediateField.equivOfEq hθbar_top |>.trans
        IntermediateField.topEquiv).toLinearEquiv.finrank_eq,
      ← IntermediateField.relfinrank_bot_left, ← B.residueIntermediateField_bot (k := k), hfull]
  have hθ_int_k : IsIntegral k (θ₁ : Ω) := (hθ₁_int'.tower_top).map E₁.val
  have hP_deg : (minpoly k (θ₁ : Ω)).natDegree = Pbar_kv.natDegree := by
    rw [← hP₀_mp, hP₀_mon.natDegree_map Bk.subtype, hP₀'_mon.natDegree_map eBk.toRingHom,
      ← hP₀'_mon.natDegree_map (e₁'.toRingHom.comp (residue Bk'))]
  have hle_fin : (minpoly k (θ₁ : Ω)).natDegree ≤ Module.finrank k E₁ := by
    rw [← IntermediateField.adjoin.finrank hθ_int_k]
    exact Submodule.finrank_mono (show k⟮(θ₁ : Ω)⟯.toSubalgebra.toSubmodule ≤
      E₁.toSubalgebra.toSubmodule from IntermediateField.adjoin_simple_le_iff.mpr θ₁.2)
  have hfin_eq : Module.finrank k k⟮(θ₁ : Ω)⟯ = Module.finrank k E₁ := le_antisymm
    (IntermediateField.adjoin.finrank hθ_int_k ▸ hle_fin)
    (by rw [IntermediateField.adjoin.finrank hθ_int_k, hP_deg, ← hR_deg]
        exact natDegree_le_of_dvd hR_dvd hPbar_mon.ne_zero)
  have hE₁_eq : E₁ = k⟮(θ₁ : Ω)⟯ :=
    (IntermediateField.eq_of_le_of_finrank_le
      (IntermediateField.adjoin_simple_le_iff.mpr θ₁.2) hfin_eq.ge).symm
  have hR_eq : R_kv = Pbar_kv := by
    obtain ⟨q, hq⟩ := hR_dvd
    have hq0 : q ≠ 0 := fun h0 ↦ hPbar_mon.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hnd := congrArg Polynomial.natDegree hq
      rw [natDegree_mul hR_mon.ne_zero hq0, hR_deg, ← hP_deg,
        ← IntermediateField.adjoin.finrank hθ_int_k, hfin_eq] at hnd; omega
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hq_deg
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hPbar_mon.leadingCoeff, leadingCoeff_mul, hR_mon.leadingCoeff, one_mul,
      leadingCoeff_C] at hlc
    rw [hq, ← hlc, map_one, mul_one]
  have hPbar_sep : Pbar_kv.Separable := hR_eq ▸ hsep.isSeparable _ θbar_sub
  have hPbar_eq_map : Pbar_kv = (P₀.map (residue Bk)).map
      (B.residueFieldEquivResidueSubfield (algebraMap k Ω)).toRingHom := by
    dsimp only [Pbar_kv, P₀]; rw [Polynomial.map_map, Polynomial.map_map]; rfl
  have hP₀bar_sep : (P₀.map (residue Bk)).Separable :=
    (Polynomial.separable_map
      (B.residueFieldEquivResidueSubfield (algebraMap k Ω)).toRingHom).mp
      (hPbar_eq_map ▸ hPbar_sep)
  have hP_der : (minpoly k (θ₁ : Ω)).derivative ≠ 0 := fun h0 ↦ by
    rw [← hP₀_mp, derivative_map] at h0
    have hP₀_der : P₀.derivative = 0 :=
      Polynomial.map_injective Bk.subtype Subtype.val_injective (by simpa using h0)
    have hPbar_der : Pbar_kv.derivative = 0 := by
      rw [hPbar_eq_map, derivative_map, derivative_map, hP₀_der, Polynomial.map_zero,
        Polynomial.map_zero]
    have hdeg0 : Pbar_kv.natDegree = 0 :=
      natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp (hPbar_der ▸ hPbar_sep))
    rw [← hR_eq, hR_deg] at hdeg0
    exact (Module.finrank_pos (R := k) (M := E₁)).ne' hdeg0
  exact ⟨θ₁.1, θ₁.2, hθB, P₀, hE₁_eq, hP₀_mon, hP₀_mp,
    (separable_iff_derivative_ne_zero (minpoly.irreducible hθ_int_k)).mpr hP_der, hP₀bar_sep⟩

private theorem minpoly_valuationSubring_spec {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring K) (B : ValuationSubring L) (hAB : B.comap (algebraMap K L) = A)
    {x : L} (hxB : x ∈ B) {P : A[X]} (hP : P.Monic)
    (hxP : aeval x (P.map ((algebraMap K L).comp A.subtype)) = 0) :
    let φ_AB : A →+* B := (algebraMap K L).restrict A B fun _ ha ↦ mem_comap.mp (hAB ▸ ha)
    ∃ Q : A[X], Q.Monic ∧ Q.map A.subtype = minpoly K x ∧
      (Q.map φ_AB).IsRoot ⟨x, hxB⟩ ∧ Q ∣ P := by
  intro φ_AB
  let _ : Algebra A B := φ_AB.toAlgebra
  let _ : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let xB : B := ⟨x, hxB⟩
  have hxB_eval : aeval xB P = 0 := Subtype.ext <| by
    change B.subtype (eval₂ φ_AB xB P) = 0
    rw [Polynomial.hom_eval₂, show B.subtype.comp φ_AB = (algebraMap K L).comp A.subtype from
      RingHom.ext fun _ ↦ rfl]
    simpa [aeval_def, eval₂_map] using hxP
  have hxB_int : IsIntegral A xB := ⟨P, hP, hxB_eval⟩
  let ψ : B →ₐ[A] L := { toRingHom := B.subtype, commutes' := fun _ ↦ rfl }
  have hmp := TauCeti.minpoly.isIntegrallyClosed_eq_field_fractions_of_injective
    K ψ Subtype.val_injective hxB_int
  have hx_eval_K : aeval x (P.map A.subtype) = 0 := by
    rw [aeval_def, eval₂_map]; simpa [aeval_def, eval₂_map] using hxP
  refine ⟨minpoly A xB, minpoly.monic hxB_int, hmp.symm, ?_,
    (map_dvd_map A.subtype Subtype.val_injective (minpoly.monic hxB_int)).mp
      (hmp.symm ▸ minpoly.dvd K x hx_eval_K)⟩
  rw [IsRoot.def, eval_map]; exact minpoly.aeval A xB

private theorem natDegree_minpoly_fixedField_le {k E₂ N : Type*} [Field k] [Field E₂] [Field N]
    [Algebra k E₂] [Algebra E₂ N] [FiniteDimensional E₂ N] [IsGalois E₂ N]
    (Bk : ValuationSubring k) (B_E₂ : ValuationSubring E₂) (BN : ValuationSubring N)
    (hBk : B_E₂.comap (algebraMap k E₂) = Bk) (hBN : BN.comap (algebraMap E₂ N) = B_E₂)
    {θN : N} (hθN_BN : θN ∈ BN) (P₀ : Bk[X]) (hP₀_mon : P₀.Monic)
    (hP₀_eval : aeval θN (P₀.map ((algebraMap E₂ N).comp
      ((algebraMap k E₂).comp Bk.subtype))) = 0)
    (hP₀_sep : (P₀.map (residue Bk)).Separable) :
    let Kd := IntermediateField.fixedField (BN.decompositionSubgroup E₂)
    (minpoly Kd θN).natDegree ≤
      (minpoly ↥(BN.residueSubfield (algebraMap E₂ N)) (residue BN ⟨θN, hθN_BN⟩)).natDegree := by
  intro Kd
  let B_Kd := BN.comap Kd.val.toRingHom
  let kv_N := BN.residueSubfield (algebraMap E₂ N)
  let θbar_N : ResidueField BN := residue BN ⟨θN, hθN_BN⟩
  let φ_Bk_BKd : Bk →+* B_Kd :=
    { toFun := fun x ↦ ⟨algebraMap E₂ Kd (algebraMap k E₂ x.1), mem_comap.mpr (by
        change algebraMap E₂ N (algebraMap k E₂ x.1) ∈ BN
        rw [← mem_comap, hBN, ← mem_comap, hBk]; exact x.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  have hP_Kd_eval :
      aeval θN ((P₀.map φ_Bk_BKd).map ((algebraMap Kd N).comp B_Kd.subtype)) = 0 := by
    rw [Polynomial.map_map, show ((algebraMap Kd N).comp B_Kd.subtype).comp φ_Bk_BKd =
      (algebraMap E₂ N).comp ((algebraMap k E₂).comp Bk.subtype) from RingHom.ext fun _ ↦ rfl]
    exact hP₀_eval
  obtain ⟨Qd₀, hQd₀_mon, hQd₀_mp, hQd₀_root, hQd₀_dvd⟩ :=
    minpoly_valuationSubring_spec B_Kd BN rfl hθN_BN (hP₀_mon.map φ_Bk_BKd) hP_Kd_eval
  have hKd_bot : BN.residueIntermediateField Kd = ⊥ :=
    residueIntermediateField_fixedField_decompositionSubgroup (F := E₂) BN
  let res_Kd : B_Kd →+* ↥kv_N :=
    { toFun := fun x ↦ ⟨residue BN ⟨x.1, mem_comap.mp x.2⟩, by
        have hmem : residue BN ⟨x.1, mem_comap.mp x.2⟩ ∈ BN.residueIntermediateField Kd :=
          (BN.mem_residueIntermediateField_iff Kd).mpr ⟨x.1, mem_comap.mp x.2, rfl⟩
        rw [hKd_bot] at hmem; obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
        exact hc ▸ c.2⟩
      map_one' := Subtype.ext (map_one (residue BN))
      map_mul' := fun a b ↦ Subtype.ext <| by
        change residue BN ⟨(a.1 : N) * (b.1 : N), _⟩ =
          residue BN ⟨(a.1 : N), mem_comap.mp a.2⟩ * residue BN ⟨(b.1 : N), mem_comap.mp b.2⟩
        exact map_mul (residue BN) ⟨(a.1 : N), mem_comap.mp a.2⟩ ⟨(b.1 : N), mem_comap.mp b.2⟩
      map_zero' := Subtype.ext (map_zero (residue BN))
      map_add' := fun a b ↦ Subtype.ext <| by
        change residue BN ⟨(a.1 : N) + (b.1 : N), _⟩ =
          residue BN ⟨(a.1 : N), mem_comap.mp a.2⟩ + residue BN ⟨(b.1 : N), mem_comap.mp b.2⟩
        exact map_add (residue BN) ⟨(a.1 : N), mem_comap.mp a.2⟩ ⟨(b.1 : N), mem_comap.mp b.2⟩ }
  have hBk' : (BN.comap (algebraMap E₂ N)).comap (algebraMap k E₂) = Bk := by rw [hBN, hBk]
  let φ_Bk_BE₂' : Bk →+* BN.comap (algebraMap E₂ N) :=
    (algebraMap k E₂).restrict Bk (BN.comap (algebraMap E₂ N))
      fun _ hx ↦ mem_comap.mp (hBk' ▸ hx)
  have : IsLocalHom φ_Bk_BE₂' :=
    ValuationSubring.isLocalHom_restrict (BN.comap (algebraMap E₂ N)) (algebraMap k E₂) hBk'.symm
  let ψ_res : ResidueField Bk →+* ↥kv_N :=
    (BN.residueFieldEquivResidueSubfield (algebraMap E₂ N)).toRingHom.comp
      (ResidueField.map φ_Bk_BE₂')
  have hres_comm : res_Kd.comp φ_Bk_BKd = ψ_res.comp (residue Bk) := by
    apply RingHom.ext; intro x; apply Subtype.ext
    change residue BN ⟨algebraMap E₂ N (algebraMap k E₂ x.1), _⟩ =
      BN.residueEmbed (algebraMap E₂ N) (ResidueField.map φ_Bk_BE₂' (residue Bk x))
    rw [ResidueField.map_residue, residueEmbed_residue]; rfl
  let Qdbar_kv : (↥kv_N)[X] := Qd₀.map res_Kd
  have hQdbar_sep : Qdbar_kv.Separable := by
    have hdvd_map : Qdbar_kv ∣ (P₀.map φ_Bk_BKd).map res_Kd :=
      Polynomial.map_dvd res_Kd hQd₀_dvd
    rw [Polynomial.map_map, hres_comm, ← Polynomial.map_map] at hdvd_map
    exact (hP₀_sep.map (f := ψ_res)).of_dvd hdvd_map
  let φ_BKd_BN : B_Kd →+* BN :=
    (algebraMap Kd N).restrict B_Kd BN fun _ hx ↦ mem_comap.mp hx
  have hQdbar_aeval : aeval θbar_N Qdbar_kv = 0 := by
    have hroot : eval θbar_N ((Qd₀.map φ_BKd_BN).map (residue BN)) = 0 := by
      rw [eval_map]
      have h0 : residue BN (eval₂ (RingHom.id _) ⟨θN, hθN_BN⟩ (Qd₀.map φ_BKd_BN)) = 0 := by
        change residue BN ((Qd₀.map φ_BKd_BN).eval ⟨θN, hθN_BN⟩) = 0
        rw [eval_map]
        rw [IsRoot.def, eval_map] at hQd₀_root
        exact (congrArg (residue BN) hQd₀_root).trans (map_zero (residue BN))
      rwa [Polynomial.hom_eval₂] at h0
    have hmap_eq : (Qd₀.map φ_BKd_BN).map (residue BN) =
        Qdbar_kv.map (algebraMap ↥kv_N (ResidueField BN)) := by
      rw [Polynomial.map_map, Polynomial.map_map]; rfl
    rwa [hmap_eq, eval_map_algebraMap] at hroot
  have hθbar_int : IsIntegral ↥kv_N θbar_N := ⟨Qdbar_kv, hQd₀_mon.map res_Kd, hQdbar_aeval⟩
  let R := minpoly ↥kv_N θbar_N
  let Qd := minpoly Kd θN
  let s : Multiset N := (Qd.map (algebraMap Kd N)).roots
  have hQd_prod : Qd.map (algebraMap Kd N) = (s.map (fun r ↦ X - C r)).prod :=
    (IsGalois.splits Kd θN).eq_prod_roots_of_monic
      ((minpoly.monic (IsGalois.integral Kd θN)).map _)
  have h_mem_orb : ∀ r ∈ s, ∃ δ : BN.decompositionSubgroup E₂, (δ : N ≃ₐ[E₂] N) θN = r := by
    intro r hr
    have hroot_r : (Qd.map (algebraMap Kd N)).IsRoot r :=
      (mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero (IsGalois.integral Kd θN)))).mp hr
    rw [IsRoot.def, eval_map_algebraMap] at hroot_r
    obtain ⟨σ, hσ⟩ :=
      minpoly.exists_algEquiv_of_root' (IsGalois.integral Kd θN).isAlgebraic hroot_r
    have hδ : σ.restrictScalars E₂ ∈ BN.decompositionSubgroup E₂ := by
      rw [← IntermediateField.fixingSubgroup_fixedField (BN.decompositionSubgroup E₂),
        IntermediateField.mem_fixingSubgroup_iff]
      exact fun x hx ↦ σ.commutes ⟨x, hx⟩
    exact ⟨⟨σ.restrictScalars E₂, hδ⟩, hσ⟩
  have h_mem_BN : ∀ r ∈ s, r ∈ BN := fun r hr ↦ by
    obtain ⟨⟨δ, hδ⟩, rfl⟩ := h_mem_orb r hr
    exact ((BN.mem_decompositionSubgroup_iff δ).mp hδ θN).mpr hθN_BN
  let s_BN : Multiset BN := s.attach.map fun r ↦ ⟨r.1, h_mem_BN r.1 r.2⟩
  have hs_BN_eq : s_BN.map BN.subtype = s := by
    simp only [s_BN, Multiset.map_map]; exact Multiset.attach_map_val s
  have hQd_BN_prod : Qd₀.map φ_BKd_BN = (s_BN.map (fun r ↦ X - C r)).prod := by
    apply Polynomial.map_injective BN.subtype Subtype.val_injective
    rw [Polynomial.map_map,
      show BN.subtype.comp φ_BKd_BN = (algebraMap Kd N).comp B_Kd.subtype from rfl,
      ← Polynomial.map_map, hQd₀_mp, hQd_prod,
      Polynomial.map_multiset_prod, Multiset.map_map,
      show (Polynomial.map BN.subtype) ∘ (fun r ↦ X - C r) = (fun r ↦ X - C r) ∘ BN.subtype from
        funext fun _ ↦ by simp, ← Multiset.map_map, hs_BN_eq]
  have hQd_res_prod : Qdbar_kv.map (algebraMap ↥kv_N (ResidueField BN)) =
      ((s_BN.map (residue BN)).map (fun α ↦ X - C α)).prod := by
    have h1 := congrArg (Polynomial.map (residue BN)) hQd_BN_prod
    have hmap_eq : (Qd₀.map φ_BKd_BN).map (residue BN) =
        Qdbar_kv.map (algebraMap ↥kv_N (ResidueField BN)) := by
      rw [Polynomial.map_map, Polynomial.map_map]; rfl
    rwa [hmap_eq, Polynomial.map_multiset_prod, Multiset.map_map,
      show (Polynomial.map (residue BN)) ∘ (fun r ↦ X - C r) =
        (fun α ↦ X - C α) ∘ (residue BN) from funext fun _ ↦ by simp,
      ← Multiset.map_map] at h1
  have hnodup : (s_BN.map (residue BN)).Nodup :=
    nodup_of_separable_prod (hQd_res_prod ▸ hQdbar_sep.map)
  have hR_roots : ∀ α ∈ s_BN.map (residue BN),
      (R.map (algebraMap ↥kv_N (ResidueField BN))).IsRoot α := by
    intro α hα; obtain ⟨r_BN, hr_BN, rfl⟩ := Multiset.mem_map.mp hα
    obtain ⟨⟨δ, hδ⟩, hδ_eq⟩ := h_mem_orb (r_BN : N)
      (hs_BN_eq ▸ Multiset.mem_map_of_mem BN.subtype hr_BN)
    let δ_BN : BN ≃+* BN :=
      { toFun := fun x ↦ ⟨δ x.1, ((BN.mem_decompositionSubgroup_iff δ).mp hδ x.1).mpr x.2⟩
        invFun := fun y ↦ ⟨δ⁻¹ y.1,
          ((BN.mem_decompositionSubgroup_iff δ⁻¹).mp (inv_mem hδ) y.1).mpr y.2⟩
        left_inv := fun x ↦ Subtype.ext (δ.left_inv x.1)
        right_inv := fun y ↦ Subtype.ext (δ.right_inv y.1)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul δ _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add δ _ _) }
    let δ_res : ResidueField BN ≃+* ResidueField BN := ResidueField.mapEquiv δ_BN
    have hδ_fix_kv :
        ∀ c : ↥kv_N, δ_res (c : ResidueField BN) = (c : ResidueField BN) := fun c ↦ by
      obtain ⟨x, hx, hxc⟩ := (BN.mem_residueSubfield_iff (algebraMap E₂ N)).mp c.2; rw [← hxc]
      exact (show δ_res (residue BN ⟨algebraMap E₂ N x, hx⟩) =
        residue BN (δ_BN ⟨algebraMap E₂ N x, hx⟩) from rfl).trans
        (congrArg (residue BN) (Subtype.ext (δ.commutes x)))
    have hδ_θ : δ_res θbar_N = residue BN r_BN :=
      (show δ_res θbar_N = residue BN (δ_BN ⟨θN, hθN_BN⟩) from rfl).trans
        (congrArg (residue BN) (Subtype.ext hδ_eq))
    have hcomp_kv : δ_res.toRingHom.comp (algebraMap ↥kv_N (ResidueField BN)) =
        algebraMap ↥kv_N (ResidueField BN) := RingHom.ext hδ_fix_kv
    have h_id : eval₂ (RingHom.id _) θbar_N (R.map (algebraMap ↥kv_N (ResidueField BN))) = 0 := by
      change eval θbar_N (R.map (algebraMap ↥kv_N (ResidueField BN))) = 0
      rw [eval_map_algebraMap, minpoly.aeval]
    have h_res := congrArg δ_res.toRingHom h_id
    rw [map_zero, Polynomial.hom_eval₂] at h_res
    rw [IsRoot.def, ← hδ_θ, ← hcomp_kv, ← Polynomial.map_map, eval_map]
    rw [show δ_res θbar_N = δ_res.toRingHom θbar_N from rfl]
    simpa only [RingHom.comp_id] using h_res
  have hdvd_kv : Qdbar_kv ∣ R := (Polynomial.map_dvd_map' _).mp
    (hQd_res_prod ▸ multiset_prod_X_sub_C_dvd_of_nodup hnodup hR_roots)
  have hQd_deg : Qd.natDegree = Qdbar_kv.natDegree := by
    dsimp only [Qd, Qdbar_kv]
    rw [← hQd₀_mp, hQd₀_mon.natDegree_map B_Kd.subtype, hQd₀_mon.natDegree_map res_Kd]
  rw [hQd_deg]; exact natDegree_le_of_dvd hdvd_kv (minpoly.ne_zero hθbar_int)

private theorem transfer_residue_adjoin_top {k Ω N : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (B : ValuationSubring Ω) (E₂ L : IntermediateField k Ω) (hE₂L : E₂ ≤ L)
    [Field N] [Algebra E₂ N] (φ : IntermediateField.extendScalars hE₂L →ₐ[E₂] N)
    (BN : ValuationSubring N) (hBN : BN.comap φ.toRingHom = B.comap
      (IntermediateField.extendScalars hE₂L).val.toRingHom)
    (θ : Ω) (hθL : θ ∈ L) (hθB : θ ∈ B) (hθN_BN : φ ⟨θ, hθL⟩ ∈ BN)
    (hθbar_Φ : residue BN ⟨φ ⟨θ, hθL⟩, hθN_BN⟩ ∈ BN.residueIntermediateField φ.fieldRange)
    (hΦ_top : IntermediateField.adjoin ↥(BN.residueSubfield (algebraMap E₂ N))
      ({(⟨residue BN ⟨φ ⟨θ, hθL⟩, hθN_BN⟩, hθbar_Φ⟩ :
        ↥(BN.residueIntermediateField φ.fieldRange))} :
          Set ↥(BN.residueIntermediateField φ.fieldRange)) = ⊤) :
    B.residueIntermediateField L ≤
      (IntermediateField.adjoin ↥(B.residueIntermediateField E₂)
        ({residue B ⟨θ, hθB⟩} : Set (ResidueField B))).restrictScalars
          ↥(B.residueSubfield (algebraMap k Ω)) := by
  let LE₂ := IntermediateField.extendScalars hE₂L
  let B_L := B.comap LE₂.val.toRingHom
  let B_E₂ := B.comap E₂.val.toRingHom
  let θL : LE₂ := ⟨θ, hθL⟩
  let Φv := BN.residueIntermediateField φ.fieldRange
  let kv_N := BN.residueSubfield (algebraMap E₂ N)
  let E₂v := B.residueIntermediateField E₂
  let θbar : ResidueField B := residue B ⟨θ, hθB⟩
  let Sadj : IntermediateField ↥E₂v (ResidueField B) :=
    IntermediateField.adjoin ↥E₂v ({θbar} : Set (ResidueField B))
  let eBE₂ : ResidueField (B_L.comap (algebraMap E₂ LE₂)) ≃+* ResidueField B_E₂ :=
    ResidueField.mapEquiv (ringEquivOfEq (by ext x; rfl))
  let ψ_raw : ↥kv_N →+* ResidueField B :=
    (B.residueEmbed E₂.val.toRingHom).comp
      (eBE₂.toRingHom.comp (residueAlgHomEquivBase φ B_L BN hBN).symm.toRingHom)
  let ψ_base : ↥kv_N →+* ↥E₂v :=
    { toFun := fun c ↦ ⟨ψ_raw c, ((B.residueFieldEquivResidueSubfield E₂.val.toRingHom) _).2⟩
      map_one' := Subtype.ext (map_one ψ_raw)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ψ_raw a b)
      map_zero' := Subtype.ext (map_zero ψ_raw)
      map_add' := fun a b ↦ Subtype.ext (map_add ψ_raw a b) }
  let ψ_top : ↥Φv →+* ResidueField B :=
    (B.residueEmbed LE₂.val.toRingHom).comp (residueAlgHomEquivTop φ B_L BN hBN).symm.toRingHom
  let θbar_Φ : ↥Φv := ⟨residue BN ⟨φ θL, hθN_BN⟩, hθbar_Φ⟩
  have hψ_θ : ψ_top θbar_Φ = θbar := by
    have heq : residueAlgHomEquivTop φ B_L BN hBN (residue B_L ⟨θL, hθB⟩) = θbar_Φ :=
      Subtype.ext (by
        change BN.residueEmbed φ.fieldRange.val.toRingHom (residue _ _) =
          residue BN ⟨φ θL, hθN_BN⟩
        rw [residueEmbed_residue]; rfl)
    change B.residueEmbed LE₂.val.toRingHom
      ((residueAlgHomEquivTop φ B_L BN hBN).symm θbar_Φ) = θbar
    rw [← heq, RingEquiv.symm_apply_apply, residueEmbed_residue]; rfl
  have hψ_comm : ∀ c : ↥kv_N, ψ_top (algebraMap ↥kv_N ↥Φv c) = (ψ_base c : ResidueField B) := by
    intro c
    obtain ⟨r, rfl⟩ := (residueAlgHomEquivBase φ B_L BN hBN).surjective c
    obtain ⟨a, rfl⟩ := residue_surjective r
    have hcomm : algebraMap ↥kv_N ↥Φv ((residueAlgHomEquivBase φ B_L BN hBN) (residue _ a)) =
        (residueAlgHomEquivTop φ B_L BN hBN) (algebraMap _ _ (residue _ a)) :=
      RingHom.ext_iff.mp (residueAlgHomEquiv_comm φ B_L BN hBN) (residue _ a)
    change B.residueEmbed LE₂.val.toRingHom ((residueAlgHomEquivTop φ B_L BN hBN).symm
        (algebraMap ↥kv_N ↥Φv ((residueAlgHomEquivBase φ B_L BN hBN) (residue _ a)))) =
      B.residueEmbed E₂.val.toRingHom (eBE₂ ((residueAlgHomEquivBase φ B_L BN hBN).symm
        ((residueAlgHomEquivBase φ B_L BN hBN) (residue _ a))))
    rw [hcomm, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply,
      ResidueField.algebraMap_residue, residueEmbed_residue]
    have heq : eBE₂ (residue (B_L.comap (algebraMap E₂ LE₂)) a) =
        residue B_E₂ ⟨(a.1 : E₂), a.2⟩ :=
      ResidueField.map_residue _ a
    rw [heq, residueEmbed_residue]; rfl
  have haeval_mem : ∀ R : (↥E₂v)[X], aeval θbar R ∈ Sadj := fun R ↦
    (Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.mem_adjoin_simple_self ↥E₂v θbar)))
      (Algebra.adjoin_singleton_eq_range_aeval ↥E₂v θbar ▸ ⟨R, rfl⟩)
  have hring : ψ_top.comp (algebraMap ↥kv_N ↥Φv) =
      (algebraMap ↥E₂v (ResidueField B)).comp ψ_base := RingHom.ext hψ_comm
  have hmap_aeval : ∀ R : (↥kv_N)[X], ψ_top (aeval θbar_Φ R) = aeval θbar (R.map ψ_base) :=
    fun R ↦ by rw [aeval_def, aeval_def, Polynomial.hom_eval₂, eval₂_map, hring, hψ_θ]
  intro r hr
  obtain ⟨xL, hxL_B, rfl⟩ := (B.mem_residueIntermediateField_iff L).mp hr
  let xLE₂ : LE₂ := ⟨xL.1, xL.2⟩
  have hxLE₂_B : xLE₂ ∈ B_L := mem_comap.mpr hxL_B
  let y_Φ : ↥Φv := residueAlgHomEquivTop φ B_L BN hBN (residue B_L ⟨xLE₂, hxLE₂_B⟩)
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff (↥kv_N) y_Φ).mp
    (hΦ_top ▸ IntermediateField.mem_top)
  have hres_eq : residue B ⟨xL.1, hxL_B⟩ = ψ_top y_Φ := by
    change residue B ⟨xL.1, hxL_B⟩ = B.residueEmbed LE₂.val.toRingHom
      ((residueAlgHomEquivTop φ B_L BN hBN).symm
        ((residueAlgHomEquivTop φ B_L BN hBN) (residue B_L ⟨xLE₂, hxLE₂_B⟩)))
    rw [RingEquiv.symm_apply_apply, residueEmbed_residue]; rfl
  rw [hres_eq, hpq, map_div₀, hmap_aeval p, hmap_aeval q]
  exact Sadj.div_mem (haeval_mem _) (haeval_mem _)

private theorem residueIntermediateField_sup_eq_sup_aux {k Ω N : Type*} [Field k] [Field Ω]
    [Algebra k Ω] (B : ValuationSubring Ω) (E₁ E₂ : IntermediateField k Ω)
    [FiniteDimensional E₂ (IntermediateField.extendScalars (le_sup_right : E₂ ≤ E₁ ⊔ E₂))]
    (θ : Ω) (hθ₁ : θ ∈ E₁) (hθB : θ ∈ B) (P₀ : (B.comap (algebraMap k Ω))[X])
    (hP₀_mon : P₀.Monic) (hP₀_mp : P₀.map (B.comap (algebraMap k Ω)).subtype = minpoly k θ)
    (hP₀_sep : (P₀.map (residue (B.comap (algebraMap k Ω)))).Separable)
    [Field N] [Algebra E₂ N] [FiniteDimensional E₂ N] [IsGalois E₂ N]
    (φ : IntermediateField.extendScalars (le_sup_right : E₂ ≤ E₁ ⊔ E₂) →ₐ[E₂] N)
    (hLE₂_top : E₂⟮(⟨θ, (le_sup_left : E₁ ≤ E₁ ⊔ E₂) hθ₁⟩ :
      IntermediateField.extendScalars (le_sup_right : E₂ ≤ E₁ ⊔ E₂))⟯ = ⊤)
    (hθL_aeval : aeval (⟨θ, (le_sup_left : E₁ ≤ E₁ ⊔ E₂) hθ₁⟩ :
      IntermediateField.extendScalars (le_sup_right : E₂ ≤ E₁ ⊔ E₂))
      ((minpoly k θ).map (algebraMap k E₂)) = 0) :
    B.residueIntermediateField (E₁ ⊔ E₂) ≤
      B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂ := by
  let L : IntermediateField k Ω := E₁ ⊔ E₂
  let hE₂L : E₂ ≤ L := le_sup_right
  let LE₂ := IntermediateField.extendScalars hE₂L
  let θL : LE₂ := ⟨θ, (le_sup_left : E₁ ≤ L) hθ₁⟩
  let B_L : ValuationSubring LE₂ := B.comap LE₂.val.toRingHom
  let B_E₂ : ValuationSubring E₂ := B.comap E₂.val.toRingHom
  obtain ⟨BN, hBN_L⟩ := exists_comap_eq_of_algHom φ B_L
  have hBN_E₂ : BN.comap (algebraMap E₂ N) = B_E₂ := by
    ext x; rw [mem_comap, ← φ.commutes x]; exact SetLike.ext_iff.mp hBN_L (algebraMap E₂ LE₂ x)
  let θN : N := φ θL
  have hθN_BN : θN ∈ BN := by
    change φ.toRingHom θL ∈ BN; rw [← mem_comap, hBN_L]; exact mem_comap.mpr hθB
  have hP₀_eval : aeval θN (P₀.map ((algebraMap E₂ N).comp
      ((algebraMap k E₂).comp (B.comap (algebraMap k Ω)).subtype))) = 0 := by
    have h1 : P₀.map ((algebraMap E₂ N).comp
        ((algebraMap k E₂).comp (B.comap (algebraMap k Ω)).subtype)) =
        ((minpoly k θ).map (algebraMap k E₂)).map (algebraMap E₂ N) := by
      rw [← hP₀_mp, Polynomial.map_map, Polynomial.map_map]; rfl
    rw [h1, aeval_map_algebraMap]
    change aeval (φ θL) ((minpoly k θ).map (algebraMap k E₂)) = 0
    rw [Polynomial.aeval_algHom_apply φ θL, hθL_aeval, map_zero]
  have hdeg_le := natDegree_minpoly_fixedField_le (B.comap (algebraMap k Ω)) B_E₂ BN
    (by ext x; rfl) hBN_E₂ hθN_BN P₀ hP₀_mon hP₀_eval hP₀_sep
  let Kd := IntermediateField.fixedField (BN.decompositionSubgroup E₂)
  let M := φ.fieldRange ⊔ Kd
  have hφ_range : φ.fieldRange = E₂⟮θN⟯ := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      let S' : IntermediateField E₂ LE₂ :=
        { toSubalgebra := (E₂⟮θN⟯).toSubalgebra.comap φ
          inv_mem' := fun {z} hz ↦ by change φ z⁻¹ ∈ E₂⟮θN⟯; rw [map_inv₀]; exact inv_mem hz }
      have htop_S' : E₂⟮θL⟯ ≤ S' := IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.mem_adjoin_simple_self E₂ θN)
      rw [hLE₂_top] at htop_S'; exact htop_S' IntermediateField.mem_top
    · rw [IntermediateField.adjoin_simple_le_iff]; exact ⟨θL, rfl⟩
  have hrel_M : IntermediateField.relfinrank Kd M = (minpoly Kd θN).natDegree := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le (le_sup_right : Kd ≤ M),
      (IntermediateField.equivOfEq
        (extendScalars_sup_eq_adjoin_simple φ.fieldRange Kd hφ_range)).toLinearEquiv.finrank_eq,
      IntermediateField.adjoin.finrank (IsGalois.integral Kd θN)]
  let kv_N := BN.residueSubfield (algebraMap E₂ N)
  let Φv := BN.residueIntermediateField φ.fieldRange
  let Mv := BN.residueIntermediateField M
  let θbar_N : ResidueField BN := residue BN ⟨θN, hθN_BN⟩
  have hθbar_Φ : θbar_N ∈ Φv :=
    (BN.mem_residueIntermediateField_iff φ.fieldRange).mpr ⟨⟨θN, ⟨θL, rfl⟩⟩, hθN_BN, rfl⟩
  have _ : FiniteDimensional E₂ φ.fieldRange :=
    (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finiteDimensional
  have _ : FiniteDimensional ↥kv_N ↥Φv :=
    residue_intermediateField_finiteDimensional BN φ.fieldRange
  have _ : FiniteDimensional ↥kv_N ↥Mv := residue_intermediateField_finiteDimensional BN M
  have _ : Algebra.IsIntegral ↥kv_N ↥Φv := Algebra.IsIntegral.of_finite ↥kv_N ↥Φv
  let θbar_sub_Φ : ↥Φv := ⟨θbar_N, hθbar_Φ⟩
  have hfin_adj_le : Module.finrank ↥kv_N (↥kv_N)⟮θbar_sub_Φ⟯ ≤ Module.finrank ↥kv_N ↥Φv :=
    Submodule.finrank_le ((↥kv_N)⟮θbar_sub_Φ⟯.toSubalgebra.toSubmodule)
  have hfin_Φv_Mv : Module.finrank ↥kv_N ↥Φv ≤ Module.finrank ↥kv_N ↥Mv :=
    Submodule.finrank_mono (show Φv.toSubalgebra.toSubmodule ≤ Mv.toSubalgebra.toSubmodule from
      BN.residueIntermediateField_mono (le_sup_left : φ.fieldRange ≤ M))
  have hfin_Mv_rel : Module.finrank ↥kv_N ↥Mv ≤ IntermediateField.relfinrank Kd M := by
    rw [← IntermediateField.relfinrank_bot_left,
      ← residueIntermediateField_fixedField_decompositionSubgroup (F := E₂) BN,
      IntermediateField.relfinrank_eq_finrank_of_le (le_sup_right : Kd ≤ M)]
    exact BN.residue_relfinrank_le (le_sup_right : Kd ≤ M)
  have hfin_adj_eq : Module.finrank ↥kv_N (↥kv_N)⟮θbar_sub_Φ⟯ = Module.finrank ↥kv_N ↥Φv := by
    have hdeg_adj :
        Module.finrank ↥kv_N (↥kv_N)⟮θbar_sub_Φ⟯ = (minpoly ↥kv_N θbar_N).natDegree := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θbar_sub_Φ),
        ← minpoly.algebraMap_eq Φv.val.injective θbar_sub_Φ]
      rfl
    have hdeg_le' : (minpoly Kd θN).natDegree ≤ (minpoly ↥kv_N θbar_N).natDegree := hdeg_le
    omega
  have hΦ_top : (↥kv_N)⟮θbar_sub_Φ⟯ = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_le _root_.le_top
      ((IntermediateField.finrank_top' (F := ↥kv_N) (E := ↥Φv)).trans hfin_adj_eq.symm |>.le)
  have hL_le_adj := transfer_residue_adjoin_top B E₂ L hE₂L φ BN hBN_L θ
    ((le_sup_left : E₁ ≤ L) hθ₁) hθB hθN_BN hθbar_Φ hΦ_top
  refine hL_le_adj.trans fun r hr ↦ ?_
  have hθ_E₁v :
      residue B ⟨θ, hθB⟩ ∈ B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂ :=
    (le_sup_left : B.residueIntermediateField E₁ ≤
      B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂)
      ((B.mem_residueIntermediateField_iff E₁).mpr ⟨⟨θ, hθ₁⟩, hθB, rfl⟩)
  exact (IntermediateField.adjoin_simple_le_iff.mpr hθ_E₁v :
    IntermediateField.adjoin ↥(B.residueIntermediateField E₂) {residue B ⟨θ, hθB⟩} ≤
      IntermediateField.extendScalars le_sup_right) hr

/-- **Full-inertia separable residue compositum (`ValuationSubring`).** Inside an ambient valued
field `(Ω, B)` over `k`, if `E₁ / k` is finite with `[E₁v : kv] = [E₁ : k]` and separable
residue extension `E₁v / kv`, then `(E₁ ⊔ E₂)v = E₁v ⊔ E₂v` for every intermediate field `E₂` of
`Ω / k`. -/
theorem residueIntermediateField_sup_eq_sup {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (B : ValuationSubring Ω) (E₁ E₂ : IntermediateField k Ω) [FiniteDimensional k E₁]
    (hfull : IntermediateField.relfinrank (B.residueIntermediateField ⊥)
      (B.residueIntermediateField E₁) = Module.finrank k E₁)
    (hsep : Algebra.IsSeparable ↥(B.residueSubfield (algebraMap k Ω))
      ↥(B.residueIntermediateField E₁)) :
    B.residueIntermediateField (E₁ ⊔ E₂) =
      B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂ := by
  refine le_antisymm ?_ (B.sup_residueIntermediateField_le E₁ E₂)
  obtain ⟨θ, hθ₁, hθB, P₀, hE₁_eq, hP₀_mon, hP₀_mp, hP_sep, hP₀_sep⟩ :=
    exists_full_inertia_primitive B E₁ hfull hsep
  let L : IntermediateField k Ω := E₁ ⊔ E₂
  let LE₂ : IntermediateField E₂ Ω := IntermediateField.extendScalars (le_sup_right : E₂ ≤ L)
  have hLE₂_ext : LE₂ = E₂⟮θ⟯ := extendScalars_sup_eq_adjoin_simple E₁ E₂ hE₁_eq
  let θL : LE₂ := ⟨θ, (le_sup_left : E₁ ≤ L) hθ₁⟩
  have hLE₂_top : E₂⟮θL⟯ = ⊤ := by
    refine le_antisymm _root_.le_top fun ⟨x, hx⟩ _ ↦ ?_
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff E₂ x).mp (hLE₂_ext ▸ hx)
    have haev : ∀ R : E₂[X], (aeval θL R : Ω) = aeval θ R := fun R ↦ by
      change LE₂.val.toRingHom (eval₂ (algebraMap E₂ LE₂) θL R) = eval₂ (algebraMap E₂ Ω) θ R
      rw [Polynomial.hom_eval₂]; rfl
    refine (IntermediateField.mem_adjoin_simple_iff E₂ ⟨x, hx⟩).mpr ⟨r, s, Subtype.ext ?_⟩
    change x = (aeval θL r / aeval θL s : Ω); rw [haev r, haev s]; exact hrs
  let PE₂ : E₂[X] := (minpoly k θ).map (algebraMap k E₂)
  have hPE₂_sep : PE₂.Separable := hP_sep.map
  have hθL_aeval : aeval θL PE₂ = 0 := Subtype.ext <| by
    change LE₂.val.toRingHom (eval₂ (algebraMap E₂ LE₂) θL PE₂) = 0
    rw [Polynomial.hom_eval₂,
      show LE₂.val.toRingHom.comp (algebraMap E₂ LE₂) = algebraMap E₂ Ω from rfl,
      eval₂_map]
    exact minpoly.aeval k θ
  have hP_mon : (minpoly k θ).Monic := by rw [← hP₀_mp]; exact hP₀_mon.map _
  have hθL_int : IsIntegral E₂ θL := ⟨PE₂, hP_mon.map _, hθL_aeval⟩
  have _ : FiniteDimensional E₂ E₂⟮θL⟯ := IntermediateField.adjoin.finiteDimensional hθL_int
  have _ : FiniteDimensional E₂ LE₂ :=
    ((IntermediateField.topEquiv (F := E₂) (E := LE₂)).symm.trans
      (IntermediateField.equivOfEq hLE₂_top.symm)).symm.toLinearEquiv.finiteDimensional
  let N := PE₂.SplittingField
  have _ : FiniteDimensional E₂ N := Polynomial.IsSplittingField.finiteDimensional N PE₂
  have _ : IsGalois E₂ N := IsGalois.of_separable_splitting_field hPE₂_sep
  have hq_splits : ((minpoly E₂ θL).map (algebraMap E₂ N)).Splits :=
    (Polynomial.IsSplittingField.splits N PE₂).of_dvd (Polynomial.map_ne_zero hPE₂_sep.ne_zero)
      (Polynomial.map_dvd _ (minpoly.dvd E₂ θL hθL_aeval))
  have hq_deg : ((minpoly E₂ θL).map (algebraMap E₂ N)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap E₂ N).injective]
    exact (minpoly.degree_pos hθL_int).ne'
  obtain ⟨r₀, hr₀⟩ := hq_splits.exists_eval_eq_zero hq_deg
  rw [eval_map_algebraMap] at hr₀
  let φ : LE₂ →ₐ[E₂] N :=
    ((IntermediateField.adjoin.powerBasis hθL_int).lift r₀ (by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
      exact hr₀)).comp
      ((IntermediateField.equivOfEq hLE₂_top.symm).toAlgHom.comp
        IntermediateField.topEquiv.symm.toAlgHom)
  exact residueIntermediateField_sup_eq_sup_aux B E₁ E₂ θ hθ₁ hθB P₀ hP₀_mon hP₀_mp hP₀_sep
    φ hLE₂_top hθL_aeval

/-- When `E₁v` and `E₂v` are linearly disjoint over `kv` alongside the full-inertia separability
hypotheses of `residueIntermediateField_sup_eq_sup`, the compositum residue degree satisfies
`[(E₁ ⊔ E₂)v : E₂v] = [E₁ : k]`. -/
theorem residue_relfinrank_sup_eq_of_linearDisjoint {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] (B : ValuationSubring Ω) (E₁ E₂ : IntermediateField k Ω)
    [FiniteDimensional k E₁]
    (hfull : IntermediateField.relfinrank (B.residueIntermediateField ⊥)
      (B.residueIntermediateField E₁) = Module.finrank k E₁)
    (hsep : Algebra.IsSeparable ↥(B.residueSubfield (algebraMap k Ω))
      ↥(B.residueIntermediateField E₁))
    (hdisj : (B.residueIntermediateField E₁).LinearDisjoint (B.residueIntermediateField E₂)) :
    IntermediateField.relfinrank (B.residueIntermediateField E₂)
        (B.residueIntermediateField (E₁ ⊔ E₂)) =
      Module.finrank k E₁ := by
  rw [B.residueIntermediateField_sup_eq_sup E₁ E₂ hfull hsep]
  have _ : FiniteDimensional ↥(B.residueSubfield (algebraMap k Ω))
      ↥(B.residueIntermediateField E₁) := residue_intermediateField_finiteDimensional B E₁
  have _ : Algebra.IsAlgebraic ↥(B.residueSubfield (algebraMap k Ω))
      ↥(B.residueIntermediateField E₁) := Algebra.IsAlgebraic.of_finite _ _
  let Sadj := IntermediateField.adjoin ↥(B.residueIntermediateField E₂)
    ((B.residueIntermediateField E₁ : Set (ResidueField B)))
  have hadj : IntermediateField.extendScalars
      (le_sup_right : B.residueIntermediateField E₂ ≤
        B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂) = Sadj := by
    apply le_antisymm
    · intro x hx
      let S : IntermediateField ↥(B.residueSubfield (algebraMap k Ω)) (ResidueField B) :=
        Sadj.restrictScalars ↥(B.residueSubfield (algebraMap k Ω))
      exact (sup_le (fun y hy ↦ IntermediateField.subset_adjoin _ _ hy)
        (fun y hy ↦ IntermediateField.algebraMap_mem Sadj ⟨y, hy⟩) :
          B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂ ≤ S) hx
    · exact IntermediateField.adjoin_le_iff.mpr fun y hy ↦
        (le_sup_left : B.residueIntermediateField E₁ ≤
          B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂) hy
  rw [IntermediateField.relfinrank_eq_finrank_of_le (le_sup_right :
      B.residueIntermediateField E₂ ≤
        B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂)]
  have hfin_eq : Module.finrank ↥(B.residueIntermediateField E₂)
        ↥(IntermediateField.extendScalars (le_sup_right : B.residueIntermediateField E₂ ≤
          B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂)) =
      Module.finrank ↥(B.residueSubfield (algebraMap k Ω))
        ↥(B.residueIntermediateField E₁) := by
    rw [Module.finrank, Module.finrank, (IntermediateField.equivOfEq hadj).toLinearEquiv.rank_eq,
      hdisj.adjoin_rank_eq_rank_left_of_isAlgebraic_left]
  rw [hfin_eq, ← IntermediateField.relfinrank_bot_left, ← B.residueIntermediateField_bot (k := k),
    hfull]

end FullInertiaCompositum

end ValuationSubring

namespace AddValuation

section FullInertiaCompositum

/-- Additive valuation companion to `ValuationSubring.residueIntermediateField_sup_eq_sup`. -/
theorem residueIntermediateField_sup_eq_sup {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (w : AddValuation Ω (WithTop Γ))
    (E₁ E₂ : IntermediateField k Ω) [FiniteDimensional k E₁]
    (hfull : IntermediateField.relfinrank (w.residueIntermediateField ⊥)
      (w.residueIntermediateField E₁) = Module.finrank k E₁)
    (hsep : Algebra.IsSeparable ↥(w.residueSubfield (algebraMap k Ω))
      ↥(w.residueIntermediateField E₁)) :
    w.residueIntermediateField (E₁ ⊔ E₂) =
      w.residueIntermediateField E₁ ⊔ w.residueIntermediateField E₂ :=
  w.valuationSubring.residueIntermediateField_sup_eq_sup E₁ E₂ hfull hsep

/-- Companion to `ValuationSubring.residue_relfinrank_sup_eq_of_linearDisjoint` for
`AddValuation`. -/
theorem residue_relfinrank_sup_eq_of_linearDisjoint {k Ω Γ : Type*} [Field k] [Field Ω]
    [Algebra k Ω] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) (E₁ E₂ : IntermediateField k Ω) [FiniteDimensional k E₁]
    (hfull : IntermediateField.relfinrank (w.residueIntermediateField ⊥)
      (w.residueIntermediateField E₁) = Module.finrank k E₁)
    (hsep : Algebra.IsSeparable ↥(w.residueSubfield (algebraMap k Ω))
      ↥(w.residueIntermediateField E₁))
    (hdisj : (w.residueIntermediateField E₁).LinearDisjoint (w.residueIntermediateField E₂)) :
    IntermediateField.relfinrank (w.residueIntermediateField E₂)
        (w.residueIntermediateField (E₁ ⊔ E₂)) =
      Module.finrank k E₁ :=
  w.valuationSubring.residue_relfinrank_sup_eq_of_linearDisjoint E₁ E₂ hfull hsep hdisj

end FullInertiaCompositum

end AddValuation

namespace ValuationSubring

section Witnesses

/-- Concrete full-inertia separable residue compositum witness: whenever an extension `Ω` of
`ℚ` carries a valuation subring `B` over `ratFiveValuationSubring` and a finite subextension
`E₁ / ℚ` with full residue degree `[E₁v : ℚv] = [E₁ : ℚ]` and separable residue extension
`E₁v / ℚv` (for instance `ℚ(√2)` over `ℤ_{(5)}`, which has residue degree `2` over `𝔽_5`), then
for every intermediate field `E₂` of `Ω / ℚ` whose residue field `E₂v` is linearly disjoint from
`E₁v` over `ℚv`, `(E₁ ⊔ E₂)v = E₁v ⊔ E₂v` and `[(E₁ ⊔ E₂)v : E₂v] = [E₁ : ℚ]`; moreover such a
non-trivial `Ω = ℚ(√2)` with `E₁ = ⊤` and `E₂ = ⊥` exists with `[E₁ : ℚ] = 2`. -/
theorem fullInertia_compositum_witness :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ Ω) (B : ValuationSubring Ω)
      (E₁ : IntermediateField ℚ Ω) (_ : FiniteDimensional ℚ E₁),
      B.comap (algebraMap ℚ Ω) = ratFiveValuationSubring ∧
      Module.finrank ℚ E₁ = 2 ∧
      IntermediateField.relfinrank (B.residueIntermediateField ⊥)
        (B.residueIntermediateField E₁) = 2 ∧
      Algebra.IsSeparable ↥(B.residueSubfield (algebraMap ℚ Ω))
        ↥(B.residueIntermediateField E₁) ∧
      ∀ E₂ : IntermediateField ℚ Ω,
        B.residueIntermediateField (E₁ ⊔ E₂) =
          B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂ ∧
        ((B.residueIntermediateField E₁).LinearDisjoint (B.residueIntermediateField E₂) →
          IntermediateField.relfinrank (B.residueIntermediateField E₂)
            (B.residueIntermediateField (E₁ ⊔ E₂)) = 2) := by
  obtain ⟨h_irr, ⟨⟨B, hAB⟩, hprop⟩⟩ := inertia_witness_ratFiveValuationSubring_adjoinRoot_two
  let _ : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) := ⟨h_irr⟩
  let Ω := AdjoinRoot (X ^ 2 - C 2 : ℚ[X])
  have hfd_Ω : FiniteDimensional ℚ Ω := (AdjoinRoot.powerBasis h_irr.ne_zero).finite
  have hfin_Ω : Module.finrank ℚ Ω = 2 := by
    rw [(AdjoinRoot.powerBasis h_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]; compute_degree!
  have _ : ratFiveValuationSubring.valuation.HasExtension B.valuation :=
    (ratFiveValuationSubring.hasExtension_valuation_iff B).mpr (mem_extensions_iff.mpr hAB)
  obtain ⟨_, _, hf2, _, _, _, hyB, hadjO⟩ := hprop B
  have hfin_top : Module.finrank ℚ (⊤ : IntermediateField ℚ Ω) = 2 :=
    (IntermediateField.finrank_top' (F := ℚ) (E := Ω)).trans hfin_Ω
  let O := ratFiveValuationSubring
  let e1 : ResidueField O ≃+* ↥(B.residueSubfield (algebraMap ℚ Ω)) :=
    (ResidueField.mapEquiv (ringEquivOfEq hAB.symm)).trans
      (B.residueFieldEquivResidueSubfield (algebraMap ℚ Ω))
  have hcomm1 : (algebraMap ↥(B.residueSubfield (algebraMap ℚ Ω)) (ResidueField B)).comp
      e1.toRingHom =
      (RingEquiv.refl _).toRingHom.comp (algebraMap (ResidueField O) (ResidueField B)) := by
    apply RingHom.ext; intro r; obtain ⟨a, rfl⟩ := residue_surjective r
    change B.residueEmbed (algebraMap ℚ Ω) (residue _ ⟨a.1, hAB.symm ▸ a.2⟩) =
      algebraMap (ResidueField O) (ResidueField B) (residue O a)
    rw [residueEmbed_residue, ResidueField.algebraMap_residue]; rfl
  have hrank_res : Module.finrank ↥(B.residueSubfield (algebraMap ℚ Ω)) (ResidueField B) = 2 := by
    rw [← Algebra.finrank_eq_of_equiv_equiv e1 (RingEquiv.refl _) hcomm1, ← residueDegree_def]
    exact hf2
  have hfull :
      IntermediateField.relfinrank (B.residueIntermediateField (⊥ : IntermediateField ℚ Ω))
        (B.residueIntermediateField ⊤) = Module.finrank ℚ (⊤ : IntermediateField ℚ Ω) := by
    rw [B.residueIntermediateField_bot, IntermediateField.relfinrank_bot_left,
      B.residueIntermediateField_top]
    have htop_rank : Module.finrank ↥(B.residueSubfield (algebraMap ℚ Ω))
        ↥(⊤ : IntermediateField ↥(B.residueSubfield (algebraMap ℚ Ω)) (ResidueField B)) = 2 := by
      rw [IntermediateField.finrank_top']; exact hrank_res
    exact htop_rank.trans hfin_top.symm
  have hfull2 :
      IntermediateField.relfinrank (B.residueIntermediateField (⊥ : IntermediateField ℚ Ω))
        (B.residueIntermediateField ⊤) = 2 := hfull.trans hfin_top
  have hsep : Algebra.IsSeparable ↥(B.residueSubfield (algebraMap ℚ Ω))
      ↥(B.residueIntermediateField (⊤ : IntermediateField ℚ Ω)) := by
    let y : Ω := AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X])
    let ybar : ResidueField B := residue B ⟨y, hyB⟩
    have hy2 : y ^ 2 = algebraMap ℚ Ω 2 := sub_eq_zero.mp <| by
      have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X])
      simpa [y, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] using h0
    have h2O : (2 : ℚ) ∈ O := mem_ratFiveValuationSubring_iff.mpr (by decide)
    have hu2 : IsUnit (⟨2, h2O⟩ : O) := by
      have h2inv : (2⁻¹ : ℚ) ∈ O := by rw [mem_ratFiveValuationSubring_iff]; norm_num
      exact isUnit_iff_exists_inv.mpr ⟨⟨2⁻¹, h2inv⟩, Subtype.ext (by norm_num)⟩
    have h2res_ne : residue O ⟨2, h2O⟩ ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr hu2
    have hchar2 : ((2 : ℕ) : ResidueField O) ≠ 0 := by
      rwa [← map_natCast (residue O) 2]
    have hsep_ybar : IsSeparable (ResidueField O) ybar := by
      have hp_sep : (X ^ 2 - C (residue O ⟨2, h2O⟩) : (ResidueField O)[X]).Separable :=
        separable_X_pow_sub_C _ hchar2 h2res_ne
      have haev : aeval ybar (X ^ 2 - C (residue O ⟨2, h2O⟩)) = 0 := by
        rw [aeval_sub, aeval_X_pow, aeval_C, ← map_pow (residue B),
          (Subtype.ext hy2 : (⟨y, hyB⟩ : B) ^ 2 = algebraMap O B ⟨2, h2O⟩),
          ResidueField.algebraMap_residue, sub_self]
      exact hp_sep.of_dvd (minpoly.dvd (ResidueField O) ybar haev)
    have hsep_adj : Algebra.IsSeparable (ResidueField O)
        ↥(IntermediateField.adjoin (ResidueField O) ({ybar} : Set (ResidueField B))) :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (ResidueField O)
        (ResidueField B)).mpr hsep_ybar
    have hsep_res : Algebra.IsSeparable (ResidueField O) (ResidueField B) :=
      AlgEquiv.Algebra.isSeparable ((IntermediateField.equivOfEq hadjO).trans
        IntermediateField.topEquiv)
    let e2 : ResidueField B ≃+* ↥(B.residueIntermediateField (⊤ : IntermediateField ℚ Ω)) :=
      ((IntermediateField.equivOfEq B.residueIntermediateField_top).trans
        IntermediateField.topEquiv).symm.toRingEquiv
    have hcomm2 : (algebraMap ↥(B.residueSubfield (algebraMap ℚ Ω))
        ↥(B.residueIntermediateField (⊤ : IntermediateField ℚ Ω))).comp e1.toRingHom =
        e2.toRingHom.comp (algebraMap (ResidueField O) (ResidueField B)) := by
      apply RingHom.ext; intro r; apply Subtype.ext
      exact RingHom.ext_iff.mp hcomm1 r
    exact Algebra.IsSeparable.of_equiv_equiv e1 e2 hcomm2
  refine ⟨Ω, inferInstance, inferInstance, B, ⊤, inferInstance, hAB, hfin_top, hfull2, hsep,
    fun E₂ ↦ ⟨B.residueIntermediateField_sup_eq_sup ⊤ E₂ hfull hsep, fun hdisj ↦
      (B.residue_relfinrank_sup_eq_of_linearDisjoint ⊤ E₂ hfull hsep hdisj).trans hfin_top⟩⟩

end Witnesses

end ValuationSubring
