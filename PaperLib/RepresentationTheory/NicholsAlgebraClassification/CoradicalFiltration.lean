module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coalgebra Wedge Product, Coradical Filtration, and Dual-Algebra Non-Degeneracy

Foundations (under standard Lean axioms) for the coradical filtration of a coalgebra and bialgebra
over a field `K`:
the coalgebra wedge product `coalgebraWedge`, its associativity, the chain tensor-intersection
lemma, coalgebra and algebra filtration stability, stabilization in finite dimensions, and the
dual-convolution-algebra Nakayama proof that `C₀ < C₀ ∧ C₀` whenever `C₀ ≠ ⊤` contains all simple
subcoalgebras of a finite-dimensional coalgebra `C`.

## Main declarations

- `coalgebraWedge`, `coalgebraWedge_mono`, `coalgebraWedge_assoc`: wedge product of subspaces in a
  coalgebra over a field.
- `coradicalFiltration`, `coradicalFiltration_mono`, `coradicalFiltration_add_succ`,
  `coradicalFiltration_comul_mem`, `coradicalFiltration_mul_mem`,
  `exists_coradicalFiltration_stabilizes`: recursive coradical filtration and its coalgebra,
  algebra, and finite-dimensional stabilization properties.
- `coradicalFiltration_zero_lt_one`: if `C₀ ≠ ⊤` is a subcoalgebra of a finite-dimensional
  coalgebra `C` containing all simple subcoalgebras, then `C₀ < coalgebraWedge C₀ C₀`.

## Source correspondence

- Standard coalgebra theory (Sweedler *Hopf Algebras*, §9.0; Montgomery *Hopf Algebras and Their
  Actions on Rings*, §5.2), supplying the filtration step for
  `NicholsAlgebra.andruskiewitsch_schneider_pointed_coradical_eq_top`.
-/

@[expose] public section

open scoped TensorProduct

namespace NicholsAlgebra

/-! ### 1. Tensor Product Kernel and Chain Intersection Lemmas over a Field -/

section TensorLinearAlgebra

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private lemma exists_proj_of_submodule (U : Submodule K M) :
    ∃ (C : Submodule K M) (p : M →ₗ[K] M),
      IsCompl U C ∧ (∀ x, p x ∈ U) ∧ (∀ x, x - p x ∈ C) ∧ (∀ x ∈ U, p x = x) ∧
      Function.Injective (U.mkQ.comp C.subtype) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  let p : M →ₗ[K] M := U.subtype.comp (U.projectionOnto C hC)
  refine ⟨C, p, hC, fun x ↦ (U.projectionOnto C hC x).2, fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have hsum := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hC) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.id_apply] at hsum
    have hsub : x - p x = (C.projectionOnto U hC.symm x : M) := by
      change x - (U.projectionOnto C hC x : M) = _
      exact sub_eq_of_eq_add' hsum.symm
    rw [hsub]
    exact (C.projectionOnto U hC.symm x).2
  · change (U.projectionOnto C hC x : M) = x
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨x, hx⟩)
  · rw [injective_iff_map_eq_zero]
    intro c hc
    have hmem : (c : M) ∈ U ⊓ C := ⟨(Submodule.Quotient.mk_eq_zero U).mp hc, c.2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem

/-- Over a field, `ker(U.mkQ ⊗ id_N) = range(U.subtype ⊗ id_N)`. -/
theorem mem_ker_mkQ_rTensor_iff (U : Submodule K M) (t : M ⊗[K] N) :
    U.mkQ.rTensor N t = 0 ↔ t ∈ LinearMap.range (U.subtype.rTensor N) := by
  refine ⟨fun ht ↦ ?_, ?_⟩
  · obtain ⟨C, p, _, hpU, hqC, _, hinj⟩ := exists_proj_of_submodule U
    let q : M →ₗ[K] M := LinearMap.id - p
    have hsplit : t = (p.rTensor N) t + (q.rTensor N) t := by
      have hpq : p + q = LinearMap.id := add_sub_cancel p LinearMap.id
      have h := LinearMap.congr_fun (congrArg (LinearMap.rTensor N) hpq) t
      simpa [LinearMap.rTensor_add] using h.symm
    have hpt : (p.rTensor N) t ∈ LinearMap.range (U.subtype.rTensor N) := by
      refine ⟨((p.codRestrict U hpU).rTensor N) t, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl
    have hqt0 : (q.rTensor N) t = 0 := by
      have hmk : U.mkQ.rTensor N ((q.rTensor N) t) = 0 := by
        have hmkp : U.mkQ.rTensor N ((p.rTensor N) t) = 0 := by
          obtain ⟨s, hs⟩ := hpt
          rw [← hs, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
          have h0 : U.mkQ.comp U.subtype = 0 := by
            ext ⟨x, hx⟩; exact (Submodule.Quotient.mk_eq_zero U).mpr hx
          rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]
        have hsum := congrArg (U.mkQ.rTensor N) hsplit
        rw [map_add, ht, hmkp, zero_add] at hsum
        exact hsum.symm
      let qc : M →ₗ[K] C := q.codRestrict C hqC
      have hfactor : (q.rTensor N) t = (C.subtype.rTensor N) ((qc.rTensor N) t) := by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl
      rw [hfactor] at hmk ⊢
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp] at hmk
      have hinjT : Function.Injective ((U.mkQ.comp C.subtype).rTensor N) :=
        Module.Flat.rTensor_preserves_injective_linearMap _ hinj
      have hz : (qc.rTensor N) t = 0 := hinjT (hmk.trans (map_zero _).symm)
      rw [hz, map_zero]
    rw [hsplit, hqt0, add_zero]
    exact hpt
  · rintro ⟨s, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have h0 : U.mkQ.comp U.subtype = 0 := by
      ext ⟨x, hx⟩; exact (Submodule.Quotient.mk_eq_zero U).mpr hx
    rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- Over a field, `ker(id_M ⊗ W.mkQ) = range(id_M ⊗ W.subtype)`. -/
theorem mem_ker_mkQ_lTensor_iff (W : Submodule K N) (t : M ⊗[K] N) :
    W.mkQ.lTensor M t = 0 ↔ t ∈ LinearMap.range (W.subtype.lTensor M) := by
  have hcomm : W.mkQ.lTensor M t = 0 ↔ W.mkQ.rTensor M (TensorProduct.comm K M N t) = 0 := by
    have h1 : TensorProduct.comm K M (N ⧸ W) (W.mkQ.lTensor M t) =
        W.mkQ.rTensor M (TensorProduct.comm K M N t) := by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [← h1]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ (TensorProduct.comm K M (N ⧸ W)).injective
      (h.trans (map_zero _).symm)⟩
  rw [hcomm, mem_ker_mkQ_rTensor_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨TensorProduct.comm K W M s, ?_⟩,
    fun ⟨s, hs⟩ ↦ ⟨TensorProduct.comm K M W s, ?_⟩⟩
  · apply (TensorProduct.comm K M N).injective
    rw [← hs]
    clear hs
    induction s using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  · rw [← hs]
    clear hs
    induction s using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Over a field, `t ∈ range(U ⊗ id)` and `t ∈ range(id ⊗ W)` implies `t ∈ range(U ⊗ W)`. -/
theorem mem_range_map_subtype_of_mem_left_right (U : Submodule K M) (W : Submodule K N)
    {t : M ⊗[K] N} (hU : U.mkQ.rTensor N t = 0) (hW : W.mkQ.lTensor M t = 0) :
    t ∈ LinearMap.range (TensorProduct.map U.subtype W.subtype) := by
  obtain ⟨t₁, rfl⟩ := (mem_ker_mkQ_rTensor_iff U t).mp hU
  have h1 : (U.subtype.rTensor (N ⧸ W)) (W.mkQ.lTensor U t₁) = 0 := by
    have hcomp : (U.subtype.rTensor (N ⧸ W)).comp (W.mkQ.lTensor U) =
        (W.mkQ.lTensor M).comp (U.subtype.rTensor N) := by
      apply TensorProduct.ext'; intro _ _; rfl
    rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply, hW]
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap U.subtype Subtype.val_injective
    (M := N ⧸ W)
  have hW1 : W.mkQ.lTensor U t₁ = 0 := hinj (h1.trans (map_zero _).symm)
  obtain ⟨t₂, rfl⟩ := (mem_ker_mkQ_lTensor_iff W t₁).mp hW1
  refine ⟨t₂, ?_⟩
  rw [← LinearMap.comp_apply]
  congr 1; apply TensorProduct.ext'; intro _ _; rfl

/-- Over a field, `ker(U.mkQ ⊗ W.mkQ) = range(U.subtype ⊗ id) ⊔ range(id ⊗ W.subtype)`. -/
theorem mem_ker_map_mkQ_iff (U : Submodule K M) (W : Submodule K N) (t : M ⊗[K] N) :
    TensorProduct.map U.mkQ W.mkQ t = 0 ↔
      t ∈ LinearMap.range (U.subtype.rTensor N) ⊔ LinearMap.range (W.subtype.lTensor M) := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · obtain ⟨C, p, _, hpU, hqC, _, hinjC⟩ := exists_proj_of_submodule U
    obtain ⟨D, r, _, hrW, hsD, _, hinjD⟩ := exists_proj_of_submodule W
    let q : M →ₗ[K] M := LinearMap.id - p
    let s : N →ₗ[K] N := LinearMap.id - r
    have hsplit : t = (p.rTensor N) t + TensorProduct.map q r t + TensorProduct.map q s t := by
      have hpq : p + q = LinearMap.id := add_sub_cancel p LinearMap.id
      have hrs : r + s = LinearMap.id := add_sub_cancel r LinearMap.id
      have hid : TensorProduct.map (p + q) (r + s) = LinearMap.id := by
        rw [hpq, hrs, TensorProduct.map_id]
      have hlin := LinearMap.congr_fun hid t
      simp only [TensorProduct.map_add_left, TensorProduct.map_add_right, LinearMap.add_apply,
        LinearMap.id_apply] at hlin
      have hpr : TensorProduct.map p r t + TensorProduct.map p s t = (p.rTensor N) t := by
        rw [← LinearMap.add_apply, ← TensorProduct.map_add_right, hrs]; rfl
      calc t = (TensorProduct.map p r t + TensorProduct.map q r t) +
            (TensorProduct.map p s t + TensorProduct.map q s t) := hlin.symm
        _ = (TensorProduct.map p r t + TensorProduct.map p s t) +
            TensorProduct.map q r t + TensorProduct.map q s t := by abel
        _ = (p.rTensor N) t + TensorProduct.map q r t + TensorProduct.map q s t := by rw [hpr]
    have hpt : (p.rTensor N) t ∈ LinearMap.range (U.subtype.rTensor N) := by
      refine ⟨((p.codRestrict U hpU).rTensor N) t, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl
    have hqrt : TensorProduct.map q r t ∈ LinearMap.range (W.subtype.lTensor M) := by
      refine ⟨TensorProduct.map q (r.codRestrict W hrW) t, ?_⟩
      rw [← LinearMap.comp_apply]
      congr 1; apply TensorProduct.ext'; intro _ _; rfl
    have hmk_p : TensorProduct.map U.mkQ W.mkQ ((p.rTensor N) t) = 0 := by
      obtain ⟨z, hz⟩ := hpt; rw [← hz, ← LinearMap.comp_apply]
      have h0 : TensorProduct.map U.mkQ W.mkQ ∘ₗ U.subtype.rTensor N = 0 := by
        apply TensorProduct.ext'; intro ⟨u, hu⟩ _
        simp [(Submodule.Quotient.mk_eq_zero U).mpr hu]
      rw [h0, LinearMap.zero_apply]
    have hmk_qr : TensorProduct.map U.mkQ W.mkQ (TensorProduct.map q r t) = 0 := by
      obtain ⟨z, hz⟩ := hqrt; rw [← hz, ← LinearMap.comp_apply]
      have h0 : TensorProduct.map U.mkQ W.mkQ ∘ₗ W.subtype.lTensor M = 0 := by
        apply TensorProduct.ext'; intro _ ⟨w, hw⟩
        simp [(Submodule.Quotient.mk_eq_zero W).mpr hw]
      rw [h0, LinearMap.zero_apply]
    have hmk_qs : TensorProduct.map U.mkQ W.mkQ (TensorProduct.map q s t) = 0 := by
      have hsum := congrArg (TensorProduct.map U.mkQ W.mkQ) hsplit
      rw [map_add, map_add, ht, hmk_p, hmk_qr, zero_add, zero_add] at hsum
      exact hsum.symm
    let qc : M →ₗ[K] C := q.codRestrict C hqC
    let sd : N →ₗ[K] D := s.codRestrict D hsD
    have hfac : TensorProduct.map q s t =
        TensorProduct.map C.subtype D.subtype (TensorProduct.map qc sd t) := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]; rfl
    rw [hfac] at hmk_qs
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp] at hmk_qs
    have hinjCD :
        Function.Injective (TensorProduct.map (U.mkQ.comp C.subtype) (W.mkQ.comp D.subtype)) :=
      TensorProduct.map_injective_of_flat_flat _ _ hinjC hinjD
    have hz : TensorProduct.map qc sd t = 0 := hinjCD (hmk_qs.trans (map_zero _).symm)
    rw [hsplit, hfac, hz, map_zero, add_zero]
    exact Submodule.add_mem_sup hpt hqrt
  · rcases Submodule.mem_sup.mp ht with ⟨t₁, ⟨s₁, rfl⟩, t₂, ⟨s₂, rfl⟩, rfl⟩
    rw [map_add]
    have h1 : TensorProduct.map U.mkQ W.mkQ (U.subtype.rTensor N s₁) = 0 := by
      rw [← LinearMap.comp_apply]
      have h0 : TensorProduct.map U.mkQ W.mkQ ∘ₗ U.subtype.rTensor N = 0 := by
        apply TensorProduct.ext'; intro ⟨u, hu⟩ _
        simp [(Submodule.Quotient.mk_eq_zero U).mpr hu]
      rw [h0, LinearMap.zero_apply]
    have h2 : TensorProduct.map U.mkQ W.mkQ (W.subtype.lTensor M s₂) = 0 := by
      rw [← LinearMap.comp_apply]
      have h0 : TensorProduct.map U.mkQ W.mkQ ∘ₗ W.subtype.lTensor M = 0 := by
        apply TensorProduct.ext'; intro _ ⟨w, hw⟩
        simp [(Submodule.Quotient.mk_eq_zero W).mpr hw]
      rw [h0, LinearMap.zero_apply]
    rw [h1, h2, add_zero]

/-- Chain tensor-intersection lemma over a field: if `t : M ⊗[K] M` lies in `U_m ⊗ M`,
`M ⊗ V_m`, and `U_i ⊗ M + M ⊗ V_{m-1-i}` for all `i < m`, then `t ∈ ∑_{i=0}^m U_i ⊗ V_{m-i}`. -/
theorem mem_iSup_tensor_range_of_ker {U V : ℕ → Submodule K M} (hU_mono : Monotone U)
    (hV_mono : Monotone V) :
    ∀ (m : ℕ) (t : M ⊗[K] M),
      (U m).mkQ.rTensor M t = 0 →
      (V m).mkQ.lTensor M t = 0 →
      (∀ i < m, TensorProduct.map (U i).mkQ (V (m - 1 - i)).mkQ t = 0) →
      t ∈ ⨆ i ∈ Finset.range (m + 1),
        LinearMap.range (TensorProduct.map (U i).subtype (V (m - i)).subtype) := by
  intro m
  induction m generalizing V with
  | zero =>
    intro t hU hV _
    have hmem := mem_range_map_subtype_of_mem_left_right (U 0) (V 0) hU hV
    exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) hmem)
  | succ m ih =>
    intro t hU hV hmid
    obtain ⟨C, p, _, hpU, hqC, _, hinjC⟩ := exists_proj_of_submodule (U m)
    let q : M →ₗ[K] M := LinearMap.id - p
    let t₁ : M ⊗[K] M := (p.rTensor M) t
    let t₂ : M ⊗[K] M := (q.rTensor M) t
    have hsplit : t = t₁ + t₂ := by
      have hpq : p + q = LinearMap.id := add_sub_cancel p LinearMap.id
      have h := LinearMap.congr_fun (congrArg (LinearMap.rTensor M) hpq) t
      simpa [t₁, t₂, LinearMap.rTensor_add] using h.symm
    have ht₁_Um : t₁ ∈ LinearMap.range ((U m).subtype.rTensor M) := by
      refine ⟨((p.codRestrict (U m) hpU).rTensor M) t, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl
    have ht₁_mkU : (U m).mkQ.rTensor M t₁ = 0 := (mem_ker_mkQ_rTensor_iff (U m) t₁).mpr ht₁_Um
    have ht₂_mkU1 : (U (m + 1)).mkQ.rTensor M t₂ = 0 := by
      have ht₁_mkU1 : (U (m + 1)).mkQ.rTensor M t₁ = 0 := by
        refine (mem_ker_mkQ_rTensor_iff (U (m + 1)) t₁).mpr ?_
        obtain ⟨s, hs⟩ := ht₁_Um
        refine ⟨(Submodule.inclusion (hU_mono (Nat.le_succ m))).rTensor M s, ?_⟩
        rw [← hs, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl
      have hsum := congrArg ((U (m + 1)).mkQ.rTensor M) hsplit
      rw [map_add, hU, ht₁_mkU1, zero_add] at hsum; exact hsum.symm
    have ht₂_V0 : (V 0).mkQ.lTensor M t₂ = 0 := by
      have hmid_m : TensorProduct.map (U m).mkQ (V 0).mkQ t = 0 := by
        have h0 : m + 1 - 1 - m = 0 := by omega
        rw [← h0]; exact hmid m (Nat.lt_succ_self m)
      have h1 : TensorProduct.map (U m).mkQ (V 0).mkQ t₁ = 0 := by
        obtain ⟨s, hs⟩ := ht₁_Um; rw [← hs, ← LinearMap.comp_apply]
        have h0 : TensorProduct.map (U m).mkQ (V 0).mkQ ∘ₗ (U m).subtype.rTensor M = 0 := by
          apply TensorProduct.ext'; intro ⟨u, hu⟩ _
          simp [(Submodule.Quotient.mk_eq_zero (U m)).mpr hu]
        rw [h0, LinearMap.zero_apply]
      have h2 : TensorProduct.map (U m).mkQ (V 0).mkQ t₂ = 0 := by
        have hsum := congrArg (TensorProduct.map (U m).mkQ (V 0).mkQ) hsplit
        rw [map_add, hmid_m, h1, zero_add] at hsum; exact hsum.symm
      let qc : M →ₗ[K] C := q.codRestrict C hqC
      have hfac : t₂ = (C.subtype.rTensor M) ((qc.rTensor M) t) := by
        change (q.rTensor M) t = _; rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl
      rw [hfac] at h2 ⊢
      have hcomp : TensorProduct.map (U m).mkQ (V 0).mkQ ∘ₗ C.subtype.rTensor M =
          ((U m).mkQ.comp C.subtype).rTensor (M ⧸ V 0) ∘ₗ (V 0).mkQ.lTensor C := by
        apply TensorProduct.ext'; intro _ _; rfl
      rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply] at h2
      have hinjT := Module.Flat.rTensor_preserves_injective_linearMap _ hinjC (M := M ⧸ V 0)
      have hz : (V 0).mkQ.lTensor C ((qc.rTensor M) t) = 0 := hinjT (h2.trans (map_zero _).symm)
      have hcomp2 : (V 0).mkQ.lTensor M ∘ₗ C.subtype.rTensor M =
          C.subtype.rTensor (M ⧸ V 0) ∘ₗ (V 0).mkQ.lTensor C := by
        apply TensorProduct.ext'; intro _ _; rfl
      rw [← LinearMap.comp_apply, hcomp2, LinearMap.comp_apply, hz, map_zero]
    have ht₂_mem : t₂ ∈ LinearMap.range (TensorProduct.map (U (m + 1)).subtype (V 0).subtype) :=
      mem_range_map_subtype_of_mem_left_right (U (m + 1)) (V 0) ht₂_mkU1 ht₂_V0
    have ht₂_Vk : ∀ k, (V k).mkQ.lTensor M t₂ = 0 := fun k ↦ by
      refine (mem_ker_mkQ_lTensor_iff (V k) t₂).mpr ?_
      obtain ⟨s, hs⟩ := (mem_ker_mkQ_lTensor_iff (V 0) t₂).mp ht₂_V0
      refine ⟨(Submodule.inclusion (hV_mono (Nat.zero_le k))).lTensor M s, ?_⟩
      rw [← hs, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl
    have ht₁_V : (V (m + 1)).mkQ.lTensor M t₁ = 0 := by
      have hsum := congrArg ((V (m + 1)).mkQ.lTensor M) hsplit
      rw [map_add, hV, ht₂_Vk (m + 1), add_zero] at hsum; exact hsum.symm
    have ht₁_mid : ∀ i < m, TensorProduct.map (U i).mkQ (V (m - 1 - i + 1)).mkQ t₁ = 0 := by
      intro i hi
      have heq : m - 1 - i + 1 = m + 1 - 1 - i := by omega
      rw [heq]
      have hsum := congrArg (TensorProduct.map (U i).mkQ (V (m + 1 - 1 - i)).mkQ) hsplit
      have h2 : TensorProduct.map (U i).mkQ (V (m + 1 - 1 - i)).mkQ t₂ = 0 := by
        have hcomp : TensorProduct.map (U i).mkQ (V (m + 1 - 1 - i)).mkQ =
            (U i).mkQ.rTensor (M ⧸ V (m + 1 - 1 - i)) ∘ₗ (V (m + 1 - 1 - i)).mkQ.lTensor M := by
          apply TensorProduct.ext'; intro _ _; rfl
        rw [hcomp, LinearMap.comp_apply, ht₂_Vk, map_zero]
      rw [map_add, hmid i (Nat.lt_succ_of_lt hi), h2, add_zero] at hsum; exact hsum.symm
    have hV'_mono : Monotone (fun k ↦ V (k + 1)) :=
      fun _ _ h ↦ hV_mono (Nat.add_le_add_right h 1)
    have ht₁_ih := ih hV'_mono t₁ ht₁_mkU ht₁_V ht₁_mid
    have hle : (⨆ i ∈ Finset.range (m + 1),
          LinearMap.range (TensorProduct.map (U i).subtype (V (m - i + 1)).subtype)) ≤
        ⨆ i ∈ Finset.range (m + 2),
          LinearMap.range (TensorProduct.map (U i).subtype (V (m + 1 - i)).subtype) := by
      refine iSup₂_le fun i hi ↦ ?_
      have hilt : i < m + 1 := Finset.mem_range.mp hi
      have hsub : m - i + 1 = m + 1 - i := by omega
      rw [hsub]
      exact le_iSup₂_of_le i (Finset.mem_range.mpr (Nat.lt_succ_of_lt hilt)) le_rfl
    have ht₂_sup : t₂ ∈ ⨆ i ∈ Finset.range (m + 2),
        LinearMap.range (TensorProduct.map (U i).subtype (V (m + 1 - i)).subtype) := by
      refine Submodule.mem_iSup_of_mem (m + 1) (Submodule.mem_iSup_of_mem
        (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1))) ?_)
      have h0 : m + 1 - (m + 1) = 0 := by omega
      rwa [h0]
    rw [hsplit]
    exact Submodule.add_mem _ (hle ht₁_ih) ht₂_sup

end TensorLinearAlgebra

/-! ### 2. Coalgebra Wedge Product and Coradical Filtration -/

section CoradicalFiltrationDefs

variable {K C : Type*} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- The coalgebra wedge product `U ∧ W = ker((π_U ⊗ π_W) ∘ Δ)` of two subspaces of `C`. -/
def coalgebraWedge (U W : Submodule K C) : Submodule K C :=
  LinearMap.ker (TensorProduct.map U.mkQ W.mkQ ∘ₗ Coalgebra.comul (R := K) (A := C))

theorem coalgebraWedge_def (U W : Submodule K C) :
    coalgebraWedge U W =
      LinearMap.ker (TensorProduct.map U.mkQ W.mkQ ∘ₗ Coalgebra.comul (R := K) (A := C)) := rfl

@[simp, grind =]
theorem mem_coalgebraWedge_iff {U W : Submodule K C} {x : C} :
    x ∈ coalgebraWedge U W ↔ TensorProduct.map U.mkQ W.mkQ (Coalgebra.comul (R := K) x) = 0 :=
  Iff.rfl

/-- Membership in `coalgebraWedge U W` is equivalent to `Δ x ∈ U ⊗ C + C ⊗ W`. -/
theorem mem_coalgebraWedge_iff_sup {U W : Submodule K C} {x : C} :
    x ∈ coalgebraWedge U W ↔
      Coalgebra.comul (R := K) x ∈
        LinearMap.range (U.subtype.rTensor C) ⊔ LinearMap.range (W.subtype.lTensor C) :=
  mem_ker_map_mkQ_iff U W (Coalgebra.comul (R := K) x)

/-- Monotonicity of `coalgebraWedge` in both arguments. -/
theorem coalgebraWedge_mono {U₁ U₂ W₁ W₂ : Submodule K C} (hU : U₁ ≤ U₂) (hW : W₁ ≤ W₂) :
    coalgebraWedge U₁ W₁ ≤ coalgebraWedge U₂ W₂ := by
  intro x hx
  rw [mem_coalgebraWedge_iff_sup] at hx ⊢
  have hle : LinearMap.range (U₁.subtype.rTensor C) ⊔ LinearMap.range (W₁.subtype.lTensor C) ≤
      LinearMap.range (U₂.subtype.rTensor C) ⊔ LinearMap.range (W₂.subtype.lTensor C) := by
    refine sup_le_sup ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨(Submodule.inclusion hU).rTensor C s, by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]; rfl⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨(Submodule.inclusion hW).lTensor C s, by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl⟩
  exact hle hx

/-- Associativity of the coalgebra wedge product over a field. -/
theorem coalgebraWedge_assoc (U V W : Submodule K C) :
    coalgebraWedge (coalgebraWedge U V) W = coalgebraWedge U (coalgebraWedge V W) := by
  let fUV : C →ₗ[K] (C ⧸ U) ⊗[K] (C ⧸ V) :=
    TensorProduct.map U.mkQ V.mkQ ∘ₗ Coalgebra.comul (R := K) (A := C)
  let fVW : C →ₗ[K] (C ⧸ V) ⊗[K] (C ⧸ W) :=
    TensorProduct.map V.mkQ W.mkQ ∘ₗ Coalgebra.comul (R := K) (A := C)
  let iUV : (C ⧸ coalgebraWedge U V) →ₗ[K] (C ⧸ U) ⊗[K] (C ⧸ V) :=
    Submodule.liftQ (coalgebraWedge U V) fUV le_rfl
  let iVW : (C ⧸ coalgebraWedge V W) →ₗ[K] (C ⧸ V) ⊗[K] (C ⧸ W) :=
    Submodule.liftQ (coalgebraWedge V W) fVW le_rfl
  have hiUV : Function.Injective iUV :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have hiVW : Function.Injective iVW :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  ext x
  simp only [mem_coalgebraWedge_iff]
  have hL : TensorProduct.map (coalgebraWedge U V).mkQ W.mkQ (Coalgebra.comul (R := K) x) = 0 ↔
      (TensorProduct.assoc K (C ⧸ U) (C ⧸ V) (C ⧸ W))
        (TensorProduct.map fUV W.mkQ (Coalgebra.comul (R := K) x)) = 0 := by
    have hinj := (TensorProduct.assoc K (C ⧸ U) (C ⧸ V) (C ⧸ W)).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap iUV hiUV (M := C ⧸ W))
    have hcomp : iUV.rTensor (C ⧸ W) ∘ₗ TensorProduct.map (coalgebraWedge U V).mkQ W.mkQ =
        TensorProduct.map fUV W.mkQ := by
      apply TensorProduct.ext'; intro _ _; rfl
    have hcomp' := LinearMap.congr_fun hcomp (Coalgebra.comul (R := K) x)
    simp only [LinearMap.comp_apply] at hcomp'
    rw [← hcomp']
    exact ⟨fun h ↦ by rw [h, map_zero, map_zero],
      fun h ↦ hinj (h.trans (by simp only [Function.comp_apply, map_zero]))⟩
  have hR : TensorProduct.map U.mkQ (coalgebraWedge V W).mkQ (Coalgebra.comul (R := K) x) = 0 ↔
      TensorProduct.map U.mkQ fVW (Coalgebra.comul (R := K) x) = 0 := by
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap iVW hiVW (M := C ⧸ U)
    have hcomp : iVW.lTensor (C ⧸ U) ∘ₗ TensorProduct.map U.mkQ (coalgebraWedge V W).mkQ =
        TensorProduct.map U.mkQ fVW := by
      apply TensorProduct.ext'; intro _ _; rfl
    have hcomp' := LinearMap.congr_fun hcomp (Coalgebra.comul (R := K) x)
    simp only [LinearMap.comp_apply] at hcomp'
    rw [← hcomp']
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hinj (h.trans (map_zero _).symm)⟩
  rw [hL, hR]
  have heq : (TensorProduct.assoc K (C ⧸ U) (C ⧸ V) (C ⧸ W))
        (TensorProduct.map fUV W.mkQ (Coalgebra.comul (R := K) x)) =
      TensorProduct.map U.mkQ fVW (Coalgebra.comul (R := K) x) := by
    have h1 : (TensorProduct.assoc K (C ⧸ U) (C ⧸ V) (C ⧸ W)).toLinearMap ∘ₗ
          TensorProduct.map fUV W.mkQ =
        TensorProduct.map U.mkQ (TensorProduct.map V.mkQ W.mkQ) ∘ₗ
          (TensorProduct.assoc K C C C).toLinearMap ∘ₗ
          (Coalgebra.comul (R := K) (A := C)).rTensor C := by
      apply TensorProduct.ext'; intro a b
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul, fUV]
      induction Coalgebra.comul (R := K) a using TensorProduct.inductionOn with
      | tmul _ _ => rfl
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    have h2 : TensorProduct.map U.mkQ fVW =
        TensorProduct.map U.mkQ (TensorProduct.map V.mkQ W.mkQ) ∘ₗ
          (Coalgebra.comul (R := K) (A := C)).lTensor C := by
      apply TensorProduct.ext'; intro a b
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul, fVW]
    have hco : (TensorProduct.assoc K C C C).toLinearMap
          (((Coalgebra.comul (R := K) (A := C)).rTensor C) (Coalgebra.comul (R := K) x)) =
        ((Coalgebra.comul (R := K) (A := C)).lTensor C) (Coalgebra.comul (R := K) x) :=
      LinearMap.congr_fun (Coalgebra.coassoc (R := K) (A := C)) x
    calc (TensorProduct.assoc K (C ⧸ U) (C ⧸ V) (C ⧸ W))
            (TensorProduct.map fUV W.mkQ (Coalgebra.comul (R := K) x))
        = (TensorProduct.map U.mkQ (TensorProduct.map V.mkQ W.mkQ))
            ((TensorProduct.assoc K C C C).toLinearMap
              (((Coalgebra.comul (R := K) (A := C)).rTensor C) (Coalgebra.comul (R := K) x))) :=
          LinearMap.congr_fun h1 (Coalgebra.comul (R := K) x)
      _ = (TensorProduct.map U.mkQ (TensorProduct.map V.mkQ W.mkQ))
            (((Coalgebra.comul (R := K) (A := C)).lTensor C) (Coalgebra.comul (R := K) x)) := by
          rw [hco]
      _ = TensorProduct.map U.mkQ fVW (Coalgebra.comul (R := K) x) :=
          (LinearMap.congr_fun h2 (Coalgebra.comul (R := K) x)).symm
  rw [heq]

private lemma comul_mkQ_rTensor_eq_zero_of_mem_wedge (U : Submodule K C)
    (W : TauCeti.Subcoalgebra K C) {x : C} (hx : x ∈ coalgebraWedge U W.toSubmodule) :
    (coalgebraWedge U W.toSubmodule).mkQ.rTensor C (Coalgebra.comul (R := K) x) = 0 := by
  let Z := coalgebraWedge U W.toSubmodule
  let f : C →ₗ[K] (C ⧸ U) ⊗[K] (C ⧸ W.toSubmodule) :=
    TensorProduct.map U.mkQ W.toSubmodule.mkQ ∘ₗ Coalgebra.comul (R := K) (A := C)
  let iZ : (C ⧸ Z) →ₗ[K] (C ⧸ U) ⊗[K] (C ⧸ W.toSubmodule) := Submodule.liftQ Z f le_rfl
  have hiZ : Function.Injective iZ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  apply (TensorProduct.assoc K (C ⧸ U) (C ⧸ W.toSubmodule) C).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap iZ hiZ (M := C))
  simp only [Function.comp_apply, map_zero]
  have hiZ_mk : ∀ c, iZ (Z.mkQ c) = f c := fun _ ↦ rfl
  have hcomp : (TensorProduct.assoc K (C ⧸ U) (C ⧸ W.toSubmodule) C).toLinearMap ∘ₗ
        iZ.rTensor C ∘ₗ Z.mkQ.rTensor C =
      TensorProduct.map U.mkQ (W.toSubmodule.mkQ.rTensor C) ∘ₗ
        (TensorProduct.assoc K C C C).toLinearMap ∘ₗ
        (Coalgebra.comul (R := K) (A := C)).rTensor C := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hiZ_mk, f]
    induction Coalgebra.comul (R := K) a using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  have h1 := LinearMap.congr_fun hcomp (Coalgebra.comul (R := K) x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  rw [h1, Coalgebra.coassoc_apply]
  rcases Submodule.mem_sup.mp (mem_coalgebraWedge_iff_sup.mp hx) with
    ⟨t₁, ⟨s₁, rfl⟩, t₂, ⟨s₂, rfl⟩, hsum⟩
  rw [← hsum, map_add, map_add]
  have hz1 : TensorProduct.map U.mkQ (W.toSubmodule.mkQ.rTensor C)
      (((Coalgebra.comul (R := K) (A := C)).lTensor C) (U.subtype.rTensor C s₁)) = 0 := by
    clear hsum
    induction s₁ using TensorProduct.inductionOn with
    | tmul u c => simp [(Submodule.Quotient.mk_eq_zero U).mpr u.2]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  have hz2 : TensorProduct.map U.mkQ (W.toSubmodule.mkQ.rTensor C)
      (((Coalgebra.comul (R := K) (A := C)).lTensor C)
        (W.toSubmodule.subtype.lTensor C s₂)) = 0 := by
    clear hsum
    induction s₂ using TensorProduct.inductionOn with
    | tmul c w =>
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, TensorProduct.map_tmul]
      obtain ⟨z, hz⟩ : Coalgebra.comul (R := K) (w : C) ∈ LinearMap.range
          (TensorProduct.map W.toSubmodule.subtype W.toSubmodule.subtype) := W.comul_mem w.2
      rw [← hz]
      have hz0 : W.toSubmodule.mkQ.rTensor C
          (TensorProduct.map W.toSubmodule.subtype W.toSubmodule.subtype z) = 0 := by
        clear hz
        induction z using TensorProduct.inductionOn with
        | tmul a _ => simp [(Submodule.Quotient.mk_eq_zero W.toSubmodule).mpr a.2]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
      rw [hz0, TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  rw [hz1, hz2, add_zero]

private lemma comul_mkQ_lTensor_eq_zero_of_mem_wedge (U : TauCeti.Subcoalgebra K C)
    (W : Submodule K C) {x : C} (hx : x ∈ coalgebraWedge U.toSubmodule W) :
    (coalgebraWedge U.toSubmodule W).mkQ.lTensor C (Coalgebra.comul (R := K) x) = 0 := by
  let Z := coalgebraWedge U.toSubmodule W
  let f : C →ₗ[K] (C ⧸ U.toSubmodule) ⊗[K] (C ⧸ W) :=
    TensorProduct.map U.toSubmodule.mkQ W.mkQ ∘ₗ Coalgebra.comul (R := K) (A := C)
  let iZ : (C ⧸ Z) →ₗ[K] (C ⧸ U.toSubmodule) ⊗[K] (C ⧸ W) := Submodule.liftQ Z f le_rfl
  have hiZ : Function.Injective iZ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  apply Module.Flat.lTensor_preserves_injective_linearMap iZ hiZ (M := C)
  rw [map_zero]
  have hiZ_mk : ∀ c, iZ (Z.mkQ c) = f c := fun _ ↦ rfl
  have hcomp : iZ.lTensor C ∘ₗ Z.mkQ.lTensor C =
      TensorProduct.map LinearMap.id (TensorProduct.map U.toSubmodule.mkQ W.mkQ) ∘ₗ
        (Coalgebra.comul (R := K) (A := C)).lTensor C := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, hiZ_mk, f,
      TensorProduct.map_tmul, LinearMap.id_apply]
  have h1 := LinearMap.congr_fun hcomp (Coalgebra.comul (R := K) x)
  simp only [LinearMap.comp_apply] at h1
  rw [h1, ← Coalgebra.coassoc_apply]
  rcases Submodule.mem_sup.mp (mem_coalgebraWedge_iff_sup.mp hx) with
    ⟨t₁, ⟨s₁, rfl⟩, t₂, ⟨s₂, rfl⟩, hsum⟩
  rw [← hsum, map_add, map_add, map_add]
  have hz1 : TensorProduct.map LinearMap.id (TensorProduct.map U.toSubmodule.mkQ W.mkQ)
      ((TensorProduct.assoc K C C C)
        (((Coalgebra.comul (R := K) (A := C)).rTensor C)
          (U.toSubmodule.subtype.rTensor C s₁))) = 0 := by
    clear hsum
    induction s₁ using TensorProduct.inductionOn with
    | tmul u c =>
      simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype]
      obtain ⟨z, hz⟩ := U.comul_mem u.2
      rw [← hz]
      clear hz
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp [(Submodule.Quotient.mk_eq_zero U.toSubmodule).mpr b.2]
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂, add_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  have hz2 : TensorProduct.map LinearMap.id (TensorProduct.map U.toSubmodule.mkQ W.mkQ)
      ((TensorProduct.assoc K C C C)
        (((Coalgebra.comul (R := K) (A := C)).rTensor C) (W.subtype.lTensor C s₂))) = 0 := by
    clear hsum
    induction s₂ using TensorProduct.inductionOn with
    | tmul c w =>
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, Submodule.coe_subtype]
      induction Coalgebra.comul (R := K) c using TensorProduct.inductionOn with
      | tmul a b => simp [(Submodule.Quotient.mk_eq_zero W).mpr w.2]
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂, add_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  rw [hz1, hz2, add_zero]

/-- Recursive coradical filtration built from a base subcoalgebra `C₀`:
`F 0 = C₀`, `F (n + 1) = F n ∧ C₀`. -/
def coradicalFiltration (C₀ : TauCeti.Subcoalgebra K C) : ℕ → Submodule K C
  | 0 => C₀.toSubmodule
  | n + 1 => coalgebraWedge (coradicalFiltration C₀ n) C₀.toSubmodule

@[simp, grind =]
theorem coradicalFiltration_zero (C₀ : TauCeti.Subcoalgebra K C) :
    coradicalFiltration C₀ 0 = C₀.toSubmodule := rfl

@[simp, grind =]
theorem coradicalFiltration_succ (C₀ : TauCeti.Subcoalgebra K C) (n : ℕ) :
    coradicalFiltration C₀ (n + 1) = coalgebraWedge (coradicalFiltration C₀ n) C₀.toSubmodule := rfl

/-- `C₀` is contained in `C₀ ∧ C₀`. -/
theorem coradicalFiltration_zero_le_one (C₀ : TauCeti.Subcoalgebra K C) :
    coradicalFiltration C₀ 0 ≤ coradicalFiltration C₀ 1 := by
  intro x hx
  rw [coradicalFiltration_succ, coradicalFiltration_zero, mem_coalgebraWedge_iff_sup]
  obtain ⟨z, hz⟩ : Coalgebra.comul (R := K) x ∈ LinearMap.range
      (TensorProduct.map C₀.toSubmodule.subtype C₀.toSubmodule.subtype) := C₀.comul_mem hx
  refine Submodule.mem_sup_left ⟨(C₀.toSubmodule.subtype.lTensor C₀.toSubmodule) z, ?_⟩
  rw [← hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The coradical filtration is monotone in the degree `n`. -/
theorem coradicalFiltration_mono (C₀ : TauCeti.Subcoalgebra K C) :
    Monotone (coradicalFiltration C₀) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact coradicalFiltration_zero_le_one C₀
  | succ k ih => exact coalgebraWedge_mono ih le_rfl

/-- Wedge-product identity `F (m + n + 1) = F m ∧ F n`. -/
theorem coradicalFiltration_add_succ (C₀ : TauCeti.Subcoalgebra K C) (m n : ℕ) :
    coradicalFiltration C₀ (m + n + 1) =
      coalgebraWedge (coradicalFiltration C₀ m) (coradicalFiltration C₀ n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hidx : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
    rw [hidx, coradicalFiltration_succ, ih, coalgebraWedge_assoc, ← coradicalFiltration_succ]

/-- Coalgebra filtration property: `Δ(F n) ⊆ ∑_{i=0}^n F i ⊗ F (n - i)`. -/
theorem coradicalFiltration_comul_mem (C₀ : TauCeti.Subcoalgebra K C) (n : ℕ) {x : C}
    (hx : x ∈ coradicalFiltration C₀ n) :
    Coalgebra.comul (R := K) x ∈ ⨆ i ∈ Finset.range (n + 1),
      LinearMap.range (TensorProduct.map (coradicalFiltration C₀ i).subtype
        (coradicalFiltration C₀ (n - i)).subtype) := by
  cases n with
  | zero =>
    exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) (C₀.comul_mem hx))
  | succ n =>
    refine mem_iSup_tensor_range_of_ker (coradicalFiltration_mono C₀) (coradicalFiltration_mono C₀)
      (n + 1) (Coalgebra.comul (R := K) x) ?_ ?_ ?_
    · exact comul_mkQ_rTensor_eq_zero_of_mem_wedge (coradicalFiltration C₀ n) C₀ hx
    · have hEq : coradicalFiltration C₀ (n + 1) =
          coalgebraWedge C₀.toSubmodule (coradicalFiltration C₀ n) := by
        simpa [Nat.zero_add] using coradicalFiltration_add_succ C₀ 0 n
      rw [hEq] at hx ⊢
      exact comul_mkQ_lTensor_eq_zero_of_mem_wedge C₀ (coradicalFiltration C₀ n) hx
    · intro i hi
      have hidx : i + (n + 1 - 1 - i) + 1 = n + 1 := by omega
      have hEq := coradicalFiltration_add_succ C₀ i (n + 1 - 1 - i)
      rw [hidx] at hEq
      exact mem_coalgebraWedge_iff.mp (hEq ▸ hx)

/-- In particular, every stage `coradicalFiltration C₀ n` is a subcoalgebra of `C`. -/
theorem coradicalFiltration_comul_mem_self (C₀ : TauCeti.Subcoalgebra K C) (n : ℕ) {x : C}
    (hx : x ∈ coradicalFiltration C₀ n) :
    Coalgebra.comul (R := K) x ∈ LinearMap.range
      (TensorProduct.map (coradicalFiltration C₀ n).subtype
        (coradicalFiltration C₀ n).subtype) := by
  have hle : (⨆ i ∈ Finset.range (n + 1),
        LinearMap.range (TensorProduct.map (coradicalFiltration C₀ i).subtype
          (coradicalFiltration C₀ (n - i)).subtype)) ≤
      LinearMap.range (TensorProduct.map (coradicalFiltration C₀ n).subtype
        (coradicalFiltration C₀ n).subtype) := by
    refine iSup₂_le fun i hi ↦ ?_
    have hilt : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rintro _ ⟨s, rfl⟩
    refine ⟨TensorProduct.map (Submodule.inclusion (coradicalFiltration_mono C₀ hilt))
      (Submodule.inclusion (coradicalFiltration_mono C₀ (Nat.sub_le n i))) s, ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]; rfl
  exact hle (coradicalFiltration_comul_mem C₀ n hx)

/-- In a finite-dimensional coalgebra, `coradicalFiltration C₀` stabilizes at some finite index. -/
theorem exists_coradicalFiltration_stabilizes [Module.Finite K C] (C₀ : TauCeti.Subcoalgebra K C) :
    ∃ N : ℕ, ∀ n ≥ N, coradicalFiltration C₀ n = coradicalFiltration C₀ N := by
  have hex : ∃ N : ℕ, coradicalFiltration C₀ (N + 1) = coradicalFiltration C₀ N := by
    by_contra! hne
    have hlt : ∀ k : ℕ, k ≤ Module.finrank K (coradicalFiltration C₀ k) := fun k ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hstrict : coradicalFiltration C₀ k < coradicalFiltration C₀ (k + 1) :=
          lt_of_le_of_ne (coradicalFiltration_mono C₀ (Nat.le_succ k)) (hne k).symm
        have hfl : Module.finrank K (coradicalFiltration C₀ k) <
            Module.finrank K (coradicalFiltration C₀ (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hstrict
        omega
    have hbig := hlt (Module.finrank K C + 1)
    have hle := Submodule.finrank_le (coradicalFiltration C₀ (Module.finrank K C + 1))
    omega
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, coradicalFiltration_succ, ih (Nat.le_add_right N k),
      ← coradicalFiltration_succ, hN]

end CoradicalFiltrationDefs

section BialgebraFiltration

variable {K H : Type*} [Field K] [Ring H] [Bialgebra K H]

/-- Algebra filtration property: if `C₀` is closed under multiplication, then
`F m · F n ⊆ F (m + n)` for all `m, n`. -/
theorem coradicalFiltration_mul_mem (C₀ : TauCeti.Subcoalgebra K H)
    (hmul₀ : ∀ ⦃x y : H⦄, x ∈ C₀ → y ∈ C₀ → x * y ∈ C₀) :
    ∀ (m n : ℕ) ⦃x y : H⦄,
      x ∈ coradicalFiltration C₀ m → y ∈ coradicalFiltration C₀ n →
      x * y ∈ coradicalFiltration C₀ (m + n) := by
  have hstrong : ∀ s : ℕ, ∀ m n : ℕ, m + n = s → ∀ ⦃x y : H⦄,
      x ∈ coradicalFiltration C₀ m → y ∈ coradicalFiltration C₀ n →
      x * y ∈ coradicalFiltration C₀ s := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro m n hmn x y hx hy
      cases s with
      | zero =>
        obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := Nat.add_eq_zero_iff.mp hmn
        exact hmul₀ hx hy
      | succ s =>
        rw [coradicalFiltration_succ, mem_coalgebraWedge_iff_sup, Bialgebra.comul_mul]
        have hΔx := coradicalFiltration_comul_mem C₀ m hx
        have hΔy := coradicalFiltration_comul_mem C₀ n hy
        let S : Submodule K (H ⊗[K] H) :=
          LinearMap.range ((coradicalFiltration C₀ s).subtype.rTensor H) ⊔
            LinearMap.range (C₀.toSubmodule.subtype.lTensor H)
        have hpair : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (n + 1),
            ∀ (sa : coradicalFiltration C₀ i ⊗[K] coradicalFiltration C₀ (m - i))
              (sb : coradicalFiltration C₀ j ⊗[K] coradicalFiltration C₀ (n - j)),
              TensorProduct.map (coradicalFiltration C₀ i).subtype
                (coradicalFiltration C₀ (m - i)).subtype sa *
              TensorProduct.map (coradicalFiltration C₀ j).subtype
                (coradicalFiltration C₀ (n - j)).subtype sb ∈ S := by
          intro i hi j hj sa sb
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          induction sa using TensorProduct.inductionOn with
          | tmul a₁ a₂ =>
            induction sb using TensorProduct.inductionOn with
            | tmul b₁ b₂ =>
              simp only [TensorProduct.map_tmul, Submodule.coe_subtype,
                Algebra.TensorProduct.tmul_mul_tmul]
              by_cases hlt : i + j < s + 1
              · have hmem : (a₁ : H) * (b₁ : H) ∈ coradicalFiltration C₀ s :=
                  coradicalFiltration_mono C₀ (Nat.le_of_lt_succ hlt)
                    (ih (i + j) hlt i j rfl a₁.2 b₁.2)
                exact Submodule.mem_sup_left
                  ⟨⟨(a₁ : H) * (b₁ : H), hmem⟩ ⊗ₜ[K] ((a₂ : H) * (b₂ : H)), rfl⟩
              · have hmi : m - i = 0 := by omega
                have hnj : n - j = 0 := by omega
                have ha₂ : (a₂ : H) ∈ C₀ := by
                  rw [← TauCeti.Subcoalgebra.mem_toSubmodule, ← coradicalFiltration_zero, ← hmi]
                  exact a₂.2
                have hb₂ : (b₂ : H) ∈ C₀ := by
                  rw [← TauCeti.Subcoalgebra.mem_toSubmodule, ← coradicalFiltration_zero, ← hnj]
                  exact b₂.2
                exact Submodule.mem_sup_right
                  ⟨((a₁ : H) * (b₁ : H)) ⊗ₜ[K] ⟨(a₂ : H) * (b₂ : H), hmul₀ ha₂ hb₂⟩, rfl⟩
            | add _ _ h₁ h₂ => simp only [map_add, mul_add]; exact S.add_mem h₁ h₂
          | add _ _ h₁ h₂ => simp only [map_add, add_mul]; exact S.add_mem h₁ h₂
        have hleft : (⨆ i ∈ Finset.range (m + 1), LinearMap.range
            (TensorProduct.map (coradicalFiltration C₀ i).subtype
              (coradicalFiltration C₀ (m - i)).subtype)) ≤
            S.comap (LinearMap.mulRight K (Coalgebra.comul (R := K) y)) := by
          refine iSup₂_le fun i hi ↦ ?_
          rintro _ ⟨sa, rfl⟩
          change TensorProduct.map (coradicalFiltration C₀ i).subtype
              (coradicalFiltration C₀ (m - i)).subtype sa * Coalgebra.comul (R := K) y ∈ S
          have hright : (⨆ j ∈ Finset.range (n + 1), LinearMap.range
              (TensorProduct.map (coradicalFiltration C₀ j).subtype
                (coradicalFiltration C₀ (n - j)).subtype)) ≤
              S.comap (LinearMap.mulLeft K
                (TensorProduct.map (coradicalFiltration C₀ i).subtype
                  (coradicalFiltration C₀ (m - i)).subtype sa)) := by
            refine iSup₂_le fun j hj ↦ ?_
            rintro _ ⟨sb, rfl⟩
            exact hpair i hi j hj sa sb
          exact hright hΔy
        exact hleft hΔx
  intro m n x y hx hy
  exact hstrong (m + n) m n rfl hx hy

end BialgebraFiltration

/-! ### 3. Dual Convolution Algebra and Strict First Step `C₀ < C₀ ∧ C₀` -/

section DualAlgebraStep

private lemma tensorProduct_basis_repr_map_eq_mul_dual {K C M N ι κ : Type*} [Field K]
    [AddCommGroup C] [Module K C] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (bM : Module.Basis ι K M) (bN : Module.Basis κ K N) (f : C →ₗ[K] M) (g : C →ₗ[K] N)
    (i : ι) (j : κ) (t : C ⊗[K] C) :
    (bM.tensorProduct bN).repr (TensorProduct.map f g t) (i, j) =
      LinearMap.mul' K K (TensorProduct.map ((bM.coord i).comp f) ((bN.coord j).comp g) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
      LinearMap.mul'_apply, LinearMap.comp_apply, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
  | add _ _ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]

private def subcoalgebraAnnihilator {K C : Type*} [Field K] [AddCommGroup C] [Module K C]
    [Coalgebra K C] (D : TauCeti.Subcoalgebra K C) : Ideal (WithConv (Module.Dual K C)) where
  carrier := {f | ∀ x ∈ D, f.ofConv x = 0}
  add_mem' := fun {f g} hf hg x hx ↦ by
    change f.ofConv x + g.ofConv x = 0
    rw [hf x hx, hg x hx, add_zero]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun g {f} hf x hx ↦ by
    change LinearMap.mul' K K
      (TensorProduct.map g.ofConv f.ofConv (Coalgebra.comul (R := K) x)) = 0
    obtain ⟨z, hz⟩ := D.comul_mem hx
    rw [← hz]
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [hf b.1 b.2]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]

private lemma subcoalgebraAnnihilator_isTwoSided {K C : Type*} [Field K] [AddCommGroup C]
    [Module K C] [Coalgebra K C] (D : TauCeti.Subcoalgebra K C) :
    (subcoalgebraAnnihilator D).IsTwoSided :=
  ⟨fun {f} g hf x hx ↦ by
    change LinearMap.mul' K K
      (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul (R := K) x)) = 0
    obtain ⟨z, hz⟩ := D.comul_mem hx
    rw [← hz]
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [hf a.1 a.2]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]⟩

private lemma annihilator_quotient_maximal_twoSided {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] (L : Ideal A) [L.IsMaximal] :
    let M : Ideal A := Module.annihilator A (A ⧸ L)
    M.IsTwoSided ∧ M ≤ L ∧ M ≠ ⊤ ∧ ∀ I : Ideal A, I.IsTwoSided → M ≤ I → I = M ∨ I = ⊤ := by
  intro M
  have hM_two : M.IsTwoSided := ⟨fun {a} b ha ↦ Module.mem_annihilator.mpr fun x ↦ by
    rw [mul_smul]
    exact Module.mem_annihilator.mp ha (b • x)⟩
  have hM_le_L : M ≤ L := fun a ha ↦ by
    have h1 : a • (Submodule.Quotient.mk (1 : A) : A ⧸ L) = 0 :=
      Module.mem_annihilator.mp ha (Submodule.Quotient.mk 1)
    change Submodule.Quotient.mk (a * 1) = (0 : A ⧸ L) at h1
    rw [mul_one] at h1
    exact (Submodule.Quotient.mk_eq_zero L).mp h1
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ Ideal.IsMaximal.ne_top ‹L.IsMaximal›
    (top_unique (htop ▸ hM_le_L))
  refine ⟨hM_two, hM_le_L, hM_ne_top, fun I hI hMI ↦ ?_⟩
  by_cases hItop : I = ⊤
  · exact Or.inr hItop
  refine Or.inl ?_
  have _ : IsSimpleModule A (A ⧸ L) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp ‹L.IsMaximal›)
  let b := Module.finBasis K (A ⧸ L)
  let Φ : A →ₗ[A] (Fin (Module.finrank K (A ⧸ L)) → (A ⧸ L)) :=
    { toFun := fun a i ↦ a • b i
      map_add' := fun a₁ a₂ ↦ funext fun i ↦ add_smul a₁ a₂ (b i)
      map_smul' := fun r a ↦ funext fun i ↦ mul_smul r a (b i) }
  have hkerΦ : LinearMap.ker Φ = M := by
    ext a
    simp only [M, LinearMap.mem_ker, Module.mem_annihilator, Φ, LinearMap.coe_mk, AddHom.coe_mk,
      funext_iff, Pi.zero_apply]
    refine ⟨fun h x ↦ ?_, fun h i ↦ h (b i)⟩
    rw [← b.sum_repr x, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcomm : a • ((b.repr x i) • b i) = (b.repr x i) • (a • b i) := by
      rw [← smul_algebra_smul_comm (R := K) (A := A) (b.repr x i) a (b i)]
    rw [hcomm, h i, smul_zero]
  let ΦQ : (A ⧸ M) →ₗ[A] (Fin (Module.finrank K (A ⧸ L)) → (A ⧸ L)) :=
    Submodule.liftQ M Φ hkerΦ.ge
  have hΦQ_inj : Function.Injective ΦQ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot M Φ _ hkerΦ.le)
  have _ : IsSemisimpleModule A (Fin (Module.finrank K (A ⧸ L)) → (A ⧸ L)) :=
    IsSemisimpleModule.of_sSup_simples_eq_top (by
      refine top_unique fun f _ ↦ ?_
      have hsum : f = ∑ i, Pi.single i (f i) := (Finset.univ_sum_single f).symm
      rw [hsum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      let Si : Submodule A (Fin (Module.finrank K (A ⧸ L)) → (A ⧸ L)) :=
        LinearMap.range (LinearMap.single A (fun _ ↦ A ⧸ L) i)
      have hSi_simple : IsSimpleModule A Si := by
        let e : (A ⧸ L) ≃ₗ[A] Si :=
          LinearEquiv.ofInjective (LinearMap.single A (fun _ ↦ A ⧸ L) i)
            (fun x y h ↦ Pi.single_injective (M := fun _ ↦ A ⧸ L) i h)
        exact IsSimpleModule.congr e.symm
      exact (le_sSup hSi_simple : Si ≤ _) ⟨f i, rfl⟩)
  have _ : IsSemisimpleModule A (A ⧸ M) := IsSemisimpleModule.of_injective ΦQ hΦQ_inj
  let IM : Submodule A (A ⧸ M) := Submodule.map M.mkQ I
  obtain ⟨N, hNcompl⟩ := exists_isCompl IM
  have hN_ne_bot : N ≠ ⊥ := fun hNbot ↦ hItop <| eq_top_iff.mpr fun a _ ↦ by
    have hIMtop : IM = ⊤ := by rw [← hNcompl.sup_eq_top, hNbot, sup_bot_eq]
    have hm : M.mkQ a ∈ IM := hIMtop ▸ Submodule.mem_top
    rcases Submodule.mem_map.mp hm with ⟨x, hxI, hxa⟩
    have hdiff : x - a ∈ M := (Submodule.Quotient.eq M).mp hxa
    have : a = x - (x - a) := (sub_sub_cancel x a).symm
    rw [this]; exact I.sub_mem hxI (hMI hdiff)
  obtain ⟨n₀, hn₀N, hn₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN_ne_bot
  have hΦn₀ : ΦQ n₀ ≠ 0 := fun h0 ↦ hn₀ne (hΦQ_inj (h0.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ΦQ n₀ i₀ ≠ 0 := by
    by_contra! hall; exact hΦn₀ (funext hall)
  let proj : N →ₗ[A] (A ⧸ L) := (LinearMap.proj i₀).comp (ΦQ.comp N.subtype)
  have hproj_ne : LinearMap.range proj ≠ ⊥ := fun hbot ↦ hi₀ <| by
    have hm : ΦQ n₀ i₀ ∈ LinearMap.range proj := ⟨⟨n₀, hn₀N⟩, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hm
  have hproj_top : LinearMap.range proj = ⊤ :=
    (eq_bot_or_eq_top (LinearMap.range proj)).resolve_left hproj_ne
  refine le_antisymm (fun x hxI ↦ Module.mem_annihilator.mpr fun s ↦ ?_) hMI
  have hs : s ∈ LinearMap.range proj := hproj_top ▸ Submodule.mem_top
  obtain ⟨⟨n, hnN⟩, rfl⟩ := hs
  have hxn_zero : x • n = 0 := by
    obtain ⟨a, rfl⟩ := M.mkQ_surjective n
    have hmemIM : x • M.mkQ a ∈ IM := ⟨x * a, hI.mul_mem_of_left a hxI, rfl⟩
    have hmemN : x • M.mkQ a ∈ N := N.smul_mem x hnN
    have hinf : x • M.mkQ a ∈ IM ⊓ N := ⟨hmemIM, hmemN⟩
    rwa [hNcompl.inf_eq_bot, Submodule.mem_bot] at hinf
  change x • (ΦQ n i₀) = 0
  have hmap : ΦQ (x • n) i₀ = x • (ΦQ n i₀) := by rw [map_smul]; rfl
  rw [← hmap, hxn_zero, map_zero, Pi.zero_apply]

/-- For a finite-dimensional coalgebra `C` over a field `K`, if a subcoalgebra `C₀ ≠ ⊤` contains
every simple subcoalgebra of `C`, then `C₀ < C₀ ∧ C₀`. -/
theorem coradicalFiltration_zero_lt_one {K C : Type*} [Field K] [AddCommGroup C] [Module K C]
    [Coalgebra K C] [Module.Finite K C] (C₀ : TauCeti.Subcoalgebra K C)
    (hC₀ : ∀ D : TauCeti.Subcoalgebra K C,
      (D ≠ ⊥ ∧ ∀ E : TauCeti.Subcoalgebra K C, E ≤ D → E = ⊥ ∨ E = D) → D ≤ C₀)
    (hne : C₀ ≠ ⊤) :
    C₀.toSubmodule < coalgebraWedge C₀.toSubmodule C₀.toSubmodule := by
  refine lt_of_le_of_ne (coradicalFiltration_zero_le_one C₀) fun heq ↦ hne ?_
  let A := WithConv (Module.Dual K C)
  let eConv : A ≃ₗ[K] Module.Dual K C :=
    { toFun := WithConv.ofConv, invFun := WithConv.toConv
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ : Module.Finite K A := Module.Finite.equiv eConv.symm
  have hideal_coann : ∀ (I : Ideal A) (_ : I.IsTwoSided),
      ∃ D : TauCeti.Subcoalgebra K C,
        D.toSubmodule = ((I.restrictScalars K).map eConv.toLinearMap).dualCoannihilator := by
    intro I hI
    let W : Submodule K (Module.Dual K C) := (I.restrictScalars K).map eConv.toLinearMap
    let U : Submodule K C := W.dualCoannihilator
    have hmemU : ∀ x : C, x ∈ U ↔ ∀ f ∈ I, f.ofConv x = 0 := fun x ↦ by
      rw [Submodule.mem_dualCoannihilator]
      refine ⟨fun h f hf ↦ h f.ofConv ⟨f, hf, rfl⟩, fun h φ hφ ↦ ?_⟩
      obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hφ
      exact h f hf
    have hU_comul : ∀ ⦃x : C⦄, x ∈ U → Coalgebra.comul (R := K) x ∈
        LinearMap.range (TensorProduct.map U.subtype U.subtype) := fun x hx ↦ by
      refine mem_range_map_subtype_of_mem_left_right U U ?_ ?_
      · let bQ := Module.Basis.ofVectorSpace K (C ⧸ U)
        let bC := Module.Basis.ofVectorSpace K C
        apply (bQ.tensorProduct bC).repr.injective; ext ⟨i, j⟩
        rw [map_zero, Finsupp.zero_apply]
        let f : Module.Dual K C := (bQ.coord i).comp U.mkQ
        let g : Module.Dual K C := bC.coord j
        have hfW : f ∈ W := by
          rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
          exact (Submodule.mem_dualAnnihilator f).mpr fun u hu ↦ by
            simp [f, (Submodule.Quotient.mk_eq_zero U).mpr hu]
        obtain ⟨fA, hfAI, hfAeq⟩ := Submodule.mem_map.mp hfW
        have hfg : (fA * WithConv.toConv g).ofConv x = 0 :=
          (hmemU x).mp hx (fA * WithConv.toConv g) (hI.mul_mem_of_left _ hfAI)
        have hpair := tensorProduct_basis_repr_map_eq_mul_dual bQ bC U.mkQ LinearMap.id i j
          (Coalgebra.comul (R := K) x)
        change (bQ.tensorProduct bC).repr (TensorProduct.map U.mkQ LinearMap.id
          (Coalgebra.comul (R := K) x)) (i, j) = 0
        rw [hpair]
        have hf_eq : fA.ofConv = (bQ.coord i).comp U.mkQ := hfAeq
        rw [← hf_eq]
        exact hfg
      · let bC := Module.Basis.ofVectorSpace K C
        let bQ := Module.Basis.ofVectorSpace K (C ⧸ U)
        apply (bC.tensorProduct bQ).repr.injective; ext ⟨i, j⟩
        rw [map_zero, Finsupp.zero_apply]
        let f : Module.Dual K C := bC.coord i
        let g : Module.Dual K C := (bQ.coord j).comp U.mkQ
        have hgW : g ∈ W := by
          rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
          exact (Submodule.mem_dualAnnihilator g).mpr fun u hu ↦ by
            simp [g, (Submodule.Quotient.mk_eq_zero U).mpr hu]
        obtain ⟨gA, hgAI, hgAeq⟩ := Submodule.mem_map.mp hgW
        have hfg : (WithConv.toConv f * gA).ofConv x = 0 :=
          (hmemU x).mp hx (WithConv.toConv f * gA) (I.mul_mem_left _ hgAI)
        have hpair := tensorProduct_basis_repr_map_eq_mul_dual bC bQ LinearMap.id U.mkQ i j
          (Coalgebra.comul (R := K) x)
        change (bC.tensorProduct bQ).repr (TensorProduct.map LinearMap.id U.mkQ
          (Coalgebra.comul (R := K) x)) (i, j) = 0
        rw [hpair]
        have hg_eq : gA.ofConv = (bQ.coord j).comp U.mkQ := hgAeq
        rw [← hg_eq]
        exact hfg
    exact ⟨TauCeti.Subcoalgebra.ofSubmodule U hU_comul, rfl⟩
  let J : Ideal A := subcoalgebraAnnihilator C₀
  have hJ_le_jac : J ≤ Ring.jacobson A := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine le_sInf fun L hL ↦ ?_
    have _ : L.IsMaximal := hL
    obtain ⟨hM_two, hM_le_L, hM_ne_top, hM_max⟩ :=
      annihilator_quotient_maximal_twoSided (K := K) L
    let M : Ideal A := Module.annihilator A (A ⧸ L)
    obtain ⟨D, hD⟩ := hideal_coann M hM_two
    have hD_simple : D ≠ ⊥ ∧ ∀ E : TauCeti.Subcoalgebra K C, E ≤ D → E = ⊥ ∨ E = D := by
      refine ⟨fun hbot ↦ hM_ne_top ?_, fun E hED ↦ ?_⟩
      · have hW : (M.restrictScalars K).map eConv.toLinearMap = ⊤ := by
          rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
            (W := (M.restrictScalars K).map eConv.toLinearMap), ← hD, hbot,
            TauCeti.Subcoalgebra.bot_toSubmodule, Submodule.dualAnnihilator_bot]
        refine eq_top_iff.mpr fun a _ ↦ ?_
        have ha : eConv a ∈ (M.restrictScalars K).map eConv.toLinearMap := hW ▸ Submodule.mem_top
        obtain ⟨m, hmM, hma⟩ := Submodule.mem_map.mp ha
        rwa [← eConv.injective hma]
      · let IE : Ideal A := subcoalgebraAnnihilator E
        have hIE_two : IE.IsTwoSided := subcoalgebraAnnihilator_isTwoSided E
        have hM_le_IE : M ≤ IE := fun f hf x hxE ↦ by
          have hxD : x ∈ D.toSubmodule := hED hxE
          rw [hD, Submodule.mem_dualCoannihilator] at hxD
          exact hxD f.ofConv ⟨f, hf, rfl⟩
        rcases hM_max IE hIE_two hM_le_IE with hEqM | hEqTop
        · refine Or.inr (TauCeti.Subcoalgebra.ext fun x ↦ ⟨fun hx ↦ hED hx, fun hx ↦ ?_⟩)
          have hxU : x ∈ E.toSubmodule.dualAnnihilator.dualCoannihilator := by
            rw [Submodule.mem_dualCoannihilator]
            intro φ hφ
            have hφIE : WithConv.toConv φ ∈ IE := fun y hy ↦
              (Submodule.mem_dualAnnihilator φ).mp hφ y hy
            rw [hEqM] at hφIE
            have hxD : x ∈ D.toSubmodule := hx
            rw [hD, Submodule.mem_dualCoannihilator] at hxD
            exact hxD φ ⟨WithConv.toConv φ, hφIE, rfl⟩
          rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hxU
        · refine Or.inl (TauCeti.Subcoalgebra.ext fun x ↦
            ⟨fun hx ↦ ?_, fun hx ↦ by
              rw [TauCeti.Subcoalgebra.mem_bot.mp hx]
              exact E.toSubmodule.zero_mem⟩)
          rw [TauCeti.Subcoalgebra.mem_bot]
          have hx0 : x ∈ (⊥ : Submodule K C).dualAnnihilator.dualCoannihilator := by
            rw [Submodule.mem_dualCoannihilator]
            intro φ _
            have hmem : WithConv.toConv φ ∈ IE := hEqTop ▸ Submodule.mem_top
            exact hmem x hx
          rwa [Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_bot] at hx0
    have hD_le_C₀ : D ≤ C₀ := hC₀ D hD_simple
    refine le_trans (fun f hf ↦ ?_) hM_le_L
    have hfM : eConv f ∈ (M.restrictScalars K).map eConv.toLinearMap := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
        (W := (M.restrictScalars K).map eConv.toLinearMap), ← hD]
      exact (Submodule.mem_dualAnnihilator (eConv f)).mpr fun x hxD ↦ hf x (hD_le_C₀ hxD)
    obtain ⟨m, hmM, hmf⟩ := Submodule.mem_map.mp hfM
    rwa [← eConv.injective hmf]
  have hJ_le_J2 : J ≤ J • J := by
    let W₂ : Submodule K (Module.Dual K C) :=
      ((J • J : Ideal A).restrictScalars K).map eConv.toLinearMap
    intro f hfJ
    have hfW₂ : eConv f ∈ W₂ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W₂)]
      refine (Submodule.mem_dualAnnihilator (eConv f)).mpr fun x hx ↦ ?_
      have hx_wedge : x ∈ coalgebraWedge C₀.toSubmodule C₀.toSubmodule := by
        rw [mem_coalgebraWedge_iff]
        let bQ := Module.Basis.ofVectorSpace K (C ⧸ C₀.toSubmodule)
        apply (bQ.tensorProduct bQ).repr.injective; ext ⟨i, j⟩
        rw [map_zero, Finsupp.zero_apply]
        let f₁ : Module.Dual K C := (bQ.coord i).comp C₀.toSubmodule.mkQ
        let f₂ : Module.Dual K C := (bQ.coord j).comp C₀.toSubmodule.mkQ
        have hf₁J : WithConv.toConv f₁ ∈ J := fun y hy ↦ by
          change f₁ y = 0; simp [f₁, (Submodule.Quotient.mk_eq_zero C₀.toSubmodule).mpr hy]
        have hf₂J : WithConv.toConv f₂ ∈ J := fun y hy ↦ by
          change f₂ y = 0; simp [f₂, (Submodule.Quotient.mk_eq_zero C₀.toSubmodule).mpr hy]
        have hprod : WithConv.toConv f₁ * WithConv.toConv f₂ ∈ (J • J : Ideal A) :=
          Submodule.smul_mem_smul hf₁J hf₂J
        have hzero : (WithConv.toConv f₁ * WithConv.toConv f₂).ofConv x = 0 :=
          (Submodule.mem_dualCoannihilator x).mp hx _ ⟨_, hprod, rfl⟩
        rw [tensorProduct_basis_repr_map_eq_mul_dual bQ bQ C₀.toSubmodule.mkQ
          C₀.toSubmodule.mkQ i j (Coalgebra.comul (R := K) x)]
        exact hzero
      rw [← heq] at hx_wedge
      exact hfJ x hx_wedge
    obtain ⟨g, hgJ2, hgf⟩ := Submodule.mem_map.mp hfW₂
    rwa [← eConv.injective hgf]
  have hJ_fg : J.FG := by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (J.restrictScalars K)
    refine ⟨s, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]; intro a ha
      have ha' : a ∈ J.restrictScalars K := hs ▸ Submodule.subset_span ha
      exact ha'
    · intro x hx
      have hx' : x ∈ Submodule.span K (s : Set A) := hs.symm ▸ (hx : x ∈ J.restrictScalars K)
      exact Submodule.span_le_restrictScalars K A (s : Set A) hx'
  have hJ_bot : J = ⊥ :=
    Submodule.FG.eq_bot_of_le_jacobson_smul hJ_fg
      (hJ_le_J2.trans (Submodule.smul_mono_left hJ_le_jac))
  refine TauCeti.Subcoalgebra.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rw [← TauCeti.Subcoalgebra.mem_toSubmodule,
    ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := C₀.toSubmodule),
    Submodule.mem_dualCoannihilator]
  intro φ hφ
  have hmemJ : WithConv.toConv φ ∈ J := fun y hy ↦ (Submodule.mem_dualAnnihilator φ).mp hφ y hy
  rw [hJ_bot, Submodule.mem_bot] at hmemJ
  have hφ0 : φ = 0 := congrArg WithConv.ofConv hmemJ
  rw [hφ0, LinearMap.zero_apply]

end DualAlgebraStep

end NicholsAlgebra
