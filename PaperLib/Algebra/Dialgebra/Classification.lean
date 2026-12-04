module

public import PaperLib.Algebra.Dialgebra.Extension
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Skjelbred--Sund Classification of Finite-Dimensional Nilpotent LSDAs

Reusable Layer 3 theory for `\label{cor:dialgebra-skjelbred-sund}`:
1. Split nilpotent LSDAs factor as `B × NullDialgebra K` with cancellation
   (`equiv_of_prod_null_equiv`).
2. Every 1-dimensional nilpotent LSDA is isomorphic to `NullDialgebra K` and admits no proper
   splitting (`not_isProperSplit_of_finrank_eq_one`,
   `not_exists_nontrivial_prod_null_of_finrank_eq_one`);
   every non-split nilpotent LSDA of dimension `n ≥ 2` satisfies `1 ≤ dim Ann(S) < n`.
3. Isomorphism classes of non-split `n`-dimensional nilpotent LSDAs with `s`-dimensional
   annihilator are parameterized bijectively by `⨆ [A], admissibleSubspaces K A s / Aut(A)`
   (`skjelbredSundEquiv`), with fixed-quotient counterpart `extOfAdmissibleEquiv`.

## Main declarations
- `DialgebraModule.isSplit_of_equiv_prod_null`, `DialgebraModule.isSplit_iff_exists_prod_null`,
  `DialgebraModule.isSplit_nilpotent_lsda_iff`, `DialgebraModule.equiv_of_prod_null_equiv`
- `DialgebraModule.equiv_nullDialgebra_of_finrank_eq_one`, `DialgebraModule.IsProperSplit`,
  `DialgebraModule.not_isProperSplit_of_finrank_eq_one`,
  `DialgebraModule.not_exists_nontrivial_prod_null_of_finrank_eq_one`,
  `DialgebraModule.isProperSplit_iff_isSplit_of_two_le_finrank`,
  `DialgebraModule.one_le_finrank_annihilator_lt_of_not_isSplit`
- `LeftSymmetricDialgebra`, `DialgebraModule.admissibleSubspaces`,
  `DialgebraModule.autOrbitSetoid`, `DialgebraModule.cocycleOfAdmissible`,
  `DialgebraModule.extOfAdmissibleEquiv`, `DialgebraModule.FiniteNilpotentLSDA`,
  `DialgebraModule.NonSplitNilpotentLSDA`, `DialgebraModule.skjelbredSundEquiv`
-/

@[expose] public section

universe u v w

/-! ### 1. Split characterization, cancellation, and dimension bounds -/

namespace DialgebraModule

section SplitAndCancellation
variable {K : Type u} [Field K]

private noncomputable def prodNullSplitEquiv {S : Type v} [DialgebraRing S] [DialgebraModule K S]
    (S' : Submodule K S) (e : S) (he0 : e ≠ 0) (heann : e ∈ annihilator K S)
    [S'.IsDialgebraIdeal] (hcomp : IsCompl S' (Submodule.span K {e})) :
    DialgebraEquiv K S (S' × NullDialgebra K) :=
  let proj : S →ₗ[K] S' := Submodule.projectionOnto S' (Submodule.span K {e}) hcomp
  let coeff : S →ₗ[K] K :=
    ((LinearEquiv.toSpanNonzeroSingleton K S e he0).symm : Submodule.span K {e} →ₗ[K] K).comp
      (Submodule.projectionOnto (Submodule.span K {e}) S' hcomp.symm)
  have hdecomp : ∀ x : S, x = (proj x).1 + coeff x • e := fun x ↦ by
    have h1 := Submodule.projection_add_projection_eq_self hcomp x
    have h2 : ((Submodule.projectionOnto (Submodule.span K {e}) S' hcomp.symm x :
        Submodule.span K {e}) : S) = coeff x • e := by
      have h3 := congrArg Subtype.val
        ((LinearEquiv.toSpanNonzeroSingleton K S e he0).apply_symm_apply
          (Submodule.projectionOnto (Submodule.span K {e}) S' hcomp.symm x))
      simp only [coeff, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.toSpanNonzeroSingleton_apply] at h3 ⊢
      exact h3.symm
    have h1' : (proj x).1 + ((Submodule.projectionOnto (Submodule.span K {e}) S' hcomp.symm x :
        Submodule.span K {e}) : S) = x := h1
    rw [h2] at h1'; exact h1'.symm
  { toFun := fun x ↦ (proj x, NullDialgebra.of (coeff x))
    invFun := fun p ↦ p.1.1 + NullDialgebra.toInner p.2 • e
    left_inv := fun x ↦ (hdecomp x).symm
    right_inv := fun p ↦ by
      refine Prod.ext (Subtype.ext ?_) (congrArg NullDialgebra.of ?_)
      · simp only [map_add, proj, Submodule.projectionOnto_apply_left hcomp p.1,
          Submodule.projectionOnto_apply_of_mem_right hcomp
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)),
          add_zero]
      · change coeff (p.1.1 + NullDialgebra.toInner p.2 • e) = NullDialgebra.toInner p.2
        rw [map_add, map_smul, LinearMap.comp_apply,
          Submodule.projectionOnto_apply_of_mem_right hcomp.symm p.1.2, map_zero, zero_add]
        have h1 : Submodule.projectionOnto (Submodule.span K {e}) S' hcomp.symm e =
            ⟨e, Submodule.mem_span_singleton_self e⟩ :=
          Submodule.projectionOnto_apply_left hcomp.symm
            ⟨e, Submodule.mem_span_singleton_self e⟩
        have h2 : (LinearEquiv.toSpanNonzeroSingleton K S e he0).symm
            ⟨e, Submodule.mem_span_singleton_self e⟩ = 1 :=
          (LinearEquiv.symm_apply_eq _).mpr
            (LinearEquiv.toSpanNonzeroSingleton_one K S e he0).symm
        change NullDialgebra.toInner p.2 •
            ((LinearEquiv.toSpanNonzeroSingleton K S e he0).symm
              (Submodule.projectionOnto (Submodule.span K {e}) S' hcomp.symm e)) =
          NullDialgebra.toInner p.2
        rw [h1, h2, smul_eq_mul, mul_one]
    map_add' := fun x y ↦ Prod.ext (map_add proj x y)
      (congrArg NullDialgebra.of (map_add coeff x y))
    map_smul' := fun r x ↦ Prod.ext (map_smul proj r x)
      (congrArg NullDialgebra.of (map_smul coeff r x))
    map_dashv' := fun x y ↦ by
      have ha := mem_annihilator_iff.mp heann
      have hd : DialgebraRing.dashv x y = DialgebraRing.dashv (proj x).1 (proj y).1 := by
        conv_lhs => rw [hdecomp x, hdecomp y]
        simp [DialgebraRing.add_dashv, DialgebraRing.dashv_add,
          (ha (proj y).1).1, (ha (proj x).1).2.1, (ha e).1]
      refine Prod.ext ?_ (congrArg NullDialgebra.of ?_)
      · rw [hd]
        exact Submodule.projectionOnto_apply_left hcomp
          ⟨DialgebraRing.dashv (proj x).1 (proj y).1,
            Submodule.IsDialgebraSubalgebra.dashv_mem (proj x).2 (proj y).2⟩
      · rw [hd]
        change coeff (DialgebraRing.dashv (proj x).1 (proj y).1) = 0
        simp [coeff, Submodule.projectionOnto_apply_of_mem_right hcomp.symm
          (Submodule.IsDialgebraSubalgebra.dashv_mem (proj x).2 (proj y).2)]
    map_vdash' := fun x y ↦ by
      have ha := mem_annihilator_iff.mp heann
      have hv : DialgebraRing.vdash x y = DialgebraRing.vdash (proj x).1 (proj y).1 := by
        conv_lhs => rw [hdecomp x, hdecomp y]
        simp [DialgebraRing.add_vdash, DialgebraRing.vdash_add,
          (ha (proj y).1).2.2.1, (ha (proj x).1).2.2.2, (ha e).2.2.1]
      refine Prod.ext ?_ (congrArg NullDialgebra.of ?_)
      · rw [hv]
        exact Submodule.projectionOnto_apply_left hcomp
          ⟨DialgebraRing.vdash (proj x).1 (proj y).1,
            Submodule.IsDialgebraSubalgebra.vdash_mem (proj x).2 (proj y).2⟩
      · rw [hv]
        change coeff (DialgebraRing.vdash (proj x).1 (proj y).1) = 0
        simp [coeff, Submodule.projectionOnto_apply_of_mem_right hcomp.symm
          (Submodule.IsDialgebraSubalgebra.vdash_mem (proj x).2 (proj y).2)] }

/-- Any dialgebra isomorphic to `B × NullDialgebra K` is split. -/
theorem isSplit_of_equiv_prod_null {S : Type v} {B : Type w} [DialgebraRing S]
    [DialgebraModule K S] [DialgebraRing B] [DialgebraModule K B]
    (e : DialgebraEquiv K S (B × NullDialgebra K)) : IsSplit K S := by
  rw [isSplit_iff_of_equiv K S e]
  let S' : Submodule K (B × NullDialgebra K) :=
    LinearMap.ker (LinearMap.snd K B (NullDialgebra K))
  let e₀ : B × NullDialgebra K := (0, NullDialgebra.of 1)
  have he0 : e₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun p ↦ NullDialgebra.toInner p.2) h0)
  have heann : e₀ ∈ annihilator K (B × NullDialgebra K) := fun p ↦
    ⟨Prod.ext (DialgebraRing.zero_dashv p.1) rfl,
      Prod.ext (DialgebraRing.dashv_zero p.1) rfl,
      Prod.ext (DialgebraRing.zero_vdash p.1) rfl,
      Prod.ext (DialgebraRing.vdash_zero p.1) rfl⟩
  have hSid : S'.IsDialgebraIdeal :=
    { dashv_mem_left' := fun {_ _} _ ↦ rfl
      dashv_mem_right' := fun {_ _} _ ↦ rfl
      vdash_mem_left' := fun {_ _} _ ↦ rfl
      vdash_mem_right' := fun {_ _} _ ↦ rfl }
  have hcomp : IsCompl S' (Submodule.span K {e₀}) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr fun p hp ↦ ?_, eq_top_iff.mpr fun p _ ↦ ?_⟩
    · rcases Submodule.mem_inf.mp hp with ⟨hpS, hpe⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hpe
      have ht : t = 0 ∨ NullDialgebra.of (1 : K) = 0 := by
        simpa [S', LinearMap.mem_ker, e₀] using hpS
      rcases ht with rfl | h1
      · simp
      · exact absurd (congrArg NullDialgebra.toInner h1) (one_ne_zero (α := K))
    · let t : K := NullDialgebra.toInner p.2
      have hpS : p - t • e₀ ∈ S' := by
        change (p - t • e₀).2 = 0
        have h0 : NullDialgebra.toInner (p - t • e₀).2 = 0 := by
          change NullDialgebra.toInner p.2 - t * (1 : K) = 0
          simp [t]
        exact (NullDialgebra.of_toInner _).symm.trans (congrArg NullDialgebra.of h0)
      rw [← sub_add_cancel p (t • e₀)]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hpS)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩))
  exact ⟨S', e₀, he0, heann, hSid, hcomp⟩

/-- Splitness characterization: `S` is split iff `S ≃ B × NullDialgebra K` for some `B`. -/
theorem isSplit_iff_exists_prod_null {S : Type v} [DialgebraRing S] [DialgebraModule K S]
    [Module.Finite K S] :
    IsSplit K S ↔
      ∃ (B : Type v) (_ : DialgebraRing B) (_ : DialgebraModule K B),
        Module.Finite K B ∧ Nonempty (DialgebraEquiv K S (B × NullDialgebra K)) := by
  refine ⟨fun ⟨S', e, he0, heann, _, hcomp⟩ ↦ ?_, fun ⟨B, _, _, _, ⟨e⟩⟩ ↦
    isSplit_of_equiv_prod_null e⟩
  exact ⟨↥S', inferInstance, inferInstance, inferInstance,
    ⟨prodNullSplitEquiv S' e he0 heann hcomp⟩⟩

/-- Splitness characterization for finite-dimensional nilpotent LSDAs
(`\label{cor:dialgebra-skjelbred-sund}`(i)). -/
theorem isSplit_nilpotent_lsda_iff {S : Type v} [LeftSymmetricDialgebraRing S]
    [DialgebraModule K S] [Module.Finite K S] (hnil : IsNilpotent K S) :
    IsSplit K S ↔
      ∃ (B : Type v) (_ : LeftSymmetricDialgebraRing B) (_ : DialgebraModule K B),
        Module.Finite K B ∧ IsNilpotent K B ∧ Module.finrank K B + 1 = Module.finrank K S ∧
        Nonempty (DialgebraEquiv K S (B × NullDialgebra K)) := by
  refine ⟨fun ⟨S', e, he0, heann, _, hcomp⟩ ↦ ?_, fun ⟨B, _, _, _, _, _, ⟨e⟩⟩ ↦
    isSplit_of_equiv_prod_null e⟩
  let Φ := prodNullSplitEquiv S' e he0 heann hcomp
  let fstB : DialgebraHom K (↥S' × NullDialgebra K) ↥S' :=
    { toLinearMap := LinearMap.fst K ↥S' (NullDialgebra K)
      map_dashv' := fun _ _ ↦ rfl
      map_vdash' := fun _ _ ↦ rfl }
  have hnilB : IsNilpotent K ↥S' :=
    DialgebraHom.isNilpotent_of_surjective fstB (fun b ↦ ⟨(b, 0), rfl⟩)
      ((isNilpotent_iff_of_equiv K S Φ).mp hnil)
  have hdim : Module.finrank K ↥S' + 1 = Module.finrank K S := by
    let eNull : NullDialgebra K ≃ₗ[K] K :=
      { toFun := NullDialgebra.toInner
        invFun := NullDialgebra.of
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have _instFinN : Module.Finite K (NullDialgebra K) := Module.Finite.equiv eNull.symm
    have hnull : Module.finrank K (NullDialgebra K) = 1 := by
      rw [eNull.finrank_eq, Module.finrank_self]
    rw [← hnull, ← Module.finrank_prod, ← Φ.toLinearEquiv.finrank_eq]
  exact ⟨↥S', inferInstance, inferInstance, inferInstance, hnilB, hdim, ⟨Φ⟩⟩

private lemma power_two_prod_null_snd_eq_zero {B : Type*} [DialgebraRing B]
    [DialgebraModule K B] (p : B × NullDialgebra K) (hp : p ∈ power K (B × NullDialgebra K) 2) :
    p.2 = 0 := by
  rw [power_two] at hp
  have hle : submoduleMulDashv (⊤ : Submodule K (B × NullDialgebra K)) ⊤ ⊔
      submoduleMulVdash ⊤ ⊤ ≤ LinearMap.ker (LinearMap.snd K B (NullDialgebra K)) :=
    sup_le (submoduleMulDashv_le_iff.mpr fun _ _ _ _ ↦ rfl)
      (submoduleMulVdash_le_iff.mpr fun _ _ _ _ ↦ rfl)
  exact hle hp

/-- Cancellation for `B₁ × NullDialgebra K ≃ B₂ × NullDialgebra K`
(`\label{cor:dialgebra-skjelbred-sund}`(i)). -/
theorem equiv_of_prod_null_equiv {B₁ : Type v} {B₂ : Type w}
    [DialgebraRing B₁] [DialgebraModule K B₁] [DialgebraRing B₂] [DialgebraModule K B₂]
    (Φ : DialgebraEquiv K (B₁ × NullDialgebra K) (B₂ × NullDialgebra K)) :
    Nonempty (DialgebraEquiv K B₁ B₂) := by
  let z₁ : B₁ × NullDialgebra K := (0, NullDialgebra.of 1)
  let b₂ : B₂ := (Φ z₁).1
  let c : K := NullDialgebra.toInner (Φ z₁).2
  have hz₁_ann : z₁ ∈ annihilator K (B₁ × NullDialgebra K) := fun p ↦
    ⟨Prod.ext (DialgebraRing.zero_dashv p.1) rfl, Prod.ext (DialgebraRing.dashv_zero p.1) rfl,
      Prod.ext (DialgebraRing.zero_vdash p.1) rfl, Prod.ext (DialgebraRing.vdash_zero p.1) rfl⟩
  have hΦz₁_ann : Φ z₁ ∈ annihilator K (B₂ × NullDialgebra K) :=
    (mem_annihilator_equiv_iff Φ z₁).mpr hz₁_ann
  have hb₂_ann : b₂ ∈ annihilator K B₂ := fun y ↦ by
    have hy := mem_annihilator_iff.mp hΦz₁_ann (y, 0)
    exact ⟨congrArg Prod.fst hy.1, congrArg Prod.fst hy.2.1,
      congrArg Prod.fst hy.2.2.1, congrArg Prod.fst hy.2.2.2⟩
  have hz₁_np2 : z₁ ∉ power K (B₁ × NullDialgebra K) 2 := fun h ↦ by
    have h0 : NullDialgebra.toInner z₁.2 = 0 :=
      congrArg NullDialgebra.toInner (power_two_prod_null_snd_eq_zero z₁ h)
    exact one_ne_zero (h0 : (1 : K) = 0)
  have hΦz₁_np2 : Φ z₁ ∉ power K (B₂ × NullDialgebra K) 2 := fun h ↦ by
    rw [← power_equiv_map Φ 2] at h
    obtain ⟨q, hq, hqeq⟩ := h
    exact hz₁_np2 (Φ.injective hqeq ▸ hq)
  let inl₁ : DialgebraHom K B₁ (B₁ × NullDialgebra K) :=
    { toLinearMap := LinearMap.inl K B₁ (NullDialgebra K)
      map_dashv' := fun _ _ ↦ rfl
      map_vdash' := fun _ _ ↦ rfl }
  by_cases hc : c ≠ 0
  · let ψ : DialgebraHom K (B₂ × NullDialgebra K) B₂ :=
      { toFun := fun p ↦ p.1 - (NullDialgebra.toInner p.2 / c) • b₂
        map_add' := fun p q ↦ by
          change (p.1 + q.1) - ((NullDialgebra.toInner p.2 + NullDialgebra.toInner q.2) / c) • b₂ =
            _
          rw [add_div, add_smul]; abel
        map_smul' := fun r p ↦ by
          change r • p.1 - (r * NullDialgebra.toInner p.2 / c) • b₂ =
            r • (p.1 - (NullDialgebra.toInner p.2 / c) • b₂)
          rw [smul_sub, mul_div_assoc, mul_smul]
        map_dashv' := fun p q ↦ by
          change DialgebraRing.dashv p.1 q.1 - ((0 : K) / c) • b₂ =
            DialgebraRing.dashv (p.1 - (NullDialgebra.toInner p.2 / c) • b₂)
              (q.1 - (NullDialgebra.toInner q.2 / c) • b₂)
          have ha := mem_annihilator_iff.mp hb₂_ann
          simp [sub_eq_add_neg, DialgebraRing.add_dashv, DialgebraRing.dashv_add,
            (ha q.1).1, (ha p.1).2.1, (ha b₂).1]
        map_vdash' := fun p q ↦ by
          change DialgebraRing.vdash p.1 q.1 - ((0 : K) / c) • b₂ =
            DialgebraRing.vdash (p.1 - (NullDialgebra.toInner p.2 / c) • b₂)
              (q.1 - (NullDialgebra.toInner q.2 / c) • b₂)
          have ha := mem_annihilator_iff.mp hb₂_ann
          simp [sub_eq_add_neg, DialgebraRing.add_vdash, DialgebraRing.vdash_add,
            (ha q.1).2.2.1, (ha p.1).2.2.2, (ha b₂).2.2.1] }
    have hψz₁ : ψ (Φ z₁) = 0 := by
      change b₂ - (c / c) • b₂ = 0
      rw [div_self hc, one_smul, sub_self]
    let eLin : B₁ →ₗ[K] B₂ :=
      (ψ : _ →ₗ[K] B₂).comp (Φ.toLinearEquiv.toLinearMap.comp inl₁.toLinearMap)
    have hinj : Function.Injective eLin := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx
      have hker : Φ (x, 0) = (NullDialgebra.toInner (Φ (x, 0)).2 / c) • Φ z₁ := by
        refine Prod.ext (sub_eq_zero.mp hx) (congrArg NullDialgebra.of ?_)
        change NullDialgebra.toInner (Φ (x, 0)).2 =
          (NullDialgebra.toInner (Φ (x, 0)).2 / c) * c
        rw [div_mul_cancel₀ _ hc]
      have hpre := Φ.injective (hker.trans (map_smul Φ _ z₁).symm)
      exact (Submodule.mem_bot K).mpr (by simpa [z₁] using congrArg Prod.fst hpre)
    have hsurj : Function.Surjective eLin := fun y ↦ by
      let p := Φ.symm (y, 0)
      refine ⟨p.1, ?_⟩
      have hp : (p.1, (0 : NullDialgebra K)) = p - NullDialgebra.toInner p.2 • z₁ := by
        refine Prod.ext (by simp [z₁]) ?_
        change (0 : K) = NullDialgebra.toInner p.2 - NullDialgebra.toInner p.2 * (1 : K)
        simp
      have hΦp : Φ (p.1, 0) = (y, 0) - NullDialgebra.toInner p.2 • Φ z₁ := by
        rw [hp, map_sub, map_smul]; simp [p]
      change ψ (Φ (p.1, 0)) = y
      rw [hΦp, map_sub, map_smul, hψz₁, smul_zero, sub_zero]
      change y - ((0 : K) / c) • b₂ = y
      simp
    exact ⟨{ toLinearEquiv := LinearEquiv.ofBijective eLin ⟨hinj, hsurj⟩
             map_dashv' := fun x y ↦ by
               change ψ (Φ (inl₁ (DialgebraRing.dashv x y))) = _
               rw [inl₁.map_dashv, Φ.map_dashv, ψ.map_dashv]; rfl
             map_vdash' := fun x y ↦ by
               change ψ (Φ (inl₁ (DialgebraRing.vdash x y))) = _
               rw [inl₁.map_vdash, Φ.map_vdash, ψ.map_vdash]; rfl }⟩
  · push Not at hc
    have hΦz₁_eq : Φ z₁ = (b₂, 0) := Prod.ext rfl (congrArg NullDialgebra.of hc)
    let inl₂ : DialgebraHom K B₂ (B₂ × NullDialgebra K) :=
      { toLinearMap := LinearMap.inl K B₂ (NullDialgebra K)
        map_dashv' := fun _ _ ↦ rfl
        map_vdash' := fun _ _ ↦ rfl }
    have hb₂_np2 : b₂ ∉ power K B₂ 2 := fun h ↦ by
      have hinl : (b₂, (0 : NullDialgebra K)) ∈ power K (B₂ × NullDialgebra K) 2 := by
        have hmap : (power K B₂ 2).map (inl₂ : B₂ →ₗ[K] B₂ × NullDialgebra K) ≤
            power K (B₂ × NullDialgebra K) 2 := by
          rw [power_two, power_two, Submodule.map_sup]
          refine sup_le ?_ ?_
          · rw [Submodule.map_le_iff_le_comap, submoduleMulDashv_le_iff]
            intro u _ v _
            rw [Submodule.mem_comap, DialgebraHom.coe_toLinearMap, inl₂.map_dashv]
            exact Submodule.mem_sup_left
              (dashv_mem_submoduleMulDashv Submodule.mem_top Submodule.mem_top)
          · rw [Submodule.map_le_iff_le_comap, submoduleMulVdash_le_iff]
            intro u _ v _
            rw [Submodule.mem_comap, DialgebraHom.coe_toLinearMap, inl₂.map_vdash]
            exact Submodule.mem_sup_right
              (vdash_mem_submoduleMulVdash Submodule.mem_top Submodule.mem_top)
        exact hmap ⟨b₂, h, rfl⟩
      rw [← hΦz₁_eq] at hinl
      exact hΦz₁_np2 hinl
    have hb₂_ne : b₂ ≠ 0 := fun h0 ↦ hb₂_np2 (h0 ▸ Submodule.zero_mem _)
    let P := power K B₂ 2
    have hq_ne : P.mkQ b₂ ≠ 0 := fun h ↦ hb₂_np2 ((Submodule.Quotient.mk_eq_zero P).mp h)
    obtain ⟨H₀, hH₀⟩ := Submodule.exists_isCompl (Submodule.span K {P.mkQ b₂})
    let H : Submodule K B₂ := H₀.comap P.mkQ
    have hPH : P ≤ H := fun x hx ↦ by
      change P.mkQ x ∈ H₀
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hx]
      exact H₀.zero_mem
    have hcompH : IsCompl H (Submodule.span K {b₂}) := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨eq_bot_iff.mpr fun x hx ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
      · rcases Submodule.mem_inf.mp hx with ⟨hxH, hxb⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hxb
        have hq : P.mkQ (t • b₂) ∈ Submodule.span K {P.mkQ b₂} ⊓ H₀ :=
          Submodule.mem_inf.mpr ⟨Submodule.mem_span_singleton.mpr ⟨t, (map_smul _ _ _).symm⟩, hxH⟩
        rw [hH₀.disjoint.eq_bot, Submodule.mem_bot, map_smul, smul_eq_zero] at hq
        rcases hq with rfl | hq0
        · simp
        · exact False.elim (hq_ne hq0)
      · have hqx : P.mkQ x ∈ Submodule.span K {P.mkQ b₂} ⊔ H₀ := by
          rw [hH₀.codisjoint.eq_top]; trivial
        obtain ⟨q₁, hq₁, q₂, hq₂, hqeq⟩ := Submodule.mem_sup.mp hqx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hq₁
        obtain ⟨y, hy⟩ := P.mkQ_surjective q₂
        have hyH : y ∈ H := by change P.mkQ y ∈ H₀; rwa [hy]
        have hsub : x - t • b₂ - y ∈ P := by
          rw [← P.ker_mkQ, LinearMap.mem_ker, map_sub, map_sub, map_smul, hy, ← hqeq]; abel
        have hxH : x - t • b₂ ∈ H := by
          rw [← sub_add_cancel (x - t • b₂) y]
          exact H.add_mem (hPH hsub) hyH
        rw [← sub_add_cancel x (t • b₂)]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hxH)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩))
    have hHid : H.IsDialgebraIdeal :=
      { dashv_mem_left' := fun {x y} _ ↦ hPH (by
          change DialgebraRing.dashv x y ∈ power K B₂ 2
          rw [power_two]
          exact Submodule.mem_sup_left (dashv_mem_submoduleMulDashv trivial trivial))
        dashv_mem_right' := fun {x y} _ ↦ hPH (by
          change DialgebraRing.dashv x y ∈ power K B₂ 2
          rw [power_two]
          exact Submodule.mem_sup_left (dashv_mem_submoduleMulDashv trivial trivial))
        vdash_mem_left' := fun {x y} _ ↦ hPH (by
          change DialgebraRing.vdash x y ∈ power K B₂ 2
          rw [power_two]
          exact Submodule.mem_sup_right (vdash_mem_submoduleMulVdash trivial trivial))
        vdash_mem_right' := fun {x y} _ ↦ hPH (by
          change DialgebraRing.vdash x y ∈ power K B₂ 2
          rw [power_two]
          exact Submodule.mem_sup_right (vdash_mem_submoduleMulVdash trivial trivial)) }
    let E₂ : DialgebraEquiv K B₂ (↥H × NullDialgebra K) :=
      prodNullSplitEquiv H b₂ hb₂_ne hb₂_ann hcompH
    let projH : DialgebraHom K (B₂ × NullDialgebra K) (↥H × NullDialgebra K) :=
      { toFun := fun p ↦ ((E₂ p.1).1, p.2)
        map_add' := fun p q ↦ Prod.ext (map_add _ p.1 q.1) rfl
        map_smul' := fun r p ↦ Prod.ext (map_smul _ r p.1) rfl
        map_dashv' := fun p q ↦ Prod.ext (by
          change (E₂ (DialgebraRing.dashv p.1 q.1)).1 =
            DialgebraRing.dashv (E₂ p.1).1 (E₂ q.1).1
          rw [E₂.map_dashv]; rfl) rfl
        map_vdash' := fun p q ↦ Prod.ext (by
          change (E₂ (DialgebraRing.vdash p.1 q.1)).1 =
            DialgebraRing.vdash (E₂ p.1).1 (E₂ q.1).1
          rw [E₂.map_vdash]; rfl) rfl }
    have hEb₂ : (E₂ b₂).1 = 0 := by
      have h1 : E₂.symm ((E₂ b₂).1, (E₂ b₂).2) = b₂ := E₂.symm_apply_apply b₂
      have h2 : E₂.symm (0, NullDialgebra.of 1) = b₂ := by
        change (0 : ↥H).1 + (1 : K) • b₂ = b₂; simp
      exact congrArg Prod.fst (E₂.symm.injective (h1.trans h2.symm))
    let eLin : B₁ →ₗ[K] (↥H × NullDialgebra K) :=
      (projH : _ →ₗ[K] _).comp (Φ.toLinearEquiv.toLinearMap.comp inl₁.toLinearMap)
    have hinj : Function.Injective eLin := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx
      have hp1 : (E₂ (Φ (x, 0)).1).1 = 0 := congrArg Prod.fst hx
      have hp2 : (Φ (x, 0)).2 = 0 := congrArg Prod.snd hx
      let t := NullDialgebra.toInner (E₂ (Φ (x, 0)).1).2
      have hb_eq : (Φ (x, 0)).1 = t • b₂ := by
        have h1 := E₂.symm_apply_apply (Φ (x, 0)).1
        rw [← h1]; change ((E₂ (Φ (x, 0)).1).1).1 + t • b₂ = t • b₂
        rw [hp1]; simp
      have hΦeq : Φ (x, 0) = t • Φ z₁ := by
        rw [hΦz₁_eq]; exact Prod.ext hb_eq (by simp [hp2])
      exact (Submodule.mem_bot K).mpr
        (by simpa [z₁] using congrArg Prod.fst (Φ.injective (hΦeq.trans (map_smul Φ t z₁).symm)))
    have hsurj : Function.Surjective eLin := fun q ↦ by
      let b₂' : B₂ := q.1.1
      let p := Φ.symm (b₂', q.2)
      refine ⟨p.1, ?_⟩
      have hp : (p.1, (0 : NullDialgebra K)) = p - NullDialgebra.toInner p.2 • z₁ := by
        refine Prod.ext (by simp [z₁]) ?_
        change (0 : K) = NullDialgebra.toInner p.2 - NullDialgebra.toInner p.2 * (1 : K)
        simp
      have hΦp : Φ (p.1, 0) = (b₂', q.2) - NullDialgebra.toInner p.2 • Φ z₁ := by
        rw [hp, map_sub, map_smul]; simp [p]
      change projH (Φ (p.1, 0)) = q
      rw [hΦp, hΦz₁_eq]
      refine Prod.ext ?_ ?_
      · change (E₂ (b₂' - NullDialgebra.toInner p.2 • b₂)).1 = q.1
        rw [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, hEb₂, smul_zero, sub_zero]
        have hE : E₂ b₂' = (q.1, 0) := by
          apply E₂.symm.injective
          change E₂.symm (E₂ b₂') = E₂.symm (q.1, 0)
          rw [E₂.symm_apply_apply]
          change b₂' = q.1.1 + (0 : K) • b₂
          simp [b₂']
        rw [hE]
      · change q.2 - NullDialgebra.toInner p.2 • (0 : NullDialgebra K) = q.2
        simp
    let e₁ : DialgebraEquiv K B₁ (↥H × NullDialgebra K) :=
      { toLinearEquiv := LinearEquiv.ofBijective eLin ⟨hinj, hsurj⟩
        map_dashv' := fun x y ↦ by
          change projH (Φ (inl₁ (DialgebraRing.dashv x y))) = _
          rw [inl₁.map_dashv, Φ.map_dashv, projH.map_dashv]; rfl
        map_vdash' := fun x y ↦ by
          change projH (Φ (inl₁ (DialgebraRing.vdash x y))) = _
          rw [inl₁.map_vdash, Φ.map_vdash, projH.map_vdash]; rfl }
    exact ⟨e₁.trans E₂.symm⟩

end SplitAndCancellation

section OneDimAndBounds
variable {K : Type u} {S : Type v} [Field K] [DialgebraRing S] [DialgebraModule K S]

/-- A dialgebra is *properly split* if it decomposes as `S' ⊕ K e` with `S' ≠ ⊥` a dialgebra
ideal and `e ≠ 0` in the annihilator. -/
def IsProperSplit (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] : Prop :=
  ∃ (S' : Submodule R A) (e : A),
    S' ≠ ⊥ ∧ e ≠ 0 ∧ e ∈ annihilator R A ∧ S'.IsDialgebraIdeal ∧ IsCompl S' (Submodule.span R {e})

theorem isProperSplit_def (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A]
    [DialgebraModule R A] :
    IsProperSplit R A ↔
      ∃ (S' : Submodule R A) (e : A),
        S' ≠ ⊥ ∧ e ≠ 0 ∧ e ∈ annihilator R A ∧ S'.IsDialgebraIdeal ∧
        IsCompl S' (Submodule.span R {e}) := Iff.rfl

/-- Every 1-dimensional nilpotent dialgebra over `K` is isomorphic to `NullDialgebra K`
(`\label{cor:dialgebra-skjelbred-sund}`(ii)). -/
theorem equiv_nullDialgebra_of_finrank_eq_one (hdim : Module.finrank K S = 1)
    (hnil : IsNilpotent K S) : Nonempty (DialgebraEquiv K S (NullDialgebra K)) := by
  have hfin : Module.Finite K S := Module.finite_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  have hnt : Nontrivial S := Module.nontrivial_of_finrank_pos (R := K) (M := S)
    (by rw [hdim]; exact zero_lt_one)
  have hann_ne : annihilator K S ≠ ⊥ := annihilator_ne_bot_of_isNilpotent K S hnil
  have hann_top : annihilator K S = ⊤ := by
    have : Nontrivial (annihilator K S) := Submodule.nontrivial_iff_ne_bot.mpr hann_ne
    have hpos : 0 < Module.finrank K (annihilator K S) := Module.finrank_pos
    have hle : Module.finrank K (annihilator K S) ≤ 1 := hdim ▸ Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (by rw [hdim]; omega)
  let e : S ≃ₗ[K] NullDialgebra K :=
    ((Module.finBasis K S).reindex (finCongr hdim)).equivFun.trans
      (LinearEquiv.funUnique (Fin 1) K K)
  refine ⟨{ toLinearEquiv := e, map_dashv' := fun x y ↦ ?_, map_vdash' := fun x y ↦ ?_ }⟩
  · have hx : x ∈ annihilator K S := hann_top ▸ Submodule.mem_top
    rw [(mem_annihilator_iff.mp hx y).1]
    change e 0 = 0
    rw [map_zero]
  · have hx : x ∈ annihilator K S := hann_top ▸ Submodule.mem_top
    rw [(mem_annihilator_iff.mp hx y).2.2.1]
    change e 0 = 0
    rw [map_zero]

/-- Any 1-dimensional dialgebra is not properly split
(`\label{cor:dialgebra-skjelbred-sund}`(ii)). -/
theorem not_isProperSplit_of_finrank_eq_one (hdim : Module.finrank K S = 1) :
    ¬ IsProperSplit K S := by
  rintro ⟨S', e, hSne, he0, _, _, hcomp⟩
  have hfin : Module.Finite K S := Module.finite_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  have hStop : S' = ⊤ := by
    have : Nontrivial S' := Submodule.nontrivial_iff_ne_bot.mpr hSne
    have hpos : 0 < Module.finrank K S' := Module.finrank_pos
    have hle : Module.finrank K S' ≤ 1 := hdim ▸ Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (by rw [hdim]; omega)
  have hdisj := hcomp.disjoint.eq_bot
  rw [hStop, top_inf_eq] at hdisj
  exact he0 ((Submodule.mem_bot K).mp (hdisj ▸ Submodule.mem_span_singleton_self e))

/-- Any 1-dimensional dialgebra admits no decomposition `B × NullDialgebra K`
with `Nontrivial B`. -/
theorem not_exists_nontrivial_prod_null_of_finrank_eq_one (hdim : Module.finrank K S = 1) :
    ¬ ∃ (B : Type v) (_ : DialgebraRing B) (_ : DialgebraModule K B),
        Nontrivial B ∧ Nonempty (DialgebraEquiv K S (B × NullDialgebra K)) := by
  rintro ⟨B, _, _, hnt, ⟨e⟩⟩
  have hfin : Module.Finite K S := Module.finite_of_finrank_pos (by rw [hdim]; exact zero_lt_one)
  have hfinP : Module.Finite K (B × NullDialgebra K) := Module.Finite.equiv e.toLinearEquiv
  have hfinB : Module.Finite K B := Module.Finite.of_injective (LinearMap.inl K B (NullDialgebra K))
    LinearMap.inl_injective
  let eNull : NullDialgebra K ≃ₗ[K] K :=
    { toFun := NullDialgebra.toInner
      invFun := NullDialgebra.of
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _instFinN : Module.Finite K (NullDialgebra K) := Module.Finite.equiv eNull.symm
  have hpos : 0 < Module.finrank K B := Module.finrank_pos
  have h1 : Module.finrank K B + Module.finrank K (NullDialgebra K) = 1 := by
    rw [← Module.finrank_prod, ← e.toLinearEquiv.finrank_eq, hdim]
  have hnull : Module.finrank K (NullDialgebra K) = 1 := by
    rw [eNull.finrank_eq, Module.finrank_self]
  omega

/-- When `2 ≤ finrank K S`, `IsProperSplit K S ↔ IsSplit K S`. -/
theorem isProperSplit_iff_isSplit_of_two_le_finrank
    (hdim : 2 ≤ Module.finrank K S) : IsProperSplit K S ↔ IsSplit K S := by
  refine ⟨fun ⟨S', e, _, he0, heann, hSid, hcomp⟩ ↦ ⟨S', e, he0, heann, hSid, hcomp⟩,
    fun ⟨S', e, he0, heann, hSid, hcomp⟩ ↦ ?_⟩
  refine ⟨S', e, fun hbot ↦ ?_, he0, heann, hSid, hcomp⟩
  have hcod := hcomp.codisjoint.eq_top
  rw [hbot, bot_sup_eq] at hcod
  have hle : Module.finrank K (Submodule.span K {e}) ≤ 1 := finrank_span_singleton he0 |>.le
  rw [hcod, finrank_top] at hle
  omega

/-- Every non-split nilpotent dialgebra of dimension `≥ 2` satisfies `1 ≤ dim Ann(S) < dim S`
(`\label{cor:dialgebra-skjelbred-sund}`(ii)). -/
theorem one_le_finrank_annihilator_lt_of_not_isSplit [Module.Finite K S]
    (hdim : 2 ≤ Module.finrank K S) (hnil : IsNilpotent K S) (hns : ¬ IsSplit K S) :
    1 ≤ Module.finrank K (annihilator K S) ∧
      Module.finrank K (annihilator K S) < Module.finrank K S := by
  have hnt : Nontrivial S := Module.nontrivial_of_finrank_pos (R := K) (M := S) (by omega)
  have hann_ne : annihilator K S ≠ ⊥ := annihilator_ne_bot_of_isNilpotent K S hnil
  have : Nontrivial (annihilator K S) := Submodule.nontrivial_iff_ne_bot.mpr hann_ne
  have h1 : 1 ≤ Module.finrank K (annihilator K S) := Module.finrank_pos
  refine ⟨h1, ?_⟩
  by_contra hge
  have hle : Module.finrank K S ≤ Module.finrank K (annihilator K S) := by omega
  have hann_top : annihilator K S = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle)
  obtain ⟨e, he0⟩ := exists_ne (0 : S)
  obtain ⟨S', hcomp⟩ := Submodule.exists_isCompl (Submodule.span K {e})
  have heann : e ∈ annihilator K S := hann_top ▸ Submodule.mem_top
  have hSid : S'.IsDialgebraIdeal :=
    { dashv_mem_left' := fun {x y} _ ↦ by
        have hx : x ∈ annihilator K S := hann_top ▸ Submodule.mem_top
        rw [(mem_annihilator_iff.mp hx y).1]; exact S'.zero_mem
      dashv_mem_right' := fun {x y} _ ↦ by
        have hy : y ∈ annihilator K S := hann_top ▸ Submodule.mem_top
        rw [(mem_annihilator_iff.mp hy x).2.1]; exact S'.zero_mem
      vdash_mem_left' := fun {x y} _ ↦ by
        have hx : x ∈ annihilator K S := hann_top ▸ Submodule.mem_top
        rw [(mem_annihilator_iff.mp hx y).2.2.1]; exact S'.zero_mem
      vdash_mem_right' := fun {x y} _ ↦ by
        have hy : y ∈ annihilator K S := hann_top ▸ Submodule.mem_top
        rw [(mem_annihilator_iff.mp hy x).2.2.2]; exact S'.zero_mem }
  exact hns ⟨S', e, he0, heann, hSid, hcomp.symm⟩

end OneDimAndBounds

end DialgebraModule

/-! ### 2. Skjelbred--Sund orbit space and classification bijection -/

/-- Bundled left-symmetric dialgebra over `K` in universe `u`. -/
structure LeftSymmetricDialgebra (K : Type u) [Field K] : Type (u + 1) where
  /-- Underlying carrier type of the dialgebra. -/
  carrier : Type u
  /-- Left-symmetric dialgebra ring structure on `carrier`. -/
  instLSDA : LeftSymmetricDialgebraRing carrier
  /-- `K`-dialgebra module structure on `carrier`. -/
  instModule : DialgebraModule K carrier

namespace LeftSymmetricDialgebra

instance instCoeSort (K : Type u) [Field K] : CoeSort (LeftSymmetricDialgebra K) (Type u) :=
  ⟨LeftSymmetricDialgebra.carrier⟩

instance instLeftSymmetricDialgebraRing {K : Type u} [Field K] (A : LeftSymmetricDialgebra K) :
    LeftSymmetricDialgebraRing A := A.instLSDA

instance instDialgebraModule {K : Type u} [Field K] (A : LeftSymmetricDialgebra K) :
    DialgebraModule K A := A.instModule

/-- Equivalence relation of dialgebra isomorphism on `LeftSymmetricDialgebra K`. -/
def isoSetoid (K : Type u) [Field K] : Setoid (LeftSymmetricDialgebra K) where
  r A B := Nonempty (DialgebraEquiv K A B)
  iseqv :=
    ⟨fun _ ↦ ⟨DialgebraEquiv.refl⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp] theorem isoSetoid_iff {K : Type u} [Field K] (A B : LeftSymmetricDialgebra K) :
    isoSetoid K A B ↔ Nonempty (DialgebraEquiv K A B) := Iff.rfl

end LeftSymmetricDialgebra

namespace DialgebraModule

section AdmissibleSubspaces
variable (K : Type u) (A : Type v) [Field K] [LeftSymmetricDialgebraRing A] [DialgebraModule K A]

/-- The set `𝒢_s(A)` of `s`-dimensional subspaces `W ≤ H2 K A K` with `Ann(A) ∩ Ann(W) = 0`. -/
def admissibleSubspaces (s : ℕ) : Type (max u v) :=
  { W : Submodule K (H2 K A K) // Module.finrank K W = s ∧ subspaceAnnihilator W = ⊥ }

/-- The `DialgebraAut K A`-orbit equivalence relation on `admissibleSubspaces K A s`. -/
def autOrbitSetoid (s : ℕ) : Setoid (admissibleSubspaces K A s) where
  r W₁ W₂ := ∃ φ : DialgebraAut K A,
    W₁.1.map (actH2 (V := K) φ : H2 K A K →ₗ[K] H2 K A K) = W₂.1
  iseqv :=
    ⟨fun W ↦ ⟨1, by
       ext c
       simp only [Submodule.mem_map, LinearEquiv.coe_coe, actH2_one, exists_eq_right]⟩,
     fun ⟨φ, hφ⟩ ↦ ⟨φ⁻¹, by
       rw [← hφ]
       ext c
       simp only [Submodule.mem_map, LinearEquiv.coe_coe]
       refine ⟨fun ⟨y, ⟨x, hx, hy⟩, hc⟩ ↦ ?_, fun hc ↦ ⟨actH2 (V := K) φ c, ⟨c, hc, rfl⟩, ?_⟩⟩
       · rw [← hc, ← hy, ← actH2_mul, mul_inv_cancel, actH2_one]; exact hx
       · rw [← actH2_mul, mul_inv_cancel, actH2_one]⟩,
     fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨φ * ψ, by
       rw [← hψ, ← hφ]
       ext c
       simp only [Submodule.mem_map, LinearEquiv.coe_coe]
       refine ⟨fun ⟨x, hx, hc⟩ ↦ ⟨actH2 (V := K) φ x, ⟨x, hx, rfl⟩, ?_⟩,
         fun ⟨y, ⟨x, hx, hy⟩, hc⟩ ↦ ⟨x, hx, ?_⟩⟩
       · rw [← hc, actH2_mul]
       · rw [← hc, ← hy, actH2_mul]⟩⟩

variable {K A}

@[simp] theorem admissibleSubspaces_finrank {s : ℕ} (W : admissibleSubspaces K A s) :
    Module.finrank K W.1 = s := W.2.1

@[simp] theorem admissibleSubspaces_subspaceAnnihilator {s : ℕ} (W : admissibleSubspaces K A s) :
    subspaceAnnihilator W.1 = ⊥ := W.2.2

@[simp] theorem autOrbitSetoid_iff {s : ℕ} (W₁ W₂ : admissibleSubspaces K A s) :
    autOrbitSetoid K A s W₁ W₂ ↔
      ∃ φ : DialgebraAut K A,
        W₁.1.map (actH2 (V := K) φ : H2 K A K →ₗ[K] H2 K A K) = W₂.1 := Iff.rfl

/-- Chooses a `2`-cocycle `θ ∈ Z²(A, K^s)` whose coordinate classes form a basis of
`W ∈ admissibleSubspaces K A s`. -/
noncomputable def cocycleOfAdmissible {s : ℕ} [NeZero s]
    (W : admissibleSubspaces K A s) : Cocycle2 K A (Fin s → K) :=
  let _ : Module.Finite K W.1 := Module.finite_of_finrank_pos (by rw [W.2.1]; exact NeZero.pos s)
  let b : Module.Basis (Fin s) K W.1 := (Module.finBasis K W.1).reindex (finCongr W.2.1)
  piCocycle fun i ↦ Classical.choose (H2.mk_surjective (b i).1)

@[simp] theorem coordSpan_cocycleOfAdmissible {s : ℕ} [NeZero s]
    (W : admissibleSubspaces K A s) : coordSpan (cocycleOfAdmissible W) = W.1 := by
  let _ : Module.Finite K W.1 := Module.finite_of_finrank_pos (by rw [W.2.1]; exact NeZero.pos s)
  let b : Module.Basis (Fin s) K W.1 := (Module.finBasis K W.1).reindex (finCongr W.2.1)
  have hmk : ∀ i : Fin s, H2.mk K A K (coordCocycle (cocycleOfAdmissible W) i) = (b i).1 :=
    fun i ↦ by
      change H2.mk K A K (coordCocycle (piCocycle fun j ↦
        Classical.choose (H2.mk_surjective (b j).1)) i) = (b i).1
      rw [coordCocycle_piCocycle]
      exact Classical.choose_spec (H2.mk_surjective (b i).1)
  rw [coordSpan_def]
  have hrange : Set.range (fun i ↦ H2.mk K A K (coordCocycle (cocycleOfAdmissible W) i)) =
      W.1.subtype '' Set.range b := by
    ext c; simp only [Set.mem_range, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(b i).1, (b i).2, ⟨i, rfl⟩, (hmk i).symm.trans hi⟩,
      fun ⟨_, _, ⟨i, hi1⟩, hi2⟩ ↦ ⟨i, (hmk i).trans (congrArg Subtype.val hi1 |>.trans hi2)⟩⟩
  rw [hrange, ← Submodule.map_span W.1.subtype (Set.range b), b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

@[simp] theorem annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible {s : ℕ} [NeZero s]
    (W : admissibleSubspaces K A s) :
    annihilator K A ⊓ cocycleAnnihilator (cocycleOfAdmissible W).val = ⊥ := by
  rw [annihilator_inf_cocycleAnnihilator_eq_subspaceAnnihilator, coordSpan_cocycleOfAdmissible]
  exact W.2.2

theorem not_isSplit_annihilatorExt_cocycleOfAdmissible {s : ℕ} [NeZero s]
    (W : admissibleSubspaces K A s) :
    ¬ IsSplit K (AnnihilatorExt (cocycleOfAdmissible W).val) := by
  rw [AnnihilatorExt.isSplit_iff_not_linearIndependent (cocycleOfAdmissible W)
    (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W), not_not]
  let _ : Module.Finite K W.1 := Module.finite_of_finrank_pos (by rw [W.2.1]; exact NeZero.pos s)
  let b : Module.Basis (Fin s) K W.1 := (Module.finBasis K W.1).reindex (finCongr W.2.1)
  have hmk : ∀ i : Fin s, H2.mk K A K (coordCocycle (cocycleOfAdmissible W) i) = (b i).1 :=
    fun i ↦ by
      change H2.mk K A K (coordCocycle (piCocycle fun j ↦
        Classical.choose (H2.mk_surjective (b j).1)) i) = (b i).1
      rw [coordCocycle_piCocycle]
      exact Classical.choose_spec (H2.mk_surjective (b i).1)
  simp_rw [hmk]
  exact b.linearIndependent.map' W.1.subtype (Submodule.ker_subtype W.1)

/-- Orbit-equivalent admissible subspaces yield isomorphic annihilator extensions. -/
theorem cocycleOfAdmissible_equiv_of_orbit {s : ℕ} [NeZero s]
    (W₁ W₂ : admissibleSubspaces K A s) (h : autOrbitSetoid K A s W₁ W₂) :
    Nonempty (DialgebraEquiv K (AnnihilatorExt (cocycleOfAdmissible W₁).val)
      (AnnihilatorExt (cocycleOfAdmissible W₂).val)) := by
  obtain ⟨φ, hφ⟩ := h
  rw [AnnihilatorExt.equiv_iff_exists_aut_map_coordSpan
    (cocycleOfAdmissible W₁) (cocycleOfAdmissible W₂)
    (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W₁)
    (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W₂)
    (not_isSplit_annihilatorExt_cocycleOfAdmissible W₁)
    (not_isSplit_annihilatorExt_cocycleOfAdmissible W₂)]
  refine ⟨φ, ?_⟩
  rwa [coordSpan_cocycleOfAdmissible, coordSpan_cocycleOfAdmissible]

/-- Isomorphic annihilator extensions from admissible subspaces lie in the same `Aut(A)`-orbit. -/
theorem orbit_of_cocycleOfAdmissible_equiv {s : ℕ} [NeZero s]
    (W₁ W₂ : admissibleSubspaces K A s)
    (heq : Nonempty (DialgebraEquiv K (AnnihilatorExt (cocycleOfAdmissible W₁).val)
      (AnnihilatorExt (cocycleOfAdmissible W₂).val))) :
    autOrbitSetoid K A s W₁ W₂ := by
  rw [AnnihilatorExt.equiv_iff_exists_aut_map_coordSpan
    (cocycleOfAdmissible W₁) (cocycleOfAdmissible W₂)
    (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W₁)
    (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W₂)
    (not_isSplit_annihilatorExt_cocycleOfAdmissible W₁)
    (not_isSplit_annihilatorExt_cocycleOfAdmissible W₂)] at heq
  obtain ⟨φ, hφ⟩ := heq
  rw [coordSpan_cocycleOfAdmissible, coordSpan_cocycleOfAdmissible] at hφ
  exact ⟨φ, hφ⟩

/-- Realizes a non-split LSDA `S₀` with `S₀ ⧸ Ann(S₀) ≃ A` from an admissible subspace. -/
theorem exists_admissible_equiv_of_quotient_equiv {S₀ : Type u}
    [LeftSymmetricDialgebraRing S₀] [DialgebraModule K S₀] {s : ℕ} [NeZero s]
    (hSns : ¬ IsSplit K S₀) (hSann : Module.finrank K (annihilator K S₀) = s)
    (eA : DialgebraEquiv K (S₀ ⧸ annihilator K S₀) A) :
    ∃ W : admissibleSubspaces K A s,
      Nonempty (DialgebraEquiv K (AnnihilatorExt (cocycleOfAdmissible W).val) S₀) := by
  have hfinAnn : Module.Finite K (annihilator K S₀) :=
    Module.finite_of_finrank_pos (by rw [hSann]; exact NeZero.pos s)
  obtain ⟨θ₀, hθ₀, ⟨Φ₀⟩⟩ := AnnihilatorExt.exists_equiv_fin_of_isNilpotent (K := K) (S := S₀) hSann
  let θ : Cocycle2 K A (Fin s → K) :=
    Cocycle2.mk (comapBilinearPair eA.symm θ₀.val)
      ((comapBilinearPair_mem_cocycle eA.symm θ₀.val).mpr θ₀.mem)
  have hθ : annihilator K A ⊓ cocycleAnnihilator θ.val = ⊥ := by
    dsimp only [θ, Cocycle2.val_mk]
    rw [annihilator_inf_cocycleAnnihilator_comapBilinearPair, hθ₀, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr eA.symm.injective]
  have hΦ : DialgebraEquiv K (AnnihilatorExt θ.val) S₀ :=
    (AnnihilatorExt.equivOfEquiv eA (LinearEquiv.refl K (Fin s → K)) θ₀.val).trans Φ₀
  have hnsθ : ¬ IsSplit K (AnnihilatorExt θ.val) := fun hs ↦
    hSns ((isSplit_iff_of_equiv K _ hΦ).mp hs)
  have hli : LinearIndependent K (fun i : Fin s ↦ H2.mk K A K (coordCocycle θ i)) := by
    by_contra hdep
    exact hnsθ ((AnnihilatorExt.isSplit_iff_not_linearIndependent θ hθ).mpr hdep)
  let b : Module.Basis (Fin s) K (coordSpan θ) := Module.Basis.span hli
  let W : admissibleSubspaces K A s :=
    ⟨coordSpan θ, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin],
      by rw [← annihilator_inf_cocycleAnnihilator_eq_subspaceAnnihilator, hθ]⟩
  have heqv : Nonempty (DialgebraEquiv K (AnnihilatorExt (cocycleOfAdmissible W).val)
      (AnnihilatorExt θ.val)) := by
    rw [AnnihilatorExt.equiv_iff_exists_aut_map_coordSpan
      (cocycleOfAdmissible W) θ (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W)
      hθ (not_isSplit_annihilatorExt_cocycleOfAdmissible W) hnsθ]
    refine ⟨1, ?_⟩
    rw [coordSpan_cocycleOfAdmissible]
    ext c
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, actH2_one, exists_eq_right, W]
  obtain ⟨Φ₁⟩ := heqv
  exact ⟨W, ⟨Φ₁.trans hΦ⟩⟩

end AdmissibleSubspaces

section FixedQuotientBijection
variable (K : Type u) (A : Type u) [Field K] [LeftSymmetricDialgebraRing A] [DialgebraModule K A]

/-- Non-split nilpotent LSDAs `S` with `dim Ann(S) = s` and `S ⧸ Ann(S) ≃ A`. -/
def FixedQuotientExtension (s : ℕ) : Type (u + 1) :=
  { S : LeftSymmetricDialgebra K //
    IsNilpotent K S ∧ ¬ IsSplit K S ∧ Module.finrank K (annihilator K S) = s ∧
    Nonempty (DialgebraEquiv K (S ⧸ annihilator K S) A) }

/-- Isomorphism equivalence relation on `FixedQuotientExtension K A s`. -/
def fixedQuotientSetoid (s : ℕ) : Setoid (FixedQuotientExtension K A s) :=
  (LeftSymmetricDialgebra.isoSetoid K).comap Subtype.val

section
variable {K A}
@[simp] theorem fixedQuotientSetoid_iff {s : ℕ} (S₁ S₂ : FixedQuotientExtension K A s) :
    fixedQuotientSetoid K A s S₁ S₂ ↔ Nonempty (DialgebraEquiv K S₁.1 S₂.1) := Iff.rfl
end

/-- Bijection between `Aut(A)`-orbits in `admissibleSubspaces K A s` and isomorphism classes of
non-split nilpotent extensions of `A` with `s`-dimensional annihilator. -/
noncomputable def extOfAdmissibleEquiv (s : ℕ) [NeZero s] (hA : IsNilpotent K A) :
    Quotient (autOrbitSetoid K A s) ≃ Quotient (fixedQuotientSetoid K A s) := by
  let f : admissibleSubspaces K A s → FixedQuotientExtension K A s := fun W ↦
    ⟨⟨AnnihilatorExt (cocycleOfAdmissible W).val, inferInstance, inferInstance⟩,
      AnnihilatorExt.isNilpotent_of_isNilpotent hA,
      not_isSplit_annihilatorExt_cocycleOfAdmissible W,
      AnnihilatorExt.finrank_annihilator_eq _
        (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W),
      AnnihilatorExt.quotient_annihilator_equiv _
        (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W)⟩
  let F : Quotient (autOrbitSetoid K A s) → Quotient (fixedQuotientSetoid K A s) :=
    Quotient.map f fun W₁ W₂ h ↦ cocycleOfAdmissible_equiv_of_orbit W₁ W₂ h
  refine Equiv.ofBijective F ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨W₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨W₂, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound (orbit_of_cocycleOfAdmissible_equiv W₁ W₂ (Quotient.exact hq))
  · obtain ⟨⟨S₀, _, hSns, hSann, ⟨eA⟩⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨W, ⟨Φ⟩⟩ := exists_admissible_equiv_of_quotient_equiv hSns hSann eA
    exact ⟨⟦W⟧, Quotient.sound ⟨Φ⟩⟩

end FixedQuotientBijection

section GlobalSkjelbredSund
variable (K : Type u) [Field K]

/-- Bundled `m`-dimensional finite-dimensional nilpotent LSDAs over `K`. -/
def FiniteNilpotentLSDA (m : ℕ) : Type (u + 1) :=
  { A : LeftSymmetricDialgebra K // Module.Finite K A ∧ Module.finrank K A = m ∧ IsNilpotent K A }

/-- Isomorphism equivalence relation on `FiniteNilpotentLSDA K m`. -/
def finiteNilpotentLSDASetoid (m : ℕ) : Setoid (FiniteNilpotentLSDA K m) :=
  (LeftSymmetricDialgebra.isoSetoid K).comap Subtype.val

section
variable {K}
@[simp] theorem finiteNilpotentLSDASetoid_iff {m : ℕ} (A B : FiniteNilpotentLSDA K m) :
    finiteNilpotentLSDASetoid K m A B ↔ Nonempty (DialgebraEquiv K A.1 B.1) := Iff.rfl
end

/-- Bundled non-split `n`-dimensional nilpotent LSDAs over `K` with `s`-dimensional annihilator. -/
def NonSplitNilpotentLSDA (n s : ℕ) : Type (u + 1) :=
  { S : LeftSymmetricDialgebra K //
    Module.Finite K S ∧ Module.finrank K S = n ∧ IsNilpotent K S ∧ ¬ IsSplit K S ∧
    Module.finrank K (annihilator K S) = s }

/-- Isomorphism equivalence relation on `NonSplitNilpotentLSDA K n s`. -/
def nonSplitNilpotentLSDASetoid (n s : ℕ) : Setoid (NonSplitNilpotentLSDA K n s) :=
  (LeftSymmetricDialgebra.isoSetoid K).comap Subtype.val

section
variable {K}
@[simp] theorem nonSplitNilpotentLSDASetoid_iff {n s : ℕ}
    (S₁ S₂ : NonSplitNilpotentLSDA K n s) :
    nonSplitNilpotentLSDASetoid K n s S₁ S₂ ↔ Nonempty (DialgebraEquiv K S₁.1 S₂.1) := Iff.rfl
end

/-- Transfers any finite-dimensional non-split nilpotent LSDA `S : Type v` (in an arbitrary
universe) to an isomorphic representative in `NonSplitNilpotentLSDA K n s` in universe `u`. -/
noncomputable def NonSplitNilpotentLSDA.ofUniversal {S : Type v} [LeftSymmetricDialgebraRing S]
    [DialgebraModule K S] [Module.Finite K S] {n s : ℕ} (hn : Module.finrank K S = n)
    (hnil : IsNilpotent K S) (hns : ¬ IsSplit K S) (hs : Module.finrank K (annihilator K S) = s) :
    Σ S₀ : NonSplitNilpotentLSDA K n s, DialgebraEquiv K S S₀.1 := by
  let eLin : S ≃ₗ[K] (Fin n → K) := ((Module.finBasis K S).reindex (finCongr hn)).equivFun
  let _instR : DialgebraRing (Fin n → K) := DialgebraRing.ofLinearEquiv eLin
  let _instM : DialgebraModule K (Fin n → K) := DialgebraModule.ofLinearEquiv eLin
  let eDialg : DialgebraEquiv K S (Fin n → K) := DialgebraEquiv.ofLinearEquiv eLin
  let _instL : LeftSymmetricDialgebraRing (Fin n → K) :=
    LeftSymmetricDialgebraRing.leftSymmetricDialgebraRingOfEquiv eDialg
  have hdim : Module.finrank K (Fin n → K) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hann : Module.finrank K (annihilator K (Fin n → K)) = s := by
    have heq : (annihilator K S).map (eDialg : S →ₗ[K] (Fin n → K)) = annihilator K (Fin n → K) :=
      annihilator_equiv_map eDialg
    rw [← heq, (eDialg.toLinearEquiv.submoduleMap (annihilator K S)).symm.finrank_eq, hs]
  exact ⟨⟨⟨Fin n → K, _instL, _instM⟩, inferInstance, hdim,
    (isNilpotent_iff_of_equiv K S eDialg).mp hnil,
    fun h ↦ hns ((isSplit_iff_of_equiv K S eDialg).mpr h), hann⟩, eDialg⟩

/-- Skjelbred--Sund classification bijection (`\label{cor:dialgebra-skjelbred-sund}`(ii)):
for `2 ≤ n` and `1 ≤ s < n`, the disjoint union `⨆ [A], 𝒢_s(A) / Aut(A)` over isomorphism
classes `[A]` of `(n - s)`-dimensional nilpotent LSDAs maps bijectively onto isomorphism classes
of non-split `n`-dimensional nilpotent LSDAs with `s`-dimensional annihilator. -/
noncomputable def skjelbredSundEquiv {n s : ℕ} (_hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s < n) :
    (Σ c : Quotient (finiteNilpotentLSDASetoid K (n - s)),
        Quotient (autOrbitSetoid K c.out.1 s)) ≃
      Quotient (nonSplitNilpotentLSDASetoid K n s) := by
  have : NeZero s := ⟨by omega⟩
  let build : ∀ c : Quotient (finiteNilpotentLSDASetoid K (n - s)),
      admissibleSubspaces K c.out.1 s → NonSplitNilpotentLSDA K n s := fun c W ↦
    let A := c.out.1
    let _ : Module.Finite K A := c.out.2.1
    let θ := cocycleOfAdmissible W
    ⟨⟨AnnihilatorExt θ.val, inferInstance, inferInstance⟩,
      Module.Finite.equiv (AnnihilatorExt.toProdLinearEquiv (θ := θ.val)).symm,
      by rw [AnnihilatorExt.finrank_eq θ.val, c.out.2.2.1]; omega,
      AnnihilatorExt.isNilpotent_of_isNilpotent c.out.2.2.2,
      not_isSplit_annihilatorExt_cocycleOfAdmissible W,
      AnnihilatorExt.finrank_annihilator_eq θ.val
        (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W)⟩
  let F : (Σ c : Quotient (finiteNilpotentLSDASetoid K (n - s)),
      Quotient (autOrbitSetoid K c.out.1 s)) → Quotient (nonSplitNilpotentLSDASetoid K n s) :=
    fun ⟨c, q⟩ ↦ Quotient.liftOn q (fun W ↦ ⟦build c W⟧) fun W₁ W₂ h ↦
      Quotient.sound (cocycleOfAdmissible_equiv_of_orbit W₁ W₂ h)
  refine Equiv.ofBijective F ⟨fun ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨W₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨W₂, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨Φ⟩ : Nonempty (DialgebraEquiv K (AnnihilatorExt (cocycleOfAdmissible W₁).val)
        (AnnihilatorExt (cocycleOfAdmissible W₂).val)) := Quotient.exact hq
    have hq₁ := AnnihilatorExt.quotientAnnihilatorEquiv (cocycleOfAdmissible W₁).val
      (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W₁)
    have hq₂ := AnnihilatorExt.quotientAnnihilatorEquiv (cocycleOfAdmissible W₂).val
      (annihilator_inf_cocycleAnnihilator_cocycleOfAdmissible W₂)
    let eQ : DialgebraEquiv K
        (AnnihilatorExt (cocycleOfAdmissible W₁).val ⧸
          annihilator K (AnnihilatorExt (cocycleOfAdmissible W₁).val))
        (AnnihilatorExt (cocycleOfAdmissible W₂).val ⧸
          annihilator K (AnnihilatorExt (cocycleOfAdmissible W₂).val)) :=
      DialgebraHom.quotEquivOfEqKer
        ((Submodule.dialgebraMkQ (annihilator K (AnnihilatorExt (cocycleOfAdmissible W₂).val))).comp
          Φ.toDialgebraHom)
        (fun y ↦ by
          obtain ⟨p, rfl⟩ := (annihilator K _).mkQ_surjective y
          exact ⟨Φ.symm p, by simp⟩)
        (annihilator K (AnnihilatorExt (cocycleOfAdmissible W₁).val)) <| by
        ext p
        simp only [LinearMap.mem_ker, DialgebraHom.coe_toLinearMap, DialgebraHom.comp_apply,
          DialgebraEquiv.coe_toDialgebraHom, Submodule.dialgebraMkQ_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_annihilator_equiv_iff]
    have hc : c₁ = c₂ := by
      rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
      exact Quotient.sound ⟨hq₁.symm.trans (eQ.trans hq₂)⟩
    subst hc
    exact Sigma.ext rfl (heq_of_eq (Quotient.sound (orbit_of_cocycleOfAdmissible_equiv W₁ W₂ ⟨Φ⟩)))
  · obtain ⟨S, rfl⟩ := Quotient.exists_rep q
    rcases S with ⟨S₀, hSfin, hSdim, hSnil, hSns, hSann⟩
    have _instFinS : Module.Finite K S₀ := hSfin
    let A₀ := S₀ ⧸ annihilator K S₀
    have hAdim : Module.finrank K A₀ = n - s := by
      have hsum : Module.finrank K A₀ + Module.finrank K (annihilator K S₀) =
          Module.finrank K S₀ :=
        Submodule.finrank_quotient_add_finrank (annihilator K S₀)
      rw [hSdim, hSann] at hsum; omega
    let Aobj : FiniteNilpotentLSDA K (n - s) :=
      ⟨⟨A₀, inferInstance, inferInstance⟩, inferInstance, hAdim, isNilpotent_quotient K S₀ _ hSnil⟩
    let c : Quotient (finiteNilpotentLSDASetoid K (n - s)) := ⟦Aobj⟧
    obtain ⟨eA0⟩ : Nonempty (DialgebraEquiv K c.out.1 Aobj.1) := Quotient.exact (Quotient.out_eq c)
    obtain ⟨W, ⟨Φ⟩⟩ := exists_admissible_equiv_of_quotient_equiv hSns hSann eA0.symm
    exact ⟨⟨c, ⟦W⟧⟩, Quotient.sound ⟨Φ⟩⟩

end GlobalSkjelbredSund

end DialgebraModule

end
