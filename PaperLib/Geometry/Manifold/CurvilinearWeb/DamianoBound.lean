/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.CurvilinearWeb.Basic
public import PaperLib.Geometry.Manifold.CurvilinearWeb.SymmetricJet
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Damiano's Rank Bound for Curvilinear Webs

Unconditional proof of Damiano's sharp upper bound on the dimension of the top-degree abelian
relation space `AR(W) = AR^{(n - 1)}(W)` of a real-analytic or complex-analytic curvilinear
`d`-web `W : CurvilinearWeb 𝕜 n d U` on a nonempty open preconnected domain `U ⊆ (Fin n → 𝕜)`
(`2 ≤ n`, `[RCLike 𝕜]`).

## Main declarations

* `CurvilinearWeb.finiteDimensional_abelianRelationSpace`: finite-dimensionality of
  `W.abelianRelationSpace` over `𝕜` for `2 ≤ n`.
* `CurvilinearWeb.finrank_abelianRelationSpace_le_damianoBound`: Damiano's rank bound
  `Module.finrank 𝕜 W.abelianRelationSpace ≤ damianoBound n d`.
* `CurvilinearWeb.abelianRelationSpace_eq_bot_of_le` (`d ≤ n`) and
  `CurvilinearWeb.finrank_abelianRelationSpace_planar_le` (`n = 2`).
-/

public section

noncomputable section

open scoped BigOperators Topology

namespace CurvilinearWeb

private lemma det_basis_ne_zero {𝕜 : Type*} [Field 𝕜] {m : ℕ}
    (B : Module.Basis (Fin m) 𝕜 (Fin m → 𝕜)) :
    (Pi.basisFun 𝕜 (Fin m)).det B ≠ 0 :=
  ((Pi.basisFun 𝕜 (Fin m)).isUnit_det B).ne_zero

private lemma det_curryLeft_injective {𝕜 : Type*} [Field 𝕜] {k : ℕ} :
    Function.Injective ((Pi.basisFun 𝕜 (Fin (k + 1))).det.curryLeft) := by
  intro v₁ v₂ h
  suffices hv0 : v₁ - v₂ = 0 from sub_eq_zero.mp hv0
  have h0 : (Pi.basisFun 𝕜 (Fin (k + 1))).det.curryLeft (v₁ - v₂) = 0 := by
    rw [map_sub, h, sub_self]
  set u := v₁ - v₂
  ext r
  simp only [Pi.zero_apply]
  let e_b := Pi.basisFun 𝕜 (Fin (k + 1))
  let w : Fin k → (Fin (k + 1) → 𝕜) := fun j ↦ e_b (r.succAbove j)
  have hu_exp : u = ∑ s : Fin (k + 1), u s • e_b s := by
    ext t
    simp [e_b, Pi.basisFun_apply, Pi.single_apply]
  have heval : (e_b.det.curryLeft u) w = 0 := by
    rw [h0]
    rfl
  conv_lhs at heval => rw [hu_exp, map_sum]
  have hsum_apply : ∀ (S : Finset (Fin (k + 1)))
      (g : Fin (k + 1) → ((Fin (k + 1) → 𝕜) [⋀^Fin k]→ₗ[𝕜] 𝕜)),
      (∑ s ∈ S, g s) w = ∑ s ∈ S, g s w := by
    intro S g
    classical
    induction S using Finset.induction with
    | empty => simp
    | insert a S haS ih => simp [Finset.sum_insert haS, ih]
  rw [hsum_apply, Finset.sum_eq_single r] at heval
  · simp only [map_smul, _root_.smul_apply, AlternatingMap.curryLeft_apply_apply,
      smul_eq_mul] at heval
    let idx : Fin (k + 1) → Fin (k + 1) := Fin.cases r r.succAbove
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ jb =>
          simp only [idx, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab.symm (Fin.succAbove_ne r jb)
      | succ ja =>
        cases b using Fin.cases with
        | zero =>
          simp only [idx, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab (Fin.succAbove_ne r ja)
        | succ jb =>
          simp only [idx, Fin.cases_succ] at hab
          exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
    let σ : Equiv.Perm (Fin (k + 1)) :=
      Equiv.ofBijective idx (Finite.injective_iff_bijective.mp hidx_inj)
    have hvec : Matrix.vecCons (e_b r) w = e_b ∘ σ := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [hvec] at heval
    let B : Module.Basis (Fin (k + 1)) 𝕜 (Fin (k + 1) → 𝕜) := e_b.reindex σ.symm
    have hBeq : (e_b ∘ σ) = ⇑B := by
      funext i
      simp [B]
    rw [hBeq] at heval
    exact (mul_eq_zero.mp heval).resolve_right (det_basis_ne_zero B)
  · intro s _ hsr
    simp only [map_smul, _root_.smul_apply, AlternatingMap.curryLeft_apply_apply, smul_eq_mul]
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hsr
    have hdup : e_b.det (Matrix.vecCons (e_b s) w) = 0 :=
      e_b.det.map_eq_zero_of_eq (Matrix.vecCons (e_b s) w)
        (show Matrix.vecCons (e_b s) w 0 = Matrix.vecCons (e_b s) w j.succ by simp [w, hj])
        (Fin.succ_ne_zero j).symm
    rw [hdup, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ r) hmem

private lemma multilinear_eq_of_basis_eq {𝕜 : Type*} [Field 𝕜] {m : ℕ} :
    ∀ {q : ℕ} (g₁ g₂ : (Fin q → Fin m → 𝕜) →ₘₗ[𝕜] 𝕜),
      (∀ r : Fin q → Fin m,
        g₁ (fun j ↦ Pi.basisFun 𝕜 (Fin m) (r j)) =
          g₂ (fun j ↦ Pi.basisFun 𝕜 (Fin m) (r j))) →
      ∀ y : Fin q → (Fin m → 𝕜), g₁ y = g₂ y
  | 0, g₁, g₂, h, y => by
    have hy : y = fun j ↦ Pi.basisFun 𝕜 (Fin m) (Fin.elim0 j) := funext fun j ↦ Fin.elim0 j
    rw [hy]
    exact h Fin.elim0
  | q + 1, g₁, g₂, h, y => by
    have hy0 : y 0 = ∑ s : Fin m, y 0 s • Pi.basisFun 𝕜 (Fin m) s := by
      ext t
      simp [Pi.basisFun_apply, Pi.single_apply]
    have hcons : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [hcons, ← MultilinearMap.curryLeft_apply g₁, ← MultilinearMap.curryLeft_apply g₂, hy0,
      map_sum, map_sum, _root_.sum_apply, _root_.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, map_smul, _root_.smul_apply, _root_.smul_apply]
    congr 1
    exact multilinear_eq_of_basis_eq (g₁.curryLeft (Pi.basisFun 𝕜 (Fin m) s))
      (g₂.curryLeft (Pi.basisFun 𝕜 (Fin m) s))
      (fun r' ↦ by
        let r : Fin (q + 1) → Fin m := Fin.cons s r'
        have hcf : Fin.cons (Pi.basisFun 𝕜 (Fin m) s)
            (fun j ↦ Pi.basisFun 𝕜 (Fin m) (r' j)) =
            fun j ↦ Pi.basisFun 𝕜 (Fin m) (r j) := by
          funext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩ <;> rfl
        rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply, hcf]
        exact h r)
      (Fin.tail y)

private lemma exists_calibrated_tangentVector {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U) {x₀ : Fin (k + 1) → 𝕜}
    (hx₀ : x₀ ∈ U) (i : Fin d) :
    ∃ v : Fin (k + 1) → 𝕜,
      (fderiv 𝕜 (W.firstIntegral i) x₀ v = 0 ∧ v ≠ 0) ∧
        (W.volumePullbackOn i ⟨x₀, hx₀⟩).toAlternatingMap =
          (Pi.basisFun 𝕜 (Fin (k + 1))).det.curryLeft v := by
  obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := W.exists_nonzero_tangentVector (by omega) i hx₀
  have hsurj := W.surjective_fderiv i x₀ hx₀
  choose w hw using fun j : Fin k ↦ hsurj (Pi.basisFun 𝕜 (Fin k) j)
  let bvec : Fin (k + 1) → (Fin (k + 1) → 𝕜) := Fin.cons v₀ w
  have hli : LinearIndependent 𝕜 bvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    have happly := congrArg (fderiv 𝕜 (W.firstIntegral i) x₀) hc
    rw [map_sum, map_zero, Fin.sum_univ_succ] at happly
    have h0 : fderiv 𝕜 (W.firstIntegral i) x₀ (c 0 • bvec 0) = 0 := by
      rw [map_smul, show bvec 0 = v₀ from rfl, hv₀_ker, smul_zero]
    rw [h0, zero_add] at happly
    have hc_succ : ∀ j : Fin k, c j.succ = 0 := by
      intro j
      have hj := congrFun happly j
      rw [Finset.sum_apply, Pi.zero_apply] at hj
      simp only [map_smul, show ∀ r : Fin k, bvec r.succ = w r from fun _ ↦ rfl,
        hw, Pi.smul_apply, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul] at hj
      simpa [eq_comm] using hj
    cases idx using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ] at hc
      have htail0 : ∑ j : Fin k, c j.succ • bvec j.succ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hc_succ j, zero_smul]
      rw [htail0, add_zero, show bvec 0 = v₀ from rfl, smul_eq_zero] at hc
      exact hc.resolve_right hv₀_ne
    | succ j => exact hc_succ j
  have hspan_top : Submodule.span 𝕜 (Set.range bvec) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
  let B : Module.Basis (Fin (k + 1)) 𝕜 (Fin (k + 1) → 𝕜) := Module.Basis.mk hli hspan_top.ge
  have hdet_ne : (Pi.basisFun 𝕜 (Fin (k + 1))).det B ≠ 0 := det_basis_ne_zero B
  let c : 𝕜 := ((Pi.basisFun 𝕜 (Fin (k + 1))).det B)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hdet_ne
  refine ⟨c • v₀, ⟨by rw [map_smul, hv₀_ker, smul_zero], smul_ne_zero hc_ne hv₀_ne⟩, ?_⟩
  let lhs : (Fin (k + 1) → 𝕜) [⋀^Fin k]→ₗ[𝕜] 𝕜 :=
    (W.volumePullbackOn i ⟨x₀, hx₀⟩).toAlternatingMap
  let rhs : (Fin (k + 1) → 𝕜) [⋀^Fin k]→ₗ[𝕜] 𝕜 :=
    (Pi.basisFun 𝕜 (Fin (k + 1))).det.curryLeft (c • v₀)
  change lhs = rhs
  have h_on_B : ∀ r : Fin k → Fin (k + 1), lhs (fun j ↦ B (r j)) = rhs (fun j ↦ B (r j)) := by
    intro r
    by_cases h0_in : ∃ j : Fin k, r j = 0
    · obtain ⟨j₀, hj₀⟩ := h0_in
      have hlhs0 : lhs (fun j ↦ B (r j)) = 0 := by
        change W.volumePullbackOn i ⟨x₀, hx₀⟩ (fun j ↦ B (r j)) = 0
        rw [volumePullbackOn_apply]
        refine AlternatingMap.map_coord_zero _ j₀ ?_
        have hBr : B (r j₀) = v₀ := by simp [B, hj₀, bvec]
        rw [hBr, hv₀_ker]
      have hrhs0 : rhs (fun j ↦ B (r j)) = 0 := by
        simp only [rhs, map_smul, _root_.smul_apply, AlternatingMap.curryLeft_apply_apply]
        have hB0 : B (r j₀) = v₀ := by simp [B, hj₀, bvec]
        have h_v0 : ((Pi.basisFun 𝕜 (Fin (k + 1))).det.curryLeft v₀) (fun j ↦ B (r j)) = 0 := by
          rw [AlternatingMap.curryLeft_apply_apply]
          exact AlternatingMap.map_eq_zero_of_eq _ (Matrix.vecCons v₀ fun j ↦ B (r j))
            (show Matrix.vecCons v₀ (fun j ↦ B (r j)) 0 =
              Matrix.vecCons v₀ (fun j ↦ B (r j)) j₀.succ by simp [hB0])
            (Fin.succ_ne_zero j₀).symm
        rw [← AlternatingMap.curryLeft_apply_apply, h_v0, smul_zero]
      rw [hlhs0, hrhs0]
    · push Not at h0_in
      by_cases hinj : Function.Injective r
      · let r' : Fin k → Fin k := fun j ↦ (r j).pred (h0_in j)
        have hr'_inj : Function.Injective r' := fun a b hab ↦
          hinj (by simpa [r', Fin.pred_inj] using hab)
        let σ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective r' (Finite.injective_iff_bijective.mp hr'_inj)
        have hr_eq : (fun j : Fin k ↦ B (r j)) = w ∘ σ := by
          funext j
          have hsucc : (σ j).succ = r j := Fin.succ_pred (r j) (h0_in j)
          simp [B, bvec, ← hsucc]
        rw [hr_eq, lhs.map_perm, rhs.map_perm]
        congr 1
        have hlhs_w : lhs w = 1 := by
          change W.volumePullbackOn i ⟨x₀, hx₀⟩ w = 1
          rw [volumePullbackOn_apply]
          change (Pi.basisFun 𝕜 (Fin k)).det (fun j ↦ fderiv 𝕜 (W.firstIntegral i) x₀ (w j)) = 1
          rw [funext hw, Module.Basis.det_self]
        have hrhs_w : rhs w = 1 := by
          simp only [rhs, map_smul, _root_.smul_apply,
            AlternatingMap.curryLeft_apply_apply, smul_eq_mul]
          have hBw : Matrix.vecCons v₀ w = ⇑B := by
            funext t
            cases t using Fin.cases <;> simp [B, bvec]
          rw [hBw]
          exact inv_mul_cancel₀ hdet_ne
        rw [hlhs_w, hrhs_w]
      · rw [Function.not_injective_iff] at hinj
        obtain ⟨a, b, hab, hne⟩ := hinj
        rw [lhs.map_eq_zero_of_eq _ (by simp [hab]) hne,
          rhs.map_eq_zero_of_eq _ (by simp [hab]) hne]
  ext u
  let f₁ := (lhs.compLinearMap B.equivFun.symm.toLinearMap).toMultilinearMap
  let f₂ := (rhs.compLinearMap B.equivFun.symm.toLinearMap).toMultilinearMap
  have heq_f := multilinear_eq_of_basis_eq f₁ f₂ (fun r ↦ by
    have hB_eq : (fun j ↦ B.equivFun.symm (Pi.basisFun 𝕜 (Fin (k + 1)) (r j))) =
        fun j ↦ B (r j) := by
      funext j
      simp [Pi.basisFun_apply]
    simpa [f₁, f₂, hB_eq] using h_on_B r) (fun j ↦ B.equivFun (u j))
  simpa [f₁, f₂] using heq_f

private lemma hasFPowerSeriesAt_partialSum_eq_diag {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x₀ : E}
    (hp : HasFPowerSeriesAt f p x₀) {σ : ℕ}
    (hbig : (fun z : E ↦ f (x₀ + z)) =O[𝓝 0] (fun z : E ↦ ‖z‖ ^ σ)) :
    (∀ m < σ, ∀ z : E, p m (fun _ ↦ z) = 0) ∧
      (fun z : E ↦ f (x₀ + z) - p σ (fun _ ↦ z)) =O[𝓝 0] (fun z : E ↦ ‖z‖ ^ (σ + 1)) := by
  have hvan : ∀ m < σ, ∀ z : E, p m (fun _ ↦ z) = 0 := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hpsum : p.partialSum (m + 1) = fun z ↦ p m (fun _ ↦ z) := by
        funext z
        rw [FormalMultilinearSeries.partialSum, Finset.sum_eq_single m]
        · intro b hb hne
          have hblt : b < m := Nat.lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hb) hne
          exact ih b hblt (Nat.lt_trans hblt hm) z
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hmem
      have hrem := hp.isBigO_sub_partialSum_pow (m + 1)
      rw [hpsum] at hrem
      have hf_m1 : (fun z : E ↦ f (x₀ + z)) =O[𝓝 0] (fun z : E ↦ ‖z‖ ^ (m + 1)) := by
        refine hbig.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
        filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        simp only [Real.norm_eq_abs, abs_pow, abs_norm, one_mul]
        exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)
      have hp_m1 : (fun z : E ↦ p m (fun _ ↦ z)) =O[𝓝 0] (fun z : E ↦ ‖z‖ ^ (m + 1)) := by
        have hsub := hf_m1.sub hrem
        simpa [sub_sub_cancel] using hsub
      exact hp_m1.continuousMultilinearMap_apply_eq_zero
  refine ⟨hvan, ?_⟩
  have hpsum_σ : p.partialSum (σ + 1) = fun z ↦ p σ (fun _ ↦ z) := by
    funext z
    rw [FormalMultilinearSeries.partialSum, Finset.sum_eq_single σ]
    · intro b hb hne
      exact hvan b (Nat.lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hb) hne) z
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self σ)) hmem
  simpa [hpsum_σ] using hp.isBigO_sub_partialSum_pow (σ + 1)

private def toContinuousMultilinearFinAux {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} :
    ∀ {σ : ℕ} (f : (Fin σ → Fin m → 𝕜) →ₘₗ[𝕜] 𝕜),
      { g : (Fin m → 𝕜) [×σ]→L[𝕜] 𝕜 // ∀ w, g w = f w }
  | 0, f =>
    ⟨(continuousMultilinearCurryFin0 𝕜 (Fin m → 𝕜) 𝕜).symm (f 0), fun w ↦ by
      rw [Subsingleton.elim w 0]
      simp⟩
  | τ + 1, f =>
    let ih := fun x : Fin m → 𝕜 ↦ toContinuousMultilinearFinAux (f.curryLeft x)
    let L : (Fin m → 𝕜) →ₗ[𝕜] (Fin m → 𝕜) [×τ]→L[𝕜] 𝕜 :=
      { toFun := fun x ↦ (ih x).1
        map_add' := fun x y ↦ by
          ext w
          simp only [_root_.add_apply, (ih (x + y)).2, (ih x).2, (ih y).2, map_add]
        map_smul' := fun c x ↦ by
          ext w
          simp only [RingHom.id_apply, _root_.smul_apply, (ih (c • x)).2, (ih x).2, map_smul] }
    ⟨(continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (τ + 1) ↦ (Fin m → 𝕜)) 𝕜).symm
        L.toContinuousLinearMap,
      fun w ↦ by
        have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
        conv_rhs => rw [hw, ← MultilinearMap.curryLeft_apply]
        simpa [L] using (ih (w 0)).2 (Fin.tail w)⟩

private def toContinuousMultilinearFin {𝕜 : Type*} [RCLike 𝕜] {m σ : ℕ}
    (f : (Fin σ → Fin m → 𝕜) →ₘₗ[𝕜] 𝕜) :
    (Fin m → 𝕜) [×σ]→L[𝕜] 𝕜 :=
  (toContinuousMultilinearFinAux f).1

private lemma toContinuousMultilinearFin_apply {𝕜 : Type*} [RCLike 𝕜] {m σ : ℕ}
    (f : (Fin σ → Fin m → 𝕜) →ₘₗ[𝕜] 𝕜) (w : Fin σ → (Fin m → 𝕜)) :
    toContinuousMultilinearFin f w = f w :=
  (toContinuousMultilinearFinAux f).2 w

private lemma comp_submersion_leading_jet {𝕜 : Type*} [RCLike 𝕜] {n m σ : ℕ}
    {u : (Fin n → 𝕜) → (Fin m → 𝕜)} {f : (Fin m → 𝕜) → 𝕜}
    {pf : FormalMultilinearSeries 𝕜 (Fin m → 𝕜) 𝕜} {x₀ : Fin n → 𝕜}
    (hu : AnalyticAt 𝕜 u x₀) (hpf : HasFPowerSeriesAt f pf (u x₀))
    (hfy_σ : (fun y ↦ f (u x₀ + y)) =O[𝓝 0] (fun y ↦ ‖y‖ ^ σ)) :
    (fun z ↦ f (u (x₀ + z)) - pf σ (fun _ ↦ fderiv 𝕜 u x₀ z))
      =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
  let L : (Fin n → 𝕜) →L[𝕜] (Fin m → 𝕜) := fderiv 𝕜 u x₀
  obtain ⟨pu, hpu⟩ := hu
  have hu_diff1 : (fun z ↦ u (x₀ + z) - u x₀) =O[𝓝 0] (fun z ↦ ‖z‖ ^ 1) := by
    have hp1 := hpu.isBigO_sub_partialSum_pow 1
    have hp0 : pu.partialSum 1 = fun _ ↦ u x₀ := by
      funext z
      simp [FormalMultilinearSeries.partialSum, hpu.coeff_zero]
    simpa [hp0] using hp1
  have hu_fderiv : ∀ z : Fin n → 𝕜, pu 1 (fun _ ↦ z) = L z := by
    intro z
    have hfeq : L = continuousMultilinearCurryFin1 𝕜 (Fin n → 𝕜) (Fin m → 𝕜) (pu 1) :=
      hpu.fderiv_eq
    rw [hfeq, continuousMultilinearCurryFin1_apply]
    congr 1
  have hu_diff2 : (fun z ↦ u (x₀ + z) - u x₀ - L z) =O[𝓝 0] (fun z ↦ ‖z‖ ^ 2) := by
    have hp2 := hpu.isBigO_sub_partialSum_pow 2
    have hpsum2 : pu.partialSum 2 = fun z ↦ u x₀ + L z := by
      funext z
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
        hpu.coeff_zero, hu_fderiv z]
    simpa [hpsum2, sub_sub] using hp2
  obtain ⟨_, hrem_f⟩ := hasFPowerSeriesAt_partialSum_eq_diag hpf hfy_σ
  have hcomp_rem : (fun z ↦ f (u x₀ + (u (x₀ + z) - u x₀)) -
      pf σ (fun _ ↦ u (x₀ + z) - u x₀)) =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
    have hadd_cont : ContinuousAt (fun z : Fin n → 𝕜 ↦ x₀ + z) 0 := by fun_prop
    have hu0 : ContinuousAt u (x₀ + (0 : Fin n → 𝕜)) := by
      simpa only [add_zero] using hpu.continuousAt
    have hu_cont : ContinuousAt (fun z : Fin n → 𝕜 ↦ u (x₀ + z) - u x₀) 0 :=
      (hu0.comp hadd_cont).sub (continuousAt_const (y := u x₀))
    have htend : Filter.Tendsto (fun z ↦ u (x₀ + z) - u x₀) (𝓝 0) (𝓝 0) := by
      simpa only [add_zero, sub_self] using hu_cont.tendsto
    refine (hrem_f.comp_tendsto htend).trans ?_
    obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hu_diff1
    let M₁ : ℝ := max C₁ 0
    refine Asymptotics.isBigO_iff.mpr ⟨M₁ ^ (σ + 1), ?_⟩
    filter_upwards [hC₁] with z hz
    simp only [Function.comp_apply, pow_one, Real.norm_eq_abs, abs_pow, abs_norm] at hz ⊢
    calc
      ‖u (x₀ + z) - u x₀‖ ^ (σ + 1)
        ≤ (M₁ * ‖z‖) ^ (σ + 1) :=
          pow_le_pow_left₀ (norm_nonneg _)
            (hz.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (norm_nonneg z))) (σ + 1)
      _ = M₁ ^ (σ + 1) * ‖z‖ ^ (σ + 1) := mul_pow M₁ ‖z‖ (σ + 1)
  have hmult_diff : (fun z ↦ pf σ (fun _ ↦ u (x₀ + z) - u x₀) - pf σ (fun _ ↦ L z))
      =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
    rcases σ with _ | τ
    · have hzero : (fun z ↦ pf 0 (fun _ ↦ u (x₀ + z) - u x₀) - pf 0 (fun _ ↦ L z)) =
          fun _ ↦ (0 : 𝕜) := by
        funext z
        rw [Subsingleton.elim (fun _ : Fin 0 ↦ u (x₀ + z) - u x₀) (fun _ ↦ L z), sub_self]
      rw [hzero]
      exact Asymptotics.isBigO_zero _ _
    · obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hu_diff1
      obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp hu_diff2
      let M : ℝ := max (max C₁ ‖L‖) 0
      refine Asymptotics.isBigO_iff.mpr ⟨‖pf (τ + 1)‖ * (τ + 1 : ℕ) * M ^ τ * max C₂ 0, ?_⟩
      filter_upwards [hC₁, hC₂] with z hz₁ hz₂
      simp only [pow_one, Real.norm_eq_abs, abs_norm, abs_pow] at hz₁ hz₂ ⊢
      have hle_max : max ‖u (x₀ + z) - u x₀‖ ‖L z‖ ≤ M * ‖z‖ := by
        refine max_le ?_ ?_
        · exact hz₁.trans (mul_le_mul_of_nonneg_right
            (le_trans (le_max_left C₁ ‖L‖) (le_max_left _ 0)) (norm_nonneg z))
        · exact (L.le_opNorm z).trans (mul_le_mul_of_nonneg_right
            (le_trans (le_max_right C₁ ‖L‖) (le_max_left _ 0)) (norm_nonneg z))
      have hnorm_sub := (pf (τ + 1)).norm_image_sub_le
        (fun _ ↦ u (x₀ + z) - u x₀) (fun _ ↦ L z)
      simp only [Fintype.card_fin, pi_norm_const] at hnorm_sub
      have hsub_eq : ((fun _ : Fin (τ + 1) ↦ u (x₀ + z) - u x₀) - fun _ ↦ L z) =
          fun _ ↦ u (x₀ + z) - u x₀ - L z := rfl
      rw [hsub_eq, pi_norm_const] at hnorm_sub
      have hM0 : 0 ≤ M := le_max_right _ 0
      have hc_nonneg : 0 ≤ ‖pf (τ + 1)‖ * (τ + 1 : ℕ) :=
        mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
      have hpow_le : (max ‖u (x₀ + z) - u x₀‖ ‖L z‖) ^ τ ≤ (M * ‖z‖) ^ τ :=
        pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hle_max τ
      have hd2_le : ‖u (x₀ + z) - u x₀ - L z‖ ≤ max C₂ 0 * ‖z‖ ^ 2 :=
        hz₂.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (sq_nonneg _))
      calc
        ‖pf (τ + 1) (fun _ ↦ u (x₀ + z) - u x₀) - pf (τ + 1) (fun _ ↦ L z)‖
          ≤ ‖pf (τ + 1)‖ * (τ + 1 : ℕ) * (max ‖u (x₀ + z) - u x₀‖ ‖L z‖) ^ τ *
              ‖u (x₀ + z) - u x₀ - L z‖ := hnorm_sub
        _ ≤ ‖pf (τ + 1)‖ * (τ + 1 : ℕ) * (M * ‖z‖) ^ τ * (max C₂ 0 * ‖z‖ ^ 2) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hpow_le hc_nonneg)
              hd2_le (norm_nonneg _)
              (mul_nonneg hc_nonneg (pow_nonneg (mul_nonneg hM0 (norm_nonneg z)) τ))
        _ = (‖pf (τ + 1)‖ * (τ + 1 : ℕ) * M ^ τ * max C₂ 0) * ‖z‖ ^ (τ + 1 + 1) := by
            rw [mul_pow]
            ring
  have hadd := hcomp_rem.add hmult_diff
  simpa [L, add_sub_cancel, sub_add_sub_cancel] using hadd

private lemma comp_submersion_isBigO_iff {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {u : (Fin n → 𝕜) → (Fin m → 𝕜)} {f : (Fin m → 𝕜) → 𝕜} {x₀ : Fin n → 𝕜}
    (hu : AnalyticAt 𝕜 u x₀) (hsurj : Function.Surjective (fderiv 𝕜 u x₀))
    (hf : AnalyticAt 𝕜 f (u x₀)) :
    ∀ σ : ℕ,
      ((fun z ↦ f (u (x₀ + z))) =O[𝓝 0] (fun z ↦ ‖z‖ ^ σ) ↔
        (fun y ↦ f (u x₀ + y)) =O[𝓝 0] (fun y ↦ ‖y‖ ^ σ))
  | 0 => by
    have hay : ContinuousAt (fun y : Fin m → 𝕜 ↦ u x₀ + y) 0 := by fun_prop
    have hcont_f : ContinuousAt (fun y ↦ f (u x₀ + y)) 0 :=
      ContinuousAt.comp (g := f) (f := fun y ↦ u x₀ + y) (by simpa using hf.continuousAt) hay
    have haz : ContinuousAt (fun z : Fin n → 𝕜 ↦ x₀ + z) 0 := by fun_prop
    have hcont_fu : ContinuousAt (fun z ↦ f (u (x₀ + z))) 0 :=
      ContinuousAt.comp (g := f ∘ u) (f := fun z ↦ x₀ + z)
        (by simpa using (hf.comp hu).continuousAt) haz
    simp only [pow_zero]
    exact ⟨fun _ ↦ hcont_f.norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℝ),
      fun _ ↦ hcont_fu.norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℝ)⟩
  | σ + 1 => by
    have ih := comp_submersion_isBigO_iff hu hsurj hf σ
    obtain ⟨pf, hpf⟩ := hf
    let L : (Fin n → 𝕜) →L[𝕜] (Fin m → 𝕜) := fderiv 𝕜 u x₀
    obtain ⟨secL, hsecL⟩ := LinearMap.exists_rightInverse_of_surjective L.toLinearMap
      (LinearMap.range_eq_top.mpr hsurj)
    let R : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜) := secL.toContinuousLinearMap
    have hLR : ∀ y : Fin m → 𝕜, L (R y) = y := fun y ↦ LinearMap.congr_fun hsecL y
    constructor
    · intro hfu_σ1
      have hfu_σ : (fun z ↦ f (u (x₀ + z))) =O[𝓝 0] (fun z ↦ ‖z‖ ^ σ) := by
        refine hfu_σ1.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
        filter_upwards [Metric.ball_mem_nhds (0 : Fin n → 𝕜) zero_lt_one] with z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        simp only [Real.norm_eq_abs, abs_pow, abs_norm, one_mul]
        exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.le_succ σ)
      have hfy_σ : (fun y ↦ f (u x₀ + y)) =O[𝓝 0] (fun y ↦ ‖y‖ ^ σ) := ih.mp hfu_σ
      have hrem_z := comp_submersion_leading_jet hu hpf hfy_σ
      have hpfL_big : (fun z ↦ pf σ (fun _ ↦ L z)) =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
        have hsub := hfu_σ1.sub hrem_z
        simpa [L, sub_sub_cancel] using hsub
      let P_L : (Fin n → 𝕜) [×σ]→L[𝕜] 𝕜 := (pf σ).compContinuousLinearMap fun _ ↦ L
      have hPL_zero : ∀ z : Fin n → 𝕜, P_L (fun _ ↦ z) = 0 :=
        hpfL_big.continuousMultilinearMap_apply_eq_zero
      have hpf_zero : ∀ y : Fin m → 𝕜, pf σ (fun _ ↦ y) = 0 := fun y ↦ by
        simpa [P_L, hLR y] using hPL_zero (R y)
      obtain ⟨_, hrem_y⟩ := hasFPowerSeriesAt_partialSum_eq_diag hpf hfy_σ
      simpa [hpf_zero] using hrem_y
    · intro hfy_σ1
      have hfy_σ : (fun y ↦ f (u x₀ + y)) =O[𝓝 0] (fun y ↦ ‖y‖ ^ σ) := by
        refine hfy_σ1.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
        filter_upwards [Metric.ball_mem_nhds (0 : Fin m → 𝕜) zero_lt_one] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        simp only [Real.norm_eq_abs, abs_pow, abs_norm, one_mul]
        exact pow_le_pow_of_le_one (norm_nonneg y) hy.le (Nat.le_succ σ)
      obtain ⟨hvan_y, _⟩ := hasFPowerSeriesAt_partialSum_eq_diag hpf hfy_σ1
      have hpf_zero : ∀ y : Fin m → 𝕜, pf σ (fun _ ↦ y) = 0 :=
        hvan_y σ (Nat.lt_succ_self σ)
      have hrem_z := comp_submersion_leading_jet hu hpf hfy_σ
      simpa [hpf_zero] using hrem_z

private lemma unique_scalar_coeff_on_domain {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {U : Set (Fin n → 𝕜)} (W : CurvilinearWeb 𝕜 n d U) (i : Fin d)
    {f₁ f₂ : (Fin (n - 1) → 𝕜) → 𝕜}
    (h : W.scalarPullbackTopForm i f₁ = W.scalarPullbackTopForm i f₂) :
    ∀ x ∈ U, f₁ (W.firstIntegral i x) = f₂ (W.firstIntegral i x) := by
  intro x hx
  have hx_eq := congrFun h ⟨x, hx⟩
  simp only [scalarPullbackTopForm_apply] at hx_eq
  have hsub : (f₁ (W.firstIntegral i x) - f₂ (W.firstIntegral i x)) •
      W.volumePullbackOn i ⟨x, hx⟩ = 0 := by
    rw [sub_smul, hx_eq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (W.volumePullbackOn_ne_zero i ⟨x, hx⟩))

private lemma finset_sum_isBigO {ι α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    {g : α → ℝ} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun z ↦ ∑ i ∈ s, f i z) =O[l] g := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using Asymptotics.isBigO_zero g l
  | insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    simpa [Finset.sum_insert has] using hadd

private lemma finiteDimensional_of_ker_sub {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {F₁ F₂ : Submodule K V} (Ψ : F₁ →ₗ[K] W)
    (hker : ∀ x : F₁, x ∈ LinearMap.ker Ψ → x.1 ∈ F₂) [FiniteDimensional K F₂] :
    FiniteDimensional K F₁ ∧
      Module.finrank K F₁ ≤ Module.finrank K F₂ + Module.finrank K W := by
  let incKer : LinearMap.ker Ψ →ₗ[K] F₂ :=
    { toFun := fun y ↦ ⟨y.1.1, hker y.1 y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinc_inj : Function.Injective incKer := by
    intro a b hab
    have h1 : (incKer a).1 = (incKer b).1 := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext h1)
  have : FiniteDimensional K (LinearMap.ker Ψ) := Module.Finite.of_injective incKer hinc_inj
  obtain ⟨secR, hsecR⟩ := LinearMap.exists_rightInverse_of_surjective
    Ψ.rangeRestrict (LinearMap.range_eq_top.mpr Ψ.surjective_rangeRestrict)
  let splitMap : F₁ →ₗ[K] (LinearMap.range Ψ × LinearMap.ker Ψ) :=
    { toFun := fun x ↦ (Ψ.rangeRestrict x, ⟨x - secR (Ψ.rangeRestrict x), by
        rw [LinearMap.mem_ker, map_sub]
        have h1 : Ψ (secR (Ψ.rangeRestrict x)) = (Ψ.rangeRestrict x).1 :=
          congrArg Subtype.val (LinearMap.congr_fun hsecR (Ψ.rangeRestrict x))
        rw [h1]
        exact sub_self (Ψ x)⟩)
      map_add' := fun x y ↦ by
        ext
        · simp [map_add]
        · simp [map_add]
          abel
      map_smul' := fun c x ↦ by
        ext
        · simp [map_smul]
        · simp [map_smul, smul_sub] }
  have hsplit_inj : Function.Injective splitMap := by
    intro x y hxy
    have h1 : Ψ.rangeRestrict x = Ψ.rangeRestrict y := congrArg Prod.fst hxy
    have h2 : x - secR (Ψ.rangeRestrict x) = y - secR (Ψ.rangeRestrict y) :=
      congrArg (Subtype.val ∘ Prod.snd) hxy
    rw [h1] at h2
    exact sub_left_inj.mp h2
  have : FiniteDimensional K F₁ := Module.Finite.of_injective splitMap hsplit_inj
  have hsum_rk := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrk_ker : Module.finrank K (LinearMap.ker Ψ) ≤ Module.finrank K F₂ :=
    LinearMap.finrank_le_finrank_of_injective hinc_inj
  have hrk_range : Module.finrank K (LinearMap.range Ψ) ≤ Module.finrank K W :=
    Submodule.finrank_le (LinearMap.range Ψ)
  exact ⟨inferInstance, by omega⟩

private lemma finiteDimensional_of_filtration {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (F : ℕ → Submodule K V) (b : ℕ → ℕ)
    (hstep : ∀ τ : ℕ, FiniteDimensional K (F (τ + 1)) →
      FiniteDimensional K (F τ) ∧ Module.finrank K (F τ) ≤ Module.finrank K (F (τ + 1)) + b τ)
    (r σ : ℕ) (hfd : FiniteDimensional K (F (σ + r))) :
    FiniteDimensional K (F σ) ∧
      Module.finrank K (F σ) ≤
        Module.finrank K (F (σ + r)) + ∑ j ∈ Finset.range r, b (σ + j) := by
  induction r generalizing σ with
  | zero =>
    simpa only [Nat.add_zero, Finset.range_zero, Finset.sum_empty] using
      (⟨hfd, le_rfl⟩ : FiniteDimensional K (F (σ + 0)) ∧
        Module.finrank K (F (σ + 0)) ≤ Module.finrank K (F (σ + 0)))
  | succ r ih =>
    have heq_idx : (σ + r) + 1 = σ + (r + 1) := by omega
    have hfd_sr1 : FiniteDimensional K (F ((σ + r) + 1)) := heq_idx.symm ▸ hfd
    obtain ⟨hfd_sr, hle_sr⟩ := hstep (σ + r) hfd_sr1
    obtain ⟨hfd_σ, hle_σ⟩ := ih σ hfd_sr
    have hrk_eq : Module.finrank K (F ((σ + r) + 1)) = Module.finrank K (F (σ + (r + 1))) := by
      rw [heq_idx]
    refine ⟨hfd_σ, ?_⟩
    rw [Finset.sum_range_succ]
    omega

private def chooseScalarCoeff {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ} {U : Set (Fin (k + 1) → 𝕜)}
    (W : CurvilinearWeb 𝕜 (k + 1) d U) (ω : W.abelianRelationSpace) (i : Fin d) :
    (Fin k → 𝕜) → 𝕜 :=
  ((W.isPulledBackAnalyticForm_top_iff i (ω.1 i)).mp
    (((W.mem_abelianRelationSpace_iff ω.1).mp ω.2).1 i)).choose

private lemma chooseScalarCoeff_spec {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U)
    (ω : W.abelianRelationSpace) (i : Fin d) :
    AnalyticOnNhd 𝕜 (chooseScalarCoeff W ω i) (W.firstIntegral i '' U) ∧
      ω.1 i = W.scalarPullbackTopForm i (chooseScalarCoeff W ω i) :=
  ((W.isPulledBackAnalyticForm_top_iff i (ω.1 i)).mp
    (((W.mem_abelianRelationSpace_iff ω.1).mp ω.2).1 i)).choose_spec

private def arJetFiltration {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ} {U : Set (Fin (k + 1) → 𝕜)}
    (W : CurvilinearWeb 𝕜 (k + 1) d U) (x₀ : Fin (k + 1) → 𝕜) (σ : ℕ) :
    Submodule 𝕜 W.abelianRelationSpace where
  carrier := { ω | ∀ i : Fin d, ∃ f : (Fin k → 𝕜) → 𝕜,
    AnalyticOnNhd 𝕜 f (W.firstIntegral i '' U) ∧
      ω.1 i = W.scalarPullbackTopForm i f ∧
      (fun z ↦ f (W.firstIntegral i (x₀ + z))) =O[𝓝 0] (fun z ↦ ‖z‖ ^ σ) }
  zero_mem' i := ⟨0, fun _ _ ↦ analyticAt_const, by ext x w; simp,
    by simpa using Asymptotics.isBigO_zero (fun z : Fin (k + 1) → 𝕜 ↦ ‖z‖ ^ σ) (𝓝 0)⟩
  add_mem' {ω₁ ω₂} h₁ h₂ i := by
    rcases h₁ i with ⟨f₁, hf₁_an, hf₁_eq, hf₁_big⟩
    rcases h₂ i with ⟨f₂, hf₂_an, hf₂_eq, hf₂_big⟩
    refine ⟨f₁ + f₂, fun y hy ↦ (hf₁_an y hy).add (hf₂_an y hy), ?_, hf₁_big.add hf₂_big⟩
    ext x w
    change ((ω₁.1 i x) + (ω₂.1 i x)) w = _
    rw [hf₁_eq, hf₂_eq]
    simp [scalarPullbackTopForm_apply, add_smul]
  smul_mem' c {ω} h i := by
    rcases h i with ⟨f, hf_an, hf_eq, hf_big⟩
    refine ⟨c • f, fun y hy ↦ analyticAt_const.smul (hf_an y hy), ?_, hf_big.const_smul_left c⟩
    ext x w
    change (c • ω.1 i x) w = _
    rw [hf_eq]
    simp [scalarPullbackTopForm_apply, smul_smul]

private lemma eventually_add_mem_domain {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {U : Set (Fin m → 𝕜)}
    (hopen : IsOpen U) {x₀ : Fin m → 𝕜} (hx₀ : x₀ ∈ U) :
    ∀ᶠ z in 𝓝 (0 : Fin m → 𝕜), x₀ + z ∈ U := by
  have hcont : ContinuousAt (fun z : Fin m → 𝕜 ↦ x₀ + z) 0 := by fun_prop
  have htend : Filter.Tendsto (fun z : Fin m → 𝕜 ↦ x₀ + z) (𝓝 0) (𝓝 x₀) := by
    simpa only [add_zero] using hcont.tendsto
  exact htend.eventually (hopen.mem_nhds hx₀)

private lemma chooseScalarCoeff_isBigO {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U) {x₀ : Fin (k + 1) → 𝕜}
    (hx₀ : x₀ ∈ U) {σ : ℕ} {ω : W.abelianRelationSpace}
    (hω : ω ∈ arJetFiltration W x₀ σ) (i : Fin d) :
    (fun z ↦ chooseScalarCoeff W ω i (W.firstIntegral i (x₀ + z)))
      =O[𝓝 0] (fun z ↦ ‖z‖ ^ σ) := by
  rcases hω i with ⟨f, _, hf_eq, hf_big⟩
  have heq_on := unique_scalar_coeff_on_domain W i
    ((chooseScalarCoeff_spec W ω i).2.symm.trans hf_eq)
  have hev : (fun z ↦ chooseScalarCoeff W ω i (W.firstIntegral i (x₀ + z))) =ᶠ[𝓝 0]
      fun z ↦ f (W.firstIntegral i (x₀ + z)) := by
    filter_upwards [eventually_add_mem_domain W.isOpen_domain hx₀] with z hz
      using heq_on (x₀ + z) hz
  exact hf_big.congr' hev.symm Filter.EventuallyEq.rfl

private lemma arJetFiltration_zero_eq_top {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U) {x₀ : Fin (k + 1) → 𝕜}
    (hx₀ : x₀ ∈ U) :
    arJetFiltration W x₀ 0 = ⊤ := by
  ext ω
  simp only [Submodule.mem_top, iff_true]
  intro i
  refine ⟨chooseScalarCoeff W ω i, (chooseScalarCoeff_spec W ω i).1,
    (chooseScalarCoeff_spec W ω i).2, ?_⟩
  have han_comp : AnalyticAt 𝕜 (fun x ↦ chooseScalarCoeff W ω i (W.firstIntegral i x)) x₀ :=
    ((chooseScalarCoeff_spec W ω i).1 _ ⟨x₀, hx₀, rfl⟩).comp
      (W.analyticAt_firstIntegral i x₀ hx₀)
  have hadd_cont : ContinuousAt (fun z : Fin (k + 1) → 𝕜 ↦ x₀ + z) 0 := by fun_prop
  have hc0 : ContinuousAt (fun x ↦ chooseScalarCoeff W ω i (W.firstIntegral i x))
      (x₀ + (0 : Fin (k + 1) → 𝕜)) := by
    simpa only [add_zero] using han_comp.continuousAt
  have hcont : ContinuousAt
      (fun z ↦ chooseScalarCoeff W ω i (W.firstIntegral i (x₀ + z))) 0 :=
    hc0.comp hadd_cont
  simpa only [pow_zero] using hcont.norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℝ)

private def ambientVolumeForm {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ} {U : Set (Fin (k + 1) → 𝕜)}
    (W : CurvilinearWeb 𝕜 (k + 1) d U) (i : Fin d) (x : Fin (k + 1) → 𝕜) :
    (Fin (k + 1) → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜 :=
  ((Pi.basisFun 𝕜 (Fin k)).continuousDet).compContinuousLinearMap
    (fderiv 𝕜 (W.firstIntegral i) x)

private lemma volumePullbackOn_eq_ambientVolumeForm {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U) (i : Fin d) (x : U) :
    W.volumePullbackOn i x = ambientVolumeForm W i x.1 := by
  ext u_vec
  rw [volumePullbackOn_apply]
  change (Pi.basisFun 𝕜 (Fin k)).det (fun j ↦ fderiv 𝕜 (W.firstIntegral i) x.1 (u_vec j)) = _
  rw [ambientVolumeForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Module.Basis.continuousDet_apply]
  rfl

private lemma ambientVolumeForm_sub_isBigO {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U) {x₀ : Fin (k + 1) → 𝕜}
    (hx₀ : x₀ ∈ U) (i : Fin d) :
    (fun z ↦ ambientVolumeForm W i (x₀ + z) - ambientVolumeForm W i x₀)
      =O[𝓝 0] (fun z ↦ ‖z‖) := by
  have han_fd : AnalyticAt 𝕜 (fderiv 𝕜 (W.firstIntegral i)) x₀ :=
    (W.analyticAt_firstIntegral i x₀ hx₀).fderiv
  have han_Ω : AnalyticAt 𝕜 (ambientVolumeForm W i) x₀ := by
    rw [analyticAt_alternating_iff]
    intro I _
    have hexp : (fun x ↦ ambientVolumeForm W i x
        (fun j ↦ Pi.basisFun 𝕜 (Fin (k + 1)) (I j))) =
        ∑ π : Equiv.Perm (Fin k), fun x ↦ (Equiv.Perm.sign π : 𝕜) *
          ∏ j : Fin k, fderiv 𝕜 (W.firstIntegral i) x
            (Pi.basisFun 𝕜 (Fin (k + 1)) (I j)) (π j) := by
      ext x
      rw [Finset.sum_apply, ambientVolumeForm,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Module.Basis.continuousDet_apply, Module.Basis.det_apply]
      simp only [Function.comp_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
        Matrix.det_apply']
    rw [hexp]
    refine Finset.analyticAt_sum Finset.univ fun π _ ↦ analyticAt_const.mul ?_
    have hfin : ∀ s : Finset (Fin k), AnalyticAt 𝕜
        (fun x ↦ ∏ j ∈ s, fderiv 𝕜 (W.firstIntegral i) x
          (Pi.basisFun 𝕜 (Fin (k + 1)) (I j)) (π j)) x₀ := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simpa using analyticAt_const
      | insert j s hjs ih =>
        have hpr : (fun x ↦ ∏ r ∈ insert j s, fderiv 𝕜 (W.firstIntegral i) x
            (Pi.basisFun 𝕜 (Fin (k + 1)) (I r)) (π r)) =
            fun x ↦ fderiv 𝕜 (W.firstIntegral i) x
              (Pi.basisFun 𝕜 (Fin (k + 1)) (I j)) (π j) *
              ∏ r ∈ s, fderiv 𝕜 (W.firstIntegral i) x
                (Pi.basisFun 𝕜 (Fin (k + 1)) (I r)) (π r) :=
          funext fun _ ↦ Finset.prod_insert hjs
        rw [hpr]
        let ev : ((Fin (k + 1) → 𝕜) →L[𝕜] (Fin k → 𝕜)) →L[𝕜] 𝕜 :=
          (ContinuousLinearMap.proj (π j)).comp
            (ContinuousLinearMap.apply 𝕜 (Fin k → 𝕜) (Pi.basisFun 𝕜 (Fin (k + 1)) (I j)))
        exact ((ev.analyticAt _).comp han_fd).mul ih
    exact hfin Finset.univ
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp han_Ω.differentiableAt.hasFDerivAt.isBigO_sub
  have hcont : ContinuousAt (fun z : Fin (k + 1) → 𝕜 ↦ x₀ + z) 0 := by fun_prop
  have htend : Filter.Tendsto (fun z : Fin (k + 1) → 𝕜 ↦ x₀ + z) (𝓝 0) (𝓝 x₀) := by
    simpa only [add_zero] using hcont.tendsto
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [htend.eventually hC] with z hz
  simpa only [add_sub_cancel_left, Real.norm_eq_abs, abs_norm] using hz

private lemma exists_unique_foliation_jet {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U) {x₀ : Fin (k + 1) → 𝕜}
    (hx₀ : x₀ ∈ U) {v : Fin d → (Fin (k + 1) → 𝕜)}
    (hv_ker : ∀ i : Fin d, fderiv 𝕜 (W.firstIntegral i) x₀ (v i) = 0)
    (σ : ℕ) (ω : arJetFiltration W x₀ σ) (i : Fin d) :
    ∃! m : symmMultilinearSubmodule 𝕜 (Fin (k + 1) → 𝕜) σ,
      IsKernelDirectional (v i) m ∧
        ∀ (f : (Fin k → 𝕜) → 𝕜),
          ω.1.1 i = W.scalarPullbackTopForm i f →
            (fun z ↦ f (W.firstIntegral i (x₀ + z)) - m.1 (fun _ ↦ z))
              =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
  let f₀ := chooseScalarCoeff W ω.1 i
  have hf₀_an : AnalyticAt 𝕜 f₀ (W.firstIntegral i x₀) :=
    (chooseScalarCoeff_spec W ω.1 i).1 _ ⟨x₀, hx₀, rfl⟩
  have hu_an : AnalyticAt 𝕜 (W.firstIntegral i) x₀ := W.analyticAt_firstIntegral i x₀ hx₀
  have hsurj := W.surjective_fderiv i x₀ hx₀
  have hf₀_big_z := chooseScalarCoeff_isBigO W hx₀ ω.2 i
  have hf₀_big_y := (comp_submersion_isBigO_iff hu_an hsurj hf₀_an σ).mp hf₀_big_z
  obtain ⟨pf₀, hpf₀⟩ := hf₀_an
  let L_i : (Fin (k + 1) → 𝕜) →L[𝕜] (Fin k → 𝕜) := fderiv 𝕜 (W.firstIntegral i) x₀
  let P_i : (Fin (k + 1) → 𝕜) [×σ]→L[𝕜] 𝕜 := (pf₀ σ).compContinuousLinearMap fun _ ↦ L_i
  let m₀ := symmJetOfMultilinear P_i
  have hm₀_ker : IsKernelDirectional (v i) m₀ := by
    rw [isKernelDirectional_iff]
    intro w j hwj
    rw [symmJetOfMultilinear_apply]
    have hsum0 : ∑ π : Equiv.Perm (Fin σ), P_i (w ∘ π) = 0 := by
      refine Finset.sum_eq_zero fun π _ ↦ ?_
      change pf₀ σ (fun r ↦ L_i (w (π r))) = 0
      refine (pf₀ σ).map_coord_zero (π.symm j) ?_
      simp [hwj, L_i, hv_ker i]
    rw [hsum0, mul_zero]
  have hm₀_rem_f₀ : (fun z ↦ f₀ (W.firstIntegral i (x₀ + z)) - m₀.1 (fun _ ↦ z))
      =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
    have hlead := comp_submersion_leading_jet hu_an hpf₀ hf₀_big_y
    have hdiag : ∀ z, m₀.1 (fun _ ↦ z) = pf₀ σ (fun _ ↦ L_i z) := fun z ↦
      symmJetOfMultilinear_diag P_i z
    simpa [L_i, hdiag] using hlead
  refine ⟨m₀, ⟨hm₀_ker, fun f hf_eq ↦ ?_⟩, fun m' hm' ↦ ?_⟩
  · have heq_on := unique_scalar_coeff_on_domain W i
      ((chooseScalarCoeff_spec W ω.1 i).2.symm.trans hf_eq)
    have hev : (fun z ↦ f (W.firstIntegral i (x₀ + z)) - m₀.1 (fun _ ↦ z)) =ᶠ[𝓝 0]
        fun z ↦ f₀ (W.firstIntegral i (x₀ + z)) - m₀.1 (fun _ ↦ z) := by
      filter_upwards [eventually_add_mem_domain W.isOpen_domain hx₀] with z hz
      dsimp only [f₀]
      rw [heq_on (x₀ + z) hz]
    exact hm₀_rem_f₀.congr' hev.symm Filter.EventuallyEq.rfl
  · have hm'_f₀ := hm'.2 f₀ (chooseScalarCoeff_spec W ω.1 i).2
    have hdiff_big : (fun z ↦ (m'.1 - m₀.1) (fun _ ↦ z)) =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
      have hsub := hm₀_rem_f₀.sub hm'_f₀
      simpa [sub_sub_sub_cancel_left] using hsub
    let Q := toContinuousMultilinearFin (m'.1 - m₀.1)
    have hQ_big : (fun z ↦ Q (fun _ ↦ z)) =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
      simpa [Q, toContinuousMultilinearFin_apply] using hdiff_big
    have hQ_zero : ∀ z, (m' - m₀).1 (fun _ ↦ z) = 0 := fun z ↦ by
      simpa [Q, toContinuousMultilinearFin_apply] using
        hQ_big.continuousMultilinearMap_apply_eq_zero z
    exact sub_eq_zero.mp (symmMultilinear_eq_zero_of_diag_eq_zero (m' - m₀) hQ_zero)

private lemma foliation_jet_relation {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U) {x₀ : Fin (k + 1) → 𝕜}
    (hx₀ : x₀ ∈ U) {v : Fin d → (Fin (k + 1) → 𝕜)}
    (hv_det : ∀ i : Fin d, (W.volumePullbackOn i ⟨x₀, hx₀⟩).toAlternatingMap =
      (Pi.basisFun 𝕜 (Fin (k + 1))).det.curryLeft (v i))
    {σ : ℕ} (ω : arJetFiltration W x₀ σ)
    (M : Fin d → symmMultilinearSubmodule 𝕜 (Fin (k + 1) → 𝕜) σ)
    (hM_rem : ∀ i : Fin d, (fun z ↦ chooseScalarCoeff W ω.1 i (W.firstIntegral i (x₀ + z)) -
      (M i).1 (fun _ ↦ z)) =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1))) :
    ∀ w : Fin σ → (Fin (k + 1) → 𝕜), ∑ i : Fin d, (M i).1 w • v i = 0 := by
  have hterm_big : ∀ i : Fin d,
      (fun z ↦ chooseScalarCoeff W ω.1 i (W.firstIntegral i (x₀ + z)) •
        ambientVolumeForm W i (x₀ + z) -
        (M i).1 (fun _ ↦ z) • ambientVolumeForm W i x₀) =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
    intro i
    let f_i := chooseScalarCoeff W ω.1 i
    have h1 : (fun z ↦ (f_i (W.firstIntegral i (x₀ + z)) - (M i).1 (fun _ ↦ z)) •
        ambientVolumeForm W i x₀) =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
      obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hM_rem i)
      refine Asymptotics.isBigO_iff.mpr ⟨C * ‖ambientVolumeForm W i x₀‖, ?_⟩
      filter_upwards [hC] with z hz
      rw [norm_smul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    have h2 : (fun z ↦ f_i (W.firstIntegral i (x₀ + z)) •
        (ambientVolumeForm W i (x₀ + z) - ambientVolumeForm W i x₀))
        =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
      have hmul := (chooseScalarCoeff_isBigO W hx₀ ω.2 i).smul
        (ambientVolumeForm_sub_isBigO W hx₀ i)
      simpa [pow_succ, Real.norm_eq_abs, abs_pow, abs_norm] using hmul
    have hadd := h1.add h2
    have hident : ∀ z,
        (f_i (W.firstIntegral i (x₀ + z)) - (M i).1 (fun _ ↦ z)) • ambientVolumeForm W i x₀ +
          f_i (W.firstIntegral i (x₀ + z)) •
            (ambientVolumeForm W i (x₀ + z) - ambientVolumeForm W i x₀) =
          f_i (W.firstIntegral i (x₀ + z)) • ambientVolumeForm W i (x₀ + z) -
            (M i).1 (fun _ ↦ z) • ambientVolumeForm W i x₀ := fun z ↦ by
      rw [sub_smul, smul_sub]
      abel
    simpa [hident] using hadd
  have hsum_big :
      (fun z ↦ ∑ i : Fin d, (chooseScalarCoeff W ω.1 i (W.firstIntegral i (x₀ + z)) •
        ambientVolumeForm W i (x₀ + z) - (M i).1 (fun _ ↦ z) • ambientVolumeForm W i x₀))
          =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) :=
    finset_sum_isBigO Finset.univ fun i _ ↦ hterm_big i
  have hev_rel : (fun z ↦ ∑ i : Fin d, chooseScalarCoeff W ω.1 i (W.firstIntegral i (x₀ + z)) •
      ambientVolumeForm W i (x₀ + z)) =ᶠ[𝓝 0]
      fun _ ↦ (0 : (Fin (k + 1) → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜) := by
    filter_upwards [eventually_add_mem_domain W.isOpen_domain hx₀] with z hz
    have hpt : (∑ i : Fin d, ω.1.1 i) ⟨x₀ + z, hz⟩ = 0 := by
      rw [((W.mem_abelianRelationSpace_iff ω.1.1).mp ω.1.2).2]
      rfl
    rw [Finset.sum_apply] at hpt
    have hterm_eq : ∀ i : Fin d, ω.1.1 i ⟨x₀ + z, hz⟩ =
        chooseScalarCoeff W ω.1 i (W.firstIntegral i (x₀ + z)) •
          ambientVolumeForm W i (x₀ + z) := fun i ↦ by
      rw [(chooseScalarCoeff_spec W ω.1 i).2, scalarPullbackTopForm_apply,
        volumePullbackOn_eq_ambientVolumeForm W i ⟨x₀ + z, hz⟩]
    simpa [hterm_eq] using hpt
  have hjet_Ω_big : (fun z ↦ ∑ i : Fin d, (M i).1 (fun _ ↦ z) • ambientVolumeForm W i x₀)
      =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
    have hev_neg : (fun z ↦ ∑ i : Fin d, (chooseScalarCoeff W ω.1 i (W.firstIntegral i (x₀ + z)) •
        ambientVolumeForm W i (x₀ + z) - (M i).1 (fun _ ↦ z) • ambientVolumeForm W i x₀)) =ᶠ[𝓝 0]
        fun z ↦ -∑ i : Fin d, (M i).1 (fun _ ↦ z) • ambientVolumeForm W i x₀ := by
      filter_upwards [hev_rel] with z hz
      rw [Finset.sum_sub_distrib, hz, zero_sub]
    exact Asymptotics.isBigO_neg_left.mp (hsum_big.congr' hev_neg Filter.EventuallyEq.rfl)
  let Q_Ω : (Fin (k + 1) → 𝕜) [×σ]→L[𝕜] ((Fin (k + 1) → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜) :=
    ∑ i : Fin d, (toContinuousMultilinearFin (M i).1).smulRight (ambientVolumeForm W i x₀)
  have hQ_Ω_big : (fun z ↦ Q_Ω (fun _ ↦ z)) =O[𝓝 0] (fun z ↦ ‖z‖ ^ (σ + 1)) := by
    simpa [Q_Ω, _root_.sum_apply, ContinuousMultilinearMap.smulRight_apply,
      toContinuousMultilinearFin_apply] using hjet_Ω_big
  have hdiag_vec : ∀ z : Fin (k + 1) → 𝕜, ∑ i : Fin d, (M i).1 (fun _ ↦ z) • v i = 0 := by
    intro z
    have hΩ0 : ∑ i : Fin d, (M i).1 (fun _ ↦ z) • ambientVolumeForm W i x₀ = 0 := by
      simpa [Q_Ω, _root_.sum_apply, ContinuousMultilinearMap.smulRight_apply,
        toContinuousMultilinearFin_apply] using
        hQ_Ω_big.continuousMultilinearMap_apply_eq_zero z
    have halt0 : ∑ i : Fin d, (M i).1 (fun _ ↦ z) •
        (W.volumePullbackOn i ⟨x₀, hx₀⟩).toAlternatingMap = 0 := by
      have hvol_eq : ∀ i : Fin d, ambientVolumeForm W i x₀ = W.volumePullbackOn i ⟨x₀, hx₀⟩ :=
        fun i ↦ (volumePullbackOn_eq_ambientVolumeForm W i ⟨x₀, hx₀⟩).symm
      simp_rw [hvol_eq] at hΩ0
      ext u_vec
      have h2 := DFunLike.congr_fun (congrArg ContinuousAlternatingMap.toAlternatingMap hΩ0) u_vec
      have hsum_c : ∀ (s : Finset (Fin d))
          (g : Fin d → (Fin (k + 1) → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜),
          (∑ i ∈ s, g i).toAlternatingMap u_vec = ∑ i ∈ s, (g i).toAlternatingMap u_vec := by
        intro s g; classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s has ih => simp [Finset.sum_insert has, ih]
      have hsum_a : ∀ (s : Finset (Fin d))
          (g : Fin d → (Fin (k + 1) → 𝕜) [⋀^Fin k]→ₗ[𝕜] 𝕜),
          (∑ i ∈ s, g i) u_vec = ∑ i ∈ s, g i u_vec := by
        intro s g; classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s has ih => simp [Finset.sum_insert has, ih]
      rw [hsum_c] at h2
      rw [hsum_a]
      exact h2
    simp_rw [hv_det, ← map_smul, ← map_sum] at halt0
    exact det_curryLeft_injective (by simpa using halt0)
  intro w
  ext r
  let m_r : symmMultilinearSubmodule 𝕜 (Fin (k + 1) → 𝕜) σ := ∑ i : Fin d, v i r • M i
  have hm_r_diag : ∀ z, m_r.1 (fun _ ↦ z) = 0 := fun z ↦ by
    have hr := congrFun (hdiag_vec z) r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    simpa [m_r, Submodule.coe_sum, Submodule.coe_smul_of_tower, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, mul_comm] using hr
  have hm_r0 : m_r = 0 := symmMultilinear_eq_zero_of_diag_eq_zero m_r hm_r_diag
  have hw_r := DFunLike.congr_fun (congrArg Subtype.val hm_r0) w
  simpa [m_r, Submodule.coe_sum, Submodule.coe_smul_of_tower, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, mul_comm, Finset.sum_apply] using hw_r

private lemma exact_step_arJetFiltration {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U) {x₀ : Fin (k + 1) → 𝕜}
    (hx₀ : x₀ ∈ U) {v : Fin d → (Fin (k + 1) → 𝕜)}
    (hv_ker : ∀ i : Fin d, fderiv 𝕜 (W.firstIntegral i) x₀ (v i) = 0)
    (hv_det : ∀ i : Fin d, (W.volumePullbackOn i ⟨x₀, hx₀⟩).toAlternatingMap =
      (Pi.basisFun 𝕜 (Fin (k + 1))).det.curryLeft (v i))
    (σ : ℕ) :
    ∃ Ψ : arJetFiltration W x₀ σ →ₗ[𝕜] jetRelationSubmodule 𝕜 (Fin (k + 1) → 𝕜) σ v,
      ∀ x : arJetFiltration W x₀ σ, x ∈ LinearMap.ker Ψ → x.1 ∈ arJetFiltration W x₀ (σ + 1) := by
  let jetMap (ω : arJetFiltration W x₀ σ) (i : Fin d) :
      symmMultilinearSubmodule 𝕜 (Fin (k + 1) → 𝕜) σ :=
    (exists_unique_foliation_jet W hx₀ hv_ker σ ω i).choose
  have hjetMap_spec (ω : arJetFiltration W x₀ σ) (i : Fin d) :=
    (exists_unique_foliation_jet W hx₀ hv_ker σ ω i).choose_spec.1
  have hjetMap_mem (ω : arJetFiltration W x₀ σ) :
      jetMap ω ∈ jetRelationSubmodule 𝕜 (Fin (k + 1) → 𝕜) σ v :=
    mem_jetRelationSubmodule_iff.mpr ⟨fun i ↦ (hjetMap_spec ω i).1,
      foliation_jet_relation W hx₀ hv_det ω (jetMap ω) fun i ↦
        (hjetMap_spec ω i).2 _ (chooseScalarCoeff_spec W ω.1 i).2⟩
  have hnhds_U := eventually_add_mem_domain W.isOpen_domain hx₀
  let Ψ : arJetFiltration W x₀ σ →ₗ[𝕜] jetRelationSubmodule 𝕜 (Fin (k + 1) → 𝕜) σ v :=
    { toFun := fun ω ↦ ⟨jetMap ω, hjetMap_mem ω⟩
      map_add' := fun ω₁ ω₂ ↦ by
        ext i w
        have hmem_add := (jetRelationSubmodule 𝕜 _ σ v).add_mem (hjetMap_mem ω₁) (hjetMap_mem ω₂)
        have huniq := (exists_unique_foliation_jet W hx₀ hv_ker σ (ω₁ + ω₂) i).unique
          (hjetMap_spec (ω₁ + ω₂) i)
          ⟨(mem_jetRelationSubmodule_iff.mp hmem_add).1 i, fun f hf_eq ↦ by
            have hf12 : (ω₁ + ω₂).1.1 i =
                W.scalarPullbackTopForm i
                  (chooseScalarCoeff W ω₁.1 i + chooseScalarCoeff W ω₂.1 i) := by
              ext x u_vec
              change (ω₁.1.1 i x + ω₂.1.1 i x) u_vec = _
              rw [(chooseScalarCoeff_spec W ω₁.1 i).2, (chooseScalarCoeff_spec W ω₂.1 i).2]
              simp [scalarPullbackTopForm_apply, add_smul]
            have heq_on := unique_scalar_coeff_on_domain W i (hf12.symm.trans hf_eq)
            have hadd_rem := ((hjetMap_spec ω₁ i).2 _ (chooseScalarCoeff_spec W ω₁.1 i).2).add
              ((hjetMap_spec ω₂ i).2 _ (chooseScalarCoeff_spec W ω₂.1 i).2)
            have hev : (fun z ↦ f (W.firstIntegral i (x₀ + z)) -
                (jetMap ω₁ i + jetMap ω₂ i).1 (fun _ ↦ z)) =ᶠ[𝓝 0]
                fun z ↦ (chooseScalarCoeff W ω₁.1 i (W.firstIntegral i (x₀ + z)) -
                  (jetMap ω₁ i).1 (fun _ ↦ z)) +
                  (chooseScalarCoeff W ω₂.1 i (W.firstIntegral i (x₀ + z)) -
                  (jetMap ω₂ i).1 (fun _ ↦ z)) := by
              filter_upwards [hnhds_U] with z hz
              have hval := heq_on (x₀ + z) hz
              dsimp only [Pi.add_apply] at hval
              rw [← hval]
              change _ - ((jetMap ω₁ i).1 (fun _ ↦ z) + (jetMap ω₂ i).1 (fun _ ↦ z)) = _
              ring
            exact hadd_rem.congr' hev.symm Filter.EventuallyEq.rfl⟩
        exact DFunLike.congr_fun (congrArg Subtype.val huniq) w
      map_smul' := fun c ω ↦ by
        ext i w
        have hmem_smul := (jetRelationSubmodule 𝕜 _ σ v).smul_mem c (hjetMap_mem ω)
        have huniq := (exists_unique_foliation_jet W hx₀ hv_ker σ (c • ω) i).unique
          (hjetMap_spec (c • ω) i)
          ⟨(mem_jetRelationSubmodule_iff.mp hmem_smul).1 i, fun f hf_eq ↦ by
            have hfc : (c • ω).1.1 i =
                W.scalarPullbackTopForm i (c • chooseScalarCoeff W ω.1 i) := by
              ext x u_vec
              change (c • ω.1.1 i x) u_vec = _
              rw [(chooseScalarCoeff_spec W ω.1 i).2]
              simp [scalarPullbackTopForm_apply, smul_smul]
            have heq_on := unique_scalar_coeff_on_domain W i (hfc.symm.trans hf_eq)
            have hsmul_rem :=
              ((hjetMap_spec ω i).2 _ (chooseScalarCoeff_spec W ω.1 i).2).const_smul_left c
            have hev : (fun z ↦ f (W.firstIntegral i (x₀ + z)) -
                (c • jetMap ω i).1 (fun _ ↦ z)) =ᶠ[𝓝 0]
                fun z ↦ c • (chooseScalarCoeff W ω.1 i (W.firstIntegral i (x₀ + z)) -
                  (jetMap ω i).1 (fun _ ↦ z)) := by
              filter_upwards [hnhds_U] with z hz
              have hval := heq_on (x₀ + z) hz
              dsimp only [Pi.smul_apply, smul_eq_mul] at hval ⊢
              rw [← hval]
              change _ - c * (jetMap ω i).1 (fun _ ↦ z) = _
              ring
            exact hsmul_rem.congr' hev.symm Filter.EventuallyEq.rfl⟩
        exact DFunLike.congr_fun (congrArg Subtype.val huniq) w }
  refine ⟨Ψ, fun ω hω_ker i ↦ ?_⟩
  have hm0 : jetMap ω i = 0 := congrFun (congrArg Subtype.val hω_ker) i
  refine ⟨chooseScalarCoeff W ω.1 i, (chooseScalarCoeff_spec W ω.1 i).1,
    (chooseScalarCoeff_spec W ω.1 i).2, ?_⟩
  have hrem := (hjetMap_spec ω i).2 (chooseScalarCoeff W ω.1 i)
    (chooseScalarCoeff_spec W ω.1 i).2
  have hsub0 : (fun z ↦ chooseScalarCoeff W ω.1 i (W.firstIntegral i (x₀ + z)) -
      (jetMap ω i).1 (fun _ ↦ z)) =
      fun z ↦ chooseScalarCoeff W ω.1 i (W.firstIntegral i (x₀ + z)) := by
    funext z
    rw [hm0]
    exact sub_zero _
  rwa [hsub0] at hrem

private lemma arJetFiltration_top_eq_bot {𝕜 : Type*} [RCLike 𝕜] {k d : ℕ}
    {U : Set (Fin (k + 1) → 𝕜)} (W : CurvilinearWeb 𝕜 (k + 1) d U) (hk : 1 ≤ k)
    {x₀ : Fin (k + 1) → 𝕜} (hx₀ : x₀ ∈ U) {v : Fin d → (Fin (k + 1) → 𝕜)}
    (hv_ker : ∀ i : Fin d, fderiv 𝕜 (W.firstIntegral i) x₀ (v i) = 0)
    (hv_det : ∀ i : Fin d, (W.volumePullbackOn i ⟨x₀, hx₀⟩).toAlternatingMap =
      (Pi.basisFun 𝕜 (Fin (k + 1))).det.curryLeft (v i))
    (hv_gp : IsGeneralPositionVec 𝕜 v) :
    arJetFiltration W x₀ (d - (k + 1)) = ⊥ := by
  have hstep_ge : ∀ σ : ℕ, d - (k + 1) ≤ σ →
      arJetFiltration W x₀ σ ≤ arJetFiltration W x₀ (σ + 1) := by
    intro σ hσ ω hω
    obtain ⟨Ψ, hΨ_ker⟩ := exact_step_arJetFiltration W hx₀ hv_ker hv_det σ
    have hfin_zero : Module.finrank 𝕜 (jetRelationSubmodule 𝕜 (Fin (k + 1) → 𝕜) σ v) = 0 := by
      have hle := finrank_jetRelationSubmodule_le
        (by rw [Module.finrank_fin_fun]; omega) σ hv_gp
      rw [Module.finrank_fin_fun] at hle
      have hsub0 : d - (k + 1) - σ = 0 := by omega
      rw [hsub0, mul_zero] at hle
      omega
    have hΨ0 : Ψ ⟨ω, hω⟩ = 0 := by
      by_contra hne
      exact (Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨Ψ ⟨ω, hω⟩, hne⟩))
        hfin_zero
    exact hΨ_ker ⟨ω, hω⟩ hΨ0
  have hall_ge : ∀ m : ℕ,
      arJetFiltration W x₀ (d - (k + 1)) ≤ arJetFiltration W x₀ (d - (k + 1) + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => exact ih.trans (hstep_ge (d - (k + 1) + m) (by omega))
  ext ω
  simp only [Submodule.mem_bot]
  refine ⟨fun hω ↦ ?_, fun h ↦ by simp [h]⟩
  ext i x u_vec
  let g_i : (Fin (k + 1) → 𝕜) → 𝕜 := fun y ↦ chooseScalarCoeff W ω i (W.firstIntegral i y)
  have hg_an : AnalyticOnNhd 𝕜 g_i U := fun y hy ↦
    ((chooseScalarCoeff_spec W ω i).1 _ ⟨y, hy, rfl⟩).comp (W.analyticAt_firstIntegral i y hy)
  obtain ⟨pg, _, hpg⟩ := hg_an x₀ hx₀
  have hpg_zero : ∀ m : ℕ, ∀ z : Fin (k + 1) → 𝕜, pg m (fun _ ↦ z) = 0 := by
    intro m z
    have h_in : ω ∈ arJetFiltration W x₀ (d - (k + 1) + (m + 1)) := hall_ge (m + 1) hω
    have hbig := chooseScalarCoeff_isBigO W hx₀ h_in i
    obtain ⟨hvan, _⟩ := hasFPowerSeriesAt_partialSum_eq_diag hpg.hasFPowerSeriesAt hbig
    exact hvan m (by omega) z
  have hev0 : g_i =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [Metric.eball_mem_nhds x₀ hpg.r_pos] with y hy
    have hsum1 := hpg.hasSum_sub hy
    have hsum2 : HasSum (fun m : ℕ ↦ pg m (fun _ ↦ y - x₀)) 0 := by
      simp_rw [hpg_zero]
      exact hasSum_zero
    exact hsum1.unique hsum2
  have heq0 : Set.EqOn g_i 0 U :=
    hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero W.isPreconnected_domain hx₀ hev0
  have hx0_val : g_i x.1 = 0 := heq0 x.2
  rw [(chooseScalarCoeff_spec W ω i).2, scalarPullbackTopForm_apply]
  change (g_i x.1 • W.volumePullbackOn i x) u_vec = 0
  rw [hx0_val, zero_smul]
  rfl

private lemma finiteDimensional_and_finrank_le_damianoBound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {U : Set (Fin n → 𝕜)} (W : CurvilinearWeb 𝕜 n d U) (hn : 2 ≤ n) :
    FiniteDimensional 𝕜 W.abelianRelationSpace ∧
      Module.finrank 𝕜 W.abelianRelationSpace ≤ damianoBound n d := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨x₀, hx₀⟩ := W.nonempty_domain
  choose v hv_ker_ne hv_det using fun i : Fin d ↦ exists_calibrated_tangentVector W hx₀ i
  have hv_gp : IsGeneralPositionVec 𝕜 v :=
    isGeneralPositionVec_iff.mpr ⟨fun i ↦ (hv_ker_ne i).2, fun hm e ↦ by
      rw [Module.finrank_fin_fun] at hm
      exact W.generalPosition x₀ hx₀ hm e (v ∘ e) fun j ↦ hv_ker_ne (e j)⟩
  have hstep : ∀ τ : ℕ, FiniteDimensional 𝕜 (arJetFiltration W x₀ (τ + 1)) →
      FiniteDimensional 𝕜 (arJetFiltration W x₀ τ) ∧
        Module.finrank 𝕜 (arJetFiltration W x₀ τ) ≤
          Module.finrank 𝕜 (arJetFiltration W x₀ (τ + 1)) +
            Nat.choose (k - 1 + τ) τ * (d - (k + 1) - τ) := by
    intro τ hfd_next
    obtain ⟨Ψ, hΨ_ker⟩ := exact_step_arJetFiltration W hx₀ (fun i ↦ (hv_ker_ne i).1) hv_det τ
    obtain ⟨hfd_τ, hle_τ⟩ := finiteDimensional_of_ker_sub Ψ hΨ_ker
    have hjet := finrank_jetRelationSubmodule_le
      (by rw [Module.finrank_fin_fun]; omega) τ hv_gp
    rw [Module.finrank_fin_fun, show k + 1 - 2 = k - 1 by omega] at hjet
    exact ⟨hfd_τ, by omega⟩
  have htop_van := arJetFiltration_top_eq_bot W hk hx₀ (fun i ↦ (hv_ker_ne i).1) hv_det hv_gp
  have hfd_bot : FiniteDimensional 𝕜 (arJetFiltration W x₀ (0 + (d - (k + 1)))) := by
    rw [Nat.zero_add, htop_van]
    infer_instance
  obtain ⟨hfd_0, hle_0⟩ := finiteDimensional_of_filtration (arJetFiltration W x₀)
    (fun τ ↦ Nat.choose (k - 1 + τ) τ * (d - (k + 1) - τ)) hstep (d - (k + 1)) 0 hfd_bot
  rw [Nat.zero_add, htop_van, finrank_bot, Nat.zero_add] at hle_0
  have hfilt_zero := arJetFiltration_zero_eq_top W hx₀
  have : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 W.abelianRelationSpace) := hfilt_zero ▸ hfd_0
  have : FiniteDimensional 𝕜 W.abelianRelationSpace := Module.Finite.equiv Submodule.topEquiv
  refine ⟨inferInstance, ?_⟩
  have htop_rk : Module.finrank 𝕜 W.abelianRelationSpace =
      Module.finrank 𝕜 (arJetFiltration W x₀ 0) := by
    rw [hfilt_zero]
    exact Submodule.topEquiv.symm.finrank_eq
  rw [htop_rk, damianoBound_def]
  refine hle_0.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hk2 : k + 1 - 2 = k - 1 := by omega
  simp [hk2]

/-- The top-degree abelian relation space `AR(W)` of any curvilinear `d`-web in dimension `2 ≤ n`
is finite-dimensional over `𝕜`. -/
theorem finiteDimensional_abelianRelationSpace {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {U : Set (Fin n → 𝕜)} (W : CurvilinearWeb 𝕜 n d U) (hn : 2 ≤ n) :
    FiniteDimensional 𝕜 W.abelianRelationSpace :=
  (finiteDimensional_and_finrank_le_damianoBound W hn).1

/-- Damiano's rank bound: for any curvilinear `d`-web `W` on a nonempty open preconnected domain
`U ⊆ (Fin n → 𝕜)` with `2 ≤ n`, `Module.finrank 𝕜 W.abelianRelationSpace ≤ damianoBound n d`. -/
theorem finrank_abelianRelationSpace_le_damianoBound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {U : Set (Fin n → 𝕜)} (W : CurvilinearWeb 𝕜 n d U) (hn : 2 ≤ n) :
    Module.finrank 𝕜 W.abelianRelationSpace ≤ damianoBound n d :=
  (finiteDimensional_and_finrank_le_damianoBound W hn).2

/-- Any curvilinear `d`-web in dimension `2 ≤ n` with `d ≤ n` has trivial top-degree abelian
relation space `AR(W) = ⊥`. -/
theorem abelianRelationSpace_eq_bot_of_le {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {U : Set (Fin n → 𝕜)} (W : CurvilinearWeb 𝕜 n d U) (hn : 2 ≤ n) (hd : d ≤ n) :
    W.abelianRelationSpace = ⊥ := by
  have := W.finiteDimensional_abelianRelationSpace hn
  have hle := W.finrank_abelianRelationSpace_le_damianoBound hn
  rw [damianoBound_of_le hd, Nat.le_zero] at hle
  ext ω
  simp only [Submodule.mem_bot]
  refine ⟨fun hω ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  exact (Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨ω, hω⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩)) hle

/-- Planar specialization of Damiano's bound (`n = 2`, `1 ≤ d`): any planar curvilinear `d`-web has
top-degree abelian relation rank at most `(d - 1) * (d - 2) / 2`. -/
theorem finrank_abelianRelationSpace_planar_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {U : Set (Fin 2 → 𝕜)} (W : CurvilinearWeb 𝕜 2 d U) (hd : 1 ≤ d) :
    Module.finrank 𝕜 W.abelianRelationSpace ≤ (d - 1) * (d - 2) / 2 :=
  (W.finrank_abelianRelationSpace_le_damianoBound le_rfl).trans_eq (damianoBound_two hd)

end CurvilinearWeb
