/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenMinuscule

/-!
# Global Continuity of the Minuscule Quasi-$R$-Matrix and Braiding

Constructs the globally continuous extension `MinusculeRep.thetaMinExt` of the quasi-$R$-matrix
on pairs of minuscule $U_q(\mathfrak{so}_{2r})$-modules down to $t = 0$, together with flat
coordinate-space equivalences (`reindexLinear`, `tensorPiEquiv`, `kroneckerMap`), the
`ContinuousPiFamily` continuity API, and the globally continuous minuscule braiding
`braidingMinPiExt`.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory

/-! ### Global Continuity of the Quasi-$R$-Matrix on Minuscule Pairs -/

namespace MinusculeRep

variable {r : ℕ}

private lemma wtProj_apply_eq (M : MinusculeRep r) (w : SoEvenWt r)
    (z : M.idx → ℂ) (p : M.idx) :
    M.wtProj w z p = if M.wt p = w then z p else 0 := rfl

private lemma opE_eq (M : MinusculeRep r) (i : Fin r) :
    M.opE i = partialStepOp (M.eStep i) := rfl

private lemma opE_single_eq (M : MinusculeRep r) (i : Fin r) (a : M.idx) :
    M.opE i (Pi.single a 1) =
      match M.eStep i a with
      | some q => Pi.single q 1
      | none => 0 := by
  rw [opE_eq, partialStepOp_single]
  cases M.eStep i a <;> rfl

/-- Raising-plus-highest-weight evaluation map `z ↦ (z pMax, i ↦ E_i z)`, which is injective on
`M.idx → ℂ` and completely independent of the quantum parameter `t`. -/
def hwRaise (M : MinusculeRep r) :
    (M.idx → ℂ) →ₗ[ℂ] (ℂ × (Fin r → M.idx → ℂ)) where
  toFun z := (z M.pMax, fun i ↦ M.opE i z)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

lemma hwRaise_injective (M : MinusculeRep r) : Function.Injective M.hwRaise := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hzmax : z M.pMax = 0 := by simpa [hwRaise] using congrArg _root_.Prod.fst hz
  have hzE : ∀ i : Fin r, M.opE i z = 0 := fun i ↦ congrFun (congrArg _root_.Prod.snd hz) i
  ext p
  by_cases hp : p = M.pMax
  · rw [hp, hzmax]; rfl
  · have hwt : M.wtProj (M.wt p) z = 0 := by
      refine M.unique_hw_vec (fun h ↦ hp (M.wt_inj h)) ?_ fun i ↦ ?_
      · exact congrArg (fun L : _ →ₗ[ℂ] _ ↦ L z) (M.wtProj_idem (M.wt p))
      · have hcomm := congrArg (fun L : _ →ₗ[ℂ] _ ↦ L z) (M.opE_wtProj i (M.wt p))
        simpa only [LinearMap.comp_apply, hzE i, map_zero] using hcomm.symm
    have hp0 := congrFun hwt p
    simpa [wtProj_apply_eq] using hp0

/-- Fixed $t$-independent left inverse components `L_i` on `M.idx → ℂ`
reconstructing any vector `z` with `z M.pMax = 0` from `(M.opE i z)_i`. -/
noncomputable def raiseLeftInv (M : MinusculeRep r) (i : Fin r) :
    (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) :=
  let L := Classical.choose
    (LinearMap.exists_leftInverse_of_injective M.hwRaise
      (LinearMap.ker_eq_bot.mpr M.hwRaise_injective))
  { toFun := fun v ↦ L (0, (Pi.single i v : Fin r → M.idx → ℂ))
    map_add' := fun u v ↦ by
      have h : ((0 : ℂ), (Pi.single i (u + v) : Fin r → M.idx → ℂ)) =
          ((0 : ℂ), (Pi.single i u : Fin r → M.idx → ℂ)) +
            ((0 : ℂ), (Pi.single i v : Fin r → M.idx → ℂ)) := by
        apply Prod.ext
        · simp
        · simp [Pi.single_add]
      rw [h, map_add]
    map_smul' := fun c v ↦ by
      have h : ((0 : ℂ), (Pi.single i (c • v) : Fin r → M.idx → ℂ)) =
          c • ((0 : ℂ), (Pi.single i v : Fin r → M.idx → ℂ)) := by
        apply Prod.ext
        · simp
        · simp [Pi.single_smul]
      rw [h, map_smul]; rfl }

lemma sum_raiseLeftInv_opE (M : MinusculeRep r) {z : M.idx → ℂ} (hz : z M.pMax = 0) :
    ∑ i : Fin r, M.raiseLeftInv i (M.opE i z) = z := by
  let hL := Classical.choose_spec
    (LinearMap.exists_leftInverse_of_injective M.hwRaise
      (LinearMap.ker_eq_bot.mpr M.hwRaise_injective))
  let L := Classical.choose
    (LinearMap.exists_leftInverse_of_injective M.hwRaise
      (LinearMap.ker_eq_bot.mpr M.hwRaise_injective))
  have hsum : (∑ i : Fin r, ((0 : ℂ), (Pi.single i (M.opE i z) : Fin r → M.idx → ℂ))) =
      M.hwRaise z := by
    apply Prod.ext
    · simp [Prod.fst_sum, hwRaise, hz]
    · funext j
      rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp [hwRaise]
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact (h (Finset.mem_univ j)).elim
  calc ∑ i : Fin r, M.raiseLeftInv i (M.opE i z)
      = ∑ i : Fin r, L (0, (Pi.single i (M.opE i z) : Fin r → M.idx → ℂ)) := rfl
    _ = L (∑ i : Fin r, ((0 : ℂ), (Pi.single i (M.opE i z) : Fin r → M.idx → ℂ))) :=
          (map_sum L _ _).symm
    _ = L (M.hwRaise z) := by rw [hsum]
    _ = z := congrArg (fun f : _ →ₗ[ℂ] _ ↦ f z) hL

lemma sum_tensor_raiseLeftInv_opE (A B : MinusculeRep r)
    {u : (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)}
    (hu : TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _)
      (B.wtProj (B.wt B.pMax)) u = 0) :
    ∑ i : Fin r, TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _)
        (B.raiseLeftInv i ∘ₗ B.opE i) u = u := by
  let P0 : (B.idx → ℂ) →ₗ[ℂ] (B.idx → ℂ) := LinearMap.id - B.wtProj (B.wt B.pMax)
  have hP0_id : (∑ i : Fin r, B.raiseLeftInv i ∘ₗ B.opE i) ∘ₗ P0 = P0 := by
    apply LinearMap.ext; intro v; funext q
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply]
    have hv0 : P0 v B.pMax = 0 := by simp [P0, wtProj_apply_eq]
    simpa [Finset.sum_apply] using congrFun (B.sum_raiseLeftInv_opE hv0) q
  have huP0 : TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) P0 u = u := by
    have hsub : TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) P0 =
        LinearMap.id - TensorProduct.map LinearMap.id (B.wtProj (B.wt B.pMax)) := by
      apply TensorProduct.ext'; intro x y; simp [P0, TensorProduct.tmul_sub]
    rw [hsub, LinearMap.sub_apply, LinearMap.id_apply, hu, sub_zero]
  rw [← LinearMap.sum_apply, ← SoEvenMod.tensorMap_sum_right]
  calc TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _)
          (∑ i : Fin r, B.raiseLeftInv i ∘ₗ B.opE i) u
      = (TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _)
          (∑ i : Fin r, B.raiseLeftInv i ∘ₗ B.opE i) ∘ₗ
          TensorProduct.map LinearMap.id P0) u := by rw [LinearMap.comp_apply, huP0]
    _ = TensorProduct.map LinearMap.id P0 u := by
          rw [← TensorProduct.map_comp, LinearMap.id_comp, hP0_id]
    _ = u := huP0

/-- Globally continuous Cartan operator $K_i(t)$ on `M.idx → ℂ` for all `t : ℝ`. -/
noncomputable def opKExt (M : MinusculeRep r) (t : ℝ) (i : Fin r) :
    (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) :=
  ∑ w ∈ M.wtSupp, qParam t ^ soEvenCartanPair r w i • M.wtProj w

/-- Globally continuous inverse Cartan operator $K_i^{-1}(t)$ on `M.idx → ℂ`. -/
noncomputable def opKInvExt (M : MinusculeRep r) (t : ℝ) (i : Fin r) :
    (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) :=
  ∑ w ∈ M.wtSupp, qParam t ^ (-soEvenCartanPair r w i) • M.wtProj w

@[simp] lemma opKExt_zero (M : MinusculeRep r) (i : Fin r) : M.opKExt 0 i = LinearMap.id := by
  simp [opKExt, M.sum_wtProj]

@[simp] lemma opKInvExt_zero (M : MinusculeRep r) (i : Fin r) :
    M.opKInvExt 0 i = LinearMap.id := by
  simp [opKInvExt, M.sum_wtProj]

lemma opKExt_eq_opK (M : MinusculeRep r) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) (i : Fin r) :
    M.opKExt t i = (M.toSoEvenMod hr t ht).opK i := rfl

lemma opKInvExt_eq_opKInv (M : MinusculeRep r) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (i : Fin r) :
    M.opKInvExt t i = (M.toSoEvenMod hr t ht).opKInv i := rfl

/-- Weight depth of a basis element `b : M.idx` below the highest weight `M.pMax`. -/
def wtDepth (M : MinusculeRep r) (b : M.idx) : ℕ :=
  (soEvenInner4 (M.wt M.pMax).1 (soEvenFourRho r).1 -
    soEvenInner4 (M.wt b).1 (soEvenFourRho r).1).toNat

/-- Strict upper bound on `wtDepth` across `M.idx`. -/
def maxDepth (M : MinusculeRep r) : ℕ :=
  (soEvenInner4 (M.wt M.pMax).1 (soEvenFourRho r).1 -
    soEvenInner4 (M.wt M.pMin).1 (soEvenFourRho r).1).toNat + 1

lemma wtDepth_lt_maxDepth (M : MinusculeRep r) (b : M.idx) : M.wtDepth b < M.maxDepth := by
  have h1 := M.ht_le_max b
  have h2 := M.ht_ge_min b
  simp only [wtDepth, maxDepth]; omega

lemma wtDepth_eStep_lt (M : MinusculeRep r) (hr : 2 ≤ r) {i : Fin r} {b b' : M.idx}
    (h : M.eStep i b = some b') : M.wtDepth b' < M.wtDepth b := by
  have h1 := M.ht_le_max b'
  have hstep : soEvenInner4 (M.wt b').1 (soEvenFourRho r).1 =
      soEvenInner4 (M.wt b).1 (soEvenFourRho r).1 + 8 := by
    rw [M.eStep_wt i b b' h, AddSubgroup.coe_add, soEvenInner4_add_left,
      soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
      soEvenCartanPair_fourRho hr]
    ring
  simp only [wtDepth]; omega

/-- Fuel-recursive slice step reconstructing the next quasi-$R$-matrix degree slice on `A ⊗ B`. -/
noncomputable def thetaSliceStep (A B : MinusculeRep r)
    (prev : ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ]
      ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)))
    (t : ℝ) : ℕ → A.idx → B.idx → (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)
  | 0, _, _ => 0
  | n + 1, a, b =>
    ∑ i : Fin r,
      TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.raiseLeftInv i)
        ((match B.eStep i b with
          | some b' => thetaSliceStep A B prev t n a b'
          | none => 0) +
          prev (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1)) -
          TensorProduct.map (A.opE i) (B.opKInvExt t i)
            (prev (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1)))

/-- Extend a function on tensor basis indices to a linear endomorphism of
`(A.idx → ℂ) ⊗ (B.idx → ℂ)`. -/
noncomputable def liftTensorBasis (A B : MinusculeRep r)
    (f : A.idx → B.idx → (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) :
    ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ]
      ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) :=
  ((Pi.basisFun ℂ A.idx).tensorProduct (Pi.basisFun ℂ B.idx)).constr ℂ (fun p ↦ f p.1 p.2)

lemma liftTensorBasis_tmul (A B : MinusculeRep r)
    (f : A.idx → B.idx → (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) (a : A.idx) (b : B.idx) :
    liftTensorBasis A B f (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1) = f a b := by
  have h : Pi.single a (1 : ℂ) ⊗ₜ[ℂ] Pi.single b (1 : ℂ) =
      ((Pi.basisFun ℂ A.idx).tensorProduct (Pi.basisFun ℂ B.idx)) (a, b) := by
    simp
  rw [h, liftTensorBasis, Module.Basis.constr_basis]

/-- Degree-`d` slice of the globally continuous quasi-$R$-matrix extension on `A ⊗ B`. -/
noncomputable def thetaSliceExt (A B : MinusculeRep r) (t : ℝ) :
    ℕ → ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ]
      ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ))
  | 0 => LinearMap.id
  | d + 1 => liftTensorBasis A B (thetaSliceStep A B (thetaSliceExt A B t d) t B.maxDepth)

/-- Globally continuous extension of `thetaMap` to all `t : ℝ` for minuscule modules. -/
noncomputable def thetaMinExt (A B : MinusculeRep r) (t : ℝ) :
    ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ]
      ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) :=
  ∑ d ∈ Finset.range (B.maxDepth + 1), thetaSliceExt A B t d

lemma thetaSliceExt_zero_succ (A B : MinusculeRep r) (d : ℕ) :
    thetaSliceExt A B 0 (d + 1) = 0 := by
  induction d with
  | zero =>
    have hstep : ∀ n a b, thetaSliceStep A B LinearMap.id 0 n a b = 0 := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
        intro a b
        simp only [thetaSliceStep, opKExt_zero, opKInvExt_zero, LinearMap.id_apply,
          TensorProduct.map_tmul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        cases B.eStep i b with
        | none => simp
        | some b' => simp [ihn a b']
    apply ((Pi.basisFun ℂ A.idx).tensorProduct (Pi.basisFun ℂ B.idx)).ext
    rintro ⟨a, b⟩
    simp only [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, thetaSliceExt,
      liftTensorBasis_tmul, hstep, LinearMap.zero_apply]
  | succ d ih =>
    have hstep : ∀ n a b, thetaSliceStep A B 0 0 n a b = 0 := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
        intro a b
        simp only [thetaSliceStep, LinearMap.zero_apply, map_zero, add_zero, sub_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        cases B.eStep i b with
        | none => simp
        | some b' => simp [ihn a b']
    change liftTensorBasis A B
      (thetaSliceStep A B (thetaSliceExt A B 0 (d + 1)) 0 B.maxDepth) = 0
    rw [ih]
    apply ((Pi.basisFun ℂ A.idx).tensorProduct (Pi.basisFun ℂ B.idx)).ext
    rintro ⟨a, b⟩
    simp only [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, liftTensorBasis_tmul,
      hstep, LinearMap.zero_apply]

@[simp] lemma thetaMinExt_zero (A B : MinusculeRep r) :
    thetaMinExt A B 0 = LinearMap.id := by
  rw [thetaMinExt, Finset.sum_eq_single 0]
  · rfl
  · intro d _ hd
    cases d with
    | zero => exact (hd rfl).elim
    | succ d' => exact thetaSliceExt_zero_succ A B d'
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

/-- On any pair of minuscule modules at `qDiff t ≠ 0`, `thetaMinExt A B t` agrees identically with
`SoEvenMod.thetaMap`. -/
theorem thetaMinExt_eq_thetaMap (A B : MinusculeRep r) (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) :
    thetaMinExt A B t =
      SoEvenMod.thetaMap (A.toSoEvenMod hr t ht) (B.toSoEvenMod hr t ht) := by
  let X := A.toSoEvenMod hr t ht
  let Y := B.toSoEvenMod hr t ht
  let htFn : SoEvenWt r → ℤ := fun w ↦ soEvenInner4 w.1 (soEvenFourRho r).1
  let htProj : ℤ → (X.carrier →ₗ[ℂ] X.carrier) := fun h ↦
    ∑ u ∈ X.wtSupp.filter (fun u ↦ htFn u = h), X.wtProj u
  have hhtProj_wt : ∀ h w (x : X.carrier), X.wtProj w x = x →
      htProj h x = if htFn w = h then x else 0 := by
    intro h w x hx
    dsimp only [htProj]
    rw [LinearMap.sum_apply]
    by_cases hmem : w ∈ X.wtSupp
    · by_cases heq : htFn w = h
      · simp only [heq, ↓reduceIte]
        rw [Finset.sum_eq_single w]
        · exact hx
        · intro u _ hu; exact SoEvenMod.wtProj_eq_zero_of_ne X hu hx
        · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hmem, heq⟩)).elim
      · simp only [heq, ↓reduceIte]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hne : u ≠ w := fun h' ↦ heq (by rw [← h']; exact (Finset.mem_filter.mp hu).2)
        exact SoEvenMod.wtProj_eq_zero_of_ne X hne hx
    · have hx0 : x = 0 := by rw [← hx, X.wtProj_eq_zero_of_notMem w hmem, LinearMap.zero_apply]
      simp [hx0]
  have hhtProj_opE : ∀ h (i : Fin r) (x : X.carrier),
      htProj (h + 8) (X.opE i x) = X.opE i (htProj h x) := by
    intro h i x
    conv_lhs => rw [← SoEvenMod.sum_wtProj_apply X x]
    conv_rhs => rw [← SoEvenMod.sum_wtProj_apply X x]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hxw := SoEvenMod.wtProj_eq_self_of_wtProj X w x
    have hExw : X.wtProj (w + soEvenSimpleRoot r i) (X.opE i (X.wtProj w x)) =
        X.opE i (X.wtProj w x) := by
      have hc := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f x) (X.opE_wtProj i w)
      have hid := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f (X.opE i x))
        (X.wtProj_idem (w + soEvenSimpleRoot r i))
      simp only [LinearMap.comp_apply] at hc hid
      rw [← hc, hid]
    rw [hhtProj_wt (h + 8) (w + soEvenSimpleRoot r i) _ hExw, hhtProj_wt h w _ hxw]
    have h8 : htFn (w + soEvenSimpleRoot r i) = htFn w + 8 := by
      simp only [htFn, AddSubgroup.coe_add, soEvenInner4_add_left,
        soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
        soEvenCartanPair_fourRho hr]
      ring
    rw [h8]
    by_cases heq : htFn w = h
    · simp [heq]
    · have heq' : htFn w + 8 ≠ h + 8 := by omega
      simp [heq, heq']
  let N := max (min X.wtHeightBound Y.wtHeightBound) B.maxDepth
  let thetaSlice : ℕ → (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) :=
    fun d ↦ ∑ ν ∈ (SoEvenMod.degBox r N).filter (fun ν ↦ ∑ i : Fin r, ν i = d),
      SoEvenMod.thetaTerm X Y ν
  have htheta_eq : SoEvenMod.thetaMap X Y = ∑ d ∈ Finset.range (N + 1), thetaSlice d := by
    rw [SoEvenMod.thetaMap_eq_sum_of_ge X Y (N := N) (le_max_left _ _)]
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun ν hν ↦ ?_) _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (SoEvenMod.mem_degBox.mp hν))
  have hslice_high : ∀ d, B.maxDepth < d → thetaSlice d = 0 := by
    intro d hd
    dsimp only [thetaSlice]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hsumν : ∑ i : Fin r, ν i = d := (Finset.mem_filter.mp hν).2
    rw [SoEvenMod.thetaTerm_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hF0 : wordEval Y.opF (lusztigDualBasis r t ν m) = 0 := by
      apply (Pi.basisFun ℂ B.idx).ext; intro b
      simp only [Pi.basisFun_apply]
      change wordEval Y.opF (lusztigDualBasis r t ν m) (Pi.single b (1 : ℂ) : Y.carrier) = 0
      have hbwt : Y.wtProj (B.wt b) (Pi.single b (1 : ℂ) : Y.carrier) =
          (Pi.single b 1 : Y.carrier) := by
        change B.wtProj (B.wt b) (Pi.single b 1) = _; simp [wtProj_single]
      have hFw := SoEvenMod.wordEval_opF_apply_wt Y (lusztigDualBasis r t ν m) hbwt
      have hnot : B.wt b - degWt r ν ∉ Y.wtSupp := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨b', _, hb'⟩
        have h1 := B.ht_le_max b
        have h2 := B.ht_ge_min b'
        have hdiff : htFn (B.wt b') = htFn (B.wt b) - 8 * (d : ℤ) := by
          rw [hb', sub_eq_add_neg]
          simp only [htFn, AddSubgroup.coe_add, AddSubgroup.coe_neg, soEvenInner4_add_left,
            soEvenInner4_neg_left, SoEvenMod.soEvenInner4_degWt_fourRho hr ν]
          have hcast : (∑ i : Fin r, (ν i : ℤ)) = (d : ℤ) := by exact_mod_cast hsumν
          rw [hcast]; ring
        simp only [maxDepth] at hd
        simp only [htFn] at hdiff
        omega
      rw [← hFw, Y.wtProj_eq_zero_of_notMem _ hnot, LinearMap.zero_apply]
    rw [hF0, TensorProduct.map_zero_right]
  have hproj_theta : ∀ (d : ℕ) {w : SoEvenWt r} {x : X.carrier} (hx : X.wtProj w x = x)
      (y : Y.carrier),
      TensorProduct.map (htProj (htFn w + 8 * (d : ℤ))) LinearMap.id
        (SoEvenMod.thetaMap X Y (x ⊗ₜ[ℂ] y)) = thetaSlice d (x ⊗ₜ[ℂ] y) := by
    intro d w x hx y
    dsimp only [thetaSlice]
    rw [SoEvenMod.thetaMap_eq_sum_of_ge X Y (le_max_left _ _), LinearMap.sum_apply, map_sum,
      LinearMap.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [SoEvenMod.thetaTerm_def, LinearMap.sum_apply, map_sum]
    by_cases hsumν : ∑ i : Fin r, ν i = d
    · simp only [hsumν, ↓reduceIte]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      have hEx := SoEvenMod.wordEval_opE_apply_wt X (lusztigBasis r t ν m) hx
      rw [hhtProj_wt _ _ _ hEx]
      have h8 : htFn (w + degWt r ν) = htFn w + 8 * (d : ℤ) := by
        simp only [htFn, AddSubgroup.coe_add, soEvenInner4_add_left,
          SoEvenMod.soEvenInner4_degWt_fourRho hr ν]
        have hcast : (∑ i : Fin r, (ν i : ℤ)) = (d : ℤ) := by exact_mod_cast hsumν
        rw [hcast]
      simp only [h8, ↓reduceIte]
    · simp only [hsumν, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      have hEx := SoEvenMod.wordEval_opE_apply_wt X (lusztigBasis r t ν m) hx
      rw [hhtProj_wt _ _ _ hEx]
      have hne : htFn (w + degWt r ν) ≠ htFn w + 8 * (d : ℤ) := by
        simp only [htFn, AddSubgroup.coe_add, soEvenInner4_add_left,
          SoEvenMod.soEvenInner4_degWt_fourRho hr ν]
        have hcast : (∑ i : Fin r, (ν i : ℤ)) = ((∑ i : Fin r, ν i : ℕ) : ℤ) := by
          push_cast; rfl
        rw [hcast]; intro heq; apply hsumν; omega
      simp only [hne, ↓reduceIte, TensorProduct.zero_tmul]
  have hslice_eq : ∀ d : ℕ, thetaSliceExt A B t d = thetaSlice d := by
    intro d
    induction d with
    | zero =>
      dsimp only [thetaSliceExt, thetaSlice]
      change (LinearMap.id : (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] _) = _
      rw [Finset.sum_eq_single (0 : Fin r → ℕ)]
      · exact (SoEvenMod.thetaTerm_zero X Y).symm
      · intro ν hν hne
        have hsum0 : ∑ i : Fin r, ν i = 0 := (Finset.mem_filter.mp hν).2
        exfalso; apply hne; funext i
        have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ν j)) (Finset.mem_univ i)
        change ν i = 0; omega
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨SoEvenMod.zero_mem_degBox r N, by simp⟩)).elim
    | succ d ih =>
      have hstep_eq : ∀ (n : ℕ) (a : A.idx) (b : B.idx), B.wtDepth b < n →
          thetaSliceStep A B (thetaSliceExt A B t d) t n a b =
            thetaSlice (d + 1) (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1) := by
        intro n
        induction n with
        | zero => intro a b hlt; exact (Nat.not_lt_zero _ hlt).elim
        | succ n ihn =>
          intro a b hlt
          let ea : X.carrier := Pi.single a (1 : ℂ)
          let eb : Y.carrier := Pi.single b (1 : ℂ)
          have hwt_a : X.wtProj (A.wt a) ea = ea := by
            change A.wtProj (A.wt a) (Pi.single a 1) = _; simp [ea, wtProj_single]
          have hwt_max0 : TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _)
              (B.wtProj (B.wt B.pMax))
              (thetaSlice (d + 1) (ea ⊗ₜ[ℂ] eb)) = 0 := by
            dsimp only [thetaSlice]
            change TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _)
              (Y.wtProj (B.wt B.pMax))
              ((∑ ν ∈ (SoEvenMod.degBox r N).filter (fun ν ↦ ∑ i : Fin r, ν i = d + 1),
                SoEvenMod.thetaTerm X Y ν) (ea ⊗ₜ[ℂ] eb)) = 0
            rw [LinearMap.sum_apply, map_sum]
            refine Finset.sum_eq_zero fun ν hν ↦ ?_
            have hsumν : ∑ i : Fin r, ν i = d + 1 := (Finset.mem_filter.mp hν).2
            rw [SoEvenMod.thetaTerm_def, LinearMap.sum_apply, map_sum]
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
            have hbwt : Y.wtProj (B.wt b) eb = eb := by
              change B.wtProj (B.wt b) (Pi.single b 1) = _; simp [eb, wtProj_single]
            have hFb := SoEvenMod.wordEval_opF_apply_wt Y (lusztigDualBasis r t ν m) hbwt
            have hne : B.wt B.pMax ≠ B.wt b - degWt r ν := by
              intro heq
              have hle := B.ht_le_max b
              have hval := congrArg htFn heq
              rw [sub_eq_add_neg] at hval
              simp only [htFn, AddSubgroup.coe_add, AddSubgroup.coe_neg, soEvenInner4_add_left,
                soEvenInner4_neg_left, SoEvenMod.soEvenInner4_degWt_fourRho hr ν] at hval
              have hcast : (∑ i : Fin r, (ν i : ℤ)) = ((d + 1 : ℕ) : ℤ) := by
                exact_mod_cast hsumν
              rw [hcast] at hval; omega
            rw [SoEvenMod.wtProj_eq_zero_of_ne Y hne hFb, TensorProduct.tmul_zero]
          have hrec : ∀ i : Fin r,
              TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)
                (thetaSlice (d + 1) (ea ⊗ₜ[ℂ] eb)) =
              (match B.eStep i b with
                | some b' => thetaSliceStep A B (thetaSliceExt A B t d) t n a b'
                | none => 0) +
                thetaSliceExt A B t d
                  (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1)) -
                TensorProduct.map (A.opE i) (B.opKInvExt t i)
                  (thetaSliceExt A B t d (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1)) := by
            intro i
            have hinter := congrArg
              (fun L : (X.carrier ⊗[ℂ] Y.carrier) →ₗ[ℂ] (X.carrier ⊗[ℂ] Y.carrier) ↦
                TensorProduct.map (htProj (htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ))) LinearMap.id
                  (L (ea ⊗ₜ[ℂ] eb)))
              (SoEvenMod.opE_intertwine_thetaMap X Y i)
            simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at hinter
            have hL1 : TensorProduct.map (htProj (htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ)))
                LinearMap.id
                (TensorProduct.map LinearMap.id (Y.opE i)
                  (SoEvenMod.thetaMap X Y (ea ⊗ₜ[ℂ] eb))) =
                TensorProduct.map LinearMap.id (B.opE i)
                  (thetaSlice (d + 1) (ea ⊗ₜ[ℂ] eb)) := by
              rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
                LinearMap.id_comp, ← LinearMap.id_comp (htProj _),
                ← LinearMap.comp_id (Y.opE i), TensorProduct.map_comp, LinearMap.comp_apply,
                hproj_theta (d + 1) hwt_a eb]
              rfl
            have hL2 : TensorProduct.map (htProj (htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ)))
                LinearMap.id
                (TensorProduct.map (X.opE i) (Y.opKInv i)
                  (SoEvenMod.thetaMap X Y (ea ⊗ₜ[ℂ] eb))) =
                TensorProduct.map (A.opE i) (B.opKInvExt t i)
                  (thetaSlice d (ea ⊗ₜ[ℂ] eb)) := by
              have hcomm : htProj (htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ)) ∘ₗ X.opE i =
                  X.opE i ∘ₗ htProj (htFn (A.wt a) + 8 * (d : ℤ)) := by
                apply LinearMap.ext; intro z
                have hcast : htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ) =
                    (htFn (A.wt a) + 8 * (d : ℤ)) + 8 := by push_cast; ring
                rw [LinearMap.comp_apply, LinearMap.comp_apply, hcast, hhtProj_opE]
              rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, hcomm,
                ← LinearMap.comp_id (Y.opKInv i), TensorProduct.map_comp, LinearMap.comp_apply,
                hproj_theta d hwt_a eb]
              rfl
            have hR1 : TensorProduct.map (htProj (htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ)))
                LinearMap.id
                (SoEvenMod.thetaMap X Y
                  (TensorProduct.map LinearMap.id (Y.opE i) (ea ⊗ₜ[ℂ] eb))) =
                match B.eStep i b with
                | some b' => thetaSliceStep A B (thetaSliceExt A B t d) t n a b'
                | none => 0 := by
              rw [TensorProduct.map_tmul, LinearMap.id_apply,
                hproj_theta (d + 1) hwt_a (Y.opE i eb)]
              change thetaSlice (d + 1) (Pi.single a 1 ⊗ₜ[ℂ] B.opE i (Pi.single b 1)) = _
              rw [B.opE_single_eq i b]
              cases he : B.eStep i b with
              | none =>
                change thetaSlice (d + 1) (ea ⊗ₜ[ℂ] (0 : Y.carrier)) = 0
                simp
              | some b' =>
                have hlt' : B.wtDepth b' < n :=
                  Nat.lt_of_lt_of_le (B.wtDepth_eStep_lt hr he) (Nat.le_of_lt_succ hlt)
                exact (ihn a b' hlt').symm
            have hR2 : TensorProduct.map (htProj (htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ)))
                LinearMap.id
                (SoEvenMod.thetaMap X Y
                  (TensorProduct.map (X.opE i) (Y.opK i) (ea ⊗ₜ[ℂ] eb))) =
                thetaSlice d
                  (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1)) := by
              rw [TensorProduct.map_tmul]
              change TensorProduct.map (htProj (htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ)))
                  LinearMap.id
                  (SoEvenMod.thetaMap X Y
                    (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1))) = _
              rw [A.opE_single_eq i a]
              cases he : A.eStep i a with
              | none =>
                let yb : Y.carrier := B.opKExt t i (Pi.single b 1)
                change TensorProduct.map (htProj (htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ)))
                    LinearMap.id (SoEvenMod.thetaMap X Y ((0 : X.carrier) ⊗ₜ[ℂ] yb)) =
                  thetaSlice d ((0 : X.carrier) ⊗ₜ[ℂ] yb)
                simp
              | some a' =>
                let ea' : X.carrier := Pi.single a' (1 : ℂ)
                let yb : Y.carrier := B.opKExt t i (Pi.single b 1)
                have hwt_a' : X.wtProj (A.wt a') ea' = ea' := by
                  change A.wtProj (A.wt a') (Pi.single a' 1) = _; simp [ea', wtProj_single]
                have h8 : htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ) =
                    htFn (A.wt a') + 8 * (d : ℤ) := by
                  have ha' : htFn (A.wt a') = htFn (A.wt a) + 8 := by
                    simp only [htFn, A.eStep_wt i a a' he, AddSubgroup.coe_add,
                      soEvenInner4_add_left, soEvenInner4_comm (soEvenSimpleRoot r i).1,
                      soEvenInner4_simpleRoot hr, soEvenCartanPair_fourRho hr]
                    ring
                  rw [ha']; push_cast; ring
                change TensorProduct.map (htProj (htFn (A.wt a) + 8 * ((d + 1 : ℕ) : ℤ)))
                    LinearMap.id (SoEvenMod.thetaMap X Y (ea' ⊗ₜ[ℂ] yb)) =
                  thetaSlice d (ea' ⊗ₜ[ℂ] yb)
                rw [h8, hproj_theta d hwt_a' yb]
            rw [hL1, hL2, hR1, hR2, ← ih] at hinter
            exact eq_sub_of_add_eq hinter
          let z : (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ) := thetaSlice (d + 1) (ea ⊗ₜ[ℂ] eb)
          calc thetaSliceStep A B (thetaSliceExt A B t d) t (n + 1) a b
              = ∑ i : Fin r, TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _)
                  (B.raiseLeftInv i)
                  (TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i) z) := by
                dsimp only [thetaSliceStep]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hrec i]
                cases B.eStep i b <;> rfl
            _ = ∑ i : Fin r, TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _)
                  (B.raiseLeftInv i ∘ₗ B.opE i) z := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
            _ = z := sum_tensor_raiseLeftInv_opE A B hwt_max0
      apply ((Pi.basisFun ℂ A.idx).tensorProduct (Pi.basisFun ℂ B.idx)).ext
      rintro ⟨a, b⟩
      simp only [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, thetaSliceExt,
        liftTensorBasis_tmul]
      exact hstep_eq B.maxDepth a b (B.wtDepth_lt_maxDepth b)
  rw [thetaMinExt, htheta_eq]
  have hle : B.maxDepth + 1 ≤ N + 1 := Nat.add_le_add_right (le_max_right _ _) 1
  rw [Finset.sum_subset (Finset.range_mono hle)]
  · exact Finset.sum_congr rfl fun d _ ↦ hslice_eq d
  · intro d _ hnot
    have hgt : B.maxDepth < d := by
      simp only [Finset.mem_range] at hnot; omega
    rw [hslice_eq d]
    exact hslice_high d hgt

end MinusculeRep

/-! ### Coordinate-Space Equivalences and Continuity API -/

/-- Reindexing linear equivalence `(ι → ℂ) ≃ₗ[ℂ] (κ → ℂ)` induced by `e : ι ≃ κ`. -/
def reindexLinear {ι κ : Type} (e : ι ≃ κ) : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ e.symm

@[simp] lemma reindexLinear_apply {ι κ : Type} (e : ι ≃ κ) (f : ι → ℂ) (k : κ) :
    reindexLinear e f k = f (e.symm k) := rfl

lemma reindexLinear_single {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (i : ι)
    (c : ℂ) :
    reindexLinear e (Pi.single i c) = Pi.single (e i) c := by
  funext k
  simp only [reindexLinear_apply]
  by_cases h : k = e i
  · subst h; simp
  · have h' : e.symm k ≠ i := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- Canonical basis isomorphism `((ι → ℂ) ⊗[ℂ] (κ → ℂ)) ≃ₗ[ℂ] (ι × κ → ℂ)`. -/
noncomputable def tensorPiEquiv {ι κ : Type} [Fintype ι] [Fintype κ] :
    ((ι → ℂ) ⊗[ℂ] (κ → ℂ)) ≃ₗ[ℂ] (ι × κ → ℂ) :=
  ((Pi.basisFun ℂ ι).tensorProduct (Pi.basisFun ℂ κ)).equiv (Pi.basisFun ℂ (ι × κ))
    (Equiv.refl _)

@[simp] lemma tensorPiEquiv_tmul_single {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) :
    tensorPiEquiv (Pi.single i (1 : ℂ) ⊗ₜ[ℂ] Pi.single j (1 : ℂ)) =
      Pi.single (i, j) 1 := by
  have h : Pi.single i (1 : ℂ) ⊗ₜ[ℂ] Pi.single j (1 : ℂ) =
      ((Pi.basisFun ℂ ι).tensorProduct (Pi.basisFun ℂ κ)) (i, j) := by simp
  rw [h, tensorPiEquiv, Module.Basis.equiv_apply]
  simp

@[simp] lemma tensorPiEquiv_symm_single {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) :
    tensorPiEquiv.symm (Pi.single (i, j) (1 : ℂ)) =
      Pi.single i (1 : ℂ) ⊗ₜ[ℂ] Pi.single j (1 : ℂ) := by
  rw [← tensorPiEquiv_tmul_single, LinearEquiv.symm_apply_apply]

lemma tensorPiEquiv_tmul_apply {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι → ℂ) (v : κ → ℂ) (p : ι × κ) :
    tensorPiEquiv (u ⊗ₜ[ℂ] v) p = u p.1 * v p.2 := by
  classical
  have hu : u = ∑ i : ι, u i • Pi.single i (1 : ℂ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j : κ, v j • Pi.single j (1 : ℂ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu, hv, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul,
    map_sum, map_smul, tensorPiEquiv_tmul_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2]
    · simp [mul_comm]
    · intro j _ hj
      have hne : (p.1, j) ≠ p := fun h ↦ hj (congrArg _root_.Prod.snd h)
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact (h (Finset.mem_univ p.2)).elim
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (i, j) ≠ p := fun h ↦ hi (congrArg _root_.Prod.fst h)
    simp [Pi.single_eq_of_ne (Ne.symm hne)]
  · intro h; exact (h (Finset.mem_univ p.1)).elim

/-- Kronecker product of linear maps on coordinate spaces. -/
noncomputable def kroneckerMap {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (g : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ))
    (h : (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)) :
    (ι₁ × κ₁ → ℂ) →ₗ[ℂ] (ι₂ × κ₂ → ℂ) :=
  tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map g h ∘ₗ tensorPiEquiv.symm.toLinearMap

lemma kroneckerMap_single_apply {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq κ₁]
    (g : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ))
    (h : (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ))
    (q : ι₁ × κ₁) (p : ι₂ × κ₂) :
    kroneckerMap g h (Pi.single q 1) p =
      g (Pi.single q.1 1) p.1 * h (Pi.single q.2 1) p.2 := by
  rcases q with ⟨q₁, q₂⟩
  simp only [kroneckerMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    tensorPiEquiv_symm_single, TensorProduct.map_tmul, tensorPiEquiv_tmul_apply]

lemma kroneckerMap_comp {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    (g₂ : (ι₂ → ℂ) →ₗ[ℂ] (ι₃ → ℂ))
    (g₁ : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ))
    (h₂ : (κ₂ → ℂ) →ₗ[ℂ] (κ₃ → ℂ))
    (h₁ : (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)) :
    kroneckerMap g₂ h₂ ∘ₗ kroneckerMap g₁ h₁ =
      kroneckerMap (g₂ ∘ₗ g₁) (h₂ ∘ₗ h₁) := by
  classical
  apply (Pi.basisFun ℂ (ι₁ × κ₁)).ext; rintro ⟨a, b⟩
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, kroneckerMap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, tensorPiEquiv_symm_single, TensorProduct.map_tmul]

@[simp] lemma kroneckerMap_id {ι κ : Type} [Fintype ι] [Fintype κ] :
    kroneckerMap (LinearMap.id : (ι → ℂ) →ₗ[ℂ] _)
      (LinearMap.id : (κ → ℂ) →ₗ[ℂ] _) = LinearMap.id := by
  classical
  apply (Pi.basisFun ℂ (ι × κ)).ext; rintro ⟨a, b⟩
  simp [kroneckerMap]

lemma continuousOn_finset_sum_ce {α : Type*} {s : Finset α} {f : α → ℝ → ℂ} {S : Set ℝ}
    (hf : ∀ a ∈ s, ContinuousOn (f a) S) :
    ContinuousOn (fun t ↦ ∑ a ∈ s, f a t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ x ∈ insert a s, f x t) =
        fun t ↦ f a t + ∑ x ∈ s, f x t := by
      funext t; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Entrywise continuity on `S ⊆ ℝ` of a family of linear maps between coordinate spaces. -/
def ContinuousPiFamily {ι κ : Type} [DecidableEq ι] (S : Set ℝ)
    (f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) : Prop :=
  ∀ p q, ContinuousOn (fun t ↦ f t (Pi.single q 1) p) S

lemma continuousPiFamily_const {ι κ : Type} [DecidableEq ι] (S : Set ℝ)
    (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) :
    ContinuousPiFamily S (fun _ ↦ f) :=
  fun _ _ ↦ continuousOn_const

lemma continuousPiFamily_add {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : ContinuousPiFamily S f) (hg : ContinuousPiFamily S g) :
    ContinuousPiFamily S (fun t ↦ f t + g t) := fun p q ↦ by
  have heq : (fun t ↦ (f t + g t) (Pi.single q 1) p) =
      fun t ↦ f t (Pi.single q 1) p + g t (Pi.single q 1) p := rfl
  rw [heq]; exact (hf p q).add (hg p q)

lemma continuousPiFamily_sub {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : ContinuousPiFamily S f) (hg : ContinuousPiFamily S g) :
    ContinuousPiFamily S (fun t ↦ f t - g t) := fun p q ↦ by
  have heq : (fun t ↦ (f t - g t) (Pi.single q 1) p) =
      fun t ↦ f t (Pi.single q 1) p - g t (Pi.single q 1) p := rfl
  rw [heq]; exact (hf p q).sub (hg p q)

lemma continuousPiFamily_smul {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    {c : ℝ → ℂ} {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hc : ContinuousOn c S) (hf : ContinuousPiFamily S f) :
    ContinuousPiFamily S (fun t ↦ c t • f t) := fun p q ↦ by
  have heq : (fun t ↦ (c t • f t) (Pi.single q 1) p) =
      fun t ↦ c t * f t (Pi.single q 1) p := rfl
  rw [heq]; exact hc.mul (hf p q)

lemma continuousPiFamily_sum {α : Type*} {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    (s : Finset α) (f : α → ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hf : ∀ a ∈ s, ContinuousPiFamily S (f a)) :
    ContinuousPiFamily S (fun t ↦ ∑ a ∈ s, f a t) := fun p q ↦ by
  have heq : (fun t ↦ (∑ a ∈ s, f a t) (Pi.single q 1) p) =
      fun t ↦ ∑ a ∈ s, f a t (Pi.single q 1) p := by
    funext t; simp [Finset.sum_apply]
  rw [heq]
  exact continuousOn_finset_sum_ce fun a ha ↦ hf a ha p q

lemma continuousPiFamily_comp {ι₁ ι₂ ι₃ : Type} [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {S : Set ℝ}
    {g : ℝ → (ι₂ → ℂ) →ₗ[ℂ] (ι₃ → ℂ)}
    {f : ℝ → (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)}
    (hg : ContinuousPiFamily S g) (hf : ContinuousPiFamily S f) :
    ContinuousPiFamily S (fun t ↦ g t ∘ₗ f t) := fun p q ↦ by
  cases nonempty_fintype ι₂
  have heq : (fun t ↦ (g t ∘ₗ f t) (Pi.single q 1) p) =
      fun t ↦ ∑ k : ι₂, f t (Pi.single q 1) k * g t (Pi.single k 1) p := by
    funext t
    have hv : f t (Pi.single q 1) =
        ∑ k : ι₂, f t (Pi.single q 1) k • Pi.single k (1 : ℂ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [LinearMap.comp_apply, hv, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact continuousOn_finset_sum_ce fun k _ ↦ (hf k q).mul (hg p k)

lemma continuousPiFamily_kronecker {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq κ₁] {S : Set ℝ}
    {g : ℝ → (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)}
    {h : ℝ → (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)}
    (hg : ContinuousPiFamily S g) (hh : ContinuousPiFamily S h) :
    ContinuousPiFamily S (fun t ↦ kroneckerMap (g t) (h t)) := fun p q ↦ by
  have heq : (fun t ↦ kroneckerMap (g t) (h t) (Pi.single q 1) p) =
      fun t ↦ g t (Pi.single q.1 1) p.1 * h t (Pi.single q.2 1) p.2 := by
    funext t; exact kroneckerMap_single_apply (g t) (h t) q p
  rw [heq]
  exact (hg p.1 q.1).mul (hh p.2 q.2)

lemma continuousPiFamily_trace {ι : Type} [Finite ι] [DecidableEq ι] {S : Set ℝ}
    {f : ℝ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (hf : ContinuousPiFamily S f) :
    ContinuousOn (fun t ↦ LinearMap.trace ℂ (ι → ℂ) (f t)) S := by
  cases nonempty_fintype ι
  have heq : (fun t ↦ LinearMap.trace ℂ (ι → ℂ) (f t)) =
      fun t ↦ ∑ p : ι, f t (Pi.single p 1) p := by
    funext t
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
    simp [Matrix.trace]
  rw [heq]
  exact continuousOn_finset_sum_ce fun p _ ↦ hf p p

lemma continuousPiFamily_mono {ι κ : Type} [DecidableEq ι] {S T : Set ℝ} (hTS : T ⊆ S)
    {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} (hf : ContinuousPiFamily S f) :
    ContinuousPiFamily T f := fun p q ↦ (hf p q).mono hTS

lemma continuousPiFamily_congr {ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    {f g : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
    (hf : ContinuousPiFamily S f) (heq : ∀ t ∈ S, f t = g t) :
    ContinuousPiFamily S g := fun p q ↦
  (hf p q).congr fun t ht ↦ by dsimp only; rw [heq t ht]

lemma continuous_qZeta_zpow (n : ℤ) : Continuous (fun t : ℝ ↦ qZeta t ^ n) := by
  have heq : (fun t : ℝ ↦ qZeta t ^ n) =
      fun t : ℝ ↦ Complex.exp ((n : ℂ) * Real.pi * Complex.I * (t : ℂ) / 4) := by
    funext t; exact qZeta_zpow_eq_exp t n
  rw [heq]; fun_prop

lemma continuous_qParam_zpow (n : ℤ) : Continuous (fun t : ℝ ↦ qParam t ^ n) := by
  have heq : (fun t : ℝ ↦ qParam t ^ n) =
      fun t : ℝ ↦ Complex.exp ((n : ℂ) * Real.pi * Complex.I * (t : ℂ)) := by
    funext t; exact qParam_zpow_eq_exp t n
  rw [heq]; fun_prop

/-! ### Global Continuity of Minuscule Cartan, Quasi-$R$, and Braiding Maps -/

lemma continuousPiFamily_opKExt {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    ContinuousPiFamily Set.univ (fun t ↦ M.opKExt t i) := by
  refine continuousPiFamily_sum M.wtSupp
    (fun w t ↦ qParam t ^ soEvenCartanPair r w i • M.wtProj w) fun w _ ↦ ?_
  exact continuousPiFamily_smul (continuous_qParam_zpow _).continuousOn
    (continuousPiFamily_const _ _)

lemma continuousPiFamily_opKInvExt {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    ContinuousPiFamily Set.univ (fun t ↦ M.opKInvExt t i) := by
  refine continuousPiFamily_sum M.wtSupp
    (fun w t ↦ qParam t ^ (-soEvenCartanPair r w i) • M.wtProj w) fun w _ ↦ ?_
  exact continuousPiFamily_smul (continuous_qParam_zpow _).continuousOn
    (continuousPiFamily_const _ _)

/-- Coordinate-space version of `thetaMinExt` on `A.idx × B.idx → ℂ`. -/
noncomputable def thetaMinPiExt {r : ℕ} (A B : MinusculeRep r) (t : ℝ) :
    (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) :=
  tensorPiEquiv.toLinearMap ∘ₗ MinusculeRep.thetaMinExt A B t ∘ₗ
    tensorPiEquiv.symm.toLinearMap

lemma continuousPiFamily_thetaMinPiExt {r : ℕ} (A B : MinusculeRep r) :
    ContinuousPiFamily Set.univ (fun t ↦ thetaMinPiExt A B t) := by
  have hvec : ∀ (prev : ℝ → ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ]
        ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ))),
      ContinuousPiFamily Set.univ (fun t ↦
        tensorPiEquiv.toLinearMap ∘ₗ prev t ∘ₗ tensorPiEquiv.symm.toLinearMap) →
      ∀ n (a : A.idx) (b : B.idx) (p : A.idx × B.idx),
        ContinuousOn
          (fun t ↦ tensorPiEquiv (MinusculeRep.thetaSliceStep A B (prev t) t n a b) p)
          Set.univ := by
    intro prev hprev n
    have happly : ∀ (g : ℝ → (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)),
        (∀ q, ContinuousOn (fun t ↦ tensorPiEquiv (g t) q) Set.univ) →
        ∀ (L : ℝ → ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ]
          ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ))),
        ContinuousPiFamily Set.univ (fun t ↦
          tensorPiEquiv.toLinearMap ∘ₗ L t ∘ₗ tensorPiEquiv.symm.toLinearMap) →
        ∀ p, ContinuousOn (fun t ↦ tensorPiEquiv (L t (g t)) p) Set.univ := by
      intro g hg L hL p
      have heq : (fun t ↦ tensorPiEquiv (L t (g t)) p) =
          fun t ↦ ∑ q : A.idx × B.idx,
            tensorPiEquiv (g t) q *
              (tensorPiEquiv.toLinearMap ∘ₗ L t ∘ₗ tensorPiEquiv.symm.toLinearMap)
                (Pi.single q 1) p := by
        funext t
        have hgt : tensorPiEquiv (g t) =
            ∑ q : A.idx × B.idx, tensorPiEquiv (g t) q • Pi.single q (1 : ℂ) := by
          funext q; simp [Finset.sum_apply, Pi.single_apply]
        have hgt' : g t = tensorPiEquiv.symm (tensorPiEquiv (g t)) :=
          (LinearEquiv.symm_apply_apply _ _).symm
        conv_lhs => rw [hgt', hgt, map_sum, map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun q _ ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap]
      rw [heq]
      exact continuousOn_finset_sum_ce fun q _ ↦ (hg q).mul (hL p q)
    induction n with
    | zero =>
      intro a b p
      have heq : (fun t : ℝ ↦
            tensorPiEquiv (MinusculeRep.thetaSliceStep A B (prev t) t 0 a b) p) =
          fun _ ↦ (0 : ℂ) := by funext t; simp [MinusculeRep.thetaSliceStep]
      rw [heq]; exact continuousOn_const
    | succ n ih =>
      intro a b p
      have hsum : (fun t ↦
            tensorPiEquiv (MinusculeRep.thetaSliceStep A B (prev t) t (n + 1) a b) p) =
          fun t ↦ ∑ i : Fin r, tensorPiEquiv
            (TensorProduct.map (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.raiseLeftInv i)
              ((match B.eStep i b with
                | some b' => MinusculeRep.thetaSliceStep A B (prev t) t n a b'
                | none => 0) +
                prev t (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1)) -
                TensorProduct.map (A.opE i) (B.opKInvExt t i)
                  (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1)))) p := by
        funext t
        simp only [MinusculeRep.thetaSliceStep, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases B.eStep i b <;> rfl
      rw [hsum]
      refine continuousOn_finset_sum_ce fun i _ ↦ ?_
      refine happly _ ?_ (fun _ ↦ TensorProduct.map LinearMap.id (B.raiseLeftInv i))
        (continuousPiFamily_const _ _) p
      intro q
      have hlin : (fun t ↦ tensorPiEquiv
            ((match B.eStep i b with
              | some b' => MinusculeRep.thetaSliceStep A B (prev t) t n a b'
              | none => 0) +
              prev t (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1)) -
              TensorProduct.map (A.opE i) (B.opKInvExt t i)
                (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1))) q) =
          fun t ↦ tensorPiEquiv
            (match B.eStep i b with
              | some b' => MinusculeRep.thetaSliceStep A B (prev t) t n a b'
              | none => 0) q +
            tensorPiEquiv
              (prev t (A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1))) q -
            tensorPiEquiv (TensorProduct.map (A.opE i) (B.opKInvExt t i)
              (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1))) q := by
        funext t; simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply]
      rw [hlin]
      have h1 : ContinuousOn (fun t ↦ tensorPiEquiv
          (match B.eStep i b with
            | some b' => MinusculeRep.thetaSliceStep A B (prev t) t n a b'
            | none => 0) q) Set.univ := by
        cases B.eStep i b with
        | none =>
          have : (fun _ : ℝ ↦ tensorPiEquiv (0 : (A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) q) =
              fun _ ↦ 0 := by funext _; simp
          rw [this]; exact continuousOn_const
        | some b' => exact ih a b' q
      have h2 : ContinuousOn (fun t ↦ tensorPiEquiv
          (prev t (A.opE i (Pi.single a 1) ⊗ₜ[ℂ]
            B.opKExt t i (Pi.single b 1))) q) Set.univ := by
        refine happly (fun t ↦ A.opE i (Pi.single a 1) ⊗ₜ[ℂ] B.opKExt t i (Pi.single b 1))
          (fun u ↦ ?_) prev hprev q
        have heq : (fun t ↦ tensorPiEquiv (A.opE i (Pi.single a 1) ⊗ₜ[ℂ]
              B.opKExt t i (Pi.single b 1)) u) =
            fun t ↦ A.opE i (Pi.single a 1) u.1 * B.opKExt t i (Pi.single b 1) u.2 := by
          funext t; exact tensorPiEquiv_tmul_apply _ _ u
        rw [heq]
        exact continuousOn_const.mul (continuousPiFamily_opKExt B i u.2 b)
      have h3 : ContinuousOn (fun t ↦ tensorPiEquiv
          (TensorProduct.map (A.opE i) (B.opKInvExt t i)
            (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1))) q) Set.univ := by
        refine happly (fun t ↦ prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1))
          (fun u ↦ ?_) (fun t ↦ TensorProduct.map (A.opE i) (B.opKInvExt t i))
          (continuousPiFamily_kronecker (continuousPiFamily_const _ _)
            (continuousPiFamily_opKInvExt B i)) q
        have heq : (fun t ↦ tensorPiEquiv (prev t (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1)) u) =
            fun t ↦ (tensorPiEquiv.toLinearMap ∘ₗ prev t ∘ₗ
              tensorPiEquiv.symm.toLinearMap) (Pi.single (a, b) 1) u := by
          funext t; simp
        rw [heq]; exact hprev u (a, b)
      exact (h1.add h2).sub h3
  have hslice : ∀ d : ℕ,
      ContinuousPiFamily Set.univ
        (fun t ↦ tensorPiEquiv.toLinearMap ∘ₗ MinusculeRep.thetaSliceExt A B t d ∘ₗ
          tensorPiEquiv.symm.toLinearMap) := by
    intro d; induction d with
    | zero =>
      dsimp only [MinusculeRep.thetaSliceExt]
      exact continuousPiFamily_const _ _
    | succ d ih =>
      intro p q
      rcases q with ⟨a, b⟩
      have heq : (fun t ↦ (tensorPiEquiv.toLinearMap ∘ₗ
            MinusculeRep.thetaSliceExt A B t (d + 1) ∘ₗ tensorPiEquiv.symm.toLinearMap)
              (Pi.single (a, b) 1) p) =
          fun t ↦ tensorPiEquiv
            (MinusculeRep.thetaSliceStep A B (MinusculeRep.thetaSliceExt A B t d) t B.maxDepth a b)
              p := by
        funext t
        simp [MinusculeRep.thetaSliceExt, MinusculeRep.liftTensorBasis_tmul]
      rw [heq]
      exact hvec _ ih B.maxDepth a b p
  have hsum : (fun t ↦ thetaMinPiExt A B t) =
      fun t ↦ ∑ d ∈ Finset.range (B.maxDepth + 1),
        tensorPiEquiv.toLinearMap ∘ₗ MinusculeRep.thetaSliceExt A B t d ∘ₗ
          tensorPiEquiv.symm.toLinearMap := by
    funext t
    apply LinearMap.ext; intro v
    simp [thetaMinPiExt, MinusculeRep.thetaMinExt, LinearMap.sum_apply, map_sum]
  rw [hsum]
  exact continuousPiFamily_sum (Finset.range (B.maxDepth + 1)) _ fun d _ ↦ hslice d

/-- Globally continuous extension of `piMap` on `A.idx × B.idx → ℂ`. -/
noncomputable def piMinPiExt {r : ℕ} (A B : MinusculeRep r) (t : ℝ) :
    (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) :=
  ∑ w₁ ∈ A.wtSupp, ∑ w₂ ∈ B.wtSupp,
    qZeta t ^ soEvenInner4 w₁.1 w₂.1 • kroneckerMap (A.wtProj w₁) (B.wtProj w₂)

lemma continuousPiFamily_piMinPiExt {r : ℕ} (A B : MinusculeRep r) :
    ContinuousPiFamily Set.univ (fun t ↦ piMinPiExt A B t) := by
  refine continuousPiFamily_sum A.wtSupp _ fun w₁ _ ↦
    continuousPiFamily_sum B.wtSupp _ fun w₂ _ ↦ ?_
  exact continuousPiFamily_smul (continuous_qZeta_zpow _).continuousOn
    (continuousPiFamily_const _ _)

/-- Globally continuous extension of the braiding $\beta_{A, B}$ on coordinate spaces. -/
noncomputable def braidingMinPiExt {r : ℕ} (A B : MinusculeRep r) (t : ℝ) :
    (A.idx × B.idx → ℂ) →ₗ[ℂ] (B.idx × A.idx → ℂ) :=
  (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap ∘ₗ
    thetaMinPiExt A B t ∘ₗ piMinPiExt A B t

lemma continuousPiFamily_braidingMinPiExt {r : ℕ} (A B : MinusculeRep r) :
    ContinuousPiFamily Set.univ (fun t ↦ braidingMinPiExt A B t) :=
  continuousPiFamily_comp (continuousPiFamily_const _ _)
    (continuousPiFamily_comp (continuousPiFamily_thetaMinPiExt A B)
      (continuousPiFamily_piMinPiExt A B))

private lemma piMap_eq {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (X Y : SoEvenMod r hr t ht) :
    SoEvenMod.piMap X Y =
      ∑ w₁ ∈ X.wtSupp, ∑ w₂ ∈ Y.wtSupp,
        qZeta t ^ soEvenInner4 w₁.1 w₂.1 •
          TensorProduct.map (X.wtProj w₁) (Y.wtProj w₂) := rfl

lemma braidingMinPiExt_eq_braiding {r : ℕ} (A B : MinusculeRep r) (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) :
    braidingMinPiExt A B t =
      tensorPiEquiv.toLinearMap ∘ₗ
        (β_ (A.toSoEvenMod hr t ht) (B.toSoEvenMod hr t ht)).hom.toLinearMap ∘ₗ
        tensorPiEquiv.symm.toLinearMap := by
  have hcomm : (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap ∘ₗ
        tensorPiEquiv.toLinearMap =
      tensorPiEquiv.toLinearMap ∘ₗ
        (TensorProduct.comm ℂ (A.idx → ℂ) (B.idx → ℂ)).toLinearMap := by
    apply ((Pi.basisFun ℂ A.idx).tensorProduct (Pi.basisFun ℂ B.idx)).ext
    rintro ⟨a, b⟩
    simp [reindexLinear_single]
  have hpi : piMinPiExt A B t =
      tensorPiEquiv.toLinearMap ∘ₗ
        SoEvenMod.piMap (A.toSoEvenMod hr t ht) (B.toSoEvenMod hr t ht) ∘ₗ
        tensorPiEquiv.symm.toLinearMap := by
    apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; rintro ⟨a, b⟩
    simp only [Pi.basisFun_apply]
    rw [piMap_eq]
    change (∑ w₁ ∈ A.wtSupp, ∑ w₂ ∈ B.wtSupp,
        qZeta t ^ soEvenInner4 w₁.1 w₂.1 • kroneckerMap (A.wtProj w₁) (B.wtProj w₂))
        (Pi.single (a, b) 1) =
      tensorPiEquiv ((∑ w₁ ∈ A.wtSupp, ∑ w₂ ∈ B.wtSupp,
        qZeta t ^ soEvenInner4 w₁.1 w₂.1 • TensorProduct.map (A.wtProj w₁) (B.wtProj w₂))
        (tensorPiEquiv.symm (Pi.single (a, b) 1)))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, kroneckerMap,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let th : ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ] ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) :=
    SoEvenMod.thetaMap (A.toSoEvenMod hr t ht) (B.toSoEvenMod hr t ht)
  let pi : ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) →ₗ[ℂ] ((A.idx → ℂ) ⊗[ℂ] (B.idx → ℂ)) :=
    SoEvenMod.piMap (A.toSoEvenMod hr t ht) (B.toSoEvenMod hr t ht)
  change (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap ∘ₗ
      (tensorPiEquiv.toLinearMap ∘ₗ MinusculeRep.thetaMinExt A B t ∘ₗ
        tensorPiEquiv.symm.toLinearMap) ∘ₗ piMinPiExt A B t =
    tensorPiEquiv.toLinearMap ∘ₗ
      ((TensorProduct.comm ℂ (A.idx → ℂ) (B.idx → ℂ)).toLinearMap ∘ₗ th ∘ₗ pi) ∘ₗ
      tensorPiEquiv.symm.toLinearMap
  have hth : MinusculeRep.thetaMinExt A B t = th :=
    MinusculeRep.thetaMinExt_eq_thetaMap A B hr t ht
  have hpi' : piMinPiExt A B t =
      tensorPiEquiv.toLinearMap ∘ₗ pi ∘ₗ tensorPiEquiv.symm.toLinearMap := hpi
  rw [hth, hpi']
  apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; rintro ⟨a, b⟩
  have hc := congrArg (fun L : _ →ₗ[ℂ] _ ↦ L (th (pi (Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1)))) hcomm
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    tensorPiEquiv_symm_single, LinearEquiv.symm_apply_apply] at hc ⊢
  exact hc

end CategoryTheory

namespace PaperLib.CategoryTheory.ModularTensorExtension

open CategoryTheory

lemma kroneckerMap_add_left {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (g₁ g₂ : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) (h : (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)) :
    kroneckerMap (g₁ + g₂) h = kroneckerMap g₁ h + kroneckerMap g₂ h := by
  classical
  apply (Pi.basisFun ℂ (ι₁ × κ₁)).ext; intro q; funext p
  simp only [Pi.basisFun_apply, LinearMap.add_apply, Pi.add_apply, kroneckerMap_single_apply]
  ring

lemma kroneckerMap_add_right {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (g : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) (h₁ h₂ : (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)) :
    kroneckerMap g (h₁ + h₂) = kroneckerMap g h₁ + kroneckerMap g h₂ := by
  classical
  apply (Pi.basisFun ℂ (ι₁ × κ₁)).ext; intro q; funext p
  simp only [Pi.basisFun_apply, LinearMap.add_apply, Pi.add_apply, kroneckerMap_single_apply]
  ring

lemma kroneckerMap_smul_left {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (c : ℂ) (g : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) (h : (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)) :
    kroneckerMap (c • g) h = c • kroneckerMap g h := by
  classical
  apply (Pi.basisFun ℂ (ι₁ × κ₁)).ext; intro q; funext p
  simp only [Pi.basisFun_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    kroneckerMap_single_apply]
  ring

lemma kroneckerMap_smul_right {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (c : ℂ) (g : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) (h : (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)) :
    kroneckerMap g (c • h) = c • kroneckerMap g h := by
  classical
  apply (Pi.basisFun ℂ (ι₁ × κ₁)).ext; intro q; funext p
  simp only [Pi.basisFun_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    kroneckerMap_single_apply]
  ring

lemma kroneckerMap_sum_left {α : Type*} {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (s : Finset α) (g : α → (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) (h : (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)) :
    kroneckerMap (∑ a ∈ s, g a) h = ∑ a ∈ s, kroneckerMap (g a) h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply (Pi.basisFun ℂ (ι₁ × κ₁)).ext; intro q; funext p
    simp [kroneckerMap_single_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, kroneckerMap_add_left, ih]

lemma kroneckerMap_sum_right {α : Type*} {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (s : Finset α) (g : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) (h : α → (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)) :
    kroneckerMap g (∑ a ∈ s, h a) = ∑ a ∈ s, kroneckerMap g (h a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply (Pi.basisFun ℂ (ι₁ × κ₁)).ext; intro q; funext p
    simp [kroneckerMap_single_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, kroneckerMap_add_right, ih]

end PaperLib.CategoryTheory.ModularTensorExtension
