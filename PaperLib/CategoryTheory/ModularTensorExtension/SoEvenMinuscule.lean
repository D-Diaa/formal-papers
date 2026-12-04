/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenRibbon
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Minuscule $U_q(\mathfrak{so}_{2r})$-Modules

Constructs the three minuscule representations of $\mathfrak{so}_{2r}$ — the vector representation
$V$ (`vecRep`) and the two half-spin representations $S_+$ (`spinPosRep`) and $S_-$ (`spinNegRep`)
— as $t$-independent all-`+1` realizations, lifts every `MinusculeRep` to `RibbonSoEvenMod`, and
proves endomorphism rigidity and scalar ribbon twists.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory

namespace SoEvenMod

variable {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}

/-! ### General Highest-Weight Endomorphism Rigidity -/

/-- Any nonzero $U_q(\mathfrak{so}_{2r})$-submodule of `X` contains a nonzero highest-weight
vector. -/
lemma exists_hw_of_submodule_ne_bot (X : SoEvenMod r hr t ht) (U : Submodule ℂ X.carrier)
    (hwt : ∀ w, ∀ x ∈ U, X.wtProj w x ∈ U) (hE : ∀ i, ∀ x ∈ U, X.opE i x ∈ U)
    (hne : U ≠ ⊥) :
    ∃ w ∈ X.wtSupp, ∃ x ∈ U, x ≠ 0 ∧ X.wtProj w x = x ∧
      ∀ i : Fin r, X.opE i x = 0 := by
  classical
  have hex : ∃ u ∈ U, u ≠ 0 := by
    by_contra h
    apply hne; rw [Submodule.eq_bot_iff]
    intro u hu; by_contra hu0; exact h ⟨u, hu, hu0⟩
  rcases hex with ⟨u, huU, hu0⟩
  let S : Finset (SoEvenWt r) := X.wtSupp.filter fun w ↦ X.wtProj w u ≠ 0
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hu0
    rw [← sum_wtProj_apply X u]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    by_contra hne0
    have hmem : w ∈ S := Finset.mem_filter.mpr ⟨hw, hne0⟩
    rw [h] at hmem; exact Finset.notMem_empty w hmem
  let htFn : SoEvenWt r → ℤ := fun w ↦ soEvenInner4 w.1 (soEvenFourRho r).1
  let S' : Finset (SoEvenWt r) :=
    X.wtSupp.filter fun w ↦ ∃ x ∈ U, x ≠ 0 ∧ X.wtProj w x = x
  have hS'ne : S'.Nonempty := by
    rcases hSne with ⟨w, hw⟩
    rcases Finset.mem_filter.mp hw with ⟨hwS, hwu⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨hwS, X.wtProj w u, hwt w u huU, hwu,
      wtProj_eq_self_of_wtProj X w u⟩⟩
  obtain ⟨w₀, hw₀S', hmax⟩ := S'.exists_max_image htFn hS'ne
  rcases Finset.mem_filter.mp hw₀S' with ⟨hw₀Supp, x, hxU, hx0, hxwt⟩
  refine ⟨w₀, hw₀Supp, x, hxU, hx0, hxwt, fun i ↦ ?_⟩
  by_contra hEx0
  have hEx_wt : X.wtProj (w₀ + soEvenSimpleRoot r i) (X.opE i x) = X.opE i x := by
    have h := congrArg (fun f : X.carrier →ₗ[ℂ] X.carrier ↦ f x) (X.opE_wtProj i w₀)
    simpa only [LinearMap.comp_apply, hxwt] using h
  have hmemSupp : w₀ + soEvenSimpleRoot r i ∈ X.wtSupp := by
    by_contra hnot
    rw [X.wtProj_eq_zero_of_notMem _ hnot, LinearMap.zero_apply] at hEx_wt
    exact hEx0 hEx_wt.symm
  have hmemS' : w₀ + soEvenSimpleRoot r i ∈ S' :=
    Finset.mem_filter.mpr ⟨hmemSupp, X.opE i x, hE i x hxU, hEx0, hEx_wt⟩
  have hle := hmax _ hmemS'
  have hgt : htFn (w₀ + soEvenSimpleRoot r i) = htFn w₀ + 8 := by
    simp only [htFn, AddSubgroup.coe_add, soEvenInner4_add_left,
      soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
      soEvenCartanPair_fourRho hr]
    ring
  omega

/-- If `X` has a unique highest weight `hw` and its `hw`-weight space is 1-dimensional (spanned by
`x₀`), then every endomorphism `f : X ⟶ X` is a scalar multiple of the identity. -/
theorem end_eq_smul_of_unique_hw {X : SoEvenMod r hr t ht} {hw : SoEvenWt r} {x₀ : X.carrier}
    (hx₀_wt : X.wtProj hw x₀ = x₀)
    (hspan : ∀ x : X.carrier, X.wtProj hw x = x → ∃ c : ℂ, x = c • x₀)
    (huniq : ∀ w ∈ X.wtSupp, w ≠ hw → ∀ x : X.carrier, X.wtProj w x = x →
      (∀ i : Fin r, X.opE i x = 0) → x = 0)
    (f : X ⟶ X) :
    ∃ c : ℂ, f = c • 𝟙 X := by
  have hfx_wt : X.wtProj hw (f.toLinearMap x₀) = f.toLinearMap x₀ := by
    have h := congrArg (fun g : X.carrier →ₗ[ℂ] X.carrier ↦ g x₀) (f.map_wtProj hw)
    simpa only [LinearMap.comp_apply, hx₀_wt] using h.symm
  rcases hspan (f.toLinearMap x₀) hfx_wt with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  let g : X ⟶ X := f - c • 𝟙 X
  have hg_hw : ∀ x : X.carrier, g.toLinearMap (X.wtProj hw x) = 0 := by
    intro x
    rcases hspan (X.wtProj hw x) (wtProj_eq_self_of_wtProj X hw x) with ⟨a, ha⟩
    rw [ha, map_smul]
    change a • (f.toLinearMap x₀ - c • x₀) = 0
    rw [hc, sub_self, smul_zero]
  have hrange_bot : LinearMap.range g.toLinearMap = ⊥ := by
    by_contra hne
    have hwtU : ∀ w, ∀ y ∈ LinearMap.range g.toLinearMap,
        X.wtProj w y ∈ LinearMap.range g.toLinearMap := by
      rintro w _ ⟨x, rfl⟩
      refine ⟨X.wtProj w x, ?_⟩
      exact congrArg (fun h : X.carrier →ₗ[ℂ] X.carrier ↦ h x) (g.map_wtProj w)
    have hEU : ∀ i, ∀ y ∈ LinearMap.range g.toLinearMap,
        X.opE i y ∈ LinearMap.range g.toLinearMap := by
      rintro i _ ⟨x, rfl⟩
      refine ⟨X.opE i x, ?_⟩
      exact congrArg (fun h : X.carrier →ₗ[ℂ] X.carrier ↦ h x) (g.map_opE i)
    obtain ⟨w, hwSupp, y, ⟨x, rfl⟩, hy0, hywt, hyE⟩ :=
      exists_hw_of_submodule_ne_bot X _ hwtU hEU hne
    by_cases hweq : w = hw
    · subst hweq
      have h1 : g.toLinearMap x = g.toLinearMap (X.wtProj w x) := by
        rw [← hywt]
        exact (congrArg (fun h : X.carrier →ₗ[ℂ] X.carrier ↦ h x) (g.map_wtProj w)).symm
      rw [hg_hw] at h1
      exact hy0 h1
    · exact hy0 (huniq w hwSupp hweq _ hywt hyE)
  have hg0 : g = 0 := by
    apply SoEvenModHom.ext; ext x
    have hmem : g.toLinearMap x ∈ (⊥ : Submodule ℂ X.carrier) :=
      hrange_bot ▸ LinearMap.mem_range_self g.toLinearMap x
    simpa only [Submodule.mem_bot, zero_toLinearMap, LinearMap.zero_apply] using hmem
  exact sub_eq_zero.mp hg0

end SoEvenMod

/-! ### Partial-Permutation Minuscule Representations -/

/-- Linear operator on `idx → ℂ` induced by a partial map `step : idx → Option idx`, sending
`e_p ↦ e_q` when `step p = some q` and `e_p ↦ 0` when `step p = none`. -/
def partialStepOp {idx : Type} [Fintype idx] [DecidableEq idx] (step : idx → Option idx) :
    (idx → ℂ) →ₗ[ℂ] (idx → ℂ) where
  toFun x q := ∑ p : idx, if step p = some q then x p else 0
  map_add' x y := by
    ext q; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  map_smul' c x := by
    ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp

@[simp] lemma partialStepOp_single {idx : Type} [Fintype idx] [DecidableEq idx]
    (step : idx → Option idx) (p : idx) :
    partialStepOp step (Pi.single p (1 : ℂ)) =
      match step p with
      | some q => Pi.single q 1
      | none => 0 := by
  ext q
  simp only [partialStepOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single p]
  · simp only [Pi.single_eq_same]
    cases h : step p with
    | none => simp
    | some q' =>
      by_cases hqq' : q = q'
      · subst hqq'; simp
      · simp [Ne.symm hqq']
  · intro u _ hup
    simp [Pi.single_eq_of_ne hup]
  · intro h; exact (h (Finset.mem_univ p)).elim

lemma partialStepOp_single_apply {idx : Type} [Fintype idx] [DecidableEq idx]
    (step : idx → Option idx) (p q : idx) :
    partialStepOp step (Pi.single p (1 : ℂ)) q = if step p = some q then 1 else 0 := by
  rw [partialStepOp_single]
  cases h : step p with
  | none => simp
  | some q' =>
    by_cases hqq' : q = q'
    · subst hqq'; simp
    · simp [Ne.symm hqq']

lemma partialStepOp_comp_single {idx : Type} [Fintype idx] [DecidableEq idx]
    (step₁ step₂ : idx → Option idx) (p : idx) :
    (partialStepOp step₁ ∘ₗ partialStepOp step₂) (Pi.single p (1 : ℂ)) =
      match (step₂ p).bind step₁ with
      | some q => Pi.single q 1
      | none => 0 := by
  rw [LinearMap.comp_apply, partialStepOp_single]
  cases h : step₂ p with
  | none => simp
  | some u => simp [partialStepOp_single]

private lemma qDiff_eq (t : ℝ) : qDiff t = qParam t - (qParam t)⁻¹ := rfl

private lemma soEvenInner4_eq {r : ℕ} (w u : Fin r → ℤ) :
    soEvenInner4 w u = ∑ a : Fin r, w a * u a := rfl

private lemma soEvenSimpleRootVec_eq (r : ℕ) (i a : Fin r) :
    soEvenSimpleRootVec r i a =
      if i.1 + 1 < r then
        (if a.1 = i.1 then 2 else 0) - (if a.1 = i.1 + 1 then 2 else 0)
      else
        (if a.1 = r - 2 then 2 else 0) + (if a.1 = r - 1 then 2 else 0) := rfl

private lemma soEvenCartanPair_eq (r : ℕ) (w : SoEvenWt r) (i : Fin r) :
    soEvenCartanPair r w i =
      if h : i.1 + 1 < r then
        (w.1 i - w.1 ⟨i.1 + 1, h⟩) / 2
      else if 2 ≤ r then
        (w.1 ⟨r - 2, by omega⟩ + w.1 ⟨r - 1, by omega⟩) / 2
      else 0 := rfl

/-- A $t$-independent all-`+1` minuscule representation of $\mathfrak{so}_{2r}$ realized by paired
partial-permutation raising/lowering maps `eStep` and `fStep` on a finite weight basis `idx`. -/
structure MinusculeRep (r : ℕ) where
  /-- Finite index type for the canonical weight basis. -/
  idx : Type
  [fintype : Fintype idx]
  [decEq : DecidableEq idx]
  /-- Weight of each basis element in `SoEvenWt r`. -/
  wt : idx → SoEvenWt r
  wt_inj : Function.Injective wt
  /-- Partial-permutation raising step for each simple root `i`. -/
  eStep : Fin r → idx → Option idx
  /-- Partial-permutation lowering step for each simple root `i`. -/
  fStep : Fin r → idx → Option idx
  eStep_iff_fStep : ∀ i p q, eStep i p = some q ↔ fStep i q = some p
  eStep_wt : ∀ i p q, eStep i p = some q → wt q = wt p + soEvenSimpleRoot r i
  cartan_eq : ∀ i p,
    soEvenCartanPair r (wt p) i =
      (if (fStep i p).isSome then (1 : ℤ) else 0) - (if (eStep i p).isSome then 1 else 0)
  eStep_fStep_disjoint : ∀ i p, (eStep i p).isSome → (fStep i p).isSome → False
  comm_ne : ∀ i j p, i ≠ j → (fStep j p).bind (eStep i) = (eStep i p).bind (fStep j)
  /-- Unique highest-weight basis index. -/
  pMax : idx
  /-- Unique lowest-weight basis index. -/
  pMin : idx
  ht_le_max : ∀ p, soEvenInner4 (wt p).1 (soEvenFourRho r).1 ≤
    soEvenInner4 (wt pMax).1 (soEvenFourRho r).1
  ht_ge_min : ∀ p, soEvenInner4 (wt pMin).1 (soEvenFourRho r).1 ≤
    soEvenInner4 (wt p).1 (soEvenFourRho r).1
  unique_hw : ∀ p, p ≠ pMax → ∃ i : Fin r, (eStep i p).isSome
  unique_lw : ∀ p, p ≠ pMin → ∃ i : Fin r, (fStep i p).isSome
  casimir_min_eq_max :
    soEvenInner4 (-wt pMin).1 (-wt pMin + soEvenFourRho r).1 =
      soEvenInner4 (wt pMax).1 (wt pMax + soEvenFourRho r).1

attribute [instance] MinusculeRep.fintype MinusculeRep.decEq

namespace MinusculeRep

variable {r : ℕ} (M : MinusculeRep r)

/-- Raising generator $E_i$ on `M.idx → ℂ`. -/
def opE (i : Fin r) : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) :=
  partialStepOp (M.eStep i)

/-- Lowering generator $F_i$ on `M.idx → ℂ`. -/
def opF (i : Fin r) : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) :=
  partialStepOp (M.fStep i)

/-- Weight-space projection onto weight `w` on `M.idx → ℂ`. -/
def wtProj (w : SoEvenWt r) : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) where
  toFun x p := if M.wt p = w then x p else 0
  map_add' x y := by ext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Finite weight support of `M`. -/
def wtSupp : Finset (SoEvenWt r) :=
  Finset.univ.image M.wt

lemma fStep_wt (i : Fin r) (p q : M.idx) (h : M.fStep i p = some q) :
    M.wt q = M.wt p - soEvenSimpleRoot r i := by
  have he : M.eStep i q = some p := (M.eStep_iff_fStep i q p).mpr h
  have hw := M.eStep_wt i q p he
  rw [hw]; abel

lemma opE_transpose_opF (i : Fin r) (p q : M.idx) :
    M.opE i (Pi.single p 1) q = M.opF i (Pi.single q 1) p := by
  simp only [opE, opF, partialStepOp_single_apply, M.eStep_iff_fStep]

lemma wordOp_opE_transpose_opF (u : List (Fin r)) (p q : M.idx) :
    wordOp M.opE u (Pi.single p 1) q = wordOp M.opF u.reverse (Pi.single q 1) p := by
  induction u generalizing p q with
  | nil =>
    simp only [wordOp_nil, List.reverse_nil, LinearMap.id_apply, Pi.single_apply]
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h]
  | cons i xs ih =>
    rw [wordOp_cons, LinearMap.comp_apply, List.reverse_cons, wordOp_append, wordOp_singleton,
      LinearMap.comp_apply]
    have hlin : ∀ (f : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ)) (v : M.idx → ℂ)
        (b : M.idx), f v b = ∑ a : M.idx, v a * f (Pi.single a 1) b := fun f v b ↦ by
      conv_lhs => rw [show v = ∑ a : M.idx, v a • Pi.single a (1 : ℂ) by
        ext c; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ by simp [smul_eq_mul]
    rw [hlin (M.opE i), hlin (wordOp M.opF xs.reverse)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ih p a, M.opE_transpose_opF i a q, mul_comm]

lemma wordEval_opE_transpose_opF {ν : Fin r → ℕ} (f : Word r ν → ℂ) (p q : M.idx) :
    wordEval M.opE f (Pi.single p 1) q = wordEval M.opF (wordRev f) (Pi.single q 1) p := by
  simp only [wordEval_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Fintype.sum_equiv
    ⟨reverseWord, reverseWord, reverseWord_reverseWord, reverseWord_reverseWord⟩ _ _
    fun w ↦ ?_
  simp only [Equiv.coe_fn_mk, wordRev_apply, reverseWord_reverseWord]
  congr 1
  exact M.wordOp_opE_transpose_opF w.1 p q

lemma wtProj_single (w : SoEvenWt r) (p : M.idx) :
    M.wtProj w (Pi.single p 1) = if M.wt p = w then Pi.single p 1 else 0 := by
  ext q
  simp only [wtProj, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hqp : q = p
  · subst hqp; split_ifs <;> simp
  · split_ifs <;> simp [Pi.single_eq_of_ne hqp]

lemma wtProj_idem (w : SoEvenWt r) : M.wtProj w ∘ₗ M.wtProj w = M.wtProj w := by
  apply LinearMap.ext; intro x; ext p
  simp only [LinearMap.comp_apply, wtProj, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> rfl

lemma wtProj_orth (w₁ w₂ : SoEvenWt r) (h : w₁ ≠ w₂) :
    M.wtProj w₁ ∘ₗ M.wtProj w₂ = 0 := by
  apply LinearMap.ext; intro x; ext p
  simp only [LinearMap.comp_apply, wtProj, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply, Pi.zero_apply]
  split_ifs with h1 h2
  · exact (h (h1.symm.trans h2)).elim
  · rfl
  · rfl

lemma wtProj_eq_zero_of_notMem (w : SoEvenWt r) (hw : w ∉ M.wtSupp) : M.wtProj w = 0 := by
  apply LinearMap.ext; intro x; ext p
  simp only [wtProj, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply]
  have hne : M.wt p ≠ w := fun heq ↦ hw (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, heq⟩)
  simp [hne]

lemma sum_wtProj : ∑ w ∈ M.wtSupp, M.wtProj w = LinearMap.id := by
  apply LinearMap.ext; intro x; ext p
  simp only [LinearMap.coe_sum, Finset.sum_apply, wtProj, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.id_apply]
  rw [Finset.sum_eq_single (M.wt p)]
  · simp
  · intro w _ hne; simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)).elim

lemma opE_wtProj (i : Fin r) (w : SoEvenWt r) :
    M.wtProj (w + soEvenSimpleRoot r i) ∘ₗ M.opE i = M.opE i ∘ₗ M.wtProj w := by
  apply (Pi.basisFun ℂ M.idx).ext; intro p
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, wtProj_single, opE]
  by_cases hp : M.wt p = w
  · simp only [hp, ↓reduceIte, partialStepOp_single]
    cases he : M.eStep i p with
    | none => simp
    | some q => simp only [wtProj_single, M.eStep_wt i p q he, hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte, map_zero, partialStepOp_single]
    cases he : M.eStep i p with
    | none => simp
    | some q =>
      have hne : M.wt q ≠ w + soEvenSimpleRoot r i := by
        rw [M.eStep_wt i p q he]
        intro h; exact hp (add_right_cancel h)
      simp only [wtProj_single, hne, ↓reduceIte]

lemma opF_wtProj (i : Fin r) (w : SoEvenWt r) :
    M.wtProj (w - soEvenSimpleRoot r i) ∘ₗ M.opF i = M.opF i ∘ₗ M.wtProj w := by
  apply (Pi.basisFun ℂ M.idx).ext; intro p
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, wtProj_single, opF]
  by_cases hp : M.wt p = w
  · simp only [hp, ↓reduceIte, partialStepOp_single]
    cases hf : M.fStep i p with
    | none => simp
    | some q => simp only [wtProj_single, M.fStep_wt i p q hf, hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte, map_zero, partialStepOp_single]
    cases hf : M.fStep i p with
    | none => simp
    | some q =>
      have hne : M.wt q ≠ w - soEvenSimpleRoot r i := by
        rw [M.fStep_wt i p q hf]
        intro h; exact hp (sub_left_inj.mp h)
      simp only [wtProj_single, hne, ↓reduceIte]

lemma comm_EF_classical (i j : Fin r) (p : M.idx) :
    (M.opE i ∘ₗ M.opF j - M.opF j ∘ₗ M.opE i) (Pi.single p (1 : ℂ)) =
      if i = j then (soEvenCartanPair r (M.wt p) i : ℂ) • Pi.single p 1 else 0 := by
  simp only [LinearMap.sub_apply, opE, opF, partialStepOp_comp_single]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, M.cartan_eq i p]
    cases hf : M.fStep i p with
    | none =>
      cases he : M.eStep i p with
      | none => simp
      | some q =>
        have hfe : M.fStep i q = some p := (M.eStep_iff_fStep i p q).mp he
        simp [hfe]
    | some q =>
      have hef : M.eStep i q = some p := (M.eStep_iff_fStep i q p).mpr hf
      have he : M.eStep i p = none := by
        cases h : M.eStep i p with
        | none => rfl
        | some q' => exact (M.eStep_fStep_disjoint i p (by simp [h]) (by simp [hf])).elim
      simp [he, hef]
  · simp only [hij, ↓reduceIte, M.comm_ne i j p hij, sub_self]

lemma comm_EF_quantum {t : ℝ} (ht : qDiff t ≠ 0) (i j : Fin r) :
    M.opE i ∘ₗ M.opF j - M.opF j ∘ₗ M.opE i =
      if i = j then
        (qDiff t)⁻¹ • (∑ w ∈ M.wtSupp,
          (qParam t ^ soEvenCartanPair r w i - qParam t ^ (-soEvenCartanPair r w i)) • M.wtProj w)
      else 0 := by
  apply (Pi.basisFun ℂ M.idx).ext; intro p
  simp only [Pi.basisFun_apply]
  rw [M.comm_EF_classical i j p]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
      wtProj_single]
    rw [Finset.sum_eq_single (M.wt p)]
    · simp only [↓reduceIte, smul_smul]
      congr 1
      have hcard : soEvenCartanPair r (M.wt p) i = 1 ∨
          soEvenCartanPair r (M.wt p) i = 0 ∨ soEvenCartanPair r (M.wt p) i = -1 := by
        rw [M.cartan_eq i p]
        cases M.fStep i p <;> cases M.eStep i p <;> simp
      rcases hcard with h1 | h0 | hm1
      · rw [h1, Int.cast_one, zpow_one, zpow_neg_one]
        exact (inv_mul_cancel₀ ht).symm
      · rw [h0]; simp
      · rw [hm1]
        have hneg : qParam t ^ (-1 : ℤ) - qParam t ^ (1 : ℤ) = -qDiff t := by
          simp [qDiff_eq]
        simp only [Int.cast_neg, Int.cast_one, neg_neg, hneg, mul_neg, inv_mul_cancel₀ ht]
    · intro w _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)).elim
  · simp [hij]

lemma unique_hw_vec {w : SoEvenWt r} (hw : w ≠ M.wt M.pMax) {x : M.idx → ℂ}
    (hx : M.wtProj w x = x) (hE : ∀ i : Fin r, M.opE i x = 0) : x = 0 := by
  ext p
  by_cases hp : M.wt p = w
  · have hpne : p ≠ M.pMax := fun h ↦ hw (hp ▸ congrArg M.wt h)
    have hxeq : x = x p • Pi.single p (1 : ℂ) := by
      ext q
      have hxq := congrFun hx q
      simp only [wtProj, LinearMap.coe_mk, AddHom.coe_mk] at hxq
      by_cases hqp : q = p
      · subst hqp; simp
      · have hne : M.wt q ≠ w := fun h ↦ hqp (M.wt_inj (h.trans hp.symm))
        simp only [hne, ↓reduceIte] at hxq
        rw [← hxq, Pi.smul_apply, Pi.single_eq_of_ne hqp, smul_zero]
    rcases M.unique_hw p hpne with ⟨i, hi⟩
    cases he : M.eStep i p with
    | none => simp [he] at hi
    | some q =>
      have h0 := congrFun (hE i) q
      rw [hxeq, map_smul, Pi.smul_apply, opE, partialStepOp_single_apply, he] at h0
      simpa using h0
  · have hxp := congrFun hx p
    simp only [wtProj, LinearMap.coe_mk, AddHom.coe_mk, hp, ↓reduceIte] at hxp
    exact hxp.symm

/-- Realize a `MinusculeRep r` as a $U_q(\mathfrak{so}_{2r})$-module at parameter `t`. -/
noncomputable def toSoEvenMod (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    SoEvenMod r hr t ht where
  carrier := M.idx → ℂ
  wtSupp := M.wtSupp
  wtProj := M.wtProj
  wtProj_idem := M.wtProj_idem
  wtProj_orth := M.wtProj_orth
  wtProj_eq_zero_of_notMem := M.wtProj_eq_zero_of_notMem
  sum_wtProj := M.sum_wtProj
  opE := M.opE
  opF := M.opF
  opE_wtProj := M.opE_wtProj
  opF_wtProj := M.opF_wtProj
  comm_EF := M.comm_EF_quantum ht
  radF_zero ν f hf := radF_zero_of_unique_hw hr ht M.wtSupp M.wtProj M.wtProj_idem M.wtProj_orth
    M.wtProj_eq_zero_of_notMem M.sum_wtProj M.opE M.opF M.opE_wtProj M.opF_wtProj
    (M.comm_EF_quantum ht) (M.wt M.pMax)
    (fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
      exact M.ht_le_max p)
    (fun w _ hne _ hx hE ↦ M.unique_hw_vec hne hx hE) ν f hf
  radE_zero ν f hf := by
    apply (Pi.basisFun ℂ M.idx).ext; intro p; ext q
    rw [Pi.basisFun_apply, M.wordEval_opE_transpose_opF f p q]
    have hF0 : wordEval M.opF (wordRev f) = 0 :=
      radF_zero_of_unique_hw hr ht M.wtSupp M.wtProj M.wtProj_idem M.wtProj_orth
        M.wtProj_eq_zero_of_notMem M.sum_wtProj M.opE M.opF M.opE_wtProj M.opF_wtProj
        (M.comm_EF_quantum ht) (M.wt M.pMax)
        (fun w hw ↦ by
          rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
          exact M.ht_le_max a)
        (fun w _ hne _ hx hE ↦ M.unique_hw_vec hne hx hE) ν (wordRev f)
        (wordRev_mem_lusztigRad hf)
    simp [hF0]

lemma toSoEvenMod_opK_single {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0} (i : Fin r) (q : M.idx) :
    (M.toSoEvenMod hr t ht).opK i (Pi.single q (1 : ℂ)) =
      qParam t ^ soEvenCartanPair r (M.wt q) i • (Pi.single q (1 : ℂ) : M.idx → ℂ) :=
  SoEvenMod.wtDiag_apply_of_wtProj (M.toSoEvenMod hr t ht) _ (by
    change M.wtProj (M.wt q) (Pi.single q 1) = Pi.single q 1
    simp [wtProj_single])

/-- Every endomorphism of `M.toSoEvenMod hr t ht` is scalar. -/
theorem toSoEvenMod_end_eq_smul {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (f : M.toSoEvenMod hr t ht ⟶ M.toSoEvenMod hr t ht) :
    ∃ c : ℂ, f = c • 𝟙 (M.toSoEvenMod hr t ht) := by
  refine SoEvenMod.end_eq_smul_of_unique_hw (X := M.toSoEvenMod hr t ht)
    (hw := M.wt M.pMax) (x₀ := (Pi.single M.pMax (1 : ℂ) : M.idx → ℂ))
    (by change M.wtProj (M.wt M.pMax) (Pi.single M.pMax 1) = Pi.single M.pMax 1
        simp [wtProj_single])
    (fun (x : M.idx → ℂ) hx ↦ ⟨x M.pMax, by
      funext q
      change x q = x M.pMax * (Pi.single M.pMax (1 : ℂ) : M.idx → ℂ) q
      have hxq := congrFun hx q
      change (if M.wt q = M.wt M.pMax then x q else 0) = x q at hxq
      by_cases hq : q = M.pMax
      · subst hq; simp
      · have hne : M.wt q ≠ M.wt M.pMax := fun h ↦ hq (M.wt_inj h)
        simp only [hne, ↓reduceIte] at hxq
        rw [← hxq, Pi.single_eq_of_ne (M := fun _ : M.idx ↦ ℂ) hq, mul_zero]⟩)
    (fun w _ hne _ hx hE ↦ M.unique_hw_vec hne hx hE) f

/-- The balanced twist on `M.toSoEvenMod` acts by
$\zeta^{\langle w_{\max}, w_{\max} + 4\rho \rangle_4}$. -/
theorem toSoEvenMod_twist {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0} :
    TauCeti.BalancedCategory.twist.hom.app (M.toSoEvenMod hr t ht) =
      qZeta t ^ soEvenInner4 (M.wt M.pMax).1 (M.wt M.pMax + soEvenFourRho r).1 •
        𝟙 (M.toSoEvenMod hr t ht) := by
  let X := M.toSoEvenMod hr t ht
  let x₀ : M.idx → ℂ := Pi.single M.pMax (1 : ℂ)
  have hx₀_wt : X.wtProj (M.wt M.pMax) x₀ = x₀ := by
    change M.wtProj (M.wt M.pMax) (Pi.single M.pMax 1) = Pi.single M.pMax 1
    simp [wtProj_single]
  have hx₀_E : ∀ i : Fin r, X.opE i x₀ = 0 := fun i ↦ by
    change M.opE i (Pi.single M.pMax 1) = 0
    rw [opE, partialStepOp_single]
    cases he : M.eStep i M.pMax with
    | none => rfl
    | some q =>
      have hmax := M.ht_le_max q
      have hq : soEvenInner4 (M.wt q).1 (soEvenFourRho r).1 =
          soEvenInner4 (M.wt M.pMax).1 (soEvenFourRho r).1 + 8 := by
        rw [M.eStep_wt i M.pMax q he, AddSubgroup.coe_add, soEvenInner4_add_left,
          soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
          soEvenCartanPair_fourRho hr]
        ring
      omega
  obtain ⟨c, hc⟩ := M.toSoEvenMod_end_eq_smul (TauCeti.BalancedCategory.twist.hom.app X)
  have h1 := SoEvenMod.twist_hom_apply_hw (X := X) hx₀_wt hx₀_E
  rw [hc] at h1
  change c • x₀ =
    (qZeta t ^ soEvenInner4 (M.wt M.pMax).1 (M.wt M.pMax + soEvenFourRho r).1 : ℂ) • x₀ at h1
  have hceq : c = qZeta t ^ soEvenInner4 (M.wt M.pMax).1 (M.wt M.pMax + soEvenFourRho r).1 := by
    have hpt := congrFun h1 M.pMax
    simpa only [x₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] using hpt
  rw [hc, hceq]

/-- Every minuscule module is a ribbon object in `SoEvenMod`. -/
theorem toSoEvenMod_isRibbonObj (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    SoEvenMod.isRibbonObj r hr t ht (M.toSoEvenMod hr t ht) := by
  let X := M.toSoEvenMod hr t ht
  let Xd : SoEvenMod r hr t ht := Xᘁ
  let φ₀ : Module.Dual ℂ (M.idx → ℂ) := LinearMap.proj M.pMin
  have hφ₀_wt : Xd.wtProj (-M.wt M.pMin) φ₀ = φ₀ := by
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    rw [Pi.basisFun_apply]
    change φ₀ (M.wtProj (-(-M.wt M.pMin)) (Pi.single p 1)) = φ₀ (Pi.single p 1)
    rw [neg_neg, wtProj_single]
    by_cases hp : p = M.pMin
    · subst hp; simp
    · have hne : M.wt p ≠ M.wt M.pMin := fun h ↦ hp (M.wt_inj h)
      simp [hne, φ₀, Pi.single_eq_of_ne (Ne.symm hp)]
  have hφ₀_E : ∀ i : Fin r, Xd.opE i φ₀ = 0 := fun i ↦ by
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    rw [Pi.basisFun_apply]
    let fK : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) := X.opK i
    change φ₀ (-(fK (M.opE i (Pi.single p 1)))) = 0
    rw [map_neg, neg_eq_zero, opE, partialStepOp_single]
    cases he : M.eStep i p with
    | none => simp
    | some q =>
      have hne : q ≠ M.pMin := by
        intro hq; subst hq
        have hmin := M.ht_ge_min p
        have hstep : soEvenInner4 (M.wt M.pMin).1 (soEvenFourRho r).1 =
            soEvenInner4 (M.wt p).1 (soEvenFourRho r).1 + 8 := by
          rw [M.eStep_wt i p M.pMin he, AddSubgroup.coe_add, soEvenInner4_add_left,
            soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
            soEvenCartanPair_fourRho hr]
          ring
        omega
      have hfK : fK (Pi.single q (1 : ℂ)) =
          qParam t ^ soEvenCartanPair r (M.wt q) i • (Pi.single q (1 : ℂ) : M.idx → ℂ) :=
        M.toSoEvenMod_opK_single i q
      rw [hfK, map_smul]
      simp [φ₀, Pi.single_eq_of_ne (Ne.symm hne)]
  have hspan_d : ∀ ψ : Module.Dual ℂ (M.idx → ℂ),
      Xd.wtProj (-M.wt M.pMin) ψ = ψ → ∃ c : ℂ, ψ = c • φ₀ := by
    intro ψ hψ
    refine ⟨ψ (Pi.single M.pMin 1), ?_⟩
    apply (Pi.basisFun ℂ M.idx).ext; intro p
    rw [Pi.basisFun_apply]
    have hψp := congrArg (fun g : Module.Dual ℂ (M.idx → ℂ) ↦ g (Pi.single p 1)) hψ
    change ψ (M.wtProj (-(-M.wt M.pMin)) (Pi.single p 1)) = ψ (Pi.single p 1) at hψp
    rw [neg_neg, wtProj_single] at hψp
    by_cases hp : p = M.pMin
    · subst hp; simp [φ₀]
    · have hne : M.wt p ≠ M.wt M.pMin := fun h ↦ hp (M.wt_inj h)
      simp only [hne, ↓reduceIte, map_zero] at hψp
      rw [← hψp]; simp [φ₀, Pi.single_eq_of_ne (Ne.symm hp)]
  have huniq_d : ∀ w ∈ Xd.wtSupp, w ≠ -M.wt M.pMin →
      ∀ ψ : Module.Dual ℂ (M.idx → ℂ), Xd.wtProj w ψ = ψ →
      (∀ i : Fin r, Xd.opE i ψ = 0) → ψ = 0 := by
    intro w hwSupp hne ψ hψwt hψE
    rcases Finset.mem_image.mp hwSupp with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
    have hpne : p ≠ M.pMin := fun h ↦ hne (by rw [h])
    have hψeq : ψ =
        ψ (Pi.single p 1) • (LinearMap.proj p : Module.Dual ℂ (M.idx → ℂ)) := by
      apply (Pi.basisFun ℂ M.idx).ext; intro q
      rw [Pi.basisFun_apply]
      have hψq := congrArg (fun g : Module.Dual ℂ (M.idx → ℂ) ↦ g (Pi.single q 1)) hψwt
      change ψ (M.wtProj (-(-M.wt p)) (Pi.single q 1)) = ψ (Pi.single q 1) at hψq
      rw [neg_neg, wtProj_single] at hψq
      by_cases hqp : q = p
      · subst hqp; simp
      · have hne' : M.wt q ≠ M.wt p := fun h ↦ hqp (M.wt_inj h)
        simp only [hne', ↓reduceIte, map_zero] at hψq
        rw [← hψq]; simp [Pi.single_eq_of_ne (Ne.symm hqp)]
    rcases M.unique_lw p hpne with ⟨i, hi⟩
    cases hf : M.fStep i p with
    | none => simp [hf] at hi
    | some q =>
      have he : M.eStep i q = some p := (M.eStep_iff_fStep i q p).mpr hf
      have h0 := congrArg (fun g : Module.Dual ℂ (M.idx → ℂ) ↦ g (Pi.single q 1)) (hψE i)
      let fK : (M.idx → ℂ) →ₗ[ℂ] (M.idx → ℂ) := X.opK i
      change ψ (-(fK (M.opE i (Pi.single q 1)))) = 0 at h0
      have hfK : fK (Pi.single p (1 : ℂ)) =
          qParam t ^ soEvenCartanPair r (M.wt p) i • (Pi.single p (1 : ℂ) : M.idx → ℂ) :=
        M.toSoEvenMod_opK_single i p
      rw [map_neg, neg_eq_zero, opE, partialStepOp_single, he, hfK, map_smul,
        smul_eq_zero] at h0
      rcases h0 with hq0 | hψp0
      · exact (zpow_ne_zero _ (qParam_ne_zero t) hq0).elim
      · rw [hψeq, hψp0, zero_smul]
  obtain ⟨c, hc⟩ := SoEvenMod.end_eq_smul_of_unique_hw (X := Xd) (hw := -M.wt M.pMin)
    (x₀ := φ₀) hφ₀_wt hspan_d huniq_d (TauCeti.BalancedCategory.twist.hom.app Xd)
  have htwd := SoEvenMod.twist_hom_apply_hw (X := Xd) hφ₀_wt hφ₀_E
  rw [hc] at htwd
  change c • φ₀ =
    (qZeta t ^ soEvenInner4 (-M.wt M.pMin).1 (-M.wt M.pMin + soEvenFourRho r).1 : ℂ) •
      φ₀ at htwd
  have hceq : c =
      qZeta t ^ soEvenInner4 (-M.wt M.pMin).1 (-M.wt M.pMin + soEvenFourRho r).1 := by
    have hpt := congrArg (fun g : Module.Dual ℂ (M.idx → ℂ) ↦ g (Pi.single M.pMin 1)) htwd
    simpa only [φ₀, LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one] using hpt
  rw [hceq, M.casimir_min_eq_max] at hc
  exact SoEvenMod.isRibbonObj_of_scalar_twist_dual (M.toSoEvenMod_twist) hc

/-- Realize a `MinusculeRep r` as an object of `RibbonSoEvenMod r hr t ht`. -/
noncomputable def toRibbonSoEvenMod (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    RibbonSoEvenMod r hr t ht :=
  ⟨M.toSoEvenMod hr t ht, M.toSoEvenMod_isRibbonObj hr t ht⟩

end MinusculeRep

/-! ### Vector Representation $V$ (`vecRep`) -/

/-- Basis weight of the $2r$-dimensional vector representation $V$. -/
def vecWt (r : ℕ) : Fin r ⊕ Fin r → SoEvenWt r
  | .inl a =>
    ⟨fun b ↦ if b = a then 2 else 0, fun b c ↦ by dsimp only; split_ifs <;> omega⟩
  | .inr a =>
    ⟨fun b ↦ if b = a then -2 else 0, fun b c ↦ by dsimp only; split_ifs <;> omega⟩

lemma vecWt_inj (r : ℕ) : Function.Injective (vecWt r) := by
  intro p q h
  cases p with
  | inl a =>
    cases q with
    | inl b =>
      have ha := congrArg (fun w : SoEvenWt r ↦ w.1 a) h
      simp only [vecWt, ↓reduceIte] at ha
      by_cases hab : a = b
      · rw [hab]
      · simp [hab] at ha
    | inr b =>
      have ha := congrArg (fun w : SoEvenWt r ↦ w.1 a) h
      simp only [vecWt, ↓reduceIte] at ha
      split_ifs at ha; omega
  | inr a =>
    cases q with
    | inl b =>
      have ha := congrArg (fun w : SoEvenWt r ↦ w.1 a) h
      simp only [vecWt, ↓reduceIte] at ha
      split_ifs at ha
    | inr b =>
      have ha := congrArg (fun w : SoEvenWt r ↦ w.1 a) h
      simp only [vecWt, ↓reduceIte] at ha
      by_cases hab : a = b
      · rw [hab]
      · simp [hab] at ha

/-- Raising partial step on the vector representation $V$. -/
def vecEStep (r : ℕ) (hr : 2 ≤ r) (i : Fin r) :
    Fin r ⊕ Fin r → Option (Fin r ⊕ Fin r)
  | .inl a =>
    if _ : i.1 + 1 < r then
      if a.1 = i.1 + 1 then some (.inl i) else none
    else none
  | .inr a =>
    if h : i.1 + 1 < r then
      if a.1 = i.1 then some (.inr ⟨i.1 + 1, h⟩) else none
    else
      if a.1 = r - 1 then some (.inl ⟨r - 2, by omega⟩)
      else if a.1 = r - 2 then some (.inl ⟨r - 1, by omega⟩)
      else none

/-- Lowering partial step on the vector representation $V$. -/
def vecFStep (r : ℕ) (hr : 2 ≤ r) (i : Fin r) :
    Fin r ⊕ Fin r → Option (Fin r ⊕ Fin r)
  | .inl a =>
    if h : i.1 + 1 < r then
      if a.1 = i.1 then some (.inl ⟨i.1 + 1, h⟩) else none
    else
      if a.1 = r - 2 then some (.inr ⟨r - 1, by omega⟩)
      else if a.1 = r - 1 then some (.inr ⟨r - 2, by omega⟩)
      else none
  | .inr a =>
    if _ : i.1 + 1 < r then
      if a.1 = i.1 + 1 then some (.inr i) else none
    else none

private lemma vecHt_inl {r : ℕ} (a : Fin r) :
    soEvenInner4 (vecWt r (.inl a)).1 (soEvenFourRho r).1 =
      8 * ((r : ℤ) - 1 - (a.1 : ℤ)) := by
  simp only [soEvenInner4_eq, vecWt, soEvenFourRho_val, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma vecHt_inr {r : ℕ} (a : Fin r) :
    soEvenInner4 (vecWt r (.inr a)).1 (soEvenFourRho r).1 =
      -(8 * ((r : ℤ) - 1 - (a.1 : ℤ))) := by
  simp only [soEvenInner4_eq, vecWt, soEvenFourRho_val, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The $2r$-dimensional vector minuscule representation $V$ of $\mathfrak{so}_{2r}$ ($r \ge 2$). -/
def vecRep (r : ℕ) (hr : 2 ≤ r) : MinusculeRep r where
  idx := Fin r ⊕ Fin r
  wt := vecWt r
  wt_inj := vecWt_inj r
  eStep := vecEStep r hr
  fStep := vecFStep r hr
  eStep_iff_fStep i p q := by
    cases p with
    | inl a =>
      cases q with
      | inl b =>
        simp only [vecEStep, vecFStep]
        by_cases hi : i.1 + 1 < r
        · simp only [hi, ↓reduceDIte]
          by_cases ha : a.1 = i.1 + 1 <;> by_cases hb : b.1 = i.1 <;>
            simp [ha, hb, Fin.ext_iff] <;> omega
        · simp only [hi, ↓reduceDIte]
          split_ifs <;> simp
      | inr b =>
        simp only [vecEStep, vecFStep]
        split_ifs <;> simp
    | inr a =>
      cases q with
      | inl b =>
        simp only [vecEStep, vecFStep]
        by_cases hi : i.1 + 1 < r
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          have hr2 : r - 2 ≠ r - 1 := by omega
          by_cases ha1 : a.1 = r - 1
          · by_cases hb2 : b.1 = r - 2 <;> simp [ha1, hb2, hr2, Fin.ext_iff]; omega
          · by_cases ha2 : a.1 = r - 2
            · by_cases hb1 : b.1 = r - 1 <;>
                simp [ha2, hb1, hr2, hr2.symm, Fin.ext_iff]; omega
            · simp only [ha1, ha2, ↓reduceIte]
              split_ifs <;> simp [Fin.ext_iff] <;> omega
      | inr b =>
        simp only [vecEStep, vecFStep]
        by_cases hi : i.1 + 1 < r
        · simp only [hi, ↓reduceDIte]
          by_cases ha : a.1 = i.1 <;> by_cases hb : b.1 = i.1 + 1 <;>
            simp [ha, hb, Fin.ext_iff] <;> omega
        · simp only [hi, ↓reduceDIte]
          split_ifs <;> simp
  eStep_wt i p q h := by
    apply Subtype.ext; funext b
    cases p with
    | inl a =>
      simp only [vecEStep] at h
      split_ifs at h with hi ha
      cases h
      simp only [vecWt, AddSubgroup.coe_add, Pi.add_apply, soEvenSimpleRoot_val,
        soEvenSimpleRootVec_eq, hi, ↓reduceIte, Fin.ext_iff]
      split_ifs <;> omega
    | inr a =>
      simp only [vecEStep] at h
      by_cases hi : i.1 + 1 < r
      · simp only [hi, ↓reduceDIte] at h
        split_ifs at h with ha
        cases h
        simp only [vecWt, AddSubgroup.coe_add, Pi.add_apply, soEvenSimpleRoot_val,
          soEvenSimpleRootVec_eq, hi, ↓reduceIte, Fin.ext_iff]
        split_ifs <;> omega
      · simp only [hi, ↓reduceDIte] at h
        split_ifs at h with ha1 ha2 <;> cases h <;>
          simp only [vecWt, AddSubgroup.coe_add, Pi.add_apply, soEvenSimpleRoot_val,
            soEvenSimpleRootVec_eq, hi, ↓reduceIte, Fin.ext_iff] <;>
          split_ifs <;> omega
  cartan_eq i p := by
    cases p with
    | inl a =>
      simp only [soEvenCartanPair_eq, vecWt, vecFStep, vecEStep]
      by_cases hi : i.1 + 1 < r
      · simp only [hi, ↓reduceDIte, Fin.ext_iff]
        by_cases h1 : a.1 = i.1
        · simp [h1]
        · by_cases h2 : a.1 = i.1 + 1
          · simp [h2]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      · simp only [hi, ↓reduceDIte, hr, Fin.ext_iff]
        by_cases h1 : a.1 = r - 2
        · simp [h1, show r - 1 ≠ r - 2 by omega]
        · by_cases h2 : a.1 = r - 1
          · simp [h2, show r - 1 ≠ r - 2 by omega, show r - 2 ≠ r - 1 by omega]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    | inr a =>
      simp only [soEvenCartanPair_eq, vecWt, vecFStep, vecEStep]
      by_cases hi : i.1 + 1 < r
      · simp only [hi, ↓reduceDIte, Fin.ext_iff]
        by_cases h1 : a.1 = i.1
        · simp [h1]
        · by_cases h2 : a.1 = i.1 + 1
          · simp [h2]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      · simp only [hi, ↓reduceDIte, hr, Fin.ext_iff]
        by_cases h1 : a.1 = r - 2
        · simp [h1, show r - 1 ≠ r - 2 by omega, show r - 2 ≠ r - 1 by omega]
        · by_cases h2 : a.1 = r - 1
          · simp [h2, show r - 2 ≠ r - 1 by omega]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  eStep_fStep_disjoint i p he hf := by
    cases p with
    | inl a =>
      simp only [vecEStep, vecFStep] at he hf
      split_ifs at he hf <;> simp_all
    | inr a =>
      simp only [vecEStep, vecFStep] at he hf
      split_ifs at he hf <;> simp_all
  comm_ne i j p hij := by
    have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    cases p with
    | inl a =>
      simp only [vecEStep, vecFStep]
      by_cases hi : i.1 + 1 < r <;> by_cases hj : j.1 + 1 < r <;>
        simp only [hi, hj, ↓reduceDIte]
      · split_ifs <;>
          simp only [vecEStep, vecFStep, hi, hj, ↓reduceDIte,
            Option.bind_some, Option.bind_none] <;>
          split_ifs <;>
          first | rfl | (exfalso; omega)
      · split_ifs <;>
          simp only [vecEStep, vecFStep, hi, hj, ↓reduceDIte,
            Option.bind_some, Option.bind_none] <;>
          split_ifs <;>
          first | rfl | (exfalso; omega) | (congr 2; exact Fin.ext (by dsimp; omega))
      · split_ifs <;>
          simp only [vecEStep, vecFStep, hi, hj, ↓reduceDIte,
            Option.bind_some, Option.bind_none]
      · omega
    | inr a =>
      simp only [vecEStep, vecFStep]
      by_cases hi : i.1 + 1 < r <;> by_cases hj : j.1 + 1 < r <;>
        simp only [hi, hj, ↓reduceDIte]
      · split_ifs <;>
          simp only [vecEStep, vecFStep, hi, hj, ↓reduceDIte,
            Option.bind_some, Option.bind_none] <;>
          split_ifs <;>
          first | rfl | (exfalso; omega)
      · split_ifs <;>
          simp only [vecEStep, vecFStep, hi, hj, ↓reduceDIte,
            Option.bind_some, Option.bind_none]
      · split_ifs <;>
          simp only [vecEStep, vecFStep, hi, hj, ↓reduceDIte,
            Option.bind_some, Option.bind_none] <;>
          split_ifs <;>
          first | rfl | (exfalso; omega) | (congr 2; exact Fin.ext (by dsimp; omega))
      · omega
  pMax := .inl ⟨0, by omega⟩
  pMin := .inr ⟨0, by omega⟩
  ht_le_max p := by
    rw [vecHt_inl]
    cases p with
    | inl a => rw [vecHt_inl]; simp; omega
    | inr a => rw [vecHt_inr]; simp; omega
  ht_ge_min p := by
    rw [vecHt_inr]
    cases p with
    | inl a => rw [vecHt_inl]; simp; omega
    | inr a => rw [vecHt_inr]; simp; omega
  unique_hw p hp := by
    cases p with
    | inl a =>
      have ha0 : 0 < a.1 := by
        by_contra h0; apply hp; congr 1; exact Fin.ext (by dsimp; omega)
      refine ⟨⟨a.1 - 1, by omega⟩, ?_⟩
      have ha1 : a.1 - 1 + 1 = a.1 := by omega
      simp [vecEStep, ha1]
    | inr a =>
      by_cases ha : a.1 + 1 < r
      · refine ⟨a, ?_⟩
        simp [vecEStep, ha]
      · refine ⟨⟨r - 1, by omega⟩, ?_⟩
        have har : a.1 = r - 1 := by omega
        simp [vecEStep, show ¬ (r - 1 + 1 < r) by omega, har]
  unique_lw p hp := by
    cases p with
    | inl a =>
      by_cases ha : a.1 + 1 < r
      · refine ⟨a, ?_⟩
        simp [vecFStep, ha]
      · refine ⟨⟨r - 1, by omega⟩, ?_⟩
        have har : a.1 = r - 1 := by omega
        simp [vecFStep, show ¬ (r - 1 + 1 < r) by omega, har, show r - 1 ≠ r - 2 by omega]
    | inr a =>
      have ha0 : 0 < a.1 := by
        by_contra h0; apply hp; congr 1; exact Fin.ext (by dsimp; omega)
      refine ⟨⟨a.1 - 1, by omega⟩, ?_⟩
      have ha1 : a.1 - 1 + 1 = a.1 := by omega
      simp [vecFStep, ha1]
  casimir_min_eq_max := by
    have heq : -vecWt r (.inr ⟨0, by omega⟩) = vecWt r (.inl ⟨0, by omega⟩) := by
      apply Subtype.ext; funext b; simp only [AddSubgroup.coe_neg, Pi.neg_apply, vecWt]
      split_ifs <;> omega
    rw [heq]

/-! ### Half-Spin Representations $S_+$ (`spinPosRep`) and $S_-$ (`spinNegRep`) -/

/-- Basis index type for the half-spin representation of parity `parity` (`false` = $S_+$,
`true` = $S_-$). -/
abbrev SpinIdx (r : ℕ) (parity : Bool) : Type :=
  { s : Fin r → Bool // ((Finset.univ.filter fun a ↦ s a).card % 2 == 1) = parity }

/-- Flip two coordinates of a sign vector `s : Fin r → Bool`. -/
def flipPair {r : ℕ} (a b : Fin r) (s : Fin r → Bool) (x : Fin r) : Bool :=
  if x = a ∨ x = b then !s x else s x

lemma flipPair_invol {r : ℕ} (a b : Fin r) (s : Fin r → Bool) :
    flipPair a b (flipPair a b s) = s := by
  funext x; simp only [flipPair]; split_ifs <;> simp

lemma flipPair_parity {r : ℕ} {a b : Fin r} (hab : a ≠ b) (s : Fin r → Bool) :
    (Finset.univ.filter fun x ↦ flipPair a b s x).card % 2 =
      (Finset.univ.filter fun x ↦ s x).card % 2 := by
  have hsingle : ∀ (u : Fin r) (f : Fin r → Bool),
      (Finset.univ.filter fun x ↦ if x = u then !f x else f x).card % 2 =
        ((Finset.univ.filter fun x ↦ f x).card + 1) % 2 := by
    intro u f
    let S := Finset.univ.filter fun x ↦ f x
    let S' := Finset.univ.filter fun x ↦ if x = u then !f x else f x
    change S'.card % 2 = (S.card + 1) % 2
    cases hfu : f u with
    | false =>
      have hnot : u ∉ S := by simp [S, hfu]
      have heq : S' = insert u S := by
        ext x
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hx : x = u
        · subst hx; simp [hfu]
        · simp [hx]
      rw [heq, Finset.card_insert_of_notMem hnot]
    | true =>
      have heq : S = insert u S' := by
        ext x
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hx : x = u
        · subst hx; simp [hfu]
        · simp [hx]
      have hnot : u ∉ S' := by simp [S', hfu]
      have hcard : S.card = S'.card + 1 := by rw [heq, Finset.card_insert_of_notMem hnot]
      omega
  have hfilt : (Finset.univ.filter fun x ↦ flipPair a b s x) =
      Finset.univ.filter fun x ↦
        if x = b then !(if x = a then !s x else s x) else (if x = a then !s x else s x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipPair]
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [Ne.symm hab]
      · simp [hxa, hxb]
  rw [hfilt, hsingle b (fun x ↦ if x = a then !s x else s x), Nat.add_mod, hsingle a s]
  omega

/-- Basis weight of the half-spin representation. -/
def spinWt (r : ℕ) (parity : Bool) (s : SpinIdx r parity) : SoEvenWt r :=
  ⟨fun a ↦ if s.1 a then -1 else 1, fun a b ↦ by
    dsimp only; cases s.1 a <;> cases s.1 b <;> decide⟩

lemma spinWt_inj (r : ℕ) (parity : Bool) : Function.Injective (spinWt r parity) := by
  intro s₁ s₂ h
  apply Subtype.ext; funext a
  have ha := congrArg (fun w : SoEvenWt r ↦ w.1 a) h
  simp only [spinWt] at ha
  cases h1 : s₁.1 a <;> cases h2 : s₂.1 a <;> simp_all

/-- Raising partial step on the half-spin representation. -/
def spinEStep (r : ℕ) (hr : 2 ≤ r) (parity : Bool) (i : Fin r) (s : SpinIdx r parity) :
    Option (SpinIdx r parity) :=
  if h : i.1 + 1 < r then
    if s.1 i = true ∧ s.1 ⟨i.1 + 1, h⟩ = false then
      some ⟨flipPair i ⟨i.1 + 1, h⟩ s.1, by
        rw [flipPair_parity (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
          s.2]⟩
    else none
  else
    if s.1 ⟨r - 2, by omega⟩ = true ∧ s.1 ⟨r - 1, by omega⟩ = true then
      some ⟨flipPair ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ s.1, by
        rw [flipPair_parity (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
          s.2]⟩
    else none

/-- Lowering partial step on the half-spin representation. -/
def spinFStep (r : ℕ) (hr : 2 ≤ r) (parity : Bool) (i : Fin r) (s : SpinIdx r parity) :
    Option (SpinIdx r parity) :=
  if h : i.1 + 1 < r then
    if s.1 i = false ∧ s.1 ⟨i.1 + 1, h⟩ = true then
      some ⟨flipPair i ⟨i.1 + 1, h⟩ s.1, by
        rw [flipPair_parity (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
          s.2]⟩
    else none
  else
    if s.1 ⟨r - 2, by omega⟩ = false ∧ s.1 ⟨r - 1, by omega⟩ = false then
      some ⟨flipPair ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ s.1, by
        rw [flipPair_parity (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega),
          s.2]⟩
    else none

private lemma flipPair_comm_disjoint {r : ℕ} {a b c d : Fin r}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (s : Fin r → Bool) :
    flipPair a b (flipPair c d s) = flipPair c d (flipPair a b s) := by
  funext x; simp only [flipPair]
  by_cases h1 : x = a ∨ x = b <;> by_cases h2 : x = c ∨ x = d
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hac rfl).elim
    · exact (had rfl).elim
    · exact (hbc rfl).elim
    · exact (hbd rfl).elim
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma spin_flip_comm_aux {r : ℕ} {parity : Bool} {a b c d : Fin r}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (b₁ b₂ c₁ c₂ : Bool) (p : SpinIdx r parity) :
    (if p.1 c = c₁ ∧ p.1 d = c₂ then
        some (⟨flipPair c d p.1, by rw [flipPair_parity hcd, p.2]⟩ : SpinIdx r parity)
      else none).bind (fun q ↦
      if q.1 a = b₁ ∧ q.1 b = b₂ then
        some (⟨flipPair a b q.1, by rw [flipPair_parity hab, q.2]⟩ : SpinIdx r parity)
      else none) =
    (if p.1 a = b₁ ∧ p.1 b = b₂ then
        some (⟨flipPair a b p.1, by rw [flipPair_parity hab, p.2]⟩ : SpinIdx r parity)
      else none).bind (fun q ↦
      if q.1 c = c₁ ∧ q.1 d = c₂ then
        some (⟨flipPair c d q.1, by rw [flipPair_parity hcd, q.2]⟩ : SpinIdx r parity)
      else none) := by
  have hfa : flipPair c d p.1 a = p.1 a := by simp [flipPair, hac, had]
  have hfb : flipPair c d p.1 b = p.1 b := by simp [flipPair, hbc, hbd]
  have hfc : flipPair a b p.1 c = p.1 c := by simp [flipPair, Ne.symm hac, Ne.symm hbc]
  have hfd : flipPair a b p.1 d = p.1 d := by simp [flipPair, Ne.symm had, Ne.symm hbd]
  by_cases hpc : p.1 c = c₁ ∧ p.1 d = c₂ <;> by_cases hpa : p.1 a = b₁ ∧ p.1 b = b₂
  · have hpa' : flipPair c d p.1 a = b₁ ∧ flipPair c d p.1 b = b₂ :=
      ⟨hfa.trans hpa.1, hfb.trans hpa.2⟩
    have hpc' : flipPair a b p.1 c = c₁ ∧ flipPair a b p.1 d = c₂ :=
      ⟨hfc.trans hpc.1, hfd.trans hpc.2⟩
    simp only [hpc, hpa, hpa', hpc', and_self, ↓reduceIte, Option.bind_some,
      Option.some.injEq, Subtype.mk.injEq]
    exact flipPair_comm_disjoint hac had hbc hbd p.1
  · simp [hpc, hpa, hfa, hfb]
  · simp [hpc, hpa, hfc, hfd]
  · simp [hpc, hpa]

private lemma spin_flip_comm_none {r : ℕ} {parity : Bool} {a b c d : Fin r}
    (hab : a ≠ b) (hcd : c ≠ d) {b₁ b₂ c₁ c₂ : Bool} {p : SpinIdx r parity}
    (h1 : p.1 c = c₁ ∧ p.1 d = c₂ →
      ¬ (flipPair c d p.1 a = b₁ ∧ flipPair c d p.1 b = b₂))
    (h2 : p.1 a = b₁ ∧ p.1 b = b₂ →
      ¬ (flipPair a b p.1 c = c₁ ∧ flipPair a b p.1 d = c₂)) :
    (if p.1 c = c₁ ∧ p.1 d = c₂ then
        some (⟨flipPair c d p.1, by rw [flipPair_parity hcd, p.2]⟩ : SpinIdx r parity)
      else none).bind (fun q ↦
      if q.1 a = b₁ ∧ q.1 b = b₂ then
        some (⟨flipPair a b q.1, by rw [flipPair_parity hab, q.2]⟩ : SpinIdx r parity)
      else none) =
    (if p.1 a = b₁ ∧ p.1 b = b₂ then
        some (⟨flipPair a b p.1, by rw [flipPair_parity hab, p.2]⟩ : SpinIdx r parity)
      else none).bind (fun q ↦
      if q.1 c = c₁ ∧ q.1 d = c₂ then
        some (⟨flipPair c d q.1, by rw [flipPair_parity hcd, q.2]⟩ : SpinIdx r parity)
      else none) := by
  by_cases hpc : p.1 c = c₁ ∧ p.1 d = c₂ <;> by_cases hpa : p.1 a = b₁ ∧ p.1 b = b₂
  · simp [hpc, hpa, h1 hpc, h2 hpa]
  · simp [hpc, hpa, h1 hpc]
  · simp [hpc, hpa, h2 hpa]
  · simp [hpc, hpa]

/-- Highest-weight basis index of the half-spin representation. -/
def spinPMax (r : ℕ) (hr : 2 ≤ r) (parity : Bool) : SpinIdx r parity :=
  ⟨fun a ↦ parity && decide (a.1 = r - 1), by
    cases parity with
    | false =>
      have h0 : (Finset.univ.filter fun a : Fin r ↦ false && decide (a.1 = r - 1)) = ∅ := by
        ext a; simp
      simp only [h0, Finset.card_empty]; rfl
    | true =>
      have h1 : (Finset.univ.filter fun a : Fin r ↦ true && decide (a.1 = r - 1)) =
          {⟨r - 1, by omega⟩} := by
        ext a; simp [Fin.ext_iff]
      simp only [h1, Finset.card_singleton]; rfl⟩

/-- Lowest-weight basis index of the half-spin representation. -/
def spinPMin (r : ℕ) (hr : 2 ≤ r) (parity : Bool) : SpinIdx r parity :=
  ⟨fun a ↦ if a.1 = r - 1 then (parity == decide (r % 2 = 1)) else true, by
    let last : Fin r := ⟨r - 1, by omega⟩
    let rest : Finset (Fin r) := Finset.univ.erase last
    have hrest_card : rest.card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
    by_cases hp : (parity == decide (r % 2 = 1)) = true
    · have hall : (Finset.univ.filter fun a : Fin r ↦
          if a.1 = r - 1 then (parity == decide (r % 2 = 1)) else true) = Finset.univ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp [hp]
      rw [hall, Finset.card_univ, Fintype.card_fin]
      cases parity <;> simp_all
    · have hfp : (parity == decide (r % 2 = 1)) = false := Bool.eq_false_iff.mpr hp
      have hfilt : (Finset.univ.filter fun a : Fin r ↦
          if a.1 = r - 1 then (parity == decide (r % 2 = 1)) else true) = rest := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rest, Finset.mem_erase, last]
        by_cases ha : a.1 = r - 1
        · have heq : a = ⟨r - 1, by omega⟩ := Fin.ext ha
          simp [hfp, heq]
        · have hne : a ≠ ⟨r - 1, by omega⟩ := fun h ↦ ha (congrArg Fin.val h)
          simp [ha, hne]
      rw [hfilt, hrest_card]
      cases parity <;> simp_all <;> omega⟩

/-- The $2^{r-1}$-dimensional half-spin minuscule representation $S_+$ (`parity = false`) or
$S_-$ (`parity = true`) of $\mathfrak{so}_{2r}$ ($r \ge 2$). -/
def spinRep (r : ℕ) (hr : 2 ≤ r) (parity : Bool) : MinusculeRep r where
  idx := SpinIdx r parity
  wt := spinWt r parity
  wt_inj := spinWt_inj r parity
  eStep := spinEStep r hr parity
  fStep := spinFStep r hr parity
  eStep_iff_fStep i p q := by
    simp only [spinEStep, spinFStep]
    by_cases hi : i.1 + 1 < r
    · simp only [hi, ↓reduceDIte]
      constructor
      · intro h; split_ifs at h with hp
        cases h
        have hq1 : flipPair i ⟨i.1 + 1, hi⟩ p.1 i = false := by simp [flipPair, hp.1]
        have hq2 : flipPair i ⟨i.1 + 1, hi⟩ p.1 ⟨i.1 + 1, hi⟩ = true := by
          simp [flipPair, hp.2]
        simp only [hq1, hq2, and_self, ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (flipPair_invol i ⟨i.1 + 1, hi⟩ p.1)
      · intro h; split_ifs at h with hq
        cases h
        have hp1 : flipPair i ⟨i.1 + 1, hi⟩ q.1 i = true := by simp [flipPair, hq.1]
        have hp2 : flipPair i ⟨i.1 + 1, hi⟩ q.1 ⟨i.1 + 1, hi⟩ = false := by
          simp [flipPair, hq.2]
        simp only [hp1, hp2, and_self, ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (flipPair_invol i ⟨i.1 + 1, hi⟩ q.1)
    · simp only [hi, ↓reduceDIte]
      constructor
      · intro h; split_ifs at h with hp
        cases h
        have hq1 : flipPair ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ p.1 ⟨r - 2, by omega⟩ =
            false := by simp [flipPair, hp.1]
        have hq2 : flipPair ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ p.1 ⟨r - 1, by omega⟩ =
            false := by simp [flipPair, hp.2]
        simp only [hq1, hq2, and_self, ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (flipPair_invol ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ p.1)
      · intro h; split_ifs at h with hq
        cases h
        have hp1 : flipPair ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ q.1 ⟨r - 2, by omega⟩ =
            true := by simp [flipPair, hq.1]
        have hp2 : flipPair ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ q.1 ⟨r - 1, by omega⟩ =
            true := by simp [flipPair, hq.2]
        simp only [hp1, hp2, and_self, ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (flipPair_invol ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩ q.1)
  eStep_wt i p q h := by
    apply Subtype.ext; funext a
    simp only [spinEStep] at h
    by_cases hi : i.1 + 1 < r
    · simp only [hi, ↓reduceDIte] at h
      split_ifs at h with hp
      cases h
      simp only [spinWt, flipPair, AddSubgroup.coe_add, Pi.add_apply, soEvenSimpleRoot_val,
        soEvenSimpleRootVec_eq, hi, ↓reduceIte]
      by_cases hai : a = i
      · subst hai; simp [hp.1]
      · by_cases hai1 : a = ⟨i.1 + 1, hi⟩
        · subst hai1; simp [hp.2]
        · have h1 : a.1 ≠ i.1 := fun heq ↦ hai (Fin.ext heq)
          have h2 : a.1 ≠ i.1 + 1 := fun heq ↦ hai1 (Fin.ext heq)
          simp [hai, hai1, h1, h2]
    · simp only [hi, ↓reduceDIte] at h
      split_ifs at h with hp
      cases h
      simp only [spinWt, flipPair, AddSubgroup.coe_add, Pi.add_apply, soEvenSimpleRoot_val,
        soEvenSimpleRootVec_eq, hi, ↓reduceIte]
      by_cases ha2 : a = ⟨r - 2, by omega⟩
      · subst ha2; simp [hp.1, show r - 2 ≠ r - 1 by omega]
      · by_cases ha1 : a = ⟨r - 1, by omega⟩
        · subst ha1; simp [hp.2, show r - 1 ≠ r - 2 by omega]
        · have h1 : a.1 ≠ r - 2 := fun heq ↦ ha2 (Fin.ext heq)
          have h2 : a.1 ≠ r - 1 := fun heq ↦ ha1 (Fin.ext heq)
          simp [ha2, ha1, h1, h2]
  cartan_eq i p := by
    simp only [soEvenCartanPair_eq, spinWt, spinFStep, spinEStep]
    by_cases hi : i.1 + 1 < r
    · simp only [hi, ↓reduceDIte]
      cases h1 : p.1 i <;> cases h2 : p.1 ⟨i.1 + 1, hi⟩ <;> simp
    · simp only [hi, ↓reduceDIte, hr]
      cases h1 : p.1 ⟨r - 2, by omega⟩ <;> cases h2 : p.1 ⟨r - 1, by omega⟩ <;> simp
  eStep_fStep_disjoint i p he hf := by
    simp only [spinEStep, spinFStep] at he hf
    by_cases hi : i.1 + 1 < r
    · simp only [hi, ↓reduceDIte] at he hf
      split_ifs at he hf <;> simp_all
    · simp only [hi, ↓reduceDIte] at he hf
      split_ifs at he hf <;> simp_all
  comm_ne i j p hij := by
    have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hfin : ∀ {u v : Fin r}, u.1 ≠ v.1 → u ≠ v := fun h heq ↦ h (congrArg Fin.val heq)
    change (spinFStep r hr parity j p).bind (fun q ↦ spinEStep r hr parity i q) =
      (spinEStep r hr parity i p).bind (fun q ↦ spinFStep r hr parity j q)
    simp only [spinEStep, spinFStep]
    by_cases hi : i.1 + 1 < r <;> by_cases hj : j.1 + 1 < r <;>
      simp only [hi, hj, ↓reduceDIte]
    · by_cases hdisj : i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1
      · exact spin_flip_comm_aux (hfin (by dsimp; omega)) (hfin (by dsimp; omega)) hij
          (hfin (by dsimp; omega)) (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
          true false false true p
      · rcases not_and_or.mp hdisj with h1 | h2
        · have hjeq : j = ⟨i.1 + 1, hi⟩ := Fin.ext (by dsimp; omega)
          subst hjeq
          exact spin_flip_comm_none (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
            (by rintro ⟨h1, _⟩ ⟨_, h2⟩; simp [flipPair, h1] at h2)
            (by rintro ⟨_, h1⟩ ⟨h2, _⟩; simp [flipPair, h1] at h2)
        · have hieq : i = ⟨j.1 + 1, hj⟩ := Fin.ext (by dsimp; omega)
          subst hieq
          exact spin_flip_comm_none (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
            (by rintro ⟨_, h1⟩ ⟨h2, _⟩; simp [flipPair, h1] at h2)
            (by rintro ⟨h1, _⟩ ⟨_, h2⟩; simp [flipPair, h1] at h2)
    · by_cases hdisj : i.1 + 1 < r - 2
      · exact spin_flip_comm_aux (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
          (hfin (by dsimp; omega)) (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
          (hfin (by dsimp; omega)) true false false false p
      · have hi_cases : i.1 = r - 2 ∨ i.1 + 1 = r - 2 := by omega
        rcases hi_cases with hi2 | hi3
        · have hi1eq : (⟨i.1 + 1, hi⟩ : Fin r) = ⟨r - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          exact spin_flip_comm_none (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
            (by rintro ⟨_, h1⟩ ⟨_, h2⟩; rw [hi1eq] at h2; simp [flipPair, h1] at h2)
            (by rintro ⟨_, h1⟩ ⟨_, h2⟩; rw [← hi1eq] at h2; simp [flipPair, h1] at h2)
        · have hi1eq : (⟨i.1 + 1, hi⟩ : Fin r) = ⟨r - 2, by omega⟩ := Fin.ext hi3
          exact spin_flip_comm_none (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
            (by rintro ⟨h1, _⟩ ⟨_, h2⟩; rw [hi1eq] at h2; simp [flipPair, h1] at h2)
            (by rintro ⟨_, h1⟩ ⟨h2, _⟩; rw [← hi1eq] at h2; simp [flipPair, h1] at h2)
    · by_cases hdisj : j.1 + 1 < r - 2
      · exact spin_flip_comm_aux (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
          (hfin (by dsimp; omega)) (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
          (hfin (by dsimp; omega)) true true false true p
      · have hj_cases : j.1 = r - 2 ∨ j.1 + 1 = r - 2 := by omega
        rcases hj_cases with hj2 | hj3
        · have hj1eq : (⟨j.1 + 1, hj⟩ : Fin r) = ⟨r - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          exact spin_flip_comm_none (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
            (by rintro ⟨_, h1⟩ ⟨_, h2⟩; rw [← hj1eq] at h2; simp [flipPair, h1] at h2)
            (by rintro ⟨_, h1⟩ ⟨_, h2⟩; rw [hj1eq] at h2; simp [flipPair, h1] at h2)
        · have hj1eq : (⟨j.1 + 1, hj⟩ : Fin r) = ⟨r - 2, by omega⟩ := Fin.ext hj3
          exact spin_flip_comm_none (hfin (by dsimp; omega)) (hfin (by dsimp; omega))
            (by rintro ⟨_, h1⟩ ⟨h2, _⟩; rw [← hj1eq] at h2; simp [flipPair, h1] at h2)
            (by rintro ⟨h1, _⟩ ⟨_, h2⟩; rw [hj1eq] at h2; simp [flipPair, h1] at h2)
    · omega
  pMax := spinPMax r hr parity
  pMin := spinPMin r hr parity
  ht_le_max p := by
    simp only [soEvenInner4_eq, spinWt, soEvenFourRho_val, spinPMax]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases ha : a.1 = r - 1
    · have h0 : (r : ℤ) - 1 - (a.1 : ℤ) = 0 := by omega
      simp [h0]
    · simp only [ha, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul]
      cases p.1 a <;> simp
  ht_ge_min p := by
    simp only [soEvenInner4_eq, spinWt, soEvenFourRho_val, spinPMin]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases ha : a.1 = r - 1
    · have h0 : (r : ℤ) - 1 - (a.1 : ℤ) = 0 := by omega
      simp [h0]
    · simp only [ha, ↓reduceIte, neg_mul, one_mul]
      cases p.1 a <;> simp
  unique_hw p hp := by
    let S : Finset (Fin r) := Finset.univ.filter fun a ↦ a.1 < r - 1 ∧ p.1 a = true
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hlt : ∀ a : Fin r, a.1 < r - 1 → p.1 a = false := fun a ha ↦ by
        by_contra hne
        have ht : p.1 a = true := Bool.eq_true_of_not_eq_false hne
        have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, ht⟩
        rw [h] at hmem; exact Finset.notMem_empty a hmem
      have hlast : p.1 ⟨r - 1, by omega⟩ = parity := by
        cases hlastv : p.1 ⟨r - 1, by omega⟩ with
        | false =>
          have hfilt : (Finset.univ.filter fun a : Fin r ↦ p.1 a) = ∅ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, Bool.not_eq_true]
            by_cases ha : a.1 < r - 1
            · exact hlt a ha
            · have : a = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this]; exact hlastv
          have hp2 := p.2; rw [hfilt] at hp2; simp at hp2; exact hp2.symm
        | true =>
          have hfilt : (Finset.univ.filter fun a : Fin r ↦ p.1 a) = {⟨r - 1, by omega⟩} := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            constructor
            · intro hpa; by_contra hne; have := hlt a (by omega); simp [this] at hpa
            · intro ha; have : a = ⟨r - 1, by omega⟩ := Fin.ext ha; rw [this]; exact hlastv
          have hp2 := p.2; rw [hfilt] at hp2; simp at hp2; exact hp2.symm
      apply hp; apply Subtype.ext; funext a
      simp only [spinPMax]
      by_cases ha : a.1 = r - 1
      · have : a = ⟨r - 1, by omega⟩ := Fin.ext ha
        rw [this, hlast]; simp
      · simp [hlt a (by omega), ha]
    obtain ⟨a, haS, hamax⟩ := S.exists_max_image (fun x : Fin r ↦ x.1) hSne
    rcases Finset.mem_filter.mp haS with ⟨_, halt, hpa⟩
    have ha1 : a.1 + 1 < r := by omega
    cases hnext : p.1 ⟨a.1 + 1, ha1⟩ with
    | false =>
      refine ⟨a, ?_⟩
      simp [spinEStep, ha1, hpa, hnext]
    | true =>
      have har2 : a.1 = r - 2 := by
        by_contra hne
        have hlt1 : a.1 + 1 < r - 1 := by omega
        have hmem : (⟨a.1 + 1, ha1⟩ : Fin r) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hnext⟩
        have hle := hamax _ hmem
        dsimp at hle; omega
      refine ⟨⟨r - 1, by omega⟩, ?_⟩
      have haeq : a = ⟨r - 2, by omega⟩ := Fin.ext har2
      have ha1eq : (⟨a.1 + 1, ha1⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [haeq] at hpa; rw [ha1eq] at hnext
      simp [spinEStep, show ¬ (r - 1 + 1 < r) by omega, hpa, hnext]
  unique_lw p hp := by
    let S : Finset (Fin r) := Finset.univ.filter fun a ↦ a.1 < r - 1 ∧ p.1 a = false
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hlt : ∀ a : Fin r, a.1 < r - 1 → p.1 a = true := fun a ha ↦ by
        by_contra hne
        have hf : p.1 a = false := Bool.eq_false_iff.mpr hne
        have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, hf⟩
        rw [h] at hmem; exact Finset.notMem_empty a hmem
      have hlast : p.1 ⟨r - 1, by omega⟩ = (parity == decide (r % 2 = 1)) := by
        let last : Fin r := ⟨r - 1, by omega⟩
        cases hlastv : p.1 last with
        | true =>
          have hall : (Finset.univ.filter fun a : Fin r ↦ p.1 a) = Finset.univ := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases ha : a.1 < r - 1
            · simp [hlt a ha]
            · have : a = last := Fin.ext (by dsimp [last]; omega)
              rw [this]; simp [hlastv]
          have hp2 := p.2; rw [hall, Finset.card_univ, Fintype.card_fin] at hp2
          cases parity <;> simp_all
        | false =>
          have hfilt : (Finset.univ.filter fun a : Fin r ↦ p.1 a) = Finset.univ.erase last := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases ha : a.1 < r - 1
            · have hne : a ≠ last := fun h ↦ by subst h; dsimp [last] at ha; omega
              simp [hlt a ha, hne]
            · have : a = last := Fin.ext (by dsimp [last]; omega)
              rw [this]; simp [hlastv]
          have hp2 := p.2
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ,
            Fintype.card_fin] at hp2
          cases parity <;> simp_all <;> omega
      apply hp; apply Subtype.ext; funext a
      simp only [spinPMin]
      by_cases ha : a.1 = r - 1
      · have : a = ⟨r - 1, by omega⟩ := Fin.ext ha
        rw [this, hlast]; simp
      · simp [hlt a (by omega), ha]
    obtain ⟨a, haS, hamax⟩ := S.exists_max_image (fun x : Fin r ↦ x.1) hSne
    rcases Finset.mem_filter.mp haS with ⟨_, halt, hpa⟩
    have ha1 : a.1 + 1 < r := by omega
    cases hnext : p.1 ⟨a.1 + 1, ha1⟩ with
    | true =>
      refine ⟨a, ?_⟩
      simp [spinFStep, ha1, hpa, hnext]
    | false =>
      have har2 : a.1 = r - 2 := by
        by_contra hne
        have hlt1 : a.1 + 1 < r - 1 := by omega
        have hmem : (⟨a.1 + 1, ha1⟩ : Fin r) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hnext⟩
        have hle := hamax _ hmem
        dsimp at hle; omega
      refine ⟨⟨r - 1, by omega⟩, ?_⟩
      have haeq : a = ⟨r - 2, by omega⟩ := Fin.ext har2
      have ha1eq : (⟨a.1 + 1, ha1⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [haeq] at hpa; rw [ha1eq] at hnext
      simp [spinFStep, show ¬ (r - 1 + 1 < r) by omega, hpa, hnext]
  casimir_min_eq_max := by
    simp only [soEvenInner4_eq, AddSubgroup.coe_neg, AddSubgroup.coe_add, Pi.neg_apply,
      Pi.add_apply, spinWt, spinPMin, spinPMax, soEvenFourRho_val]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.1 = r - 1
    · have h0 : (r : ℤ) - 1 - (a.1 : ℤ) = 0 := by omega
      rw [h0]
      simp only [ha, ↓reduceIte, decide_true, Bool.and_true, mul_zero, add_zero]
      cases parity <;> cases decide (r % 2 = 1) <;> simp
    · simp [ha]

/-- The positive half-spin representation $S_+$ of $\mathfrak{so}_{2r}$ ($r \ge 2$). -/
abbrev spinPosRep (r : ℕ) (hr : 2 ≤ r) : MinusculeRep r := spinRep r hr false

/-- The negative half-spin representation $S_-$ of $\mathfrak{so}_{2r}$ ($r \ge 2$). -/
abbrev spinNegRep (r : ℕ) (hr : 2 ≤ r) : MinusculeRep r := spinRep r hr true

/-- Vector ribbon module $V$ in `RibbonSoEvenMod r hr t ht`. -/
noncomputable abbrev vecMod (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    RibbonSoEvenMod r hr t ht :=
  (vecRep r hr).toRibbonSoEvenMod hr t ht

/-- Positive half-spin ribbon module $S_+$ in `RibbonSoEvenMod r hr t ht`. -/
noncomputable abbrev spinPosMod (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    RibbonSoEvenMod r hr t ht :=
  (spinPosRep r hr).toRibbonSoEvenMod hr t ht

/-- Negative half-spin ribbon module $S_-$ in `RibbonSoEvenMod r hr t ht`. -/
noncomputable abbrev spinNegMod (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    RibbonSoEvenMod r hr t ht :=
  (spinNegRep r hr).toRibbonSoEvenMod hr t ht

end CategoryTheory
