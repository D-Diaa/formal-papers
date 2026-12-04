module

public import PaperLib.Combinatorics.MatroidHodge.DeletePullback

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Splitting Flats, Splitting Gysin Maps, and Orthogonality

Defines `SplittingFlat M i`, the left pullback `splitLeftPull`, the splitting Gysin map
`splitGysin`, and the splitting divisor algebra map `chowSplitDivisor`, establishing:
- diagonal self-pairing with sign `-1` (`chowDegFull_splitGysin_mul_splitGysin`),
- intertwining of multiplication by `chowDeletePullback` (`mul_splitGysin`),
- pairwise orthogonality of distinct splitting summands (`chowDegFull_splitGysin_mul_of_ne`),
- base × splitting orthogonality (`chowDegFull_deletePullback_mul_splitGysin`,
  `coloopHyperplane_mul_splitGysin`).
-/

@[expose] public section

open Set Finset GradedAlgebra
open scoped TensorProduct

namespace Matroid

/-! ### 3. Splitting Flats, Splitting Gysin Maps, Orthogonality, and Submodular Pullback -/

section SplittingSummands
variable {α : Type*}

private lemma chowGysinMap_mk_tmul_mk {M : Matroid α} [M.Finite] [M.Loopless]
    (G : M.ProperFlat)
    (p : MvPolynomial (M ↾ (G : Set α)).ProperFlat ℝ)
    (q : MvPolynomial (M ／ (G : Set α)).ProperFlat ℝ) :
    chowGysinMap G (Ideal.Quotient.mk _ p ⊗ₜ[ℝ] Ideal.Quotient.mk _ q) =
      gysinLeftPoly G p * gysinRightPoly G q * chowFlatClass ℝ M G := rfl

/-- A proper flat `F` of `M` that splits under deletion of `i ∈ M.E`: `i ∉ F`, `insert i F` is a
flat of `M`, and `insert i F ≠ M.E`. -/
@[ext]
structure SplittingFlat (M : Matroid α) (i : α) where
  /-- Underlying proper flat `F` of `M`. -/
  carrier : M.ProperFlat
  /-- `i` belongs to the ground set `M.E`. -/
  mem_ground : i ∈ M.E
  /-- `i` does not belong to `F`. -/
  notMem : i ∉ (carrier : Set α)
  /-- `insert i F` is a flat of `M`. -/
  isFlat_insert : M.IsFlat (insert i (carrier : Set α))
  /-- `insert i F` is strictly smaller than `M.E`. -/
  insert_ne_ground : insert i (carrier : Set α) ≠ M.E

instance instPartialOrderSplittingFlat (M : Matroid α) (i : α) :
    PartialOrder (SplittingFlat M i) :=
  PartialOrder.lift SplittingFlat.carrier fun _ _ h ↦ SplittingFlat.ext h

instance instFiniteSplittingFlat (M : Matroid α) [M.Finite] (i : α) :
    Finite (SplittingFlat M i) :=
  Finite.of_injective SplittingFlat.carrier fun _ _ h ↦ SplittingFlat.ext h

/-- The lifted proper flat `F' = insert i F` of `M` associated to `F : SplittingFlat M i`. -/
def SplittingFlat.lift {M : Matroid α} [M.Loopless] {i : α} (F : SplittingFlat M i) :
    M.ProperFlat where
  carrier := ⟨insert i (F.carrier : Set α), F.isFlat_insert⟩
  bot_lt := by
    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have h0 : insert i (F.carrier : Set α) = ∅ := by
      have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq.symm
      simpa [Flat.coe_bot, loops_eq_empty] using this
    exact (h0 ▸ (mem_insert i (F.carrier : Set α)) : i ∈ (∅ : Set α))
  lt_top := by
    refine lt_of_le_of_ne le_top fun hEq ↦ F.insert_ne_ground ?_
    have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq
    simpa [Flat.coe_top] using this

lemma SplittingFlat.coe_lift {M : Matroid α} [M.Loopless] {i : α} (F : SplittingFlat M i) :
    (F.lift : Set α) = insert i (F.carrier : Set α) := rfl

lemma SplittingFlat.carrier_lt_lift {M : Matroid α} [M.Loopless] {i : α} (F : SplittingFlat M i) :
    F.carrier < F.lift :=
  lt_of_le_of_ne (subset_insert i _) fun hEq ↦
    F.notMem (show i ∈ (F.carrier : Set α) by
      rw [show (F.carrier : Set α) = insert i (F.carrier : Set α) from congrArg _ hEq]
      exact mem_insert _ _)

private lemma coe_eq_rec_properFlat {M₁ M₂ : Matroid α} (h : M₁ = M₂) (K : M₁.ProperFlat) :
    ((h ▸ K : M₂.ProperFlat) : Set α) = (K : Set α) := by
  subst h; rfl

private lemma chowRingEquivOfEq_chowFlatClass_of_coe_eq {M₁ M₂ : Matroid α} [M₁.Finite]
    [M₂.Finite] (h : M₁ = M₂) (K₁ : M₁.ProperFlat)
    (K₂ : M₂.ProperFlat) (hK : (K₁ : Set α) = (K₂ : Set α)) :
    chowRingEquivOfEq h (chowFlatClass ℝ M₁ K₁) = chowFlatClass ℝ M₂ K₂ := by
  subst h
  simp only [chowRingEquivOfEq_rfl, SetLike.coe_injective hK]

/-- View `F : SplittingFlat M i` as a proper flat of `M ＼ {i}`. -/
def SplittingFlat.toDelete {M : Matroid α} [M.Loopless] {i : α} (F : SplittingFlat M i) :
    (M ＼ ({i} : Set α)).ProperFlat where
  carrier := ⟨(F.carrier : Set α), by
    have h : (M ＼ ({i} : Set α)).IsFlat ((F.carrier : Set α) \ {i}) :=
      deleteSingle_isFlat_sdiff M i F.carrier.carrier.isFlat
    have hEq : (F.carrier : Set α) \ {i} = (F.carrier : Set α) :=
      Set.sdiff_singleton_eq_self F.notMem
    rwa [hEq] at h⟩
  bot_lt := by
    obtain ⟨a, haF, _⟩ := F.carrier.exists_mem_sdiff_loops
    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have h0 : (F.carrier : Set α) = ∅ := by
      have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq.symm
      simpa [Flat.coe_bot, loops_eq_empty] using this
    exact (h0 ▸ haF : a ∈ (∅ : Set α))
  lt_top := by
    refine lt_of_le_of_ne le_top fun hEq ↦ F.insert_ne_ground ?_
    have htop : (F.carrier : Set α) = M.E \ {i} := by
      have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq
      simpa [Flat.coe_top, delete_ground] using this
    rw [htop]; ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ hx.elim (· ▸ F.mem_ground) And.left, fun hx ↦ by
      by_cases hxi : x = i
      · exact Or.inl hxi
      · exact Or.inr ⟨hx, hxi⟩⟩

@[simp]
lemma SplittingFlat.coe_toDelete {M : Matroid α} [M.Loopless] {i : α} (F : SplittingFlat M i) :
    (F.toDelete : Set α) = (F.carrier : Set α) := rfl

lemma SplittingFlat.rk_lift {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) :
    M.rk (F.lift : Set α) = M.rk (F.carrier : Set α) + 1 := by
  have he : i ∈ M.E \ M.closure (F.carrier : Set α) := by
    refine ⟨F.mem_ground, ?_⟩
    change i ∉ M.closure F.carrier.carrier.carrier
    rw [F.carrier.carrier.isFlat.closure]
    exact F.notMem
  have heRk : M.eRk (F.lift : Set α) = M.eRk (F.carrier : Set α) + 1 :=
    M.eRk_insert_eq_add_one he
  rwa [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _),
    ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at heRk

lemma SplittingFlat.isColoop_restrict {M : Matroid α} [M.Loopless] {i : α}
    (F : SplittingFlat M i) : (M ↾ (F.lift : Set α)).IsColoop i := by
  have hiE : i ∈ (M ↾ (F.lift : Set α)).E := by
    rw [restrict_ground_eq, SplittingFlat.coe_lift]; exact mem_insert _ _
  rw [isColoop_iff_notMem_closure_compl hiE, restrict_ground_eq, SplittingFlat.coe_lift]
  have hsdiff : insert i (F.carrier : Set α) \ {i} = (F.carrier : Set α) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim (fun h ↦ absurd h hne) id,
      fun hx ↦ ⟨Or.inr hx, fun h ↦ F.notMem (h ▸ hx)⟩⟩
  rw [hsdiff, restrict_closure_eq M (subset_insert i _) F.lift.subset_ground]
  intro h
  have hcl : i ∈ M.closure F.carrier.carrier.carrier := h.1
  rw [F.carrier.carrier.isFlat.closure] at hcl
  exact F.notMem hcl

lemma SplittingFlat.restrict_delete_eq {M : Matroid α} [M.Loopless] {i : α}
    (F : SplittingFlat M i) :
    (M ↾ (F.lift : Set α)) ＼ ({i} : Set α) = M ↾ (F.carrier : Set α) := by
  rw [delete_eq_restrict, restrict_ground_eq, SplittingFlat.coe_lift]
  have hsdiff : insert i (F.carrier : Set α) \ {i} = (F.carrier : Set α) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim (fun h ↦ absurd h hne) id,
      fun hx ↦ ⟨Or.inr hx, fun h ↦ F.notMem (h ▸ hx)⟩⟩
  rw [hsdiff, restrict_restrict_eq M (subset_insert i _)]

lemma SplittingFlat.delete_restrict_eq {M : Matroid α} [M.Loopless] {i : α}
    (F : SplittingFlat M i) :
    (M ＼ ({i} : Set α)) ↾ (F.toDelete : Set α) = M ↾ (F.carrier : Set α) := by
  rw [SplittingFlat.coe_toDelete, delete_eq_restrict, restrict_restrict_eq M]
  exact fun x hx ↦ ⟨F.carrier.subset_ground hx, fun h ↦ F.notMem (h ▸ hx)⟩

lemma SplittingFlat.sdiff_nonempty {M : Matroid α} [M.Loopless] {i : α}
    (F : SplittingFlat M i) : ((M ↾ (F.lift : Set α)).E \ {i}).Nonempty := by
  obtain ⟨a, ha, _⟩ := F.carrier.exists_mem_sdiff_loops
  exact ⟨a, by rw [restrict_ground_eq, SplittingFlat.coe_lift]; exact mem_insert_of_mem i ha,
    fun h ↦ F.notMem (h ▸ ha)⟩

/-- Left pullback `ι_L : ChowRing ℝ (M ↾ F) →ₐ[ℝ] ChowRing ℝ (M ↾ insert i F)` obtained by
transporting `chowDeletePullback (M ↾ insert i F) i` along `(M ↾ insert i F) ＼ {i} = M ↾ F`. -/
noncomputable def splitLeftPull {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) :
    ChowRing ℝ (M ↾ (F.carrier : Set α)) →ₐ[ℝ] ChowRing ℝ (M ↾ (F.lift : Set α)) :=
  (chowDeletePullback (M ↾ (F.lift : Set α)) i).comp
    (chowRingEquivOfEq F.restrict_delete_eq.symm).toAlgHom

lemma splitLeftPull_mem_chowPiece {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) {k : ℕ} {x : ChowRing ℝ (M ↾ (F.carrier : Set α))}
    (hx : x ∈ chowPiece ℝ (M ↾ (F.carrier : Set α)) k) :
    splitLeftPull F x ∈ chowPiece ℝ (M ↾ (F.lift : Set α)) k :=
  chowDeletePullback_mem_chowPiece _ i (chowRingEquivOfEq_mem_chowPiece _ hx)

lemma chowDegFull_splitLeftPull {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) {dL' : ℕ} (hdL' : (M ↾ (F.lift : Set α)).rank = dL' + 1)
    (x : ChowRing ℝ (M ↾ (F.carrier : Set α))) :
    chowDegFull (M ↾ (F.lift : Set α)) hdL' (splitLeftPull F x) = 0 :=
  chowDegFull_chowDeletePullback_of_isColoop _ F.isColoop_restrict hdL'
    (by rw [restrictProperFlat_rank, F.rk_lift] at hdL'; have := F.carrier.one_le_rk; omega) _

lemma splitLeftPull_bergmanBeta {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) :
    splitLeftPull F (bergmanBetaClass ℝ (M ↾ (F.carrier : Set α))) =
      bergmanBetaClass ℝ (M ↾ (F.lift : Set α)) -
        chowFlatClass ℝ (M ↾ (F.lift : Set α)) (ProperFlat.restrictOfLt F.carrier_lt_lift) := by
  have h1 := chowDeletePullback_bergmanBeta_of_isColoop (M ↾ (F.lift : Set α))
    F.isColoop_restrict F.sdiff_nonempty
  have hH : coloopHyperplane F.isColoop_restrict F.sdiff_nonempty =
      ProperFlat.restrictOfLt F.carrier_lt_lift := by
    apply SetLike.coe_injective
    rw [coe_coloopHyperplane, restrict_ground_eq, ProperFlat.coe_restrictOfLt,
      SplittingFlat.coe_lift]
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim (fun h ↦ absurd h hne) id,
      fun hx ↦ ⟨Or.inr hx, fun h ↦ F.notMem (h ▸ hx)⟩⟩
  rw [splitLeftPull, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    chowRingEquivOfEq_bergmanBeta, h1, hH]

lemma chowDegFull_splitLeftPull_mul_carrier {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) {dL : ℕ} (hdL : (M ↾ (F.carrier : Set α)).rank = dL + 1)
    (hdL' : (M ↾ (F.lift : Set α)).rank = (dL + 1) + 1)
    (x : ChowRing ℝ (M ↾ (F.carrier : Set α))) :
    chowDegFull (M ↾ (F.lift : Set α)) hdL'
        (splitLeftPull F x *
          chowFlatClass ℝ (M ↾ (F.lift : Set α)) (ProperFlat.restrictOfLt F.carrier_lt_lift)) =
      chowDegFull (M ↾ (F.carrier : Set α)) hdL x := by
  have hH : coloopHyperplane F.isColoop_restrict F.sdiff_nonempty =
      ProperFlat.restrictOfLt F.carrier_lt_lift := by
    apply SetLike.coe_injective
    rw [coe_coloopHyperplane, restrict_ground_eq, ProperFlat.coe_restrictOfLt,
      SplittingFlat.coe_lift]
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim (fun h ↦ absurd h hne) id,
      fun hx ↦ ⟨Or.inr hx, fun h ↦ F.notMem (h ▸ hx)⟩⟩
  have hdL_del : ((M ↾ (F.lift : Set α)) ＼ ({i} : Set α)).rank = dL + 1 := by
    rw [F.restrict_delete_eq, hdL]
  let y := chowRingEquivOfEq F.restrict_delete_eq.symm x
  have hcol := chowDegFull_chowColoopLift (M ↾ (F.lift : Set α))
    F.isColoop_restrict F.sdiff_nonempty hdL' hdL_del ⟨0, y⟩
  simp only [chowColoopLift_apply, map_zero, zero_add, hH] at hcol
  rw [splitLeftPull, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hcol,
    chowDegFull_chowRingEquivOfEq F.restrict_delete_eq.symm hdL hdL_del x]

/-- **Splitting Gysin Map**: `splitGysin F : ChowRing ℝ (M ↾ F) ⊗[ℝ] ChowRing ℝ (M ／ F') →ₗ[ℝ]
ChowRing ℝ M` defined by composing `chowGysinMap F.lift` with `splitLeftPull F ⊗ id`. -/
noncomputable def splitGysin {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) :
    (ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))) →ₗ[ℝ]
      ChowRing ℝ M :=
  (chowGysinMap F.lift).comp (TensorProduct.map (splitLeftPull F).toLinearMap LinearMap.id)

@[simp]
lemma splitGysin_tmul {M : Matroid α} [M.Finite] [M.Loopless] {i : α} (F : SplittingFlat M i)
    (a : ChowRing ℝ (M ↾ (F.carrier : Set α))) (b : ChowRing ℝ (M ／ (F.lift : Set α))) :
    splitGysin F (a ⊗ₜ[ℝ] b) = chowGysinMap F.lift (splitLeftPull F a ⊗ₜ[ℝ] b) := rfl

lemma splitGysin_mem_chowPiece {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) {k : ℕ}
    {z : ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))}
    (hz : z ∈ tensorPiece (chowPiece ℝ (M ↾ (F.carrier : Set α)))
      (chowPiece ℝ (M ／ (F.lift : Set α))) k) :
    splitGysin F z ∈ chowPiece ℝ M (k + 1) := by
  refine Submodule.span_induction (p := fun w _ ↦ splitGysin F w ∈ chowPiece ℝ M (k + 1))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hz
  rintro _ ⟨i₁, i₂, rfl, a, ha, b, hb, rfl⟩
  rw [splitGysin_tmul]
  exact chowGysinMap_mem_chowPiece F.lift
    (tmul_mem_tensorPiece_of_eq rfl (splitLeftPull_mem_chowPiece F ha) hb)

lemma gysinLeftPoly_C {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat) (r : ℝ) :
    gysinLeftPoly G (MvPolynomial.C r) = algebraMap ℝ (ChowRing ℝ M) r :=
  MvPolynomial.aeval_C _ r

@[simp]
lemma gysinLeftPoly_X {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat)
    (K : (M ↾ (G : Set α)).ProperFlat) :
    gysinLeftPoly G (MvPolynomial.X K) = chowFlatClass ℝ M (G.restrictEmb K) :=
  MvPolynomial.aeval_X _ K

lemma gysinRightPoly_C {M : Matroid α} [M.Finite] (G : M.ProperFlat) (r : ℝ) :
    gysinRightPoly G (MvPolynomial.C r) = algebraMap ℝ (ChowRing ℝ M) r :=
  MvPolynomial.aeval_C _ r

@[simp]
lemma gysinRightPoly_X {M : Matroid α} [M.Finite] (G : M.ProperFlat)
    (K : (M ／ (G : Set α)).ProperFlat) :
    gysinRightPoly G (MvPolynomial.X K) = chowFlatClass ℝ M (G.contractEmb K) :=
  MvPolynomial.aeval_X _ K

/-- Explicit formula
`chowDivisorMap G (chowGysinMap G z) = -(β_{M ↾ G} ⊗ 1 + 1 ⊗ α_{M ／ G}) * z`. -/
lemma chowDivisorMap_chowGysinMap {M : Matroid α} [M.Finite] [M.Loopless] (G : M.ProperFlat)
    (z : ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α))) :
    chowDivisorMap G (chowGysinMap G z) =
      -(bergmanBetaClass ℝ (M ↾ (G : Set α)) ⊗ₜ[ℝ] 1 +
          1 ⊗ₜ[ℝ] bergmanAlphaClass ℝ (M ／ (G : Set α))) * z := by
  have hL : ∀ p : MvPolynomial (M ↾ (G : Set α)).ProperFlat ℝ,
      chowDivisorMap G (gysinLeftPoly G p) = Ideal.Quotient.mk _ p ⊗ₜ[ℝ] 1 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [gysinLeftPoly_C, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
      rfl
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, TensorProduct.add_tmul, h₁, h₂]
    | mul_X p K hp =>
      rw [map_mul, map_mul, map_mul, hp]
      simp only [gysinLeftPoly_X,
        chowDivisorMap_chowFlatClass_of_lt (G.restrictEmb_lt K),
        ProperFlat.restrictOfLt_restrictEmb, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rfl
  have hR : ∀ q : MvPolynomial (M ／ (G : Set α)).ProperFlat ℝ,
      chowDivisorMap G (gysinRightPoly G q) = 1 ⊗ₜ[ℝ] Ideal.Quotient.mk _ q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      rw [gysinRightPoly_C, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      rfl
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, h₁, h₂]
    | mul_X q K hq =>
      rw [map_mul, map_mul, map_mul, hq]
      simp only [gysinRightPoly_X,
        chowDivisorMap_chowFlatClass_of_gt (G.lt_contractEmb K),
        ProperFlat.contractOfGt_contractEmb, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rfl
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, mul_add, h₁, h₂]
  | tmul a b =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [chowGysinMap_mk_tmul_mk, map_mul, map_mul, hL p, hR q, chowDivisorMap_chowFlatClass_self,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    ring

/-- **Diagonal Self-Pairing on Splitting Summands**: `deg_M (splitGysin F z₁ * splitGysin F z₂) =
-(deg_{M ↾ F} ⊗ deg_{M ／ F'})(z₁ * z₂)`. -/
theorem chowDegFull_splitGysin_mul_splitGysin {M : Matroid α} [M.Finite] [M.Loopless]
    {i : α} {d : ℕ} (hd : M.rank = d + 1) (F : SplittingFlat M i)
    (z₁ z₂ : ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))) :
    chowDegFull M hd (splitGysin F z₁ * splitGysin F z₂) =
      -tensorMulLinear
        (chowDegFull (M ↾ (F.carrier : Set α)) (d := M.rk (F.carrier : Set α) - 1)
          (by rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega))
        (chowDegFull (M ／ (F.lift : Set α)) (d := M.rank - M.rk (F.lift : Set α) - 1)
          (by rw [contractProperFlat_rank]; have := F.lift.rk_lt_rank; omega))
        (z₁ * z₂) := by
  let ιL : ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)) →ₐ[ℝ]
      ChowRing ℝ (M ↾ (F.lift : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)) :=
    Algebra.TensorProduct.map (splitLeftPull F) (AlgHom.id ℝ _)
  have hsg : ∀ w, splitGysin F w = chowGysinMap F.lift (ιL w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | tmul a b => rfl
  rw [hsg z₁, hsg z₂, mul_chowGysinMap, chowDivisorMap_chowGysinMap, mul_assoc, ← map_mul ιL,
    chowDegFull_chowGysinMap M hd F.lift]
  have hdL : (M ↾ (F.carrier : Set α)).rank = (M.rk (F.carrier : Set α) - 1) + 1 := by
    rw [restrictProperFlat_rank]; have := F.carrier.one_le_rk; omega
  have hdL' : (M ↾ (F.lift : Set α)).rank = ((M.rk (F.carrier : Set α) - 1) + 1) + 1 := by
    rw [restrictProperFlat_rank, F.rk_lift]; have := F.carrier.one_le_rk; omega
  have hdL'_eq : M.rk (F.lift : Set α) - 1 = (M.rk (F.carrier : Set α) - 1) + 1 := by
    rw [F.rk_lift]; have := F.carrier.one_le_rk; omega
  have hdeg_cast : ∀ (d₁ d₂ : ℕ) (h₁ : (M ↾ (F.lift : Set α)).rank = d₁ + 1)
      (h₂ : (M ↾ (F.lift : Set α)).rank = d₂ + 1) (w), d₁ = d₂ →
      chowDegFull (M ↾ (F.lift : Set α)) h₁ w = chowDegFull (M ↾ (F.lift : Set α)) h₂ w := by
    rintro d₁ _ h₁ h₂ w rfl; rfl
  have hβ : bergmanBetaClass ℝ (M ↾ (F.lift : Set α)) =
      splitLeftPull F (bergmanBetaClass ℝ (M ↾ (F.carrier : Set α))) +
        chowFlatClass ℝ (M ↾ (F.lift : Set α)) (ProperFlat.restrictOfLt F.carrier_lt_lift) := by
    rw [splitLeftPull_bergmanBeta]; ring
  induction (z₁ * z₂) using TensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add ιL, mul_add, map_add, h₁, h₂, map_add, neg_add]
  | tmul a b =>
    rw [show ιL (a ⊗ₜ[ℝ] b) = splitLeftPull F a ⊗ₜ[ℝ] b from rfl, tensorMulLinear_tmul,
      neg_mul, map_neg, add_mul, map_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, tensorMulLinear_tmul,
      tensorMulLinear_tmul, chowDegFull_splitLeftPull F _ a, zero_mul, add_zero, hβ, add_mul,
      map_add, ← map_mul (splitLeftPull F), chowDegFull_splitLeftPull F _ _, zero_add,
      mul_comm (chowFlatClass ℝ (M ↾ (F.lift : Set α)) _)]
    have hdeg_eq : chowDegFull (M ↾ (F.lift : Set α))
          (d := M.rk (F.lift : Set α) - 1)
          (by rw [restrictProperFlat_rank]; have := F.lift.one_le_rk; omega)
          (splitLeftPull F a *
            chowFlatClass ℝ (M ↾ (F.lift : Set α)) (ProperFlat.restrictOfLt F.carrier_lt_lift)) =
        chowDegFull (M ↾ (F.carrier : Set α)) hdL a :=
      (hdeg_cast _ _ _ hdL' _ hdL'_eq).trans (chowDegFull_splitLeftPull_mul_carrier F hdL hdL' a)
    rw [hdeg_eq]

/-- Generator map for `chowSplitDivisor`. -/
noncomputable def chowSplitDivisorGen {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) (G : (M ＼ ({i} : Set α)).ProperFlat) :
    ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)) := by
  classical
  exact if hlt : G < F.toDelete then
    let G_M : M.ProperFlat :=
      { carrier := ⟨(G : Set α), by
          have h1 : (M ↾ (F.carrier : Set α)).IsFlat (G : Set α) := by
            rw [← F.delete_restrict_eq, ← ProperFlat.coe_carrier, restrictFlat_isFlat_iff]
            exact ⟨hlt.le, G.carrier.isFlat⟩
          exact ((restrictFlat_isFlat_iff M F.carrier.carrier).mp h1).2⟩
        bot_lt := by
          obtain ⟨a, ha, _⟩ := G.exists_mem_sdiff_loops
          refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
          have h0 : (G : Set α) = ∅ := by
            have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq.symm
            simpa [Flat.coe_bot, loops_eq_empty] using this
          exact (h0 ▸ ha : a ∈ (∅ : Set α))
        lt_top := lt_of_lt_of_le (show (⟨(G : Set α), _⟩ : M.Flat) < F.carrier.carrier from hlt)
          F.carrier.lt_top.le }
    chowFlatClass ℝ (M ↾ (F.carrier : Set α))
      (ProperFlat.restrictOfLt (G := F.carrier) (F := G_M) (show G_M < F.carrier from hlt)) ⊗ₜ[ℝ] 1
  else if G = F.toDelete then
    -(bergmanBetaClass ℝ (M ↾ (F.carrier : Set α)) ⊗ₜ[ℝ] 1 +
      1 ⊗ₜ[ℝ] bergmanAlphaClass ℝ (M ／ (F.lift : Set α)))
  else if hgt : F.toDelete < G ∧ M.IsFlat (insert i (G : Set α)) then
    1 ⊗ₜ[ℝ] chowFlatClass ℝ (M ／ (F.lift : Set α))
      { carrier := ⟨(G : Set α) \ (F.carrier : Set α), by
          rw [← ProperFlat.coe_carrier, contractFlat_isFlat_iff]
          have hGsub : (G : Set α) ⊆ M.E \ {i} := by
            simpa [delete_ground] using G.subset_ground
          refine ⟨fun x ⟨hxG, hxF⟩ ↦ ⟨(hGsub hxG).1, fun hx ↦ hx.elim (hGsub hxG).2 hxF⟩, ?_⟩
          have hunion : ((G : Set α) \ (F.carrier : Set α)) ∪ insert i (F.carrier : Set α) =
              insert i (G : Set α) := by
            ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff]
            have hFG : (F.carrier : Set α) ⊆ (G : Set α) := hgt.1.le
            tauto
          simpa [SplittingFlat.coe_lift, hunion] using hgt.2⟩
        bot_lt := by
          obtain ⟨x, hxG, hxF⟩ := exists_of_ssubset hgt.1
          refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
          have h0 : (G : Set α) \ (F.carrier : Set α) = ∅ := by
            have h1 := congrArg (fun K : (M ／ (F.lift : Set α)).Flat ↦ (K : Set α)) hEq.symm
            change (G : Set α) \ (F.carrier : Set α) =
              ((⊥ : (M ／ (F.lift : Set α)).Flat) : Set α) at h1
            rwa [Flat.coe_bot, loops_eq_empty] at h1
          exact (h0 ▸ (show x ∈ (G : Set α) \ (F.carrier : Set α) from ⟨hxG, hxF⟩) :
            x ∈ (∅ : Set α))
        lt_top := by
          obtain ⟨b, hbE', hbG⟩ := exists_of_ssubset G.lt_top
          rw [Flat.coe_top, delete_ground] at hbE'
          refine lt_of_le_of_ne le_top fun hEq ↦ ?_
          have htop : (G : Set α) \ (F.carrier : Set α) =
              M.E \ insert i (F.carrier : Set α) := by
            have h1 := congrArg (fun K : (M ／ (F.lift : Set α)).Flat ↦ (K : Set α)) hEq
            change (G : Set α) \ (F.carrier : Set α) =
              ((⊤ : (M ／ (F.lift : Set α)).Flat) : Set α) at h1
            rwa [Flat.coe_top, contract_ground, SplittingFlat.coe_lift] at h1
          have hbF : b ∉ (F.carrier : Set α) := fun h ↦ hbG (hgt.1.le h)
          have hbIn : b ∈ (G : Set α) \ (F.carrier : Set α) :=
            htop.symm ▸ ⟨hbE'.1, fun h ↦ h.elim hbE'.2 hbF⟩
          exact hbG hbIn.1 }
  else 0

/-- Splitting divisor homomorphism `chowSplitDivisor F : ChowRing ℝ (M ＼ {i}) →ₐ[ℝ]
ChowRing ℝ (M ↾ F) ⊗[ℝ] ChowRing ℝ (M ／ insert i F)`. -/
noncomputable def chowSplitDivisor {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) :
    ChowRing ℝ (M ＼ ({i} : Set α)) →ₐ[ℝ]
      ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)) :=
  Ideal.Quotient.liftₐ (chowIdeal ℝ (M ＼ ({i} : Set α)))
    (MvPolynomial.aeval (R := ℝ) (chowSplitDivisorGen F)) fun p hp ↦ by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ＼ ({i} : Set α)).ProperFlat
  let _ := Fintype.ofFinite (M ↾ (F.carrier : Set α)).ProperFlat
  let _ := Fintype.ofFinite (M ／ (F.lift : Set α)).ProperFlat
  let img := chowSplitDivisorGen F
  let φ := MvPolynomial.aeval (R := ℝ) img
  change φ p = 0
  rw [chowIdeal_def, Submodule.mem_sup] at hp
  obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hp
  rw [map_add]
  have h1 : φ p₁ = 0 := by
    refine Submodule.span_induction (p := fun q _ ↦ φ q = 0) ?_ (map_zero φ)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp₁
    rintro _ ⟨G₁, G₂, hinc, rfl⟩
    simp only [φ, map_mul, MvPolynomial.aeval_X]
    dsimp only [img, chowSplitDivisorGen]
    split_ifs with h1lt h2lt h2eq h2gt h1eq h2lt' h2eq' h2gt' h1gt h2lt'' h2eq'' h2gt''
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        chowFlatClass_mul_eq_zero_of_areIncomparableFlats (M := M ↾ (F.carrier : Set α)) ℝ
          ⟨fun h ↦ hinc.1 h, fun h ↦ hinc.2 h⟩,
        TensorProduct.zero_tmul]
    · exact absurd (h2eq ▸ h1lt.le) hinc.1
    · exact absurd (h1lt.le.trans h2gt.1.le) hinc.1
    · exact mul_zero _
    · exact absurd (h1eq ▸ h2lt'.le) hinc.2
    · exact absurd (by rw [h1eq, h2eq']) hinc.1
    · exact absurd (h1eq ▸ h2gt'.1.le) hinc.1
    · exact mul_zero _
    · exact absurd (h2lt''.le.trans h1gt.1.le) hinc.2
    · exact absurd (h2eq'' ▸ h1gt.1.le) hinc.2
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ
          ⟨fun hle ↦ hinc.1 fun x hx ↦ by
            by_cases hxF : x ∈ (F.carrier : Set α)
            · exact h2gt''.1.le hxF
            · exact (hle ⟨hx, hxF⟩).1,
           fun hle ↦ hinc.2 fun x hx ↦ by
            by_cases hxF : x ∈ (F.carrier : Set α)
            · exact h1gt.1.le hxF
            · exact (hle ⟨hx, hxF⟩).1⟩,
        TensorProduct.tmul_zero]
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
    · exact zero_mul _
    · exact zero_mul _
  have h2 : φ p₂ = 0 := by
    have hinc_eval : ∀ e ∈ (M ＼ ({i} : Set α)).E \ (M ＼ ({i} : Set α)).loops,
        φ (chowIncidenceForm ℝ (M ＼ ({i} : Set α)) e) =
          1 ⊗ₜ[ℝ] bergmanBetaClass ℝ (M ／ (F.lift : Set α)) := by
      intro e he
      have heE' : e ∈ M.E \ {i} := by simpa [delete_ground] using he.1
      rw [chowIncidenceForm_eq_sum, map_sum]
      simp only [φ, MvPolynomial.aeval_X]
      by_cases heF : e ∈ (F.carrier : Set α)
      · have he1 : e ∈ (M ↾ (F.carrier : Set α)).E \ (M ↾ (F.carrier : Set α)).loops :=
          mem_sdiff_loops_of_loopless (by simpa [restrict_ground_eq] using heF)
        have hsplit : ∑ G ∈ Finset.univ.filter
              (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦ e ∈ (G.carrier : Set α)), img G =
            (∑ G ∈ Finset.univ.filter (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦
              e ∈ (G : Set α) ∧ G < F.toDelete), img G) +
            img F.toDelete +
            (∑ G ∈ Finset.univ.filter (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦
              F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))), img G) := by
          have hFsum : img F.toDelete = ∑ G : (M ＼ ({i} : Set α)).ProperFlat,
              if G = F.toDelete then img G else 0 := by simp
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, hFsum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          simp only [ProperFlat.coe_carrier]
          by_cases hlt : G < F.toDelete
          · by_cases heG : e ∈ (G : Set α) <;> simp [hlt, hlt.ne, not_lt_of_gt hlt, heG]
          · by_cases hEq : G = F.toDelete
            · subst hEq; simp [heF]
            · by_cases hgt : F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))
              · have heG : e ∈ (G : Set α) := hgt.1.le heF
                simp [hlt, hEq, hgt, heG]
              · by_cases heG : e ∈ (G : Set α)
                · simp [hlt, hEq, hgt, heG, img, chowSplitDivisorGen]
                · simp [hlt, hEq, hgt, heG]
        have hLsum : ∑ G ∈ Finset.univ.filter (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦
              e ∈ (G : Set α) ∧ G < F.toDelete), img G =
            bergmanBetaClass ℝ (M ↾ (F.carrier : Set α)) ⊗ₜ[ℝ] 1 := by
          rw [← chowBetaClass_eq_bergmanBetaClass ℝ he1, chowBetaClass_def,
            chowIncidenceForm_eq_sum, map_sum, TensorProduct.sum_tmul]
          simp_rw [← chowFlatClass_def]
          refine Finset.sum_bij (fun G hG ↦ ProperFlat.restrictOfLt (G := F.carrier)
              (F := ⟨⟨(G : Set α), ((restrictFlat_isFlat_iff M F.carrier.carrier).mp
                (by rw [ProperFlat.coe_carrier, ← F.delete_restrict_eq, ← ProperFlat.coe_carrier,
                      restrictFlat_isFlat_iff]
                    exact ⟨(Finset.mem_filter.mp hG).2.2.le, G.carrier.isFlat⟩)).2⟩,
                by obtain ⟨a, ha, _⟩ := G.exists_mem_sdiff_loops
                   refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
                   have h0 : (G : Set α) = ∅ := by
                     have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq.symm
                     simpa [Flat.coe_bot, loops_eq_empty] using this
                   exact (h0 ▸ ha : a ∈ (∅ : Set α)),
                lt_of_lt_of_le (show (⟨(G : Set α), _⟩ : M.Flat) < F.carrier.carrier from
                  (Finset.mem_filter.mp hG).2.2) F.carrier.lt_top.le⟩)
              (Finset.mem_filter.mp hG).2.2)
            (fun G hG ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2.1⟩)
            (fun G₁ _ G₂ _ hEq ↦ SetLike.coe_injective
              (congrArg (fun K : (M ↾ (F.carrier : Set α)).ProperFlat ↦ (K : Set α)) hEq))
            (fun K hK ↦ by
              have hKsub : (K : Set α) ⊆ (F.carrier : Set α) := K.subset_ground
              have hK_M : M.IsFlat (K : Set α) :=
                ((restrictFlat_isFlat_iff M F.carrier.carrier).mp K.carrier.isFlat).2
              let G : (M ＼ ({i} : Set α)).ProperFlat :=
                { carrier := ⟨(K : Set α), by
                    have h : (M ＼ ({i} : Set α)).IsFlat ((K : Set α) \ {i}) :=
                      deleteSingle_isFlat_sdiff M i hK_M
                    have hEq : (K : Set α) \ {i} = (K : Set α) :=
                      Set.sdiff_singleton_eq_self fun hiK ↦ F.notMem (hKsub hiK)
                    rwa [hEq] at h⟩
                  bot_lt := by
                    obtain ⟨a, ha, _⟩ := K.exists_mem_sdiff_loops
                    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
                    have h0 : (K : Set α) = ∅ := by
                      have := congrArg (fun X : (M ＼ ({i} : Set α)).Flat ↦ (X : Set α)) hEq.symm
                      simpa [Flat.coe_bot, loops_eq_empty] using this
                    exact (h0 ▸ ha : a ∈ (∅ : Set α))
                  lt_top := lt_of_lt_of_le (show (⟨(K : Set α), _⟩ : (M ＼ ({i} : Set α)).Flat) <
                      F.toDelete.carrier from K.lt_top) F.toDelete.lt_top.le }
              refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hK).2,
                K.lt_top⟩, SetLike.coe_injective rfl⟩)
            (fun G hG ↦ by
              have hlt := (Finset.mem_filter.mp hG).2.2
              simp only [img, chowSplitDivisorGen, dite_eq_left hlt])
        have hFval : img F.toDelete =
            -(bergmanBetaClass ℝ (M ↾ (F.carrier : Set α)) ⊗ₜ[ℝ] 1 +
              1 ⊗ₜ[ℝ] bergmanAlphaClass ℝ (M ／ (F.lift : Set α))) := by
          simp [img, chowSplitDivisorGen]
        have hRsum : ∑ G ∈ Finset.univ.filter (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦
              F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))), img G =
            1 ⊗ₜ[ℝ] (bergmanBetaClass ℝ (M ／ (F.lift : Set α)) +
              bergmanAlphaClass ℝ (M ／ (F.lift : Set α))) := by
          obtain ⟨b₀, hb₀E, hb₀F'⟩ := exists_of_ssubset F.lift.lt_top
          have hb₀ : b₀ ∈ (M ／ (F.lift : Set α)).E \ (M ／ (F.lift : Set α)).loops :=
            mem_sdiff_loops_of_loopless (by simpa [contract_ground] using ⟨hb₀E, hb₀F'⟩)
          rw [bergmanBetaClass_add_bergmanAlphaClass ℝ ⟨b₀, hb₀⟩, TensorProduct.tmul_sum]
          refine Finset.sum_bij (fun G hG ↦ ⟨⟨(G : Set α) \ (F.carrier : Set α), by
              have hgt := (Finset.mem_filter.mp hG).2
              rw [← ProperFlat.coe_carrier, contractFlat_isFlat_iff]
              have hGsub : (G : Set α) ⊆ M.E \ {i} := by
                simpa [delete_ground] using G.subset_ground
              refine ⟨fun x ⟨hxG, hxF⟩ ↦ ⟨(hGsub hxG).1, fun hx ↦ hx.elim (hGsub hxG).2 hxF⟩, ?_⟩
              have hunion : ((G : Set α) \ (F.carrier : Set α)) ∪ insert i (F.carrier : Set α) =
                  insert i (G : Set α) := by
                ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff]
                have hFG : (F.carrier : Set α) ⊆ (G : Set α) := hgt.1.le
                tauto
              simpa [SplittingFlat.coe_lift, hunion] using hgt.2⟩,
              by obtain ⟨x, hxG, hxF⟩ := exists_of_ssubset (Finset.mem_filter.mp hG).2.1
                 refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
                 have h0 : (G : Set α) \ (F.carrier : Set α) = ∅ := by
                   have h1 := congrArg (fun K : (M ／ (F.lift : Set α)).Flat ↦ (K : Set α)) hEq.symm
                   change (G : Set α) \ (F.carrier : Set α) =
                     ((⊥ : (M ／ (F.lift : Set α)).Flat) : Set α) at h1
                   rwa [Flat.coe_bot, loops_eq_empty] at h1
                 exact (h0 ▸ (show x ∈ (G : Set α) \ (F.carrier : Set α) from ⟨hxG, hxF⟩) :
                   x ∈ (∅ : Set α)),
              by obtain ⟨b, hbE', hbG⟩ := exists_of_ssubset G.lt_top
                 rw [Flat.coe_top, delete_ground] at hbE'
                 refine lt_of_le_of_ne le_top fun hEq ↦ ?_
                 have htop : (G : Set α) \ (F.carrier : Set α) =
                     M.E \ insert i (F.carrier : Set α) := by
                   have h1 := congrArg (fun K : (M ／ (F.lift : Set α)).Flat ↦ (K : Set α)) hEq
                   change (G : Set α) \ (F.carrier : Set α) =
                     ((⊤ : (M ／ (F.lift : Set α)).Flat) : Set α) at h1
                   rwa [Flat.coe_top, contract_ground, SplittingFlat.coe_lift] at h1
                 have hbF : b ∉ (F.carrier : Set α) :=
                   fun h ↦ hbG ((Finset.mem_filter.mp hG).2.1.le h)
                 exact hbG (htop.symm ▸ (show b ∈ M.E \ insert i (F.carrier : Set α) from
                   ⟨hbE'.1, fun h ↦ h.elim hbE'.2 hbF⟩)).1⟩)
            (fun _ _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _))
            (fun G₁ hG₁ G₂ hG₂ hEq ↦ by
              have h1 := (Finset.mem_filter.mp hG₁).2.1.le
              have h2 := (Finset.mem_filter.mp hG₂).2.1.le
              have hset : (G₁ : Set α) \ (F.carrier : Set α) =
                  (G₂ : Set α) \ (F.carrier : Set α) :=
                congrArg (fun K : (M ／ (F.lift : Set α)).ProperFlat ↦ (K : Set α)) hEq
              exact SetLike.coe_injective (by
                rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2,
                  SplittingFlat.coe_toDelete, hset]))
            (fun L _ ↦ by
              have hLsub : (L : Set α) ⊆ M.E \ insert i (F.carrier : Set α) := by
                simpa [contract_ground, SplittingFlat.coe_lift] using L.subset_ground
              have hLflat : M.IsFlat ((L : Set α) ∪ insert i (F.carrier : Set α)) :=
                ((contractFlat_isFlat_iff M F.lift.carrier).mp L.carrier.isFlat).2
              have hUF : ((L : Set α) ∪ insert i (F.carrier : Set α)) \ {i} =
                  (L : Set α) ∪ (F.carrier : Set α) := by
                ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
                  Set.mem_singleton_iff]
                refine ⟨fun ⟨hx, hne⟩ ↦
                    hx.elim Or.inl (fun h ↦ h.elim (fun h1 ↦ absurd h1 hne) Or.inr),
                  fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, fun h1 ↦ (hLsub h).2 (Or.inl h1)⟩)
                    (fun h ↦ ⟨Or.inr (Or.inr h), fun h1 ↦ F.notMem (h1 ▸ h)⟩)⟩
              have hins : insert i ((L : Set α) ∪ (F.carrier : Set α)) =
                  (L : Set α) ∪ insert i (F.carrier : Set α) := by
                ext x; simp only [Set.mem_insert_iff, Set.mem_union]; tauto
              let G : (M ＼ ({i} : Set α)).ProperFlat :=
                { carrier := ⟨(L : Set α) ∪ (F.carrier : Set α),
                    hUF ▸ deleteSingle_isFlat_sdiff M i hLflat⟩
                  bot_lt := by
                    obtain ⟨a, ha, _⟩ := F.carrier.exists_mem_sdiff_loops
                    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
                    have h0 : (L : Set α) ∪ (F.carrier : Set α) = ∅ := by
                      have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq.symm
                      simpa [Flat.coe_bot, loops_eq_empty] using this
                    exact (h0 ▸ Or.inr ha : a ∈ (∅ : Set α))
                  lt_top := by
                    obtain ⟨b, hbE', hbL⟩ := exists_of_ssubset L.lt_top
                    rw [Flat.coe_top, contract_ground, SplittingFlat.coe_lift] at hbE'
                    refine lt_of_le_of_ne le_top fun hEq ↦ ?_
                    have htop : (L : Set α) ∪ (F.carrier : Set α) = M.E \ {i} := by
                      have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq
                      simpa [Flat.coe_top, delete_ground] using this
                    have hbIn : b ∈ (L : Set α) ∪ (F.carrier : Set α) :=
                      htop.symm ▸ ⟨hbE'.1, fun h ↦ hbE'.2 (Or.inl h)⟩
                    exact hbIn.elim hbL (fun h ↦ hbE'.2 (Or.inr h)) }
              have hFG : F.toDelete < G := by
                obtain ⟨a, haL, _⟩ := L.exists_mem_sdiff_loops
                exact lt_of_le_of_ne subset_union_right fun hEq ↦
                  (hLsub haL).2 (Or.inr (show a ∈ (F.carrier : Set α) by
                    have h1 : (F.carrier : Set α) = (L : Set α) ∪ (F.carrier : Set α) :=
                      congrArg (fun K : (M ＼ ({i} : Set α)).ProperFlat ↦ (K : Set α)) hEq
                    exact h1.symm ▸ Or.inl haL))
              refine ⟨G, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hFG, by
                    change M.IsFlat (insert i ((L : Set α) ∪ (F.carrier : Set α)))
                    rwa [hins]⟩,
                SetLike.coe_injective ?_⟩
              change ((L : Set α) ∪ (F.carrier : Set α)) \ (F.carrier : Set α) = (L : Set α)
              ext x; simp only [Set.mem_sdiff, Set.mem_union]
              exact ⟨fun ⟨hx, hnot⟩ ↦ hx.elim id (fun h ↦ absurd h hnot),
                fun hx ↦ ⟨Or.inl hx, fun h ↦ (hLsub hx).2 (Or.inr h)⟩⟩)
            (fun G hG ↦ by
              have hgt := (Finset.mem_filter.mp hG).2
              have h1 : ¬ G < F.toDelete := not_lt_of_gt hgt.1
              have h2 : G ≠ F.toDelete := hgt.1.ne'
              simp only [img, chowSplitDivisorGen, dite_eq_right h1, ite_eq_right h2,
                dite_eq_left hgt])
        rw [hsplit, hLsum, hFval, hRsum, TensorProduct.tmul_add]
        abel
      · have heR : e ∈ (M ／ (F.lift : Set α)).E \ (M ／ (F.lift : Set α)).loops :=
          mem_sdiff_loops_of_loopless (by
            simpa [contract_ground, SplittingFlat.coe_lift] using ⟨heE'.1, heE'.2, heF⟩)
        rw [← chowBetaClass_eq_bergmanBetaClass ℝ heR, chowBetaClass_def,
          chowIncidenceForm_eq_sum, map_sum, TensorProduct.tmul_sum]
        simp_rw [← chowFlatClass_def]
        have hfilt : (∑ G ∈ Finset.univ.filter
              (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦ e ∈ (G.carrier : Set α)), img G) =
            ∑ G ∈ Finset.univ.filter (fun G : (M ＼ ({i} : Set α)).ProperFlat ↦
              e ∈ (G : Set α) ∧ F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))), img G := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          simp only [ProperFlat.coe_carrier]
          by_cases heG : e ∈ (G : Set α)
          · have hnotlt : ¬ G < F.toDelete := fun hlt ↦ heF (hlt.le heG)
            have hnotEq : G ≠ F.toDelete := fun hEq ↦
              heF (by rw [← SplittingFlat.coe_toDelete, ← hEq]; exact heG)
            by_cases hgt : F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))
            · simp [heG, hgt]
            · simp [heG, hgt, img, chowSplitDivisorGen, hnotlt, hnotEq]
          · simp [heG]
        rw [hfilt]
        refine Finset.sum_bij (fun G hG ↦ ⟨⟨(G : Set α) \ (F.carrier : Set α), by
            have hgt := (Finset.mem_filter.mp hG).2.2
            rw [← ProperFlat.coe_carrier, contractFlat_isFlat_iff]
            have hGsub : (G : Set α) ⊆ M.E \ {i} := by
              simpa [delete_ground] using G.subset_ground
            refine ⟨fun x ⟨hxG, hxF⟩ ↦ ⟨(hGsub hxG).1, fun hx ↦ hx.elim (hGsub hxG).2 hxF⟩, ?_⟩
            have hunion : ((G : Set α) \ (F.carrier : Set α)) ∪ insert i (F.carrier : Set α) =
                insert i (G : Set α) := by
              ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff]
              have hFG : (F.carrier : Set α) ⊆ (G : Set α) := hgt.1.le
              tauto
            simpa [SplittingFlat.coe_lift, hunion] using hgt.2⟩,
            by refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
               have h0 : (G : Set α) \ (F.carrier : Set α) = ∅ := by
                 have h1 := congrArg (fun K : (M ／ (F.lift : Set α)).Flat ↦ (K : Set α)) hEq.symm
                 change (G : Set α) \ (F.carrier : Set α) =
                   ((⊥ : (M ／ (F.lift : Set α)).Flat) : Set α) at h1
                 rwa [Flat.coe_bot, loops_eq_empty] at h1
               exact (h0 ▸ (show e ∈ (G : Set α) \ (F.carrier : Set α) from
                 ⟨(Finset.mem_filter.mp hG).2.1, heF⟩) : e ∈ (∅ : Set α)),
            by obtain ⟨b, hbE', hbG⟩ := exists_of_ssubset G.lt_top
               rw [Flat.coe_top, delete_ground] at hbE'
               refine lt_of_le_of_ne le_top fun hEq ↦ ?_
               have htop : (G : Set α) \ (F.carrier : Set α) =
                   M.E \ insert i (F.carrier : Set α) := by
                 have h1 := congrArg (fun K : (M ／ (F.lift : Set α)).Flat ↦ (K : Set α)) hEq
                 change (G : Set α) \ (F.carrier : Set α) =
                   ((⊤ : (M ／ (F.lift : Set α)).Flat) : Set α) at h1
                 rwa [Flat.coe_top, contract_ground, SplittingFlat.coe_lift] at h1
               have hbF : b ∉ (F.carrier : Set α) :=
                 fun h ↦ hbG ((Finset.mem_filter.mp hG).2.2.1.le h)
               exact hbG (htop.symm ▸ (show b ∈ M.E \ insert i (F.carrier : Set α) from
                 ⟨hbE'.1, fun h ↦ h.elim hbE'.2 hbF⟩)).1⟩)
          (fun G hG ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨(Finset.mem_filter.mp hG).2.1, heF⟩⟩)
          (fun G₁ hG₁ G₂ hG₂ hEq ↦ by
            have h1 := (Finset.mem_filter.mp hG₁).2.2.1.le
            have h2 := (Finset.mem_filter.mp hG₂).2.2.1.le
            have hset : (G₁ : Set α) \ (F.carrier : Set α) =
                (G₂ : Set α) \ (F.carrier : Set α) :=
              congrArg (fun K : (M ／ (F.lift : Set α)).ProperFlat ↦ (K : Set α)) hEq
            exact SetLike.coe_injective (by
              rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2,
                SplittingFlat.coe_toDelete, hset]))
          (fun L hL ↦ by
            have heL : e ∈ (L : Set α) := (Finset.mem_filter.mp hL).2
            have hLsub : (L : Set α) ⊆ M.E \ insert i (F.carrier : Set α) := by
              simpa [contract_ground, SplittingFlat.coe_lift] using L.subset_ground
            have hLflat : M.IsFlat ((L : Set α) ∪ insert i (F.carrier : Set α)) :=
              ((contractFlat_isFlat_iff M F.lift.carrier).mp L.carrier.isFlat).2
            have hUF : ((L : Set α) ∪ insert i (F.carrier : Set α)) \ {i} =
                (L : Set α) ∪ (F.carrier : Set α) := by
              ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              refine ⟨fun ⟨hx, hne⟩ ↦
                  hx.elim Or.inl (fun h ↦ h.elim (fun h1 ↦ absurd h1 hne) Or.inr),
                fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, fun h1 ↦ (hLsub h).2 (Or.inl h1)⟩)
                  (fun h ↦ ⟨Or.inr (Or.inr h), fun h1 ↦ F.notMem (h1 ▸ h)⟩)⟩
            have hins : insert i ((L : Set α) ∪ (F.carrier : Set α)) =
                (L : Set α) ∪ insert i (F.carrier : Set α) := by
              ext x; simp only [Set.mem_insert_iff, Set.mem_union]; tauto
            let G : (M ＼ ({i} : Set α)).ProperFlat :=
              { carrier := ⟨(L : Set α) ∪ (F.carrier : Set α),
                  hUF ▸ deleteSingle_isFlat_sdiff M i hLflat⟩
                bot_lt := by
                  obtain ⟨a, ha, _⟩ := F.carrier.exists_mem_sdiff_loops
                  refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
                  have h0 : (L : Set α) ∪ (F.carrier : Set α) = ∅ := by
                    have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq.symm
                    simpa [Flat.coe_bot, loops_eq_empty] using this
                  exact (h0 ▸ Or.inr ha : a ∈ (∅ : Set α))
                lt_top := by
                  obtain ⟨b, hbE', hbL⟩ := exists_of_ssubset L.lt_top
                  rw [Flat.coe_top, contract_ground, SplittingFlat.coe_lift] at hbE'
                  refine lt_of_le_of_ne le_top fun hEq ↦ ?_
                  have htop : (L : Set α) ∪ (F.carrier : Set α) = M.E \ {i} := by
                    have := congrArg (fun K : (M ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq
                    simpa [Flat.coe_top, delete_ground] using this
                  have hbIn : b ∈ (L : Set α) ∪ (F.carrier : Set α) :=
                    htop.symm ▸ ⟨hbE'.1, fun h ↦ hbE'.2 (Or.inl h)⟩
                  exact hbIn.elim hbL (fun h ↦ hbE'.2 (Or.inr h)) }
            have hFG : F.toDelete < G := lt_of_le_of_ne subset_union_right fun hEq ↦
              heF (show e ∈ (F.carrier : Set α) by
                have h1 : (F.carrier : Set α) = (L : Set α) ∪ (F.carrier : Set α) :=
                  congrArg (fun K : (M ＼ ({i} : Set α)).ProperFlat ↦ (K : Set α)) hEq
                exact h1.symm ▸ Or.inl heL)
            refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl heL, hFG, by
                change M.IsFlat (insert i ((L : Set α) ∪ (F.carrier : Set α)))
                rwa [hins]⟩,
              SetLike.coe_injective ?_⟩
            change ((L : Set α) ∪ (F.carrier : Set α)) \ (F.carrier : Set α) = (L : Set α)
            ext x; simp only [Set.mem_sdiff, Set.mem_union]
            exact ⟨fun ⟨hx, hnot⟩ ↦ hx.elim id (fun h ↦ absurd h hnot),
              fun hx ↦ ⟨Or.inl hx, fun h ↦ (hLsub hx).2 (Or.inr h)⟩⟩)
          (fun G hG ↦ by
            have hgt := (Finset.mem_filter.mp hG).2.2
            have h1 : ¬ G < F.toDelete := not_lt_of_gt hgt.1
            have h2 : G ≠ F.toDelete := hgt.1.ne'
            simp only [img, chowSplitDivisorGen, dite_eq_right h1, ite_eq_right h2,
              dite_eq_left hgt])
    refine Submodule.span_induction (p := fun q _ ↦ φ q = 0) ?_ (map_zero φ)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp₂
    rintro _ ⟨e₁, he₁, e₂, he₂, rfl⟩
    rw [map_sub, hinc_eval e₁ he₁, hinc_eval e₂ he₂, sub_self]
  rw [h1, h2, add_zero]

/-- Value of `chowSplitDivisor F` on a flat `G < F.toDelete`. -/
lemma chowSplitDivisor_chowFlatClass_of_lt {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) {G : (M ＼ ({i} : Set α)).ProperFlat} (hlt : G < F.toDelete)
    (K : (M ↾ (F.carrier : Set α)).ProperFlat) (hK : (K : Set α) = (G : Set α)) :
    chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) =
      chowFlatClass ℝ (M ↾ (F.carrier : Set α)) K ⊗ₜ[ℝ] 1 := by
  change MvPolynomial.aeval (R := ℝ) (chowSplitDivisorGen F) (MvPolynomial.X G) = _
  rw [MvPolynomial.aeval_X]
  simp only [chowSplitDivisorGen, dite_eq_left hlt]
  congr 2; exact SetLike.coe_injective (by rw [ProperFlat.coe_restrictOfLt, hK]; rfl)

/-- Value of `chowSplitDivisor F` on `F.toDelete`. -/
lemma chowSplitDivisor_chowFlatClass_self {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) :
    chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) F.toDelete) =
      -(bergmanBetaClass ℝ (M ↾ (F.carrier : Set α)) ⊗ₜ[ℝ] 1 +
        1 ⊗ₜ[ℝ] bergmanAlphaClass ℝ (M ／ (F.lift : Set α))) := by
  change MvPolynomial.aeval (R := ℝ) (chowSplitDivisorGen F) (MvPolynomial.X F.toDelete) = _
  rw [MvPolynomial.aeval_X]
  simp [chowSplitDivisorGen]

/-- Value of `chowSplitDivisor F` on a flat `G > F.toDelete` with `insert i G` flat in `M`. -/
lemma chowSplitDivisor_chowFlatClass_of_gt {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) {G : (M ＼ ({i} : Set α)).ProperFlat}
    (hgt : F.toDelete < G ∧ M.IsFlat (insert i (G : Set α)))
    (K : (M ／ (F.lift : Set α)).ProperFlat)
    (hK : (K : Set α) = (G : Set α) \ (F.carrier : Set α)) :
    chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) =
      1 ⊗ₜ[ℝ] chowFlatClass ℝ (M ／ (F.lift : Set α)) K := by
  change MvPolynomial.aeval (R := ℝ) (chowSplitDivisorGen F) (MvPolynomial.X G) = _
  rw [MvPolynomial.aeval_X]
  simp only [chowSplitDivisorGen, dite_eq_right (not_lt_of_gt hgt.1), ite_eq_right hgt.1.ne',
    dite_eq_left hgt]
  congr 2; exact SetLike.coe_injective hK.symm

/-- Value of `chowSplitDivisor F` on all remaining flats `G`. -/
lemma chowSplitDivisor_chowFlatClass_of_other {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) {G : (M ＼ ({i} : Set α)).ProperFlat}
    (hlt : ¬ G < F.toDelete) (hEq : G ≠ F.toDelete)
    (hgt : ¬ (F.toDelete < G ∧ M.IsFlat (insert i (G : Set α)))) :
    chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) = 0 := by
  change MvPolynomial.aeval (R := ℝ) (chowSplitDivisorGen F) (MvPolynomial.X G) = _
  rw [MvPolynomial.aeval_X]
  simp only [chowSplitDivisorGen, dite_eq_right hlt, ite_eq_right hEq, dite_eq_right hgt]

/-- **Key Commutative Diagram**: restricting `π_i^*(y)` to `F' = insert i F` factors through
`chowSplitDivisor F` followed by `splitLeftPull F ⊗ id`. -/
theorem chowDivisorMap_deletePullback {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) (y : ChowRing ℝ (M ＼ ({i} : Set α))) :
    chowDivisorMap F.lift (chowDeletePullback M i y) =
      Algebra.TensorProduct.map (splitLeftPull F) (AlgHom.id ℝ _) (chowSplitDivisor F y) := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  let _ := Fintype.ofFinite (M ↾ (F.lift : Set α)).ProperFlat
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C r =>
    change chowDivisorMap F.lift (chowDeletePullback M i (algebraMap ℝ _ r)) =
      Algebra.TensorProduct.map (splitLeftPull F) (AlgHom.id ℝ _)
        (chowSplitDivisor F (algebraMap ℝ _ r))
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X p G hp =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    change chowDivisorMap F.lift (chowDeletePullback M i
        (chowFlatClass ℝ (M ＼ ({i} : Set α)) G)) =
      Algebra.TensorProduct.map (splitLeftPull F) (AlgHom.id ℝ _)
        (chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G))
    rw [chowDeletePullback_chowFlatClass, map_sum]
    by_cases hlt : G < F.toDelete
    · let G_M : M.ProperFlat :=
        { carrier := ⟨(G : Set α), ((restrictFlat_isFlat_iff M F.carrier.carrier).mp
            (by rw [ProperFlat.coe_carrier, ← F.delete_restrict_eq, ← ProperFlat.coe_carrier,
                  restrictFlat_isFlat_iff]
                exact ⟨hlt.le, G.carrier.isFlat⟩)).2⟩
          bot_lt := by
            obtain ⟨a, ha, _⟩ := G.exists_mem_sdiff_loops
            refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
            have h0 : (G : Set α) = ∅ := by
              have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq.symm
              simpa [Flat.coe_bot, loops_eq_empty] using this
            exact (h0 ▸ ha : a ∈ (∅ : Set α))
          lt_top := lt_of_lt_of_le (show (⟨(G : Set α), _⟩ : M.Flat) < F.carrier.carrier from hlt)
            F.carrier.lt_top.le }
      have hR : chowSplitDivisor F (chowFlatClass ℝ (M ＼ ({i} : Set α)) G) =
          chowFlatClass ℝ (M ↾ (F.carrier : Set α))
            (ProperFlat.restrictOfLt (G := F.carrier) (F := G_M)
              (show G_M < F.carrier from hlt)) ⊗ₜ[ℝ] 1 :=
        chowSplitDivisor_chowFlatClass_of_lt F hlt _ rfl
      rw [hR, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      let G_del : ((M ↾ (F.lift : Set α)) ＼ ({i} : Set α)).ProperFlat :=
        { carrier := ⟨(G : Set α), by
            rw [F.restrict_delete_eq, ← ProperFlat.coe_carrier, restrictFlat_isFlat_iff]
            exact ⟨hlt.le, G_M.carrier.isFlat⟩⟩
          bot_lt := by
            obtain ⟨a, ha, _⟩ := G.exists_mem_sdiff_loops
            refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
            have h0 : (G : Set α) = ∅ := by
              have := congrArg (fun K : ((M ↾ (F.lift : Set α)) ＼ ({i} : Set α)).Flat ↦
                (K : Set α)) hEq.symm
              simpa [Flat.coe_bot, loops_eq_empty] using this
            exact (h0 ▸ ha : a ∈ (∅ : Set α))
          lt_top := by
            refine lt_of_le_of_ne le_top fun hEq ↦ ?_
            have h1 : (G : Set α) = (F.carrier : Set α) := by
              have h2 := congrArg
                (fun K : ((M ↾ (F.lift : Set α)) ＼ ({i} : Set α)).Flat ↦ (K : Set α)) hEq
              simpa [Flat.coe_top, F.restrict_delete_eq, restrict_ground_eq] using h2
            exact hlt.ne (SetLike.coe_injective h1) }
      have hG_del : chowRingEquivOfEq F.restrict_delete_eq.symm
            (chowFlatClass ℝ (M ↾ (F.carrier : Set α))
              (ProperFlat.restrictOfLt (G := F.carrier) (F := G_M)
                (show G_M < F.carrier from hlt))) =
          chowFlatClass ℝ ((M ↾ (F.lift : Set α)) ＼ ({i} : Set α)) G_del :=
        chowRingEquivOfEq_chowFlatClass_of_coe_eq F.restrict_delete_eq.symm _ _ rfl
      rw [splitLeftPull, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        hG_del, chowDeletePullback_chowFlatClass, TensorProduct.sum_tmul]
      refine Finset.sum_bij (fun K hK ↦ ProperFlat.restrictOfLt (G := F.lift) (by
          have hKs : (K : Set α) \ {i} = (G : Set α) := (Finset.mem_filter.mp hK).2
          refine lt_of_le_of_ne (fun x hx ↦ ?_) fun hEq ↦ ?_
          · by_cases hxi : x = i
            · rw [hxi]; exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem i
                (hlt.le (show x ∈ (G : Set α) by rw [← hKs]; exact ⟨hx, hxi⟩))
          · have h1 : (G : Set α) = (F.carrier : Set α) := by
              rw [← hKs, hEq, SplittingFlat.coe_lift]; ext x
              simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
              exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim (fun h ↦ absurd h hne) id,
                fun hx ↦ ⟨Or.inr hx, fun h ↦ F.notMem (h ▸ hx)⟩⟩
            exact hlt.ne (SetLike.coe_injective h1)))
        (fun K hK ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hK).2⟩)
        (fun K₁ _ K₂ _ hEq ↦ SetLike.coe_injective
          (congrArg (fun L : (M ↾ (F.lift : Set α)).ProperFlat ↦ (L : Set α)) hEq))
        (fun L hL ↦ ⟨F.lift.restrictEmb L, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hL).2⟩, ProperFlat.restrictOfLt_restrictEmb F.lift L⟩)
        (fun K hK ↦ by
          have hltK : K < F.lift := by
            have hKs : (K : Set α) \ {i} = (G : Set α) := (Finset.mem_filter.mp hK).2
            refine lt_of_le_of_ne (fun x hx ↦ ?_) fun hEq ↦ ?_
            · by_cases hxi : x = i
              · rw [hxi]; exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem i
                  (hlt.le (show x ∈ (G : Set α) by rw [← hKs]; exact ⟨hx, hxi⟩))
            · have h1 : (G : Set α) = (F.carrier : Set α) := by
                rw [← hKs, hEq, SplittingFlat.coe_lift]; ext x
                simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
                exact ⟨fun ⟨hx, hne⟩ ↦ hx.elim (fun h ↦ absurd h hne) id,
                  fun hx ↦ ⟨Or.inr hx, fun h ↦ F.notMem (h ▸ hx)⟩⟩
              exact hlt.ne (SetLike.coe_injective h1)
          exact chowDivisorMap_chowFlatClass_of_lt hltK)
    · by_cases hEq : G = F.toDelete
      · subst hEq
        rw [chowSplitDivisor_chowFlatClass_self, map_neg, map_add,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, AlgHom.id_apply, map_one, splitLeftPull_bergmanBeta,
          TensorProduct.sub_tmul]
        have hpair : (Finset.univ.filter fun K : M.ProperFlat ↦
            (K : Set α) \ {i} = (F.toDelete : Set α)) = {F.carrier, F.lift} := by
          ext K; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          have hclF : M.closure (F.carrier : Set α) = (F.carrier : Set α) :=
            F.carrier.carrier.isFlat.closure
          rw [properFlat_sdiff_eq_iff, SplittingFlat.coe_toDelete, hclF]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (SetLike.coe_injective h1))
              (fun h1 ↦ Or.inr (SetLike.coe_injective h1)),
            fun h ↦ h.elim (fun h1 ↦ Or.inl (by rw [h1])) (fun h1 ↦ Or.inr (by rw [h1]; rfl))⟩
        rw [hpair, Finset.sum_pair F.carrier_lt_lift.ne,
          chowDivisorMap_chowFlatClass_of_lt F.carrier_lt_lift, chowDivisorMap_chowFlatClass_self]
        abel
      · by_cases hgt : F.toDelete < G ∧ M.IsFlat (insert i (G : Set α))
        · let G' : M.ProperFlat :=
            { carrier := ⟨insert i (G : Set α), hgt.2⟩
              bot_lt := by
                refine lt_of_le_of_ne bot_le fun h0 ↦ ?_
                have h1 : insert i (G : Set α) = ∅ := by
                  have := congrArg (fun K : M.Flat ↦ (K : Set α)) h0.symm
                  simpa [Flat.coe_bot, loops_eq_empty] using this
                exact (h1 ▸ mem_insert i (G : Set α) : i ∈ (∅ : Set α))
              lt_top := by
                obtain ⟨b, hbE', hbG⟩ := exists_of_ssubset G.lt_top
                rw [Flat.coe_top, delete_ground] at hbE'
                refine lt_of_le_of_ne le_top fun h1 ↦ ?_
                have h2 : insert i (G : Set α) = M.E := by
                  have := congrArg (fun K : M.Flat ↦ (K : Set α)) h1
                  simpa [Flat.coe_top] using this
                exact (h2.symm ▸ hbE'.1 : b ∈ insert i (G : Set α)).elim hbE'.2 hbG }
          have hF'lt : F.lift < G' :=
            lt_of_le_of_ne (Set.insert_subset_insert hgt.1.le) fun h1 ↦
              hgt.1.ne (SetLike.coe_injective (by
                have h2 : insert i (F.carrier : Set α) = insert i (G : Set α) :=
                  congrArg (fun K : M.ProperFlat ↦ (K : Set α)) h1
                have hGsub : (G : Set α) ⊆ M.E \ {i} := by
                  simpa [delete_ground] using G.subset_ground
                have hiG : i ∉ (G : Set α) := fun h ↦ (hGsub h).2 rfl
                ext x; have hx := congrArg (x ∈ ·) h2
                by_cases hxi : x = i
                · subst hxi; simp [F.notMem, hiG]
                · simpa [Set.mem_insert_iff, hxi] using hx))
          have hG'_mem : G' ∈ Finset.univ.filter
              (fun K : M.ProperFlat ↦ (K : Set α) \ {i} = (G : Set α)) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [properFlat_sdiff_eq_iff]; exact Or.inr rfl
          rw [Finset.sum_eq_single_of_mem G' hG'_mem]
          · have hR := chowSplitDivisor_chowFlatClass_of_gt F hgt
              (ProperFlat.contractOfGt hF'lt) (by
                rw [ProperFlat.coe_contractOfGt]
                change insert i (G : Set α) \ insert i (F.carrier : Set α) = _
                have hGsub : (G : Set α) ⊆ M.E \ {i} := by
                  simpa [delete_ground] using G.subset_ground
                ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff]
                exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx.elim (fun h ↦ absurd (Or.inl h) hnot) id,
                    fun h ↦ hnot (Or.inr h)⟩,
                  fun ⟨hxG, hxF⟩ ↦ ⟨Or.inr hxG, fun h ↦ h.elim (hGsub hxG).2 hxF⟩⟩)
            rw [chowDivisorMap_chowFlatClass_of_gt hF'lt, hR, Algebra.TensorProduct.map_tmul,
              map_one, AlgHom.id_apply]
          · intro K hK hne
            have hKs : (K : Set α) \ {i} = (G : Set α) := (Finset.mem_filter.mp hK).2
            have hiK : i ∉ (K : Set α) := fun hiK ↦ hne (SetLike.coe_injective (by
              ext x; simp only [G']
              refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (· ▸ hiK) (fun h ↦ (hKs ▸ h).1)⟩
              by_cases hxi : x = i
              · exact Or.inl hxi
              · exact Or.inr (hKs ▸ ⟨hx, hxi⟩)))
            exact chowDivisorMap_chowFlatClass_of_incomp ⟨fun hle ↦ by
                have hGF : (G : Set α) ⊆ (F.carrier : Set α) := by
                  rw [← hKs]; intro x ⟨hxK, hxi⟩
                  exact (hle hxK).elim (fun h ↦ absurd h hxi) id
                exact not_le_of_gt hgt.1 hGF,
              fun hle ↦ hiK (hle (mem_insert _ _))⟩
        · rw [chowSplitDivisor_chowFlatClass_of_other F hlt hEq hgt, map_zero]
          refine Finset.sum_eq_zero fun K hK ↦ ?_
          have hKs : (K : Set α) \ {i} = (G : Set α) := (Finset.mem_filter.mp hK).2
          refine chowDivisorMap_chowFlatClass_of_incomp ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
          · have hGF : (G : Set α) ⊆ (F.carrier : Set α) := by
              rw [← hKs]; intro x ⟨hxK, hxi⟩
              exact (hle hxK).elim (fun h ↦ absurd h hxi) id
            rcases eq_or_lt_of_le (show G ≤ F.toDelete from hGF) with h1 | h1
            · exact hEq h1
            · exact hlt h1
          · have hFG : (F.carrier : Set α) ⊆ (G : Set α) := by
              rw [← hKs]; intro x hxF
              exact ⟨hle (mem_insert_of_mem i hxF), fun h ↦ F.notMem (h ▸ hxF)⟩
            have hlt' : F.toDelete < G := lt_of_le_of_ne hFG (Ne.symm hEq)
            have hiK : i ∈ (K : Set α) := hle (mem_insert _ _)
            have hKeq : (K : Set α) = insert i (G : Set α) := by
              ext x; simp only [Set.mem_insert_iff]
              refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (· ▸ hiK) (fun h ↦ (hKs ▸ h).1)⟩
              by_cases hxi : x = i
              · exact Or.inl hxi
              · exact Or.inr (hKs ▸ ⟨hx, hxi⟩)
            exact hgt ⟨hlt', hKeq ▸ K.carrier.isFlat⟩

/-- **Intertwining Formula**:
`π_i^*(y) * splitGysin F z = splitGysin F (chowSplitDivisor F y * z)`. -/
theorem mul_splitGysin {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i) (y : ChowRing ℝ (M ＼ ({i} : Set α)))
    (z : ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))) :
    chowDeletePullback M i y * splitGysin F z =
      splitGysin F (chowSplitDivisor F y * z) := by
  let ιL : ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)) →ₐ[ℝ]
      ChowRing ℝ (M ↾ (F.lift : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α)) :=
    Algebra.TensorProduct.map (splitLeftPull F) (AlgHom.id ℝ _)
  have hsg : ∀ w, splitGysin F w = chowGysinMap F.lift (ιL w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | tmul a b => rfl
  rw [hsg z, hsg (chowSplitDivisor F y * z), mul_chowGysinMap, chowDivisorMap_deletePullback,
    map_mul ιL]

/-- Helper identity expressing `splitGysin F (mk p ⊗ₜ mk q)` via `chowDeletePullback` on the left
and `gysinRightPoly` on the right. -/
lemma splitGysin_mk_tmul_mk {M : Matroid α} [M.Finite] [M.Loopless] {i : α}
    (F : SplittingFlat M i)
    (p : MvPolynomial (M ↾ (F.carrier : Set α)).ProperFlat ℝ)
    (q : MvPolynomial (M ／ (F.lift : Set α)).ProperFlat ℝ) :
    splitGysin F (Ideal.Quotient.mk _ p ⊗ₜ[ℝ] Ideal.Quotient.mk _ q) =
      chowDeletePullback M i (gysinLeftPoly F.toDelete
        (MvPolynomial.rename (fun K : (M ↾ (F.carrier : Set α)).ProperFlat ↦
          show ((M ＼ ({i} : Set α)) ↾ (F.toDelete : Set α)).ProperFlat from
            F.delete_restrict_eq.symm ▸ K) p)) *
      gysinRightPoly F.lift q * chowFlatClass ℝ M F.lift := by
  let ren : (M ↾ (F.carrier : Set α)).ProperFlat →
      ((M ＼ ({i} : Set α)) ↾ (F.toDelete : Set α)).ProperFlat :=
    fun K ↦ F.delete_restrict_eq.symm ▸ K
  change splitGysin F (Ideal.Quotient.mk _ p ⊗ₜ[ℝ] Ideal.Quotient.mk _ q) =
    chowDeletePullback M i (gysinLeftPoly F.toDelete (MvPolynomial.rename ren p)) *
      gysinRightPoly F.lift q * chowFlatClass ℝ M F.lift
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.rename_C, gysinLeftPoly_C, AlgHom.commutes]
    change splitGysin F (algebraMap ℝ _ r ⊗ₜ[ℝ] Ideal.Quotient.mk _ q) = _
    rw [splitGysin_tmul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul', map_smul, show (1 : ChowRing ℝ (M ↾ (F.lift : Set α))) =
        Ideal.Quotient.mk _ 1 from rfl, chowGysinMap_mk_tmul_mk, map_one, one_mul,
      Algebra.smul_def, mul_assoc]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add (Ideal.Quotient.mk _), TensorProduct.add_tmul, map_add, h₁, h₂,
      map_add (MvPolynomial.rename ren), map_add, map_add, add_mul, add_mul]
  | mul_X p K hp =>
    have hK'_coe : (ren K : Set α) = (K : Set α) :=
      coe_eq_rec_properFlat F.delete_restrict_eq.symm K
    have hlt_K : F.toDelete.restrictEmb (ren K) < F.toDelete := F.toDelete.restrictEmb_lt (ren K)
    have hdiv_K : chowSplitDivisor F
          (chowFlatClass ℝ (M ＼ ({i} : Set α)) (F.toDelete.restrictEmb (ren K))) =
        chowFlatClass ℝ (M ↾ (F.carrier : Set α)) K ⊗ₜ[ℝ] 1 :=
      chowSplitDivisor_chowFlatClass_of_lt F hlt_K K hK'_coe.symm
    have hLHS : splitGysin F (Ideal.Quotient.mk _ (p * MvPolynomial.X K) ⊗ₜ[ℝ]
        Ideal.Quotient.mk _ q) =
        chowDeletePullback M i
            (chowFlatClass ℝ (M ＼ ({i} : Set α)) (F.toDelete.restrictEmb (ren K))) *
          splitGysin F (Ideal.Quotient.mk _ p ⊗ₜ[ℝ] Ideal.Quotient.mk _ q) := by
      rw [mul_splitGysin, hdiv_K, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul,
        ← chowFlatClass_def, mul_comm (chowFlatClass ℝ _ K)]
    rw [hLHS, hp, map_mul, MvPolynomial.rename_X, map_mul, map_mul]
    simp only [gysinLeftPoly_X]
    ring

/-- **Orthogonality Between Distinct Splitting Summands**: `F₁ ≠ F₂` implies
`deg_M (splitGysin F₁ z₁ * splitGysin F₂ z₂) = 0`. -/
theorem chowDegFull_splitGysin_mul_of_ne {M : Matroid α} [M.Finite] [M.Loopless]
    {i : α} {d : ℕ} (hd : M.rank = d + 1) {F₁ F₂ : SplittingFlat M i} (hne : F₁ ≠ F₂)
    (z₁ : ChowRing ℝ (M ↾ (F₁.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F₁.lift : Set α)))
    (z₂ : ChowRing ℝ (M ↾ (F₂.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F₂.lift : Set α))) :
    chowDegFull M hd (splitGysin F₁ z₁ * splitGysin F₂ z₂) = 0 := by
  have hlt_case : ∀ (G₁ G₂ : SplittingFlat M i), G₁ < G₂ →
      ∀ w₁ w₂, chowDegFull M hd (splitGysin G₁ w₁ * splitGysin G₂ w₂) = 0 := by
    intro G₁ G₂ hlt w₁ w₂
    have hlift_lt : G₁.lift < G₂.lift :=
      lt_of_le_of_ne (Set.insert_subset_insert hlt.le) fun hEq ↦ hlt.ne (SplittingFlat.ext (by
        apply SetLike.coe_injective
        have h2 : insert i (G₁.carrier : Set α) = insert i (G₂.carrier : Set α) :=
          congrArg (fun K : M.ProperFlat ↦ (K : Set α)) hEq
        ext x; have hx := congrArg (x ∈ ·) h2
        by_cases hxi : x = i
        · subst hxi; simp [G₁.notMem, G₂.notMem]
        · simpa [Set.mem_insert_iff, hxi] using hx))
    let ιL : ChowRing ℝ (M ↾ (G₁.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G₁.lift : Set α)) →ₐ[ℝ]
        ChowRing ℝ (M ↾ (G₁.lift : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G₁.lift : Set α)) :=
      Algebra.TensorProduct.map (splitLeftPull G₁) (AlgHom.id ℝ _)
    have hsg : ∀ w, splitGysin G₁ w = chowGysinMap G₁.lift (ιL w) := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | tmul a b => rfl
    have himg : ∀ q : MvPolynomial (M ／ (G₂.lift : Set α)).ProperFlat ℝ,
        ∃ b : ChowRing ℝ (M ／ (G₁.lift : Set α)),
          chowDivisorMap G₁.lift (gysinRightPoly G₂.lift q * chowFlatClass ℝ M G₂.lift) =
            1 ⊗ₜ[ℝ] b := by
      intro q
      rw [map_mul, chowDivisorMap_chowFlatClass_of_gt hlift_lt]
      induction q using MvPolynomial.induction_on with
      | C r =>
        refine ⟨algebraMap ℝ _ r * chowFlatClass ℝ _ (ProperFlat.contractOfGt hlift_lt), ?_⟩
        rw [gysinRightPoly_C, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      | add q₁ q₂ h₁ h₂ =>
        obtain ⟨b₁, hb₁⟩ := h₁; obtain ⟨b₂, hb₂⟩ := h₂
        refine ⟨b₁ + b₂, ?_⟩
        rw [map_add, map_add, add_mul, hb₁, hb₂, TensorProduct.tmul_add]
      | mul_X q L hq =>
        obtain ⟨b, hb⟩ := hq
        have hLgt : G₁.lift < G₂.lift.contractEmb L := lt_trans hlift_lt (G₂.lift.lt_contractEmb L)
        refine ⟨chowFlatClass ℝ _ (ProperFlat.contractOfGt hLgt) * b, ?_⟩
        rw [map_mul, map_mul, mul_assoc, mul_left_comm (chowDivisorMap G₁.lift _), hb]
        simp only [gysinRightPoly_X, chowDivisorMap_chowFlatClass_of_gt hLgt,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    induction w₂ using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => rw [map_add, mul_add, map_add, h₁, h₂, add_zero]
    | tmul a₂ b₂ =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a₂
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b₂
      rw [splitGysin_mk_tmul_mk, mul_comm, hsg w₁, mul_chowGysinMap, mul_assoc,
        map_mul (chowDivisorMap G₁.lift), chowDivisorMap_deletePullback]
      obtain ⟨bR, hbR⟩ := himg q
      rw [hbR, show (1 : ChowRing ℝ (M ↾ (G₁.lift : Set α))) ⊗ₜ[ℝ] bR = ιL (1 ⊗ₜ[ℝ] bR) by
          rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply],
        ← map_mul ιL, ← map_mul ιL, chowDegFull_chowGysinMap M hd G₁.lift]
      induction (chowSplitDivisor G₁ _ * (1 ⊗ₜ[ℝ] bR) * w₁) using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
      | tmul u v =>
        change tensorMulLinear _ _ (splitLeftPull G₁ u ⊗ₜ[ℝ] v) = 0
        rw [tensorMulLinear_tmul, chowDegFull_splitLeftPull G₁ _ u, zero_mul]
  by_cases h1 : F₁ < F₂
  · exact hlt_case F₁ F₂ h1 z₁ z₂
  · by_cases h2 : F₂ < F₁
    · rw [mul_comm]; exact hlt_case F₂ F₁ h2 z₂ z₁
    · have hinc : AreIncomparableFlats F₁.lift F₂.lift :=
        ⟨fun hle ↦ (eq_or_lt_of_le (show F₁ ≤ F₂ from fun x hx ↦
            (hle (mem_insert_of_mem i hx)).elim (fun h ↦ absurd (h ▸ hx) F₁.notMem) id)).elim
          hne h1,
         fun hle ↦ (eq_or_lt_of_le (show F₂ ≤ F₁ from fun x hx ↦
            (hle (mem_insert_of_mem i hx)).elim (fun h ↦ absurd (h ▸ hx) F₂.notMem) id)).elim
          hne.symm h2⟩
      induction z₁ using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ => rw [map_add, add_mul, map_add, hu₁, hu₂, add_zero]
      | tmul a₁ b₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | add v₁ v₂ hv₁ hv₂ => rw [map_add, mul_add, map_add, hv₁, hv₂, add_zero]
        | tmul a₂ b₂ =>
          obtain ⟨p₁, hp₁⟩ := Ideal.Quotient.mk_surjective (splitLeftPull F₁ a₁)
          obtain ⟨q₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁
          obtain ⟨p₂, hp₂⟩ := Ideal.Quotient.mk_surjective (splitLeftPull F₂ a₂)
          obtain ⟨q₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂
          rw [splitGysin_tmul, splitGysin_tmul, ← hp₁, ← hp₂,
            chowGysinMap_mk_tmul_mk, chowGysinMap_mk_tmul_mk,
            show gysinLeftPoly F₁.lift p₁ * gysinRightPoly F₁.lift q₁ * chowFlatClass ℝ M F₁.lift *
                (gysinLeftPoly F₂.lift p₂ * gysinRightPoly F₂.lift q₂ * chowFlatClass ℝ M F₂.lift) =
              (gysinLeftPoly F₁.lift p₁ * gysinRightPoly F₁.lift q₁ *
                gysinLeftPoly F₂.lift p₂ * gysinRightPoly F₂.lift q₂) *
                (chowFlatClass ℝ M F₁.lift * chowFlatClass ℝ M F₂.lift) by ring,
            chowFlatClass_mul_eq_zero_of_areIncomparableFlats ℝ hinc, mul_zero, map_zero]

/-- On a coloop `i`, `x_H * splitGysin F z = 0` for every splitting flat `F`. -/
lemma coloopHyperplane_mul_splitGysin {M : Matroid α} [M.Finite] [M.Loopless]
    {i : α} (hc : M.IsColoop i) (hHne : (M.E \ {i}).Nonempty) (F : SplittingFlat M i)
    (z : ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))) :
    chowFlatClass ℝ M (coloopHyperplane hc hHne) * splitGysin F z = 0 := by
  have hinc : AreIncomparableFlats (coloopHyperplane hc hHne) F.lift := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ (hle (mem_insert _ _)).2 rfl⟩
    obtain ⟨b, hbE, hbF'⟩ := exists_of_ssubset F.lift.lt_top
    have hbi : b ≠ i := fun h ↦ hbF' (by rw [h]; exact mem_insert _ _)
    exact hbF' (hle ⟨hbE, hbi⟩)
  rw [splitGysin, LinearMap.comp_apply, mul_chowGysinMap,
    chowDivisorMap_chowFlatClass_of_incomp hinc, zero_mul, map_zero]

/-- **Base × Splitting Orthogonality**: `deg_M (π_i^*(y) * splitGysin F z) = 0` for all `y, z`. -/
lemma chowDegFull_deletePullback_mul_splitGysin {M : Matroid α} [M.Finite] [M.Loopless]
    {i : α} {d : ℕ} (hd : M.rank = d + 1) (F : SplittingFlat M i)
    (y : ChowRing ℝ (M ＼ ({i} : Set α)))
    (z : ChowRing ℝ (M ↾ (F.carrier : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (F.lift : Set α))) :
    chowDegFull M hd (chowDeletePullback M i y * splitGysin F z) = 0 := by
  rw [mul_splitGysin]
  induction (chowSplitDivisor F y * z) using TensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | tmul a b =>
    rw [splitGysin_tmul, chowDegFull_chowGysinMap M hd F.lift, tensorMulLinear_tmul,
      chowDegFull_splitLeftPull F _ a, zero_mul]

end SplittingSummands

end Matroid
