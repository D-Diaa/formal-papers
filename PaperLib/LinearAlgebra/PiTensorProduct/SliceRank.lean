module

public import PaperLib.LinearAlgebra.PiTensorProduct.Braid
public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Antichain

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Slice Rank, Partition Rank, and the Sawin–Tao Antichain Theorem

Module-theoretic and coordinate slice rank and partition rank for `⨂[R] i, M i` and
`(∀ i, X i) → R`, following Tao (2016), Sawin–Tao (2016), Ellenberg–Gijswijt (*Ann. of Math.* 185,
2017), Blasiak et al. (*Discrete Analysis* 2017:3), and Naslund (2020).

## Main declarations
- `IsSliceRankAtMostOne`, `HasSliceRankAtMost`, `sliceRank`, `IsCoordSliceRankAtMostOne`,
  `HasCoordSliceRankAtMost`, `coordSliceRank`, `coordSliceRank_piFunEquiv`, `coordSliceRank_matrix`.
- `IsPartitionRankAtMostOne`, `HasPartitionRankAtMost`, `partitionRank`, `coordPartitionRank`,
  `minCoordSliceCover`, `coordSliceRank_eq_minCoordSliceCover_of_isAntichain`.
-/

public section
universe u
open scoped TensorProduct
namespace PiTensorProduct

private def extendSlot {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (y : X i)
    (w : ∀ k : ({i}ᶜ : Set ι), X k) (m : ι) : X m := if h : m = i then h ▸ y else w ⟨m, h⟩

@[simp] private lemma extendSlot_self {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι)
    (y : X i) (w : ∀ k : ({i}ᶜ : Set ι), X k) : extendSlot i y w i = y := by simp [extendSlot]

private lemma extendSlot_ne {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (y : X i)
    (w : ∀ k : ({i}ᶜ : Set ι), X k) (k : ({i}ᶜ : Set ι)) : extendSlot i y w k.1 = w k := by
  simp [extendSlot, show k.1 ≠ i from k.2]

private lemma extendSlot_eta {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (x : ∀ m, X m) :
    extendSlot i (x i) (fun k : ({i}ᶜ : Set ι) ↦ x k.1) = x := funext fun m ↦ by
  by_cases hm : m = i
  · subst hm; simp [extendSlot]
  · simp [extendSlot, hm]

private lemma prod_compl_singleton {α : Type*} {ι : Type*} [CommMonoid α] [Fintype ι]
    [DecidableEq ι] (g : ι → α) (i : ι) : (∏ m : ι, g m) = g i * ∏ k : ({i}ᶜ : Set ι), g k.1 :=
  (Fintype.prod_eq_mul_prod_subtype_ne g i).trans
    (congrArg (g i * ·) (Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl))

private lemma csInf_congr_set {P Q : ℕ → Prop} (h : ∀ r, P r ↔ Q r) :
    sInf {r | P r} = sInf {r | Q r} := by simp_rw [h]

private def HasConeSumAtMost {A : Type*} [AddCommMonoid A] (C : A → Prop) (r : ℕ) (T : A) : Prop :=
  ∃ f : Fin r → A, (∀ a, C (f a)) ∧ ∑ a : Fin r, f a = T

private lemma hasConeSumAtMost_zero_iff {A : Type*} [AddCommMonoid A] {C : A → Prop} {T : A} :
    HasConeSumAtMost C 0 T ↔ T = 0 :=
  ⟨fun ⟨_, _, h⟩ ↦ by simpa using h.symm, fun h ↦ h ▸ ⟨Fin.elim0, fun a ↦ a.elim0, by simp⟩⟩

private lemma hasConeSumAtMost_one_iff {A : Type*} [AddCommMonoid A] {C : A → Prop} {T : A} :
    HasConeSumAtMost C 1 T ↔ C T :=
  ⟨fun ⟨f, hf, h⟩ ↦ by simpa [h.symm] using hf 0, fun h ↦ ⟨fun _ ↦ T, fun _ ↦ h, by simp⟩⟩

private lemma hasConeSumAtMost_add {A : Type*} [AddCommMonoid A] {C : A → Prop} {r₁ r₂ : ℕ}
    {T₁ T₂ : A} (h₁ : HasConeSumAtMost C r₁ T₁) (h₂ : HasConeSumAtMost C r₂ T₂) :
    HasConeSumAtMost C (r₁ + r₂) (T₁ + T₂) := by
  rcases h₁ with ⟨f₁, hf₁, rfl⟩; rcases h₂ with ⟨f₂, hf₂, rfl⟩
  refine ⟨fun a ↦ Sum.elim f₁ f₂ (finSumFinEquiv.symm a), fun a ↦ ?_,
    by simpa [Fintype.sum_sum_type] using finSumFinEquiv.symm.sum_comp (Sum.elim f₁ f₂)⟩
  dsimp only; rcases finSumFinEquiv.symm a with b | b
  · exact hf₁ b
  · exact hf₂ b

private lemma hasConeSumAtMost_mono {A : Type*} [AddCommMonoid A] {C : A → Prop} (h0 : C 0)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : A} (hT : HasConeSumAtMost C r₁ T) :
    HasConeSumAtMost C r₂ T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  simpa using hasConeSumAtMost_add (T₂ := 0) hT ⟨fun _ ↦ 0, fun _ ↦ h0, by simp⟩

private lemma hasConeSumAtMost_map {A : Type*} {B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {CA : A → Prop} {CB : B → Prop} {r : ℕ} {T : A} (F : A →+ B) (hF : ∀ x, CA x → CB (F x))
    (h : HasConeSumAtMost CA r T) : HasConeSumAtMost CB r (F T) := by
  rcases h with ⟨f, hf, rfl⟩; exact ⟨fun a ↦ F (f a), fun a ↦ hF _ (hf a), (map_sum F f _).symm⟩

private lemma hasConeSumAtMost_equiv_iff {A : Type*} {B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {CA : A → Prop} {CB : B → Prop} {r : ℕ} {T : A} (E : A ≃+ B) (hE : ∀ x, CB (E x) ↔ CA x) :
    HasConeSumAtMost CB r (E T) ↔ HasConeSumAtMost CA r T :=
  ⟨fun h ↦ E.symm_apply_apply T ▸ hasConeSumAtMost_map E.symm.toAddMonoidHom
    (fun y hy ↦ (hE (E.symm y)).mp (by simpa using hy)) h,
    hasConeSumAtMost_map E.toAddMonoidHom fun x hx ↦ (hE x).mpr hx⟩

private lemma exists_fin_sum_iff_sum_le {ι : Type*} {A : Type*} [AddCommMonoid A] [Fintype ι]
    [Nonempty ι] {U : ι → Type*} {V : ι → Type*} (eval : ∀ i, U i → V i → A)
    (h0 : ∀ i, ∃ (u₀ : U i) (v₀ : V i), eval i u₀ v₀ = 0) (r : ℕ) (T : A) :
    (∃ (idx : Fin r → ι) (u : ∀ a, U (idx a)) (v : ∀ a, V (idx a)),
      ∑ a : Fin r, eval (idx a) (u a) (v a) = T) ↔
    ∃ cnt : ι → ℕ, (∑ i, cnt i ≤ r) ∧ ∃ (u : ∀ i, Fin (cnt i) → U i) (v : ∀ i, Fin (cnt i) → V i),
      ∑ i : ι, ∑ j : Fin (cnt i), eval i (u i j) (v i j) = T := by
  classical
  constructor
  · rintro ⟨idx, u, v, rfl⟩; let cnt : ι → ℕ := fun i ↦ Fintype.card {a : Fin r // idx a = i}
    have hcnt : ∑ i, cnt i ≤ r := le_of_eq ((Fintype.card_sigma.symm.trans
      (Fintype.card_congr (Equiv.sigmaFiberEquiv idx))).trans (Fintype.card_fin r))
    let e : ∀ i, Fin (cnt i) ≃ {a : Fin r // idx a = i} := fun i ↦ (Fintype.equivFin _).symm
    refine ⟨cnt, hcnt, fun i j ↦ (e i j).2 ▸ u (e i j).1, fun i j ↦ (e i j).2 ▸ v (e i j).1, ?_⟩
    have hterm (i) (j) : eval i ((e i j).2 ▸ u (e i j).1) ((e i j).2 ▸ v (e i j).1) =
        eval (idx (e i j).1) (u (e i j).1) (v (e i j).1) := by rcases e i j with ⟨a, rfl⟩; rfl
    simp_rw [hterm, (e _).sum_comp (fun x : {a // idx a = _} ↦ eval (idx x.1) (u x.1) (v x.1))]
    exact Fintype.sum_fiberwise idx fun a ↦ eval (idx a) (u a) (v a)
  · rintro ⟨cnt, hcnt, u, v, rfl⟩; obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨u₀, v₀, hp₀⟩ := h0 i₀
    let e : Fin (∑ i, cnt i) ≃ Σ i : ι, Fin (cnt i) := (Fintype.equivOfCardEq (by simp)).symm
    rcases hasConeSumAtMost_mono (C := fun x ↦ ∃ i u' v', eval i u' v' = x) ⟨i₀, u₀, v₀, hp₀⟩ hcnt
      ⟨fun a ↦ eval (e a).1 (u (e a).1 (e a).2) (v (e a).1 (e a).2), fun a ↦ ⟨(e a).1, _, _, rfl⟩,
        (e.sum_comp _).trans (Fintype.sum_sigma
          (f := fun x : Σ i, Fin (cnt i) ↦ eval x.1 (u x.1 x.2) (v x.1 x.2)))⟩ with ⟨f, hf, hT⟩
    choose idx u' v' hq using hf; exact ⟨idx, u', v', by simpa only [hq] using hT⟩

private lemma singleSlotInsertEquiv_tmul_tprod_extend {R : Type*} [CommSemiring R] {ι : Type*}
    [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (i : ι)
    (u : M i) (m : ∀ k : ({i}ᶜ : Set ι), M k) :
    singleSlotInsertEquiv R M i (u ⊗ₜ[R] tprod R m) = ⨂ₜ[R] k, extendSlot i u m k := by
  let f : ∀ k, M k := extendSlot i u m
  conv_lhs => rw [show u = f i from (extendSlot_self i u m).symm,
    show m = fun k : ({i}ᶜ : Set ι) ↦ f k.1 from funext fun k ↦ (extendSlot_ne i u m k).symm]
  exact singleSlotInsertEquiv_self_tmul_tprod (R := R) i f

private lemma subsetInsertEquiv_singleton_tmul {R : Type*} [CommSemiring R] {ι : Type*}
    [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (i : ι)
    (u : M i) (z : ⨂[R] k : ({i}ᶜ : Set ι), M k) :
    subsetInsertEquiv R M ({i} : Set ι)
      ((⨂ₜ[R] k : ({i} : Set ι), (Set.mem_singleton_iff.mp k.2).symm ▸ u) ⊗ₜ[R] z) =
      singleSlotInsertEquiv R M i (u ⊗ₜ[R] z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul, map_smul,
      singleSlotInsertEquiv_tmul_tprod_extend, show tprod R m = ⨂ₜ[R] k, m k from rfl,
      subsetInsertEquiv_tmul_tprod]
    refine congrArg (c • ·) (congrArg (tprod R) (funext fun k ↦ ?_))
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk, show k ∉ ({i} : Set ι) from hk, extendSlot]
  | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]

private lemma piFunEquiv_subsetInsertEquiv_tmul {R : Type*} [CommSemiring R] {ι : Type*}
    [Finite ι] {X : ι → Type*} [∀ i, Finite (X i)] (S : Set ι) [DecidablePred (· ∈ S)]
    (u : ⨂[R] i : S, (X i → R)) (v : ⨂[R] i : (Sᶜ : Set ι), (X i → R)) :
    piFunEquiv (R := R) X (subsetInsertEquiv R (fun i ↦ X i → R) S (u ⊗ₜ[R] v)) =
      fun x ↦ piFunEquiv (R := R) (fun i : S ↦ X i) u (fun i ↦ x i.1) *
        piFunEquiv (R := R) (fun i : (Sᶜ : Set ι) ↦ X i) v (fun i ↦ x i.1) := by
  cases nonempty_fintype ι; induction u using PiTensorProduct.induction_on with
  | smul_tprod cu mu =>
    induction v using PiTensorProduct.induction_on with
    | smul_tprod cv mv =>
      ext x; have hmu : tprod R mu = ⨂ₜ[R] i : S, mu i := rfl
      have hmv : tprod R mv = ⨂ₜ[R] j : (Sᶜ : Set ι), mv j := rfl
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, hmu, hmv, subsetInsertEquiv_tmul_tprod, piFunEquiv_tprod_apply]
      let g : ι → R := fun k ↦ if hk : k ∈ S then mu ⟨k, hk⟩ (x k) else mv ⟨k, hk⟩ (x k)
      have hprod : (∏ k : ι, g k) =
          (∏ i : S, mu i (x i.1)) * (∏ j : (Sᶜ : Set ι), mv j (x j.1)) := by
        rw [← (Equiv.Set.sumCompl S).prod_comp g, Fintype.prod_sum_type]
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [g, hi])
          (Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [g, show j ∉ S from hj])
      rw [Finset.prod_congr (s₁ := (Finset.univ : Finset ι)) (g := g) rfl fun k _ ↦ by
        by_cases hk : k ∈ S <;> simp [g, hk], hprod]; ring
    | add y z hy hz => ext x; simp [TensorProduct.tmul_add, hy, hz, mul_add]
  | add y z hy hz => ext x; simp [TensorProduct.add_tmul, hy, hz, add_mul]
section ModuleSliceRankDefs
variable (R : Type*) [CommSemiring R] {ι : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]
/-- `T : ⨂[R] i, M i` has slice rank `≤ 1` if `T = singleSlotInsertEquiv R M i (u ⊗ₜ w)`. -/
def IsSliceRankAtMostOne (T : ⨂[R] i, M i) : Prop := let _ : DecidableEq ι := Classical.decEq ι
  ∃ (i : ι) (u : M i) (w : ⨂[R] j : ({i}ᶜ : Set ι), M j),
    singleSlotInsertEquiv R M i (u ⊗ₜ[R] w) = T

theorem isSliceRankAtMostOne_def (T : ⨂[R] i, M i) : IsSliceRankAtMostOne R M T ↔
    let _ : DecidableEq ι := Classical.decEq ι; ∃ (i : ι) (u : M i) (w : ⨂[R] j : ({i}ᶜ : Set ι),
      M j), singleSlotInsertEquiv R M i (u ⊗ₜ[R] w) = T := Iff.rfl

/-- Predicate asserting that `T : ⨂[R] i, M i` is a sum of `r` single-slot tensor insertions. -/
def HasSliceRankAtMost (r : ℕ) (T : ⨂[R] i, M i) : Prop :=
  let _ : DecidableEq ι := Classical.decEq ι
  ∃ (idx : Fin r → ι) (u : ∀ a, M (idx a)) (w : ∀ a, ⨂[R] j : ({idx a}ᶜ : Set ι), M j),
    ∑ a : Fin r, singleSlotInsertEquiv R M (idx a) (u a ⊗ₜ[R] w a) = T

theorem hasSliceRankAtMost_def (r : ℕ) (T : ⨂[R] i, M i) : HasSliceRankAtMost R M r T ↔
    let _ : DecidableEq ι := Classical.decEq ι; ∃ (idx : Fin r → ι) (u : ∀ a, M (idx a))
      (w : ∀ a, ⨂[R] j : ({idx a}ᶜ : Set ι), M j),
      ∑ a : Fin r, singleSlotInsertEquiv R M (idx a) (u a ⊗ₜ[R] w a) = T := Iff.rfl

/-- Module-theoretic slice rank of `T : ⨂[R] i, M i`. -/
noncomputable def sliceRank (T : ⨂[R] i, M i) : ℕ := sInf {r | HasSliceRankAtMost R M r T}

theorem sliceRank_def (T : ⨂[R] i, M i) :
    sliceRank R M T = sInf {r | HasSliceRankAtMost R M r T} := Eq.symm rfl
end ModuleSliceRankDefs
section ModuleSliceRankSemiring
variable {R : Type*} [CommSemiring R] {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]
@[grind =] theorem isSliceRankAtMostOne_iff [DecidableEq ι] {T : ⨂[R] i, M i} :
    IsSliceRankAtMostOne R M T ↔ ∃ (i : ι) (u : M i) (w : ⨂[R] j : ({i}ᶜ : Set ι), M j),
      singleSlotInsertEquiv R M i (u ⊗ₜ[R] w) = T := by
  rw [isSliceRankAtMostOne_def]; exact Subsingleton.elim (Classical.decEq ι) ‹_› ▸ Iff.rfl

theorem isSliceRankAtMostOne_singleSlotInsertEquiv_tmul [DecidableEq ι] (i : ι) (u : M i)
    (w : ⨂[R] j : ({i}ᶜ : Set ι), M j) :
    IsSliceRankAtMostOne R M (singleSlotInsertEquiv R M i (u ⊗ₜ[R] w)) :=
  isSliceRankAtMostOne_iff.mpr ⟨i, u, w, rfl⟩

@[grind =] theorem hasSliceRankAtMost_iff [DecidableEq ι] {r : ℕ} {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M r T ↔ ∃ (idx : Fin r → ι) (u : ∀ a, M (idx a))
      (w : ∀ a, ⨂[R] j : ({idx a}ᶜ : Set ι), M j),
      ∑ a : Fin r, singleSlotInsertEquiv R M (idx a) (u a ⊗ₜ[R] w a) = T := by
  rw [hasSliceRankAtMost_def]; exact Subsingleton.elim (Classical.decEq ι) ‹_› ▸ Iff.rfl

private lemma hasSliceRankAtMost_iff_cone {r : ℕ} {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M r T ↔ HasConeSumAtMost (IsSliceRankAtMostOne R M) r T := by
  classical
  simp only [hasSliceRankAtMost_iff, HasConeSumAtMost, isSliceRankAtMostOne_iff]
  refine ⟨fun ⟨idx, u, w, h⟩ ↦ ⟨_, fun a ↦ ⟨idx a, u a, w a, rfl⟩, h⟩, fun ⟨f, hf, h⟩ ↦ ?_⟩
  choose idx u w hw using hf; exact ⟨idx, u, w, by simpa only [hw] using h⟩

@[simp] theorem hasSliceRankAtMost_zero_iff {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M 0 T ↔ T = 0 :=
  hasSliceRankAtMost_iff_cone.trans hasConeSumAtMost_zero_iff

@[simp] theorem hasSliceRankAtMost_one_iff {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M 1 T ↔ IsSliceRankAtMostOne R M T :=
  hasSliceRankAtMost_iff_cone.trans hasConeSumAtMost_one_iff

theorem HasSliceRankAtMost.add {r₁ r₂ : ℕ} {T₁ T₂ : ⨂[R] i, M i}
    (h₁ : HasSliceRankAtMost R M r₁ T₁) (h₂ : HasSliceRankAtMost R M r₂ T₂) :
    HasSliceRankAtMost R M (r₁ + r₂) (T₁ + T₂) := hasSliceRankAtMost_iff_cone.mpr
  (hasConeSumAtMost_add (hasSliceRankAtMost_iff_cone.mp h₁) (hasSliceRankAtMost_iff_cone.mp h₂))

theorem HasSliceRankAtMost.smul {r : ℕ} {T : ⨂[R] i, M i} (c : R)
    (hT : HasSliceRankAtMost R M r T) : HasSliceRankAtMost R M r (c • T) := by
  classical
  rcases hasSliceRankAtMost_iff.mp hT with ⟨idx, u, w, rfl⟩
  refine hasSliceRankAtMost_iff.mpr ⟨idx, fun a ↦ c • u a, w, ?_⟩; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by dsimp only; rw [← TensorProduct.smul_tmul', map_smul]

theorem HasSliceRankAtMost.map {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M i →ₗ[R] N i) {r : ℕ} {T : ⨂[R] i, M i} (hT : HasSliceRankAtMost R M r T) :
    HasSliceRankAtMost R N r (PiTensorProduct.map f T) := by
  classical
  rcases hasSliceRankAtMost_iff.mp hT with ⟨idx, u, w, rfl⟩
  refine hasSliceRankAtMost_iff.mpr ⟨idx, fun a ↦ f (idx a) (u a),
    fun a ↦ PiTensorProduct.map (fun j : ({idx a}ᶜ : Set ι) ↦ f j) (w a), ?_⟩
  rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [singleSlotInsertEquiv_map_apply, TensorProduct.map_tmul]

private lemma isSliceRankAtMostOne_braidCongr {ι₂ : Type*} {N : ι₂ → Type*}
    [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)] (σ : ι₂ ≃ ι) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j)
    {T : ⨂[R] i, M i} (hT : IsSliceRankAtMostOne R M T) :
    IsSliceRankAtMostOne R N (braidCongr R M N σ ϕ T) := by
  classical
  rcases isSliceRankAtMostOne_iff.mp hT with ⟨i, u, w, rfl⟩; clear hT
  obtain ⟨j₀, rfl⟩ := σ.surjective i
  let e : ({j₀}ᶜ : Set ι₂) ≃ ({σ j₀}ᶜ : Set ι) :=
    σ.subtypeEquiv fun _ ↦ by simp [σ.injective.eq_iff]
  refine isSliceRankAtMostOne_iff.mpr ⟨j₀, ϕ j₀ u, braidCongr R (fun k : ({σ j₀}ᶜ : Set ι) ↦ M k)
    (fun k : ({j₀}ᶜ : Set ι₂) ↦ N k) e (fun k ↦ ϕ k.1) w, ?_⟩
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    simp only [TensorProduct.tmul_smul, map_smul]; rw [singleSlotInsertEquiv_tmul_tprod_extend,
      show tprod R m = ⨂ₜ[R] k, m k from rfl, braidCongr_tprod (R := R) e (fun k ↦ ϕ k.1) m,
      singleSlotInsertEquiv_tmul_tprod_extend, braidCongr_tprod]
    refine congrArg (c • ·) (congrArg (tprod R) (funext fun j ↦ ?_))
    by_cases hj : j = j₀
    · subst hj; simp [extendSlot]
    · simp only [extendSlot, hj, show σ j ≠ σ j₀ from fun h ↦ hj (σ.injective h), ↓reduceDIte]; rfl
  | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]

theorem HasSliceRankAtMost.braidCongr {ι₂ : Type*} {N : ι₂ → Type*} [∀ j, AddCommMonoid (N j)]
    [∀ j, Module R (N j)] (σ : ι₂ ≃ ι) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j) {r : ℕ}
    {T : ⨂[R] i, M i} (hT : HasSliceRankAtMost R M r T) :
    HasSliceRankAtMost R N r (braidCongr R M N σ ϕ T) :=
  hasSliceRankAtMost_iff_cone.mpr (hasConeSumAtMost_map
    (PiTensorProduct.braidCongr R M N σ ϕ).toAddMonoidHom
    (fun _ ↦ isSliceRankAtMostOne_braidCongr σ ϕ) (hasSliceRankAtMost_iff_cone.mp hT))

@[simp] theorem sliceRank_zero : sliceRank R M 0 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasSliceRankAtMost_zero_iff.mpr rfl))

/-- Invariance of `PiTensorProduct.sliceRank` under `PiTensorProduct.braidCongr`. -/
@[simp] theorem sliceRank_braidCongr {ι₂ : Type*} {N : ι₂ → Type*} [∀ j, AddCommMonoid (N j)]
    [∀ j, Module R (N j)] (σ : ι₂ ≃ ι) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j) (T : ⨂[R] i, M i) :
    sliceRank R N (braidCongr R M N σ ϕ T) = sliceRank R M T :=
  csInf_congr_set fun _ ↦ ⟨fun h ↦ by
    have h' := h.braidCongr σ.symm
      (fun i ↦ (ϕ (σ.symm i)).symm.trans (LinearEquiv.castIndex R M (σ.apply_symm_apply i)))
    rwa [← braidCongr_symm, LinearEquiv.symm_apply_apply] at h', fun h ↦ h.braidCongr σ ϕ⟩

@[simp] theorem sliceRank_congr {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (e : ∀ i, M i ≃ₗ[R] N i) (T : ⨂[R] i, M i) : sliceRank R N (congr e T) = sliceRank R M T := by
  have heq : (braidCongr R M N (Equiv.refl ι) e).toLinearMap = (congr e).toLinearMap := by
    ext m; simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, congr_tprod]
    exact braidCongr_tprod (Equiv.refl ι) e m
  simpa using (congrArg (sliceRank R N) (DFunLike.congr_fun heq T)).symm.trans
    (sliceRank_braidCongr (Equiv.refl ι) e T)
variable [Nonempty ι]
@[simp] theorem isSliceRankAtMostOne_zero : IsSliceRankAtMostOne R M 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›; exact isSliceRankAtMostOne_iff.mpr ⟨i, 0, 0, by simp⟩

theorem isSliceRankAtMostOne_tprod (m : ∀ i, M i) : IsSliceRankAtMostOne R M (⨂ₜ[R] i, m i) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact isSliceRankAtMostOne_iff.mpr ⟨i, m i, _, singleSlotInsertEquiv_self_tmul_tprod i m⟩

theorem HasSliceRankAtMost.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : ⨂[R] i, M i}
    (hT : HasSliceRankAtMost R M r₁ T) : HasSliceRankAtMost R M r₂ T :=
  hasSliceRankAtMost_iff_cone.mpr
    (hasConeSumAtMost_mono isSliceRankAtMostOne_zero hr (hasSliceRankAtMost_iff_cone.mp hT))

/-- Coordinate-grouped characterization of `HasSliceRankAtMost` over a nonempty finite index. -/
theorem hasSliceRankAtMost_iff_sum_le [Fintype ι] [DecidableEq ι] {r : ℕ} {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M r T ↔ ∃ cnt : ι → ℕ, (∑ i, cnt i ≤ r) ∧
      ∃ (u : ∀ i, Fin (cnt i) → M i) (w : ∀ i, Fin (cnt i) → ⨂[R] j : ({i}ᶜ : Set ι), M j),
        ∑ i : ι, ∑ j : Fin (cnt i), singleSlotInsertEquiv R M i (u i j ⊗ₜ[R] w i j) = T :=
  hasSliceRankAtMost_iff.trans (exists_fin_sum_iff_sum_le
    (fun i u w ↦ singleSlotInsertEquiv R M i (u ⊗ₜ[R] w)) (fun _ ↦ ⟨0, 0, by simp⟩) r T)

theorem HasTensorRankAtMost.hasSliceRankAtMost {r : ℕ} {T : ⨂[R] i, M i}
    (hT : HasTensorRankAtMost R M r T) : HasSliceRankAtMost R M r T :=
  let ⟨f, hf⟩ := hT
  hf ▸ hasSliceRankAtMost_iff_cone.mpr ⟨_, fun a ↦ isSliceRankAtMostOne_tprod (f a), rfl⟩

theorem exists_hasSliceRankAtMost (T : ⨂[R] i, M i) : ∃ r : ℕ, HasSliceRankAtMost R M r T :=
  let ⟨r, hr⟩ := exists_hasTensorRankAtMost T; ⟨r, hr.hasSliceRankAtMost⟩

theorem sliceRank_le_iff {T : ⨂[R] i, M i} {r : ℕ} :
    sliceRank R M T ≤ r ↔ HasSliceRankAtMost R M r T :=
  ⟨fun h ↦ (Nat.sInf_mem (s := {k | HasSliceRankAtMost R M k T})
    (exists_hasSliceRankAtMost T)).mono h, fun h ↦ Nat.sInf_le h⟩

@[simp] theorem sliceRank_eq_zero_iff {T : ⨂[R] i, M i} : sliceRank R M T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, sliceRank_le_iff, hasSliceRankAtMost_zero_iff]

theorem sliceRank_add_le (T₁ T₂ : ⨂[R] i, M i) :
    sliceRank R M (T₁ + T₂) ≤ sliceRank R M T₁ + sliceRank R M T₂ :=
  sliceRank_le_iff.mpr ((sliceRank_le_iff.mp le_rfl).add (sliceRank_le_iff.mp le_rfl))

theorem sliceRank_smul_le (c : R) (T : ⨂[R] i, M i) : sliceRank R M (c • T) ≤ sliceRank R M T :=
  sliceRank_le_iff.mpr ((sliceRank_le_iff.mp le_rfl).smul c)

theorem sliceRank_map_le {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M i →ₗ[R] N i) (T : ⨂[R] i, M i) :
    sliceRank R N (PiTensorProduct.map f T) ≤ sliceRank R M T :=
  sliceRank_le_iff.mpr ((sliceRank_le_iff.mp le_rfl).map f)

theorem sliceRank_le_tensorRank (T : ⨂[R] i, M i) : sliceRank R M T ≤ tensorRank R M T :=
  sliceRank_le_iff.mpr ((tensorRank_le_iff.mp le_rfl).hasSliceRankAtMost)
end ModuleSliceRankSemiring
section ModuleSliceRankRingAndField
@[simp] theorem sliceRank_neg {R : Type*} {ι : Type*} [CommRing R] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (T : ⨂[R] i, M i) :
    sliceRank R M (-T) = sliceRank R M T :=
  csInf_congr_set fun _ ↦ ⟨fun h ↦ by simpa using h.smul (-1 : R),
    fun h ↦ by simpa using h.smul (-1 : R)⟩
variable {K : Type*} {ι : Type*} [Field K] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module K (V i)]
theorem sliceRank_smul_of_ne_zero {c : K} (hc : c ≠ 0) (T : ⨂[K] i, V i) :
    sliceRank K V (c • T) = sliceRank K V T :=
  csInf_congr_set fun _ ↦ ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Over a field `K`, `sliceRank K V T ≤ Module.finrank K (V i₀)` for finite-dimensional `V i₀`. -/
theorem sliceRank_le_finrank (i₀ : ι) [FiniteDimensional K (V i₀)] (T : ⨂[K] i, V i) :
    sliceRank K V T ≤ Module.finrank K (V i₀) := by
  classical
  have : Nonempty ι := ⟨i₀⟩; rw [sliceRank_le_iff, hasSliceRankAtMost_iff]
  let b := Module.finBasis K (V i₀); let W := ⨂[K] j : ({i₀}ᶜ : Set ι), V j
  let coordMap (a) : (V i₀ ⊗[K] W) →ₗ[K] W :=
    (TensorProduct.lid K W).toLinearMap.comp (TensorProduct.map (b.coord a) LinearMap.id)
  have hz (w : V i₀ ⊗[K] W) : ∑ a, b a ⊗ₜ[K] coordMap a w = w := TensorProduct.inductionOn w
    (fun x y ↦ by simp only [coordMap, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul]; exact congrArg (· ⊗ₜ[K] y) (b.sum_repr x))
    fun x y hx hy ↦ by simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
  exact ⟨fun _ ↦ i₀, b, fun a ↦ coordMap a ((singleSlotInsertEquiv K V i₀).symm T),
    by rw [← map_sum, hz]; exact LinearEquiv.apply_symm_apply _ T⟩
end ModuleSliceRankRingAndField
section CoordSliceRankDefs
variable (R : Type*) [CommSemiring R] {ι : Type*} (X : ι → Type*)
/-- Predicate asserting that `T : (∀ i, X i) → R` factors along a single coordinate `i : ι`. -/
def IsCoordSliceRankAtMostOne (T : (∀ i, X i) → R) : Prop :=
  ∃ (i : ι) (u : X i → R) (v : (∀ j : ({i}ᶜ : Set ι), X j) → R),
    T = fun x ↦ u (x i) * v (fun j ↦ x j.1)

theorem isCoordSliceRankAtMostOne_def (T : (∀ i, X i) → R) :
    IsCoordSliceRankAtMostOne R X T ↔
      ∃ (i : ι) (u : X i → R) (v : (∀ j : ({i}ᶜ : Set ι), X j) → R),
        T = fun x ↦ u (x i) * v (fun j ↦ x j.1) := Iff.rfl

/-- Predicate asserting that `T : (∀ i, X i) → R` is a sum of `r` coordinate slices. -/
def HasCoordSliceRankAtMost (r : ℕ) (T : (∀ i, X i) → R) : Prop :=
  ∃ (idx : Fin r → ι) (u : ∀ a, X (idx a) → R) (v : ∀ a, (∀ j : ({idx a}ᶜ : Set ι), X j) → R),
    T = fun x ↦ ∑ a : Fin r, u a (x (idx a)) * v a (fun j ↦ x j.1)

theorem hasCoordSliceRankAtMost_def (r : ℕ) (T : (∀ i, X i) → R) :
    HasCoordSliceRankAtMost R X r T ↔
      ∃ (idx : Fin r → ι) (u : ∀ a, X (idx a) → R)
        (v : ∀ a, (∀ j : ({idx a}ᶜ : Set ι), X j) → R),
        T = fun x ↦ ∑ a : Fin r, u a (x (idx a)) * v a (fun j ↦ x j.1) := Iff.rfl

/-- Coordinate slice rank of a multi-way array `T : (∀ i, X i) → R`. -/
noncomputable def coordSliceRank (T : (∀ i, X i) → R) : ℕ :=
  sInf {r | HasCoordSliceRankAtMost R X r T}

theorem coordSliceRank_def (T : (∀ i, X i) → R) :
    coordSliceRank R X T = sInf {r | HasCoordSliceRankAtMost R X r T} := Eq.symm rfl
end CoordSliceRankDefs
section CoordSliceRank
variable {R : Type*} [CommSemiring R] {ι : Type*} {X : ι → Type*}
@[grind =] theorem isCoordSliceRankAtMostOne_iff {T : (∀ i, X i) → R} :
    IsCoordSliceRankAtMostOne R X T ↔
      ∃ (i : ι) (u : X i → R) (v : (∀ j : ({i}ᶜ : Set ι), X j) → R),
        T = fun x ↦ u (x i) * v (fun j ↦ x j.1) := Iff.rfl

@[grind =] theorem hasCoordSliceRankAtMost_iff {r : ℕ} {T : (∀ i, X i) → R} :
    HasCoordSliceRankAtMost R X r T ↔ ∃ (idx : Fin r → ι) (u : ∀ a, X (idx a) → R)
      (v : ∀ a, (∀ j : ({idx a}ᶜ : Set ι), X j) → R),
      T = fun x ↦ ∑ a : Fin r, u a (x (idx a)) * v a (fun j ↦ x j.1) := Iff.rfl

private lemma hasCoordSliceRankAtMost_iff_cone {r : ℕ} {T : (∀ i, X i) → R} :
    HasCoordSliceRankAtMost R X r T ↔ HasConeSumAtMost (IsCoordSliceRankAtMostOne R X) r T := by
  simp only [hasCoordSliceRankAtMost_iff, HasConeSumAtMost, isCoordSliceRankAtMostOne_iff]
  refine ⟨fun ⟨idx, u, v, h⟩ ↦ ⟨fun a x ↦ u a (x (idx a)) * v a (fun j ↦ x j.1),
    fun a ↦ ⟨idx a, u a, v a, rfl⟩, by ext x; simp [h]⟩, fun ⟨f, hf, h⟩ ↦ ?_⟩
  choose idx u v hv using hf; exact ⟨idx, u, v, by rw [← h]; ext x; simp [hv]⟩

@[simp] theorem hasCoordSliceRankAtMost_zero_iff {T : (∀ i, X i) → R} :
    HasCoordSliceRankAtMost R X 0 T ↔ T = 0 :=
  hasCoordSliceRankAtMost_iff_cone.trans hasConeSumAtMost_zero_iff

theorem HasCoordSliceRankAtMost.add {r₁ r₂ : ℕ} {T₁ T₂ : (∀ i, X i) → R}
    (h₁ : HasCoordSliceRankAtMost R X r₁ T₁) (h₂ : HasCoordSliceRankAtMost R X r₂ T₂) :
    HasCoordSliceRankAtMost R X (r₁ + r₂) (T₁ + T₂) := hasCoordSliceRankAtMost_iff_cone.mpr
  (hasConeSumAtMost_add
    (hasCoordSliceRankAtMost_iff_cone.mp h₁) (hasCoordSliceRankAtMost_iff_cone.mp h₂))

theorem hasCoordSliceRankAtMost_iff_sum_le [Fintype ι] [Nonempty ι] {r : ℕ} {T : (∀ i, X i) → R} :
    HasCoordSliceRankAtMost R X r T ↔ ∃ cnt : ι → ℕ, (∑ i, cnt i ≤ r) ∧
      ∃ (u : ∀ i, Fin (cnt i) → X i → R)
        (v : ∀ i, Fin (cnt i) → ((∀ j : ({i}ᶜ : Set ι), X j) → R)),
        T = fun x ↦ ∑ i : ι, ∑ j : Fin (cnt i), u i j (x i) * v i j (fun k ↦ x k.1) := by
  let ev (i) (u : X i → R) (v : (∀ j : ({i}ᶜ : Set ι), X j) → R) (x : ∀ k, X k) :=
    u (x i) * v fun k ↦ x k.1
  refine (Iff.intro (fun ⟨idx, u, v, h⟩ ↦ ⟨idx, u, v, by ext x; simp [ev, h]⟩)
    fun ⟨idx, u, v, h⟩ ↦ ⟨idx, u, v, by rw [← h]; ext x; simp [ev]⟩).trans
    ((exists_fin_sum_iff_sum_le ev (fun _ ↦ ⟨0, 0, by ext; simp [ev]⟩) r T).trans
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ exists₂_congr fun _ _ ↦
        ⟨fun h ↦ by rw [← h]; ext x; simp [ev], fun h ↦ by ext x; simp [ev, h]⟩))

@[simp] theorem coordSliceRank_zero : coordSliceRank R X 0 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasCoordSliceRankAtMost_zero_iff.mpr rfl))

theorem coordSliceRank_le_card (i₀ : ι) [Fintype (X i₀)] (T : (∀ i, X i) → R) :
    coordSliceRank R X T ≤ Fintype.card (X i₀) := by
  classical
  let e : Fin (Fintype.card (X i₀)) ≃ X i₀ := (Fintype.equivFin (X i₀)).symm
  refine Nat.sInf_le ⟨fun _ ↦ i₀, fun a y ↦ if y = e a then 1 else 0,
    fun a z ↦ T (extendSlot i₀ (e a) z), funext fun x ↦ ?_⟩
  rw [Finset.sum_eq_single (e.symm (x i₀))]
  · simp [extendSlot_eta i₀ x]
  · intro a _ ha; simp [show x i₀ ≠ e a from fun h ↦ ha (e.injective (by simp [← h])).symm]
  · simp
variable [Finite ι] [∀ i, Finite (X i)]
private lemma piFunEquiv_singleSlotInsertEquiv_tmul [DecidableEq ι] (i : ι) (u : X i → R)
    (w : ⨂[R] j : ({i}ᶜ : Set ι), (X j → R)) :
    piFunEquiv (R := R) X (singleSlotInsertEquiv R (fun k ↦ X k → R) i (u ⊗ₜ[R] w)) =
      fun x ↦ u (x i) * piFunEquiv (R := R) (fun j : ({i}ᶜ : Set ι) ↦ X j) w (fun j ↦ x j.1) := by
  cases nonempty_fintype ι; let _ : Unique ({i} : Set ι) := ⟨⟨⟨i, rfl⟩⟩, fun y ↦ Subtype.ext y.2⟩
  rw [← subsetInsertEquiv_singleton_tmul (R := R) (M := fun k ↦ X k → R) i u w,
    piFunEquiv_subsetInsertEquiv_tmul]
  ext x; congr 1; rw [piFunEquiv_tprod_apply, Fintype.prod_unique]; rfl

theorem isCoordSliceRankAtMostOne_piFunEquiv_iff {T : ⨂[R] i, (X i → R)} :
    IsCoordSliceRankAtMostOne R X (piFunEquiv (R := R) X T) ↔
      IsSliceRankAtMostOne R (fun i ↦ X i → R) T := by
  classical
  rw [isCoordSliceRankAtMostOne_iff, isSliceRankAtMostOne_iff]; constructor
  · rintro ⟨i, u, v, hv⟩
    exact ⟨i, u, (piFunEquiv (R := R) (fun j : ({i}ᶜ : Set ι) ↦ X j)).symm v,
      (piFunEquiv (R := R) X).injective
        (by rw [piFunEquiv_singleSlotInsertEquiv_tmul, LinearEquiv.apply_symm_apply, hv])⟩
  · rintro ⟨i, u, w, rfl⟩
    exact ⟨i, u, piFunEquiv (R := R) _ w, piFunEquiv_singleSlotInsertEquiv_tmul i u w⟩

theorem hasCoordSliceRankAtMost_piFunEquiv_iff {r : ℕ} {T : ⨂[R] i, (X i → R)} :
    HasCoordSliceRankAtMost R X r (piFunEquiv (R := R) X T) ↔
      HasSliceRankAtMost R (fun i ↦ X i → R) r T :=
  hasCoordSliceRankAtMost_iff_cone.trans ((hasConeSumAtMost_equiv_iff
    (piFunEquiv (R := R) X).toAddEquiv fun _ ↦ isCoordSliceRankAtMostOne_piFunEquiv_iff).trans
    hasSliceRankAtMost_iff_cone.symm)

theorem hasSliceRankAtMost_piFunEquiv_symm_iff {r : ℕ} {f : (∀ i, X i) → R} :
    HasSliceRankAtMost R (fun i ↦ X i → R) r ((piFunEquiv (R := R) X).symm f) ↔
      HasCoordSliceRankAtMost R X r f := by
  rw [← hasCoordSliceRankAtMost_piFunEquiv_iff, LinearEquiv.apply_symm_apply]

@[simp] theorem coordSliceRank_piFunEquiv (T : ⨂[R] i, (X i → R)) :
    coordSliceRank R X (piFunEquiv (R := R) X T) = sliceRank R (fun i ↦ X i → R) T := by
  simp only [coordSliceRank_def, sliceRank_def, hasCoordSliceRankAtMost_piFunEquiv_iff]

@[simp] theorem sliceRank_piFunEquiv_symm (f : (∀ i, X i) → R) :
    sliceRank R (fun i ↦ X i → R) ((piFunEquiv (R := R) X).symm f) = coordSliceRank R X f := by
  rw [← coordSliceRank_piFunEquiv (T := (piFunEquiv (R := R) X).symm f),
    LinearEquiv.apply_symm_apply]

/-- Factorwise basis coordinates identify `coordSliceRank` with `sliceRank`. -/
theorem coordSliceRank_basis_piTensorProduct_equivFun {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (b : ∀ i, Module.Basis (X i) R (M i)) (T : ⨂[R] i, M i) :
    coordSliceRank R X ((Basis.piTensorProduct b).equivFun T) = sliceRank R M T := by
  cases nonempty_fintype ι; have hL : (Basis.piTensorProduct b).equivFun.toLinearMap =
      (piFunEquiv (R := R) X).toLinearMap.comp (congr (fun i ↦ (b i).equivFun)).toLinearMap := by
    ext m p; simp [Module.Basis.equivFun_apply, Basis.piTensorProduct_repr_tprod_apply]
  rw [show (Basis.piTensorProduct b).equivFun T = piFunEquiv (R := R) X
    (congr (fun i ↦ (b i).equivFun) T) from DFunLike.congr_fun hL T, coordSliceRank_piFunEquiv,
    sliceRank_congr]

theorem coordSliceRank_le_iff [Nonempty ι] {T : (∀ i, X i) → R} {r : ℕ} :
    coordSliceRank R X T ≤ r ↔ HasCoordSliceRankAtMost R X r T := by
  rw [← sliceRank_piFunEquiv_symm, sliceRank_le_iff, hasSliceRankAtMost_piFunEquiv_symm_iff]

@[simp] theorem coordSliceRank_eq_zero_iff [Nonempty ι] {T : (∀ i, X i) → R} :
    coordSliceRank R X T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, coordSliceRank_le_iff, hasCoordSliceRankAtMost_zero_iff]

theorem coordSliceRank_add_le [Nonempty ι] (T₁ T₂ : (∀ i, X i) → R) :
    coordSliceRank R X (T₁ + T₂) ≤ coordSliceRank R X T₁ + coordSliceRank R X T₂ := by
  simp only [← sliceRank_piFunEquiv_symm, map_add, sliceRank_add_le]
end CoordSliceRank
theorem coordSliceRank_smul_of_ne_zero {K : Type*} {ι : Type*} [Field K] {X : ι → Type*} {c : K}
    (hc : c ≠ 0) (T : (∀ i, X i) → K) : coordSliceRank K X (c • T) = coordSliceRank K X T := by
  have hsmul {d : K} {F : (∀ i, X i) → K} {r : ℕ} (h : HasCoordSliceRankAtMost K X r F) :
      HasCoordSliceRankAtMost K X r (d • F) := let ⟨idx, u, v, hF⟩ := h
    ⟨idx, fun a y ↦ d * u a y, v, by rw [hF]; ext x; simp [Finset.mul_sum, mul_assoc]⟩
  exact csInf_congr_set fun _ ↦
    ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using hsmul (d := c⁻¹) h, hsmul⟩

theorem hasCoordSliceRankAtMost_matrix_iff {K : Type*} [Field K] {m n : Type u} [Fintype n]
    (A : Matrix m n K) (r : ℕ) : HasCoordSliceRankAtMost K
      (Fin.cases (motive := fun _ ↦ Type u) m (Fin.cases (motive := fun _ ↦ Type u) n finZeroElim))
      r (fun x ↦ A (x 0) (x 1)) ↔ A.rank ≤ r := by
  let X : Fin 2 → Type u :=
    Fin.cases (motive := fun _ ↦ Type u) m (Fin.cases (motive := fun _ ↦ Type u) n finZeroElim)
  rw [Matrix.rank_le_iff_exists_eq_mul]; constructor
  · rintro ⟨idx, u, v, hA⟩
    have hk0 {z : Fin 2} (hz : z ≠ 1) : z = 0 :=
      by by_contra h; exact hz (Fin.eq_one_of_ne_zero z h)
    let L : Matrix m (Fin r) K := fun x₀ a ↦ if h : idx a = 0 then u a (h.symm ▸ x₀) else
      v a fun k ↦ cast (congrArg X (hk0 (Fin.eq_one_of_ne_zero (idx a) h ▸ k.2)).symm) x₀
    let R : Matrix (Fin r) n K := fun a x₁ ↦ if h : idx a = 0 then
      v a fun k ↦ cast (congrArg X (Fin.eq_one_of_ne_zero k.1 (h ▸ k.2)).symm) x₁ else
      u a ((Fin.eq_one_of_ne_zero (idx a) h).symm ▸ x₁)
    refine ⟨L, R, Matrix.ext fun x₀ x₁ ↦ ?_⟩
    have hx := congrFun hA (Fin.cases x₀ (Fin.cases x₁ finZeroElim)); change A x₀ x₁ = _ at hx
    rw [hx, Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [L, R]; generalize idx a = i, u a = ua, v a = va
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceDIte]; exact congrArg (ua x₀ * va ·)
        (funext fun ⟨k, hk⟩ ↦ by obtain rfl := Fin.eq_one_of_ne_zero k hk; rfl)
    · obtain rfl := Fin.eq_one_of_ne_zero i hi; simp only [one_ne_zero, ↓reduceDIte]; rw [mul_comm]
      exact congrArg (· * ua x₁) (congrArg va (funext fun ⟨k, hk⟩ ↦ by obtain rfl := hk0 hk; rfl))
  · rintro ⟨L, R, rfl⟩
    exact ⟨fun _ ↦ 0, fun a x₀ ↦ L x₀ a, fun a z ↦ R a (z ⟨1, by simp⟩),
      funext fun x ↦ Matrix.mul_apply (M := L) (N := R) (i := (x 0 : m)) (k := (x 1 : n))⟩

/-- Over a field `K`, the coordinate slice rank of `A : Matrix m n K` equals `A.rank`. -/
theorem coordSliceRank_matrix {K : Type*} [Field K] {m n : Type u} [Fintype n]
    (A : Matrix m n K) : coordSliceRank K
      (Fin.cases (motive := fun _ ↦ Type u) m (Fin.cases (motive := fun _ ↦ Type u) n finZeroElim))
      (fun x ↦ A (x 0) (x 1)) = A.rank :=
  le_antisymm (Nat.sInf_le ((hasCoordSliceRankAtMost_matrix_iff A _).mpr le_rfl))
    (le_csInf ⟨_, (hasCoordSliceRankAtMost_matrix_iff A _).mpr le_rfl⟩
      fun r hr ↦ (hasCoordSliceRankAtMost_matrix_iff A r).mp hr)
section PartitionRankDefs
variable (R : Type*) [CommSemiring R] {ι : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]
/-- `T : ⨂[R] i, M i` has partition rank `≤ 1` if it splits along some nontrivial `S : Set ι`. -/
def IsPartitionRankAtMostOne (T : ⨂[R] i, M i) : Prop :=
  ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧
    let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
    ∃ (u : ⨂[R] i : S, M i) (v : ⨂[R] i : (Sᶜ : Set ι), M i),
      subsetInsertEquiv R M S (u ⊗ₜ[R] v) = T

theorem isPartitionRankAtMostOne_def (T : ⨂[R] i, M i) : IsPartitionRankAtMostOne R M T ↔
    ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧ let _ := Classical.decPred (· ∈ S)
      ∃ (u : ⨂[R] i : S, M i) (v : ⨂[R] i : (Sᶜ : Set ι), M i),
        subsetInsertEquiv R M S (u ⊗ₜ[R] v) = T := Iff.rfl

/-- Predicate asserting that `T : ⨂[R] i, M i` is a sum of `r` tensors of partition rank `≤ 1`. -/
def HasPartitionRankAtMost (r : ℕ) (T : ⨂[R] i, M i) : Prop :=
  ∃ f : Fin r → ⨂[R] i, M i, (∀ a, IsPartitionRankAtMostOne R M (f a)) ∧ ∑ a : Fin r, f a = T

theorem hasPartitionRankAtMost_def (r : ℕ) (T : ⨂[R] i, M i) : HasPartitionRankAtMost R M r T ↔
    ∃ f : Fin r → ⨂[R] i, M i, (∀ a, IsPartitionRankAtMostOne R M (f a)) ∧ ∑ a, f a = T := Iff.rfl

/-- Module-theoretic partition rank of `T : ⨂[R] i, M i`. -/
noncomputable def partitionRank (T : ⨂[R] i, M i) : ℕ := sInf {r | HasPartitionRankAtMost R M r T}

theorem partitionRank_def (T : ⨂[R] i, M i) :
    partitionRank R M T = sInf {r | HasPartitionRankAtMost R M r T} := Eq.symm rfl
end PartitionRankDefs
section PartitionRank
variable {R : Type*} [CommSemiring R] {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]
section
variable [Nontrivial ι]
theorem IsSliceRankAtMostOne.isPartitionRankAtMostOne {T : ⨂[R] i, M i}
    (hT : IsSliceRankAtMostOne R M T) : IsPartitionRankAtMostOne R M T := by
  classical
  obtain ⟨i, u, w, rfl⟩ := isSliceRankAtMostOne_iff.mp hT; obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨{i}, ⟨i, rfl⟩, ⟨j, hj⟩, Subsingleton.elim (Classical.decPred (· ∈ ({i} : Set ι)))
    inferInstance ▸ ⟨_, w, subsetInsertEquiv_singleton_tmul i u w⟩⟩

theorem HasPartitionRankAtMost.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : ⨂[R] i, M i}
    (hT : HasPartitionRankAtMost R M r₁ T) : HasPartitionRankAtMost R M r₂ T :=
  hasConeSumAtMost_mono isSliceRankAtMostOne_zero.isPartitionRankAtMostOne hr hT

theorem HasSliceRankAtMost.hasPartitionRankAtMost {r : ℕ} {T : ⨂[R] i, M i}
    (hT : HasSliceRankAtMost R M r T) : HasPartitionRankAtMost R M r T :=
  hasConeSumAtMost_map (AddMonoidHom.id _) (fun _ ↦ IsSliceRankAtMostOne.isPartitionRankAtMostOne)
    (hasSliceRankAtMost_iff_cone.mp hT)

theorem exists_hasPartitionRankAtMost (T : ⨂[R] i, M i) : ∃ r : ℕ, HasPartitionRankAtMost R M r T :=
  let ⟨r, hr⟩ := exists_hasSliceRankAtMost T; ⟨r, hr.hasPartitionRankAtMost⟩

theorem partitionRank_le_iff {T : ⨂[R] i, M i} {r : ℕ} :
    partitionRank R M T ≤ r ↔ HasPartitionRankAtMost R M r T :=
  ⟨fun h ↦ (Nat.sInf_mem (s := {k | HasPartitionRankAtMost R M k T})
    (exists_hasPartitionRankAtMost T)).mono h, fun h ↦ Nat.sInf_le h⟩
end
/-- Rank hierarchy `partitionRank R M T ≤ sliceRank R M T` when `2 ≤ Fintype.card ι`. -/
theorem partitionRank_le_sliceRank [Fintype ι] (hι : 2 ≤ Fintype.card ι) (T : ⨂[R] i, M i) :
    partitionRank R M T ≤ sliceRank R M T := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact partitionRank_le_iff.mpr ((sliceRank_le_iff.mp le_rfl).hasPartitionRankAtMost)
end PartitionRank
section CoordPartitionRankDefs
variable (R : Type*) [CommSemiring R] {ι : Type*} (X : ι → Type*)
/-- Coordinate partition-rank-at-most-one predicate on `(∀ i, X i) → R`. -/
def IsCoordPartitionRankAtMostOne (T : (∀ i, X i) → R) : Prop :=
  ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∃ (u : (∀ i : S, X i) → R)
    (v : (∀ i : (Sᶜ : Set ι), X i) → R), T = fun x ↦ u (fun i ↦ x i.1) * v (fun i ↦ x i.1)

theorem isCoordPartitionRankAtMostOne_def (T : (∀ i, X i) → R) :
    IsCoordPartitionRankAtMostOne R X T ↔ ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∃ (u : (∀ i : S, X i) → R) (v : (∀ i : (Sᶜ : Set ι), X i) → R),
        T = fun x ↦ u (fun i ↦ x i.1) * v (fun i ↦ x i.1) := Iff.rfl

/-- Predicate asserting that `T : (∀ i, X i) → R` is a sum of `r` partition-rank-one arrays. -/
def HasCoordPartitionRankAtMost (r : ℕ) (T : (∀ i, X i) → R) : Prop :=
  ∃ f : Fin r → ((∀ i, X i) → R), (∀ a, IsCoordPartitionRankAtMostOne R X (f a)) ∧ ∑ a, f a = T

theorem hasCoordPartitionRankAtMost_def (r : ℕ) (T : (∀ i, X i) → R) :
    HasCoordPartitionRankAtMost R X r T ↔ ∃ f : Fin r → ((∀ i, X i) → R),
      (∀ a, IsCoordPartitionRankAtMostOne R X (f a)) ∧ ∑ a, f a = T := Iff.rfl

/-- Coordinate partition rank of `T : (∀ i, X i) → R`. -/
noncomputable def coordPartitionRank (T : (∀ i, X i) → R) : ℕ :=
  sInf {r | HasCoordPartitionRankAtMost R X r T}

theorem coordPartitionRank_def (T : (∀ i, X i) → R) :
    coordPartitionRank R X T = sInf {r | HasCoordPartitionRankAtMost R X r T} := Eq.symm rfl
end CoordPartitionRankDefs
section CoordPartitionRank
variable {R : Type*} [CommSemiring R] {ι : Type*} {X : ι → Type*}
@[grind =] theorem isCoordPartitionRankAtMostOne_iff {T : (∀ i, X i) → R} :
    IsCoordPartitionRankAtMostOne R X T ↔ ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∃ (u : (∀ i : S, X i) → R) (v : (∀ i : (Sᶜ : Set ι), X i) → R),
        T = fun x ↦ u (fun i ↦ x i.1) * v (fun i ↦ x i.1) := Iff.rfl

@[grind =] theorem hasCoordPartitionRankAtMost_iff {r : ℕ} {T : (∀ i, X i) → R} :
    HasCoordPartitionRankAtMost R X r T ↔ ∃ f : Fin r → ((∀ i, X i) → R),
      (∀ a, IsCoordPartitionRankAtMostOne R X (f a)) ∧ ∑ a, f a = T := Iff.rfl

@[simp] theorem hasCoordPartitionRankAtMost_zero_iff {T : (∀ i, X i) → R} :
    HasCoordPartitionRankAtMost R X 0 T ↔ T = 0 :=
  hasConeSumAtMost_zero_iff

@[simp] theorem coordPartitionRank_zero : coordPartitionRank R X 0 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasCoordPartitionRankAtMost_zero_iff.mpr rfl))
section
variable [Finite ι] [∀ i, Finite (X i)]
theorem isCoordPartitionRankAtMostOne_piFunEquiv_iff {T : ⨂[R] i, (X i → R)} :
    IsCoordPartitionRankAtMostOne R X (piFunEquiv (R := R) X T) ↔
      IsPartitionRankAtMostOne R (fun i ↦ X i → R) T := by
  rw [isCoordPartitionRankAtMostOne_iff, isPartitionRankAtMostOne_def]; constructor
  · rintro ⟨S, hS, hSc, u, v, huv⟩; let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
    exact ⟨S, hS, hSc, (piFunEquiv (R := R) (fun i : S ↦ X i)).symm u,
      (piFunEquiv (R := R) (fun i : (Sᶜ : Set ι) ↦ X i)).symm v, (piFunEquiv (R := R) X).injective
        (by rw [piFunEquiv_subsetInsertEquiv_tmul, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, huv])⟩
  · rintro ⟨S, hS, hSc, huv⟩; let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
    rcases huv with ⟨u, v, rfl⟩
    exact ⟨S, hS, hSc, piFunEquiv (R := R) _ u, piFunEquiv (R := R) _ v,
      piFunEquiv_subsetInsertEquiv_tmul S u v⟩

theorem hasCoordPartitionRankAtMost_piFunEquiv_iff {r : ℕ} {T : ⨂[R] i, (X i → R)} :
    HasCoordPartitionRankAtMost R X r (piFunEquiv (R := R) X T) ↔
      HasPartitionRankAtMost R (fun i ↦ X i → R) r T :=
  hasConeSumAtMost_equiv_iff (piFunEquiv (R := R) X).toAddEquiv
    fun _ ↦ isCoordPartitionRankAtMostOne_piFunEquiv_iff

theorem hasPartitionRankAtMost_piFunEquiv_symm_iff {r : ℕ} {f : (∀ i, X i) → R} :
    HasPartitionRankAtMost R (fun i ↦ X i → R) r ((piFunEquiv (R := R) X).symm f) ↔
      HasCoordPartitionRankAtMost R X r f := by
  rw [← hasCoordPartitionRankAtMost_piFunEquiv_iff, LinearEquiv.apply_symm_apply]

@[simp] theorem coordPartitionRank_piFunEquiv (T : ⨂[R] i, (X i → R)) :
    coordPartitionRank R X (piFunEquiv (R := R) X T) = partitionRank R (fun i ↦ X i → R) T := by
  simp only [coordPartitionRank_def, partitionRank_def, hasCoordPartitionRankAtMost_piFunEquiv_iff]

@[simp] theorem partitionRank_piFunEquiv_symm (f : (∀ i, X i) → R) :
    partitionRank R (fun i ↦ X i → R) ((piFunEquiv (R := R) X).symm f) = coordPartitionRank R X f :=
  by rw [← coordPartitionRank_piFunEquiv (T := (piFunEquiv (R := R) X).symm f),
      LinearEquiv.apply_symm_apply]

theorem coordPartitionRank_le_iff [Nontrivial ι] {T : (∀ i, X i) → R} {r : ℕ} :
    coordPartitionRank R X T ≤ r ↔ HasCoordPartitionRankAtMost R X r T := by
  rw [← partitionRank_piFunEquiv_symm, partitionRank_le_iff,
    hasPartitionRankAtMost_piFunEquiv_symm_iff]

@[simp] theorem coordPartitionRank_eq_zero_iff [Nontrivial ι] {T : (∀ i, X i) → R} :
    coordPartitionRank R X T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, coordPartitionRank_le_iff, hasCoordPartitionRankAtMost_zero_iff]
end
theorem coordPartitionRank_le_coordSliceRank [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    [∀ i, Finite (X i)] (T : (∀ i, X i) → R) :
    coordPartitionRank R X T ≤ coordSliceRank R X T := by
  rw [← partitionRank_piFunEquiv_symm, ← sliceRank_piFunEquiv_symm]
  exact partitionRank_le_sliceRank hι _

theorem coordSliceRank_le_tensorRank [Finite ι] [Nonempty ι] [∀ i, Finite (X i)]
    (T : (∀ i, X i) → R) :
    coordSliceRank R X T ≤ tensorRank R (fun i ↦ X i → R) ((piFunEquiv (R := R) X).symm T) := by
  rw [← sliceRank_piFunEquiv_symm]; exact sliceRank_le_tensorRank _
end CoordPartitionRank
/-- Predicate asserting that `S : Set (∀ i, X i)` is covered by `≤ r` coordinate hyperplanes. -/
def HasCoordSliceCoverAtMost {ι : Type*} (X : ι → Type*) (r : ℕ) (S : Set (∀ i, X i)) : Prop :=
  ∃ (idx : Fin r → ι) (val : ∀ a, X (idx a)), ∀ x ∈ S, ∃ a : Fin r, x (idx a) = val a

theorem hasCoordSliceCoverAtMost_def {ι : Type*} (X : ι → Type*) (r : ℕ)
    (S : Set (∀ i, X i)) : HasCoordSliceCoverAtMost X r S ↔
      ∃ (idx : Fin r → ι) (val : ∀ a, X (idx a)), ∀ x ∈ S, ∃ a : Fin r, x (idx a) = val a :=
  Iff.rfl

@[grind =] theorem hasCoordSliceCoverAtMost_iff {ι : Type*} {X : ι → Type*} {r : ℕ}
    {S : Set (∀ i, X i)} : HasCoordSliceCoverAtMost X r S ↔
      ∃ (idx : Fin r → ι) (val : ∀ a, X (idx a)), ∀ x ∈ S, ∃ a : Fin r, x (idx a) = val a :=
  Iff.rfl

@[simp] theorem hasCoordSliceCoverAtMost_zero_iff {ι : Type*} {X : ι → Type*}
    {S : Set (∀ i, X i)} : HasCoordSliceCoverAtMost X 0 S ↔ S = ∅ :=
  ⟨fun ⟨_, _, h⟩ ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    let ⟨a, _⟩ := h x hx; Fin.elim0 a, fun h ↦ h ▸ ⟨Fin.elim0, fun a ↦ a.elim0, by simp⟩⟩

theorem HasCoordSliceCoverAtMost.mono {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, Nonempty (X i)] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {S : Set (∀ i, X i)}
    (h : HasCoordSliceCoverAtMost X r₁ S) : HasCoordSliceCoverAtMost X r₂ S := by
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨v₀⟩ := ‹∀ i, Nonempty (X i)› i₀
    have hS : S = ∅ := hasCoordSliceCoverAtMost_zero_iff.mp h
    exact ⟨fun _ ↦ i₀, fun _ ↦ v₀, fun x hx ↦ (Set.notMem_empty x (hS ▸ hx)).elim⟩
  · rcases h with ⟨idx, val, hS⟩
    let f : Fin r₂ → Fin r₁ := fun a ↦ if ha : (a : ℕ) < r₁ then ⟨a, ha⟩ else ⟨0, hr₁⟩
    refine ⟨fun a ↦ idx (f a), fun a ↦ val (f a), fun x hx ↦ ?_⟩
    obtain ⟨a, ha⟩ := hS x hx
    have hfa : f ⟨a, lt_of_lt_of_le a.2 hr⟩ = a := Fin.ext (by simp [f, a.2])
    exact ⟨⟨a, lt_of_lt_of_le a.2 hr⟩, by dsimp only; rw [hfa]; exact ha⟩

/-- Minimum number of coordinate slices covering `S : Set (∀ i, X i)`. -/
noncomputable def minCoordSliceCover {ι : Type*} (X : ι → Type*) (S : Set (∀ i, X i)) : ℕ :=
  sInf {r | HasCoordSliceCoverAtMost X r S}

theorem minCoordSliceCover_def {ι : Type*} (X : ι → Type*) (S : Set (∀ i, X i)) :
    minCoordSliceCover X S = sInf {r | HasCoordSliceCoverAtMost X r S} := Eq.symm rfl

@[simp] theorem minCoordSliceCover_empty {ι : Type*} {X : ι → Type*} :
    minCoordSliceCover X ∅ = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasCoordSliceCoverAtMost_zero_iff.mpr rfl))

private lemma exists_hasCoordSliceCoverAtMost {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, Finite (X i)] (S : Set (∀ i, X i)) : ∃ r : ℕ, HasCoordSliceCoverAtMost X r S := by
  by_cases hE : ∃ i, IsEmpty (X i)
  · rcases hE with ⟨i, hi⟩; exact ⟨0, hasCoordSliceCoverAtMost_zero_iff.mpr
      (Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hi.false (x i))⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›; have := Fintype.ofFinite (X i₀)
    let e := (Fintype.equivFin (X i₀)).symm
    exact ⟨Fintype.card (X i₀), fun _ ↦ i₀, e, fun x _ ↦ ⟨e.symm (x i₀), by simp⟩⟩

theorem minCoordSliceCover_le_iff {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {S : Set (∀ i, X i)} {r : ℕ} :
    minCoordSliceCover X S ≤ r ↔ HasCoordSliceCoverAtMost X r S :=
  ⟨fun h ↦ (Nat.sInf_mem (s := {k | HasCoordSliceCoverAtMost X k S})
    (exists_hasCoordSliceCoverAtMost S)).mono h, fun h ↦ Nat.sInf_le h⟩

@[simp] theorem minCoordSliceCover_eq_zero_iff {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, Finite (X i)] {S : Set (∀ i, X i)} :
    minCoordSliceCover X S = 0 ↔ S = ∅ :=
  ⟨fun h ↦ hasCoordSliceCoverAtMost_zero_iff.mp
    (h ▸ Nat.sInf_mem (s := {k | HasCoordSliceCoverAtMost X k S})
      (exists_hasCoordSliceCoverAtMost S)), fun h ↦ h ▸ minCoordSliceCover_empty⟩

theorem HasCoordSliceCoverAtMost.hasCoordSliceRankAtMost {R : Type*} {ι : Type*} [CommSemiring R]
    {X : ι → Type*} {r : ℕ} {T : (∀ i, X i) → R}
    (hcov : HasCoordSliceCoverAtMost X r (Function.support T)) :
    HasCoordSliceRankAtMost R X r T := by
  classical
  induction r generalizing T with
  | zero =>
    exact (show T = 0 from funext fun x ↦ Classical.not_not.mp fun hx ↦ Set.notMem_empty x
      (hasCoordSliceCoverAtMost_zero_iff.mp hcov ▸ Function.mem_support.mpr hx)) ▸
      hasCoordSliceRankAtMost_zero_iff.mpr rfl
  | succ r ih =>
    rcases hcov with ⟨idx, val, hcov⟩
    let T₁ : (∀ i, X i) → R := fun x ↦ if x (idx 0) = val 0 then 0 else T x
    have hcov₁ : HasCoordSliceCoverAtMost X r (Function.support T₁) :=
      ⟨fun b ↦ idx b.succ, fun b ↦ val b.succ, fun x hx ↦ by
        obtain ⟨a, ha⟩ := hcov x (Function.mem_support.mpr fun h ↦ hx (by simp [T₁, h]))
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
        · exact (hx (by simp [T₁, ha])).elim
        · exact ⟨b, ha⟩⟩
    have hsum : (T₁ + fun x ↦ (if x (idx 0) = val 0 then 1 else 0) *
        T (extendSlot (idx 0) (val 0) fun j ↦ x j.1)) = T := funext fun x ↦ by
      by_cases hx : x (idx 0) = val 0
      · simp [T₁, hx, hx ▸ extendSlot_eta (idx 0) x]
      · simp [T₁, hx]
    exact hsum ▸ (ih hcov₁).add ⟨fun _ ↦ idx 0, fun _ y ↦ if y = val 0 then 1 else 0,
      fun _ z ↦ T (extendSlot (idx 0) (val 0) z), by ext; simp⟩

theorem coordSliceRank_le_minCoordSliceCover_support {R : Type*} {ι : Type*} [CommSemiring R]
    [Nonempty ι] {X : ι → Type*} [∀ i, Finite (X i)] (T : (∀ i, X i) → R) :
    coordSliceRank R X T ≤ minCoordSliceCover X (Function.support T) :=
  Nat.sInf_le (Nat.sInf_mem (s := {r | HasCoordSliceCoverAtMost X r (Function.support T)})
    (exists_hasCoordSliceCoverAtMost (Function.support T))).hasCoordSliceRankAtMost

private lemma finrank_le_card_pivots {K : Type*} {α : Type*} [Field K] [Fintype α] [LinearOrder α]
    (U : Submodule K (α → K)) [DecidablePred fun p : α ↦ ∃ f ∈ U, f p ≠ 0 ∧ ∀ y < p, f y = 0] :
    Module.finrank K U ≤
      (Finset.univ.filter fun p : α ↦ ∃ f ∈ U, f p ≠ 0 ∧ ∀ y < p, f y = 0).card := by
  let P := Finset.univ.filter fun p : α ↦ ∃ f ∈ U, f p ≠ 0 ∧ ∀ y < p, f y = 0
  let res : U →ₗ[K] (P → K) := ⟨⟨fun f p ↦ f.1 p.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine (LinearMap.finrank_le_finrank_of_injective (f := res) ?_).trans
    (by simp only [Module.finrank_pi, Fintype.card_coe]; exact le_rfl)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf; by_contra hf_ne
  have hex : ∃ x : α, f.1 x ≠ 0 := by
    by_contra hall; push Not at hall; exact hf_ne (Subtype.ext (funext hall))
  classical
  let S : Finset α := Finset.univ.filter fun x ↦ f.1 x ≠ 0
  have hS : S.Nonempty := let ⟨x, hx⟩ := hex; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  let p₀ := S.min' hS; have hp₀_ne : f.1 p₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hp₀_lt (y) (hy : y < p₀) : f.1 y = 0 := by
    by_contra h; exact not_le.mpr hy (Finset.min'_le S y (Finset.mem_filter.mpr ⟨by simp, h⟩))
  exact hp₀_ne (congrFun (LinearMap.mem_ker.mp hf)
    ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, f.1, f.2, hp₀_ne, hp₀_lt⟩⟩)

private def piSplitSlotEquiv {ι : Type*} [DecidableEq ι] (X : ι → Type*) (i : ι) :
    (X i × ∀ k : ({i}ᶜ : Set ι), X k) ≃ ∀ m, X m :=
  ⟨fun yw ↦ extendSlot i yw.1 yw.2, fun z ↦ (z i, fun k ↦ z k.1), fun yw ↦
    Prod.ext (extendSlot_self i yw.1 yw.2) (funext (extendSlot_ne i yw.1 yw.2)), extendSlot_eta i⟩

/-- **Sawin–Tao antichain slice-rank theorem**: if `Function.support T` is an antichain for the
product partial order, then `coordSliceRank K X T = minCoordSliceCover X (Function.support T)`. -/
theorem coordSliceRank_eq_minCoordSliceCover_of_isAntichain {K : Type*} {ι : Type*} [Field K]
    [Finite ι] [Nonempty ι] {X : ι → Type*} [∀ i, Finite (X i)] [∀ i, LinearOrder (X i)]
    {T : (∀ i, X i) → K} (hanti : IsAntichain (· ≤ ·) (Function.support T)) :
    coordSliceRank K X T = minCoordSliceCover X (Function.support T) := by
  classical
  cases nonempty_fintype ι; have : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  refine le_antisymm (coordSliceRank_le_minCoordSliceCover_support T) ?_
  rcases hasCoordSliceRankAtMost_iff_sum_le.mp
    ((coordSliceRank_le_iff (R := K) (X := X) (T := T)).mp le_rfl) with ⟨cnt, hcnt, u, v, hT⟩
  let Φ (i) : (X i → K) →ₗ[K] (Fin (cnt i) → K) :=
    ⟨⟨fun f j ↦ ∑ y, f y * u i j y, fun _ _ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by ext j; simp [mul_assoc, Finset.mul_sum]⟩
  let P (i) := Finset.univ.filter fun p ↦ ∃ f ∈ LinearMap.ker (Φ i), f p ≠ 0 ∧ ∀ y < p, f y = 0
  let Q (i) := Finset.univ \ P i; have hQ_le (i : ι) : (Q i).card ≤ cnt i := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Φ i); rw [Module.finrank_pi] at hrn
    have hran : Module.finrank K (LinearMap.range (Φ i)) ≤ cnt i :=
      (Submodule.finrank_le _).trans (by simp)
    have hpiv : Module.finrank K (LinearMap.ker (Φ i)) ≤ (P i).card :=
      finrank_le_card_pivots (LinearMap.ker (Φ i))
    have hsdiff : (Q i).card + (P i).card = Fintype.card (X i) := by
      simpa [Q] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P i))
    omega
  have hcover_mem (x) (hx : x ∈ Function.support T) : ∃ i : ι, x i ∈ Q i := by
    by_contra hno; push Not at hno; have hxP (i) : x i ∈ P i := by
      by_contra h; exact hno i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    choose f hfU hf_ne hf_lt using fun i ↦ (Finset.mem_filter.mp (hxP i)).2
    have hzero : (∑ z : ∀ i, X i, T z * ∏ i : ι, f i (z i)) = 0 := by
      simp_rw [hT, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← (piSplitSlotEquiv X i).sum_comp, Fintype.sum_prod_type]
      have hker : ∑ y : X i, f i y * u i j y = 0 := congrFun (LinearMap.mem_ker.mp (hfU i)) j
      rw [← zero_mul (∑ w : ∀ k : ({i}ᶜ : Set ι), X k, v i j w * ∏ k, f k.1 (w k)), ← hker,
        Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [piSplitSlotEquiv, Equiv.coe_fn_mk]; rw [extendSlot_self,
        funext (extendSlot_ne i y w), prod_compl_singleton _ i, extendSlot_self,
        Finset.prod_congr rfl fun k _ ↦ congrArg (f k.1) (extendSlot_ne i y w k)]; ring
    have hsingle : (∑ z : ∀ i, X i, T z * ∏ i : ι, f i (z i)) = T x * ∏ i : ι, f i (x i) := by
      refine Finset.sum_eq_single x (fun z _ hzx ↦ ?_) (by simp)
      by_contra hzne; have hfz (i : ι) : f i (z i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hzne) i (Finset.mem_univ i)
      exact hanti hx (Function.mem_support.mpr (left_ne_zero_of_mul hzne)) hzx.symm fun i ↦
        le_of_not_gt fun hlt ↦ hfz i (hf_lt i (z i) hlt)
    exact mul_ne_zero (Function.mem_support.mp hx)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf_ne i) (hsingle ▸ hzero)
  let e : Fin (∑ i : ι, (Q i).card) ≃ Σ i : ι, Q i := (Fintype.equivOfCardEq (by simp)).symm
  have hcov_s : HasCoordSliceCoverAtMost X (∑ i : ι, (Q i).card) (Function.support T) :=
    ⟨fun a ↦ (e a).1, fun a ↦ (e a).2.1, fun x hx ↦ let ⟨i, hi⟩ := hcover_mem x hx
      ⟨e.symm ⟨i, ⟨x i, hi⟩⟩, by dsimp only; rw [e.apply_symm_apply]⟩⟩
  exact (Nat.sInf_le hcov_s).trans ((Finset.sum_le_sum fun i _ ↦ hQ_le i).trans hcnt)

private lemma minCoordSliceCover_eq_two {ι : Type*} {X : ι → Type*} {S : Set (∀ i, X i)}
    (h2 : HasCoordSliceCoverAtMost X 2 S) (hex : ∀ (i : ι) (v : X i), ∃ x ∈ S, x i ≠ v)
    (hne : S.Nonempty) : minCoordSliceCover X S = 2 := by
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ fun r hr ↦ ?_)
  match r with
  | 0 => exact (hne.ne_empty (hasCoordSliceCoverAtMost_zero_iff.mp hr)).elim
  | 1 =>
    rcases hr with ⟨idx, val, h⟩; obtain ⟨x, hx, hne⟩ := hex (idx 0) (val 0)
    obtain ⟨a, ha⟩ := h x hx; exact (hne (Fin.eq_zero a ▸ ha)).elim
  | _ + 2 => omega

/-- Weight-one `3`-tensor on `Fin 3 → Fin 2`: antichain support with `coordSliceRank = 2`. -/
theorem coordSliceRank_antichain_fin_three_eq_two (K : Type*) [Field K] :
    let W : (Fin 3 → Fin 2) → K := fun x ↦ if (x 0).1 + (x 1).1 + (x 2).1 = 1 then 1 else 0
    IsAntichain (· ≤ ·) (Function.support W) ∧ coordSliceRank K (fun _ : Fin 3 ↦ Fin 2) W = 2 ∧
      minCoordSliceCover (fun _ : Fin 3 ↦ Fin 2) (Function.support W) = 2 := by
  intro W; let S : Set (Fin 3 → Fin 2) := {x | (x 0).1 + (x 1).1 + (x 2).1 = 1}
  have hsupp : Function.support W = S := by ext x; simp [W, S]
  have hanti : IsAntichain (· ≤ ·) (Function.support W) := fun x hx y hy ↦
    (by decide : ∀ a b : Fin 3 → Fin 2, a ∈ S → b ∈ S → a ≠ b → ¬ a ≤ b) x y (hsupp ▸ hx)
      (hsupp ▸ hy)
  have hex : ∀ (i : Fin 3) (v : Fin 2), ∃ x : Fin 3 → Fin 2, x ∈ S ∧ x i ≠ v := by decide
  have hmin : minCoordSliceCover (fun _ : Fin 3 ↦ Fin 2) (Function.support W) = 2 :=
    hsupp ▸ minCoordSliceCover_eq_two ⟨fun _ ↦ 0, fun a ↦ a, fun x _ ↦ ⟨x 0, rfl⟩⟩ hex
      ⟨![1, 0, 0], by decide⟩
  exact ⟨hanti, (coordSliceRank_eq_minCoordSliceCover_of_isAntichain hanti).trans hmin, hmin⟩

/-- All-ones array on `Fin 2 → Fin 2`: `coordSliceRank = 1 < 2 = minCoordSliceCover`. -/
theorem coordSliceRank_const_lt_minCoordSliceCover (K : Type*) [Field K] :
    let J : (Fin 2 → Fin 2) → K := fun _ ↦ 1
    coordSliceRank K (fun _ : Fin 2 ↦ Fin 2) J = 1 ∧
      minCoordSliceCover (fun _ : Fin 2 ↦ Fin 2) (Function.support J) = 2 := by
  intro J; have hrk_eq : coordSliceRank K (fun _ : Fin 2 ↦ Fin 2) J = 1 := le_antisymm
    (coordSliceRank_le_iff.mpr ⟨fun _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1, by ext; simp [J]⟩)
    (Nat.pos_of_ne_zero (coordSliceRank_eq_zero_iff.not.mpr fun h ↦
      one_ne_zero (congrFun h (fun _ ↦ 0))))
  have hex : ∀ (i : Fin 2) (v : Fin 2), ∃ x : Fin 2 → Fin 2, x i ≠ v := by decide
  have hsupp : Function.support J = Set.univ := by ext x; simp [J]
  rw [hsupp]; exact ⟨hrk_eq, minCoordSliceCover_eq_two ⟨fun _ ↦ 0, fun a ↦ a, fun x _ ↦ ⟨x 0, rfl⟩⟩
    (fun i v ↦ let ⟨x, hx⟩ := hex i v; ⟨x, trivial, hx⟩) Set.univ_nonempty⟩
end PiTensorProduct
