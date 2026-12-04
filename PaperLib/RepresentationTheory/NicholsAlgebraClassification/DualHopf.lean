module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.DualModule

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Group

/-!
# Graded Dual Braided Hopf Algebra on `YDDualHopf`

Continuing `DualModule`, this file constructs the `ℕ`-grading, degree-1 embedding/projection,
counit, and dual braided coproduct on `H = YDDualHopf K G M₁`:

1. **Degree grading**: `ydDualDegSpace K G M₁ j`, projection `ydDualDegProj`, YD submodule
   property, multiplicativity, finite decomposition, and `finrank K H_j = finrank K (B₁)_j`.
2. **Degree-1 maps and counit**: `ydDualEmbed₁ : M₁* →ₗ[K] H`, `ydDualProj₁ : H →ₗ[K] M₁*`,
   and `ydDualCounit : H →ₐ[K] K` (`f ↦ f(1)`).
3. **Dual braided coproduct**: `ydDualComul : H →ₐ[K] BraidedTensor K G H H`, characterized by
   `ydDualPair (ydDualComul f) a c = f(a * c)`, with counits, coassociativity, degree grading,
   and primitivity on `ydDualEmbed₁`.

## Main declarations

- `NicholsAlgebra.ydDualDegSpace`, `NicholsAlgebra.ydDualDegProj`,
  `NicholsAlgebra.finrank_ydDualDegSpace_eq`.
- `NicholsAlgebra.ydDualEmbed₁`, `NicholsAlgebra.ydDualProj₁`, `NicholsAlgebra.ydDualCounit`.
- `NicholsAlgebra.ydDualPair`, `NicholsAlgebra.ydDualPair3`, `NicholsAlgebra.ydDualComul`,
  `NicholsAlgebra.counitLeft_ydDualComul`, `NicholsAlgebra.counitRight_ydDualComul`,
  `NicholsAlgebra.btAssoc_btMapLin_ydDualComul`, `NicholsAlgebra.ydDualComul_degSpace_sum`,
  `NicholsAlgebra.ydDualComul_ydDualEmbed₁`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §3–§4.
-/

public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace)

namespace NicholsAlgebra

open scoped YDNichols

/-! ### 1. Degree Grading, Degree-1 Embedding/Projection, and Counit on `YDDualHopf` -/

section DualGradingAndCounit

variable {K G M₁ : Type*} [Field K] [Group G] [Fintype G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]

variable (K G M₁) in
/-- Homogeneous degree-`j` subspace of `YDDualHopf K G M₁`. -/
@[expose] noncomputable def ydDualDegSpace (j : ℕ) : Submodule K (YDDualHopf K G M₁) where
  carrier := {f | ∀ i : ℕ, i ≠ j → ∀ u ∈ ydDegSpace K G M₁ i, f.toDual u = 0}
  add_mem' hf hg i hij u hu := by simp [hf i hij u hu, hg i hij u hu]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c _ hf i hij u hu := by simp [hf i hij u hu]

theorem mem_ydDualDegSpace_iff {j : ℕ} {f : YDDualHopf K G M₁} :
    f ∈ ydDualDegSpace K G M₁ j ↔
      ∀ i : ℕ, i ≠ j → ∀ u ∈ ydDegSpace K G M₁ i, f.toDual u = 0 := Iff.rfl

variable (K G M₁) in
/-- Homogeneous degree-`j` projection `f ↦ f ∘ ydDegProj j` on `YDDualHopf K G M₁`. -/
@[expose] noncomputable def ydDualDegProj (j : ℕ) :
    YDDualHopf K G M₁ →ₗ[K] YDDualHopf K G M₁ where
  toFun f := ⟨f.toDual ∘ₗ ydDegProj K G M₁ j⟩
  map_add' _ _ := by ext u; simp
  map_smul' _ _ := by ext u; simp

@[simp] theorem ydDualDegProj_toDual (j : ℕ) (f : YDDualHopf K G M₁)
    (u : YDNicholsAlgebra K G M₁) :
    (ydDualDegProj K G M₁ j f).toDual u = f.toDual (ydDegProj K G M₁ j u) := rfl

theorem ydDualDegProj_mem (j : ℕ) (f : YDDualHopf K G M₁) :
    ydDualDegProj K G M₁ j f ∈ ydDualDegSpace K G M₁ j := fun i hij u hu ↦ by
  rw [ydDualDegProj_toDual, ydDegProj_of_mem_of_ne hij.symm hu, map_zero]

theorem ydDualDegProj_of_mem {j : ℕ} {f : YDDualHopf K G M₁}
    (hf : f ∈ ydDualDegSpace K G M₁ j) :
    ydDualDegProj K G M₁ j f = f := by
  ext u
  rw [ydDualDegProj_toDual]
  obtain ⟨s, _, hu⟩ := exists_finset_sum_ydDegProj u
  conv_lhs => rw [hu, map_sum, map_sum]
  conv_rhs => rw [hu, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [ydDegProj_of_mem (ydDegProj_mem_ydDegSpace i u)]
  · rw [ydDegProj_of_mem_of_ne (Ne.symm hij) (ydDegProj_mem_ydDegSpace i u), map_zero,
      hf i hij _ (ydDegProj_mem_ydDegSpace i u)]

theorem ydDualDegProj_of_mem_of_ne {i j : ℕ} (hij : i ≠ j) {f : YDDualHopf K G M₁}
    (hf : f ∈ ydDualDegSpace K G M₁ j) :
    ydDualDegProj K G M₁ i f = 0 := by
  ext u
  exact hf i hij _ (ydDegProj_mem_ydDegSpace i u)

theorem isYDSubmodule_ydDualDegSpace (j : ℕ) :
    IsYDSubmodule K G (ydDualDegSpace K G M₁ j) := by
  refine ⟨fun g f hf i hij u hu ↦ ?_, fun g f hf i hij u hu ↦ ?_⟩
  · rw [YDDualHopf.single_one_smul_apply]
    exact hf i hij _ ((isYDSubmodule_ydDegSpace i).1 g⁻¹ hu)
  · rw [YDDualHopf.toDual_weightProj, LinearMap.comp_apply]
    exact hf i hij _ ((isYDSubmodule_ydDegSpace i).2 g⁻¹ hu)

theorem one_mem_ydDualDegSpace :
    (1 : YDDualHopf K G M₁) ∈ ydDualDegSpace K G M₁ 0 := fun _ hi0 _ hu ↦
  ydCounit_eq_zero_of_mem_ydDegSpace hi0 hu

theorem mul_mem_ydDualDegSpace {j₁ j₂ : ℕ} {f g : YDDualHopf K G M₁}
    (hf : f ∈ ydDualDegSpace K G M₁ j₁) (hg : g ∈ ydDualDegSpace K G M₁ j₂) :
    f * g ∈ ydDualDegSpace K G M₁ (j₁ + j₂) := by
  intro i hij u hu
  rw [YDDualHopf.mul_toDual_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [ydComul_degSpace_sum hu, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkle : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfx := (isYDSubmodule_ydDualDegSpace j₁).2 x hf
  have hgx := (isYDSubmodule_ydDualDegSpace j₂).1 x hg
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
      btEval K G (weightProj K G (YDDualHopf K G M₁) x f).toDual
        (MonoidAlgebra.single x (1 : K) • g).toDual (degComp K G M₁ k (i - k) z) = 0 := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    | btmul_case a b =>
      rw [degComp_btmul, btEval_btmul]
      by_cases hkj : k = j₁
      · have hne : i - k ≠ j₂ := by omega
        rw [hgx (i - k) hne _ (ydDegProj_mem_ydDegSpace (i - k) b), mul_zero]
      · rw [hfx k hkj _ (ydDegProj_mem_ydDegSpace k a), zero_mul]
  exact hstep _

theorem exists_ydDualDegSpace_sum [Module.Finite K (YDNicholsAlgebra K G M₁)] :
    ∃ N : ℕ, (∀ j : ℕ, N ≤ j → ydDegSpace K G M₁ j = ⊥) ∧
      (∀ f : YDDualHopf K G M₁, f = ∑ j ∈ Finset.range N, ydDualDegProj K G M₁ j f) := by
  have hfin := exists_ydDegSpace_eq_bot_of_finite (K := K) (G := G) (V := M₁) inferInstance
  let S : Finset ℕ := hfin.toFinset
  let N : ℕ := S.sup id + 1
  have hbot : ∀ j : ℕ, N ≤ j → ydDegSpace K G M₁ j = ⊥ := fun j hj ↦ by
    by_contra hne
    have hle : j ≤ S.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hne)
    omega
  refine ⟨N, hbot, fun f ↦ ?_⟩
  ext u
  rw [YDDualHopf.toDual_sum, LinearMap.sum_apply]
  simp_rw [ydDualDegProj_toDual, ← map_sum]
  congr 1
  obtain ⟨s, _, hu⟩ := exists_finset_sum_ydDegProj u
  conv_lhs => rw [hu]
  have hzero : ∀ i : ℕ, i ∉ Finset.range N → ydDegProj K G M₁ i u = 0 := fun i hi ↦ by
    have hm := ydDegProj_mem_ydDegSpace i u
    rwa [hbot i (by simpa [Finset.mem_range] using hi), Submodule.mem_bot] at hm
  have hzero2 : ∀ j : ℕ, j ∉ s → ydDegProj K G M₁ j u = 0 := fun j hj ↦ by
    conv_lhs => rw [hu, map_sum]
    exact Finset.sum_eq_zero fun i hi ↦
      ydDegProj_of_mem_of_ne (m := j) (n := i) (by intro heq; subst heq; exact hj hi)
        (ydDegProj_mem_ydDegSpace i u)
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.range N))
      (fun i _ hi ↦ hzero2 i hi)]
  exact (Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := Finset.range N))
    (fun i _ hi ↦ hzero i hi)).symm

variable (K G M₁) in
/-- Equivalence `ydDualDegSpace K G M₁ j ≃ₗ[K] Module.Dual K (ydDegSpace K G M₁ j)`. -/
@[expose] noncomputable def ydDualDegEquiv (j : ℕ) :
    ydDualDegSpace K G M₁ j ≃ₗ[K] Module.Dual K (ydDegSpace K G M₁ j) := by
  let toF : ydDualDegSpace K G M₁ j →ₗ[K] Module.Dual K (ydDegSpace K G M₁ j) :=
    { toFun := fun f ↦ f.1.toDual ∘ₗ (ydDegSpace K G M₁ j).subtype
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
  let invF : Module.Dual K (ydDegSpace K G M₁ j) →ₗ[K] ydDualDegSpace K G M₁ j :=
    { toFun := fun φ ↦
        ⟨⟨φ ∘ₗ LinearMap.codRestrict (ydDegSpace K G M₁ j) (ydDegProj K G M₁ j)
          (fun u ↦ ydDegProj_mem_ydDegSpace j u)⟩,
        fun i hij u hu ↦ by
          change φ ⟨ydDegProj K G M₁ j u, _⟩ = 0
          have hz : (⟨ydDegProj K G M₁ j u, ydDegProj_mem_ydDegSpace j u⟩ :
              ydDegSpace K G M₁ j) = 0 := Subtype.ext (ydDegProj_of_mem_of_ne hij.symm hu)
          rw [hz, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (YDDualHopf.ext (LinearMap.ext fun _ ↦ rfl))
      map_smul' := fun _ _ ↦ Subtype.ext (YDDualHopf.ext (LinearMap.ext fun _ ↦ rfl)) }
  refine LinearEquiv.ofLinearMap toF invF (LinearMap.ext fun φ ↦ ?_) (LinearMap.ext fun f ↦ ?_)
  · ext u; change φ ⟨ydDegProj K G M₁ j u.1, _⟩ = φ u
    congr 1; exact Subtype.ext (ydDegProj_of_mem u.2)
  · refine Subtype.ext (YDDualHopf.ext (LinearMap.ext fun u ↦ ?_))
    change f.1.toDual (ydDegProj K G M₁ j u) = f.1.toDual u
    exact congrArg (fun x : YDDualHopf K G M₁ ↦ x.toDual u) (ydDualDegProj_of_mem f.2)

@[simp] theorem ydDualDegEquiv_apply (j : ℕ) (f : ydDualDegSpace K G M₁ j)
    (u : ydDegSpace K G M₁ j) :
    ydDualDegEquiv K G M₁ j f u = f.1.toDual u.1 := rfl

theorem finrank_ydDualDegSpace_eq [Module.Finite K (YDNicholsAlgebra K G M₁)] (j : ℕ) :
    Module.finrank K (ydDualDegSpace K G M₁ j) = Module.finrank K (ydDegSpace K G M₁ j) := by
  let _ : AddCommGroup (ydDegSpace K G M₁ j) := Module.addCommMonoidToAddCommGroup K
  let _ : Module.Finite K (ydDegSpace K G M₁ j) :=
    Module.Finite.of_surjective
      (LinearMap.codRestrict (ydDegSpace K G M₁ j) (ydDegProj K G M₁ j)
        (fun u ↦ ydDegProj_mem_ydDegSpace j u))
      (fun u ↦ ⟨u.1, Subtype.ext (ydDegProj_of_mem u.2)⟩)
  rw [(ydDualDegEquiv K G M₁ j).finrank_eq, Subspace.dual_finrank_eq]

variable (K G M₁) in
/-- Linear equivalence `M₁ ≃ₗ[K] ydDegSpace K G M₁ 1` induced by `ydι`. -/
@[expose] noncomputable def ydDegOneEquiv : M₁ ≃ₗ[K] ydDegSpace K G M₁ 1 :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (ydDegSpace K G M₁ 1) (ydι K G M₁) (fun x ↦ ydι_mem_ydDegSpace x))
    ⟨fun _ _ h ↦ ydι_injective (congrArg Subtype.val h), fun ⟨b, hb⟩ ↦ by
      let _ := YetterDrinfeldModule.toBraidedVectorSpace K G M₁
      have hmem : b ∈ LinearMap.range (BraidedNicholsAlgebra.ι K M₁) := by
        rwa [← degSpace_one_eq_range_ι]
      obtain ⟨x, hx⟩ := hmem
      exact ⟨x, Subtype.ext hx⟩⟩

omit [Fintype G] in
@[simp] theorem ydDegOneEquiv_apply (x : M₁) :
    (ydDegOneEquiv K G M₁ x).1 = ydι K G M₁ x := rfl

omit [Fintype G] in
@[simp] theorem ydι_ydDegOneEquiv_symm (b : ydDegSpace K G M₁ 1) :
    ydι K G M₁ ((ydDegOneEquiv K G M₁).symm b) = b.1 :=
  congrArg Subtype.val ((ydDegOneEquiv K G M₁).apply_symm_apply b)

variable (K G M₁) in
/-- Degree-1 embedding `M₁* →ₗ[K] YDDualHopf K G M₁` supported on degree 1 of `B₁`. -/
@[expose] noncomputable def ydDualEmbed₁ : Module.Dual K M₁ →ₗ[K] YDDualHopf K G M₁ where
  toFun φ := ⟨φ ∘ₗ (ydDegOneEquiv K G M₁).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (ydDegSpace K G M₁ 1) (ydDegProj K G M₁ 1)
      (fun u ↦ ydDegProj_mem_ydDegSpace 1 u)⟩
  map_add' _ _ := by ext u; rfl
  map_smul' _ _ := by ext u; rfl

variable (K G M₁) in
/-- Degree-1 projection `YDDualHopf K G M₁ →ₗ[K] M₁*`, `f ↦ f ∘ ydι`. -/
@[expose] noncomputable def ydDualProj₁ : YDDualHopf K G M₁ →ₗ[K] Module.Dual K M₁ where
  toFun f := f.toDual ∘ₗ ydι K G M₁
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

@[simp] theorem ydDualEmbed₁_toDual_ι (φ : Module.Dual K M₁) (x : M₁) :
    (ydDualEmbed₁ K G M₁ φ).toDual (ydι K G M₁ x) = φ x := by
  change φ ((ydDegOneEquiv K G M₁).symm ⟨ydDegProj K G M₁ 1 (ydι K G M₁ x), _⟩) = φ x
  congr 1
  have h : (⟨ydDegProj K G M₁ 1 (ydι K G M₁ x), ydDegProj_mem_ydDegSpace 1 _⟩ :
      ydDegSpace K G M₁ 1) = ydDegOneEquiv K G M₁ x :=
    Subtype.ext (ydDegProj_of_mem (ydι_mem_ydDegSpace x))
  rw [h, LinearEquiv.symm_apply_apply]

theorem ydDualEmbed₁_mem_ydDualDegSpace (φ : Module.Dual K M₁) :
    ydDualEmbed₁ K G M₁ φ ∈ ydDualDegSpace K G M₁ 1 := fun i hi1 u hu ↦ by
  change φ ((ydDegOneEquiv K G M₁).symm ⟨ydDegProj K G M₁ 1 u, _⟩) = 0
  have h : (⟨ydDegProj K G M₁ 1 u, ydDegProj_mem_ydDegSpace 1 u⟩ : ydDegSpace K G M₁ 1) = 0 :=
    Subtype.ext (ydDegProj_of_mem_of_ne hi1.symm hu)
  rw [h, map_zero, map_zero]

@[simp] theorem ydDualProj₁_apply (f : YDDualHopf K G M₁) (x : M₁) :
    ydDualProj₁ K G M₁ f x = f.toDual (ydι K G M₁ x) := rfl

@[simp] theorem ydDualProj₁_ydDualEmbed₁ (φ : Module.Dual K M₁) :
    ydDualProj₁ K G M₁ (ydDualEmbed₁ K G M₁ φ) = φ := by
  ext x; exact ydDualEmbed₁_toDual_ι φ x

theorem ydDualProj₁_eq_zero_of_mem_ydDualDegSpace {j : ℕ} (hj1 : j ≠ 1) {f : YDDualHopf K G M₁}
    (hf : f ∈ ydDualDegSpace K G M₁ j) : ydDualProj₁ K G M₁ f = 0 := by
  ext x; exact hf 1 hj1.symm _ (ydι_mem_ydDegSpace x)

theorem ydDualEmbed₁_single_one_smul (g : G) (φ : Module.Dual K M₁) :
    ydDualEmbed₁ K G M₁ (MonoidAlgebra.single g (1 : K) • φ) =
      MonoidAlgebra.single g (1 : K) • ydDualEmbed₁ K G M₁ φ := by
  ext u
  obtain ⟨s, _, hu⟩ := exists_finset_sum_ydDegProj u
  rw [hu, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi1 : i = 1
  · subst hi1
    obtain ⟨x, hx⟩ := (ydDegOneEquiv K G M₁).surjective ⟨_, ydDegProj_mem_ydDegSpace 1 u⟩
    have hx' : ydι K G M₁ x = ydDegProj K G M₁ 1 u := congrArg Subtype.val hx
    rw [← hx', ydDualEmbed₁_toDual_ι, YDDualHopf.single_one_smul_apply, yd_single_one_smul_ι,
      ydDualEmbed₁_toDual_ι, ydDual_single_one_smul]
  · rw [ydDualEmbed₁_mem_ydDualDegSpace _ i hi1 _ (ydDegProj_mem_ydDegSpace i u),
      (isYDSubmodule_ydDualDegSpace 1).1 g (ydDualEmbed₁_mem_ydDualDegSpace φ) i hi1 _
        (ydDegProj_mem_ydDegSpace i u)]

theorem ydDualEmbed₁_mem_weightSpace {x : G} {φ : Module.Dual K M₁}
    (hφ : φ ∈ weightSpace K G (Module.Dual K M₁) x) :
    ydDualEmbed₁ K G M₁ φ ∈ weightSpace K G (YDDualHopf K G M₁) x := by
  refine YDDualHopf.mem_weightSpace_iff.mpr fun g hgx u hu ↦ ?_
  obtain ⟨s, _, hsum⟩ := exists_finset_sum_ydDegProj u
  have h1 : ydDegProj K G M₁ 1 u ∈ weightSpace K G (YDNicholsAlgebra K G M₁) g := by
    have hcomm := (isYDSubmodule_ydDegSpace (K := K) (G := G) (V := M₁) 1)
    rw [← weightProj_of_mem hu]
    have hstep : ∀ i : ℕ, ydDegProj K G M₁ 1 (weightProj K G (YDNicholsAlgebra K G M₁) g
        (ydDegProj K G M₁ i u)) ∈ weightSpace K G (YDNicholsAlgebra K G M₁) g := fun i ↦ by
      by_cases hi1 : i = 1
      · subst hi1
        rw [ydDegProj_of_mem (hcomm.2 g (ydDegProj_mem_ydDegSpace 1 u))]
        exact weightProj_mem_weightSpace g _
      · rw [ydDegProj_of_mem_of_ne (Ne.symm hi1)
          ((isYDSubmodule_ydDegSpace i).2 g (ydDegProj_mem_ydDegSpace i u))]
        exact Submodule.zero_mem _
    rw [hsum, map_sum, map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ hstep i
  obtain ⟨v, hv⟩ := (ydDegOneEquiv K G M₁).surjective ⟨_, ydDegProj_mem_ydDegSpace 1 u⟩
  have hv' : ydι K G M₁ v = ydDegProj K G M₁ 1 u := congrArg Subtype.val hv
  have hvw : v ∈ weightSpace K G M₁ g := by
    rw [← hv'] at h1
    have hproj : ydι K G M₁ (weightProj K G M₁ g v) = ydι K G M₁ v := by
      have hlin := (TauCeti.Comodule.Hom.ofMapWeightSpace (ydι K G M₁)
        (fun k _ hk ↦ ydι_mem_weightSpace hk)).map_weightProj g v
      rw [← TauCeti.Comodule.Hom.coe_toLinearMap,
        TauCeti.Comodule.Hom.ofMapWeightSpace_toLinearMap] at hlin
      rw [hlin, weightProj_of_mem h1]
    rw [← ydι_injective hproj]
    exact weightProj_mem_weightSpace g v
  have hval : (ydDualEmbed₁ K G M₁ φ).toDual u = φ v := by
    rw [← ydDualDegProj_of_mem (ydDualEmbed₁_mem_ydDualDegSpace φ), ydDualDegProj_toDual, ← hv',
      ydDualEmbed₁_toDual_ι]
  rw [hval]
  exact ydDual_apply_eq_zero_of_ne_inv hφ hvw hgx

theorem ydDualProj₁_single_one_smul (g : G) (f : YDDualHopf K G M₁) :
    ydDualProj₁ K G M₁ (MonoidAlgebra.single g (1 : K) • f) =
      MonoidAlgebra.single g (1 : K) • ydDualProj₁ K G M₁ f := by
  ext x
  rw [ydDualProj₁_apply, YDDualHopf.single_one_smul_apply, yd_single_one_smul_ι,
    ydDual_single_one_smul, ydDualProj₁_apply]

theorem ydDualProj₁_mem_weightSpace {x : G} {f : YDDualHopf K G M₁}
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) x) :
    ydDualProj₁ K G M₁ f ∈ weightSpace K G (Module.Dual K M₁) x :=
  mem_weightSpace_ydDual_iff.mpr fun _ hgx _ hv ↦
    YDDualHopf.toDual_eq_zero_of_ne_inv hf (ydι_mem_weightSpace hv) hgx

variable (K G M₁) in
/-- Counit `ε_H : YDDualHopf K G M₁ →ₐ[K] K`, `f ↦ f(1)`. -/
@[expose] noncomputable def ydDualCounit : YDDualHopf K G M₁ →ₐ[K] K where
  toFun f := f.toDual 1
  map_one' := by simp
  map_mul' f g := by
    rw [YDDualHopf.mul_toDual_apply, map_one, BraidedTensor.one_def]
    have hterm : ∀ x : G, btEval K G (weightProj K G (YDDualHopf K G M₁) x f).toDual
        (MonoidAlgebra.single x (1 : K) • g).toDual (BraidedTensor.btmul 1 1) =
        (weightProj K G (YDDualHopf K G M₁) x f).toDual 1 * g.toDual 1 := fun x ↦ by
      rw [btEval_btmul, YDDualHopf.single_one_smul_apply, IsYDAlgebra.smul_one]
    simp_rw [hterm, ← Finset.sum_mul, ← LinearMap.sum_apply, ← YDDualHopf.toDual_sum,
      ydSum_weightProj]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp

@[simp] theorem ydDualCounit_apply (f : YDDualHopf K G M₁) :
    ydDualCounit K G M₁ f = f.toDual 1 := rfl

theorem ydDualCounit_single_one_smul (g : G) (f : YDDualHopf K G M₁) :
    ydDualCounit K G M₁ (MonoidAlgebra.single g (1 : K) • f) = ydDualCounit K G M₁ f := by
  rw [ydDualCounit_apply, YDDualHopf.single_one_smul_apply, IsYDAlgebra.smul_one,
    ydDualCounit_apply]

theorem ydDualCounit_eq_zero_of_mem_weightSpace {x : G} (hx : x ≠ 1) {f : YDDualHopf K G M₁}
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) x) : ydDualCounit K G M₁ f = 0 :=
  YDDualHopf.toDual_eq_zero_of_ne_inv hf (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G))
    (fun h ↦ hx (inv_eq_one.mp h.symm))

theorem ydDualCounit_ydDualEmbed₁ (φ : Module.Dual K M₁) :
    ydDualCounit K G M₁ (ydDualEmbed₁ K G M₁ φ) = 0 :=
  ydDualEmbed₁_mem_ydDualDegSpace φ 0 (by decide) 1 one_mem_ydDegSpace

theorem ydDualProj₁_embed₁_mul (φ : Module.Dual K M₁) (f : YDDualHopf K G M₁) :
    ydDualProj₁ K G M₁ (ydDualEmbed₁ K G M₁ φ * f) = ydDualCounit K G M₁ f • φ := by
  ext v
  rw [ydDualProj₁_apply, YDDualHopf.mul_toDual_apply, ydComul_ι, LinearMap.smul_apply,
    smul_eq_mul]
  have hterm : ∀ x : G, btEval K G
      (weightProj K G (YDDualHopf K G M₁) x (ydDualEmbed₁ K G M₁ φ)).toDual
      (MonoidAlgebra.single x (1 : K) • f).toDual
      (BraidedTensor.btmul (ydι K G M₁ v) 1 + BraidedTensor.btmul 1 (ydι K G M₁ v)) =
      (weightProj K G (YDDualHopf K G M₁) x (ydDualEmbed₁ K G M₁ φ)).toDual (ydι K G M₁ v) *
        f.toDual 1 := fun x ↦ by
    have hdeg := (isYDSubmodule_ydDualDegSpace 1).2 x (ydDualEmbed₁_mem_ydDualDegSpace φ)
    rw [map_add, btEval_btmul, btEval_btmul, hdeg 0 (by decide) 1 one_mem_ydDegSpace, zero_mul,
      add_zero, YDDualHopf.single_one_smul_apply, IsYDAlgebra.smul_one]
  simp_rw [hterm, ← Finset.sum_mul, ← LinearMap.sum_apply, ← YDDualHopf.toDual_sum,
    ydSum_weightProj, ydDualEmbed₁_toDual_ι, ydDualCounit_apply, mul_comm]

end DualGradingAndCounit

/-! ### 2. Dual Braided Coproduct `ydDualComul` -/

section DualCoproduct

variable {K G M₁ : Type*} [Field K] [Group G] [Fintype G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]

variable (K G M₁) in
/-- Pairing `(H ⊗_c H) → B₁ → B₁ → K`, `(f₁ ⊗ f₂, a, b) ↦ ∑_x (wt_x f₁)(a) * (x • f₂)(b)`. -/
@[expose] noncomputable def ydDualPair :
    BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) →ₗ[K]
      YDNicholsAlgebra K G M₁ →ₗ[K] YDNicholsAlgebra K G M₁ →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f₁ f₂ : YDDualHopf K G M₁) ↦
      ∑ x : G, LinearMap.mk₂ K
        (fun (a b : YDNicholsAlgebra K G M₁) ↦
          (weightProj K G (YDDualHopf K G M₁) x f₁).toDual a *
            (MonoidAlgebra.single x (1 : K) • f₂).toDual b)
        (fun _ _ _ ↦ by rw [map_add, add_mul])
        (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_assoc]; rfl)
        (fun _ _ _ ↦ by rw [map_add, mul_add])
        (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_left_comm]; rfl))
    (fun _ _ _ ↦ by ext a b; simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by ext a b; simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by ext a b; simp [smul_add, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by ext a b; simp [single_one_smul_smul, mul_left_comm, Finset.mul_sum])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

@[simp] theorem ydDualPair_btmul (f₁ f₂ : YDDualHopf K G M₁) (a b : YDNicholsAlgebra K G M₁) :
    ydDualPair K G M₁ (BraidedTensor.btmul f₁ f₂) a b =
      ∑ x : G, (weightProj K G (YDDualHopf K G M₁) x f₁).toDual a *
        (MonoidAlgebra.single x (1 : K) • f₂).toDual b := by
  simp [ydDualPair]

theorem ydDualPair_btmul_of_mem_weightSpace_left {x : G} {f₁ : YDDualHopf K G M₁}
    (hf₁ : f₁ ∈ weightSpace K G (YDDualHopf K G M₁) x) (f₂ : YDDualHopf K G M₁)
    (a b : YDNicholsAlgebra K G M₁) :
    ydDualPair K G M₁ (BraidedTensor.btmul f₁ f₂) a b =
      f₁.toDual a * (MonoidAlgebra.single x (1 : K) • f₂).toDual b := by
  rw [ydDualPair_btmul, Finset.sum_eq_single x]
  · rw [weightProj_of_mem hf₁]
  · intro y _ hyx; rw [weightProj_of_mem_of_ne hyx hf₁, YDDualHopf.toDual_zero,
      LinearMap.zero_apply, zero_mul]
  · intro hx; exact absurd (Finset.mem_univ x) hx

theorem ydDualPair_btmul_of_mem_weightSpace_arg (f₁ f₂ : YDDualHopf K G M₁)
    {u : G} {a : YDNicholsAlgebra K G M₁}
    (ha : a ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u) (b : YDNicholsAlgebra K G M₁) :
    ydDualPair K G M₁ (BraidedTensor.btmul f₁ f₂) a b =
      f₁.toDual a * f₂.toDual (MonoidAlgebra.single u (1 : K) • b) := by
  rw [ydDualPair_btmul, Finset.sum_eq_single u⁻¹]
  · rw [YDDualHopf.toDual_weightProj, LinearMap.comp_apply, inv_inv, weightProj_of_mem ha,
      YDDualHopf.single_one_smul_apply, inv_inv]
  · intro x _ hxu
    rw [YDDualHopf.toDual_weightProj, LinearMap.comp_apply,
      weightProj_of_mem_of_ne (fun heq ↦ hxu (by rw [← heq, inv_inv])) ha, map_zero, zero_mul]
  · intro hu; exact absurd (Finset.mem_univ u⁻¹) hu

private theorem basis_coeff_eq_zero_of_sum_smul_eq_zero {V ι : Type*} [AddCommMonoid V]
    [Module K V] (b : Module.Basis ι K V) (s : Finset ι) (c : ι → K)
    (h : ∑ j ∈ s, c j • b j = 0) {i : ι} (hi : i ∈ s) : c i = 0 := by
  classical
  have h1 := congrArg (b.coord i) h
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h1
  · simpa [b.coord_apply, b.repr_self] using h1
  · intro j _ hji
    simp [b.coord_apply, b.repr_self, hji]
  · intro hni; exact absurd hi hni

theorem ydDualPair_inj {z₁ z₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)}
    (h : ∀ a b : YDNicholsAlgebra K G M₁, ydDualPair K G M₁ z₁ a b = ydDualPair K G M₁ z₂ a b) :
    z₁ = z₂ := by
  suffices h0 : ∀ z : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
      (∀ a b, ydDualPair K G M₁ z a b = 0) → z = 0 by
    exact sub_eq_zero.mp (h0 (z₁ - z₂) fun a b ↦ by
      rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h a b, sub_self])
  intro z hz
  let bH := Module.Basis.ofVectorSpace K (YDDualHopf K G M₁)
  obtain ⟨s, _, hsum⟩ := tensor_eq_sum_basis_evalDual bH
    (TensorProduct.comm K _ _ ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap z))
  have hcoeff_zero : ∀ i ∈ s, evalDual (bH.coord i)
      (TensorProduct.comm K _ _ ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap z)) = 0 := by
    intro i hi
    ext a
    rw [YDDualHopf.toDual_zero, LinearMap.zero_apply]
    conv_lhs => rw [← ydSum_weightProj_inv (K := K) (G := G) a, map_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    set au := weightProj K G (YDNicholsAlgebra K G M₁) u⁻¹ a
    have hau : au ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u⁻¹ :=
      weightProj_mem_weightSpace u⁻¹ a
    have hcomb : (∑ j ∈ s, (evalDual (bH.coord j) (TensorProduct.comm K _ _
        ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap z))).toDual au • bH j) = 0 := by
      ext b
      rw [YDDualHopf.toDual_zero, LinearMap.zero_apply, YDDualHopf.toDual_sum, LinearMap.sum_apply]
      have hpair : ∀ y : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
          ydDualPair K G M₁ y au (MonoidAlgebra.single u (1 : K) • b) =
          (TensorProduct.lift (LinearMap.mk₂ K
            (fun (f₂ f₁ : YDDualHopf K G M₁) ↦ f₁.toDual au * f₂.toDual b)
            (fun _ _ _ ↦ by rw [YDDualHopf.toDual_add, LinearMap.add_apply, mul_add])
            (fun _ _ _ ↦ by
              rw [YDDualHopf.toDual_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]; rfl)
            (fun _ _ _ ↦ by rw [YDDualHopf.toDual_add, LinearMap.add_apply, add_mul])
            (fun _ _ _ ↦ by
              rw [YDDualHopf.toDual_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]; rfl)))
            (TensorProduct.comm K _ _ ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap y)) := by
        intro y
        induction y using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
        | btmul_case f₁ f₂ =>
          rw [ydDualPair_btmul_of_mem_weightSpace_arg f₁ f₂ hau, ← mul_smul,
            MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, single_one_one_smul]
          simp
      have hz0 := hz au (MonoidAlgebra.single u (1 : K) • b)
      rw [hpair z, hsum, map_sum] at hz0
      simpa [mul_comm] using hz0
    exact basis_coeff_eq_zero_of_sum_smul_eq_zero bH s _ hcomb hi
  have hcomm0 : TensorProduct.comm K _ _ ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap z) =
      0 := by
    rw [hsum]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hcoeff_zero i hi, TensorProduct.tmul_zero]
  exact (BraidedTensor.toTensorEquiv K G _ _).injective
    ((TensorProduct.comm K _ _).injective (by simpa using hcomm0))

variable (K G M₁) in
/-- Triple pairing `(H ⊗_c (H ⊗_c H)) → B₁ → B₁ → B₁ → K`. -/
@[expose] noncomputable def ydDualPair3 :
    BraidedTensor K G (YDDualHopf K G M₁)
        (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) →ₗ[K]
      YDNicholsAlgebra K G M₁ →ₗ[K] YDNicholsAlgebra K G M₁ →ₗ[K]
        YDNicholsAlgebra K G M₁ →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f₁ : YDDualHopf K G M₁)
        (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) ↦
      ∑ x : G, LinearMap.mk₂ K
        (fun (a b : YDNicholsAlgebra K G M₁) ↦
          (weightProj K G (YDDualHopf K G M₁) x f₁).toDual a •
            ydDualPair K G M₁ (MonoidAlgebra.single x (1 : K) • w) b)
        (fun _ _ _ ↦ by ext c; simp [add_smul])
        (fun _ _ _ ↦ by ext c; simp [mul_smul])
        (fun _ _ _ ↦ by ext c; simp [smul_add])
        (fun _ _ _ ↦ by ext c; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by ext a b c; simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by ext a b c; simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by ext a b c; simp [smul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      ext a b c
      simp only [single_one_smul_smul, map_smul, LinearMap.sum_apply, LinearMap.mk₂_apply,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

@[simp] theorem ydDualPair3_btmul (f₁ : YDDualHopf K G M₁)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (a b c : YDNicholsAlgebra K G M₁) :
    ydDualPair3 K G M₁ (BraidedTensor.btmul f₁ w) a b c =
      ∑ x : G, (weightProj K G (YDDualHopf K G M₁) x f₁).toDual a *
        ydDualPair K G M₁ (MonoidAlgebra.single x (1 : K) • w) b c := by
  simp only [ydDualPair3, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_btmul, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem ydDualPair3_btmul_of_mem_weightSpace_arg (f₁ : YDDualHopf K G M₁)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    {u : G} {a : YDNicholsAlgebra K G M₁}
    (ha : a ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u) (b c : YDNicholsAlgebra K G M₁) :
    ydDualPair3 K G M₁ (BraidedTensor.btmul f₁ w) a b c =
      f₁.toDual a * ydDualPair K G M₁ (MonoidAlgebra.single u⁻¹ (1 : K) • w) b c := by
  rw [ydDualPair3_btmul, Finset.sum_eq_single u⁻¹]
  · rw [YDDualHopf.toDual_weightProj, LinearMap.comp_apply, inv_inv, weightProj_of_mem ha]
  · intro x _ hxu
    rw [YDDualHopf.toDual_weightProj, LinearMap.comp_apply,
      weightProj_of_mem_of_ne (fun heq ↦ hxu (by rw [← heq, inv_inv])) ha, map_zero, zero_mul]
  · intro hu; exact absurd (Finset.mem_univ u⁻¹) hu

theorem ydDualPair_single_one_smul (k : G)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (b c : YDNicholsAlgebra K G M₁) :
    ydDualPair K G M₁ (MonoidAlgebra.single k (1 : K) • w) b c =
      ydDualPair K G M₁ w (MonoidAlgebra.single k⁻¹ (1 : K) • b)
        (MonoidAlgebra.single k⁻¹ (1 : K) • c) := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [smul_add, map_add, LinearMap.add_apply, h₁, h₂]
  | btmul_case f₁ f₂ =>
    rw [BraidedTensor.single_one_smul_btmul]
    conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f₁, Finset.smul_sum,
      BraidedTensor.sum_btmul, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f₁, BraidedTensor.sum_btmul, map_sum,
      LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := weightProj_mem_weightSpace (R := K) (G := G) x f₁
    rw [ydDualPair_btmul_of_mem_weightSpace_left (ydAct_mem_weightSpace k x hx),
      ydDualPair_btmul_of_mem_weightSpace_left hx, YDDualHopf.single_one_smul_apply,
      YDDualHopf.single_one_smul_apply, YDDualHopf.single_one_smul_apply,
      YDDualHopf.single_one_smul_apply, ← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, one_mul, conjAct_apply]
    congr 2; group

theorem ydDualPair3_inj
    {z₁ z₂ : BraidedTensor K G (YDDualHopf K G M₁)
      (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))}
    (h : ∀ a b c : YDNicholsAlgebra K G M₁,
      ydDualPair3 K G M₁ z₁ a b c = ydDualPair3 K G M₁ z₂ a b c) :
    z₁ = z₂ := by
  suffices h0 : ∀ z : BraidedTensor K G (YDDualHopf K G M₁)
        (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)),
      (∀ a b c, ydDualPair3 K G M₁ z a b c = 0) → z = 0 by
    exact sub_eq_zero.mp (h0 (z₁ - z₂) fun a b c ↦ by
      simp only [map_sub, LinearMap.sub_apply, h a b c, sub_self])
  intro z hz
  let H := YDDualHopf K G M₁
  let W := BraidedTensor K G H H
  let bW := Module.Basis.ofVectorSpace K W
  let t : W ⊗[K] H := TensorProduct.comm K H W z.toTensor
  obtain ⟨s, _, hsum⟩ := tensor_eq_sum_basis_evalDual bW t
  have hcoeff : ∀ i ∈ s, evalDual (bW.coord i) t = 0 := by
    intro i hi
    ext a
    rw [YDDualHopf.toDual_zero, LinearMap.zero_apply]
    conv_lhs => rw [← ydSum_weightProj_inv (K := K) (G := G) a, map_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    set au := weightProj K G (YDNicholsAlgebra K G M₁) u⁻¹ a
    have hau : au ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u⁻¹ :=
      weightProj_mem_weightSpace u⁻¹ a
    have hcomb : (∑ j ∈ s, (evalDual (bW.coord j) t).toDual au • bW j) = 0 := by
      apply ydDualPair_inj
      intro b c
      rw [map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_sum, LinearMap.sum_apply,
        LinearMap.sum_apply]
      let L : W ⊗[K] H →ₗ[K] K := TensorProduct.lift (LinearMap.mk₂ K
        (fun (w : W) (f₁ : H) ↦ f₁.toDual au * ydDualPair K G M₁ w b c)
        (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, LinearMap.add_apply, mul_add])
        (fun _ _ _ ↦ by
          rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
            mul_left_comm]; rfl)
        (fun _ _ _ ↦ by rw [YDDualHopf.toDual_add, LinearMap.add_apply, add_mul])
        (fun _ _ _ ↦ by
          rw [YDDualHopf.toDual_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]; rfl))
      have hpair : ∀ y : BraidedTensor K G H W,
          ydDualPair3 K G M₁ y au (MonoidAlgebra.single u (1 : K) • b)
            (MonoidAlgebra.single u (1 : K) • c) =
          L (TensorProduct.comm K H W y.toTensor) := by
        intro y
        induction y using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply, BraidedTensor.toTensor_add, h₁, h₂]
        | btmul_case f₁ w =>
          rw [ydDualPair3_btmul_of_mem_weightSpace_arg f₁ w hau, ydDualPair_single_one_smul,
            inv_inv, ← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel,
            one_mul, single_one_one_smul, single_one_one_smul]
          simp only [L, BraidedTensor.toTensor_btmul, TensorProduct.comm_tmul,
            TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      have hz0 := hz au (MonoidAlgebra.single u (1 : K) • b) (MonoidAlgebra.single u (1 : K) • c)
      rw [hpair z] at hz0
      change L t = 0 at hz0
      rw [hsum, map_sum] at hz0
      simp only [L, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hz0
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact hz0
    exact basis_coeff_eq_zero_of_sum_smul_eq_zero bW s _ hcomb hi
  have hcomm0 : t = 0 := by
    rw [hsum]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hcoeff i hi, TensorProduct.tmul_zero]
  have ht0 : z.toTensor = 0 :=
    (TensorProduct.comm K H W).injective
      (hcomm0.trans (LinearEquiv.map_zero (TensorProduct.comm K H W)).symm)
  exact BraidedTensor.ext ht0

variable [Module.Finite K (YDNicholsAlgebra K G M₁)]

private noncomputable def ydFinBasis :
    Module.Basis (Fin (Module.finrank K (YDNicholsAlgebra K G M₁))) K
      (YDNicholsAlgebra K G M₁) :=
  let _ : Module.Free K (YDNicholsAlgebra K G M₁) :=
    @Module.Free.of_divisionRing K (YDNicholsAlgebra K G M₁) _
      (inferInstance : AddCommGroup (YDNicholsAlgebra K G M₁))
      (inferInstance : Module K (YDNicholsAlgebra K G M₁))
  Module.finBasis K (YDNicholsAlgebra K G M₁)

/-- Linear dual coproduct `Δ_H : H →ₗ[K] H ⊗_c H` defined via a finite basis of `B₁`. -/
private noncomputable def ydDualComulLin :
    YDDualHopf K G M₁ →ₗ[K] BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) :=
  let b := ydFinBasis (K := K) (G := G) (M₁ := M₁)
  { toFun := fun f ↦
      ∑ i, ∑ j, ∑ u : G,
        f.toDual (weightProj K G (YDNicholsAlgebra K G M₁) u (b i) *
          (MonoidAlgebra.single u⁻¹ (1 : K) • b j)) •
        BraidedTensor.btmul
          (weightProj K G (YDDualHopf K G M₁) u⁻¹ ⟨b.coord i⟩) ⟨b.coord j⟩
    map_add' := fun _ _ ↦ by
      simp only [YDDualHopf.toDual_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by
      simp only [YDDualHopf.toDual_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum] }

private theorem ydDualPair_ydDualComulLin (f : YDDualHopf K G M₁)
    (a c : YDNicholsAlgebra K G M₁) :
    ydDualPair K G M₁ (ydDualComulLin (K := K) (G := G) (M₁ := M₁) f) a c = f.toDual (a * c) := by
  conv_lhs => rw [← ydSum_weightProj_inv (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj_inv (K := K) (G := G) a, yd_sum_mul, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  set aw := weightProj K G (YDNicholsAlgebra K G M₁) w⁻¹ a
  have haw : aw ∈ weightSpace K G (YDNicholsAlgebra K G M₁) w⁻¹ :=
    weightProj_mem_weightSpace w⁻¹ a
  dsimp only [ydDualComulLin, LinearMap.coe_mk, AddHom.coe_mk]
  set b := ydFinBasis (K := K) (G := G) (M₁ := M₁)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hinner : ∀ i j,
      ∑ u : G, f.toDual (weightProj K G (YDNicholsAlgebra K G M₁) u (b i) *
          (MonoidAlgebra.single u⁻¹ (1 : K) • b j)) *
        ydDualPair K G M₁
          (BraidedTensor.btmul (weightProj K G (YDDualHopf K G M₁) u⁻¹ ⟨b.coord i⟩) ⟨b.coord j⟩)
          aw c =
      f.toDual (weightProj K G (YDNicholsAlgebra K G M₁) w⁻¹ (b i) *
          (MonoidAlgebra.single w (1 : K) • b j)) *
        (b.coord i aw * b.coord j (MonoidAlgebra.single w⁻¹ (1 : K) • c)) := fun i j ↦ by
    rw [Finset.sum_eq_single w⁻¹]
    · rw [ydDualPair_btmul_of_mem_weightSpace_arg _ _ haw, YDDualHopf.toDual_weightProj,
        LinearMap.comp_apply, inv_inv, weightProj_of_mem haw]
    · intro u _ huw
      rw [ydDualPair_btmul_of_mem_weightSpace_arg _ _ haw, YDDualHopf.toDual_weightProj,
        LinearMap.comp_apply, inv_inv, weightProj_of_mem_of_ne huw haw, map_zero, zero_mul,
        mul_zero]
    · intro hw; exact absurd (Finset.mem_univ w⁻¹) hw
  simp_rw [hinner]
  have hsum_j : ∀ i,
      ∑ j, f.toDual (weightProj K G (YDNicholsAlgebra K G M₁) w⁻¹ (b i) *
          (MonoidAlgebra.single w (1 : K) • b j)) *
        (b.coord i aw * b.coord j (MonoidAlgebra.single w⁻¹ (1 : K) • c)) =
      b.coord i aw * f.toDual (weightProj K G (YDNicholsAlgebra K G M₁) w⁻¹ (b i) * c) := by
    intro i
    have hre : ∀ j,
        f.toDual (weightProj K G (YDNicholsAlgebra K G M₁) w⁻¹ (b i) *
            (MonoidAlgebra.single w (1 : K) • b j)) *
          (b.coord i aw * b.coord j (MonoidAlgebra.single w⁻¹ (1 : K) • c)) =
        b.coord i aw * f.toDual (weightProj K G (YDNicholsAlgebra K G M₁) w⁻¹ (b i) *
          (MonoidAlgebra.single w (1 : K) •
            (b.repr (MonoidAlgebra.single w⁻¹ (1 : K) • c) j • b j))) := fun j ↦ by
      conv_rhs => rw [single_one_smul_smul, mul_smul_comm, map_smul, smul_eq_mul]
      rw [b.coord_apply, b.coord_apply]
      ring
    simp_rw [hre, ← Finset.mul_sum, ← map_sum, ← yd_mul_sum, ← Finset.smul_sum, b.sum_repr,
      ← mul_smul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul, single_one_one_smul]
  simp_rw [hsum_j]
  have hre2 : ∀ i, b.coord i aw *
      f.toDual (weightProj K G (YDNicholsAlgebra K G M₁) w⁻¹ (b i) * c) =
      f.toDual (weightProj K G (YDNicholsAlgebra K G M₁) w⁻¹ (b.repr aw i • b i) * c) := fun i ↦ by
    rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul, b.coord_apply]
  simp_rw [hre2, ← map_sum, ← yd_sum_mul, ← map_sum, b.sum_repr, weightProj_of_mem haw]

private theorem ydDualComulLin_one :
    ydDualComulLin (K := K) (G := G) (M₁ := M₁) 1 = 1 := by
  apply ydDualPair_inj
  intro a c
  rw [ydDualPair_ydDualComulLin, YDDualHopf.toDual_one, map_mul, BraidedTensor.one_def,
    ydDualPair_btmul_of_mem_weightSpace_left (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
    IsYDAlgebra.smul_one, YDDualHopf.toDual_one, YDDualHopf.toDual_one]

private theorem ydDualComulLin_single_one_smul (k : G) (f : YDDualHopf K G M₁) :
    ydDualComulLin (K := K) (G := G) (M₁ := M₁) (MonoidAlgebra.single k (1 : K) • f) =
      MonoidAlgebra.single k (1 : K) • ydDualComulLin f := by
  apply ydDualPair_inj
  intro a c
  rw [ydDualPair_ydDualComulLin, YDDualHopf.single_one_smul_apply, IsYDAlgebra.smul_mul,
    ydDualPair_single_one_smul, ydDualPair_ydDualComulLin]

private theorem ydDualComulLin_mem_weightSpace {z : G} {f : YDDualHopf K G M₁}
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) z) :
    ydDualComulLin (K := K) (G := G) (M₁ := M₁) f ∈
      weightSpace K G (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) z := by
  suffices heq : weightProj K G _ z (ydDualComulLin f) = ydDualComulLin f by
    rw [← heq]; exact weightProj_mem_weightSpace z _
  apply ydDualPair_inj
  intro a c
  conv_lhs => rw [← ydSum_weightProj_inv (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj_inv (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  set au := weightProj K G (YDNicholsAlgebra K G M₁) u⁻¹ a
  have hau : au ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u⁻¹ :=
    weightProj_mem_weightSpace u⁻¹ a
  conv_lhs => rw [← ydSum_weightProj_inv (K := K) (G := G) c, map_sum]
  conv_rhs => rw [← ydSum_weightProj_inv (K := K) (G := G) c, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  set cv := weightProj K G (YDNicholsAlgebra K G M₁) v⁻¹ c
  have hcv : cv ∈ weightSpace K G (YDNicholsAlgebra K G M₁) v⁻¹ :=
    weightProj_mem_weightSpace v⁻¹ c
  have hkill : ∀ (x y : G) (f₁ f₂ : YDDualHopf K G M₁),
      f₁ ∈ weightSpace K G (YDDualHopf K G M₁) x →
      f₂ ∈ weightSpace K G (YDDualHopf K G M₁) y →
      x * y ≠ v * u →
      ydDualPair K G M₁ (BraidedTensor.btmul f₁ f₂) au cv = 0 := fun x y f₁ f₂ hx hy hne ↦ by
    rw [ydDualPair_btmul_of_mem_weightSpace_arg _ _ hau]
    by_cases hxu : x = u
    · have hyv : y ≠ u⁻¹ * v * u := fun heq ↦ hne (by rw [hxu, heq]; group)
      have hcv' := ydAct_mem_weightSpace u⁻¹ v⁻¹ hcv
      have hne' : conjAct u⁻¹ v⁻¹ ≠ y⁻¹ := fun heq ↦ hyv (by
        rw [conjAct_apply] at heq
        have := congrArg Inv.inv heq
        simpa [mul_assoc] using this.symm)
      rw [YDDualHopf.toDual_eq_zero_of_ne_inv hy hcv' hne', mul_zero]
    · rw [YDDualHopf.toDual_eq_zero_of_ne_inv hx hau (fun heq ↦ hxu (inv_injective heq).symm),
        zero_mul]
  classical
  have hproj : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
      ydDualPair K G M₁ (weightProj K G _ z w) au cv =
        if v * u = z then ydDualPair K G M₁ w au cv else 0 := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂]; split_ifs <;> simp
    | btmul_case f₁ f₂ =>
      conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f₁, BraidedTensor.sum_btmul,
        map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f₁, BraidedTensor.sum_btmul,
        map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      split_ifs with hvu
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f₂, BraidedTensor.btmul_sum,
          map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
        conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f₂, BraidedTensor.btmul_sum,
          map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hx := weightProj_mem_weightSpace (R := K) (G := G) x f₁
        have hy := weightProj_mem_weightSpace (R := K) (G := G) y f₂
        have hxy := BraidedTensor.btmul_mem_weightSpace hx hy
        by_cases hxyz : x * y = z
        · rw [weightProj_of_mem (hxyz ▸ hxy)]
        · rw [weightProj_of_mem_of_ne (Ne.symm hxyz) hxy, map_zero, LinearMap.zero_apply,
            LinearMap.zero_apply, hkill x y _ _ hx hy (hvu.symm ▸ hxyz)]
      · refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [← ydSum_weightProj (K := K) (G := G) f₂, BraidedTensor.btmul_sum, map_sum, map_sum,
          LinearMap.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hx := weightProj_mem_weightSpace (R := K) (G := G) x f₁
        have hy := weightProj_mem_weightSpace (R := K) (G := G) y f₂
        have hxy := BraidedTensor.btmul_mem_weightSpace hx hy
        by_cases hxyz : x * y = z
        · rw [weightProj_of_mem (hxyz ▸ hxy), hkill x y _ _ hx hy (fun h ↦ hvu (h.symm.trans hxyz))]
        · rw [weightProj_of_mem_of_ne (Ne.symm hxyz) hxy, map_zero, LinearMap.zero_apply,
            LinearMap.zero_apply]
  rw [hproj, ydDualPair_ydDualComulLin]
  split_ifs with hvu
  · rfl
  · symm
    refine YDDualHopf.toDual_eq_zero_of_ne_inv hf (IsYDAlgebra.mul_mem_weightSpace hau hcv) ?_
    intro heq; apply hvu
    have := congrArg Inv.inv heq
    simpa [mul_inv_rev] using this

/-- Inner bilinear slice of `dualMulPair`. -/
private noncomputable def dualMulPairAux (x : G)
    (w₁ w₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (a₁ a₂ : YDNicholsAlgebra K G M₁) :
    BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁) →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (c₁ c₂ : YDNicholsAlgebra K G M₁) ↦
      ∑ k : G, ydDualPair K G M₁ w₁ a₁ (MonoidAlgebra.single k (1 : K) • c₁) *
        ydDualPair K G M₁ (MonoidAlgebra.single x (1 : K) • w₂)
          (weightProj K G (YDNicholsAlgebra K G M₁) k a₂) c₂)
    (fun _ _ _ ↦ by simp [smul_add, map_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, map_smul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [map_add, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [map_smul, mul_left_comm, Finset.mul_sum])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem dualMulPairAux_btmul (x : G)
    (w₁ w₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (a₁ a₂ c₁ c₂ : YDNicholsAlgebra K G M₁) :
    dualMulPairAux x w₁ w₂ a₁ a₂ (BraidedTensor.btmul c₁ c₂) =
      ∑ k : G, ydDualPair K G M₁ w₁ a₁ (MonoidAlgebra.single k (1 : K) • c₁) *
        ydDualPair K G M₁ (MonoidAlgebra.single x (1 : K) • w₂)
          (weightProj K G (YDNicholsAlgebra K G M₁) k a₂) c₂ := rfl

/-- Auxiliary bilinear pairing for proving the braided bialgebra law of `ydDualComul`. -/
private noncomputable def dualMulPair (x : G)
    (w₁ w₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁) →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (a₁ a₂ : YDNicholsAlgebra K G M₁) ↦ dualMulPairAux x w₁ w₂ a₁ a₂)
    (fun _ _ _ ↦ LinearMap.ext fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case _ _ =>
        simp [dualMulPairAux_btmul, map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ LinearMap.ext fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.smul_apply, h₁, h₂]
      | btmul_case _ _ =>
        simp [dualMulPairAux_btmul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc,
          Finset.mul_sum])
    (fun _ _ _ ↦ LinearMap.ext fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case _ _ =>
        simp [dualMulPairAux_btmul, map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ LinearMap.ext fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.smul_apply, h₁, h₂]
      | btmul_case _ _ =>
        simp [dualMulPairAux_btmul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm,
          Finset.mul_sum])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem dualMulPair_btmul (x : G)
    (w₁ w₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (a₁ a₂ c₁ c₂ : YDNicholsAlgebra K G M₁) :
    dualMulPair x w₁ w₂ (BraidedTensor.btmul a₁ a₂) (BraidedTensor.btmul c₁ c₂) =
      ∑ k : G, ydDualPair K G M₁ w₁ a₁ (MonoidAlgebra.single k (1 : K) • c₁) *
        ydDualPair K G M₁ (MonoidAlgebra.single x (1 : K) • w₂)
          (weightProj K G (YDNicholsAlgebra K G M₁) k a₂) c₂ := rfl

private theorem btEval_mul_eq_dualMulPair (x : G) (f g : YDDualHopf K G M₁)
    (z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)) :
    btEval K G f.toDual (MonoidAlgebra.single x (1 : K) • g).toDual (z₁ * z₂) =
      dualMulPair x (ydDualComulLin f) (ydDualComulLin g) z₁ z₂ := by
  induction z₁ using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]
  | btmul_case a₁ a₂ =>
    induction z₂ using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | btmul_case c₁ c₂ =>
      conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) a₂, BraidedTensor.btmul_sum,
        Finset.sum_mul, map_sum]
      rw [dualMulPair_btmul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace (weightProj_mem_weightSpace k a₂),
        btEval_btmul, ← ydDualComulLin_single_one_smul, ydDualPair_ydDualComulLin,
        ydDualPair_ydDualComulLin]

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydDualPair_mul_eq_dualMulPair (x : G)
    (w₁ w₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (a c : YDNicholsAlgebra K G M₁) :
    ydDualPair K G M₁ (weightProj K G _ x w₁ * w₂) a c =
      dualMulPair x (weightProj K G _ x w₁) w₂ (ydComul K G M₁ a) (ydComul K G M₁ c) := by
  have haddL : ∀ (u₁ u₂ v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
      (z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)),
      dualMulPair x (u₁ + u₂) v z₁ z₂ = dualMulPair x u₁ v z₁ z₂ + dualMulPair x u₂ v z₁ z₂ := by
    intro u₁ u₂ v z₁ z₂
    induction z₁ using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; ring
    | btmul_case a₁ a₂ =>
      induction z₂ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; ring
      | btmul_case c₁ c₂ =>
        simp only [dualMulPair_btmul, map_add, LinearMap.add_apply, add_mul,
          Finset.sum_add_distrib]
  have haddR : ∀ (u v₁ v₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
      (z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)),
      dualMulPair x u (v₁ + v₂) z₁ z₂ = dualMulPair x u v₁ z₁ z₂ + dualMulPair x u v₂ z₁ z₂ := by
    intro u v₁ v₂ z₁ z₂
    induction z₁ using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; ring
    | btmul_case a₁ a₂ =>
      induction z₂ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; ring
      | btmul_case c₁ c₂ =>
        simp only [dualMulPair_btmul, smul_add, map_add, LinearMap.add_apply, mul_add,
          Finset.sum_add_distrib]
  have hzeroL : ∀ (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
      (z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)),
      dualMulPair x 0 v z₁ z₂ = 0 := by
    intro v z₁ z₂
    induction z₁ using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
    | btmul_case a₁ a₂ =>
      induction z₂ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
      | btmul_case c₁ c₂ => simp [dualMulPair_btmul]
  have hsumL : ∀ (s : Finset G) (F : G → BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
      (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) z₁ z₂,
      dualMulPair x (∑ g ∈ s, F g) v z₁ z₂ = ∑ g ∈ s, dualMulPair x (F g) v z₁ z₂ := by
    intro s F v z₁ z₂
    classical
    induction s using Finset.induction_on with
    | empty => simp [hzeroL]
    | insert a s ha ih => rw [Finset.sum_insert ha, haddL, ih, Finset.sum_insert ha]
  have hsumR : ∀ (u : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) (s : Finset G)
      (F : G → BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) z₁ z₂,
      dualMulPair x u (∑ g ∈ s, F g) z₁ z₂ = ∑ g ∈ s, dualMulPair x u (F g) z₁ z₂ := by
    intro u s F z₁ z₂
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : dualMulPair x u 0 z₁ z₂ = 0 := by
        induction z₁ using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
        | btmul_case _ _ =>
          induction z₂ using BraidedTensor.inductionOn with
          | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          | btmul_case _ _ => simp [dualMulPair_btmul]
      simp [h0]
    | insert a s ha ih => rw [Finset.sum_insert ha, haddR, ih, Finset.sum_insert ha]
  induction w₁ using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ =>
    simp only [map_add, add_mul, LinearMap.add_apply, haddL, h₁, h₂]
  | btmul_case f₁ f₂ =>
    induction w₂ using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ =>
      simp only [mul_add, map_add, LinearMap.add_apply, haddR, h₁, h₂]
    | btmul_case g₁ g₂ =>
      conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f₁, BraidedTensor.sum_btmul, map_sum,
        Finset.sum_mul, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f₁, BraidedTensor.sum_btmul, map_sum,
        hsumL]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f₂, BraidedTensor.btmul_sum, map_sum,
        Finset.sum_mul, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f₂, BraidedTensor.btmul_sum, map_sum,
        hsumL]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      set f₁' := weightProj K G (YDDualHopf K G M₁) x₁ f₁
      set f₂' := weightProj K G (YDDualHopf K G M₁) x₂ f₂
      have hf₁' : f₁' ∈ weightSpace K G (YDDualHopf K G M₁) x₁ := weightProj_mem_weightSpace x₁ f₁
      have hf₂' : f₂' ∈ weightSpace K G (YDDualHopf K G M₁) x₂ := weightProj_mem_weightSpace x₂ f₂
      have hf12 := BraidedTensor.btmul_mem_weightSpace hf₁' hf₂'
      by_cases hx12 : x₁ * x₂ = x
      · rw [weightProj_of_mem (hx12 ▸ hf12)]
        conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) g₁, BraidedTensor.sum_btmul,
          Finset.mul_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
        conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) g₁, BraidedTensor.sum_btmul, hsumR]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        set g₁' := weightProj K G (YDDualHopf K G M₁) y₁ g₁
        have hg₁' : g₁' ∈ weightSpace K G (YDDualHopf K G M₁) y₁ :=
          weightProj_mem_weightSpace y₁ g₁
        let z : G := x₁ * conjAct x₂ y₁
        have hz_wt : f₁' * (MonoidAlgebra.single x₂ (1 : K) • g₁') ∈
            weightSpace K G (YDDualHopf K G M₁) z :=
          IsYDAlgebra.mul_mem_weightSpace hf₁' (ydAct_mem_weightSpace x₂ y₁ hg₁')
        have hxg1 : MonoidAlgebra.single x₁ (1 : K) • (MonoidAlgebra.single x₂ (1 : K) • g₁') =
            MonoidAlgebra.single x (1 : K) • g₁' := by
          rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, hx12]
        have hxy1 : MonoidAlgebra.single (conjAct z x₂) (1 : K) •
            (MonoidAlgebra.single z (1 : K) • g₂) = MonoidAlgebra.single (x * y₁) (1 : K) • g₂ := by
          rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
          congr 2; dsimp only [z]; rw [conjAct_apply, conjAct_apply, ← hx12]; group
        rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hf₂',
          ydDualPair_btmul_of_mem_weightSpace_left hz_wt,
          YDDualHopf.mul_toDual_of_mem_weightSpace hf₁', hxg1, IsYDAlgebra.smul_mul,
          YDDualHopf.mul_toDual_of_mem_weightSpace (ydAct_mem_weightSpace z x₂ hf₂'), hxy1]
        have hcore : ∀ (z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁)
            (YDNicholsAlgebra K G M₁)),
            btEval K G f₁'.toDual (MonoidAlgebra.single x (1 : K) • g₁').toDual z₁ *
              btEval K G (MonoidAlgebra.single z (1 : K) • f₂').toDual
                (MonoidAlgebra.single (x * y₁) (1 : K) • g₂).toDual z₂ =
            dualMulPair x (BraidedTensor.btmul f₁' f₂') (BraidedTensor.btmul g₁' g₂) z₁ z₂ := by
          intro z₁ z₂
          induction z₁ using BraidedTensor.inductionOn with
          | add_case _ _ h₁ h₂ => simp only [map_add, add_mul, LinearMap.add_apply, h₁, h₂]
          | btmul_case a₁ a₂ =>
            induction z₂ using BraidedTensor.inductionOn with
            | add_case _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
            | btmul_case c₁ c₂ =>
              rw [btEval_btmul, btEval_btmul, dualMulPair_btmul,
                BraidedTensor.single_one_smul_btmul]
              let k₀ : G := (conjAct x y₁)⁻¹
              have hxg1_wt := ydAct_mem_weightSpace x y₁ hg₁'
              rw [Finset.sum_eq_single k₀]
              · have hwt_eq : (MonoidAlgebra.single x (1 : K) • g₁').toDual
                    (weightProj K G (YDNicholsAlgebra K G M₁) k₀ a₂) =
                    (MonoidAlgebra.single x (1 : K) • g₁').toDual a₂ := by
                  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) a₂, map_sum]
                  rw [Finset.sum_eq_single k₀]
                  · intro k _ hkk
                    exact YDDualHopf.toDual_eq_zero_of_ne_inv hxg1_wt
                      (weightProj_mem_weightSpace k a₂) hkk
                  · intro hk; exact absurd (Finset.mem_univ k₀) hk
                have hconj_g2 : MonoidAlgebra.single (conjAct x y₁) (1 : K) •
                    (MonoidAlgebra.single x (1 : K) • g₂) =
                    MonoidAlgebra.single (x * y₁) (1 : K) • g₂ := by
                  rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, conjAct_apply,
                    inv_mul_cancel_right]
                have hf2_eq : (MonoidAlgebra.single x₁ (1 : K) • f₂').toDual
                    (MonoidAlgebra.single k₀ (1 : K) • c₁) =
                    (MonoidAlgebra.single z (1 : K) • f₂').toDual c₁ := by
                  rw [YDDualHopf.single_one_smul_apply, YDDualHopf.single_one_smul_apply,
                    ← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
                  congr 3; dsimp only [k₀, z]; rw [conjAct_apply, conjAct_apply, ← hx12]; group
                rw [ydDualPair_btmul_of_mem_weightSpace_left hf₁',
                  ydDualPair_btmul_of_mem_weightSpace_left hxg1_wt, hwt_eq, hconj_g2, hf2_eq]
                ring
              · intro k _ hkk
                rw [ydDualPair_btmul_of_mem_weightSpace_left hxg1_wt,
                  YDDualHopf.toDual_eq_zero_of_ne_inv hxg1_wt
                    (weightProj_mem_weightSpace k a₂) hkk, zero_mul, mul_zero]
              · intro hk; exact absurd (Finset.mem_univ k₀) hk
        exact hcore (ydComul K G M₁ a) (ydComul K G M₁ c)
      · rw [weightProj_of_mem_of_ne (Ne.symm hx12) hf12, zero_mul, map_zero, LinearMap.zero_apply,
          LinearMap.zero_apply, hzeroL]

private theorem ydDualComulLin_mul (f g : YDDualHopf K G M₁) :
    ydDualComulLin (K := K) (G := G) (M₁ := M₁) (f * g) =
      ydDualComulLin f * ydDualComulLin g := by
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f, Finset.sum_mul, map_sum]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set fx := weightProj K G (YDDualHopf K G M₁) x f
  have hfx : fx ∈ weightSpace K G (YDDualHopf K G M₁) x := weightProj_mem_weightSpace x f
  apply ydDualPair_inj
  intro a c
  rw [ydDualPair_ydDualComulLin, YDDualHopf.mul_toDual_of_mem_weightSpace hfx, map_mul,
    btEval_mul_eq_dualMulPair,
    ← weightProj_of_mem (ydDualComulLin_mem_weightSpace hfx), ydDualPair_mul_eq_dualMulPair]

variable (K G M₁) in
/-- Dual braided coproduct `Δ_H : YDDualHopf K G M₁ →ₐ[K] H ⊗_c H`. -/
noncomputable def ydDualComul :
    YDDualHopf K G M₁ →ₐ[K]
      BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) :=
  AlgHom.ofLinearMap (ydDualComulLin (K := K) (G := G) (M₁ := M₁))
    ydDualComulLin_one ydDualComulLin_mul

theorem ydDualPair_ydDualComul (f : YDDualHopf K G M₁) (a c : YDNicholsAlgebra K G M₁) :
    ydDualPair K G M₁ (ydDualComul K G M₁ f) a c = f.toDual (a * c) :=
  ydDualPair_ydDualComulLin f a c

theorem ydDualComul_single_one_smul (k : G) (f : YDDualHopf K G M₁) :
    ydDualComul K G M₁ (MonoidAlgebra.single k (1 : K) • f) =
      MonoidAlgebra.single k (1 : K) • ydDualComul K G M₁ f :=
  ydDualComulLin_single_one_smul k f

theorem ydDualComul_mem_weightSpace {z : G} {f : YDDualHopf K G M₁}
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) z) :
    ydDualComul K G M₁ f ∈
      weightSpace K G (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) z :=
  ydDualComulLin_mem_weightSpace hf

theorem counitLeft_ydDualComul (f : YDDualHopf K G M₁) :
    BraidedTensor.counitLeft (ydDualCounit K G M₁)
      (ydDualCounit_single_one_smul (K := K) (G := G)) (ydDualComul K G M₁ f) = f := by
  ext c
  have hstep : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
      (BraidedTensor.counitLeft (ydDualCounit K G M₁)
        (ydDualCounit_single_one_smul (K := K) (G := G)) w).toDual c =
      ydDualPair K G M₁ w 1 c := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, YDDualHopf.toDual_add, LinearMap.add_apply, h₁, h₂]
    | btmul_case f₁ f₂ =>
      rw [BraidedTensor.counitLeft_btmul, YDDualHopf.toDual_smul, LinearMap.smul_apply,
        smul_eq_mul, ydDualCounit_apply,
        ydDualPair_btmul_of_mem_weightSpace_arg f₁ f₂
          (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
        single_one_one_smul]
  rw [hstep, ydDualPair_ydDualComul, one_mul]

theorem counitRight_ydDualComul (f : YDDualHopf K G M₁) :
    BraidedTensor.counitRight (ydDualCounit K G M₁)
      (fun _ _ hg hb ↦ ydDualCounit_eq_zero_of_mem_weightSpace hg hb)
      (ydDualComul K G M₁ f) = f := by
  ext a
  have hstep : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
      (BraidedTensor.counitRight (ydDualCounit K G M₁)
        (fun _ _ hg hb ↦ ydDualCounit_eq_zero_of_mem_weightSpace hg hb) w).toDual a =
      ydDualPair K G M₁ w a 1 := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, YDDualHopf.toDual_add, LinearMap.add_apply, h₁, h₂]
    | btmul_case f₁ f₂ =>
      rw [BraidedTensor.counitRight_btmul, YDDualHopf.toDual_smul, LinearMap.smul_apply,
        smul_eq_mul, ydDualCounit_apply, ydDualPair_btmul]
      have hterm : ∀ x : G, (weightProj K G (YDDualHopf K G M₁) x f₁).toDual a *
          (MonoidAlgebra.single x (1 : K) • f₂).toDual 1 =
          (weightProj K G (YDDualHopf K G M₁) x f₁).toDual a * f₂.toDual 1 := fun x ↦ by
        rw [YDDualHopf.single_one_smul_apply, IsYDAlgebra.smul_one]
      simp_rw [hterm, ← Finset.sum_mul, ← LinearMap.sum_apply, ← YDDualHopf.toDual_sum,
        ydSum_weightProj, mul_comm]
  rw [hstep, ydDualPair_ydDualComul, mul_one]

theorem btAssoc_btMapLin_ydDualComul (f : YDDualHopf K G M₁) :
    btAssoc K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) (YDDualHopf K G M₁)
      (btMapLin (ydDualComul K G M₁).toLinearMap LinearMap.id (ydDualComul K G M₁ f)) =
    btMapLin LinearMap.id (ydDualComul K G M₁).toLinearMap (ydDualComul K G M₁ f) := by
  apply ydDualPair3_inj
  intro a b c
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  set au := weightProj K G (YDNicholsAlgebra K G M₁) u a
  have hau : au ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u := weightProj_mem_weightSpace u a
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) b, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) b, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  set bv := weightProj K G (YDNicholsAlgebra K G M₁) v b
  have hbv : bv ∈ weightSpace K G (YDNicholsAlgebra K G M₁) v := weightProj_mem_weightSpace v b
  have hL : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
      ydDualPair3 K G M₁ (btAssoc K G _ _ _
        (btMapLin (ydDualComul K G M₁).toLinearMap LinearMap.id w)) au bv c =
      ydDualPair K G M₁ w (au * bv) c := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | btmul_case f₁ f₂ =>
      rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        ydDualPair_btmul_of_mem_weightSpace_arg f₁ f₂ (IsYDAlgebra.mul_mem_weightSpace hau hbv),
        ← ydDualPair_ydDualComul f₁ au bv]
      have hinner : ∀ y : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
          ydDualPair3 K G M₁ (btAssoc K G _ _ _ (BraidedTensor.btmul y f₂)) au bv c =
          ydDualPair K G M₁ y au bv * f₂.toDual (MonoidAlgebra.single (u * v) (1 : K) • c) := by
        intro y
        induction y using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ =>
          simp only [BraidedTensor.add_btmul, map_add, LinearMap.add_apply, add_mul, h₁, h₂]
        | btmul_case h₁ h₂ =>
          rw [btAssoc_btmul, ydDualPair3_btmul_of_mem_weightSpace_arg _ _ hau,
            ydDualPair_single_one_smul, inv_inv,
            ydDualPair_btmul_of_mem_weightSpace_arg h₂ f₂ (ydAct_mem_weightSpace u v hbv),
            ydDualPair_btmul_of_mem_weightSpace_arg h₁ h₂ hau, ← mul_smul,
            MonoidAlgebra.single_mul_single, one_mul, conjAct_apply, inv_mul_cancel_right,
            mul_assoc]
      exact hinner (ydDualComul K G M₁ f₁)
  have hR : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
      ydDualPair3 K G M₁ (btMapLin LinearMap.id (ydDualComul K G M₁).toLinearMap w) au bv c =
      ydDualPair K G M₁ w au (bv * c) := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | btmul_case f₁ f₂ =>
      rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        ydDualPair3_btmul_of_mem_weightSpace_arg _ _ hau, ← ydDualComul_single_one_smul,
        ydDualPair_ydDualComul, YDDualHopf.single_one_smul_apply, inv_inv,
        ydDualPair_btmul_of_mem_weightSpace_arg f₁ f₂ hau]
  rw [hL, hR, ydDualPair_ydDualComul, ydDualPair_ydDualComul, mul_assoc]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydDegProj_single_one_smul (k : ℕ) (g : G) (u : YDNicholsAlgebra K G M₁) :
    ydDegProj K G M₁ k (MonoidAlgebra.single g (1 : K) • u) =
      MonoidAlgebra.single g (1 : K) • ydDegProj K G M₁ k u := by
  obtain ⟨s, _, hu⟩ := exists_finset_sum_ydDegProj u
  conv_lhs => rw [hu, Finset.smul_sum, map_sum]
  conv_rhs => rw [hu, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i = k
  · subst hik
    rw [ydDegProj_of_mem ((isYDSubmodule_ydDegSpace i).1 g (ydDegProj_mem_ydDegSpace i u)),
      ydDegProj_of_mem (ydDegProj_mem_ydDegSpace i u)]
  · rw [ydDegProj_of_mem_of_ne (Ne.symm hik)
        ((isYDSubmodule_ydDegSpace i).1 g (ydDegProj_mem_ydDegSpace i u)),
      ydDegProj_of_mem_of_ne (Ne.symm hik) (ydDegProj_mem_ydDegSpace i u), smul_zero]

theorem ydDualComul_degSpace_sum {j : ℕ} {f : YDDualHopf K G M₁}
    (hf : f ∈ ydDualDegSpace K G M₁ j) :
    ydDualComul K G M₁ f =
      ∑ i ∈ Finset.range (j + 1),
        btMapLin (ydDualDegProj K G M₁ i) (ydDualDegProj K G M₁ (j - i))
          (ydDualComul K G M₁ f) := by
  have hpair_proj : ∀ (i k : ℕ)
      (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
      (a c : YDNicholsAlgebra K G M₁),
      ydDualPair K G M₁ (btMapLin (ydDualDegProj K G M₁ i) (ydDualDegProj K G M₁ k) w) a c =
        ydDualPair K G M₁ w (ydDegProj K G M₁ i a) (ydDegProj K G M₁ k c) := by
    intro i k w a c
    conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
    conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    set au := weightProj K G (YDNicholsAlgebra K G M₁) u a
    have hau : au ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u := weightProj_mem_weightSpace u a
    have hiau : ydDegProj K G M₁ i au ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u := by
      have hcomm : ydDegProj K G M₁ i (weightProj K G (YDNicholsAlgebra K G M₁) u au) =
          weightProj K G (YDNicholsAlgebra K G M₁) u (ydDegProj K G M₁ i au) := by
        obtain ⟨s, _, hs⟩ := exists_finset_sum_ydDegProj au
        conv_lhs => rw [hs, map_sum, map_sum]
        conv_rhs => rw [hs, map_sum, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hni : n = i
        · subst hni
          rw [ydDegProj_of_mem ((isYDSubmodule_ydDegSpace n).2 u (ydDegProj_mem_ydDegSpace n au)),
            ydDegProj_of_mem (ydDegProj_mem_ydDegSpace n au)]
        · rw [ydDegProj_of_mem_of_ne (Ne.symm hni)
              ((isYDSubmodule_ydDegSpace n).2 u (ydDegProj_mem_ydDegSpace n au)),
            ydDegProj_of_mem_of_ne (Ne.symm hni) (ydDegProj_mem_ydDegSpace n au), map_zero]
      rw [weightProj_of_mem hau] at hcomm
      rw [hcomm]
      exact weightProj_mem_weightSpace u _
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | btmul_case f₁ f₂ =>
      rw [btMapLin_btmul, ydDualPair_btmul_of_mem_weightSpace_arg _ _ hau,
        ydDualPair_btmul_of_mem_weightSpace_arg _ _ hiau, ydDualDegProj_toDual,
        ydDualDegProj_toDual, ydDegProj_single_one_smul]
  apply ydDualPair_inj
  intro a c
  obtain ⟨sa, _, hsa⟩ := exists_finset_sum_ydDegProj a
  obtain ⟨sc, _, hsc⟩ := exists_finset_sum_ydDegProj c
  conv_lhs => rw [hsa, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [hsa, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => rw [hsc, map_sum]
  conv_rhs => rw [hsc, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  set ap := ydDegProj K G M₁ p a
  set cq := ydDegProj K G M₁ q c
  have hap : ap ∈ ydDegSpace K G M₁ p := ydDegProj_mem_ydDegSpace p a
  have hcq : cq ∈ ydDegSpace K G M₁ q := ydDegProj_mem_ydDegSpace q c
  rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  simp_rw [hpair_proj, ydDualPair_ydDualComul]
  by_cases hpq : p + q = j
  · rw [Finset.sum_eq_single p]
    · have hjq : j - p = q := by omega
      rw [hjq, ydDegProj_of_mem hap, ydDegProj_of_mem hcq]
    · intro i _ hip
      rw [ydDegProj_of_mem_of_ne hip hap, zero_mul, map_zero]
    · intro hp; exact absurd (Finset.mem_range.mpr (by omega)) hp
  · rw [hf (p + q) hpq _ (mul_mem_ydDegSpace hap hcq)]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hile : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hip : i = p
    · have hjq : j - i ≠ q := by omega
      rw [ydDegProj_of_mem_of_ne hjq hcq, mul_zero, map_zero]
    · rw [ydDegProj_of_mem_of_ne hip hap, zero_mul, map_zero]

theorem ydDualComul_ydDualEmbed₁ (φ : Module.Dual K M₁) :
    ydDualComul K G M₁ (ydDualEmbed₁ K G M₁ φ) =
      BraidedTensor.btmul (ydDualEmbed₁ K G M₁ φ) 1 +
        BraidedTensor.btmul 1 (ydDualEmbed₁ K G M₁ φ) := by
  apply ydDualPair_inj
  intro a c
  obtain ⟨sa, _, hsa⟩ := exists_finset_sum_ydDegProj a
  obtain ⟨sc, _, hsc⟩ := exists_finset_sum_ydDegProj c
  conv_lhs => rw [hsa, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [hsa, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => rw [hsc, map_sum]
  conv_rhs => rw [hsc, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  set ap := ydDegProj K G M₁ p a
  set cq := ydDegProj K G M₁ q c
  have hap : ap ∈ ydDegSpace K G M₁ p := ydDegProj_mem_ydDegSpace p a
  have hcq : cq ∈ ydDegSpace K G M₁ q := ydDegProj_mem_ydDegSpace q c
  have hterm1 : ydDualPair K G M₁ (BraidedTensor.btmul (ydDualEmbed₁ K G M₁ φ) 1) ap cq =
      (ydDualEmbed₁ K G M₁ φ).toDual ap * ydCounit K G M₁ cq := by
    rw [ydDualPair_btmul]
    have hsm : ∀ x : G, (weightProj K G (YDDualHopf K G M₁) x (ydDualEmbed₁ K G M₁ φ)).toDual ap *
        (MonoidAlgebra.single x (1 : K) • (1 : YDDualHopf K G M₁)).toDual cq =
        (weightProj K G (YDDualHopf K G M₁) x (ydDualEmbed₁ K G M₁ φ)).toDual ap *
          ydCounit K G M₁ cq := fun x ↦ by
      rw [IsYDAlgebra.smul_one, YDDualHopf.toDual_one]
    simp_rw [hsm, ← Finset.sum_mul, ← LinearMap.sum_apply, ← YDDualHopf.toDual_sum,
      ydSum_weightProj]
  have hterm2 : ydDualPair K G M₁ (BraidedTensor.btmul 1 (ydDualEmbed₁ K G M₁ φ)) ap cq =
      ydCounit K G M₁ ap * (ydDualEmbed₁ K G M₁ φ).toDual cq := by
    rw [ydDualPair_btmul_of_mem_weightSpace_left
      (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)), single_one_one_smul,
      YDDualHopf.toDual_one]
  rw [ydDualPair_ydDualComul, map_add, LinearMap.add_apply, LinearMap.add_apply, hterm1, hterm2]
  have h1 := ydDualEmbed₁_mem_ydDualDegSpace (K := K) (G := G) φ
  by_cases hp : p = 1
  · subst hp
    by_cases hq : q = 0
    · subst hq
      have hcq0 : cq = ydCounit K G M₁ cq • (1 : YDNicholsAlgebra K G M₁) := by
        conv_lhs => rw [← ydDegProj_of_mem hcq, ydDegProj_zero_eq_counit,
          Algebra.algebraMap_eq_smul_one]
      rw [ydCounit_eq_zero_of_mem_ydDegSpace one_ne_zero hap, zero_mul, add_zero]
      conv_lhs => rw [hcq0, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
      ring
    · rw [h1 (1 + q) (by omega) _ (mul_mem_ydDegSpace hap hcq),
        ydCounit_eq_zero_of_mem_ydDegSpace hq hcq, mul_zero,
        ydCounit_eq_zero_of_mem_ydDegSpace one_ne_zero hap, zero_mul, add_zero]
  · by_cases hq : q = 1
    · subst hq
      by_cases hp0 : p = 0
      · subst hp0
        have hap0 : ap = ydCounit K G M₁ ap • (1 : YDNicholsAlgebra K G M₁) := by
          conv_lhs => rw [← ydDegProj_of_mem hap, ydDegProj_zero_eq_counit,
            Algebra.algebraMap_eq_smul_one]
        rw [h1 0 (by decide) _ hap, zero_mul, zero_add]
        conv_lhs => rw [hap0, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
      · rw [h1 (p + 1) (by omega) _ (mul_mem_ydDegSpace hap hcq), h1 p hp _ hap, zero_mul,
          ydCounit_eq_zero_of_mem_ydDegSpace hp0 hap, zero_mul, add_zero]
    · rw [h1 p hp _ hap, zero_mul, h1 q hq _ hcq, mul_zero, add_zero]
      by_cases hpq : p + q = 1
      · omega
      · exact h1 (p + q) hpq _ (mul_mem_ydDegSpace hap hcq)

end DualCoproduct

end NicholsAlgebra
