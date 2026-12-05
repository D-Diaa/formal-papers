module

public import PaperLib.Algebra.KoszulTateResolutions.DividedPowerShift
public import PaperLib.Algebra.KoszulTateResolutions.TateExtension

import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Cycle Killing, High-Degree Stability, and Tate's Divided-Power Shift Sequence

For a differential graded `R`-algebra `(A, dA)` over a commutative ring `R`, this module proves
the homological properties of odd-degree exterior and even-degree divided-power Tate adjunctions:
- **Retractions and augmentations**: `TauCeti.exteriorTateRetraction` and `TauCeti.dpTateRetraction`
  retract Tate extensions onto `A`, and for `q ≤ -2` extend augmentations into `trivialGrading` to
  `TauCeti.exteriorTateAugmentation` and `TauCeti.dpTateAugmentation`.
- **Stability (`p ≥ q + 1`) and cycle killing (`q + 1`)**: left inclusion gives piece equivalences
  `TauCeti.exteriorTatePieceEquiv`, `TauCeti.dpTatePieceEquiv`, cohomology equivalences
  `TauCeti.exteriorTateCohomologyEquiv`, `TauCeti.dpTateCohomologyEquiv`, and `H^{q+1}` killing.
- **Rank-one exactness (`p = q`)**: `TauCeti.exteriorTateRankOneEquiv` (`M = R`) and Tate's shift
  exact sequence (`TauCeti.dpTateShift`, `TauCeti.dpTateSection`, `TauCeti.dpTateAugProj`, `V = R`)
  yield degree-`q` exactness (`TauCeti.exactAt_exteriorTate_self`, `TauCeti.exactAt_dpTate_self`).

## Main declarations
- `TauCeti.exteriorTateRetraction`, `TauCeti.dpTateRetraction`, `TauCeti.exteriorTateAugmentation`,
  `TauCeti.dpTateAugmentation`, `TauCeti.exteriorTatePieceEquiv`, `TauCeti.dpTatePieceEquiv`,
  `TauCeti.exteriorTateCohomologyEquiv`, `TauCeti.dpTateCohomologyEquiv`.
- `TauCeti.exteriorTateRankOneEquiv`, `TauCeti.exteriorTateRankOnePieceEquiv`,
  `TauCeti.exactAt_exteriorTate_self`, `TauCeti.dpTateShift`, `TauCeti.dpTateSection`,
  `TauCeti.dpTateAugProj`, `TauCeti.ker_dpTateShift`, `TauCeti.dpTateShift_comm_differential`,
  `TauCeti.dpTateDifferential_dpTateSection_of_mem`, `TauCeti.exactAt_dpTate_self`.
-/
public section
open DividedPowerAlgebra _root_.ExteriorAlgebra
open scoped DirectSum TensorProduct
namespace TauCeti
local notation "ExtAlg" => _root_.ExteriorAlgebra
local notation "extGrad" => exteriorScaledGrading
local notation "dpGrad" => dividedPowerScaledGrading
local notation "gtGrad" => gradedTensorGrading
section Retractions
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
private theorem tmul_one_mul_tmul {B : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B}
    [GradedAlgebra ℬ] (a b : A) (u : B) :
    ((a ᵍ⊗ₜ[R] (1 : B) : 𝒜 ᵍ⊗[R] ℬ) * (b ᵍ⊗ₜ[R] u)) = (a * b) ᵍ⊗ₜ[R] u := by
  rw [← GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ b u, ← mul_assoc, ←
    gradedTensorIncludeLeft_apply 𝒜 ℬ a, ← gradedTensorIncludeLeft_apply 𝒜 ℬ b, ← map_mul,
    gradedTensorIncludeLeft_apply 𝒜 ℬ (a * b),
    GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ (a * b) u]
section GenericRetraction
variable {B : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
private noncomputable def gradedTensorGradedRetraction {εB : B →ₐ[R] R} (hεB : ∀ ⦃j : ℤ⦄, j ≠ 0 → ∀
    b ∈ ℬ j, εB b = 0) : gtGrad 𝒜 ℬ →ₐᵍ[R] 𝒜 :=
  gradedTensorLift 𝒜 ℬ 𝒜 (GradedAlgHom.id R 𝒜)
    { toAlgHom := (Algebra.ofId R A).comp εB, map_mem {j b} hb :=
        (eq_or_ne j 0).elim (fun h ↦ h ▸ SetLike.algebraMap_mem_graded 𝒜 (εB b)) fun hj ↦ by
          change algebraMap R A (εB b) ∈ 𝒜 j; rw [hεB hj b hb, map_zero]; exact zero_mem _ }
    fun {i j} a b ↦ by
      change a.1 * algebraMap R A (εB b.1) = (-1 : ℤˣ) ^ (j * i) • (algebraMap R A (εB b.1) * a.1)
      rcases eq_or_ne j 0 with rfl | hj
      · rw [zero_mul, zpow_zero, one_smul, Algebra.commutes]
      · rw [hεB hj b.1 b.2, map_zero, mul_zero, zero_mul, smul_zero]

private theorem gradedTensorGradedRetraction_tmul {εB : B →ₐ[R] R} (hεB : ∀ ⦃j : ℤ⦄, j ≠ 0 → ∀ b ∈ ℬ
    j, εB b = 0) (a : A) (b : B) : gradedTensorGradedRetraction (𝒜 := 𝒜) (ℬ := ℬ) hεB (a ᵍ⊗ₜ[R] b) =
    εB b • a := by
  rw [gradedTensorGradedRetraction, gradedTensorLift_tmul]
  change a * algebraMap R A (εB b) = εB b • a; rw [← Algebra.commutes, ← Algebra.smul_def]

private theorem gradedTensorGradedRetraction_comp_includeLeft {εB : B →ₐ[R] R} (hεB : ∀ ⦃j : ℤ⦄, j ≠
    0 → ∀ b ∈ ℬ j, εB b = 0) : (gradedTensorGradedRetraction (𝒜 := 𝒜) (ℬ := ℬ) hεB).toAlgHom.comp
    (gradedTensorIncludeLeft 𝒜 ℬ).toAlgHom = AlgHom.id R A := by
  ext a; change gradedTensorGradedRetraction hεB (gradedTensorIncludeLeft 𝒜 ℬ a) = a
  rw [gradedTensorIncludeLeft_apply, gradedTensorGradedRetraction_tmul, map_one, one_smul]

private noncomputable def gradedTensorMapRight (φ : B →ₗ[R] B) : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ) :=
  (GradedTensorProduct.of R 𝒜 ℬ).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ ∘ₗ
    (GradedTensorProduct.of R 𝒜 ℬ).symm.toLinearMap

private theorem gradedTensorMapRight_tmul (φ : B →ₗ[R] B) (a : A) (b : B) :
    gradedTensorMapRight (𝒜 := 𝒜) (ℬ := ℬ) φ (a ᵍ⊗ₜ[R] b) = a ᵍ⊗ₜ[R] φ b := by
  simp [gradedTensorMapRight]
end GenericRetraction
private theorem aug_eq_zero_of_mem_coarsen_natScale {B : Type*} [Ring B] [Algebra R B] {ℳ : ℕ →
    Submodule R B} (εB : B →ₐ[R] R) (hsucc : ∀ k : ℕ, ∀ x ∈ ℳ (k + 1), εB x = 0) {q j : ℤ} (hj : j ≠
    0) {u : B} (hu : u ∈ coarsenGrading ℳ (natScaleAddMonoidHom q) j) : εB u = 0 :=
  coarsenGrading_induction (motive := fun x ↦ εB x = 0) hu (fun n hn x hx ↦ match n with
    | 0 => absurd (by
        rw [natScaleAddMonoidHom_apply, Nat.cast_zero, zero_mul] at hn; exact hn.symm) hj
    | k + 1 => hsucc k x hx) (map_zero _) fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero]
section ExtRet
variable {M : Type*} [AddCommGroup M] [Module R M] {q : ℤ}
private noncomputable def extGradedRet : gtGrad 𝒜 (extGrad R M q) →ₐᵍ[R] 𝒜 :=
  gradedTensorGradedRetraction (εB := algebraMapInv) fun _ hj _ hu ↦ by
    rw [exteriorScaledGrading_def] at hu
    refine aug_eq_zero_of_mem_coarsen_natScale algebraMapInv (fun k x hx ↦ ?_) hj hu
    rw [exteriorPower, pow_succ'] at hx; exact Submodule.mul_induction_on hx (fun _ ⟨_, h⟩ _ _ ↦ by
      rw [← h, map_mul, algebraMapInv_ι, zero_mul])
      fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero]

/-- Canonical `R`-algebra retraction `(𝒜 ᵍ⊗[R] exteriorScaledGrading R M q) →ₐ[R] A`. -/
noncomputable def exteriorTateRetraction : (𝒜 ᵍ⊗[R] extGrad R M q) →ₐ[R] A :=
  (extGradedRet (𝒜 := 𝒜) (M := M) (q := q)).toAlgHom

/-- Action of `exteriorTateRetraction` on a pure tensor `a ᵍ⊗ₜ[R] u`. -/
@[simp, grind =] theorem exteriorTateRetraction_tmul (a : A) (u : ExtAlg R M) :
    exteriorTateRetraction (a ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] extGrad R M q) = algebraMapInv u • a :=
  gradedTensorGradedRetraction_tmul (𝒜 := 𝒜) (ℬ := extGrad R M q) _ a u

/-- `exteriorTateRetraction` preserves every homogeneous degree `p`. -/
theorem exteriorTateRetraction_mem {p : ℤ} {x : 𝒜 ᵍ⊗[R] extGrad R M q}
    (hx : x ∈ gtGrad 𝒜 (extGrad R M q) p) : exteriorTateRetraction x ∈ 𝒜 p :=
  extGradedRet.map_mem hx

/-- `exteriorTateRetraction` is a left inverse to `gradedTensorIncludeLeft`. -/
@[simp, grind =] theorem exteriorTateRetraction_comp_includeLeft : (exteriorTateRetraction (𝒜 := 𝒜)
    (M := M) (q := q)).comp (gradedTensorIncludeLeft 𝒜 (extGrad R M q)).toAlgHom = AlgHom.id R A :=
  gradedTensorGradedRetraction_comp_includeLeft (𝒜 := 𝒜) (ℬ := extGrad R M q) _
end ExtRet
section DPRet
variable {V : Type*} [AddCommGroup V] [Module R V] {q : ℤ}
private noncomputable def dpGradedRet : gtGrad 𝒜 (dpGrad R V q) →ₐᵍ[R] 𝒜 :=
  gradedTensorGradedRetraction (εB := augmentation R V) fun _ hj _ hw ↦ by
    rw [dividedPowerScaledGrading_def] at hw
    refine aug_eq_zero_of_mem_coarsen_natScale (augmentation R V) (fun k x hx ↦ ?_) hj hw
    have h0 := DirectSum.decompose_of_mem_ne (homogeneousSubmodule (R := R) (M := V)) hx
      k.succ_ne_zero
    rw [coe_decompose_apply_zero] at h0; have haug := congrArg (augmentation R V) h0
    rwa [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_zero] at haug

/-- Canonical `R`-algebra retraction `(𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q) →ₐ[R] A`. -/
noncomputable def dpTateRetraction : (𝒜 ᵍ⊗[R] dpGrad R V q) →ₐ[R] A :=
  (dpGradedRet (𝒜 := 𝒜) (V := V) (q := q)).toAlgHom

/-- Action of `dpTateRetraction` on a pure tensor `a ᵍ⊗ₜ[R] w`. -/
@[simp, grind =] theorem dpTateRetraction_tmul (a : A) (w : DividedPowerAlgebra R V) :
    dpTateRetraction (a ᵍ⊗ₜ[R] w : 𝒜 ᵍ⊗[R] dpGrad R V q) = augmentation R V w • a :=
  gradedTensorGradedRetraction_tmul (𝒜 := 𝒜) (ℬ := dpGrad R V q) _ a w

/-- `dpTateRetraction` preserves every homogeneous degree `p`. -/
theorem dpTateRetraction_mem {p : ℤ} {x : 𝒜 ᵍ⊗[R] dpGrad R V q}
    (hx : x ∈ gtGrad 𝒜 (dpGrad R V q) p) : dpTateRetraction x ∈ 𝒜 p := dpGradedRet.map_mem hx

/-- `dpTateRetraction` is a left inverse to `gradedTensorIncludeLeft`. -/
@[simp, grind =] theorem dpTateRetraction_comp_includeLeft : (dpTateRetraction (𝒜 := 𝒜) (V := V)
    (q := q)).comp (gradedTensorIncludeLeft 𝒜 (dpGrad R V q)).toAlgHom = AlgHom.id R A :=
  gradedTensorGradedRetraction_comp_includeLeft (𝒜 := 𝒜) (ℬ := dpGrad R V q) _
end DPRet
end Retractions
section GenericHelpers
variable {R S A B : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
variable (𝒜 ℬ) in
private abbrev PieceSurj (k : ℤ) : Prop :=
  gtGrad 𝒜 ℬ k = (𝒜 k).map (gradedTensorIncludeLeft 𝒜 ℬ).toAlgHom.toLinearMap

private theorem gradedTensorGrading_eq_map_of_neg (hnp : IsNonpositivelyGraded 𝒜) (hℬ0 : ∀ b ∈ ℬ 0,
    ∃ r : R, b = algebraMap R B r) (hℬ_pos : ∀ ⦃s : ℤ⦄, 0 < s → ℬ s = ⊥) {q : ℤ} (hℬ_gap : ∀ ⦃s :
    ℤ⦄, q < s → s < 0 → ℬ s = ⊥) {p : ℤ} (hp : q + 1 ≤ p) : PieceSurj 𝒜 ℬ p := by
  rw [PieceSurj, show (gradedTensorIncludeLeft 𝒜 ℬ).toAlgHom.toLinearMap =
    (GradedTensorProduct.includeLeft 𝒜 ℬ).toLinearMap from LinearMap.ext fun a ↦
    gradedTensorIncludeLeft_apply 𝒜 ℬ a]
  refine gradedTensorGrading_eq_map_includeLeft hℬ0 fun i j hij hj0 ↦ (lt_or_gt_of_ne hj0).elim
    (fun hj_neg ↦ (lt_or_ge q j).elim (fun hqj ↦ Or.inr (hℬ_gap hqj hj_neg))
      fun _ ↦ Or.inl (hnp.eq_bot_of_pos (by omega))) fun hj_pos ↦ Or.inr (hℬ_pos hj_pos)

private theorem exists_mem_of_map_eq {k : ℤ} (hmap : PieceSurj 𝒜 ℬ k) {w : 𝒜 ᵍ⊗[R] ℬ}
    (hw : w ∈ gtGrad 𝒜 ℬ k) : ∃ a ∈ 𝒜 k, a ᵍ⊗ₜ[R] (1 : B) = w := by
  obtain ⟨a, ha, hfa⟩ : w ∈ (𝒜 k).map (gradedTensorIncludeLeft 𝒜 ℬ).toAlgHom.toLinearMap :=
    hmap ▸ hw
  rw [AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, gradedTensorIncludeLeft_apply] at hfa
  exact ⟨a, ha, hfa⟩

private noncomputable def pieceEquivOfRetraction {p : ℤ} (hmap : PieceSurj 𝒜 ℬ p)
    (ret : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] A) (hret_mem : ∀ {x : 𝒜 ᵍ⊗[R] ℬ}, x ∈ gtGrad 𝒜 ℬ p → ret x ∈ 𝒜 p)
    (hret_left : ∀ a : A, ret (a ᵍ⊗ₜ[R] (1 : B)) = a) : 𝒜 p ≃ₗ[R] gtGrad 𝒜 ℬ p where
  toFun a := ⟨(a : A) ᵍ⊗ₜ[R] (1 : B), by
    simpa only [add_zero] using tmul_mem_gradedTensorGrading 𝒜 ℬ a.2 (SetLike.one_mem_graded ℬ)⟩
  map_add' x y := Subtype.ext (gradedTensor_add_tmul 𝒜 ℬ x.1 y.1 (1 : B))
  map_smul' r x := Subtype.ext (gradedTensor_smul_tmul 𝒜 ℬ r x.1 (1 : B))
  invFun x := ⟨ret x.1, hret_mem x.2⟩
  left_inv a := Subtype.ext (hret_left a.1)
  right_inv x := Subtype.ext <| by
    obtain ⟨a, -, ha⟩ := exists_mem_of_map_eq hmap x.2
    change (ret x.1) ᵍ⊗ₜ[R] (1 : B) = x.1; rw [← ha, hret_left]
section DGAHelpers
variable {dA : A →ₗ[R] A} {dB : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra (gtGrad 𝒜 ℬ) dB}
private structure LeftInc (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra (gtGrad 𝒜 ℬ) dB) where
  hom : DGAlgHom hA hB
  apply_eq : ∀ a : A, hom a = a ᵍ⊗ₜ[R] (1 : B)
  inj : Function.Injective hom

private theorem exists_mem_preimage_dA (ι : LeftInc hA hB) {p : ℤ} (hprev : PieceSurj 𝒜 ℬ (p - 1))
    {a : A} (ha : a ∈ 𝒜 p) (hb : ι.hom a ∈ LinearMap.range dB) : ∃ c : A, dA c = a := by
  obtain ⟨w₀, hw₀⟩ := hb
  obtain ⟨c, -, hfc⟩ := exists_mem_of_map_eq hprev (DirectSum.decompose (gtGrad 𝒜 ℬ) w₀ (p - 1)).2
  refine ⟨c, ι.inj ?_⟩; rw [← ι.hom.map_d, ι.apply_eq, hfc]
  have hstep := hB.toIsNonUnitalDGAlgebra.map_decompose (p - 1) w₀
  rwa [sub_add_cancel, hw₀, DirectSum.decompose_of_mem_same _ (GradedFunLike.map_mem ι.hom ha)]
    at hstep

private theorem surjective_cohomologyMap_of_piece_eq (ι : LeftInc hA hB) {p : ℤ}
    (hmap_curr : PieceSurj 𝒜 ℬ p) : Function.Surjective (fun x : hA.cohomologyGrading p ↦
      (⟨ι.hom.cohomologyMap x.1, ι.hom.cohomologyMap.map_mem x.2⟩ : hB.cohomologyGrading p)) := by
  rintro ⟨y, hy⟩; obtain ⟨zc, hzc, rfl⟩ := hB.mem_cohomologyGrading.mp hy
  obtain ⟨a, ha, hfa⟩ := exists_mem_of_map_eq hmap_curr hzc
  have hfa' : ι.hom a = (zc : 𝒜 ᵍ⊗[R] ℬ) := (ι.apply_eq a).trans hfa
  have hda : dA a = 0 := ι.inj (by rw [map_zero, ← ι.hom.map_d, hfa', hB.mem_cycles.mp zc.2])
  refine ⟨⟨Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr hda⟩,
    hA.mem_cohomologyGrading.mpr ⟨_, ha, rfl⟩⟩, Subtype.ext ?_⟩
  dsimp only; rw [DGAlgHom.cohomologyMap_mk]
  exact congrArg (Ideal.Quotient.mk hB.boundaries.asIdeal)
    (Subtype.ext ((ι.hom.cyclesMap_apply_coe _).trans hfa'))

private noncomputable def cohomologyEquivOfPieceEq (ι : LeftInc hA hB) {p : ℤ} (hmap_prev :
    PieceSurj 𝒜 ℬ (p - 1)) (hmap_curr : PieceSurj 𝒜 ℬ p) : hA.cohomologyGrading p ≃ₗ[R]
    hB.cohomologyGrading p :=
  LinearEquiv.ofBijective ((ι.hom.cohomologyMap.toAlgHom.toLinearMap.comp
      (hA.cohomologyGrading p).subtype).codRestrict (hB.cohomologyGrading p)
      fun x ↦ ι.hom.cohomologyMap.map_mem x.2)
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      obtain ⟨zc, hzc, hmk⟩ := hA.mem_cohomologyGrading.mp x.2
      have h0 : ι.hom.cohomologyMap (Ideal.Quotient.mk hA.boundaries.asIdeal zc) = 0 :=
        hmk.symm ▸ congrArg Subtype.val hx
      rw [DGAlgHom.cohomologyMap_mk, hB.quotientMk_eq_zero_iff, hB.mem_boundaries,
        ι.hom.cyclesMap_apply_coe] at h0
      apply Subtype.ext; rw [Submodule.coe_zero, ← hmk, hA.quotientMk_eq_zero_iff]
      exact hA.mem_boundaries.mpr (exists_mem_preimage_dA ι hmap_prev hzc h0),
      surjective_cohomologyMap_of_piece_eq ι hmap_curr⟩

private theorem exactAt_iff_of_cohomologyEquiv {p : ℤ}
    (e : hA.cohomologyGrading p ≃ₗ[R] hB.cohomologyGrading p) : hB.ExactAt p ↔ hA.ExactAt p := by
  rw [hB.exactAt_iff_cohomologyGrading_eq_bot, hA.exactAt_iff_cohomologyGrading_eq_bot,
    Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  exact ⟨fun h x hx ↦ congrArg Subtype.val (e.injective (Subtype.ext ((h _ (e ⟨x, hx⟩).2).trans
      (congrArg Subtype.val (map_zero e)).symm))),
    fun h y hy ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext
      ((h _ (e.symm ⟨y, hy⟩).2).trans (congrArg Subtype.val (map_zero e.symm)).symm)))⟩

private noncomputable def augOfRetraction (ret : (𝒜 ᵍ⊗[R] ℬ) →ₐ[R] A) (hret_mem : ∀ {p : ℤ} {x : 𝒜
    ᵍ⊗[R] ℬ}, x ∈ gtGrad 𝒜 ℬ p → ret x ∈ 𝒜 p) (hret_tmul : ∀ a : A, ∀ u : B, ∃ r : R, ret (a ᵍ⊗ₜ[R]
    u) = r • a) (δ : B →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)) (hdB : ∀ a u, dB (a ᵍ⊗ₜ[R] u) = dA a ᵍ⊗ₜ[R] u +
    ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 a ᵍ⊗ₜ[R] 1) * δ u) (ε : DGAlgHom hA
    (isDGAlgebra_zero (trivialGrading R S))) (hδ : ∀ u : B, (ε.toGradedAlgHom.toAlgHom.comp ret) (δ
    u) = 0) : DGAlgHom hB (isDGAlgebra_zero (trivialGrading R S)) where
  toGradedAlgHom := { toAlgHom := ε.toGradedAlgHom.toAlgHom.comp ret
                      map_mem {_ _} hx := GradedFunLike.map_mem ε (hret_mem hx) }
  map_d' x := (LinearMap.congr_fun (gradedTensor_linearMap_ext 𝒜 ℬ
    (f := (ε.toGradedAlgHom.toAlgHom.comp ret).toLinearMap ∘ₗ dB) (g := 0) fun _ _ a _ u _ ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply]
      rw [hdB, map_add, map_mul, hδ u, mul_zero, add_zero, AlgHom.comp_apply]
      obtain ⟨r, hr⟩ := hret_tmul (dA a) u; change ε (ret (dA a ᵍ⊗ₜ[R] u)) = 0
      rw [hr, Algebra.smul_def, map_mul, ← ε.map_d a, LinearMap.zero_apply, mul_zero]) x).symm

private theorem aug_surj_zero_iff (ι : LeftInc hA hB) (ε : DGAlgHom hA (isDGAlgebra_zero
    (trivialGrading R S))) (εB : DGAlgHom hB (isDGAlgebra_zero (trivialGrading R S))) (hcomp :
    εB.comp ι.hom = ε) (hmap0 : PieceSurj 𝒜 ℬ 0) : (∀ s : S, ∃ w ∈ gtGrad 𝒜 ℬ 0, dB w = 0 ∧ εB w =
    s) ↔ (∀ s : S, ∃ a ∈ 𝒜 0, dA a = 0 ∧ ε a = s) :=
  ⟨fun h s ↦ by
    obtain ⟨w, hw0, hdw, hεw⟩ := h s; obtain ⟨a, ha0, hfa⟩ := exists_mem_of_map_eq hmap0 hw0
    have hfa' : ι.hom a = w := (ι.apply_eq a).trans hfa
    exact ⟨a, ha0, ι.inj (by rw [map_zero, ← ι.hom.map_d, hfa', hdw]),
      by rw [← hcomp, DGAlgHom.comp_apply, hfa', hεw]⟩, fun h s ↦ by
      obtain ⟨a, ha0, hda, hεa⟩ := h s
      exact ⟨ι.hom a, GradedFunLike.map_mem ι.hom ha0, by rw [ι.hom.map_d, hda, map_zero],
        by rw [← DGAlgHom.comp_apply, hcomp, hεa]⟩⟩

private theorem aug_ker_zero_iff (ι : LeftInc hA hB) (ε : DGAlgHom hA (isDGAlgebra_zero
    (trivialGrading R S))) (εB : DGAlgHom hB (isDGAlgebra_zero (trivialGrading R S))) (hcomp :
    εB.comp ι.hom = ε) (hmap_neg1 : PieceSurj 𝒜 ℬ (-1)) (hmap0 : PieceSurj 𝒜 ℬ 0) : (∀ w ∈ gtGrad 𝒜
    ℬ 0, dB w = 0 → εB w = 0 → w ∈ LinearMap.range dB) ↔ (∀ a ∈ 𝒜 0, dA a = 0 → ε a = 0 → a ∈
    LinearMap.range dA) :=
  ⟨fun h a ha0 hda hεa ↦ exists_mem_preimage_dA ι (p := 0) (by simpa using hmap_neg1) ha0
      (h (ι.hom a) (GradedFunLike.map_mem ι.hom ha0) (by rw [ι.hom.map_d, hda, map_zero])
        (by rw [← DGAlgHom.comp_apply, hcomp, hεa])), fun h w hw0 hdw hεw ↦ by
      obtain ⟨a, ha0, hfa⟩ := exists_mem_of_map_eq hmap0 hw0
      have hfa' : ι.hom a = w := (ι.apply_eq a).trans hfa
      obtain ⟨u, hu⟩ := h a ha0 (ι.inj (by rw [map_zero, ← ι.hom.map_d, hfa', hdw]))
        (by rw [← hcomp, DGAlgHom.comp_apply, hfa', hεw])
      exact ⟨ι.hom u, by rw [ι.hom.map_d, hu, hfa']⟩⟩

private theorem cohomologyMap_mk_eq_zero_of_mem_range (f : DGAlgHom hA hB) {a : A} (ha : dA a = 0)
    (hrange : f a ∈ LinearMap.range dB) : f.cohomologyMap (Ideal.Quotient.mk hA.boundaries.asIdeal
    ⟨a, hA.mem_cycles.mpr ha⟩) = 0 := by
  rw [DGAlgHom.cohomologyMap_mk, hB.quotientMk_eq_zero_iff, hB.mem_boundaries,
    DGAlgHom.cyclesMap_apply_coe]; exact hrange

private theorem exactAt_succ_of_surjective_generic {X : Type*} {q : ℤ} (ι : LeftInc hA hB) {z : X →
    A} (hkilled : ∀ x : X, ι.hom (z x) ∈ LinearMap.range dB) (hmap : PieceSurj 𝒜 ℬ (q + 1)) (hsurj :
    ∀ c ∈ 𝒜 (q + 1), dA c = 0 → ∃ x : X, c - z x ∈ LinearMap.range dA) : hB.ExactAt (q + 1) := by
  rw [hB.exactAt_iff]; intro w hw hdw; obtain ⟨c, hc, hfc⟩ := exists_mem_of_map_eq hmap hw
  have hfc' : ι.hom c = w := (ι.apply_eq c).trans hfc
  obtain ⟨x, u, hu⟩ := hsurj c hc (ι.inj (by rw [map_zero, ← ι.hom.map_d, hfc', hdw]))
  obtain ⟨g, hg⟩ := hkilled x
  exact ⟨g + ι.hom u, by rw [map_add, hg, ι.hom.map_d, hu, map_sub, add_sub_cancel, hfc']⟩

private theorem exists_preimage_of_ann_zero (hA : IsDGAlgebra 𝒜 dA) {q : ℤ} {z₁ : A} (hz₁_mem : z₁ ∈
    𝒜 (q + 1)) (hz₁_ker : dA z₁ = 0) (hexact : hA.ExactAt q) (hann : ∀ r ∈ 𝒜 0, r * z₁ ∈
    LinearMap.range dA → r ∈ LinearMap.range dA) {a r : A} (ha : a ∈ 𝒜 q) (hr0 : r ∈ 𝒜 0) (hd0 : dA
    a + r * z₁ = 0) : ∃ c ∈ 𝒜 (-1), dA c = r ∧ ∃ u : A, dA u = a + c * z₁ := by
  obtain ⟨c₀, hc₀⟩ := hann r hr0 ⟨-a, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hd0).symm⟩
  let c : A := (DirectSum.decompose 𝒜 c₀ (-1) : A)
  have hc_mem : c ∈ 𝒜 (-1) := (DirectSum.decompose 𝒜 c₀ (-1)).2
  have hdc : dA c = r := by
    have hstep := hA.toIsNonUnitalDGAlgebra.map_decompose (-1) c₀
    rwa [neg_add_cancel, hc₀, DirectSum.decompose_of_mem_same 𝒜 hr0] at hstep
  exact ⟨c, hc_mem, hdc, hA.exactAt_iff.mp hexact
    (add_mem ha ((show (-1 : ℤ) + (q + 1) = q by ring) ▸ SetLike.mul_mem_graded hc_mem hz₁_mem))
    (by rw [map_add, hA.leibniz hc_mem z₁, hdc, hz₁_ker, mul_zero, smul_zero, add_zero, hd0])⟩
end DGAHelpers
end GenericHelpers
section ExteriorCycleKilling
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {M : Type*} [AddCommGroup M] [Module R M] {q : ℤ}
/-- Homogeneous piece stability (`p ≥ q + 1`) for the exterior Tate carrier (`q < 0`). -/
theorem gradedTensorGrading_exteriorScaledGrading_eq_map_includeLeft (hnp : IsNonpositivelyGraded 𝒜)
    {p : ℤ} (hqn : q < 0) (hp : q + 1 ≤ p) : gtGrad 𝒜 (extGrad R M q) p = (𝒜 p).map
    (gradedTensorIncludeLeft 𝒜 (extGrad R M q)).toLinearMap :=
  gradedTensorGrading_eq_map_of_neg hnp (fun b hb ↦ by
      rw [exteriorScaledGrading_zero_of_ne_zero hqn.ne, exteriorPower, pow_zero] at hb
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hb; exact ⟨r, rfl⟩)
    (fun _ hs ↦ exteriorScaledGrading_eq_bot_of_neg_of_pos hqn hs)
    (fun _ hqs hs0 ↦ exteriorScaledGrading_eq_bot_of_gt_of_neg hqn hqs hs0) hp

private theorem extMap (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q < 0) (hp : q + 1 ≤ p) :
    PieceSurj 𝒜 (extGrad R M q) p :=
  gradedTensorGrading_exteriorScaledGrading_eq_map_includeLeft hnp hqn hp

/-- Canonical `R`-linear piece isomorphism (`p ≥ q + 1`, `q < 0`) for the exterior Tate carrier. -/
noncomputable def exteriorTatePieceEquiv (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q < 0) (hp :
    q + 1 ≤ p) : 𝒜 p ≃ₗ[R] gtGrad 𝒜 (extGrad R M q) p :=
  pieceEquivOfRetraction (extMap hnp hqn hp)
    (exteriorTateRetraction (𝒜 := 𝒜) (M := M) (q := q)).toLinearMap
    (fun hx ↦ exteriorTateRetraction_mem hx)
    fun a ↦ by rw [AlgHom.toLinearMap_apply, exteriorTateRetraction_tmul, map_one, one_smul]

/-- The underlying element of `exteriorTatePieceEquiv` on `a : 𝒜 p` is `(a : A) ᵍ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem coe_exteriorTatePieceEquiv_apply (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ}
    (hqn : q < 0) (hp : q + 1 ≤ p) (a : 𝒜 p) : (exteriorTatePieceEquiv (M := M) hnp hqn hp a : 𝒜
    ᵍ⊗[R] extGrad R M q) = (a : A) ᵍ⊗ₜ[R] (1 : ExtAlg R M) := by rfl

/-- The inverse of `exteriorTatePieceEquiv` applies `exteriorTateRetraction`. -/
@[simp, grind =] theorem coe_exteriorTatePieceEquiv_symm_apply (hnp : IsNonpositivelyGraded 𝒜) {p :
    ℤ} (hqn : q < 0) (hp : q + 1 ≤ p) (x : gtGrad 𝒜 (extGrad R M q) p) : ((exteriorTatePieceEquiv (M
    := M) hnp hqn hp).symm x : A) = exteriorTateRetraction x.1 := by rfl
section ExteriorDGA
variable {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) (hq : Odd q) {z : M →ₗ[R] A}
  (hzm : ∀ m, z m ∈ 𝒜 (q + 1)) (hzk : ∀ m, dA (z m) = 0) (hzc : ∀ m a, z m * a = a * z m)
private noncomputable def extLeftInc : LeftInc hA (isDGAlgebra_exteriorTate hA hq hzm hzk hzc) :=
  ⟨exteriorTateIncludeLeft hA hq hzm hzk hzc, exteriorTateIncludeLeft_apply hA hq hzm hzk hzc,
    injective_exteriorTateIncludeLeft hA hq hzm hzk hzc⟩

/-- High-degree cohomology stability (`p > q + 1`) for the odd-degree exterior Tate extension. -/
noncomputable def exteriorTateCohomologyEquiv (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q < 0)
    (hp : q + 1 < p) : hA.cohomologyGrading p ≃ₗ[R] (isDGAlgebra_exteriorTate hA hq hzm hzk
    hzc).cohomologyGrading p :=
  cohomologyEquivOfPieceEq (extLeftInc hA hq hzm hzk hzc) (extMap hnp hqn (by omega))
    (extMap hnp hqn (by omega))

/-- `exteriorTateCohomologyEquiv` acts via `(exteriorTateIncludeLeft _).cohomologyMap`. -/
@[simp, grind =] theorem coe_exteriorTateCohomologyEquiv_apply (hnp : IsNonpositivelyGraded 𝒜) {p :
    ℤ} (hqn : q < 0) (hp : q + 1 < p) (x : hA.cohomologyGrading p) : (exteriorTateCohomologyEquiv hA
    hq hzm hzk hzc hnp hqn hp x : (isDGAlgebra_exteriorTate hA hq hzm hzk hzc).Cohomology) =
    (exteriorTateIncludeLeft hA hq hzm hzk hzc).cohomologyMap x.1 := by rfl

/-- Exactness stability in degrees `p > q + 1` for the odd-degree exterior Tate extension. -/
theorem exactAt_exteriorTate_iff_of_gt (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q < 0) (hp : q
    + 1 < p) : (isDGAlgebra_exteriorTate hA hq hzm hzk hzc).ExactAt p ↔ hA.ExactAt p :=
  exactAt_iff_of_cohomologyEquiv (exteriorTateCohomologyEquiv hA hq hzm hzk hzc hnp hqn hp)
section ExteriorAug
variable {S : Type*} [CommRing S] [Algebra R S]
/-- Augmentation extension across an odd-degree exterior Tate adjunction (`q ≤ -2`). -/
noncomputable def exteriorTateAugmentation (hql : q ≤ -2) (ε : DGAlgHom hA (isDGAlgebra_zero
    (trivialGrading R S))) : DGAlgHom (isDGAlgebra_exteriorTate hA hq hzm hzk hzc) (isDGAlgebra_zero
    (trivialGrading R S)) :=
  augOfRetraction (exteriorTateRetraction (𝒜 := 𝒜) (M := M) (q := q))
    (fun hx ↦ exteriorTateRetraction_mem hx) (fun a u ↦ ⟨_, exteriorTateRetraction_tmul a u⟩)
    (exteriorTateDerivation 𝒜 hq z hzm) (exteriorTateDifferential_tmul dA hq hzm) ε <|
    _root_.ExteriorAlgebra.induction (fun _ ↦ by rw [exteriorTateDerivation_algebraMap, map_zero])
      (fun m ↦ by
        rw [exteriorTateDerivation_ι, AlgHom.comp_apply, exteriorTateRetraction_tmul, map_one,
          one_smul, GradedAlgHom.coe_toAlgHom]
        exact ((mem_trivialGrading_iff R S).mp
          (GradedFunLike.map_mem ε (hzm m))).resolve_left (by omega))
      (fun _ _ ihu ihv ↦ by
        rw [exteriorTateDerivation_mul, map_add, map_mul, map_mul, ihu, ihv, zero_mul, mul_zero,
          add_zero]) fun _ _ ihu ihv ↦ by rw [map_add, map_add, ihu, ihv, add_zero]

/-- Evaluation of `exteriorTateAugmentation` as `ε ∘ exteriorTateRetraction`. -/
@[simp, grind =] theorem exteriorTateAugmentation_apply (hql : q ≤ -2) (ε : DGAlgHom hA
    (isDGAlgebra_zero (trivialGrading R S))) (x : 𝒜 ᵍ⊗[R] extGrad R M q) : exteriorTateAugmentation
    hA hq hzm hzk hzc hql ε x = ε (exteriorTateRetraction x) := by rfl

/-- `exteriorTateAugmentation` extends `ε` along `exteriorTateIncludeLeft`. -/
@[simp, grind =] theorem exteriorTateAugmentation_comp_includeLeft (hql : q ≤ -2) (ε : DGAlgHom hA
    (isDGAlgebra_zero (trivialGrading R S))) : (exteriorTateAugmentation hA hq hzm hzk hzc hql
    ε).comp (exteriorTateIncludeLeft hA hq hzm hzk hzc) = ε := by
  ext a; rw [DGAlgHom.comp_apply, exteriorTateAugmentation_apply, exteriorTateIncludeLeft_apply,
    exteriorTateRetraction_tmul, map_one, one_smul]

/-- Preservation of degree-`0` cocycle surjectivity under `exteriorTateAugmentation` (`q ≤ -2`). -/
theorem exteriorTateAugmentation_surj_zero_iff (hnp : IsNonpositivelyGraded 𝒜) (hql : q ≤ -2) (ε :
    DGAlgHom hA (isDGAlgebra_zero (trivialGrading R S))) : (∀ s : S, ∃ w ∈ gtGrad 𝒜 (extGrad R M q)
    0, exteriorTateDifferential 𝒜 dA hq z hzm w = 0 ∧ exteriorTateAugmentation hA hq hzm hzk hzc hql
    ε w = s) ↔ (∀ s : S, ∃ a ∈ 𝒜 0, dA a = 0 ∧ ε a = s) :=
  aug_surj_zero_iff (extLeftInc hA hq hzm hzk hzc) ε _
    (exteriorTateAugmentation_comp_includeLeft hA hq hzm hzk hzc hql ε)
    (extMap hnp (by omega) (by omega))

/-- Preservation of the degree-`0` kernel-boundary condition under `exteriorTateAugmentation`. -/
theorem exteriorTateAugmentation_ker_zero_iff (hnp : IsNonpositivelyGraded 𝒜) (hql : q ≤ -2) (ε :
    DGAlgHom hA (isDGAlgebra_zero (trivialGrading R S))) : (∀ w ∈ gtGrad 𝒜 (extGrad R M q) 0,
    exteriorTateDifferential 𝒜 dA hq z hzm w = 0 → exteriorTateAugmentation hA hq hzm hzk hzc hql ε
    w = 0 → w ∈ LinearMap.range (exteriorTateDifferential 𝒜 dA hq z hzm)) ↔ (∀ a ∈ 𝒜 0, dA a = 0 → ε
    a = 0 → a ∈ LinearMap.range dA) :=
  aug_ker_zero_iff (extLeftInc hA hq hzm hzk hzc) ε _
    (exteriorTateAugmentation_comp_includeLeft hA hq hzm hzk hzc hql ε)
    (extMap hnp (by omega) (by omega)) (extMap hnp (by omega) (by omega))
end ExteriorAug
/-- Every cocycle `z m` adjoined in an odd-degree exterior Tate extension becomes a coboundary. -/
theorem exteriorTateIncludeLeft_z_mem_range (m : M) : exteriorTateIncludeLeft hA hq hzm hzk hzc (z
    m) ∈ LinearMap.range (exteriorTateDifferential 𝒜 dA hq z hzm) :=
  ⟨(1 : A) ᵍ⊗ₜ[R] ι R m, by
    rw [exteriorTateDifferential_one_tmul_ι hA hq hzm m, exteriorTateIncludeLeft_apply]⟩

/-- The cohomology class of `z m` maps to `0` in the exterior Tate extension. -/
theorem cohomologyMap_exteriorTateIncludeLeft_mk_z_eq_zero (m : M) :
    (exteriorTateIncludeLeft hA hq hzm hzk hzc).cohomologyMap (Ideal.Quotient.mk
    hA.boundaries.asIdeal ⟨z m, hA.mem_cycles.mpr (hzk m)⟩) = 0 :=
  cohomologyMap_mk_eq_zero_of_mem_range _ (hzk m)
    (exteriorTateIncludeLeft_z_mem_range hA hq hzm hzk hzc m)

/-- For `q < 0` and nonpositively graded `𝒜`, `exteriorTateIncludeLeft` surjects on `H^{q+1}`. -/
theorem surjective_cohomologyMap_exteriorTateIncludeLeft_succ (hnp : IsNonpositivelyGraded 𝒜) (hqn :
    q < 0) : Function.Surjective (fun x : hA.cohomologyGrading (q + 1) ↦ (⟨(exteriorTateIncludeLeft
    hA hq hzm hzk hzc).cohomologyMap x.1, (exteriorTateIncludeLeft hA hq hzm hzk
    hzc).cohomologyMap.map_mem x.2⟩ : (isDGAlgebra_exteriorTate hA hq hzm hzk hzc).cohomologyGrading
    (q + 1))) :=
  surjective_cohomologyMap_of_piece_eq (extLeftInc hA hq hzm hzk hzc) (extMap hnp hqn le_rfl)

/-- Exactness at `q + 1` of the exterior Tate extension (`q < 0`) when `z` spans `H^{q+1}(A)`. -/
theorem exactAt_exteriorTate_succ_of_surjective (hnp : IsNonpositivelyGraded 𝒜) (hqn : q < 0) (hsurj
    : ∀ c ∈ 𝒜 (q + 1), dA c = 0 → ∃ m : M, c - z m ∈ LinearMap.range dA) : (isDGAlgebra_exteriorTate
    hA hq hzm hzk hzc).ExactAt (q + 1) :=
  exactAt_succ_of_surjective_generic (extLeftInc hA hq hzm hzk hzc)
    (exteriorTateIncludeLeft_z_mem_range hA hq hzm hzk hzc) (extMap hnp hqn le_rfl) hsurj
end ExteriorDGA
end ExteriorCycleKilling
section DividedPowerCycleKilling
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {V : Type*} [AddCommGroup V] [Module R V] {q : ℤ}
/-- Homogeneous piece stability (`p ≥ q + 1`) for the divided-power Tate carrier (`q < 0`). -/
theorem gradedTensorGrading_dividedPowerScaledGrading_eq_map_includeLeft (hnp :
    IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q < 0) (hp : q + 1 ≤ p) : gtGrad 𝒜 (dpGrad R V q) p = (𝒜
    p).map (gradedTensorIncludeLeft 𝒜 (dpGrad R V q)).toLinearMap :=
  gradedTensorGrading_eq_map_of_neg hnp (fun b hb ↦ by
      rw [dividedPowerScaledGrading_zero_of_ne_zero hqn.ne] at hb; refine ⟨augmentation R V b, ?_⟩
      have h := congrArg Subtype.val ((homogeneousZeroEquiv R V).apply_symm_apply ⟨b, hb⟩)
      rwa [homogeneousZeroEquiv_symm_apply, coe_homogeneousZeroEquiv_apply, eq_comm] at h)
    (fun _ hs ↦ dividedPowerScaledGrading_eq_bot_of_neg_of_pos hqn hs)
    (fun _ hqs hs0 ↦ dividedPowerScaledGrading_eq_bot_of_gt_of_neg hqn hqs hs0) hp

private theorem dpMap (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q < 0) (hp : q + 1 ≤ p) :
    PieceSurj 𝒜 (dpGrad R V q) p :=
  gradedTensorGrading_dividedPowerScaledGrading_eq_map_includeLeft hnp hqn hp

/-- Canonical `R`-linear piece isomorphism (`p ≥ q + 1`, `q < 0`) for the divided-power carrier. -/
noncomputable def dpTatePieceEquiv (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q < 0) (hp : q + 1
    ≤ p) : 𝒜 p ≃ₗ[R] gtGrad 𝒜 (dpGrad R V q) p :=
  pieceEquivOfRetraction (dpMap hnp hqn hp)
    (dpTateRetraction (𝒜 := 𝒜) (V := V) (q := q)).toLinearMap (fun hx ↦ dpTateRetraction_mem hx)
    fun a ↦ by rw [AlgHom.toLinearMap_apply, dpTateRetraction_tmul, map_one, one_smul]

/-- The underlying element of `dpTatePieceEquiv` on `a : 𝒜 p` is `(a : A) ᵍ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem coe_dpTatePieceEquiv_apply (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q
    < 0) (hp : q + 1 ≤ p) (a : 𝒜 p) : (dpTatePieceEquiv (V := V) hnp hqn hp a : 𝒜 ᵍ⊗[R] dpGrad R V
    q) = (a : A) ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R V) := by rfl

/-- The inverse of `dpTatePieceEquiv` applies `dpTateRetraction`. -/
@[simp, grind =] theorem coe_dpTatePieceEquiv_symm_apply (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ}
    (hqn : q < 0) (hp : q + 1 ≤ p) (x : gtGrad 𝒜 (dpGrad R V q) p) : ((dpTatePieceEquiv (V := V) hnp
    hqn hp).symm x : A) = dpTateRetraction x.1 := by rfl
section DPDGA
variable {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) (hq : Even q) {z : V →ₗ[R] A}
  (hzm : ∀ v, z v ∈ 𝒜 (q + 1)) (hzk : ∀ v, dA (z v) = 0) (hzs : ∀ v, z v * z v = 0)
  (hzc : ∀ v ⦃k : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 k → z v * a = k.negOnePow • (a * z v))
private noncomputable def dpLeftInc : LeftInc hA (isDGAlgebra_dpTate hA hq hzm hzk hzs hzc) :=
  ⟨dpTateIncludeLeft hA hq hzm hzk hzs hzc, dpTateIncludeLeft_apply hA hq hzm hzk hzs hzc,
    injective_dpTateIncludeLeft hA hq hzm hzk hzs hzc⟩

/-- High-degree cohomology stability (`p > q + 1`) for the divided-power Tate extension. -/
noncomputable def dpTateCohomologyEquiv (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q < 0) (hp :
    q + 1 < p) : hA.cohomologyGrading p ≃ₗ[R] (isDGAlgebra_dpTate hA hq hzm hzk hzs
    hzc).cohomologyGrading p :=
  cohomologyEquivOfPieceEq (dpLeftInc hA hq hzm hzk hzs hzc) (dpMap hnp hqn (by omega))
    (dpMap hnp hqn (by omega))

/-- `dpTateCohomologyEquiv` acts via `(dpTateIncludeLeft _).cohomologyMap`. -/
@[simp, grind =] theorem coe_dpTateCohomologyEquiv_apply (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ}
    (hqn : q < 0) (hp : q + 1 < p) (x : hA.cohomologyGrading p) : (dpTateCohomologyEquiv hA hq hzm
    hzk hzs hzc hnp hqn hp x : (isDGAlgebra_dpTate hA hq hzm hzk hzs hzc).Cohomology) =
    (dpTateIncludeLeft hA hq hzm hzk hzs hzc).cohomologyMap x.1 := by rfl

/-- Exactness stability in degrees `p > q + 1` for the even-degree divided-power Tate extension. -/
theorem exactAt_dpTate_iff_of_gt (hnp : IsNonpositivelyGraded 𝒜) {p : ℤ} (hqn : q < 0) (hp : q + 1 <
    p) : (isDGAlgebra_dpTate hA hq hzm hzk hzs hzc).ExactAt p ↔ hA.ExactAt p :=
  exactAt_iff_of_cohomologyEquiv (dpTateCohomologyEquiv hA hq hzm hzk hzs hzc hnp hqn hp)
section DPAug
variable {S : Type*} [CommRing S] [Algebra R S]
/-- Augmentation extension across an even-degree divided-power Tate adjunction (`q ≤ -2`). -/
noncomputable def dpTateAugmentation (hql : q ≤ -2) (ε : DGAlgHom hA (isDGAlgebra_zero
    (trivialGrading R S))) : DGAlgHom (isDGAlgebra_dpTate hA hq hzm hzk hzs hzc) (isDGAlgebra_zero
    (trivialGrading R S)) :=
  augOfRetraction (dpTateRetraction (𝒜 := 𝒜) (V := V) (q := q)) (fun hx ↦ dpTateRetraction_mem hx)
    (fun a w ↦ ⟨_, dpTateRetraction_tmul a w⟩) (dpTateDerivation 𝒜 q z)
    (dpTateDifferential_tmul dA q z) ε fun w ↦ by
      let F := ε.toGradedAlgHom.toAlgHom.comp (dpTateRetraction (𝒜 := 𝒜) (V := V) (q := q))
      change F (dpTateDerivation 𝒜 q z w) = 0
      induction w using DividedPowerAlgebra.induction_on with
      | C _ => rw [dpTateDerivation_algebraMap, map_zero]
      | add _ _ ihu ihv => rw [map_add, map_add, ihu, ihv, add_zero]
      | dp u n v ihu =>
        have hdp : F (dpTateDerivation 𝒜 q z (dp R n v)) = 0 := match n with
          | 0 => by rw [dpTateDerivation_dp_zero, map_zero]
          | 1 => by
            rw [dpTateDerivation_dp_one, AlgHom.comp_apply, dpTateRetraction_tmul, map_one,
              one_smul, GradedAlgHom.coe_toAlgHom]
            exact ((mem_trivialGrading_iff R S).mp
              (GradedFunLike.map_mem ε (hzm v))).resolve_left (by omega)
          | k + 2 => by
            rw [dpTateDerivation_dp_succ, AlgHom.comp_apply, dpTateRetraction_tmul,
              augmentation_dp_of_ne_zero k.succ_ne_zero, zero_smul, map_zero]
        rw [dpTateDerivation_mul hq, map_add, map_mul, map_mul, ihu, hdp, zero_mul, mul_zero,
          add_zero]

/-- Evaluation of `dpTateAugmentation` as `ε ∘ dpTateRetraction`. -/
@[simp, grind =] theorem dpTateAugmentation_apply (hql : q ≤ -2) (ε : DGAlgHom hA (isDGAlgebra_zero
    (trivialGrading R S))) (x : 𝒜 ᵍ⊗[R] dpGrad R V q) : dpTateAugmentation hA hq hzm hzk hzs hzc hql
    ε x = ε (dpTateRetraction x) := by rfl

/-- `dpTateAugmentation` extends `ε` along `dpTateIncludeLeft`. -/
@[simp, grind =] theorem dpTateAugmentation_comp_includeLeft (hql : q ≤ -2) (ε : DGAlgHom hA
    (isDGAlgebra_zero (trivialGrading R S))) : (dpTateAugmentation hA hq hzm hzk hzs hzc hql ε).comp
    (dpTateIncludeLeft hA hq hzm hzk hzs hzc) = ε := by
  ext a; rw [DGAlgHom.comp_apply, dpTateAugmentation_apply, dpTateIncludeLeft_apply,
    dpTateRetraction_tmul, map_one, one_smul]

/-- Preservation of degree-`0` cocycle surjectivity under `dpTateAugmentation` (`q ≤ -2`). -/
theorem dpTateAugmentation_surj_zero_iff (hnp : IsNonpositivelyGraded 𝒜) (hql : q ≤ -2) (ε :
    DGAlgHom hA (isDGAlgebra_zero (trivialGrading R S))) : (∀ s : S, ∃ w ∈ gtGrad 𝒜 (dpGrad R V q)
    0, dpTateDifferential 𝒜 dA q z w = 0 ∧ dpTateAugmentation hA hq hzm hzk hzs hzc hql ε w = s) ↔
    (∀ s : S, ∃ a ∈ 𝒜 0, dA a = 0 ∧ ε a = s) :=
  aug_surj_zero_iff (dpLeftInc hA hq hzm hzk hzs hzc) ε _
    (dpTateAugmentation_comp_includeLeft hA hq hzm hzk hzs hzc hql ε)
    (dpMap hnp (by omega) (by omega))

/-- Preservation of the degree-`0` kernel-boundary condition under `dpTateAugmentation`. -/
theorem dpTateAugmentation_ker_zero_iff (hnp : IsNonpositivelyGraded 𝒜) (hql : q ≤ -2) (ε : DGAlgHom
    hA (isDGAlgebra_zero (trivialGrading R S))) : (∀ w ∈ gtGrad 𝒜 (dpGrad R V q) 0,
    dpTateDifferential 𝒜 dA q z w = 0 → dpTateAugmentation hA hq hzm hzk hzs hzc hql ε w = 0 → w ∈
    LinearMap.range (dpTateDifferential 𝒜 dA q z)) ↔ (∀ a ∈ 𝒜 0, dA a = 0 → ε a = 0 → a ∈
    LinearMap.range dA) :=
  aug_ker_zero_iff (dpLeftInc hA hq hzm hzk hzs hzc) ε _
    (dpTateAugmentation_comp_includeLeft hA hq hzm hzk hzs hzc hql ε)
    (dpMap hnp (by omega) (by omega)) (dpMap hnp (by omega) (by omega))
end DPAug
/-- Every cocycle `z v` adjoined in an even-degree divided-power Tate extension bounds. -/
theorem dpTateIncludeLeft_z_mem_range (v : V) : dpTateIncludeLeft hA hq hzm hzk hzs hzc (z v) ∈
    LinearMap.range (dpTateDifferential 𝒜 dA q z) :=
  ⟨(1 : A) ᵍ⊗ₜ[R] dp R 1 v, by
    rw [dpTateDifferential_one_tmul_dp_one hA q z v, dpTateIncludeLeft_apply]⟩

/-- The cohomology class of `z v` maps to `0` in the divided-power Tate extension. -/
theorem cohomologyMap_dpTateIncludeLeft_mk_z_eq_zero (v : V) : (dpTateIncludeLeft
    hA hq hzm hzk hzs hzc).cohomologyMap (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨z v,
    hA.mem_cycles.mpr (hzk v)⟩) = 0 :=
  cohomologyMap_mk_eq_zero_of_mem_range _ (hzk v)
    (dpTateIncludeLeft_z_mem_range hA hq hzm hzk hzs hzc v)

/-- For `q < 0` and nonpositively graded `𝒜`, `dpTateIncludeLeft` surjects on `H^{q+1}`. -/
theorem surjective_cohomologyMap_dpTateIncludeLeft_succ (hnp : IsNonpositivelyGraded 𝒜) (hqn : q <
    0) : Function.Surjective (fun x : hA.cohomologyGrading (q + 1) ↦ (⟨(dpTateIncludeLeft hA hq hzm
    hzk hzs hzc).cohomologyMap x.1, (dpTateIncludeLeft hA hq hzm hzk hzs hzc).cohomologyMap.map_mem
    x.2⟩ : (isDGAlgebra_dpTate hA hq hzm hzk hzs hzc).cohomologyGrading (q + 1))) :=
  surjective_cohomologyMap_of_piece_eq (dpLeftInc hA hq hzm hzk hzs hzc) (dpMap hnp hqn le_rfl)

/-- Exactness at `q + 1` of the divided-power Tate extension (`q < 0`) when `z` spans `H^{q+1}`. -/
theorem exactAt_dpTate_succ_of_surjective (hnp : IsNonpositivelyGraded 𝒜) (hqn : q < 0) (hsurj : ∀ c
    ∈ 𝒜 (q + 1), dA c = 0 → ∃ v : V, c - z v ∈ LinearMap.range dA) : (isDGAlgebra_dpTate hA hq hzm
    hzk hzs hzc).ExactAt (q + 1) :=
  exactAt_succ_of_surjective_generic (dpLeftInc hA hq hzm hzk hzs hzc)
    (dpTateIncludeLeft_z_mem_range hA hq hzm hzk hzs hzc) (dpMap hnp hqn le_rfl) hsurj
end DPDGA
end DividedPowerCycleKilling
section RankOneExterior
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
private noncomputable def exteriorRankOneVecProj : ExtAlg R R →ₗ[R] R :=
  ιInv.comp (LinearMap.id - (Algebra.linearMap R _).comp algebraMapInv.toLinearMap)

private theorem exteriorRankOneVecProj_one : exteriorRankOneVecProj (R := R) 1 = 0 := by
  simp [exteriorRankOneVecProj]

private theorem exteriorRankOneVecProj_ι_one : exteriorRankOneVecProj (ι R (1 : R)) = 1 := by
  simp only [exteriorRankOneVecProj, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, algebraMapInv_ι, map_zero, sub_zero]; exact ι_leftInverse 1

private theorem exterior_rankOne_decomp (u : ExtAlg R R) : algebraMapInv u • (1 : ExtAlg R R) +
    exteriorRankOneVecProj u • ι R (1 : R) = u := by
  suffices hspan : ∃ c₀ c₁ : R, u = c₀ • 1 + c₁ • ι R (1 : R) by
    obtain ⟨c₀, c₁, rfl⟩ := hspan
    rw [map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, map_one, algebraMapInv_ι,
      smul_zero, add_zero, smul_eq_mul, mul_one, map_add, map_smul, map_smul,
      exteriorRankOneVecProj_one, exteriorRankOneVecProj_ι_one, smul_zero, zero_add, smul_eq_mul,
      mul_one]
  induction u using _root_.ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, by rw [Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]⟩
  | ι r => exact ⟨0, r, by rw [zero_smul, zero_add, ← LinearMap.map_smul, smul_eq_mul, mul_one]⟩
  | add _ _ ihx ihy =>
    obtain ⟨x₀, x₁, rfl⟩ := ihx; obtain ⟨y₀, y₁, rfl⟩ := ihy
    exact ⟨x₀ + y₀, x₁ + y₁, by rw [add_smul, add_smul, add_add_add_comm]⟩
  | mul _ _ ihx ihy =>
    obtain ⟨x₀, x₁, rfl⟩ := ihx; obtain ⟨y₀, y₁, rfl⟩ := ihy
    refine ⟨x₀ * y₀, x₀ * y₁ + x₁ * y₀, ?_⟩; simp only [add_mul, mul_add, smul_mul_smul_comm,
      one_mul, mul_one, ι_sq_zero, smul_zero, add_zero, add_smul]; abel

private theorem exteriorPower_ring_eq_zero_of_ge_two {k : ℕ} {u : ExtAlg R R} (hu : u ∈ ⋀[R]^(k + 2)
    R) : u = 0 := by
  have hι (r : R) : ι R r = r • ι R (1 : R) := by rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
  rw [exteriorPower, pow_succ', pow_succ'] at hu
  refine Submodule.mul_induction_on hu (fun _ ⟨r₁, h₁⟩ y hy ↦ Submodule.mul_induction_on hy
    (fun _ ⟨r₂, h₂⟩ _ _ ↦ by
      rw [← h₁, ← h₂, hι r₁, hι r₂, ← mul_assoc, smul_mul_smul_comm, ι_sq_zero, smul_zero,
        zero_mul]) fun _ _ hz hw ↦ by rw [mul_add, hz, hw, add_zero])
    fun _ _ hx hy ↦ by rw [hx, hy, add_zero]

private noncomputable def exteriorTateRankOneSndProj {q : ℤ} : (𝒜 ᵍ⊗[R] extGrad R R q) →ₗ[R] A :=
  (Algebra.TensorProduct.rid R R A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id
    exteriorRankOneVecProj ∘ₗ (GradedTensorProduct.of R 𝒜 (extGrad R R q)).symm.toLinearMap

private theorem exteriorTateRankOneSndProj_tmul {q : ℤ} (a : A) (u : ExtAlg R R) :
    exteriorTateRankOneSndProj (a ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] extGrad R R q) =
      exteriorRankOneVecProj u • a := by simp [exteriorTateRankOneSndProj]

private theorem exteriorTateRankOneSndProj_mem {q p : ℤ} {w : 𝒜 ᵍ⊗[R] extGrad R R q}
    (hw : w ∈ gtGrad 𝒜 (extGrad R R q) p) : exteriorTateRankOneSndProj w ∈ 𝒜 (p - q) := by
  refine gradedTensorGrading_le 𝒜 (extGrad R R q)
    (C := (𝒜 (p - q)).comap exteriorTateRankOneSndProj) (fun i a ha u hu ↦ ?_) hw
  rw [Submodule.mem_comap, exteriorTateRankOneSndProj_tmul]; rw [exteriorScaledGrading_def] at hu
  refine coarsenGrading_induction (motive := fun x ↦ exteriorRankOneVecProj x • a ∈ 𝒜 (p - q)) hu
    (fun n hn x hx ↦ match n with
      | 0 => by
        rw [exteriorPower, pow_zero] at hx; obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
        rw [Algebra.algebraMap_eq_smul_one, map_smul, exteriorRankOneVecProj_one, smul_zero,
          zero_smul]; exact zero_mem _
      | 1 => by
        rw [natScaleAddMonoidHom_apply, Nat.cast_one, one_mul] at hn
        exact (show i = p - q by omega) ▸ Submodule.smul_mem _ _ ha
      | k + 2 => by
        rw [exteriorPower_ring_eq_zero_of_ge_two hx, map_zero, zero_smul]; exact zero_mem _)
    (by rw [map_zero, zero_smul]; exact zero_mem _)
    fun _ _ hx hy ↦ by rw [map_add, add_smul]; exact add_mem hx hy

/-- Canonical `R`-linear splitting `(A × A) ≃ₗ[R] (𝒜 ᵍ⊗[R] exteriorScaledGrading R R q)`. -/
noncomputable def exteriorTateRankOneEquiv {q : ℤ} : (A × A) ≃ₗ[R] (𝒜 ᵍ⊗[R] extGrad R R q) where
  toFun x := (x.1 ᵍ⊗ₜ[R] 1) + (x.2 ᵍ⊗ₜ[R] ι R (1 : R))
  map_add' _ _ := by rw [Prod.fst_add, Prod.snd_add, gradedTensor_add_tmul, gradedTensor_add_tmul,
    add_add_add_comm]
  map_smul' _ _ := by rw [Prod.smul_fst, Prod.smul_snd, gradedTensor_smul_tmul,
    gradedTensor_smul_tmul, RingHom.id_apply, smul_add]
  invFun w := (exteriorTateRetraction w, exteriorTateRankOneSndProj w)
  left_inv x := by
    ext <;> dsimp only
    · rw [map_add, exteriorTateRetraction_tmul, exteriorTateRetraction_tmul, map_one, one_smul,
        algebraMapInv_ι, zero_smul, add_zero]
    · rw [map_add, exteriorTateRankOneSndProj_tmul, exteriorTateRankOneSndProj_tmul,
        exteriorRankOneVecProj_one, zero_smul, zero_add, exteriorRankOneVecProj_ι_one, one_smul]
  right_inv w := by
    dsimp only; rw [← GradedTensorProduct.symm_of_of 𝒜 (extGrad R R q) w]
    induction (GradedTensorProduct.of R 𝒜 (extGrad R R q)).symm w using
      TensorProduct.inductionOn with
    | tmul a u =>
      let t : 𝒜 ᵍ⊗[R] extGrad R R q := a ᵍ⊗ₜ[R] u
      change (exteriorTateRetraction t ᵍ⊗ₜ[R] 1) + (exteriorTateRankOneSndProj t ᵍ⊗ₜ[R] ι R 1) = t
      rw [exteriorTateRetraction_tmul, exteriorTateRankOneSndProj_tmul, gradedTensor_smul_tmul,
        gradedTensor_smul_tmul, ← gradedTensor_tmul_smul, ← gradedTensor_tmul_smul, ←
        gradedTensor_tmul_add, exterior_rankOne_decomp]
    | add _ _ ihx ihy =>
      rw [map_add, map_add, map_add, gradedTensor_add_tmul, gradedTensor_add_tmul, add_add_add_comm,
        ihx, ihy]

/-- Formula for `exteriorTateRankOneEquiv` on `(a, b) : A × A`. -/
@[simp, grind =] theorem exteriorTateRankOneEquiv_apply {q : ℤ} (x : A × A) :
    (exteriorTateRankOneEquiv x : 𝒜 ᵍ⊗[R] extGrad R R q) =
      (x.1 ᵍ⊗ₜ[R] 1) + (x.2 ᵍ⊗ₜ[R] ι R (1 : R)) := by rfl

/-- The first coordinate of `exteriorTateRankOneEquiv.symm` is `exteriorTateRetraction`. -/
@[simp, grind =] theorem exteriorTateRankOneEquiv_symm_fst {q : ℤ} (w : 𝒜 ᵍ⊗[R] extGrad R R q) :
    (exteriorTateRankOneEquiv.symm w).1 = exteriorTateRetraction w := by rfl

/-- Degreewise `R`-linear splitting of `gradedTensorGrading 𝒜 (exteriorScaledGrading R R q) p`. -/
noncomputable def exteriorTateRankOnePieceEquiv {q : ℤ} (p : ℤ) : (𝒜 p × 𝒜 (p - q)) ≃ₗ[R] gtGrad 𝒜
    (extGrad R R q) p where
  toFun x := ⟨exteriorTateRankOneEquiv (x.1.1, x.2.1), add_mem
    (by simpa only [add_zero] using tmul_mem_gradedTensorGrading 𝒜 (extGrad R R q) x.1.2
          (SetLike.one_mem_graded (extGrad R R q)))
    (by simpa only [sub_add_cancel] using tmul_mem_gradedTensorGrading 𝒜 (extGrad R R q) x.2.2
          (ι_mem_exteriorScaledGrading q (1 : R)))⟩
  map_add' x y := Subtype.ext
    ((exteriorTateRankOneEquiv (𝒜 := 𝒜) (q := q)).map_add (x.1.1, x.2.1) (y.1.1, y.2.1))
  map_smul' r x := Subtype.ext
    ((exteriorTateRankOneEquiv (𝒜 := 𝒜) (q := q)).map_smul r (x.1.1, x.2.1))
  invFun w := (⟨exteriorTateRetraction w.1, exteriorTateRetraction_mem w.2⟩,
    ⟨exteriorTateRankOneSndProj w.1, exteriorTateRankOneSndProj_mem w.2⟩)
  left_inv x := by
    have h := (exteriorTateRankOneEquiv (𝒜 := 𝒜) (q := q)).left_inv (x.1.1, x.2.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  right_inv w := Subtype.ext ((exteriorTateRankOneEquiv (𝒜 := 𝒜) (q := q)).right_inv w.1)

/-- The underlying element of `exteriorTateRankOnePieceEquiv p` on `(a, b)`. -/
@[simp, grind =] theorem coe_exteriorTateRankOnePieceEquiv_apply {q : ℤ} (p : ℤ) (x : 𝒜 p × 𝒜 (p -
    q)) : (exteriorTateRankOnePieceEquiv p x : 𝒜 ᵍ⊗[R] extGrad R R q) = (x.1.1 ᵍ⊗ₜ[R] 1) + (x.2.1
    ᵍ⊗ₜ[R] ι R (1 : R)) := by rfl

/-- Action of `exteriorTateDifferential` on `(a ᵍ⊗ₜ[R] 1) + (a' ᵍ⊗ₜ[R] ι R 1)` (`M = R`). -/
theorem exteriorTateDifferential_rankOne_add (dA : A →ₗ[R] A) {q : ℤ} (hq : Odd q) {z : R →ₗ[R] A}
    (hzm : ∀ m, z m ∈ 𝒜 (q + 1)) (a a' : A) : exteriorTateDifferential 𝒜 dA hq z hzm ((a ᵍ⊗ₜ[R] 1) +
    (a' ᵍ⊗ₜ[R] ι R (1 : R))) = ((dA a + (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 a' * z 1)
    ᵍ⊗ₜ[R] 1) + (dA a' ᵍ⊗ₜ[R] ι R (1 : R)) := by
  rw [map_add, exteriorTateDifferential_tmul_one, exteriorTateDifferential_tmul,
    exteriorTateDerivation_ι, tmul_one_mul_tmul, gradedTensor_add_tmul]; abel

/-- Homogeneous action of `exteriorTateDifferential` when `a' ∈ 𝒜 k` (`M = R`). -/
theorem exteriorTateDifferential_rankOne_add_of_mem (dA : A →ₗ[R] A) {q : ℤ} (hq : Odd q) {z : R
    →ₗ[R] A} (hzm : ∀ m, z m ∈ 𝒜 (q + 1)) (a : A) {k : ℤ} {a' : A} (ha' : a' ∈ 𝒜 k) :
    exteriorTateDifferential 𝒜 dA hq z hzm ((a ᵍ⊗ₜ[R] 1) + (a' ᵍ⊗ₜ[R] ι R (1 : R))) = ((dA a +
    k.negOnePow • (a' * z 1)) ᵍ⊗ₜ[R] 1) + (dA a' ᵍ⊗ₜ[R] ι R (1 : R)) := by
  rw [exteriorTateDifferential_rankOne_add, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem
    𝒜 ha' 1, one_mul, Int.cast_smul_eq_zsmul R, ← Units.smul_def, Units.smul_def, smul_mul_assoc, ←
    Units.smul_def]

/-- Degree-`q` exactness of the rank-one odd-degree exterior Tate extension (`M = R`): since
`⋀^n_R R = 0` for `n ≥ 2`, exactness holds for every odd `q : ℤ` without nonpositivity on `𝒜`. -/
theorem exactAt_exteriorTate_self {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) {q : ℤ} (hq : Odd q) {z :
    R →ₗ[R] A} (hzm : ∀ m, z m ∈ 𝒜 (q + 1)) (hzk : ∀ m, dA (z m) = 0) (hzc : ∀ m a, z m * a = a * z
    m) (hexact : hA.ExactAt q) (hann : ∀ r ∈ 𝒜 0, r * z 1 ∈ LinearMap.range dA → r ∈ LinearMap.range
    dA) : (isDGAlgebra_exteriorTate hA hq hzm hzk hzc).ExactAt q := by
  rw [(isDGAlgebra_exteriorTate hA hq hzm hzk hzc).exactAt_iff]; intro w hw hdw
  rcases hsymm : (exteriorTateRankOnePieceEquiv (𝒜 := 𝒜) (q := q) q).symm ⟨w, hw⟩ with
    ⟨⟨a, ha⟩, ⟨r, hr⟩⟩
  have hw_eq : w = (a ᵍ⊗ₜ[R] 1) + (r ᵍ⊗ₜ[R] ι R (1 : R)) := by
    have happ := congrArg Subtype.val
      ((exteriorTateRankOnePieceEquiv (𝒜 := 𝒜) (q := q) q).apply_symm_apply ⟨w, hw⟩).symm
    rwa [hsymm, coe_exteriorTateRankOnePieceEquiv_apply] at happ
  have hr0 : r ∈ 𝒜 0 := by rwa [sub_self] at hr
  have hd0 : dA a + r * z 1 = 0 := by
    rw [hw_eq, exteriorTateDifferential_rankOne_add_of_mem dA hq hzm a hr0, Int.negOnePow_zero,
      one_smul] at hdw
    have hret := congrArg (exteriorTateRetraction (𝒜 := 𝒜) (M := R) (q := q)) hdw
    rwa [map_zero, map_add, exteriorTateRetraction_tmul, exteriorTateRetraction_tmul, map_one,
      one_smul, algebraMapInv_ι, zero_smul, add_zero] at hret
  obtain ⟨c, hc_mem, hdc, u, hu⟩ :=
    exists_preimage_of_ann_zero hA (hzm 1) (hzk 1) hexact hann ha hr0 hd0
  refine ⟨(u ᵍ⊗ₜ[R] 1) + (c ᵍ⊗ₜ[R] ι R (1 : R)), ?_⟩
  rw [exteriorTateDifferential_rankOne_add_of_mem dA hq hzm u hc_mem, hu, hdc, Int.negOnePow_odd _
    ⟨-1, by ring⟩, Units.neg_smul, one_smul, add_neg_cancel_right, hw_eq]
end RankOneExterior
section DividedPowerShiftSequence
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {q : ℤ}
/-- Tate's divided-power shift map `∂_S` (`a ᵍ⊗ₜ[R] u ↦ a ᵍ⊗ₜ[R] dpShift R u`). -/
noncomputable def dpTateShift : (𝒜 ᵍ⊗[R] dpGrad R R q) →ₗ[R] (𝒜 ᵍ⊗[R] dpGrad R R q) :=
  gradedTensorMapRight (𝒜 := 𝒜) (ℬ := dpGrad R R q) (dpShift R).toLinearMap

/-- Definitional unfolding of `dpTateShift`. -/
theorem dpTateShift_def : dpTateShift (𝒜 := 𝒜) (q := q) =
    (GradedTensorProduct.of R 𝒜 (dpGrad R R q)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (dpShift R).toLinearMap ∘ₗ
      (GradedTensorProduct.of R 𝒜 (dpGrad R R q)).symm.toLinearMap := by rfl

/-- Action of `dpTateShift` on a pure tensor `a ᵍ⊗ₜ[R] u`. -/
@[simp, grind =] theorem dpTateShift_tmul (a : A) (u : DividedPowerAlgebra R R) : dpTateShift (a
    ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] dpGrad R R q) = a ᵍ⊗ₜ[R] dpShift R u :=
  gradedTensorMapRight_tmul _ a u

/-- `R`-linear right inverse `σ_S` of `dpTateShift` (`a ᵍ⊗ₜ[R] u ↦ a ᵍ⊗ₜ[R] dpUnshift R u`). -/
noncomputable def dpTateSection : (𝒜 ᵍ⊗[R] dpGrad R R q) →ₗ[R] (𝒜 ᵍ⊗[R] dpGrad R R q) :=
  gradedTensorMapRight (𝒜 := 𝒜) (ℬ := dpGrad R R q) (dpUnshift R)

/-- Definitional unfolding of `dpTateSection`. -/
theorem dpTateSection_def : dpTateSection (𝒜 := 𝒜) (q := q) =
    (GradedTensorProduct.of R 𝒜 (dpGrad R R q)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (dpUnshift R) ∘ₗ
      (GradedTensorProduct.of R 𝒜 (dpGrad R R q)).symm.toLinearMap := by rfl

/-- Action of `dpTateSection` on a pure tensor `a ᵍ⊗ₜ[R] u`. -/
@[simp, grind =] theorem dpTateSection_tmul (a : A) (u : DividedPowerAlgebra R R) : dpTateSection (a
    ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] dpGrad R R q) = a ᵍ⊗ₜ[R] dpUnshift R u :=
  gradedTensorMapRight_tmul _ a u

/-- Scalar augmentation projection `π_0` (`a ᵍ⊗ₜ[R] u ↦ augmentation R R u • a`). -/
noncomputable def dpTateAugProj : (𝒜 ᵍ⊗[R] dpGrad R R q) →ₗ[R] A :=
  (dpTateRetraction (𝒜 := 𝒜) (V := R) (q := q)).toLinearMap

/-- Definitional unfolding of `dpTateAugProj`. -/
theorem dpTateAugProj_def : dpTateAugProj (𝒜 := 𝒜) (q := q) =
    (dpTateRetraction (𝒜 := 𝒜) (V := R) (q := q)).toLinearMap := by rfl

/-- Action of `dpTateAugProj` on a pure tensor `a ᵍ⊗ₜ[R] u`. -/
@[simp, grind =] theorem dpTateAugProj_tmul (a : A) (u : DividedPowerAlgebra R R) : dpTateAugProj (a
    ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] dpGrad R R q) = augmentation R R u • a :=
  dpTateRetraction_tmul a u

private theorem mem_of_tmul_dp_one_mem {r : ℤ} {S : Submodule R (𝒜 ᵍ⊗[R] dpGrad R R q)} (h : ∀ (p :
    ℤ) {a : A}, a ∈ 𝒜 p → ∀ n : ℕ, p + (n : ℤ) * q = r → (a ᵍ⊗ₜ[R] dp R n (1 : R)) ∈ S) {w : 𝒜 ᵍ⊗[R]
    dpGrad R R q} (hw : w ∈ gtGrad 𝒜 (dpGrad R R q) r) : w ∈ S := by
  refine gradedTensorGrading_le 𝒜 (dpGrad R R q) (fun p a ha u hu ↦ ?_) hw
  rw [dividedPowerScaledGrading_def] at hu
  refine coarsenGrading_induction (motive := fun x ↦ (a ᵍ⊗ₜ[R] x : _) ∈ S) hu
    (fun n hn x hx ↦ ?_) (by rw [gradedTensor_tmul_zero]; exact zero_mem S)
    fun _ _ hx hy ↦ by rw [gradedTensor_tmul_add]; exact add_mem hx hy
  obtain ⟨c, hc⟩ := (homogeneousRingEquiv R n).surjective ⟨x, hx⟩
  have hx' : x = c • dp R n 1 := by
    simpa only [coe_homogeneousRingEquiv_apply] using (congrArg Subtype.val hc).symm
  rw [hx', gradedTensor_tmul_smul]; rw [natScaleAddMonoidHom_apply] at hn
  exact S.smul_mem c (h p ha n (by omega))

/-- `dpTateShift` shifts homogeneous degrees by `-q`. -/
theorem dpTateShift_mem {r : ℤ} {w : 𝒜 ᵍ⊗[R] dpGrad R R q} (hw : w ∈ gtGrad 𝒜 (dpGrad R R q) r) :
    dpTateShift w ∈ gtGrad 𝒜 (dpGrad R R q) (r - q) :=
  mem_of_tmul_dp_one_mem (S := (gtGrad _ _ (r - q)).comap dpTateShift) (fun p _ ha n hn ↦
    match n with
    | 0 => by
      rw [Submodule.mem_comap, dp_zero, dpTateShift_tmul, Derivation.map_one_eq_zero,
        gradedTensor_tmul_zero]; exact zero_mem _
    | k + 1 => by
      rw [Submodule.mem_comap, dpTateShift_tmul, dpShift_dp_succ_one]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hn
      exact (show p + (k : ℤ) * q = r - q by omega) ▸ tmul_mem_gradedTensorGrading 𝒜 _ ha
        (homogeneousSubmodule_le_dividedPowerScaledGrading q k (dp_mem_homogeneousSubmodule k 1)))
    hw

/-- `dpTateSection` shifts homogeneous degrees by `+q`. -/
theorem dpTateSection_mem {r : ℤ} {w : 𝒜 ᵍ⊗[R] dpGrad R R q} (hw : w ∈ gtGrad 𝒜 (dpGrad R R q) r) :
    dpTateSection w ∈ gtGrad 𝒜 (dpGrad R R q) (r + q) :=
  mem_of_tmul_dp_one_mem (S := (gtGrad _ _ (r + q)).comap dpTateSection) (fun p _ ha n hn ↦ by
    rw [Submodule.mem_comap, dpTateSection_tmul, dpUnshift_dp_one]
    exact (show p + ((n + 1 : ℕ) : ℤ) * q = r + q by push_cast; rw [add_mul, one_mul]; omega) ▸
      tmul_mem_gradedTensorGrading 𝒜 _ ha (homogeneousSubmodule_le_dividedPowerScaledGrading q
        (n + 1) (dp_mem_homogeneousSubmodule (n + 1) 1))) hw

/-- `dpTateAugProj` maps degree `r` of the divided-power Tate carrier into `𝒜 r`. -/
theorem dpTateAugProj_mem {r : ℤ} {w : 𝒜 ᵍ⊗[R] dpGrad R R q} (hw : w ∈ gtGrad 𝒜 (dpGrad R R q) r) :
    dpTateAugProj w ∈ 𝒜 r := dpTateRetraction_mem hw

/-- `dpTateSection` is a right inverse to `dpTateShift`. -/
@[simp, grind =] theorem dpTateShift_dpTateSection (w : 𝒜 ᵍ⊗[R] dpGrad R R q) :
    dpTateShift (dpTateSection w) = w :=
  LinearMap.congr_fun (gradedTensor_linearMap_ext 𝒜 (dpGrad R R q)
    (f := dpTateShift ∘ₗ dpTateSection) (g := LinearMap.id) fun _ _ _ _ _ _ ↦ by
      rw [LinearMap.comp_apply, dpTateSection_tmul, dpTateShift_tmul, dpShift_dpUnshift,
        LinearMap.id_apply]) w

/-- Decomposition `σ_S (∂_S w) + (π_0 w ᵍ⊗ₜ[R] 1) = w` on the divided-power Tate carrier. -/
theorem dpTateSection_dpTateShift_add_includeLeft (w : 𝒜 ᵍ⊗[R] dpGrad R R q) : dpTateSection
    (dpTateShift w) + (dpTateAugProj w ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R R)) = w := by
  have h := LinearMap.congr_fun (gradedTensor_linearMap_ext 𝒜 (dpGrad R R q)
    (f := dpTateSection ∘ₗ dpTateShift +
      (gradedTensorIncludeLeft 𝒜 (dpGrad R R q)).toAlgHom.toLinearMap ∘ₗ dpTateAugProj)
    (g := LinearMap.id) fun _ _ _ _ _ _ ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        GradedAlgHom.coe_toAlgHom, gradedTensorIncludeLeft_apply, dpTateShift_tmul,
        dpTateSection_tmul, dpTateAugProj_tmul, LinearMap.id_apply]
      rw [gradedTensor_smul_tmul, ← gradedTensor_tmul_smul, ← Algebra.algebraMap_eq_smul_one, ←
        gradedTensor_tmul_add, dpUnshift_dpShift_add_augmentation]) w
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    GradedAlgHom.coe_toAlgHom, gradedTensorIncludeLeft_apply, LinearMap.id_apply] using h

/-- The kernel of `dpTateShift` equals the image of `gradedTensorIncludeLeft`. -/
theorem ker_dpTateShift : LinearMap.ker (dpTateShift (𝒜 := 𝒜) (q := q)) =
    LinearMap.range (gradedTensorIncludeLeft 𝒜 (dpGrad R R q)).toAlgHom.toLinearMap := by
  refine le_antisymm (fun w hw ↦ ?_) ?_
  · rw [LinearMap.mem_ker] at hw; refine ⟨dpTateAugProj w, ?_⟩
    rw [AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, gradedTensorIncludeLeft_apply]
    have h := dpTateSection_dpTateShift_add_includeLeft w; rwa [hw, map_zero, zero_add] at h
  · rintro _ ⟨a, rfl⟩; rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
      gradedTensorIncludeLeft_apply, dpTateShift_tmul, Derivation.map_one_eq_zero,
      gradedTensor_tmul_zero]

private theorem dpTateDerivation_dp_succ_one_eq (z : R →ₗ[R] A) (a : A) (k : ℕ) : ((a ᵍ⊗ₜ[R] (1 :
    DividedPowerAlgebra R R) : 𝒜 ᵍ⊗[R] dpGrad R R q) * dpTateDerivation 𝒜 q z (dp R (k + 1) (1 :
    R))) = (a * z 1) ᵍ⊗ₜ[R] dp R k (1 : R) := by
  rw [dpTateDerivation_dp_succ, tmul_one_mul_tmul]

/-- `dpTateShift` commutes with `dpTateDifferential`: `∂_S (d_B w) = d_B (∂_S w)`. -/
theorem dpTateShift_comm_differential (dA : A →ₗ[R] A) (q : ℤ) (z : R →ₗ[R] A)
    (w : 𝒜 ᵍ⊗[R] dpGrad R R q) :
    dpTateShift (dpTateDifferential 𝒜 dA q z w) = dpTateDifferential 𝒜 dA q z (dpTateShift w) := by
  let diff := dpTateShift ∘ₗ dpTateDifferential 𝒜 dA q z -
    dpTateDifferential 𝒜 dA q z ∘ₗ dpTateShift
  suffices hker : w ∈ LinearMap.ker diff by
    simpa only [diff, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
      using hker
  induction w using DirectSum.Decomposition.inductionOn (gtGrad 𝒜 (dpGrad R R q)) with
  | zero => exact zero_mem _
  | add _ _ hx hy => exact add_mem hx hy
  | @homogeneous r w_sub =>
    refine mem_of_tmul_dp_one_mem (fun p a ha n _ ↦ ?_) w_sub.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; simp only [LinearMap.comp_apply]
    rcases n with _ | _ | k
    · simp only [dp_zero, dpTateDifferential_tmul_one, dpTateShift_tmul, Derivation.map_one_eq_zero,
        gradedTensor_tmul_zero 𝒜 (dpGrad R R q), map_zero]
    · simp only [dpTateDifferential_tmul_of_mem dA q z ha, dpTateDerivation_dp_succ_one_eq,
        Units.smul_def, map_add, map_zsmul, dpTateShift_tmul, dpShift_dp_succ_one, dp_zero,
        Derivation.map_one_eq_zero, gradedTensor_tmul_zero 𝒜 (dpGrad R R q), dpTateDerivation_one,
        mul_zero, smul_zero]
    · simp only [dpTateDifferential_tmul_of_mem dA q z ha, dpTateDerivation_dp_succ_one_eq,
        Units.smul_def, map_add, map_zsmul, dpTateShift_tmul, dpShift_dp_succ_one]

/-- Connecting identity for `dpTateSection` on homogeneous elements of degree `r` (`q` even). -/
theorem dpTateDifferential_dpTateSection_of_mem (dA : A →ₗ[R] A) (hq : Even q) (z : R →ₗ[R] A) {r :
    ℤ} {w : 𝒜 ᵍ⊗[R] dpGrad R R q} (hw : w ∈ gtGrad 𝒜 (dpGrad R R q) r) : dpTateDifferential 𝒜 dA q z
    (dpTateSection w) = dpTateSection (dpTateDifferential 𝒜 dA q z w) + r.negOnePow •
    ((dpTateAugProj w * z 1) ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R R)) := by
  let diff := dpTateDifferential 𝒜 dA q z ∘ₗ dpTateSection -
    (dpTateSection ∘ₗ dpTateDifferential 𝒜 dA q z + (r.negOnePow : ℤ) •
      ((gradedTensorIncludeLeft 𝒜 (dpGrad R R q)).toAlgHom.toLinearMap ∘ₗ
        LinearMap.mulRight R (z 1) ∘ₗ dpTateAugProj))
  suffices hker : w ∈ LinearMap.ker diff by
    simpa only [diff, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      GradedAlgHom.coe_toAlgHom, gradedTensorIncludeLeft_apply, LinearMap.mulRight_apply, ←
      Units.smul_def, sub_eq_zero] using hker
  refine mem_of_tmul_dp_one_mem (fun p a ha n hn ↦ ?_) hw
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, gradedTensorIncludeLeft_apply,
    LinearMap.mulRight_apply, ← Units.smul_def]
  have hsign : p.negOnePow = r.negOnePow := by
    obtain ⟨m, rfl⟩ := hq; exact (Int.negOnePow_eq_iff p r).mpr ⟨-((n : ℤ) * m), by
      rw [show p - r = -((n : ℤ) * (m + m)) by omega]; ring⟩
  rcases n with _ | k
  · rw [dp_zero, dpTateSection_tmul, dpUnshift_one, dpTateDifferential_tmul_of_mem dA q z ha,
      dpTateDerivation_dp_succ_one_eq, dp_zero, dpTateDifferential_tmul_one, dpTateSection_tmul,
      dpUnshift_one, dpTateAugProj_tmul, map_one (augmentation R R), one_smul, hsign]
  · rw [dpTateSection_tmul, dpUnshift_dp_one, dpTateDifferential_tmul_of_mem dA q z ha,
      dpTateDerivation_dp_succ_one_eq, dpTateDifferential_tmul_of_mem dA q z ha,
      dpTateDerivation_dp_succ_one_eq, dpTateAugProj_tmul,
      augmentation_dp_of_ne_zero k.succ_ne_zero, zero_smul, zero_mul, gradedTensor_zero_tmul,
      smul_zero, add_zero]
    simp only [Units.smul_def, map_add, map_zsmul, dpTateSection_tmul, dpUnshift_dp_one]

/-- Degree-`q` exactness of the rank-one divided-power Tate extension (`V = R`, `q ≤ -2` even). -/
theorem exactAt_dpTate_self (hnp : IsNonpositivelyGraded 𝒜) {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA)
    (hq : Even q) {z : R →ₗ[R] A} (hzm : ∀ v, z v ∈ 𝒜 (q + 1)) (hzk : ∀ v, dA (z v) = 0) (hzs : ∀ v,
    z v * z v = 0) (hzc : ∀ v ⦃k : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 k → z v * a = k.negOnePow • (a * z v)) (hql : q
    ≤ -2) (hexact : hA.ExactAt q) (hann : ∀ r ∈ 𝒜 0, r * z 1 ∈ LinearMap.range dA → r ∈
    LinearMap.range dA) : (isDGAlgebra_dpTate hA hq hzm hzk hzs hzc).ExactAt q := by
  rw [(isDGAlgebra_dpTate hA hq hzm hzk hzs hzc).exactAt_iff]; intro y hy hdy
  have hsm : dpTateShift y ∈ gtGrad 𝒜 (dpGrad R R q) 0 := by
    simpa only [sub_self] using dpTateShift_mem hy
  have hsk : dpTateDifferential 𝒜 dA q z (dpTateShift y) = 0 := by
    rw [← dpTateShift_comm_differential, hdy, map_zero]
  obtain ⟨r, hr0, hfr⟩ := exists_mem_of_map_eq (dpMap (V := R) hnp (by omega) (by omega)) hsm
  have hd_sec : dpTateDifferential 𝒜 dA q z (dpTateSection (dpTateShift y)) = (r * z 1) ᵍ⊗ₜ[R] 1 :=
    by rw [dpTateDifferential_dpTateSection_of_mem dA hq z hsm, hsk, map_zero, zero_add,
      Int.negOnePow_zero, one_smul, ← hfr, dpTateAugProj_tmul, map_one, one_smul]
  have hd0 : dA (dpTateAugProj y) + r * z 1 = 0 := by
    have hdec :=
      congrArg (dpTateDifferential 𝒜 dA q z) (dpTateSection_dpTateShift_add_includeLeft y)
    rw [hdy, map_add, hd_sec, dpTateDifferential_tmul_one, ← gradedTensor_add_tmul] at hdec
    have hproj := congrArg dpTateAugProj hdec
    rw [dpTateAugProj_tmul, map_one, one_smul, map_zero] at hproj; rwa [add_comm]
  obtain ⟨c, hc_mem, hdc, u, hu⟩ :=
    exists_preimage_of_ann_zero hA (hzm 1) (hzk 1) hexact hann (dpTateAugProj_mem hy) hr0 hd0
  have hc1 : (c ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R R)) ∈ gtGrad 𝒜 (dpGrad R R q) (-1) := by
    simpa only [add_zero] using tmul_mem_gradedTensorGrading 𝒜 _ hc_mem (SetLike.one_mem_graded _)
  refine ⟨dpTateSection (c ᵍ⊗ₜ[R] 1) + (u ᵍ⊗ₜ[R] 1), ?_⟩
  rw [map_add, dpTateDifferential_dpTateSection_of_mem dA hq z hc1, dpTateDifferential_tmul_one,
    dpTateDifferential_tmul_one, hdc, hfr, dpTateAugProj_tmul, map_one, one_smul, Int.negOnePow_odd
    _ ⟨-1, by ring⟩, Units.neg_smul, one_smul, ← sub_eq_add_neg, hu, gradedTensor_add_tmul,
    sub_add_add_cancel, dpTateSection_dpTateShift_add_includeLeft]
end DividedPowerShiftSequence
section NonVacuity
/-- Active nontrivial `ℤ`-witnesses for `exactAt_exteriorTate_self` (`z = 2` gives `ExactAt (-1)`,
while `z = 0` violates `hann` and gives `¬ ExactAt (-1)`). -/
theorem exists_nontrivial_exactAt_exteriorTate_self_int : ∃ (hq : Odd (-1 : ℤ)) (z : ℤ →ₗ[ℤ] ℤ) (hzm
    : ∀ m, z m ∈ trivialGrading ℤ ℤ (-1 + 1)) (hzk : ∀ m, (0 : ℤ →ₗ[ℤ] ℤ) (z m) = 0) (hzc : ∀ m a, z
    m * a = a * z m) (hz0_m : ∀ m, (0 : ℤ →ₗ[ℤ] ℤ) m ∈ trivialGrading ℤ ℤ (-1 + 1)), Nontrivial
    (trivialGrading ℤ ℤ ᵍ⊗[ℤ] extGrad ℤ ℤ (-1)) ∧ (isDGAlgebra_exteriorTate
    (isDGAlgebra_trivialGrading ℤ) hq hzm hzk hzc).ExactAt (-1) ∧ ¬ (isDGAlgebra_exteriorTate
    (isDGAlgebra_trivialGrading ℤ) hq hz0_m (fun _ ↦ rfl) (fun _ _ ↦ by simp)).ExactAt (-1) := by
  obtain ⟨hq, z, hzm, hnt, -, -, -, hne⟩ := exists_nontrivial_exteriorTate_int
  have hex0 : (isDGAlgebra_trivialGrading ℤ).ExactAt (-1) := by
    rw [(isDGAlgebra_trivialGrading ℤ).exactAt_iff]; intro x hx _
    rw [trivialGrading_eq_bot ℤ ℤ (by decide), Submodule.mem_bot] at hx; exact hx ▸ zero_mem _
  refine ⟨hq, z, hzm, fun _ ↦ rfl, fun m a ↦ mul_comm (z m) a, fun _ ↦ zero_mem _, hnt,
    exactAt_exteriorTate_self (isDGAlgebra_trivialGrading ℤ) hq hzm (fun _ ↦ rfl)
      (fun m a ↦ mul_comm (z m) a) hex0 fun r _ hr ↦ ?_, fun hbad ↦ ?_⟩
  · rw [LinearMap.range_zero, Submodule.mem_bot] at hr ⊢; by_contra hr0; refine hne ?_
    rw [exteriorTateDifferential_one_tmul_ι (isDGAlgebra_trivialGrading ℤ), (mul_eq_zero.mp
      hr).resolve_left hr0, gradedTensor_zero_tmul]
  · let e : trivialGrading ℤ ℤ ᵍ⊗[ℤ] extGrad ℤ ℤ (-1) := (1 : ℤ) ᵍ⊗ₜ[ℤ] ι ℤ (1 : ℤ)
    have he_mem : e ∈ gtGrad (trivialGrading ℤ ℤ) (extGrad ℤ ℤ (-1)) (-1) := by
      simpa only [zero_add] using tmul_mem_gradedTensorGrading (trivialGrading ℤ ℤ)
        (extGrad ℤ ℤ (-1)) (SetLike.one_mem_graded (trivialGrading ℤ ℤ))
        (ι_mem_exteriorScaledGrading (-1) (1 : ℤ))
    obtain ⟨w, hw⟩ := (isDGAlgebra_exteriorTate (isDGAlgebra_trivialGrading ℤ) hq
      (fun _ ↦ zero_mem _) (fun _ ↦ rfl) (fun _ _ ↦ by simp)).exactAt_iff.mp hbad he_mem
      (by rw [exteriorTateDifferential_one_tmul_ι (isDGAlgebra_trivialGrading ℤ),
        LinearMap.zero_apply, gradedTensor_zero_tmul])
    rw [← (exteriorTateRankOneEquiv (𝒜 := trivialGrading ℤ ℤ) (q := -1)).apply_symm_apply w,
      exteriorTateRankOneEquiv_apply, exteriorTateDifferential_rankOne_add] at hw
    have hsnd := congrArg (exteriorTateRankOneSndProj (𝒜 := trivialGrading ℤ ℤ) (q := -1)) hw
    simp only [LinearMap.zero_apply, mul_zero, add_zero, gradedTensor_zero_tmul, map_zero, e,
      exteriorTateRankOneSndProj_tmul, exteriorRankOneVecProj_ι_one, one_smul] at hsnd
    exact zero_ne_one hsnd

/-- Active nontrivial `ℤ`-witness for `exactAt_dpTate_succ_of_surjective` and `exactAt_dpTate_self`
killing `ι ℤ 1` in `ExteriorAlgebra ℤ ℤ`. -/
theorem exists_nontrivial_exactAt_dpTate_self_int : ∃ (hq : Even (-2 : ℤ)) (z : ℤ →ₗ[ℤ] ExtAlg ℤ ℤ)
    (hzm : ∀ v, z v ∈ extGrad ℤ ℤ (-1) (-2 + 1)) (hzk : ∀ v, (0 : ExtAlg ℤ ℤ →ₗ[ℤ] ExtAlg ℤ ℤ) (z v)
    = 0) (hzs : ∀ v, z v * z v = 0) (hzc : ∀ v ⦃k : ℤ⦄ ⦃a : ExtAlg ℤ ℤ⦄, a ∈ extGrad ℤ ℤ (-1) k → z
    v * a = k.negOnePow • (a * z v)), Nontrivial (extGrad ℤ ℤ (-1) ᵍ⊗[ℤ] dpGrad ℤ ℤ (-2)) ∧
    (isDGAlgebra_dpTate (isDGAlgebra_zero (extGrad ℤ ℤ (-1))) hq hzm hzk hzs hzc).ExactAt (-1) ∧
    (isDGAlgebra_dpTate (isDGAlgebra_zero (extGrad ℤ ℤ (-1))) hq hzm hzk hzs hzc).ExactAt (-2) := by
  let 𝒜 := extGrad ℤ ℤ (-1); have hq : Even (-2 : ℤ) := ⟨-1, by ring⟩
  have hnp := isNonpositivelyGraded_exteriorScaledGrading ℤ ℤ (q := -1) (by decide)
  have hstrict := isStrictlyGradedCommutative_exteriorScaledGrading ℤ ℤ (q := -1) ⟨-1, by ring⟩
  have hzm : ∀ v, ι ℤ v ∈ 𝒜 (-2 + 1) := fun v ↦ by
    simpa [𝒜] using ι_mem_exteriorScaledGrading (R := ℤ) (M := ℤ) (-1) v
  have hzs : ∀ v : ℤ, ι ℤ v * ι ℤ v = 0 := ι_sq_zero
  have hzc : ∀ v ⦃k : ℤ⦄ ⦃a : ExtAlg ℤ ℤ⦄, a ∈ 𝒜 k → ι ℤ v * a = k.negOnePow • (a * ι ℤ v) :=
    fun v k a ha ↦ by
      rw [hstrict.mul_comm_of_mem (hzm v) ha, (Int.negOnePow_eq_iff _ k).mpr ⟨-k, by ring⟩]
  obtain ⟨-, -, hnt, -, -, -, -⟩ := exists_nontrivial_dpTate_int
  refine ⟨hq, ι ℤ, hzm, fun _ ↦ rfl, hzs, hzc, hnt,
    exactAt_dpTate_succ_of_surjective (isDGAlgebra_zero 𝒜) hq hzm (fun _ ↦ rfl) hzs hzc hnp
      (by decide) fun c hc _ ↦ ?_,
    exactAt_dpTate_self hnp (isDGAlgebra_zero 𝒜) hq hzm (fun _ ↦ rfl) hzs hzc le_rfl ?_ ?_⟩
  · change c ∈ extGrad ℤ ℤ (-1) (-1) at hc
    rw [exteriorScaledGrading_self_of_ne_zero (by decide)] at hc
    exact ⟨ιInv c, by
      rw [ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hc, sub_self]; exact zero_mem _⟩
  · rw [(isDGAlgebra_zero 𝒜).exactAt_iff]; intro c hc _
    have hc2 : c ∈ ⋀[ℤ]^(0 + 2) ℤ := by
      simpa [𝒜] using (exteriorScaledGrading_mul_of_ne_zero (R := ℤ) (M := ℤ) (q := -1)
        (by decide) 2).symm ▸ hc
    rw [exteriorPower_ring_eq_zero_of_ge_two hc2]; exact zero_mem _
  · intro r hr0 hr_ann; rw [LinearMap.range_zero, Submodule.mem_bot] at hr_ann ⊢
    rw [exteriorScaledGrading_zero_of_ne_zero (by decide), exteriorPower, pow_zero] at hr0
    obtain ⟨k, rfl⟩ := Submodule.mem_one.mp hr0
    have hinv := congrArg (ιInv (R := ℤ) (M := ℤ)) hr_ann
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, ι_leftInverse,
      smul_eq_mul, mul_one, map_zero] at hinv; rw [hinv, map_zero]
end NonVacuity
end TauCeti
