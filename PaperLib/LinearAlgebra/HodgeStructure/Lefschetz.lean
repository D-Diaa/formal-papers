module

public import PaperLib.LinearAlgebra.HodgeStructure.TypedMorphism

import TauCeti.LinearAlgebra.Submodule.Compl
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Hard Lefschetz Operators, Primitive Decompositions, and Primitive Sub-Hodge Structures

Algebraic and Hodge-theoretic Hard Lefschetz theory (`lefschetzStepMap`, `lefschetzIterMap`,
`lefschetzReflMap`, `IsHardLefschetz`, `primitiveSubmodule`, `primitivePieceSubmodule`,
`lefschetzSummand`): two-term step splitting and `lefschetzSummandEquiv` without boundedness or
finite-dimensionality; unconditional `iSupIndep`, bounded-below `DirectSum.IsInternal` and
`lefschetzPrimitiveDecompEquiv`, and bilateral shift sharpness on `⨁ _ : ℤ, ℤ`; bidegree-`(k, k)`
Hodge iterates, Hodge-number symmetry/monotonicity, primitive/summand sub-Hodge structures, and
`ℂ × ℂ × ℂ` models of $H^*(\mathbb{CP}^2)$.

## Main declarations
* `LinearMap.lefschetzStepMap`, `LinearMap.lefschetzIterMap`, `LinearMap.lefschetzReflMap`,
  `LinearMap.IsHardLefschetz`, `LinearMap.IsHardLefschetz.hardLefschetzEquiv`,
  `LinearMap.primitiveSubmodule`, `LinearMap.primitivePieceSubmodule`, `LinearMap.lefschetzSummand`,
  `LinearMap.IsHardLefschetz.isCompl_primitivePieceSubmodule`,
  `LinearMap.IsHardLefschetz.lefschetzSummandEquiv`,
  `LinearMap.IsHardLefschetz.iSupIndep_lefschetzSummand`,
  `LinearMap.IsHardLefschetz.isInternal_lefschetzSummand`,
  `LinearMap.IsHardLefschetz.lefschetzPrimitiveDecompEquiv`, `LinearMap.bilateralShiftPiece`,
  `LinearMap.bilateralStepTwoShift`.
* `TauCeti.Hodge.HodgeStructureOn.isTypedMorphism_lefschetzIterMap`,
  `TauCeti.Hodge.HodgeStructureOn.hardLefschetzPieceEquiv`,
  `TauCeti.Hodge.HodgeStructureOn.hardLefschetz_hodgeNumber_eq`,
  `TauCeti.Hodge.HodgeStructureOn.hardLefschetz_hodgeNumber_mono`,
  `TauCeti.Hodge.HodgeStructureOn.isSubstructure_primitivePieceSubmodule`,
  `TauCeti.Hodge.HodgeStructureOn.primitiveHodgeStructure`,
  `TauCeti.Hodge.HodgeStructureOn.isSubstructure_lefschetzSummand`,
  `TauCeti.Hodge.HodgeStructureOn.lefschetzSummand_submoduleOf_inf_piece`,
  `TauCeti.Hodge.HodgeStructureOn.piece_eq_iSup_inf_lefschetzSummand`,
  `TauCeti.Hodge.cp2Conj`, `TauCeti.Hodge.cp2Piece`, `TauCeti.Hodge.cp2Hodge`,
  `TauCeti.Hodge.cp2LefschetzOp`.
-/

public section
open scoped DirectSum
universe u v

namespace LinearMap
/-! ### 1. Hard Lefschetz operators, primitive submodules, and Lefschetz summands -/

section WithStep
variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
variable (𝒜 : ℤ → Submodule R M) (L : M →ₗ[R] M)
/-- If `L` shifts each submodule `𝒜 m` into `𝒜 (m + 2)`, then `L ^ k` maps `𝒜 m` into
`𝒜 (m + 2 * k)`. -/
theorem pow_mem_of_step_two {𝒜 : ℤ → Submodule R M} {L : M →ₗ[R] M}
    (hL : ∀ m : ℤ, ∀ x ∈ 𝒜 m, L x ∈ 𝒜 (m + 2)) :
    ∀ (k : ℕ) {m : ℤ} {x : M}, x ∈ 𝒜 m → (L ^ k) x ∈ 𝒜 (m + 2 * (k : ℤ))
  | 0, _, _, hx => by simpa using hx
  | k + 1, m, _, hx => by
    simpa only [pow_succ', mul_apply_eq_comp, show m + 2 * ((k + 1 : ℕ) : ℤ) =
      m + 2 * (k : ℤ) + 2 by push_cast; ring] using hL _ _ (pow_mem_of_step_two hL k hx)

/-- If `L` shifts each `𝒜 m` by `+2`, then `L ^ k` maps `𝒜 (n - k)` into `𝒜 (n + k)`. -/
theorem pow_mem_refl_of_step_two {𝒜 : ℤ → Submodule R M} {L : M →ₗ[R] M}
    (hL : ∀ m : ℤ, ∀ x ∈ 𝒜 m, L x ∈ 𝒜 (m + 2)) (n : ℤ) (k : ℕ) {x : M} (hx : x ∈ 𝒜 (n - k)) :
    (L ^ k) x ∈ 𝒜 (n + k) := by
  simpa only [show n - (k : ℤ) + 2 * (k : ℤ) = n + (k : ℤ) by omega] using
    pow_mem_of_step_two hL k hx
variable (hL : ∀ m : ℤ, ∀ x ∈ 𝒜 m, L x ∈ 𝒜 (m + 2))
/-- Single-step degree-`+2` restriction `𝒜 m →ₗ[R] 𝒜 (m + 2)` of `L`. -/
def lefschetzStepMap (m : ℤ) : 𝒜 m →ₗ[R] 𝒜 (m + 2) :=
  (L.domRestrict (𝒜 m)).codRestrict (𝒜 (m + 2)) fun x ↦ hL m x x.2

theorem lefschetzStepMap_def (m : ℤ) : lefschetzStepMap 𝒜 L hL m =
    (L.domRestrict (𝒜 m)).codRestrict (𝒜 (m + 2)) fun x ↦ hL m x x.2 := (rfl)

@[simp, grind =] theorem coe_lefschetzStepMap_apply (m : ℤ) (x : 𝒜 m) :
    (lefschetzStepMap 𝒜 L hL m x : M) = L x := (rfl)

/-- Restricted `k`-th iterate `𝒜 m →ₗ[R] 𝒜 (m + 2 * k)` of `L`. -/
def lefschetzIterMap (k : ℕ) (m : ℤ) : 𝒜 m →ₗ[R] 𝒜 (m + 2 * (k : ℤ)) :=
  ((L ^ k).domRestrict (𝒜 m)).codRestrict (𝒜 (m + 2 * (k : ℤ))) fun x ↦ pow_mem_of_step_two hL k x.2

theorem lefschetzIterMap_def (k : ℕ) (m : ℤ) : lefschetzIterMap 𝒜 L hL k m = ((L ^ k).domRestrict
    (𝒜 m)).codRestrict (𝒜 (m + 2 * (k : ℤ))) fun x ↦ pow_mem_of_step_two hL k x.2 := (rfl)

@[simp, grind =] theorem coe_lefschetzIterMap_apply (k : ℕ) (m : ℤ) (x : 𝒜 m) :
    (lefschetzIterMap 𝒜 L hL k m x : M) = (L ^ k) x := (rfl)

/-- The `0`-th restricted iterate `lefschetzIterMap 𝒜 L hL 0 m` is the canonical identity cast. -/
theorem lefschetzIterMap_zero (m : ℤ) : lefschetzIterMap 𝒜 L hL 0 m =
    (LinearEquiv.ofEq (𝒜 m) (𝒜 (m + 2 * ((0 : ℕ) : ℤ))) (by simp)).toLinearMap := by ext x; simp

/-- Iterated step restrictions compose additively up to the canonical index cast on `𝒜`. -/
theorem lefschetzIterMap_add (k₁ k₂ : ℕ) (m : ℤ) : lefschetzIterMap 𝒜 L hL (k₁ + k₂) m =
    (LinearEquiv.ofEq (𝒜 (m + 2 * (k₁ : ℤ) + 2 * (k₂ : ℤ)))
      (𝒜 (m + 2 * ((k₁ + k₂ : ℕ) : ℤ))) (congrArg 𝒜 (by push_cast; ring))).toLinearMap ∘ₗ
      lefschetzIterMap 𝒜 L hL k₂ (m + 2 * (k₁ : ℤ)) ∘ₗ lefschetzIterMap 𝒜 L hL k₁ m := by
  ext x; simp [add_comm k₁ k₂, pow_add]

/-- Symmetric reflection map `𝒜 (n - k) →ₗ[R] 𝒜 (n + k)` induced by `L ^ k` around weight `n`. -/
def lefschetzReflMap (n : ℤ) (k : ℕ) : 𝒜 (n - k) →ₗ[R] 𝒜 (n + k) :=
  ((L ^ k).domRestrict _).codRestrict _ fun x ↦ pow_mem_refl_of_step_two hL n k x.2

theorem lefschetzReflMap_def (n : ℤ) (k : ℕ) : lefschetzReflMap 𝒜 L hL n k =
    ((L ^ k).domRestrict _).codRestrict _ fun x ↦ pow_mem_refl_of_step_two hL n k x.2 := (rfl)

@[simp, grind =] theorem coe_lefschetzReflMap_apply (n : ℤ) (k : ℕ) (x : 𝒜 (n - k)) :
    (lefschetzReflMap 𝒜 L hL n k x : M) = (L ^ k) x := (rfl)

/-- At `k = 0`, `lefschetzReflMap 𝒜 L hL n 0` is the canonical identity cast on `𝒜 n`. -/
theorem lefschetzReflMap_zero (n : ℤ) : lefschetzReflMap 𝒜 L hL n 0 = (LinearEquiv.ofEq
    (𝒜 (n - ((0 : ℕ) : ℤ))) (𝒜 (n + ((0 : ℕ) : ℤ))) (by simp)).toLinearMap := by ext x; simp

/-- `lefschetzReflMap 𝒜 L hL n k` factors as `lefschetzIterMap 𝒜 L hL k (n - k)` followed by the
canonical index cast into `𝒜 (n + k)`. -/
theorem lefschetzReflMap_eq_comp_lefschetzIterMap (n : ℤ) (k : ℕ) : lefschetzReflMap 𝒜 L hL n k =
    (LinearEquiv.ofEq (𝒜 (n - (k : ℤ) + 2 * (k : ℤ))) (𝒜 (n + (k : ℤ))) (congrArg 𝒜
      (by omega))).toLinearMap ∘ₗ lefschetzIterMap 𝒜 L hL k (n - (k : ℤ)) := by ext x; simp

/-- Factorization of `lefschetzReflMap 𝒜 L hL n (k + 2)` through `lefschetzStepMap` at
`n - k - 2` followed by `lefschetzIterMap (k + 1)` at `n - k`. -/
theorem lefschetzReflMap_add_two_eq_comp (n : ℤ) (k : ℕ) : lefschetzReflMap 𝒜 L hL n (k + 2) ∘ₗ
      (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by push_cast; omega))).toLinearMap =
    (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by push_cast; omega))).toLinearMap ∘ₗ
      lefschetzIterMap 𝒜 L hL (k + 1) (n - (k : ℤ)) ∘ₗ (LinearEquiv.ofEq _ _ (congrArg 𝒜
        (by omega))).toLinearMap ∘ₗ lefschetzStepMap 𝒜 L hL (n - (k : ℤ) - 2) := by
  ext x; simp [show k + 2 = (k + 1) + 1 by omega, pow_succ]
end WithStep
section PrimitiveDefs
variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
variable (𝒜 : ℤ → Submodule R M) (L : M →ₗ[R] M)
/-- **Hard Lefschetz property** at weight `n`: `L` shifts by `+2` and `lefschetzReflMap` bijects. -/
class IsHardLefschetz (n : ℤ) : Prop where
  /-- The operator `L` maps each submodule `𝒜 m` into `𝒜 (m + 2)`. -/
  map_mem : ∀ m : ℤ, ∀ x ∈ 𝒜 m, L x ∈ 𝒜 (m + 2)
  /-- Every reflected iterate `𝒜 (n - k) →ₗ[R] 𝒜 (n + k)` is bijective. -/
  bijective_refl : ∀ k : ℕ, Function.Bijective (lefschetzReflMap 𝒜 L map_mem n k)

@[simp, grind =] theorem isHardLefschetz_iff (n : ℤ) :
    IsHardLefschetz 𝒜 L n ↔ ∃ hL : ∀ m : ℤ, ∀ x ∈ 𝒜 m, L x ∈ 𝒜 (m + 2),
      ∀ k : ℕ, Function.Bijective (lefschetzReflMap 𝒜 L hL n k) :=
  ⟨fun h ↦ ⟨h.map_mem, h.bijective_refl⟩, fun ⟨hL, hbij⟩ ↦ ⟨hL, hbij⟩⟩

/-- Set-theoretic characterization of `IsHardLefschetz 𝒜 L n` via `Set.BijOn (L ^ k)` from
`𝒜 (n - k)` onto `𝒜 (n + k)`. -/
theorem isHardLefschetz_iff_bijOn (n : ℤ) :
    IsHardLefschetz 𝒜 L n ↔ (∀ m : ℤ, ∀ x ∈ 𝒜 m, L x ∈ 𝒜 (m + 2)) ∧
      ∀ k : ℕ, Set.BijOn (L ^ k) (𝒜 (n - k) : Set M) (𝒜 (n + k) : Set M) := by
  rw [isHardLefschetz_iff]; refine ⟨fun ⟨hL, hbij⟩ ↦ ⟨hL, fun k ↦ ?_⟩, fun ⟨hL, hbij⟩ ↦ ⟨hL, ?_⟩⟩
  · refine ⟨fun _ hx ↦ pow_mem_refl_of_step_two hL n k hx, fun x hx y hy hxy ↦ ?_, fun z hz ↦ ?_⟩
    · have hxy' : lefschetzReflMap 𝒜 L hL n k ⟨x, hx⟩ = lefschetzReflMap 𝒜 L hL n k ⟨y, hy⟩ :=
        Subtype.ext hxy
      exact congrArg Subtype.val ((hbij k).1 hxy')
    · obtain ⟨x, hx⟩ := (hbij k).2 ⟨z, hz⟩; exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  · intro k; refine ⟨fun x y h ↦ Subtype.ext ((hbij k).injOn x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    intro z; obtain ⟨x, hx, hxz⟩ := (hbij k).surjOn z.2; exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩

/-- **Primitive submodule** at `m`: `𝒜 m ⊓ ker (L ^ ((n - m).toNat + 1))` if `m ≤ n`, else `⊥`. -/
def primitiveSubmodule (n m : ℤ) : Submodule R M :=
  if m ≤ n then 𝒜 m ⊓ LinearMap.ker (L ^ ((n - m).toNat + 1)) else ⊥

theorem primitiveSubmodule_def (n m : ℤ) : primitiveSubmodule 𝒜 L n m =
    if m ≤ n then 𝒜 m ⊓ LinearMap.ker (L ^ ((n - m).toNat + 1)) else ⊥ := (rfl)

/-- Above the center weight (`n < m`), the primitive submodule vanishes. -/
theorem primitiveSubmodule_of_gt {n m : ℤ} (hm : n < m) : primitiveSubmodule 𝒜 L n m = ⊥ := by
  simp [primitiveSubmodule_def, not_le.mpr hm]

@[simp, grind =] theorem mem_primitiveSubmodule_iff (n m : ℤ) (x : M) :
    x ∈ primitiveSubmodule 𝒜 L n m ↔
      (m ≤ n ∧ x ∈ 𝒜 m ∧ (L ^ ((n - m).toNat + 1)) x = 0) ∨ x = 0 := by
  rw [primitiveSubmodule_def]; split_ifs with hm <;> simp only [hm, true_and, false_and, false_or,
    Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot]
  exact ⟨Or.inl, fun h ↦ h.elim _root_.id fun h0 ↦ h0.symm ▸ ⟨(𝒜 m).zero_mem, map_zero _⟩⟩

/-- Every primitive submodule in degree `m` is contained in `𝒜 m`. -/
theorem primitiveSubmodule_le (n m : ℤ) : primitiveSubmodule 𝒜 L n m ≤ 𝒜 m := by
  rw [primitiveSubmodule_def]; split_ifs; exacts [inf_le_left, bot_le]

@[simp] theorem primitiveSubmodule_self (n : ℤ) :
    primitiveSubmodule 𝒜 L n n = 𝒜 n ⊓ LinearMap.ker L := by simp [primitiveSubmodule_def]

/-- Explicit formula for the primitive submodule at `m = n - k` (`k : ℕ`). -/
@[grind =] theorem primitiveSubmodule_sub_natCast (n : ℤ) (k : ℕ) :
    primitiveSubmodule 𝒜 L n (n - k) = 𝒜 (n - k) ⊓ LinearMap.ker (L ^ (k + 1)) := by
  rw [primitiveSubmodule_def, ite_eq_left (by omega : n - (k : ℤ) ≤ n),
    show n - (n - (k : ℤ)) = (k : ℤ) by omega, Int.toNat_natCast]

theorem mem_primitiveSubmodule_sub_natCast_iff (n : ℤ) (k : ℕ) (x : M) :
    x ∈ primitiveSubmodule 𝒜 L n (n - k) ↔ x ∈ 𝒜 (n - k) ∧ (L ^ (k + 1)) x = 0 := by
  rw [primitiveSubmodule_sub_natCast, Submodule.mem_inf, LinearMap.mem_ker]

/-- The primitive submodule viewed inside the degree-`m` piece `𝒜 m`. -/
def primitivePieceSubmodule (n m : ℤ) : Submodule R (𝒜 m) :=
  (primitiveSubmodule 𝒜 L n m).submoduleOf (𝒜 m)

theorem primitivePieceSubmodule_def (n m : ℤ) :
    primitivePieceSubmodule 𝒜 L n m = (primitiveSubmodule 𝒜 L n m).submoduleOf (𝒜 m) := (rfl)

@[simp, grind =] theorem mem_primitivePieceSubmodule_iff (n m : ℤ) (x : 𝒜 m) :
    x ∈ primitivePieceSubmodule 𝒜 L n m ↔ (x : M) ∈ primitiveSubmodule 𝒜 L n m := (Iff.rfl)

/-- For `m ≤ n`, `primitivePieceSubmodule 𝒜 L n m` equals the kernel of
`lefschetzIterMap 𝒜 L hL ((n - m).toNat + 1) m`. -/
theorem primitivePieceSubmodule_eq_ker_lefschetzIterMap (hL : ∀ m : ℤ, ∀ x ∈ 𝒜 m, L x ∈ 𝒜 (m + 2))
    {n m : ℤ} (hm : m ≤ n) : primitivePieceSubmodule 𝒜 L n m =
      LinearMap.ker (lefschetzIterMap 𝒜 L hL ((n - m).toNat + 1) m) := by
  ext x; simp [mem_primitivePieceSubmodule_iff, primitiveSubmodule_def, hm, Subtype.ext_iff, x.2]

/-- The `r`-th **Lefschetz summand** `L ^ r (P_{m - 2r})` inside `M` at degree `m`. -/
def lefschetzSummand (n m : ℤ) (r : ℕ) : Submodule R M :=
  (primitiveSubmodule 𝒜 L n (m - 2 * (r : ℤ))).map (L ^ r)

theorem lefschetzSummand_def (n m : ℤ) (r : ℕ) :
    lefschetzSummand 𝒜 L n m r = (primitiveSubmodule 𝒜 L n (m - 2 * (r : ℤ))).map (L ^ r) := (rfl)

@[simp, grind =] theorem mem_lefschetzSummand_iff (n m : ℤ) (r : ℕ) (x : M) :
    x ∈ lefschetzSummand 𝒜 L n m r ↔
      ∃ y ∈ primitiveSubmodule 𝒜 L n (m - 2 * (r : ℤ)), (L ^ r) y = x := Submodule.mem_map

/-- Applying `L ^ r` to any primitive element in degree `m - 2 * r` lands in
`lefschetzSummand 𝒜 L n m r`. -/
theorem pow_mem_lefschetzSummand {𝒜 : ℤ → Submodule R M} {L : M →ₗ[R] M} {n m : ℤ} {r : ℕ} {x : M}
    (hx : x ∈ primitiveSubmodule 𝒜 L n (m - 2 * (r : ℤ))) :
    (L ^ r) x ∈ lefschetzSummand 𝒜 L n m r := Submodule.mem_map_of_mem hx

@[simp, grind =] theorem lefschetzSummand_zero (n m : ℤ) :
    lefschetzSummand 𝒜 L n m 0 = primitiveSubmodule 𝒜 L n m := by ext x; simp [lefschetzSummand_def]

/-- If `L` shifts degrees by `+2`, then every `lefschetzSummand 𝒜 L n m r` lies inside `𝒜 m`. -/
theorem lefschetzSummand_le {𝒜 : ℤ → Submodule R M} {L : M →ₗ[R] M}
    (hL : ∀ m : ℤ, ∀ x ∈ 𝒜 m, L x ∈ 𝒜 (m + 2)) (n m : ℤ) (r : ℕ) :
    lefschetzSummand 𝒜 L n m r ≤ 𝒜 m := by
  rintro _ ⟨y, hy, rfl⟩; simpa only [sub_add_cancel] using
    pow_mem_of_step_two hL r (primitiveSubmodule_le 𝒜 L n (m - 2 * (r : ℤ)) hy)

/-- Applying `L ^ k` maps `lefschetzSummand 𝒜 L n m s` onto
`lefschetzSummand 𝒜 L n (m + 2 * k) (k + s)`. -/
theorem map_pow_lefschetzSummand (n m : ℤ) (k s : ℕ) : (lefschetzSummand 𝒜 L n m s).map (L ^ k) =
    lefschetzSummand 𝒜 L n (m + 2 * (k : ℤ)) (k + s) := by
  have hpow : (L ^ k) ∘ₗ (L ^ s) = L ^ (k + s) := (pow_add L k s).symm
  rw [lefschetzSummand_def, lefschetzSummand_def, ← Submodule.map_comp, hpow,
    show m + 2 * (k : ℤ) - 2 * ((k + s : ℕ) : ℤ) = m - 2 * (s : ℤ) by push_cast; ring]

/-- Recursive step formula: `lefschetzSummand 𝒜 L n m (r + 1)` is the image of
`lefschetzSummand 𝒜 L n (m - 2) r` under `L`. -/
theorem lefschetzSummand_succ (n m : ℤ) (r : ℕ) :
    lefschetzSummand 𝒜 L n m (r + 1) = (lefschetzSummand 𝒜 L n (m - 2) r).map L := by
  simpa only [pow_one, Nat.cast_one, mul_one, sub_add_cancel, add_comm 1 r] using
    (map_pow_lefschetzSummand 𝒜 L n (m - 2) 1 r).symm

/-- Outside the active range (`(r : ℤ) < m - n`), the `r`-th Lefschetz summand vanishes. -/
theorem lefschetzSummand_eq_bot_of_lt {n m : ℤ} {r : ℕ} (hr : (r : ℤ) < m - n) :
    lefschetzSummand 𝒜 L n m r = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr ?_; rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, mem_primitiveSubmodule_iff] at hy; rcases hy with ⟨_, -, hker⟩ | rfl
  · set e : ℕ := (n - (m - 2 * (r : ℤ))).toNat + 1
    rw [show r = (r - e) + e by omega, pow_add, mul_apply_eq_comp, hker, map_zero]
  · exact map_zero _
end PrimitiveDefs
/-! ### 2. Hard Lefschetz equivalences, injectivity, surjectivity, and two-term step splitting -/

section StepSplit
variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
variable {𝒜 : ℤ → Submodule R M} {L : M →ₗ[R] M} {n : ℤ}
namespace IsHardLefschetz
/-- The bundled Hard Lefschetz linear equivalence `𝒜 (n - k) ≃ₗ[R] 𝒜 (n + k)` induced by `L ^ k`. -/
noncomputable def hardLefschetzEquiv (h : IsHardLefschetz 𝒜 L n) (k : ℕ) :
    𝒜 (n - k) ≃ₗ[R] 𝒜 (n + k) :=
  LinearEquiv.ofBijective (lefschetzReflMap 𝒜 L h.map_mem n k) (h.bijective_refl k)

theorem hardLefschetzEquiv_def (h : IsHardLefschetz 𝒜 L n) (k : ℕ) : h.hardLefschetzEquiv k =
    LinearEquiv.ofBijective (lefschetzReflMap 𝒜 L h.map_mem n k) (h.bijective_refl k) := (rfl)

@[simp, grind =] theorem coe_hardLefschetzEquiv_apply (h : IsHardLefschetz 𝒜 L n) (k : ℕ)
    (x : 𝒜 (n - k)) : (h.hardLefschetzEquiv k x : M) = (L ^ k) x := (rfl)

@[simp, grind =] theorem pow_coe_hardLefschetzEquiv_symm_apply (h : IsHardLefschetz 𝒜 L n) (k : ℕ)
    (y : 𝒜 (n + k)) : (L ^ k) ((h.hardLefschetzEquiv k).symm y : M) = y :=
  congrArg Subtype.val ((h.hardLefschetzEquiv k).apply_symm_apply y)

@[simp, grind =] theorem hardLefschetzEquiv_symm_apply_mk (h : IsHardLefschetz 𝒜 L n) (k : ℕ)
    (x : 𝒜 (n - k)) : (h.hardLefschetzEquiv k).symm
      ⟨(L ^ k) x, pow_mem_refl_of_step_two h.map_mem n k x.2⟩ = x :=
  (h.hardLefschetzEquiv k).symm_apply_apply x

/-- Below the center weight (`r ≤ k`), `L ^ r` is injective on `𝒜 (n - k)`. -/
theorem injOn_pow (h : IsHardLefschetz 𝒜 L n) {k r : ℕ} (hr : r ≤ k) :
    Set.InjOn (L ^ r) (𝒜 (n - (k : ℤ)) : Set M) := fun x hx y hy hxy ↦ by
  have hpow : (L ^ k) x = (L ^ k) y := by
    rw [show k = (k - r) + r by omega, pow_add, mul_apply_eq_comp, hxy, ← mul_apply_eq_comp,
      ← pow_add, Nat.sub_add_cancel hr]
  exact congrArg Subtype.val ((h.bijective_refl k).1 (Subtype.ext hpow :
    lefschetzReflMap 𝒜 L h.map_mem n k ⟨x, hx⟩ = lefschetzReflMap 𝒜 L h.map_mem n k ⟨y, hy⟩))

/-- Restricted iterate `lefschetzIterMap 𝒜 L h.map_mem r (n - k)` is injective whenever `r ≤ k`. -/
theorem injective_lefschetzIterMap (h : IsHardLefschetz 𝒜 L n) {k r : ℕ} (hr : r ≤ k) :
    Function.Injective (lefschetzIterMap 𝒜 L h.map_mem r (n - (k : ℤ))) :=
  fun x y hxy ↦ Subtype.ext (h.injOn_pow hr x.2 y.2 (congrArg Subtype.val hxy))

private theorem bijective_factored_refl_add_two (h : IsHardLefschetz 𝒜 L n) (k : ℕ) :
    Function.Bijective ((LinearEquiv.ofEq _ (𝒜 (n + ((k + 2 : ℕ) : ℤ))) (congrArg 𝒜
      (by push_cast; omega))).toLinearMap ∘ₗ lefschetzIterMap 𝒜 L h.map_mem (k + 1) (n - (k : ℤ)) ∘ₗ
      (LinearEquiv.ofEq _ _ (congrArg 𝒜 (by omega))).toLinearMap ∘ₗ
      lefschetzStepMap 𝒜 L h.map_mem (n - (k : ℤ) - 2)) := by
  rw [← lefschetzReflMap_add_two_eq_comp]
  exact (h.bijective_refl (k + 2)).comp (LinearEquiv.ofEq _ _ _).bijective

/-- Under `IsHardLefschetz 𝒜 L n`, `lefschetzStepMap` is injective in degree `n - k - 2`. -/
theorem injective_lefschetzStepMap (h : IsHardLefschetz 𝒜 L n) (k : ℕ) :
    Function.Injective (lefschetzStepMap 𝒜 L h.map_mem (n - (k : ℤ) - 2)) :=
  fun _ _ hxy ↦ (h.bijective_factored_refl_add_two k).1 (by simp only [LinearMap.comp_apply, hxy])

/-- Under `IsHardLefschetz 𝒜 L n`, `lefschetzIterMap (k + 1) (n - k)` is surjective. -/
theorem surjective_lefschetzIterMap_succ (h : IsHardLefschetz 𝒜 L n) (k : ℕ) :
    Function.Surjective (lefschetzIterMap 𝒜 L h.map_mem (k + 1) (n - (k : ℤ))) := fun z ↦ by
  obtain ⟨w, hw⟩ := (h.bijective_factored_refl_add_two k).2
    ((LinearEquiv.ofEq (𝒜 (n - (k : ℤ) + 2 * ((k + 1 : ℕ) : ℤ)))
      (𝒜 (n + ((k + 2 : ℕ) : ℤ))) (congrArg 𝒜 (by push_cast; omega))) z)
  exact ⟨(LinearEquiv.ofEq (𝒜 (n - (k : ℤ) - 2 + 2)) (𝒜 (n - (k : ℤ))) (congrArg 𝒜 (by omega)))
    (lefschetzStepMap 𝒜 L h.map_mem (n - (k : ℤ) - 2) w), (LinearEquiv.ofEq _ _ _).injective hw⟩

/-- **Two-term step disjointness**: `primitiveSubmodule` meets `(𝒜 (n - k - 2)).map L` in `⊥`. -/
theorem disjoint_primitiveSubmodule_map_step (h : IsHardLefschetz 𝒜 L n) (k : ℕ) :
    Disjoint (primitiveSubmodule 𝒜 L n (n - (k : ℤ))) ((𝒜 (n - (k : ℤ) - 2)).map L) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x hx; rw [Submodule.mem_inf] at hx; rcases hx with ⟨hprim, y, hy, rfl⟩
  rw [mem_primitiveSubmodule_sub_natCast_iff] at hprim
  have hy' : y ∈ 𝒜 (n - ((k + 2 : ℕ) : ℤ)) := by
    rwa [show n - ((k + 2 : ℕ) : ℤ) = n - (k : ℤ) - 2 by push_cast; omega]
  have hpow : (L ^ (k + 2)) y = 0 := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, mul_apply_eq_comp, hprim.2]
  have hy0 := h.injOn_pow le_rfl hy' (𝒜 (n - ((k + 2 : ℕ) : ℤ))).zero_mem
    (hpow.trans (map_zero _).symm); simp [hy0]

/-- **Two-term step spanning**: `P_{n - k}` and `(𝒜 (n - k - 2)).map L` span `𝒜 (n - k)`. -/
theorem primitiveSubmodule_sup_map_step (h : IsHardLefschetz 𝒜 L n) (k : ℕ) :
    primitiveSubmodule 𝒜 L n (n - (k : ℤ)) ⊔ (𝒜 (n - (k : ℤ) - 2)).map L = 𝒜 (n - (k : ℤ)) := by
  refine le_antisymm (sup_le (primitiveSubmodule_le 𝒜 L n (n - (k : ℤ))) ?_) fun x hx ↦ ?_
  · rintro _ ⟨y, hy, rfl⟩; simpa only [sub_add_cancel] using h.map_mem (n - (k : ℤ) - 2) y hy
  · have hLx : (L ^ (k + 1)) x ∈ 𝒜 (n + ((k + 2 : ℕ) : ℤ)) := by
      simpa only [show n - (k : ℤ) + 2 * ((k + 1 : ℕ) : ℤ) = n + ((k + 2 : ℕ) : ℤ) by
        push_cast; omega] using pow_mem_of_step_two h.map_mem (k + 1) hx
    obtain ⟨y, hy⟩ := (h.bijective_refl (k + 2)).2 ⟨(L ^ (k + 1)) x, hLx⟩
    have hy_mem : (y : M) ∈ 𝒜 (n - (k : ℤ) - 2) := by
      simpa only [show n - ((k + 2 : ℕ) : ℤ) = n - (k : ℤ) - 2 by push_cast; omega] using y.2
    have hLy_mem : L y ∈ 𝒜 (n - (k : ℤ)) := by
      simpa only [sub_add_cancel] using h.map_mem (n - (k : ℤ) - 2) y hy_mem
    have hy_eq : (L ^ (k + 1)) (L (y : M)) = (L ^ (k + 1)) x := by
      let yM : M := y; have hval : (L ^ (k + 2)) yM = (L ^ (k + 1)) x := congrArg Subtype.val hy
      rwa [show k + 2 = (k + 1) + 1 by omega, pow_succ, mul_apply_eq_comp] at hval
    have hprim : x - L y ∈ primitiveSubmodule 𝒜 L n (n - (k : ℤ)) :=
      (mem_primitiveSubmodule_sub_natCast_iff 𝒜 L n k _).mpr
        ⟨Submodule.sub_mem _ hx hLy_mem, by rw [map_sub, hy_eq, sub_self]⟩
    simpa only [sub_add_cancel] using
      Submodule.add_mem_sup hprim (Submodule.mem_map_of_mem (f := L) hy_mem)

/-- **Two-term complement splitting** of `𝒜 (n - k)` into primitive and `L`-image traces. -/
theorem isCompl_primitivePieceSubmodule (h : IsHardLefschetz 𝒜 L n) (k : ℕ) :
    IsCompl (primitivePieceSubmodule 𝒜 L n (n - (k : ℤ)))
      (((𝒜 (n - (k : ℤ) - 2)).map L).submoduleOf (𝒜 (n - (k : ℤ)))) := by
  have hs := h.primitiveSubmodule_sup_map_step k
  refine Submodule.isCompl_comap_subtype_iff.2
    ⟨(h.disjoint_primitiveSubmodule_map_step k).mono inf_le_right inf_le_right, ?_⟩
  rw [inf_of_le_right (le_sup_left.trans hs.le), inf_of_le_right (le_sup_right.trans hs.le), hs]

/-- In the active range `m - n ≤ r`, `L ^ r` restricts to a bijection from
`primitiveSubmodule 𝒜 L n (m - 2 * r)` onto `lefschetzSummand 𝒜 L n m r`. -/
theorem bijective_lefschetzSummand_restrict (h : IsHardLefschetz 𝒜 L n) {m : ℤ} {r : ℕ}
    (hr : m - n ≤ (r : ℤ)) : Function.Bijective
      (((L ^ r).domRestrict (primitiveSubmodule 𝒜 L n (m - 2 * (r : ℤ)))).codRestrict
        (lefschetzSummand 𝒜 L n m r) fun x ↦ pow_mem_lefschetzSummand x.2) := by
  set k : ℕ := (n - m + 2 * (r : ℤ)).toNat; have hk_eq : m - 2 * (r : ℤ) = n - (k : ℤ) := by omega
  refine ⟨fun x y hxy ↦ Subtype.ext (h.injOn_pow (by omega : r ≤ k)
    (hk_eq ▸ primitiveSubmodule_le 𝒜 L n _ x.2) (hk_eq ▸ primitiveSubmodule_le 𝒜 L n _ y.2)
    (congrArg Subtype.val hxy)), fun z ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := (mem_lefschetzSummand_iff 𝒜 L n m r z.1).mp z.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩

/-- **Active-range summand equivalence** (`m - n ≤ r`) `P_{m - 2r} ≃ₗ[R] S_{m, r}` via `L ^ r`. -/
noncomputable def lefschetzSummandEquiv (h : IsHardLefschetz 𝒜 L n) {m : ℤ} {r : ℕ}
    (hr : m - n ≤ (r : ℤ)) :
    primitiveSubmodule 𝒜 L n (m - 2 * (r : ℤ)) ≃ₗ[R] lefschetzSummand 𝒜 L n m r :=
  LinearEquiv.ofBijective _ (h.bijective_lefschetzSummand_restrict hr)

theorem lefschetzSummandEquiv_def (h : IsHardLefschetz 𝒜 L n) {m : ℤ} {r : ℕ} (hr : m - n ≤ r) :
    h.lefschetzSummandEquiv hr = LinearEquiv.ofBijective _ (h.bijective_lefschetzSummand_restrict
      hr) := (rfl)

@[simp, grind =] theorem coe_lefschetzSummandEquiv_apply (h : IsHardLefschetz 𝒜 L n) {m : ℤ}
    {r : ℕ} (hr : m - n ≤ (r : ℤ)) (x : primitiveSubmodule 𝒜 L n (m - 2 * (r : ℤ))) :
    (h.lefschetzSummandEquiv hr x : M) = (L ^ r) x := (rfl)

@[simp, grind =] theorem pow_coe_lefschetzSummandEquiv_symm_apply (h : IsHardLefschetz 𝒜 L n)
    {m : ℤ} {r : ℕ} (hr : m - n ≤ (r : ℤ)) (y : lefschetzSummand 𝒜 L n m r) :
    (L ^ r) ((h.lefschetzSummandEquiv hr).symm y : M) = y :=
  congrArg Subtype.val ((h.lefschetzSummandEquiv hr).apply_symm_apply y)

@[simp, grind =] theorem lefschetzSummandEquiv_symm_apply_mk (h : IsHardLefschetz 𝒜 L n) {m : ℤ}
    {r : ℕ} (hr : m - n ≤ (r : ℤ)) (x : primitiveSubmodule 𝒜 L n (m - 2 * (r : ℤ))) :
    (h.lefschetzSummandEquiv hr).symm ⟨(L ^ r) x, pow_mem_lefschetzSummand x.2⟩ = x :=
  (h.lefschetzSummandEquiv hr).symm_apply_apply x
end IsHardLefschetz
end StepSplit
/-! ### 3. Lefschetz primitive decomposition and boundedness-below sharpness -/

section DecompositionRing
variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
variable {𝒜 : ℤ → Submodule R M} {L : M →ₗ[R] M} {n : ℤ}
namespace IsHardLefschetz
private theorem disjoint_lefschetzSummand_biSup_gt (h : IsHardLefschetz 𝒜 L n) (m : ℤ) (r : ℕ) :
    Disjoint (lefschetzSummand 𝒜 L n m r) (⨆ (s : ℕ) (_ : r < s), lefschetzSummand 𝒜 L n m s) := by
  rcases lt_or_ge (r : ℤ) (m - n) with hlt | hge
  · rw [lefschetzSummand_eq_bot_of_lt 𝒜 L hlt]; exact disjoint_bot_left
  · set k : ℕ := (n - m + 2 * (r : ℤ)).toNat; have hm_eq : m - 2 * (r : ℤ) = n - (k : ℤ) := by omega
    have htail : (⨆ (s : ℕ) (_ : r < s), lefschetzSummand 𝒜 L n m s) ≤
        ((𝒜 (n - (k : ℤ) - 2)).map L).map (L ^ r) := iSup₂_le fun s hrs ↦ by
      set t : ℕ := s - (r + 1)
      have h1 := (map_pow_lefschetzSummand 𝒜 L n (m - 2 * (r : ℤ)) r (t + 1)).symm
      rw [sub_add_cancel] at h1; rw [show s = r + (t + 1) by omega, h1, lefschetzSummand_succ,
        show m - 2 * (r : ℤ) - 2 = n - (k : ℤ) - 2 by omega]
      exact Submodule.map_mono (Submodule.map_mono
        (lefschetzSummand_le h.map_mem n (n - (k : ℤ) - 2) t))
    refine Disjoint.mono_right htail ?_; rw [disjoint_iff, Submodule.eq_bot_iff]
    intro z hz; rw [Submodule.mem_inf] at hz; rcases hz with ⟨hleft, _, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_lefschetzSummand_iff, hm_eq] at hleft; obtain ⟨x, hx, hxy_pow⟩ := hleft
    have hyA : L w ∈ 𝒜 (n - (k : ℤ)) := by
      simpa only [sub_add_cancel] using h.map_mem (n - (k : ℤ) - 2) w hw
    have hxy : x = L w := h.injOn_pow (by omega : r ≤ k)
      (primitiveSubmodule_le 𝒜 L n (n - (k : ℤ)) hx) hyA hxy_pow
    have hy0 : L w = 0 := (Submodule.eq_bot_iff _).mp
      (disjoint_iff.mp (h.disjoint_primitiveSubmodule_map_step k)) (L w) ⟨hxy ▸ hx, ⟨w, hw, rfl⟩⟩
    simp [hy0]

/-- **Unconditional independence**: `lefschetzSummand 𝒜 L n m` satisfies `iSupIndep` for all `m`. -/
theorem iSupIndep_lefschetzSummand (h : IsHardLefschetz 𝒜 L n) (m : ℤ) :
    iSupIndep (lefschetzSummand 𝒜 L n m) := by
  rw [iSupIndep_iff_supIndep]; intro s
  induction s using Finset.strongInduction with | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact Finset.supIndep_empty _
    · let r : ℕ := s.min' hs; have hr_mem : r ∈ s := s.min'_mem hs
      rw [← Finset.insert_erase hr_mem]
      refine (ih (s.erase r) (Finset.erase_ssubset hr_mem)).insert
        ((h.disjoint_lefschetzSummand_biSup_gt m r).mono_right (Finset.sup_le fun t ht ↦ ?_))
      have hrt : r < t := lt_of_le_of_ne (s.min'_le t (Finset.mem_of_mem_erase ht))
        (Finset.ne_of_mem_erase ht).symm
      exact le_iSup₂ (f := fun (u : ℕ) (_ : r < u) ↦ lefschetzSummand 𝒜 L n m u) t hrt

private theorem le_iSup_lefschetzSummand_of_le (h : IsHardLefschetz 𝒜 L n) {a : ℤ}
    (ha : ∀ m < a, 𝒜 m = ⊥) :
    ∀ (d : ℕ) {m : ℤ}, m ≤ n → m < a + (d : ℤ) → 𝒜 m ≤ ⨆ r : ℕ, lefschetzSummand 𝒜 L n m r
  | 0, m, _, hm => by rw [ha m (by simpa using hm)]; exact bot_le
  | d + 1, m, hmn, hm => by
    set k : ℕ := (n - m).toNat; have hm_eq : m = n - (k : ℤ) := by omega
    rw [hm_eq, ← h.primitiveSubmodule_sup_map_step k, ← hm_eq]
    refine sup_le (by rw [← lefschetzSummand_zero 𝒜 L n m]; exact le_iSup _ 0) ?_
    have ih := h.le_iSup_lefschetzSummand_of_le ha d (m := m - 2) (by omega)
      (by push_cast at hm; omega)
    refine (Submodule.map_mono ih).trans ?_; rw [Submodule.map_iSup]
    exact iSup_le fun s ↦ by rw [← lefschetzSummand_succ]; exact le_iSup _ (s + 1)

/-- **Lefschetz primitive spanning** of `𝒜 m` under boundedness below (`∃ a, ∀ m < a, 𝒜 m = ⊥`). -/
theorem iSup_lefschetzSummand_eq (h : IsHardLefschetz 𝒜 L n) (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥)
    (m : ℤ) : (⨆ r : ℕ, lefschetzSummand 𝒜 L n m r) = 𝒜 m := by
  obtain ⟨a, ha⟩ := hbdd
  refine le_antisymm (iSup_le fun r ↦ lefschetzSummand_le h.map_mem n m r) ?_
  rcases le_or_gt m n with hmn | hnm
  · exact h.le_iSup_lefschetzSummand_of_le ha (m - a + 1).toNat hmn (by omega)
  · set k : ℕ := (m - n).toNat; have hm_pos : m = n + (k : ℤ) := by omega
    have hlow := h.le_iSup_lefschetzSummand_of_le ha (n - (k : ℤ) - a + 1).toNat
      (m := n - (k : ℤ)) (by omega) (by omega)
    intro z hz; obtain ⟨x, hx⟩ := (h.bijective_refl k).2 ⟨z, hm_pos ▸ hz⟩
    have hzx : (L ^ k) (x : M) = z := congrArg Subtype.val hx
    have hmap := Submodule.mem_map_of_mem (f := L ^ k) (hlow x.2)
    rw [Submodule.map_iSup, hzx] at hmap
    refine IsConcreteLE.le_iff.mp (iSup_le fun s ↦ ?_) hmap
    rw [map_pow_lefschetzSummand, show n - (k : ℤ) + 2 * (k : ℤ) = m by omega]
    exact le_iSup (lefschetzSummand 𝒜 L n m) (k + s)

/-- Active-range Lefschetz primitive spanning (`m - n ≤ r`) under boundedness below. -/
theorem iSup_active_lefschetzSummand_eq (h : IsHardLefschetz 𝒜 L n)
    (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m : ℤ) :
    (⨆ (r : ℕ) (_ : m - n ≤ (r : ℤ)), lefschetzSummand 𝒜 L n m r) = 𝒜 m := by
  rw [← h.iSup_lefschetzSummand_eq hbdd m]
  refine le_antisymm (iSup₂_le fun r _ ↦ le_iSup (lefschetzSummand 𝒜 L n m) r) (iSup_le fun r ↦ ?_)
  rcases lt_or_ge (r : ℤ) (m - n) with hlt | hge
  · rw [lefschetzSummand_eq_bot_of_lt 𝒜 L hlt]; exact bot_le
  · exact le_iSup₂ (f := fun (s : ℕ) (_ : m - n ≤ (s : ℤ)) ↦ lefschetzSummand 𝒜 L n m s) r hge

/-- **Internal direct-sum Lefschetz decomposition on `𝒜 m`** under boundedness below. -/
theorem isInternal_lefschetzSummand (h : IsHardLefschetz 𝒜 L n)
    (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m : ℤ) :
    DirectSum.IsInternal fun r : ℕ ↦ (lefschetzSummand 𝒜 L n m r).submoduleOf (𝒜 m) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (h.iSupIndep_lefschetzSummand m).comap_subtype (Submodule.map_injective_of_injective
      (𝒜 m).subtype_injective ?_)
  rw [Submodule.map_iSup, Submodule.map_subtype_top]; simp_rw [Submodule.submoduleOf,
    Submodule.map_comap_subtype, inf_of_le_right (lefschetzSummand_le h.map_mem n m _)]
  exact h.iSup_lefschetzSummand_eq hbdd m

/-- **Active-range internal Lefschetz decomposition on `𝒜 m`** under boundedness below. -/
theorem isInternal_active_lefschetzSummand (h : IsHardLefschetz 𝒜 L n)
    (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m : ℤ) :
    DirectSum.IsInternal fun r : {r : ℕ // m - n ≤ (r : ℤ)} ↦
      (lefschetzSummand 𝒜 L n m r.1).submoduleOf (𝒜 m) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((h.iSupIndep_lefschetzSummand m).comap_subtype.comp Subtype.val_injective)
    (Submodule.map_injective_of_injective (𝒜 m).subtype_injective ?_)
  rw [Submodule.map_iSup, Submodule.map_subtype_top]; simp_rw [Submodule.submoduleOf,
    Submodule.map_comap_subtype, inf_of_le_right (lefschetzSummand_le h.map_mem n m _)]
  rw [iSup_subtype]; exact h.iSup_active_lefschetzSummand_eq hbdd m
end IsHardLefschetz
end DecompositionRing
section DecompositionCommRing
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable {𝒜 : ℤ → Submodule R M} {L : M →ₗ[R] M} {n : ℤ}
namespace IsHardLefschetz
private def lefschetzPrimitiveDecompMap (h : IsHardLefschetz 𝒜 L n) (m : ℤ) :
    (⨁ r : {r : ℕ // m - n ≤ (r : ℤ)}, primitiveSubmodule 𝒜 L n (m - 2 * (r.1 : ℤ))) →ₗ[R] 𝒜 m :=
  DirectSum.toModule R {r : ℕ // m - n ≤ (r : ℤ)} (𝒜 m) fun r ↦
    (((L ^ r.1).domRestrict (primitiveSubmodule 𝒜 L n (m - 2 * (r.1 : ℤ)))).codRestrict (𝒜 m))
      fun x ↦ lefschetzSummand_le h.map_mem n m r.1 (pow_mem_lefschetzSummand x.2)

private theorem bijective_lefschetzPrimitiveDecompMap (h : IsHardLefschetz 𝒜 L n)
    (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m : ℤ) :
    Function.Bijective (h.lefschetzPrimitiveDecompMap m) := by
  let u : ∀ r : {r : ℕ // m - n ≤ (r : ℤ)}, primitiveSubmodule 𝒜 L n (m - 2 * (r.1 : ℤ)) ≃ₗ[R]
      (lefschetzSummand 𝒜 L n m r.1).submoduleOf (𝒜 m) := fun r ↦
    (h.lefschetzSummandEquiv r.2).trans
      (Submodule.submoduleOfEquivOfLe (lefschetzSummand_le h.map_mem n m r.1)).symm
  have hF : h.lefschetzPrimitiveDecompMap m = DirectSum.coeLinearMap
      (fun r : {r : ℕ // m - n ≤ (r : ℤ)} ↦ (lefschetzSummand 𝒜 L n m r.1).submoduleOf (𝒜 m)) ∘ₗ
        (DirectSum.congrLinearEquiv u).toLinearMap := by
    refine DirectSum.linearMap_ext R fun r ↦ LinearMap.ext fun x ↦ Subtype.ext ?_
    simp only [LinearMap.comp_apply, lefschetzPrimitiveDecompMap, DirectSum.toModule_lof,
      DirectSum.congrLinearEquiv_toLinearMap]
    rw [DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]; rfl
  rw [hF, LinearMap.coe_comp]
  exact (h.isInternal_active_lefschetzSummand hbdd m).comp (DirectSum.congrLinearEquiv u).bijective

/-- **Bundled primitive direct-sum equivalence** on `𝒜 m` over `[CommRing R]` when bounded below. -/
noncomputable def lefschetzPrimitiveDecompEquiv (h : IsHardLefschetz 𝒜 L n)
    (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m : ℤ) :
    (⨁ r : {r : ℕ // m - n ≤ (r : ℤ)}, primitiveSubmodule 𝒜 L n (m - 2 * (r.1 : ℤ))) ≃ₗ[R] 𝒜 m :=
  LinearEquiv.ofBijective (h.lefschetzPrimitiveDecompMap m)
    (h.bijective_lefschetzPrimitiveDecompMap hbdd m)

/-- Explicit `DirectSum.toModule` formula for the underlying linear map of
`lefschetzPrimitiveDecompEquiv`. -/
theorem lefschetzPrimitiveDecompEquiv_toLinearMap (h : IsHardLefschetz 𝒜 L n)
    (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m : ℤ) :
    (h.lefschetzPrimitiveDecompEquiv hbdd m).toLinearMap =
      DirectSum.toModule R {r : ℕ // m - n ≤ (r : ℤ)} (𝒜 m) fun r ↦ (((L ^ r.1).domRestrict
        (primitiveSubmodule 𝒜 L n (m - 2 * (r.1 : ℤ)))).codRestrict (𝒜 m)) fun x ↦
          lefschetzSummand_le h.map_mem n m r.1 (pow_mem_lefschetzSummand x.2) := (rfl)

@[simp, grind =] theorem lefschetzPrimitiveDecompEquiv_lof (h : IsHardLefschetz 𝒜 L n)
    (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m : ℤ) (r : {r : ℕ // m - n ≤ (r : ℤ)})
    (x : primitiveSubmodule 𝒜 L n (m - 2 * (r.1 : ℤ))) :
    h.lefschetzPrimitiveDecompEquiv hbdd m (DirectSum.lof R _ _ r x) =
      ⟨(L ^ r.1) x, lefschetzSummand_le h.map_mem n m r.1 (pow_mem_lefschetzSummand x.2)⟩ := by
  change h.lefschetzPrimitiveDecompMap m (DirectSum.lof R _ _ r x) = _
  rw [lefschetzPrimitiveDecompMap, DirectSum.toModule_lof]; rfl

@[simp, grind =] theorem lefschetzPrimitiveDecompEquiv_symm_apply_mk (h : IsHardLefschetz 𝒜 L n)
    (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m : ℤ) (r : {r : ℕ // m - n ≤ (r : ℤ)})
    (x : primitiveSubmodule 𝒜 L n (m - 2 * (r.1 : ℤ))) :
    (h.lefschetzPrimitiveDecompEquiv hbdd m).symm
        ⟨(L ^ r.1) x, lefschetzSummand_le h.map_mem n m r.1 (pow_mem_lefschetzSummand x.2)⟩ =
      DirectSum.lof R _ _ r x := by
  rw [LinearEquiv.symm_apply_eq, lefschetzPrimitiveDecompEquiv_lof]
end IsHardLefschetz
end DecompositionCommRing
section BilateralShiftWitness
/-- Degree-`m` coordinate submodule `range (DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) m)` of `⨁ _ : ℤ, ℤ`. -/
def bilateralShiftPiece (m : ℤ) : Submodule ℤ (⨁ _ : ℤ, ℤ) :=
  LinearMap.range (DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) m)

theorem bilateralShiftPiece_def (m : ℤ) :
    bilateralShiftPiece m = LinearMap.range (DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) m) := (rfl)

@[simp, grind =] theorem mem_bilateralShiftPiece_iff (m : ℤ) (x : ⨁ _ : ℤ, ℤ) :
    x ∈ bilateralShiftPiece m ↔ ∃ c : ℤ, DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) m c = x := by rfl

/-- Bilateral step-`+2` shift operator on `⨁ _ : ℤ, ℤ` sending degree `m` to degree `m + 2`. -/
def bilateralStepTwoShift : (⨁ _ : ℤ, ℤ) →ₗ[ℤ] (⨁ _ : ℤ, ℤ) :=
  DirectSum.toModule ℤ ℤ (⨁ _ : ℤ, ℤ) fun m ↦ DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) (m + 2)

theorem bilateralStepTwoShift_def : bilateralStepTwoShift =
    DirectSum.toModule ℤ ℤ (⨁ _ : ℤ, ℤ) fun m ↦ DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) (m + 2) := (rfl)

@[simp, grind =] theorem bilateralStepTwoShift_lof (m c : ℤ) :
    bilateralStepTwoShift (DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) m c) =
      DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) (m + 2) c := DirectSum.toModule_lof ℤ _ _

@[simp, grind =] theorem pow_bilateralStepTwoShift_lof : ∀ (k : ℕ) (m c : ℤ),
    (bilateralStepTwoShift ^ k) (DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) m c) =
      DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) (m + 2 * (k : ℤ)) c
  | 0, _, _ => by simp
  | k + 1, m, c => by rw [pow_succ', mul_apply_eq_comp, pow_bilateralStepTwoShift_lof k,
      bilateralStepTwoShift_lof, show m + 2 * (k : ℤ) + 2 = m + 2 * ((k + 1 : ℕ) : ℤ) by
        push_cast; ring]

private theorem pow_bilateralStepTwoShift_injective (k : ℕ) :
    Function.Injective (bilateralStepTwoShift ^ k) := by
  let u := DirectSum.toModule ℤ ℤ (⨁ _ : ℤ, ℤ) fun m ↦ DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) (m - 2)
  have hu : u ∘ₗ bilateralStepTwoShift = LinearMap.id :=
    DirectSum.linearMap_ext ℤ fun m ↦ LinearMap.ext fun _ ↦ by simp [u]
  have h1 : Function.Injective bilateralStepTwoShift := Function.LeftInverse.injective (g := u)
    fun x ↦ by simpa only [LinearMap.comp_apply, LinearMap.id_apply] using DFunLike.congr_fun hu x
  induction k with
  | zero => simpa using Function.injective_id
  | succ k ih => rw [pow_succ']; exact h1.comp ih

/-- **Sharpness witness**: `bilateralStepTwoShift` satisfies `IsHardLefschetz` at every `n : ℤ`. -/
theorem isHardLefschetz_bilateralShiftPiece (n : ℤ) :
    IsHardLefschetz bilateralShiftPiece bilateralStepTwoShift n := by
  rw [isHardLefschetz_iff_bijOn]; refine ⟨fun m x hx ↦ ?_, fun k ↦ ⟨fun x hx ↦ ?_,
    fun _ _ _ _ hxy ↦ pow_bilateralStepTwoShift_injective k hxy, fun z hz ↦ ?_⟩⟩
  · rcases (mem_bilateralShiftPiece_iff m x).mp hx with ⟨c, rfl⟩
    exact (mem_bilateralShiftPiece_iff (m + 2) _).mpr ⟨c, (bilateralStepTwoShift_lof m c).symm⟩
  · rw [SetLike.mem_coe, mem_bilateralShiftPiece_iff] at hx ⊢; rcases hx with ⟨c, rfl⟩
    exact ⟨c, by rw [pow_bilateralStepTwoShift_lof,
      show n - (k : ℤ) + 2 * (k : ℤ) = n + (k : ℤ) by omega]⟩
  · rw [SetLike.mem_coe, mem_bilateralShiftPiece_iff] at hz; rcases hz with ⟨c, rfl⟩
    exact ⟨DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) (n - k) c, ⟨c, rfl⟩, by
      rw [pow_bilateralStepTwoShift_lof, show n - (k : ℤ) + 2 * (k : ℤ) = n + (k : ℤ) by omega]⟩

/-- Without boundedness below, every primitive submodule of the bilateral step-`2` shift is `⊥`. -/
@[simp, grind =] theorem primitiveSubmodule_bilateralShiftPiece (n m : ℤ) :
    primitiveSubmodule bilateralShiftPiece bilateralStepTwoShift n m = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  rcases (mem_primitiveSubmodule_iff _ _ n m x).mp hx with ⟨-, -, hker⟩ | rfl
  · exact pow_bilateralStepTwoShift_injective ((n - m).toNat + 1) (hker.trans (map_zero _).symm)
  · rfl

@[simp, grind =] theorem lefschetzSummand_bilateralShiftPiece (n m : ℤ) (r : ℕ) :
    lefschetzSummand bilateralShiftPiece bilateralStepTwoShift n m r = ⊥ := by
  rw [lefschetzSummand_def, primitiveSubmodule_bilateralShiftPiece, Submodule.map_bot]

/-- **Failure of primitive decomposition without boundedness below** on `⨁ _ : ℤ, ℤ`. -/
theorem iSup_lefschetzSummand_bilateralShiftPiece_ne (n m : ℤ) :
    (⨆ r : ℕ, lefschetzSummand bilateralShiftPiece bilateralStepTwoShift n m r) ≠
      bilateralShiftPiece m := by
  simp only [lefschetzSummand_bilateralShiftPiece, iSup_bot]; intro hbot
  have hmem : DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) m 1 ∈ bilateralShiftPiece m := ⟨1, rfl⟩
  rw [← hbot, Submodule.mem_bot] at hmem
  have h1 : ((DirectSum.lof ℤ ℤ (fun _ ↦ ℤ) m 1) m : ℤ) = 0 := by rw [hmem]; rfl
  rw [DirectSum.lof_apply] at h1; exact one_ne_zero h1
end BilateralShiftWitness
end LinearMap

/-! ### 4. Hodge-theoretic Hard Lefschetz, symmetry, and primitive sub-Hodge structures -/

namespace TauCeti.Hodge
namespace HodgeStructureOn
section StepIndexCongr
variable {W : Type v} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {𝒜 : ℤ → Submodule ℂ W}
variable {hconj : ∀ m : ℤ, ∀ x ∈ 𝒜 m, ω.toEquiv x ∈ 𝒜 m}
variable {hs : ∀ m : ℤ, HodgeStructureOn (𝒜 m) (ω.restrict (hconj m)) m}
private theorem isTypedMorphism_congr_index {m₁ m₁' m₂ m₂' r : ℤ} (hm₁ : m₁ = m₁') (hm₂ : m₂ = m₂')
    {f : 𝒜 m₁ →ₗ[ℂ] 𝒜 m₂} {f' : 𝒜 m₁' →ₗ[ℂ] 𝒜 m₂'}
    (hf : ∀ x : 𝒜 m₁, (f x : W) = (f' ⟨x.1, hm₁ ▸ x.2⟩ : W))
    (h : IsTypedMorphism r (hs m₁) (hs m₂) f) : IsTypedMorphism r (hs m₁') (hs m₂') f' := by
  subst hm₁ hm₂; have hff' : f = f' := by ext x; exact hf x
  rwa [← hff']
end StepIndexCongr
section StepTyped
variable {W : Type v} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {𝒜 : ℤ → Submodule ℂ W}
variable {hconj : ∀ m : ℤ, ∀ x ∈ 𝒜 m, ω.toEquiv x ∈ 𝒜 m}
variable {hs : ∀ m : ℤ, HodgeStructureOn (𝒜 m) (ω.restrict (hconj m)) m}
variable {L : W →ₗ[ℂ] W} {hL : ∀ m : ℤ, ∀ x ∈ 𝒜 m, L x ∈ 𝒜 (m + 2)}
variable (htyped : ∀ m : ℤ,
  IsTypedMorphism 1 (hs m) (hs (m + 2)) (LinearMap.lefschetzStepMap 𝒜 L hL m))
include htyped in
/-- **Bidegree `(k, k)` of Lefschetz iterates** when every step map has bidegree `(1, 1)`. -/
theorem isTypedMorphism_lefschetzIterMap (k : ℕ) (m : ℤ) :
    IsTypedMorphism (k : ℤ) (hs m) (hs (m + 2 * (k : ℤ)))
      (LinearMap.lefschetzIterMap 𝒜 L hL k m) := by
  induction k with
  | zero => exact isTypedMorphism_congr_index (hs := hs) rfl (by simp) (fun _ ↦ by simp) (.id _)
  | succ k ih =>
    have hcomp := (htyped (m + 2 * (k : ℤ))).comp ih; rw [← Nat.cast_succ] at hcomp
    exact isTypedMorphism_congr_index (hs := hs) rfl (by push_cast; ring)
      (fun _ ↦ by simp [pow_succ']) hcomp

include htyped in
/-- Every symmetric reflection map `lefschetzReflMap 𝒜 L hL n k` has bidegree `(k, k)`. -/
theorem isTypedMorphism_lefschetzReflMap (n : ℤ) (k : ℕ) :
    IsTypedMorphism (k : ℤ) (hs (n - k)) (hs (n + k)) (LinearMap.lefschetzReflMap 𝒜 L hL n k) :=
  isTypedMorphism_congr_index (hs := hs) rfl (by omega) (fun _ ↦ by simp)
    (isTypedMorphism_lefschetzIterMap htyped k (n - k))

include htyped in
/-- **Primitive sub-Hodge structure**: `primitivePieceSubmodule 𝒜 L n m` is a substructure. -/
theorem isSubstructure_primitivePieceSubmodule (n m : ℤ) :
    (hs m).IsSubstructure (LinearMap.primitivePieceSubmodule 𝒜 L n m) := by
  rcases le_or_gt m n with hm | hm
  · rw [LinearMap.primitivePieceSubmodule_eq_ker_lefschetzIterMap 𝒜 L hL hm]
    exact (isTypedMorphism_lefschetzIterMap htyped ((n - m).toNat + 1) m).isSubstructure_ker
  · have hbot : LinearMap.primitivePieceSubmodule 𝒜 L n m = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun _ hx ↦ Subtype.ext <| by
        simpa [LinearMap.primitiveSubmodule_of_gt 𝒜 L hm] using hx
    rw [hbot]; exact (hs m).isSubstructure_bot

/-- Canonical pure Hodge structure of weight `m` induced on `primitivePieceSubmodule 𝒜 L n m`. -/
noncomputable def primitiveHodgeStructure (n m : ℤ) :
    HodgeStructureOn (LinearMap.primitivePieceSubmodule 𝒜 L n m)
      (isSubstructure_primitivePieceSubmodule htyped n m).conjugation m :=
  (isSubstructure_primitivePieceSubmodule htyped n m).hodgeStructure

theorem primitiveHodgeStructure_def (n m : ℤ) : primitiveHodgeStructure htyped n m =
    (isSubstructure_primitivePieceSubmodule htyped n m).hodgeStructure := (rfl)

@[simp, grind =] theorem primitiveHodgeStructure_F (n m p : ℤ) :
    (primitiveHodgeStructure htyped n m).F p =
      ((hs m).F p).comap (LinearMap.primitivePieceSubmodule 𝒜 L n m).subtype :=
  (isSubstructure_primitivePieceSubmodule htyped n m).hodgeStructure_F p

@[simp, grind =] theorem primitiveHodgeStructure_piece (n m p : ℤ) :
    (primitiveHodgeStructure htyped n m).piece p =
      ((hs m).piece p).comap (LinearMap.primitivePieceSubmodule 𝒜 L n m).subtype :=
  (isSubstructure_primitivePieceSubmodule htyped n m).hodgeStructure_piece p

private def primitiveSummandMap (n m : ℤ) (r : ℕ) :
    LinearMap.primitivePieceSubmodule 𝒜 L n (m - 2 * (r : ℤ)) →ₗ[ℂ] 𝒜 m :=
  ((LinearEquiv.ofEq (𝒜 (m - 2 * (r : ℤ) + 2 * (r : ℤ))) (𝒜 m)
    (congrArg 𝒜 (by omega))).toLinearMap ∘ₗ
    LinearMap.lefschetzIterMap 𝒜 L hL r (m - 2 * (r : ℤ))) ∘ₗ
    (LinearMap.primitivePieceSubmodule 𝒜 L n (m - 2 * (r : ℤ))).subtype

include htyped in
private theorem isTypedMorphism_primitiveSummandMap (n m : ℤ) (r : ℕ) :
    IsTypedMorphism (r : ℤ) (primitiveHodgeStructure htyped n (m - 2 * (r : ℤ))) (hs m)
      (primitiveSummandMap (hL := hL) n m r) := by
  have hiter : IsTypedMorphism (r : ℤ) (hs (m - 2 * (r : ℤ))) (hs m) ((LinearEquiv.ofEq _ _
      (congrArg 𝒜 (by omega))).toLinearMap ∘ₗ LinearMap.lefschetzIterMap 𝒜 L hL r _) :=
    isTypedMorphism_congr_index (hs := hs) rfl (by omega) (fun _ ↦ by simp)
      (isTypedMorphism_lefschetzIterMap htyped r (m - 2 * (r : ℤ)))
  simpa only [primitiveSummandMap, primitiveHodgeStructure, zero_add] using hiter.comp
    (isSubstructure_primitivePieceSubmodule htyped n
      (m - 2 * (r : ℤ))).isMorphism_subtype.isTypedMorphism

private theorem range_primitiveSummandMap (n m : ℤ) (r : ℕ) :
    LinearMap.range (primitiveSummandMap (hL := hL) n m r) =
      (LinearMap.lefschetzSummand 𝒜 L n m r).submoduleOf (𝒜 m) := by
  ext y; change (∃ x, primitiveSummandMap (hL := hL) n m r x = y) ↔
    (y : W) ∈ LinearMap.lefschetzSummand 𝒜 L n m r
  rw [LinearMap.mem_lefschetzSummand_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1.1, x.2, by rw [← hx]; simp [primitiveSummandMap]⟩,
    fun ⟨w, hw, hwy⟩ ↦ ⟨⟨⟨w, LinearMap.primitiveSubmodule_le 𝒜 L n (m - 2 * (r : ℤ)) hw⟩, hw⟩,
      Subtype.ext (by simpa [primitiveSummandMap] using hwy)⟩⟩

include htyped in
/-- **Lefschetz summand sub-Hodge structure** on the trace of `lefschetzSummand` in `𝒜 m`. -/
theorem isSubstructure_lefschetzSummand (n m : ℤ) (r : ℕ) :
    (hs m).IsSubstructure ((LinearMap.lefschetzSummand 𝒜 L n m r).submoduleOf (𝒜 m)) := by
  rw [← range_primitiveSummandMap (hL := hL) n m r]
  exact (isTypedMorphism_primitiveSummandMap htyped n m r).isSubstructure_range

include htyped in
/-- **Componentwise strictness on Lefschetz summands**: the `r`-th summand trace in `𝒜 m` meets
`(hs m).piece p` in `L ^ r` applied to `P_{m - 2r} ∩ H_{m - 2r}^{p - r, m - p - r}`. -/
theorem lefschetzSummand_submoduleOf_inf_piece (n m : ℤ) (r : ℕ) (p : ℤ) :
    (LinearMap.lefschetzSummand 𝒜 L n m r).submoduleOf (𝒜 m) ⊓ (hs m).piece p =
      ((LinearMap.primitiveSubmodule 𝒜 L n (m - 2 * (r : ℤ)) ⊓
        ((hs (m - 2 * (r : ℤ))).piece (p - r)).map (𝒜 (m - 2 * (r : ℤ))).subtype).map
          (L ^ r)).submoduleOf (𝒜 m) := by
  rw [← range_primitiveSummandMap (hL := hL) n m r,
    (isTypedMorphism_primitiveSummandMap htyped n m r).range_inf_piece p,
    primitiveHodgeStructure_piece]
  ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.1.1, ⟨x.2, x.1, hx, rfl⟩,
    by simp [primitiveSummandMap]⟩, by rintro ⟨_, ⟨hp, x, hq, rfl⟩, hxy⟩; exact ⟨⟨x, hp⟩, hq,
    Subtype.ext (by simpa [primitiveSummandMap] using hxy)⟩⟩
end StepTyped
section HardLefschetzIndep
variable {W : Type v} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {𝒜 : ℤ → Submodule ℂ W}
variable {hconj : ∀ m : ℤ, ∀ x ∈ 𝒜 m, ω.toEquiv x ∈ 𝒜 m}
variable {hs : ∀ m : ℤ, HodgeStructureOn (𝒜 m) (ω.restrict (hconj m)) m} {L : W →ₗ[ℂ] W} {n : ℤ}
/-- **Componentwise Lefschetz independence** under `IsHardLefschetz 𝒜 L n`. -/
theorem iSupIndep_piece_inf_lefschetzSummand (hHL : LinearMap.IsHardLefschetz 𝒜 L n) (m p : ℤ) :
    iSupIndep fun r : ℕ ↦
      (hs m).piece p ⊓ (LinearMap.lefschetzSummand 𝒜 L n m r).submoduleOf (𝒜 m) :=
  (hHL.iSupIndep_lefschetzSummand m).comap_subtype.mono fun _ ↦ inf_le_right
end HardLefschetzIndep
section HardLefschetzHodge
variable {W : Type v} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {𝒜 : ℤ → Submodule ℂ W}
variable {hconj : ∀ m : ℤ, ∀ x ∈ 𝒜 m, ω.toEquiv x ∈ 𝒜 m}
variable {hs : ∀ m : ℤ, HodgeStructureOn (𝒜 m) (ω.restrict (hconj m)) m} {L : W →ₗ[ℂ] W} {n : ℤ}
variable (hHL : LinearMap.IsHardLefschetz 𝒜 L n)
variable (htyped : ∀ m : ℤ,
  IsTypedMorphism 1 (hs m) (hs (m + 2)) (LinearMap.lefschetzStepMap 𝒜 L hHL.map_mem m))
include htyped in
/-- `hHL.hardLefschetzEquiv k` is a typed Hodge morphism of bidegree `(k, k)`. -/
theorem isTypedMorphism_hardLefschetzEquiv (k : ℕ) :
    IsTypedMorphism (k : ℤ) (hs (n - k)) (hs (n + k)) (hHL.hardLefschetzEquiv k).toLinearMap :=
  isTypedMorphism_lefschetzReflMap htyped n k

include htyped in
/-- `(hHL.hardLefschetzEquiv k).symm` is a typed Hodge morphism of bidegree `(-k, -k)`. -/
theorem isTypedMorphism_hardLefschetzEquiv_symm (k : ℕ) :
    IsTypedMorphism (-(k : ℤ)) (hs (n + k)) (hs (n - k))
      (hHL.hardLefschetzEquiv k).symm.toLinearMap :=
  (isTypedMorphism_hardLefschetzEquiv hHL htyped k).symm

/-- **Hard Lefschetz piece equivalence** `(hs (n - k)).piece p ≃ₗ[ℂ] (hs (n + k)).piece (p + k)`. -/
noncomputable def hardLefschetzPieceEquiv (k : ℕ) (p : ℤ) :
    (hs (n - k)).piece p ≃ₗ[ℂ] (hs (n + k)).piece (p + k) :=
  (isTypedMorphism_hardLefschetzEquiv hHL htyped k).pieceLinearEquiv p

theorem hardLefschetzPieceEquiv_def (k : ℕ) (p : ℤ) : hardLefschetzPieceEquiv hHL htyped k p =
    (isTypedMorphism_hardLefschetzEquiv hHL htyped k).pieceLinearEquiv p := (rfl)

@[simp, grind =] theorem coe_hardLefschetzPieceEquiv_apply (k : ℕ) (p : ℤ)
    (x : (hs (n - k)).piece p) :
    ((hardLefschetzPieceEquiv hHL htyped k p x : 𝒜 (n + k)) : W) = (L ^ k) (x.1 : W) := by
  rw [hardLefschetzPieceEquiv_def, IsTypedMorphism.coe_pieceLinearEquiv_apply]; rfl

@[simp, grind =] theorem coe_hardLefschetzPieceEquiv_symm_apply (k : ℕ) (p : ℤ)
    (y : (hs (n + k)).piece (p + k)) : (((hardLefschetzPieceEquiv hHL htyped k p).symm y :
      𝒜 (n - k)) : W) = ((hHL.hardLefschetzEquiv k).symm y.1 : W) := by
  rw [hardLefschetzPieceEquiv_def, IsTypedMorphism.coe_pieceLinearEquiv_symm_apply]

include htyped in
/-- **Hard Lefschetz symmetry**: `(hs (n - k)).hodgeNumber p = (hs (n + k)).hodgeNumber (p + k)`. -/
theorem hardLefschetz_hodgeNumber_eq (k : ℕ) (p : ℤ) :
    (hs (n - k)).hodgeNumber p = (hs (n + k)).hodgeNumber (p + k) :=
  (isTypedMorphism_hardLefschetzEquiv hHL htyped k).hodgeNumber_eq p

include htyped in
/-- **Hodge-number monotonicity** under `[FiniteDimensional ℂ (𝒜 (n - k))]`. -/
theorem hardLefschetz_hodgeNumber_mono (k : ℕ) [FiniteDimensional ℂ (𝒜 (n - k))] (p : ℤ) :
    (hs (n - k - 2)).hodgeNumber p ≤ (hs (n - k)).hodgeNumber (p + 1) := by
  have heq : 𝒜 (n - (k : ℤ) - 2 + 2) = 𝒜 (n - (k : ℤ)) := congrArg 𝒜 (by omega)
  let step : 𝒜 (n - (k : ℤ) - 2) →ₗ[ℂ] 𝒜 (n - (k : ℤ)) := (LinearEquiv.ofEq _ _ heq).toLinearMap ∘ₗ
    LinearMap.lefschetzStepMap 𝒜 L hHL.map_mem (n - (k : ℤ) - 2)
  have hstep_inj : Function.Injective step := fun _ _ hxy ↦
    hHL.injective_lefschetzStepMap k ((LinearEquiv.ofEq _ _ heq).injective hxy)
  have hstep_typed : IsTypedMorphism 1 (hs (n - k - 2)) (hs (n - k)) step :=
    isTypedMorphism_congr_index (hs := hs) rfl (by omega) (fun _ ↦ by simp [step]) (htyped _)
  let fp : (hs (n - k - 2)).piece p →ₗ[ℂ] (hs (n - k)).piece (p + 1) :=
    ((step.domRestrict ((hs (n - k - 2)).piece p)).codRestrict
      ((hs (n - k)).piece (p + 1))) fun x ↦ hstep_typed.map_mem_piece x.2
  rw [(hs (n - k - 2)).hodgeNumber_def, (hs (n - k)).hodgeNumber_def]
  exact LinearMap.finrank_le_finrank_of_injective (f := fp) fun _ _ hxy ↦
    Subtype.ext (hstep_inj (congrArg Subtype.val hxy))

include htyped in
/-- **Componentwise Lefschetz spanning** of `(hs m).piece p` under boundedness below. -/
theorem piece_eq_iSup_inf_lefschetzSummand (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m p : ℤ) :
    (hs m).piece p =
      ⨆ r : ℕ, (hs m).piece p ⊓ (LinearMap.lefschetzSummand 𝒜 L n m r).submoduleOf (𝒜 m) := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
  have htop : x ∈ (⊤ : Submodule ℂ (𝒜 m)) := Submodule.mem_top
  rw [← (hHL.isInternal_lefschetzSummand hbdd m).submodule_iSup_eq_top] at htop
  have hmap := Submodule.mem_map_of_mem (f := (hs m).proj p) htop
  rw [(hs m).proj_apply_of_mem hx, Submodule.map_iSup] at hmap
  refine IsConcreteLE.le_iff.mp (iSup_le fun r ↦ ?_) hmap
  rintro _ ⟨y, hy, rfl⟩; exact le_iSup
    (fun s : ℕ ↦ (hs m).piece p ⊓ (LinearMap.lefschetzSummand 𝒜 L n m s).submoduleOf (𝒜 m)) r
    ⟨(hs m).proj_mem p y, (isSubstructure_lefschetzSummand htyped n m r).proj_mem hy p⟩

include htyped in
/-- **Active-range componentwise Lefschetz spanning** (`m - n ≤ r`) under boundedness below. -/
theorem piece_eq_iSup_active_inf_lefschetzSummand (hbdd : ∃ a : ℤ, ∀ m < a, 𝒜 m = ⊥) (m p : ℤ) :
    (hs m).piece p = ⨆ (r : ℕ) (_ : m - n ≤ (r : ℤ)),
      (hs m).piece p ⊓ (LinearMap.lefschetzSummand 𝒜 L n m r).submoduleOf (𝒜 m) := by
  refine (piece_eq_iSup_inf_lefschetzSummand hHL htyped hbdd m p).trans (le_antisymm
    (iSup_le fun r ↦ ?_) (iSup₂_le fun r _ ↦ le_iSup
      (fun s : ℕ ↦ (hs m).piece p ⊓ (LinearMap.lefschetzSummand 𝒜 L n m s).submoduleOf (𝒜 m)) r))
  rcases lt_or_ge (r : ℤ) (m - n) with hlt | hge
  · have hbot : (LinearMap.lefschetzSummand 𝒜 L n m r).submoduleOf (𝒜 m) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext <| by
        have hx' : (x : W) ∈ LinearMap.lefschetzSummand 𝒜 L n m r := hx
        rwa [LinearMap.lefschetzSummand_eq_bot_of_lt 𝒜 L hlt, Submodule.mem_bot] at hx'
    rw [hbot, inf_bot_eq]; exact bot_le
  · exact le_iSup₂ (f := fun (s : ℕ) (_ : m - n ≤ (s : ℤ)) ↦
      (hs m).piece p ⊓ (LinearMap.lefschetzSummand 𝒜 L n m s).submoduleOf (𝒜 m)) r hge
end HardLefschetzHodge
end HodgeStructureOn

/-! ### Concrete `[Nontrivial]` witnesses on `ℂ × ℂ × ℂ` (`H*(ℂℙ²)`) -/

section CP2Witnesses
private def cp2ConjSemiLinear : (ℂ × ℂ × ℂ) →ₛₗ[starRingEnd ℂ] (ℂ × ℂ × ℂ) :=
  ⟨⟨fun v ↦ (starRingEnd ℂ v.1, starRingEnd ℂ v.2.1, starRingEnd ℂ v.2.2),
    fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

/-- Coordinatewise complex conjugation on `ℂ × ℂ × ℂ`. -/
noncomputable def cp2Conj : Conjugation (ℂ × ℂ × ℂ) :=
  let hinv : Function.Involutive cp2ConjSemiLinear := fun _ ↦ by ext <;> simp [cp2ConjSemiLinear]
  ⟨LinearEquiv.ofInvolutive cp2ConjSemiLinear hinv, hinv⟩

@[simp, grind =] theorem cp2Conj_toEquiv_apply (v : ℂ × ℂ × ℂ) :
    cp2Conj.toEquiv v = (starRingEnd ℂ v.1, starRingEnd ℂ v.2.1, starRingEnd ℂ v.2.2) := (rfl)

/-- Graded pieces on `ℂ × ℂ × ℂ` modelling $H^*(\mathbb{CP}^2)$ in degrees `0`, `2`, and `4`. -/
def cp2Piece (m : ℤ) : Submodule ℂ (ℂ × ℂ × ℂ) :=
  if m = 0 then LinearMap.ker (LinearMap.snd ℂ ℂ (ℂ × ℂ))
  else if m = 2 then LinearMap.ker (LinearMap.fst ℂ ℂ (ℂ × ℂ)) ⊓
    LinearMap.ker ((LinearMap.snd ℂ ℂ ℂ) ∘ₗ (LinearMap.snd ℂ ℂ (ℂ × ℂ)))
  else if m = 4 then LinearMap.ker (LinearMap.fst ℂ ℂ (ℂ × ℂ)) ⊓
    LinearMap.ker ((LinearMap.fst ℂ ℂ ℂ) ∘ₗ (LinearMap.snd ℂ ℂ (ℂ × ℂ))) else ⊥

theorem cp2Piece_def (m : ℤ) : cp2Piece m =
    if m = 0 then LinearMap.ker (LinearMap.snd ℂ ℂ (ℂ × ℂ))
    else if m = 2 then LinearMap.ker (LinearMap.fst ℂ ℂ (ℂ × ℂ)) ⊓
      LinearMap.ker ((LinearMap.snd ℂ ℂ ℂ) ∘ₗ (LinearMap.snd ℂ ℂ (ℂ × ℂ)))
    else if m = 4 then LinearMap.ker (LinearMap.fst ℂ ℂ (ℂ × ℂ)) ⊓
      LinearMap.ker ((LinearMap.fst ℂ ℂ ℂ) ∘ₗ (LinearMap.snd ℂ ℂ (ℂ × ℂ))) else ⊥ := (rfl)

@[simp, grind =] theorem mem_cp2Piece_zero_iff (v : ℂ × ℂ × ℂ) :
    v ∈ cp2Piece 0 ↔ v.2.1 = 0 ∧ v.2.2 = 0 := by simp [cp2Piece_def, Prod.ext_iff]

@[simp, grind =] theorem mem_cp2Piece_two_iff (v : ℂ × ℂ × ℂ) :
    v ∈ cp2Piece 2 ↔ v.1 = 0 ∧ v.2.2 = 0 := by simp [cp2Piece_def, show (2 : ℤ) ≠ 0 by decide]

@[simp, grind =] theorem mem_cp2Piece_four_iff (v : ℂ × ℂ × ℂ) :
    v ∈ cp2Piece 4 ↔ v.1 = 0 ∧ v.2.1 = 0 := by simp [cp2Piece_def, show (4 : ℤ) ≠ 0 by decide]

/-- Outside degrees `0`, `2`, and `4`, the graded piece `cp2Piece m` vanishes (`= ⊥`). -/
theorem cp2Piece_eq_bot_of_ne {m : ℤ} (h0 : m ≠ 0) (h2 : m ≠ 2) (h4 : m ≠ 4) :
    cp2Piece m = ⊥ := by simp [cp2Piece_def, h0, h2, h4]

/-- Every graded piece `cp2Piece m` is preserved by coordinatewise conjugation `cp2Conj`. -/
theorem cp2Piece_conj_mem (m : ℤ) : ∀ v ∈ cp2Piece m, cp2Conj.toEquiv v ∈ cp2Piece m := by
  intro v hv; rcases eq_or_ne m 0 with rfl | h0
  · rw [mem_cp2Piece_zero_iff] at hv ⊢; simp [hv.1, hv.2]
  rcases eq_or_ne m 2 with rfl | h2
  · rw [mem_cp2Piece_two_iff] at hv ⊢; simp [hv.1, hv.2]
  rcases eq_or_ne m 4 with rfl | h4
  · rw [mem_cp2Piece_four_iff] at hv ⊢; simp [hv.1, hv.2]
  rw [cp2Piece_eq_bot_of_ne h0 h2 h4, Submodule.mem_bot] at hv ⊢; simp [hv]

/-- Pure Hodge structure of weight `m` on `cp2Piece m` ($\mathbb{Z}(0)$ to $\mathbb{Z}(-2)$). -/
noncomputable def cp2Hodge (m : ℤ) :
    HodgeStructureOn (cp2Piece m) (cp2Conj.restrict (cp2Piece_conj_mem m)) m where
  F p := if 2 * p ≤ m then ⊤ else ⊥
  F_antitone p q hpq := by beta_reduce; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  F_top := ⟨min m 0, by simp [show 2 * min m 0 ≤ m by omega]⟩
  opposed p := by
    rcases Int.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · by_cases hp : p ≤ q
      · simp only [show 2 * p ≤ q + q by omega, show ¬ (2 * (q + q + 1 - p) ≤ q + q) by omega,
          ↓reduceIte, Submodule.map_bot]; exact isCompl_top_bot
      · simp only [show ¬ (2 * p ≤ q + q) by omega, show 2 * (q + q + 1 - p) ≤ q + q by omega,
          ↓reduceIte]
        have htop : (⊤ : Submodule ℂ (cp2Piece (q + q))).map
            (cp2Conj.restrict (cp2Piece_conj_mem (q + q))).toEquiv.toLinearMap = ⊤ :=
          top_unique fun x _ ↦ ⟨(cp2Conj.restrict (cp2Piece_conj_mem (q + q))).toEquiv x,
            Submodule.mem_top, (cp2Conj.restrict (cp2Piece_conj_mem (q + q))).apply_apply x⟩
        rw [htop]; exact isCompl_bot_top
    · have : Subsingleton (cp2Piece (2 * q + 1)) := by
        rw [cp2Piece_eq_bot_of_ne (by omega) (by omega) (by omega)]; infer_instance
      exact ⟨by rw [disjoint_iff]; exact Subsingleton.elim _ _,
        by rw [codisjoint_iff]; exact Subsingleton.elim _ _⟩

@[simp, grind =] theorem cp2Hodge_F (m p : ℤ) :
    (cp2Hodge m).F p = if 2 * p ≤ m then ⊤ else ⊥ := (rfl)

/-- Hyperplane Hard Lefschetz operator `(x, y, z) ↦ (0, x, y)` on `ℂ × ℂ × ℂ`. -/
def cp2LefschetzOp : (ℂ × ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ) :=
  ⟨⟨fun v ↦ (0, v.1, v.2.1), fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

theorem cp2LefschetzOp_def (v : ℂ × ℂ × ℂ) : cp2LefschetzOp v = (0, v.1, v.2.1) := (rfl)

@[simp, grind =] theorem cp2LefschetzOp_apply (x y z : ℂ) :
    cp2LefschetzOp (x, y, z) = (0, x, y) := (rfl)

/-- The model hyperplane operator `cp2LefschetzOp` on `ℂ × ℂ × ℂ` is nonzero. -/
theorem cp2LefschetzOp_ne_zero : cp2LefschetzOp ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun v : ℂ × ℂ × ℂ ↦ v.2.1) (DFunLike.congr_fun h (1, 0, 0)))

/-- `cp2LefschetzOp` maps each graded piece `cp2Piece m` into `cp2Piece (m + 2)`. -/
theorem cp2LefschetzOp_map_mem (m : ℤ) :
    ∀ v ∈ cp2Piece m, cp2LefschetzOp v ∈ cp2Piece (m + 2) := by
  intro v hv; rcases eq_or_ne m 0 with rfl | h0
  · rw [mem_cp2Piece_zero_iff] at hv; exact ⟨rfl, hv.1⟩
  rcases eq_or_ne m 2 with rfl | h2
  · rw [mem_cp2Piece_two_iff] at hv; exact ⟨rfl, hv.1⟩
  rcases eq_or_ne m 4 with rfl | h4
  · rw [mem_cp2Piece_four_iff] at hv; rw [cp2Piece_eq_bot_of_ne (by omega) (by omega) (by omega),
      Submodule.mem_bot]; ext <;> simp [cp2LefschetzOp_def, hv.1, hv.2]
  rw [cp2Piece_eq_bot_of_ne h0 h2 h4, Submodule.mem_bot] at hv; simp [hv]

/-- Every single-step map of `cp2LefschetzOp` is a typed Hodge morphism of bidegree `(1, 1)`. -/
theorem isTypedMorphism_cp2LefschetzOp (m : ℤ) :
    HodgeStructureOn.IsTypedMorphism 1 (cp2Hodge m) (cp2Hodge (m + 2))
      (LinearMap.lefschetzStepMap cp2Piece cp2LefschetzOp cp2LefschetzOp_map_mem m) :=
  ⟨by ring, fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext (by simp), fun p ↦ by
    rw [cp2Hodge_F, cp2Hodge_F]; split_ifs <;> first | exact le_top | omega | simp⟩

private theorem bijOn_bot_submodules (f : (ℂ × ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ))
    {A B : Submodule ℂ (ℂ × ℂ × ℂ)} (hA : A = ⊥) (hB : B = ⊥) :
    Set.BijOn f (A : Set (ℂ × ℂ × ℂ)) (B : Set (ℂ × ℂ × ℂ)) := by
  rw [hA, hB]; refine ⟨fun x hx ↦ ?_, fun x hx y hy _ ↦ ?_, fun z hz ↦ ⟨0, by simp, ?_⟩⟩
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hx ⊢; simp [hx]
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy; exact hx.trans hy.symm
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hz; simp [hz]

/-- **Positive Hard Lefschetz witness on `ℂ × ℂ × ℂ`** centered at weight `2`. -/
theorem isHardLefschetz_cp2LefschetzOp : LinearMap.IsHardLefschetz cp2Piece cp2LefschetzOp 2 := by
  rw [LinearMap.isHardLefschetz_iff_bijOn]; refine ⟨cp2LefschetzOp_map_mem, fun k ↦ ?_⟩
  rcases k with _ | _ | _ | k
  · exact ⟨fun _ hx ↦ hx, fun _ _ _ _ h ↦ h, fun z hz ↦ ⟨z, hz, rfl⟩⟩
  · exact bijOn_bot_submodules _ (cp2Piece_eq_bot_of_ne (by omega) (by omega) (by omega))
      (cp2Piece_eq_bot_of_ne (by omega) (by omega) (by omega))
  · have hsq : ∀ v : ℂ × ℂ × ℂ, (cp2LefschetzOp ^ 2) v = (0, 0, v.1) := fun v ↦ by
      rw [sq, mul_apply_eq_comp, cp2LefschetzOp_def, cp2LefschetzOp_def]
    refine ⟨fun v _ ↦ ?_, fun u hu v hv huv ↦ ?_, fun w hw ↦ ?_⟩
    · change (cp2LefschetzOp ^ 2) v ∈ cp2Piece 4; rw [hsq, mem_cp2Piece_four_iff]; exact ⟨rfl, rfl⟩
    · change u ∈ cp2Piece 0 at hu; change v ∈ cp2Piece 0 at hv; rw [mem_cp2Piece_zero_iff] at hu hv
      have h1 : u.1 = v.1 := by simpa [hsq] using congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.2) huv
      ext <;> simp [h1, hu.1, hu.2, hv.1, hv.2]
    · change w ∈ cp2Piece 4 at hw; rw [mem_cp2Piece_four_iff] at hw
      refine ⟨(w.2.2, 0, 0), ?_, by rw [hsq]; ext <;> simp [hw.1, hw.2]⟩
      change (w.2.2, (0 : ℂ), (0 : ℂ)) ∈ cp2Piece 0; simp
  · exact bijOn_bot_submodules _ (cp2Piece_eq_bot_of_ne (by omega) (by omega) (by omega))
      (cp2Piece_eq_bot_of_ne (by omega) (by omega) (by omega))

/-- In degree `0`, the primitive submodule of `H*(ℂℙ²)` equals `cp2Piece 0`. -/
@[simp, grind =] theorem primitiveSubmodule_cp2Piece_zero_eq :
    LinearMap.primitiveSubmodule cp2Piece cp2LefschetzOp 2 0 = cp2Piece 0 := by
  refine le_antisymm (LinearMap.primitiveSubmodule_le _ _ 2 0) fun ⟨x, y, z⟩ hx ↦
    (LinearMap.mem_primitiveSubmodule_iff _ _ 2 0 _).mpr (Or.inl ⟨by omega, hx, ?_⟩)
  change (cp2LefschetzOp ^ 3) (x, y, z) = 0
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, sq, mul_apply_eq_comp, mul_apply_eq_comp]; rfl

/-- In degree `0`, the primitive submodule of `H*(ℂℙ²)` is nontrivial (`cp2Piece 0 ≠ ⊥`). -/
theorem primitiveSubmodule_cp2Piece_zero_ne_bot :
    LinearMap.primitiveSubmodule cp2Piece cp2LefschetzOp 2 0 ≠ ⊥ := by
  rw [primitiveSubmodule_cp2Piece_zero_eq]; intro hbot
  have hmem : ((1 : ℂ), (0 : ℂ), (0 : ℂ)) ∈ cp2Piece 0 := by simp
  rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrArg Prod.fst hmem)

/-- In middle degree `2`, the primitive submodule of `H*(ℂℙ²)` vanishes (`= ⊥`). -/
@[grind =] theorem primitiveSubmodule_cp2Piece_two_eq_bot :
    LinearMap.primitiveSubmodule cp2Piece cp2LefschetzOp 2 2 = ⊥ := by
  rw [LinearMap.primitiveSubmodule_self]
  refine (Submodule.eq_bot_iff _).mpr fun ⟨x, y, z⟩ hv ↦ ?_
  rw [Submodule.mem_inf, mem_cp2Piece_two_iff, LinearMap.mem_ker, cp2LefschetzOp_apply] at hv
  dsimp only at hv; have hy : y = 0 := congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.2) hv.2
  ext <;> simp [hv.1.1, hv.1.2, hy]

/-- Above center weight `2`, the degree-`4` primitive submodule of `H*(ℂℙ²)` vanishes (`= ⊥`). -/
@[simp, grind =] theorem primitiveSubmodule_cp2Piece_four_eq_bot :
    LinearMap.primitiveSubmodule cp2Piece cp2LefschetzOp 2 4 = ⊥ :=
  LinearMap.primitiveSubmodule_of_gt cp2Piece cp2LefschetzOp (by omega)

/-- The zero operator acts on every `cp2Hodge m` by a typed Hodge morphism of bidegree `(1, 1)`. -/
theorem isTypedMorphism_cp2Piece_zero (m : ℤ) :
    HodgeStructureOn.IsTypedMorphism 1 (cp2Hodge m) (cp2Hodge (m + 2))
      (LinearMap.lefschetzStepMap cp2Piece 0 (fun k _ _ ↦ by simp) m) := by
  have h0 : LinearMap.lefschetzStepMap cp2Piece (0 : (ℂ × ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ))
      (fun k _ _ ↦ by simp) m = 0 := LinearMap.ext fun _ ↦ Subtype.ext rfl
  rw [h0]; exact .zero (by ring)

/-- **Negative witness (`L = 0`)** failing `IsHardLefschetz` on `cp2Piece` at weight `2`. -/
theorem not_isHardLefschetz_cp2Piece_zero :
    ¬ LinearMap.IsHardLefschetz cp2Piece (0 : (ℂ × ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ × ℂ)) 2 := by
  rw [LinearMap.isHardLefschetz_iff_bijOn]; rintro ⟨-, hbij⟩
  have h1 : ((1 : ℂ), (0 : ℂ), (0 : ℂ)) ∈ (cp2Piece ((2 : ℤ) - ((2 : ℕ) : ℤ)) : Set _) := by
    change ((1 : ℂ), (0 : ℂ), (0 : ℂ)) ∈ cp2Piece 0; simp
  have h0 := (cp2Piece ((2 : ℤ) - ((2 : ℕ) : ℤ))).zero_mem
  exact one_ne_zero (congrArg Prod.fst ((hbij 2).injOn h1 h0 (by simp)))
end CP2Witnesses
end TauCeti.Hodge
