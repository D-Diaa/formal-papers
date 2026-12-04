module

public import PaperLib.LinearAlgebra.Endomorphism.MiddleConvolution.Defs

/-!
# Functoriality and Composition of Algebraic Middle Convolution

This module proves functoriality of Dettweiler--Reiter middle convolution under tuple equivalence
and establishes the additive composition theorem for algebraic middle convolutions over
arbitrary fields without finite-dimensionality assumptions:

1. **Functoriality under tuple equivalence**:
   `Module.End.mcTupleEquivOfTupleEquiv` lifts any `TupleEquiv B C` to
   `TupleEquiv (mcEnd B μ) (mcEnd C μ)` with `@[simp]` evaluation lemma
   `Module.End.mcTupleEquivOfTupleEquiv_apply`.
2. **Explicit composition map and additive composition for nonzero parameters**:
   `Module.End.convCompMap` (`Φ v = ∑ j, convEnd B μ₁ j (v j)`) descends via
   `Module.End.convCompQuotMap` to the explicit equivalence
   `Module.End.mcCompEquiv : TupleEquiv (mcEnd (mcEnd B μ₁) μ₂) (mcEnd B (μ₁ + μ₂))` whenever
   `[NeZero r]`, `HasStarCond B`, `HasDoubleStarCond B`, `μ₁ ≠ 0`, and `μ₂ ≠ 0`, with `@[simp]`
   evaluation `Module.End.mcCompEquiv_apply` on quotient cosets.
3. **General composition and inversion**:
   `Module.End.mcAddEquiv` (all parameters `μ₁, μ₂ : K`) and `Module.End.mcNegCompEquiv`
   (`TupleEquiv (mcEnd (mcEnd B μ) (-μ)) B`).

## Main declarations

- `Module.End.mcTupleEquivOfTupleEquiv`, `Module.End.mcTupleEquivOfTupleEquiv_apply`:
  functoriality of middle convolution under `TupleEquiv`.
- `Module.End.convCompMap`, `Module.End.convCompMap_apply`, `Module.End.convCompMap_surjective`,
  `Module.End.convCompQuotMap`, `Module.End.convCompQuotMap_apply`:
  the linear composition map `Φ : (Fin r → (Fin r → V)) →ₗ[R] (Fin r → V)` and its quotient
  descent.
- `Module.End.mcCompEquiv`, `Module.End.mcCompEquiv_apply`: explicit composition equivalence for
  nonzero parameters `μ₁, μ₂ ≠ 0`.
- `Module.End.mcAddEquiv`, `Module.End.mcNegCompEquiv`: general parameter addition and
  inversion equivalences.
-/

public section

namespace Module.End

/-! ### 1. Functoriality under tuple equivalence -/

section Functoriality

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The coordinatewise equivalence induced by a `TupleEquiv` maps `convSubmodule` into
`convSubmodule`. -/
theorem mem_convSubmodule_piEquiv_of_tupleEquiv {r : ℕ}
    {P : Fin r → Module.End R V} {Q : Fin r → Module.End R W}
    (f : TupleEquiv P Q) (μ : R) {u : Fin r → V} (hu : u ∈ convSubmodule P μ) :
    (LinearEquiv.piCongrRight fun _ ↦ f.toLinearEquiv) u ∈ convSubmodule Q μ := by
  rw [convSubmodule_def, Submodule.mem_sup] at hu
  rcases hu with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, convSubmodule_def]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [mem_convKernel_iff] at ha ⊢
    intro i
    simp only [LinearEquiv.piCongrRight_apply]
    rw [← f.map_endo_apply, ha i, map_zero]
  · rw [mem_convSumKer_iff] at hb ⊢
    intro k
    simp only [LinearEquiv.piCongrRight_apply]
    have heq : μ • f.toLinearEquiv (b k) + ∑ i : Fin r, Q i (f.toLinearEquiv (b i)) =
        f.toLinearEquiv (μ • b k + ∑ i : Fin r, P i (b i)) := by
      simp only [map_add, map_smul, map_sum, f.map_endo_apply]
    rw [heq, hb k, map_zero]

/-- Functoriality of middle convolution: a tuple equivalence `e : TupleEquiv B C` induces an
equivalence `TupleEquiv (mcEnd B μ) (mcEnd C μ)` on middle convolution tuples. -/
@[expose]
noncomputable def mcTupleEquivOfTupleEquiv {r : ℕ} {B : Fin r → Module.End R V}
    {C : Fin r → Module.End R W} (μ : R) (e : TupleEquiv B C) :
    TupleEquiv (mcEnd B μ) (mcEnd C μ) := by
  let fPi : (Fin r → V) ≃ₗ[R] (Fin r → W) :=
    LinearEquiv.piCongrRight fun _ ↦ e.toLinearEquiv
  have hmap : (convSubmodule B μ).map fPi.toLinearMap = convSubmodule C μ := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact mem_convSubmodule_piEquiv_of_tupleEquiv e μ hu
    · intro w hw
      refine ⟨fPi.symm w, ?_, fPi.apply_symm_apply w⟩
      simpa [fPi] using mem_convSubmodule_piEquiv_of_tupleEquiv e.symm μ hw
  have hpi : ∀ j : Fin r, ∀ u : Fin r → V,
      fPi (convEnd B μ j u) = convEnd C μ j (fPi u) := by
    classical
    intro j u
    ext k
    simp only [fPi, LinearEquiv.piCongrRight_apply, convEnd_apply]
    by_cases hkj : k = j
    · subst hkj
      simp only [Pi.single_eq_same, map_add, map_smul, map_sum, e.map_endo_apply]
    · simp [Pi.single_eq_of_ne hkj]
  let qEquiv : MiddleConvSpace B μ ≃ₗ[R] MiddleConvSpace C μ :=
    Submodule.Quotient.equiv (convSubmodule B μ) (convSubmodule C μ) fPi hmap
  refine ⟨qEquiv, fun j ↦ Submodule.quot_hom_ext (convSubmodule B μ) _ _ fun u ↦ ?_⟩
  change qEquiv (mcEnd B μ j (Submodule.Quotient.mk u)) =
    mcEnd C μ j (qEquiv (Submodule.Quotient.mk u))
  have hmk : ∀ w : Fin r → V,
      qEquiv (Submodule.Quotient.mk w) = Submodule.Quotient.mk (fPi w) := fun _ ↦ rfl
  rw [mcEnd_mk, hmk, hmk, mcEnd_mk, hpi]

/-- Evaluation of `mcTupleEquivOfTupleEquiv` on a quotient coset `⟦u⟧`. -/
@[simp, grind =]
theorem mcTupleEquivOfTupleEquiv_apply {r : ℕ} {B : Fin r → Module.End R V}
    {C : Fin r → Module.End R W} (μ : R) (e : TupleEquiv B C) (u : Fin r → V) :
    (mcTupleEquivOfTupleEquiv μ e).toLinearEquiv (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (fun i ↦ e.toLinearEquiv (u i)) :=
  rfl

end Functoriality

/-! ### 2. Explicit composition linear map `Φ` and additive composition theorem -/

section CompMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The linear composition map `Φ : (Fin r → Fin r → V) →ₗ[R] (Fin r → V)` sending `v` to
`∑ j, convEnd B μ j (v j)`. -/
@[expose]
def convCompMap {r : ℕ} (B : Fin r → Module.End R V) (μ : R) :
    (Fin r → (Fin r → V)) →ₗ[R] (Fin r → V) where
  toFun v := ∑ j : Fin r, convEnd B μ j (v j)
  map_add' v₁ v₂ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [map_smul, Finset.smul_sum]

/-- Definitional unfolding of `convCompMap`. -/
theorem convCompMap_def {r : ℕ} (B : Fin r → Module.End R V) (μ : R)
    (v : Fin r → (Fin r → V)) :
    convCompMap B μ v = ∑ j : Fin r, convEnd B μ j (v j) := rfl

/-- Evaluation of `convCompMap` on `v : Fin r → (Fin r → V)`. -/
@[simp, grind =]
theorem convCompMap_apply {r : ℕ} (B : Fin r → Module.End R V) (μ : R)
    (v : Fin r → (Fin r → V)) :
    convCompMap B μ v = ∑ j : Fin r, convEnd B μ j (v j) := rfl

/-- Coordinate evaluation of `convCompMap B μ v` at index `j`. -/
theorem convCompMap_apply_coord {r : ℕ} (B : Fin r → Module.End R V) (μ : R)
    (v : Fin r → (Fin r → V)) (j : Fin r) :
    convCompMap B μ v j = μ • v j j + ∑ m : Fin r, B m (v j m) := by
  classical
  rw [convCompMap_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [convEnd_apply, Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Evaluating `convCompMap B μ₁` on `Pi.single k (μ₂ • v k + convCompMap B μ₁ v)` yields
`convEnd B (μ₁ + μ₂) k (convCompMap B μ₁ v)`. -/
theorem convCompMap_single_add {r : ℕ} (B : Fin r → Module.End R V) (μ₁ μ₂ : R) (k : Fin r)
    (v : Fin r → (Fin r → V)) :
    convCompMap B μ₁ (Pi.single k (μ₂ • v k + convCompMap B μ₁ v)) =
      convEnd B (μ₁ + μ₂) k (convCompMap B μ₁ v) := by
  classical
  ext l
  by_cases hlk : l = k
  · subst hlk
    rw [convCompMap_apply_coord, convEnd_apply, Pi.single_eq_same, Pi.single_eq_same,
      Pi.add_apply, Pi.smul_apply, smul_add, smul_comm μ₁ μ₂ (v l l), add_smul]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum, convCompMap_apply_coord, smul_add]
    abel
  · rw [convCompMap_apply_coord, convEnd_apply,
      Pi.single_eq_of_ne (M := fun _ ↦ Fin r → V) hlk,
      Pi.single_eq_of_ne (M := fun _ ↦ V) hlk]
    simp

/-- Under `HasDoubleStarCond B`, `convCompMap B μ` is surjective. -/
theorem convCompMap_surjective {r : ℕ} {B : Fin r → Module.End R V}
    (hB : HasDoubleStarCond B) (μ : R) : Function.Surjective (convCompMap B μ) := by
  classical
  intro w
  let v : Fin r → (Fin r → V) :=
    fun j ↦ Classical.choose (exists_convEnd_eq_single hB μ j (w j))
  refine ⟨v, ?_⟩
  ext k
  rw [convCompMap_apply, Finset.sum_apply, Finset.sum_eq_single k]
  · rw [Classical.choose_spec (exists_convEnd_eq_single hB μ k (w k)), Pi.single_eq_same]
  · intro j _ hjk
    rw [Classical.choose_spec (exists_convEnd_eq_single hB μ j (w j)),
      Pi.single_eq_of_ne (Ne.symm hjk)]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The linear map `(Fin r → MiddleConvSpace B μ₁) →ₗ[R] MiddleConvSpace B (μ₁ + μ₂)`
induced by `v ↦ ∑ j, convEnd B μ₁ j (v j)`. -/
@[expose]
def convCompQuotMap {r : ℕ} (B : Fin r → Module.End R V) (μ₁ μ₂ : R) :
    (Fin r → MiddleConvSpace B μ₁) →ₗ[R] MiddleConvSpace B (μ₁ + μ₂) :=
  ∑ j : Fin r,
    ((convSubmodule B μ₁).liftQ ((convSubmodule B (μ₁ + μ₂)).mkQ.comp (convEnd B μ₁ j))
      fun _ hu ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        rw [convSubmodule_def, Submodule.mem_sup] at hu
        rcases hu with ⟨a, ha, b, hb, rfl⟩
        rw [map_add, convEnd_eq_zero_of_mem_convSumKer B μ₁ j hb, add_zero]
        exact convKernel_le_convSubmodule B (μ₁ + μ₂) (convEnd_mem_convKernel B μ₁ j ha)) ∘ₗ
      LinearMap.proj j

/-- Evaluation of `convCompQuotMap B μ₁ μ₂` on coset tuples `fun j ↦ ⟦v j⟧`. -/
@[simp]
theorem convCompQuotMap_apply {r : ℕ} (B : Fin r → Module.End R V) (μ₁ μ₂ : R)
    (v : Fin r → (Fin r → V)) :
    convCompQuotMap B μ₁ μ₂ (fun j ↦ Submodule.Quotient.mk (v j)) =
      Submodule.Quotient.mk (convCompMap B μ₁ v) := by
  simp only [convCompQuotMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.liftQ_apply, convCompMap_apply]
  rw [← Submodule.mkQ_apply, map_sum]

end CompMap

section CompositionTheorem

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over `[Field K]`, under `[NeZero r]`, `HasStarCond B`, and `μ₁, μ₂ ≠ 0`, a representative
tuple `fun j ↦ ⟦v j⟧` lies in `convSubmodule (mcEnd B μ₁) μ₂` if and only if
`convCompMap B μ₁ v ∈ convSubmodule B (μ₁ + μ₂)`. -/
theorem convCompMap_mem_convSubmodule_iff {r : ℕ} [NeZero r]
    {B : Fin r → Module.End K V} {μ₁ μ₂ : K} (hstar : HasStarCond B) (hμ₁ : μ₁ ≠ 0)
    (hμ₂ : μ₂ ≠ 0) (v : Fin r → (Fin r → V)) :
    (fun j : Fin r ↦ (Submodule.Quotient.mk (v j) : MiddleConvSpace B μ₁)) ∈
        convSubmodule (mcEnd B μ₁) μ₂ ↔
      convCompMap B μ₁ v ∈ convSubmodule B (μ₁ + μ₂) := by
  let u : Fin r → V := convCompMap B μ₁ v
  let z : Fin r → V := fun k ↦ (μ₁ + μ₂) • u k + ∑ m : Fin r, B m (u m)
  have hmc_step : ∀ k : Fin r,
      mcEnd B μ₁ k (μ₂ • (Submodule.Quotient.mk (v k) : MiddleConvSpace B μ₁) +
        ∑ i : Fin r, mcEnd B μ₁ i (Submodule.Quotient.mk (v i))) =
      Submodule.Quotient.mk (Pi.single k (z k)) := by
    intro k
    have hsum_mc : (∑ i : Fin r, mcEnd B μ₁ i (Submodule.Quotient.mk (v i))) =
        Submodule.Quotient.mk u := by
      simp only [mcEnd_mk, u, convCompMap_apply]
      rw [← Submodule.mkQ_apply, map_sum]
      rfl
    rw [hsum_mc, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, mcEnd_mk]
    congr 1
    have hcomm : convEnd B μ₁ k (μ₂ • v k + u) =
        convCompMap B μ₁ (Pi.single k (μ₂ • v k + convCompMap B μ₁ v)) := by
      classical
      rw [convCompMap_apply, Finset.sum_eq_single k]
      · simp [u]
      · intro j _ hjk
        rw [Pi.single_eq_of_ne (M := fun _ ↦ Fin r → V) hjk, map_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hcomm, convCompMap_single_add, convEnd_apply]
  rw [mem_convSubmodule_iff_of_ne_zero hμ₂]
  simp_rw [hmc_step, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hv
    have hBz : ∀ k : Fin r, B k (z k) = 0 := fun k ↦ by
      have hk := (mem_convSubmodule_iff_of_ne_zero hμ₁).mp (hv k)
      have hsum_k : ∑ i : Fin r, B i ((Pi.single k (z k) : Fin r → V) i) = B k (z k) :=
        sum_apply_single B k (z k)
      refine hasStarCond_iff.mp hstar k μ₁ (B k (z k)) (fun l hlk ↦ ?_) ?_
      · have hl := hk l
        rwa [hsum_k, Pi.single_eq_of_ne hlk, smul_zero, zero_add] at hl
      · have hkk := hk k
        rwa [hsum_k, Pi.single_eq_same, add_comm (μ₁ • z k), map_add, map_smul] at hkk
    by_cases hsum : μ₁ + μ₂ = 0
    · have hz_const : ∀ k : Fin r, z k = ∑ m : Fin r, B m (u m) := fun k ↦ by
        simp [z, hsum]
      have hs0_mem : ∑ m : Fin r, B m (u m) ∈ (⊥ : Submodule K V) := by
        rw [← hstar.iInf_ker_eq_bot, Submodule.mem_iInf]
        intro k
        rw [LinearMap.mem_ker, ← hz_const k]
        exact hBz k
      rw [Submodule.mem_bot] at hs0_mem
      rw [hsum]
      exact convSumKer_le_convSubmodule B 0
        (mem_convSumKer_iff.mpr fun _ ↦ by rw [zero_smul, zero_add]; exact hs0_mem)
    · exact (mem_convSubmodule_iff_of_ne_zero hsum).mpr hBz
  · intro hu k
    have hBz := forall_apply_smul_add_sum_eq_zero_of_mem_convSubmodule hu k
    refine convKernel_le_convSubmodule B μ₁ ?_
    rw [mem_convKernel_iff]
    intro l
    by_cases hlk : l = k
    · subst hlk
      rw [Pi.single_eq_same]
      exact hBz
    · rw [Pi.single_eq_of_ne hlk, map_zero]

/-- Under `[NeZero r]`, `HasStarCond B`, and `μ₁, μ₂ ≠ 0`, `convSubmodule (mcEnd B μ₁) μ₂` is
contained in the kernel of `convCompQuotMap B μ₁ μ₂`. -/
theorem convSubmodule_le_ker_convCompQuotMap {r : ℕ} [NeZero r]
    {B : Fin r → Module.End K V} {μ₁ μ₂ : K} (hstar : HasStarCond B) (hμ₁ : μ₁ ≠ 0)
    (hμ₂ : μ₂ ≠ 0) :
    convSubmodule (mcEnd B μ₁) μ₂ ≤ LinearMap.ker (convCompQuotMap B μ₁ μ₂) := by
  intro x hx
  let v : Fin r → (Fin r → V) :=
    fun j ↦ Classical.choose (Submodule.Quotient.mk_surjective (convSubmodule B μ₁) (x j))
  have hv : (fun j : Fin r ↦ (Submodule.Quotient.mk (v j) : MiddleConvSpace B μ₁)) = x := by
    ext j
    exact Classical.choose_spec (Submodule.Quotient.mk_surjective (convSubmodule B μ₁) (x j))
  rw [← hv] at hx ⊢
  rw [LinearMap.mem_ker, convCompQuotMap_apply, Submodule.Quotient.mk_eq_zero]
  exact (convCompMap_mem_convSubmodule_iff hstar hμ₁ hμ₂ v).mp hx

/-- Additive composition of algebraic middle convolutions for nonzero parameters `μ₁, μ₂ ≠ 0`:
over `[Field K]`, under `[NeZero r]`, `HasStarCond B`, and `HasDoubleStarCond B`, the linear map
`v ↦ ∑ j, convEnd B μ₁ j (v j)` descends to an equivalence
`TupleEquiv (mcEnd (mcEnd B μ₁) μ₂) (mcEnd B (μ₁ + μ₂))`. -/
@[expose]
noncomputable def mcCompEquiv {r : ℕ} [NeZero r] (B : Fin r → Module.End K V) {μ₁ μ₂ : K}
    (hstar : HasStarCond B) (hdstar : HasDoubleStarCond B) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) :
    TupleEquiv (mcEnd (mcEnd B μ₁) μ₂) (mcEnd B (μ₁ + μ₂)) := by
  let Ψ : MiddleConvSpace (mcEnd B μ₁) μ₂ →ₗ[K] MiddleConvSpace B (μ₁ + μ₂) :=
    (convSubmodule (mcEnd B μ₁) μ₂).liftQ (convCompQuotMap B μ₁ μ₂)
      (convSubmodule_le_ker_convCompQuotMap hstar hμ₁ hμ₂)
  have hΨ_surj : Function.Surjective Ψ := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨w, rfl⟩
    rcases convCompMap_surjective hdstar μ₁ w with ⟨v, rfl⟩
    refine ⟨Submodule.Quotient.mk fun j ↦ Submodule.Quotient.mk (v j), ?_⟩
    change convCompQuotMap B μ₁ μ₂ (fun j ↦ Submodule.Quotient.mk (v j)) =
      Submodule.Quotient.mk (convCompMap B μ₁ v)
    exact convCompQuotMap_apply B μ₁ μ₂ v
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    let v : Fin r → (Fin r → V) :=
      fun j ↦ Classical.choose (Submodule.Quotient.mk_surjective (convSubmodule B μ₁) (x j))
    have hv : (fun j : Fin r ↦ (Submodule.Quotient.mk (v j) : MiddleConvSpace B μ₁)) = x := by
      ext j
      exact Classical.choose_spec (Submodule.Quotient.mk_surjective (convSubmodule B μ₁) (x j))
    rw [← hv]
    rw [LinearMap.mem_ker, ← hv] at hq
    change convCompQuotMap B μ₁ μ₂ (fun j ↦ Submodule.Quotient.mk (v j)) = 0 at hq
    rw [convCompQuotMap_apply, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    exact (convCompMap_mem_convSubmodule_iff hstar hμ₁ hμ₂ v).mpr hq
  let e : MiddleConvSpace (mcEnd B μ₁) μ₂ ≃ₗ[K] MiddleConvSpace B (μ₁ + μ₂) :=
    LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
  refine ⟨e, fun k ↦ Submodule.quot_hom_ext (convSubmodule (mcEnd B μ₁) μ₂) _ _ fun x ↦ ?_⟩
  let v : Fin r → (Fin r → V) :=
    fun j ↦ Classical.choose (Submodule.Quotient.mk_surjective (convSubmodule B μ₁) (x j))
  have hv : (fun j : Fin r ↦ (Submodule.Quotient.mk (v j) : MiddleConvSpace B μ₁)) = x := by
    ext j
    exact Classical.choose_spec (Submodule.Quotient.mk_surjective (convSubmodule B μ₁) (x j))
  rw [← hv]
  change e (mcEnd (mcEnd B μ₁) μ₂ k (Submodule.Quotient.mk fun j ↦ Submodule.Quotient.mk (v j))) =
    mcEnd B (μ₁ + μ₂) k (e (Submodule.Quotient.mk fun j ↦ Submodule.Quotient.mk (v j)))
  have he_v : ∀ w : Fin r → (Fin r → V),
      e (Submodule.Quotient.mk fun j ↦ Submodule.Quotient.mk (w j)) =
        Submodule.Quotient.mk (convCompMap B μ₁ w) := fun w ↦ by
    change convCompQuotMap B μ₁ μ₂ (fun j ↦ Submodule.Quotient.mk (w j)) =
      Submodule.Quotient.mk (convCompMap B μ₁ w)
    exact convCompQuotMap_apply B μ₁ μ₂ w
  have hLHS : mcEnd (mcEnd B μ₁) μ₂ k (Submodule.Quotient.mk fun j ↦ Submodule.Quotient.mk (v j)) =
      Submodule.Quotient.mk fun j ↦
        (Submodule.Quotient.mk
          ((Pi.single k (μ₂ • v k + convCompMap B μ₁ v) : Fin r → (Fin r → V)) j) :
          MiddleConvSpace B μ₁) := by
    classical
    rw [mcEnd_mk, convEnd_apply]
    congr 1
    have hsum_mc : (∑ i : Fin r, mcEnd B μ₁ i (Submodule.Quotient.mk (v i))) =
        Submodule.Quotient.mk (convCompMap B μ₁ v) := by
      simp only [mcEnd_mk, convCompMap_apply]
      rw [← Submodule.mkQ_apply, map_sum]
      rfl
    rw [hsum_mc, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Pi.single_eq_of_ne hjk]
  rw [hLHS, he_v, he_v, mcEnd_mk, convCompMap_single_add]

/-- Evaluation of `mcCompEquiv` on an iterated quotient coset `⟦fun j ↦ ⟦v j⟧⟧`. -/
@[simp]
theorem mcCompEquiv_apply {r : ℕ} [NeZero r] (B : Fin r → Module.End K V) {μ₁ μ₂ : K}
    (hstar : HasStarCond B) (hdstar : HasDoubleStarCond B) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (v : Fin r → (Fin r → V)) :
    (mcCompEquiv B hstar hdstar hμ₁ hμ₂).toLinearEquiv
        (Submodule.Quotient.mk fun j ↦ Submodule.Quotient.mk (v j)) =
      Submodule.Quotient.mk (∑ j : Fin r, convEnd B μ₁ j (v j)) := by
  change ((convSubmodule (mcEnd B μ₁) μ₂).liftQ (convCompQuotMap B μ₁ μ₂)
        (convSubmodule_le_ker_convCompQuotMap hstar hμ₁ hμ₂))
      (Submodule.Quotient.mk fun j ↦ Submodule.Quotient.mk (v j)) =
    Submodule.Quotient.mk (∑ j : Fin r, convEnd B μ₁ j (v j))
  rw [Submodule.liftQ_apply, convCompQuotMap_apply, convCompMap_apply]

/-- Additive composition of algebraic middle convolutions for all parameters `μ₁, μ₂ : K`: over
`[Field K]`, under `[NeZero r]`, `HasStarCond B`, and `HasDoubleStarCond B`,
`mcEnd (mcEnd B μ₁) μ₂` is equivalent to `mcEnd B (μ₁ + μ₂)`. -/
@[expose]
noncomputable def mcAddEquiv {r : ℕ} [NeZero r] (B : Fin r → Module.End K V) (μ₁ μ₂ : K)
    (hstar : HasStarCond B) (hdstar : HasDoubleStarCond B) :
    TupleEquiv (mcEnd (mcEnd B μ₁) μ₂) (mcEnd B (μ₁ + μ₂)) := by
  classical
  exact
    if hμ₁ : μ₁ = 0 then
      by rw [hμ₁, zero_add]; exact mcTupleEquivOfTupleEquiv μ₂ (mcZeroEquiv B hdstar)
    else if hμ₂ : μ₂ = 0 then
      by rw [hμ₂, add_zero]; exact mcZeroEquiv (mcEnd B μ₁) (hdstar.mcEnd μ₁)
    else
      mcCompEquiv B hstar hdstar hμ₁ hμ₂

/-- Inversion of algebraic middle convolution: under `[NeZero r]`, `HasStarCond B`, and
`HasDoubleStarCond B`, `mcEnd (mcEnd B μ) (-μ)` is equivalent to `B`. -/
@[expose]
noncomputable def mcNegCompEquiv {r : ℕ} [NeZero r] (B : Fin r → Module.End K V) (μ : K)
    (hstar : HasStarCond B) (hdstar : HasDoubleStarCond B) :
    TupleEquiv (mcEnd (mcEnd B μ) (-μ)) B :=
  (add_neg_cancel μ ▸ mcAddEquiv B μ (-μ) hstar hdstar).trans (mcZeroEquiv B hdstar)

end CompositionTheorem

end Module.End
